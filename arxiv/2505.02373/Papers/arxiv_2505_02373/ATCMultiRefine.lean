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
public import Papers.arxiv_2505_02373.ATCMultiMono
public import Papers.arxiv_2505_02373.ATCTwoAlgebra
public import Papers.arxiv_2505_02373.ATCTwoIntervals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Degree Interval Refinement and Lemma 15

This module formalizes:
1. `Terrain.refineMultiIntervalM`: general-degree $O(i \cdot n \log n)$ refinement of an altitude
   interval `(lo, hi]` on which `(f_i, g_i)` are rational functions in $\Pi_{i, i-1}$, producing a
   subinterval on which $U_i$, $V_i$, and $\overline{V}_i$ are constant (reused in **Lemma 15** and
   **Lemma 16** Phase 3).
2. **Lemma 15** (`Terrain.computeI1M`, `lem:ATC_even.first_interval`, `main.tex:870-882`):
   $O(n \log n)$ computation of the certified stage-1 interval $I_1$.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.refineMultiIntervalM`: $O(i n \log n)$ stage refinement.
- `Papers.arxiv_2505_02373.Terrain.computeI1M`: **Lemma 15** ($O(n \log n)$ computation of $I_1$).

## Main results

- `Papers.arxiv_2505_02373.Terrain.refineMultiIntervalM_time`, `refineMultiIntervalM_spec`.
- `Papers.arxiv_2505_02373.Terrain.computeI1M_time`, `computeI1M_spec` (**Lemma 15**).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

namespace Terrain

variable (T : Terrain)

/-! ### Stage A and Stage B crossing-polynomial builders -/

/-- Build the list of `≤ 4 * T.n` vertex-crossing and SPT-crossing polynomials for `(fnF, fnG)`. -/
private noncomputable def buildStageAPolysM {i : ℕ} (fnF fnG : RatFuncDeg i (i - 1))
    (parL parR : Fin T.n → Fin T.n) (k : ℕ) (acc : List ℝ[X]) : TimeM ℕ (List ℝ[X]) :=
  if hk : k < T.n then do
    ✓
    let m : Fin T.n := ⟨k, hk⟩
    let acc1 := T.vertCrossPoly fnF m :: T.vertCrossPoly fnG m :: acc
    let acc2 :=
      if 0 < k ∧ (T.verts m).2 < (T.verts (parL m)).2 then
        T.sptCrossPoly fnF m (parL m) :: acc1
      else acc1
    let acc3 :=
      if k + 1 < T.n ∧ (T.verts m).2 < (T.verts (parR m)).2 then
        T.sptCrossPoly fnG m (parR m) :: acc2
      else acc2
    buildStageAPolysM fnF fnG parL parR (k + 1) acc3
  else pure acc
termination_by T.n - k

private lemma buildStageAPolysM_spec {i : ℕ} (hi : 1 ≤ i) (fnF fnG : RatFuncDeg i (i - 1))
    (parL parR : Fin T.n → Fin T.n) (k : ℕ) (acc : List ℝ[X])
    (hacc_deg : ∀ P ∈ acc, P.natDegree ≤ i) :
    (T.buildStageAPolysM fnF fnG parL parR k acc).time = T.n - k ∧
    ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫.length ≤ acc.length + 4 * (T.n - k) ∧
    (∀ P ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫, P.natDegree ≤ i) ∧
    (∀ P ∈ acc, P ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫) ∧
    (∀ m : Fin T.n, k ≤ m.val →
      T.vertCrossPoly fnF m ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫ ∧
      T.vertCrossPoly fnG m ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫ ∧
      (0 < m.val → (T.verts m).2 < (T.verts (parL m)).2 →
        T.sptCrossPoly fnF m (parL m) ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫) ∧
      (m.val + 1 < T.n → (T.verts m).2 < (T.verts (parR m)).2 →
        T.sptCrossPoly fnG m (parR m) ∈ ⟪T.buildStageAPolysM fnF fnG parL parR k acc⟫)) := by
  induction hrem : T.n - k generalizing k acc with
  | zero =>
    have hnk : ¬ k < T.n := by omega
    rw [buildStageAPolysM]
    refine ⟨?_, ?_, ?_, ?_, fun m hm => by exfalso; have := m.isLt; omega⟩
    · simp only [hnk, ↓reduceDIte, time_pure]
    · simp only [hnk, ↓reduceDIte, ret_pure]; omega
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact hacc_deg
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact fun _ h => h
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [buildStageAPolysM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set m : Fin T.n := ⟨k, hk⟩
    set acc1 := T.vertCrossPoly fnF m :: T.vertCrossPoly fnG m :: acc
    set acc2 := if 0 < k ∧ (T.verts m).2 < (T.verts (parL m)).2 then
      T.sptCrossPoly fnF m (parL m) :: acc1 else acc1
    set acc3 := if k + 1 < T.n ∧ (T.verts m).2 < (T.verts (parR m)).2 then
      T.sptCrossPoly fnG m (parR m) :: acc2 else acc2
    have hacc1_d : ∀ P ∈ acc1, P.natDegree ≤ i := fun P hP => by
      rcases List.mem_cons.mp hP with rfl | hP'
      · exact T.vertCrossPoly_natDegree_le fnF m
      · rcases List.mem_cons.mp hP' with rfl | hP''
        · exact T.vertCrossPoly_natDegree_le fnG m
        · exact hacc_deg P hP''
    have hacc2_d : ∀ P ∈ acc2, P.natDegree ≤ i := fun P hP => by
      dsimp only [acc2] at hP; split_ifs at hP
      · rcases List.mem_cons.mp hP with rfl | hP'
        · exact T.sptCrossPoly_natDegree_le hi fnF m (parL m)
        · exact hacc1_d P hP'
      · exact hacc1_d P hP
    have hacc3_d : ∀ P ∈ acc3, P.natDegree ≤ i := fun P hP => by
      dsimp only [acc3] at hP; split_ifs at hP
      · rcases List.mem_cons.mp hP with rfl | hP'
        · exact T.sptCrossPoly_natDegree_le hi fnG m (parR m)
        · exact hacc2_d P hP'
      · exact hacc2_d P hP
    have hacc3_len : acc3.length ≤ acc.length + 4 := by
      have h1 : acc1.length = acc.length + 2 := by simp [acc1]
      have h2 : acc2.length ≤ acc1.length + 1 := by dsimp [acc2]; split_ifs <;> simp
      have h3 : acc3.length ≤ acc2.length + 1 := by dsimp [acc3]; split_ifs <;> simp
      omega
    have hsub1 : ∀ P ∈ acc1, P ∈ acc3 := fun P hP => by
      have hP2 : P ∈ acc2 := by
        dsimp [acc2]; split_ifs
        · exact List.mem_cons_of_mem _ hP
        · exact hP
      dsimp [acc3]; split_ifs
      · exact List.mem_cons_of_mem _ hP2
      · exact hP2
    obtain ⟨ht, hl, hdeg, hsub, hmem⟩ := ih (k + 1) acc3 hacc3_d (by omega)
    refine ⟨by omega, by omega, hdeg,
      fun P hP => hsub P (hsub1 P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))),
      fun w hw => ?_⟩
    rcases hw.eq_or_lt with heq | hlt
    · have hwm : w = m := Fin.ext heq.symm
      rw [hwm]
      refine ⟨hsub _ (hsub1 _ List.mem_cons_self),
        hsub _ (hsub1 _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        fun h0 hy => ?_, fun hN hy => ?_⟩
      · have hP2 : T.sptCrossPoly fnF m (parL m) ∈ acc2 := by
          change 0 < k at h0
          dsimp [acc2]; split_ifs with h
          · exact List.mem_cons_self
          · exact (h ⟨h0, hy⟩).elim
        have hP3 : T.sptCrossPoly fnF m (parL m) ∈ acc3 := by
          dsimp [acc3]; split_ifs
          · exact List.mem_cons_of_mem _ hP2
          · exact hP2
        exact hsub _ hP3
      · have hP3 : T.sptCrossPoly fnG m (parR m) ∈ acc3 := by
          change k + 1 < T.n at hN
          dsimp [acc3]; split_ifs with h
          · exact List.mem_cons_self
          · exact (h ⟨hN, hy⟩).elim
        exact hsub _ hP3
    · exact hmem w hlt

/-- Build the list of `≤ T.numEdges` degree-`≤ 2 * i` edge-cut crossing polynomials for Step B. -/
private noncomputable def buildStageBPolysM {i : ℕ} (fnF fnG : RatFuncDeg i (i - 1))
    (peaksL peaksR : Array (Option (Fin T.n))) (k : ℕ) (acc : List ℝ[X]) :
    TimeM ℕ (List ℝ[X]) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let acc' :=
      match peaksL.getD (T.leftIdx e).val none,
          peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
      | some vL, some vR => T.twoCutCrossPoly e fnF fnG vL vR :: acc
      | _, _ => acc
    buildStageBPolysM fnF fnG peaksL peaksR (k + 1) acc'
  else pure acc
termination_by T.numEdges - k

private lemma buildStageBPolysM_spec {i : ℕ} (hi : 1 ≤ i) (fnF fnG : RatFuncDeg i (i - 1))
    (peaksL peaksR : Array (Option (Fin T.n))) (k : ℕ) (acc : List ℝ[X])
    (hacc_deg : ∀ P ∈ acc, P.natDegree ≤ 2 * i) :
    (T.buildStageBPolysM fnF fnG peaksL peaksR k acc).time = T.numEdges - k ∧
    ⟪T.buildStageBPolysM fnF fnG peaksL peaksR k acc⟫.length ≤ acc.length + (T.numEdges - k) ∧
    (∀ P ∈ ⟪T.buildStageBPolysM fnF fnG peaksL peaksR k acc⟫, P.natDegree ≤ 2 * i) ∧
    (∀ P ∈ acc, P ∈ ⟪T.buildStageBPolysM fnF fnG peaksL peaksR k acc⟫) ∧
    (∀ e : Fin T.numEdges, k ≤ e.val →
      ∀ vL vR : Fin T.n,
        peaksL.getD (T.leftIdx e).val none = some vL →
        peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some vR →
        T.twoCutCrossPoly e fnF fnG vL vR ∈
          ⟪T.buildStageBPolysM fnF fnG peaksL peaksR k acc⟫) := by
  induction hrem : T.numEdges - k generalizing k acc with
  | zero =>
    have hnk : ¬ k < T.numEdges := by omega
    rw [buildStageBPolysM]
    refine ⟨?_, ?_, ?_, ?_, fun e he => by exfalso; have := e.isLt; omega⟩
    · simp only [hnk, ↓reduceDIte, time_pure]
    · simp only [hnk, ↓reduceDIte, ret_pure]; omega
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact hacc_deg
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact fun _ h => h
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [buildStageBPolysM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set e : Fin T.numEdges := ⟨k, hk⟩
    set acc' :=
      match peaksL.getD (T.leftIdx e).val none,
          peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
      | some vL, some vR => T.twoCutCrossPoly e fnF fnG vL vR :: acc
      | _, _ => acc
    have hacc'_d : ∀ P ∈ acc', P.natDegree ≤ 2 * i := fun P hP => by
      dsimp only [acc'] at hP
      cases h1 : peaksL.getD (T.leftIdx e).val none with
      | none => rw [h1] at hP; exact hacc_deg P hP
      | some vL =>
        cases h2 : peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
        | none => rw [h1, h2] at hP; exact hacc_deg P hP
        | some vR =>
          rw [h1, h2] at hP
          rcases List.mem_cons.mp hP with rfl | hP'
          · exact T.twoCutCrossPoly_natDegree_le hi e fnF fnG vL vR
          · exact hacc_deg P hP'
    have hacc'_len : acc'.length ≤ acc.length + 1 := by
      dsimp only [acc']
      cases peaksL.getD (T.leftIdx e).val none <;>
        cases peaksR.getD (T.n - 1 - (T.rightIdx e).val) none <;> simp
    have hsub_acc : ∀ P ∈ acc, P ∈ acc' := fun P hP => by
      dsimp only [acc']
      cases peaksL.getD (T.leftIdx e).val none <;>
        cases peaksR.getD (T.n - 1 - (T.rightIdx e).val) none
      · exact hP
      · exact hP
      · exact hP
      · exact List.mem_cons_of_mem _ hP
    obtain ⟨ht, hl, hdeg, hsub, hmem⟩ := ih (k + 1) acc' hacc'_d (by omega)
    refine ⟨by omega, by omega, hdeg, fun P hP => hsub P (hsub_acc P hP),
      fun e' he' vL vR hL hR => ?_⟩
    rcases he'.eq_or_lt with heq | hlt
    · have hee : e' = e := Fin.ext heq.symm
      rw [hee] at hL hR ⊢
      have hin : T.twoCutCrossPoly e fnF fnG vL vR ∈ acc' := by
        dsimp only [acc']; rw [hL, hR]; exact List.mem_cons_self
      exact hsub _ hin
    · exact hmem e' hlt vL vR hL hR

/-! ### General-degree interval refinement `refineMultiIntervalM` -/

/-- General-degree $O(i \cdot n \log n)$ refinement engine (`main.tex:874-882, 915-916`):
given `(lo, hi]` bracketing $h^*$ with active $\Pi_{i, i-1}$ trajectories `(fnF, fnG)` matching
`(f_i, g_i)` on `(lo, hi)`, narrows `(lo, hi]` to a `MultiInterval i` satisfying
`T.ValidMultiInterval k i`. -/
noncomputable def refineMultiIntervalM (k i : ℕ) (lo : ℝ) (hi : WithTop ℝ)
    (fnF fnG : RatFuncDeg i (i - 1)) : TimeM ℕ (MultiInterval i) := do
  let parL ← T.computeSptLeftM
  let parR ← T.computeSptRightM
  let polysA ← T.buildStageAPolysM fnF fnG parL parR 0 []
  let rFG ← polyRootsOnM (fnF.diffPoly fnG) lo hi
  let evA ← collectPolyRootsM lo hi polysA rFG
  let (lo1, hi1) ← T.searchSortedEventsM k lo hi evA
  let hs1 := intervalMid lo1 hi1
  let peaksL ← T.scanLeftPeaksAuxM (fnF.eval hs1) hs1 0 none #[]
  let peaksR ← T.scanRightPeaksAuxM (fnG.eval hs1) hs1 T.n le_rfl none #[]
  let polysB ← T.buildStageBPolysM fnF fnG peaksL peaksR 0 []
  let evB ← collectPolyRootsM lo1 hi1 polysB []
  let (lo2, hi2) ← T.searchSortedEventsM k lo1 hi1 evB
  pure ⟨lo2, hi2, fnF, fnG⟩

/-- Running time of `refineMultiIntervalM`: $O(i \cdot n \log n)$ ticks (specifically
`≤ 650 * i * T.n * (Nat.clog 2 (2 * T.n) + 1)` whenever `1 ≤ i < T.n`). -/
theorem refineMultiIntervalM_time (k i : ℕ) (hi1 : 1 ≤ i) (hin : i < T.n)
    (lo : ℝ) (hi : WithTop ℝ) (fnF fnG : RatFuncDeg i (i - 1)) :
    (T.refineMultiIntervalM k i lo hi fnF fnG).time ≤
      650 * i * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold refineMultiIntervalM
  simp only [time_bind, time_pure]
  have h1 := T.computeSptLeftM_time
  have h2 := T.computeSptRightM_time
  have ⟨h3t, h3l, h3d, _, _⟩ := T.buildStageAPolysM_spec hi1 fnF fnG
    ⟪T.computeSptLeftM⟫ ⟪T.computeSptRightM⟫ 0 [] (fun _ h => by simp at h)
  simp only [List.length_nil, zero_add, Nat.sub_zero] at h3t h3l
  have h4t := polyRootsOnM_time (fnF.diffPoly fnG) lo hi
  have h4l := polyRootsOnM_length_le (fnF.diffPoly fnG) lo hi
  have h4d : (fnF.diffPoly fnG).natDegree ≤ 2 * i - 1 := by
    have := fnF.diffPoly_natDegree_le fnG; omega
  set polysA := ⟪T.buildStageAPolysM fnF fnG ⟪T.computeSptLeftM⟫ ⟪T.computeSptRightM⟫ 0 []⟫
  set rFG := ⟪polyRootsOnM (fnF.diffPoly fnG) lo hi⟫
  have ⟨h5t, h5l, _, _⟩ := collectPolyRootsM_spec lo hi i polysA h3d rFG
  set evA := ⟪collectPolyRootsM lo hi polysA rFG⟫
  have h6t := T.searchSortedEventsM_time k lo hi evA
  set lo1 := ⟪T.searchSortedEventsM k lo hi evA⟫.1
  set hi1' := ⟪T.searchSortedEventsM k lo hi evA⟫.2
  set hs1 := intervalMid lo1 hi1'
  have h7t := T.scanLeftPeaksAuxM_time (fnF.eval hs1) hs1 0 none #[]
  have h8t := T.scanRightPeaksAuxM_time (fnG.eval hs1) hs1 T.n le_rfl none #[]
  simp only [Nat.sub_zero] at h7t
  set peaksL := ⟪T.scanLeftPeaksAuxM (fnF.eval hs1) hs1 0 none #[]⟫
  set peaksR := ⟪T.scanRightPeaksAuxM (fnG.eval hs1) hs1 T.n le_rfl none #[]⟫
  have ⟨h9t, h9l, h9d, _, _⟩ := T.buildStageBPolysM_spec hi1 fnF fnG peaksL peaksR 0 []
    (fun _ h => by simp at h)
  simp only [List.length_nil, zero_add, Nat.sub_zero] at h9t h9l
  set polysB := ⟪T.buildStageBPolysM fnF fnG peaksL peaksR 0 []⟫
  have ⟨h10t, h10l, _, _⟩ := collectPolyRootsM_spec lo1 hi1' (2 * i) polysB h9d []
  simp only [List.length_nil, zero_add] at h10l
  set evB := ⟪collectPolyRootsM lo1 hi1' polysB []⟫
  have h11t := T.searchSortedEventsM_time k lo1 hi1' evB
  have hn2 : 2 ≤ T.n := T.hn
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  have hevA_len : evA.length ≤ 6 * i * T.n := by
    have hm1 : i * polysA.length ≤ 4 * (i * T.n) := by
      calc i * polysA.length ≤ i * (4 * T.n) := Nat.mul_le_mul_left i h3l
        _ = 4 * (i * T.n) := by ring
    have hm2 : rFG.length ≤ 2 * (i * T.n) := by
      calc rFG.length ≤ 2 * i := by omega
        _ ≤ 2 * i * T.n := Nat.le_mul_of_pos_right _ (by omega)
        _ = 2 * (i * T.n) := by ring
    have h6 : 6 * i * T.n = 2 * (i * T.n) + 4 * (i * T.n) := by ring
    omega
  have hevB_len : evB.length ≤ 2 * i * T.n := by
    have hm : 2 * i * polysB.length ≤ 2 * i * T.n := Nat.mul_le_mul_left (2 * i) (h9l.trans hnum)
    omega
  have hclogA : Nat.clog 2 evA.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    clog_mul_le_three_clog hn2 hin hevA_len
  have hclogB : Nat.clog 2 evB.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    clog_mul_le_three_clog hn2 hin (hevB_len.trans (Nat.mul_le_mul_right T.n (by omega)))
  have hlogA : Nat.log 2 evA.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 _).trans hclogA
  have hlogB : Nat.log 2 evB.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 _).trans hclogB
  have hC_pos : 1 ≤ Nat.clog 2 (2 * T.n) := Nat.clog_pos one_lt_two (by omega)
  set C := Nat.clog 2 (2 * T.n) + 1
  have h1n : T.n ≤ i * T.n := Nat.le_mul_of_pos_left T.n hi1
  have h1C : i * T.n ≤ i * T.n * C := Nat.le_mul_of_pos_right _ (by omega)
  have hA1 : evA.length * Nat.clog 2 evA.length ≤ 18 * (i * T.n * C) := by
    calc evA.length * Nat.clog 2 evA.length ≤ (6 * i * T.n) * (3 * C) :=
          Nat.mul_le_mul hevA_len (by omega)
      _ = 18 * (i * T.n * C) := by ring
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
  have h5t' : (collectPolyRootsM lo hi polysA rFG).time ≤ 12 * (i * T.n * C) := by
    calc (collectPolyRootsM lo hi polysA rFG).time ≤ (2 * i + 1) * (4 * T.n) :=
          h5t.trans (Nat.mul_le_mul_left _ h3l)
      _ ≤ (3 * i) * (4 * T.n) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 * (i * T.n) := by ring
      _ ≤ 12 * (i * T.n * C) := Nat.mul_le_mul_left 12 h1C
  have h10t' : (collectPolyRootsM lo1 hi1' polysB []).time ≤ 5 * (i * T.n * C) := by
    calc (collectPolyRootsM lo1 hi1' polysB []).time ≤ (2 * (2 * i) + 1) * T.n :=
          h10t.trans (Nat.mul_le_mul_left _ (h9l.trans hnum))
      _ ≤ (5 * i) * T.n := Nat.mul_le_mul_right _ (by omega)
      _ = 5 * (i * T.n) := by ring
      _ ≤ 5 * (i * T.n * C) := Nat.mul_le_mul_left 5 h1C
  have hlin_sum : 3 * T.n + 3 * T.n + T.n + (2 * i) + 2 * (6 * i * T.n) + 1 +
      T.n + T.n + T.n + 2 * (2 * i * T.n) + 1 ≤ 30 * (i * T.n * C) := by
    have hi_le : i ≤ i * T.n := Nat.le_mul_of_pos_right i (by omega)
    have h6eq : 6 * i * T.n = 6 * (i * T.n) := by ring
    have h2eq : 2 * i * T.n = 2 * (i * T.n) := by ring
    omega
  have h650 : 650 * i * T.n * C = 650 * (i * T.n * C) := by ring
  rw [h650]
  omega

private lemma refine_fullVisSet_const {i : ℕ} (hi1 : 1 ≤ i)
    {lo lo1 lo2 : ℝ} {hi hi1' hi2 : WithTop ℝ}
    (hlo_max : T.maxY ≤ lo) (hlo1_ge : lo ≤ lo1) (hlo2_ge : lo1 ≤ lo2) (hhi2_le : hi2 ≤ hi1')
    (hlo_lo2 : lo ≤ lo2) (hhi2_hi : hi2 ≤ hi)
    {fnF fnG : RatFuncDeg i (i - 1)}
    (hposF1 : fnF.PosOn lo1 hi1') (hposG1 : fnG.PosOn lo1 hi1')
    (hFG : ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      T.fFuncI i h = (fnF.eval h : WithTop ℝ) ∧ T.gFuncI i h = (fnG.eval h : WithBot ℝ))
    (hFG_lt1 : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' → fnF.eval h < fnG.eval h)
    {hs1 : ℝ} (hhs1_a : lo1 < hs1) (hhs1_b : (hs1 : WithTop ℝ) < hi1')
    (hvert_ord1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
        (fnF.eval h₁ < (T.verts v).1 ↔ fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < fnG.eval h₁ ↔ (T.verts v).1 < fnG.eval h₂))
    (hvert_vis1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (fnF.eval h₂ : WithBot ℝ)) ∧
        ((fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂))
    (hpeak_left_const1 : ∀ (e : Fin T.numEdges), fnF.eval hs1 < (T.leftVert e).1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
          (fnF.eval h₁ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₁ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₁, h₁) (T.verts w) ≤ segSlope (fnF.eval h₁, h₁) (T.verts v)) ↔
          (fnF.eval h₂ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₂ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₂, h₂) (T.verts w) ≤ segSlope (fnF.eval h₂, h₂) (T.verts v)))
    (hpeak_right_const1 : ∀ (e : Fin T.numEdges), (T.rightVert e).1 < fnG.eval hs1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
          ((T.verts v).1 < fnG.eval h₁ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₁ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₁, h₁) (T.verts w) ≤ revSlope (fnG.eval h₁, h₁) (T.verts v)) ↔
          ((T.verts v).1 < fnG.eval h₂ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₂ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₂, h₂) (T.verts w) ≤ revSlope (fnG.eval h₂, h₂) (T.verts v)))
    {peaksL peaksR : Array (Option (Fin T.n))}
    (hpkL : ∀ j < T.n, match peaksL.getD j none with
      | none => ∀ w : Fin T.n, w.val ≤ j → (T.verts w).1 ≤ fnF.eval hs1
      | some mb => mb.val ≤ j ∧ fnF.eval hs1 < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ j → fnF.eval hs1 < (T.verts w).1 →
            segSlope (fnF.eval hs1, hs1) (T.verts w) ≤ segSlope (fnF.eval hs1, hs1) (T.verts mb))
    (hpkR : ∀ j < T.n, match peaksR.getD j none with
      | none => ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → fnG.eval hs1 ≤ (T.verts w).1
      | some mb => T.n - 1 - j ≤ mb.val ∧ (T.verts mb).1 < fnG.eval hs1 ∧
          ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → (T.verts w).1 < fnG.eval hs1 →
            revSlope (fnG.eval hs1, hs1) (T.verts w) ≤ revSlope (fnG.eval hs1, hs1) (T.verts mb))
    {polysB : List ℝ[X]} {evB : List ℝ}
    (hB_mem : ∀ e : Fin T.numEdges, 0 ≤ e.val → ∀ vL vR : Fin T.n,
      peaksL.getD (T.leftIdx e).val none = some vL →
      peaksR.getD (T.n - 1 - (T.rightIdx e).val) none = some vR →
      T.twoCutCrossPoly e fnF fnG vL vR ∈ polysB)
    (hEvB_mem : ∀ P ∈ polysB, P ≠ 0 → ∀ r : ℝ, P.eval r = 0 →
      lo1 < r → (r : WithTop ℝ) < hi1' → r ∈ evB)
    (hno_evB : ∀ e ∈ evB, e ≤ lo2 ∨ hi2 ≤ (e : WithTop ℝ))
    (h₁ h₂ : ℝ) (h1a : lo2 < h₁) (h1b : (h₁ : WithTop ℝ) < hi2)
    (h2a : lo2 < h₂) (h2b : (h₂ : WithTop ℝ) < hi2) :
    T.fullVisSet i h₁ = T.fullVisSet i h₂ := by
  have hposF1' := (RatFuncDeg.posOn_iff fnF lo1 hi1').mp hposF1
  have hposG1' := (RatFuncDeg.posOn_iff fnG lo1 hi1').mp hposG1
  have h1a' : lo1 < h₁ := hlo2_ge.trans_lt h1a
  have h1b' : (h₁ : WithTop ℝ) < hi1' := h1b.trans_le hhi2_le
  have h2a' : lo1 < h₂ := hlo2_ge.trans_lt h2a
  have h2b' : (h₂ : WithTop ℝ) < hi1' := h2b.trans_le hhi2_le
  have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo_lo2).trans h1a.le
  have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo_lo2).trans h2a.le
  have ⟨hf1, hg1⟩ := hFG h₁ (hlo_lo2.trans_lt h1a) (h1b.trans_le hhi2_hi)
  have ⟨hf2, hg2⟩ := hFG h₂ (hlo_lo2.trans_lt h2a) (h2b.trans_le hhi2_hi)
  ext e
  rw [T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh1 hf1 hg1 (hFG_lt1 h₁ h1a' h1b'),
    T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh2 hf2 hg2 (hFG_lt1 h₂ h2a' h2b')]
  have hordL : fnF.eval h₁ < (T.leftVert e).1 ↔ fnF.eval h₂ < (T.leftVert e).1 := by
    rw [T.leftVert_eq]; exact (hvert_ord1 h₁ h₂ h1a' h1b' h2a' h2b' (T.leftIdx e)).1
  have hordR : (T.rightVert e).1 < fnG.eval h₁ ↔ (T.rightVert e).1 < fnG.eval h₂ := by
    rw [T.rightVert_eq]; exact (hvert_ord1 h₁ h₂ h1a' h1b' h2a' h2b' (T.rightIdx e)).2
  rw [T.uncoveredSubSeg_eq, T.uncoveredSubSeg_eq]
  by_cases hout1 : (T.leftVert e).1 ≤ fnF.eval h₁ ∨ fnG.eval h₁ ≤ (T.rightVert e).1
  · have hout2 : (T.leftVert e).1 ≤ fnF.eval h₂ ∨ fnG.eval h₂ ≤ (T.rightVert e).1 := by
      rcases hout1 with hL | hR
      · left; exact not_lt.mp (fun h => (not_lt.mpr hL) (hordL.mpr h))
      · right; exact not_lt.mp (fun h => (not_lt.mpr hR) (hordR.mpr h))
    simp [hout1, hout2]
  · have hout2 : ¬ ((T.leftVert e).1 ≤ fnF.eval h₂ ∨ fnG.eval h₂ ≤ (T.rightVert e).1) := by
      push Not at hout1 ⊢; exact ⟨hordL.mp hout1.1, hordR.mp hout1.2⟩
    simp only [hout1, hout2, ↓reduceIte]
    push Not at hout1 hout2
    have hfx_s : fnF.eval hs1 < (T.leftVert e).1 := by
      rw [T.leftVert_eq]
      exact (hvert_ord1 h₁ hs1 h1a' h1b' hhs1_a hhs1_b (T.leftIdx e)).1.mp
        (by rw [← T.leftVert_eq]; exact hout1.1)
    have hgx_s : (T.rightVert e).1 < fnG.eval hs1 := by
      rw [T.rightVert_eq]
      exact (hvert_ord1 h₁ hs1 h1a' h1b' hhs1_a hhs1_b (T.rightIdx e)).2.mp
        (by rw [← T.rightVert_eq]; exact hout1.2)
    have hvis_ep : ∀ (a b : ℝ), lo1 < a → (a : WithTop ℝ) < hi1' →
        lo1 < b → (b : WithTop ℝ) < hi1' →
        (T.Visible (fnF.eval a, a) (T.leftVert e) ↔ T.Visible (fnF.eval b, b) (T.leftVert e)) ∧
        (T.Visible (fnF.eval a, a) (T.rightVert e) ↔ T.Visible (fnF.eval b, b) (T.rightVert e)) ∧
        (T.Visible (fnG.eval a, a) (T.leftVert e) ↔ T.Visible (fnG.eval b, b) (T.leftVert e)) ∧
        (T.Visible (fnG.eval a, a) (T.rightVert e) ↔
          T.Visible (fnG.eval b, b) (T.rightVert e)) := by
      intro a b a1 a2 b1 b2
      have ha : T.maxY ≤ a := (hlo_max.trans hlo1_ge).trans a1.le
      have hb : T.maxY ≤ b := (hlo_max.trans hlo1_ge).trans b1.le
      have hfaL : fnF.eval a < (T.leftVert e).1 := by
        rw [T.leftVert_eq]; exact (hvert_ord1 hs1 a hhs1_a hhs1_b a1 a2 (T.leftIdx e)).1.mp
          (by rw [← T.leftVert_eq]; exact hfx_s)
      have hfbL : fnF.eval b < (T.leftVert e).1 := by
        rw [T.leftVert_eq]; exact (hvert_ord1 hs1 b hhs1_a hhs1_b b1 b2 (T.leftIdx e)).1.mp
          (by rw [← T.leftVert_eq]; exact hfx_s)
      have hgaR : (T.rightVert e).1 < fnG.eval a := by
        rw [T.rightVert_eq]; exact (hvert_ord1 hs1 a hhs1_a hhs1_b a1 a2 (T.rightIdx e)).2.mp
          (by rw [← T.rightVert_eq]; exact hgx_s)
      have hgbR : (T.rightVert e).1 < fnG.eval b := by
        rw [T.rightVert_eq]; exact (hvert_ord1 hs1 b hhs1_a hhs1_b b1 b2 (T.rightIdx e)).2.mp
          (by rw [← T.rightVert_eq]; exact hgx_s)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [T.visible_left_iff_gPoint_le ha (T.leftVert_mem_graph e) hfaL.le,
          T.visible_left_iff_gPoint_le hb (T.leftVert_mem_graph e) hfbL.le, T.leftVert_eq]
        exact (hvert_vis1 a b a1 a2 b1 b2 (T.leftIdx e)).1
      · rw [T.visible_left_iff_gPoint_le ha (T.rightVert_mem_graph e)
            (hfaL.trans (T.leftVert_x_lt_rightVert_x e)).le,
          T.visible_left_iff_gPoint_le hb (T.rightVert_mem_graph e)
            (hfbL.trans (T.leftVert_x_lt_rightVert_x e)).le, T.rightVert_eq]
        exact (hvert_vis1 a b a1 a2 b1 b2 (T.rightIdx e)).1
      · rw [T.visible_right_iff_le_fPoint ha (T.leftVert_mem_graph e)
            ((T.leftVert_x_lt_rightVert_x e).trans hgaR).le,
          T.visible_right_iff_le_fPoint hb (T.leftVert_mem_graph e)
            ((T.leftVert_x_lt_rightVert_x e).trans hgbR).le, T.leftVert_eq]
        exact (hvert_vis1 a b a1 a2 b1 b2 (T.leftIdx e)).2
      · rw [T.visible_right_iff_le_fPoint ha (T.rightVert_mem_graph e) hgaR.le,
          T.visible_right_iff_le_fPoint hb (T.rightVert_mem_graph e) hgbR.le, T.rightVert_eq]
        exact (hvert_vis1 a b a1 a2 b1 b2 (T.rightIdx e)).2
    have ⟨hvisLL, hvisLR, hvisRL, hvisRR⟩ := hvis_ep h₁ h₂ h1a' h1b' h2a' h2b'
    have hiff_cut :
        (T.rightVisCut e (fnG.eval h₁) h₁).1 < (T.leftVisCut e (fnF.eval h₁) h₁).1 ↔
        (T.rightVisCut e (fnG.eval h₂) h₂).1 < (T.leftVisCut e (fnF.eval h₂) h₂).1 := by
      by_cases hfvL1 : T.FullyVisible (T.edgeSeg e) (fnF.eval h₁, h₁)
      · have hfvL2 : T.FullyVisible (T.edgeSeg e) (fnF.eval h₂, h₂) := by
          rw [T.fullyVisible_edge_iff_endpoints hh1] at hfvL1
          rw [T.fullyVisible_edge_iff_endpoints hh2]
          exact ⟨hvisLL.mp hfvL1.1, hvisLR.mp hfvL1.2⟩
        have h1 := T.leftVisCut_of_fullyVisible hfvL1
        have h2 := T.leftVisCut_of_fullyVisible hfvL2
        have hR1 := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh1 hout1.2).1).1
        have hR2 := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh2 hout2.2).1).1
        rw [h1, h2]; simp [hR1.not_gt, hR2.not_gt]
      · have hfvL2 : ¬ T.FullyVisible (T.edgeSeg e) (fnF.eval h₂, h₂) := fun hv => by
          rw [T.fullyVisible_edge_iff_endpoints hh2] at hv
          exact hfvL1 ((T.fullyVisible_edge_iff_endpoints hh1).mpr
            ⟨hvisLL.mpr hv.1, hvisLR.mpr hv.2⟩)
        by_cases hfvR1 : T.FullyVisible (T.edgeSeg e) (fnG.eval h₁, h₁)
        · have hfvR2 : T.FullyVisible (T.edgeSeg e) (fnG.eval h₂, h₂) := by
            rw [T.fullyVisible_edge_iff_endpoints hh1] at hfvR1
            rw [T.fullyVisible_edge_iff_endpoints hh2]
            exact ⟨hvisRL.mp hfvR1.1, hvisRR.mp hfvR1.2⟩
          have h1 := T.rightVisCut_of_fullyVisible hfvR1
          have h2 := T.rightVisCut_of_fullyVisible hfvR2
          have hL1 := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh1 hout1.1).1).2.1
          have hL2 := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh2 hout2.1).1).2.1
          rw [h1, h2]; simp [hL1.not_gt, hL2.not_gt]
        · have hfvR2 : ¬ T.FullyVisible (T.edgeSeg e) (fnG.eval h₂, h₂) := fun hv => by
            rw [T.fullyVisible_edge_iff_endpoints hh2] at hv
            exact hfvR1 ((T.fullyVisible_edge_iff_endpoints hh1).mpr
              ⟨hvisRL.mpr hv.1, hvisRR.mpr hv.2⟩)
          by_cases hLR1 : T.Visible (fnF.eval h₁, h₁) (T.rightVert e)
          · have hLR2 : T.Visible (fnF.eval h₂, h₂) (T.rightVert e) := hvisLR.mp hLR1
            by_cases hRL1 : T.Visible (fnG.eval h₁, h₁) (T.leftVert e)
            · have hRL2 : T.Visible (fnG.eval h₂, h₂) (T.leftVert e) := hvisRL.mp hRL1
              have hpkL_i := hpkL (T.leftIdx e).val (T.leftIdx e).isLt
              have hpkR_i := hpkR (T.n - 1 - (T.rightIdx e).val)
                (by have := (T.rightIdx e).isLt; omega)
              cases hgetL : peaksL.getD (T.leftIdx e).val none with
              | none =>
                rw [hgetL] at hpkL_i
                have := hpkL_i (T.leftIdx e) le_rfl
                rw [← T.leftVert_eq] at this; exact (this.not_gt hfx_s).elim
              | some vL =>
                cases hgetR : peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
                | none =>
                  rw [hgetR] at hpkR_i
                  have := hpkR_i (T.rightIdx e) (by have := (T.rightIdx e).isLt; omega)
                  rw [← T.rightVert_eq] at this; exact (this.not_gt hgx_s).elim
                | some vR =>
                  rw [hgetL] at hpkL_i; rw [hgetR] at hpkR_i
                  have hvL_s : fnF.eval hs1 < (T.verts vL).1 ∧ vL ≤ T.leftIdx e ∧
                      ∀ w : Fin T.n, fnF.eval hs1 < (T.verts w).1 → w ≤ T.leftIdx e →
                        segSlope (fnF.eval hs1, hs1) (T.verts w) ≤
                          segSlope (fnF.eval hs1, hs1) (T.verts vL) :=
                    ⟨hpkL_i.2.1, hpkL_i.1, fun w hw1 hw2 => hpkL_i.2.2 w hw2 hw1⟩
                  have hvR_s : (T.verts vR).1 < fnG.eval hs1 ∧ T.rightIdx e ≤ vR ∧
                      ∀ w : Fin T.n, (T.verts w).1 < fnG.eval hs1 → T.rightIdx e ≤ w →
                        revSlope (fnG.eval hs1, hs1) (T.verts w) ≤
                          revSlope (fnG.eval hs1, hs1) (T.verts vR) :=
                    ⟨hpkR_i.2.1,
                      by change (T.rightIdx e).val ≤ vR.val
                         have := (T.rightIdx e).isLt; omega,
                      fun w hw1 hw2 => hpkR_i.2.2 w
                        (by have := (T.rightIdx e).isLt
                            change (T.rightIdx e).val ≤ w.val at hw2; omega) hw1⟩
                  have hcut_formula : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' →
                      T.maxY ≤ h → fnF.eval h < (T.leftVert e).1 →
                      (T.rightVert e).1 < fnG.eval h →
                      ¬ T.FullyVisible (T.edgeSeg e) (fnF.eval h, h) →
                      ¬ T.FullyVisible (T.edgeSeg e) (fnG.eval h, h) →
                      T.Visible (fnF.eval h, h) (T.rightVert e) →
                      T.Visible (fnG.eval h, h) (T.leftVert e) →
                      (T.shadowHitAlpha e fnF vL).eval h < 0 ∧
                      (T.shadowHitAlpha e fnG vR).eval h < 0 ∧
                      (T.shadowHitAlpha e fnF vL).eval h *
                        (T.leftVisCut e (fnF.eval h) h).1 =
                        (T.shadowHitBeta e fnF vL).eval h ∧
                      (T.shadowHitAlpha e fnG vR).eval h *
                        (T.rightVisCut e (fnG.eval h) h).1 =
                        (T.shadowHitBeta e fnG vR).eval h := by
                    intro h ha hb hh_h hfx_h hgx_h hnfL hnfR hLR_h hRL_h
                    have hvL_h :=
                      (hpeak_left_const1 e hfx_s hs1 h hhs1_a hhs1_b ha hb vL).mp hvL_s
                    have hvR_h :=
                      (hpeak_right_const1 e hgx_s hs1 h hhs1_a hhs1_b ha hb vR).mp hvR_s
                    obtain ⟨hslopeL, hL_ray, _⟩ :=
                      T.leftVisCut_shadow_ray hh_h hfx_h hnfL hLR_h hvL_h.1 hvL_h.2.1 hvL_h.2.2
                    obtain ⟨hslopeR, hR_ray, _⟩ :=
                      T.rightVisCut_shadow_ray hh_h hgx_h hnfR hRL_h hvR_h.1 hvR_h.2.1 hvR_h.2.2
                    have hαL_neg := T.shadowHitAlpha_neg_of_left_shadow e fnF vL
                      (hposF1' h ha hb) hvL_h.1 hslopeL
                    have hαR_neg := T.shadowHitAlpha_neg_of_right_shadow e fnG vR
                      (hposG1' h ha hb) hvR_h.1 hslopeR
                    have hL_mem := (T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh_h hfx_h).1
                    have hL_eq : (T.shadowHitAlpha e fnF vL).eval h *
                          (T.leftVisCut e (fnF.eval h) h).1 =
                        (T.shadowHitBeta e fnF vL).eval h := by
                      rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]
                      dsimp only
                      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
                      have hu : fnF.num.eval h = fnF.eval h * fnF.den.eval h := by
                        rw [RatFuncDeg.eval_eq]; field_simp [(hposF1' h ha hb).ne']
                      rw [hu]
                      rw [hL_mem.2.2, T.edgeLine_eq, segSlope_eq] at hL_ray
                      have hdx : (T.verts vL).1 - fnF.eval h ≠ 0 := (sub_pos.mpr hvL_h.1).ne'
                      have hcol := congrArg (· * ((T.verts vL).1 - fnF.eval h)) hL_ray
                      field_simp [hdx] at hcol
                      linear_combination -fnF.den.eval h * hcol
                    have hR_mem := (T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh_h hgx_h).1
                    have hR_eq : (T.shadowHitAlpha e fnG vR).eval h *
                          (T.rightVisCut e (fnG.eval h) h).1 =
                        (T.shadowHitBeta e fnG vR).eval h := by
                      rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]
                      dsimp only
                      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
                      have hu : fnG.num.eval h = fnG.eval h * fnG.den.eval h := by
                        rw [RatFuncDeg.eval_eq]; field_simp [(hposG1' h ha hb).ne']
                      rw [hu]
                      rw [hR_mem.2.2, T.edgeLine_eq, revSlope_eq] at hR_ray
                      have hdx : fnG.eval h - (T.verts vR).1 ≠ 0 := (sub_pos.mpr hvR_h.1).ne'
                      have hcol := congrArg (· * (fnG.eval h - (T.verts vR).1)) hR_ray
                      field_simp [hdx] at hcol
                      linear_combination fnG.den.eval h * hcol
                    exact ⟨hαL_neg, hαR_neg, hL_eq, hR_eq⟩
                  have ⟨hαL1, hαR1, hL1_eq, hR1_eq⟩ :=
                    hcut_formula h₁ h1a' h1b' hh1 hout1.1 hout1.2 hfvL1 hfvR1 hLR1 hRL1
                  have ⟨hαL2, hαR2, hL2_eq, hR2_eq⟩ :=
                    hcut_formula h₂ h2a' h2b' hh2 hout2.1 hout2.2 hfvL2 hfvR2 hLR2 hRL2
                  have hno_B : T.twoCutCrossPoly e fnF fnG vL vR ≠ 0 →
                      ∀ r, (T.twoCutCrossPoly e fnF fnG vL vR).eval r = 0 →
                        lo1 < r → (r : WithTop ℝ) < hi1' → r ≤ lo2 ∨ hi2 ≤ (r : WithTop ℝ) :=
                    fun hne r hr r1 r2 =>
                      hno_evB r (hEvB_mem _
                        (hB_mem e (Nat.zero_le _) vL vR hgetL hgetR) hne r hr r1 r2)
                  have hsB := poly_sign_const_of_no_roots (T.twoCutCrossPoly e fnF fnG vL vR)
                    hlo2_ge hhi2_le hno_B h1a h1b h2a h2b
                  have hiff1 : (T.rightVisCut e (fnG.eval h₁) h₁).1 <
                      (T.leftVisCut e (fnF.eval h₁) h₁).1 ↔
                      0 < (T.twoCutCrossPoly e fnF fnG vL vR).eval h₁ := by
                    rw [T.twoCutCrossPoly_eq]
                    simp only [eval_sub, eval_mul]
                    rw [← hL1_eq, ← hR1_eq]
                    have hprod : 0 < (T.shadowHitAlpha e fnF vL).eval h₁ *
                        (T.shadowHitAlpha e fnG vR).eval h₁ := mul_pos_of_neg_of_neg hαL1 hαR1
                    have hfac : (T.shadowHitAlpha e fnF vL).eval h₁ *
                        (T.leftVisCut e (fnF.eval h₁) h₁).1 *
                        (T.shadowHitAlpha e fnG vR).eval h₁ -
                        (T.shadowHitAlpha e fnG vR).eval h₁ *
                        (T.rightVisCut e (fnG.eval h₁) h₁).1 *
                        (T.shadowHitAlpha e fnF vL).eval h₁ =
                        ((T.shadowHitAlpha e fnF vL).eval h₁ *
                          (T.shadowHitAlpha e fnG vR).eval h₁) *
                        ((T.leftVisCut e (fnF.eval h₁) h₁).1 -
                          (T.rightVisCut e (fnG.eval h₁) h₁).1) := by ring
                    rw [hfac, mul_pos_iff_of_pos_left hprod]
                    constructor <;> intro h <;> linarith
                  have hiff2 : (T.rightVisCut e (fnG.eval h₂) h₂).1 <
                      (T.leftVisCut e (fnF.eval h₂) h₂).1 ↔
                      0 < (T.twoCutCrossPoly e fnF fnG vL vR).eval h₂ := by
                    rw [T.twoCutCrossPoly_eq]
                    simp only [eval_sub, eval_mul]
                    rw [← hL2_eq, ← hR2_eq]
                    have hprod : 0 < (T.shadowHitAlpha e fnF vL).eval h₂ *
                        (T.shadowHitAlpha e fnG vR).eval h₂ := mul_pos_of_neg_of_neg hαL2 hαR2
                    have hfac : (T.shadowHitAlpha e fnF vL).eval h₂ *
                        (T.leftVisCut e (fnF.eval h₂) h₂).1 *
                        (T.shadowHitAlpha e fnG vR).eval h₂ -
                        (T.shadowHitAlpha e fnG vR).eval h₂ *
                        (T.rightVisCut e (fnG.eval h₂) h₂).1 *
                        (T.shadowHitAlpha e fnF vL).eval h₂ =
                        ((T.shadowHitAlpha e fnF vL).eval h₂ *
                          (T.shadowHitAlpha e fnG vR).eval h₂) *
                        ((T.leftVisCut e (fnF.eval h₂) h₂).1 -
                          (T.rightVisCut e (fnG.eval h₂) h₂).1) := by ring
                    rw [hfac, mul_pos_iff_of_pos_left hprod]
                    constructor <;> intro h <;> linarith
                  rw [hiff1, hiff2, hsB.1]
            · have hRL2 : ¬ T.Visible (fnG.eval h₂, h₂) (T.leftVert e) :=
                fun hv => hRL1 (hvisRL.mpr hv)
              have hR1 := T.rightVisCut_of_not_visible_left hRL1
              have hR2 := T.rightVisCut_of_not_visible_left hRL2
              have hL1_gt : (T.leftVert e).1 < (T.leftVisCut e (fnF.eval h₁) h₁).1 := by
                by_contra hle
                have heq : (T.leftVisCut e (fnF.eval h₁) h₁).1 = (T.leftVert e).1 :=
                  le_antisymm (not_lt.mp hle)
                    ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh1 hout1.1).1).1
                exact hfvL1 ((T.fullyVisible_iff _ _).mpr fun p hp =>
                  (T.leftVisCut_spec hh1 hout1.1).2.2.1 hLR1 p hp
                    (heq ▸ ((T.mem_edgeSeg_iff e p).mp hp).1))
              have hL2_gt : (T.leftVert e).1 < (T.leftVisCut e (fnF.eval h₂) h₂).1 := by
                by_contra hle
                have heq : (T.leftVisCut e (fnF.eval h₂) h₂).1 = (T.leftVert e).1 :=
                  le_antisymm (not_lt.mp hle)
                    ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh2 hout2.1).1).1
                exact hfvL2 ((T.fullyVisible_iff _ _).mpr fun p hp =>
                  (T.leftVisCut_spec hh2 hout2.1).2.2.1 hLR2 p hp
                    (heq ▸ ((T.mem_edgeSeg_iff e p).mp hp).1))
              rw [hR1, hR2]; simp [hL1_gt, hL2_gt]
          · have hLR2 : ¬ T.Visible (fnF.eval h₂, h₂) (T.rightVert e) :=
              fun hv => hLR1 (hvisLR.mpr hv)
            have hL1 := T.leftVisCut_of_not_visible_right hLR1
            have hL2 := T.leftVisCut_of_not_visible_right hLR2
            have hR1_lt : (T.rightVisCut e (fnG.eval h₁) h₁).1 < (T.rightVert e).1 := by
              by_contra hge
              have heq : (T.rightVisCut e (fnG.eval h₁) h₁).1 = (T.rightVert e).1 :=
                le_antisymm ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh1 hout1.2).1).2.1
                  (not_lt.mp hge)
              by_cases hRL1 : T.Visible (fnG.eval h₁, h₁) (T.leftVert e)
              · exact hfvR1 ((T.fullyVisible_iff _ _).mpr fun p hp =>
                  (T.rightVisCut_spec hh1 hout1.2).2.2.1 hRL1 p hp
                    (heq ▸ ((T.mem_edgeSeg_iff e p).mp hp).2.1))
              · have hR1' := T.rightVisCut_of_not_visible_left hRL1
                linarith [T.leftVert_x_lt_rightVert_x e, congrArg Prod.fst hR1']
            have hR2_lt : (T.rightVisCut e (fnG.eval h₂) h₂).1 < (T.rightVert e).1 := by
              by_contra hge
              have heq : (T.rightVisCut e (fnG.eval h₂) h₂).1 = (T.rightVert e).1 :=
                le_antisymm ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh2 hout2.2).1).2.1
                  (not_lt.mp hge)
              by_cases hRL2 : T.Visible (fnG.eval h₂, h₂) (T.leftVert e)
              · exact hfvR2 ((T.fullyVisible_iff _ _).mpr fun p hp =>
                  (T.rightVisCut_spec hh2 hout2.2).2.2.1 hRL2 p hp
                    (heq ▸ ((T.mem_edgeSeg_iff e p).mp hp).2.1))
              · have hR2' := T.rightVisCut_of_not_visible_left hRL2
                linarith [T.leftVert_x_lt_rightVert_x e, congrArg Prod.fst hR2']
            rw [hL1, hL2]; simp [hR1_lt, hR2_lt]
    by_cases hc1 : (T.rightVisCut e (fnG.eval h₁) h₁).1 < (T.leftVisCut e (fnF.eval h₁) h₁).1
    · simp [hc1, hiff_cut.mp hc1]
    · simp [hc1, mt hiff_cut.mpr hc1]

private lemma refine_partialSets_const {i : ℕ} (hi1 : 1 ≤ i)
    {lo lo1 lo2 : ℝ} {hi hi1' hi2 : WithTop ℝ}
    (hlo_max : T.maxY ≤ lo) (hlo2_ge : lo1 ≤ lo2) (hhi2_le : hi2 ≤ hi1')
    (hlo_lo2 : lo ≤ lo2) (hhi2_hi : hi2 ≤ hi)
    {fnF fnG : RatFuncDeg i (i - 1)}
    (hFG : ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      T.fFuncI i h = (fnF.eval h : WithTop ℝ) ∧ T.gFuncI i h = (fnG.eval h : WithBot ℝ))
    (hFG_lt1 : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' → fnF.eval h < fnG.eval h)
    {hs1 : ℝ} (hhs1_a : lo1 < hs1) (hhs1_b : (hs1 : WithTop ℝ) < hi1')
    (hvert_ord1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
        (fnF.eval h₁ < (T.verts v).1 ↔ fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < fnG.eval h₁ ↔ (T.verts v).1 < fnG.eval h₂))
    (hno_cross1 : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
      T.gPoint (T.verts v) h ≠ (fnF.eval h : WithBot ℝ) ∧
      T.fPoint (T.verts v) h ≠ (fnG.eval h : WithTop ℝ))
    (hvert_vis1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (fnF.eval h₂ : WithBot ℝ)) ∧
        ((fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂))
    (hpeak_left_const1 : ∀ (e : Fin T.numEdges), fnF.eval hs1 < (T.leftVert e).1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
          (fnF.eval h₁ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₁ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₁, h₁) (T.verts w) ≤ segSlope (fnF.eval h₁, h₁) (T.verts v)) ↔
          (fnF.eval h₂ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₂ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₂, h₂) (T.verts w) ≤ segSlope (fnF.eval h₂, h₂) (T.verts v)))
    (hpeak_right_const1 : ∀ (e : Fin T.numEdges), (T.rightVert e).1 < fnG.eval hs1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' → ∀ v : Fin T.n,
          ((T.verts v).1 < fnG.eval h₁ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₁ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₁, h₁) (T.verts w) ≤ revSlope (fnG.eval h₁, h₁) (T.verts v)) ↔
          ((T.verts v).1 < fnG.eval h₂ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₂ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₂, h₂) (T.verts w) ≤ revSlope (fnG.eval h₂, h₂) (T.verts v)))
    (hfull_const2 : ∀ h₁ h₂ : ℝ, lo2 < h₁ → (h₁ : WithTop ℝ) < hi2 →
      lo2 < h₂ → (h₂ : WithTop ℝ) < hi2 → T.fullVisSet i h₁ = T.fullVisSet i h₂)
    (h₁ h₂ : ℝ) (h1a : lo2 < h₁) (h1b : (h₁ : WithTop ℝ) < hi2)
    (h2a : lo2 < h₂) (h2b : (h₂ : WithTop ℝ) < hi2) :
    (∀ v : Fin T.n,
      (fnF.eval h₁ < (T.verts v).1 ↔ fnF.eval h₂ < (T.verts v).1) ∧
      ((T.verts v).1 < fnG.eval h₁ ↔ (T.verts v).1 < fnG.eval h₂)) ∧
    (∀ v : Fin T.n,
      (T.gPoint (T.verts v) h₁ ≤ (fnF.eval h₁ : WithBot ℝ) ↔
        T.gPoint (T.verts v) h₂ ≤ (fnF.eval h₂ : WithBot ℝ)) ∧
      ((fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
        (fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
    T.fullVisSet i h₁ = T.fullVisSet i h₂ ∧
    T.partialLeftSet i h₁ = T.partialLeftSet i h₂ ∧
    T.partialRightSet i h₁ = T.partialRightSet i h₂ := by
  have h1a' : lo1 < h₁ := hlo2_ge.trans_lt h1a
  have h1b' : (h₁ : WithTop ℝ) < hi1' := h1b.trans_le hhi2_le
  have h2a' : lo1 < h₂ := hlo2_ge.trans_lt h2a
  have h2b' : (h₂ : WithTop ℝ) < hi1' := h2b.trans_le hhi2_le
  have hU_eq := hfull_const2 h₁ h₂ h1a h1b h2a h2b
  have ⟨hf1, hg1⟩ := hFG h₁ (hlo_lo2.trans_lt h1a) (h1b.trans_le hhi2_hi)
  have ⟨hf2, hg2⟩ := hFG h₂ (hlo_lo2.trans_lt h2a) (h2b.trans_le hhi2_hi)
  have hh1 : T.maxY < h₁ := (hlo_max.trans hlo_lo2).trans_lt h1a
  have hh2 : T.maxY < h₂ := (hlo_max.trans hlo_lo2).trans_lt h2a
  refine ⟨hvert_ord1 h₁ h₂ h1a' h1b' h2a' h2b', hvert_vis1 h₁ h₂ h1a' h1b' h2a' h2b',
    hU_eq, ?_, ?_⟩
  · ext ⟨e, S⟩
    rw [T.mem_partialLeftSet_iff, T.mem_partialLeftSet_iff]
    rw [hU_eq, hf1, hf2]
    simp only [WithTop.coe_eq_coe, exists_eq_left']
    by_cases hnotU : e ∉ T.fullVisSet i h₂
    · have hunc1 : T.uncoveredSubSeg e (fnF.eval h₁) (fnG.eval h₁) h₁ ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh1.le hf1 hg1
          (hFG_lt1 h₁ h1a' h1b') e).mpr (hU_eq ▸ hnotU)
      have hunc2 : T.uncoveredSubSeg e (fnF.eval h₂) (fnG.eval h₂) h₂ ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh2.le hf2 hg2
          (hFG_lt1 h₂ h2a' h2b') e).mpr hnotU
      have hfx1 : fnF.eval h₁ < (T.leftVert e).1 := by
        by_contra hle; apply hunc1; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hfx2 : fnF.eval h₂ < (T.leftVert e).1 := by
        by_contra hle; apply hunc2; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hfx_s : fnF.eval hs1 < (T.leftVert e).1 := by
        rw [T.leftVert_eq]
        exact (hvert_ord1 h₁ hs1 h1a' h1b' hhs1_a hhs1_b (T.leftIdx e)).1.mp
          (by rw [← T.leftVert_eq]; exact hfx1)
      have hnf1 : ¬ T.FullyVisible (T.edgeSeg e) (fnF.eval h₁, h₁) := fun hv => by
        apply hunc1; rw [T.uncoveredSubSeg_eq]
        split_ifs with hcond
        · rfl
        · dsimp only
          split_ifs with hlt
          · exfalso
            rw [T.leftVisCut_of_fullyVisible hv] at hlt
            have hgx1 : (T.rightVert e).1 < fnG.eval h₁ := not_le.mp (not_or.mp hcond).2
            have hR := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh1.le hgx1).1).1
            linarith
          · rfl
      have hnf2 : ¬ T.FullyVisible (T.edgeSeg e) (fnF.eval h₂, h₂) := fun hv => by
        apply hunc2; rw [T.uncoveredSubSeg_eq]
        split_ifs with hcond
        · rfl
        · dsimp only
          split_ifs with hlt
          · exfalso
            rw [T.leftVisCut_of_fullyVisible hv] at hlt
            have hgx2 : (T.rightVert e).1 < fnG.eval h₂ := not_le.mp (not_or.mp hcond).2
            have hR := ((T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh2.le hgx2).1).1
            linarith
          · rfl
      have ⟨hp1, he1⟩ := T.peak_left_eq_argmax_of_lt hh1 hfx1 hnf1
      have ⟨hp2, he2⟩ := T.peak_left_eq_argmax_of_lt hh2 hfx2 hnf2
      have hset_eq : T.peak e (fnF.eval h₁, h₁) = T.peak e (fnF.eval h₂, h₂) := by
        by_cases hltR1 : T.gPoint (T.rightVert e) h₁ < (fnF.eval h₁ : WithBot ℝ)
        · have hleR2 : T.gPoint (T.rightVert e) h₂ ≤ (fnF.eval h₂ : WithBot ℝ) := by
            rw [T.rightVert_eq]
            exact (hvert_vis1 h₁ h₂ h1a' h1b' h2a' h2b' (T.rightIdx e)).1.mp
              (by rw [← T.rightVert_eq]; exact hltR1.le)
          have hltR2 : T.gPoint (T.rightVert e) h₂ < (fnF.eval h₂ : WithBot ℝ) :=
            lt_of_le_of_ne hleR2
              (by rw [T.rightVert_eq]; exact (hno_cross1 h₂ h2a' h2b' (T.rightIdx e)).1)
          ext v; rw [hp1 hltR1 v, hp2 hltR2 v]
          exact hpeak_left_const1 e hfx_s h₁ h₂ h1a' h1b' h2a' h2b' v
        · have hgeR2 : (fnF.eval h₂ : WithBot ℝ) ≤ T.gPoint (T.rightVert e) h₂ := by
            by_contra hlt2
            have hle1 : T.gPoint (T.rightVert e) h₁ ≤ (fnF.eval h₁ : WithBot ℝ) := by
              rw [T.rightVert_eq]
              exact (hvert_vis1 h₁ h₂ h1a' h1b' h2a' h2b' (T.rightIdx e)).1.mpr
                (by rw [← T.rightVert_eq]; exact (not_le.mp hlt2).le)
            exact hltR1 (lt_of_le_of_ne hle1
              (by rw [T.rightVert_eq]; exact (hno_cross1 h₁ h1a' h1b' (T.rightIdx e)).1))
          rw [he1 (not_lt.mp hltR1), he2 hgeR2]
      simp [hnotU, hset_eq]
    · simp [hnotU]
  · ext ⟨e, S⟩
    rw [T.mem_partialRightSet_iff, T.mem_partialRightSet_iff]
    rw [hU_eq, hg1, hg2]
    simp only [WithBot.coe_eq_coe, exists_eq_left']
    by_cases hnotU : e ∉ T.fullVisSet i h₂
    · have hunc1 : T.uncoveredSubSeg e (fnF.eval h₁) (fnG.eval h₁) h₁ ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh1.le hf1 hg1
          (hFG_lt1 h₁ h1a' h1b') e).mpr (hU_eq ▸ hnotU)
      have hunc2 : T.uncoveredSubSeg e (fnF.eval h₂) (fnG.eval h₂) h₂ ≠ none :=
        mt (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hh2.le hf2 hg2
          (hFG_lt1 h₂ h2a' h2b') e).mpr hnotU
      have hgx1 : (T.rightVert e).1 < fnG.eval h₁ := by
        by_contra hle; apply hunc1; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hgx2 : (T.rightVert e).1 < fnG.eval h₂ := by
        by_contra hle; apply hunc2; rw [T.uncoveredSubSeg_eq]; simp [not_lt.mp hle]
      have hgx_s : (T.rightVert e).1 < fnG.eval hs1 := by
        rw [T.rightVert_eq]
        exact (hvert_ord1 h₁ hs1 h1a' h1b' hhs1_a hhs1_b (T.rightIdx e)).2.mp
          (by rw [← T.rightVert_eq]; exact hgx1)
      have hnf1 : ¬ T.FullyVisible (T.edgeSeg e) (fnG.eval h₁, h₁) := fun hv => by
        apply hunc1; rw [T.uncoveredSubSeg_eq]
        split_ifs with hcond
        · rfl
        · dsimp only
          split_ifs with hlt
          · exfalso
            rw [T.rightVisCut_of_fullyVisible hv] at hlt
            have hfx1 : fnF.eval h₁ < (T.leftVert e).1 := not_le.mp (not_or.mp hcond).1
            have hL := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh1.le hfx1).1).2.1
            linarith
          · rfl
      have hnf2 : ¬ T.FullyVisible (T.edgeSeg e) (fnG.eval h₂, h₂) := fun hv => by
        apply hunc2; rw [T.uncoveredSubSeg_eq]
        split_ifs with hcond
        · rfl
        · dsimp only
          split_ifs with hlt
          · exfalso
            rw [T.rightVisCut_of_fullyVisible hv] at hlt
            have hfx2 : fnF.eval h₂ < (T.leftVert e).1 := not_le.mp (not_or.mp hcond).1
            have hL := ((T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hh2.le hfx2).1).2.1
            linarith
          · rfl
      have ⟨hp1, he1⟩ := T.peak_right_eq_argmax_of_gt hh1 hgx1 hnf1
      have ⟨hp2, he2⟩ := T.peak_right_eq_argmax_of_gt hh2 hgx2 hnf2
      have hset_eq : T.peak e (fnG.eval h₁, h₁) = T.peak e (fnG.eval h₂, h₂) := by
        by_cases hltL1 : (fnG.eval h₁ : WithTop ℝ) < T.fPoint (T.leftVert e) h₁
        · have hleL2 : (fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h₂ := by
            rw [T.leftVert_eq]
            exact (hvert_vis1 h₁ h₂ h1a' h1b' h2a' h2b' (T.leftIdx e)).2.mp
              (by rw [← T.leftVert_eq]; exact hltL1.le)
          have hltL2 : (fnG.eval h₂ : WithTop ℝ) < T.fPoint (T.leftVert e) h₂ :=
            lt_of_le_of_ne hleL2
              (by rw [T.leftVert_eq]; exact (hno_cross1 h₂ h2a' h2b' (T.leftIdx e)).2.symm)
          ext v; rw [hp1 hltL1 v, hp2 hltL2 v]
          exact hpeak_right_const1 e hgx_s h₁ h₂ h1a' h1b' h2a' h2b' v
        · have hgeL2 : T.fPoint (T.leftVert e) h₂ ≤ (fnG.eval h₂ : WithTop ℝ) := by
            by_contra hlt2
            have hle1 : (fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h₁ := by
              rw [T.leftVert_eq]
              exact (hvert_vis1 h₁ h₂ h1a' h1b' h2a' h2b' (T.leftIdx e)).2.mpr
                (by rw [← T.leftVert_eq]; exact (not_le.mp hlt2).le)
            exact hltL1 (lt_of_le_of_ne hle1
              (by rw [T.leftVert_eq]; exact (hno_cross1 h₁ h1a' h1b' (T.leftIdx e)).2.symm))
          rw [he1 (not_lt.mp hltL1), he2 hgeL2]
      simp [hnotU, hset_eq]
    · simp [hnotU]

/-- Exactness of `refineMultiIntervalM`: given `1 ≤ i`, `2 * i ≤ k`, `T.maxY ≤ lo < optAltitude k ≤
hi`, and positive-denominator `fnF, fnG : RatFuncDeg i (i - 1)` matching `(fFuncI i, gFuncI i)` on
`(lo, hi)`, returns a subinterval `I ⊆ (lo, hi]` satisfying `T.ValidMultiInterval k i I`. -/
theorem refineMultiIntervalM_spec {k i : ℕ} (hi1 : 1 ≤ i) (hik : 2 * i ≤ k)
    {lo : ℝ} {hi : WithTop ℝ} (hlo_max : T.maxY ≤ lo)
    (hlo_star : lo < T.optAltitude k) (hstar_hi : (T.optAltitude k : WithTop ℝ) ≤ hi)
    (fnF fnG : RatFuncDeg i (i - 1)) (hposF : fnF.PosOn lo hi) (hposG : fnG.PosOn lo hi)
    (hFG : ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      T.fFuncI i h = (fnF.eval h : WithTop ℝ) ∧ T.gFuncI i h = (fnG.eval h : WithBot ℝ)) :
    let I := ⟪T.refineMultiIntervalM k i lo hi fnF fnG⟫
    lo ≤ I.lo ∧ I.hi ≤ hi ∧ T.ValidMultiInterval k i I := by
  have hk1 : 1 ≤ k := by omega
  unfold refineMultiIntervalM
  simp only [ret_bind, ret_pure]
  set parL := ⟪T.computeSptLeftM⟫
  set parR := ⟪T.computeSptRightM⟫
  set polysA := ⟪T.buildStageAPolysM fnF fnG parL parR 0 []⟫
  set rFG := ⟪polyRootsOnM (fnF.diffPoly fnG) lo hi⟫
  set evA := ⟪collectPolyRootsM lo hi polysA rFG⟫
  have ⟨_, _, hA_deg, _, hA_mem⟩ := T.buildStageAPolysM_spec hi1 fnF fnG parL parR 0 []
    (fun _ h => by simp at h)
  have ⟨_, _, hEvA_sub, hEvA_mem⟩ := collectPolyRootsM_spec lo hi i polysA hA_deg rFG
  obtain ⟨hlo1_ge, hlo1_hi1, hhi1_le, hlo1_star, hstar_hi1, hno_evA⟩ :=
    T.searchSortedEventsM_spec hk1 hlo_max hlo_star hstar_hi evA
  set lo1 := ⟪T.searchSortedEventsM k lo hi evA⟫.1
  set hi1' := ⟪T.searchSortedEventsM k lo hi evA⟫.2
  set hs1 := intervalMid lo1 hi1'
  have ⟨hhs1_a, hhs1_b⟩ := intervalMid_spec hlo1_hi1
  set peaksL := ⟪T.scanLeftPeaksAuxM (fnF.eval hs1) hs1 0 none #[]⟫
  set peaksR := ⟪T.scanRightPeaksAuxM (fnG.eval hs1) hs1 T.n le_rfl none #[]⟫
  have ⟨_, hpkL⟩ := T.scanLeftPeaksAuxM_spec (fnF.eval hs1) hs1 0 (Nat.zero_le _) none #[]
    rfl (fun _ hw => by omega) (fun _ h => by omega)
  have ⟨_, hpkR⟩ := T.scanRightPeaksAuxM_spec (fnG.eval hs1) hs1 T.n le_rfl none #[]
    (by simp) (fun w hw => by have := w.isLt; omega) (fun _ h => by omega)
  set polysB := ⟪T.buildStageBPolysM fnF fnG peaksL peaksR 0 []⟫
  set evB := ⟪collectPolyRootsM lo1 hi1' polysB []⟫
  have ⟨_, _, hB_deg, _, hB_mem⟩ := T.buildStageBPolysM_spec hi1 fnF fnG peaksL peaksR 0 []
    (fun _ h => by simp at h)
  have ⟨_, _, _, hEvB_mem⟩ := collectPolyRootsM_spec lo1 hi1' (2 * i) polysB hB_deg []
  obtain ⟨hlo2_ge, hlo2_hi2, hhi2_le, hlo2_star, hstar_hi2, hno_evB⟩ :=
    T.searchSortedEventsM_spec hk1 (hlo_max.trans hlo1_ge) hlo1_star hstar_hi1 evB
  set lo2 := ⟪T.searchSortedEventsM k lo1 hi1' evB⟫.1
  set hi2 := ⟪T.searchSortedEventsM k lo1 hi1' evB⟫.2
  have hlo_lo2 : lo ≤ lo2 := hlo1_ge.trans hlo2_ge
  have hhi2_hi : hi2 ≤ hi := hhi2_le.trans hhi1_le
  have hposF1 : fnF.PosOn lo1 hi1' := hposF.mono hlo1_ge hhi1_le
  have hposG1 : fnG.PosOn lo1 hi1' := hposG.mono hlo1_ge hhi1_le
  have hposF2 : fnF.PosOn lo2 hi2 := hposF.mono hlo_lo2 hhi2_hi
  have hposG2 : fnG.PosOn lo2 hi2 := hposG.mono hlo_lo2 hhi2_hi
  have hposF1' := (RatFuncDeg.posOn_iff fnF lo1 hi1').mp hposF1
  have hposG1' := (RatFuncDeg.posOn_iff fnG lo1 hi1').mp hposG1
  -- 1. `fnF.eval h < fnG.eval h` everywhere on `(lo1, hi1')`.
  have hFG_lt1 : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' → fnF.eval h < fnG.eval h := by
    set hw := (lo1 + T.optAltitude k) / 2
    have hwa : lo1 < hw := by dsimp [hw]; linarith
    have hwb_opt : hw < T.optAltitude k := by dsimp [hw]; linarith
    have hwb : (hw : WithTop ℝ) < hi1' := (WithTop.coe_lt_coe.mpr hwb_opt).trans_le hstar_hi1
    have hw_not_feas : ¬ T.ATCFeasible k hw := fun hf =>
      hwb_opt.not_ge ((T.atcFeasible_iff_optAltitude_le hk1 hw).mp hf)
    have hw_hh : T.maxY ≤ hw := (hlo_max.trans hlo1_ge).trans hwa.le
    have hw_lt : fnF.eval hw < fnG.eval hw := by
      by_contra hge
      have hnot_lt : ¬ fnF.eval hw < fnG.eval hw := hge
      have ⟨hfw, hgw⟩ := hFG hw (hlo1_ge.trans_lt hwa) (hwb.trans_le hhi1_le)
      have hemp : T.unseen (i + 1) hw = ∅ := by
        rw [T.unseen_eq, show i + 1 - 1 = (i - 1) + 1 by omega, T.greedyStageAux_succ (i - 1) hw]
        dsimp only
        rw [T.fFuncI_eq] at hfw; rw [T.gFuncI_eq] at hgw
        rw [hfw, hgw]
        simp only [hnot_lt, ↓reduceIte]
      have hfeas_2i : T.ATCFeasible (2 * i) hw :=
        (T.atcFeasible_even_iff_unseen_empty hi1 hw_hh).mpr hemp
      exact hw_not_feas (T.atcFeasible_mono_k hfeas_2i hik)
    have hdiff_neg_w : (fnF.diffPoly fnG).eval hw < 0 := by
      have := (RatFuncDeg.le_iff_diffPoly_nonpos hposF1 hposG1 hwa hwb).mp hw_lt.le
      have hne : (fnF.diffPoly fnG).eval hw ≠ 0 := fun h0 =>
        hw_lt.ne ((RatFuncDeg.eq_iff_diffPoly_eq_zero hposF1 hposG1 hwa hwb).mpr h0)
      exact lt_of_le_of_ne this hne
    have hno_fg : fnF.diffPoly fnG ≠ 0 → ∀ r : ℝ, (fnF.diffPoly fnG).eval r = 0 →
        lo < r → (r : WithTop ℝ) < hi → r ≤ lo1 ∨ hi1' ≤ (r : WithTop ℝ) :=
      fun hne r hr r1 r2 =>
        hno_evA r (hEvA_sub r ((polyRootsOnM_mem hne lo hi r).mpr ⟨hr, r1, r2⟩))
    intro h h1 h2
    have hsign := poly_sign_const_of_no_roots (fnF.diffPoly fnG) hlo1_ge hhi1_le hno_fg
      hwa hwb h1 h2
    have hneg_h : (fnF.diffPoly fnG).eval h < 0 := by
      have h1' : ¬ 0 ≤ (fnF.diffPoly fnG).eval h := fun hge =>
        hdiff_neg_w.not_ge (hsign.2.1.mpr hge)
      exact not_le.mp h1'
    have hle_h := (RatFuncDeg.le_iff_diffPoly_nonpos hposF1 hposG1 h1 h2).mpr hneg_h.le
    have hne_h : fnF.eval h ≠ fnG.eval h := fun heq =>
      hneg_h.ne ((RatFuncDeg.eq_iff_diffPoly_eq_zero hposF1 hposG1 h1 h2).mp heq)
    exact lt_of_le_of_ne hle_h hne_h
  -- 2. Constant vertex ordering on `(lo1, hi1')`.
  have hvert_ord1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' →
      ∀ m : Fin T.n, (fnF.eval h₁ < (T.verts m).1 ↔ fnF.eval h₂ < (T.verts m).1) ∧
        ((T.verts m).1 < fnG.eval h₁ ↔ (T.verts m).1 < fnG.eval h₂) := by
    intro h₁ h₂ h1a h1b h2a h2b m
    have hnoF : T.vertCrossPoly fnF m ≠ 0 → ∀ r : ℝ, (T.vertCrossPoly fnF m).eval r = 0 →
        lo < r → (r : WithTop ℝ) < hi → r ≤ lo1 ∨ hi1' ≤ (r : WithTop ℝ) :=
      fun hne r hr r1 r2 =>
        hno_evA r (hEvA_mem _ (hA_mem m (Nat.zero_le _)).1 hne r hr r1 r2)
    have hnoG : T.vertCrossPoly fnG m ≠ 0 → ∀ r : ℝ, (T.vertCrossPoly fnG m).eval r = 0 →
        lo < r → (r : WithTop ℝ) < hi → r ≤ lo1 ∨ hi1' ≤ (r : WithTop ℝ) :=
      fun hne r hr r1 r2 =>
        hno_evA r (hEvA_mem _ (hA_mem m (Nat.zero_le _)).2.1 hne r hr r1 r2)
    have hsF := poly_sign_const_of_no_roots (T.vertCrossPoly fnF m) hlo1_ge hhi1_le hnoF
      h1a h1b h2a h2b
    have hsG := poly_sign_const_of_no_roots (T.vertCrossPoly fnG m) hlo1_ge hhi1_le hnoG
      h1a h1b h2a h2b
    have hF1 : fnF.eval h₁ < (T.verts m).1 ↔ ¬ 0 ≤ (T.vertCrossPoly fnF m).eval h₁ := by
      rw [T.vertCrossPoly_eval_eq fnF m (hposF1' h₁ h1a h1b),
        mul_nonneg_iff_of_pos_left (hposF1' h₁ h1a h1b)]; constructor <;> intro h <;> linarith
    have hF2 : fnF.eval h₂ < (T.verts m).1 ↔ ¬ 0 ≤ (T.vertCrossPoly fnF m).eval h₂ := by
      rw [T.vertCrossPoly_eval_eq fnF m (hposF1' h₂ h2a h2b),
        mul_nonneg_iff_of_pos_left (hposF1' h₂ h2a h2b)]; constructor <;> intro h <;> linarith
    have hG1 : (T.verts m).1 < fnG.eval h₁ ↔ 0 < (T.vertCrossPoly fnG m).eval h₁ := by
      rw [T.vertCrossPoly_eval_eq fnG m (hposG1' h₁ h1a h1b),
        mul_pos_iff_of_pos_left (hposG1' h₁ h1a h1b)]; constructor <;> intro h <;> linarith
    have hG2 : (T.verts m).1 < fnG.eval h₂ ↔ 0 < (T.vertCrossPoly fnG m).eval h₂ := by
      rw [T.vertCrossPoly_eval_eq fnG m (hposG1' h₂ h2a h2b),
        mul_pos_iff_of_pos_left (hposG1' h₂ h2a h2b)]; constructor <;> intro h <;> linarith
    exact ⟨by rw [hF1, hF2, hsF.2.1], by rw [hG1, hG2, hsG.1]⟩
  -- 3. Strict non-crossing of `fnF` with `gPoint v` and `fnG` with `fPoint v` on `(lo1, hi1')`.
  have hno_cross1 : ∀ h : ℝ, lo1 < h → (h : WithTop ℝ) < hi1' →
      ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (fnF.eval h : WithBot ℝ) ∧
        T.fPoint (T.verts m) h ≠ (fnG.eval h : WithTop ℝ) := by
    intro h h1 h2 m
    have hh : T.maxY ≤ h := (hlo_max.trans hlo1_ge).trans h1.le
    constructor
    · by_cases hm : 0 < m.val
      · by_cases hy : (T.verts m).2 < (T.verts (T.sptLeftParent m hm)).2
        · rw [T.gPoint_vert_eq_rayHitX_sptLeft hm hh hy]
          intro heq
          have heq' : rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) h = fnF.eval h :=
            WithBot.coe_injective heq
          set p := T.sptLeftParent m hm
          have hpar : parL m = p := T.computeSptLeftM_correct m hm
          set P := T.sptCrossPoly fnF m p
          have hP_ne : P ≠ 0 := by
            intro hP0
            set ha := (lo1 + h) / 2
            have ha1 : lo1 < ha := by dsimp [ha]; linarith
            have ha_lt_h : ha < h := by dsimp [ha]; linarith
            have ha2 : (ha : WithTop ℝ) < hi1' := (WithTop.coe_lt_coe.mpr ha_lt_h).trans h2
            have hza : P.eval ha = 0 := by rw [hP0]; simp
            rw [T.sptCrossPoly_eval_eq fnF m p (hposF1' ha ha1 ha2) hy] at hza
            have ha_eq : rayHitX (T.verts m) (T.verts p) ha = fnF.eval ha := by
              have hpos_f : 0 < ((T.verts p).2 - (T.verts m).2) * fnF.den.eval ha :=
                mul_pos (sub_pos.mpr hy) (hposF1' ha ha1 ha2)
              have := (mul_eq_zero.mp hza).resolve_left hpos_f.ne'
              linarith
            have hfn_le : fnF.eval ha ≤ fnF.eval h := by
              have hm' := T.fFuncI_mono i ((hlo_max.trans hlo1_ge).trans ha1.le) ha_lt_h.le
              rw [(hFG ha (hlo1_ge.trans_lt ha1) (ha2.trans_le hhi1_le)).1,
                (hFG h (hlo1_ge.trans_lt h1) (h2.trans_le hhi1_le)).1,
                WithTop.coe_le_coe] at hm'
              exact hm'
            have hray_gt : rayHitX (T.verts m) (T.verts p) h <
                rayHitX (T.verts m) (T.verts p) ha := by
              rw [rayHitX_eq, rayHitX_eq]
              have hdx : (T.verts p).1 < (T.verts m).1 :=
                T.strictMono_x (T.sptLeftParent_lt m hm)
              have hdy : 0 < (T.verts p).2 - (T.verts m).2 := sub_pos.mpr hy
              have h1' : (h - (T.verts m).2) * ((T.verts p).1 - (T.verts m).1) <
                  (ha - (T.verts m).2) * ((T.verts p).1 - (T.verts m).1) := by nlinarith
              linarith [div_lt_div_of_pos_right h1' hdy]
            linarith
          have hP_zero : P.eval h = 0 := by
            rw [T.sptCrossPoly_eval_eq fnF m p (hposF1' h h1 h2) hy, heq', sub_self, mul_zero]
          have hP_in : P ∈ polysA := by
            have := (hA_mem m (Nat.zero_le _)).2.2.1 hm (hpar.symm ▸ hy)
            rwa [hpar] at this
          have hmem_ev :=
            hEvA_mem P hP_in hP_ne h hP_zero (hlo1_ge.trans_lt h1) (h2.trans_le hhi1_le)
          rcases hno_evA h hmem_ev with hle | hge
          · exact h1.not_ge hle
          · exact h2.not_ge hge
        · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hy)]; simp
      · have hm0 : T.verts m = T.firstVert := by
          rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp; omega)
        rw [hm0, T.gPoint_firstVert_eq_bot]; simp
    · by_cases hm : m.val + 1 < T.n
      · by_cases hy : (T.verts m).2 < (T.verts (T.sptRightParent m hm)).2
        · rw [T.fPoint_vert_eq_rayHitX_sptRight hm hh hy]
          intro heq
          have heq' : rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) h = fnG.eval h :=
            WithTop.coe_injective heq
          set p := T.sptRightParent m hm
          have hpar : parR m = p := T.computeSptRightM_correct m hm
          set P := T.sptCrossPoly fnG m p
          have hP_ne : P ≠ 0 := by
            intro hP0
            set ha := (lo1 + h) / 2
            have ha1 : lo1 < ha := by dsimp [ha]; linarith
            have ha_lt_h : ha < h := by dsimp [ha]; linarith
            have ha2 : (ha : WithTop ℝ) < hi1' := (WithTop.coe_lt_coe.mpr ha_lt_h).trans h2
            have hza : P.eval ha = 0 := by rw [hP0]; simp
            rw [T.sptCrossPoly_eval_eq fnG m p (hposG1' ha ha1 ha2) hy] at hza
            have ha_eq : rayHitX (T.verts m) (T.verts p) ha = fnG.eval ha := by
              have hpos_g : 0 < ((T.verts p).2 - (T.verts m).2) * fnG.den.eval ha :=
                mul_pos (sub_pos.mpr hy) (hposG1' ha ha1 ha2)
              have := (mul_eq_zero.mp hza).resolve_left hpos_g.ne'
              linarith
            have hfn_ge : fnG.eval h ≤ fnG.eval ha := by
              have hm' := T.gFuncI_anti i ((hlo_max.trans hlo1_ge).trans ha1.le) ha_lt_h.le
              rw [(hFG ha (hlo1_ge.trans_lt ha1) (ha2.trans_le hhi1_le)).2,
                (hFG h (hlo1_ge.trans_lt h1) (h2.trans_le hhi1_le)).2,
                WithBot.coe_le_coe] at hm'
              exact hm'
            have hray_lt : rayHitX (T.verts m) (T.verts p) ha <
                rayHitX (T.verts m) (T.verts p) h := by
              rw [rayHitX_eq, rayHitX_eq]
              have hdx : (T.verts m).1 < (T.verts p).1 :=
                T.strictMono_x (T.sptRightParent_gt m hm)
              have hdy : 0 < (T.verts p).2 - (T.verts m).2 := sub_pos.mpr hy
              have h1' : (ha - (T.verts m).2) * ((T.verts p).1 - (T.verts m).1) <
                  (h - (T.verts m).2) * ((T.verts p).1 - (T.verts m).1) := by nlinarith
              linarith [div_lt_div_of_pos_right h1' hdy]
            linarith
          have hP_zero : P.eval h = 0 := by
            rw [T.sptCrossPoly_eval_eq fnG m p (hposG1' h h1 h2) hy, heq', sub_self, mul_zero]
          have hP_in : P ∈ polysA := by
            have := (hA_mem m (Nat.zero_le _)).2.2.2 hm (hpar.symm ▸ hy)
            rwa [hpar] at this
          have hmem_ev :=
            hEvA_mem P hP_in hP_ne h hP_zero (hlo1_ge.trans_lt h1) (h2.trans_le hhi1_le)
          rcases hno_evA h hmem_ev with hle | hge
          · exact h1.not_ge hle
          · exact h2.not_ge hge
        · rw [T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hy)]; simp
      · have hmN : T.verts m = T.lastVert := by
          rw [T.lastVert_eq]; congr 1; exact Fin.ext (by have := m.isLt; simp; omega)
        rw [hmN, T.fPoint_lastVert_eq_top]; simp
  -- 4. Constant vertex visibility inequalities on `(lo1, hi1')`.
  have hvert_vis1 : ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
      lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' →
      ∀ m : Fin T.n,
        (T.gPoint (T.verts m) h₁ ≤ (fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts m) h₂ ≤ (fnF.eval h₂ : WithBot ℝ)) ∧
        ((fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
          (fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂) := by
    intro h₁ h₂ h1a h1b h2a h2b m
    have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo1_ge).trans h1a.le
    have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo1_ge).trans h2a.le
    constructor
    · by_cases hm : 0 < m.val
      · by_cases hy : (T.verts m).2 < (T.verts (T.sptLeftParent m hm)).2
        · rw [T.gPoint_vert_eq_rayHitX_sptLeft hm hh1 hy,
            T.gPoint_vert_eq_rayHitX_sptLeft hm hh2 hy, WithBot.coe_le_coe, WithBot.coe_le_coe]
          set p := T.sptLeftParent m hm
          have hpar : parL m = p := T.computeSptLeftM_correct m hm
          have hP_in : T.sptCrossPoly fnF m p ∈ polysA := by
            have := (hA_mem m (Nat.zero_le _)).2.2.1 hm (hpar.symm ▸ hy)
            rwa [hpar] at this
          have hno : T.sptCrossPoly fnF m p ≠ 0 → ∀ r, (T.sptCrossPoly fnF m p).eval r = 0 →
              lo < r → (r : WithTop ℝ) < hi → r ≤ lo1 ∨ hi1' ≤ (r : WithTop ℝ) :=
            fun hne r hr r1 r2 => hno_evA r (hEvA_mem _ hP_in hne r hr r1 r2)
          have hs := poly_sign_const_of_no_roots (T.sptCrossPoly fnF m p) hlo1_ge hhi1_le hno
            h1a h1b h2a h2b
          have hpos1 : 0 < ((T.verts p).2 - (T.verts m).2) * fnF.den.eval h₁ :=
            mul_pos (sub_pos.mpr hy) (hposF1' h₁ h1a h1b)
          have hpos2 : 0 < ((T.verts p).2 - (T.verts m).2) * fnF.den.eval h₂ :=
            mul_pos (sub_pos.mpr hy) (hposF1' h₂ h2a h2b)
          have hi1' : rayHitX (T.verts m) (T.verts p) h₁ ≤ fnF.eval h₁ ↔
              ¬ 0 < (T.sptCrossPoly fnF m p).eval h₁ := by
            rw [T.sptCrossPoly_eval_eq fnF m p (hposF1' h₁ h1a h1b) hy,
              mul_pos_iff_of_pos_left hpos1]; constructor <;> intro h <;> linarith
          have hi2' : rayHitX (T.verts m) (T.verts p) h₂ ≤ fnF.eval h₂ ↔
              ¬ 0 < (T.sptCrossPoly fnF m p).eval h₂ := by
            rw [T.sptCrossPoly_eval_eq fnF m p (hposF1' h₂ h2a h2b) hy,
              mul_pos_iff_of_pos_left hpos2]; constructor <;> intro h <;> linarith
          rw [hi1', hi2', hs.1]
        · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hy),
            T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hy)]; simp
      · have hm0 : T.verts m = T.firstVert := by
          rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp; omega)
        rw [hm0, T.gPoint_firstVert_eq_bot, T.gPoint_firstVert_eq_bot]; simp
    · by_cases hm : m.val + 1 < T.n
      · by_cases hy : (T.verts m).2 < (T.verts (T.sptRightParent m hm)).2
        · rw [T.fPoint_vert_eq_rayHitX_sptRight hm hh1 hy,
            T.fPoint_vert_eq_rayHitX_sptRight hm hh2 hy, WithTop.coe_le_coe, WithTop.coe_le_coe]
          set p := T.sptRightParent m hm
          have hpar : parR m = p := T.computeSptRightM_correct m hm
          have hP_in : T.sptCrossPoly fnG m p ∈ polysA := by
            have := (hA_mem m (Nat.zero_le _)).2.2.2 hm (hpar.symm ▸ hy)
            rwa [hpar] at this
          have hno : T.sptCrossPoly fnG m p ≠ 0 → ∀ r, (T.sptCrossPoly fnG m p).eval r = 0 →
              lo < r → (r : WithTop ℝ) < hi → r ≤ lo1 ∨ hi1' ≤ (r : WithTop ℝ) :=
            fun hne r hr r1 r2 => hno_evA r (hEvA_mem _ hP_in hne r hr r1 r2)
          have hs := poly_sign_const_of_no_roots (T.sptCrossPoly fnG m p) hlo1_ge hhi1_le hno
            h1a h1b h2a h2b
          have hpos1 : 0 < ((T.verts p).2 - (T.verts m).2) * fnG.den.eval h₁ :=
            mul_pos (sub_pos.mpr hy) (hposG1' h₁ h1a h1b)
          have hpos2 : 0 < ((T.verts p).2 - (T.verts m).2) * fnG.den.eval h₂ :=
            mul_pos (sub_pos.mpr hy) (hposG1' h₂ h2a h2b)
          have hi1' : fnG.eval h₁ ≤ rayHitX (T.verts m) (T.verts p) h₁ ↔
              0 ≤ (T.sptCrossPoly fnG m p).eval h₁ := by
            rw [T.sptCrossPoly_eval_eq fnG m p (hposG1' h₁ h1a h1b) hy,
              mul_nonneg_iff_of_pos_left hpos1]; constructor <;> intro h <;> linarith
          have hi2' : fnG.eval h₂ ≤ rayHitX (T.verts m) (T.verts p) h₂ ↔
              0 ≤ (T.sptCrossPoly fnG m p).eval h₂ := by
            rw [T.sptCrossPoly_eval_eq fnG m p (hposG1' h₂ h2a h2b) hy,
              mul_nonneg_iff_of_pos_left hpos2]; constructor <;> intro h <;> linarith
          rw [hi1', hi2', hs.2.1]
        · rw [T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hy),
            T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hy)]; simp
      · have hmN : T.verts m = T.lastVert := by
          rw [T.lastVert_eq]; congr 1; exact Fin.ext (by have := m.isLt; simp; omega)
        rw [hmN, T.fPoint_lastVert_eq_top, T.fPoint_lastVert_eq_top]; simp
  -- 5. Unique constant left/right argmax vertices on `(lo1, hi1')`.
  have hpeak_left_const1 : ∀ (e : Fin T.numEdges), fnF.eval hs1 < (T.leftVert e).1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' →
        (∀ v : Fin T.n,
          (fnF.eval h₁ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₁ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₁, h₁) (T.verts w) ≤ segSlope (fnF.eval h₁, h₁) (T.verts v)) ↔
          (fnF.eval h₂ < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
            ∀ w : Fin T.n, fnF.eval h₂ < (T.verts w).1 → w ≤ T.leftIdx e →
              segSlope (fnF.eval h₂, h₂) (T.verts w) ≤
                segSlope (fnF.eval h₂, h₂) (T.verts v))) := by
    intro e hfx_s h₁ h₂ h1a h1b h2a h2b
    set S : Set (Fin T.n) := {w | w ≤ T.leftIdx e}
    set dom : Fin T.n → ℝ → Prop := fun w h => fnF.eval h < (T.verts w).1
    set val : Fin T.n → ℝ → ℝ := fun w h => segSlope (fnF.eval h, h) (T.verts w)
    have hdom_const : ∀ w, ∀ a b : ℝ, lo1 < a → (a : WithTop ℝ) < hi1' →
        lo1 < b → (b : WithTop ℝ) < hi1' → (dom w a ↔ dom w b) := fun w a b a1 a2 b1 b2 =>
      (hvert_ord1 a b a1 a2 b1 b2 w).1
    have hcontF : ∀ h0, lo1 < h0 → (h0 : WithTop ℝ) < hi1' → ContinuousAt fnF.eval h0 :=
      fun h0 a b => fnF.continuousAt_of_posOn hposF1 a b
    have huniq := T.unique_max_const_on_Ioo (y1 := lo1) (y1' := hi1') (S := S)
      (dom := dom) (val := val)
      (fun m _ h0 a b hdm => (hcontF h0 a b).eventually (Iio_mem_nhds hdm))
      (fun m _ h0 a b hdm => by
        have : val m = fun h => ((T.verts m).2 - h) / ((T.verts m).1 - fnF.eval h) := by
          ext h; simp [val, segSlope_eq]
        rw [this]
        exact (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub (hcontF h0 a b)) (sub_pos.mpr hdm).ne')
      (fun m _ h0 a b ⟨s, hs, _⟩ =>
        (hdom_const m (s 0) h0 (hs 0).1 (hs 0).2.1 a b).mp (hs 0).2.2.1)
      (fun h a b => by
        set F : Finset (Fin T.n) :=
          Finset.univ.filter (fun w => fnF.eval h < (T.verts w).1 ∧ w ≤ T.leftIdx e)
        have hFne : F.Nonempty := ⟨T.leftIdx e, by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hvert_ord1 hs1 h hhs1_a hhs1_b a b (T.leftIdx e)).1.mp
            (by rw [← T.leftVert_eq]; exact hfx_s), le_rfl⟩⟩
        obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmF
        exact ⟨m, hmF.2, hmF.1, fun w hwS hdw =>
          hm_max w (by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hdw, hwS⟩)⟩)
      (fun h a b m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
        by_contra hne
        have hh_gt : T.maxY < h := (hlo_max.trans hlo1_ge).trans_lt a
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq : val m₁ h = val m₂ h :=
            le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
          obtain ⟨hm2_pos, h2y, h2eq⟩ := T.tie_implies_sptLeft_event hh_gt hm₂ hd2
            (fun w hw1 hw2 => hmax2 w hw2 hw1) ⟨m₁, hlt, hd1, heq⟩
          have hg2 := T.gPoint_vert_eq_rayHitX_sptLeft hm2_pos hh_gt.le h2y
          exact (hno_cross1 h a b m₂).1 (hg2.trans (congrArg _ h2eq.symm))
        · have heq : val m₂ h = val m₁ h :=
            le_antisymm (hmax1 m₂ hm₂ hd2) (hmax2 m₁ hm₁ hd1)
          obtain ⟨hm1_pos, h1y, h1eq⟩ := T.tie_implies_sptLeft_event hh_gt hm₁ hd1
            (fun w hw1 hw2 => hmax1 w hw2 hw1) ⟨m₂, hgt, hd2, heq⟩
          have hg1 := T.gPoint_vert_eq_rayHitX_sptLeft hm1_pos hh_gt.le h1y
          exact (hno_cross1 h a b m₁).1 (hg1.trans (congrArg _ h1eq.symm)))
    intro v
    by_cases hv : v ≤ T.leftIdx e
    · have hu := huniq h₁ h₂ h1a h1b h2a h2b v hv
      simp only [dom, val, S, Set.mem_ofPred_eq] at hu
      simp only [hv, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h1', h2'⟩ := hu.mp ⟨h1, fun w hw1 hw2 => h2 w hw2 hw1⟩
        exact ⟨h1', fun w hw1 hw2 => h2' w hw2 hw1⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h1', h2'⟩ := hu.mpr ⟨h1, fun w hw1 hw2 => h2 w hw2 hw1⟩
        exact ⟨h1', fun w hw1 hw2 => h2' w hw2 hw1⟩
    · simp [hv]
  have hpeak_right_const1 : ∀ (e : Fin T.numEdges), (T.rightVert e).1 < fnG.eval hs1 →
      ∀ h₁ h₂ : ℝ, lo1 < h₁ → (h₁ : WithTop ℝ) < hi1' →
        lo1 < h₂ → (h₂ : WithTop ℝ) < hi1' →
        (∀ v : Fin T.n,
          ((T.verts v).1 < fnG.eval h₁ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₁ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₁, h₁) (T.verts w) ≤ revSlope (fnG.eval h₁, h₁) (T.verts v)) ↔
          ((T.verts v).1 < fnG.eval h₂ ∧ T.rightIdx e ≤ v ∧
            ∀ w : Fin T.n, (T.verts w).1 < fnG.eval h₂ → T.rightIdx e ≤ w →
              revSlope (fnG.eval h₂, h₂) (T.verts w) ≤
                revSlope (fnG.eval h₂, h₂) (T.verts v))) := by
    intro e hgx_s h₁ h₂ h1a h1b h2a h2b
    set S : Set (Fin T.n) := {w | T.rightIdx e ≤ w}
    set dom : Fin T.n → ℝ → Prop := fun w h => (T.verts w).1 < fnG.eval h
    set val : Fin T.n → ℝ → ℝ := fun w h => revSlope (fnG.eval h, h) (T.verts w)
    have hdom_const : ∀ w, ∀ a b : ℝ, lo1 < a → (a : WithTop ℝ) < hi1' →
        lo1 < b → (b : WithTop ℝ) < hi1' → (dom w a ↔ dom w b) := fun w a b a1 a2 b1 b2 =>
      (hvert_ord1 a b a1 a2 b1 b2 w).2
    have hcontG : ∀ h0, lo1 < h0 → (h0 : WithTop ℝ) < hi1' → ContinuousAt fnG.eval h0 :=
      fun h0 a b => fnG.continuousAt_of_posOn hposG1 a b
    have huniq := T.unique_max_const_on_Ioo (y1 := lo1) (y1' := hi1') (S := S)
      (dom := dom) (val := val)
      (fun m _ h0 a b hdm => (hcontG h0 a b).eventually (Ioi_mem_nhds hdm))
      (fun m _ h0 a b hdm => by
        have : val m = fun h => ((T.verts m).2 - h) / (fnG.eval h - (T.verts m).1) := by
          ext h; simp [val, revSlope_eq]
        rw [this]
        exact (continuousAt_const.sub continuousAt_id).div
          ((hcontG h0 a b).sub continuousAt_const) (sub_pos.mpr hdm).ne')
      (fun m _ h0 a b ⟨s, hs, _⟩ =>
        (hdom_const m (s 0) h0 (hs 0).1 (hs 0).2.1 a b).mp (hs 0).2.2.1)
      (fun h a b => by
        set F : Finset (Fin T.n) :=
          Finset.univ.filter (fun w => (T.verts w).1 < fnG.eval h ∧ T.rightIdx e ≤ w)
        have hFne : F.Nonempty := ⟨T.rightIdx e, by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hvert_ord1 hs1 h hhs1_a hhs1_b a b (T.rightIdx e)).2.mp
            (by rw [← T.rightVert_eq]; exact hgx_s), le_rfl⟩⟩
        obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmF
        exact ⟨m, hmF.2, hmF.1, fun w hwS hdw =>
          hm_max w (by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hdw, hwS⟩)⟩)
      (fun h a b m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
        by_contra hne
        have hh_gt : T.maxY < h := (hlo_max.trans hlo1_ge).trans_lt a
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq : val m₂ h = val m₁ h :=
            le_antisymm (hmax1 m₂ hm₂ hd2) (hmax2 m₁ hm₁ hd1)
          obtain ⟨hm1_lt, h1y, h1eq⟩ := T.tie_implies_sptRight_event hh_gt hm₁ hd1
            (fun w hw1 hw2 => hmax1 w hw2 hw1) ⟨m₂, hlt, hd2, heq⟩
          have hf1 := T.fPoint_vert_eq_rayHitX_sptRight hm1_lt hh_gt.le h1y
          exact (hno_cross1 h a b m₁).2 (hf1.trans (congrArg _ h1eq.symm))
        · have heq : val m₁ h = val m₂ h :=
            le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
          obtain ⟨hm2_lt, h2y, h2eq⟩ := T.tie_implies_sptRight_event hh_gt hm₂ hd2
            (fun w hw1 hw2 => hmax2 w hw2 hw1) ⟨m₁, hgt, hd1, heq⟩
          have hf2 := T.fPoint_vert_eq_rayHitX_sptRight hm2_lt hh_gt.le h2y
          exact (hno_cross1 h a b m₂).2 (hf2.trans (congrArg _ h2eq.symm)))
    intro v
    by_cases hv : T.rightIdx e ≤ v
    · have hu := huniq h₁ h₂ h1a h1b h2a h2b v hv
      simp only [dom, val, S, Set.mem_ofPred_eq] at hu
      simp only [hv, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h1', h2'⟩ := hu.mp ⟨h1, fun w hw1 hw2 => h2 w hw2 hw1⟩
        exact ⟨h1', fun w hw1 hw2 => h2' w hw2 hw1⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h1', h2'⟩ := hu.mpr ⟨h1, fun w hw1 hw2 => h2 w hw2 hw1⟩
        exact ⟨h1', fun w hw1 hw2 => h2' w hw2 hw1⟩
    · simp [hv]
  -- 6. Prove `T.fullVisSet i h`, `T.partialLeftSet i h`, `T.partialRightSet i h` are constant on
  -- `(lo2, hi2)`.
  have hfull_const2 : ∀ h₁ h₂ : ℝ, lo2 < h₁ → (h₁ : WithTop ℝ) < hi2 →
      lo2 < h₂ → (h₂ : WithTop ℝ) < hi2 → T.fullVisSet i h₁ = T.fullVisSet i h₂ :=
    T.refine_fullVisSet_const hi1 hlo_max hlo1_ge hlo2_ge hhi2_le hlo_lo2 hhi2_hi
      hposF1 hposG1 hFG hFG_lt1 hhs1_a hhs1_b hvert_ord1 hvert_vis1
      hpeak_left_const1 hpeak_right_const1 hpkL hpkR hB_mem hEvB_mem hno_evB
  refine ⟨hlo_lo2, hhi2_hi, (T.validMultiInterval_iff k i _).mpr
    ⟨hlo_max.trans hlo_lo2, hlo2_hi2, hlo2_star, hstar_hi2, hposF2, hposG2,
      fun h h1 h2 => ⟨(hFG h (hlo_lo2.trans_lt h1) (h2.trans_le hhi2_hi)).1,
        (hFG h (hlo_lo2.trans_lt h1) (h2.trans_le hhi2_hi)).2,
        hFG_lt1 h (hlo2_ge.trans_lt h1) (h2.trans_le hhi2_le)⟩,
      fun h h1 h2 => hno_cross1 h (hlo2_ge.trans_lt h1) (h2.trans_le hhi2_le),
      T.refine_partialSets_const hi1 hlo_max hlo2_ge hhi2_le hlo_lo2 hhi2_hi
        hFG hFG_lt1 hhs1_a hhs1_b hvert_ord1 hno_cross1 hvert_vis1
        hpeak_left_const1 hpeak_right_const1 hfull_const2⟩⟩

/-! ### Lemma 15: $O(n \log n)$ computation of $I_1$ -/

/-- **Lemma 15** (`lem:ATC_even.first_interval`, `main.tex:870-882`): computes the certified
stage-1 interval `I₁ : MultiInterval 1` in $O(n \log n)$ time. -/
noncomputable def computeI1M (k : ℕ) : TimeM ℕ (MultiInterval 1) := do
  let I0 ← T.computeFirstIntervalM k
  let fnF := liftAffineRat (le_refl 1) I0.lineF
  let fnG := liftAffineRat (le_refl 1) I0.lineG
  T.refineMultiIntervalM k 1 I0.lo I0.hi fnF fnG

/-- Running time of `computeI1M` (**Lemma 15**, `main.tex:871`): $O(n \log n)$ ticks. -/
theorem computeI1M_time (k : ℕ) :
    (T.computeI1M k).time ≤ 770 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold computeI1M
  simp only [time_bind]
  have h1 := T.computeFirstIntervalM_time k
  have h2 := T.refineMultiIntervalM_time k 1 le_rfl (by have := T.hn; omega)
    ⟪T.computeFirstIntervalM k⟫.lo ⟪T.computeFirstIntervalM k⟫.hi
    (liftAffineRat le_rfl ⟪T.computeFirstIntervalM k⟫.lineF)
    (liftAffineRat le_rfl ⟪T.computeFirstIntervalM k⟫.lineG)
  simp only [mul_one] at h2
  have hsum : 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
      650 * T.n * (Nat.clog 2 (2 * T.n) + 1) =
      770 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by ring
  omega

/-- Exact correctness of `computeI1M` (**Lemma 15**, `lem:ATC_even.first_interval`,
`main.tex:870-882`): for any `2 ≤ k` with `¬ T.ATCFeasible k T.maxY`, returns a certified stage-1
interval `I₁` satisfying `T.ValidMultiInterval k 1 I₁`. -/
theorem computeI1M_spec {k : ℕ} (hk : 2 ≤ k) (hnot : ¬ T.ATCFeasible k T.maxY) :
    T.ValidMultiInterval k 1 ⟪T.computeI1M k⟫ := by
  unfold computeI1M
  simp only [ret_bind]
  obtain ⟨h0_max, _, h0_star, hstar_0, _, _, hFG0⟩ :=
    T.computeFirstIntervalM_spec (by omega : 1 ≤ k) hnot
  set I0 := ⟪T.computeFirstIntervalM k⟫
  have ⟨hposF, hevF⟩ := liftAffineRat_spec (le_refl 1) I0.lineF I0.lo I0.hi
  have ⟨hposG, hevG⟩ := liftAffineRat_spec (le_refl 1) I0.lineG I0.lo I0.hi
  exact (T.refineMultiIntervalM_spec le_rfl hk h0_max h0_star hstar_0
    (liftAffineRat le_rfl I0.lineF) (liftAffineRat le_rfl I0.lineG) hposF hposG
    (fun h h1 h2 => by
      rw [T.fFuncI_one, T.gFuncI_one, hevF h, hevG h]
      exact hFG0 h h1.le h2.le)).2.2

end Terrain

end Papers.arxiv_2505_02373
