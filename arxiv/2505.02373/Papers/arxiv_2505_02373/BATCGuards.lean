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
public import Papers.arxiv_2505_02373.BATCPosChain

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Guard Optimization for Bijective Altitude Terrain Cover (Lemma 19, Theorem 4)

This file formalizes Section 4.1 of Kang–Kim–Ahn (`arXiv:2505.02373`, `main.tex:1040-1088`):

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.computeLowestVerticesM`: **Lemma 19**
  (`lem:BATC.lowest_verex_all_indices_main`, `main.tex:1044-1068`), computing the canonical lowest
  vertices $w(i, \ell)$ for all $i + 1 \le \ell \le j$ in $O(j - i)$ time via `Deque`.
- `Papers.arxiv_2505_02373.Terrain.solveBATCGuardsM`: **Theorem 4** (`thm:BATC_(1)_main`,
  `main.tex:1085-1087`), computing an optimal guard-minimal BATC vertex partition on a fixed
  altitude line $L(h)$ in $O(n)$ time.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeLowestVerticesM_spec`, `computeLowestVerticesM_time`:
  exactness (`IsSubchainLowestVert`) and linear $O(j - i)$ time bound for **Lemma 19**.
- `Papers.arxiv_2505_02373.Terrain.solveBATCGuardsM_spec`, `solveBATCGuardsM_time`:
  optimality (`IsOptimalBATCGuards`) and linear $O(n)$ time bound for **Theorem 4**.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 19: $O(j - i)$ computation of $w(i, \ell)$ for all $i + 1 \le \ell \le j$ -/

/-- Auxiliary loop advancing `ℓ` from `cur` to `j` and collecting `(w(i, cur+1), ..., w(i, j))`
in reverse order. -/
noncomputable def computeLowestVerticesAuxM (j : ℕ) (hj : j < T.n) (cur : ℕ)
    (w : ℝ × ℝ) (d : Deque AffineLine) (acc : List (ℝ × ℝ)) : TimeM ℕ (List (ℝ × ℝ)) :=
  if h : cur < j then do
    let e : Fin T.numEdges := ⟨cur, by change cur < T.n - 1; omega⟩
    let (w', d') ← T.batcAdvanceOneEdgeM e w d
    computeLowestVerticesAuxM j hj (cur + 1) w' d' (w' :: acc)
  else pure acc
termination_by j - cur

/-- **Lemma 19** (`lem:BATC.lowest_verex_all_indices_main`, `main.tex:1044-1068`): for any vertex
indices `i < j < T.n`, computes the list `[w(i, i + 1), ..., w(i, j)]` of canonical lowest
vertices in $O(j - i)$ time. -/
noncomputable def computeLowestVerticesM (i j : ℕ) (hi : i < T.n) (hj : j < T.n) :
    TimeM ℕ (List (ℝ × ℝ)) := do
  let w0 : ℝ × ℝ := ((T.verts ⟨i, hi⟩).1, T.maxY)
  let d0 ← Deque.empty.pushBackM (constLine T.maxY)
  let rev ← T.computeLowestVerticesAuxM j hj i w0 d0 []
  listReverseM rev

/-- Running time and length bound for `computeLowestVerticesAuxM`. -/
private lemma computeLowestVerticesAuxM_time_len (j : ℕ) (hj : j < T.n) (cur : ℕ)
    (w : ℝ × ℝ) {d : Deque AffineLine} (hv : d.Valid) (acc : List (ℝ × ℝ)) :
    (T.computeLowestVerticesAuxM j hj cur w d acc).time +
      ⟪T.computeLowestVerticesAuxM j hj cur w d acc⟫.length ≤
      acc.length + d.pot + 37 * (j - cur) ∧
    ⟪T.computeLowestVerticesAuxM j hj cur w d acc⟫.length = acc.length + (j - cur) := by
  induction hrem : j - cur generalizing cur w d acc with
  | zero =>
    rw [computeLowestVerticesAuxM]; simp only [show ¬ cur < j by omega, ↓reduceDIte, time_pure,
      ret_pure]
    omega
  | succ r ih =>
    have hlt : cur < j := by omega
    rw [computeLowestVerticesAuxM]; simp only [hlt, ↓reduceDIte, time_bind, ret_bind]
    set e : Fin T.numEdges := ⟨cur, by change cur < T.n - 1; omega⟩
    have ⟨hpot, hv'⟩ := T.batcAdvanceOneEdgeM_pot e w hv
    set res := ⟪T.batcAdvanceOneEdgeM e w d⟫
    have ⟨ht, hl⟩ := ih (cur + 1) res.1 hv' (res.1 :: acc) (by omega)
    simp only [List.length_cons] at ht hl
    exact ⟨by omega, by omega⟩

/-- Running time of `computeLowestVerticesM` (**Lemma 19**, `main.tex:1045`):
at most `38 * (j - i) + 16` ticks, i.e., $O(j - i)$. -/
theorem computeLowestVerticesM_time (i j : ℕ) (hi : i < T.n) (hj : j < T.n) :
    (T.computeLowestVerticesM i j hi hj).time ≤ 38 * (j - i) + 16 := by
  unfold computeLowestVerticesM
  simp only [time_bind, listReverseM_time]
  have ⟨hv0, _⟩ := Deque.empty.pushBackM_spec (constLine T.maxY) Deque.empty_valid
  have hpot0 := Deque.empty.pushBackM_pot (constLine T.maxY)
  rw [Deque.empty_pot] at hpot0
  set d0 := ⟪Deque.empty.pushBackM (constLine T.maxY)⟫
  have ⟨ht, hl⟩ := T.computeLowestVerticesAuxM_time_len j hj i ((T.verts ⟨i, hi⟩).1, T.maxY) hv0 []
  simp only [List.length_nil, zero_add] at ht hl
  omega

/-- Exact specification of `computeLowestVerticesM` (**Lemma 19**, `main.tex:1044-1068`):
returns a list `ws` of length `j - i` such that for every `t < j - i`, `ws[t]` is the unique
canonical lowest vertex $w(i, i + 1 + t)$ of $\mathcal{E}(i, i + 1 + t) \cap \{y \ge y(T)\}$. -/
theorem computeLowestVerticesM_spec {i j : ℕ} (hi : i < T.n) (hj : j < T.n) :
    let ws := ⟪T.computeLowestVerticesM i j hi hj⟫
    ws.length = j - i ∧
    ∀ (t : ℕ) (ht : t < ws.length), T.IsSubchainLowestVert i (i + 1 + t) hi (ws[t]'ht) := by
  have hgen : ∀ (rem cur : ℕ) (hcur_ge : i ≤ cur) (hcur_le : cur ≤ j) (hrem : j - cur = rem)
      (w : ℝ × ℝ) (d : Deque AffineLine) (acc : List (ℝ × ℝ)),
      d.Valid → T.IsSubchainLowestVert i cur hi w → T.PosChainInv i cur w.1 d.toList →
      acc.length = cur - i →
      (∀ (t : ℕ) (ht : t < acc.length),
        T.IsSubchainLowestVert i (i + 1 + t) hi (acc.reverse[t]'(by simp [ht]))) →
      let out := (⟪T.computeLowestVerticesAuxM j hj cur w d acc⟫).reverse
      out.length = j - i ∧
      ∀ (t : ℕ) (ht : t < out.length), T.IsSubchainLowestVert i (i + 1 + t) hi (out[t]'ht) := by
    intro rem
    induction rem with
    | zero =>
      intro cur hge hle hrem w d acc _ _ _ hacc_len hacc_ok
      have hcur_eq : cur = j := by omega
      rw [computeLowestVerticesAuxM]
      simp only [show ¬ cur < j by omega, ↓reduceDIte, ret_pure]
      refine ⟨by simp [hacc_len, hcur_eq], fun t ht => ?_⟩
      exact hacc_ok t (by simpa using ht)
    | succ r ih =>
      intro cur hge hle hrem w d acc hv hw hinv hacc_len hacc_ok
      have hlt : cur < j := by omega
      rw [computeLowestVerticesAuxM]; simp only [hlt, ↓reduceDIte, ret_bind]
      set e : Fin T.numEdges := ⟨cur, by change cur < T.n - 1; omega⟩
      have ⟨hv', hw', hinv'⟩ := T.batcAdvanceOneEdgeM_spec hi e hge hv hw hinv
      set res := ⟪T.batcAdvanceOneEdgeM e w d⟫
      apply ih (cur + 1) (by omega) (by omega) (by omega) res.1 res.2 (res.1 :: acc) hv' hw' hinv'
        (by simp [hacc_len]; omega)
      intro t ht
      simp only [List.length_cons] at ht
      have hrev_cons : (res.1 :: acc).reverse = acc.reverse ++ [res.1] := by simp
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with heq | hlt_t
      · have hidx : (res.1 :: acc).reverse[t]'(by simp; omega) = res.1 := by
          simp [hrev_cons, List.getElem_append_right, heq]
        rw [hidx, show i + 1 + t = cur + 1 by omega]; exact hw'
      · have hidx : (res.1 :: acc).reverse[t]'(by simp; omega) =
            acc.reverse[t]'(by simp [hlt_t]) := by
          simp [hrev_cons, List.getElem_append_left, hlt_t]
        rw [hidx]; exact hacc_ok t hlt_t
  unfold computeLowestVerticesM
  simp only [ret_bind, listReverseM_ret]
  let w0 : ℝ × ℝ := ((T.verts ⟨i, hi⟩).1, T.maxY)
  have ⟨hv0, hl0⟩ := Deque.empty.pushBackM_spec (constLine T.maxY) Deque.empty_valid
  set d0 := ⟪Deque.empty.pushBackM (constLine T.maxY)⟫
  have hw0 : T.IsSubchainLowestVert i i hi w0 :=
    (T.isSubchainLowestVert_iff i i hi w0).mpr
      ⟨le_rfl, le_rfl, (T.mem_subchainRegion_iff i i w0).mpr fun _ h1 h2 => by omega,
        fun p hp1 _ => ⟨hp1, fun _ hp2 => hp2⟩⟩
  have hinv0 : T.PosChainInv i i w0.1 d0.toList := by
    have hlist0 : d0.toList = [constLine T.maxY] := by rw [hl0, Deque.empty_toList]; rfl
    rw [hlist0]; exact T.posChainInv_init _ _
  rcases le_or_gt i j with hij | hji
  · exact hgen (j - i) i le_rfl hij rfl w0 d0 [] hv0 hw0 hinv0 (by simp)
      (fun _ ht => by simp at ht)
  · unfold computeLowestVerticesAuxM
    simp only [show ¬ i < j by omega, ↓reduceDIte, ret_pure, List.reverse_nil, List.length_nil]
    exact ⟨by omega, fun _ ht => by simp at ht⟩

/-- Existence of the canonical lowest vertex $w(i, j)$ for every `i ≤ j < T.n`. -/
theorem exists_isSubchainLowestVert {i j : ℕ} (hi : i < T.n) (hj : j < T.n) (hij : i ≤ j) :
    ∃ w : ℝ × ℝ, T.IsSubchainLowestVert i j hi w := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨((T.verts ⟨i, hi⟩).1, T.maxY),
      (T.isSubchainLowestVert_iff i i hi _).mpr
        ⟨le_rfl, le_rfl, (T.mem_subchainRegion_iff i i _).mpr fun _ h1 h2 => by omega,
          fun p hp1 _ => ⟨hp1, fun _ hp2 => hp2⟩⟩⟩
  · have ⟨hlen, hspec⟩ := T.computeLowestVerticesM_spec hi hj
    refine ⟨⟪T.computeLowestVerticesM i j hi hj⟫[j - i - 1]'(by omega), ?_⟩
    have h1 := hspec (j - i - 1) (by omega)
    rwa [show i + 1 + (j - i - 1) = j by omega] at h1

/-! ### Theorem 4: $O(n)$-time guard-minimization algorithm for BATC case (1) -/

/-- Advance one greedy guard from starting vertex `i` on altitude line `L(h)` (`h ≥ T.maxY`),
returning `(j, xGuard)` where `j = T.batcMaxReach ⟨i, hi⟩ h` and `(xGuard, h) ∈ E(i, j)`. -/
noncomputable def batcGreedyStepAuxM (h : ℝ) (cur : ℕ) (w : ℝ × ℝ) (d : Deque AffineLine) :
    TimeM ℕ (Fin T.n × ℝ) :=
  if hcur : cur < T.numEdges then do
    let e : Fin T.numEdges := ⟨cur, hcur⟩
    let (w', d') ← T.batcAdvanceOneEdgeM e w d
    if w'.2 ≤ h then
      batcGreedyStepAuxM h (cur + 1) w' d'
    else
      pure (⟨cur, by change cur < T.n - 1 at hcur; omega⟩, w.1)
  else
    pure (⟨T.n - 1, by have := T.hn; omega⟩, w.1)
termination_by T.numEdges - cur

/-- Greedy left-to-right loop constructing the list of `(rightEnd, guardX)` pairs from vertex `i`
to vertex `n - 1` on $L(h)$. -/
noncomputable def solveBATCGuardsLoopM (h yMax : ℝ) (i : ℕ) (hi : i < T.n)
    (acc : List (Fin T.n × ℝ)) : TimeM ℕ (List (Fin T.n × ℝ)) :=
  if _hlt : i + 1 < T.n then do
    let w0 : ℝ × ℝ := ((T.verts ⟨i, hi⟩).1, yMax)
    let d0 ← Deque.empty.pushBackM (constLine yMax)
    let (nxt, gx) ← T.batcGreedyStepAuxM h i w0 d0
    if _hprog : i < nxt.val then
      solveBATCGuardsLoopM h yMax nxt.val nxt.isLt ((nxt, gx) :: acc)
    else
      pure ((nxt, gx) :: acc)
  else pure acc
termination_by T.n - 1 - i

/-- **Theorem 4** (`thm:BATC_(1)_main`, `main.tex:1085-1087`): given a terrain `T` and altitude
`h ≥ T.maxY`, computes in $O(n)$ time an optimal guard-minimal vertex partition of `T` on $L(h)$,
returned as the ordered list of `(rightVertexIdx, guardX)` pairs `(j_1, x_1), ..., (j_k, x_k)`. -/
noncomputable def solveBATCGuardsM (h : ℝ) : TimeM ℕ (List (Fin T.n × ℝ)) := do
  let yMax ← T.computeMaxYM
  let rev ← T.solveBATCGuardsLoopM h yMax 0 (by have := T.hn; omega) []
  listReverseM rev

/-- Combined correctness and linear time bound for `batcGreedyStepAuxM`. -/
private lemma batcGreedyStepAuxM_spec {i : ℕ} (hi : i < T.n) {h : ℝ} (hh : T.maxY ≤ h) :
    ∀ (rem cur : ℕ), i ≤ cur → cur ≤ T.numEdges → T.numEdges - cur = rem →
      ∀ (w : ℝ × ℝ) (d : Deque AffineLine),
      d.Valid → w.2 ≤ h → T.IsSubchainLowestVert i cur hi w → T.PosChainInv i cur w.1 d.toList →
      let res := ⟪T.batcGreedyStepAuxM h cur w d⟫
      res.1 = T.batcMaxReach ⟨i, hi⟩ h ∧
      (T.verts ⟨i, hi⟩).1 ≤ res.2 ∧ res.2 ≤ (T.verts res.1).1 ∧
      (res.2, h) ∈ T.subchainRegion i res.1.val ∧
      (T.batcGreedyStepAuxM h cur w d).time ≤ d.pot + 36 * (res.1.val - cur + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro cur hge hle hrem w d _ hwh hw _
    obtain ⟨_, hw_x, hw_mem, _⟩ := (T.isSubchainLowestVert_iff i cur hi w).mp hw
    have hcur_eq : cur = T.numEdges := by omega
    rw [batcGreedyStepAuxM]; simp only [show ¬ cur < T.numEdges by omega, ↓reduceDIte, ret_pure,
      time_pure]
    have hlast : (⟨T.n - 1, by have := T.hn; omega⟩ : Fin T.n) = T.batcMaxReach ⟨i, hi⟩ h := by
      apply le_antisymm
      · exact (T.batcMaxReach_spec ⟨i, hi⟩ h).2.2 ⟨T.n - 1, by have := T.hn; omega⟩
          (by change i ≤ T.n - 1; omega)
          ⟨w.1, T.mem_subchainRegion_of_y_le (by rwa [hcur_eq] at hw_mem) hwh⟩
      · change (T.batcMaxReach ⟨i, hi⟩ h).val ≤ T.n - 1
        have := (T.batcMaxReach ⟨i, hi⟩ h).isLt; omega
    refine ⟨hlast, hw_x, ?_, T.mem_subchainRegion_of_y_le (by rwa [hcur_eq] at hw_mem) hwh,
      by omega⟩
    exact T.isSubchainLowestVert_x_le (i := i) (j := T.n - 1) (by have := T.hn; omega) (by omega)
      (by rwa [hcur_eq] at hw)
  | succ r ih =>
    intro cur hge hle hrem w d hv hwh hw hinv
    obtain ⟨_, hw_x, hw_mem, _⟩ := (T.isSubchainLowestVert_iff i cur hi w).mp hw
    have hcur_lt : cur < T.numEdges := by omega
    rw [batcGreedyStepAuxM]; simp only [hcur_lt, ↓reduceDIte, ret_bind, time_bind]
    set e : Fin T.numEdges := ⟨cur, hcur_lt⟩
    have ⟨hpot, hv'⟩ := T.batcAdvanceOneEdgeM_pot e w hv
    have ⟨_, hw', hinv'⟩ := T.batcAdvanceOneEdgeM_spec hi e hge hv hw hinv
    set step := ⟪T.batcAdvanceOneEdgeM e w d⟫
    obtain ⟨_, _, hw'_mem, _⟩ := (T.isSubchainLowestVert_iff i (cur + 1) hi step.1).mp hw'
    by_cases hfeas : step.1.2 ≤ h
    · simp only [hfeas, ↓reduceIte]
      have ⟨hreach, hx1, hx2, hmem, ht⟩ :=
        ih (cur + 1) (by omega) (by omega) (by omega) step.1 step.2 hv' hfeas hw' hinv'
      have hge_cur1 : cur + 1 ≤ ⟪T.batcGreedyStepAuxM h (cur + 1) step.1 step.2⟫.1.val := by
        rw [hreach]
        have := (T.batcMaxReach_spec ⟨i, hi⟩ h).2.2 ⟨cur +
          1, by change cur < T.n - 1 at hcur_lt; omega⟩
          (by change i ≤ cur + 1; omega)
          ⟨step.1.1, T.mem_subchainRegion_of_y_le hw'_mem hfeas⟩
        exact this
      exact ⟨hreach, hx1, hx2, hmem, by omega⟩
    · simp only [hfeas, ↓reduceIte, ret_pure, time_pure]
      have hreach : (⟨cur, by change cur < T.n - 1 at hcur_lt; omega⟩ : Fin T.n) =
          T.batcMaxReach ⟨i, hi⟩ h := by
        apply le_antisymm
        · exact (T.batcMaxReach_spec ⟨i, hi⟩ h).2.2 _ hge
            ⟨w.1, T.mem_subchainRegion_of_y_le hw_mem hwh⟩
        · by_contra hgt; push Not at hgt
          have ⟨_, ⟨x, hx⟩, _⟩ := T.batcMaxReach_spec ⟨i, hi⟩ h
          have hsub : (x, h) ∈ T.subchainRegion i (cur + 1) :=
            T.subchainRegion_mono le_rfl hgt hx
          exact hfeas ((T.exists_mem_subchainRegion_iff_lowestVert_y_le hw' hh).mp ⟨x, hsub⟩)
      exact ⟨hreach, hw_x,
        T.isSubchainLowestVert_x_le (by change cur < T.n - 1 at hcur_lt; omega) hge hw,
        T.mem_subchainRegion_of_y_le hw_mem hwh, by omega⟩

/-- Running time of `solveBATCGuardsM` (**Theorem 4**, `main.tex:1085-1087`):
at most `90 * T.n` ticks, i.e., $O(n)$ time for every `h ≥ T.maxY`. -/
theorem solveBATCGuardsM_time {h : ℝ} (hh : T.maxY ≤ h) :
    (T.solveBATCGuardsM h).time ≤ 90 * T.n := by
  have hloop_t : ∀ (rem i : ℕ) (hi : i < T.n) (hrem : T.n - 1 - i = rem)
      (acc : List (Fin T.n × ℝ)),
      (T.solveBATCGuardsLoopM h T.maxY i hi acc).time ≤ 88 * (T.n - 1 - i) ∧
      ⟪T.solveBATCGuardsLoopM h T.maxY i hi acc⟫.length ≤ acc.length + (T.n - 1 - i) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro i hi hrem acc
      rw [solveBATCGuardsLoopM]
      by_cases hlt : i + 1 < T.n
      · simp only [hlt, ↓reduceDIte, time_bind, ret_bind]
        let w0 : ℝ × ℝ := ((T.verts ⟨i, hi⟩).1, T.maxY)
        have ⟨hv0, hl0⟩ := Deque.empty.pushBackM_spec (constLine T.maxY) Deque.empty_valid
        have hpot0 := Deque.empty.pushBackM_pot (constLine T.maxY)
        rw [Deque.empty_pot] at hpot0
        set d0 := ⟪Deque.empty.pushBackM (constLine T.maxY)⟫
        have hw0 : T.IsSubchainLowestVert i i hi w0 :=
          (T.isSubchainLowestVert_iff i i hi w0).mpr
            ⟨le_rfl, le_rfl, (T.mem_subchainRegion_iff i i w0).mpr fun _ h1 h2 => by omega,
              fun p hp1 _ => ⟨hp1, fun _ hp2 => hp2⟩⟩
        have hinv0 : T.PosChainInv i i w0.1 d0.toList := by
          have hlist0 : d0.toList = [constLine T.maxY] := by rw [hl0, Deque.empty_toList]; rfl
          rw [hlist0]; exact T.posChainInv_init _ _
        have ⟨hreach, _, _, _, hstep_t⟩ := T.batcGreedyStepAuxM_spec hi hh (T.numEdges - i) i le_rfl
          (by change i ≤ T.n - 1; omega) rfl w0 d0 hv0 hh hw0 hinv0
        set res := ⟪T.batcGreedyStepAuxM h i w0 d0⟫
        have hprog : i < res.1.val := by
          rw [hreach]; exact T.batcMaxReach_gt_of_lt (i := ⟨i, hi⟩) hh hlt
        simp only [hprog, ↓reduceDIte]
        have ⟨ht_rec, hl_rec⟩ := ih (T.n - 1 - res.1.val) (by omega) res.1.val res.1.isLt rfl
          ((res.1, res.2) :: acc)
        have hres_le : res.1.val ≤ T.n - 1 := by have := res.1.isLt; omega
        simp only [List.length_cons] at hl_rec
        have hpot0' : (Deque.empty.pushBackM (constLine T.maxY)).time + d0.pot ≤ 16 := hpot0
        change (Deque.empty.pushBackM (constLine T.maxY)).time +
            ((T.batcGreedyStepAuxM h i w0 d0).time +
              (T.solveBATCGuardsLoopM h T.maxY res.1.val res.1.isLt
                ((res.1, res.2) :: acc)).time) ≤ 88 * (T.n - 1 - i) ∧
          ⟪T.solveBATCGuardsLoopM h T.maxY res.1.val res.1.isLt ((res.1, res.2) :: acc)⟫.length ≤
            acc.length + (T.n - 1 - i)
        exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceDIte, time_pure, ret_pure]
        omega
  unfold solveBATCGuardsM
  simp only [time_bind, listReverseM_time]
  have hmax_ret := T.computeMaxYM_ret
  have hmax_t := T.computeMaxYM_time
  rw [hmax_ret]
  have ⟨ht, hl⟩ := hloop_t (T.n - 1) 0 (by have := T.hn; omega) (by omega) []
  simp only [List.length_nil, zero_add] at hl
  have := T.hn
  omega

/-- Exact optimality specification of `solveBATCGuardsM` (**Theorem 4**, `main.tex:1085-1087`):
for every altitude `h ≥ T.maxY`, `solveBATCGuardsM h` returns a list `out` of length `k` defining an
explicit optimal vertex partition `P : T.BATCPartition k h` satisfying
`T.IsOptimalBATCGuards h k P` and `P.IsVertexPartition`, whose splits and guards match `out`. -/
theorem solveBATCGuardsM_spec {h : ℝ} (hh : T.maxY ≤ h) :
    let out := ⟪T.solveBATCGuardsM h⟫
    ∃ P : T.BATCPartition out.length h,
      T.IsOptimalBATCGuards h out.length P ∧ P.IsVertexPartition ∧
      (∀ r : Fin out.length, P.splits r.succ = (T.verts (out[r.val]'r.isLt).1).1) ∧
      (∀ r : Fin out.length, P.guards r = ((out[r.val]'r.isLt).2, h)) := by
  have hloop_spec : ∀ (rem cur : ℕ) (hcur : cur < T.n) (hrem : T.n - 1 - cur = rem)
      (k0 : ℕ) (acc : List (Fin T.n × ℝ)) (hacc_len : acc.length = k0),
      cur = (T.batcGreedyReach k0 h).val →
      (∀ (r : ℕ) (hr : r < k0),
        let pr := acc.reverse[r]'(by simp [hacc_len, hr])
        pr.1 = T.batcGreedyReach (r + 1) h ∧
        (T.verts (T.batcGreedyReach r h)).1 ≤ pr.2 ∧ pr.2 ≤ (T.verts pr.1).1 ∧
        (pr.2, h) ∈ T.subchainRegion (T.batcGreedyReach r h).val pr.1.val) →
      (∀ r < k0, (T.batcGreedyReach r h).val < T.n - 1) →
      let out := ⟪T.solveBATCGuardsLoopM h T.maxY cur hcur acc⟫.reverse
      (T.batcGreedyReach out.length h).val = T.n - 1 ∧
      (∀ r < out.length, (T.batcGreedyReach r h).val < T.n - 1) ∧
      ∀ (r : ℕ) (hr : r < out.length),
        let pr := out[r]'hr
        pr.1 = T.batcGreedyReach (r + 1) h ∧
        (T.verts (T.batcGreedyReach r h)).1 ≤ pr.2 ∧ pr.2 ≤ (T.verts pr.1).1 ∧
        (pr.2, h) ∈ T.subchainRegion (T.batcGreedyReach r h).val pr.1.val := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro cur hcur hrem k0 acc hacc_len hcur_eq hacc_ok hlt_prev
      by_cases hlt : cur + 1 < T.n
      · let w0 : ℝ × ℝ := ((T.verts ⟨cur, hcur⟩).1, T.maxY)
        have ⟨hv0, hl0⟩ := Deque.empty.pushBackM_spec (constLine T.maxY) Deque.empty_valid
        set d0 := ⟪Deque.empty.pushBackM (constLine T.maxY)⟫
        have hw0 : T.IsSubchainLowestVert cur cur hcur w0 :=
          (T.isSubchainLowestVert_iff cur cur hcur w0).mpr
            ⟨le_rfl, le_rfl, (T.mem_subchainRegion_iff cur cur w0).mpr fun _ h1 h2 => by omega,
              fun p hp1 _ => ⟨hp1, fun _ hp2 => hp2⟩⟩
        have hinv0 : T.PosChainInv cur cur w0.1 d0.toList := by
          have hlist0 : d0.toList = [constLine T.maxY] := by rw [hl0, Deque.empty_toList]; rfl
          rw [hlist0]; exact T.posChainInv_init _ _
        have ⟨hreach, hx1, hx2, hmem, _⟩ := T.batcGreedyStepAuxM_spec hcur hh (T.numEdges - cur)
          cur le_rfl (by change cur ≤ T.n - 1; omega) rfl w0 d0 hv0 hh hw0 hinv0
        set res := ⟪T.batcGreedyStepAuxM h cur w0 d0⟫
        have hprog : cur < res.1.val := by
          rw [hreach]; exact T.batcMaxReach_gt_of_lt (i := ⟨cur, hcur⟩) hh hlt
        have heq_loop : ⟪T.solveBATCGuardsLoopM h T.maxY cur hcur acc⟫ =
            ⟪T.solveBATCGuardsLoopM h T.maxY res.1.val res.1.isLt ((res.1, res.2) :: acc)⟫ := by
          rw [solveBATCGuardsLoopM]; simp only [hlt, ↓reduceDIte, ret_bind]
          change ⟪if _hprog : cur < res.1.val then
              T.solveBATCGuardsLoopM h T.maxY res.1.val res.1.isLt ((res.1, res.2) :: acc)
            else pure ((res.1, res.2) :: acc)⟫ = _
          simp only [hprog, ↓reduceDIte]
        dsimp only; rw [heq_loop]
        have hcur_fin : (⟨cur, hcur⟩ : Fin T.n) = T.batcGreedyReach k0 h := Fin.ext hcur_eq
        have hres_eq : res.1 = T.batcGreedyReach (k0 + 1) h := by
          rw [hreach, hcur_fin, T.batcGreedyReach_succ]
        apply ih (T.n - 1 - res.1.val) (by omega) res.1.val res.1.isLt rfl (k0 + 1)
          ((res.1, res.2) :: acc) (by simp [hacc_len]) (congrArg Fin.val hres_eq)
        · intro r hr
          have hrev_cons : ((res.1, res.2) :: acc).reverse = acc.reverse ++ [(res.1, res.2)] := by
            simp
          rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with rfl | hr_lt
          · have hidx : ((res.1, res.2) :: acc).reverse[r]'(by simp [hacc_len]) =
                (res.1, res.2) := by
              simp [hrev_cons, List.getElem_append_right, hacc_len]
            dsimp only; rw [hidx, ← hcur_fin]
            exact ⟨hres_eq, hx1, hx2, hmem⟩
          · have hidx : ((res.1, res.2) :: acc).reverse[r]'(by simp [hacc_len]; omega) =
                acc.reverse[r]'(by simp [hacc_len, hr_lt]) := by
              simp [hrev_cons, List.getElem_append_left, hacc_len, hr_lt]
            dsimp only; rw [hidx]; exact hacc_ok r hr_lt
        · intro r hr
          rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with rfl | hr_lt
          · omega
          · exact hlt_prev r hr_lt
      · have heq_loop : ⟪T.solveBATCGuardsLoopM h T.maxY cur hcur acc⟫ = acc := by
          rw [solveBATCGuardsLoopM]; simp only [hlt, ↓reduceDIte, ret_pure]
        dsimp only; rw [heq_loop]
        have hlen_rev : acc.reverse.length = k0 := by simp [hacc_len]
        refine ⟨by rw [hlen_rev]; omega, fun r hr => hlt_prev r (hlen_rev ▸ hr),
          fun r hr => hacc_ok r (hlen_rev ▸ hr)⟩
  set out := ⟪T.solveBATCGuardsLoopM h T.maxY 0 (by have := T.hn; omega) []⟫.reverse
  have hout_eq : ⟪T.solveBATCGuardsM h⟫ = out := by
    unfold solveBATCGuardsM
    simp only [ret_bind, listReverseM_ret, T.computeMaxYM_ret, out]
  dsimp only; rw [hout_eq]
  have ⟨hreach, hlt_all, hok⟩ := hloop_spec (T.n - 1) 0 (by have := T.hn; omega) (by omega) 0 []
    rfl (by rw [T.batcGreedyReach_zero]) (fun _ hr => by omega) (fun _ hr => by omega)
  let splits : Fin (out.length + 1) → ℝ := fun r => (T.verts (T.batcGreedyReach r.val h)).1
  let guards : Fin out.length → ℝ × ℝ := fun r => ((out[r.val]'r.isLt).2, h)
  have hcov : ∀ r : Fin out.length,
      T.FullyVisible (T.subchain (splits r.castSucc) (splits r.succ)) (guards r) := by
    intro r
    have ⟨hpr1, hx1, hx2, hmem⟩ := hok r.val r.isLt
    dsimp only [splits, guards, Fin.castSucc, Fin.succ]
    have hle : T.batcGreedyReach r.val h ≤ T.batcGreedyReach (r.val + 1) h :=
      T.batcGreedyReach_mono_k (Nat.le_succ _) h
    exact (T.fullyVisible_subchain_iff_mem_subchainRegion (T.batcGreedyReach r.val h).isLt
      (T.batcGreedyReach (r.val + 1) h).isLt hle hh hx1 (hpr1 ▸ hx2)).mpr (hpr1 ▸ hmem)
  let P : T.BATCPartition out.length h :=
    ⟨splits, by rw [T.xMin_eq, T.firstVert_eq]; simp [splits, T.batcGreedyReach_zero],
      by rw [T.xMax_eq, T.lastVert_eq]; dsimp only [splits,
        Fin.last]; congr 2; exact Fin.ext hreach,
      fun a b hab => T.strictMono_x.monotone (T.batcGreedyReach_mono_k hab h),
      guards, fun _ => (mem_altitudeLine_iff h _).mpr rfl, hcov⟩
  refine ⟨P, ?_, ?_, ?_, fun _ => rfl⟩
  · rw [T.isOptimalBATCGuards_iff]
    refine ⟨hh, fun k' hk' => ?_⟩
    have hreach' := (T.batcFeasible_iff_batcGreedyReach_eq k' hh).mp hk'
    by_contra hlt; push Not at hlt
    exact (hlt_all k' hlt).ne hreach'
  · rw [T.isVertexPartition_iff]; intro r; exact ⟨T.batcGreedyReach r.val h, rfl⟩
  · intro r; dsimp only [P, splits, Fin.succ]; rw [(hok r.val r.isLt).1]

end Terrain

end Papers.arxiv_2505_02373
