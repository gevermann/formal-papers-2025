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
public import Papers.arxiv_2505_02373.ATCMultiPhase1
public import Papers.arxiv_2505_02373.AmortizedDeque
public import Papers.arxiv_2505_02373.MinMaxSearch
public import Papers.arxiv_2505_02373.RatEnvelope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Guard ATC: Lemma 16, Theorem 2 (Even $k > 2$), and Theorem 3 (Odd $k \ge 3$)

This module completes Section 3 of Kang–Kim–Ahn (*"Guarding Terrains with Guards on a Line"*,
`arXiv:2505.02373`):
- **Lemma 16** (`lem:ATC_even.compute_strong_visibility_each_edge`, `main.tex:886-917`): given a
  certified stage-`(i - 1)` interval $I_{i-1}$ (`2 ≤ i ≤ k / 2`), `computeNextIntervalM` computes
  $I_i$ in $O(k \cdot \lambda_{2i-1}(n) \log n)$ time via Phase 1 (`computeStageFamiliesM`),
  divide-and-conquer rational lower/upper envelopes (`computeRatLowerEnvM`, `computeRatUpperEnvM`),
  breakpoint binary search (`searchSortedEventsM`), and stage refinement (`refineMultiIntervalM`).
- **Theorem 2** (`thm:ATC_even`, `main.tex:936-939`): for every even $k > 2$, `solveATCEvenM`
  computes an exact optimal altitude $h^*$ and a valid $k$-guard cover $G$ on $L(h^*)$ satisfying
  `T.IsOptimalATC k h* G` in $O(k^2 \lambda_{k-1}(n) \log n)$ time.
- **Theorem 3** (`thm:ATC_odd`, `main.tex:952-959`): for every odd $k \ge 3$, `solveATCOddM`
  computes an exact optimal altitude $h^*$ and a valid $k$-guard cover $G$ on $L(h^*)$ satisfying
  `T.IsOptimalATC k h* G` in $O(k^2 \lambda_{k-2}(n) \log n)$ time using `solveMonotoneMinMaxM`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.computeNextIntervalM`: **Lemma 16** iterative step
  $I_{i-1} \mapsto I_i$.
- `Papers.arxiv_2505_02373.Terrain.computeStageIntervalM`: iterative stage driver computing $I_m$.
- `Papers.arxiv_2505_02373.Terrain.solveATCEvenM`: **Theorem 2** solver for even $k > 2$.
- `Papers.arxiv_2505_02373.Terrain.solveATCOddM`: **Theorem 3** solver for odd $k \ge 3$.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeNextIntervalM_time`, `computeNextIntervalM_spec`:
  **Lemma 16** ($O(k \lambda_{2i-1}(n) \log n)$ time and exactness).
- `Papers.arxiv_2505_02373.Terrain.solveATCEvenM_time`, `solveATCEvenM_spec`:
  **Theorem 2** ($O(k^2 \lambda_{k-1}(n) \log n)$ time and exact `IsOptimalATC`).
- `Papers.arxiv_2505_02373.Terrain.solveATCOddM_time`, `solveATCOddM_spec`:
  **Theorem 3** ($O(k^2 \lambda_{k-2}(n) \log n)$ time and exact `IsOptimalATC`).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Edge-count feasibility bound and Davenport–Schinzel logarithm bound -/

/-- Placing one guard above the left endpoint of each terrain edge on $L(y(T))$ covers `T`, so
`T.numEdges ≤ k` implies `T.ATCFeasible k T.maxY`. -/
theorem atcFeasible_maxY_of_numEdges_le {k : ℕ} (hk : T.numEdges ≤ k) :
    T.ATCFeasible k T.maxY := by
  rw [T.atcFeasible_iff]
  let G : Finset (ℝ × ℝ) := Finset.univ.image (fun e : Fin T.numEdges => ((T.leftVert e).1, T.maxY))
  refine ⟨le_rfl, G, ?_, ?_, ?_⟩
  · calc G.card ≤ (Finset.univ : Finset (Fin T.numEdges)).card := Finset.card_image_le
      _ = T.numEdges := by simp
      _ ≤ k := hk
  · intro u hu
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
    exact (mem_altitudeLine_iff T.maxY _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    have hpU : p ∈ ⋃ e : Fin T.numEdges, T.edgeSeg e := T.graph_eq_iUnion_edgeSeg ▸ hp
    obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
    refine ⟨((T.leftVert e).1, T.maxY), Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (T.fullyVisible_iff _ _).mp
      (T.fullyVisible_edge_of_x_mem le_rfl le_rfl (T.leftVert_x_lt_rightVert_x e).le) p hpe

/-- For any altitude `h ≥ T.maxY`, `minGuardsAtAltitudeM h` returns at most `T.n` guards. -/
private lemma minGuardsAtAltitudeM_length_le_n {h : ℝ} (hh : T.maxY ≤ h) :
    ⟪T.minGuardsAtAltitudeM h⟫.length ≤ T.n := by
  have hfeas : T.ATCFeasible T.numEdges h :=
    T.atcFeasible_mono (T.atcFeasible_maxY_of_numEdges_le le_rfl) hh
  obtain ⟨_, G, hcard, hline, hcov⟩ := (T.atcFeasible_iff T.numEdges h).mp hfeas
  have hle := (T.minGuardsAtAltitudeM_spec hh).2.2.2 G hline hcov
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  omega

/-- If `T.maxY` is not `k`-feasible, then `k < T.numEdges` (and hence `k < T.n`). -/
theorem lt_numEdges_of_not_atcFeasible_maxY {k : ℕ} (hnot : ¬ T.ATCFeasible k T.maxY) :
    k < T.numEdges :=
  not_le.mp (fun h => hnot (T.atcFeasible_maxY_of_numEdges_le h))

private lemma clog_two_mul_ds_le {s n : ℕ} (hn : 2 ≤ n) (hs : s ≤ 2 * n) :
    Nat.clog 2 (2 * davenportSchinzel s n) ≤ 4 * Nat.clog 2 (2 * n) := by
  obtain ⟨w, hw, hlen⟩ := exists_extremal_dsSeq s n
  have hle_poly : davenportSchinzel s n ≤ n * n * (s + 1) + 1 :=
    hlen ▸ isDavenportSchinzelSeq_length_le hw
  have h2_le : 2 * davenportSchinzel s n ≤ (2 * n) ^ 4 := by
    have h1 : n * n * (s + 1) ≤ n * n * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * (n * n * (2 * n + 1) + 1) ≤ (2 * n) ^ 4 := by
      have : (2 * n) ^ 4 = 16 * n * n * n * n := by ring
      nlinarith
    omega
  refine (Nat.clog_mono_right 2 h2_le).trans ?_
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have hbase : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog one_lt_two (2 * n)
  calc (2 * n) ^ 4 ≤ (2 ^ Nat.clog 2 (2 * n)) ^ 4 := Nat.pow_le_pow_left hbase 4
    _ = 2 ^ (Nat.clog 2 (2 * n) * 4) := (pow_mul 2 _ 4).symm
    _ = 2 ^ (4 * Nat.clog 2 (2 * n)) := by rw [Nat.mul_comm]

private lemma clog_quad_le {k n : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    Nat.clog 2 ((k + 2) * (2 * n) + 2) ≤ 3 * Nat.clog 2 (2 * n) := by
  have hle : (k + 2) * (2 * n) + 2 ≤ (2 * n) ^ 3 := by
    have h1 : (k + 2) * (2 * n) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * n) ^ 3 = 8 * n * n * n := by ring
    nlinarith
  refine (Nat.clog_mono_right 2 hle).trans ?_
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have hbase : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog one_lt_two (2 * n)
  calc (2 * n) ^ 3 ≤ (2 ^ Nat.clog 2 (2 * n)) ^ 3 := Nat.pow_le_pow_left hbase 3
    _ = 2 ^ (Nat.clog 2 (2 * n) * 3) := (pow_mul 2 _ 3).symm
    _ = 2 ^ (3 * Nat.clog 2 (2 * n)) := by rw [Nat.mul_comm]

/-! ### Lemma 16: $O(k \lambda_{2i-1}(n) \log n)$ iterative stage step $I_{i-1} \to I_i$ -/

/-- **Lemma 16** (`lem:ATC_even.compute_strong_visibility_each_edge`, `main.tex:886-917`):
given `2 ≤ i` and a certified stage-`(i - 1)` interval `Iprev`, computes the stage-`i` interval
`I_i : MultiInterval i` in $O(k \lambda_{2i-1}(n) \log n)$ time. -/
noncomputable def computeNextIntervalM (k i : ℕ) (hi : 2 ≤ i)
    (Iprev : MultiInterval (i - 1)) : TimeM ℕ (MultiInterval i) := do
  let sf ← T.computeStageFamiliesM k i hi Iprev
  let envF ← computeRatLowerEnvM sf.lo sf.hi sf.famF
  let envG ← computeRatUpperEnvM sf.lo sf.hi sf.famG
  let bpsF ← listMapM (fun p => p.start) envF
  let bpsG ← listMapM (fun p => p.start) envG
  let bps ← listAppendM bpsF bpsG
  let (lo', hi') ← T.searchSortedEventsM k sf.lo sf.hi bps
  let fnF ← match envF with
    | p0 :: rest => do
        let p ← activeRatPieceAuxM p0 lo' rest
        pure p.fn
    | [] => pure (liftAffineRat (by omega) ⟨0, 0⟩)
  let fnG ← match envG with
    | p0 :: rest => do
        let p ← activeRatPieceAuxM p0 lo' rest
        pure p.fn
    | [] => pure (liftAffineRat (by omega) ⟨0, 0⟩)
  T.refineMultiIntervalM k i lo' hi' fnF fnG

/-- Running time of `computeNextIntervalM` (**Lemma 16**, `main.tex:888`):
at most `1800 * k * davenportSchinzel (2 * i - 1) T.n * (Nat.clog 2 (2 * T.n) + 1)` ticks
whenever `2 ≤ i`, `2 * i ≤ k`, and `Iprev` satisfies `T.ValidMultiInterval k (i - 1) Iprev`. -/
theorem computeNextIntervalM_time {k i : ℕ} (hi : 2 ≤ i) (hik : 2 * i ≤ k)
    {Iprev : MultiInterval (i - 1)} (hval : T.ValidMultiInterval k (i - 1) Iprev) :
    (T.computeNextIntervalM k i hi Iprev).time ≤
      1800 * k * davenportSchinzel (2 * i - 1) T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  have hk_not : ¬ T.ATCFeasible k T.maxY := by
    intro hfeas
    have h1 := (T.validMultiInterval_iff k (i - 1) Iprev).mp hval
    have hle := T.optAltitude_le_of_feasible hfeas
    linarith [h1.1, h1.2.2.1]
  have hk_lt_edges : k < T.numEdges := T.lt_numEdges_of_not_atcFeasible_maxY hk_not
  have hk_lt_n : k < T.n := hk_lt_edges.trans_le (by change T.n - 1 ≤ T.n; omega)
  have hin : i < T.n := by omega
  have hik' : 2 * (i - 1) < k := by omega
  have hs_eq : i + (i - 1) = 2 * i - 1 := by omega
  have hs_pos : 1 ≤ 2 * i - 1 := by omega
  have hn2 : 2 ≤ T.n := T.hn
  obtain ⟨_, hlo_hi, _, _, _, hneF, hneG, hlenF, hlenG, hndF, hndG, hposF, hposG, _⟩ :=
    T.computeStageFamiliesM_spec hi hik' hval
  set sf := ⟪T.computeStageFamiliesM k i hi Iprev⟫
  set envF := ⟪computeRatLowerEnvM sf.lo sf.hi sf.famF⟫
  set envG := ⟪computeRatUpperEnvM sf.lo sf.hi sf.famG⟫
  set bpsF := ⟪listMapM (fun p => p.start) envF⟫
  set bpsG := ⟪listMapM (fun p => p.start) envG⟫
  set bps := ⟪listAppendM bpsF bpsG⟫
  set lo' := ⟪T.searchSortedEventsM k sf.lo sf.hi bps⟫.1
  set hi' := ⟪T.searchSortedEventsM k sf.lo sf.hi bps⟫.2
  have hvalF := computeRatLowerEnvM_spec hlo_hi sf.famF hneF hposF hndF
  have henvF_len : envF.length ≤ davenportSchinzel (2 * i - 1) T.n := by
    have h1 := validRatLowerEnv_length_le_lambda hposF hndF hvalF
    rw [hs_eq] at h1
    exact h1.trans (davenportSchinzel_mono_right (2 * i - 1) hlenF)
  have henvG_len : envG.length ≤ davenportSchinzel (2 * i - 1) T.n := by
    have h1 := (computeRatUpperEnvM_spec hlo_hi sf.famG hneG hposG hndG).2.1
    rw [hs_eq] at h1
    exact h1.trans (davenportSchinzel_mono_right (2 * i - 1) hlenG)
  set L := davenportSchinzel (2 * i - 1) T.n
  set C := Nat.clog 2 (2 * T.n) + 1
  have hn_le_L : T.n ≤ L := le_davenportSchinzel hs_pos T.n
  have hL_pos : 2 ≤ L := hn2.trans hn_le_L
  have hC_pos : 1 ≤ C := by omega
  have hk_pos : 4 ≤ k := by omega
  have hLC_le_kLC : L * C ≤ k * L * C := by
    have : 1 * (L * C) ≤ k * (L * C) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.mul_assoc] using this
  have hL_le_kLC : L ≤ k * L * C :=
    (Nat.le_mul_of_pos_right L hC_pos).trans hLC_le_kLC
  have hiT_le : i * T.n * C ≤ k * L * C := by
    have h1 : i * T.n ≤ k * L := Nat.mul_le_mul (by omega) hn_le_L
    exact Nat.mul_le_mul_right C h1
  have h1t : (T.computeStageFamiliesM k i hi Iprev).time ≤ 700 * (k * L * C) := by
    calc (T.computeStageFamiliesM k i hi Iprev).time
        ≤ 700 * i * T.n * C := T.computeStageFamiliesM_time k i hi hin Iprev
      _ = 700 * (i * T.n * C) := by ring
      _ ≤ 700 * (k * L * C) := Nat.mul_le_mul_left 700 hiT_le
  have h2t : (computeRatLowerEnvM sf.lo sf.hi sf.famF).time ≤ 6 * (k * L * C) := by
    have ht := computeRatLowerEnvM_time (i := i) (j := i - 1) (by omega) hlo_hi sf.famF hposF hndF
    rw [hs_eq] at ht
    have hds : davenportSchinzel (2 * i - 1) sf.famF.length ≤ L :=
      davenportSchinzel_mono_right _ hlenF
    have hcl : Nat.clog 2 sf.famF.length + 1 ≤ C :=
      Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
    have hdeg : 4 * (2 * i - 1) + 6 ≤ 6 * k := by omega
    calc (computeRatLowerEnvM sf.lo sf.hi sf.famF).time
        ≤ (4 * (2 * i - 1) + 6) * davenportSchinzel (2 * i - 1) sf.famF.length *
            (Nat.clog 2 sf.famF.length + 1) := ht
      _ ≤ (6 * k) * L * C := Nat.mul_le_mul (Nat.mul_le_mul hdeg hds) hcl
      _ = 6 * (k * L * C) := by ring
  have h3t : (computeRatUpperEnvM sf.lo sf.hi sf.famG).time ≤ 6 * (k * L * C) := by
    have ht := computeRatUpperEnvM_time (i := i) (j := i - 1) (by omega) hlo_hi sf.famG hposG hndG
    rw [hs_eq] at ht
    have hds : davenportSchinzel (2 * i - 1) sf.famG.length ≤ L :=
      davenportSchinzel_mono_right _ hlenG
    have hcl : Nat.clog 2 sf.famG.length + 1 ≤ C :=
      Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
    have hdeg : 4 * (2 * i - 1) + 8 ≤ 6 * k := by omega
    calc (computeRatUpperEnvM sf.lo sf.hi sf.famG).time
        ≤ (4 * (2 * i - 1) + 8) * davenportSchinzel (2 * i - 1) sf.famG.length *
            (Nat.clog 2 sf.famG.length + 1) := ht
      _ ≤ (6 * k) * L * C := Nat.mul_le_mul (Nat.mul_le_mul hdeg hds) hcl
      _ = 6 * (k * L * C) := by ring
  have h4t : (listMapM (fun p => p.start) envF).time ≤ L := by
    rw [listMapM_time]; exact henvF_len
  have h5t : (listMapM (fun p => p.start) envG).time ≤ L := by
    rw [listMapM_time]; exact henvG_len
  have hbpsF_len : bpsF.length = envF.length := by
    dsimp [bpsF]; rw [listMapM_ret, List.length_map]
  have hbpsG_len : bpsG.length = envG.length := by
    dsimp [bpsG]; rw [listMapM_ret, List.length_map]
  have h6t : (listAppendM bpsF bpsG).time ≤ L := by
    rw [listAppendM_time, hbpsF_len]; exact henvF_len
  have hbps_len : bps.length ≤ 2 * L := by
    dsimp [bps]; rw [listAppendM_ret, List.length_append, hbpsF_len, hbpsG_len]; omega
  have hbps_clog : Nat.clog 2 bps.length ≤ 4 * Nat.clog 2 (2 * T.n) :=
    (Nat.clog_mono_right 2 hbps_len).trans (clog_two_mul_ds_le hn2 (by omega))
  have hbps_log : Nat.log 2 bps.length ≤ 4 * Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 _).trans hbps_clog
  have h7t : (T.searchSortedEventsM k sf.lo sf.hi bps).time ≤ 400 * (k * L * C) := by
    have ht := T.searchSortedEventsM_time k sf.lo sf.hi bps
    have ha : bps.length * Nat.clog 2 bps.length ≤ 8 * (L * C) := by
      calc bps.length * Nat.clog 2 bps.length ≤ (2 * L) * (4 * C) :=
            Nat.mul_le_mul hbps_len (by omega)
        _ = 8 * (L * C) := by ring
    have hb : 92 * T.n * (Nat.log 2 bps.length + 1) ≤ 368 * (L * C) := by
      calc 92 * T.n * (Nat.log 2 bps.length + 1) ≤ (92 * L) * (4 * C) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 92 hn_le_L) (by omega)
        _ = 368 * (L * C) := by ring
    have hc : 2 * bps.length + 1 ≤ 5 * (L * C) := by
      have : L ≤ L * C := Nat.le_mul_of_pos_right L hC_pos
      omega
    have hsum : 8 * (L * C) + 368 * (L * C) + 5 * (L * C) ≤ 400 * (k * L * C) := by
      calc 8 * (L * C) + 368 * (L * C) + 5 * (L * C) = 381 * (L * C) := by ring
        _ ≤ 400 * (L * C) := by omega
        _ ≤ 400 * (k * L * C) := Nat.mul_le_mul_left 400 hLC_le_kLC
    omega
  have h10t : ∀ fnF fnG : RatFuncDeg i (i - 1),
      (T.refineMultiIntervalM k i lo' hi' fnF fnG).time ≤ 650 * (k * L * C) := fun fnF fnG => by
    calc (T.refineMultiIntervalM k i lo' hi' fnF fnG).time
        ≤ 650 * i * T.n * C := T.refineMultiIntervalM_time k i (by omega) hin lo' hi' fnF fnG
      _ = 650 * (i * T.n * C) := by ring
      _ ≤ 650 * (k * L * C) := Nat.mul_le_mul_left 650 hiT_le
  unfold computeNextIntervalM
  simp only [time_bind]
  change (T.computeStageFamiliesM k i hi Iprev).time +
      ((computeRatLowerEnvM sf.lo sf.hi sf.famF).time +
      ((computeRatUpperEnvM sf.lo sf.hi sf.famG).time +
      ((listMapM (fun p => p.start) envF).time +
      ((listMapM (fun p => p.start) envG).time +
      ((listAppendM bpsF bpsG).time +
      ((T.searchSortedEventsM k sf.lo sf.hi bps).time + _)))))) ≤ 1800 * k * L * C
  have h4' : (listMapM (fun p => p.start) envF).time ≤ k * L * C := h4t.trans hL_le_kLC
  have h5' : (listMapM (fun p => p.start) envG).time ≤ k * L * C := h5t.trans hL_le_kLC
  have h6' : (listAppendM bpsF bpsG).time ≤ k * L * C := h6t.trans hL_le_kLC
  have hvalF := computeRatLowerEnvM_spec hlo_hi sf.famF hneF hposF hndF
  have henvG_ne := (computeRatUpperEnvM_spec hlo_hi sf.famG hneG hposG hndG).1
  change ValidRatLowerEnv sf.lo sf.hi sf.famF envF at hvalF
  cases hEF : envF with
  | nil => exact (validRatLowerEnv_ne_nil hvalF hEF).elim
  | cons p0F restF =>
    cases hEG : envG with
    | nil => exact (henvG_ne hEG).elim
    | cons p0G restG =>
      have hEF' : ⟪computeRatLowerEnvM sf.lo sf.hi sf.famF⟫ = p0F :: restF := hEF
      have hEG' : ⟪computeRatUpperEnvM sf.lo sf.hi sf.famG⟫ = p0G :: restG := hEG
      rw [hEF', hEG']
      simp only [time_bind, time_pure, zero_add, ret_pure]
      rw [← hEF', ← hEG']
      have h8' : (activeRatPieceAuxM p0F lo' restF).time ≤ k * L * C := by
        have := activeRatPieceAuxM_time p0F lo' restF
        have hlen_e : restF.length + 1 ≤ L := by simpa [hEF] using henvF_len
        exact (by omega : (activeRatPieceAuxM p0F lo' restF).time ≤ L).trans hL_le_kLC
      have h9' : (activeRatPieceAuxM p0G lo' restG).time ≤ k * L * C := by
        have := activeRatPieceAuxM_time p0G lo' restG
        have hlen_e : restG.length + 1 ≤ L := by simpa [hEG] using henvG_len
        exact (by omega : (activeRatPieceAuxM p0G lo' restG).time ≤ L).trans hL_le_kLC
      have h10 := h10t ⟪activeRatPieceAuxM p0F lo' restF⟫.fn ⟪activeRatPieceAuxM p0G lo' restG⟫.fn
      have hsum :
          700 * (k * L * C) + (6 * (k * L * C) + (6 * (k * L * C) + (k * L * C +
          (k * L * C + (k * L * C + (400 * (k * L * C) + (k * L * C +
          (k * L * C + 650 * (k * L * C))))))))) ≤ 1800 * k * L * C := by
        have h1 : 700 * (k * L * C) + (6 * (k * L * C) + (6 * (k * L * C) + (k * L * C +
            (k * L * C + (k * L * C + (400 * (k * L * C) + (k * L * C +
            (k * L * C + 650 * (k * L * C))))))))) = 1767 * (k * L * C) := by ring
        have h2 : 1800 * k * L * C = 1800 * (k * L * C) := by ring
        omega
      exact (Nat.add_le_add h1t (Nat.add_le_add h2t (Nat.add_le_add h3t (Nat.add_le_add h4'
        (Nat.add_le_add h5' (Nat.add_le_add h6' (Nat.add_le_add h7t (Nat.add_le_add h8'
          (Nat.add_le_add h9' h10))))))))).trans hsum

/-- Exactness of `computeNextIntervalM` (**Lemma 16**, `main.tex:886-917`): returns a certified
stage-`i` interval satisfying `T.ValidMultiInterval k i`. -/
theorem computeNextIntervalM_spec {k i : ℕ} (hi : 2 ≤ i) (hik : 2 * i ≤ k)
    {Iprev : MultiInterval (i - 1)} (hval : T.ValidMultiInterval k (i - 1) Iprev) :
    T.ValidMultiInterval k i ⟪T.computeNextIntervalM k i hi Iprev⟫ := by
  have hk1 : 1 ≤ k := by omega
  have hik' : 2 * (i - 1) < k := by omega
  have hmax_prev : T.maxY ≤ Iprev.lo := ((T.validMultiInterval_iff k (i - 1) Iprev).mp hval).1
  obtain ⟨hlo_ge, hlo_hi, _, hlo_star, hstar_hi, hneF, hneG, _, _, hndF, hndG, hposF, hposG,
      hrep⟩ := T.computeStageFamiliesM_spec hi hik' hval
  unfold computeNextIntervalM
  simp only [ret_bind]
  set sf := ⟪T.computeStageFamiliesM k i hi Iprev⟫
  set envF := ⟪computeRatLowerEnvM sf.lo sf.hi sf.famF⟫
  set envG := ⟪computeRatUpperEnvM sf.lo sf.hi sf.famG⟫
  set bpsF := ⟪listMapM (fun p => p.start) envF⟫
  set bpsG := ⟪listMapM (fun p => p.start) envG⟫
  set bps := ⟪listAppendM bpsF bpsG⟫
  have hvalF := computeRatLowerEnvM_spec hlo_hi sf.famF hneF hposF hndF
  have ⟨henvG_ne, _, henvG_act⟩ := computeRatUpperEnvM_spec hlo_hi sf.famG hneG hposG hndG
  obtain ⟨hlo'_ge, _, hhi'_le, hlo'_star, hstar_hi', hno_bps⟩ :=
    T.searchSortedEventsM_spec hk1 (hmax_prev.trans hlo_ge) hlo_star hstar_hi bps
  set lo' := ⟪T.searchSortedEventsM k sf.lo sf.hi bps⟫.1
  set hi' := ⟪T.searchSortedEventsM k sf.lo sf.hi bps⟫.2
  have hnobpF : ∀ p ∈ envF, p.start ≤ lo' ∨ hi' ≤ (p.start : WithTop ℝ) := fun p hp => by
    apply hno_bps p.start
    dsimp [bps, bpsF]
    rw [listAppendM_ret, listMapM_ret]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hnobpG : ∀ p ∈ envG, p.start ≤ lo' ∨ hi' ≤ (p.start : WithTop ℝ) := fun p hp => by
    apply hno_bps p.start
    dsimp [bps, bpsG]
    rw [listAppendM_ret, listMapM_ret]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  change ValidRatLowerEnv sf.lo sf.hi sf.famF envF at hvalF
  cases hEF : envF with
  | nil => exact (validRatLowerEnv_ne_nil hvalF hEF).elim
  | cons p0F restF =>
    cases hEG : envG with
    | nil => exact (henvG_ne hEG).elim
    | cons p0G restG =>
      simp only [ret_bind, ret_pure]
      have ⟨hpF_mem, hpF_min⟩ := activeRatPieceAuxM_spec (hEF ▸ hvalF) hlo'_ge hhi'_le
        (hEF ▸ hnobpF)
      have ⟨hpG_mem, hpG_max⟩ := henvG_act p0G restG hEG hlo'_ge hhi'_le hnobpG
      set fnF := ⟪activeRatPieceAuxM p0F lo' restF⟫.fn
      set fnG := ⟪activeRatPieceAuxM p0G lo' restG⟫.fn
      have hposF' : fnF.PosOn lo' hi' := (hposF _ hpF_mem).mono hlo'_ge hhi'_le
      have hposG' : fnG.PosOn lo' hi' := (hposG _ hpG_mem).mono hlo'_ge hhi'_le
      have hFG_eq : ∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' →
          T.fFuncI i h = (fnF.eval h : WithTop ℝ) ∧ T.gFuncI i h = (fnG.eval h : WithBot ℝ) := by
        intro h h1 h2
        have ⟨hFle, ⟨qF, hqF_m, hqF_eq⟩, hGge, ⟨qG, hqG_m, hqG_eq⟩⟩ :=
          hrep h (hlo'_ge.trans_lt h1) (h2.trans_le hhi'_le)
        constructor
        · apply le_antisymm (hFle _ hpF_mem)
          rw [hqF_eq, WithTop.coe_le_coe]
          exact hpF_min h h1 h2 qF hqF_m
        · apply le_antisymm _ (hGge _ hpG_mem)
          rw [hqG_eq, WithBot.coe_le_coe]
          exact hpG_max h h1 h2 qG hqG_m
      exact (T.refineMultiIntervalM_spec (by omega) hik ((hmax_prev.trans hlo_ge).trans hlo'_ge)
        hlo'_star hstar_hi' fnF fnG hposF' hposG' hFG_eq).2.2

/-! ### Iterative stage driver computing $I_m$ for $1 \le m \le k / 2$ -/

/-- Compute the certified stage-`m` interval `I_m : MultiInterval m` by starting from `computeI1M`
(**Lemma 15**) and iterating `computeNextIntervalM` (**Lemma 16**) `m - 1` times. -/
noncomputable def computeStageIntervalM (k : ℕ) : (m : ℕ) → 1 ≤ m → TimeM ℕ (MultiInterval m)
  | 0, hm => (by omega : False).elim
  | 1, _ => T.computeI1M k
  | j + 2, _ => do
    let Iprev ← computeStageIntervalM k (j + 1) (by omega)
    T.computeNextIntervalM k (j + 2) (by omega) Iprev

/-- Exactness of `computeStageIntervalM`: returns a valid stage-`m` interval whenever
`1 ≤ m`, `2 * m ≤ k`, and `¬ T.ATCFeasible k T.maxY`. -/
theorem computeStageIntervalM_spec {k : ℕ} (m : ℕ) (hm : 1 ≤ m) (hmk : 2 * m ≤ k)
    (hnot : ¬ T.ATCFeasible k T.maxY) :
    T.ValidMultiInterval k m ⟪T.computeStageIntervalM k m hm⟫ := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact T.computeI1M_spec (by omega) hnot
    | succ r' =>
      simp only [computeStageIntervalM, ret_bind]
      exact T.computeNextIntervalM_spec (by omega) hmk (ih (by omega) (by omega))

/-- Running time of `computeStageIntervalM`: at most
`1800 * m * k * davenportSchinzel (2 * m - 1) T.n * (Nat.clog 2 (2 * T.n) + 1)` ticks whenever
`1 ≤ m`, `2 * m ≤ k`, and `¬ T.ATCFeasible k T.maxY`. -/
theorem computeStageIntervalM_time {k : ℕ} (m : ℕ) (hm : 1 ≤ m) (hmk : 2 * m ≤ k)
    (hnot : ¬ T.ATCFeasible k T.maxY) :
    (T.computeStageIntervalM k m hm).time ≤
      1800 * m * k * davenportSchinzel (2 * m - 1) T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [computeStageIntervalM]
      have h1 := T.computeI1M_time k
      have hn_le : T.n ≤ davenportSchinzel 1 T.n := le_davenportSchinzel le_rfl T.n
      have hk2 : 2 ≤ k := by omega
      calc (T.computeI1M k).time
          ≤ 770 * T.n * (Nat.clog 2 (2 * T.n) + 1) := h1
        _ ≤ 1800 * 1 * k * davenportSchinzel (2 * 1 - 1) T.n * (Nat.clog 2 (2 * T.n) + 1) := by
            have h18 : 770 * T.n ≤ 1800 * 1 * k * davenportSchinzel (2 * 1 - 1) T.n := by
              calc 770 * T.n ≤ 1800 * T.n := Nat.mul_le_mul_right _ (by omega)
                _ ≤ (1800 * k) * davenportSchinzel 1 T.n :=
                    Nat.mul_le_mul (Nat.le_mul_of_pos_right 1800 (by omega)) hn_le
                _ = 1800 * 1 * k * davenportSchinzel (2 * 1 - 1) T.n := by simp
            exact Nat.mul_le_mul_right _ h18
    | succ r' =>
      simp only [computeStageIntervalM, time_bind]
      have hprev_val := T.computeStageIntervalM_spec (r' + 1) (by omega) (by omega) hnot
      have hprev_t := ih (by omega) (by omega)
      have hstep_t := T.computeNextIntervalM_time (by omega) hmk hprev_val
      have hmono_ds : davenportSchinzel (2 * (r' + 1) - 1) T.n ≤
          davenportSchinzel (2 * (r' + 2) - 1) T.n :=
        davenportSchinzel_mono_left (by omega) T.n
      set L := davenportSchinzel (2 * (r' + 2) - 1) T.n
      set C := Nat.clog 2 (2 * T.n) + 1
      have hprev_t' : (T.computeStageIntervalM k (r' + 1) (by omega)).time ≤
          1800 * (r' + 1) * k * L * C :=
        hprev_t.trans (Nat.mul_le_mul_right C (Nat.mul_le_mul_left _ hmono_ds))
      have hsum : 1800 * (r' + 1) * k * L * C + 1800 * k * L * C =
          1800 * (r' + 2) * k * L * C := by ring
      calc (T.computeStageIntervalM k (r' + 1) (by omega)).time +
            (T.computeNextIntervalM k (r' + 2) (by omega)
              ⟪T.computeStageIntervalM k (r' + 1) (by omega)⟫).time
          ≤ 1800 * (r' + 1) * k * L * C + 1800 * k * L * C :=
            Nat.add_le_add hprev_t' hstep_t
        _ = 1800 * (r' + 2) * k * L * C := hsum

/-! ### Theorem 2: $O(k^2 \lambda_{k-1}(n) \log n)$ algorithm for even $k > 2$ -/

/-- **Theorem 2** (`thm:ATC_even`, `main.tex:936-939`): for any even `k > 2`, computes the exact
minimum altitude `h*` and a valid `k`-guard cover `G` on $L(h^*)$ in
$O(k^2 \lambda_{k-1}(n) \log n)$ time. -/
noncomputable def solveATCEvenM (k : ℕ) : TimeM ℕ (ℝ × Finset (ℝ × ℝ)) := do
  let hMax ← T.computeMaxYM
  let feas0 ← T.checkATCFeasibleM k hMax
  if feas0 then
    let gs ← T.minGuardsAtAltitudeM hMax
    let G ← listMapM (fun x => (x, hMax)) gs
    pure (hMax, G.toFinset)
  else
    if hm : 1 ≤ k / 2 then
      let Im ← T.computeStageIntervalM k (k / 2) hm
      let hStar := Im.hi.untopD Im.lo
      let gs ← T.minGuardsAtAltitudeM hStar
      let G ← listMapM (fun x => (x, hStar)) gs
      pure (hStar, G.toFinset)
    else
      pure (hMax, ∅)

/-- Running time of `solveATCEvenM` (**Theorem 2**, `main.tex:938`):
at most `2000 * k * k * davenportSchinzel (k - 1) T.n * (Nat.clog 2 (2 * T.n) + 1)` ticks
for every even `k > 2`. -/
theorem solveATCEvenM_time {k : ℕ} (hk : 2 < k) (heven : Even k) :
    (T.solveATCEvenM k).time ≤
      2000 * k * k * davenportSchinzel (k - 1) T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  set L := davenportSchinzel (m + m - 1) T.n
  set C := Nat.clog 2 (2 * T.n) + 1
  have hn_le_L : T.n ≤ L := le_davenportSchinzel (by omega) T.n
  have hC_pos : 1 ≤ C := by omega
  have hT_le : T.n ≤ (m + m) * (m + m) * L * C := by
    have h1 : T.n ≤ L * C := hn_le_L.trans (Nat.le_mul_of_pos_right L hC_pos)
    have h2 : 1 * (L * C) ≤ ((m + m) * (m + m)) * (L * C) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    calc T.n ≤ L * C := h1
      _ = 1 * (L * C) := (Nat.one_mul _).symm
      _ ≤ ((m + m) * (m + m)) * (L * C) := h2
      _ = (m + m) * (m + m) * L * C := by ring
  unfold solveATCEvenM
  simp only [time_bind, T.computeMaxYM_ret]
  have hmax_t := T.computeMaxYM_time
  have hchk_t := T.checkATCFeasibleM_time (m + m) T.maxY
  by_cases hfeas0 : ⟪T.checkATCFeasibleM (m + m) T.maxY⟫ = true
  · simp only [hfeas0, ↓reduceIte, time_bind, time_pure, listMapM_time]
    have hmg_t := T.minGuardsAtAltitudeM_time T.maxY
    have hmg_l := T.minGuardsAtAltitudeM_length_le_n le_rfl
    have h2000 : 2000 * (m + m) * (m + m) * L * C = 2000 * ((m + m) * (m + m) * L * C) := by ring
    rw [h2000]; omega
  · simp only [hfeas0, Bool.false_eq_true, ↓reduceIte]
    have hm1 : 1 ≤ (m + m) / 2 := by omega
    simp only [hm1, ↓reduceDIte, time_bind, time_pure, listMapM_time]
    have hnot : ¬ T.ATCFeasible (m + m) T.maxY := fun hf =>
      hfeas0 ((T.checkATCFeasibleM_spec le_rfl).mpr hf)
    have hst_t := T.computeStageIntervalM_time ((m + m) / 2) hm1 (by omega) hnot
    have hds_eq : davenportSchinzel (2 * ((m + m) / 2) - 1) T.n = L := by
      dsimp [L]; congr 1; omega
    rw [hds_eq] at hst_t
    have hst_t' : (T.computeStageIntervalM (m + m) ((m + m) / 2) hm1).time ≤
        1800 * ((m + m) * (m + m) * L * C) := by
      calc (T.computeStageIntervalM (m + m) ((m + m) / 2) hm1).time
          ≤ 1800 * ((m + m) / 2) * (m + m) * L * C := hst_t
        _ ≤ 1800 * (m + m) * (m + m) * L * C :=
            Nat.mul_le_mul_right C (Nat.mul_le_mul_right L
              (Nat.mul_le_mul_right (m + m) (Nat.mul_le_mul_left 1800 (by omega))))
        _ = 1800 * ((m + m) * (m + m) * L * C) := by ring
    set Im := ⟪T.computeStageIntervalM (m + m) ((m + m) / 2) hm1⟫
    have hval := T.computeStageIntervalM_spec ((m + m) / 2) hm1 (by omega) hnot
    obtain ⟨hmax_lo, hlo_hi, _⟩ := (T.validMultiInterval_iff (m + m) ((m + m) / 2) Im).mp hval
    have hmax_star : T.maxY ≤ Im.hi.untopD Im.lo := by
      cases hhi : Im.hi with
      | top => simpa [WithTop.untopD] using hmax_lo
      | coe y =>
        rw [hhi, WithTop.coe_lt_coe] at hlo_hi
        simpa [WithTop.untopD] using hmax_lo.trans hlo_hi.le
    have hmg_t := T.minGuardsAtAltitudeM_time (Im.hi.untopD Im.lo)
    have hmg_l := T.minGuardsAtAltitudeM_length_le_n hmax_star
    have h2000 : 2000 * (m + m) * (m + m) * L * C = 2000 * ((m + m) * (m + m) * L * C) := by ring
    rw [h2000]; omega

/-- Exactness of `solveATCEvenM` (**Theorem 2**, `main.tex:936-939`): for every even `k > 2`,
returns an optimal altitude `h*` and a valid `k`-guard cover `G` on $L(h^*)$ satisfying
`T.IsOptimalATC k h* G`. -/
theorem solveATCEvenM_spec {k : ℕ} (hk : 2 < k) (heven : Even k) :
    let res := ⟪T.solveATCEvenM k⟫
    T.IsOptimalATC k res.1 res.2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have h2m : m + m = 2 * m := by omega
  unfold solveATCEvenM
  simp only [ret_bind, T.computeMaxYM_ret]
  by_cases hfeas0 : ⟪T.checkATCFeasibleM (m + m) T.maxY⟫ = true
  · simp only [hfeas0, ↓reduceIte, ret_bind, ret_pure, listMapM_ret]
    have hfeas : T.ATCFeasible (m + m) T.maxY := (T.checkATCFeasibleM_spec le_rfl).mp hfeas0
    have heq : T.maxY = T.optAltitude (m + m) :=
      le_antisymm (T.maxY_le_optAltitude (by omega)) (T.optAltitude_le_of_feasible hfeas)
    exact T.isOptimalATC_of_eq_optAltitude (by omega) heq
  · simp only [hfeas0, Bool.false_eq_true, ↓reduceIte]
    have hm1 : 1 ≤ (m + m) / 2 := by omega
    simp only [hm1, ↓reduceDIte, ret_bind, ret_pure, listMapM_ret]
    have hnot : ¬ T.ATCFeasible (m + m) T.maxY := fun hf =>
      hfeas0 ((T.checkATCFeasibleM_spec le_rfl).mpr hf)
    have hval := T.computeStageIntervalM_spec ((m + m) / 2) hm1 (by omega) hnot
    have hhalf : (m + m) / 2 = m := by omega
    set Im := ⟪T.computeStageIntervalM (m + m) ((m + m) / 2) hm1⟫
    obtain ⟨hmax_lo, _, hlo_star, hstar_hi, _, _, _, _, hconst⟩ :=
      (T.validMultiInterval_iff (m + m) ((m + m) / 2) Im).mp hval
    have hhi_eq : Im.hi = (T.optAltitude (m + m) : WithTop ℝ) := by
      apply le_antisymm _ hstar_hi
      by_contra hgt
      have hlt : (T.optAltitude (m + m) : WithTop ℝ) < Im.hi := not_le.mp hgt
      set h₁ := (Im.lo + T.optAltitude (m + m)) / 2
      set h₂ := intervalMid (T.optAltitude (m + m)) Im.hi
      have ⟨h2a, h2b⟩ := intervalMid_spec hlt
      have h1a : Im.lo < h₁ := by dsimp [h₁]; linarith
      have h1_lt_opt : h₁ < T.optAltitude (m + m) := by dsimp [h₁]; linarith
      have h1b : (h₁ : WithTop ℝ) < Im.hi := (WithTop.coe_lt_coe.mpr h1_lt_opt).trans hlt
      have h2_gt_lo : Im.lo < h₂ := hlo_star.trans h2a
      have hU_eq : T.fullVisSet m h₁ = T.fullVisSet m h₂ := by
        have := (hconst h₁ h₂ h1a h1b h2_gt_lo h2b).2.2.1
        rwa [hhalf] at this
      have hfeas2 : T.ATCFeasible (2 * m) h₂ :=
        h2m ▸ (T.atcFeasible_iff_optAltitude_le (by omega) h₂).mpr h2a.le
      have hun2 : T.unseen (m + 1) h₂ = ∅ :=
        (T.atcFeasible_even_iff_unseen_empty (by omega) (hmax_lo.trans h2_gt_lo.le)).mp hfeas2
      have hU2 : ∀ e : Fin T.numEdges, e ∈ T.fullVisSet m h₂ :=
        (T.unseen_succ_eq_empty_iff_fullVisSet_univ m h₂ (hmax_lo.trans h2_gt_lo.le)).mp hun2
      have hun1 : T.unseen (m + 1) h₁ = ∅ :=
        (T.unseen_succ_eq_empty_iff_fullVisSet_univ m h₁ (hmax_lo.trans h1a.le)).mpr
          (fun e => hU_eq ▸ hU2 e)
      have hfeas1 : T.ATCFeasible (m + m) h₁ :=
        h2m.symm ▸ (T.atcFeasible_even_iff_unseen_empty (by omega) (hmax_lo.trans h1a.le)).mpr hun1
      have hle_opt := T.optAltitude_le_of_feasible hfeas1
      linarith
    have huntop : Im.hi.untopD Im.lo = T.optAltitude (m + m) := by rw [hhi_eq]; rfl
    exact T.isOptimalATC_of_eq_optAltitude (by omega) huntop

/-! ### Theorem 3: $O(k^2 \lambda_{k-2}(n) \log n)$ algorithm for odd $k \ge 3$ -/

/-- **Theorem 3** (`thm:ATC_odd`, `main.tex:952-959`): for any odd `k ≥ 3`, computes the exact
minimum altitude `h*` and a valid `k`-guard cover `G` on $L(h^*)$ in
$O(k^2 \lambda_{k-2}(n) \log n)$ time via `computeStageIntervalM`, `computeStageFamiliesM`, and
`solveMonotoneMinMaxM`. -/
noncomputable def solveATCOddM (k : ℕ) : TimeM ℕ (ℝ × Finset (ℝ × ℝ)) := do
  let hMax ← T.computeMaxYM
  let feas0 ← T.checkATCFeasibleM k hMax
  if feas0 then
    let gs ← T.minGuardsAtAltitudeM hMax
    let G ← listMapM (fun x => (x, hMax)) gs
    pure (hMax, G.toFinset)
  else
    if hm : 1 ≤ k / 2 then
      let Im ← T.computeStageIntervalM k (k / 2) hm
      let sf ← T.computeStageFamiliesM k (k / 2 + 1) (by omega) Im
      let fs ← listMapM Prod.snd sf.famF
      let gs_rat ← listMapM Prod.snd sf.famG
      let hWT ← solveMonotoneMinMaxM sf.lo sf.hi fs gs_rat
      let hStar := hWT.untopD sf.lo
      let gs ← T.minGuardsAtAltitudeM hStar
      let G ← listMapM (fun x => (x, hStar)) gs
      pure (hStar, G.toFinset)
    else
      pure (hMax, ∅)

/-- Exactness of `solveATCOddM` (**Theorem 3**, `main.tex:952-959`): for every odd `k ≥ 3`,
returns an optimal altitude `h*` and a valid `k`-guard cover `G` on $L(h^*)$ satisfying
`T.IsOptimalATC k h* G`. -/
theorem solveATCOddM_spec {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    let res := ⟪T.solveATCOddM k⟫
    T.IsOptimalATC k res.1 res.2 := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hhalf : (2 * m + 1) / 2 = m := by omega
  set K := 2 * m + 1
  unfold solveATCOddM
  simp only [ret_bind, T.computeMaxYM_ret]
  by_cases hfeas0 : ⟪T.checkATCFeasibleM K T.maxY⟫ = true
  · simp only [hfeas0, ↓reduceIte, ret_bind, ret_pure, listMapM_ret]
    have hfeas : T.ATCFeasible K T.maxY := (T.checkATCFeasibleM_spec le_rfl).mp hfeas0
    have heq : T.maxY = T.optAltitude K :=
      le_antisymm (T.maxY_le_optAltitude (by omega)) (T.optAltitude_le_of_feasible hfeas)
    exact T.isOptimalATC_of_eq_optAltitude (by omega) heq
  · simp only [hfeas0, Bool.false_eq_true, ↓reduceIte]
    have hm1' : 1 ≤ K / 2 := by omega
    simp only [hm1', ↓reduceDIte, ret_bind, ret_pure, listMapM_ret]
    have hnot : ¬ T.ATCFeasible K T.maxY := fun hf =>
      hfeas0 ((T.checkATCFeasibleM_spec le_rfl).mpr hf)
    have hval := T.computeStageIntervalM_spec (K / 2) hm1' (by omega) hnot
    set Im := ⟪T.computeStageIntervalM K (K / 2) hm1'⟫
    obtain ⟨hmax_Im, _, _, _, _, _, _, _, hconst_Im⟩ :=
      (T.validMultiInterval_iff K (K / 2) Im).mp hval
    obtain ⟨hlo_ge, hlo_hi, hhi_le, hlo_star, hstar_hi, hneF, hneG, _, _, _, _, hposF, hposG,
        hrep⟩ := T.computeStageFamiliesM_spec (i := K / 2 + 1) (by omega) (by omega) hval
    set sf := ⟪T.computeStageFamiliesM K (K / 2 + 1) (by omega) Im⟫
    set fs := sf.famF.map Prod.snd
    set gs_rat := sf.famG.map Prod.snd
    have hfs_ne : fs ≠ [] := by simp [fs, hneF]
    have hgs_ne : gs_rat ≠ [] := by simp [gs_rat, hneG]
    have hfs_pos : ∀ f ∈ fs, f.PosOn sf.lo sf.hi := fun f hf => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf; exact hposF q hq
    have hgs_pos : ∀ g ∈ gs_rat, g.PosOn sf.lo sf.hi := fun g hg => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; exact hposG q hq
    have hfeas_iff : ∀ h : ℝ, sf.lo < h → (h : WithTop ℝ) < sf.hi →
        (T.ATCFeasible K h ↔ ∀ g ∈ gs_rat, ∀ f ∈ fs, g.eval h ≤ f.eval h) := by
      intro h h1 h2
      have hh : T.maxY ≤ h := (hmax_Im.trans hlo_ge).trans h1.le
      have ⟨hFle, ⟨qF, hqF_m, hqF_eq⟩, hGge, ⟨qG, hqG_m, hqG_eq⟩⟩ := hrep h h1 h2
      have hnot_unseen : T.unseen (m + 1) h ≠ ∅ := by
        intro hemp
        have hU_h : ∀ e : Fin T.numEdges, e ∈ T.fullVisSet m h :=
          (T.unseen_succ_eq_empty_iff_fullVisSet_univ m h hh).mp hemp
        set h0 := (sf.lo + T.optAltitude K) / 2
        have h0a : sf.lo < h0 := by dsimp [h0]; linarith
        have h0_lt : h0 < T.optAltitude K := by dsimp [h0]; linarith
        have h0b : (h0 : WithTop ℝ) < sf.hi := (WithTop.coe_lt_coe.mpr h0_lt).trans_le hstar_hi
        have hU_eq : T.fullVisSet m h = T.fullVisSet m h0 := by
          have := (hconst_Im h h0 (hlo_ge.trans_lt h1) (h2.trans_le hhi_le)
            (hlo_ge.trans_lt h0a) (h0b.trans_le hhi_le)).2.2.1
          rwa [hhalf] at this
        have hh0 : T.maxY ≤ h0 := (hmax_Im.trans hlo_ge).trans h0a.le
        have hemp0 : T.unseen (m + 1) h0 = ∅ :=
          (T.unseen_succ_eq_empty_iff_fullVisSet_univ m h0 hh0).mpr
            (fun e => hU_eq.symm ▸ hU_h e)
        have hfeas2m : T.ATCFeasible (2 * m) h0 :=
          (T.atcFeasible_even_iff_unseen_empty hm1 hh0).mpr hemp0
        have hfeasK : T.ATCFeasible K h0 := T.atcFeasible_mono_k hfeas2m (by omega)
        linarith [T.optAltitude_le_of_feasible hfeasK]
      have hodd_iff : T.ATCFeasible K h ↔
          T.unseen (m + 1) h = ∅ ∨
          ∃ x : ℝ, T.gFuncI (m + 1) h ≤ (x : WithBot ℝ) ∧ (x : WithTop ℝ) ≤ T.fFuncI (m + 1) h :=
        T.atcFeasible_odd_iff_gFuncI_le_fFuncI hm1 hh
      rw [hodd_iff]
      simp only [hnot_unseen, false_or]
      rw [← hhalf]
      constructor
      · rintro ⟨x, hgx, hxf⟩ g hg f hf
        obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hg
        obtain ⟨q2, hq2, rfl⟩ := List.mem_map.mp hf
        have h1' : q1.2.eval h ≤ x := WithBot.coe_le_coe.mp ((hGge q1 hq1).trans hgx)
        have h2' : x ≤ q2.2.eval h := WithTop.coe_le_coe.mp (hxf.trans (hFle q2 hq2))
        exact h1'.trans h2'
      · intro hall
        refine ⟨qF.2.eval h, ?_, ?_⟩
        · rw [hqG_eq, WithBot.coe_le_coe]
          exact hall qG.2 (List.mem_map.mpr ⟨qG, hqG_m, rfl⟩)
            qF.2 (List.mem_map.mpr ⟨qF, hqF_m, rfl⟩)
        · rw [hqF_eq]
    have hup : ∀ h₁ h₂ : ℝ, sf.lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < sf.hi →
        (∀ g ∈ gs_rat, ∀ f ∈ fs, g.eval h₁ ≤ f.eval h₁) →
        (∀ g ∈ gs_rat, ∀ f ∈ fs, g.eval h₂ ≤ f.eval h₂) := by
      intro h₁ h₂ h1a h12 h2b hall
      have h1b : (h₁ : WithTop ℝ) < sf.hi := (WithTop.coe_le_coe.mpr h12).trans_lt h2b
      have h2a : sf.lo < h₂ := h1a.trans_le h12
      exact (hfeas_iff h₂ h2a h2b).mp
        (T.atcFeasible_mono ((hfeas_iff h₁ h1a h1b).mpr hall) h12)
    obtain ⟨hWT_lo, hWT_hi, hWT_iff⟩ :=
      solveMonotoneMinMaxM_spec hlo_hi hfs_ne hgs_ne hfs_pos hgs_pos hup
    set hWT := ⟪solveMonotoneMinMaxM sf.lo sf.hi fs gs_rat⟫
    have hWT_eq : hWT = (T.optAltitude K : WithTop ℝ) := by
      apply le_antisymm
      · by_contra hgt
        have hlt : (T.optAltitude K : WithTop ℝ) < hWT := not_le.mp hgt
        set hm := intervalMid (T.optAltitude K) hWT
        have ⟨hm1_lt, hm2_lt⟩ := intervalMid_spec hlt
        have hm_gt_lo : sf.lo < hm := hlo_star.trans hm1_lt
        have hm_lt_hi : (hm : WithTop ℝ) < sf.hi := hm2_lt.trans_le hWT_hi
        have hm_feas : T.ATCFeasible K hm :=
          (T.atcFeasible_iff_optAltitude_le (by omega) hm).mpr hm1_lt.le
        have hle := (hWT_iff hm hm_gt_lo hm_lt_hi).mp ((hfeas_iff hm hm_gt_lo hm_lt_hi).mp hm_feas)
        exact hm2_lt.not_ge hle
      · by_contra hlt
        have hgt : hWT < (T.optAltitude K : WithTop ℝ) := not_le.mp hlt
        cases hW : hWT with
        | top => rw [hW] at hgt; exact not_top_lt hgt
        | coe w =>
          have hw_lt : w < T.optAltitude K := WithTop.coe_lt_coe.mp (hW ▸ hgt)
          have hw_ge : sf.lo ≤ w := WithTop.coe_le_coe.mp (hW ▸ hWT_lo)
          set hm := (w + T.optAltitude K) / 2
          have hm_gt_w : w < hm := by dsimp [hm]; linarith
          have hm_lt_opt : hm < T.optAltitude K := by dsimp [hm]; linarith
          have hm_gt_lo : sf.lo < hm := hw_ge.trans_lt hm_gt_w
          have hm_lt_hi : (hm : WithTop ℝ) < sf.hi :=
            (WithTop.coe_lt_coe.mpr hm_lt_opt).trans_le hstar_hi
          have hm_all := (hWT_iff hm hm_gt_lo hm_lt_hi).mpr
            (by rw [hW]; exact WithTop.coe_le_coe.mpr hm_gt_w.le)
          have hm_feas := (hfeas_iff hm hm_gt_lo hm_lt_hi).mpr hm_all
          linarith [T.optAltitude_le_of_feasible hm_feas]
    have huntop : hWT.untopD sf.lo = T.optAltitude K := by rw [hWT_eq]; rfl
    exact T.isOptimalATC_of_eq_optAltitude (by omega) huntop

/-- Running time of `solveATCOddM` (**Theorem 3**, `main.tex:953`):
at most `3500 * k * k * davenportSchinzel (k - 2) T.n * (Nat.clog 2 (2 * T.n) + 1)` ticks
for every odd `k ≥ 3`. -/
theorem solveATCOddM_time {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    (T.solveATCOddM k).time ≤
      3500 * k * k * davenportSchinzel (k - 2) T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  have hspec := T.solveATCOddM_spec hk hodd
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  set K := 2 * m + 1
  set L := davenportSchinzel (K - 2) T.n
  set C := Nat.clog 2 (2 * T.n) + 1
  have hn2 : 2 ≤ T.n := T.hn
  have hn_le_L : T.n ≤ L := le_davenportSchinzel (by omega) T.n
  have hC_pos : 1 ≤ C := by omega
  have hT_le : T.n ≤ K * K * L * C := by
    have h1 : T.n ≤ L * C := hn_le_L.trans (Nat.le_mul_of_pos_right L hC_pos)
    have h2 : 1 * (L * C) ≤ (K * K) * (L * C) := Nat.mul_le_mul_right _ (by nlinarith)
    calc T.n ≤ L * C := h1
      _ = 1 * (L * C) := (Nat.one_mul _).symm
      _ ≤ (K * K) * (L * C) := h2
      _ = K * K * L * C := by ring
  unfold solveATCOddM
  simp only [time_bind, T.computeMaxYM_ret]
  have hmax_t := T.computeMaxYM_time
  have hchk_t := T.checkATCFeasibleM_time K T.maxY
  by_cases hfeas0 : ⟪T.checkATCFeasibleM K T.maxY⟫ = true
  · simp only [hfeas0, ↓reduceIte, time_bind, time_pure, listMapM_time]
    have hmg_t := T.minGuardsAtAltitudeM_time T.maxY
    have hmg_l := T.minGuardsAtAltitudeM_length_le_n le_rfl
    have h3500 : 3500 * K * K * L * C = 3500 * (K * K * L * C) := by ring
    rw [h3500]; omega
  · simp only [hfeas0, Bool.false_eq_true, ↓reduceIte]
    have hm1' : 1 ≤ K / 2 := by omega
    simp only [hm1', ↓reduceDIte, time_bind, time_pure, listMapM_time]
    have hnot : ¬ T.ATCFeasible K T.maxY := fun hf =>
      hfeas0 ((T.checkATCFeasibleM_spec le_rfl).mpr hf)
    have hK_lt_edges : K < T.numEdges := T.lt_numEdges_of_not_atcFeasible_maxY hnot
    have hK_lt_n : K < T.n := hK_lt_edges.trans_le (by change T.n - 1 ≤ T.n; omega)
    have hm_succ_lt : K / 2 + 1 < T.n := by omega
    have hval := T.computeStageIntervalM_spec (K / 2) hm1' (by omega) hnot
    have hst_t := T.computeStageIntervalM_time (K / 2) hm1' (by omega) hnot
    have hst_t' : (T.computeStageIntervalM K (K / 2) hm1').time ≤ 1800 * (K * K * L * C) := by
      have hds_eq : davenportSchinzel (2 * (K / 2) - 1) T.n = L := by
        dsimp [L]; congr 1; omega
      rw [hds_eq] at hst_t
      calc (T.computeStageIntervalM K (K / 2) hm1').time
          ≤ 1800 * (K / 2) * K * L * C := hst_t
        _ ≤ 1800 * K * K * L * C :=
            Nat.mul_le_mul_right C (Nat.mul_le_mul_right L
              (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 1800 (by omega))))
        _ = 1800 * (K * K * L * C) := by ring
    set Im := ⟪T.computeStageIntervalM K (K / 2) hm1'⟫
    have hsf_t := T.computeStageFamiliesM_time K (K / 2 + 1) (by omega) hm_succ_lt Im
    have hsf_t' : (T.computeStageFamiliesM K (K / 2 + 1) (by omega) Im).time ≤
        700 * (K * K * L * C) := by
      have h1 : (K / 2 + 1) * T.n ≤ K * K * L := by
        calc (K / 2 + 1) * T.n ≤ K * L := Nat.mul_le_mul (by omega) hn_le_L
          _ ≤ (K * K) * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right K (by omega))
      calc (T.computeStageFamiliesM K (K / 2 + 1) (by omega) Im).time
          ≤ 700 * (K / 2 + 1) * T.n * C := hsf_t
        _ = 700 * ((K / 2 + 1) * T.n * C) := by ring
        _ ≤ 700 * (K * K * L * C) := Nat.mul_le_mul_left 700 (Nat.mul_le_mul_right C h1)
    have hsf_spec := T.computeStageFamiliesM_spec (i := K / 2 + 1) (by omega) (by omega) hval
    set sf := ⟪T.computeStageFamiliesM K (K / 2 + 1) (by omega) Im⟫
    have hlenF : sf.famF.length ≤ T.n := hsf_spec.2.2.2.2.2.2.2.1
    have hlenG : sf.famG.length ≤ T.n := hsf_spec.2.2.2.2.2.2.2.2.1
    set fs := ⟪listMapM Prod.snd sf.famF⟫
    set gs_rat := ⟪listMapM Prod.snd sf.famG⟫
    have hfs_len : fs.length ≤ T.n := by dsimp [fs]; rw [listMapM_ret, List.length_map]; exact hlenF
    have hgs_len : gs_rat.length ≤ T.n := by
      dsimp [gs_rat]; rw [listMapM_ret, List.length_map]; exact hlenG
    have hmm_t : (solveMonotoneMinMaxM sf.lo sf.hi fs gs_rat).time ≤ 800 * (K * K * L * C) := by
      have ht := solveMonotoneMinMaxM_time sf.lo sf.hi fs gs_rat
      have hdeg_le : (K / 2 + 1) + (K / 2 + 1 - 1) + 1 ≤ K + 2 := by omega
      have hlen_le : fs.length + gs_rat.length + 1 ≤ 3 * T.n := by omega
      have hcl_arg : ((K / 2 + 1) + (K / 2 + 1 - 1) + 1) * (fs.length + gs_rat.length) + 2 ≤
          (K + 2) * (2 * T.n) + 2 := by
        have := Nat.mul_le_mul hdeg_le (show fs.length + gs_rat.length ≤ 2 * T.n by omega)
        omega
      have hcl_le : Nat.clog 2
            (((K / 2 + 1) + (K / 2 + 1 - 1) + 1) * (fs.length + gs_rat.length) + 2) + 1 ≤
          3 * C := by
        have h1 := (Nat.clog_mono_right 2 hcl_arg).trans (clog_quad_le hn2 hK_lt_n)
        omega
      have hdeg2 : K + 2 ≤ 2 * K := by omega
      have hmul_le : (K + 2) * (3 * T.n) ≤ 6 * (K * K * L) := by
        calc (K + 2) * (3 * T.n) ≤ (2 * K) * (3 * L) :=
              Nat.mul_le_mul hdeg2 (Nat.mul_le_mul_left 3 hn_le_L)
          _ = 6 * (K * L) := by ring
          _ ≤ 6 * (K * K * L) := Nat.mul_le_mul_left 6
              (Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right K (by omega)))
      calc (solveMonotoneMinMaxM sf.lo sf.hi fs gs_rat).time
          ≤ 30 * ((K / 2 + 1) + (K / 2 + 1 - 1) + 1) * (fs.length + gs_rat.length + 1) *
              (Nat.clog 2
                (((K / 2 + 1) + (K / 2 + 1 - 1) + 1) * (fs.length + gs_rat.length) + 2) + 1) := ht
        _ ≤ 30 * (K + 2) * (3 * T.n) * (3 * C) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hdeg_le) hlen_le) hcl_le
        _ = 90 * ((K + 2) * (3 * T.n)) * C := by ring
        _ ≤ 90 * (6 * (K * K * L)) * C := Nat.mul_le_mul_right C (Nat.mul_le_mul_left 90 hmul_le)
        _ = 540 * (K * K * L * C) := by ring
        _ ≤ 800 * (K * K * L * C) := Nat.mul_le_mul_right _ (by omega)
    set hStar := ⟪solveMonotoneMinMaxM sf.lo sf.hi fs gs_rat⟫.untopD sf.lo
    have hmax_star : T.maxY ≤ hStar := by
      have hopt := ((T.isOptimalATC_iff K _ _).mp hspec).1
      unfold solveATCOddM at hopt
      simp only [ret_bind, T.computeMaxYM_ret, hfeas0, Bool.false_eq_true, ↓reduceIte,
        hm1', ↓reduceDIte, ret_pure] at hopt
      exact hopt
    have hmg_t := T.minGuardsAtAltitudeM_time hStar
    have hmg_l := T.minGuardsAtAltitudeM_length_le_n hmax_star
    have h3500 : 3500 * K * K * L * C = 3500 * (K * K * L * C) := by ring
    rw [h3500]; omega

end Terrain

end Papers.arxiv_2505_02373
