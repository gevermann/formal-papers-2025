module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.WeaklyDenseUpper
public import Papers.arxiv_2503_15723.WeaklyDenseLowerPost

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Main Weakly Dense Recovery Theorem, Complete-Graph Erratum, and MMSE Remark (`arxiv-2503.15723`)

Formalizes the main weakly dense MMSE characterization (`thm:wek_dense`,
`non-sparse_iz.tex:110-123`, `appendix_iz.tex:263-270`), the confirmed counterexample on complete
graphs `K_n` showing that the unconditional diagonalization claim in `thm:wek_dense` requires
`limsup_n φ_q < 1` (Erratum #2, `non-sparse_iz.tex:122`), and the piecewise-constant plateau
structure of the MMSE curve (`rem:MMSE`, `non-sparse_iz.tex:127-153`):

1. **Theorem `thm:wek_dense`**: combines `lem_difficulty` and `lem_ease_phiThresh` in both `EReal`
   and real `liminf`/`limsup` forms, and establishes the sharp diagonalization theorem
   `thm_wek_dense_diagonalization` under `limsup_n φ_q < 1`.
2. **Confirmed Erratum (`K_n`, `non-sparse_iz.tex:122`)**: proves `K_n` is weakly dense, has
   unique isomorphic copy `K_n`, satisfies `MMSE_n(p) = 0` for all `p`, has
   `φ_q(K_n) = n^{-2/(n-1)} → 1` for all `q ∈ [0, 1)`, and therefore refutes the literal
   "In particular" claim of `thm:wek_dense` for every `q ∈ [0, 1]` (`MMSE = 0 ↛ 1 - q` for
   `q < 1`, and `φ_1 = 0` at `q = 1`).
3. **Remark `rem:MMSE`**: proves right-continuity/piecewise constancy of `φ_q`, links it to the
   onion-layer intervals, and formalizes both the plateau convergence `rem_MMSE_interval` /
   `rem_MMSE_interval_const` and the supercritical saturation `rem_MMSE_above_zero`.

## Main declarations

- `Papers.«arxiv-2503.15723».thm_wek_dense_lower`, `thm_wek_dense_lower_of_eventually_ge`,
  `thm_wek_dense_lower_real`, `thm_wek_dense_upper`, `thm_wek_dense`, `thm_wek_dense_real`,
  `thm_wek_dense_diagonalization` (`thm:wek_dense`)
- `Papers.«arxiv-2503.15723».isWeaklyDense_completeGraph`, `isoCopies_completeGraph`,
  `plantedSubgraphMMSE_completeGraph_eq_zero`, `phiThresh_completeGraph_eq`,
  `phiThresh_completeGraph_ge`, `tendsto_phiThresh_completeGraph_one`,
  `erratum_thm_wek_dense_completeGraph` (Erratum on `non-sparse_iz.tex:122`)
- `Papers.«arxiv-2503.15723».phiThresh_piecewise_const_right`,
  `phiThresh_const_on_onionInterval`, `rem_MMSE_interval`, `rem_MMSE_interval_const`,
  `rem_MMSE_above_zero` (`rem:MMSE`)

## Source correspondence

- `non-sparse_iz.tex:110-123`, `appendix_iz.tex:263-270` (`thm:wek_dense`).
- `non-sparse_iz.tex:127-153` (`rem:MMSE`).
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Main Weakly Dense Theorem (`thm:wek_dense`) and Sharp Diagonalization -/

section WeaklyDenseMainTheorem

/-- Part (a) of `thm:wek_dense` (`EReal` form): if `1 < liminf_n (p_n / φ_q)`, then
`1 - q ≤ liminf_n MMSE_n(p_n)`. -/
theorem thm_wek_dense_lower {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : 1 < Filter.liminf (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
      Filter.atTop) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop :=
  lem_difficulty hH hq hp

/-- Explicit `(1 + ε)` margin form of `thm_wek_dense_lower`. -/
theorem thm_wek_dense_lower_of_eventually_ge {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n in Filter.atTop, (1 + ε) * phiThresh n (H n) q ≤ (p n : ℝ)) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop :=
  lem_difficulty_of_eventually_ge hH hq hε hp

/-- Real-valued `liminf` form of `thm_wek_dense_lower`. -/
theorem thm_wek_dense_lower_real {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : 1 < Filter.liminf (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) Filter.atTop) :
    1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop :=
  lem_difficulty_real hH hq hp

/-- Part (b) of `thm:wek_dense` (`EReal` form): if `limsup_n (p_n / φ_q) < 1`, then
`limsup_n MMSE_n(p_n) ≤ 1 - q`. -/
theorem thm_wek_dense_upper {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {p : ℕ → unitInterval}
    (hp : Filter.limsup (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
      Filter.atTop < 1) :
    Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q :=
  lem_ease_phiThresh hH hq hp

/-- Theorem `thm:wek_dense` (`non-sparse_iz.tex:110-121`): `EReal` threshold characterization of
the planted subgraph MMSE curve at level `1 - q` for `q ∈ [0, 1)`. -/
theorem thm_wek_dense {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (p : ℕ → unitInterval) :
    (1 < Filter.liminf (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
        Filter.atTop →
      1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop) ∧
    (Filter.limsup (fun n ↦ (((p n : ℝ) / phiThresh n (H n) q : ℝ) : EReal))
        Filter.atTop < 1 →
      Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q) :=
  ⟨thm_wek_dense_lower hH hq, thm_wek_dense_upper hH hq⟩

/-- Real-valued form of `thm:wek_dense`, including the upper-boundedness guard on `p_n / φ_q`
for part (b). -/
theorem thm_wek_dense_real {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (p : ℕ → unitInterval) :
    (1 < Filter.liminf (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) Filter.atTop →
      1 - q ≤ Filter.liminf (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop) ∧
    (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) →
      Filter.limsup (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) Filter.atTop < 1 →
      Filter.limsup (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop ≤ 1 - q) :=
  ⟨lem_difficulty_real hH hq, fun hbdd hp ↦ by
    have hphi : (fun n ↦ (p n : ℝ) / phiTildeThresh n (H n) q) =
        (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) := by
      funext n; rw [phiTildeThresh_eq_phiThresh _ hq.1]
    exact lem_ease_real hH hq (hphi ▸ hbdd) (hphi ▸ hp)⟩

/-- Repaired sharp diagonalization of `thm:wek_dense` (`appendix_iz.tex:267-270`): whenever
`H_n` is weakly dense, `q ∈ [0, 1)`, and `limsup_n φ_q(H_n) < 1`, there exists a noise-level
sequence `p_n` with `p_n / φ_q → 1` and `MMSE_n(p_n) → 1 - q`. -/
theorem thm_wek_dense_diagonalization {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hlim : Filter.limsup (fun n ↦ phiThresh n (H n) q) Filter.atTop < 1) :
    ∃ p : ℕ → unitInterval,
      Filter.Tendsto (fun n ↦ (p n : ℝ) / phiThresh n (H n) q) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds (1 - q)) := by
  classical
  let φ : ℕ → ℝ := fun n ↦ phiThresh n (H n) q
  have hφ_nn : ∀ n, 0 ≤ φ n := fun n ↦ phiThresh_nonneg n (H n) q
  have hφ_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop φ :=
    ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ phiThresh_le_one hn (H n) q⟩⟩
  have hL_nn : 0 ≤ Filter.limsup φ Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hφ_nn).frequently hφ_bdd
  let M : ℝ := (Filter.limsup φ Filter.atTop + 1) / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_lt1 : M < 1 := by dsimp only [M]; linarith
  have hφ_lt_M : ∀ᶠ n in Filter.atTop, φ n < M :=
    Filter.eventually_lt_of_limsup_lt (by dsimp only [M]; linarith) hφ_bdd
  let ε₁ : ℝ := min (1 / 2) ((1 - M) / M)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (div_pos (sub_pos.mpr hM_lt1) hM_pos)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (2 : ℝ) ε₁⁻¹)
  have hk₀_ge2 : 2 ≤ k₀ := by
    have : (2 : ℝ) < k₀ := lt_of_le_of_lt (le_max_left _ _) hk₀
    exact_mod_cast this.le
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + k₀ : ℕ) : ℝ)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by
    dsimp only [ε]; positivity
  have hε_le : ∀ m, ε m ≤ ε₁ := fun m ↦ by
    have hk_inv : ε₁⁻¹ < (k₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk₀
    have hk_le : (k₀ : ℝ) ≤ ((m + k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k₀ m
    have hinv_lt : ε₁⁻¹ < ((m + k₀ : ℕ) : ℝ) := lt_of_lt_of_le hk_inv hk_le
    dsimp only [ε]
    rw [one_div, inv_le_comm₀ (by positivity) hε₁_pos]
    exact hinv_lt.le
  have hε_lt1 : ∀ m, ε m < 1 := fun m ↦
    (hε_le m).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hε_Ioo : ∀ m, ε m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ ⟨hε_pos m, hε_lt1 m⟩
  have hε_mul_M : ∀ m, (1 + ε m) * M ≤ 1 := fun m ↦ by
    have h1 : ε m ≤ (1 - M) / M := (hε_le m).trans (min_le_right _ _)
    have h2 : ε m * M ≤ 1 - M := (le_div_iff₀ hM_pos).mp h1
    linarith
  have hstep : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ p : unitInterval,
      (p : ℝ) ∈ Set.Icc ((1 - ε m) * φ n) ((1 + ε m) * φ n) ∧
      |plantedSubgraphMMSE n (H n) p - (1 - q)| ≤ ε m := by
    intro m
    let lo : ℕ → ℝ := fun n ↦ (1 - ε m) * φ n
    let hi : ℕ → ℝ := fun n ↦ (1 + ε m) * φ n
    have hlo_mem : ∀ᶠ n in Filter.atTop, lo n ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hφ_lt_M] with n hn
      have h0 : 0 ≤ lo n := mul_nonneg (sub_nonneg.mpr (hε_lt1 m).le) (hφ_nn n)
      have h1 : lo n ≤ 1 :=
        (mul_le_of_le_one_left (hφ_nn n) (sub_le_self _ (hε_pos m).le)).trans
          (hn.le.trans hM_lt1.le)
      exact ⟨h0, h1⟩
    have hhi_mem : ∀ᶠ n in Filter.atTop, hi n ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hφ_lt_M] with n hn
      have h0 : 0 ≤ hi n := mul_nonneg (by linarith [hε_pos m]) (hφ_nn n)
      have h1 : hi n ≤ 1 :=
        (mul_le_mul_of_nonneg_left hn.le (by linarith [hε_pos m])).trans (hε_mul_M m)
      exact ⟨h0, h1⟩
    let pLo : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one (lo n)
    let pHi : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one (hi n)
    have hpLo_ev : ∀ᶠ n in Filter.atTop,
        (pLo n : ℝ) ≤ (1 - ε m) * phiTildeThresh n (H n) q := by
      filter_upwards [hlo_mem] with n hn
      simp only [pLo, Set.projIcc_of_mem zero_le_one hn, lo, phiTildeThresh_eq_phiThresh _ hq.1]
      rfl
    have hpHi_ev : ∀ᶠ n in Filter.atTop,
        (1 + ε m) * phiThresh n (H n) q ≤ (pHi n : ℝ) := by
      filter_upwards [hhi_mem] with n hn
      simp only [pHi, Set.projIcc_of_mem zero_le_one hn, hi, φ]
      rfl
    have hease := thm_lem_ease_seq hH (Filter.Eventually.of_forall fun _ ↦ hq) (hε_Ioo m) hpLo_ev
      (ε m) (hε_pos m)
    have hdiff := thm_lem_difficulty_seq hH (Filter.Eventually.of_forall fun _ ↦ hq) (hε_pos m)
      hpHi_ev (ε m) (hε_pos m)
    have hall : ∀ᶠ n in Filter.atTop,
        lo n ∈ Set.Icc (0 : ℝ) 1 ∧ hi n ∈ Set.Icc (0 : ℝ) 1 ∧
          plantedSubgraphMMSE n (H n) (pLo n) ≤ 1 - q + ε m ∧
          1 - q - ε m ≤ plantedSubgraphMMSE n (H n) (pHi n) :=
      hlo_mem.and (hhi_mem.and (hease.and hdiff))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hlo_n, hhi_n, hy0_le, hy1_ge⟩
    have hlo_le_hi : lo n ≤ hi n := by
      dsimp only [lo, hi]
      exact mul_le_mul_of_nonneg_right (by linarith [hε_pos m]) (hφ_nn n)
    have hpLo_le_hpHi : pLo n ≤ pHi n := by
      change (pLo n : ℝ) ≤ (pHi n : ℝ)
      simpa [pLo, pHi, Set.projIcc_of_mem zero_le_one hlo_n,
        Set.projIcc_of_mem zero_le_one hhi_n] using hlo_le_hi
    have hy0_le_y1 :
        plantedSubgraphMMSE n (H n) (pLo n) ≤ plantedSubgraphMMSE n (H n) (pHi n) :=
      plantedSubgraphMMSE_mono n (H n) hpLo_le_hpHi
    let g : ℝ → ℝ := fun x ↦ plantedSubgraphMMSE n (H n) (Set.projIcc 0 1 zero_le_one x)
    have hg_cont : Continuous g :=
      (continuous_plantedSubgraphMMSE n (H n)).comp continuous_projIcc
    let target : ℝ := max (g (lo n)) (min (g (hi n)) (1 - q))
    have htarget_mem : target ∈ Set.Icc (g (lo n)) (g (hi n)) :=
      ⟨le_max_left _ _, max_le hy0_le_y1 (min_le_left _ _)⟩
    obtain ⟨x, hx_mem, hgx⟩ :=
      intermediate_value_Icc hlo_le_hi hg_cont.continuousOn htarget_mem
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo_n.1.trans hx_mem.1, hx_mem.2.trans hhi_n.2⟩
    refine ⟨⟨x, hx01⟩, hx_mem, ?_⟩
    have hmmse_eq : plantedSubgraphMMSE n (H n) ⟨x, hx01⟩ = target := by
      simpa [g, Set.projIcc_of_mem zero_le_one hx01] using hgx
    rw [hmmse_eq, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have ht_le : target ≤ 1 - q + ε m :=
        max_le hy0_le ((min_le_right _ _).trans (by linarith [hε_pos m]))
      linarith
    · have ht_ge : 1 - q - ε m ≤ target :=
        (le_min hy1_ge (by linarith [hε_pos m])).trans (le_max_right _ _)
      linarith
  let N₀ : ℕ → ℕ := fun m ↦ (hstep m).choose
  have hN₀ : ∀ m n, N₀ m ≤ n → ∃ p : unitInterval,
      (p : ℝ) ∈ Set.Icc ((1 - ε m) * φ n) ((1 + ε m) * φ n) ∧
      |plantedSubgraphMMSE n (H n) p - (1 - q)| ≤ ε m :=
    fun m ↦ (hstep m).choose_spec
  have hφ_pos_ev : ∀ᶠ n in Filter.atTop, 0 < φ n := by
    filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hk
    change 0 < phiThresh n (H n) q
    rw [← phiTildeThresh_eq_phiThresh (H n) hq.1]
    exact phiTildeThresh_pos hk hq.1 hq.2
  obtain ⟨N_pos, hN_pos⟩ := Filter.eventually_atTop.mp hφ_pos_ev
  let G : ℕ → ℕ := Nat.rec (max (N₀ 0) N_pos) (fun m prev ↦ max (prev + 1) (N₀ (m + 1)))
  have hG_strictMono : StrictMono G := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change G m < max (G m + 1) (N₀ (m + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self (G m)) (le_max_left _ _)
  have hG_ge_N₀ : ∀ m n, G m ≤ n → N₀ m ≤ n := by
    intro m n hn
    cases m with
    | zero => exact (le_max_left (N₀ 0) N_pos).trans hn
    | succ m => exact (le_max_right (G m + 1) (N₀ (m + 1))).trans hn
  have hex_gt : ∀ n : ℕ, ∃ m : ℕ, n < G (m + 1) := fun n ↦
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hG_strictMono.id_le (n + 1))⟩
  let mIdx : ℕ → ℕ := fun n ↦ Nat.find (hex_gt n)
  have hmIdx_spec : ∀ n, n < G (mIdx n + 1) := fun n ↦ Nat.find_spec (hex_gt n)
  have hmIdx_ge : ∀ n, G 0 ≤ n → G (mIdx n) ≤ n := fun n hn0 ↦ by
    cases h : mIdx n with
    | zero => exact hn0
    | succ k =>
      have hlt : k < mIdx n := by rw [h]; exact Nat.lt_succ_self k
      have hmin : ¬ (n < G (k + 1)) := Nat.find_min (hex_gt n) hlt
      exact Nat.le_of_not_lt hmin
  have hmIdx_large : ∀ M₀ n, G M₀ ≤ n → M₀ ≤ mIdx n := fun M₀ n hMn ↦ by
    by_contra hlt
    push Not at hlt
    have hle : G (mIdx n + 1) ≤ G M₀ := hG_strictMono.monotone (Nat.succ_le_of_lt hlt)
    exact absurd (hmIdx_spec n) (not_lt.mpr (hle.trans hMn))
  let witness : ∀ n : ℕ, unitInterval := fun n ↦
    by classical exact if h : G 0 ≤ n then
      (hN₀ (mIdx n) n (hG_ge_N₀ (mIdx n) n (hmIdx_ge n h))).choose
    else 0
  have hwitness_spec' : ∀ n, G 0 ≤ n →
      (witness n : ℝ) ∈ Set.Icc ((1 - ε (mIdx n)) * φ n) ((1 + ε (mIdx n)) * φ n) ∧
      |plantedSubgraphMMSE n (H n) (witness n) - (1 - q)| ≤ ε (mIdx n) := by
    intro n hn
    have hsplit : witness n = (hN₀ (mIdx n) n (hG_ge_N₀ (mIdx n) n (hmIdx_ge n hn))).choose := by
      dsimp only [witness]
      split_ifs
      rfl
    rw [hsplit]
    exact (hN₀ (mIdx n) n (hG_ge_N₀ (mIdx n) n (hmIdx_ge n hn))).choose_spec
  refine ⟨witness, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt η⁻¹
    have hεM : ε M₀ < η := by
      have h1 : η⁻¹ < ((M₀ + k₀ : ℕ) : ℝ) :=
        lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_add_right M₀ k₀)
      dsimp only [ε]
      rw [one_div, inv_lt_comm₀ (by positivity) hη]
      exact h1
    refine ⟨G M₀, fun n hn ↦ ?_⟩
    have hn0 : G 0 ≤ n := (hG_strictMono.monotone (Nat.zero_le M₀)).trans hn
    have hφ_pos : 0 < φ n := hN_pos n ((le_max_right (N₀ 0) N_pos).trans hn0)
    have hm_ge : M₀ ≤ mIdx n := hmIdx_large M₀ n hn
    have hε_mono : ε (mIdx n) ≤ ε M₀ := by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm_ge k₀)
    obtain ⟨hw_mem, _⟩ := hwitness_spec' n hn0
    have hdiv_lo : 1 - ε (mIdx n) ≤ (witness n : ℝ) / φ n :=
      (le_div_iff₀ hφ_pos).mpr hw_mem.1
    have hdiv_hi : (witness n : ℝ) / φ n ≤ 1 + ε (mIdx n) :=
      (div_le_iff₀ hφ_pos).mpr hw_mem.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt η⁻¹
    have hεM : ε M₀ < η := by
      have h1 : η⁻¹ < ((M₀ + k₀ : ℕ) : ℝ) :=
        lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_add_right M₀ k₀)
      dsimp only [ε]
      rw [one_div, inv_lt_comm₀ (by positivity) hη]
      exact h1
    refine ⟨G M₀, fun n hn ↦ ?_⟩
    have hn0 : G 0 ≤ n := (hG_strictMono.monotone (Nat.zero_le M₀)).trans hn
    have hm_ge : M₀ ≤ mIdx n := hmIdx_large M₀ n hn
    have hε_mono : ε (mIdx n) ≤ ε M₀ := by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm_ge k₀)
    obtain ⟨_, hdiff⟩ := hwitness_spec' n hn0
    rw [Real.dist_eq]
    exact hdiff.trans_lt (hε_mono.trans_lt hεM)

end WeaklyDenseMainTheorem

/-! ### 2. Confirmed Erratum Counterexample on Complete Graphs (`non-sparse_iz.tex:122`) -/

section CompleteGraphErratum

private lemma edgeSet_ncard_completeGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← card_graphEdgeFinset]
  have huniv : graphEdgeFinset (⊤ : SimpleGraph (Fin n)) = Finset.univ := by
    ext e
    simp only [mem_graphEdgeFinset_iff, Finset.mem_univ, iff_true]
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    exact (SimpleGraph.top_adj u v).mpr (by simpa using he')
  rw [huniv, Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]

private lemma support_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).support = Set.univ := by
  ext u
  simp only [SimpleGraph.mem_support, SimpleGraph.top_adj, Set.mem_univ, iff_true]
  by_cases hu : u.1 = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h
    change u.1 = 1 at hval
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hval := congrArg Fin.val h
    change u.1 = 0 at hval
    omega

private lemma support_ncard_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).support.ncard = n := by
  rw [support_completeGraph hn, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma two_mul_edgeSet_ncard_le_support {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeSet.ncard ≤ G.support.ncard * (G.support.ncard - 1) := by
  classical
  let hfin := Set.toFinite G.support
  let s : Finset (Fin n) := hfin.toFinset
  have hs : s.card = G.support.ncard := (Set.ncard_eq_toFinset_card G.support hfin).symm
  let P : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p ↦ p.1 < p.2)
  let Q : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p ↦ p.2 < p.1)
  let D : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p ↦ p.1 = p.2)
  have hPQ_card : P.card = Q.card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
        rw [Finset.mem_product] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, hlt⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hmem, hlt⟩
        rw [Finset.mem_product] at hmem
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, hlt⟩, rfl⟩)
  have hD_card : D.card = s.card :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← h1, h, h2]))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
  have hPQ_disj : Disjoint P Q := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  have hPQD_disj : Disjoint (P ∪ Q) D := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have heq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hP | hQ
    · exact (Finset.mem_filter.mp hP).2.ne heq
    · exact (Finset.mem_filter.mp hQ).2.ne' heq
  have hPQD_eq : P ∪ Q ∪ D = s ×ˢ s := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, P, Q, D]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hP2 : 2 * P.card + s.card = s.card * s.card := by
    have hcard := congrArg Finset.card hPQD_eq
    rw [Finset.card_union_of_disjoint hPQD_disj, Finset.card_union_of_disjoint hPQ_disj,
      ← hPQ_card, hD_card, Finset.card_product] at hcard
    omega
  have hP_mul : 2 * P.card = s.card * (s.card - 1) := by
    cases hsc : s.card with
    | zero =>
      have hcard0 : P.card = 0 := by
        have hcard := congrArg Finset.card hPQD_eq
        rw [Finset.card_union_of_disjoint hPQD_disj, Finset.card_union_of_disjoint hPQ_disj,
          ← hPQ_card, hD_card, Finset.card_product, hsc] at hcard
        omega
      simp [hcard0]
    | succ m =>
      rw [Nat.succ_sub_one]
      rw [hsc] at hP2
      nlinarith [hP2]
  have hsurj : Set.SurjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      (P : Set (Fin n × Fin n)) G.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    have hu : u ∈ s := (Set.Finite.mem_toFinset hfin).mpr ⟨v, huv⟩
    have hv : v ∈ s := (Set.Finite.mem_toFinset hfin).mpr ⟨u, huv.symm⟩
    rcases lt_or_gt_of_ne huv.ne with h | h
    · exact ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩), rfl⟩
    · exact ⟨(v, u), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv, hu⟩, h⟩), Sym2.eq_swap⟩
  have hEdge_le : G.edgeSet.ncard ≤ P.card := by
    have hfinE := Set.toFinite G.edgeSet
    rw [Set.ncard_eq_toFinset_card G.edgeSet hfinE]
    exact Finset.card_le_card_of_surjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      fun e he ↦ hsurj ((Set.Finite.mem_toFinset hfinE).mp he)
  rw [← hs]
  omega

private lemma tendsto_nat_pred_div_two_log :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1) / (2 * Real.log (m : ℝ)))
      Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) / 8) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
      tendsto_natCast_atTop_atTop).congr (fun m ↦ by simp [Real.sqrt_eq_rpow])
      |>.atTop_div_const (by norm_num)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsqrt
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      conv_lhs => rw [← Real.mul_self_sqrt hm_pos.le]
      rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']; ring
    linarith
  have hnum : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hden : 2 * Real.log (m : ℝ) ≤ 4 * Real.sqrt (m : ℝ) := by linarith
  calc Real.sqrt (m : ℝ) / 8
      = ((m : ℝ) / 2) / (4 * Real.sqrt (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        field_simp [hsqrt_pos.ne']
        nlinarith
    _ ≤ ((m : ℝ) - 1) / (2 * Real.log (m : ℝ)) :=
        div_le_div₀ hm1_nn hnum (by positivity) hden

private lemma tendsto_log_div_pred_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) - 1))
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / (2 * Real.log (n : ℝ)))⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_nat_pred_div_two_log
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (((n : ℝ) - 1) / (2 * Real.log (n : ℝ)))⁻¹)
      Filter.atTop (nhds ((1 / 2 : ℝ) * 0)) := hdiv.const_mul (1 / 2)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  field_simp [hn1, hlog0]

/-- The sequence of complete graphs `K_n = (⊤ : SimpleGraph (Fin n))` is weakly dense
(`dfn:weak_dense`). -/
theorem isWeaklyDense_completeGraph :
    IsWeaklyDense (fun n ↦ (⊤ : SimpleGraph (Fin n))) := by
  rw [isWeaklyDense_def]
  refine tendsto_nat_pred_div_two_log.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [edgeSet_ncard_completeGraph, support_ncard_completeGraph hn, Nat.choose_two_right,
    Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
  push_cast [show 1 ≤ n by omega]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

/-- The only isomorphic copy of `K_n` on `Fin n` is `K_n` itself. -/
theorem isoCopies_completeGraph (n : ℕ) :
    isoCopies (⊤ : SimpleGraph (Fin n)) = {(⊤ : SimpleGraph (Fin n))} := by
  ext G
  rw [mem_isoCopies_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨iso⟩
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun huv ↦ G.ne_of_adj huv, fun huv ↦
      (iso.symm.map_rel_iff).mp (iso.symm.injective.ne huv)⟩
  · rintro rfl
    exact ⟨SimpleGraph.Iso.refl⟩

/-- Every planted-subgraph MMSE of `K_n` vanishes identically (`MMSE_n(p) = 0` for all `n, p`). -/
theorem plantedSubgraphMMSE_completeGraph_eq_zero (n : ℕ) (p : unitInterval) :
    plantedSubgraphMMSE n (⊤ : SimpleGraph (Fin n)) p = 0 := by
  classical
  let _ := isProbabilityMeasure_uniformOn_isoCopies (⊤ : SimpleGraph (Fin n))
  let _ : MeasurableSpace (SimpleGraph (Fin n) × SimpleGraph (Fin n)) := inferInstance
  have hms_top : MeasurableSet ({((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))} :
      Set (SimpleGraph (Fin n) × SimpleGraph (Fin n))) := by
    rw [show ({((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))} :
        Set (SimpleGraph (Fin n) × SimpleGraph (Fin n))) =
        ({(⊤ : SimpleGraph (Fin n))} : Set (SimpleGraph (Fin n))) ×ˢ
        ({(⊤ : SimpleGraph (Fin n))} : Set (SimpleGraph (Fin n))) by ext ⟨a, b⟩; simp]
    exact (measurableSet_singleton _).prod (measurableSet_singleton _)
  let μ := plantedSubgraphJoint n (⊤ : SimpleGraph (Fin n)) p
  have hmass1 : μ {((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))} = 1 := by
    have hreal : μ.real {((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))} = 1 := by
      rw [plantedSubgraphJoint_real_singleton,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨self_mem_isoCopies _, le_rfl⟩ h,
        isoCopies_completeGraph, Set.ncard_singleton, edgeSet_ncard_completeGraph, Nat.sub_self]
      simp
    rw [measureReal_def] at hreal
    have hne : μ {((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))} ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_one_iff _).mp hreal
  have hae_top : ∀ᵐ ω ∂μ, ω = ((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n))) := by
    rw [ae_iff]
    change μ ({((⊤ : SimpleGraph (Fin n)), (⊤ : SimpleGraph (Fin n)))}ᶜ) = 0
    rw [measure_compl hms_top (measure_ne_top _ _), measure_univ, hmass1, tsub_self]
  have hcond := plantedSubgraphJoint_condExp_ae_eq n (⊤ : SimpleGraph (Fin n)) p
  have hpost : subgraphPosteriorMeanVec n (⊤ : SimpleGraph (Fin n)) ⊤ =
      graphIndicatorVec n (⊤ : SimpleGraph (Fin n)) := by
    have hsub : isoCopiesSubgraphs n (⊤ : SimpleGraph (Fin n)) ⊤ =
        {(⊤ : SimpleGraph (Fin n))} := by
      ext G
      rw [mem_isoCopiesSubgraphs_iff, isoCopies_completeGraph, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_top⟩⟩
    have hcnt : subgraphPosteriorCount n (⊤ : SimpleGraph (Fin n)) ⊤ = 1 := by
      rw [subgraphPosteriorCount_def, hsub, Finset.card_singleton]
    rw [subgraphPosteriorMeanVec_def, hcnt, hsub]
    simp
  have hzero_ae :
      (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
        ‖graphIndicatorVec n ω.1 - μ[fun ω' ↦ graphIndicatorVec n ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hae_top, hcond] with ω hω1 hω2
    rw [← hω2, hω1, hpost, sub_self, norm_zero, sq, mul_zero]
  rw [plantedSubgraphMMSE_def, integral_congr_ae hzero_ae, integral_zero, mul_zero]

/-- Exact formula for `φ_q(K_n)` for `2 ≤ n` and `q ∈ [0, 1)`:
`φ_q(K_n) = n ^ (-2 / (n - 1))`. -/
theorem phiThresh_completeGraph_eq {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    phiThresh n (⊤ : SimpleGraph (Fin n)) q = (n : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) - 1)) := by
  have hrho : rhoThresh (⊤ : SimpleGraph (Fin n)) q = ((n - 1 : ℕ) : ℝ≥0∞) / 2 := by
    refine le_antisymm ?_ ?_
    · have hbot_card : (((⊥ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ)) ≤
          q * (((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ)) := by
        simpa using mul_nonneg hq.1 (Nat.cast_nonneg _)
      have h1 : rhoThresh (⊤ : SimpleGraph (Fin n)) q ≤
          ⨆ (J : SimpleGraph (Fin n)) (_ : (⊥ : SimpleGraph (Fin n)) < J)
            (_ : J ≤ (⊤ : SimpleGraph (Fin n))), rhoCut J (⊥ : SimpleGraph (Fin n)) := by
        rw [rhoThresh_def]
        exact iInf_le_of_le (⊥ : SimpleGraph (Fin n))
          (iInf_le_of_le bot_le (iInf_le_of_le hbot_card le_rfl))
      refine h1.trans (iSup₂_le fun J hJpos ↦ iSup_le fun _ ↦ ?_)
      have hdeg := two_mul_edgeSet_ncard_le_support J
      have hv_le : J.support.ncard ≤ n := by
        simpa using Set.ncard_le_ncard (Set.subset_univ J.support) (Set.toFinite _)
      have hmul_le : J.edgeSet.ncard * 2 ≤ (n - 1) * J.support.ncard := by
        have h1 : J.support.ncard * (J.support.ncard - 1) ≤ J.support.ncard * (n - 1) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hv_le 1)
        nlinarith
      rw [rhoCut_def, show J \ (⊥ : SimpleGraph (Fin n)) = J by ext a b; simp,
        SimpleGraph.support_bot, Set.sdiff_empty]
      have he_pos : 0 < J.edgeSet.ncard := edgeSet_ncard_lt_of_lt hJpos |>.trans_le' (by omega)
      have hv_pos : 0 < J.support.ncard := by
        by_contra hv0
        have hvz : J.support.ncard = 0 := by omega
        rw [hvz, Nat.mul_zero] at hmul_le
        omega
      have hv0' : (J.support.ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv_pos.ne'
      have h2' : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      rw [ENNReal.div_le_iff hv0' (ENNReal.natCast_ne_top _)]
      calc ((J.edgeSet.ncard : ℝ≥0∞)) ≤ (((n - 1 : ℕ) * J.support.ncard : ℕ) : ℝ≥0∞) / 2 := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl h2') (Or.inl (by norm_num))]
            exact_mod_cast hmul_le
        _ = ((n - 1 : ℕ) : ℝ≥0∞) / 2 * (J.support.ncard : ℝ≥0∞) := by
            rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    · refine le_iInf₂ fun S _ ↦ le_iInf fun hScard ↦ ?_
      have hk_pos : 0 < (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
        rw [edgeSet_ncard_completeGraph, Nat.choose_two_right]
        have hm1 : 0 < n - 1 := by omega
        have hge2 : 2 ≤ n * (n - 1) := by
          have : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn hm1
          omega
        exact Nat.div_pos hge2 (by norm_num)
      have hS_lt : S < (⊤ : SimpleGraph (Fin n)) := lt_of_le_of_ne le_top fun hEq ↦ by
        rw [hEq] at hScard
        have hkR : (0 : ℝ) < (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by exact_mod_cast hk_pos
        nlinarith [hq.2]
      refine le_trans ?_
        (le_iSup₂_of_le (⊤ : SimpleGraph (Fin n)) hS_lt (le_iSup_of_le le_rfl le_rfl))
      rw [rhoCut_def, edgeSet_sdiff_eq,
        Set.ncard_sdiff (SimpleGraph.edgeSet_mono le_top) (Set.toFinite _),
        edgeSet_ncard_completeGraph,
        Set.ncard_sdiff (SimpleGraph.support_mono le_top) (Set.toFinite _),
        support_ncard_completeGraph hn]
      set s := S.support.ncard
      have hs_le : s ≤ n := by
        simpa [s] using Set.ncard_le_ncard (Set.subset_univ S.support) (Set.toFinite _)
      by_cases hsn : s = n
      · have hlt : S.edgeSet.ncard < n.choose 2 := by
          rw [← edgeSet_ncard_completeGraph]
          exact edgeSet_ncard_lt_of_lt hS_lt
        have hne0 : ((n.choose 2 - S.edgeSet.ncard : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        rw [hsn, Nat.sub_self, Nat.cast_zero, ENNReal.div_zero hne0]
        exact le_top
      · have hs_lt : s < n := lt_of_le_of_ne hs_le hsn
        have hS_deg := two_mul_edgeSet_ncard_le_support S
        have htop_edges : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hS_le_top : S.edgeSet.ncard ≤ n.choose 2 := by
          rw [← edgeSet_ncard_completeGraph]
          exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top) (Set.toFinite _)
        have hmul_ge : (n - 1) * (n - s) ≤ (n.choose 2 - S.edgeSet.ncard) * 2 := by
          have h1 : (n - 1) * (n - s) + s * (s - 1) ≤ n * (n - 1) := by
            have hs1 : s - 1 ≤ n - 1 := by omega
            calc (n - 1) * (n - s) + s * (s - 1)
                ≤ (n - 1) * (n - s) + s * (n - 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left s hs1) _
              _ = (n - 1) * ((n - s) + s) := by ring
              _ = n * (n - 1) := by rw [Nat.sub_add_cancel hs_le, mul_comm]
          have h2 : 2 * S.edgeSet.ncard ≤ s * (s - 1) := hS_deg
          have h3 : (n - 1) * (n - s) ≤ 2 * n.choose 2 - 2 * S.edgeSet.ncard := by omega
          have h4 : 2 * n.choose 2 - 2 * S.edgeSet.ncard = (n.choose 2 - S.edgeSet.ncard) * 2 := by
            omega
          exact h3.trans_eq h4
        have hdiff_ne0 : ((n - s : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2' : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        rw [ENNReal.div_le_iff h2' (by norm_num)]
        calc ((n - 1 : ℕ) : ℝ≥0∞)
            = ((n - 1 : ℕ) : ℝ≥0∞) * (n - s : ℕ) / (n - s : ℕ) := by
              rw [ENNReal.mul_div_cancel_right hdiff_ne0 (ENNReal.natCast_ne_top _)]
          _ ≤ (2 * ((n.choose 2 - S.edgeSet.ncard : ℕ) : ℝ≥0∞)) / (n - s : ℕ) := by
              rw [ENNReal.div_le_iff hdiff_ne0 (ENNReal.natCast_ne_top _)]
              calc ((n - 1 : ℕ) : ℝ≥0∞) * (n - s : ℕ)
                  ≤ ((2 * (n.choose 2 - S.edgeSet.ncard) : ℕ) : ℝ≥0∞) := by
                    exact_mod_cast (by simpa [mul_comm] using hmul_ge :
                      (n - 1) * (n - s) ≤ 2 * (n.choose 2 - S.edgeSet.ncard))
                _ = 2 * ((n.choose 2 - S.edgeSet.ncard : ℕ) : ℝ≥0∞) := by
                    rw [Nat.cast_mul]; rfl
                _ = 2 * ((n.choose 2 - S.edgeSet.ncard : ℕ) : ℝ≥0∞) / (n - s : ℕ) *
                      (n - s : ℕ) := by
                    rw [ENNReal.div_mul_cancel hdiff_ne0 (ENNReal.natCast_ne_top _)]
          _ = (((n.choose 2 - S.edgeSet.ncard : ℕ) : ℝ≥0∞) / (n - s : ℕ)) * 2 := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [phiThresh_of_lt_one _ hq.2, hrho, edgeThresh_def]
  have hn1_ne0 : n - 1 ≠ 0 := by omega
  have hne0 : ((n - 1 : ℕ) : ℝ≥0∞) / 2 ≠ 0 :=
    (ENNReal.div_pos (Nat.cast_ne_zero.mpr hn1_ne0) (by norm_num)).ne'
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
  simp [neg_div]

/-- Explicit lower bound `n ^ (-2 / ((1 - q) * (n - 1))) ≤ φ_q(K_n)` for `2 ≤ n` and
`q ∈ [0, 1)`. -/
theorem phiThresh_completeGraph_ge {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (n : ℝ) ^ (-(2 : ℝ) / ((1 - q) * ((n : ℝ) - 1))) ≤
      phiThresh n (⊤ : SimpleGraph (Fin n)) q := by
  rw [phiThresh_completeGraph_eq hn hq]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden : 0 < (1 - q) * ((n : ℝ) - 1) := mul_pos h1q hn1
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (by norm_num) hden ?_
  exact mul_le_of_le_one_left hn1.le (sub_le_self 1 hq.1)

/-- For every `q ∈ [0, 1)`, `φ_q(K_n) → 1` as `n → ∞`. -/
theorem tendsto_phiThresh_completeGraph_one {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ phiThresh n (⊤ : SimpleGraph (Fin n)) q) Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(2 : ℝ) * (Real.log (n : ℝ) / ((n : ℝ) - 1))))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (by
        simpa only [mul_zero] using tendsto_log_div_pred_zero.const_mul (-2))
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [phiThresh_completeGraph_eq hn hq, Real.rpow_def_of_pos hn_pos]
  congr 1
  ring

/-- Confirmed Erratum #2 (`non-sparse_iz.tex:122`): `K_n` is weakly dense and satisfies
`φ_q(K_n) → 1` for `q ∈ [0, 1)`, yet for every `q ∈ [0, 1)` no sequence `p_n` has
`MMSE_n(p_n) → 1 - q`; and at `q = 1`, `φ_1(H_n) = 0` identically so no `p_n` has
`p_n / φ_1(H_n) → 1`. -/
theorem erratum_thm_wek_dense_completeGraph :
    IsWeaklyDense (fun n ↦ (⊤ : SimpleGraph (Fin n))) ∧
    (∀ q ∈ Set.Ico (0 : ℝ) 1, ¬ ∃ p : ℕ → unitInterval,
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (⊤ : SimpleGraph (Fin n)) (p n))
        Filter.atTop (nhds (1 - q))) ∧
    (∀ (H : (n : ℕ) → SimpleGraph (Fin n)), ¬ ∃ p : ℕ → unitInterval,
      Filter.Tendsto (fun n ↦ (p n : ℝ) / phiThresh n (H n) 1) Filter.atTop (nhds 1)) := by
  refine ⟨isWeaklyDense_completeGraph, fun q hq ⟨p, hp⟩ ↦ ?_, fun H ⟨p, hp⟩ ↦ ?_⟩
  · have hzero : Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (⊤ : SimpleGraph (Fin n)) (p n))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun n ↦ (plantedSubgraphMMSE_completeGraph_eq_zero n (p n)).symm)
    have heq := tendsto_nhds_unique hzero hp
    linarith [hq.2]
  · have hzero : Filter.Tendsto (fun n ↦ (p n : ℝ) / phiThresh n (H n) 1)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun n ↦ by simp [phiThresh_one])
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hp
    norm_num at heq

end CompleteGraphErratum

/-! ### 3. Piecewise Constancy of $\varphi_q$ and Plateau MMSE Characterization (`rem:MMSE`) -/

section RemarkMMSE

/-- Right-piecewise constancy of `φ_q` (`non-sparse_iz.tex:130-134`): for any finite graph `H`
and `q ∈ [0, 1)`, there exists `ε > 0` such that `φ_{q'} = φ_q` on `[q, q + ε)`. -/
theorem phiThresh_piecewise_const_right (n : ℕ) (H : SimpleGraph (Fin n)) {q : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∃ ε > 0, ∀ q' ∈ Set.Ico q (q + ε), phiThresh n H q' = phiThresh n H q := by
  by_cases hk : H.edgeSet.ncard = 0
  · refine ⟨1 - q, sub_pos.mpr hq.2, fun q' hq' ↦ ?_⟩
    have hq'1 : q' < 1 := by linarith [hq'.2]
    rw [phiThresh_of_lt_one H hq'1, phiThresh_of_lt_one H hq.2]
    congr 1
    simp [rhoThresh_def, hk]
  · have hk_pos : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let M : ℕ := Nat.floor (q * (H.edgeSet.ncard : ℝ))
    have hM_le : (M : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) :=
      Nat.floor_le (mul_nonneg hq.1 hk_pos.le)
    have hlt_M1 : q * (H.edgeSet.ncard : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    let ε : ℝ := min ((1 - q) / 2) (((M : ℝ) + 1 - q * (H.edgeSet.ncard : ℝ)) /
      (2 * (H.edgeSet.ncard : ℝ)))
    have hε_pos : 0 < ε :=
      lt_min (div_pos (sub_pos.mpr hq.2) (by norm_num))
        (div_pos (by linarith) (by positivity))
    refine ⟨ε, hε_pos, fun q' hq' ↦ ?_⟩
    have hq'1 : q' < 1 := by
      have : ε ≤ (1 - q) / 2 := min_le_left _ _
      linarith [hq'.2, hq.2]
    rw [phiThresh_of_lt_one H hq'1, phiThresh_of_lt_one H hq.2]
    congr 1
    have hq'k_lt : q' * (H.edgeSet.ncard : ℝ) < (M : ℝ) + 1 := by
      have hε_le : ε ≤ ((M : ℝ) + 1 - q * (H.edgeSet.ncard : ℝ)) / (2 * (H.edgeSet.ncard : ℝ)) :=
        min_le_right _ _
      have hmul_lt : q' * (H.edgeSet.ncard : ℝ) < (q + ε) * (H.edgeSet.ncard : ℝ) :=
        mul_lt_mul_of_pos_right hq'.2 hk_pos
      have hεk : ε * (H.edgeSet.ncard : ℝ) ≤ ((M : ℝ) + 1 - q * (H.edgeSet.ncard : ℝ)) / 2 := by
        calc ε * (H.edgeSet.ncard : ℝ)
            ≤ (((M : ℝ) + 1 - q * (H.edgeSet.ncard : ℝ)) / (2 * (H.edgeSet.ncard : ℝ))) *
                (H.edgeSet.ncard : ℝ) := mul_le_mul_of_nonneg_right hε_le hk_pos.le
          _ = ((M : ℝ) + 1 - q * (H.edgeSet.ncard : ℝ)) / 2 := by
              field_simp [hk_pos.ne']
      linarith
    have hiff : ∀ S : SimpleGraph (Fin n),
        ((S.edgeSet.ncard : ℝ) ≤ q' * (H.edgeSet.ncard : ℝ)) ↔
        ((S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)) := fun S ↦ by
      refine ⟨fun hS ↦ ?_, fun hS ↦ hS.trans (mul_le_mul_of_nonneg_right hq'.1 hk_pos.le)⟩
      have hlt_nat : S.edgeSet.ncard < M + 1 := by exact_mod_cast (hS.trans_lt hq'k_lt)
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt_nat)).trans hM_le
    simp only [rhoThresh_def]
    refine iInf_congr fun S ↦ iInf_congr fun _ ↦ ?_
    exact iInf_congr_Prop (hiff S) fun _ ↦ rfl

/-- On each onion interval `[|J^(t)| / |H|, |J^(t+1)| / |H|)`, `φ_q` is constant and equal to
`edgeThresh n (ρ(J^(t+1) | J^(t)))` (`lem:onion-universality`(b), `rem:MMSE`). -/
theorem phiThresh_const_on_onionInterval {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) {t : ℕ} (ht : t < onionLength H) {q : ℝ}
    (hq : q ∈ Set.Ico (((onionLayer H t).edgeSet.ncard : ℝ) / (H.edgeSet.ncard : ℝ))
      (((onionLayer H (t + 1)).edgeSet.ncard : ℝ) / (H.edgeSet.ncard : ℝ))) :
    phiThresh n H q = edgeThresh n (rhoCut (onionLayer H (t + 1)) (onionLayer H t)) := by
  have hk_pos : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr hH
  have hle_H : (onionLayer H (t + 1)).edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (onionLayer_le H (t + 1))) (Set.toFinite _)
  have hq1 : q < 1 := by
    have h1 : ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) / (H.edgeSet.ncard : ℝ) ≤ 1 :=
      (div_le_one hk_pos).mpr (Nat.cast_le.mpr hle_H)
    exact lt_of_lt_of_le hq.2 h1
  have hlo : ((onionLayer H t).edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) :=
    (div_le_iff₀ hk_pos).mp hq.1
  have hhi : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) :=
    (lt_div_iff₀ hk_pos).mp hq.2
  exact (phiThresh_eq_onionLayer hH hq1 ht hlo hhi).1

private noncomputable def smallCliqueSize (n : ℕ) : ℕ :=
  min n (max 2 (Nat.floor (Real.sqrt (Real.log (n : ℝ)))))

private def cliqueSubgraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.1 < m ∧ v.1 < m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma smallCliqueSize_tendsto :
    Filter.Tendsto smallCliqueSize Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hsqrt (B + 1 : ℝ)
  refine ⟨max N₁ (max B 4), fun n hn ↦ ?_⟩
  have hnB : B ≤ n := (le_max_left B 4).trans ((le_max_right N₁ _).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hm_ge : B ≤ Nat.floor (Real.sqrt (Real.log (n : ℝ))) :=
    Nat.le_floor (by linarith [hN₁ n hnN₁])
  exact le_min hnB (hm_ge.trans (le_max_right _ _))

private lemma support_cliqueSubgraph {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (cliqueSubgraph n m).support = {u : Fin n | u.1 < m} := by
  ext u
  simp only [SimpleGraph.mem_support, cliqueSubgraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, _, hu, _⟩; exact hu
  · intro hu
    by_cases hu0 : u.1 = 0
    · have h1n : 1 < n := by omega
      refine ⟨⟨1, h1n⟩, fun h ↦ ?_, hu, by simp; omega⟩
      have hval := congrArg Fin.val h
      change u.1 = 1 at hval
      omega
    · have h0n : 0 < n := by omega
      refine ⟨⟨0, h0n⟩, fun h ↦ ?_, hu, by simp; omega⟩
      have hval := congrArg Fin.val h
      change u.1 = 0 at hval
      omega

private lemma support_ncard_cliqueSubgraph {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (cliqueSubgraph n m).support.ncard = m := by
  rw [support_cliqueSubgraph hm2 hmn]
  have heq : {u : Fin n | u.1 < m} =
      (Fin.castLEEmb hmn : Fin m ↪ Fin n) '' Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Fin.coe_castLEEmb]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨v, hv⟩ ↦ hv ▸ v.2⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castLEEmb hmn).injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma edgeSet_ncard_cliqueSubgraph {n m : ℕ} (hmn : m ≤ n) :
    (cliqueSubgraph n m).edgeSet.ncard = m.choose 2 := by
  have heq : (cliqueSubgraph n m).edgeSet =
      (Fin.castLEEmb hmn).sym2Map '' (⊤ : SimpleGraph (Fin m)).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, cliqueSubgraph, Set.mem_image,
      Function.Embedding.sym2Map_apply]
    constructor
    · rintro ⟨hne, hu, hv⟩
      refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), fun h ↦ hne ?_, by simp [Sym2.map_mk]⟩
      have hval := congrArg Fin.val h
      exact Fin.ext hval
    · rintro ⟨e', he', heq'⟩
      induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Fin.castLEEmb_apply, Sym2.eq_iff] at heq'
      have hne : a ≠ b := by simpa using he'
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)), a.2, b.2⟩
      · exact ⟨fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)).symm, b.2, a.2⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castLEEmb hmn).sym2Map.injective,
    edgeSet_ncard_completeGraph]

private lemma auxSmallClique_isWeaklyDense :
    IsWeaklyDense (fun n ↦ cliqueSubgraph n (smallCliqueSize n)) := by
  rw [isWeaklyDense_def]
  have hcomp : Filter.Tendsto
      (fun n ↦ ((smallCliqueSize n : ℝ) - 1) / (2 * Real.log (smallCliqueSize n : ℝ)))
      Filter.atTop Filter.atTop :=
    tendsto_nat_pred_div_two_log.comp smallCliqueSize_tendsto
  refine hcomp.congr' ?_
  have hge2 : ∀ᶠ n in Filter.atTop, 2 ≤ smallCliqueSize n :=
    smallCliqueSize_tendsto.eventually_ge_atTop 2
  filter_upwards [hge2] with n hm2
  have hmn : smallCliqueSize n ≤ n := min_le_left _ _
  rw [edgeSet_ncard_cliqueSubgraph hmn, support_ncard_cliqueSubgraph hm2 hmn,
    Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num)]
  push_cast [show 1 ≤ smallCliqueSize n by omega]
  have hm0 : (smallCliqueSize n : ℝ) ≠ 0 := by exact_mod_cast (by omega : smallCliqueSize n ≠ 0)
  field_simp [hm0]

private lemma phiThresh_auxSmallClique_zero_tendsto :
    Filter.Tendsto (fun n ↦ phiThresh n (cliqueSubgraph n (smallCliqueSize n)) 0)
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ -Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp <|
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Filter.Eventually.of_forall fun n ↦ phiThresh_nonneg n _ 0) ?_
  have hsqrt_le : ∀ᶠ n : ℕ in Filter.atTop, Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hlog_nn]
      have h1 := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith : (n : ℝ) - 1 ≤ n)
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact h1.trans h2
    exact le_of_sq_le_sq hsq hn_pos.le
  have hfloor_ge2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ Nat.floor (Real.sqrt (Real.log (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (55 : ℕ)] with n hn
    refine Nat.le_floor ?_
    have h55 : Real.exp 4 < 55 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : (Real.exp 1) ^ 2 < 2.7182818286 ^ 2 := by nlinarith
      nlinarith
    have h4lt : 4 < Real.log (n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < n))]
      exact h55.trans_le (by exact_mod_cast hn)
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  filter_upwards [Filter.eventually_ge_atTop (55 : ℕ), hsqrt_le, hfloor_ge2] with n hn hsn hf2
  let m := smallCliqueSize n
  have hm_eq : m = Nat.floor (Real.sqrt (Real.log (n : ℝ))) := by
    have hm1 : max 2 (Nat.floor (Real.sqrt (Real.log (n : ℝ)))) =
        Nat.floor (Real.sqrt (Real.log (n : ℝ))) := max_eq_right hf2
    have hle_n : Nat.floor (Real.sqrt (Real.log (n : ℝ))) ≤ n :=
      Nat.floor_le_of_le (hsn.trans_eq rfl)
    dsimp only [m, smallCliqueSize]
    rw [hm1, min_eq_right hle_n]
  have hm2 : 2 ≤ m := hm_eq ▸ hf2
  have hmn : m ≤ n := min_le_left _ _
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [hm_eq]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hrho_le : rhoThresh (cliqueSubgraph n m) 0 ≤ ((m - 1 : ℕ) : ℝ≥0∞) / 2 := by
    have hbot_card : (((⊥ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ)) ≤
        (0 : ℝ) * (((cliqueSubgraph n m).edgeSet.ncard : ℝ)) := by simp
    have h1 : rhoThresh (cliqueSubgraph n m) 0 ≤
        ⨆ (J : SimpleGraph (Fin n)) (_ : (⊥ : SimpleGraph (Fin n)) < J)
          (_ : J ≤ cliqueSubgraph n m), rhoCut J (⊥ : SimpleGraph (Fin n)) := by
      rw [rhoThresh_def]
      exact iInf_le_of_le (⊥ : SimpleGraph (Fin n))
        (iInf_le_of_le bot_le (iInf_le_of_le hbot_card le_rfl))
    refine h1.trans (iSup₂_le fun J hJpos ↦ iSup_le fun hJH ↦ ?_)
    have hdeg := two_mul_edgeSet_ncard_le_support J
    have hv_le : J.support.ncard ≤ m := by
      rw [← support_ncard_cliqueSubgraph hm2 hmn]
      exact Set.ncard_le_ncard (SimpleGraph.support_mono hJH) (Set.toFinite _)
    have hmul_le : J.edgeSet.ncard * 2 ≤ (m - 1) * J.support.ncard := by
      have h1 : J.support.ncard * (J.support.ncard - 1) ≤ J.support.ncard * (m - 1) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hv_le 1)
      nlinarith
    rw [rhoCut_def, show J \ (⊥ : SimpleGraph (Fin n)) = J by ext a b; simp,
      SimpleGraph.support_bot, Set.sdiff_empty]
    have he_pos : 0 < J.edgeSet.ncard := edgeSet_ncard_lt_of_lt hJpos |>.trans_le' (by omega)
    have hv_pos : 0 < J.support.ncard := by
      by_contra hv0
      have hvz : J.support.ncard = 0 := by omega
      rw [hvz, Nat.mul_zero] at hmul_le
      omega
    have hv0' : (J.support.ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have h2' : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [ENNReal.div_le_iff hv0' (ENNReal.natCast_ne_top _)]
    calc ((J.edgeSet.ncard : ℝ≥0∞)) ≤ (((m - 1 : ℕ) * J.support.ncard : ℕ) : ℝ≥0∞) / 2 := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl h2') (Or.inl (by norm_num))]
          exact_mod_cast hmul_le
      _ = ((m - 1 : ℕ) : ℝ≥0∞) / 2 * (J.support.ncard : ℝ≥0∞) := by
          rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  have hn1 : 1 ≤ n := by omega
  have hphi_le : phiThresh n (cliqueSubgraph n m) 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / ((m : ℝ) - 1)) := by
    rw [phiThresh_of_lt_one _ zero_lt_one]
    refine (edgeThresh_mono hn1 hrho_le).trans_eq ?_
    have hm1_ne0 : m - 1 ≠ 0 := by omega
    have hne0 : ((m - 1 : ℕ) : ℝ≥0∞) / 2 ≠ 0 :=
      (ENNReal.div_pos (Nat.cast_ne_zero.mpr hm1_ne0) (by norm_num)).ne'
    rw [edgeThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
    simp [neg_div]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hm1_le : (m : ℝ) - 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by linarith
  have hexp_le : -((2 : ℝ) * Real.log (n : ℝ) / ((m : ℝ) - 1)) ≤
      -Real.sqrt (Real.log (n : ℝ)) := by
    rw [neg_le_neg_iff]
    have h1 : Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      have hs : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      rw [eq_div_iff hs, Real.mul_self_sqrt hlog_pos.le]
    have h2 : Real.log (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left hlog_pos.le hm1_pos hm1_le
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hle_two : Real.log (n : ℝ) / ((m : ℝ) - 1) ≤ 2 * Real.log (n : ℝ) / ((m : ℝ) - 1) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg hlog_pos.le hm1_pos.le) (by norm_num)
    exact h1 ▸ h2.trans hle_two
  refine hphi_le.trans ?_
  rw [Real.rpow_def_of_pos hn_pos, show Real.log (n : ℝ) * (-(2 : ℝ) / ((m : ℝ) - 1)) =
      -((2 : ℝ) * Real.log (n : ℝ) / ((m : ℝ) - 1)) by ring]
  exact Real.exp_le_exp.mpr hexp_le

private lemma IsWeaklyDense.if_splice {H₁ H₂ : (n : ℕ) → SimpleGraph (Fin n)}
    (h1 : IsWeaklyDense H₁) (h2 : IsWeaklyDense H₂) (P : ℕ → Prop) [DecidablePred P] :
    IsWeaklyDense (fun n ↦ if P n then H₁ n else H₂ n) := by
  rw [isWeaklyDense_def, Filter.tendsto_atTop] at h1 h2 ⊢
  intro C
  filter_upwards [h1 C, h2 C] with n hn1 hn2
  split_ifs
  · exact hn1
  · exact hn2

/-- Remark `rem:MMSE` (`non-sparse_iz.tex:127-153`, sequential interval form): whenever `H_n` is
weakly dense, `0 ≤ q_lo n < q_hi n ≤ 1`, `φ_q` is constant on `[q_lo n, q_hi n)` eventually, and
`(1 + δ) * φ_{q_hi} ≤ p_n ≤ (1 - δ) * φ_{q_lo}` eventually (`δ > 0`), we have
`MMSE_n(p_n) - (1 - q_hi n) → 0`. -/
theorem rem_MMSE_interval {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q_lo q_hi : ℕ → ℝ} (hq_lo : ∀ᶠ n in Filter.atTop, 0 ≤ q_lo n)
    (hq_lt : ∀ᶠ n in Filter.atTop, q_lo n < q_hi n)
    (hq_hi : ∀ᶠ n in Filter.atTop, q_hi n ≤ 1)
    (hconst : ∀ᶠ n in Filter.atTop, ∀ q ∈ Set.Ico (q_lo n) (q_hi n),
      phiThresh n (H n) q = phiThresh n (H n) (q_lo n))
    {p : ℕ → unitInterval} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ᶠ n in Filter.atTop,
      (1 + δ) * phiThresh n (H n) (q_hi n) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (1 - δ) * phiThresh n (H n) (q_lo n)) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n) - (1 - q_hi n))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  by_cases hδ1 : 1 ≤ δ
  · have hev : ∀ᶠ n in Filter.atTop,
        |plantedSubgraphMMSE n (H n) (p n) - (1 - q_hi n) - 0| < η := by
      filter_upwards [hH.eventually_edgeSet_ncard_pos, hq_lo, hq_lt, hq_hi, hp] with
        n hk hlo hlt hhi hpn
      have hqhi1 : q_hi n = 1 := by
        by_contra hne
        have hq_lt1 : q_hi n < 1 := lt_of_le_of_ne hhi hne
        have hphi_pos : 0 < phiThresh n (H n) (q_hi n) := by
          rw [← phiTildeThresh_eq_phiThresh (H n) (hlo.trans hlt.le)]
          exact phiTildeThresh_pos hk (hlo.trans hlt.le) hq_lt1
        have hleft : 0 < (1 + δ) * phiThresh n (H n) (q_hi n) := mul_pos (by linarith) hphi_pos
        have hright : (1 - δ) * phiThresh n (H n) (q_lo n) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (phiThresh_nonneg n (H n) (q_lo n))
        linarith [hpn.1, hpn.2]
      have hp0 : p n = 0 := by
        have hright : (1 - δ) * phiThresh n (H n) (q_lo n) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (phiThresh_nonneg n (H n) (q_lo n))
        exact Subtype.ext (le_antisymm (hpn.2.trans hright) (p n).2.1)
      rw [hp0, plantedSubgraphMMSE_zero_prob, hqhi1]
      simpa using hη
    exact Filter.eventually_atTop.mp hev
  · push Not at hδ1
    have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ, hδ1⟩
    let q' : ℕ → ℝ := fun n ↦ max (q_lo n) (q_hi n - η / 2)
    have hq'_mem : ∀ᶠ n in Filter.atTop, q' n ∈ Set.Ico (0 : ℝ) 1 := by
      filter_upwards [hq_lo, hq_lt, hq_hi] with n hlo hlt hhi
      refine ⟨hlo.trans (le_max_left _ _), ?_⟩
      exact (max_lt hlt (by linarith)).trans_le hhi
    have hp'_upper : ∀ᶠ n in Filter.atTop,
        (p n : ℝ) ≤ (1 - δ) * phiTildeThresh n (H n) (q' n) := by
      filter_upwards [hq_lo, hq_lt, hq_hi, hconst, hp] with n hlo hlt hhi hc hpn
      have hq'Ico : q' n ∈ Set.Ico (q_lo n) (q_hi n) :=
        ⟨le_max_left _ _, max_lt hlt (by linarith)⟩
      rw [phiTildeThresh_eq_phiThresh (H n) (hlo.trans (le_max_left _ _)), hc (q' n) hq'Ico]
      exact hpn.2
    have hupper := thm_lem_ease_seq hH hq'_mem hδ_Ioo hp'_upper (η / 4) (by linarith)
    classical
    let H' : (n : ℕ) → SimpleGraph (Fin n) := fun n ↦
      if q_hi n < 1 then H n else cliqueSubgraph n (smallCliqueSize n)
    have hH' : IsWeaklyDense H' := hH.if_splice auxSmallClique_isWeaklyDense _
    let q'' : ℕ → ℝ := fun n ↦ if q_hi n < 1 then q_hi n else 0
    let p'' : ℕ → unitInterval := fun n ↦ if q_hi n < 1 then p n else 1
    have hq''_mem : ∀ᶠ n in Filter.atTop, q'' n ∈ Set.Ico (0 : ℝ) 1 := by
      filter_upwards [hq_lo, hq_lt] with n hlo hlt
      dsimp only [q'']
      split_ifs with hlt1
      · exact ⟨hlo.trans hlt.le, hlt1⟩
      · exact ⟨le_rfl, zero_lt_one⟩
    have hsmall_ev : ∀ᶠ n in Filter.atTop,
        (1 + δ) * phiThresh n (cliqueSubgraph n (smallCliqueSize n)) 0 ≤ 1 := by
      have ht := phiThresh_auxSmallClique_zero_tendsto.eventually_le_const
        (by positivity : (0 : ℝ) < (1 + δ)⁻¹)
      filter_upwards [ht] with n hn
      have h1 : (1 + δ) * phiThresh n (cliqueSubgraph n (smallCliqueSize n)) 0 ≤
          (1 + δ) * (1 + δ)⁻¹ := mul_le_mul_of_nonneg_left hn (by positivity)
      exact h1.trans_eq (mul_inv_cancel₀ (by linarith))
    have hp''_lower : ∀ᶠ n in Filter.atTop,
        (1 + δ) * phiThresh n (H' n) (q'' n) ≤ (p'' n : ℝ) := by
      filter_upwards [hp, hsmall_ev] with n hpn hsm
      dsimp only [H', q'', p'']
      split_ifs with hlt1
      · exact hpn.1
      · exact hsm
    have hlower := thm_lem_difficulty_seq hH' hq''_mem hδ hp''_lower (η / 2) (half_pos hη)
    have hev : ∀ᶠ n in Filter.atTop,
        |plantedSubgraphMMSE n (H n) (p n) - (1 - q_hi n) - 0| < η := by
      filter_upwards [hupper, hlower] with n hup hlow
      have hup' : plantedSubgraphMMSE n (H n) (p n) ≤ 1 - q_hi n + (3 * η / 4) := by
        have hq'_ge : q_hi n - η / 2 ≤ q' n := le_max_right _ _
        linarith
      have hlow' : 1 - q_hi n - η / 2 ≤ plantedSubgraphMMSE n (H n) (p n) := by
        by_cases hlt1 : q_hi n < 1
        · have hlow_eq : q'' n = q_hi n ∧ H' n = H n ∧ p'' n = p n := by
            simp [q'', H', p'', hlt1]
          rw [hlow_eq.1, hlow_eq.2.1, hlow_eq.2.2] at hlow
          exact hlow
        · have hge1 : 1 ≤ q_hi n := le_of_not_gt hlt1
          linarith [plantedSubgraphMMSE_nonneg n (H n) (p n)]
      rw [sub_zero, abs_lt]
      constructor <;> linarith
    exact Filter.eventually_atTop.mp hev

/-- Constant-endpoint form of `rem_MMSE_interval` (`non-sparse_iz.tex:137-144`). -/
theorem rem_MMSE_interval_const {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {q_lo q_hi : ℝ} (hq_lo : 0 ≤ q_lo) (hq_lt : q_lo < q_hi) (hq_hi : q_hi ≤ 1)
    (hconst : ∀ᶠ n in Filter.atTop, ∀ q ∈ Set.Ico q_lo q_hi,
      phiThresh n (H n) q = phiThresh n (H n) q_lo)
    {p : ℕ → unitInterval} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ᶠ n in Filter.atTop,
      (1 + δ) * phiThresh n (H n) q_hi ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (1 - δ) * phiThresh n (H n) q_lo) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds (1 - q_hi)) := by
  have ht := rem_MMSE_interval hH (Filter.Eventually.of_forall fun _ ↦ hq_lo)
    (Filter.Eventually.of_forall fun _ ↦ hq_lt) (Filter.Eventually.of_forall fun _ ↦ hq_hi)
    hconst hδ hp
  have ht' : Filter.Tendsto (fun n ↦ (plantedSubgraphMMSE n (H n) (p n) - (1 - q_hi)) + (1 - q_hi))
      Filter.atTop (nhds (0 + (1 - q_hi))) := ht.add tendsto_const_nhds
  simpa using ht'

/-- Supercritical saturation in `rem:MMSE` (`non-sparse_iz.tex:141, 144`): if
`p_n ≥ (1 + δ) * φ_0(H_n)` eventually for some `δ > 0`, then `MMSE_n(p_n) → 1`. -/
theorem rem_MMSE_above_zero {H : (n : ℕ) → SimpleGraph (Fin n)} (hH : IsWeaklyDense H)
    {p : ℕ → unitInterval} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ᶠ n in Filter.atTop, (1 + δ) * phiThresh n (H n) 0 ≤ (p n : ℝ)) :
    Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlow := thm_lem_difficulty_seq hH (Filter.Eventually.of_forall fun _ ↦
    (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)) hδ hp (η / 2) (half_pos hη)
  refine Filter.eventually_atTop.mp (hlow.mono fun n hn ↦ ?_)
  have hle1 : plantedSubgraphMMSE n (H n) (p n) ≤ 1 := plantedSubgraphMMSE_le_one n (H n) (p n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end RemarkMMSE

end Papers.arxiv_2503_15723
