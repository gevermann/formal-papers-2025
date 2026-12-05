module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06771.DriftConcentration
public import Papers.arxiv_2501_06771.Modularity
public import Papers.arxiv_2501_06771.VolumeConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_06771.AnalyticEstimates

/-!
# Edge Concentration, Modularity Upper Bounds, and Vanishing Modularity for `paGraph`

This module combines the uniform volume and predictable edge-drift concentration estimates with
the Dinh–Thai subset-discrepancy bound to establish uniform high-probability concentration of
internal-edge and cut-edge counts, the asymptotic `O(\sqrt{\ln h / h})` and explicit decimal
modularity upper bounds for preferential attachment multigraphs `paGraph`, the resolution of the
vanishing modularity conjecture, the bridge from the open `\Theta(1/\sqrt{h})` scaling
conjecture, and an intended-domain joint non-vacuity witness at `h = 850`, all proved in Lean
with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».edges_concentration`: uniform `1 - o(1)` concentration of
  `e(S)` around `μ(\tilde{S})^2` with error `(1 + ε) g_E(h) M / √h`.
* `Papers.«arxiv-2501.06771».edges_between_concentration`: uniform `1 - o(1)` concentration of
  cut edges `e(S, V \setminus S)` around `2 μ(\tilde{S}) (√M - μ(\tilde{S}))` with error
  `(1 + ε) ((3/2) g_V(h) + √(2 ln 2)) M / √h`.
* `Papers.«arxiv-2501.06771».modularity_paGraph_upper_bound`: high-probability modularity upper
  bound `(1 + ε) f(h) / √h` for every `h ≥ 1` and `ε > 0`.
* `Papers.«arxiv-2501.06771».modularity_paGraph_decimal_upper_bound`: explicit decimal
  high-probability modularity upper bound `(3.54 √(ln h + 0.62) + 19.49) / √h`.
* `Papers.«arxiv-2501.06771».modularity_paGraph_vanishes`,
  `Papers.«arxiv-2501.06771».modularity_paGraph_vanishes_of_thetaConjecture`: resolution of
  vanishing modularity as `h → ∞` and conditional vanishing from the `Θ(1/√h)` scaling
  conjecture.
* `Papers.«arxiv-2501.06771».exists_paGraph_concentration_and_nontrivial_modularity_witness`:
  intended-domain joint non-vacuity witness at `h = 850`.

## Source correspondence

* `modularity_PA.tex` (`arXiv:2501.06771`):
  `\label{thm:edges_concentration}` (lines 306--319, 1053--1119),
  `\label{thm:edges_between_concentration}` (lines 321--330, 1120),
  `\label{thm:main}` (lines 217--234, 1267--1306),
  `\label{cor:main}` (lines 241--246, 1310--1312),
  `\label{conj:mod->0}` (lines 209--211, 216, 1356), and
  `\label{conj:mod_theta}` (lines 212--214, 216, 1356--1357).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology Asymptotics ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Measure intersection helper and log-prefix sequence -/

private lemma tendsto_measureReal_inter_one {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (Ω n)}
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (htA : Tendsto (fun n ↦ (μ n).real (A n)) l (𝓝 1))
    (htB : Tendsto (fun n ↦ (μ n).real (B n)) l (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (htA.add htB).sub_const 1) tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hca : (μ n).real (A n)ᶜ = 1 - (μ n).real (A n) := by
    rw [measureReal_compl (hA n), probReal_univ]
  have hcb : (μ n).real (B n)ᶜ = 1 - (μ n).real (B n) := by
    rw [measureReal_compl (hB n), probReal_univ]
  have hcab : (μ n).real (A n ∩ B n)ᶜ = 1 - (μ n).real (A n ∩ B n) := by
    rw [measureReal_compl ((hA n).inter (hB n)), probReal_univ]
  have hunion : (μ n).real ((A n)ᶜ ∪ (B n)ᶜ) ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ :=
    measureReal_union_le (A n)ᶜ (B n)ᶜ
  rw [← Set.compl_inter, hcab, hca, hcb] at hunion
  linarith

private lemma eventually_log_prefix_mem_Icc {h : ℕ} (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, h * ⌊Real.logb 2 (n : ℝ)⌋₊ ∈ Set.Icc 1 (h * n) ∧
      h ∣ h * ⌊Real.logb 2 (n : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hfl : ⌊Real.logb 2 (n : ℝ)⌋₊ ∈ Set.Icc 1 n := by
    rw [floor_logb_two_eq_nat_log]
    exact ⟨(by decide : Nat.log 2 2 = 1) ▸ Nat.log_mono_right hn2, nat_log_two_le_self n⟩
  exact ⟨⟨hh.trans (Nat.le_mul_of_pos_right h hfl.1), Nat.mul_le_mul_left h hfl.2⟩,
    dvd_mul_right h _⟩

/-! ### Uniform internal-edge and cut-edge concentration -/

/-- Uniform high-probability internal-edge concentration on `paGraph h n`: for every `h ≥ 1` and
`ε > 0`, with probability tending to `1` as `n → ∞`, every vertex subset `S ⊆ V(paGraph h n ω)`
satisfies `|e(S) - μ(\tilde{S})^2| ≤ (1 + ε) g_E(h) (h n) / √h`. -/
theorem edges_concentration {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).innerEdges S : ℝ) -
          muMeasure (h * n) (paMiniVertices h n S) ^ 2| ≤
        (1 + ε) * gEdge h * ((h * n : ℕ) : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  have hV := vol_concentration_all_steps_treeVolProcess hh (half_pos hε)
  have hE := innerEdges_sub_drift_concentration hh (eventually_log_prefix_mem_Icc hh) (half_pos hε)
  have hVE := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (h * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) hV hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hVE tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [innerEdges_sub_muMeasure_sq_eventually hh hε] with n himp
  exact measureReal_mono fun ω ⟨hωV, hωE⟩ ↦ himp ω hωV hωE

/-- Uniform high-probability cut-edge concentration on `paGraph h n`: for every `h ≥ 1` and
`ε > 0`, with probability tending to `1` as `n → ∞`, every vertex subset `S ⊆ V(paGraph h n ω)`
satisfies `|e(S, V \setminus S) - 2 μ(\tilde{S}) (√(h n) - μ(\tilde{S}))| ≤
(1 + ε) ((3 / 2) g_V(h) + √(2 ln 2)) (h n) / √h`. -/
theorem edges_between_concentration {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
          2 * muMeasure (h * n) (paMiniVertices h n S) *
            (Real.sqrt ((h * n : ℕ) : ℝ) - muMeasure (h * n) (paMiniVertices h n S))| ≤
        (1 + ε) * ((3 / 2) * gVol h + Real.sqrt (2 * Real.log 2)) *
          ((h * n : ℕ) : ℝ) / Real.sqrt h})
      atTop (𝓝 1) := by
  have hV := vol_concentration_all_steps_treeVolProcess hh (half_pos hε)
  have hE := edgesBetween_sub_drift_concentration hh
    ((eventually_log_prefix_mem_Icc hh).mono fun _ h ↦ h.1) (half_pos hε)
  have hVE := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (h * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) hV hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hVE tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [edgesBetween_sub_muMeasure_eventually hh hε] with n himp
  exact measureReal_mono fun ω ⟨hωV, hωE⟩ ↦ himp ω hωV hωE

/-! ### Main modularity upper bound, decimal corollary, and vanishing modularity -/

private lemma modularity_subset_bound_of_concentration {h n : ℕ} (hh : 4 ≤ h) (hn : 1 ≤ n)
    {ε δ : ℝ} (hδε : δ ≤ ε / 2) (hδ_pos : 0 < δ)
    (hδ_gv : (1 + δ) * gVol h ≤ 2 * Real.sqrt h)
    (herr : (1 + δ) * gVol h / (2 * Real.sqrt ((h * n : ℕ) : ℝ) * Real.sqrt h) ≤
      (ε / 2) * (fMod h / 4) / Real.sqrt h)
    {ω : PATrajectory (h * n)}
    (hωV : ∀ S ⊆ V(paGraph h n ω),
      |((paGraph h n ω).volume S : ℝ) -
        2 * Real.sqrt ((h * n : ℕ) : ℝ) * muMeasure (h * n) (paMiniVertices h n S)| ≤
        (1 + δ) * gVol h * ((h * n : ℕ) : ℝ) / Real.sqrt h)
    (hωE : ∀ S ⊆ V(paGraph h n ω),
      |((paGraph h n ω).innerEdges S : ℝ) -
        muMeasure (h * n) (paMiniVertices h n S) ^ 2| ≤
        (1 + δ) * gEdge h * ((h * n : ℕ) : ℝ) / Real.sqrt h) :
    (paGraph h n ω).modularity ≤ (1 + ε) * fMod h / Real.sqrt h := by
  have hh1 : 1 ≤ h := by omega
  let M : ℕ := h * n
  have hM1 : 1 ≤ M := Nat.mul_pos hh1 hn
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set sh : ℝ := Real.sqrt h
  set sM : ℝ := Real.sqrt (M : ℝ)
  have hsh_pos : 0 < sh := Real.sqrt_pos.mpr hh_pos
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
  have hsh_sq : sh ^ 2 = (h : ℝ) := Real.sq_sqrt hh_pos.le
  have hsM_sq : sM ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
  have hgv_nn : 0 ≤ gVol h := (gVol_pos h).le
  have hfm_pos : 0 < fMod h := fMod_pos hh1
  have hedgeG : ((paGraph h n ω).edgeCount : ℝ) = (M : ℝ) := by
    exact_mod_cast edgeCount_paGraph hh1 ω
  have hvolG : ((paGraph h n ω).graphVolume : ℝ) = 2 * (M : ℝ) := by
    exact_mod_cast graphVolume_paGraph hh1 ω
  have hf_split : (fMod h / 4) / sh =
      gEdge h / sh + gVol h / sh - gVol h ^ 2 / (4 * (h : ℝ)) := by
    rw [fMod_eq_four_gEdge_add]
    change (4 * gEdge h + 4 * gVol h - gVol h ^ 2 / sh) / 4 / sh = _
    rw [← hsh_sq]
    field_simp [hsh_pos.ne']
  have hmod_le : (paGraph h n ω).modularity ≤ 4 * ((1 + ε) * (fMod h / 4) / sh) := by
    refine modularity_le_four_mul_of_forall_subset fun S hS ↦ ?_
    rw [hedgeG, hvolG]
    let mS := paMiniVertices h n S
    let μ : ℝ := muMeasure M mS
    let eS : ℝ := ((paGraph h n ω).innerEdges S : ℝ)
    let vS : ℝ := ((paGraph h n ω).volume S : ℝ)
    have hμ_nn : 0 ≤ μ := muMeasure_nonneg M mS
    have hμ_le : μ ≤ sM + 1 / 2 := muMeasure_le_sqrt_add_half hM1 mS
    have hv_lo : 2 * sM * μ - (1 + δ) * gVol h * (M : ℝ) / sh ≤ vS :=
      (abs_le.mp (hωV S hS)).1 |> fun h1 ↦ by linarith
    have he_hi : eS ≤ μ ^ 2 + (1 + δ) * gEdge h * (M : ℝ) / sh :=
      (abs_le.mp (hωE S hS)).2 |> fun h2 ↦ by linarith
    have hgap_add : (1 + δ) * (fMod h / 4) / sh +
        (ε / 2) * (fMod h / 4) / sh ≤ (1 + ε) * (fMod h / 4) / sh := by
      have hpos : 0 < (fMod h / 4) / sh := by positivity
      calc (1 + δ) * (fMod h / 4) / sh + (ε / 2) * (fMod h / 4) / sh
          = (1 + δ + ε / 2) * ((fMod h / 4) / sh) := by ring
        _ ≤ (1 + ε) * ((fMod h / 4) / sh) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos.le
        _ = (1 + ε) * (fMod h / 4) / sh := by ring
    let L : ℝ := 2 * sM * μ - (1 + δ) * gVol h * (M : ℝ) / sh
    by_cases hL : 0 ≤ L
    · have hv_sq : L ^ 2 ≤ vS ^ 2 := pow_le_pow_left₀ hL hv_lo 2
      have hstep1 : eS / (M : ℝ) - vS ^ 2 / (2 * (M : ℝ)) ^ 2 ≤
          (μ ^ 2 + (1 + δ) * gEdge h * (M : ℝ) / sh) / (M : ℝ) -
            L ^ 2 / (2 * (M : ℝ)) ^ 2 :=
        sub_le_sub (div_le_div_of_nonneg_right he_hi hM_pos.le)
          (div_le_div_of_nonneg_right hv_sq (by positivity))
      have hid1 : (μ ^ 2 + (1 + δ) * gEdge h * (M : ℝ) / sh) / (M : ℝ) -
            L ^ 2 / (2 * (M : ℝ)) ^ 2 =
          (1 + δ) * gEdge h / sh + (μ / sM) * ((1 + δ) * gVol h / sh) -
            (1 + δ) ^ 2 * gVol h ^ 2 / (4 * (h : ℝ)) := by
        dsimp only [L]
        rw [← hsM_sq, ← hsh_sq]
        field_simp [hsM_pos.ne', hsh_pos.ne']
        ring
      have hμ_div : μ / sM ≤ 1 + 1 / (2 * sM) := by
        rw [div_le_iff₀ hsM_pos]
        calc μ ≤ sM + 1 / 2 := hμ_le
          _ = (1 + 1 / (2 * sM)) * sM := by field_simp [hsM_pos.ne']
      have hμ_term : (μ / sM) * ((1 + δ) * gVol h / sh) ≤
          (1 + δ) * gVol h / sh + (1 + δ) * gVol h / (2 * sM * sh) := by
        have hmul := mul_le_mul_of_nonneg_right hμ_div (by positivity :
          0 ≤ (1 + δ) * gVol h / sh)
        refine hmul.trans_eq ?_
        field_simp [hsM_pos.ne', hsh_pos.ne']
      have hsq_term : (1 + δ) * gVol h ^ 2 / (4 * (h : ℝ)) ≤
          (1 + δ) ^ 2 * gVol h ^ 2 / (4 * (h : ℝ)) := by
        have h1d : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1d (sq_nonneg _))
          (by positivity)
      have hcomb : (1 + δ) * gEdge h / sh + (1 + δ) * gVol h / sh -
            (1 + δ) * gVol h ^ 2 / (4 * (h : ℝ)) =
          (1 + δ) * (fMod h / 4) / sh := by
        rw [mul_div_assoc (1 + δ) (fMod h / 4), hf_split]; ring
      linarith
    · have hL_lt : 2 * sM * μ < (1 + δ) * gVol h * (M : ℝ) / sh := by
        dsimp only [L] at hL; linarith
      have hstep1 : eS / (M : ℝ) - vS ^ 2 / (2 * (M : ℝ)) ^ 2 ≤
          μ ^ 2 / (M : ℝ) + (1 + δ) * gEdge h / sh := by
        have hv_sq_nn : 0 ≤ vS ^ 2 / (2 * (M : ℝ)) ^ 2 := by positivity
        have he_div : eS / (M : ℝ) ≤ μ ^ 2 / (M : ℝ) + (1 + δ) * gEdge h / sh := by
          refine (div_le_div_of_nonneg_right he_hi hM_pos.le).trans_eq ?_
          field_simp [hM_pos.ne', hsh_pos.ne']
        linarith
      have hsq_μ : (2 * sM * μ) ^ 2 ≤ ((1 + δ) * gVol h * (M : ℝ) / sh) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL_lt.le 2
      have hμ_sq_le : μ ^ 2 / (M : ℝ) ≤ (1 + δ) ^ 2 * gVol h ^ 2 / (4 * (h : ℝ)) := by
        have hsq_eq : (2 * sM * μ) ^ 2 = 4 * (M : ℝ) * μ ^ 2 := by
          rw [mul_pow, mul_pow, hsM_sq]; ring
        have hrhs_eq : ((1 + δ) * gVol h * (M : ℝ) / sh) ^ 2 =
            (1 + δ) ^ 2 * gVol h ^ 2 * (M : ℝ) ^ 2 / (h : ℝ) := by
          rw [div_pow, mul_pow, mul_pow, hsh_sq]
        rw [hsq_eq, hrhs_eq] at hsq_μ
        rw [div_le_div_iff₀ hM_pos (by positivity)]
        have := mul_le_mul_of_nonneg_right hsq_μ hh_pos.le
        rw [div_mul_cancel₀ _ hh_pos.ne'] at this
        nlinarith
      have hgv_le : gVol h ≤ 2 * sh := (gVol_lt_two_mul_sqrt hh).le
      have hquad : (1 + δ) ^ 2 * gVol h ^ 2 / (4 * (h : ℝ)) ≤
          (1 + δ) * gVol h / sh - (1 + δ) * gVol h ^ 2 / (4 * (h : ℝ)) := by
        have hsum : (2 + δ) * gVol h ≤ 4 * sh := by linarith
        have hprod : (1 + δ) * (2 + δ) * gVol h ^ 2 ≤ (1 + δ) * (4 * sh * gVol h) := by
          have := mul_le_mul_of_nonneg_right hsum hgv_nn
          have hmul := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + δ)
          linarith
        have hsub : (1 + δ) ^ 2 * gVol h ^ 2 ≤
            4 * sh * ((1 + δ) * gVol h) - (1 + δ) * gVol h ^ 2 := by linarith
        have hdiv := div_le_div_of_nonneg_right hsub (by positivity : 0 ≤ 4 * (h : ℝ))
        refine hdiv.trans_eq ?_
        rw [← hsh_sq]
        field_simp [hsh_pos.ne']
      have hcomb : (1 + δ) * gEdge h / sh + (1 + δ) * gVol h / sh -
            (1 + δ) * gVol h ^ 2 / (4 * (h : ℝ)) =
          (1 + δ) * (fMod h / 4) / sh := by
        rw [mul_div_assoc (1 + δ) (fMod h / 4), hf_split]; ring
      have hdelta_le_eps : (1 + δ) * (fMod h / 4) / sh ≤ (1 + ε) * (fMod h / 4) / sh := by
        have hpos : 0 < (fMod h / 4) / sh := by positivity
        calc (1 + δ) * (fMod h / 4) / sh
            = (1 + δ) * ((fMod h / 4) / sh) := by ring
          _ ≤ (1 + ε) * ((fMod h / 4) / sh) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos.le
          _ = (1 + ε) * (fMod h / 4) / sh := by ring
      linarith
  exact hmod_le.trans_eq (by ring)

/-- Main modularity upper bound for `paGraph h n`: for every `h ≥ 1` and `ε > 0`, with
probability tending to `1` as `n → ∞`, `(paGraph h n ω).modularity ≤ (1 + ε) f(h) / √h`. -/
theorem modularity_paGraph_upper_bound {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      (paGraph h n ω).modularity ≤ (1 + ε) * fMod h / Real.sqrt h})
      atTop (𝓝 1) := by
  by_cases hh3 : h ≤ 3
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hlt1 : (1 : ℝ) < fMod h / Real.sqrt h := one_lt_fMod_div_sqrt hh hh3
    have hfm_pos : 0 < fMod h := fMod_pos hh
    have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    have hlt_eps : (1 : ℝ) < (1 + ε) * fMod h / Real.sqrt h := by
      refine hlt1.trans_le ?_
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg hfm_pos.le hsh_pos.le) (by linarith)
    have huniv : {ω : PATrajectory (h * n) |
        (paGraph h n ω).modularity ≤ (1 + ε) * fMod h / Real.sqrt h} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hE : E(paGraph h n ω).Nonempty :=
        ⟨1, by rw [edgeSet_paGraph hh]; exact ⟨le_rfl, Nat.mul_pos hh hn1⟩⟩
      exact ((Graph.modularity_lt_one hE).trans hlt_eps).le
    rw [huniv, probReal_univ]
  · have hh4 : 4 ≤ h := by omega
    have hgv_lt : gVol h < 2 * Real.sqrt h := gVol_lt_two_mul_sqrt hh4
    have hgv_pos : 0 < gVol h := gVol_pos h
    have hfm_pos : 0 < fMod h := fMod_pos hh
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
    have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    let δ : ℝ := min (ε / 2) ((2 * Real.sqrt h - gVol h) / gVol h)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos (sub_pos.mpr hgv_lt) hgv_pos)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδ_gv : (1 + δ) * gVol h ≤ 2 * Real.sqrt h := by
      have h1 : δ * gVol h ≤ 2 * Real.sqrt h - gVol h :=
        (le_div_iff₀ hgv_pos).mp (min_le_right _ _)
      linarith
    have hV := vol_concentration hh hδ_pos
    have hE := edges_concentration hh hδ_pos
    have hVE := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (h * n))
      (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) hV hE
    have hM_top : Tendsto (fun n : ℕ ↦ ((h * n : ℕ) : ℝ)) atTop atTop :=
      (Tendsto.const_mul_atTop hh_pos tendsto_natCast_atTop_atTop).congr fun n ↦ by
        push_cast; rfl
    have herr_lim : Tendsto (fun n : ℕ ↦
        ((1 + δ) * gVol h / (2 * Real.sqrt h)) / Real.sqrt ((h * n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hM_top)
    have hgap_pos : 0 < (ε / 2) * (fMod h / 4) / Real.sqrt h := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hVE tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp herr_lim).2 _ hgap_pos] with
      n hn1 herr_lt
    have herr_le : (1 + δ) * gVol h / (2 * Real.sqrt ((h * n : ℕ) : ℝ) * Real.sqrt h) ≤
        (ε / 2) * (fMod h / 4) / Real.sqrt h :=
      (le_of_eq (by ring)).trans herr_lt.le
    exact measureReal_mono fun ω ⟨hωV, hωE⟩ ↦
      modularity_subset_bound_of_concentration hh4 hn1 hδε hδ_pos hδ_gv herr_le hωV hωE

/-- Explicit decimal high-probability upper bound on modularity of `paGraph h n`:
`(paGraph h n ω).modularity ≤ (3.54 √(ln h + 0.62) + 19.49) / √h`. -/
theorem modularity_paGraph_decimal_upper_bound {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      (paGraph h n ω).modularity ≤
        (3.54 * Real.sqrt (Real.log h + 0.62) + 19.49) / Real.sqrt h})
      atTop (𝓝 1) := by
  obtain ⟨ε, hε, hle⟩ := exists_eps_mul_fMod_le_corMain hh
  have hdiv : (1 + ε) * fMod h / Real.sqrt h ≤
      (3.54 * Real.sqrt (Real.log h + 0.62) + 19.49) / Real.sqrt h :=
    div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (modularity_paGraph_upper_bound hh hε)
    tendsto_const_nhds (fun n ↦ measureReal_mono fun ω hω ↦ hω.trans hdiv)
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- Affirmative resolution of the vanishing modularity conjecture: for every `δ > 0`, for all
sufficiently large `h`, `(paGraph h n ω).modularity ≤ δ` holds with probability tending to `1`
as `n → ∞`. -/
theorem modularity_paGraph_vanishes {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop,
      Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
        (paGraph h n ω).modularity ≤ δ})
        atTop (𝓝 1) := by
  have hlim : Tendsto (fun h : ℕ ↦ (1 + (1 : ℝ)) * fMod h / Real.sqrt h) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using tendsto_fMod_div_sqrt_zero.const_mul (1 + (1 : ℝ))
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 δ hδ] with h hh hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (modularity_paGraph_upper_bound hh zero_lt_one) tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω hω ↦ hω.trans hlt.le)
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- Companion bridge from `PreferentialAttachmentModularityThetaConjecture`: assuming the open
`Θ(1 / √h)` modularity scaling conjecture yields the `O(1 / √h)` upper bound and hence vanishing
modularity as `h → ∞`. -/
theorem modularity_paGraph_vanishes_of_thetaConjecture
    (hconj : PreferentialAttachmentModularityThetaConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop,
      Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
        (paGraph h n ω).modularity ≤ δ})
        atTop (𝓝 1) := by
  obtain ⟨c₂, _, hc₂_bound⟩ := hconj.exists_upper_bound
  have hlim : Tendsto (fun h : ℕ ↦ c₂ / Real.sqrt h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 δ hδ] with h hh hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hc₂_bound hh) tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω hω ↦ hω.trans hlt.le)
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-! ### Intended-domain joint non-vacuity witness -/

/-- Joint non-vacuity witness at `h = 850`: there exist `n ≥ 2` and a trajectory
`ω : PATrajectory (850 * n)` realizing `|V(G_n^h)| = n`, `e(G_n^h) = 850 * n`, simultaneous
`ε = 1 / 2` uniform volume, internal-edge, and cut-edge concentration bounds over all subsets
`S ⊆ V(G_n^h)`, and the explicit decimal modularity upper bound strictly below `1`. -/
theorem exists_paGraph_concentration_and_nontrivial_modularity_witness :
    ∃ (n : ℕ) (ω : PATrajectory (850 * n)),
      2 ≤ n ∧ V(paGraph 850 n ω).ncard = n ∧ (paGraph 850 n ω).edgeCount = 850 * n ∧
      (∀ S ⊆ V(paGraph 850 n ω),
        |((paGraph 850 n ω).volume S : ℝ) -
          2 * Real.sqrt ((850 * n : ℕ) : ℝ) * muMeasure (850 * n) (paMiniVertices 850 n S)| ≤
          (1 + (1 / 2 : ℝ)) * gVol 850 * ((850 * n : ℕ) : ℝ) / Real.sqrt 850) ∧
      (∀ S ⊆ V(paGraph 850 n ω),
        |((paGraph 850 n ω).innerEdges S : ℝ) -
          muMeasure (850 * n) (paMiniVertices 850 n S) ^ 2| ≤
          (1 + (1 / 2 : ℝ)) * gEdge 850 * ((850 * n : ℕ) : ℝ) / Real.sqrt 850) ∧
      (∀ S ⊆ V(paGraph 850 n ω),
        |((paGraph 850 n ω).edgesBetween S (V(paGraph 850 n ω) \ S) : ℝ) -
          2 * muMeasure (850 * n) (paMiniVertices 850 n S) *
            (Real.sqrt ((850 * n : ℕ) : ℝ) -
              muMeasure (850 * n) (paMiniVertices 850 n S))| ≤
          (1 + (1 / 2 : ℝ)) * ((3 / 2) * gVol 850 + Real.sqrt (2 * Real.log 2)) *
            ((850 * n : ℕ) : ℝ) / Real.sqrt 850) ∧
      (paGraph 850 n ω).modularity ≤
        (3.54 * Real.sqrt (Real.log 850 + 0.62) + 19.49) / Real.sqrt 850 ∧
      (3.54 * Real.sqrt (Real.log 850 + 0.62) + 19.49) / Real.sqrt 850 < 1 := by
  have hh1 : 1 ≤ 850 := by decide
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := vol_concentration hh1 hε
  have h2 := edges_concentration hh1 hε
  have h3 := edges_between_concentration hh1 hε
  have h4 := modularity_paGraph_decimal_upper_bound hh1
  simp only [Nat.cast_ofNat] at h1 h2 h3 h4
  have h12 := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (850 * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) h1 h2
  have h34 := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (850 * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) h3 h4
  have h1234 := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (850 * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete) h12 h34
  obtain ⟨n, hn2, hpos⟩ :=
    ((eventually_ge_atTop 2).and ((tendsto_order.mp h1234).1 0 zero_lt_one)).exists
  let E₁ : Set (PATrajectory (850 * n)) := {ω |
    ∀ S ⊆ V(paGraph 850 n ω),
      |((paGraph 850 n ω).volume S : ℝ) -
        2 * Real.sqrt ((850 * n : ℕ) : ℝ) * muMeasure (850 * n) (paMiniVertices 850 n S)| ≤
        (1 + (1 / 2 : ℝ)) * gVol 850 * ((850 * n : ℕ) : ℝ) / Real.sqrt 850}
  let E₂ : Set (PATrajectory (850 * n)) := {ω |
    ∀ S ⊆ V(paGraph 850 n ω),
      |((paGraph 850 n ω).innerEdges S : ℝ) -
        muMeasure (850 * n) (paMiniVertices 850 n S) ^ 2| ≤
        (1 + (1 / 2 : ℝ)) * gEdge 850 * ((850 * n : ℕ) : ℝ) / Real.sqrt 850}
  let E₃ : Set (PATrajectory (850 * n)) := {ω |
    ∀ S ⊆ V(paGraph 850 n ω),
      |((paGraph 850 n ω).edgesBetween S (V(paGraph 850 n ω) \ S) : ℝ) -
        2 * muMeasure (850 * n) (paMiniVertices 850 n S) *
          (Real.sqrt ((850 * n : ℕ) : ℝ) - muMeasure (850 * n) (paMiniVertices 850 n S))| ≤
        (1 + (1 / 2 : ℝ)) * ((3 / 2) * gVol 850 + Real.sqrt (2 * Real.log 2)) *
          ((850 * n : ℕ) : ℝ) / Real.sqrt 850}
  let E₄ : Set (PATrajectory (850 * n)) := {ω |
    (paGraph 850 n ω).modularity ≤
      (3.54 * Real.sqrt (Real.log 850 + 0.62) + 19.49) / Real.sqrt 850}
  have hne : ((E₁ ∩ E₂) ∩ (E₃ ∩ E₄)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, ⟨hω1, hω2⟩, ⟨hω3, hω4⟩⟩ := hne
  exact ⟨n, ω, hn2, ncard_vertexSet_paGraph hh1 ω, edgeCount_paGraph hh1 ω,
    hω1, hω2, hω3, hω4,
    by simpa only [Nat.cast_ofNat] using corMain_bound_lt_one (h := 850) (by decide)⟩

end Papers.arxiv_2501_06771
