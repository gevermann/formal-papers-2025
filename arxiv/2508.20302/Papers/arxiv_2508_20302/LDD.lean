module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.LDDDefs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Directed Low-Diameter Decomposition: Lemma 3.5 (`lem:LDD`)

Completes the per-edge cut-probability proof for Algorithm 1 (`LowDiameterDecomposition`,
Appendix A, `main.tex:568-624`) and establishes Lemma 3.5 (`lem:LDD`, `main.tex:451-460`)
unconditionally under standard Lean axioms, together with a compiling 2-vertex counterexample
showing that the edge-length factor `ℓ(e)` (used in `main.tex:486`) is necessary on weighted
graphs.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.lddPMF_spec`: Lemma 3.5 (`lem:LDD`), proving
  deterministic topological block ordering, weak diameter `≤ d`, `O((deg + 3) log² n (m + n))`
  work, `O(d log n)` depth, and per-edge cut probability
  `Pr[e ∈ E^{rem}] ≤ 200 (deg + 3) · ℓ(e) · (log n)² / d`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.literal_ldd_unweighted_cut_fails`: compiling
  2-vertex counterexample showing that the literal unweighted cut-probability formula
  `O(log² n / d)` of `main.tex:456` fails on weighted graphs without the `ℓ(e)` factor.
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Per-Edge Cut Probability Analysis (Lemma 3.5) -/

private theorem one_le_log_of_nine_le {n : ℕ} (hn : 9 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; ring
  have h1 : Real.log 9 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast hn : (9 : ℝ) ≤ n)
  linarith

/-- One-level cut bound for `FindBalancedSet`: for `n ≥ 9`, `4 ≤ d ≤ n ^ deg`, and edge weight `w`,
`w * p + n * (1 - p)^(d/4) ≤ 8 * (deg + 3) * w * log n / d`. -/
private theorem single_balanced_cut_bound {n deg d w : ℕ} (hn : 9 ≤ n) (hd4 : 4 ≤ d)
    (hd_le : d ≤ n ^ deg) (hw : 1 ≤ w) :
    (w : ℝ) * lddGeomParam n deg d + (n : ℝ) * (1 - lddGeomParam n deg d) ^ (d / 4) ≤
      8 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by
  set R := d / 4
  have hR_pos : 1 ≤ R := by omega
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le_7R : (d : ℝ) ≤ 7 * (R : ℝ) := by
    have : d ≤ 7 * R := by omega
    exact_mod_cast this
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_nine_le hn
  have hterm1 : (w : ℝ) * lddGeomParam n deg d ≤
      7 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by
    have hp_le : lddGeomParam n deg d ≤ ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / (R : ℝ) := by
      rw [lddGeomParam_eq]; exact min_le_right _ _
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hinv_le : (1 : ℝ) / (R : ℝ) ≤ 7 / (d : ℝ) := by
      rw [div_le_div_iff₀ hR_posR hd_posR]
      linarith
    have hnum_nn : 0 ≤ ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) := by positivity
    calc (w : ℝ) * lddGeomParam n deg d
        ≤ (w : ℝ) * (((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_le hw_nn
      _ = ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) * (1 / (R : ℝ)) := by ring
      _ ≤ ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) * (7 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le hnum_nn
      _ = 7 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by ring
  have hterm2 : (n : ℝ) * (1 - lddGeomParam n deg d) ^ R ≤
      ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by
    by_cases h1 : 1 ≤ ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / (R : ℝ)
    · have hp1 : lddGeomParam n deg d = 1 := by rw [lddGeomParam_eq]; exact min_eq_left h1
      rw [hp1, sub_self, zero_pow (by omega : R ≠ 0), mul_zero]
      positivity
    · push Not at h1
      have hp_eq : lddGeomParam n deg d = ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / (R : ℝ) := by
        rw [lddGeomParam_eq]; exact min_eq_right h1.le
      have h1mp_nn : 0 ≤ 1 - lddGeomParam n deg d := by linarith [lddGeomParam_le_one n deg d]
      have h1mp_exp : 1 - lddGeomParam n deg d ≤ Real.exp (-lddGeomParam n deg d) := by
        have := Real.add_one_le_exp (-lddGeomParam n deg d)
        linarith
      have hpow_le : (1 - lddGeomParam n deg d) ^ R ≤ 1 / (n : ℝ) ^ (deg + 3) := by
        calc (1 - lddGeomParam n deg d) ^ R
            ≤ (Real.exp (-lddGeomParam n deg d)) ^ R := pow_le_pow_left₀ h1mp_nn h1mp_exp R
          _ = Real.exp ((R : ℝ) * (-lddGeomParam n deg d)) := (Real.exp_nat_mul _ R).symm
          _ = Real.exp (-(((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
              congr 1; rw [hp_eq]; field_simp
          _ = (Real.exp (((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
          _ = ((n : ℝ) ^ (deg + 3))⁻¹ := by
              rw [mul_comm, Real.exp_mul, Real.exp_log hn_posR, Real.rpow_natCast]
          _ = 1 / (n : ℝ) ^ (deg + 3) := (one_div _).symm
      have hd_le_pow : (d : ℝ) ≤ (n : ℝ) ^ (deg + 2) := by
        have hnat : d ≤ n ^ (deg + 2) :=
          le_trans hd_le (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      have hinv_d : 1 / (n : ℝ) ^ (deg + 2) ≤ 1 / (d : ℝ) :=
        one_div_le_one_div_of_le hd_posR hd_le_pow
      have hpow_split : (n : ℝ) ^ (deg + 3) = (n : ℝ) * (n : ℝ) ^ (deg + 2) := by
        rw [show deg + 3 = (deg + 2) + 1 by omega, pow_succ]; ring
      have hnum_ge1 : (1 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) := by
        have hdeg1 : (1 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ deg + 3)
        have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        nlinarith [mul_le_mul hdeg1 hw1 zero_le_one (by positivity)]
      calc (n : ℝ) * (1 - lddGeomParam n deg d) ^ R
          ≤ (n : ℝ) * (1 / (n : ℝ) ^ (deg + 3)) := mul_le_mul_of_nonneg_left hpow_le hn_posR.le
        _ = 1 / (n : ℝ) ^ (deg + 2) := by
            rw [hpow_split]; have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR; field_simp
        _ ≤ 1 / (d : ℝ) := hinv_d
        _ ≤ ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by
            rw [one_div, div_eq_mul_inv]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hnum_ge1 (inv_nonneg.mpr hd_posR.le)
  have hsum_eq :
      7 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) +
        ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) =
      8 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by ring
  linarith

/-- Helper: for two disjoint subproblems `W₁, W₂`, the probability that a fixed edge `e = (x, y)`
is cut in either recursive call is bounded by the single-subproblem bound on the unique subproblem
containing both endpoints (or `0` if neither does). -/
private theorem ldd_two_disjoint_rec_prob_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) {W₁ W₂ : Finset V} (hdisj : Disjoint W₁ W₂)
    {x y : V} {B : ℝ} (hB : 0 ≤ B)
    (h1 : x ∈ W₁ → y ∈ W₁ →
      ((lddAuxPMF G deg d W₁).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤ B)
    (h2 : x ∈ W₂ → y ∈ W₂ →
      ((lddAuxPMF G deg d W₂).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤ B)
    (E₀ : Finset (V × V)) (hE₀ : (x, y) ∉ E₀)
    (combBlocks : LddOut V → LddOut V → List (Finset V))
    (combCost : LddOut V → LddOut V → ParCost) :
    ((((lddAuxPMF G deg d W₁).bind fun r1 ↦
        (lddAuxPMF G deg d W₂).map fun r2 ↦
          LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges) (combBlocks r1 r2)
            (combCost r1 r2)).toOuterMeasure
        {r | (x, y) ∈ r.cutEdges}).toReal) ≤ B := by
  by_cases hxy1 : x ∈ W₁ ∧ y ∈ W₁
  · have hnot2 : ¬(x ∈ W₂ ∧ y ∈ W₂) := fun h ↦ Finset.disjoint_left.mp hdisj hxy1.1 h.1
    have hstep := toOuterMeasure_bind_failure_toReal_le (lddAuxPMF G deg d W₁)
      (fun r1 ↦ (lddAuxPMF G deg d W₂).map fun r2 ↦
        LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges) (combBlocks r1 r2) (combCost r1 r2))
      {r1 | (x, y) ∉ r1.cutEdges} {r | (x, y) ∈ r.cutEdges} (error := 0) le_rfl (by
        intro r1 _ hr1
        have hzero : ((lddAuxPMF G deg d W₂).map fun r2 ↦
            LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges) (combBlocks r1 r2)
              (combCost r1 r2)).toOuterMeasure
            {r | (x, y) ∈ r.cutEdges} = 0 := by
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro r2 hr2 hmem
          have hv2 := lddAuxPMF_support_valid G deg d W₂ r2 hr2
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union] at hmem
          rcases hmem with (h | h) | h
          · exact hE₀ h
          · exact hr1 h
          · have he := hv2.cut_sub h
            simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
              adj_restrict_iff] at he
            exact hnot2 ⟨he.1, he.2.1⟩
        rw [hzero, ENNReal.toReal_zero])
    have hcompl :
        {r1 : LddOut V | (x, y) ∉ r1.cutEdges}ᶜ = {r1 : LddOut V | (x, y) ∈ r1.cutEdges} := by
      ext r1; simp
    rw [hcompl, add_zero] at hstep
    exact le_trans hstep (h1 hxy1.1 hxy1.2)
  · have hnot1 : ∀ r1 ∈ (lddAuxPMF G deg d W₁).support, (x, y) ∉ r1.cutEdges := by
      intro r1 hr1 hmem
      have hv1 := lddAuxPMF_support_valid G deg d W₁ r1 hr1
      have he := hv1.cut_sub hmem
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he
      exact hxy1 ⟨he.1, he.2.1⟩
    by_cases hxy2 : x ∈ W₂ ∧ y ∈ W₂
    · have hstep := toOuterMeasure_bind_failure_toReal_le (lddAuxPMF G deg d W₁)
        (fun r1 ↦ (lddAuxPMF G deg d W₂).map fun r2 ↦
          LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges) (combBlocks r1 r2) (combCost r1 r2))
        Set.univ {r | (x, y) ∈ r.cutEdges} (error := B) hB (by
          intro r1 hr1 _
          rw [PMF.toOuterMeasure_map_apply]
          have hsub : (fun r2 ↦ LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges)
              (combBlocks r1 r2) (combCost r1 r2)) ⁻¹' {r | (x, y) ∈ r.cutEdges} ⊆
              {r2 | (x, y) ∈ r2.cutEdges} := by
            intro r2 hr2
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union] at hr2 ⊢
            rcases hr2 with (h | h) | h
            · exact False.elim (hE₀ h)
            · exact False.elim (hnot1 r1 hr1 h)
            · exact h
          exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (((lddAuxPMF G deg d W₂).toOuterMeasure).mono hsub)) (h2 hxy2.1 hxy2.2))
      simpa only [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add]
        using hstep
    · have hzero : (((lddAuxPMF G deg d W₁).bind fun r1 ↦
          (lddAuxPMF G deg d W₂).map fun r2 ↦
            LddOut.mk (E₀ ∪ r1.cutEdges ∪ r2.cutEdges) (combBlocks r1 r2)
              (combCost r1 r2)).toOuterMeasure
          {r | (x, y) ∈ r.cutEdges}) = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro r hr hmem
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
        rcases hr with ⟨r1, hr1, r2, hr2, rfl⟩
        simp only [Set.mem_ofPred_eq, Finset.mem_union] at hmem
        rcases hmem with (h | h) | h
        · exact hE₀ h
        · exact hnot1 r1 hr1 h
        · have hv2 := lddAuxPMF_support_valid G deg d W₂ r2 hr2
          have he := hv2.cut_sub h
          simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he
          exact hxy2 ⟨he.1, he.2.1⟩
      rw [hzero, ENNReal.toReal_zero]
      exact hB

/-- Inductive per-edge cut probability bound for `lddAuxPMF` (`4 ≤ d ≤ n ^ deg`, `9 ≤ n`):
every edge `(x, y)` of `G.restrict W` with length `w` is cut with probability at most
`lddLevels W.card * (20 * (deg + 3) * w * log n / d)`. -/
private theorem lddAuxPMF_cut_prob_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) {deg d : ℕ}
    (hn : 9 ≤ Fintype.card V) (hd4 : 4 ≤ d) (hd_le : d ≤ Fintype.card V ^ deg) :
    ∀ (W : Finset V) {x y : V} (hadj : (G.restrict W).Adj x y),
      ((lddAuxPMF G deg d W).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤
        (lddLevels W.card : ℝ) *
          (20 * ((deg + 3 : ℕ) : ℝ) * (((G.restrict W).edgeLen hadj : ℕ) : ℝ) *
            Real.log (Fintype.card V : ℝ) / (d : ℝ)) := by
  set n := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_nine_le hn
  intro W
  suffices ∀ m (W : Finset V), W.card = m → ∀ {x y : V} (hadj : (G.restrict W).Adj x y),
      ((lddAuxPMF G deg d W).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤
        (lddLevels W.card : ℝ) *
          (20 * ((deg + 3 : ℕ) : ℝ) * (((G.restrict W).edgeLen hadj : ℕ) : ℝ) *
            Real.log (n : ℝ) / (d : ℝ)) from fun {x y} ↦ this W.card W rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hWcard x y hadj
    set w : ℕ := ((G.restrict W).edgeLen hadj : ℕ)
    have hw_pos : 1 ≤ w := ((G.restrict W).edgeLen hadj).2
    have hw_eqG : w = (G.edgeLen ((adj_restrict_iff G W x y).mp hadj).2.2 : ℕ) := by
      simp [w, edgeLen_restrict]
    set stepB : ℝ := 20 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ)
    have hstepB_nn : 0 ≤ stepB := by positivity
    by_cases hW1 : W.card ≤ 1
    · rw [lddAuxPMF_of_card_le_one G deg d hW1]
      have hzero : (PMF.pure (LddOut.mk ∅ (if W.Nonempty then [W] else [])
          (ParCost.localOp (4 * lddSampleCount n deg * ((G.restrict W).edgeCount + W.card))
            (d + 1)))).toOuterMeasure {r | (x, y) ∈ r.cutEdges} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro r hr hmem
        rw [PMF.mem_support_pure_iff] at hr
        subst hr
        simp at hmem
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · have hW2 : 2 ≤ W.card := by omega
      have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
      have : Nonempty W := Finset.nonempty_coe_sort.mpr hWne
      rw [lddAuxPMF_of_ge_two G deg d hW2 hd4]
      dsimp only
      have hlev_eq : lddLevels W.card = 1 + lddLevels (9 * W.card / 10) :=
        lddLevels_of_ge_two hW2
      set s := lddSampleCount n deg
      have hs1 : 1 ≤ s := one_le_lddSampleCount n deg
      set p := lddGeomParam n deg d
      have hp0 : 0 ≤ p := lddGeomParam_nonneg Fintype.card_pos deg d
      have hp1 : p ≤ 1 := lddGeomParam_le_one n deg d
      set recB : ℝ := (lddLevels (9 * W.card / 10) : ℝ) * stepB
      have hrecB_nn : 0 ≤ recB := by positivity
      set balB : ℝ := 8 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ)
      have hbalB_nn : 0 ≤ balB := by positivity
      have hbal_single : (w : ℝ) * p + (n : ℝ) * (1 - p) ^ (d / 4) ≤ balB :=
        single_balanced_cut_bound hn hd4 hd_le hw_pos
      have hgood_fail : ((iid (uniformOfFintype W) s).toOuterMeasure
          {S : Fin s → W | GoodMark G W d S}ᶜ).toReal ≤
          4 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by
        have hcomp : {S : Fin s → W | GoodMark G W d S}ᶜ = {S | ¬GoodMark G W d S} := by
          ext S; simp
        rw [hcomp]
        have hgm := not_goodMark_prob_le G W deg d hn2
        have hd_pow : (d : ℝ) ≤ (n : ℝ) ^ (deg + 2) := by
          have : d ≤ n ^ (deg + 2) := le_trans hd_le (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        have h4d : 4 / (n : ℝ) ^ (deg + 2) ≤ 4 / (d : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hd_posR hd_pow
        have hfac_ge1 : (1 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ deg + 3)
          have h2 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_pos
          nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
        calc ((iid (uniformOfFintype W) s).toOuterMeasure {S | ¬GoodMark G W d S}).toReal
            ≤ 4 / (n : ℝ) ^ (deg + 2) := hgm
          _ ≤ 4 / (d : ℝ) := h4d
          _ = 4 * 1 / (d : ℝ) := by ring
          _ ≤ 4 * (((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ)) / (d : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hd_posR.le
          _ = 4 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) := by ring
      -- Bind 1: condition on `GoodMark G W d S`.
      trans (((iid (uniformOfFintype W) s).toOuterMeasure {S | GoodMark G W d S}ᶜ).toReal +
          (balB + (balB + recB)))
      · apply toOuterMeasure_bind_failure_toReal_le _ _
          {S | GoodMark G W d S} {r : LddOut V | (x, y) ∈ r.cutEdges}
          (error := balB + (balB + recB)) (by positivity)
        intro S _ hSgood
        have hcards := goodMark_card_bounds hWne hs1 hSgood
        set vsIn := (vInSet G W d S).toList
        set vsOut := (vOutSet G W d S).toList
        have hvsIn_sub : ∀ v ∈ vsIn, v ∈ W := fun v hv ↦
          vInSet_subset G W d S (Finset.mem_toList.mp hv)
        have hvsOut_sub : ∀ v ∈ vsOut, v ∈ W := fun v hv ↦
          vOutSet_subset G W d S (Finset.mem_toList.mp hv)
        have hvsIn_light : ∀ v ∈ vsIn,
            10 * ((G.reverse.restrict W).outBall v (d / 4)).card ≤ 7 * W.card := by
          intro v hv
          rw [← restrict_reverse, ← inBall_eq_outBall_reverse]
          exact hcards.1 v (Finset.mem_toList.mp hv)
        have hvsOut_light : ∀ v ∈ vsOut,
            10 * ((G.restrict W).outBall v (d / 4)).card ≤ 7 * W.card := fun v hv ↦
          hcards.2.1 v (Finset.mem_toList.mp hv)
        -- Bind 2: condition on `(x, y) ∉ inCut Ain`.
        trans (((findBalancedSetOutPMF G.reverse W vsIn p hp0 hp1 (d / 4)).toOuterMeasure
            {Ain | (x, y) ∉ (G.restrict W).inCut Ain}ᶜ).toReal + (balB + recB))
        · apply toOuterMeasure_bind_failure_toReal_le _ _
            {Ain | (x, y) ∉ (G.restrict W).inCut Ain} {r : LddOut V | (x, y) ∈ r.cutEdges}
            (error := balB + recB) (by positivity)
          intro Ain hAin_supp hnotIn
          have hAin_det := findBalancedSetOutPMF_support_det G.reverse W vsIn hp0 hp1 (d / 4)
            hvsIn_sub hvsIn_light hAin_supp
          -- Bind 3: condition on `(x, y) ∉ outCut Aout`.
          trans (((findBalancedSetOutPMF G W vsOut p hp0 hp1 (d / 4)).toOuterMeasure
              {Aout | (x, y) ∉ (G.restrict W).outCut Aout}ᶜ).toReal + recB)
          · apply toOuterMeasure_bind_failure_toReal_le _ _
              {Aout | (x, y) ∉ (G.restrict W).outCut Aout} {r : LddOut V | (x, y) ∈ r.cutEdges}
              (error := recB) hrecB_nn
            intro Aout hAout_supp hnotOut
            have hAout_det := findBalancedSetOutPMF_support_det G W vsOut hp0 hp1 (d / 4)
              hvsOut_sub hvsOut_light hAout_supp
            have hIH : ∀ (S' : Finset V), S' ⊆ W → S'.card ≤ 9 * W.card / 10 →
                x ∈ S' → y ∈ S' →
                ((lddAuxPMF G deg d S').toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤
                  recB := by
              intro S' hSW hSsz hxS hyS
              have hadjS : (G.restrict S').Adj x y :=
                (adj_restrict_iff G S' x y).mpr
                  ⟨hxS, hyS, ((adj_restrict_iff G W x y).mp hadj).2.2⟩
              have hlenS : ((G.restrict S').edgeLen hadjS : ℕ) = w := by
                rw [hw_eqG]; simp [edgeLen_restrict]
              have hrec := ih S'.card (by omega) S' rfl hadjS
              rw [hlenS] at hrec
              have hlevS : (lddLevels S'.card : ℝ) ≤ (lddLevels (9 * W.card / 10) : ℝ) := by
                exact_mod_cast lddLevels_mono hSsz
              exact le_trans hrec (mul_le_mul_of_nonneg_right hlevS hstepB_nn)
            by_cases hbalIn : Ain ⊆ W ∧ W.card < 10 * Ain.card ∧ 10 * Ain.card ≤ 9 * W.card
            · rw [ite_eq_left hbalIn]
              have h1sz : Ain.card ≤ 9 * W.card / 10 := by omega
              have h2sz : (W \ Ain).card ≤ 9 * W.card / 10 := by
                rw [Finset.card_sdiff_of_subset hbalIn.1]; omega
              exact ldd_two_disjoint_rec_prob_le G deg d disjoint_sdiff_self_right hrecB_nn
                (hIH Ain hbalIn.1 h1sz) (hIH (W \ Ain) Finset.sdiff_subset h2sz)
                ((G.restrict W).inCut Ain) hnotIn _ _
            · by_cases hbalOut :
                  Aout ⊆ W ∧ W.card < 10 * Aout.card ∧ 10 * Aout.card ≤ 9 * W.card
              · rw [ite_eq_right hbalIn, ite_eq_left hbalOut]
                have h1sz : Aout.card ≤ 9 * W.card / 10 := by omega
                have h2sz : (W \ Aout).card ≤ 9 * W.card / 10 := by
                  rw [Finset.card_sdiff_of_subset hbalOut.1]; omega
                exact ldd_two_disjoint_rec_prob_le G deg d disjoint_sdiff_self_right hrecB_nn
                  (hIH Aout hbalOut.1 h1sz) (hIH (W \ Aout) Finset.sdiff_subset h2sz)
                  ((G.restrict W).outCut Aout) hnotOut _ _
              · have hok : Ain ⊆ W ∧ Aout ⊆ W ∧ lddCleanupOk G W Ain Aout d := by
                  have hAin_sm : 10 * Ain.card ≤ W.card ∧ ∀ v ∈ vsIn, v ∈ Ain := by
                    rcases hAin_det.2 with h | h
                    · exact h
                    · exact False.elim (hbalIn ⟨hAin_det.1, h.1, by omega⟩)
                  have hAout_sm : 10 * Aout.card ≤ W.card ∧ ∀ v ∈ vsOut, v ∈ Aout := by
                    rcases hAout_det.2 with h | h
                    · exact h
                    · exact False.elim (hbalOut ⟨hAout_det.1, h.1, by omega⟩)
                  have hcup_lt : 2 * (Ain ∪ Aout).card < W.card := by
                    have := Finset.card_union_le Ain Aout
                    omega
                  have hM_ne : (W \ (Ain ∪ Aout)).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]
                    intro hemp
                    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
                    omega
                  obtain ⟨u₀, hu₀⟩ := hM_ne
                  have hu₀W : u₀ ∈ W := (Finset.mem_sdiff.mp hu₀).1
                  have hu₀_heavy : u₀ ∉ vInSet G W d S ∧ u₀ ∉ vOutSet G W d S := by
                    have hnot := (Finset.mem_sdiff.mp hu₀).2
                    constructor
                    · intro h
                      exact hnot (Finset.mem_union_left _ (hAin_sm.2 u₀ (Finset.mem_toList.mpr h)))
                    · intro h
                      exact hnot (Finset.mem_union_right _
                        (hAout_sm.2 u₀ (Finset.mem_toList.mpr h)))
                  have hu₀_cards := hcards.2.2 u₀ hu₀W hu₀_heavy.1 hu₀_heavy.2
                  refine ⟨hAin_det.1, hAout_det.1, (lddCleanupOk_iff G W Ain Aout d).mpr
                    ⟨hcup_lt, u₀, hu₀, fun v hv ↦ ?_⟩⟩
                  have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
                  have hv_heavy : v ∉ vInSet G W d S ∧ v ∉ vOutSet G W d S := by
                    have hnot := (Finset.mem_sdiff.mp hv).2
                    constructor
                    · intro h
                      exact hnot (Finset.mem_union_left _ (hAin_sm.2 v (Finset.mem_toList.mpr h)))
                    · intro h
                      exact hnot (Finset.mem_union_right _
                        (hAout_sm.2 v (Finset.mem_toList.mpr h)))
                  have hv_cards := hcards.2.2 v hvW hv_heavy.1 hv_heavy.2
                  rw [Finset.mem_inter, mem_inBall_iff, mem_outBall_iff]
                  exact ⟨heavy_pair_dist_le hvW hu₀W hv_cards.2 hu₀_cards.1,
                    heavy_pair_dist_le hu₀W hvW hu₀_cards.2 hv_cards.1⟩
                rw [ite_eq_right hbalIn, ite_eq_right hbalOut, ite_eq_left hok]
                have hcup : 2 * (Ain ∪ Aout).card < W.card :=
                  ((lddCleanupOk_iff G W Ain Aout d).mp hok.2.2).1
                have h1sz : Ain.card ≤ 9 * W.card / 10 := by
                  have := Finset.card_le_card (Finset.subset_union_left (s₁ := Ain) (s₂ := Aout))
                  omega
                have h2sz : (Aout \ Ain).card ≤ 9 * W.card / 10 := by
                  have hle1 : (Aout \ Ain).card ≤ Aout.card :=
                    Finset.card_le_card Finset.sdiff_subset
                  have hle2 : Aout.card ≤ (Ain ∪ Aout).card :=
                    Finset.card_le_card Finset.subset_union_right
                  omega
                have hnotBoth :
                    (x, y) ∉ (G.restrict W).inCut Ain ∪ (G.restrict W).outCut Aout :=
                  Finset.notMem_union.mpr ⟨hnotIn, hnotOut⟩
                exact ldd_two_disjoint_rec_prob_le G deg d disjoint_sdiff_self_right hrecB_nn
                  (hIH Ain hok.1 h1sz)
                  (hIH (Aout \ Ain) (Finset.sdiff_subset.trans hok.2.1) h2sz)
                  ((G.restrict W).inCut Ain ∪ (G.restrict W).outCut Aout) hnotBoth _ _
          · have hout_prob : ((findBalancedSetOutPMF G W vsOut p hp0 hp1 (d / 4)).toOuterMeasure
                {Aout | (x, y) ∉ (G.restrict W).outCut Aout}ᶜ).toReal ≤ balB := by
              have heq : {Aout : Finset V | (x, y) ∉ (G.restrict W).outCut Aout}ᶜ =
                  {Aout : Finset V | x ∈ Aout ∧ y ∉ Aout} := by
                ext Aout
                simp [outCut, edgeSet, hadj]
              rw [heq]
              have hcut := findBalancedSetOutPMF_cut_prob_le G W vsOut hp0 hp1 (d / 4) hadj
              have hlen_le : (vsOut.length : ℝ) ≤ (n : ℝ) := by
                have h1 : vsOut.length = (vOutSet G W d S).card := Finset.length_toList _
                have h2 : (vOutSet G W d S).card ≤ n := Finset.card_le_univ _
                exact_mod_cast h1.symm ▸ h2
              have h1p_nn : 0 ≤ (1 - p) ^ (d / 4) := pow_nonneg (by linarith) _
              have hmul := mul_le_mul_of_nonneg_right hlen_le h1p_nn
              exact le_trans hcut (le_trans (by linarith) hbal_single)
            linarith
        · have hin_prob :
              ((findBalancedSetOutPMF G.reverse W vsIn p hp0 hp1 (d / 4)).toOuterMeasure
                {Ain | (x, y) ∉ (G.restrict W).inCut Ain}ᶜ).toReal ≤ balB := by
            have hadj_rev : (G.reverse.restrict W).Adj y x := by
              rw [adj_restrict_iff] at hadj ⊢
              exact ⟨hadj.2.1, hadj.1, hadj.2.2⟩
            have hlen_rev : ((G.reverse.restrict W).edgeLen hadj_rev : ℕ) = w := by
              rw [edgeLen_restrict, edgeLen_reverse, hw_eqG]
            have heq : {Ain : Finset V | (x, y) ∉ (G.restrict W).inCut Ain}ᶜ =
                {Ain : Finset V | y ∈ Ain ∧ x ∉ Ain} := by
              ext Ain
              simp [inCut, edgeSet, hadj, and_comm]
            rw [heq]
            have hcut := findBalancedSetOutPMF_cut_prob_le G.reverse W vsIn hp0 hp1 (d / 4) hadj_rev
            rw [hlen_rev] at hcut
            have hlen_le : (vsIn.length : ℝ) ≤ (n : ℝ) := by
              have h1 : vsIn.length = (vInSet G W d S).card := Finset.length_toList _
              have h2 : (vInSet G W d S).card ≤ n := Finset.card_le_univ _
              exact_mod_cast h1.symm ▸ h2
            have h1p_nn : 0 ≤ (1 - p) ^ (d / 4) := pow_nonneg (by linarith) _
            have hmul := mul_le_mul_of_nonneg_right hlen_le h1p_nn
            exact le_trans hcut (le_trans (by linarith) hbal_single)
          linarith
      · rw [hlev_eq]
        push_cast
        have htot : 4 * ((deg + 3 : ℕ) : ℝ) * (w : ℝ) * Real.log (n : ℝ) / (d : ℝ) +
            (balB + (balB + recB)) = (1 + (lddLevels (9 * W.card / 10) : ℝ)) * stepB := by
          simp only [balB, recB, stepB]; ring
        linarith

/-- **Lemma 3.5 (`lem:LDD`, `main.tex:451-460`) and Appendix A (`sec:ldd`, `main.tex:534-636`)**:
for any weighted directed graph `G` on `n ≥ 9` vertices and any integer diameter parameter
`1 ≤ d ≤ n ^ deg`, `lddPMF G deg d` satisfies:
1. **Deterministic support invariants**: every output `out ∈ (lddPMF G deg d).support` has
   - `out.cutEdges ⊆ G.edgeSet`,
   - `IsTopologicalBlockOrder (G.deleteEdges out.cutEdges) out.blocks`,
   - every block `C ∈ out.blocks` has weak diameter at most `d` in `G`,
   - `out.cost.seqOracleCalls = 0` and `out.cost.maxOracleEdges = 0`,
   - worst-case work `≤ (lddLevels n + 1) * (4 * lddSampleCount n deg * (m + n))`
     (`O((deg + 3) * (log n)^2 * (m + n))`),
   - worst-case depth `≤ (lddLevels n + 1) * (d + 1)` (`O(d * log n)`).
2. **Per-edge cut probability**: for every edge `e = (x, y)` of `G` with positive length `ℓ(e)`,
   `Pr[e ∈ out.cutEdges] ≤ 200 * (deg + 3) * ℓ(e) * (log n)^2 / d`. -/
theorem lddPMF_spec [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) {deg d : ℕ}
    (hn : 9 ≤ Fintype.card V) (hd1 : 1 ≤ d) (hd_le : d ≤ Fintype.card V ^ deg) :
    (∀ out ∈ (lddPMF G deg d).support,
      out.cutEdges ⊆ G.edgeSet ∧
      IsTopologicalBlockOrder (G.deleteEdges out.cutEdges) out.blocks ∧
      (∀ C ∈ out.blocks, G.HasWeakDiameter C d) ∧
      out.cost.seqOracleCalls = 0 ∧
      out.cost.maxOracleEdges = 0 ∧
      out.cost.addWork ≤ (lddLevels (Fintype.card V) + 1) *
        (4 * lddSampleCount (Fintype.card V) deg * (G.edgeCount + Fintype.card V)) ∧
      out.cost.addDepth ≤ (lddLevels (Fintype.card V) + 1) * (d + 1)) ∧
    (∀ {x y : V} (hadj : G.Adj x y),
      ((lddPMF G deg d).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤
        200 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
          (Real.log (Fintype.card V : ℝ)) ^ 2 / (d : ℝ)) := by
  have hrestrict_univ : G.restrict Finset.univ = G := by
    ext u v; simp [restrict]
  constructor
  · intro out hout
    rw [lddPMF_eq] at hout
    have hv := lddAuxPMF_support_valid G deg d Finset.univ out hout
    refine ⟨?_, ?_, ?_, hv.oracle_zero, hv.oracle_edges_zero, ?_, ?_⟩
    · simpa only [hrestrict_univ] using hv.cut_sub
    · exact
        { nonempty := hv.blocks_nonempty
          pairwise_disjoint := hv.blocks_disj
          covers := fun v ↦ hv.blocks_cover v (Finset.mem_univ v)
          topo := fun i j {u v} hu hv' hadj ↦
            hv.blocks_topo i j hu hv' (by simpa only [hrestrict_univ] using hadj) }
    · intro C hC
      simpa only [hrestrict_univ] using hv.blocks_wdiam C hC
    · simpa only [hrestrict_univ, Finset.card_univ] using hv.work_le
    · simpa only [Finset.card_univ] using hv.depth_le
  · intro x y hadj
    set n := Fintype.card V
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_nine_le hn
    by_cases hd4 : 4 ≤ d
    · have hadjU : (G.restrict Finset.univ).Adj x y := by rw [hrestrict_univ]; exact hadj
      have hcut := lddAuxPMF_cut_prob_le G hn hd4 hd_le Finset.univ hadjU
      have hlenU : ((G.restrict Finset.univ).edgeLen hadjU : ℕ) = (G.edgeLen hadj : ℕ) := by
        simp [edgeLen_restrict]
      rw [Finset.card_univ, hlenU, ← lddPMF_eq] at hcut
      have hlev := lddLevels_le_ten_mul_log (by omega : 1 ≤ n)
      have hstep_nn : 0 ≤ 20 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
          Real.log (n : ℝ) / (d : ℝ) := by positivity
      calc ((lddPMF G deg d).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal
          ≤ (lddLevels n : ℝ) *
              (20 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
                Real.log (n : ℝ) / (d : ℝ)) := hcut
        _ ≤ (10 * Real.log (n : ℝ)) *
              (20 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
                Real.log (n : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hlev hstep_nn
        _ = 200 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
              (Real.log (n : ℝ)) ^ 2 / (d : ℝ) := by ring
    · have hd_le3 : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hpr1 : ((lddPMF G deg d).toOuterMeasure {r | (x, y) ∈ r.cutEdges}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
      have hlogsq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hdeg3 : (3 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ deg + 3)
      have hw1 : (1 : ℝ) ≤ ((G.edgeLen hadj : ℕ) : ℝ) := by exact_mod_cast (G.edgeLen hadj).2
      have hnum_ge : (3 : ℝ) ≤ 200 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
          (Real.log (n : ℝ)) ^ 2 := by
        have h1 : (3 : ℝ) ≤ ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) := by nlinarith
        nlinarith
      have hge1 : (1 : ℝ) ≤ 200 * ((deg + 3 : ℕ) : ℝ) * ((G.edgeLen hadj : ℕ) : ℝ) *
          (Real.log (n : ℝ)) ^ 2 / (d : ℝ) := by
        rw [le_div_iff₀ hd_posR]
        linarith
      linarith

/-! ### Formalization Note Counterexample: Edge-Weight Factor in Lemma 3.5 (`main.tex:456`) -/

/-- **Counterexample to literal unweighted cut bound in Lemma 3.5 (`main.tex:456`)**:
on a 2-vertex bidirected cycle `G` whose edges `(0, 1)` and `(1, 0)` both have length `d + 1`,
ANY randomized decomposition `μ` whose outputs are always topologically ordered block partitions
of `G - E^{rem}` with weak diameter at most `d` must cut at least one edge of `G` with probability
at least `1 / 2` — independent of `d`. Thus an `O((log n)^2 / d)` bound without the edge-length
factor `ℓ(e)` (as actually used in `main.tex:486`) is impossible for general weighted digraphs. -/
theorem literal_ldd_unweighted_cut_fails (d : ℕ) :
    let G : WeightedDigraph (Fin 2) :=
      { weight := fun u v ↦ if u ≠ v then some ⟨d + 1, Nat.succ_pos d⟩ else none }
    ∀ (μ : PMF (Finset (Fin 2 × Fin 2) × List (Finset (Fin 2)))),
      (∀ out ∈ μ.support,
        IsTopologicalBlockOrder (G.deleteEdges out.1) out.2 ∧
        ∀ C ∈ out.2, G.HasWeakDiameter C d) →
      ∃ e ∈ G.edgeSet,
        (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {out | e ∈ out.1}).toReal := by
  intro G μ hvalid
  have hG01 : G.Adj 0 1 := by simp [G, Adj]; rfl
  have hG10 : G.Adj 1 0 := by simp [G, Adj]; rfl
  have hdist01 : ∀ (p : Walk G 0 1), d + 1 ≤ p.weight := by
    intro p
    cases p with
    | @cons _ b _ hadj rest =>
      have hne : (0 : Fin 2) ≠ b := by
        intro heq; subst heq; simp [G, Adj] at hadj
      have hlen : (G.edgeLen hadj : ℕ) = d + 1 := by
        simp only [G, edgeLen, hne, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
      rw [Walk.weight_cons, hlen]; omega
  have hmust_cut : ∀ out ∈ μ.support, (0, 1) ∈ out.1 ∨ (1, 0) ∈ out.1 := by
    intro out hout
    obtain ⟨htopo, hwdiam⟩ := hvalid out hout
    obtain ⟨C₀, hC₀, h0⟩ := htopo.covers 0
    obtain ⟨C₁, hC₁, h1⟩ := htopo.covers 1
    obtain ⟨i₀, hi₀, hC₀eq⟩ := List.mem_iff_getElem.mp hC₀
    obtain ⟨i₁, hi₁, hC₁eq⟩ := List.mem_iff_getElem.mp hC₁
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨h01, h10⟩
    have hadj01 : (G.deleteEdges out.1).Adj 0 1 := (adj_deleteEdges_iff _ _ _ _).mpr ⟨h01, hG01⟩
    have hadj10 : (G.deleteEdges out.1).Adj 1 0 := (adj_deleteEdges_iff _ _ _ _).mpr ⟨h10, hG10⟩
    have h0_get : (0 : Fin 2) ∈ out.2[i₀]'hi₀ := by simpa [hC₀eq] using h0
    have h1_get : (1 : Fin 2) ∈ out.2[i₁]'hi₁ := by simpa [hC₁eq] using h1
    have hle1 : i₀ ≤ i₁ := htopo.topo ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩ h0_get h1_get hadj01
    have hle2 : i₁ ≤ i₀ := htopo.topo ⟨i₁, hi₁⟩ ⟨i₀, hi₀⟩ h1_get h0_get hadj10
    have heq_idx : i₀ = i₁ := le_antisymm hle1 hle2
    have h1_in_C0 : (1 : Fin 2) ∈ C₀ := by
      rw [← hC₀eq]; simpa [heq_idx] using h1_get
    have hd_le : G.dist 0 1 ≤ d := (hasWeakDiameter_iff.mp (hwdiam C₀ hC₀)) 0 h0 1 h1_in_C0
    have hreach : G.Reachable 0 1 := Reachable.of_walk (Walk.single hG01)
    obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hreach
    have hpw := hdist01 p
    rw [← hp] at hd_le
    have : p.weight ≤ d := Nat.cast_le.mp hd_le
    omega
  have hunion_one :
      (μ.toOuterMeasure ({out | (0, 1) ∈ out.1} ∪ {out | (1, 0) ∈ out.1})).toReal = 1 := by
    have heq : μ.toOuterMeasure ({out | (0, 1) ∈ out.1} ∪ {out | (1, 0) ∈ out.1}) =
        μ.toOuterMeasure Set.univ := by
      apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
      ext out
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        and_iff_right_iff_imp]
      exact hmust_cut out
    rw [heq, PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]
  have hsubadd : (μ.toOuterMeasure ({out | (0, 1) ∈ out.1} ∪ {out | (1, 0) ∈ out.1})).toReal ≤
      (μ.toOuterMeasure {out | (0, 1) ∈ out.1}).toReal +
      (μ.toOuterMeasure {out | (1, 0) ∈ out.1}).toReal := by
    have h1 : μ.toOuterMeasure ({out | (0, 1) ∈ out.1} ∪ {out | (1, 0) ∈ out.1}) ≤
        μ.toOuterMeasure {out | (0, 1) ∈ out.1} + μ.toOuterMeasure {out | (1, 0) ∈ out.1} :=
      MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _
    have hnt1 := toOuterMeasure_ne_top μ {out | (0, 1) ∈ out.1}
    have hnt2 := toOuterMeasure_ne_top μ {out | (1, 0) ∈ out.1}
    simpa only [ENNReal.toReal_add hnt1 hnt2] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) h1
  rw [hunion_one] at hsubadd
  by_cases hge : (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {out | (0, 1) ∈ out.1}).toReal
  · exact ⟨(0, 1), by simp [edgeSet, hG01], hge⟩
  · exact ⟨(1, 0), by simp [edgeSet, hG10], by linarith⟩

end WeightedDigraph

end Papers.arxiv_2508_20302
