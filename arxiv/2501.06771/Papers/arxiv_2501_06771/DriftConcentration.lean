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

public import Papers.arxiv_2501_06771.EdgeMartingales

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2501_06771.AnalyticEstimates
import Papers.arxiv_2501_06771.MartingaleInequalities

/-!
# Edge-Drift Concentration and Deterministic Drift-to-Measure Reductions

This module formalizes the uniform subset concentration of internal-edge and cut-edge counts around
their predictable cumulative drifts via Azuma–Hoeffding and `2^n` subset union bounds, together
with the deterministic event implications reducing internal-edge counts `e(S)` to `μ(\tilde{S})^2`
and cut-edge counts `e(S, V \setminus S)` to `2 μ(\tilde{S}) (\sqrt{M} - μ(\tilde{S}))` under
simultaneous volume and drift concentration, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».innerEdges_sub_drift_prob_ge`,
  `Papers.«arxiv-2501.06771».innerEdges_sub_drift_concentration`: finite-horizon `1 - 2 · 2^{-ε n}`
  probability lower bound and `1 - o(1)` asymptotic concentration of `e(S)` around its `t₀`-prefix
  plus predictable volume-weighted drift sum uniformly over all `S ⊆ V(G_n^h)`.
* `Papers.«arxiv-2501.06771».edgesBetween_sub_drift_prob_ge`,
  `Papers.«arxiv-2501.06771».edgesBetween_sub_drift_concentration`: analogous uniform subset
  concentration of cut edges `e(S, V \setminus S)` around `treeCutEdgeProcess` plus cumulative
  `cutEdgeDrift`.
* `Papers.«arxiv-2501.06771».innerEdges_sub_muMeasure_sq_eventually`,
  `Papers.«arxiv-2501.06771».edgesBetween_sub_muMeasure_eventually`: deterministic asymptotic
  implications `(E ∩ V) → H` at `t₀ = h ⌊\log_2 n⌋` yielding the target `gEdge h` and
  `(3 / 2) gVol h + \sqrt{2 \ln 2}` error bounds for internal and cut edges.

## Source correspondence

* `modularity_PA.tex`, `\label{thm:edges_concentration}`
  (lines 306--319, 1053--1119), `\label{thm:edges_between_concentration}` (lines 321--330, 1120),
  and `\label{lemma:XM_as_Zis}` (lines 958--1032).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Azuma exponent, subset union bound, and tail-limit helpers -/

private lemma paMiniVertices_subset_Icc' (h n : ℕ) (S : Set ℕ) :
    paMiniVertices h n S ⊆ Set.Icc 1 (h * n) :=
  fun _ hu ↦ ((mem_paMiniVertices_iff h n S _).mp hu).1

private lemma sum_Icc_two_sub {t₀ M : ℕ} (ht1 : 1 ≤ t₀) (htM : t₀ ≤ M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 2 M, f j) - ∑ j ∈ Finset.Icc 2 t₀, f j =
      ∑ j ∈ Finset.Icc (t₀ + 1) M, f j := by
  rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right htM), add_sub_cancel_right]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega

private lemma measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset (Finset ℕ)) (F : Finset ℕ → Set Ω) :
    μ.real (⋃ A ∈ s, F A) ≤ ∑ A ∈ s, μ.real (F A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu : (⋃ A ∈ insert a s, F A) = F a ∪ ⋃ A ∈ s, F A := by ext ω; simp
    rw [hu, Finset.sum_insert ha]
    linarith [measureReal_union_le (μ := μ) (F a) (⋃ A ∈ s, F A)]

private lemma exp_neg_bEps_sq_div_eq {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h) ^ 2 / (2 * ((h * n : ℕ) : ℝ))) =
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_sq : bEps ε ^ 2 = (1 + ε) * 2 * Real.log 2 := by
    rw [bEps_def, Real.sq_sqrt (by positivity)]
  rw [Real.rpow_def_of_pos zero_lt_two]
  congr 1
  rw [div_pow, mul_pow, hb_sq, Real.sq_sqrt hh_pos.le]; push_cast
  field_simp [hh_pos.ne', hn_pos.ne']

private lemma prob_forall_subset_paGraph_ge {h n : ℕ} (hh : 1 ≤ h) {ε : ℝ}
    {P : Set ℕ → PATrajectory (h * n) → Prop}
    (hP : ∀ S : Set ℕ,
      (paTreeMeasure (h * n)).real {ω | ¬ P S ω} ≤ 2 * (2 : ℝ) ^ (-(1 + ε) * (n : ℝ))) :
    1 - 2 * (2 : ℝ) ^ (-ε * (n : ℝ)) ≤
      (paTreeMeasure (h * n)).real {ω | ∀ S ⊆ V(paGraph h n ω), P S ω} := by
  let Good : Set (PATrajectory (h * n)) := {ω | ∀ S ⊆ V(paGraph h n ω), P S ω}
  have hcompl : 1 - (paTreeMeasure (h * n)).real Goodᶜ ≤ (paTreeMeasure (h * n)).real Good := by
    have h1 := measureReal_union_le (μ := paTreeMeasure (h * n)) Good Goodᶜ
    rw [Set.union_compl_self, probReal_univ] at h1
    linarith
  have hsub : Goodᶜ ⊆ ⋃ A ∈ (Finset.Icc 1 n).powerset, {ω | ¬ P (A : Set ℕ) ω} := fun ω hω ↦ by
    change ¬ ∀ S ⊆ V(paGraph h n ω), P S ω at hω
    push Not at hω
    obtain ⟨S, hSV, hnotP⟩ := hω
    rw [vertexSet_paGraph hh ω] at hSV
    let hSfin : S.Finite := (Set.finite_Icc 1 n).subset hSV
    refine Set.mem_iUnion₂.mpr ⟨hSfin.toFinset, Finset.mem_powerset.mpr fun x hx ↦
      Finset.mem_Icc.mpr (hSV (hSfin.mem_toFinset.mp hx)), ?_⟩
    simpa only [Set.mem_ofPred_eq, hSfin.coe_toFinset] using hnotP
  have hbad : (paTreeMeasure (h * n)).real Goodᶜ ≤ 2 * (2 : ℝ) ^ (-ε * (n : ℝ)) := by
    calc (paTreeMeasure (h * n)).real Goodᶜ
        ≤ (paTreeMeasure (h * n)).real
            (⋃ A ∈ (Finset.Icc 1 n).powerset, {ω | ¬ P (A : Set ℕ) ω}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ A ∈ (Finset.Icc 1 n).powerset,
            (paTreeMeasure (h * n)).real {ω | ¬ P (A : Set ℕ) ω} :=
          measureReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _A ∈ (Finset.Icc 1 n).powerset, (2 * (2 : ℝ) ^ (-(1 + ε) * (n : ℝ))) :=
          Finset.sum_le_sum fun A _ ↦ hP (A : Set ℕ)
      _ = ((2 ^ n : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(1 + ε) * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_powerset, Nat.card_Icc,
            show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = 2 * (2 : ℝ) ^ (-ε * (n : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n,
            show (2 : ℝ) ^ (n : ℝ) * (2 * (2 : ℝ) ^ (-(1 + ε) * (n : ℝ))) =
              2 * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(1 + ε) * (n : ℝ))) by ring,
            ← Real.rpow_add zero_lt_two]
          congr 2; ring
  linarith

private lemma tendsto_one_sub_two_mul_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ 1 - 2 * (2 : ℝ) ^ (-ε * (n : ℝ))) atTop (𝓝 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < ε * Real.log 2 := mul_pos hε hlog2
  have hlin : Tendsto (fun n : ℕ ↦ (ε * Real.log 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-ε * (n : ℝ))) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  simpa using tendsto_const_nhds.sub (hexp.const_mul 2)

/-! ### Uniform internal-edge drift concentration (`\label{lemma:XM_as_Zis}`) -/

private lemma innerEdgeMartingale_diff_eq {h n t₀ : ℕ} (hh : 1 ≤ h)
    (ht₀ : t₀ ∈ Set.Icc 1 (h * n)) (hdvd : h ∣ t₀) (S : Set ℕ) (ω : PATrajectory (h * n)) :
    innerEdgeMartingale (h * n) (paMiniVertices h n S) (h * n) ω -
        innerEdgeMartingale (h * n) (paMiniVertices h n S) t₀ ω =
      ((paGraph h n ω).innerEdges S : ℝ) -
        (((paGraph h n ω).innerEdges (prefixSet S (t₀ / h)) : ℝ) +
          ∑ i ∈ Finset.Icc (t₀ + 1) (h * n),
            indDelta (paMiniVertices h n S) i *
              (treeVolProcess (h * n) (paMiniVertices h n S) (i - 1) ω + 1) /
                (2 * (i : ℝ) - 1)) := by
  rcases ht₀ with ⟨ht1, htM⟩
  have hM1 : 1 ≤ h * n := ht1.trans htM
  let mS := paMiniVertices h n S
  rw [innerEdgeMartingale_eq ⟨hM1, le_rfl⟩, innerEdgeMartingale_eq ⟨ht1, htM⟩]
  have hX_top : treeInnerEdgeProcess (h * n) mS (h * n) ω =
      ((paGraph h n ω).innerEdges S : ℝ) := by
    rw [treeInnerEdgeProcess_self hM1,
      prefixSet_eq_self_of_subset (paMiniVertices_subset_Icc' h n S),
      ← innerEdges_paGraph_eq_paTree hh ω S]
  have hq_eq : h * (t₀ / h) = t₀ := Nat.mul_div_cancel' hdvd
  have hq_le : t₀ / h ≤ n := Nat.le_of_mul_le_mul_left (hq_eq.trans_le htM) hh
  have hq1 : 1 ≤ h * (t₀ / h) := by rwa [hq_eq]
  have hX_bot : treeInnerEdgeProcess (h * n) mS t₀ ω =
      ((paGraph h n ω).innerEdges (prefixSet S (t₀ / h)) : ℝ) := by
    conv_lhs => rw [← hq_eq]
    rw [treeInnerEdgeProcess_of_le hq1 (Nat.mul_le_mul_left h hq_le) mS ω,
      prefixSet_def, ← Nat.cast_inj.mpr (innerEdges_paGraph_inter_Icc_eq_paTree hh hq_le ω S),
      ← prefixSet_def]
  have hsum_drift :
      (∑ j ∈ Finset.Icc 2 (h * n), innerEdgeDrift (h * n) mS j ω) -
        ∑ j ∈ Finset.Icc 2 t₀, innerEdgeDrift (h * n) mS j ω =
      ∑ i ∈ Finset.Icc (t₀ + 1) (h * n),
        indDelta mS i * (treeVolProcess (h * n) mS (i - 1) ω + 1) / (2 * (i : ℝ) - 1) := by
    rw [sum_Icc_two_sub ht1 htM]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    exact innerEdgeDrift_eq ⟨by omega, hi2⟩ mS ω
  rw [hX_top, hX_bot]; linarith [hsum_drift]

/-- Finite-horizon uniform concentration lower bound for internal edges around their predictable
cumulative drift: for `1 ≤ h`, `t₀ ∈ {1, …, h * n}` divisible by `h`, and `ε > 0`, with
probability at least `1 - 2 · 2^{-ε n}`, every vertex subset `S ⊆ V(G_n^h)` satisfies
`|e(S) - (e(S_{t₀/h}) + ∑_{i=t₀+1}^{hn} δ_i (Z_{i-1} + 1) / (2i - 1))| ≤ B_ε (hn) / √h`. -/
theorem innerEdges_sub_drift_prob_ge {h n t₀ : ℕ} (hh : 1 ≤ h) (ht₀ : t₀ ∈ Set.Icc 1 (h * n))
    (hdvd : h ∣ t₀) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * (2 : ℝ) ^ (-ε * (n : ℝ)) ≤
      (paTreeMeasure (h * n)).real {ω |
        ∀ S ⊆ V(paGraph h n ω),
          |((paGraph h n ω).innerEdges S : ℝ) -
            (((paGraph h n ω).innerEdges (prefixSet S (t₀ / h)) : ℝ) +
              ∑ i ∈ Finset.Icc (t₀ + 1) (h * n),
                indDelta (paMiniVertices h n S) i *
                  (treeVolProcess (h * n) (paMiniVertices h n S) (i - 1) ω + 1) /
                    (2 * (i : ℝ) - 1))| ≤
          bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h} := by
  have hM1 : 1 ≤ h * n := ht₀.1.trans ht₀.2
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at hM1
    exact hn
  refine prob_forall_subset_paGraph_ge hh fun S ↦ ?_
  let mS := paMiniVertices h n S
  let x : ℝ := bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h
  have hx : 0 < x := div_pos (mul_pos (bEps_pos (by linarith)) (by exact_mod_cast hM1))
    (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  have hB : 0 < ((h * n : ℕ) : ℝ) := by exact_mod_cast hM1
  have hb : ∀ j ∈ Set.Icc (t₀ + 1) (h * n), ∀ᵐ ω ∂(paTreeMeasure (h * n)),
      |innerEdgeMartingale (h * n) mS j ω - innerEdgeMartingale (h * n) mS (j - 1) ω| ≤
        indDelta mS j := fun j hj ↦
    abs_innerEdgeMartingale_sub_le_ae ⟨by have := ht₀.1; have := hj.1; omega, hj.2⟩ mS
  have hsum : ∑ j ∈ Finset.Icc (t₀ + 1) (h * n), (indDelta mS j) ^ 2 ≤ ((h * n : ℕ) : ℝ) := by
    calc ∑ j ∈ Finset.Icc (t₀ + 1) (h * n), (indDelta mS j) ^ 2
        ≤ ∑ _j ∈ Finset.Icc (t₀ + 1) (h * n), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by rw [indDelta_sq]; exact indDelta_le_one mS j
      _ = ((h * n + 1 - (t₀ + 1) : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          mul_one]
      _ ≤ ((h * n : ℕ) : ℝ) := by exact_mod_cast (by omega : h * n + 1 - (t₀ + 1) ≤ h * n)
  have haz := azuma_hoeffding_abs_inequality_Icc (martingale_innerEdgeMartingale (h * n) mS)
    ht₀.2 hb hB hsum hx
  rw [exp_neg_bEps_sq_div_eq hh hn1 hε] at haz
  refine (measureReal_mono fun ω hω ↦ ?_).trans haz
  simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
  rw [innerEdgeMartingale_diff_eq hh ht₀ hdvd S ω]
  exact hω.le

/-- Asymptotic `1 - o(1)` uniform concentration of internal edges around their predictable
cumulative drift along any sequence `t₀ : ℕ → ℕ` eventually in `{1, …, h * n}` and divisible by
`h`. -/
theorem innerEdges_sub_drift_concentration {h : ℕ} (hh : 1 ≤ h) {t₀ : ℕ → ℕ}
    (ht₀ : ∀ᶠ n in atTop, t₀ n ∈ Set.Icc 1 (h * n) ∧ h ∣ t₀ n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (paTreeMeasure (h * n)).real {ω |
        ∀ S ⊆ V(paGraph h n ω),
          |((paGraph h n ω).innerEdges S : ℝ) -
            (((paGraph h n ω).innerEdges (prefixSet S (t₀ n / h)) : ℝ) +
              ∑ i ∈ Finset.Icc (t₀ n + 1) (h * n),
                indDelta (paMiniVertices h n S) i *
                  (treeVolProcess (h * n) (paMiniVertices h n S) (i - 1) ω + 1) /
                    (2 * (i : ℝ) - 1))| ≤
          bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h}) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_two_mul_rpow_neg hε)
    tendsto_const_nhds
    (ht₀.mono fun _ hn ↦ innerEdges_sub_drift_prob_ge hh hn.1 hn.2 hε)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-! ### Uniform cut-edge drift concentration -/

private lemma cutEdgeMartingale_diff_eq {h n t₀ : ℕ} (hh : 1 ≤ h)
    (ht₀ : t₀ ∈ Set.Icc 1 (h * n)) (S : Set ℕ) (ω : PATrajectory (h * n)) :
    cutEdgeMartingale (h * n) (paMiniVertices h n S) (h * n) ω -
        cutEdgeMartingale (h * n) (paMiniVertices h n S) t₀ ω =
      ((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
        (treeCutEdgeProcess (h * n) (paMiniVertices h n S) t₀ ω +
          ∑ i ∈ Finset.Icc (t₀ + 1) (h * n),
            cutEdgeDrift (h * n) (paMiniVertices h n S) i ω) := by
  rcases ht₀ with ⟨ht1, htM⟩
  have hM1 : 1 ≤ h * n := ht1.trans htM
  let mS := paMiniVertices h n S
  rw [cutEdgeMartingale_eq ⟨hM1, le_rfl⟩, cutEdgeMartingale_eq ⟨ht1, htM⟩]
  have hY_top : treeCutEdgeProcess (h * n) mS (h * n) ω =
      ((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) := by
    rw [treeCutEdgeProcess_self hM1,
      Set.inter_eq_left.mpr (paMiniVertices_subset_Icc' h n S),
      ← paMiniVertices_sdiff h n S, ← vertexSet_paGraph hh ω,
      ← edgesBetween_paGraph_eq_paTree hh ω S (V(paGraph h n ω) \ S)]
  have hsum_drift := sum_Icc_two_sub ht1 htM (fun j ↦ cutEdgeDrift (h * n) mS j ω)
  rw [hY_top]; linarith [hsum_drift]

/-- Finite-horizon uniform concentration lower bound for cut edges `e(S, V \setminus S)` around
their `t₀`-prefix cut count plus cumulative predictable `cutEdgeDrift`. -/
theorem edgesBetween_sub_drift_prob_ge {h n t₀ : ℕ} (hh : 1 ≤ h)
    (ht₀ : t₀ ∈ Set.Icc 1 (h * n)) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * (2 : ℝ) ^ (-ε * (n : ℝ)) ≤
      (paTreeMeasure (h * n)).real {ω |
        ∀ S ⊆ V(paGraph h n ω),
          |((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
            (treeCutEdgeProcess (h * n) (paMiniVertices h n S) t₀ ω +
              ∑ i ∈ Finset.Icc (t₀ + 1) (h * n),
                cutEdgeDrift (h * n) (paMiniVertices h n S) i ω)| ≤
          bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h} := by
  have hM1 : 1 ≤ h * n := ht₀.1.trans ht₀.2
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at hM1
    exact hn
  refine prob_forall_subset_paGraph_ge hh fun S ↦ ?_
  let mS := paMiniVertices h n S
  let x : ℝ := bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h
  have hx : 0 < x := div_pos (mul_pos (bEps_pos (by linarith)) (by exact_mod_cast hM1))
    (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  have hB : 0 < ((h * n : ℕ) : ℝ) := by exact_mod_cast hM1
  have hb : ∀ j ∈ Set.Icc (t₀ + 1) (h * n), ∀ᵐ ω ∂(paTreeMeasure (h * n)),
      |cutEdgeMartingale (h * n) mS j ω - cutEdgeMartingale (h * n) mS (j - 1) ω| ≤ (1 : ℝ) :=
    fun j hj ↦ abs_cutEdgeMartingale_sub_le_ae ⟨by have := ht₀.1; have := hj.1; omega, hj.2⟩ mS
  have hsum : ∑ _j ∈ Finset.Icc (t₀ + 1) (h * n), (1 : ℝ) ^ 2 ≤ ((h * n : ℕ) : ℝ) := by
    rw [one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : h * n + 1 - (t₀ + 1) ≤ h * n)
  have haz := azuma_hoeffding_abs_inequality_Icc (martingale_cutEdgeMartingale (h * n) mS)
    ht₀.2 hb hB hsum hx
  rw [exp_neg_bEps_sq_div_eq hh hn1 hε] at haz
  refine (measureReal_mono fun ω hω ↦ ?_).trans haz
  simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
  rw [cutEdgeMartingale_diff_eq hh ht₀ S ω]
  exact hω.le

/-- Asymptotic `1 - o(1)` uniform concentration of cut edges `e(S, V \setminus S)` around
`treeCutEdgeProcess` plus cumulative predictable `cutEdgeDrift`. -/
theorem edgesBetween_sub_drift_concentration {h : ℕ} (hh : 1 ≤ h) {t₀ : ℕ → ℕ}
    (ht₀ : ∀ᶠ n in atTop, t₀ n ∈ Set.Icc 1 (h * n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (paTreeMeasure (h * n)).real {ω |
        ∀ S ⊆ V(paGraph h n ω),
          |((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
            (treeCutEdgeProcess (h * n) (paMiniVertices h n S) (t₀ n) ω +
              ∑ i ∈ Finset.Icc (t₀ n + 1) (h * n),
                cutEdgeDrift (h * n) (paMiniVertices h n S) i ω)| ≤
          bEps ε * ((h * n : ℕ) : ℝ) / Real.sqrt h}) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_two_mul_rpow_neg hε)
    tendsto_const_nhds
    (ht₀.mono fun _ hn ↦ edgesBetween_sub_drift_prob_ge hh hn hε)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-! ### Deterministic drift-to-measure reduction helpers -/

private lemma bEps_half_le {ε : ℝ} (hε : 0 < ε) :
    bEps (ε / 2) ≤ (1 + ε / 2) * Real.sqrt (2 * Real.log 2) := by
  have hlog2 : 0 ≤ 2 * Real.log 2 := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [bEps_def, show (1 + ε / 2) * 2 * Real.log 2 = (1 + ε / 2) * (2 * Real.log 2) by ring,
    Real.sqrt_mul (by linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma pi_div_four_sum_indDelta_coeffC_sq_le {M : ℕ} (hM : 1 ≤ M) (S : Set ℕ) :
    (Real.pi / 4) * ∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2 ≤
      Real.pi / 4 + Real.log M + 1 := by
  have hsplit : ∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2 =
      (indDelta S 1 * coeffC 0) ^ 2 +
        ∑ i ∈ Finset.Icc 2 M, (indDelta S i * coeffC (i - 1)) ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hM : Finset.Icc 1 1 ⊆ Finset.Icc 1 M),
      Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, add_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext j; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hsplit, mul_add, coeffC_zero, mul_one, indDelta_sq]
  have hhead : (Real.pi / 4) * indDelta S 1 ≤ Real.pi / 4 :=
    mul_le_of_le_one_right (by positivity) (indDelta_le_one S 1)
  have htail : (Real.pi / 4) * ∑ i ∈ Finset.Icc 2 M, (indDelta S i * coeffC (i - 1)) ^ 2 ≤
      ∑ i ∈ Finset.Icc 2 M, (1 / (i : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hm1 : 1 ≤ i - 1 := by omega
    have hm_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hc_hi := (coeffC_bounds hm1).2
    have hcsq : coeffC (i - 1) ^ 2 ≤ 1 / (Real.pi * ((i - 1 : ℕ) : ℝ)) := by
      have hsq := pow_le_pow_left₀ (coeffC_nonneg _) hc_hi 2
      rwa [one_div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hterm_le : (Real.pi / 4) * (indDelta S i * coeffC (i - 1)) ^ 2 ≤
        1 / (4 * ((i - 1 : ℕ) : ℝ)) := by
      rw [mul_pow, indDelta_sq]
      calc (Real.pi / 4) * (indDelta S i * coeffC (i - 1) ^ 2)
          ≤ (Real.pi / 4) * coeffC (i - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (sq_nonneg _) (indDelta_le_one S i)) (by positivity)
        _ ≤ (Real.pi / 4) * (1 / (Real.pi * ((i - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hcsq (by positivity)
        _ = 1 / (4 * ((i - 1 : ℕ) : ℝ)) := by field_simp [Real.pi_pos.ne']
    have hi_le : (i : ℝ) ≤ 4 * ((i - 1 : ℕ) : ℝ) := by
      have hnat : i ≤ 4 * (i - 1) := by omega
      exact_mod_cast hnat
    exact hterm_le.trans (one_div_le_one_div_of_le (by positivity) hi_le)
  have hharm := sum_Icc_inv_le_log_div_add le_rfl hM
  simp only [Nat.cast_one, div_one, one_pow, mul_one] at hharm
  linarith

private lemma abs_sum_vol_drift_sub_le {M t₀ : ℕ} (ht₀ : t₀ ∈ Set.Icc 1 M) (A B : Set ℕ)
    {ω : PATrajectory M} {C : ℝ} (hC : 0 < C)
    (hB_vol : ∀ t ∈ Set.Icc t₀ M,
      |treeVolProcess M B t ω - 2 * Real.sqrt t * muMeasure M (prefixSet B t)| ≤ C * (t : ℝ)) :
    |(∑ i ∈ Finset.Icc (t₀ + 1) M,
        indDelta A i * treeVolProcess M B (i - 1) ω / (2 * (i : ℝ) - 1)) -
      ∑ i ∈ Finset.Icc (t₀ + 1) M,
        indDelta A i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
          muMeasure M (prefixSet B (i - 1)) / (2 * (i : ℝ) - 1))| ≤
      (C / 2) * (M : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.Icc (t₀ + 1) M,
      |indDelta A i * treeVolProcess M B (i - 1) ω / (2 * (i : ℝ) - 1) -
        indDelta A i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
          muMeasure M (prefixSet B (i - 1)) / (2 * (i : ℝ) - 1))| ≤
      indDelta A i * (C * ((i : ℝ) - 1) / (2 * (i : ℝ) - 1)) := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiM⟩
    have ht1 : 1 ≤ t₀ := ht₀.1
    have hi_ge2 : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
    have hden_pos : 0 < 2 * (i : ℝ) - 1 := by linarith
    have hv := hB_vol (i - 1) ⟨by omega, by omega⟩
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [show indDelta A i * treeVolProcess M B (i - 1) ω / (2 * (i : ℝ) - 1) -
          indDelta A i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
            muMeasure M (prefixSet B (i - 1)) / (2 * (i : ℝ) - 1)) =
        indDelta A i * ((treeVolProcess M B (i - 1) ω -
          2 * Real.sqrt ((i - 1 : ℕ) : ℝ) * muMeasure M (prefixSet B (i - 1))) /
            (2 * (i : ℝ) - 1)) by ring,
      abs_mul, abs_of_nonneg (indDelta_nonneg A i), abs_div, abs_of_pos hden_pos]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden_pos.le)
      (indDelta_nonneg A i)
    rwa [← hcast]
  have hsum := sum_indDelta_mul_sub_one_div_le ht₀ A hC
  have ht0_nn : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  linarith [Finset.sum_le_sum hterm, mul_nonneg (half_pos hC).le ht0_nn]

private lemma eventually_sublinear_err_le_mul {h : ℕ} (hh : 1 ≤ h)
    (c₁ c₂ c₃ c₄ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      c₁ * ((h * ⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) +
        c₂ * Real.log ((h * n : ℕ) : ℝ) +
        c₃ * Real.sqrt ((h * n : ℕ) : ℝ) + c₄ ≤
      δ * ((h * n : ℕ) : ℝ) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hM_top : Tendsto (fun n : ℕ ↦ ((h * n : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.const_mul_atTop hh_pos tendsto_natCast_atTop_atTop).congr fun n ↦ by push_cast; rfl
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((h * n : ℕ) : ℝ) / ((h * n : ℕ) : ℝ))
      atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hM_top).congr
      fun _ ↦ by simp [Function.comp_apply]
  have ht0_div : Tendsto (fun n : ℕ ↦
      ((h * ⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) ?_
      (mul_zero ((h : ℝ) / Real.log 2) ▸ hlog_div.const_mul ((h : ℝ) / Real.log 2))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfl_le : (⌊Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      have hnn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      exact (Nat.floor_le hnn).trans_eq (by rw [Real.logb])
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((h * n : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_mul_of_pos_left n hh)
    calc ((h * ⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)
        = (h : ℝ) * (⌊Real.logb 2 (n : ℝ)⌋₊ : ℝ) / ((h * n : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
      _ ≤ (h : ℝ) * (Real.log ((h * n : ℕ) : ℝ) / Real.log 2) / ((h * n : ℕ) : ℝ) := by
          gcongr; exact hfl_le.trans (div_le_div_of_nonneg_right hlog_mono hlog2.le)
      _ = (h : ℝ) / Real.log 2 * (Real.log ((h * n : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)) := by ring
  have hsqrt_div : Tendsto (fun n : ℕ ↦ Real.sqrt ((h * n : ℕ) : ℝ) / ((h * n : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hM_top)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hM_pos : 0 < ((h * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh hn1
    have hs_pos : 0 < Real.sqrt ((h * n : ℕ) : ℝ) := Real.sqrt_pos.mpr hM_pos
    simp only [Function.comp_apply]
    field_simp [hM_pos.ne', hs_pos.ne']
    exact (Real.sq_sqrt hM_pos.le).symm
  have hinv : Tendsto (fun n : ℕ ↦ (((h * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hM_top
  have hcomb : Tendsto (fun n : ℕ ↦
      c₁ * (((h * ⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)) +
        c₂ * (Real.log ((h * n : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)) +
        c₃ * (Real.sqrt ((h * n : ℕ) : ℝ) / ((h * n : ℕ) : ℝ)) +
        c₄ * (((h * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (((ht0_div.const_mul c₁).add (hlog_div.const_mul c₂)).add
      (hsqrt_div.const_mul c₃)).add (hinv.const_mul c₄)
  filter_upwards [(tendsto_order.mp hcomb).2 δ hδ, eventually_ge_atTop 1] with n hlt hn1
  have hM_pos : 0 < ((h * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh hn1
  have hlt' : (c₁ * ((h * ⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) +
      c₂ * Real.log ((h * n : ℕ) : ℝ) +
      c₃ * Real.sqrt ((h * n : ℕ) : ℝ) + c₄) / ((h * n : ℕ) : ℝ) < δ := by
    convert hlt using 1; ring
  exact ((div_lt_iff₀ hM_pos).mp hlt').le

/-! ### Deterministic `(E ∩ V) → H` implications for internal and cut edges -/

/-- Deterministic asymptotic reduction `(E ∩ V) → H` for internal edges: for `1 ≤ h`, `ε > 0`, and
`t₀ = h ⌊\log_2 n⌋`, eventually for all `n` and every trajectory `ω`, simultaneous `ε / 2`-level
volume concentration on `[t₀, hn]` and `ε / 2`-level internal-edge drift concentration imply
`|e(S) - μ(\tilde{S})^2| ≤ (1 + ε) g_E(h) (hn) / √h` for all `S ⊆ V(G_n^h)`. -/
theorem innerEdges_sub_muMeasure_sq_eventually {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ω : PATrajectory (h * n),
      (∀ t ∈ Set.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊) (h * n), ∀ S ⊆ V(paGraph h n ω),
        |treeVolProcess (h * n) (paMiniVertices h n S) t ω -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet (paMiniVertices h n S) t)| ≤
          (1 + ε / 2) * gVol h * (t : ℝ) / Real.sqrt h) →
      (∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).innerEdges S : ℝ) -
            (((paGraph h n ω).innerEdges
                (prefixSet S ((h * ⌊Real.logb 2 (n : ℝ)⌋₊) / h)) : ℝ) +
              ∑ i ∈ Finset.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊ + 1) (h * n),
                indDelta (paMiniVertices h n S) i *
                  (treeVolProcess (h * n) (paMiniVertices h n S) (i - 1) ω + 1) /
                    (2 * (i : ℝ) - 1))| ≤
          bEps (ε / 2) * ((h * n : ℕ) : ℝ) / Real.sqrt h) →
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).innerEdges S : ℝ) -
            muMeasure (h * n) (paMiniVertices h n S) ^ 2| ≤
          (1 + ε) * gEdge h * ((h * n : ℕ) : ℝ) / Real.sqrt h := by
  have hδ : 0 < (ε / 2) * gEdge h / Real.sqrt h :=
    div_pos (mul_pos (half_pos hε) (gEdge_pos h)) (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  filter_upwards [eventually_ge_atTop 2,
    eventually_sublinear_err_le_mul hh 9 25 0 (17 + Real.pi / 4) hδ] with n hn2 herr ω hV hE S hS
  let M := h * n
  let t₀ := h * ⌊Real.logb 2 (n : ℝ)⌋₊
  have hfl_mem : ⌊Real.logb 2 (n : ℝ)⌋₊ ∈ Set.Icc 1 n := by
    rw [floor_logb_two_eq_nat_log]
    exact ⟨(by decide : Nat.log 2 2 = 1) ▸ Nat.log_mono_right hn2, nat_log_two_le_self n⟩
  have ht₀ : t₀ ∈ Set.Icc 1 M :=
    ⟨hh.trans (Nat.le_mul_of_pos_right h hfl_mem.1), Nat.mul_le_mul_left h hfl_mem.2⟩
  have hM1 : 1 ≤ M := ht₀.1.trans ht₀.2
  let mS := paMiniVertices h n S
  have hX0_le : |((paGraph h n ω).innerEdges (prefixSet S (t₀ / h)) : ℝ)| ≤ (t₀ : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.mul_div_right _ hh, prefixSet_def,
      innerEdges_paGraph_inter_Icc_eq_paTree hh hfl_mem.2 ω S]
    exact_mod_cast ((paTree t₀ _).innerEdges_le_edgeCount _).trans_eq (edgeCount_paTree t₀ _)
  set cV : ℝ := (1 + ε / 2) * gVol h / Real.sqrt h
  have hcV_pos : 0 < cV := div_pos (mul_pos (by linarith) (gVol_pos h))
    (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  have hvol_err := abs_sum_vol_drift_sub_le ht₀ mS mS (ω := ω) hcV_pos fun t ht ↦ by
    simpa [cV, mul_div_right_comm] using hV t ht S hS
  have hsplit_drift :
      (∑ i ∈ Finset.Icc (t₀ + 1) M,
          indDelta mS i * (treeVolProcess M mS (i - 1) ω + 1) / (2 * (i : ℝ) - 1)) =
        (∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta mS i / (2 * (i : ℝ) - 1)) +
          ∑ i ∈ Finset.Icc (t₀ + 1) M,
            indDelta mS i * treeVolProcess M mS (i - 1) ω / (2 * (i : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum1 := abs_sum_indDelta_div_sub_le ht₀ mS
  have hsum2 := abs_sum_indDelta_sqrt_muMeasure_sub_le ht₀ mS
  have hdiag := pi_div_four_sum_indDelta_coeffC_sq_le hM1 mS
  have hdiag_nn : 0 ≤ (Real.pi / 4) *
      ∑ i ∈ Finset.Icc 1 M, (indDelta mS i * coeffC (i - 1)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlog_le : Real.log (t₀ : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by exact_mod_cast ht₀.1) (by exact_mod_cast ht₀.2)
  have hmu_sq := muMeasure_sq_eq M mS
  have hrate : (bEps (ε / 2) + (1 + ε / 2) * gVol h / 2) * (M : ℝ) / Real.sqrt h ≤
      (1 + ε / 2) * gEdge h * (M : ℝ) / Real.sqrt h := by
    have hb := bEps_half_le hε
    rw [gEdge_def]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (Real.sqrt_nonneg _)
  have hdrift_ev := hE S hS
  set S_dr := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mS i * (treeVolProcess M mS (i - 1) ω + 1) / (2 * (i : ℝ) - 1)
  set S₁ := ∑ i ∈ Finset.Icc (t₀ + 1) M, indDelta mS i / (2 * (i : ℝ) - 1)
  set S_vz := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mS i * treeVolProcess M mS (i - 1) ω / (2 * (i : ℝ) - 1)
  set S₂ := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mS i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
      muMeasure M (prefixSet mS (i - 1)) / (2 * (i : ℝ) - 1))
  set D₁ := ∑ i ∈ Finset.Icc 1 M, (indDelta mS i * coeffC (i - 1)) ^ 2
  set D₂ := ∑ i ∈ Finset.Icc 1 M, indDelta mS i * coeffC (i - 1) *
    ∑ j ∈ Finset.Icc 1 (i - 1), indDelta mS j * coeffC (j - 1)
  set X := ((paGraph h n ω).innerEdges S : ℝ)
  set X₀ := ((paGraph h n ω).innerEdges (prefixSet S (t₀ / h)) : ℝ)
  have hid : X - muMeasure M mS ^ 2 =
      (X - (X₀ + S_dr)) + X₀ + (S_vz - S₂) +
        (S₁ - (Real.pi / 2) * D₁) + (S₂ - (Real.pi / 2) * D₂) + (Real.pi / 4) * D₁ := by
    rw [hmu_sq, hsplit_drift]; ring
  have habs_tri : |X - muMeasure M mS ^ 2| ≤
      |X - (X₀ + S_dr)| + |X₀| + |S_vz - S₂| +
        |S₁ - (Real.pi / 2) * D₁| + |S₂ - (Real.pi / 2) * D₂| + |(Real.pi / 4) * D₁| := by
    rw [hid]
    linarith [abs_add_le (X - (X₀ + S_dr) + X₀ + (S_vz - S₂) +
        (S₁ - (Real.pi / 2) * D₁) + (S₂ - (Real.pi / 2) * D₂)) ((Real.pi / 4) * D₁),
      abs_add_le (X - (X₀ + S_dr) + X₀ + (S_vz - S₂) +
        (S₁ - (Real.pi / 2) * D₁)) (S₂ - (Real.pi / 2) * D₂),
      abs_add_le (X - (X₀ + S_dr) + X₀ + (S_vz - S₂)) (S₁ - (Real.pi / 2) * D₁),
      abs_add_le (X - (X₀ + S_dr) + X₀) (S_vz - S₂),
      abs_add_le (X - (X₀ + S_dr)) X₀]
  rw [abs_of_nonneg hdiag_nn] at habs_tri
  change |X - (X₀ + S_dr)| ≤ bEps (ε / 2) * (M : ℝ) / Real.sqrt h at hdrift_ev
  change 9 * (t₀ : ℝ) + 25 * Real.log (M : ℝ) + 0 * Real.sqrt (M : ℝ) + (17 + Real.pi / 4) ≤
    (ε / 2) * gEdge h / Real.sqrt h * (M : ℝ) at herr
  change |X - muMeasure M mS ^ 2| ≤ (1 + ε) * gEdge h * (M : ℝ) / Real.sqrt h
  have hcV_eq : (cV / 2) * (M : ℝ) = ((1 + ε / 2) * gVol h / 2) * (M : ℝ) / Real.sqrt h := by
    dsimp only [cV]; ring
  have hlin_rate :
      bEps (ε / 2) * (M : ℝ) / Real.sqrt h +
        ((1 + ε / 2) * gVol h / 2) * (M : ℝ) / Real.sqrt h =
      (bEps (ε / 2) + (1 + ε / 2) * gVol h / 2) * (M : ℝ) / Real.sqrt h := by ring
  have hgoal_split : (1 + ε / 2) * gEdge h * (M : ℝ) / Real.sqrt h +
      ((ε / 2) * gEdge h / Real.sqrt h) * (M : ℝ) =
      (1 + ε) * gEdge h * (M : ℝ) / Real.sqrt h := by ring
  linarith

/-- Deterministic asymptotic reduction `(E ∩ V) → H` for cut edges: for `1 ≤ h`, `ε > 0`, and
`t₀ = h ⌊\log_2 n⌋`, eventually for all `n` and every trajectory `ω`, simultaneous `ε / 2`-level
volume concentration on `[t₀, hn]` and `ε / 2`-level cut-edge drift concentration imply
`|e(S, V \setminus S) - 2 μ(\tilde{S}) (√(hn) - μ(\tilde{S}))| ≤
(1 + ε) ((3 / 2) g_V(h) + √(2 ln 2)) (hn) / √h` for all `S ⊆ V(G_n^h)`. -/
theorem edgesBetween_sub_muMeasure_eventually {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ω : PATrajectory (h * n),
      (∀ t ∈ Set.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊) (h * n), ∀ S ⊆ V(paGraph h n ω),
        |treeVolProcess (h * n) (paMiniVertices h n S) t ω -
            2 * Real.sqrt t * muMeasure (h * n) (prefixSet (paMiniVertices h n S) t)| ≤
          (1 + ε / 2) * gVol h * (t : ℝ) / Real.sqrt h) →
      (∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
            (treeCutEdgeProcess (h * n) (paMiniVertices h n S) (h * ⌊Real.logb 2 (n : ℝ)⌋₊) ω +
              ∑ i ∈ Finset.Icc (h * ⌊Real.logb 2 (n : ℝ)⌋₊ + 1) (h * n),
                cutEdgeDrift (h * n) (paMiniVertices h n S) i ω)| ≤
          bEps (ε / 2) * ((h * n : ℕ) : ℝ) / Real.sqrt h) →
      ∀ S ⊆ V(paGraph h n ω),
        |((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ) -
            2 * muMeasure (h * n) (paMiniVertices h n S) *
              (Real.sqrt ((h * n : ℕ) : ℝ) - muMeasure (h * n) (paMiniVertices h n S))| ≤
          (1 + ε) * ((3 / 2) * gVol h + Real.sqrt (2 * Real.log 2)) *
            ((h * n : ℕ) : ℝ) / Real.sqrt h := by
  let gCut : ℝ := (3 / 2) * gVol h + Real.sqrt (2 * Real.log 2)
  have hgCut_pos : 0 < gCut := by
    dsimp only [gCut]
    have := gVol_pos h; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hδ : 0 < (ε / 2) * gCut / Real.sqrt h :=
    div_pos (mul_pos (half_pos hε) hgCut_pos) (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  filter_upwards [eventually_ge_atTop 2,
    eventually_sublinear_err_le_mul hh 17 16 4 18 hδ] with n hn2 herr ω hV hE S hS
  let M := h * n
  let t₀ := h * ⌊Real.logb 2 (n : ℝ)⌋₊
  have hfl_mem : ⌊Real.logb 2 (n : ℝ)⌋₊ ∈ Set.Icc 1 n := by
    rw [floor_logb_two_eq_nat_log]
    exact ⟨(by decide : Nat.log 2 2 = 1) ▸ Nat.log_mono_right hn2, nat_log_two_le_self n⟩
  have ht₀ : t₀ ∈ Set.Icc 1 M :=
    ⟨hh.trans (Nat.le_mul_of_pos_right h hfl_mem.1), Nat.mul_le_mul_left h hfl_mem.2⟩
  have hM1 : 1 ≤ M := ht₀.1.trans ht₀.2
  let mS := paMiniVertices h n S
  let mU := Set.Icc 1 M \ mS
  have hmU_eq : paMiniVertices h n (V(paGraph h n ω) \ S) = mU := by
    rw [vertexSet_paGraph hh ω, paMiniVertices_sdiff]
  have hY0_bounds := treeCutEdgeProcess_bounds ht₀ mS ω
  have hY0_abs : |treeCutEdgeProcess M mS t₀ ω| ≤ (t₀ : ℝ) :=
    (abs_of_nonneg hY0_bounds.1).trans_le hY0_bounds.2
  set cV : ℝ := (1 + ε / 2) * gVol h / Real.sqrt h
  have hcV_pos : 0 < cV := div_pos (mul_pos (by linarith) (gVol_pos h))
    (Real.sqrt_pos.mpr (by exact_mod_cast hh))
  have hvol_SU := abs_sum_vol_drift_sub_le ht₀ mS mU (ω := ω) hcV_pos fun t ht ↦ by
    have hv := hV t ht (V(paGraph h n ω) \ S) Set.sdiff_subset
    rwa [hmU_eq, mul_div_right_comm] at hv
  have hvol_US := abs_sum_vol_drift_sub_le ht₀ mU mS (ω := ω) hcV_pos fun t ht ↦ by
    simpa [cV, mul_div_right_comm] using hV t ht S hS
  have hsplit_cut :
      ∑ i ∈ Finset.Icc (t₀ + 1) M, cutEdgeDrift M mS i ω =
        (∑ i ∈ Finset.Icc (t₀ + 1) M,
            indDelta mS i * treeVolProcess M mU (i - 1) ω / (2 * (i : ℝ) - 1)) +
          ∑ i ∈ Finset.Icc (t₀ + 1) M,
            indDelta mU i * treeVolProcess M mS (i - 1) ω / (2 * (i : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    exact cutEdgeDrift_eq ⟨by have := ht₀.1; omega, hi2⟩ mS ω
  have hpair_SU := abs_sum_indDelta_sqrt_muMeasure_sub_le_pair ht₀ mS mU
  have hpair_US := abs_sum_indDelta_sqrt_muMeasure_sub_le_pair ht₀ mU mS
  have hmu_prod : 2 * muMeasure M mS * muMeasure M mU =
      (Real.pi / 2) * (∑ i ∈ Finset.Icc 1 M, indDelta mS i * coeffC (i - 1) *
          ∑ j ∈ Finset.Icc 1 (i - 1), indDelta mU j * coeffC (j - 1)) +
        (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta mU i * coeffC (i - 1) *
          ∑ j ∈ Finset.Icc 1 (i - 1), indDelta mS j * coeffC (j - 1) := by
    have hdiag0 : ∑ i ∈ Finset.Icc 1 M, indDelta mS i * indDelta mU i * coeffC (i - 1) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hiS : i ∈ mS
        · simp [mU, hiS, show i ∉ Set.Icc 1 M \ mS from fun h ↦ h.2 hiS]
        · simp [hiS]
    rw [mul_assoc, muMeasure_mul_eq M mS mU, hdiag0, zero_add]; ring
  have hmu_target :
      |2 * muMeasure M mS * muMeasure M mU -
          2 * muMeasure M mS * (Real.sqrt (M : ℝ) - muMeasure M mS)| ≤
        4 * Real.sqrt (M : ℝ) + 2 := by
    rw [show mU = Set.Icc 1 M \ mS from rfl, muMeasure_sdiff_eq_sub,
      show 2 * muMeasure M mS * (muMeasure M (Set.Icc 1 M) - muMeasure M mS) -
          2 * muMeasure M mS * (Real.sqrt (M : ℝ) - muMeasure M mS) =
        2 * muMeasure M mS * (muMeasure M (Set.Icc 1 M) - Real.sqrt (M : ℝ)) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (muMeasure_nonneg M mS))]
    have h1 := muMeasure_le_sqrt_add_half hM1 mS
    have h2 := abs_muMeasure_univ_sub_sqrt_le hM1
    nlinarith [abs_nonneg (muMeasure M (Set.Icc 1 M) - Real.sqrt (M : ℝ)), muMeasure_nonneg M mS]
  have hrate : (bEps (ε / 2) + (1 + ε / 2) * gVol h) * (M : ℝ) / Real.sqrt h ≤
      (1 + ε / 2) * gCut * (M : ℝ) / Real.sqrt h := by
    have hb := bEps_half_le hε
    have hg := gVol_pos h
    have hcoef : bEps (ε / 2) + (1 + ε / 2) * gVol h ≤ (1 + ε / 2) * gCut := by
      dsimp only [gCut]; nlinarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg M)) (Real.sqrt_nonneg _)
  have hdrift_ev := hE S hS
  set Y := ((paGraph h n ω).edgesBetween S (V(paGraph h n ω) \ S) : ℝ)
  set Y₀ := treeCutEdgeProcess M mS t₀ ω
  set S_cut := ∑ i ∈ Finset.Icc (t₀ + 1) M, cutEdgeDrift M mS i ω
  set V_SU := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mS i * treeVolProcess M mU (i - 1) ω / (2 * (i : ℝ) - 1)
  set V_US := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mU i * treeVolProcess M mS (i - 1) ω / (2 * (i : ℝ) - 1)
  set A_SU := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mS i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
      muMeasure M (prefixSet mU (i - 1)) / (2 * (i : ℝ) - 1))
  set A_US := ∑ i ∈ Finset.Icc (t₀ + 1) M,
    indDelta mU i * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ) *
      muMeasure M (prefixSet mS (i - 1)) / (2 * (i : ℝ) - 1))
  set P_SU := (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta mS i * coeffC (i - 1) *
    ∑ j ∈ Finset.Icc 1 (i - 1), indDelta mU j * coeffC (j - 1)
  set P_US := (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 M, indDelta mU i * coeffC (i - 1) *
    ∑ j ∈ Finset.Icc 1 (i - 1), indDelta mS j * coeffC (j - 1)
  set T_mu := 2 * muMeasure M mS * (Real.sqrt (M : ℝ) - muMeasure M mS)
  have hid : Y - T_mu =
      (Y - (Y₀ + S_cut)) + Y₀ + (V_SU - A_SU) + (V_US - A_US) +
        (A_SU - P_SU) + (A_US - P_US) + (2 * muMeasure M mS * muMeasure M mU - T_mu) := by
    rw [hsplit_cut, hmu_prod]; ring
  have habs_tri : |Y - T_mu| ≤
      |Y - (Y₀ + S_cut)| + |Y₀| + |V_SU - A_SU| + |V_US - A_US| +
        |A_SU - P_SU| + |A_US - P_US| + |2 * muMeasure M mS * muMeasure M mU - T_mu| := by
    rw [hid]
    linarith [abs_add_le (Y - (Y₀ + S_cut) + Y₀ + (V_SU - A_SU) + (V_US - A_US) +
        (A_SU - P_SU) + (A_US - P_US)) (2 * muMeasure M mS * muMeasure M mU - T_mu),
      abs_add_le (Y - (Y₀ + S_cut) + Y₀ + (V_SU - A_SU) + (V_US - A_US) +
        (A_SU - P_SU)) (A_US - P_US),
      abs_add_le (Y - (Y₀ + S_cut) + Y₀ + (V_SU - A_SU) + (V_US - A_US)) (A_SU - P_SU),
      abs_add_le (Y - (Y₀ + S_cut) + Y₀ + (V_SU - A_SU)) (V_US - A_US),
      abs_add_le (Y - (Y₀ + S_cut) + Y₀) (V_SU - A_SU),
      abs_add_le (Y - (Y₀ + S_cut)) Y₀]
  change |Y - (Y₀ + S_cut)| ≤ bEps (ε / 2) * (M : ℝ) / Real.sqrt h at hdrift_ev
  change 17 * (t₀ : ℝ) + 16 * Real.log (M : ℝ) + 4 * Real.sqrt (M : ℝ) + 18 ≤
    (ε / 2) * gCut / Real.sqrt h * (M : ℝ) at herr
  change |Y - T_mu| ≤ (1 + ε) * gCut * (M : ℝ) / Real.sqrt h
  have hcV_sum : (cV / 2) * (M : ℝ) + (cV / 2) * (M : ℝ) =
      (1 + ε / 2) * gVol h * (M : ℝ) / Real.sqrt h := by
    dsimp only [cV]; ring
  have hlin_rate :
      bEps (ε / 2) * (M : ℝ) / Real.sqrt h + (1 + ε / 2) * gVol h * (M : ℝ) / Real.sqrt h =
        (bEps (ε / 2) + (1 + ε / 2) * gVol h) * (M : ℝ) / Real.sqrt h := by ring
  have hgoal_split : (1 + ε / 2) * gCut * (M : ℝ) / Real.sqrt h +
      ((ε / 2) * gCut / Real.sqrt h) * (M : ℝ) =
      (1 + ε) * gCut * (M : ℝ) / Real.sqrt h := by ring
  linarith

end Papers.arxiv_2501_06771
