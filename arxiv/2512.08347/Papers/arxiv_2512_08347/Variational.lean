module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.Lyapunov
public import Papers.arxiv_2512_08347.Defs
public import Papers.arxiv_2512_08347.Nemytskii

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Lyapunov Variational Transfer and Lipschitz Retraction on $L^p(T, E)$

This module establishes the variational transfer and Lipschitz retraction properties on
$V \in \mathcal{V}(L^p(T, E))$ used in Biagio Ricceri's *A constrained approximation theorem for
integral functionals on $L^p$* (`arXiv:2512.08347`):

1. **Density of $J_f(V)$ in $J_f(L^p(T, E))$**
   (`Papers.«arxiv-2512.08347».exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt`):
   using dyadic Lyapunov bisection
   (`MeasureTheory.SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless`),
   pigeonhole across partition cells, and the intermediate value theorem, every $w \in L^p(T, E)$
   is approximated in $J_f$-value by elements $v \in V$.
2. **Absence of local extrema of $J_f|_V$**
   (`Papers.«arxiv-2512.08347».exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt`,
   `Papers.«arxiv-2512.08347».exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_gt`):
   using a 4-component Lyapunov convexity splitting on $L^p$ indicator pieces, any $u, w \in V$
   with $J_f(w) < J_f(u)$ produce $v \in V$ arbitrarily close to $u$ in $L^p(T, E)$ with
   $J_f(v) < J_f(u)$ (and symmetrically for $>$).
3. **Lipschitz retraction onto $V$**
   (`Papers.«arxiv-2512.08347».exists_lipschitz_retraction_onto_subLipschitzLevelFamily`):
   via the Banach fixed-point theorem (`ContractingWith.exists_fixedPoint`), $V$ is a Lipschitz
   retract of $L^p(T, E)$.

## Source correspondence

- `approx.tex` (lines 102–108):
  - Variational transfer onto $V$:
    `Papers.«arxiv-2512.08347».exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt`,
    `Papers.«arxiv-2512.08347».exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt`
  - Lipschitz retraction onto $V$:
    `Papers.«arxiv-2512.08347».exists_lipschitz_retraction_onto_subLipschitzLevelFamily`
-/

@[expose] public section

namespace Papers.arxiv_2512_08347

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section LpMeasureHelpers

private lemma one_le_real_of_fact {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)] : 1 ≤ p := by
  by_contra hlt
  have hlt1 : p < 1 := lt_of_not_ge hlt
  have hlt_enn : ENNReal.ofReal p < 1 := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
  exact hlt_enn.not_ge hp.out

private lemma ennreal_ofReal_ne_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le one_le_real_of_fact)).ne'

private lemma toReal_ennreal_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (zero_le_one.trans one_le_real_of_fact)

private lemma integrable_norm_rpow_of_lp {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ ‖u t‖ ^ p) μ := by
  have h1 := (Lp.memLp u).norm_rpow ennreal_ofReal_ne_zero ENNReal.ofReal_ne_top
  rw [toReal_ennreal_ofReal, memLp_one_iff_integrable] at h1
  exact h1

private lemma integral_norm_rpow_eq_norm_rpow {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    ∫ t, ‖u t‖ ^ p ∂μ = ‖u‖ ^ p := by
  have hp1 : 1 ≤ p := one_le_real_of_fact
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hnorm : ‖u‖ = (∫ t, ‖u t‖ ^ p ∂μ) ^ (1 / p) := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal ennreal_ofReal_ne_zero ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable u),
      toReal_ennreal_ofReal, ← ENNReal.toReal_rpow, ← integral_toReal]
    · simp [← ENNReal.toReal_rpow, one_div]
    · simp_rw [← ofReal_norm]
      borelize E
      fun_prop
    · exact .of_forall fun t ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  have hint_nn : 0 ≤ ∫ t, ‖u t‖ ^ p ∂μ :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg (u t)) p
  rw [hnorm, ← Real.rpow_mul hint_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]

private noncomputable def lpPiece {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) : Lp E (ENNReal.ofReal p) μ :=
  ((Lp.memLp z).indicator hB.nullMeasurableSet).toLp (B.indicator z)

private lemma lpPiece_coeFn {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) :
    (lpPiece B hB z : T → E) =ᵐ[μ] B.indicator z :=
  MemLp.coeFn_toLp _

private lemma norm_lpPiece_le {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ}
    (B : Set T) (hB : MeasurableSet B) (z : Lp E (ENNReal.ofReal p) μ) :
    ‖lpPiece B hB z‖ ≤ ‖z‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top z) ?_
  calc eLpNorm (lpPiece B hB z) (ENNReal.ofReal p) μ
      = eLpNorm (B.indicator z) (ENNReal.ofReal p) μ :=
        eLpNorm_congr_ae (lpPiece_coeFn B hB z)
    _ ≤ eLpNorm z (ENNReal.ofReal p) μ := by
        refine eLpNorm_mono_eNorm ((Lp.aestronglyMeasurable z).indicator hB)
          fun t ↦ ?_
        by_cases ht : t ∈ B <;> simp [ht]

private lemma lpPiece_union_of_disjoint {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} {A B : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (z : Lp E (ENNReal.ofReal p) μ) :
    lpPiece (A ∪ B) (hA.union hB) z = lpPiece A hA z + lpPiece B hB z := by
  ext1
  filter_upwards [lpPiece_coeFn (A ∪ B) (hA.union hB) z,
    Lp.coeFn_add (lpPiece A hA z) (lpPiece B hB z),
    lpPiece_coeFn A hA z, lpPiece_coeFn B hB z] with t hU hadd hA' hB'
  rw [hU, hadd, Pi.add_apply, hA', hB', Set.indicator_union_of_disjoint hAB]

private lemma sum_lpPiece_finset {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (f : ℕ → Set T) (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Disjoint on f)) (z : Lp E (ENNReal.ofReal p) μ) (s : Finset ℕ) :
    (∑ i ∈ s, lpPiece (f i) (hf i) z) =
      lpPiece (⋃ i ∈ s, f i) (Finset.measurableSet_biUnion s fun i _ ↦ hf i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hU0 : lpPiece (⋃ i ∈ (∅ : Finset ℕ), f i)
          (Finset.measurableSet_biUnion ∅ fun i _ ↦ hf i) z =
          lpPiece ∅ MeasurableSet.empty z := by
        congr 1
        simp
      rw [Finset.sum_empty, hU0]
      ext1
      have h0z : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
        Lp.coeFn_zero E (ENNReal.ofReal p) μ
      filter_upwards [h0z, lpPiece_coeFn ∅ MeasurableSet.empty z] with t hz h0
      rw [hz, h0, Pi.zero_apply, Set.indicator_empty]
  | @insert a s has ih =>
      have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (ne_of_mem_of_not_mem hi has).symm
      have hmeas_s : MeasurableSet (⋃ i ∈ s, f i) :=
        Finset.measurableSet_biUnion s fun i _ ↦ hf i
      have hcong : lpPiece (⋃ i ∈ insert a s, f i)
          (Finset.measurableSet_biUnion (insert a s) fun i _ ↦ hf i) z =
          lpPiece (f a ∪ ⋃ i ∈ s, f i) ((hf a).union hmeas_s) z := by
        congr 1
        ext x
        simp
      rw [Finset.sum_insert has, ih, hcong,
        ← lpPiece_union_of_disjoint (hf a) hmeas_s hdisj_a z]

private lemma tendsto_lpPiece_iUnion {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (f : ℕ → Set T) (hf : ∀ i, MeasurableSet (f i)) (z : Lp E (ENNReal.ofReal p) μ) :
    Tendsto (fun N ↦ lpPiece (⋃ i ∈ Finset.range N, f i)
      (Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ hf i) z)
      atTop (𝓝 (lpPiece (⋃ i, f i) (MeasurableSet.iUnion hf) z)) := by
  let S : ℕ → Set T := fun N ↦ ⋃ i ∈ Finset.range N, f i
  let U : Set T := ⋃ i, f i
  have hS : ∀ N, MeasurableSet (S N) := fun N ↦
    Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ hf i
  have hU : MeasurableSet U := MeasurableSet.iUnion hf
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hcong : (fun N ↦ eLpNorm (⇑(lpPiece (S N) (hS N) z) - ⇑(lpPiece U hU z))
      (ENNReal.ofReal p) μ) =
      fun N ↦ eLpNorm ((S N).indicator z - U.indicator z) (ENNReal.ofReal p) μ := by
    ext N
    exact eLpNorm_congr_ae ((lpPiece_coeFn (S N) (hS N) z).sub (lpPiece_coeFn U hU z))
  rw [hcong]
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
    (Eventually.of_forall fun N ↦ (Lp.aestronglyMeasurable z).indicator (hS N))
    ((Lp.memLp z).indicator hU.nullMeasurableSet) (C := 2)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ?_)
  · simp only [ENNReal.coe_ofNat]
    have h1 : ‖(S N).indicator z t‖ₑ ≤ ‖U.indicator z t‖ₑ := by
      by_cases htS : t ∈ S N
      · have htU : t ∈ U := by
          simp only [S, mem_iUnion, Finset.mem_range] at htS
          obtain ⟨i, _, hi⟩ := htS
          exact mem_iUnion.mpr ⟨i, hi⟩
        simp [htS, htU]
      · simp [htS]
    calc ‖(S N).indicator z t - U.indicator z t‖ₑ
        ≤ ‖(S N).indicator z t‖ₑ + ‖U.indicator z t‖ₑ := eNorm_sub_le
      _ ≤ ‖U.indicator z t‖ₑ + ‖U.indicator z t‖ₑ := add_le_add_left h1 _
      _ = 2 * ‖U.indicator z t‖ₑ := (two_mul _).symm
  · by_cases htU : t ∈ U
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp htU
      have hev : ∀ᶠ N in atTop, (S N).indicator z t = U.indicator z t := by
        refine eventually_atTop.mpr ⟨i₀ + 1, fun N hN ↦ ?_⟩
        have htS : t ∈ S N := mem_iUnion₂.mpr ⟨i₀, Finset.mem_range.mpr hN, hi₀⟩
        simp [htS, htU]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have htS : ∀ N, t ∉ S N := fun N htS ↦ by
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp htS
        exact htU (mem_iUnion.mpr ⟨i, hi⟩)
      have heq : (fun N ↦ (S N).indicator z t) = fun _ ↦ U.indicator z t :=
        funext fun N ↦ by simp [htS N, htU]
      rw [heq]
      exact tendsto_const_nhds

private noncomputable def dualLpSignedMeasure {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ))
    (z : Lp E (ENNReal.ofReal p) μ) : SignedMeasure T where
  measureOf' B := by
    classical
    exact if hB : MeasurableSet B then Ψ (lpPiece B hB z) else 0
  empty' := by
    classical
    rw [dite_eq_left MeasurableSet.empty]
    have h0 : lpPiece ∅ MeasurableSet.empty z = 0 := by
      ext1
      have h0z : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
        Lp.coeFn_zero E (ENNReal.ofReal p) μ
      filter_upwards [lpPiece_coeFn ∅ MeasurableSet.empty z, h0z] with t h1 h2
      rw [h1, h2, Pi.zero_apply, Set.indicator_empty]
    rw [h0, map_zero]
  not_measurable' _ hi := by
    classical
    exact dite_eq_right hi
  m_iUnion' f hf hdisj := by
    classical
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    simp only [dite_eq_left hU, dite_eq_left (hf _)]
    let a : ℕ → ℝ := fun i ↦ Ψ (lpPiece (f i) (hf i) z)
    have h_partial : ∀ s : Finset ℕ, |∑ i ∈ s, a i| ≤ ‖Ψ‖ * ‖z‖ := by
      intro s
      let E_s : Set T := ⋃ i ∈ s, f i
      have hE_s : MeasurableSet E_s := Finset.measurableSet_biUnion s fun i _ ↦ hf i
      have hsum_eq : ∑ i ∈ s, a i = Ψ (lpPiece E_s hE_s z) := by
        rw [← map_sum, sum_lpPiece_finset f hf hdisj z s]
      rw [hsum_eq, ← Real.norm_eq_abs]
      exact (Ψ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_lpPiece_le E_s hE_s z) (norm_nonneg Ψ))
    have h_abs_sum : ∀ s : Finset ℕ, ∑ i ∈ s, ‖a i‖ ≤ 2 * (‖Ψ‖ * ‖z‖) := by
      intro s
      let s_pos := s.filter (fun i ↦ 0 ≤ a i)
      let s_neg := s.filter (fun i ↦ ¬ 0 ≤ a i)
      have h_split : ∑ i ∈ s, ‖a i‖ =
          (∑ i ∈ s_pos, a i) - (∑ i ∈ s_neg, a i) := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 ≤ a i)]
        have h1 : ∑ i ∈ s_pos, ‖a i‖ = ∑ i ∈ s_pos, a i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.mem_filter.mp hi).2]
        have h2 : ∑ i ∈ s_neg, ‖a i‖ = - ∑ i ∈ s_neg, a i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)]
        rw [h1, h2, sub_eq_add_neg]
      have hp_le : ∑ i ∈ s_pos, a i ≤ ‖Ψ‖ * ‖z‖ := (le_abs_self _).trans (h_partial s_pos)
      have hn_le : -(∑ i ∈ s_neg, a i) ≤ ‖Ψ‖ * ‖z‖ := (neg_le_abs _).trans (h_partial s_neg)
      linarith
    have ha_sum : Summable a :=
      (summable_of_sum_le (fun _ ↦ norm_nonneg _) h_abs_sum).of_norm
    have h_tendsto : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i)
        atTop (𝓝 (Ψ (lpPiece (⋃ i, f i) hU z))) := by
      have h_eq : (fun N ↦ ∑ i ∈ Finset.range N, a i) = fun N ↦
          Ψ (lpPiece (⋃ i ∈ Finset.range N, f i)
            (Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ hf i) z) := by
        ext N
        rw [← map_sum, sum_lpPiece_finset f hf hdisj z (Finset.range N)]
      rw [h_eq]
      exact Ψ.continuous.continuousAt.tendsto.comp (tendsto_lpPiece_iUnion f hf z)
    have h_hasSum : HasSum a (∑' i, a i) := ha_sum.hasSum
    rwa [tendsto_nhds_unique h_hasSum.tendsto_sum_nat h_tendsto] at h_hasSum

private lemma dualLpSignedMeasure_apply {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ))
    (z : Lp E (ENNReal.ofReal p) μ) {B : Set T} (hB : MeasurableSet B) :
    dualLpSignedMeasure Ψ z B = Ψ (lpPiece B hB z) := by
  classical
  change (if h : MeasurableSet B then Ψ (lpPiece B h z) else 0) = Ψ (lpPiece B hB z)
  exact dite_eq_left hB

private lemma dualLpSignedMeasure_univ {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ))
    (z : Lp E (ENNReal.ofReal p) μ) :
    dualLpSignedMeasure Ψ z Set.univ = Ψ z := by
  rw [dualLpSignedMeasure_apply Ψ z MeasurableSet.univ]
  have huniv : lpPiece Set.univ MeasurableSet.univ z = z := by
    ext1
    filter_upwards [lpPiece_coeFn Set.univ MeasurableSet.univ z] with t ht
    simp [ht]
  rw [huniv]

private lemma dualLpSignedMeasure_null {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ))
    (z : Lp E (ENNReal.ofReal p) μ) {B : Set T} (hB : MeasurableSet B) (hμB : μ B = 0) :
    dualLpSignedMeasure Ψ z B = 0 := by
  rw [dualLpSignedMeasure_apply Ψ z hB]
  have h0 : lpPiece B hB z = 0 := by
    ext1
    have hae0 : ∀ᵐ t ∂μ, t ∉ B := ae_iff.mpr (by simpa using hμB)
    have h0z : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
      Lp.coeFn_zero E (ENNReal.ofReal p) μ
    filter_upwards [lpPiece_coeFn B hB z, h0z, hae0] with t ht h2 hnot
    rw [ht, h2, Pi.zero_apply, Set.indicator_of_notMem hnot]
  rw [h0, map_zero]

end LpMeasureHelpers

/-! ### 3. Lyapunov Transfer and Lipschitz Retraction onto $V \in \mathcal{V}(L^p(T, E))$ -/

section SubLipschitzVariational

variable {T E : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [IsAtomless μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_measurableSet_bisect_abs {M : T → ℝ} (hM : Integrable M μ)
    (S : Set T) (hS : MeasurableSet S) :
    ∃ A B : Set T, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = S ∧
      (∫ t in A, |M t| ∂μ = (1 / 2 : ℝ) * ∫ t in S, |M t| ∂μ) ∧
      (∫ t in B, |M t| ∂μ = (1 / 2 : ℝ) * ∫ t in S, |M t| ∂μ) := by
  let μS : Measure T := μ.restrict S
  have hμS_atom : IsAtomless μS := IsAtomless.restrict hS
  have hM_abs : Integrable (fun t ↦ |M t|) μS := hM.abs.integrableOn
  let ν : Fin 1 → SignedMeasure T := fun _ ↦ μS.withDensityᵥ (fun t ↦ |M t|)
  have hac : ∀ i : Fin 1, ν i ≪ᵥ μS.toENNRealVectorMeasure := fun i ↦ by
    fin_cases i
    exact Measure.withDensityᵥ_absolutelyContinuous μS (fun t ↦ |M t|)
  obtain ⟨E₀, hE₀, hE₀_eq⟩ :=
    SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless ν hac
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨S ∩ E₀, S \ E₀, hS.inter hE₀, hS.diff hE₀, disjoint_sdiff_self_right.mono_left
    inter_subset_right, inter_union_sdiff S E₀, ?_, ?_⟩
  · have h1 := hE₀_eq 0
    simp only [ν] at h1
    rw [withDensityᵥ_apply hM_abs hE₀,
      withDensityᵥ_apply hM_abs MeasurableSet.univ,
      Measure.restrict_restrict hE₀, Measure.restrict_univ, inter_comm E₀ S] at h1
    exact h1
  · have h_add : ∫ t in S ∩ E₀, |M t| ∂μ + ∫ t in S \ E₀, |M t| ∂μ = ∫ t in S, |M t| ∂μ := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hS.diff hE₀) hM.abs.integrableOn hM.abs.integrableOn, inter_union_sdiff S E₀]
    have h1 := hE₀_eq 0
    simp only [ν] at h1
    rw [withDensityᵥ_apply hM_abs hE₀,
      withDensityᵥ_apply hM_abs MeasurableSet.univ,
      Measure.restrict_restrict hE₀, Measure.restrict_univ, inter_comm E₀ S] at h1
    linarith

private lemma exists_dyadic_partition_setIntegral_lt {M : T → ℝ} (hM : Integrable M μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (P : Fin N → Set T), 0 < N ∧ (∀ k, MeasurableSet (P k)) ∧
      Pairwise (Disjoint on P) ∧ (⋃ k, P k = Set.univ) ∧
      ∀ k, ∫ t in P k, |M t| ∂μ < δ := by
  have hstep : ∀ k : ℕ, ∃ (P : Fin (2 ^ k) → Set T),
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i = Set.univ) ∧
      ∀ i, ∫ t in P i, |M t| ∂μ = (1 / 2 : ℝ) ^ k * ∫ t, |M t| ∂μ := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun i j hij ↦
          absurd (Fin.ext (by omega) : i = j) hij, ?_, fun _ ↦ by simp⟩
        ext t
        simp only [mem_iUnion, mem_univ, iff_true]
        exact ⟨⟨0, by decide⟩, trivial⟩
    | succ k ih =>
        obtain ⟨P, hPm, hPd, hPu, hPi⟩ := ih
        choose A B hAm hBm hABd hABu hAi hBi using
          fun i ↦ exists_measurableSet_bisect_abs hM (P i) (hPm i)
        let Q : Fin (2 ^ (k + 1)) → Set T := fun idx ↦
          if h : (idx : ℕ) < 2 ^ k then A ⟨idx, h⟩ else B ⟨idx - 2 ^ k, by omega⟩
        refine ⟨Q, fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_, ?_, fun idx ↦ ?_⟩
        · dsimp only [Q]; split_ifs <;> [exact hAm _; exact hBm _]
        · have hne' : (idx₁ : ℕ) ≠ (idx₂ : ℕ) := Fin.val_ne_of_ne hne
          change Disjoint (Q idx₁) (Q idx₂)
          dsimp only [Q]
          split_ifs with h1 h2 h3
          · exact (hPd (fun heq ↦ hne' (Fin.mk.inj heq))).mono
              (hABu _ ▸ subset_union_left) (hABu _ ▸ subset_union_left)
          · by_cases heq_p : (idx₁ : ℕ) = (idx₂ : ℕ) - 2 ^ k
            · have hmk : (⟨idx₁, h1⟩ : Fin (2 ^ k)) = ⟨idx₂ - 2 ^ k, by omega⟩ :=
                Fin.ext heq_p
              rw [hmk]; exact hABd _
            · exact (hPd (fun heq ↦ heq_p (Fin.mk.inj heq))).mono
                (hABu _ ▸ subset_union_left) (hABu _ ▸ subset_union_right)
          · by_cases heq_p : (idx₁ : ℕ) - 2 ^ k = (idx₂ : ℕ)
            · have hmk : (⟨idx₁ - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = ⟨idx₂, h3⟩ :=
                Fin.ext heq_p
              rw [hmk]; exact (hABd _).symm
            · exact (hPd (fun heq ↦ heq_p (Fin.mk.inj heq))).mono
                (hABu _ ▸ subset_union_right) (hABu _ ▸ subset_union_left)
          · exact (hPd (fun heq ↦ by have := Fin.mk.inj heq; omega)).mono
              (hABu _ ▸ subset_union_right) (hABu _ ▸ subset_union_right)
        · ext t
          simp only [mem_iUnion, mem_univ, iff_true, Q]
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hPu ▸ mem_univ t)
          rw [← hABu i] at hi
          rcases hi with hiA | hiB
          · refine ⟨⟨i, Nat.lt_of_lt_of_le i.2 (by rw [pow_succ]; omega)⟩, ?_⟩
            simp [i.2, hiA]
          · refine ⟨⟨i + 2 ^ k, by rw [pow_succ]; omega⟩, ?_⟩
            have hnot : ¬ ((i : ℕ) + 2 ^ k < 2 ^ k) := by omega
            simp [hnot, hiB]
        · dsimp only [Q]
          split_ifs with h1
          · rw [hAi _, hPi _, pow_succ']; ring
          · rw [hBi _, hPi _, pow_succ']; ring
  let I₀ : ℝ := ∫ t, |M t| ∂μ
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * I₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0)).mul_const I₀
  obtain ⟨k₀, hk₀⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨P, hPm, hPd, hPu, hPi⟩ := hstep k₀
  refine ⟨2 ^ k₀, P, pow_pos (by decide) k₀, hPm, hPd, hPu, fun i ↦ ?_⟩
  rw [hPi i]
  exact hk₀

/-- **Variational transfer onto $V \in \mathcal{V}(L^p(T, E))$** (Ricceri 2000, Theorem 2):
for every $V \in \mathcal{V}(L^p(T, E))$, every $w \in L^p(T, E)$, and every $\eta > 0$, there
exists $v \in V$ such that $|J_f(v) - J_f(w)| < \eta$. -/
theorem exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt {p : ℝ} (hp : 1 ≤ p)
    {V : Set (Lp E (ENNReal.ofReal p) μ)}
    (hV : V ∈ subLipschitzLevelFamily μ p hp E)
    {f : T → E → ℝ}
    (hf_int : ∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ f t (z t)) μ)
    {M : T → ℝ} (hM : Integrable M μ)
    (hbound : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (w : Lp E (ENNReal.ofReal p) μ) {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ V, |integralFunctional μ p f v - integralFunctional μ p f w| < η := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  obtain ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩ := hV
  let θ_mid : ℝ := ((L : ℝ) + ‖Ψ‖) / 2
  have hL_lt_mid : (L : ℝ) < θ_mid := by dsimp only [θ_mid]; linarith
  have hmid_lt_Ψ : θ_mid < ‖Ψ‖ := by dsimp only [θ_mid]; linarith
  have hθ_nn : 0 ≤ θ_mid := (NNReal.coe_nonneg L).trans hL_lt_mid.le
  obtain ⟨u₀, hu₀⟩ := Ψ.exists_mul_lt_of_lt_opNorm hθ_nn hmid_lt_Ψ
  let δ : ℝ := ‖Ψ u₀‖ - θ_mid * ‖u₀‖
  have hδ_pos : 0 < δ := sub_pos.mpr hu₀
  obtain ⟨N, P, _, hPm, hPd, hPu, hPi⟩ :=
    exists_dyadic_partition_setIntegral_lt hM (by positivity : 0 < η / 4)
  let R₀ : ℝ := |Ψ w - integralFunctional μ p g w|
  let C : ℝ := (N * R₀ + 1) / δ
  have hC_pos : 0 < C := by positivity
  let sgn : ℝ := if 0 ≤ Ψ u₀ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * Ψ u₀ = ‖Ψ u₀‖ := by
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg h]
    · rw [neg_one_mul, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge h)]
  let u_dir : Lp E (ENNReal.ofReal p) μ := sgn • u₀
  have hu_dir_norm : ‖u_dir‖ = ‖u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
  have hΨ_dir : Ψ u_dir = ‖Ψ u₀‖ := by
    rw [map_smul, smul_eq_mul, hsgn_mul]
  let u_k : Fin N → Lp E (ENNReal.ofReal p) μ := fun k ↦ lpPiece (P k) (hPm k) u_dir
  have hu_sum : (∑ k : Fin N, u_k k) = u_dir := by
    ext1
    have h_fin_coe : ∀ s : Finset (Fin N),
        (⇑(∑ k ∈ s, u_k k) : T → E) =ᵐ[μ] fun t ↦ ∑ k ∈ s, (P k).indicator u_dir t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h0z : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
            Lp.coeFn_zero E (ENNReal.ofReal p) μ
          filter_upwards [h0z] with t ht
          rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert a s has ih =>
          rw [Finset.sum_insert has]
          filter_upwards [lpPiece_coeFn (P a) (hPm a) u_dir,
            Lp.coeFn_add (u_k a) (∑ k ∈ s, u_k k), ih] with t ha hadd hs
          rw [hadd, Pi.add_apply, ha, hs, Finset.sum_insert has]
    filter_upwards [h_fin_coe Finset.univ] with t ht
    rw [ht]
    have htU : t ∈ ⋃ k, P k := hPu ▸ mem_univ t
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp htU
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne
      have hnot : t ∉ P k := fun hk ↦ Set.disjoint_left.1 (hPd hne) hk hk₀
      simp [hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ k₀))
  have hJg_decomp : ∀ c : ℝ,
      integralFunctional μ p g (w + c • u_dir) - integralFunctional μ p g w =
        ∑ k : Fin N, (integralFunctional μ p g (w + c • u_k k) - integralFunctional μ p g w) := by
    intro c
    classical
    have h_ae_sum : (fun t ↦ g t ((w + c • u_dir) t) - g t (w t)) =ᵐ[μ]
        fun t ↦ ∑ k : Fin N, (g t ((w + c • u_k k) t) - g t (w t)) := by
      have h_uk_coe : ∀ k : Fin N,
          (⇑(w + c • u_k k) : T → E) =ᵐ[μ]
            fun t ↦ if t ∈ P k then (w + c • u_dir) t else w t := by
        intro k
        filter_upwards [Lp.coeFn_add w (c • u_k k), Lp.coeFn_smul c (u_k k),
          lpPiece_coeFn (P k) (hPm k) u_dir, Lp.coeFn_add w (c • u_dir),
          Lp.coeFn_smul c u_dir] with t h1 h2 h3 h4 h5
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Pi.add_apply, h5, Pi.smul_apply]
        by_cases htk : t ∈ P k <;> simp [htk]
      filter_upwards [ae_all_iff.mpr h_uk_coe] with t htk
      have htU : t ∈ ⋃ k, P k := hPu ▸ mem_univ t
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp htU
      rw [Finset.sum_eq_single k₀]
      · rw [htk k₀, ite_eq_left hk₀]
      · intro k _ hne
        have hnot : t ∉ P k := fun hk ↦ Set.disjoint_left.1 (hPd hne) hk hk₀
        rw [htk k, ite_eq_right hnot, sub_self]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ k₀))
    have h_int_sum : ∀ s : Finset (Fin N),
        Integrable (fun t ↦ ∑ k ∈ s, (g t ((w + c • u_k k) t) - g t (w t))) μ ∧
        ∫ t, (∑ k ∈ s, (g t ((w + c • u_k k) t) - g t (w t))) ∂μ =
          ∑ k ∈ s, ∫ t, (g t ((w + c • u_k k) t) - g t (w t)) ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          have ha_int : Integrable (fun t ↦ g t ((w + c • u_k a) t) - g t (w t)) μ :=
            (hg_mem.2 (w + c • u_k a)).sub (hg_mem.2 w)
          have h_fun : (fun t ↦ ∑ k ∈ insert a s, (g t ((w + c • u_k k) t) - g t (w t))) =
              fun t ↦ (g t ((w + c • u_k a) t) - g t (w t)) +
                ∑ k ∈ s, (g t ((w + c • u_k k) t) - g t (w t)) :=
            funext fun t ↦ Finset.sum_insert has
          rw [h_fun]
          refine ⟨ha_int.add ih.1, ?_⟩
          rw [integral_add ha_int ih.1, ih.2, Finset.sum_insert has]
    rw [integralFunctional_apply, integralFunctional_apply,
      ← integral_sub (hg_mem.2 (w + c • u_dir)) (hg_mem.2 w), integral_congr_ae h_ae_sum,
      (h_int_sum Finset.univ).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_sub (hg_mem.2 (w + c • u_k k)) (hg_mem.2 w)
  let Φ₀ : Lp E (ENNReal.ofReal p) μ → ℝ := fun v ↦ Ψ v - integralFunctional μ p g v
  have hΦ₀_cont : Continuous Φ₀ := Ψ.continuous.sub hLip.continuous
  have h_sum_identity : ∀ c : ℝ,
      (∑ k : Fin N, (Φ₀ (w + c • u_k k) - Φ₀ w)) = Φ₀ (w + c • u_dir) - Φ₀ w := by
    intro c
    have hΨ_sum : (∑ k : Fin N, (Ψ (w + c • u_k k) - Ψ w)) = Ψ (w + c • u_dir) - Ψ w := by
      have hterm : ∀ k : Fin N, Ψ (w + c • u_k k) - Ψ w = c * Ψ (u_k k) := fun k ↦ by
        rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left]
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum, hu_sum, map_add, map_smul, smul_eq_mul,
        add_sub_cancel_left]
    have hsub : ∀ k : Fin N, Φ₀ (w + c • u_k k) - Φ₀ w =
        (Ψ (w + c • u_k k) - Ψ w) -
          (integralFunctional μ p g (w + c • u_k k) - integralFunctional μ p g w) := by
      intro k
      dsimp only [Φ₀]
      ring
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hΨ_sum, ← hJg_decomp c]
    dsimp only [Φ₀]
    ring
  have h_exists_k : ∃ k : Fin N,
      (Φ₀ w ≤ 0 ∧ 0 ≤ Φ₀ (w + C • u_k k)) ∨ (0 ≤ Φ₀ w ∧ Φ₀ (w + (-C) • u_k k) ≤ 0) := by
    by_cases hw0 : Φ₀ w ≤ 0
    · have h_total : N * R₀ < ∑ k : Fin N, (Φ₀ (w + C • u_k k) - Φ₀ w) := by
        rw [h_sum_identity C]
        have hΨ_c : Ψ (w + C • u_dir) - Ψ w = C * ‖Ψ u₀‖ := by
          rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left, hΨ_dir]
        have hJg_c : |integralFunctional μ p g (w + C • u_dir) - integralFunctional μ p g w| ≤
            (L : ℝ) * (C * ‖u₀‖) := by
          have hd := hLip.dist_le_mul (w + C • u_dir) w
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hC_pos, hu_dir_norm] at hd
          exact hd
        have hL_bound : (L : ℝ) * (C * ‖u₀‖) ≤ θ_mid * (C * ‖u₀‖) :=
          mul_le_mul_of_nonneg_right hL_lt_mid.le (by positivity)
        have hC_eq : C * δ = N * R₀ + 1 := div_mul_cancel₀ _ hδ_pos.ne'
        have h_diff : Φ₀ (w + C • u_dir) - Φ₀ w =
            (Ψ (w + C • u_dir) - Ψ w) -
            (integralFunctional μ p g (w + C • u_dir) - integralFunctional μ p g w) := by
          dsimp only [Φ₀]; ring
        linarith [(abs_le.mp hJg_c).2]
      have hex : ∃ k ∈ (Finset.univ : Finset (Fin N)),
          R₀ < Φ₀ (w + C • u_k k) - Φ₀ w := by
        by_contra hno
        push Not at hno
        have hsum_le : ∑ k ∈ (Finset.univ : Finset (Fin N)), (Φ₀ (w + C • u_k k) - Φ₀ w) ≤
            N * R₀ := by
          calc ∑ k ∈ (Finset.univ : Finset (Fin N)), (Φ₀ (w + C • u_k k) - Φ₀ w)
              ≤ ∑ _k ∈ (Finset.univ : Finset (Fin N)), R₀ :=
                Finset.sum_le_sum fun k hk ↦ hno k hk
            _ = N * R₀ := by simp
        exact h_total.not_ge hsum_le
      obtain ⟨k, _, hk⟩ := hex
      have h0_le : 0 ≤ Φ₀ (w + C • u_k k) := by
        have habs : -Φ₀ w ≤ R₀ := neg_le_abs (Φ₀ w)
        linarith
      exact ⟨k, Or.inl ⟨hw0, h0_le⟩⟩
    · have hw_pos : 0 ≤ Φ₀ w := (lt_of_not_ge hw0).le
      have h_total : ∑ k : Fin N, (Φ₀ (w + (-C) • u_k k) - Φ₀ w) < -(N * R₀) := by
        rw [h_sum_identity (-C)]
        have hΨ_c : Ψ (w + (-C) • u_dir) - Ψ w = -(C * ‖Ψ u₀‖) := by
          rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left, hΨ_dir, neg_mul]
        have hJg_c : |integralFunctional μ p g (w + (-C) • u_dir) - integralFunctional μ p g w| ≤
            (L : ℝ) * (C * ‖u₀‖) := by
          have hd := hLip.dist_le_mul (w + (-C) • u_dir) w
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_neg, abs_of_pos hC_pos, hu_dir_norm] at hd
          exact hd
        have hL_bound : (L : ℝ) * (C * ‖u₀‖) ≤ θ_mid * (C * ‖u₀‖) :=
          mul_le_mul_of_nonneg_right hL_lt_mid.le (by positivity)
        have hC_eq : C * δ = N * R₀ + 1 := div_mul_cancel₀ _ hδ_pos.ne'
        have h_diff : Φ₀ (w + (-C) • u_dir) - Φ₀ w =
            (Ψ (w + (-C) • u_dir) - Ψ w) -
            (integralFunctional μ p g (w + (-C) • u_dir) - integralFunctional μ p g w) := by
          dsimp only [Φ₀]; ring
        linarith [(abs_le.mp hJg_c).1]
      have hex : ∃ k ∈ (Finset.univ : Finset (Fin N)),
          Φ₀ (w + (-C) • u_k k) - Φ₀ w < -R₀ := by
        by_contra hno
        push Not at hno
        have hsum_ge : -(N * R₀) ≤
            ∑ k ∈ (Finset.univ : Finset (Fin N)), (Φ₀ (w + (-C) • u_k k) - Φ₀ w) := by
          calc -(N * R₀) = ∑ _k ∈ (Finset.univ : Finset (Fin N)), (-R₀) := by simp
            _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin N)), (Φ₀ (w + (-C) • u_k k) - Φ₀ w) :=
                Finset.sum_le_sum fun k hk ↦ hno k hk
        exact h_total.not_ge hsum_ge
      obtain ⟨k, _, hk⟩ := hex
      have h_le0 : Φ₀ (w + (-C) • u_k k) ≤ 0 := by
        have habs : Φ₀ w ≤ R₀ := le_abs_self (Φ₀ w)
        linarith
      exact ⟨k, Or.inr ⟨hw_pos, h_le0⟩⟩
  obtain ⟨k, hk_case⟩ := h_exists_k
  let γ : ℝ → ℝ := fun s ↦ Φ₀ (w + s • u_k k)
  have hγ_cont : Continuous γ :=
    hΦ₀_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, γ s₀ = 0 := by
    rcases hk_case with ⟨h0, hC⟩ | ⟨h0, hC⟩
    · have h0' : γ 0 ≤ 0 := by simpa [γ] using h0
      have hC' : 0 ≤ γ C := hC
      obtain ⟨s₀, _, hs₀⟩ := intermediate_value_Icc hC_pos.le hγ_cont.continuousOn ⟨h0', hC'⟩
      exact ⟨s₀, hs₀⟩
    · have hC' : γ (-C) ≤ 0 := hC
      have h0' : 0 ≤ γ 0 := by simpa [γ] using h0
      obtain ⟨s₀, _, hs₀⟩ :=
        intermediate_value_Icc (neg_nonpos.mpr hC_pos.le) hγ_cont.continuousOn ⟨hC', h0'⟩
      exact ⟨s₀, hs₀⟩
  let v : Lp E (ENNReal.ofReal p) μ := w + s₀ • u_k k
  have hv_mem : v ∈ {u | Ψ u = integralFunctional μ p g u} := sub_eq_zero.mp hs₀
  refine ⟨v, hv_mem, ?_⟩
  have hv_out : ∀ᵐ t ∂μ, t ∉ P k → v t = w t := by
    filter_upwards [Lp.coeFn_add w (s₀ • u_k k), Lp.coeFn_smul s₀ (u_k k),
      lpPiece_coeFn (P k) (hPm k) u_dir] with t h1 h2 h3 hnot
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, indicator_of_notMem hnot, smul_zero, add_zero]
  have h_sub_eq : integralFunctional μ p f v - integralFunctional μ p f w =
      ∫ t in P k, (f t (v t) - f t (w t)) ∂μ := by
    rw [integralFunctional_apply, integralFunctional_apply,
      ← integral_sub (hf_int v) (hf_int w), ← integral_indicator (hPm k)]
    refine integral_congr_ae ?_
    filter_upwards [hv_out] with t htout
    by_cases htk : t ∈ P k
    · simp [htk]
    · simp [htk, htout htk]
  rw [h_sub_eq]
  have h_abs_le : |∫ t in P k, (f t (v t) - f t (w t)) ∂μ| ≤
      ∫ t in P k, (2 * |M t|) ∂μ := by
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono_ae ((hf_int v).sub (hf_int w)).integrableOn.abs
      (hM.abs.const_mul 2).integrableOn ?_
    filter_upwards [ae_restrict_of_ae hbound] with t ht
    have h1 := abs_le.mp (ht (v t))
    have h2 := abs_le.mp (ht (w t))
    have hM_le : M t ≤ |M t| := le_abs_self (M t)
    rw [abs_le]
    constructor <;> linarith
  have h_two_int : ∫ t in P k, (2 * |M t|) ∂μ = 2 * ∫ t in P k, |M t| ∂μ :=
    integral_const_mul 2 _
  linarith [hPi k]

/-- **Local non-extremum property on $V \in \mathcal{V}(L^p(T, E))$** (Giner 1995, Corollary 1):
given $u, w \in V$ with $J_f(w) < J_f(u)$ and $\varepsilon > 0$, there exists $v \in V$ with
$\lVert v - u \rVert < \varepsilon$ and $J_f(v) < J_f(u)$. -/
theorem exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) (g : T → E → ℝ),
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {f : T → E → ℝ},
        (∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ f t (z t)) μ) →
        ∀ {u w : Lp E (ENNReal.ofReal p) μ},
          Ψ u = integralFunctional μ p g u → Ψ w = integralFunctional μ p g w →
          integralFunctional μ p f w < integralFunctional μ p f u →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ v : Lp E (ENNReal.ofReal p) μ,
              Ψ v = integralFunctional μ p g v ∧ ‖v - u‖ < ε ∧
              integralFunctional μ p f v < integralFunctional μ p f u := by
  classical
  intro _ Ψ g hg f hf_int u w hu hw hJ ε hε
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let h₀ : T → ℝ := fun t ↦ ‖w t - u t‖ ^ p
  let h₁ : T → ℝ := fun t ↦ f t (w t) - f t (u t)
  let h₃ : T → ℝ := fun t ↦ g t (w t) - g t (u t)
  have hh₀_int : Integrable h₀ μ := by
    have h_ae : h₀ =ᵐ[μ] fun t ↦ ‖(w - u) t‖ ^ p := by
      filter_upwards [Lp.coeFn_sub w u] with t ht
      dsimp only [h₀]
      rw [ht, Pi.sub_apply]
    exact (integrable_norm_rpow_of_lp (w - u)).congr h_ae.symm
  have hh₁_int : Integrable h₁ μ := (hf_int w).sub (hf_int u)
  have hh₃_int : Integrable h₃ μ := (hg.2 w).sub (hg.2 u)
  let ν : Fin 4 → SignedMeasure T := fun i ↦ match i with
    | 0 => μ.withDensityᵥ h₀
    | 1 => μ.withDensityᵥ h₁
    | 2 => dualLpSignedMeasure Ψ (w - u)
    | 3 => μ.withDensityᵥ h₃
  have hac : ∀ i : Fin 4, ν i ≪ᵥ μ.toENNRealVectorMeasure := fun i ↦ by
    fin_cases i
    · exact Measure.withDensityᵥ_absolutelyContinuous μ h₀
    · exact Measure.withDensityᵥ_absolutelyContinuous μ h₁
    · rw [SignedMeasure.absolutelyContinuous_toENNRealVectorMeasure_iff]
      intro B hB hμB
      exact dualLpSignedMeasure_null Ψ (w - u) hB hμB
    · exact Measure.withDensityᵥ_absolutelyContinuous μ h₃
  let θ : ℝ := min (1 / 2) ((ε / 2) ^ p / (‖w - u‖ ^ p + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_one : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨B, hB, hB_eq⟩ :=
    SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless ν hac hθ_pos.le hθ_le_one
  let v : Lp E (ENNReal.ofReal p) μ := lpPiece B hB w + lpPiece Bᶜ hB.compl u
  have hv_sub_u : v - u = lpPiece B hB (w - u) := by
    ext1
    filter_upwards [Lp.coeFn_sub v u, Lp.coeFn_add (lpPiece B hB w) (lpPiece Bᶜ hB.compl u),
      lpPiece_coeFn B hB w, lpPiece_coeFn Bᶜ hB.compl u,
      lpPiece_coeFn B hB (w - u), Lp.coeFn_sub w u] with t hsub hadd hBw hBcu hBwu hwu
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hBw, hBcu, hBwu]
    by_cases htB : t ∈ B
    · rw [indicator_of_mem htB, indicator_of_notMem (notMem_compl_iff.mpr htB),
        indicator_of_mem htB, hwu, Pi.sub_apply, add_zero]
    · rw [indicator_of_notMem htB, indicator_of_mem htB,
        indicator_of_notMem htB, zero_add, sub_self]
  have hv_ae : ∀ᵐ t ∂μ, v t = if t ∈ B then w t else u t := by
    filter_upwards [Lp.coeFn_add (lpPiece B hB w) (lpPiece Bᶜ hB.compl u),
      lpPiece_coeFn B hB w, lpPiece_coeFn Bᶜ hB.compl u] with t hadd hBw hBcu
    rw [hadd, Pi.add_apply, hBw, hBcu]
    by_cases htB : t ∈ B <;> simp [htB]
  have h_nu0 : ν 0 B = ‖v - u‖ ^ p := by
    rw [withDensityᵥ_apply hh₀_int hB, ← integral_norm_rpow_eq_norm_rpow (v - u),
      ← integral_indicator hB]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae, Lp.coeFn_sub v u] with t hvt hsub
    rw [hsub, Pi.sub_apply, hvt]
    by_cases htB : t ∈ B
    · simp [h₀, htB]
    · rw [indicator_of_notMem htB, ite_eq_right htB, sub_self, norm_zero, Real.zero_rpow hp0.ne']
  have h_nu0_univ : ν 0 Set.univ = ‖w - u‖ ^ p := by
    rw [withDensityᵥ_apply hh₀_int MeasurableSet.univ, Measure.restrict_univ,
      ← integral_norm_rpow_eq_norm_rpow (w - u)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub w u] with t hsub
    dsimp only [h₀]
    rw [hsub, Pi.sub_apply]
  have h_nu1 : ν 1 B = integralFunctional μ p f v - integralFunctional μ p f u := by
    rw [withDensityᵥ_apply hh₁_int hB, integralFunctional_apply,
      integralFunctional_apply, ← integral_sub (hf_int v) (hf_int u), ← integral_indicator hB]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with t hvt
    rw [hvt]
    by_cases htB : t ∈ B <;> simp [h₁, htB]
  have h_nu1_univ : ν 1 Set.univ = integralFunctional μ p f w - integralFunctional μ p f u := by
    rw [withDensityᵥ_apply hh₁_int MeasurableSet.univ, Measure.restrict_univ,
      integralFunctional_apply, integralFunctional_apply, ← integral_sub (hf_int w) (hf_int u)]
  have h_nu2 : ν 2 B = Ψ v - Ψ u := by
    change dualLpSignedMeasure Ψ (w - u) B = Ψ v - Ψ u
    rw [dualLpSignedMeasure_apply Ψ (w - u) hB, ← hv_sub_u, map_sub]
  have h_nu2_univ : ν 2 Set.univ = Ψ w - Ψ u := by
    change dualLpSignedMeasure Ψ (w - u) Set.univ = Ψ w - Ψ u
    rw [dualLpSignedMeasure_univ Ψ (w - u), map_sub]
  have h_nu3 : ν 3 B = integralFunctional μ p g v - integralFunctional μ p g u := by
    rw [withDensityᵥ_apply hh₃_int hB, integralFunctional_apply,
      integralFunctional_apply, ← integral_sub (hg.2 v) (hg.2 u), ← integral_indicator hB]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with t hvt
    rw [hvt]
    by_cases htB : t ∈ B <;> simp [h₃, htB]
  have h_nu3_univ : ν 3 Set.univ = integralFunctional μ p g w - integralFunctional μ p g u := by
    rw [withDensityᵥ_apply hh₃_int MeasurableSet.univ, Measure.restrict_univ,
      integralFunctional_apply, integralFunctional_apply, ← integral_sub (hg.2 w) (hg.2 u)]
  refine ⟨v, ?_, ?_, ?_⟩
  · have h2 := hB_eq 2
    have h3 := hB_eq 3
    rw [h_nu2, h_nu2_univ, hu, hw] at h2
    rw [h_nu3, h_nu3_univ] at h3
    linarith
  · have h0 := hB_eq 0
    rw [h_nu0, h_nu0_univ] at h0
    have hpow_lt : ‖v - u‖ ^ p < (ε / 2) ^ p := by
      have hθ_le : θ ≤ (ε / 2) ^ p / (‖w - u‖ ^ p + 1) := min_le_right _ _
      calc ‖v - u‖ ^ p = θ * ‖w - u‖ ^ p := h0
        _ ≤ ((ε / 2) ^ p / (‖w - u‖ ^ p + 1)) * ‖w - u‖ ^ p :=
            mul_le_mul_of_nonneg_right hθ_le (Real.rpow_nonneg (norm_nonneg _) p)
        _ < (ε / 2) ^ p := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            have h_pos_num : 0 < (ε / 2) ^ p := by positivity
            linarith
    have hnorm_lt : ‖v - u‖ < ε / 2 := by
      by_contra hge
      have hle := Real.rpow_le_rpow (by positivity) (le_of_not_gt hge) hp0.le
      exact hpow_lt.not_ge hle
    linarith
  · have h1 := hB_eq 1
    rw [h_nu1, h_nu1_univ] at h1
    have hneg : θ * (integralFunctional μ p f w - integralFunctional μ p f u) < 0 :=
      mul_neg_of_pos_of_neg hθ_pos (sub_neg.mpr hJ)
    linarith

/-- Symmetric version of `exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt`
for strict upper perturbations ($J_f(v) > J_f(u)$). -/
theorem exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_gt {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) (g : T → E → ℝ),
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {f : T → E → ℝ},
        (∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ f t (z t)) μ) →
        ∀ {u w : Lp E (ENNReal.ofReal p) μ},
          Ψ u = integralFunctional μ p g u → Ψ w = integralFunctional μ p g w →
          integralFunctional μ p f u < integralFunctional μ p f w →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ v : Lp E (ENNReal.ofReal p) μ,
              Ψ v = integralFunctional μ p g v ∧ ‖v - u‖ < ε ∧
              integralFunctional μ p f u < integralFunctional μ p f v := by
  intro _ Ψ g hg f hf_int u w hu hw hJ ε hε
  have hf_neg : ∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ -f t (z t)) μ :=
    fun z ↦ (hf_int z).neg
  have hJ_neg : integralFunctional μ p (fun t x ↦ -f t x) w <
      integralFunctional μ p (fun t x ↦ -f t x) u := by
    simp_rw [integralFunctional_apply] at hJ ⊢
    rw [integral_neg, integral_neg]
    linarith
  obtain ⟨v, hv, hnorm, hlt⟩ :=
    exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt hp Ψ g hg hf_neg hu hw hJ_neg hε
  refine ⟨v, hv, hnorm, ?_⟩
  simp_rw [integralFunctional_apply] at hlt ⊢
  rw [integral_neg, integral_neg] at hlt
  linarith

omit [SigmaFinite μ] [IsAtomless μ] in
/-- **Lipschitz retraction onto $V \in \mathcal{V}(L^p(T, E))$**: for every
$V \in \mathcal{V}(L^p(T, E))$, there exist a continuous retraction $R : L^p(T, E) \to L^p(T, E)$
and a constant $C_R > 0$ such that $R(y) \in V$ for all $y$, $R(u) = u$ for all $u \in V$, and
$\lVert R(y_1) - R(y_2) \rVert \le C_R \lVert y_1 - y_2 \rVert$ for all $y_1, y_2$. -/
theorem exists_lipschitz_retraction_onto_subLipschitzLevelFamily {p : ℝ} (hp : 1 ≤ p)
    {V : Set (Lp E (ENNReal.ofReal p) μ)}
    (hV : V ∈ subLipschitzLevelFamily μ p hp E) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∃ (R : Lp E (ENNReal.ofReal p) μ → Lp E (ENNReal.ofReal p) μ) (C_R : ℝ),
      0 < C_R ∧ Continuous R ∧ (∀ y, R y ∈ V) ∧ (∀ u ∈ V, R u = u) ∧
      ∀ y₁ y₂, ‖R y₁ - R y₂‖ ≤ C_R * ‖y₁ - y₂‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  obtain ⟨Ψ, g, L, _, hLΨ, hLip, rfl⟩ := hV
  let θ_mid : ℝ := ((L : ℝ) + ‖Ψ‖) / 2
  have hL_lt_mid : (L : ℝ) < θ_mid := by dsimp only [θ_mid]; linarith
  have hmid_lt_Ψ : θ_mid < ‖Ψ‖ := by dsimp only [θ_mid]; linarith
  have hθ_nn : 0 ≤ θ_mid := (NNReal.coe_nonneg L).trans hL_lt_mid.le
  obtain ⟨x₀, hx₀⟩ := Ψ.exists_mul_lt_of_lt_opNorm hθ_nn hmid_lt_Ψ
  have hΨx₀_pos : 0 < ‖Ψ x₀‖ :=
    lt_of_le_of_lt (mul_nonneg hθ_nn (norm_nonneg x₀)) hx₀
  have hΨx₀_ne : Ψ x₀ ≠ 0 := norm_pos_iff.mp hΨx₀_pos
  let e₀ : Lp E (ENNReal.ofReal p) μ := (Ψ x₀)⁻¹ • x₀
  have hΨe₀ : Ψ e₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hΨx₀_ne]
  let q_nn : ℝ≥0 := L * ‖e₀‖₊
  have hq_lt_one : q_nn < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, coe_nnNorm, norm_smul,
      Real.norm_eq_abs, abs_inv, ← Real.norm_eq_abs]
    have h1 : (L : ℝ) * (‖Ψ x₀‖⁻¹ * ‖x₀‖) = ((L : ℝ) * ‖x₀‖) / ‖Ψ x₀‖ := by ring
    rw [h1, div_lt_one hΨx₀_pos]
    exact (mul_le_mul_of_nonneg_right hL_lt_mid.le (norm_nonneg x₀)).trans_lt hx₀
  let φ : Lp E (ENNReal.ofReal p) μ → ℝ → ℝ :=
    fun y t ↦ integralFunctional μ p g (y + t • e₀) - Ψ y
  have h_contr : ∀ y, ContractingWith q_nn (φ y) := fun y ↦ by
    have hLip_y : LipschitzWith q_nn (φ y) := by
      refine LipschitzWith.of_dist_le_mul fun (t₁ t₂ : ℝ) ↦ ?_
      dsimp only [φ]
      have hsub : dist (integralFunctional μ p g (y + t₁ • e₀) - Ψ y)
          (integralFunctional μ p g (y + t₂ • e₀) - Ψ y) =
          dist (integralFunctional μ p g (y + t₁ • e₀))
            (integralFunctional μ p g (y + t₂ • e₀)) := by
        rw [Real.dist_eq, Real.dist_eq]
        congr 1
        ring
      rw [hsub]
      refine (hLip.dist_le_mul (y + t₁ • e₀) (y + t₂ • e₀)).trans_eq ?_
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
        NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_comm ‖e₀‖]
    exact ⟨hq_lt_one, hLip_y⟩
  let t_fix : Lp E (ENNReal.ofReal p) μ → ℝ :=
    fun y ↦ Classical.choose ((h_contr y).exists_fixedPoint 0 (edist_ne_top _ _))
  have ht_fix_spec : ∀ y, φ y (t_fix y) = t_fix y :=
    fun y ↦ (Classical.choose_spec ((h_contr y).exists_fixedPoint 0 (edist_ne_top _ _))).1
  let R : Lp E (ENNReal.ofReal p) μ → Lp E (ENNReal.ofReal p) μ := fun y ↦ y + t_fix y • e₀
  let C_R : ℝ := 1 + ((L + ‖Ψ‖) / (1 - (q_nn : ℝ))) * ‖e₀‖
  have hq_sub_pos : 0 < 1 - (q_nn : ℝ) := sub_pos.mpr hq_lt_one
  have hCR_pos : 0 < C_R := by positivity
  have hR_lip : ∀ y₁ y₂, ‖R y₁ - R y₂‖ ≤ C_R * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have ht_diff : |t_fix y₁ - t_fix y₂| ≤
        (L + ‖Ψ‖) * ‖y₁ - y₂‖ + (q_nn : ℝ) * |t_fix y₁ - t_fix y₂| := by
      calc |t_fix y₁ - t_fix y₂|
          = |φ y₁ (t_fix y₁) - φ y₂ (t_fix y₂)| := by rw [ht_fix_spec y₁, ht_fix_spec y₂]
        _ = |(integralFunctional μ p g (y₁ + t_fix y₁ • e₀) -
              integralFunctional μ p g (y₂ + t_fix y₂ • e₀)) - (Ψ y₁ - Ψ y₂)| := by
            dsimp only [φ]; ring_nf
        _ ≤ |integralFunctional μ p g (y₁ + t_fix y₁ • e₀) -
              integralFunctional μ p g (y₂ + t_fix y₂ • e₀)| + |Ψ (y₁ - y₂)| := by
            rw [map_sub]; exact abs_sub _ _
        _ ≤ (L : ℝ) * ‖(y₁ + t_fix y₁ • e₀) - (y₂ + t_fix y₂ • e₀)‖ + ‖Ψ‖ * ‖y₁ - y₂‖ := by
            have h1 := hLip.dist_le_mul (y₁ + t_fix y₁ • e₀) (y₂ + t_fix y₂ • e₀)
            rw [Real.dist_eq, dist_eq_norm] at h1
            have h2 : |Ψ (y₁ - y₂)| ≤ ‖Ψ‖ * ‖y₁ - y₂‖ := Ψ.le_opNorm (y₁ - y₂)
            exact add_le_add h1 h2
        _ ≤ (L : ℝ) * (‖y₁ - y₂‖ + |t_fix y₁ - t_fix y₂| * ‖e₀‖) + ‖Ψ‖ * ‖y₁ - y₂‖ := by
            gcongr
            have h_eq : (y₁ + t_fix y₁ • e₀) - (y₂ + t_fix y₂ • e₀) =
                (y₁ - y₂) + (t_fix y₁ - t_fix y₂) • e₀ := by
              rw [sub_smul]; abel
            rw [h_eq]
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ = (L + ‖Ψ‖) * ‖y₁ - y₂‖ + (q_nn : ℝ) * |t_fix y₁ - t_fix y₂| := by
            simp only [q_nn, NNReal.coe_mul, coe_nnNorm]
            ring
    have ht_le : |t_fix y₁ - t_fix y₂| ≤ ((L + ‖Ψ‖) / (1 - (q_nn : ℝ))) * ‖y₁ - y₂‖ := by
      have h1 : (1 - (q_nn : ℝ)) * |t_fix y₁ - t_fix y₂| ≤ (L + ‖Ψ‖) * ‖y₁ - y₂‖ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hq_sub_pos]
      linarith
    have hR_eq : R y₁ - R y₂ = (y₁ - y₂) + (t_fix y₁ - t_fix y₂) • e₀ := by
      dsimp only [R]; rw [sub_smul]; abel
    rw [hR_eq]
    calc ‖(y₁ - y₂) + (t_fix y₁ - t_fix y₂) • e₀‖
        ≤ ‖y₁ - y₂‖ + ‖(t_fix y₁ - t_fix y₂) • e₀‖ := norm_add_le _ _
      _ = ‖y₁ - y₂‖ + |t_fix y₁ - t_fix y₂| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y₁ - y₂‖ + (((L + ‖Ψ‖) / (1 - (q_nn : ℝ))) * ‖y₁ - y₂‖) * ‖e₀‖ := by gcongr
      _ = C_R * ‖y₁ - y₂‖ := by dsimp only [C_R]; ring
  have hR_cont : Continuous R := by
    have hLipR : LipschitzWith ⟨C_R, hCR_pos.le⟩ R :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hR_lip y₁ y₂
    exact hLipR.continuous
  refine ⟨R, C_R, hCR_pos, hR_cont, fun y ↦ ?_, fun u hu ↦ ?_, hR_lip⟩
  · change Ψ (y + t_fix y • e₀) = integralFunctional μ p g (y + t_fix y • e₀)
    have hfix := ht_fix_spec y
    dsimp only [φ] at hfix
    rw [map_add, map_smul, smul_eq_mul, hΨe₀, mul_one]
    linarith
  · have hfix0 : Function.IsFixedPt (φ u) 0 := by
      change integralFunctional μ p g (u + (0 : ℝ) • e₀) - Ψ u = 0
      rw [zero_smul, add_zero, sub_eq_zero]
      exact hu.symm
    have hfix_t : Function.IsFixedPt (φ u) (t_fix u) := ht_fix_spec u
    have ht0 : t_fix u = 0 :=
      ((h_contr u).fixedPoint_unique hfix_t).trans ((h_contr u).fixedPoint_unique hfix0).symm
    dsimp only [R]
    rw [ht0, zero_smul, add_zero]

end SubLipschitzVariational

end Papers.arxiv_2512_08347
