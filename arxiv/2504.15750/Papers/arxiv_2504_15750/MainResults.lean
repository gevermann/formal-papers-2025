module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.GMeasures
public import Papers.arxiv_2504_15750.SpecificationSeq

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Main Uniqueness and Bernoullicity Theorems

Formalizes Sections 1, 5, and 6 of `main.tex` under standard Lean
axioms:
- **Sections 1 & 5**: `thm_bern1`, `thm_bern`,
  `thm_bern_beta_cor`, `thm_bern2_general_twoSided`, `thm_bern2_repaired`,
  `thm_bern2_of_reflection`, `thm_bern2_of_pair`, Ruelle `\eqref{eq:h2}` comparison (`potDiam`,
  `tsum_rightTailVar_le_two_mul_ruelle`, `thm_bern2_of_ruelle`), and the 3-body counterexample
  `line1270_ruelle_bound_counterexample` to the missing factor of `2` on line 1270.
- **Section 6**: Theorem 6.1 (`thm_unique_invariant_gibbs`),
  `thm_unique_invariant_gibbs_potential`, `thm_unique_invariant_gibbs_half_over_n` (plus
  reflection/pair variants), and `half_over_n_not_hyp4a`.
-/

public section

universe u

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

/-! ### Elementary analytic helpers -/

section AnalyticHelpers

private lemma tendsto_two_pow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) tendsto_id

private lemma harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
    have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

private lemma finset_Icc_one_eq_image (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, hm, hmk⟩ ↦ by omega⟩

private lemma harmonic_range_succ_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) ≤
      1 + Real.log 2 + Real.log (n : ℝ) := by
  rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) (g := (· + 1))
    (fun _ _ _ _ h ↦ by dsimp at h; omega), ← finset_Icc_one_eq_image (n + 1)]
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
    rw [← Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne']
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos n))
      (by push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
  linarith [harmonic_sum_le_one_add_log (show 1 ≤ n + 1 by omega)]

private lemma summable_rpow_of_beta_add {β p : ℝ} (hβ : 0 ≤ β) (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a) :
    Summable fun i : ℕ ↦ (β / (i : ℝ) + a i) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : Summable fun i : ℕ ↦ (β / (i : ℝ)) ^ p :=
    ((Real.summable_nat_rpow_inv.mpr hp).mul_left (β ^ p)).congr fun i ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow hβ (inv_nonneg.mpr (Nat.cast_nonneg i)),
        Real.inv_rpow (Nat.cast_nonneg i)]
  have ha_pow : Summable fun i : ℕ ↦ (a i) ^ p := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (ha_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one))
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).mpr ha_sum).of_nonneg_of_le
      (fun i ↦ Real.rpow_nonneg (ha_nn _) p) fun i ↦ ?_
    rcases (ha_nn (i + N)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hp0.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos (hN (i + N) (Nat.le_add_left N i)) hp.le
  refine ((hpow.add ha_pow).mul_left ((2 : ℝ) ^ p)).of_nonneg_of_le
    (fun i ↦ Real.rpow_nonneg (add_nonneg (div_nonneg hβ (Nat.cast_nonneg i)) (ha_nn i)) p)
    fun i ↦ ?_
  have hu : 0 ≤ β / (i : ℝ) := div_nonneg hβ (Nat.cast_nonneg i)
  calc (β / (i : ℝ) + a i) ^ p
      ≤ (2 * max (β / (i : ℝ)) (a i)) ^ p := Real.rpow_le_rpow (add_nonneg hu (ha_nn i))
        (by linarith [le_max_left (β / (i : ℝ)) (a i), le_max_right (β / (i : ℝ)) (a i)]) hp0.le
    _ = (2 : ℝ) ^ p * (max (β / (i : ℝ)) (a i)) ^ p :=
        Real.mul_rpow (by norm_num) (le_trans hu (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * ((β / (i : ℝ)) ^ p + (a i) ^ p) :=
        mul_le_mul_of_nonneg_left (by
          rcases le_total (β / (i : ℝ)) (a i) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu p]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (ha_nn i) p])
          (Real.rpow_nonneg (by norm_num) p)

private lemma tendsto_dyadic_sum_zero_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)), f i) atTop (𝓝 0) := by
  have h1 := hf.hasSum.tendsto_sum_nat.comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_two_pow_atTop.comp (tendsto_add_atTop_nat 1)))
  have h2 := hf.hasSum.tendsto_sum_nat.comp tendsto_two_pow_atTop
  simpa only [sub_self] using (h1.sub h2).congr fun n ↦ by
    have hpow : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    have hIcc : Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)) =
        Finset.range (2 ^ (n + 1) + 1) \ Finset.range (2 ^ n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]; rfl

private lemma tendsto_ennreal_zero_of_le {u v : ℕ → ℝ≥0∞} (hle : ∀ᶠ n in atTop, u n ≤ v n)
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hle

private lemma limsup_hyp2b_of_eventually_prod_le {S : Type*} [MeasurableSpace S]
    (seq : SpecSeq ℤ S) {α K : ℝ}
    (h2a : ∀ᶠ n : ℕ in atTop, (∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i) ≤
      ENNReal.ofReal (K * (n : ℝ) ^ (1 - α))) :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (α - 1)) *
      ∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i) atTop ≤ ENNReal.ofReal K := by
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
  filter_upwards [h2a, Filter.eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ENNReal.ofReal ((n : ℝ) ^ (α - 1)) * ∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i
      ≤ ENNReal.ofReal ((n : ℝ) ^ (α - 1)) * ENNReal.ofReal (K * (n : ℝ) ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hn zero_le
    _ = ENNReal.ofReal ((n : ℝ) ^ (α - 1) * (K * (n : ℝ) ^ (1 - α))) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg hnpos.le _)).symm
    _ = ENNReal.ofReal K := by
        congr 1; rw [mul_left_comm, ← Real.rpow_add hnpos,
          show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, mul_one]

private lemma ceil_two_zpow_eq (n : ℕ) : ⌈(2 : ℝ) ^ (n : ℤ)⌉₊ = 2 ^ n := by
  rw [zpow_natCast, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]

end AnalyticHelpers

/-! ### Theorem 5.1, Theorem 1.1, and the $\beta n^{-1} + a_n$ corollary -/

section TheoremsFiveOneAndOneOne
variable {S : Type u} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Theorem 5.1 (`thm:bern1`): a positive, continuous, shift-invariant specification `V` on `ℤ → S`
admitting a `[0, n]` specification sequence satisfying `\eqref{hyp2a}` and `\eqref{hyp4a}` has a
unique Gibbs state `μ`, which is shift-invariant and Bernoulli (conditional on
`HulseGChainBernoulliHypothesis`). -/
theorem thm_bern1 (hHulse : HulseGChainBernoulliHypothesis.{u})
    (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (seq : SpecSeq ℤ S)
    (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) (hfor : seq.IsFor V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h2a : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i) ≤
        ENNReal.ofReal (K * (n : ℝ) ^ (1 - α)))
    (h4a : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
      (posLog (specSeqLeftSup seq i)) ^ (2 * α)) atTop (𝓝 0)) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      V.IsGibbsState μ ∧ (∀ ν, V.IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  obtain ⟨K, hK, h2a'⟩ := h2a
  obtain ⟨-, hg, hg_pos, hg_cont, hgibbs, hev⟩ := lem_g_eventually_le V hpos hcont hshift seq hΛ
    hfor hα0 hα1 hK (limsup_hyp2b_of_eventually_prod_le seq h2a')
  let C : ℝ := 2 * (Real.Gamma α)⁻¹ * K + 1
  have hC_pos : 0 < C := by
    have := Real.Gamma_pos_of_pos hα0; dsimp only [C]; positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev C (by dsimp only [C]; linarith))
  have hdyad_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
        (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit)) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_ennreal_zero_of_le ?_ (by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul h4a (Or.inr (ENNReal.ofReal_ne_top (r := C ^ 2))))
    filter_upwards [tendsto_two_pow_atTop.eventually_ge_atTop N₀] with n hn
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlog_nn : 0 ≤ Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit) :=
      Real.log_nonneg (one_le_ratioSup_of_continuous _ hg_pos hg_cont)
    have hstep : ENNReal.ofReal (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit)) ≤
        ENNReal.ofReal C * (posLog (specSeqLeftSup seq i)) ^ α := by
      have h := hN₀ i (hn.trans (Finset.mem_Icc.mp hi).1)
      rwa [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hg_pos hg_cont),
        posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hg_pos hg_cont)] at h
    calc ENNReal.ofReal ((Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit)) ^ 2)
        = (ENNReal.ofReal (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit))) ^ 2 :=
          ENNReal.ofReal_pow hlog_nn 2
      _ ≤ (ENNReal.ofReal C * (posLog (specSeqLeftSup seq i)) ^ α) ^ 2 := pow_le_pow_left' hstep 2
      _ = ENNReal.ofReal (C ^ 2) * (posLog (specSeqLeftSup seq i)) ^ (2 * α) := by
          rw [mul_pow, ← ENNReal.ofReal_pow hC_pos.le 2, ← ENNReal.rpow_natCast (_ ^ α) 2,
            ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm α 2]
  have hdyad : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
      (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit)) ^ 2) atTop (𝓝 0) := by
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdyad_enn
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun n ↦ ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlac : Tendsto (fun n : ℕ ↦
      ∑ i ∈ Finset.Icc ⌈(2 : ℝ) ^ ((n : ℤ) - 1)⌉₊ ⌈(2 : ℝ) ^ (n : ℤ)⌉₊,
        (Real.log (ratioSup (Set.Icc (-(i : ℤ)) 0) V.gLimit)) ^ 2) atTop (𝓝 0) := by
    refine (hdyad.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    simp only [Function.comp_apply, hn1, ceil_two_zpow_eq, Nat.sub_add_cancel hn]
  obtain ⟨μ, hprob, hchain, huniq, hmp, hbern⟩ :=
    thm_c hHulse hg hg_pos hg_cont ⟨2, by norm_num, hlac⟩
  exact ⟨μ, hprob, (hgibbs μ).mpr hchain, fun ν hν ↦ huniq ν ((hgibbs ν).mp hν), hmp, hbern⟩

/-- Theorem 1.1 (`thm:bern`): unique shift-invariant Bernoulli Gibbs state from one-site ratio
variations of `f(x) = φ_{0}(x) / φ_{0}(s_0 x)` (conditional on
`HulseGChainBernoulliHypothesis`). -/
theorem thm_bern (hHulse : HulseGChainBernoulliHypothesis.{u})
    (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (s : S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h2 : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ Finset.range (n + 1),
        eratioSup (Set.Iic (i : ℤ)) (fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s))) ≤
        ENNReal.ofReal (K * (n : ℝ) ^ (1 - α)))
    (h4 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
      (posLog (eratioSup (Set.Ici (-(i : ℤ)))
        (fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s)))) ^ (2 * α)) atTop (𝓝 0)) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      V.IsGibbsState μ ∧ (∀ ν, V.IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  let seq := SpecSeq.ofShiftSpec V hpos hcont hshift s
  let f : (ℤ → S) → ℝ := fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s)
  have hf0 : seq.f 0 = f := SpecSeq.ofShiftSpec_f_zero V hpos hcont hshift s
  have hR : ∀ i : ℕ, specSeqRightSup seq i ≤ eratioSup (Set.Iic (i : ℤ)) f := fun i ↦ by
    rw [specSeqRightSup_def, ← hf0]; refine iSup_le fun j ↦ ?_
    simpa only [Nat.cast_add] using SpecSeq.ofShiftSpec_eratioSup_Iic_le V hpos hcont hshift s i j
  have hL : ∀ i : ℕ, specSeqLeftSup seq i ≤ eratioSup (Set.Ici (-(i : ℤ))) f := fun i ↦ by
    rw [specSeqLeftSup_def, ← hf0]
    exact iSup_le fun j ↦ SpecSeq.ofShiftSpec_eratioSup_Ici_le V hpos hcont hshift s i j
  obtain ⟨K, hK, h2'⟩ := h2
  refine thm_bern1 hHulse V hpos hcont hshift seq (SpecSeq.ofShiftSpec_Λ V hpos hcont hshift s)
    (SpecSeq.ofShiftSpec_isFor V hpos hcont hshift s) hα0 hα1
    ⟨K, hK, h2'.mono fun n hn ↦ (Finset.prod_le_prod fun i _ ↦ hR i).trans hn⟩
    (tendsto_ennreal_zero_of_le (Filter.Eventually.of_forall fun n ↦ Finset.sum_le_sum fun i _ ↦
      ENNReal.rpow_le_rpow (posLog_mono (hL i)) (by linarith)) h4)

/-- Corollary of Theorem 1.1 (`main.tex` lines 348–354): `β / n + a_n` variation decay with
`β < 1 / 2` and `∑ a_n < ∞` implies a unique shift-invariant Bernoulli Gibbs state (conditional on
`HulseGChainBernoulliHypothesis`). -/
theorem thm_bern_beta_cor (hHulse : HulseGChainBernoulliHypothesis.{u})
    (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (s : S)
    {β : ℝ} (hβ : β < 1 / 2) {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hbd : ∀ n : ℕ, 1 ≤ n →
      max (Real.log (ratioSup (Set.Iic (n : ℤ))
          (fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s))))
        (Real.log (ratioSup (Set.Ici (-(n : ℤ)))
          (fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s)))) ≤ β / (n : ℝ) + a n) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      V.IsGibbsState μ ∧ (∀ ν, V.IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  let seq := SpecSeq.ofShiftSpec V hpos hcont hshift s
  let f : (ℤ → S) → ℝ := fun x ↦ V.phi {0} x / V.phi {0} (updateCoord x 0 s)
  have hf_eq : f = seq.f 0 := (SpecSeq.ofShiftSpec_f_zero V hpos hcont hshift s).symm
  have hf_pos : ∀ x, 0 < f x := fun x ↦ hf_eq ▸ seq.pos 0 x
  have hf_cont : Continuous f := hf_eq ▸
    (SpecSeq.isContinuous_iff seq).mp (SpecSeq.ofShiftSpec_isContinuous V hpos hcont hshift s) 0
  let β' : ℝ := max β 0; have hβ'_nn : 0 ≤ β' := le_max_right β 0
  have hβ'_lt : β' < 1 / 2 := max_lt hβ (by norm_num); let α : ℝ := 1 - β'
  have hα0 : 0 < α := sub_pos.mpr (by linarith); have hα1 : α ≤ 1 := sub_le_self _ hβ'_nn
  have h2α : 1 < 2 * α := by dsimp only [α]; linarith
  have hbd' : ∀ n : ℕ, 1 ≤ n →
      max (Real.log (ratioSup (Set.Iic (n : ℤ)) f)) (Real.log (ratioSup (Set.Ici (-(n : ℤ))) f)) ≤
        β' / (n : ℝ) + a n := fun n hn ↦ (hbd n hn).trans <| by gcongr; exact le_max_left β 0
  let C₀ : ℝ := Real.log (ratioSup (Set.Iic (0 : ℤ)) f) + β' + ∑' i, a i
  refine thm_bern hHulse V hpos hcont hshift s hα0 hα1 ⟨Real.exp C₀, Real.exp_pos C₀, ?_⟩ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (∏ i ∈ Finset.range (n + 1), eratioSup (Set.Iic (i : ℤ)) f) = ENNReal.ofReal (Real.exp
        (∑ i ∈ Finset.range (n + 1), Real.log (ratioSup (Set.Iic (i : ℤ)) f))) by
      simp_rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hf_pos hf_cont)]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ratioSup_nonneg _ f, Real.exp_sum]
      exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ ↦
        (Real.exp_log (ratioSup_pos_of_continuous _ hf_pos hf_cont)).symm)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_le : (∑ i ∈ Finset.Icc 1 n, Real.log (ratioSup (Set.Iic (i : ℤ)) f)) ≤
        β' * (1 + Real.log (n : ℝ)) + ∑' i, a i := by
      calc (∑ i ∈ Finset.Icc 1 n, Real.log (ratioSup (Set.Iic (i : ℤ)) f))
          ≤ ∑ i ∈ Finset.Icc 1 n, (β' / (i : ℝ) + a i) :=
            Finset.sum_le_sum fun i hi ↦ (le_max_left _ _).trans (hbd' i (Finset.mem_Icc.mp hi).1)
        _ = β' * (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)) + ∑ i ∈ Finset.Icc 1 n, a i := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ β' * (1 + Real.log (n : ℝ)) + ∑' i, a i :=
            add_le_add (mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hn) hβ'_nn)
              (ha_sum.sum_le_tsum (Finset.Icc 1 n) fun i _ ↦ ha_nn i)
    rw [finset_Icc_one_eq_image n, Finset.sum_image (fun _ _ _ _ h ↦ by omega)] at hsum_le
    calc Real.exp (∑ i ∈ Finset.range (n + 1), Real.log (ratioSup (Set.Iic (i : ℤ)) f))
        ≤ Real.exp (C₀ + (1 - α) * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Finset.sum_range_succ', Nat.cast_zero]; dsimp only [C₀, α]; linarith
      _ = Real.exp C₀ * (n : ℝ) ^ (1 - α) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hnpos, mul_comm (1 - α)]
  · refine tendsto_ennreal_zero_of_le (Filter.Eventually.of_forall fun n ↦ ?_) (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_dyadic_sum_zero_of_summable (summable_rpow_of_beta_add hβ'_nn h2α ha_nn ha_sum)))
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Real.rpow_nonneg (add_nonneg (div_nonneg hβ'_nn (Nat.cast_nonneg i)) (ha_nn i)) _]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlog_nn : 0 ≤ Real.log (ratioSup (Set.Ici (-(i : ℤ))) f) :=
      Real.log_nonneg (one_le_ratioSup_of_continuous _ hf_pos hf_cont)
    rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hf_pos hf_cont),
      posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hf_pos hf_cont),
      ENNReal.ofReal_rpow_of_nonneg hlog_nn (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlog_nn
      ((le_max_right _ _).trans (hbd' i (le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp hi).1)))
      (by linarith))

end TheoremsFiveOneAndOneOne

/-! ### Theorem 1.2 for interaction potentials -/

section TheoremOneTwo

section PotAux
variable {S : Type*} [Finite S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential)
  (hshift : Φ.IsShiftInvariant)
include hshift

private lemma specSeqRightSup_ofPotential_le (i : ℕ) :
    specSeqRightSup (SpecSeq.ofPotential Φ hsum) i ≤
      ENNReal.ofReal (Real.exp (Φ.rightTailVar (i + 1 : ℤ))) := by
  have : CompactSpace S := Finite.compactSpace
  rw [specSeqRightSup_def]; refine iSup_le fun j ↦ ?_
  have hcont_j := (SpecSeq.isContinuous_iff _).mp (SpecSeq.ofPotential_isContinuous Φ hsum) j
  have hpos_j := (SpecSeq.ofPotential Φ hsum).pos j
  rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hpos_j hcont_j),
    show ((i + j : ℕ) : ℤ) = (j : ℤ) + (i : ℤ) by push_cast; ring]
  exact ENNReal.ofReal_le_ofReal <|
    (Real.log_le_iff_le_exp (ratioSup_pos_of_continuous _ hpos_j hcont_j)).mp
      (SpecSeq.ofPotential_log_ratioSup_Iic_le Φ hsum hshift j i)

private lemma prod_specSeqRightSup_ofPotential_le (n : ℕ) :
    (∏ i ∈ Finset.range (n + 1), specSeqRightSup (SpecSeq.ofPotential Φ hsum) i) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))) := by
  calc (∏ i ∈ Finset.range (n + 1), specSeqRightSup (SpecSeq.ofPotential Φ hsum) i)
      ≤ ∏ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (Φ.rightTailVar (i + 1 : ℤ))) :=
        Finset.prod_le_prod fun i _ ↦ specSeqRightSup_ofPotential_le Φ hsum hshift i
    _ = ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]

private lemma posLog_specSeqLeftSup_ofPotential_le (i : ℕ) :
    posLog (specSeqLeftSup (SpecSeq.ofPotential Φ hsum) i) ≤
      ENNReal.ofReal (Φ.leftTailVar (i + 1 : ℤ)) := by
  have : CompactSpace S := Finite.compactSpace
  have hle : specSeqLeftSup (SpecSeq.ofPotential Φ hsum) i ≤
      ENNReal.ofReal (Real.exp (Φ.leftTailVar (i + 1 : ℤ))) := by
    rw [specSeqLeftSup_def]; refine iSup_le fun j ↦ ?_
    have hcont_j := (SpecSeq.isContinuous_iff _).mp (SpecSeq.ofPotential_isContinuous Φ hsum) j
    have hpos_j := (SpecSeq.ofPotential Φ hsum).pos j
    rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hpos_j hcont_j)]
    exact ENNReal.ofReal_le_ofReal <|
      (Real.log_le_iff_le_exp (ratioSup_pos_of_continuous _ hpos_j hcont_j)).mp
        (SpecSeq.ofPotential_log_ratioSup_Ici_le Φ hsum hshift j i)
  exact (posLog_mono hle).trans_eq <| by
    rw [posLog_ofReal_of_one_le (Real.one_le_exp (Φ.leftTailVar_nonneg _)), Real.log_exp]

end PotAux

section PotentialMain
variable {S : Type u} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- General two-sided potential version of Theorem 5.1 (`main.tex` lines 1241–1254, repaired to
control `leftTailVar` in the lacunary condition for asymmetric multi-body potentials). -/
theorem thm_bern2_general_twoSided (hHulse : HulseGChainBernoulliHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h2 : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        (1 - α) * Real.log (n : ℝ) + K)
    (h4 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
      (Φ.leftTailVar (i + 1 : ℤ)) ^ (2 * α)) atTop (𝓝 0)) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  refine thm_bern1 hHulse (Specification.ofPotential Φ hsum)
    (Specification.isPositive_ofPotential Φ hsum) (Specification.isContinuous_ofPotential Φ hsum)
    (Specification.isShiftInvariant_ofPotential Φ hsum hshift) (SpecSeq.ofPotential Φ hsum)
    (SpecSeq.ofPotential_Λ Φ hsum) (SpecSeq.ofPotential_isFor Φ hsum) hα0 hα1
    ⟨Real.exp K, Real.exp_pos K, ?_⟩ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine (prod_specSeqRightSup_ofPotential_le Φ hsum hshift n).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Real.exp (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))
        ≤ Real.exp ((1 - α) * Real.log (n : ℝ) + K) := Real.exp_le_exp.mpr (h2 n hn)
      _ = Real.exp K * (n : ℝ) ^ (1 - α) := by
          rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos hnpos, mul_comm (1 - α)]
  · refine tendsto_ennreal_zero_of_le (Filter.Eventually.of_forall fun n ↦ ?_) (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (Φ.leftTailVar_nonneg _) _]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (Φ.leftTailVar_nonneg _) (by linarith)]
    exact ENNReal.rpow_le_rpow (posLog_specSeqLeftSup_ofPotential_le Φ hsum hshift i) (by linarith)

/-- Theorem 1.2 (`thm:bern2`, repaired two-sided `\eqref{hyp3}`): `β / n + a_n` two-sided tail
variation decay with `β < 1 / 2` and `∑ a_n < ∞` implies a unique shift-invariant Bernoulli Gibbs
state (conditional on `HulseGChainBernoulliHypothesis`). -/
theorem thm_bern2_repaired (hHulse : HulseGChainBernoulliHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    {β : ℝ} (hβ : β < 1 / 2) {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hbd : ∀ n : ℕ, 1 ≤ n →
      max (Φ.rightTailVar (n : ℤ)) (Φ.leftTailVar (n : ℤ)) ≤ β / (n : ℝ) + a n) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  let β' : ℝ := max β 0; have hβ'_nn : 0 ≤ β' := le_max_right β 0
  have hβ'_lt : β' < 1 / 2 := max_lt hβ (by norm_num); let α : ℝ := 1 - β'
  have hα0 : 0 < α := sub_pos.mpr (by linarith); have hα1 : α ≤ 1 := sub_le_self _ hβ'_nn
  have h2α : 1 < 2 * α := by dsimp only [α]; linarith
  have hbd' : ∀ n : ℕ, 1 ≤ n →
      max (Φ.rightTailVar (n : ℤ)) (Φ.leftTailVar (n : ℤ)) ≤ β' / (n : ℝ) + a n := fun n hn ↦
    (hbd n hn).trans <| by gcongr; exact le_max_left β 0
  refine thm_bern2_general_twoSided hHulse Φ hsum hshift (K := β' * (1 + Real.log 2) + ∑' k, a k)
    hα0 hα1 ?_ ?_
  · intro n hn
    have ha_le : (∑ i ∈ Finset.range (n + 1), a (i + 1)) ≤ ∑' k, a k := by
      rw [← Finset.sum_image (f := a) (g := (· + 1)) (fun _ _ _ _ h ↦ by dsimp at h; omega),
        ← finset_Icc_one_eq_image (n + 1)]
      exact ha_sum.sum_le_tsum (Finset.Icc 1 (n + 1)) fun k _ ↦ ha_nn k
    have hsum_le : (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        β' * (1 + Real.log 2 + Real.log (n : ℝ)) + ∑' k, a k := by
      calc (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))
          ≤ ∑ i ∈ Finset.range (n + 1), (β' / ((i + 1 : ℕ) : ℝ) + a (i + 1)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h := (le_max_left _ _).trans (hbd' (i + 1) (Nat.succ_pos i))
              push_cast at h ⊢; exact h
        _ = β' * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) +
              ∑ i ∈ Finset.range (n + 1), a (i + 1) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ β' * (1 + Real.log 2 + Real.log (n : ℝ)) + ∑' k, a k :=
            add_le_add (mul_le_mul_of_nonneg_left (harmonic_range_succ_le hn) hβ'_nn) ha_le
    rw [show 1 - α = β' by dsimp only [α]; ring]; linarith
  · refine squeeze_zero
      (g := fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
        (β' / ((i + 1 : ℕ) : ℝ) + a (i + 1)) ^ (2 * α))
      (fun n ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Φ.leftTailVar_nonneg _) _)
      (fun n ↦ Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (Φ.leftTailVar_nonneg _) (by
        have h := (le_max_right _ _).trans (hbd' (i + 1) (Nat.succ_pos i))
        push_cast at h ⊢; exact h) (by linarith))
      (tendsto_dyadic_sum_zero_of_summable
        ((summable_nat_add_iff 1).mpr (summable_rpow_of_beta_add hβ'_nn h2α ha_nn ha_sum)))

/-- Exact one-sided Theorem 1.2 (`\eqref{hyp3}`) for reflection-invariant potentials. -/
theorem thm_bern2_of_reflection (hHulse : HulseGChainBernoulliHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hrefl : Φ.IsReflectionInvariant) {β : ℝ} (hβ : β < 1 / 2) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hbd : ∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ β / (n : ℝ) + a n) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ :=
  thm_bern2_repaired hHulse Φ hsum hshift hβ ha_nn ha_sum fun n hn ↦ by
    rw [Φ.leftTailVar_eq_rightTailVar_of_isReflectionInvariant hrefl, max_self]; exact hbd n hn

/-- Exact one-sided Theorem 1.2 (`\eqref{hyp3}`) for shift-invariant pair potentials. -/
theorem thm_bern2_of_pair (hHulse : HulseGChainBernoulliHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0) {β : ℝ} (hβ : β < 1 / 2) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hbd : ∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ β / (n : ℝ) + a n) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ :=
  thm_bern2_repaired hHulse Φ hsum hshift hβ ha_nn ha_sum fun n hn ↦ by
    simpa only [Φ.leftTailVar_eq_rightTailVar_of_pair hshift hpair, max_self] using hbd n hn

end PotentialMain
end TheoremOneTwo

/-! ### Ruelle's condition `\eqref{eq:h2}` comparison and line 1270 erratum -/

section RuelleComparison

/-- Diameter $\max(\Lambda) - \min(\Lambda)$ of a finite subset $\Lambda \subset \mathbb{Z}$
(and $0$ when $\Lambda = \emptyset$). -/
def potDiam (Λ : Finset ℤ) : ℕ := if h : Λ.Nonempty then (Λ.max' h - Λ.min' h).toNat else 0
/-- Definitional unfolding of `potDiam`. -/
theorem potDiam_def (Λ : Finset ℤ) :
    potDiam Λ = if h : Λ.Nonempty then (Λ.max' h - Λ.min' h).toNat else 0 := by rfl
/-- Diameter of the empty set is `0`. -/
@[simp] theorem potDiam_empty : potDiam ∅ = 0 := by simp [potDiam_def]
/-- Diameter of a nonempty finite subset of `ℤ`. -/
theorem potDiam_of_nonempty {Λ : Finset ℤ} (h : Λ.Nonempty) :
    potDiam Λ = (Λ.max' h - Λ.min' h).toNat := by simp [potDiam_def, h]

private lemma potDiam_eq_max_add_neg_min {Λ : Finset ℤ} (h0 : (0 : ℤ) ∈ Λ) :
    potDiam Λ = (Λ.max' ⟨0, h0⟩).toNat + (-Λ.min' ⟨0, h0⟩).toNat := by
  have := Finset.le_max' Λ 0 h0; have := Finset.min'_le Λ 0 h0
  rw [potDiam_of_nonempty ⟨0, h0⟩]; omega

section RuelleBounds
variable {S : Type*} [Finite S] [MeasurableSpace S] (Φ : InteractionPotential ℤ S)

private lemma summable_mul_potVar
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1)
    {c : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} → ℕ} (hc : ∀ Λ, c Λ ≤ potDiam Λ.1) :
    Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (c Λ : ℝ) * Φ.potVar Λ.1 :=
  (hruelle.mul_left 2).of_nonneg_of_le
    (fun Λ ↦ mul_nonneg (Nat.cast_nonneg _) (Φ.potVar_nonneg Λ.1)) fun Λ ↦ by
      calc (c Λ : ℝ) * Φ.potVar Λ.1
          ≤ (potDiam Λ.1 : ℝ) * (2 * Φ.potNorm Λ.1) :=
            mul_le_mul (Nat.cast_le.mpr (hc Λ)) (Φ.potVar_le_two_mul_potNorm Λ.1)
              (Φ.potVar_nonneg Λ.1) (Nat.cast_nonneg _)
        _ = 2 * ((potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) := by ring

private lemma tsum_tailVar_eq_of_count
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1)
    (P : ℕ → Finset ℤ → Prop) (cnt : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} → ℕ)
    (hcnt_iff : ∀ (n : ℕ) (Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}), P n Λ.1 ↔ n < cnt Λ)
    (hcnt_le : ∀ Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, cnt Λ ≤ potDiam Λ.1) :
    Summable (fun n : ℕ ↦ ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ P n Λ}, Φ.potVar Λ.1) ∧
      (∑' n : ℕ, ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ P n Λ}, Φ.potVar Λ.1) =
        ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (cnt Λ : ℝ) * Φ.potVar Λ.1 := by
  classical
  let T := {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}
  let g' : T → ℕ → ℝ := fun Λ n ↦ if P n Λ.1 then Φ.potVar Λ.1 else 0
  have hg_nn : ∀ p : T × ℕ, 0 ≤ Function.uncurry g' p := fun p ↦ by
    dsimp only [Function.uncurry, g']; split_ifs <;> [exact Φ.potVar_nonneg _; exact le_rfl]
  have hrow_zero : ∀ (Λ : T) {n : ℕ}, n ∉ Finset.range (cnt Λ) → g' Λ n = 0 := fun Λ n hn ↦
    ite_eq_right_iff.mpr fun hp ↦ absurd (Finset.mem_range.mpr ((hcnt_iff n Λ).mp hp)) hn
  have hrow_sum : ∀ Λ : T, (∑' n : ℕ, g' Λ n) = (cnt Λ : ℝ) * Φ.potVar Λ.1 := fun Λ ↦ by
    rw [tsum_eq_sum (s := Finset.range (cnt Λ)) (fun n hn ↦ hrow_zero Λ hn),
      Finset.sum_congr rfl fun n hn ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ((hcnt_iff n Λ).mpr (Finset.mem_range.mp hn)) h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg_summable : Summable (Function.uncurry g') :=
    (summable_prod_of_nonneg hg_nn).mpr
      ⟨fun Λ ↦ summable_of_ne_finset_zero (s := Finset.range (cnt Λ)) fun _ hn ↦ hrow_zero Λ hn,
       show Summable fun Λ : T ↦ ∑' n : ℕ, g' Λ n by
         simp_rw [hrow_sum]; exact summable_mul_potVar Φ hruelle hcnt_le⟩
  have hcol_eq : ∀ n : ℕ, (∑' Λ : T, g' Λ n) =
      ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ P n Λ}, Φ.potVar Λ.1 := fun n ↦ by
    let e : {Λ : T // P n Λ.1} ≃ {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ P n Λ} :=
      ⟨fun Λ ↦ ⟨Λ.1.1, Λ.1.2, Λ.2⟩, fun Λ ↦ ⟨⟨Λ.1, Λ.2.1⟩, Λ.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← tsum_subtype_eq_of_support_subset (s := {Λ : T | P n Λ.1}) (f := fun Λ : T ↦ g' Λ n)
        (fun Λ hΛ ↦ by by_contra hp; exact hΛ (ite_eq_right_iff.mpr fun h ↦ absurd h hp)),
      ← e.tsum_eq]
    exact tsum_congr fun Λ ↦ ite_eq_left_iff.mpr fun h ↦ absurd Λ.2 h
  refine ⟨(((summable_prod_of_nonneg fun p : ℕ × T ↦ hg_nn (p.2, p.1)).mp
      (hg_summable.comp_injective (i := Prod.swap) Prod.swap_injective)).2).congr hcol_eq, ?_⟩
  simp_rw [← hcol_eq, ← hrow_sum]; exact hg_summable.tsum_comm

/-- Exact Tonelli identity expressing `∑' n, Φ.rightTailVar (n + 1)` via `max' Λ`. -/
theorem tsum_rightTailVar_eq
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.rightTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) =
        ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, ((Λ.1.max' ⟨0, Λ.2⟩).toNat : ℝ) * Φ.potVar Λ.1 := by
  simpa only [InteractionPotential.rightTailVar_def] using
    tsum_tailVar_eq_of_count Φ hruelle (fun n Λ ↦ ∃ k ∈ Λ, (n + 1 : ℤ) ≤ k)
      (fun Λ ↦ (Λ.1.max' ⟨0, Λ.2⟩).toNat)
      (fun n Λ ↦ by
        have hmax0 : 0 ≤ Λ.1.max' ⟨0, Λ.2⟩ := Finset.le_max' Λ.1 0 Λ.2
        exact ⟨fun ⟨k, hk, hnk⟩ ↦ by have := Finset.le_max' Λ.1 k hk; omega,
          fun hlt ↦ ⟨Λ.1.max' ⟨0, Λ.2⟩, Finset.max'_mem Λ.1 ⟨0, Λ.2⟩, by omega⟩⟩)
      (fun Λ ↦ by rw [potDiam_eq_max_add_neg_min Λ.2]; omega)

/-- Exact Tonelli identity expressing `∑' n, Φ.leftTailVar (n + 1)` via `-min' Λ`. -/
theorem tsum_leftTailVar_eq
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.leftTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.leftTailVar (n + 1 : ℤ)) =
        ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, ((-Λ.1.min' ⟨0, Λ.2⟩).toNat : ℝ) * Φ.potVar Λ.1 := by
  simpa only [InteractionPotential.leftTailVar_def] using
    tsum_tailVar_eq_of_count Φ hruelle (fun n Λ ↦ ∃ k ∈ Λ, k ≤ -(n + 1 : ℤ))
      (fun Λ ↦ (-Λ.1.min' ⟨0, Λ.2⟩).toNat)
      (fun n Λ ↦ by
        have hmin0 : Λ.1.min' ⟨0, Λ.2⟩ ≤ 0 := Finset.min'_le Λ.1 0 Λ.2
        exact ⟨fun ⟨k, hk, hnk⟩ ↦ by have := Finset.min'_le Λ.1 k hk; omega,
          fun hlt ↦ ⟨Λ.1.min' ⟨0, Λ.2⟩, Finset.min'_mem Λ.1 ⟨0, Λ.2⟩, by omega⟩⟩)
      (fun Λ ↦ by rw [potDiam_eq_max_add_neg_min Λ.2]; omega)

/-- Combined two-sided Ruelle bound: `(∑' n, rightTailVar (n+1)) + (∑' n, leftTailVar (n+1))` is
at most `2 * ∑' Λ ∋ 0, diam(Λ) * ‖Φ_Λ‖`. -/
theorem tsum_rightTailVar_add_tsum_leftTailVar_le
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) + (∑' n : ℕ, Φ.leftTailVar (n + 1 : ℤ)) ≤
      2 * ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 := by
  have hsR := summable_mul_potVar Φ hruelle (c := fun Λ ↦ (Λ.1.max' ⟨0, Λ.2⟩).toNat)
    fun Λ ↦ by rw [potDiam_eq_max_add_neg_min Λ.2]; omega
  have hsL := summable_mul_potVar Φ hruelle (c := fun Λ ↦ (-Λ.1.min' ⟨0, Λ.2⟩).toNat)
    fun Λ ↦ by rw [potDiam_eq_max_add_neg_min Λ.2]; omega
  rw [(tsum_rightTailVar_eq Φ hruelle).2, (tsum_leftTailVar_eq Φ hruelle).2,
    ← hsR.tsum_add hsL, ← tsum_mul_left]
  refine (hsR.add hsL).tsum_le_tsum (fun Λ ↦ ?_) (hruelle.mul_left 2)
  rw [← add_mul, ← Nat.cast_add, ← potDiam_eq_max_add_neg_min Λ.2]
  have h := mul_le_mul_of_nonneg_left (Φ.potVar_le_two_mul_potNorm Λ.1)
    (Nat.cast_nonneg (potDiam Λ.1))
  linarith

/-- Ruelle right-tail comparison with sharp general factor `2`. -/
theorem tsum_rightTailVar_le_two_mul_ruelle
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.rightTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) ≤
        2 * ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 :=
  ⟨(tsum_rightTailVar_eq Φ hruelle).1, by
    linarith [tsum_rightTailVar_add_tsum_leftTailVar_le Φ hruelle,
      show 0 ≤ ∑' n : ℕ, Φ.leftTailVar (n + 1 : ℤ) from
        tsum_nonneg fun n ↦ Φ.leftTailVar_nonneg (n + 1 : ℤ)]⟩

/-- Ruelle left-tail comparison with sharp general factor `2`. -/
theorem tsum_leftTailVar_le_two_mul_ruelle
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.leftTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.leftTailVar (n + 1 : ℤ)) ≤
        2 * ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 :=
  ⟨(tsum_leftTailVar_eq Φ hruelle).1, by
    linarith [tsum_rightTailVar_add_tsum_leftTailVar_le Φ hruelle,
      show 0 ≤ ∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ) from
        tsum_nonneg fun n ↦ Φ.rightTailVar_nonneg (n + 1 : ℤ)]⟩

/-- Ruelle comparison with exact factor `1` for reflection-invariant potentials. -/
theorem tsum_rightTailVar_le_ruelle_of_reflection (hrefl : Φ.IsReflectionInvariant)
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.rightTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) ≤
        ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 := by
  have h := tsum_rightTailVar_add_tsum_leftTailVar_le Φ hruelle
  simp_rw [Φ.leftTailVar_eq_rightTailVar_of_isReflectionInvariant hrefl] at h
  exact ⟨(tsum_rightTailVar_eq Φ hruelle).1, by linarith⟩

/-- Ruelle comparison with exact factor `1` for shift-invariant pair potentials. -/
theorem tsum_rightTailVar_le_ruelle_of_pair (hshift : Φ.IsShiftInvariant)
    (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0)
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    Summable (fun n : ℕ ↦ Φ.rightTailVar (n + 1 : ℤ)) ∧
      (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) ≤
        ∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 := by
  have h := tsum_rightTailVar_add_tsum_leftTailVar_le Φ hruelle
  simp_rw [Φ.leftTailVar_eq_rightTailVar_of_pair hshift hpair] at h
  exact ⟨(tsum_rightTailVar_eq Φ hruelle).1, by linarith⟩

end RuelleBounds

/-- Ruelle's condition `\eqref{eq:h2}` implies uniqueness and Bernoullicity of the Gibbs state for
a shift-invariant summable interaction potential (conditional on
`HulseGChainBernoulliHypothesis`). -/
theorem thm_bern2_of_ruelle {S : Type u} [Fintype S] [Nonempty S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (hHulse : HulseGChainBernoulliHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) :
    ∃ (μ : Measure (ℤ → S)) (_ : IsProbabilityMeasure μ),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      (∀ ν, (Specification.ofPotential Φ hsum).IsGibbsState ν → ν = μ) ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧ MeasureTheory.IsBernoulli (shift (1 : ℤ)) μ := by
  let a : ℕ → ℝ := fun n ↦ max (Φ.rightTailVar (n : ℤ)) (Φ.leftTailVar (n : ℤ))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ le_trans (Φ.rightTailVar_nonneg _) (le_max_left _ _)
  have ha_sum : Summable a := (summable_nat_add_iff 1).mp <|
    ((tsum_rightTailVar_le_two_mul_ruelle Φ hruelle).1.add
      (tsum_leftTailVar_le_two_mul_ruelle Φ hruelle).1).of_nonneg_of_le (fun n ↦ ha_nn (n + 1))
      fun n ↦ by
        dsimp only [a]; push_cast
        exact max_le (le_add_of_nonneg_right (Φ.leftTailVar_nonneg _))
          (le_add_of_nonneg_left (Φ.rightTailVar_nonneg _))
  refine thm_bern2_repaired hHulse Φ hsum hshift (β := 0) (by norm_num) ha_nn ha_sum
    fun n _ ↦ by simp [a]

private lemma min'_map_addLeft_ce (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    (Λ.map (Equiv.addLeft i).toEmbedding).min' hΛ.map = i + Λ.min' hΛ :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_map.mpr ⟨Λ.min' hΛ, Finset.min'_mem Λ hΛ, rfl⟩))
    (Finset.le_min' _ _ _ fun _ ha ↦ let ⟨b, hb, h⟩ := Finset.mem_map.mp ha
      h ▸ Int.add_le_add_left (Finset.min'_le Λ b hb) i)

private lemma max'_map_addLeft_ce (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    (Λ.map (Equiv.addLeft i).toEmbedding).max' hΛ.map = i + Λ.max' hΛ :=
  le_antisymm (Finset.max'_le _ _ _ fun _ ha ↦ let ⟨b, hb, h⟩ := Finset.mem_map.mp ha
      h ▸ Int.add_le_add_left (Finset.le_max' Λ b hb) i)
    (Finset.le_max' (Λ.map (Equiv.addLeft i).toEmbedding) (i + Λ.max' hΛ)
      (Finset.mem_map.mpr ⟨Λ.max' hΛ, Finset.max'_mem Λ hΛ, rfl⟩))

/-- Counterexample to the missing factor of `2` on line 1270 of `main.tex`: for a shift-invariant
finite-range 3-body potential `Φ` on `ℤ → Bool` supported on translates `{0, 1, 3} + k` with
`Φ.val ({0, 1, 3} + k) x = if x k then 1 else -1`, one has `∑' n, Φ.rightTailVar (n + 1) = 10`
while `∑' Λ ∋ 0, diam(Λ) * ‖Φ_Λ‖ = 9`. -/
theorem line1270_ruelle_bound_counterexample :
    ∃ (Φ : InteractionPotential ℤ Bool),
      Φ.IsSummablePotential ∧ Φ.IsShiftInvariant ∧
      Summable (fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) ∧
      (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) = 10 ∧
      (∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) = 9 ∧
      (∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) <
        ∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ) := by
  let B : Finset ℤ := {0, 1, 3}; have hB : B.Nonempty := ⟨0, by simp [B]⟩
  have hBmin : B.min' hB = 0 := le_antisymm (Finset.min'_le B 0 (by simp [B]))
    (Finset.le_min' B hB 0 fun _ hx ↦ by simp [B] at hx; omega)
  have hBmax : B.max' hB = 3 := le_antisymm
    (Finset.max'_le B hB 3 fun _ hx ↦ by simp [B] at hx; omega)
    (Finset.le_max' B 3 (by simp [B]))
  let tr : ℤ → Finset ℤ := fun d ↦ B.map (Equiv.addLeft d).toEmbedding
  let Φ : InteractionPotential ℤ Bool :=
    { val := fun Λ x ↦ if h : Λ.Nonempty then
        if Λ = tr (Λ.min' h) then (if x (Λ.min' h) then 1 else -1) else 0 else 0
      measurable := fun Λ ↦ by
        by_cases h : Λ.Nonempty
        · by_cases hEq : Λ = tr (Λ.min' h)
          · suffices Measurable[cylinderEvents (Λ : Set ℤ)]
                (fun x : ℤ → Bool ↦ if x (Λ.min' h) then (1 : ℝ) else -1) by
              convert this using 1; ext x; split_ifs <;> rfl
            exact (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
              (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (Finset.min'_mem Λ h))
          · convert measurable_const (a := (0 : ℝ)) using 1; ext x; split_ifs; rfl
        · convert measurable_const (a := (0 : ℝ)) using 1; ext x; split_ifs; rfl }
  have hval_tr : ∀ (d : ℤ) (x : ℤ → Bool), Φ.val (tr d) x = if x d then 1 else -1 := fun d x ↦ by
    have hne : (tr d).Nonempty := hB.map
    have hmin : (tr d).min' hne = d := by rw [min'_map_addLeft_ce d hB, hBmin, add_zero]
    simp only [Φ, hne, ↓reduceDIte, hmin, ↓reduceIte]
  have hval_zero : ∀ {Λ : Finset ℤ}, (∀ d : ℤ, Λ ≠ tr d) → ∀ x, Φ.val Λ x = 0 :=
    fun {Λ} hnot x ↦ by
      dsimp only [Φ]; by_cases h : Λ.Nonempty
      · simp only [h, ↓reduceDIte, ite_eq_right_iff]; exact fun hEq ↦ (hnot _ hEq).elim
      · simp only [h, ↓reduceDIte]
  have hcomp : ∀ i d : ℤ, tr (i + d) = (tr d).map (Equiv.addLeft i).toEmbedding := fun i d ↦ by
    ext k; simp only [tr, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft]
    exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨d + b, ⟨b, hb, rfl⟩, by omega⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, by omega⟩⟩
  have hshift : Φ.IsShiftInvariant := by
    rw [InteractionPotential.isShiftInvariant_iff]; intro i Λ x hΛ
    by_cases hEq : Λ = tr (Λ.min' hΛ)
    · rw [show Λ.map (Equiv.addLeft i).toEmbedding = tr (i + Λ.min' hΛ) by rw [hcomp, ← hEq],
        hval_tr]
      conv_rhs => rw [hEq, hval_tr]
      simp only [shift_apply]; rfl
    · have hnot1 : ∀ d : ℤ, Λ ≠ tr d := fun d hd ↦
        hEq ((show Λ.min' hΛ = d by subst hd; rw [min'_map_addLeft_ce d hB, hBmin, add_zero]).symm ▸
          hd)
      have hnot2 : ∀ d : ℤ, Λ.map (Equiv.addLeft i).toEmbedding ≠ tr d := fun d hd ↦
        hnot1 (d - i) <| by
          rw [show d = i + (d - i) by ring, hcomp] at hd; exact Finset.map_injective _ hd
      rw [hval_zero hnot2, hval_zero hnot1]
  have hnorm_tr : ∀ d : ℤ, Φ.potNorm (tr d) = 1 := fun d ↦ le_antisymm
    (Φ.potNorm_le_of_forall zero_le_one fun x ↦ by rw [hval_tr]; cases x d <;> norm_num)
    (by have h := Φ.abs_val_le_potNorm (tr d) (fun _ ↦ true); rw [hval_tr] at h; simpa using h)
  have hvar_tr : ∀ d : ℤ, Φ.potVar (tr d) = 2 := fun d ↦ le_antisymm
    (Φ.potVar_le_of_forall (by norm_num) fun x y ↦ by
      rw [hval_tr, hval_tr]; cases x d <;> cases y d <;> norm_num)
    (by have h := Φ.abs_sub_val_le_potVar (tr d) (fun _ ↦ true) (fun _ ↦ false)
        rw [hval_tr, hval_tr] at h; norm_num at h; exact h)
  have hzero_tr : ∀ {Λ : Finset ℤ}, (∀ d : ℤ, Λ ≠ tr d) → Φ.potNorm Λ = 0 ∧ Φ.potVar Λ = 0 :=
    fun hnot ↦ ⟨le_antisymm (Φ.potNorm_le_of_forall le_rfl fun x ↦ by rw [hval_zero hnot, abs_zero])
        (Φ.potNorm_nonneg _), le_antisymm (Φ.potVar_le_of_forall le_rfl fun x y ↦ by
        rw [hval_zero hnot, hval_zero hnot]; norm_num) (Φ.potVar_nonneg _)⟩
  have hsum : Φ.IsSummablePotential := by
    rw [InteractionPotential.isSummablePotential_iff]; intro a
    let S : Finset {Λ : Finset ℤ // a ∈ Λ} := B.attach.image fun b ↦
      ⟨tr (a - b.1), Finset.mem_map.mpr ⟨b.1, b.2, by dsimp; ring⟩⟩
    refine summable_of_ne_finset_zero (s := S) fun Λ hΛ ↦ (hzero_tr fun d hd ↦ ?_).1
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp (hd ▸ Λ.2)
    exact hΛ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _,
      Subtype.ext ((show d = a - b by dsimp at hab; omega) ▸ hd).symm⟩)
  let A0 : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} := ⟨tr 0, Finset.mem_map.mpr ⟨0, by simp [B], by simp⟩⟩
  let A1 : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} := ⟨tr (-1), Finset.mem_map.mpr ⟨1, by simp [B], by simp⟩⟩
  let A3 : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} := ⟨tr (-3), Finset.mem_map.mpr ⟨3, by simp [B], by simp⟩⟩
  let supp : Finset {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} := {A0, A1, A3}
  have hsupp_out : ∀ Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, Λ ∉ supp → ∀ d : ℤ, Λ.1 ≠ tr d := by
    intro Λ hΛ d hd; obtain ⟨b, hb, hdb⟩ := Finset.mem_map.mp (hd ▸ Λ.2)
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb; dsimp at hdb
    rcases hb with rfl | rfl | rfl
    · exact hΛ (by simp [supp, A0, Subtype.ext_iff, show d = 0 by omega, hd])
    · exact hΛ (by simp [supp, A1, Subtype.ext_iff, show d = -1 by omega, hd])
    · exact hΛ (by simp [supp, A3, Subtype.ext_iff, show d = -3 by omega, hd])
  have hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1 :=
    summable_of_ne_finset_zero (s := supp) fun Λ hΛ ↦ by
      rw [(hzero_tr (hsupp_out Λ hΛ)).1, mul_zero]
  have hne01 : A0 ≠ A1 := fun h ↦ by
    simpa [A0, A1, tr, B] using congrArg (fun x : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (3 : ℤ) ∈ x.1) h
  have hne03 : A0 ≠ A3 := fun h ↦ by
    simpa [A0, A3, tr, B] using congrArg (fun x : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (3 : ℤ) ∈ x.1) h
  have hne13 : A1 ≠ A3 := fun h ↦ by
    simpa [A1, A3, tr, B] using congrArg (fun x : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦ (2 : ℤ) ∈ x.1) h
  have hdiam_tr : ∀ d : ℤ, potDiam (tr d) = 3 := fun d ↦ by
    rw [potDiam_of_nonempty hB.map, max'_map_addLeft_ce d hB, min'_map_addLeft_ce d hB,
      hBmax, hBmin]; omega
  have hruelle_val :
      (∑' Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ}, (potDiam Λ.1 : ℝ) * Φ.potNorm Λ.1) = 9 := by
    rw [tsum_eq_sum (s := supp) fun Λ hΛ ↦ by rw [(hzero_tr (hsupp_out Λ hΛ)).1, mul_zero],
      Finset.sum_insert (by simp [hne01, hne03]), Finset.sum_insert (by simp [hne13]),
      Finset.sum_singleton]
    dsimp only [A0, A1, A3]; rw [hdiam_tr, hdiam_tr, hdiam_tr, hnorm_tr, hnorm_tr, hnorm_tr]
    norm_num
  have hright_val : (∑' n : ℕ, Φ.rightTailVar (n + 1 : ℤ)) = 10 := by
    have hmax_tr : ∀ (d : ℤ) (h : (tr d).Nonempty), (tr d).max' h = d + 3 := fun d _ ↦ by
      rw [max'_map_addLeft_ce d hB, hBmax]
    have hm0 : A0.1.max' ⟨0, A0.2⟩ = 3 := by simpa using hmax_tr 0 ⟨0, A0.2⟩
    have hm1 : A1.1.max' ⟨0, A1.2⟩ = 2 := by simpa using hmax_tr (-1) ⟨0, A1.2⟩
    have hm3 : A3.1.max' ⟨0, A3.2⟩ = 0 := by simpa using hmax_tr (-3) ⟨0, A3.2⟩
    rw [(tsum_rightTailVar_eq Φ hruelle).2,
      tsum_eq_sum (s := supp) fun Λ hΛ ↦ by rw [(hzero_tr (hsupp_out Λ hΛ)).2, mul_zero],
      Finset.sum_insert (by simp [hne01, hne03]), Finset.sum_insert (by simp [hne13]),
      Finset.sum_singleton, hm0, hm1, hm3]
    dsimp only [A0, A1, A3]; rw [hvar_tr, hvar_tr, hvar_tr]; norm_num
  exact ⟨Φ, hsum, hshift, hruelle, hright_val, hruelle_val, by linarith⟩

end RuelleComparison

/-! ### Section 6: Uniqueness of the shift-invariant Gibbs state without Bernoullicity -/

section SectionSix
variable {S : Type u} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Theorem 6.1 (`main.tex` lines 1352–1379, with the `i → n` index typo in
`\eqref{hyp4ai}` repaired): under `BergerConacheJohanssonObergHypothesis`, `\eqref{hyp2ai}`, and
`\eqref{hyp4ai}`, `V` admits a unique shift-invariant Gibbs state. -/
theorem thm_unique_invariant_gibbs (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) (seq : SpecSeq ℤ S)
    (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) (hfor : seq.IsFor V)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (h2ai : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (α - 1)) *
      ∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i) atTop ≤ ENNReal.ofReal K)
    (h4ai : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
      (posLog (specSeqLeftSup seq n)) ^ α) atTop < ENNReal.ofReal (K⁻¹ * Real.Gamma α)) :
    ∃ μ : Measure (ℤ → S),
      V.IsGibbsState μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), V.IsGibbsState ν → MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ := by
  obtain ⟨-, hg, hg_pos, hg_cont, hgibbs, hev⟩ :=
    lem_g_eventually_le V hpos hcont hshift seq hΛ hfor hα0 hα1 hK h2ai
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have htarget_pos : 0 < K⁻¹ * Real.Gamma α := mul_pos (inv_pos.mpr hK) hGamma_pos
  set ls := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
    (posLog (specSeqLeftSup seq n)) ^ α) atTop
  have hls_ne_top : ls ≠ ⊤ := (h4ai.trans ENNReal.ofReal_lt_top).ne
  have hls_lt : ls.toReal < K⁻¹ * Real.Gamma α := by
    simpa only [ENNReal.toReal_ofReal htarget_pos.le] using
      (ENNReal.toReal_lt_toReal hls_ne_top ENNReal.ofReal_ne_top).mpr h4ai
  let L : ℝ := (ls.toReal + K⁻¹ * Real.Gamma α) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith [ENNReal.toReal_nonneg (a := ls)]
  have hL_lt : L < K⁻¹ * Real.Gamma α := by dsimp only [L]; linarith
  have hls_lt_L : ls < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hls_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by dsimp only [L]; linarith)
  have hbase_lt : 2 * (Real.Gamma α)⁻¹ * K < 2 / L := (lt_div_iff₀ hL_pos).mpr <| by
    have h1 : (Real.Gamma α)⁻¹ * K * (K⁻¹ * Real.Gamma α) = 1 := by
      field_simp [hGamma_pos.ne', hK.ne']
    nlinarith [show (0 : ℝ) < (Real.Gamma α)⁻¹ * K by positivity]
  let C : ℝ := (2 * (Real.Gamma α)⁻¹ * K + 2 / L) / 2
  have hC_gt : 2 * (Real.Gamma α)⁻¹ * K < C := by dsimp only [C]; linarith
  have hC_pos : 0 < C := lt_trans (by positivity) hC_gt
  have hCL_lt : C * L < 2 := (lt_div_iff₀ hL_pos).mp (by dsimp only [C]; linarith)
  have hgc : Filter.limsup (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      Real.log (configRatioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) : ℝ) : EReal))
      atTop < (2 : EReal) := by
    refine (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le) ?_).trans_lt
      (EReal.coe_lt_coe_iff.mpr hCL_lt)
    filter_upwards [hev C hC_gt, Filter.eventually_lt_of_limsup_lt hls_lt_L] with n hn1 hn2
    rw [EReal.coe_le_coe_iff, ← ratioSup_eq_configRatioSup]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le hL_pos.le)).mp ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hC_pos.le]
    rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hg_pos hg_cont),
      posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hg_pos hg_cont)] at hn1
    calc ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            ENNReal.ofReal (Real.log (ratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit))
        ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            (ENNReal.ofReal C * (posLog (specSeqLeftSup seq n)) ^ α) :=
          mul_le_mul_of_nonneg_left hn1 zero_le
      _ = ENNReal.ofReal C *
            (ENNReal.ofReal (Real.sqrt (n : ℝ)) * (posLog (specSeqLeftSup seq n)) ^ α) := by ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal L := mul_le_mul_of_nonneg_left hn2.le zero_le
  obtain ⟨μ, hμ, huniq⟩ := bergerConacheJohanssonObergHypothesis_iff.mp hBCJO S V.gLimit
    hg hg_pos hg_cont hgc
  rw [isGMeasure_iff] at hμ
  exact ⟨μ, (hgibbs μ).mpr hμ.1, hμ.2,
    fun ν hν hmp ↦ huniq ν (isGMeasure_iff.mpr ⟨(hgibbs ν).mp hν, hmp⟩)⟩

/-- Section 6 potential criterion (`main.tex` lines 1388–1404, two-sided repaired). -/
theorem thm_unique_invariant_gibbs_potential (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (h2 : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        (1 - α) * Real.log (n : ℝ) + Real.log K)
    (h4 : Filter.limsup (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * (Φ.leftTailVar (n + 1 : ℤ)) ^ α : ℝ) : EReal)) atTop <
        ((K⁻¹ * Real.Gamma α : ℝ) : EReal)) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ := by
  have h2ai : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (α - 1)) *
      ∏ i ∈ Finset.range (n + 1), specSeqRightSup (SpecSeq.ofPotential Φ hsum) i) atTop ≤
      ENNReal.ofReal K := by
    refine limsup_hyp2b_of_eventually_prod_le (SpecSeq.ofPotential Φ hsum) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine (prod_specSeqRightSup_ofPotential_le Φ hsum hshift n).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Real.exp (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))
        ≤ Real.exp ((1 - α) * Real.log (n : ℝ) + Real.log K) := Real.exp_le_exp.mpr (h2 n hn)
      _ = K * (n : ℝ) ^ (1 - α) := by
          rw [Real.exp_add, Real.exp_log hK, mul_comm, Real.rpow_def_of_pos hnpos, mul_comm (1 - α)]
  have htarget_pos : 0 < K⁻¹ * Real.Gamma α :=
    mul_pos (inv_pos.mpr hK) (Real.Gamma_pos_of_pos hα0)
  obtain ⟨L, hL_gt, hL_lt⟩ := exists_between h4
  induction L using EReal.rec with
  | bot => exact absurd hL_gt (not_lt_of_ge bot_le)
  | top => exact absurd hL_lt (not_lt_of_ge le_top)
  | coe r =>
    refine thm_unique_invariant_gibbs hBCJO (Specification.ofPotential Φ hsum)
      (Specification.isPositive_ofPotential Φ hsum) (Specification.isContinuous_ofPotential Φ hsum)
      (Specification.isShiftInvariant_ofPotential Φ hsum hshift) (SpecSeq.ofPotential Φ hsum)
      (SpecSeq.ofPotential_Λ Φ hsum) (SpecSeq.ofPotential_isFor Φ hsum) hα0 hα1 hK h2ai ?_
    refine (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff htarget_pos).mpr
        (max_lt (EReal.coe_lt_coe_iff.mp hL_lt) htarget_pos))
    filter_upwards [Filter.eventually_lt_of_limsup_lt hL_gt] with n hn
    calc ENNReal.ofReal (Real.sqrt (n : ℝ)) *
            (posLog (specSeqLeftSup (SpecSeq.ofPotential Φ hsum) n)) ^ α
        ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) * (ENNReal.ofReal (Φ.leftTailVar (n + 1 : ℤ))) ^ α :=
          mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (posLog_specSeqLeftSup_ofPotential_le Φ hsum hshift n) hα0.le)
            zero_le
      _ = ENNReal.ofReal (Real.sqrt (n : ℝ) * (Φ.leftTailVar (n + 1 : ℤ)) ^ α) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (Φ.leftTailVar_nonneg _) hα0.le]
      _ ≤ ENNReal.ofReal (max r 0) :=
          ENNReal.ofReal_le_ofReal ((EReal.coe_lt_coe_iff.mp hn).le.trans (le_max_left r 0))

/-- Exact one-sided Section 6 potential criterion for reflection-invariant potentials. -/
theorem thm_unique_invariant_gibbs_potential_of_reflection
    (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hrefl : Φ.IsReflectionInvariant) {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (h2 : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        (1 - α) * Real.log (n : ℝ) + Real.log K)
    (h4 : Filter.limsup (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * (Φ.rightTailVar (n + 1 : ℤ)) ^ α : ℝ) : EReal)) atTop <
        ((K⁻¹ * Real.Gamma α : ℝ) : EReal)) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ :=
  thm_unique_invariant_gibbs_potential hBCJO Φ hsum hshift hα0 hα1 hK h2 <| by
    simpa only [Φ.leftTailVar_eq_rightTailVar_of_isReflectionInvariant hrefl] using h4

/-- Exact one-sided Section 6 potential criterion for shift-invariant pair potentials. -/
theorem thm_unique_invariant_gibbs_potential_of_pair
    (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (h2 : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        (1 - α) * Real.log (n : ℝ) + Real.log K)
    (h4 : Filter.limsup (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * (Φ.rightTailVar (n + 1 : ℤ)) ^ α : ℝ) : EReal)) atTop <
        ((K⁻¹ * Real.Gamma α : ℝ) : EReal)) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ :=
  thm_unique_invariant_gibbs_potential hBCJO Φ hsum hshift hα0 hα1 hK h2 <| by
    simpa only [Φ.leftTailVar_eq_rightTailVar_of_pair hshift hpair] using h4

/-- Section 6 borderline `1 / (2 n)` example (`main.tex` lines 1405–1411, two-sided repaired). -/
theorem thm_unique_invariant_gibbs_half_over_n (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hbd : ∀ n : ℕ, 1 ≤ n →
      max (Φ.rightTailVar (n : ℤ)) (Φ.leftTailVar (n : ℤ)) ≤ 1 / (2 * (n : ℝ))) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ := by
  let K : ℝ := Real.sqrt (2 * Real.exp 1)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine thm_unique_invariant_gibbs_potential hBCJO Φ hsum hshift
    (α := 1 / 2) (K := K) (by norm_num) (by norm_num) hK ?_ ?_
  · intro n hn
    have hlogK : Real.log K = (1 / 2) * (1 + Real.log 2) := by
      dsimp only [K]
      rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
        Real.log_exp]; ring
    have hsum_le : (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ)) ≤
        (1 / 2) * (1 + Real.log 2 + Real.log (n : ℝ)) := by
      calc (∑ i ∈ Finset.range (n + 1), Φ.rightTailVar (i + 1 : ℤ))
          ≤ ∑ i ∈ Finset.range (n + 1), (1 / (2 * ((i + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h := (le_max_left _ _).trans (hbd (i + 1) (Nat.succ_pos i))
              push_cast at h ⊢; exact h
        _ = (1 / 2) * ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (1 / 2) * (1 + Real.log 2 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_range_succ_le hn) (by norm_num)
    rw [hlogK]; linarith
  · refine (Filter.limsup_le_of_le (a := ((Real.sqrt (1 / 2) : ℝ) : EReal))
      (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le)
      (Filter.Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_)).trans_lt
      (EReal.coe_lt_coe_iff.mpr ?_)
    · rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (n : ℝ) * Real.sqrt (Φ.leftTailVar (n + 1 : ℤ))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 / (2 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
              have h := (le_max_right _ _).trans (hbd (n + 1) (Nat.succ_pos n))
              push_cast at h ⊢; exact h) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((n : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ)))) :=
            (Real.sqrt_mul (Nat.cast_nonneg n) _).symm
        _ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt <| by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            push_cast; linarith
    · rw [Real.Gamma_one_half_eq, inv_mul_eq_div, lt_div_iff₀ hK,
        show Real.sqrt (1 / 2) * K = Real.sqrt (Real.exp 1) by
          dsimp only [K]; rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring]
      exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le
        (Real.exp_one_lt_d9.trans (by linarith [Real.pi_gt_three]))

/-- Exact one-sided `1 / (2 n)` uniqueness corollary for reflection-invariant potentials. -/
theorem thm_unique_invariant_gibbs_half_over_n_of_reflection
    (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hrefl : Φ.IsReflectionInvariant)
    (hbd : ∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ 1 / (2 * (n : ℝ))) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ :=
  thm_unique_invariant_gibbs_half_over_n hBCJO Φ hsum hshift fun n hn ↦ by
    rw [Φ.leftTailVar_eq_rightTailVar_of_isReflectionInvariant hrefl, max_self]; exact hbd n hn

/-- Exact one-sided `1 / (2 n)` uniqueness corollary for shift-invariant pair potentials. -/
theorem thm_unique_invariant_gibbs_half_over_n_of_pair
    (hBCJO : BergerConacheJohanssonObergHypothesis.{u})
    (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential) (hshift : Φ.IsShiftInvariant)
    (hpair : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → Φ.val Λ = 0)
    (hbd : ∀ n : ℕ, 1 ≤ n → Φ.rightTailVar (n : ℤ) ≤ 1 / (2 * (n : ℝ))) :
    ∃ μ : Measure (ℤ → S),
      (Specification.ofPotential Φ hsum).IsGibbsState μ ∧
      MeasurePreserving (shift (1 : ℤ)) μ μ ∧
      ∀ ν : Measure (ℤ → S), (Specification.ofPotential Φ hsum).IsGibbsState ν →
        MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ :=
  thm_unique_invariant_gibbs_half_over_n hBCJO Φ hsum hshift fun n hn ↦ by
    rw [Φ.leftTailVar_eq_rightTailVar_of_pair hshift hpair, max_self]; exact hbd n hn
end SectionSix

/-- Remark on line 1412 of `main.tex`: the borderline `1 / (2 n)` decay does not satisfy the
lacunary hypothesis `\eqref{hyp4a}` at `α = 1 / 2` (every dyadic block sum is at least `1 / 4`). -/
theorem half_over_n_not_hyp4a :
    ¬ Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
      (1 / (2 * ((i : ℝ) + 1))) ^ (2 * (1 / 2 : ℝ))) atTop (𝓝 0) := by
  intro htend
  refine not_le_of_gt (by norm_num : (0 : ℝ) < 1 / 4) (ge_of_tendsto' htend (b := 1 / 4) fun n ↦ ?_)
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]; simp_rw [Real.rpow_one]
  have hcard : (Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1))).card = 2 ^ n + 1 := by
    rw [Nat.card_Icc, pow_succ]; omega
  have hsum : ∑ _i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)),
        (1 / (2 * (((2 ^ (n + 1) : ℕ) : ℝ) + 1))) ≤
      ∑ i ∈ Finset.Icc (2 ^ n : ℕ) (2 ^ (n + 1)), (1 / (2 * ((i : ℝ) + 1))) :=
    Finset.sum_le_sum fun i hi ↦ one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hi).2)
        (by norm_num))
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  refine le_trans ?_ hsum
  rw [mul_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
  push_cast; rw [pow_succ]; linarith

end Papers.arxiv_2504_15750
