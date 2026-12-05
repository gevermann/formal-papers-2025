module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2507_17697.LinearModelTotalVariation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Borel-Measurable Fixed-Point / KL-Minimizer Selectors and Simulation Witness

This module constructs Borel-measurable Variational Laplace fixed-point selectors and exact
mean-field Gaussian KL-minimizer selectors on the canonical i.i.d. infinite-product Gaussian space
`ℕ → ℝ`, establishing non-vacuity and simultaneous realization of all consistency, asymptotic
efficiency, and total variation convergence conclusions in Janis Keck, *Frequentist Asymptotics of
Variational Laplace* (`arXiv:2507.17697`):

1. **Measurable parametric argmax selection**: Borel measurability of the leftmost maximizer
   `boxArgMax` over a continuously varying compact interval `[a z, b z]`.
2. **Measurable VL and exact VI selectors**: explicit Borel-measurable sequences
   `fp, vi : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ` solving `IsLinearVLFixedPoint` (`n ≥ 1`) and globally
   minimizing `klDiv` to `linearPosterior` over all mean-field product Gaussians.
3. **Intended-domain and simulation witnesses**: simultaneous verification of consistency
   (`prop3`), asymptotic efficiency (`prop:asymptoticefficiency`), and total variation
   convergence on `Measure.infinitePi` for general parameters and at the
   paper's simulation model `(a = 3, θ₀ = 2, λ₀ = 2, m_θ = m_λ = s_θ = s_λ = 1)`.

## Main declarations

* `Papers.arxiv_2507_17697.exists_measurable_linearVLFixedPoint`: Borel-measurable sequence of
  Variational Laplace fixed points.
* `Papers.arxiv_2507_17697.exists_measurable_linearExactGaussianMinimizer`: Borel-measurable
  sequence of global mean-field Gaussian KL-minimizers.
* `Papers.arxiv_2507_17697.linear_model_full_asymptotics_witness`: general intended-domain
  non-vacuity witness on `Measure.infinitePi`.
* `Papers.arxiv_2507_17697.linear_simulation_model_witness`: simulation-model witness at
  `(a = 3, θ₀ = 2, λ₀ = 2, m = 1, s = 1)`.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):
* `\label{prop3}` (L931–933), `\label{prop:asymptoticefficiency}` (L937–940), and
  `\label{variationconvergence}` (L961–969): `exists_measurable_linearVLFixedPoint`,
  `exists_measurable_linearExactGaussianMinimizer`, `linear_model_full_asymptotics_witness`.
* Simulation setup (L1089): `linear_simulation_model_witness`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Borel-Measurable Selectors and Simulation Witness (`a=3, θ₀=2, λ₀=2, m=1, s=1`) -/

section MeasurableSelectorsAndWitness

section MeasurableBoxArgMax

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

private noncomputable def boxMax (a b : Z → ℝ) (g : Z → ℝ → ℝ) (z : Z) : ℝ :=
  sSup ((g z) '' Set.Icc (a z) (b z))

private noncomputable def boxArgMax (a b : Z → ℝ) (g : Z → ℝ → ℝ) (z : Z) : ℝ :=
  sInf { t : ℝ | t ∈ Set.Icc (a z) (b z) ∧ g z t = boxMax a b g z }

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
private lemma continuous_boxMax {a b : Z → ℝ} {g : Z → ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ z, a z ≤ b z)
    (hg : Continuous (Function.uncurry g)) : Continuous (boxMax a b g) := by
  let h : Z → ℝ → ℝ := fun z s ↦ g z ((1 - s) * a z + s * b z)
  have hh_cont : Continuous (Function.uncurry h) :=
    hg.comp (continuous_fst.prodMk
      (((continuous_const.sub continuous_snd).mul (ha.comp continuous_fst)).add
        (continuous_snd.mul (hb.comp continuous_fst))))
  have himg (z : Z) : (g z) '' Set.Icc (a z) (b z) = (h z) '' Set.Icc (0 : ℝ) 1 := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases heq : a z = b z
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        dsimp [h]; rw [sub_zero, one_mul, zero_mul, add_zero]; congr 1; linarith [ht.1, ht.2]
      · have hlt : a z < b z := lt_of_le_of_ne (hab z) heq
        refine ⟨(t - a z) / (b z - a z),
          ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le,
            (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 _)⟩, ?_⟩
        dsimp [h]; congr 1; field_simp [(sub_pos.mpr hlt).ne']; ring
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(1 - s) * a z + s * b z, ⟨by nlinarith [hs.1, hs.2, hab z],
        by nlinarith [hs.1, hs.2, hab z]⟩, rfl⟩
  have heq : boxMax a b g = fun z ↦ sSup (h z '' Set.Icc (0 : ℝ) 1) :=
    funext fun z ↦ by rw [boxMax, himg z]
  rw [heq]; exact isCompact_Icc.continuous_sSup hh_cont

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
private lemma boxArgMax_mem_and_spec {a b : Z → ℝ} {g : Z → ℝ → ℝ}
    (hab : ∀ z, a z ≤ b z) (hg : Continuous (Function.uncurry g)) (z : Z) :
    boxArgMax a b g z ∈ Set.Icc (a z) (b z) ∧ g z (boxArgMax a b g z) = boxMax a b g z := by
  have hg_z : Continuous (g z) := hg.comp (continuous_const.prodMk continuous_id)
  let S : Set ℝ := { t : ℝ | t ∈ Set.Icc (a z) (b z) ∧ g z t = boxMax a b g z }
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a z, le_rfl, hab z⟩ hg_z.continuousOn
    refine ⟨t, ht, le_antisymm (le_csSup (isCompact_Icc.image hg_z).bddAbove ⟨t, ht, rfl⟩)
      (csSup_le (Set.Nonempty.image _ ⟨a z, le_rfl, hab z⟩) ?_)⟩
    rintro _ ⟨t', ht', rfl⟩
    exact hmax ht'
  exact (isClosed_Icc.inter (isClosed_eq hg_z continuous_const)).csInf_mem hS_ne
    ⟨a z, fun _ hx ↦ hx.1.1⟩

private lemma measurable_boxArgMax {a b : Z → ℝ} {g : Z → ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ z, a z ≤ b z)
    (hg : Continuous (Function.uncurry g)) : Measurable (boxArgMax a b g) := by
  have hG_m : Measurable (boxMax a b g) := (continuous_boxMax ha hb hab hg).measurable
  have hq_m (q : ℝ) : Measurable (fun z ↦ g z q) :=
    (hg.comp (continuous_id.prodMk continuous_const)).measurable
  refine measurable_of_Iic fun c ↦ ?_
  have hset : boxArgMax a b g ⁻¹' Set.Iic c =
      {z | b z ≤ c} ∪ ({z | a z = c} ∩ {z | g z c = boxMax a b g z}) ∪
        ({z | a z < c} ∩ {z | c < b z} ∩
          ⋂ k : ℕ, ⋃ q : ℚ, {z | a z ≤ (q : ℝ)} ∩ {z | (q : ℝ) ≤ c} ∩
            {z | boxMax a b g z - ((k : ℝ) + 1)⁻¹ < g z (q : ℝ)}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    have hspec := boxArgMax_mem_and_spec hab hg z
    constructor
    · intro hle
      by_cases hbc : b z ≤ c
      · exact Or.inl (Or.inl hbc)
      · have hc_lt_b : c < b z := not_le.mp hbc
        rcases eq_or_lt_of_le (hspec.1.1.trans hle) with hac | hac
        · exact Or.inl (Or.inr ⟨hac, by
            rw [← hac]; exact (le_antisymm (hac ▸ hle) hspec.1.1) ▸ hspec.2⟩)
        · refine Or.inr ⟨⟨hac, hc_lt_b⟩, fun k ↦ ?_⟩
          have hg_z : Continuous (g z) := hg.comp (continuous_const.prodMk continuous_id)
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp
            (hg_z.continuousAt (x := boxArgMax a b g z)) ((k : ℝ) + 1)⁻¹ (by positivity)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (a z) (boxArgMax a b g z - δ) <
              min c (boxArgMax a b g z + δ) by
            simp only [lt_min_iff, max_lt_iff]
            exact ⟨⟨hac, by linarith⟩, ⟨by linarith [hspec.1.1], by linarith⟩⟩)
          have hq_val := hball (x := (q : ℝ)) (by
            simpa [Real.dist_eq] using abs_lt.mpr
              ⟨by linarith [(max_lt_iff.mp hq1).2], by linarith [(lt_min_iff.mp hq2).2]⟩)
          rw [Real.dist_eq, hspec.2, abs_lt] at hq_val
          exact ⟨q, ⟨(max_lt_iff.mp hq1).1.le, (lt_min_iff.mp hq2).1.le⟩,
            by linarith [hq_val.1]⟩
    · rintro ((hbc | ⟨hac, heq⟩) | ⟨⟨hac, hcb⟩, hrat⟩)
      · exact hspec.1.2.trans hbc
      · exact csInf_le ⟨a z, fun _ hx ↦ hx.1.1⟩ ⟨⟨hac.le, hac ▸ hab z⟩, heq⟩
      · have hg_z : Continuous (g z) := hg.comp (continuous_const.prodMk continuous_id)
        obtain ⟨t₀, ht₀, hmax₀⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨a z, le_rfl, hac.le⟩ hg_z.continuousOn
        choose q hq_bounds hq_gt using hrat
        have hgt_seq : ∀ k : ℕ, boxMax a b g z - ((k : ℝ) + 1)⁻¹ ≤ g z t₀ := fun k ↦
          (hq_gt k).le.trans (hmax₀ (hq_bounds k))
        have htend : Tendsto (fun k : ℕ ↦ boxMax a b g z - ((k : ℝ) + 1)⁻¹) atTop
            (𝓝 (boxMax a b g z)) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have ht₀_big : t₀ ∈ Set.Icc (a z) (b z) := ⟨ht₀.1, ht₀.2.trans hcb.le⟩
        have hle_t₀ : boxMax a b g z ≤ g z t₀ :=
          le_of_tendsto htend (Eventually.of_forall hgt_seq)
        exact (show boxArgMax a b g z ≤ t₀ from
          csInf_le ⟨a z, fun _ hx ↦ hx.1.1⟩ ⟨ht₀_big, le_antisymm
            (le_csSup (isCompact_Icc.image hg_z).bddAbove ⟨t₀, ht₀_big, rfl⟩) hle_t₀⟩).trans
              ht₀.2
  rw [hset]
  refine ((measurableSet_le hb.measurable measurable_const).union
    ((measurableSet_eq_fun ha.measurable measurable_const).inter
      (measurableSet_eq_fun (hq_m c) hG_m))).union ?_
  refine ((measurableSet_lt ha.measurable measurable_const).inter
    (measurableSet_lt measurable_const hb.measurable)).inter ?_
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦
    ((measurableSet_le ha.measurable measurable_const).inter
      (measurableSet_le measurable_const measurable_const)).inter
      (measurableSet_lt (hG_m.sub measurable_const) (hq_m (q : ℝ)))

end MeasurableBoxArgMax

private noncomputable def vlYbar (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, ω i) / (n : ℝ)
private noncomputable def vlMuTheta (a m_θ s_θ : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  (a * vlYbar n ω + u * m_θ / ((n : ℝ) * s_θ ^ 2)) / (a ^ 2 + u / ((n : ℝ) * s_θ ^ 2))
private noncomputable def vlSumSq (a m_θ s_θ : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (ω i - a * vlMuTheta a m_θ s_θ n ω u) ^ 2
private noncomputable def vlB (a m_θ s_θ s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  vlSumSq a m_θ s_θ n ω u * s_lam ^ 2 - u * (2 + s_lam ^ 2)
private noncomputable def vlXv (a m_θ s_θ s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  (-vlB a m_θ s_θ s_lam n ω u +
    Real.sqrt (vlB a m_θ s_θ s_lam n ω u ^ 2 +
      8 * u * vlSumSq a m_θ s_θ n ω u * s_lam ^ 2)) / 4
private noncomputable def vlMuL (a m_θ s_θ s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.log (vlXv a m_θ s_θ s_lam n ω u)
private noncomputable def vlSigmaTheta (a m_θ s_θ s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  linearUpdateSigmaTheta a s_θ n (vlMuL a m_θ s_θ s_lam n ω u)
private noncomputable def vlArg (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  (n : ℝ) * (s_lam ^ 2 / 2) *
    (vlSumSq a m_θ s_θ n ω u / (n : ℝ) + a ^ 2 * vlSigmaTheta a m_θ s_θ s_lam n ω u) *
    Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
private noncomputable def vlPhi (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) (u : ℝ) : ℝ :=
  vlMuL a m_θ s_θ s_lam n ω u -
    linearUpdateMuLambda a m_lam s_lam n (fun i ↦ ω i)
      (vlMuTheta a m_θ s_θ n ω u) (vlSigmaTheta a m_θ s_θ s_lam n ω u)

/-- **Existence of a Borel-measurable sequence of Variational Laplace fixed points**:
for any `a ≠ 0`, `m_θ`, `0 < s_θ`, `m_lam`, `0 < s_lam`, there exists `fp : ℕ → (ℕ → ℝ) →
ℝ × ℝ × ℝ × ℝ` with `Measurable (fp n)` for every `n` such that `fp n ω` satisfies
`IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (fp n ω)` for all `n ≥ 1` and `ω`.
-/
theorem exists_measurable_linearVLFixedPoint {a : ℝ} (ha : a ≠ 0) (m_θ : ℝ) {s_θ : ℝ}
    (hs_θ : 0 < s_θ) (m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam) :
    ∃ fp : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      (∀ n, Measurable (fp n)) ∧
      (∀ n, 1 ≤ n → ∀ ω : ℕ → ℝ,
        IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (fp n ω)) := by
  have h1 (n : ℕ) (hn : 1 ≤ n) : ∃ fp_n : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      Measurable fp_n ∧
      ∀ ω, IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (fp_n ω) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let ybar := vlYbar n
    let c_shift : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) - m_lam
    let u_lo : ℝ := Real.exp (-c_shift) / (1 + s_lam ^ 2 / 2)
    have hu_lo_pos : 0 < u_lo := by positivity
    let μθ := vlMuTheta a m_θ s_θ n
    let S := vlSumSq a m_θ s_θ n
    let b := vlB a m_θ s_θ s_lam n
    let xv := vlXv a m_θ s_θ s_lam n
    let μL := vlMuL a m_θ s_θ s_lam n
    let σθ := vlSigmaTheta a m_θ s_θ s_lam n
    let σL : (ℕ → ℝ) → ℝ → ℝ := fun ω u ↦
      linearUpdateSigmaLambda a s_lam n (fun i ↦ ω i) (μθ ω u) (μL ω u)
    let arg := vlArg a m_θ s_θ m_lam s_lam n
    let Φ := vlPhi a m_θ s_θ m_lam s_lam n
    let B_θ : (ℕ → ℝ) → ℝ := fun ω ↦ |ybar ω / a| + |m_θ|
    let S_max : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, (|ω i| + |a| * B_θ ω) ^ 2
    let A_max : (ℕ → ℝ) → ℝ := fun ω ↦
      (n : ℝ) * (s_lam ^ 2 / 2) * (S_max ω / (n : ℝ) + a ^ 2 * s_θ ^ 2) * Real.exp c_shift
    let u_hi : (ℕ → ℝ) → ℝ := fun ω ↦ max u_lo (Real.exp (A_max ω - c_shift))
    have hS_nn (ω : ℕ → ℝ) (u : ℝ) : 0 ≤ S ω u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have harg_nn (ω' : ℕ → ℝ) (u' : ℝ) : 0 ≤ arg ω' u' := by
      have := hS_nn ω' u'
      have hσ_nn : 0 ≤ σθ ω' u' := (linearUpdateSigmaTheta_pos a hs_θ.ne' n (μL ω' u')).le
      change 0 ≤ (n : ℝ) * (s_lam ^ 2 / 2) *
        (S ω' u' / (n : ℝ) + a ^ 2 * σθ ω' u') * Real.exp c_shift
      positivity
    have hxv_gt : ∀ ω u, u_lo ≤ u → u < xv ω u := by
      intro ω u hu
      have hu_pos : 0 < u := hu_lo_pos.trans_le hu
      set d : ℝ := b ω u ^ 2 + 8 * u * S ω u * s_lam ^ 2
      have hS_pos := hS_nn ω u
      have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
      have hdiff : d - (4 * u + b ω u) ^ 2 = 8 * u ^ 2 * s_lam ^ 2 := by
        dsimp [d, b, vlB]; ring
      have : 4 * u + b ω u < Real.sqrt d := by
        by_cases hs : 0 ≤ 4 * u + b ω u
        · have hlt : (4 * u + b ω u) ^ 2 < Real.sqrt d ^ 2 := by
            rw [hsq]; nlinarith [sq_pos_of_pos hu_pos, sq_pos_of_pos hs_lam]
          nlinarith [Real.sqrt_nonneg d, hlt]
        · linarith [Real.sqrt_nonneg d]
      dsimp [xv, vlXv]; linarith
    have hybar_c : Continuous ybar :=
      show Continuous fun ω : ℕ → ℝ ↦ (∑ i ∈ Finset.range n, ω i) / (n : ℝ) from
        (continuous_finsetSum _ fun i _ ↦ continuous_apply i).div_const _
    have hu_hi_c : Continuous u_hi := by
      have hBθ : Continuous B_θ := ((hybar_c.div_const _).abs).add continuous_const
      have hSm : Continuous S_max := continuous_finsetSum _ fun i _ ↦
        (((continuous_apply i).abs.add (continuous_const.mul hBθ)).pow 2)
      have hAm : Continuous A_max :=
        (continuous_const.mul ((hSm.div_const _).add continuous_const)).mul continuous_const
      exact continuous_const.max (Real.continuous_exp.comp (hAm.sub continuous_const))
    let u_clamp : (ℕ → ℝ) × ℝ → ℝ := fun p ↦ max u_lo p.2
    have huc_c : Continuous u_clamp := continuous_const.max continuous_snd
    have hμθ_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ μθ p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦
          (a * ybar p.1 + u_clamp p * m_θ / ((n : ℝ) * s_θ ^ 2)) /
            (a ^ 2 + u_clamp p / ((n : ℝ) * s_θ ^ 2)) from
        ((continuous_const.mul (hybar_c.comp continuous_fst)).add
          ((huc_c.mul continuous_const).div_const _)).div
          (continuous_const.add (huc_c.div_const _)) fun p ↦ by
            have : 0 ≤ u_clamp p := hu_lo_pos.le.trans (le_max_left _ _)
            exact (by positivity : 0 < a ^ 2 + u_clamp p / ((n : ℝ) * s_θ ^ 2)).ne'
    have hS_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ S p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦
          ∑ i ∈ Finset.range n, (p.1 i - a * μθ p.1 (u_clamp p)) ^ 2 from
        continuous_finsetSum _ fun i _ ↦
          (((continuous_apply i).comp continuous_fst).sub (continuous_const.mul hμθ_c)).pow 2
    have hb_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ b p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦
          S p.1 (u_clamp p) * s_lam ^ 2 - u_clamp p * (2 + s_lam ^ 2) from
        (hS_c.mul continuous_const).sub (huc_c.mul continuous_const)
    have hxv_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ xv p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦ (-b p.1 (u_clamp p) +
          Real.sqrt (b p.1 (u_clamp p) ^ 2 +
            8 * u_clamp p * S p.1 (u_clamp p) * s_lam ^ 2)) / 4 from
        (hb_c.neg.add ((hb_c.pow 2).add
          (((continuous_const.mul huc_c).mul hS_c).mul continuous_const)).sqrt).div_const 4
    have hμL_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ μL p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦ Real.log (xv p.1 (u_clamp p)) from
        hxv_c.log fun p ↦ ((hu_lo_pos.trans_le (le_max_left _ _)).trans
          (hxv_gt p.1 (u_clamp p) (le_max_left _ _))).ne'
    have hσθ_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ σθ p.1 (u_clamp p)) := by
      have hexp := Real.continuous_exp.comp hμL_c
      rw [show (fun p : (ℕ → ℝ) × ℝ ↦ σθ p.1 (u_clamp p)) = fun p ↦
          Real.exp (μL p.1 (u_clamp p)) * s_θ ^ 2 /
            (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μL p.1 (u_clamp p))) from
        funext fun p ↦ linearUpdateSigmaTheta_def a s_θ n (μL p.1 (u_clamp p))]
      exact (hexp.mul continuous_const).div (continuous_const.add hexp) fun p ↦
        (by positivity : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μL p.1 (u_clamp p))).ne'
    have harg_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ arg p.1 (u_clamp p)) :=
      show Continuous fun p : (ℕ → ℝ) × ℝ ↦ (n : ℝ) * (s_lam ^ 2 / 2) *
          (S p.1 (u_clamp p) / (n : ℝ) + a ^ 2 * σθ p.1 (u_clamp p)) * Real.exp c_shift from
        (continuous_const.mul ((hS_c.div_const _).add (continuous_const.mul hσθ_c))).mul
          continuous_const
    have hΦ_c : Continuous (fun p : (ℕ → ℝ) × ℝ ↦ Φ p.1 (u_clamp p)) := by
      rw [show (fun p : (ℕ → ℝ) × ℝ ↦ Φ p.1 (u_clamp p)) = fun p ↦
          μL p.1 (u_clamp p) - (Real.lambertW (arg p.1 (u_clamp p)) - c_shift) from
        funext fun p ↦ by
          dsimp [Φ, vlPhi, arg, vlArg, c_shift]; rw [linearUpdateMuLambda_def]; rfl]
      refine hμL_c.sub ((Real.continuousOn_lambertW.comp_continuous harg_c fun p ↦ ?_).sub
        continuous_const)
      change -Real.exp (-1) ≤ arg p.1 (u_clamp p)
      linarith [harg_nn p.1 (u_clamp p), Real.exp_pos (-1 : ℝ)]
    let g : (ℕ → ℝ) → ℝ → ℝ := fun ω u ↦ -|Φ ω (max u_lo u)|
    have hg_c : Continuous (Function.uncurry g) := hΦ_c.abs.neg
    have hle_hi (ω : ℕ → ℝ) : u_lo ≤ u_hi ω := le_max_left _ _
    let u_star : (ℕ → ℝ) → ℝ := boxArgMax (fun _ ↦ u_lo) u_hi g
    have hu_meas : Measurable u_star := measurable_boxArgMax continuous_const hu_hi_c hle_hi hg_c
    have hmax_zero (ω : ℕ → ℝ) : boxMax (fun _ ↦ u_lo) u_hi g ω = 0 := by
      have hΦ_lo : Φ ω u_lo ≤ 0 := by
        have hxv_le : xv ω u_lo ≤ u_lo * (1 + s_lam ^ 2 / 2) := by
          set R : ℝ := S ω u_lo * s_lam ^ 2 + u_lo * (2 + s_lam ^ 2)
          set d : ℝ := b ω u_lo ^ 2 + 8 * u_lo * S ω u_lo * s_lam ^ 2
          have hS0 := hS_nn ω u_lo
          have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
          have hR_nn : 0 ≤ R := by dsimp [R]; positivity
          have : R ^ 2 - d = 4 * u_lo * S ω u_lo * s_lam ^ 4 := by
            dsimp [R, d, b, vlB]; ring
          have hd_le_R : Real.sqrt d ^ 2 ≤ R ^ 2 := by
            rw [hsq]
            nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * u_lo) hS0)
              (by positivity : 0 ≤ s_lam ^ 4)]
          have : Real.sqrt d ≤ R := by nlinarith [Real.sqrt_nonneg d]
          have : R - b ω u_lo = 2 * u_lo * (2 + s_lam ^ 2) := by dsimp [R, b, vlB]; ring
          dsimp [xv, vlXv]; linarith
        have h1 : xv ω u_lo ≤ Real.exp (-c_shift) := by
          have : u_lo * (1 + s_lam ^ 2 / 2) = Real.exp (-c_shift) :=
            div_mul_cancel₀ _ (by positivity)
          linarith
        have hlog : μL ω u_lo ≤ -c_shift :=
          (Real.log_le_log (hu_lo_pos.trans (hxv_gt ω u_lo le_rfl)) h1).trans_eq (Real.log_exp _)
        have hW := Real.lambertW_nonneg (harg_nn ω u_lo)
        dsimp [Φ, vlPhi]; rw [linearUpdateMuLambda_def]
        change μL ω u_lo - (Real.lambertW (arg ω u_lo) - c_shift) ≤ 0; linarith
      have hΦ_hi : 0 ≤ Φ ω (u_hi ω) := by
        have hμθ_bd : |μθ ω (u_hi ω)| ≤ B_θ ω := by
          have hu_hi_pos := hu_lo_pos.trans_le (hle_hi ω)
          rw [show μθ ω (u_hi ω) =
              (a ^ 2 * (ybar ω / a) + (u_hi ω / ((n : ℝ) * s_θ ^ 2)) * m_θ) /
                (a ^ 2 + u_hi ω / ((n : ℝ) * s_θ ^ 2)) by
            dsimp [μθ, vlMuTheta, ybar]; field_simp [ha, hn_pos.ne', hs_θ.ne']]
          have hA : 0 < a ^ 2 := sq_pos_of_ne_zero ha
          have hB : 0 ≤ u_hi ω / ((n : ℝ) * s_θ ^ 2) := by positivity
          have hden_pos : 0 < a ^ 2 + u_hi ω / ((n : ℝ) * s_θ ^ 2) :=
            add_pos_of_pos_of_nonneg hA hB
          rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
          calc |a ^ 2 * (ybar ω / a) + (u_hi ω / ((n : ℝ) * s_θ ^ 2)) * m_θ|
              ≤ |a ^ 2 * (ybar ω / a)| + |(u_hi ω / ((n : ℝ) * s_θ ^ 2)) * m_θ| :=
                abs_add_le _ _
            _ = a ^ 2 * |ybar ω / a| + (u_hi ω / ((n : ℝ) * s_θ ^ 2)) * |m_θ| := by
                rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_nonneg hB]
            _ ≤ (|ybar ω / a| + |m_θ|) * (a ^ 2 + u_hi ω / ((n : ℝ) * s_θ ^ 2)) := by
                nlinarith [abs_nonneg (ybar ω / a), abs_nonneg m_θ]
        have hS_le : S ω (u_hi ω) ≤ S_max ω := Finset.sum_le_sum fun i _ ↦ by
          have habs : |ω i - a * μθ ω (u_hi ω)| ≤ |ω i| + |a| * B_θ ω :=
            (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        have harg_le : arg ω (u_hi ω) ≤ A_max ω := by
          have hσ := linearUpdateSigmaTheta_le a s_θ n (μL ω (u_hi ω))
          dsimp [arg, vlArg, A_max]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (div_le_div_of_nonneg_right hS_le hn_pos.le)
              (mul_le_mul_of_nonneg_left hσ (sq_nonneg a))) (by positivity))
            (Real.exp_pos _).le
        have hW := (Real.lambertW_le_self (harg_nn ω (u_hi ω))).trans harg_le
        have hlog : A_max ω - c_shift ≤ μL ω (u_hi ω) := (Real.log_exp _).symm.trans_le <|
          (Real.log_le_log (Real.exp_pos _) (le_max_right _ _)).trans
            (Real.log_le_log (hu_lo_pos.trans_le (hle_hi ω))
              (hxv_gt ω (u_hi ω) (hle_hi ω)).le)
        dsimp [Φ, vlPhi]; rw [linearUpdateMuLambda_def]
        change 0 ≤ μL ω (u_hi ω) - (Real.lambertW (arg ω (u_hi ω)) - c_shift); linarith
      have hΦ_lo' : (fun u ↦ Φ ω (u_clamp (ω, u))) u_lo ≤ 0 := by
        change Φ ω (max u_lo u_lo) ≤ 0; rw [max_self]; exact hΦ_lo
      have hΦ_hi' : 0 ≤ (fun u ↦ Φ ω (u_clamp (ω, u))) (u_hi ω) := by
        change 0 ≤ Φ ω (max u_lo (u_hi ω)); rw [max_eq_right (hle_hi ω)]; exact hΦ_hi
      obtain ⟨u₀, hu₀, hΦ₀⟩ := intermediate_value_Icc (hle_hi ω)
        (hΦ_c.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hΦ_lo', hΦ_hi'⟩
      have hΦ₀' : Φ ω (max u_lo u₀) = 0 := hΦ₀
      have hg_ω : Continuous (g ω) := by
        rw [show g ω = fun u ↦ -|Φ ω (u_clamp (ω, u))| from rfl]
        exact (hΦ_c.comp (continuous_const.prodMk continuous_id)).abs.neg
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨u_lo, le_rfl, hle_hi ω⟩)
          (by rintro _ ⟨u, _, rfl⟩; dsimp [g]; linarith [abs_nonneg (Φ ω (max u_lo u))]))
        (le_csSup (isCompact_Icc.image hg_ω).bddAbove
          ⟨u₀, hu₀, by dsimp [g]; rw [hΦ₀', abs_zero, neg_zero]⟩)
    let fp_n : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ := fun ω ↦
      (μθ ω (u_clamp (ω, u_star ω)), σθ ω (u_clamp (ω, u_star ω)),
        μL ω (u_clamp (ω, u_star ω)), σL ω (u_clamp (ω, u_star ω)))
    refine ⟨fp_n, ?_, fun ω ↦ ?_⟩
    · have hpair_m : Measurable (fun ω : ℕ → ℝ ↦ (ω, u_star ω)) := measurable_id.prodMk hu_meas
      have h1_m := hμθ_c.measurable.comp hpair_m
      have h2_m := hσθ_c.measurable.comp hpair_m
      have h3_m := hμL_c.measurable.comp hpair_m
      have h4_m : Measurable (fun ω : ℕ → ℝ ↦ σL ω (u_clamp (ω, u_star ω))) := by
        rw [show (fun ω : ℕ → ℝ ↦ σL ω (u_clamp (ω, u_star ω))) = fun ω ↦
            2 * Real.exp (μL ω (u_clamp (ω, u_star ω))) * s_lam ^ 2 /
              ((∑ i ∈ Finset.range n, (ω i - a * μθ ω (u_clamp (ω, u_star ω))) ^ 2) *
                s_lam ^ 2 + 2 * Real.exp (μL ω (u_clamp (ω, u_star ω)))) from
          funext fun ω ↦ by dsimp [σL]; rw [linearUpdateSigmaLambda_def]]
        exact ((measurable_const.mul h3_m.exp).mul measurable_const).div
          (((Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).sub (measurable_const.mul h1_m)).pow_const 2).mul
              measurable_const).add (measurable_const.mul h3_m.exp))
      exact h1_m.prodMk (h2_m.prodMk (h3_m.prodMk h4_m))
    · have hspec := boxArgMax_mem_and_spec hle_hi hg_c ω
      have huc_eq : u_clamp (ω, u_star ω) = u_star ω := max_eq_right hspec.1.1
      have hΦ_zero : Φ ω (u_star ω) = 0 := by
        have h := hspec.2; rw [hmax_zero ω] at h
        change -|Φ ω (max u_lo (u_star ω))| = 0 at h
        rw [max_eq_right hspec.1.1] at h
        exact abs_eq_zero.mp (neg_eq_zero.mp h)
      have hxv_pos : 0 < xv ω (u_star ω) :=
        (hu_lo_pos.trans_le hspec.1.1).trans (hxv_gt ω (u_star ω) hspec.1.1)
      have hexp_eq : Real.exp (μL ω (u_star ω)) = xv ω (u_star ω) := Real.exp_log hxv_pos
      have hS_ω := hS_nn ω (u_star ω)
      have hq : 2 * xv ω (u_star ω) ^ 2 + b ω (u_star ω) * xv ω (u_star ω) -
          u_star ω * S ω (u_star ω) * s_lam ^ 2 = 0 := by
        set d : ℝ := b ω (u_star ω) ^ 2 + 8 * u_star ω * S ω (u_star ω) * s_lam ^ 2
        have hu_nn : 0 ≤ u_star ω := (hu_lo_pos.trans_le hspec.1.1).le
        have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
        dsimp [xv, vlXv]
        rw [show 2 * ((-b ω (u_star ω) + Real.sqrt d) / 4) ^ 2 +
            b ω (u_star ω) * ((-b ω (u_star ω) + Real.sqrt d) / 4) -
            u_star ω * S ω (u_star ω) * s_lam ^ 2 =
            (Real.sqrt d ^ 2 - b ω (u_star ω) ^ 2) / 8 -
            u_star ω * S ω (u_star ω) * s_lam ^ 2 by ring, hsq]
        dsimp [d]; ring
      have h1σ : 0 < 1 + σL ω (u_star ω) / 2 := by
        linarith [linearUpdateSigmaLambda_pos a hs_lam.ne' n (fun i ↦ ω i)
          (μθ ω (u_star ω)) (μL ω (u_star ω))]
      have h2σ : (2 + σL ω (u_star ω) : ℝ) ≠ 0 := by linarith
      have hden_σ : 0 < S ω (u_star ω) * s_lam ^ 2 + 2 * xv ω (u_star ω) := by positivity
      have hrel : xv ω (u_star ω) = u_star ω * (1 + σL ω (u_star ω) / 2) := by
        rw [show σL ω (u_star ω) = 2 * xv ω (u_star ω) * s_lam ^ 2 /
            (S ω (u_star ω) * s_lam ^ 2 + 2 * xv ω (u_star ω)) by
          dsimp [σL, S, vlSumSq]; rw [linearUpdateSigmaLambda_def, hexp_eq]]
        have hden_σ' : s_lam ^ 2 * S ω (u_star ω) + xv ω (u_star ω) * 2 ≠ 0 := by linarith
        have hb_eq : b ω (u_star ω) =
            S ω (u_star ω) * s_lam ^ 2 - u_star ω * (2 + s_lam ^ 2) := rfl
        rw [hb_eq] at hq
        field_simp [hden_σ.ne', hden_σ']; linear_combination hq
      dsimp [fp_n]; simp only [huc_eq]
      refine (isLinearVLFixedPoint_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩
      · rw [linearUpdateMuTheta_def, hexp_eq, hrel]
        have hu_pos : 0 < u_star ω := hu_lo_pos.trans_le hspec.1.1
        have hden_μ : 0 < a ^ 2 + u_star ω / ((n : ℝ) * s_θ ^ 2) := by positivity
        dsimp [μθ, vlMuTheta, ybar, vlYbar]
        field_simp [h1σ.ne', h2σ, hn_pos.ne', hs_θ.ne', hden_μ.ne']
      · exact sub_eq_zero.mp hΦ_zero
  choose fp_pos hmeas_pos hfix_pos using h1
  refine ⟨fun n ↦ if hn : 1 ≤ n then fp_pos n hn else fun _ ↦ (0, 1, 0, 1), fun n ↦ ?_,
    fun n hn ω ↦ ?_⟩
  · by_cases hn : 1 ≤ n <;> simp [hn, hmeas_pos, measurable_const]
  · simp [hn, hfix_pos n hn ω]

/-- **Existence of a Borel-measurable exact mean-field Gaussian KL-minimizer**:
for any `a, m_θ`, `0 < s_θ`, `m_lam`, `0 < s_lam`, there exists `vi : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ`
with `Measurable (vi n)` for every `n`, strictly positive variances, globally maximizing
`linearExactGaussianElbo` (hence globally minimizing `klDiv` to `linearPosterior` over all
mean-field product Gaussians), and satisfying `IsLinearGaussianVIFixedPoint`. -/
theorem exists_measurable_linearExactGaussianMinimizer (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam) :
    ∃ vi : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      (∀ n, Measurable (vi n)) ∧
      (∀ n ω, 0 < (vi n ω).2.1 ∧ 0 < (vi n ω).2.2.2) ∧
      (∀ n ω (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (v₂ : ℝ≥0),
        klDiv ((gaussianReal (vi n ω).1 (vi n ω).2.1.toNNReal).prod
            (gaussianReal (vi n ω).2.2.1 (vi n ω).2.2.2.toNNReal))
            (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ ω i)) ≤
          klDiv ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂))
            (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ ω i))) ∧
      (∀ n ω, IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (vi n ω)) := by
  have h1 (n : ℕ) : ∃ vi_n : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      Measurable vi_n ∧ (∀ ω, 0 < (vi_n ω).2.1 ∧ 0 < (vi_n ω).2.2.2) ∧
      (∀ ω (x' : ℝ × ℝ × ℝ × ℝ), 0 < x'.2.1 → 0 < x'.2.2.2 →
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) x' ≤
          linearExactGaussianElbo a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (vi_n ω)) := by
    let F : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ :=
      fun ω x ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) x
    let E : ℝ → ℝ → ℝ := fun μ_l σ_l ↦ Real.exp (-μ_l + σ_l / 2)
    let D : ℝ → ℝ := fun e ↦ (n : ℝ) * a ^ 2 * e + 1 / s_θ ^ 2
    let μθ_opt : (ℕ → ℝ) → ℝ → ℝ :=
      fun ω e ↦ (a * e * (∑ i ∈ Finset.range n, ω i) + m_θ / s_θ ^ 2) / D e
    let σθ_opt : ℝ → ℝ := fun e ↦ (D e)⁻¹
    have hD_pos {e : ℝ} (he : 0 < e) : 0 < D e := by dsimp [D]; positivity
    have hopt_θ : ∀ (ω : ℕ → ℝ) (μ_θ σ_θ μ_l σ_l : ℝ), 0 < σ_θ →
        F ω (μ_θ, σ_θ, μ_l, σ_l) ≤
          F ω (μθ_opt ω (E μ_l σ_l), σθ_opt (E μ_l σ_l), μ_l, σ_l) := by
      intro ω μ_θ σ_θ μ_l σ_l hσθ
      set e := E μ_l σ_l
      have he : 0 < e := Real.exp_pos _
      have hD : 0 < D e := hD_pos he
      have hσθ_opt : 0 < σθ_opt e := inv_pos.mpr hD
      have hsum_exp : ∀ t : ℝ, ∑ i ∈ Finset.range n, (ω i - a * t) ^ 2 =
          (∑ i ∈ Finset.range n, ω i ^ 2) - 2 * a * (∑ i ∈ Finset.range n, ω i) * t +
            (n : ℝ) * a ^ 2 * t ^ 2 := fun t ↦ by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hquad : -2⁻¹ * e * (∑ i ∈ Finset.range n, (ω i - a * μ_θ) ^ 2) -
            (μ_θ - m_θ) ^ 2 / (2 * s_θ ^ 2) =
          (-2⁻¹ * e * (∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e) ^ 2) -
            (μθ_opt ω e - m_θ) ^ 2 / (2 * s_θ ^ 2)) -
            2⁻¹ * D e * (μ_θ - μθ_opt ω e) ^ 2 := by
        rw [hsum_exp μ_θ, hsum_exp (μθ_opt ω e)]
        dsimp only [μθ_opt, D]
        field_simp [hD.ne', hs_θ.ne']; ring
      have hquad_le : 0 ≤ 2⁻¹ * D e * (μ_θ - μθ_opt ω e) ^ 2 := by positivity
      have hlog_le : -2⁻¹ * D e * σ_θ + 2⁻¹ * Real.log σ_θ ≤
          -2⁻¹ * D e * σθ_opt e + 2⁻¹ * Real.log (σθ_opt e) := by
        have h1 := Real.log_le_sub_one_of_pos (mul_pos hD hσθ)
        rw [Real.log_mul hD.ne' hσθ.ne'] at h1
        have h2 : Real.log (σθ_opt e) = -Real.log (D e) := Real.log_inv (D e)
        have h3 : D e * σθ_opt e = 1 := mul_inv_cancel₀ hD.ne'
        linarith
      dsimp only [F]; rw [linearExactGaussianElbo_def, linearExactGaussianElbo_def]
      rw [show Real.exp (-μ_l + σ_l / 2) = e from rfl]
      dsimp only [D] at hlog_le
      have h_id : ∀ t v : ℝ,
          -2⁻¹ * e * (∑ i ∈ Finset.range n, (ω i - a * t) ^ 2 + (n : ℝ) * a ^ 2 * v) -
            ((t - m_θ) ^ 2 + v) / (2 * s_θ ^ 2) + 2⁻¹ * Real.log v =
          (-2⁻¹ * e * (∑ i ∈ Finset.range n, (ω i - a * t) ^ 2) -
            (t - m_θ) ^ 2 / (2 * s_θ ^ 2)) +
            (-2⁻¹ * ((n : ℝ) * a ^ 2 * e + 1 / s_θ ^ 2) * v + 2⁻¹ * Real.log v) := by
        intro t v; field_simp [hs_θ.ne']; ring
      linarith [h_id μ_θ σ_θ, h_id (μθ_opt ω e) (σθ_opt e)]
    let G : (ℕ → ℝ) → ℝ → ℝ → ℝ :=
      fun ω μ_l σ_l ↦ F ω (μθ_opt ω (E μ_l σ_l), σθ_opt (E μ_l σ_l), μ_l, σ_l)
    let v₀ : (ℕ → ℝ) → ℝ := fun ω ↦ G ω m_lam (s_lam ^ 2)
    let C₀ : ℝ := -(n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log s_θ - Real.log s_lam + 1
    let C_θ : ℝ := 2⁻¹ * Real.log (s_θ ^ 2) - 2⁻¹
    let C_lam : ℝ := 2⁻¹ * Real.log (s_lam ^ 2) - 2⁻¹
    let C_μl : ℝ := (n : ℝ) ^ 2 * s_lam ^ 2 / 8 - (n : ℝ) / 2 * m_lam
    let C_tot : ℝ := C_θ + C_lam + C_μl + C₀
    let C_s2 : ℝ := 2⁻¹ * Real.log (2 * s_lam ^ 2) - 2⁻¹
    let D₀ : (ℕ → ℝ) → ℝ := fun ω ↦ max 0 (C_tot - v₀ ω)
    let R_μl : (ℕ → ℝ) → ℝ := fun ω ↦ Real.sqrt (2 * s_lam ^ 2 * D₀ ω)
    let a3 : (ℕ → ℝ) → ℝ := fun ω ↦ m_lam - (n : ℝ) * s_lam ^ 2 / 2 - R_μl ω
    let b3 : (ℕ → ℝ) → ℝ := fun ω ↦ m_lam - (n : ℝ) * s_lam ^ 2 / 2 + R_μl ω
    let lo_l : (ℕ → ℝ) → ℝ := fun ω ↦ Real.exp (2 * (v₀ ω - (C_θ + C_μl + C₀)))
    let hi_l : (ℕ → ℝ) → ℝ :=
      fun ω ↦ 4 * s_lam ^ 2 * max 0 (C_θ + C_s2 + C_μl + C₀ - v₀ ω) + 1
    have hlo_l (ω : ℕ → ℝ) : 0 < lo_l ω := Real.exp_pos _
    have hsuper : ∀ ω (μ_l σ_l : ℝ), 0 < σ_l → v₀ ω ≤ G ω μ_l σ_l →
        μ_l ∈ Set.Icc (a3 ω) (b3 ω) ∧ σ_l ∈ Set.Icc (lo_l ω) (hi_l ω) := by
      intro ω μ_l σ_l hσl hv
      set e := E μ_l σ_l
      have he : 0 < e := Real.exp_pos _
      have hσθ_p : 0 < σθ_opt e := inv_pos.mpr (hD_pos he)
      have h_lik : -2⁻¹ * e * (∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e) ^ 2 +
          (n : ℝ) * a ^ 2 * σθ_opt e) ≤ 0 := by
        have hS : 0 ≤ ∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have : 0 ≤ (n : ℝ) * a ^ 2 * σθ_opt e := mul_nonneg (by positivity) hσθ_p.le
        nlinarith
      have hlog_sub (s v : ℝ) (hs : 0 < s) (hvp : 0 < v) :
          2⁻¹ * Real.log v - v / (2 * s ^ 2) ≤ 2⁻¹ * Real.log (s ^ 2) - 2⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (div_pos hvp (sq_pos_of_pos hs))
        rw [Real.log_div hvp.ne' (sq_pos_of_pos hs).ne'] at h
        have : v / (2 * s ^ 2) = 2⁻¹ * (v / s ^ 2) := by ring
        linarith
      have h_σθ := hlog_sub s_θ (σθ_opt e) hs_θ hσθ_p
      have h_σl := hlog_sub s_lam σ_l hs_lam hσl
      have hid : -(n : ℝ) / 2 * μ_l - (μ_l - m_lam) ^ 2 / (2 * s_lam ^ 2) =
          C_μl - (μ_l - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) := by
        dsimp [C_μl]; field_simp [hs_lam.ne']; ring
      have h_μl : -(n : ℝ) / 2 * μ_l - (μ_l - m_lam) ^ 2 / (2 * s_lam ^ 2) ≤ C_μl := by
        rw [hid]; exact sub_le_self _ (by positivity)
      have h_eq : G ω μ_l σ_l = -2⁻¹ * e *
            (∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e) ^ 2 + (n : ℝ) * a ^ 2 * σθ_opt e) -
          (μθ_opt ω e - m_θ) ^ 2 / (2 * s_θ ^ 2) +
          (2⁻¹ * Real.log (σθ_opt e) - σθ_opt e / (2 * s_θ ^ 2)) +
          (2⁻¹ * Real.log σ_l - σ_l / (2 * s_lam ^ 2)) +
          (-(n : ℝ) / 2 * μ_l - (μ_l - m_lam) ^ 2 / (2 * s_lam ^ 2)) + C₀ := by
        dsimp [G, F, C₀, e]; rw [linearExactGaussianElbo_def]; ring
      have hq_nn : 0 ≤ (μθ_opt ω e - m_θ) ^ 2 / (2 * s_θ ^ 2) := by positivity
      refine ⟨?_, ?_⟩
      · have hbd : (μ_l - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) ≤ D₀ ω := by
          rw [hid] at h_eq
          have : (μ_l - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) ≤
              C_tot - v₀ ω := by dsimp [C_tot, C_θ, C_lam] at h_σθ h_σl ⊢; linarith
          exact this.trans (le_max_right _ _)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * s_lam ^ 2)] at hbd
        have habs : |μ_l - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)| ≤ R_μl ω := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        exact ⟨by dsimp [a3]; linarith [(abs_le.mp habs).1],
          by dsimp [b3]; linarith [(abs_le.mp habs).2]⟩
      · have hlo_log : 2 * (v₀ ω - (C_θ + C_μl + C₀)) ≤ Real.log σ_l := by
          have : 0 ≤ σ_l / (2 * s_lam ^ 2) := by positivity
          dsimp [C_θ] at h_σθ ⊢; linarith
        have hlo : lo_l ω ≤ σ_l := (Real.exp_le_exp.mpr hlo_log).trans_eq (Real.exp_log hσl)
        have hsub := hlog_sub (Real.sqrt 2 * s_lam) σ_l (by positivity) hσl
        rw [mul_pow, Real.sq_sqrt zero_le_two] at hsub
        have hsplit : 2⁻¹ * Real.log σ_l - σ_l / (2 * s_lam ^ 2) =
            (2⁻¹ * Real.log σ_l - σ_l / (2 * (2 * s_lam ^ 2))) - σ_l / (4 * s_lam ^ 2) := by ring
        have hup : σ_l / (4 * s_lam ^ 2) ≤ C_θ + C_s2 + C_μl + C₀ - v₀ ω := by
          dsimp [C_θ, C_s2] at hsub h_σθ ⊢; linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s_lam ^ 2)] at hup
        have hhi : σ_l ≤ hi_l ω := by
          dsimp [hi_l]
          nlinarith [le_max_right (0 : ℝ) (C_θ + C_s2 + C_μl + C₀ - v₀ ω), sq_nonneg s_lam]
        exact ⟨hlo, hhi⟩
    have hx₀_mem (ω : ℕ → ℝ) := hsuper ω m_lam (s_lam ^ 2) (sq_pos_of_pos hs_lam) le_rfl
    have hab3 (ω : ℕ → ℝ) : a3 ω ≤ b3 ω := (hx₀_mem ω).1.1.trans (hx₀_mem ω).1.2
    have hab4 (ω : ℕ → ℝ) : lo_l ω ≤ hi_l ω := (hx₀_mem ω).2.1.trans (hx₀_mem ω).2.2
    have hv₀_c : Continuous v₀ := by
      let e₀ := E m_lam (s_lam ^ 2)
      have hμ_c : Continuous (fun ω : ℕ → ℝ ↦ μθ_opt ω e₀) :=
        ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).add
          continuous_const).div_const _
      have hsum_c : Continuous (fun ω : ℕ → ℝ ↦
          ∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e₀) ^ 2) :=
        continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).sub (continuous_const.mul hμ_c)).pow 2
      have hterm1 : Continuous (fun ω : ℕ → ℝ ↦ -2⁻¹ * e₀ *
          (∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e₀) ^ 2 + (n : ℝ) * a ^ 2 * σθ_opt e₀)) :=
        continuous_const.mul (hsum_c.add continuous_const)
      have hterm2 : Continuous (fun ω : ℕ → ℝ ↦
          ((μθ_opt ω e₀ - m_θ) ^ 2 + σθ_opt e₀) / (2 * s_θ ^ 2)) :=
        (((hμ_c.sub continuous_const).pow 2).add continuous_const).div_const _
      rw [show v₀ = fun ω ↦ -2⁻¹ * e₀ *
          (∑ i ∈ Finset.range n, (ω i - a * μθ_opt ω e₀) ^ 2 + (n : ℝ) * a ^ 2 * σθ_opt e₀) -
          (n : ℝ) / 2 * m_lam - ((μθ_opt ω e₀ - m_θ) ^ 2 + σθ_opt e₀) / (2 * s_θ ^ 2) -
          ((m_lam - m_lam) ^ 2 + s_lam ^ 2) / (2 * s_lam ^ 2) +
          2⁻¹ * Real.log (σθ_opt e₀) + 2⁻¹ * Real.log (s_lam ^ 2) + C₀ from
        funext fun ω ↦ by dsimp [v₀, G, F, C₀, e₀]; rw [linearExactGaussianElbo_def]; ring]
      exact (((((hterm1.sub continuous_const).sub hterm2).sub continuous_const).add
        continuous_const).add continuous_const).add continuous_const
    have hRμl_c : Continuous R_μl :=
      (continuous_const.mul (continuous_const.max (continuous_const.sub hv₀_c))).sqrt
    have ha3_c : Continuous a3 := continuous_const.sub hRμl_c
    have hb3_c : Continuous b3 := continuous_const.add hRμl_c
    have hlol_c : Continuous lo_l :=
      Real.continuous_exp.comp (continuous_const.mul (hv₀_c.sub continuous_const))
    have hhil_c : Continuous hi_l :=
      (continuous_const.mul (continuous_const.max (continuous_const.sub hv₀_c))).add
        continuous_const
    let G_safe : (ℕ → ℝ) × ℝ → ℝ → ℝ := fun p σ_l ↦ G p.1 p.2 (max (lo_l p.1) σ_l)
    have hce_c : Continuous (fun q : ((ℕ → ℝ) × ℝ) × ℝ ↦ E q.1.2 (max (lo_l q.1.1) q.2)) :=
      Real.continuous_exp.comp ((continuous_snd.comp continuous_fst).neg.add
        ((((hlol_c.comp (continuous_fst.comp continuous_fst)).max continuous_snd).div_const 2)))
    have hμq_c : Continuous (fun q : ((ℕ → ℝ) × ℝ) × ℝ ↦
        μθ_opt q.1.1 (E q.1.2 (max (lo_l q.1.1) q.2))) :=
      (((continuous_const.mul hce_c).mul (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp (continuous_fst.comp continuous_fst))).add
        continuous_const).div (continuous_const.mul hce_c |>.add continuous_const) fun q ↦
        (hD_pos (Real.exp_pos _)).ne'
    have hσq_c : Continuous (fun q : ((ℕ → ℝ) × ℝ) × ℝ ↦
        σθ_opt (E q.1.2 (max (lo_l q.1.1) q.2))) :=
      ((continuous_const.mul hce_c).add continuous_const).inv₀ fun q ↦
        (hD_pos (Real.exp_pos _)).ne'
    have hGs_c : Continuous (Function.uncurry G_safe) := by
      let cω : ((ℕ → ℝ) × ℝ) × ℝ → ℕ → ℝ := fun q ↦ q.1.1
      let cμl : ((ℕ → ℝ) × ℝ) × ℝ → ℝ := fun q ↦ q.1.2
      let cσl : ((ℕ → ℝ) × ℝ) × ℝ → ℝ := fun q ↦ max (lo_l q.1.1) q.2
      have hσl_c : Continuous cσl :=
        (hlol_c.comp (continuous_fst.comp continuous_fst)).max continuous_snd
      rw [show Function.uncurry G_safe = fun q ↦
          -2⁻¹ * E (cμl q) (cσl q) * (∑ i ∈ Finset.range n,
            (cω q i - a * μθ_opt (cω q) (E (cμl q) (cσl q))) ^ 2 +
            (n : ℝ) * a ^ 2 * σθ_opt (E (cμl q) (cσl q))) -
          (n : ℝ) / 2 * cμl q -
          ((μθ_opt (cω q) (E (cμl q) (cσl q)) - m_θ) ^ 2 +
            σθ_opt (E (cμl q) (cσl q))) / (2 * s_θ ^ 2) -
          ((cμl q - m_lam) ^ 2 + cσl q) / (2 * s_lam ^ 2) +
          2⁻¹ * Real.log (σθ_opt (E (cμl q) (cσl q))) + 2⁻¹ * Real.log (cσl q) + C₀ from
        funext fun q ↦ by
          dsimp [Function.uncurry, G_safe, G, F, C₀, cω, cμl, cσl]
          rw [linearExactGaussianElbo_def]; ring]
      refine (((((((continuous_const.mul hce_c).mul ((continuous_finsetSum _ fun i _ ↦
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
          (continuous_const.mul hμq_c)).pow 2).add (continuous_const.mul hσq_c))).sub
        (continuous_const.mul (continuous_snd.comp continuous_fst))).sub
        (((hμq_c.sub continuous_const).pow 2 |>.add hσq_c).div_const _)).sub
        ((((continuous_snd.comp continuous_fst).sub continuous_const).pow 2 |>.add
          hσl_c).div_const _)).add (continuous_const.mul (hσq_c.log fun q ↦ (inv_pos.mpr
            (hD_pos (Real.exp_pos _))).ne'))).add (continuous_const.mul (hσl_c.log fun q ↦
              ((hlo_l q.1.1).trans_le (le_max_left _ _)).ne'))).add continuous_const
    let a4p : (ℕ → ℝ) × ℝ → ℝ := fun p ↦ lo_l p.1
    let b4p : (ℕ → ℝ) × ℝ → ℝ := fun p ↦ hi_l p.1
    let G1 : (ℕ → ℝ) → ℝ → ℝ := fun ω μ_l ↦ boxMax a4p b4p G_safe (ω, μ_l)
    let σl_star : (ℕ → ℝ) × ℝ → ℝ := boxArgMax a4p b4p G_safe
    have hG1_c : Continuous (Function.uncurry G1) :=
      continuous_boxMax (hlol_c.comp continuous_fst) (hhil_c.comp continuous_fst)
        (fun p ↦ hab4 p.1) hGs_c
    let μl_star : (ℕ → ℝ) → ℝ := boxArgMax a3 b3 G1
    have hμl_m : Measurable μl_star := measurable_boxArgMax ha3_c hb3_c hab3 hG1_c
    have hσl_m : Measurable σl_star := measurable_boxArgMax (hlol_c.comp continuous_fst)
      (hhil_c.comp continuous_fst) (fun p ↦ hab4 p.1) hGs_c
    let vi_n : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ := fun ω ↦
      let μl := μl_star ω
      let σl := σl_star (ω, μl)
      (μθ_opt ω (E μl σl), σθ_opt (E μl σl), μl, σl)
    refine ⟨vi_n, ?_, fun ω ↦ ?_, fun ω x' hx1' hx2' ↦ ?_⟩
    · have hm2 : Measurable (fun ω ↦ σl_star (ω, μl_star ω)) :=
        hσl_m.comp (measurable_id.prodMk hμl_m)
      have he_m : Measurable (fun ω ↦ E (μl_star ω) (σl_star (ω, μl_star ω))) :=
        (hμl_m.neg.add (hm2.div_const 2)).exp
      have hD_m : Measurable (fun ω ↦ D (E (μl_star ω) (σl_star (ω, μl_star ω)))) :=
        (measurable_const.mul he_m).add measurable_const
      have hθm : Measurable (fun ω ↦ μθ_opt ω (E (μl_star ω) (σl_star (ω, μl_star ω)))) :=
        (((measurable_const.mul he_m).mul
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).add
          measurable_const).div hD_m
      exact hθm.prodMk (hD_m.inv.prodMk (hμl_m.prodMk hm2))
    · have hs4 := boxArgMax_mem_and_spec (fun p ↦ hab4 p.1) hGs_c (ω, μl_star ω)
      exact ⟨inv_pos.mpr (hD_pos (Real.exp_pos _)), (hlo_l ω).trans_le hs4.1.1⟩
    · have hs3 := boxArgMax_mem_and_spec hab3 hG1_c ω
      have hs4 := boxArgMax_mem_and_spec (fun p ↦ hab4 p.1) hGs_c (ω, μl_star ω)
      have hval_eq : G ω (μl_star ω) (σl_star (ω, μl_star ω)) = boxMax a3 b3 G1 ω := by
        have hGs_eq := hs4.2.trans hs3.2
        dsimp [G_safe] at hGs_eq; rwa [max_eq_right hs4.1.1] at hGs_eq
      have hbox_ge : ∀ μ_l σ_l : ℝ, μ_l ∈ Set.Icc (a3 ω) (b3 ω) →
          σ_l ∈ Set.Icc (lo_l ω) (hi_l ω) → G ω μ_l σ_l ≤ boxMax a3 b3 G1 ω := by
        intro μ_l σ_l hμ hσ
        have h4 : G_safe (ω, μ_l) σ_l ≤ boxMax a4p b4p G_safe (ω, μ_l) := le_csSup
          (isCompact_Icc.image (hGs_c.comp (continuous_const.prodMk continuous_id))).bddAbove
          ⟨σ_l, hσ, rfl⟩
        have h3 : G1 ω μ_l ≤ boxMax a3 b3 G1 ω := le_csSup
          (isCompact_Icc.image (hG1_c.comp (continuous_const.prodMk continuous_id))).bddAbove
          ⟨μ_l, hμ, rfl⟩
        dsimp [G_safe] at h4; rw [max_eq_right hσ.1] at h4; linarith
      have hopt_x' := hopt_θ ω x'.1 x'.2.1 x'.2.2.1 x'.2.2.2 hx1'
      refine hopt_x'.trans (le_trans ?_ hval_eq.symm.le)
      by_cases hle : v₀ ω ≤ G ω x'.2.2.1 x'.2.2.2
      · obtain ⟨hμ, hσ⟩ := hsuper ω x'.2.2.1 x'.2.2.2 hx2' hle
        exact hbox_ge x'.2.2.1 x'.2.2.2 hμ hσ
      · exact (not_le.mp hle).le.trans
          (hbox_ge m_lam (s_lam ^ 2) (hx₀_mem ω).1 (hx₀_mem ω).2)
  choose vi hmeas hpos hmax using h1
  refine ⟨vi, hmeas, hpos, fun n ω μ₁ v₁ μ₂ v₂ ↦ ?_, fun n ω ↦
    IsLinearGaussianVIFixedPoint.of_isMaxOn (hpos n ω).1 (hpos n ω).2 (hmax n ω)⟩
  by_cases hv : v₁ = 0 ∨ v₂ = 0
  · rw [klDiv_prod_gaussianReal_linearPosterior_eq_top_of_zero n (fun i ↦ ω i) μ₁ μ₂ hv]
    exact le_top
  · push Not at hv
    have hv1 : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv.1)
    have hv2 : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv.2)
    simpa [Real.toNNReal_coe] using
      (klDiv_prod_gaussianReal_linearPosterior_le_iff hs_θ hs_lam n (fun i ↦ ω i)
        (hpos n ω) ⟨hv1, hv2⟩).mpr (hmax n ω (μ₁, (v₁ : ℝ), μ₂, (v₂ : ℝ)) hv1 hv2)

private lemma aemeasurable_toLp_pair (P : Measure (ℕ → ℝ))
    {f : (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ} (hf : Measurable f) :
    AEMeasurable (fun ω : ℕ → ℝ ↦ WithLp.toLp 2 ![(f ω).1, (f ω).2.2.1]) P :=
  ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact continuous_fst.measurable.comp hf
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).measurable.comp
        hf)).aemeasurable

/-- **General intended-domain non-vacuity witness**: on the canonical i.i.d. infinite product
space `P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal)`, for
any `a ≠ 0`, `s_θ > 0`, `s_lam > 0`, `m_θ, m_lam, θ₀, lam₀`, there exist Borel-measurable
sequences `fp` and `vi` satisfying ALL conclusions of `prop3`, `prop:asymptoticefficiency`, and
`\label{variationconvergence}` simultaneously. -/
theorem linear_model_full_asymptotics_witness {a : ℝ} (ha : a ≠ 0) (m_θ : ℝ) {s_θ : ℝ}
    (hs_θ : 0 < s_θ) (m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam) (θ₀ lam₀ : ℝ) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal)
    ∃ fp vi : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      (∀ n, Measurable (fp n)) ∧
      (∀ n, Measurable (vi n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ ω i) (fp n ω)) ∧
      (∀ n ω, 0 < (vi n ω).2.1 ∧ 0 < (vi n ω).2.2.2) ∧
      (∀ n ω (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (v₂ : ℝ≥0),
        klDiv ((gaussianReal (vi n ω).1 (vi n ω).2.1.toNNReal).prod
            (gaussianReal (vi n ω).2.2.1 (vi n ω).2.2.2.toNNReal))
            (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ ω i)) ≤
          klDiv ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂))
            (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ ω i))) ∧
      IsLittleOP P (fun n ω ↦ fp n ω - (θ₀, (0 : ℝ), lam₀, (0 : ℝ))) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).1 - θ₀) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.1) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.2.1 - lam₀) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.2.2) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1] -
          WithLp.toLp 2 ![θ₀, lam₀]))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
        (multivariateGaussian 0 (linearFisherInfoInv a lam₀)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1] -
          WithLp.toLp 2 ![θ₀, lam₀]))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
        (multivariateGaussian 0 (linearFisherInfoInv a lam₀)) ∧
      IsLittleOP P (fun n ω ↦ paperTVDist
        (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
        (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))) ∧
      IsLittleOP P (fun n ω ↦ paperTVDist
        (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
        (linearRescaledOptimalGaussian a θ₀ lam₀ n
          (linearOneStepEstimator a θ₀ lam₀ n (fun i ↦ ω i)))) := by
  intro P
  let ν : ℕ → Measure ℝ := fun _ ↦ gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal
  have _ : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
  have _ : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hlaw (i : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω i) (ν i) P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval ν i⟩
  obtain ⟨fp, hfp_m, hfp⟩ := exists_measurable_linearVLFixedPoint ha m_θ hs_θ m_lam hs_lam
  obtain ⟨vi, hvi_m, hvi_pos, hvi_kl, hvi⟩ :=
    exists_measurable_linearExactGaussianMinimizer a m_θ hs_θ m_lam hs_lam
  exact ⟨fp, vi, hfp_m, hvi_m, hfp, hvi_pos, hvi_kl,
    (prop3_linear_vl_consistent ha hs_θ hs_lam hindep hlaw hfp).1,
    linear_exact_vi_muTheta_consistent ha hs_θ hs_lam hindep hlaw (fun n _ ω ↦ hvi n ω),
    linear_exact_vi_sigmaTheta_consistent ha hs_θ hs_lam hindep hlaw (fun n _ ω ↦ hvi n ω),
    linear_exact_vi_muLambda_consistent ha hs_θ hs_lam hindep hlaw (fun n _ ω ↦ hvi n ω),
    linear_exact_vi_sigmaLambda_consistent ha hs_θ hs_lam hindep hlaw (fun n _ ω ↦ hvi n ω),
    prop_asymptotic_efficiency_linear ha hs_θ hs_lam hindep hlaw hfp
      (fun n ↦ aemeasurable_toLp_pair P (hfp_m n)) HasLaw.id,
    linear_exact_vi_asymptotic_efficiency ha hs_θ hs_lam hindep hlaw (fun n _ ω ↦ hvi n ω)
      (fun n ↦ aemeasurable_toLp_pair P (hvi_m n)) HasLaw.id,
    (prop_variationconvergence_linear ha hs_θ hs_lam hindep hlaw hfp
      (fun n _ ω ↦ hvi n ω)).1,
    linear_vl_paperTVDist_optimalGaussian_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
      (linearOneStepEstimator_bahadur_isLittleOP P a θ₀ lam₀ fun i ω ↦ ω i)⟩

/-- **Simulation-model witness (`thesis.tex`, L1089)**: at the exact simulation parameter tuple
`a = 3, θ₀ = 2, λ₀ = 2, m_θ = m_λ = s_θ = s_λ = 1`, the i.i.d. product Gaussian space
`P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (3 * 2) (Real.exp 2).toNNReal)` admits
Borel-measurable Variational Laplace fixed points `fp` and exact mean-field Gaussian KL-minimizers
`vi` satisfying consistency (`prop3`), asymptotic efficiency (`prop:asymptoticefficiency`), and
total variation convergence. -/
theorem linear_simulation_model_witness :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (3 * 2) (Real.exp 2).toNNReal)
    ∃ fp vi : ℕ → (ℕ → ℝ) → ℝ × ℝ × ℝ × ℝ,
      (∀ n, Measurable (fp n)) ∧
      (∀ n, Measurable (vi n)) ∧
      (∀ n, 1 ≤ n → ∀ ω, IsLinearVLFixedPoint 3 1 1 1 1 n (fun i ↦ ω i) (fp n ω)) ∧
      (∀ n ω, 0 < (vi n ω).2.1 ∧ 0 < (vi n ω).2.2.2) ∧
      (∀ n ω (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (v₂ : ℝ≥0),
        klDiv ((gaussianReal (vi n ω).1 (vi n ω).2.1.toNNReal).prod
            (gaussianReal (vi n ω).2.2.1 (vi n ω).2.2.2.toNNReal))
            (linearPosterior 3 1 1 1 1 n (fun i ↦ ω i)) ≤
          klDiv ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂))
            (linearPosterior 3 1 1 1 1 n (fun i ↦ ω i))) ∧
      IsLittleOP P (fun n ω ↦ fp n ω - (2, (0 : ℝ), 2, (0 : ℝ))) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).1 - 2) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.1) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.2.1 - 2) ∧
      IsLittleOP P (fun n ω ↦ (vi n ω).2.2.2) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1] -
          WithLp.toLp 2 ![2, 2]))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
        (multivariateGaussian 0 (linearFisherInfoInv 3 2)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(vi n ω).1, (vi n ω).2.2.1] -
          WithLp.toLp 2 ![2, 2]))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
        (multivariateGaussian 0 (linearFisherInfoInv 3 2)) ∧
      IsLittleOP P (fun n ω ↦ paperTVDist
        (linearRescaledVLGaussian 2 2 n (fp n ω))
        (linearRescaledExactVIGaussian 2 2 n (vi n ω))) ∧
      IsLittleOP P (fun n ω ↦ paperTVDist
        (linearRescaledVLGaussian 2 2 n (fp n ω))
        (linearRescaledOptimalGaussian 3 2 2 n
          (linearOneStepEstimator 3 2 2 n (fun i ↦ ω i)))) :=
  linear_model_full_asymptotics_witness (a := 3) (by norm_num) 1 one_pos 1 one_pos 2 2

end MeasurableSelectorsAndWitness

end Papers.arxiv_2507_17697
