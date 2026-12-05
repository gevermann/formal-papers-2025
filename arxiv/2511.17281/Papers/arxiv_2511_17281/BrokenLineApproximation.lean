module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Kac-Stroock
   type approximations for the Brownian motion", arXiv:2511.17281,
   https://arxiv.org/abs/2511.17281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PathSlutsky
public import Papers.arxiv_2511_17281.TimeChangedDonsker

/-!
# Generalized Time Change and Broken-Line Approximation on `C(unitInterval, ℝ)`

Establishes uniform-in-probability approximation of the Kac-Stroock process `X_n` on
`C(unitInterval, ℝ)` by the broken-line process `evenDiffBrokenLine` built from the paired
differences `U_{2j-1} - U_{2j}`, together with Donsker convergence of `evenDiffBrokenLine` to
`stdWienerMeasure` for arbitrary positive mean `μ = E[U_1] > 0`.

## Main declarations

* `Papers.«arxiv-2511.17281».genRandomTimeChange`,
  `Papers.«arxiv-2511.17281».genRandomTimeChange_one_eq_randomTimeChange`: normalized renewal time
  change `Φ_n(t)` on `[0, 1]` gated by `L(n) ≤ κ * n` (`κ > 1 / μ`), coinciding with
  `randomTimeChange T 1 μ` when `κ = 1`.
* `Papers.«arxiv-2511.17281».tendsto_measure_not_renewalCountNat_le_mul`,
  `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_genRandomTimeChange_sub`: functional renewal law
  of large numbers `sup_{t ≤ T₀} |Φ_n(t) - t / μ| → 0` in probability for any `μ > 0`.
* `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_boundaryRemainder_unitInterval`:
  `sup_{t ∈ [0, 1]} |R_n(t)| → 0` in probability for any `μ > 0`.
* `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_pairedWalk_comp_genRandomTimeChange_sub`:
  uniform-in-probability continuity modulus bound
  `sup_{t ∈ [0, 1]} |\tilde{W}_n(Φ_n(t)) - \tilde{W}_n(t / μ)| → 0`.
* `Papers.«arxiv-2511.17281».evenDiffBrokenLine`,
  `Papers.«arxiv-2511.17281».tendsto_evenDiffBrokenLine_stdWienerMeasure`: continuous broken-line
  interpolation of `\tilde{\tilde{W}}_n(t / μ)` on `C(unitInterval, ℝ)` and its weak convergence
  to `stdWienerMeasure`.
* `Papers.«arxiv-2511.17281».tendstoInMeasure_norm_kacStroockProcess_sub_evenDiffBrokenLine`:
  sup-norm convergence `‖X_n - evenDiffBrokenLine‖ → 0` in probability on `C(unitInterval, ℝ)`.

## Source correspondence

Corresponds to Section 2 (`arXiv:2511.17281`, `main.tex`,
lines 132–227):
* Generalized time change `\Phi_n(t) = L(nt)/n` for `μ > 0`: `genRandomTimeChange`,
  `tendstoInMeasure_sup_genRandomTimeChange_sub`.
* Boundary remainder on `[0, 1]` for general `μ > 0`:
  `tendstoInMeasure_sup_boundaryRemainder_unitInterval`.
* Random time-change substitution `\tilde{W}_n(\Phi_n(t)) - \tilde{W}_n(t/\mu)`:
  `tendstoInMeasure_sup_pairedWalk_comp_genRandomTimeChange_sub`.
* Broken-line Donsker limit and uniform approximation of `X_n`: `evenDiffBrokenLine`,
  `tendsto_evenDiffBrokenLine_stdWienerMeasure`,
  `tendstoInMeasure_norm_kacStroockProcess_sub_evenDiffBrokenLine`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_17281

/-! ### 1. Generalized renewal time change on `[0, 1]` for arbitrary `μ > 0` -/

section GenTimeChange

variable {Ω : Type*}

/-- Normalized renewal time change `Φ_n(t)` on `[0, 1]` gated by `L(n) ≤ κ * n` (`κ > 1 / μ`),
coinciding with `randomTimeChange T 1 μ` when `κ = 1`. -/
def genRandomTimeChange (T : ℕ → Ω → ℝ≥0) (κ : ℕ) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ≥0 :=
  if (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ) then
    Real.toNNReal ((renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ))
  else
    Real.toNNReal ((t : ℝ) / μ)

theorem genRandomTimeChange_def (T : ℕ → Ω → ℝ≥0) (κ : ℕ) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    genRandomTimeChange T κ μ n ω t =
      if (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ) then
        Real.toNNReal ((renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ))
      else
        Real.toNNReal ((t : ℝ) / μ) := by rfl

@[simp, grind =]
theorem genRandomTimeChange_apply (T : ℕ → Ω → ℝ≥0) (κ : ℕ) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    genRandomTimeChange T κ μ n ω t =
      if (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ) then
        Real.toNNReal ((renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ))
      else
        Real.toNNReal ((t : ℝ) / μ) := by rfl

/-- When `κ = 1`, `genRandomTimeChange T 1 μ` equals `randomTimeChange T 1 μ`. -/
theorem genRandomTimeChange_one_eq_randomTimeChange (T : ℕ → Ω → ℝ≥0) (μ : ℝ) :
    genRandomTimeChange T 1 μ = randomTimeChange T 1 μ := by
  ext n ω t
  simp [randomTimeChange_def]

end GenTimeChange

section GenRenewalLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_measure_zero_of_eventually_nmem' {s : ℕ → Set Ω}
    (hs : ∀ n, NullMeasurableSet (s n) P)
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ s n) :
    Tendsto (fun n : ℕ ↦ P (s n)) atTop (𝓝 0) := by
  let U (n : ℕ) : Set Ω := ⋃ m ≥ n, s m
  have hU_meas (n : ℕ) : NullMeasurableSet (U n) P :=
    NullMeasurableSet.iUnion fun m ↦ NullMeasurableSet.iUnion fun _ ↦ hs m
  have hU_anti : Antitone U := fun _ _ hmn ↦ by
    rintro ω hω
    obtain ⟨k, hk, hsk⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨k, hmn.trans hk, hsk⟩
  have hU_inter : P (⋂ n : ℕ, U n) = 0 := by
    refine le_antisymm ((measure_mono fun ω hω ↦ ?_).trans (ae_iff.mp hae).le) bot_le
    intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨m, hm, hsm⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
    exact hN m hm hsm
  have hU_lim : Tendsto (fun n : ℕ ↦ P (U n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hU_inter] using
      tendsto_measure_iInter_atTop hU_meas hU_anti ⟨0, measure_ne_top P _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun n ↦ measure_mono fun _ hω ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩)

private lemma ae_tendsto_renewalCountNat_mul_div'
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (_hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (c : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (renewalCountNat T ((n : ℝ≥0) * c) ω : ℝ) / (n : ℝ))
      atTop (𝓝 ((c : ℝ) / P[fun ω ↦ (T 0 ω : ℝ)])) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hXm : AEMeasurable (fun ω ↦ (T 0 ω : ℝ)) P :=
    measurable_coe_nnreal_real.comp_aemeasurable (hid 0).aemeasurable_fst
  have hpos : 0 ≤ᵐ[P] fun ω ↦ (T 0 ω : ℝ) :=
    Eventually.of_forall fun ω ↦ (T 0 ω).coe_nonneg
  have hμ_eq : μ = (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [μ, ENNReal.ofReal_coe_nnreal] using
      integral_eq_lintegral_of_nonneg_ae hpos hXm.aestronglyMeasurable
  have hlt_top : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P ≠ ⊤ := by
    have hf := (hasFiniteIntegral_iff_ofReal hpos).mp hint.hasFiniteIntegral
    simpa only [ENNReal.ofReal_coe_nnreal] using hf.ne
  have hinv_eq : (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal = μ⁻¹ := by
    rw [ENNReal.toReal_inv, hμ_eq]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
  · refine Eventually.of_forall fun ω ↦ ?_
    simp only [mul_zero, NNReal.coe_zero, zero_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · have hpair : Pairwise (fun i j ↦ IndepFun (T i) (T j) P) :=
      fun i j hij ↦ ProbabilityTheory.iIndepFun.indepFun hindep (i := i) (j := j) hij
    filter_upwards [ae_tendsto_renewalCountNat_div hpair hid] with ω hω
    rw [hinv_eq] at hω
    have hdiv_top : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * c) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc
    have hcomp := (hω.comp hdiv_top).const_mul (c : ℝ)
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hc_ne : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
    simp only [Function.comp_def, NNReal.coe_mul, NNReal.coe_natCast, div_eq_mul_inv]
    field_simp [hn_ne, hc_ne]

/-- When `0 < μ = E[T_0]` and `1 / μ < κ`, the probability of `{L(n) > κ * n}` vanishes as
`n → ∞`. -/
theorem tendsto_measure_not_renewalCountNat_le_mul
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {κ : ℕ} (hκ : 1 / P[fun ω ↦ (T 0 ω : ℝ)] < (κ : ℝ)) :
    Tendsto (fun n : ℕ ↦
        P {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))})
      atTop (𝓝 0) := by
  have hμ_ne : P[fun ω ↦ (T 0 ω : ℝ)] ≠ 0 := hμ.ne'
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} := by
    filter_upwards [ae_tendsto_renewalCountNat_mul_div' hindep hid hzero hint 1] with ω hω
    simp only [mul_one, NNReal.coe_one] at hω
    filter_upwards [hω.eventually (gt_mem_nhds hκ), Filter.eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [not_not]
    exact ((div_lt_iff₀ hn_pos).mp hn).le
  refine tendsto_measure_zero_of_eventually_nmem' (fun n ↦ ?_) hae
  have heq : {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} =
      ((fun k : ℕ ↦ (k : ℝ)) ∘ renewalCountNat T (n : ℝ≥0)) ⁻¹'
        (Set.Iic ((κ : ℝ) * (n : ℝ)))ᶜ := by
    ext ω; simp
  rw [heq]
  exact (measurable_from_nat.comp_aemeasurable
    (aemeasurable_renewalCountNat (fun k ↦ (hid k).aemeasurable_fst) _)).nullMeasurable
    measurableSet_Iic.compl

/-- **Uniform functional renewal LLN for `genRandomTimeChange` on `[0, T₀]`**:
for any `0 < μ = E[T_0]`, `1 / μ < κ`, `T₀ : ℝ≥0`, and `r > 0`,
`sup_{t ≤ T₀} |Φ_n(t) - t / μ| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_genRandomTimeChange_sub
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {κ : ℕ} (hκ : 1 / P[fun ω ↦ (T 0 ω : ℝ)] < (κ : ℝ))
    (T₀ : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ≤ T₀,
        r ≤ |(genRandomTimeChange T κ (P[fun ω ↦ (T 0 ω : ℝ)]) n ω t : ℝ) -
          (t : ℝ) / (P[fun ω ↦ (T 0 ω : ℝ)])|})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((T₀ : ℝ) / (μ * (r / 2)))
  let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (le_max_right K₀ 1)
  have hmesh : (T₀ : ℝ) / (μ * (K : ℝ)) < r / 2 := by
    rw [div_lt_iff₀ (mul_pos hμ hK_pos)]
    have h1 : (T₀ : ℝ) / (μ * (r / 2)) < (K : ℝ) :=
      hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  let grid (j : ℕ) : ℝ≥0 := Real.toNNReal ((j : ℝ) / (K : ℝ) * (T₀ : ℝ))
  have hgrid_coe (j : ℕ) : (grid j : ℝ) = (j : ℝ) / (K : ℝ) * (T₀ : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hae_grid : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (K + 1),
      Tendsto (fun n : ℕ ↦ (renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ))
        atTop (𝓝 ((grid j : ℝ) / μ)) := by
    rw [eventually_all_finset]
    intro j _
    exact ae_tendsto_renewalCountNat_mul_div' hindep hid hzero hint (grid j)
  let B (n : ℕ) : Set Ω :=
    {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} ∪
    ⋃ j ∈ Finset.range (K + 1),
      {ω | r / 2 ≤ |(renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ) -
        (grid j : ℝ) / μ|}
  have hB_meas (n : ℕ) : NullMeasurableSet (B n) P := by
    refine NullMeasurableSet.union ?_ (NullMeasurableSet.iUnion fun j ↦
      NullMeasurableSet.iUnion fun _ ↦ ?_)
    · have heq : {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} =
          ((fun k : ℕ ↦ (k : ℝ)) ∘ renewalCountNat T (n : ℝ≥0)) ⁻¹'
            (Set.Iic ((κ : ℝ) * (n : ℝ)))ᶜ := by ext ω; simp
      rw [heq]
      exact (measurable_from_nat.comp_aemeasurable
        (aemeasurable_renewalCountNat (fun k ↦ (hid k).aemeasurable_fst) _)).nullMeasurable
        measurableSet_Iic.compl
    · have hLj : AEMeasurable (fun ω ↦ (renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ)) P :=
        measurable_from_nat.comp_aemeasurable
          (aemeasurable_renewalCountNat (fun k ↦ (hid k).aemeasurable_fst) _)
      exact ((continuous_abs.measurable.comp_aemeasurable
        ((hLj.div_const (n : ℝ)).sub aemeasurable_const)).nullMeasurable measurableSet_Ici)
  have hae_B : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ B n := by
    filter_upwards [hae_grid, ae_tendsto_renewalCountNat_mul_div' hindep hid hzero hint 1]
      with ω hgrid_ω h1_ω
    simp only [mul_one, NNReal.coe_one] at h1_ω
    have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (K + 1),
        |(renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ) - (grid j : ℝ) / μ| <
          r / 2 := by
      rw [eventually_all_finset]
      intro j hj
      exact (hgrid_ω j hj).eventually (Metric.ball_mem_nhds _ (half_pos hr))
    filter_upwards [hev_all, h1_ω.eventually (gt_mem_nhds hκ), Filter.eventually_ge_atTop 1]
      with n hn_grid hn1 hge1 hmem
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
    rcases hmem with hbad | hgrid_bad
    · exact hbad ((div_lt_iff₀ hn_pos).mp hn1).le
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hgrid_bad
      obtain ⟨hj_mem, hj_ge⟩ := Set.mem_iUnion.mp hj
      exact not_le.mpr (hn_grid j hj_mem) hj_ge
  have hB_lim : Tendsto (fun n : ℕ ↦ P (B n)) atTop (𝓝 0) :=
    tendsto_measure_zero_of_eventually_nmem' hB_meas hae_B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
  rintro ω ⟨t, ht, hr_le⟩
  by_cases hgood : (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ)
  · right
    have hphi_t : (genRandomTimeChange T κ μ n ω t : ℝ) =
        (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
      simp only [genRandomTimeChange_def, hgood, ↓reduceIte]
      exact Real.coe_toNNReal _ (by positivity)
    rw [hphi_t] at hr_le
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T₀) with rfl | hT₀_pos
    · have ht0 : t = 0 := le_antisymm ht bot_le
      have hg0 : grid 0 = 0 := by simp [grid]
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      rw [Set.mem_ofPred_eq, hg0]
      rw [ht0] at hr_le
      exact (by linarith : r / 2 ≤ r).trans hr_le
    · let j : ℕ := min ⌊(K : ℝ) * ((t : ℝ) / (T₀ : ℝ))⌋₊ (K - 1)
      have hj_lt_K : j < K :=
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (le_max_right K₀ 1) zero_lt_one)
      have hj1_mem : j + 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have hT₀_coe_pos : (0 : ℝ) < (T₀ : ℝ) := hT₀_pos
      have hj_le_t : grid j ≤ t := by
        rw [← NNReal.coe_le_coe, hgrid_coe]
        have h1 : (j : ℝ) ≤ (K : ℝ) * ((t : ℝ) / (T₀ : ℝ)) :=
          le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le (by positivity))
        calc (j : ℝ) / (K : ℝ) * (T₀ : ℝ)
          _ ≤ ((K : ℝ) * ((t : ℝ) / (T₀ : ℝ))) / (K : ℝ) * (T₀ : ℝ) := by gcongr
          _ = (t : ℝ) := by field_simp [hK_pos.ne', hT₀_coe_pos.ne']
      have ht_le_hj1 : t ≤ grid (j + 1) := by
        rw [← NNReal.coe_le_coe, hgrid_coe]
        rcases le_total ⌊(K : ℝ) * ((t : ℝ) / (T₀ : ℝ))⌋₊ (K - 1) with hmin | hmin
        · have hj_eq : j = ⌊(K : ℝ) * ((t : ℝ) / (T₀ : ℝ))⌋₊ := Nat.min_eq_left hmin
          have h1 : (K : ℝ) * ((t : ℝ) / (T₀ : ℝ)) < ((j + 1 : ℕ) : ℝ) := by
            rw [hj_eq, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one _
          calc (t : ℝ) = ((K : ℝ) * ((t : ℝ) / (T₀ : ℝ))) / (K : ℝ) * (T₀ : ℝ) := by
                field_simp [hK_pos.ne', hT₀_coe_pos.ne']
            _ ≤ ((j + 1 : ℕ) : ℝ) / (K : ℝ) * (T₀ : ℝ) := by gcongr
        · have hj_eq : j = K - 1 := Nat.min_eq_right hmin
          have hj1_eq : ((j + 1 : ℕ) : ℝ) = (K : ℝ) := by
            have : j + 1 = K := by omega
            exact_mod_cast this
          rw [hj1_eq, div_self hK_pos.ne', one_mul]
          exact NNReal.coe_le_coe.mpr ht
      have hL_mono1 : (renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ) ≤
          (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
        gcongr
        exact monotone_renewalCountNat T ω (mul_le_mul_of_nonneg_left hj_le_t bot_le)
      have hL_mono2 : (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) ≤
          (renewalCountNat T ((n : ℝ≥0) * grid (j + 1)) ω : ℝ) / (n : ℝ) := by
        gcongr
        exact monotone_renewalCountNat T ω (mul_le_mul_of_nonneg_left ht_le_hj1 bot_le)
      have hg_mono1 : (grid j : ℝ) / μ ≤ (t : ℝ) / μ :=
        div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hj_le_t) hμ.le
      have hg_mono2 : (t : ℝ) / μ ≤ (grid (j + 1) : ℝ) / μ :=
        div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr ht_le_hj1) hμ.le
      have hg_step : (grid (j + 1) : ℝ) / μ - (grid j : ℝ) / μ < r / 2 := by
        rw [hgrid_coe, hgrid_coe, Nat.cast_add, Nat.cast_one]
        have hdiff : (((j : ℝ) + 1) / (K : ℝ) * (T₀ : ℝ)) / μ -
            ((j : ℝ) / (K : ℝ) * (T₀ : ℝ)) / μ = (T₀ : ℝ) / (μ * (K : ℝ)) := by
          field_simp [hK_pos.ne', hμ.ne']
          ring
        rw [hdiff]
        exact hmesh
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hj_lt := abs_lt.mp (hnot j hj_mem)
      have hj1_lt := abs_lt.mp (hnot (j + 1) hj1_mem)
      have habs_lt : |(renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) - (t : ℝ) / μ| < r :=
        abs_lt.mpr ⟨by linarith [hj_lt.1, hL_mono1, hg_mono2, hg_step],
          by linarith [hj1_lt.2, hL_mono2, hg_mono1, hg_step]⟩
      linarith
  · exact Or.inl hgood

/-- **Uniform-in-probability vanishing of `R_n` on `unitInterval` for arbitrary `μ > 0`**
(`main.tex` lines 162–198): when `0 < μ = E[T_0]` and `E[T_0^p] < ∞` (`p > 2`),
`sup_{t ∈ [0, 1]} |R_n(t)| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_boundaryRemainder_unitInterval
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t : unitInterval, ε ≤ |boundaryRemainder T C n ω t|})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  let κ : ℕ := ⌊1 / μ⌋₊ + 1
  have hκ_pos : 0 < κ := Nat.succ_pos _
  have hκ : 1 / μ < (κ : ℝ) := by
    dsimp only [κ]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable
      (measurable_coe_nnreal_real.comp_aemeasurable (hid 0).aemeasurable_fst) hp ?_
    simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp
  have hnonexp : P {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop} = 0 :=
    ae_iff.mp (ae_tendsto_arrival_atTop hindep hid hzero)
  have hmul_top : Tendsto (fun n : ℕ ↦ κ * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hκ_pos)⟩
  have hmax_lim : Tendsto (fun n : ℕ ↦ P {ω | ε ≤ (|C| / √(n : ℝ)) *
      Finset.sup' (Finset.range (κ * n + 1)) Finset.nonempty_range_add_one
        (fun i ↦ (T i ω : ℝ))}) atTop (𝓝 0) := by
    have hbase := (tendsto_mul_sqrt_inv_finset_sup'_inMeasure hid hp hLp
      (|C| * √(κ : ℝ)) hε).comp hmul_top
    refine hbase.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine congrArg P (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    have hcoeff : |(|C| * √(κ : ℝ))| / √((κ * n : ℕ) : ℝ) = |C| / √(n : ℝ) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ |C| * √(κ : ℝ)), Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg κ)]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hκ_pos)).ne']
    rw [hcoeff]
  have hlim_sum : Tendsto (fun n : ℕ ↦
      P {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} +
      P {ω | ε ≤ (|C| / √(n : ℝ)) *
        Finset.sup' (Finset.range (κ * n + 1)) Finset.nonempty_range_add_one
          (fun i ↦ (T i ω : ℝ))})
      atTop (𝓝 0) := by
    simpa using
      (tendsto_measure_not_renewalCountNat_le_mul hindep hid hzero hint hμ hκ).add hmax_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E_nonexp := {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop}
  let E_bad := {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))}
  let E_max := {ω | ε ≤ (|C| / √(n : ℝ)) *
    Finset.sup' (Finset.range (κ * n + 1)) Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ))}
  have hsub : {ω | ∃ t : unitInterval, ε ≤ |boundaryRemainder T C n ω t|} ⊆
      E_nonexp ∪ (E_bad ∪ E_max) := by
    rintro ω ⟨t, hε_le⟩
    by_cases hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop
    · right
      by_cases hgood : (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ)
      · right
        have h1 := hε_le.trans (abs_boundaryRemainder_le_overshootMajorant hω C hn t.2.1)
        rw [overshootMajorant_def] at h1
        have ht_le : Real.toNNReal ((n : ℝ) * (t : ℝ)) ≤ (n : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg hn_pos.le t.2.1),
            NNReal.coe_natCast]
          nlinarith [t.2.2]
        have hidx_le : renewalCountNat T (Real.toNNReal ((n : ℝ) * (t : ℝ))) ω ≤ κ * n := by
          have hL_le : (renewalCountNat T (Real.toNNReal ((n : ℝ) * (t : ℝ))) ω : ℝ) ≤
              ((κ * n : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            exact (Nat.cast_le.mpr (monotone_renewalCountNat T ω ht_le)).trans hgood
          exact Nat.cast_le.mp hL_le
        have hidx_mem : renewalCountNat T (Real.toNNReal ((n : ℝ) * (t : ℝ))) ω ∈
            Finset.range (κ * n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Finset.le_sup' (fun i ↦ (T i ω : ℝ)) hidx_mem
      · exact Or.inl hgood
    · exact Or.inl hω
  calc P {ω | ∃ t : unitInterval, ε ≤ |boundaryRemainder T C n ω t|}
    _ ≤ P (E_nonexp ∪ (E_bad ∪ E_max)) := measure_mono hsub
    _ ≤ P E_nonexp + P (E_bad ∪ E_max) := measure_union_le _ _
    _ ≤ 0 + (P E_bad + P E_max) := by rw [hnonexp]; gcongr; exact measure_union_le _ _
    _ = P E_bad + P E_max := zero_add _

/-- **Random time-change substitution bound for `\tilde{W}_n`** (`main.tex` line 201):
`sup_{t ∈ [0, 1]} |\tilde{W}_n(Φ_n(t)) - \tilde{W}_n(t / μ)| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_pairedWalk_comp_genRandomTimeChange_sub
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {κ : ℕ} (hκ : 1 / P[fun ω ↦ (T 0 ω : ℝ)] < (κ : ℝ))
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t : unitInterval,
        ε ≤ |pairedWalk T C n ω
              (genRandomTimeChange T κ (P[fun ω ↦ (T 0 ω : ℝ)]) n ω ⟨(t : ℝ), t.2.1⟩) -
            pairedWalk T C n ω ((t : ℝ) / P[fun ω ↦ (T 0 ω : ℝ)])|})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable
      (measurable_coe_nnreal_real.comp_aemeasurable (hid 0).aemeasurable_fst) hp ?_
    simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp
  let τn : ℕ → Ω → ℝ≥0 → ℝ≥0 := fun n ω s ↦
    Real.toNNReal (μ * (genRandomTimeChange T κ μ n ω s : ℝ))
  have hτ : ∀ (T₀ : ℝ≥0) (r : ℝ), 0 < r →
      Tendsto (fun n ↦ P {ω | ∃ s ≤ T₀, r ≤ |(τn n ω s : ℝ) - (s : ℝ)|}) atTop (𝓝 0) := by
    intro T₀ r hr
    have hbase := tendstoInMeasure_sup_genRandomTimeChange_sub hindep hid hzero hint hμ hκ T₀
      (div_pos hr hμ)
    refine hbase.congr fun n ↦ ?_
    refine congrArg P (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq, τn, μ,
      Real.coe_toNNReal _ (mul_nonneg hμ.le (NNReal.coe_nonneg _))]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    have heq : P[fun ω ↦ (T 0 ω : ℝ)] *
        (genRandomTimeChange T κ (P[fun ω ↦ (T 0 ω : ℝ)]) n ω s : ℝ) - (s : ℝ) =
        P[fun ω ↦ (T 0 ω : ℝ)] *
          ((genRandomTimeChange T κ (P[fun ω ↦ (T 0 ω : ℝ)]) n ω s : ℝ) -
            (s : ℝ) / P[fun ω ↦ (T 0 ω : ℝ)]) := by
      field_simp [hμ.ne']
    rw [heq, abs_mul, abs_of_pos hμ, div_le_iff₀' hμ]
  have hsk := SkorokhodSpace.tendstoInMeasure_sup_abs_compTimeChange_sub
    (tendstoInDistribution_scaledPairedWalk hindep hid hp hLp hv hμ hC) hτ 1 hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsk
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
  rintro ω ⟨t, hε_le⟩
  let sNN : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
  refine ⟨sNN, Subtype.coe_le_coe.mp (unitInterval.le_one t), ?_⟩
  rw [scaledPairedWalk_apply, scaledPairedWalk_apply]
  dsimp only [τn]
  rw [Real.coe_toNNReal _ (mul_nonneg hμ.le (NNReal.coe_nonneg _))]
  have harg : (μ * (genRandomTimeChange T κ μ n ω sNN : ℝ)) / μ =
      (genRandomTimeChange T κ μ n ω sNN : ℝ) :=
    mul_div_cancel_left₀ _ hμ.ne'
  rw [harg]
  change ε ≤ |pairedWalk T C n ω
      (genRandomTimeChange T κ μ n ω ⟨(t : ℝ), unitInterval.nonneg t⟩) -
    pairedWalk T C n ω ((t : ℝ) / μ)|
  simpa only [μ] using hε_le

end GenRenewalLLN

/-! ### 2. Continuous broken-line approximation on `C(unitInterval, ℝ)` -/

section BrokenLineApprox

variable {Ω : Type*}

/-- Continuous piecewise-linear interpolation on `C(unitInterval, ℝ)` of the paired random walk
`\tilde{\tilde{W}}_n(t / μ)` with `k_n = max ⌊n / (2 * μ)⌋₊ 1` steps. -/
def evenDiffBrokenLine (T : ℕ → Ω → ℝ≥0) (C : ℝ) (μ : ℝ) (n : ℕ) (ω : Ω) :
    C(unitInterval, ℝ) :=
  (C / √(n : ℝ)) • brokenLine (max ⌊(n : ℝ) / (2 * μ)⌋₊ 1) (fun j ↦ evenDiff T j ω)

theorem evenDiffBrokenLine_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (μ : ℝ) (n : ℕ) (ω : Ω) :
    evenDiffBrokenLine T C μ n ω =
      (C / √(n : ℝ)) • brokenLine (max ⌊(n : ℝ) / (2 * μ)⌋₊ 1) (fun j ↦ evenDiff T j ω) := by
  rfl

@[simp, grind =]
theorem evenDiffBrokenLine_apply (T : ℕ → Ω → ℝ≥0) (C : ℝ) (μ : ℝ) (n : ℕ) (ω : Ω)
    (t : unitInterval) :
    evenDiffBrokenLine T C μ n ω t =
      (C / √(n : ℝ)) * brokenLine (max ⌊(n : ℝ) / (2 * μ)⌋₊ 1) (fun j ↦ evenDiff T j ω) t := by
  rfl

/-- `evenDiffBrokenLine T C μ n` is `AEMeasurable` into `C(unitInterval, ℝ)` whenever each `T j`
is `AEMeasurable`. -/
theorem aemeasurable_evenDiffBrokenLine [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, AEMeasurable (T k) P) (C : ℝ) (μ : ℝ) (n : ℕ) :
    AEMeasurable (evenDiffBrokenLine T C μ n) P := by
  let k : ℕ := max ⌊(n : ℝ) / (2 * μ)⌋₊ 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_max_right _ 1)
  have heven : ∀ j, AEMeasurable (evenDiff T j) P := fun j ↦ by
    rw [funext (evenDiff_def T j)]
    exact (measurable_coe_nnreal_real.comp_aemeasurable (hT (2 * j))).sub
      (measurable_coe_nnreal_real.comp_aemeasurable (hT (2 * j + 1)))
  have heq : evenDiffBrokenLine T C μ n =
      fun ω ↦ ((C / √(n : ℝ)) * √(k : ℝ)) • donskerWalk k (evenDiff T) ω := by
    ext ω t
    simp only [evenDiffBrokenLine_apply, donskerWalk_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_assoc (C / √(n : ℝ)),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne', mul_one]
  rw [heq]
  exact (continuous_const_smul _).aemeasurable.comp_aemeasurable (aemeasurable_donskerWalk heven)

private lemma floor_div_two' (x : ℝ) : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Nat.floor_of_nonpos (by linarith), Nat.floor_of_nonpos hx.le, Nat.zero_div]
  · refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ zero_lt_two]
      have h1 : ((⌊x⌋₊ / 2 * 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ 2)
      push_cast at h1
      exact h1.trans (Nat.floor_le hx)
    · rw [div_lt_iff₀ zero_lt_two]
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ⌊x⌋₊ + 1 ≤ 2 * (⌊x⌋₊ / 2 + 1) := by omega
      have h2' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * (⌊x⌋₊ / 2 + 1) : ℕ) := Nat.cast_le.mpr h2
      push_cast at h2' ⊢
      linarith

/-- **Donsker convergence of `evenDiffBrokenLine` (`main.tex` line 226)**:
the continuous broken-line interpolation of `\tilde{\tilde{W}}_n(t / μ)` converges weakly in
`ProbabilityMeasure C(unitInterval, ℝ)` to `stdWienerMeasure`. -/
theorem tendsto_evenDiffBrokenLine_stdWienerMeasure [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    {μ : ℝ} (hμ : 0 < μ) {C : ℝ} (hC : C ^ 2 = μ / Var[fun ω ↦ (T 0 ω : ℝ); P]) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun n : ℕ ↦ (P.map (evenDiffBrokenLine T C μ n)).toProbabilityMeasure)
      atTop (𝓝 stdWienerMeasure) := by
  let v : ℝ := Var[fun ω ↦ (T 0 ω : ℝ); P]
  let stdEven : ℝ := √(2 * v)
  have hσ : 0 < stdEven := Real.sqrt_pos.mpr (by positivity)
  have hvar_even : Var[evenDiff T 0; P] = stdEven ^ 2 := by
    rw [variance_evenDiff hindep hid hp hLp, Real.sq_sqrt (by positivity)]
  have hmean_even : P[evenDiff T 0] = 0 := integral_evenDiff_eq_zero hindep hid hp hLp
  let X : ℕ → Ω → ℝ := fun j ω ↦ stdEven⁻¹ * evenDiff T j ω
  have hX_indep : iIndepFun X P :=
    (iIndepFun_evenDiff hindep hid).comp (fun _ y ↦ stdEven⁻¹ * y) (fun _ ↦ by fun_prop)
  have hX_id : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    (identDistrib_evenDiff hindep hid j).comp (measurable_const.mul measurable_id)
  have hX_L2 : MemLp (X 0) 2 P := (memLp_two_evenDiff hindep hid hp hLp 0).const_mul stdEven⁻¹
  have hX_mean : P[X 0] = 0 := by
    simp only [X, integral_const_mul, hmean_even, mul_zero]
  have hX_var : Var[X 0; P] = (1 : ℝ≥0) := by
    rw [NNReal.coe_one, variance_const_mul, hvar_even, inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos hσ).ne']
  have hdonsk := tendsto_donskerWalk_wienerMeasure hX_indep hX_id hX_L2 hX_mean hX_var
  let k : ℕ → ℕ := fun n ↦ max ⌊(n : ℝ) / (2 * μ)⌋₊ 1
  have hk_top : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * μ)).eventually
        (Filter.Ici_mem_atTop (b : ℝ)))
    exact ⟨N, fun n hn ↦ le_trans (Nat.le_floor (hN n hn)) (le_max_left _ 1)⟩
  let sgnC : ℝ := if 0 ≤ C then 1 else -1
  have hsgnC_sq : sgnC ^ 2 = 1 := by
    dsimp only [sgnC]
    split_ifs <;> norm_num
  have hC_eq : C = sgnC * (√μ / √v) := by
    have hCv : (C * √v) ^ 2 = (√μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hμ.le, hC, div_mul_cancel₀ _ hv.ne']
    have habs : |C * √v| = √μ := by
      rw [← Real.sqrt_sq_eq_abs, hCv, Real.sqrt_sq (Real.sqrt_nonneg μ)]
    have hmul : C * √v = sgnC * √μ := by
      dsimp only [sgnC]
      split_ifs with hC0
      · rw [← abs_of_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)), habs, one_mul]
      · push Not at hC0
        rw [← neg_neg (C * √v),
          ← abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC0.le (Real.sqrt_nonneg _)), habs]
        ring
    calc C = (C * √v) / √v := (mul_div_cancel_right₀ C (Real.sqrt_pos.mpr hv).ne').symm
      _ = sgnC * (√μ / √v) := by rw [hmul]; ring
  let W : ℕ → Ω → C(unitInterval, ℝ) := fun n ω ↦ sgnC • donskerWalk (k n) X ω
  have hW_meas : ∀ n, AEMeasurable (W n) P := fun n ↦
    (continuous_const_smul sgnC).aemeasurable.comp_aemeasurable
      (aemeasurable_donskerWalk fun j ↦ (hX_id j).aemeasurable_fst)
  have hW_lim : Tendsto (fun n ↦ (P.map (W n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) := by
    have hcomp : Tendsto (fun n ↦ (P.map (donskerWalk (k n) X)).toProbabilityMeasure) atTop
        (𝓝 stdWienerMeasure) := by
      refine (hdonsk.comp hk_top).congr' (Eventually.of_forall fun _ ↦ ?_)
      exact ProbabilityMeasure.toMeasure_injective rfl
    have htid : TendstoInDistribution (fun n ω ↦ donskerWalk (k n) X ω) atTop id
        (fun _ ↦ P) (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
      refine ⟨fun n ↦ aemeasurable_donskerWalk fun j ↦ (hX_id j).aemeasurable_fst,
        aemeasurable_id, ?_⟩
      have hlim_eq : (⟨(stdWienerMeasure : Measure C(unitInterval, ℝ)).map id,
          inferInstance⟩ : ProbabilityMeasure C(unitInterval, ℝ)) = stdWienerMeasure :=
        ProbabilityMeasure.toMeasure_injective (by simp)
      rw [hlim_eq]
      exact hcomp
    have hmap := (htid.continuous_comp (continuous_const_smul sgnC)).tendsto
    have h1 : stdWienerMeasure.map (fun γ : C(unitInterval, ℝ) ↦ sgnC • γ) =
        stdWienerMeasure := by
      rw [map_smul_wienerMeasure, hsgnC_sq, Real.toNNReal_one, one_mul]
    have hwiener : (⟨(stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        ((fun γ : C(unitInterval, ℝ) ↦ sgnC • γ) ∘ id), inferInstance⟩ :
        ProbabilityMeasure C(unitInterval, ℝ)) = stdWienerMeasure := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      simpa [Function.comp_def] using congrArg ProbabilityMeasure.toMeasure h1
    rwa [hwiener] at hmap
  let c_seq : ℕ → Ω → ℝ := fun n _ ↦ √((2 * μ) * (k n : ℝ) / (n : ℝ))
  have hc_lim : Tendsto (fun n : ℕ ↦ √((2 * μ) * (k n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ (2 * μ) * (k n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 * μ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv0 tendsto_const_nhds ?_ ?_
      · obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * μ)).eventually
            (Filter.Ici_mem_atTop 1))
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
        have hge1 : 1 ≤ (n : ℝ) / (2 * μ) := hN n (le_trans (le_max_left N 1) hn)
        have hk_eq : k n = ⌊(n : ℝ) / (2 * μ)⌋₊ :=
          max_eq_left (Nat.le_floor (by exact_mod_cast hge1))
        have hfl_gt : (n : ℝ) / (2 * μ) - 1 < (k n : ℝ) := by
          rw [hk_eq]
          linarith [Nat.sub_one_lt_floor ((n : ℝ) / (2 * μ))]
        calc 1 - (2 * μ) / (n : ℝ)
          _ = ((2 * μ) * ((n : ℝ) / (2 * μ) - 1)) / (n : ℝ) := by
              field_simp [hμ.ne', hn_pos.ne']
          _ ≤ (2 * μ) * (k n : ℝ) / (n : ℝ) := by gcongr
      · obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * μ)).eventually
            (Filter.Ici_mem_atTop 1))
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
        have hge1 : 1 ≤ (n : ℝ) / (2 * μ) := hN n (le_trans (le_max_left N 1) hn)
        have hk_eq : k n = ⌊(n : ℝ) / (2 * μ)⌋₊ :=
          max_eq_left (Nat.le_floor (by exact_mod_cast hge1))
        have hfl_le : (k n : ℝ) ≤ (n : ℝ) / (2 * μ) := by
          rw [hk_eq]
          exact Nat.floor_le (by positivity)
        calc (2 * μ) * (k n : ℝ) / (n : ℝ)
          _ ≤ (2 * μ) * ((n : ℝ) / (2 * μ)) / (n : ℝ) := by gcongr
          _ = 1 := by field_simp [hμ.ne', hn_pos.ne']
    rw [← Real.sqrt_one]
    exact (Real.continuous_sqrt.tendsto 1).comp hratio
  have hslutsky := ProbabilityMeasure.tendsto_smul_of_tendsto_measure_abs_sub_ge (c := 1)
    hW_meas hW_lim (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr'
        ((hc_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦ ?_)
      have hemp : {ω : Ω | ε ≤ |√((2 * μ) * (k n : ℝ) / (n : ℝ)) - 1|} = ∅ :=
        Set.eq_empty_of_subset_empty fun _ h ↦ by
          rw [Set.mem_ofPred_eq] at h
          exact not_lt.mpr h (by simpa [Real.dist_eq] using hn)
      change (0 : ℝ≥0∞) = P {ω | ε ≤ |√((2 * μ) * (k n : ℝ) / (n : ℝ)) - 1|}
      rw [hemp, measure_empty]
  have hwiener1 : stdWienerMeasure.map (fun γ : C(unitInterval, ℝ) ↦ (1 : ℝ) • γ) =
      stdWienerMeasure := by
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective (by simp)
  rw [hwiener1] at hslutsky
  refine hslutsky.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (le_max_right _ 1)
  refine congrArg (fun f ↦ (P.map f).toProbabilityMeasure) (funext fun ω ↦ ?_)
  ext t
  simp only [W, X, evenDiffBrokenLine_apply, donskerWalk_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  have hbl_smul : brokenLine (k n) (fun j ↦ stdEven⁻¹ * evenDiff T j ω) t =
      stdEven⁻¹ * brokenLine (k n) (fun j ↦ evenDiff T j ω) t := by
    simp only [brokenLine_apply, ← Finset.mul_sum]
    ring
  rw [hbl_smul]
  have hcoeff : √((2 * μ) * (k n : ℝ) / (n : ℝ)) * (sgnC * ((√(k n : ℝ))⁻¹ * stdEven⁻¹)) =
      C / √(n : ℝ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hC_eq]
    dsimp only [stdEven]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr hμ).ne', (Real.sqrt_pos.mpr hv).ne',
      (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne']
  calc √((2 * μ) * (k n : ℝ) / (n : ℝ)) *
        (sgnC * ((√(k n : ℝ))⁻¹ * (stdEven⁻¹ * brokenLine (k n) (fun j ↦ evenDiff T j ω) t)))
    _ = (√((2 * μ) * (k n : ℝ) / (n : ℝ)) * (sgnC * ((√(k n : ℝ))⁻¹ * stdEven⁻¹))) *
          brokenLine (k n) (fun j ↦ evenDiff T j ω) t := by ring
    _ = (C / √(n : ℝ)) * brokenLine (max ⌊(n : ℝ) / (2 * μ)⌋₊ 1) (fun j ↦ evenDiff T j ω) t := by
          rw [hcoeff]

private lemma abs_brokenLine_sub_sum_evenDiff_le
    {x : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r) (t : unitInterval) :
    |brokenLine ⌊r⌋₊ x t - ∑ j ∈ Finset.range ⌊r * (t : ℝ)⌋₊, x j| ≤
      2 * |x ⌊(⌊r⌋₊ : ℝ) * (t : ℝ)⌋₊| := by
  let k : ℕ := ⌊r⌋₊
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.le_floor (by exact_mod_cast hr))
  let m₁ : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊
  let m₂ : ℕ := ⌊r * (t : ℝ)⌋₊
  have hm₁_le_m₂ : m₁ ≤ m₂ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (unitInterval.nonneg t))
  have hm₂_le_m₁ : m₂ ≤ m₁ + 1 := by
    refine Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg (by linarith)
      (unitInterval.nonneg t))).mpr ?_)
    have hr_lt : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
    have h1 : (k : ℝ) * (t : ℝ) < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    calc r * (t : ℝ) ≤ ((k : ℝ) + 1) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hr_lt.le (unitInterval.nonneg t)
      _ = (k : ℝ) * (t : ℝ) + (t : ℝ) := by ring
      _ ≤ (k : ℝ) * (t : ℝ) + 1 := by linarith [unitInterval.le_one t]
      _ < ((m₁ + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hbl := norm_brokenLine_sub_sum_range_le k x t
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbl
  rcases Nat.eq_or_lt_of_le hm₁_le_m₂ with h_eq | h_lt
  · dsimp only [k, m₁, m₂] at hbl h_eq
    rw [← h_eq]
    linarith [abs_nonneg (x ⌊(⌊r⌋₊ : ℝ) * (t : ℝ)⌋₊)]
  · have hm₂_eq : m₂ = m₁ + 1 := by omega
    have hsum : ∑ j ∈ Finset.range m₂, x j = ∑ j ∈ Finset.range m₁, x j + x m₁ := by
      rw [hm₂_eq, Finset.sum_range_succ]
    have htri : |brokenLine k x t - ∑ j ∈ Finset.range m₂, x j| ≤
        |brokenLine k x t - ∑ j ∈ Finset.range m₁, x j| + |x m₁| := by
      rw [hsum, show brokenLine k x t - (∑ j ∈ Finset.range m₁, x j + x m₁) =
        (brokenLine k x t - ∑ j ∈ Finset.range m₁, x j) - x m₁ by ring]
      exact abs_sub _ _
    dsimp only [k, m₁, m₂] at hbl htri
    linarith

/-- **Sup-norm convergence `‖X_n - evenDiffBrokenLine‖ → 0` in probability on
`C(unitInterval, ℝ)`** (`main.tex` lines 162–227): for any `0 < μ = E[T_0]`,
`E[T_0^p] < ∞` (`p > 2`), and `ε > 0`, `P {ω | ε ≤ ‖X_n ω - evenDiffBrokenLine T C μ n ω‖} → 0`. -/
theorem tendstoInMeasure_norm_kacStroockProcess_sub_evenDiffBrokenLine
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (hv : 0 < Var[fun ω ↦ (T 0 ω : ℝ); P])
    (hμ : 0 < P[fun ω ↦ (T 0 ω : ℝ)])
    {C : ℝ} (hC : C ^ 2 = P[fun ω ↦ (T 0 ω : ℝ)] / Var[fun ω ↦ (T 0 ω : ℝ); P])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε ≤ ‖kacStroockProcess T C n ω - evenDiffBrokenLine T C
        (P[fun ω ↦ (T 0 ω : ℝ)]) n ω‖})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  let κ : ℕ := ⌊1 / μ⌋₊ + 1
  have hκ_pos : 0 < κ := Nat.succ_pos _
  have hκ : 1 / μ < (κ : ℝ) := by
    dsimp only [κ]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable
      (measurable_coe_nnreal_real.comp_aemeasurable (hid 0).aemeasurable_fst) hp ?_
    simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp
  have hnonexp : P {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop} = 0 :=
    ae_iff.mp (ae_tendsto_arrival_atTop hindep hid hzero)
  let M_idx : ℕ := 2 * ⌊1 / μ⌋₊ + 3
  have hM_pos : 0 < M_idx := Nat.succ_pos _
  have hmul_top : Tendsto (fun n : ℕ ↦ M_idx * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hM_pos)⟩
  have hmax_lim : Tendsto (fun n : ℕ ↦ P {ω | ε / 4 ≤ (4 * |C| / √(n : ℝ)) *
      Finset.sup' (Finset.range (M_idx * n + 1)) Finset.nonempty_range_add_one
        (fun i ↦ (T i ω : ℝ))}) atTop (𝓝 0) := by
    have hbase := (tendsto_mul_sqrt_inv_finset_sup'_inMeasure hid hp hLp
      (4 * |C| * √(M_idx : ℝ)) (by positivity : 0 < ε / 4)).comp hmul_top
    refine hbase.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine congrArg P (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    have hcoeff : |4 * |C| * √(M_idx : ℝ)| / √((M_idx * n : ℕ) : ℝ) = 4 * |C| / √(n : ℝ) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * |C| * √(M_idx : ℝ)), Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg M_idx)]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM_pos)).ne']
    rw [hcoeff]
  have h1 := tendsto_measure_not_renewalCountNat_le_mul hindep hid hzero hint hμ hκ
  have h2 := tendstoInMeasure_sup_boundaryRemainder_unitInterval hindep hid hzero hp hLp hμ C
    (by positivity : 0 < ε / 4)
  have h3 := tendstoInMeasure_sup_pairedWalk_comp_genRandomTimeChange_sub hindep hid hzero hp hLp
    hv hμ hκ hC (by positivity : 0 < ε / 4)
  have h4 := tendstoInMeasure_sup_oddTermRemainder hid hp hLp C (Real.toNNReal (1 / μ))
    (by positivity : 0 < ε / 4)
  have hsum : Tendsto (fun n : ℕ ↦
      P {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))} +
      (P {ω | ∃ t : unitInterval, ε / 4 ≤ |boundaryRemainder T C n ω t|} +
      (P {ω | ∃ t : unitInterval, ε / 4 ≤ |pairedWalk T C n ω
          (genRandomTimeChange T κ μ n ω ⟨(t : ℝ), t.2.1⟩) -
        pairedWalk T C n ω ((t : ℝ) / μ)|} +
      (P {ω | ∃ s ≤ Real.toNNReal (1 / μ), ε / 4 ≤ |oddTermRemainder T C n ω s|} +
      P {ω | ε / 4 ≤ (4 * |C| / √(n : ℝ)) *
        Finset.sup' (Finset.range (M_idx * n + 1)) Finset.nonempty_range_add_one
          (fun i ↦ (T i ω : ℝ))})))) atTop (𝓝 0) := by
    simpa using h1.add (h2.add (h3.add (h4.add hmax_lim)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * μ)).eventually
      (Filter.Ici_mem_atTop 1))
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hge1 : 1 ≤ (n : ℝ) / (2 * μ) := hN₀ n (le_trans (le_max_left N₀ 1) hn)
  have hk_eq : max ⌊(n : ℝ) / (2 * μ)⌋₊ 1 = ⌊(n : ℝ) / (2 * μ)⌋₊ :=
    max_eq_left (Nat.le_floor (by exact_mod_cast hge1))
  let E0 := {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop}
  let E1 := {ω | ¬ ((renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ))}
  let E2 := {ω | ∃ t : unitInterval, ε / 4 ≤ |boundaryRemainder T C n ω t|}
  let E3 := {ω | ∃ t : unitInterval, ε / 4 ≤ |pairedWalk T C n ω
      (genRandomTimeChange T κ μ n ω ⟨(t : ℝ), t.2.1⟩) -
    pairedWalk T C n ω ((t : ℝ) / μ)|}
  let E4 := {ω | ∃ s ≤ Real.toNNReal (1 / μ), ε / 4 ≤ |oddTermRemainder T C n ω s|}
  let E5 := {ω | ε / 4 ≤ (4 * |C| / √(n : ℝ)) *
    Finset.sup' (Finset.range (M_idx * n + 1)) Finset.nonempty_range_add_one
      (fun i ↦ (T i ω : ℝ))}
  have hsub : {ω | ε ≤ ‖kacStroockProcess T C n ω - evenDiffBrokenLine T C μ n ω‖} ⊆
      E0 ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ E5)))) := by
    intro ω hnorm
    rw [Set.mem_ofPred_eq] at hnorm
    have hex : ∃ t : unitInterval,
        ε ≤ |kacStroockProcess T C n ω t - evenDiffBrokenLine T C μ n ω t| := by
      by_contra hnot
      push Not at hnot
      have hlt : ‖kacStroockProcess T C n ω - evenDiffBrokenLine T C μ n ω‖ < ε :=
        (ContinuousMap.norm_lt_iff _ hε).mpr fun t ↦ by
          simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using hnot t
      linarith
    obtain ⟨t, ht_ge⟩ := hex
    by_cases hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop
    · right
      by_cases hgood : (renewalCountNat T (n : ℝ≥0) ω : ℝ) ≤ (κ : ℝ) * (n : ℝ)
      · right
        let tNN : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
        have hdecomp : kacStroockProcess T C n ω t - evenDiffBrokenLine T C μ n ω t =
            boundaryRemainder T C n ω t +
            (pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) -
              pairedWalk T C n ω ((t : ℝ) / μ)) +
            oddTermRemainder T C n ω ((t : ℝ) / μ) +
            (C * evenDiffWalk T n ω ((t : ℝ) / μ) - evenDiffBrokenLine T C μ n ω t) := by
          have h1_eq : kacStroockProcess T C n ω t =
              randomSumPart T C n ω t + boundaryRemainder T C n ω t := by
            rw [kacStroockProcess_apply]
            exact kacStroockEval_eq_randomSumPart_add_boundaryRemainder hω C hn1
              (unitInterval.nonneg t)
          have h2_eq : randomSumPart T C n ω t =
              pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) := by
            rw [randomSumPart_def, pairedWalk_def, genRandomTimeChange_def]
            simp only [hgood, ↓reduceIte]
            have hfl_eq : ⌊(n : ℝ) * (Real.toNNReal
                ((renewalCountNat T ((n : ℝ≥0) * tNN) ω : ℝ) / (n : ℝ)) : ℝ)⌋₊ =
                renewalCountNat T (Real.toNNReal ((n : ℝ) * (t : ℝ))) ω := by
              rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hn_pos.ne',
                Nat.floor_natCast]
              have hnn : (n : ℝ≥0) * tNN = Real.toNNReal ((n : ℝ) * (t : ℝ)) := by
                ext
                rw [NNReal.coe_mul, NNReal.coe_natCast,
                  Real.coe_toNNReal _ (mul_nonneg hn_pos.le (unitInterval.nonneg t))]
                rfl
              exact congrArg (renewalCountNat T · ω) hnn
            rw [hfl_eq]
          rw [h1_eq, h2_eq,
            pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder T C n ω ((t : ℝ) / μ)]
          ring
        have htri : |kacStroockProcess T C n ω t - evenDiffBrokenLine T C μ n ω t| ≤
            |boundaryRemainder T C n ω t| +
            |pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) -
              pairedWalk T C n ω ((t : ℝ) / μ)| +
            |oddTermRemainder T C n ω ((t : ℝ) / μ)| +
            |C * evenDiffWalk T n ω ((t : ℝ) / μ) - evenDiffBrokenLine T C μ n ω t| := by
          rw [hdecomp]
          linarith [abs_add_le
            (boundaryRemainder T C n ω t +
              (pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) -
                pairedWalk T C n ω ((t : ℝ) / μ)) +
              oddTermRemainder T C n ω ((t : ℝ) / μ))
            (C * evenDiffWalk T n ω ((t : ℝ) / μ) - evenDiffBrokenLine T C μ n ω t),
            abs_add_le
              (boundaryRemainder T C n ω t +
                (pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) -
                  pairedWalk T C n ω ((t : ℝ) / μ)))
              (oddTermRemainder T C n ω ((t : ℝ) / μ)),
            abs_add_le (boundaryRemainder T C n ω t)
              (pairedWalk T C n ω (genRandomTimeChange T κ μ n ω tNN) -
                pairedWalk T C n ω ((t : ℝ) / μ))]
        by_cases hE2 : ε / 4 ≤ |boundaryRemainder T C n ω t|
        · exact Or.inl ⟨t, hE2⟩
        · right
          by_cases hE3 : ε / 4 ≤ |pairedWalk T C n ω
              (genRandomTimeChange T κ μ n ω tNN) -
              pairedWalk T C n ω ((t : ℝ) / μ)|
          · exact Or.inl ⟨t, hE3⟩
          · right
            let s : ℝ≥0 := Real.toNNReal ((t : ℝ) / μ)
            have hs_le : s ≤ Real.toNNReal (1 / μ) :=
              Real.toNNReal_mono (div_le_div_of_nonneg_right (unitInterval.le_one t) hμ.le)
            have hs_coe : (s : ℝ) = (t : ℝ) / μ :=
              Real.coe_toNNReal _ (div_nonneg (unitInterval.nonneg t) hμ.le)
            by_cases hE4 : ε / 4 ≤ |oddTermRemainder T C n ω ((t : ℝ) / μ)|
            · exact Or.inl ⟨s, hs_le, by rwa [hs_coe]⟩
            · right
              push Not at hE2 hE3 hE4
              have hE5_ge : ε / 4 ≤
                  |C * evenDiffWalk T n ω ((t : ℝ) / μ) - evenDiffBrokenLine T C μ n ω t| := by
                linarith
              rw [evenDiffWalk_def, evenDiffBrokenLine_apply, hk_eq] at hE5_ge
              have hfl : ⌊(n : ℝ) * ((t : ℝ) / μ)⌋₊ / 2 =
                  ⌊((n : ℝ) / (2 * μ)) * (t : ℝ)⌋₊ := by
                rw [show ((n : ℝ) / (2 * μ)) * (t : ℝ) = ((n : ℝ) * ((t : ℝ) / μ)) / 2 by ring,
                  floor_div_two']
              rw [hfl, show C * ((1 / √(n : ℝ)) *
                    ∑ j ∈ Finset.range ⌊((n : ℝ) / (2 * μ)) * (t : ℝ)⌋₊, evenDiff T j ω) -
                  (C / √(n : ℝ)) *
                    brokenLine ⌊(n : ℝ) / (2 * μ)⌋₊ (fun j ↦ evenDiff T j ω) t =
                  (C / √(n : ℝ)) *
                    (∑ j ∈ Finset.range ⌊((n : ℝ) / (2 * μ)) * (t : ℝ)⌋₊, evenDiff T j ω -
                      brokenLine ⌊(n : ℝ) / (2 * μ)⌋₊ (fun j ↦ evenDiff T j ω) t) by ring,
                abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm] at hE5_ge
              have hbl_bd := abs_brokenLine_sub_sum_evenDiff_le
                (x := fun j ↦ evenDiff T j ω) hge1 t
              let k_fl : ℕ := ⌊(n : ℝ) / (2 * μ)⌋₊
              have hm1_le : ⌊(k_fl : ℝ) * (t : ℝ)⌋₊ ≤ k_fl :=
                Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
                  (unitInterval.le_one t))
              have hk_fl_lt : (k_fl : ℝ) < (n : ℝ) * (1 / μ) := by
                have h1 : (k_fl : ℝ) ≤ (n : ℝ) / (2 * μ) := Nat.floor_le (by positivity)
                have h2 : (n : ℝ) / (2 * μ) < (n : ℝ) * (1 / μ) := by
                  rw [div_lt_iff₀ (by positivity)]
                  calc (n : ℝ) < (n : ℝ) * 2 := by linarith
                    _ = (n : ℝ) * (1 / μ) * (2 * μ) := by
                        field_simp [hμ.ne']
                        exact (div_self hμ.ne').symm
                linarith
              have hidx_bound (m : ℕ) (hm : m ≤ k_fl) : 2 * m + 1 ≤ M_idx * n := by
                have hm_lt : (m : ℝ) < (n : ℝ) * (1 / μ) :=
                  lt_of_le_of_lt (Nat.cast_le.mpr hm) hk_fl_lt
                have hM_gt : 2 * (1 / μ) + 1 < (M_idx : ℝ) := by
                  dsimp only [M_idx]
                  push_cast
                  linarith [Nat.lt_floor_add_one (1 / μ)]
                have hreal : ((2 * m + 1 : ℕ) : ℝ) < ((M_idx * n : ℕ) : ℝ) := by
                  push_cast
                  nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
                exact (Nat.cast_lt.mp hreal).le
              have heven_le (m : ℕ) (hm : m ≤ k_fl) :
                  |evenDiff T m ω| ≤ 2 * Finset.sup' (Finset.range (M_idx * n + 1))
                    Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ)) := by
                rw [evenDiff_def]
                have htri_e : |(T (2 * m) ω : ℝ) - (T (2 * m + 1) ω : ℝ)| ≤
                    (T (2 * m) ω : ℝ) + (T (2 * m + 1) ω : ℝ) := by
                  simpa [abs_of_nonneg (T _ ω).coe_nonneg] using
                    abs_sub (T (2 * m) ω : ℝ) (T (2 * m + 1) ω : ℝ)
                have hm_mem1 : 2 * m ∈ Finset.range (M_idx * n + 1) :=
                  Finset.mem_range.mpr (by have := hidx_bound m hm; omega)
                have hm_mem2 : 2 * m + 1 ∈ Finset.range (M_idx * n + 1) :=
                  Finset.mem_range.mpr (by have := hidx_bound m hm; omega)
                linarith [Finset.le_sup' (fun i ↦ (T i ω : ℝ)) hm_mem1,
                  Finset.le_sup' (fun i ↦ (T i ω : ℝ)) hm_mem2]
              have h4_bd : 2 * |evenDiff T ⌊(k_fl : ℝ) * (t : ℝ)⌋₊ ω| ≤
                  4 * Finset.sup' (Finset.range (M_idx * n + 1))
                    Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ)) := by
                linarith [heven_le _ hm1_le]
              refine hE5_ge.trans ?_
              have hmul_bd := mul_le_mul_of_nonneg_left (hbl_bd.trans h4_bd)
                (div_nonneg (abs_nonneg C) (Real.sqrt_nonneg (n : ℝ)))
              convert hmul_bd using 1
              ring
      · exact Or.inl hgood
    · exact Or.inl hω
  calc P {ω | ε ≤ ‖kacStroockProcess T C n ω - evenDiffBrokenLine T C μ n ω‖}
    _ ≤ P (E0 ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ E5))))) := measure_mono hsub
    _ ≤ P E0 + P (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ E5)))) := measure_union_le _ _
    _ ≤ 0 + (P E1 + P (E2 ∪ (E3 ∪ (E4 ∪ E5)))) := by
        rw [hnonexp]; gcongr; exact measure_union_le _ _
    _ ≤ 0 + (P E1 + (P E2 + P (E3 ∪ (E4 ∪ E5)))) := by gcongr; exact measure_union_le _ _
    _ ≤ 0 + (P E1 + (P E2 + (P E3 + P (E4 ∪ E5)))) := by gcongr; exact measure_union_le _ _
    _ ≤ 0 + (P E1 + (P E2 + (P E3 + (P E4 + P E5)))) := by gcongr; exact measure_union_le _ _
    _ = P E1 + (P E2 + (P E3 + (P E4 + P E5))) := zero_add _

end BrokenLineApprox

end Papers.arxiv_2511_17281


