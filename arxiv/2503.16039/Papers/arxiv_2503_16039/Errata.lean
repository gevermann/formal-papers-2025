module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldEquilibriumInfinite
public import Papers.arxiv_2503_16039.MultiAgentLimit

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Papers.arxiv_2503_16039.MeyerMarket

/-!
# Formalized Source Discrepancy Counterexamples (`arXiv:2503.16039v4`)

Self-contained counterexample and divergence theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) documenting the four statement discrepancies and missing
integrability hypotheses in `main.tex` (`arXiv:2503.16039v4`)
that are resolved in `Papers/arxiv_2503_16039/`:

* **Note 1 (`erratum2_slln_and_limit_fail_without_vol_L1`)**: explicit continuum type family
  satisfying all literal printed integrability conditions of `Lemma 2.11` (`\label{lemma:limit}`,
  `main.tex:579–592`) for which `(τ t).σ * π t 0 ∉ L¹(𝕋)` and, under `HasLimitDrivers`, both the
  idiosyncratic Brownian average (`main.tex:626`) and `limitPeerGeomMeanWealth` fail to converge
  almost surely (`∀ᵐ ω ∂P, ¬ Tendsto ...`).
* **Note 2 (`erratum3_no_majorant_over_full_admissiblePosRange`)**: under `Assumption 3.1`
  (`IsAdmissibleMFTypeDist`) in full, no `ν`-integrable function `g` can dominate
  `‖relUtilityReal α θ (1 + φ * η e) (mfMeanJump ...) - relUtilityReal α θ 1 1‖` uniformly over
  `φ ∈ mfAdmissiblePosRange` (`Φ^t(0)` as printed in `Lemma 3.8(iv)`, `main.tex:912–916`), whereas
  `mf_tools_utility_majorant` holds on the compact strategy range `mfBarPhi` (`\bar{Φ}^t(0)`).
* **Note 3 (`erratum5_printed_twoTypeI_not_disjoint_and_signalMeasure_ne`)**: the literal
  printed interval `I(-1) = [-1, 0.5)` (`main.tex:1205`) overlaps `I(-0.5)` and `I(0.5)` and
  violates the signal-frequency formula `\mu^t(\{-1\}) = \lambda p_s^t \nu^c(I(-1))`
  (`main.tex:1211`), whereas `twoTypeI (-1) = [-1, -0.5)` satisfies it.
* **Note 4 (`erratum6a_infinite_support_utility_not_integrable` and
  `erratum6b_mfMeanJump_exceeds_log_bound`)**:
  - `(a)` Continuum type family satisfying `¬ HasFiniteMeasureSupport volume` and `Assumption 3.1`
    (`IsAdmissibleMFTypeDist`) in full whose initial relative utility `u_t(x₀^t, \bar{x}_0)` is
    not `L¹(𝕋)`-integrable (`Theorem 3.10`, `main.tex:1021` / `Theorem 3.13`, `main.tex:1113`).
  - `(b)` Explicit jump bound `C_bar = log 2 > 0` for which `|log(1 + π η)| ≤ C_bar` holds
    everywhere yet `mfMeanJump = 3 / 2 > C_bar`, confirming the exponential upper bound
    `exp(C_bar)` in `Lemma 3.12` (`\label{lemma:K}`, `main.tex:1106`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Shared Harmonic Divergence Helper on `unitInterval` -/

section HarmonicHelpers

private lemma not_summable_const_mul_inv_add {c : ℝ} (hc : 0 < c) (k₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ c * ((k : ℝ) + (k₀ : ℝ))⁻¹) := by
  intro hsum
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + (k₀ : ℝ))⁻¹) :=
    (summable_mul_left_iff hc.ne').mp hsum
  have h2 : Summable (fun k : ℕ ↦ (((k + k₀ : ℕ) : ℝ))⁻¹) := by
    simpa [Nat.cast_add] using h1
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff k₀).mp h2)

private lemma unitInterval_volume_Ioc {a b : unitInterval} (hab : a ≤ b) :
    (volume : Measure unitInterval) (Set.Ioc a b) =
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  have heq : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext x; simp [and_comm]
  rw [heq, measure_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top _ _), unitInterval.volume_Iic, unitInterval.volume_Iic,
    ENNReal.ofReal_sub _ a.2.1]

private lemma not_integrable_unitInterval_of_ge_inv {f : unitInterval → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ u : unitInterval, 0 < (u : ℝ) → c * (u : ℝ)⁻¹ ≤ f u) :
    ¬ Integrable f volume := by
  intro hf
  let aPt (k : ℕ) : unitInterval :=
    ⟨((k : ℝ) + 2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  let bPt (k : ℕ) : unitInterval :=
    ⟨((k : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  let Ik (k : ℕ) : Set unitInterval := Set.Ioc (aPt k) (bPt k)
  have hdisj : Pairwise fun i j ↦ Disjoint (Ik i) (Ik j) := by
    intro i j hij
    rw [Set.disjoint_iff]
    rintro u ⟨⟨hai, hbi⟩, ⟨haj, hbj⟩⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_le : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by
        have hsucc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      have hle_inv : (bPt j : ℝ) ≤ (aPt i : ℝ) :=
        inv_anti₀ (by positivity) hij_le
      exact absurd (lt_of_lt_of_le hai (le_trans hbj hle_inv)) (lt_irrefl _)
    · have hji_le : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by
        have hsucc : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
      have hle_inv : (bPt i : ℝ) ≤ (aPt j : ℝ) :=
        inv_anti₀ (by positivity) hji_le
      exact absurd (lt_of_lt_of_le haj (le_trans hbi hle_inv)) (lt_irrefl _)
  have hterm (k : ℕ) :
      ENNReal.ofReal (c * ((k : ℝ) + 2)⁻¹) ≤ ∫⁻ u in Ik k, ‖f u‖ₑ ∂volume := by
    have hab : aPt k ≤ bPt k := show (aPt k : ℝ) ≤ (bPt k : ℝ) from
      inv_anti₀ (by positivity) (by linarith)
    have hlow : ∀ u ∈ Ik k, ENNReal.ofReal (c * ((k : ℝ) + 1)) ≤ ‖f u‖ₑ := by
      intro u ⟨hau, hbu⟩
      have hu_pos : 0 < (u : ℝ) := lt_trans (by dsimp [aPt]; positivity) hau
      have hinv : (k : ℝ) + 1 ≤ (u : ℝ)⁻¹ := by
        have h1 : (u : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := hbu
        exact (le_inv_comm₀ (a := (k : ℝ) + 1) (by positivity) hu_pos).mpr h1
      have hfu : c * ((k : ℝ) + 1) ≤ f u :=
        (mul_le_mul_of_nonneg_left hinv hc.le).trans (hge u hu_pos)
      have hfu_nn : 0 ≤ f u := le_trans (by positivity) hfu
      rw [Real.eNorm_eq_ofReal hfu_nn]
      exact ENNReal.ofReal_le_ofReal hfu
    calc ENNReal.ofReal (c * ((k : ℝ) + 2)⁻¹)
        = ENNReal.ofReal (c * ((k : ℝ) + 1)) *
            ENNReal.ofReal (((bPt k : ℝ) - (aPt k : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [aPt, bPt]
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [h1, h2]; ring
      _ = ENNReal.ofReal (c * ((k : ℝ) + 1)) * (volume : Measure unitInterval) (Ik k) := by
          rw [unitInterval_volume_Ioc hab]
      _ = ∫⁻ _ in Ik k, ENNReal.ofReal (c * ((k : ℝ) + 1)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in Ik k, ‖f u‖ₑ ∂volume := setLIntegral_mono' measurableSet_Ioc hlow
  have hsum_le (N : ℕ) :
      ∑ k ∈ Finset.range N, ENNReal.ofReal (c * ((k : ℝ) + 2)⁻¹) ≤ ∫⁻ u, ‖f u‖ₑ ∂volume := by
    calc ∑ k ∈ Finset.range N, ENNReal.ofReal (c * ((k : ℝ) + 2)⁻¹)
        ≤ ∑ k ∈ Finset.range N, ∫⁻ u in Ik k, ‖f u‖ₑ ∂volume :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫⁻ u in ⋃ k ∈ Finset.range N, Ik k, ‖f u‖ₑ ∂volume :=
          (lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ u, ‖f u‖ₑ ∂volume := setLIntegral_le_lintegral _ _
  have htsum_lt : (∑' k : ℕ, ENNReal.ofReal (c * ((k : ℝ) + 2)⁻¹)) < ⊤ :=
    (ENNReal.tsum_eq_iSup_nat.trans_le (iSup_le hsum_le)).trans_lt hf.hasFiniteIntegral
  have hsummable : Summable (fun k : ℕ ↦ c * ((k : ℝ) + 2)⁻¹) :=
    (ENNReal.summable_toReal htsum_lt.ne).congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
  exact not_summable_const_mul_inv_add hc 2 (by simpa using hsummable)

end HarmonicHelpers

/-! ### 2. Note 1: Missing `L¹(𝕋)` Idiosyncratic Volatility in Lemma 2.11 (`main.tex:579–592`) -/

section Erratum2

/-- Unbounded idiosyncratic volatility `σ(t) = t⁻¹` on `(0, 1]` (`0` at `t = 0`). -/
def erratum2Vol (t : unitInterval) : ℝ :=
  if (t : ℝ) = 0 then 0 else (t : ℝ)⁻¹

/-- Continuum investor-type family on `unitInterval` whose drift cancels `(1/2) σ(t)² π(0)²`
identically at `π(t, 0) = 1/2`. -/
def erratum2Type (t : unitInterval) : InvestorType (Bool × Bool) where
  x₀ := 1
  r := (1 / 8 : ℝ) * erratum2Vol t ^ 2
  κ := (1 / 8 : ℝ) * erratum2Vol t ^ 2
  σ := erratum2Vol t
  σ₀ := 0
  η := fun _ ↦ 0
  ζ := fun _ ↦ 0
  α := 2
  θ := 0
  η_meas := measurable_const
  ζ_meas := measurable_const
  x₀_pos := one_pos
  σ_nonneg := by
    dsimp [erratum2Vol]; split_ifs with h0
    · exact le_rfl
    · exact inv_nonneg.mpr t.2.1
  σ₀_nonneg := le_rfl
  α_pos := by norm_num
  α_ne_one := by norm_num
  θ_nonneg := le_rfl
  θ_le_one := zero_le_one

/-- Signal-driven strategy `π(t, 0) = 1/2` (`0` for `z ≠ 0`) for Note 1. -/
def erratum2Pi (_ : unitInterval) (z : ℝ) : ℝ :=
  if z = 0 then (1 / 2 : ℝ) else 0

theorem erratum2_isMeasurableTypeParam : IsMeasurableTypeParam erratum2Type := by
  have hvol : Measurable erratum2Vol :=
    Measurable.ite (continuous_subtype_val.measurable (measurableSet_singleton 0))
      measurable_const continuous_subtype_val.measurable.inv
  rw [isMeasurableTypeParam_iff]
  exact ⟨measurable_const, measurable_const.mul (hvol.pow_const 2),
    measurable_const.mul (hvol.pow_const 2), hvol, measurable_const, measurable_const,
    measurable_const, measurable_const, measurable_const⟩

theorem measurable_uncurry_erratum2Pi : Measurable (Function.uncurry erratum2Pi) :=
  Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const measurable_const

private lemma not_tendsto_erase_zero_of_frequently_ge {a : ℕ → ℝ}
    (hfreq : ∀ N : ℕ, ∃ n ≥ N, ((n : ℝ) + 1) ≤ |a (n + 1)|) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ (Finset.range (n + 1)).erase 0, a j)
        atTop (𝓝 0) := by
  intro htend
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      ∑ j ∈ (Finset.range (n + 2)).erase 0, a j) atTop (𝓝 0) := by
    refine (htend.comp (tendsto_add_atTop_nat 1)).congr' (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]; push_cast; rfl
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hinv
    refine hinv.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      ∑ j ∈ (Finset.range (n + 1)).erase 0, a j) atTop (𝓝 0) := by
    have hm := hratio.mul htend
    rw [mul_zero] at hm
    refine hm.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have hdiff : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * a (n + 1)) atTop (𝓝 0) := by
    have hs := h1.sub h2
    rw [sub_zero] at hs
    refine hs.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have her : (Finset.range (n + 2)).erase 0 =
        insert (n + 1) ((Finset.range (n + 1)).erase 0) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      omega
    have hnmem : n + 1 ∉ (Finset.range (n + 1)).erase 0 := by simp
    rw [her, Finset.sum_insert hnmem]; ring
  have hev := (tendsto_order.mp hdiff.abs).2 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hnN, hge⟩ := hfreq N
  have hlt := hN n hnN
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))] at hlt
  have : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1)⁻¹ * |a (n + 1)| :=
    mul_le_mul_of_nonneg_left hge (by positivity)
  rw [inv_mul_cancel₀ (by positivity)] at this
  linarith

/-- **Note 1 counterexample (`Lemma 2.11`, `main.tex:579–592`)**:
all three literal printed integrability assumptions of Lemma 2.11 (`\log x_0 \in L^1(\mathbb{T})`,
drift `\in L^1(\mathbb{T})`, and jump log `\in L^1(\mathbb{T} \otimes \nu^i)`) hold for
`(erratum2Type, erratum2Pi)`, and `HasLimitDrivers` is inhabited on a probability space `(Ω, P)`,
yet `(erratum2Type t).σ * erratum2Pi t 0 ∉ L¹(𝕋)` and, `P`-almost surely, neither the
idiosyncratic Brownian average (`main.tex:626`) nor `limitPeerGeomMeanWealth` converges. -/
theorem erratum2_slln_and_limit_fail_without_vol_L1 :
    let 𝕋 := (volume : Measure unitInterval)
    let νc := twoTypeDist 0.5
    let νi := twoTypeDist 0.5
    Integrable (fun t ↦ Real.log (erratum2Type t).x₀) 𝕋 ∧
    Integrable (fun t ↦ (erratum2Type t).r +
      erratum2Pi t 0 * ((erratum2Type t).κ - (erratum2Type t).r) -
      (1 / 2 : ℝ) * ((erratum2Type t).σ ^ 2 + (erratum2Type t).σ₀ ^ 2) *
        (erratum2Pi t 0) ^ 2) 𝕋 ∧
    (∀ ec : Bool, Integrable (fun q : unitInterval × Bool ↦
      Real.log (1 + erratum2Pi q.1 ((erratum2Type q.1).ζ (ec, q.2)) *
        (erratum2Type q.1).η (ec, q.2))) (𝕋.prod νi)) ∧
    ¬ Integrable (fun t ↦ (erratum2Type t).σ * erratum2Pi t 0) 𝕋 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (type_seq : ℕ → Ω → unitInterval)
      (B : Option ℕ → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × (Bool × InfiniteIdioSpace Bool)))
      (hdrv : HasLimitDrivers P ℱ 𝕋 type_seq B N 1 νc νi),
      (∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ (Finset.range (n + 1)).erase 0,
          ((erratum2Type (type_seq j ω)).σ * erratum2Pi (type_seq j ω) 0) * B (some j) 1 ω)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ ↦
        limitPeerGeomMeanWealth hdrv.isFilteredIndepPreBrownian N erratum2Type type_seq
          erratum2Pi 0 n 1 ω)
        atTop (𝓝 (mfMeanX0 𝕋 erratum2Type *
          Real.exp (mfMeanDrift 𝕋 erratum2Type erratum2Pi * (1 : ℝ) +
            mfMeanCommonVol 𝕋 erratum2Type erratum2Pi * B none 1 ω +
            ∫ r in Set.Ioc 0 1 ×ˢ Set.univ,
              Real.log (mfMeanJump 𝕋 νi erratum2Type erratum2Pi r.2)
                ∂(mfCommonPoisson N ω))))) := by
  dsimp only
  let 𝕋 := (volume : Measure unitInterval)
  let νc := twoTypeDist 0.5
  let νi := twoTypeDist 0.5
  have : IsProbabilityMeasure νc := isProbabilityMeasure_twoTypeDist (by norm_num)
  have : IsProbabilityMeasure νi := isProbabilityMeasure_twoTypeDist (by norm_num)
  have hx0_int : Integrable (fun t ↦ Real.log (erratum2Type t).x₀) 𝕋 := by
    simp [erratum2Type]
  have hdrift_zero : (fun t : unitInterval ↦ (erratum2Type t).r +
      erratum2Pi t 0 * ((erratum2Type t).κ - (erratum2Type t).r) -
      (1 / 2 : ℝ) * ((erratum2Type t).σ ^ 2 + (erratum2Type t).σ₀ ^ 2) *
        (erratum2Pi t 0) ^ 2) = 0 := by
    ext t; simp [erratum2Type, erratum2Pi]; ring
  have hdrift_int : Integrable (fun t ↦ (erratum2Type t).r +
      erratum2Pi t 0 * ((erratum2Type t).κ - (erratum2Type t).r) -
      (1 / 2 : ℝ) * ((erratum2Type t).σ ^ 2 + (erratum2Type t).σ₀ ^ 2) *
        (erratum2Pi t 0) ^ 2) 𝕋 := by
    rw [hdrift_zero]; exact integrable_zero _ _ _
  have hjump_int (ec : Bool) : Integrable (fun q : unitInterval × Bool ↦
      Real.log (1 + erratum2Pi q.1 ((erratum2Type q.1).ζ (ec, q.2)) *
        (erratum2Type q.1).η (ec, q.2))) (𝕋.prod νi) := by
    simp [erratum2Type]
  obtain ⟨Ω, mΩ, P, ℱ, type_seq, B, N, hdrv⟩ := exists_limit_drivers 𝕋 1 νc νi
  have hP := hdrv.isProbabilityMeasure
  have hB := hdrv.isFilteredIndepPreBrownian
  -- Independent rectangle events `R_n n = E_U n ∩ E_V n` directly on `(Ω, P)`.
  let u_n (n : ℕ) : unitInterval :=
    ⟨(2 * ((n : ℝ) + 1))⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  let E_U (n : ℕ) : Set Ω := (type_seq (n + 1)) ⁻¹' Set.Ioc (0 : unitInterval) (u_n n)
  let E_V (n : ℕ) : Set Ω :=
    (fun ω ↦ B (some (n + 1)) 1 ω - B (some (n + 1)) 0 ω) ⁻¹' Set.Ioo (1 : ℝ) 2
  let R_n (n : ℕ) : Set Ω := E_U n ∩ E_V n
  have hEU_F0 (n : ℕ) : @MeasurableSet Ω (ℱ 0) (E_U n) :=
    measurableSet_Ioc.preimage (hdrv.measurable_type_seq (n + 1))
  have hEU_m (n : ℕ) : MeasurableSet (E_U n) := ℱ.le 0 _ (hEU_F0 n)
  let incFn (ω : Ω) (k : Option ℕ) : ℝ := B k 1 ω - B k 0 ω
  have hEV_inc (n : ℕ) :
      @MeasurableSet Ω (MeasurableSpace.comap incFn inferInstance) (E_V n) :=
    ⟨(fun f : Option ℕ → ℝ ↦ f (some (n + 1))) ⁻¹' Set.Ioo (1 : ℝ) 2,
      measurableSet_Ioo.preimage (measurable_pi_apply (some (n + 1))), rfl⟩
  have hEV_m (n : ℕ) : MeasurableSet (E_V n) :=
    measurableSet_Ioo.preimage (((hB.2.2.1 (some (n + 1)) 1).mono (ℱ.le 1) le_rfl).sub
      ((hB.2.2.1 (some (n + 1)) 0).mono (ℱ.le 0) le_rfl))
  have hRn_m (n : ℕ) : MeasurableSet (R_n n) := (hEU_m n).inter (hEV_m n)
  have hind_inc_F0 : Indep (MeasurableSpace.comap incFn inferInstance) (ℱ 0) P :=
    (hB.2.2.2 (zero_le (a := (1 : ℝ≥0)))).2
  have hprob_inter {A C : Set Ω} (hA : @MeasurableSet Ω (ℱ 0) A)
      (hC : @MeasurableSet Ω (MeasurableSpace.comap incFn inferInstance) C) :
      P (A ∩ C) = P A * P C := by
    rw [Set.inter_comm, mul_comm]
    exact (Indep_iff _ _ P).mp hind_inc_F0 C A hC hA
  have hRn_prob (n : ℕ) : P (R_n n) = P (E_U n) * P (E_V n) :=
    hprob_inter (hEU_F0 n) (hEV_inc n)
  have hsucc_inj : Function.Injective (fun n : ℕ ↦ n + 1) := fun _ _ h ↦ Nat.succ.inj h
  have hEU_prod (s : Finset ℕ) : P (⋂ i ∈ s, E_U i) = ∏ i ∈ s, P (E_U i) :=
    (hdrv.iIndepFun_type_seq.precomp hsucc_inj).iIndep.meas_biInter
      (fun i _ ↦ ⟨Set.Ioc 0 (u_n i), measurableSet_Ioc, rfl⟩)
  have hEV_prod (s : Finset ℕ) : P (⋂ i ∈ s, E_V i) = ∏ i ∈ s, P (E_V i) :=
    (((hB.2.2.2 (zero_le (a := (1 : ℝ≥0)))).1.precomp (Option.some_injective ℕ)).precomp
      hsucc_inj).iIndep.meas_biInter
      (fun _ _ ↦ ⟨Set.Ioo 1 2, measurableSet_Ioo, rfl⟩)
  have hRn_indep : iIndepSet R_n P := by
    have hFU (s : Finset ℕ) : @MeasurableSet Ω (ℱ 0) (⋂ i ∈ s, E_U i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih => rw [Finset.set_biInter_insert]; exact (hEU_F0 a).inter ih
    have hFV (s : Finset ℕ) :
        @MeasurableSet Ω (MeasurableSpace.comap incFn inferInstance) (⋂ i ∈ s, E_V i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih => rw [Finset.set_biInter_insert]; exact (hEV_inc a).inter ih
    rw [iIndepSet_iff_meas_biInter hRn_m]
    intro s
    have hinter_eq : (⋂ i ∈ s, R_n i) = (⋂ i ∈ s, E_U i) ∩ (⋂ i ∈ s, E_V i) := by
      ext ω; simp only [R_n, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
        fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩⟩
    rw [hinter_eq, hprob_inter (hFU s) (hFV s), hEU_prod s, hEV_prod s,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (hRn_prob i).symm
  have hRn_tsum : (∑' n : ℕ, P (R_n n)) = ⊤ := by
    let c_g : ℝ≥0∞ := gaussianReal 0 1 (Set.Ioo 1 2)
    have hcg_pos : 0 < c_g := by
      simpa [c_g, twoTypeNuC_def] using twoTypeNuC_pos_of_Ioo (by norm_num : (1 : ℝ) < 2)
    have hcg_top : c_g ≠ ⊤ := measure_ne_top _ _
    let c_r : ℝ := c_g.toReal
    have hcr_pos : 0 < c_r := ENNReal.toReal_pos hcg_pos.ne' hcg_top
    have hlow_n (n : ℕ) :
        ENNReal.ofReal ((c_r / 2) * ((n : ℝ) + 1)⁻¹) ≤ P (R_n n) := by
      have hEU_val : P (E_U n) = ENNReal.ofReal ((2 * ((n : ℝ) + 1))⁻¹) := by
        dsimp only [E_U]
        rw [← Measure.map_apply ((hdrv.measurable_type_seq (n + 1)).mono (ℱ.le 0) le_rfl)
          measurableSet_Ioc, (hdrv.hasLaw_type_seq (n + 1)).map_eq,
          unitInterval_volume_Ioc (u_n n).2.1]
        simp [u_n]
      have hEV_val : P (E_V n) = c_g := by
        dsimp only [E_V]
        have hm_sub : Measurable (B (some (n + 1)) 1 - B (some (n + 1)) 0) :=
          ((hB.2.2.1 (some (n + 1)) 1).mono (ℱ.le 1) le_rfl).sub
            ((hB.2.2.1 (some (n + 1)) 0).mono (ℱ.le 0) le_rfl)
        change P ((B (some (n + 1)) 1 - B (some (n + 1)) 0) ⁻¹' Set.Ioo (1 : ℝ) 2) = c_g
        rw [← Measure.map_apply hm_sub measurableSet_Ioo,
          ((hB.coord_isFilteredPreBrownianReal (some (n + 1))).hasLaw_sub_of_le
            (zero_le (a := (1 : ℝ≥0)))).map_eq]
        simp [c_g]
      have hmul_eq : (c_r / 2) * ((n : ℝ) + 1)⁻¹ = (2 * ((n : ℝ) + 1))⁻¹ * c_r := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1]
      rw [hRn_prob n, hEU_val, hEV_val, hmul_eq,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hcg_top]
    by_contra hne_top
    have hsum_le (N : ℕ) :
        ∑ n ∈ Finset.range N, ENNReal.ofReal ((c_r / 2) * ((n : ℝ) + 1)⁻¹) ≤
          ∑' n : ℕ, P (R_n n) :=
      (Finset.sum_le_sum fun n _ ↦ hlow_n n).trans
        ((le_iSup (fun M : ℕ ↦ ∑ n ∈ Finset.range M, P (R_n n)) N).trans_eq
          ENNReal.tsum_eq_iSup_nat.symm)
    have hlt_top : (∑' n : ℕ, ENNReal.ofReal ((c_r / 2) * ((n : ℝ) + 1)⁻¹)) < ⊤ :=
      (ENNReal.tsum_eq_iSup_nat.trans_le (iSup_le hsum_le)).trans_lt
        (lt_top_iff_ne_top.mpr hne_top)
    have hsumm : Summable (fun n : ℕ ↦ (c_r / 2) * ((n : ℝ) + 1)⁻¹) :=
      (ENNReal.summable_toReal hlt_top.ne).congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
    exact not_summable_const_mul_inv_add (half_pos hcr_pos) 1 (by simpa using hsumm)
  have hlimsup_one : P (limsup R_n atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hRn_m hRn_indep hRn_tsum
  have hlimsup_m : MeasurableSet (limsup R_n atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hRn_m n
  have hae_lim : ∀ᵐ ω ∂P, ω ∈ limsup R_n atTop := by
    rw [ae_iff, ← Set.compl_def, measure_compl hlimsup_m (measure_ne_top _ _), hlimsup_one,
      measure_univ, tsub_self]
  have hae_zero : ∀ᵐ ω ∂P, ∀ j : ℕ, B (some j) 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal (some j)).eval_zero_ae_eq_zero
  have hae_freq : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n ≥ N,
      ((n : ℝ) + 1) ≤ |((erratum2Type (type_seq (n + 1) ω)).σ *
        erratum2Pi (type_seq (n + 1) ω) 0) * B (some (n + 1)) 1 ω| := by
    filter_upwards [hae_lim, hae_zero] with ω hω hz N
    simp only [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.mem_iInter, Set.mem_iUnion] at hω
    obtain ⟨n, hnN, ⟨hu0, hu_le⟩, ⟨hw1, _⟩⟩ := hω N
    refine ⟨n, hnN, ?_⟩
    have hu_pos : 0 < (type_seq (n + 1) ω : ℝ) := hu0
    have hinv : 2 * ((n : ℝ) + 1) ≤ (type_seq (n + 1) ω : ℝ)⁻¹ :=
      (le_inv_comm₀ (a := 2 * ((n : ℝ) + 1)) (by positivity) hu_pos).mpr hu_le
    have hw_pos : 1 < B (some (n + 1)) 1 ω := by
      have hsub : 1 < B (some (n + 1)) 1 ω - B (some (n + 1)) 0 ω := hw1
      rwa [hz (n + 1), sub_zero] at hsub
    dsimp [erratum2Type, erratum2Pi, erratum2Vol]
    simp only [hu_pos.ne', ↓reduceIte]
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hae_no_slln : ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ j ∈ (Finset.range (n + 1)).erase 0,
        ((erratum2Type (type_seq j ω)).σ * erratum2Pi (type_seq j ω) 0) * B (some j) 1 ω)
      atTop (𝓝 0) :=
    hae_freq.mono fun ω hω ↦ not_tendsto_erase_zero_of_frequently_ge hω
  have hae_no_geom : ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ ↦
      limitPeerGeomMeanWealth hB N erratum2Type type_seq erratum2Pi 0 n 1 ω)
      atTop (𝓝 (mfMeanX0 𝕋 erratum2Type *
        Real.exp (mfMeanDrift 𝕋 erratum2Type erratum2Pi * (1 : ℝ) +
          mfMeanCommonVol 𝕋 erratum2Type erratum2Pi * B none 1 ω +
          ∫ r in Set.Ioc 0 1 ×ˢ Set.univ,
            Real.log (mfMeanJump 𝕋 νi erratum2Type erratum2Pi r.2)
              ∂(mfCommonPoisson N ω)))) := by
    have hlim_val (ω : Ω) : mfMeanX0 𝕋 erratum2Type *
        Real.exp (mfMeanDrift 𝕋 erratum2Type erratum2Pi * (1 : ℝ) +
          mfMeanCommonVol 𝕋 erratum2Type erratum2Pi * B none 1 ω +
          ∫ r in Set.Ioc 0 1 ×ˢ Set.univ,
            Real.log (mfMeanJump 𝕋 νi erratum2Type erratum2Pi r.2) ∂(mfCommonPoisson N ω)) =
        1 := by
      have hmj : (fun r : ℝ≥0 × Bool ↦ Real.log (mfMeanJump 𝕋 νi erratum2Type erratum2Pi r.2)) =
          0 := by
        ext r; simp [mfMeanJump_def, erratum2Type]
      rw [mfMeanX0_def, mfMeanDrift_def, hdrift_zero, mfMeanCommonVol_def]
      simp [erratum2Type, hmj]
    filter_upwards [hae_no_slln, limitPeerGeomMeanWealth_eq_exp_ae hB hdrv.ae_continuous N
      erratum2Type erratum2_isMeasurableTypeParam hdrv.measurable_type_seq
      measurable_uncurry_erratum2Pi 0] with ω hno hrep htend
    rw [hlim_val ω] at htend
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp htend
    rw [Real.log_one] at hlog
    refine hno (hlog.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
    dsimp only [Function.comp_def]
    rw [hrep n hn 1, Real.log_exp]
    have hd0 (j : ℕ) : (erratum2Type (type_seq j ω)).r +
        erratum2Pi (type_seq j ω) 0 *
          ((erratum2Type (type_seq j ω)).κ - (erratum2Type (type_seq j ω)).r) -
        (1 / 2 : ℝ) * ((erratum2Type (type_seq j ω)).σ ^ 2 +
          (erratum2Type (type_seq j ω)).σ₀ ^ 2) * (erratum2Pi (type_seq j ω) 0) ^ 2 = 0 :=
      congrFun hdrift_zero (type_seq j ω)
    simp_rw [hd0]
    simp [erratum2Type]
  have hnot_vol_int : ¬ Integrable (fun t ↦ (erratum2Type t).σ * erratum2Pi t 0) 𝕋 := by
    intro hvol_int
    have h0_int : Integrable (fun t ↦ (erratum2Type t).σ₀ * erratum2Pi t 0) 𝕋 := by
      have : (fun t : unitInterval ↦ (erratum2Type t).σ₀ * erratum2Pi t 0) = 0 := by
        ext t; simp [erratum2Type]
      rw [this]; exact integrable_zero _ _ _
    have hconv := tendsto_peerGeometricMeanWealth_infinite hdrv erratum2Type
      erratum2_isMeasurableTypeParam measurable_uncurry_erratum2Pi hx0_int hdrift_int hvol_int
      h0_int (.of_forall hjump_int) 0 1
    have hfalse : ∀ᵐ _ ∂P, False := hae_no_geom.and hconv |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2
    have huniv0 : P Set.univ = 0 := by simpa using ae_iff.mp hfalse
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans huniv0)
  exact ⟨hx0_int, hdrift_int, hjump_int, hnot_vol_int,
    Ω, mΩ, P, ℱ, type_seq, B, N, hdrv, hae_no_slln, hae_no_geom⟩

end Erratum2

/-! ### 3. Note 2: Unbounded Jump-Utility on `Φ^t(z)` (`Lemma 3.8(iv)`, `main.tex:912–916`) -/

section Erratum3

/-- Bounded jump size `η(u, b) ∈ [-1, 1/2]` on `unitInterval × Bool` approaching `-1` as
`u → 1`. -/
def erratum3Eta (e : unitInterval × Bool) : ℝ :=
  if e.2 then (1 / 2 : ℝ) else -(e.1 : ℝ)

/-- Two-type investor parameterization on `unitInterval × Bool` satisfying `Assumption 3.1`. -/
def erratum3Type (_ : Bool) : InvestorType (unitInterval × Bool) where
  x₀ := 1
  r := 0
  κ := 0
  σ := 0.2
  σ₀ := 0
  η := erratum3Eta
  ζ := fun _ ↦ 0
  α := 2
  θ := 0
  η_meas := Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const
    (continuous_subtype_val.measurable.comp measurable_fst).neg
  ζ_meas := measurable_const
  x₀_pos := one_pos
  σ_nonneg := by norm_num
  σ₀_nonneg := le_rfl
  α_pos := by norm_num
  α_ne_one := by norm_num
  θ_nonneg := le_rfl
  θ_le_one := zero_le_one

theorem erratum3_isMeasurableTypeParam : IsMeasurableTypeParam erratum3Type := by
  rw [isMeasurableTypeParam_iff]
  exact ⟨.of_discrete, .of_discrete, .of_discrete, .of_discrete, .of_discrete, .of_discrete,
    .of_discrete, (erratum3Type false).η_meas.comp measurable_snd, measurable_const⟩

/-- **Note 2 counterexample (`Lemma 3.8(iv)`, `main.tex:912–917`)**:
`erratum3Type` satisfies `Assumption 3.1` (`IsAdmissibleMFTypeDist`) in full, `1` lies in the
untruncated wealth-nonnegativity interval `mfAdmissiblePosRange` (`Φ^t(0) = [-2, 1]`), and the
zero strategy `π = 0` lies in `IsSignalDrivenMFStrategy`, yet for `φ = 1 ∈ Φ^t(0)` no
`ν`-integrable function `g` dominates `‖relUtilityReal α θ (1 + φ * η e) (mfMeanJump ...)‖`
(refuting `∀ φ ∈ Φ^t(0), ∃ g ∈ L^1(ν), ∀ π ∈ \bar{𝒜}_sig, ...` as printed at `main.tex:912–917`,
whereas `mf_tools_utility_majorant` proves a uniform majorant over `mfBarPhi`). -/
theorem erratum3_no_majorant_over_full_admissiblePosRange :
    let 𝕋 := twoTypeDist 0.5
    let νc := (volume : Measure unitInterval)
    let νi := twoTypeDist 0.5
    let ν := (1 : ℝ≥0) • νc.prod νi
    let hτ := erratum3_isMeasurableTypeParam
    have : IsFiniteMeasure ν :=
      ⟨by
        have := isProbabilityMeasure_twoTypeDist (pA := 0.5) (by norm_num)
        rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    let barPhi := mfBarPhi 𝕋 ν erratum3Type hτ.measurable_η hτ.measurable_ζ
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2)
    IsAdmissibleMFTypeDist 𝕋 ν erratum3Type hτ.measurable_η hτ.measurable_ζ ∧
    IsSignalDrivenMFStrategy barPhi 0 ∧
    (1 : ℝ) ∈ mfAdmissiblePosRange ν erratum3Type hτ.measurable_η hτ.measurable_ζ false 0 ∧
    ¬ ∀ φ ∈ mfAdmissiblePosRange ν erratum3Type hτ.measurable_η hτ.measurable_ζ false 0,
      ∃ g : unitInterval × Bool → ℝ, Integrable g ν ∧
        ∀ π, IsSignalDrivenMFStrategy barPhi π →
          ∀ᵐ e ∂(ν.restrict {e | (erratum3Type false).ζ e = 0}),
            ‖relUtilityReal (erratum3Type false).α (erratum3Type false).θ
              (1 + φ * (erratum3Type false).η e)
              (mfMeanJump 𝕋 νi erratum3Type π e.1)‖ ≤ g e := by
  let 𝕋 := twoTypeDist 0.5
  let νc := (volume : Measure unitInterval)
  let νi := twoTypeDist 0.5
  let ν := (1 : ℝ≥0) • νc.prod νi
  have : IsProbabilityMeasure 𝕋 := isProbabilityMeasure_twoTypeDist (by norm_num)
  have : IsProbabilityMeasure νi := isProbabilityMeasure_twoTypeDist (by norm_num)
  have : IsFiniteMeasure ν :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  dsimp only
  let hτ := erratum3_isMeasurableTypeParam
  let barPhi := mfBarPhi 𝕋 ν erratum3Type hτ.measurable_η hτ.measurable_ζ
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2)
  have hb_pos (b : Bool) : 0 < νi {b} := by
    dsimp [νi]
    rw [twoTypeDist_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    cases b <;> simp <;> norm_num
  have hS0_eq (t : Bool) :
      {e : unitInterval × Bool | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} =
        {e | e.2 = true ∨ 0 < (e.1 : ℝ)} := by
    ext ⟨u, b⟩; cases b
    · dsimp [erratum3Type, erratum3Eta]
      simp only [Bool.false_eq_true, neg_ne_zero, false_or, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne u.2.1 h.symm, fun h ↦ h.ne'⟩
    · simp [erratum3Type, erratum3Eta]
  have hpos_true (t : Bool) :
      0 < ν ({e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} ∩
        (Set.univ ×ˢ ({true} : Set Bool))) := by
    have hsub : Set.univ ×ˢ ({true} : Set Bool) ⊆
        {e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} ∩
          (Set.univ ×ˢ ({true} : Set Bool)) := fun e he ↦ ⟨by rw [hS0_eq]; exact Or.inl he.2, he⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [smul_apply, one_smul, Measure.prod_prod, measure_univ, one_mul]
    exact hb_pos true
  have hpos_low (t : Bool) {c : ℝ} (hc : -1 < c) :
      0 < ν ({e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} ∩
        {e | erratum3Eta e < c}) := by
    let u₀_r : ℝ := max (1 / 2) ((1 - c) / 2)
    have hu₀_lt1 : u₀_r < 1 := max_lt (by norm_num) (by linarith)
    let u₀ : unitInterval := ⟨u₀_r, le_trans (by norm_num) (le_max_left _ _), hu₀_lt1.le⟩
    have hsub : Set.Ioc u₀ 1 ×ˢ ({false} : Set Bool) ⊆
        {e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} ∩
          {e | erratum3Eta e < c} := by
      rintro ⟨u, b⟩ ⟨⟨hu_gt, _⟩, hb_f⟩
      simp only [Set.mem_singleton_iff] at hb_f; subst hb_f
      have hu_gt_r : u₀_r < (u : ℝ) := hu_gt
      have hu_pos : 0 < (u : ℝ) :=
        lt_trans (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hu_gt_r
      rw [hS0_eq]
      refine ⟨Or.inr hu_pos, ?_⟩
      dsimp [erratum3Eta]
      linarith [le_max_right (1 / 2 : ℝ) ((1 - c) / 2)]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [smul_apply, one_smul, Measure.prod_prod, unitInterval_volume_Ioc u₀.2.2]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by dsimp [u₀]; linarith)).ne'
      (hb_pos false).ne'
  have heta_m : Measurable erratum3Eta := (erratum3Type false).η_meas
  have heta_ess (μ : Measure (unitInterval × Bool))
      (h1 : 0 < μ (Set.univ ×ˢ ({true} : Set Bool)))
      (h2 : ∀ c : ℝ, -1 < c → 0 < μ {e | erratum3Eta e < c}) :
      jumpEssSup μ erratum3Eta = ((1 / 2 : ℝ) : EReal) ∧
        jumpEssInf μ erratum3Eta = ((-1 : ℝ) : EReal) := by
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · rw [jumpEssSup_def]
      exact essSup_le_of_ae_le ((1 / 2 : ℝ) : EReal) (.of_forall fun e ↦ by
        rw [EReal.coe_le_coe_iff]; dsimp [erratum3Eta]
        split_ifs <;> linarith [e.1.2.1])
    · by_contra hlt; push Not at hlt
      have hae : ∀ᵐ e ∂μ, (erratum3Eta e : EReal) < ((1 / 2 : ℝ) : EReal) :=
        (ae_le_essSup (f := fun e ↦ (erratum3Eta e : EReal))).mono fun _ h ↦
          lt_of_le_of_lt h (jumpEssSup_def μ erratum3Eta ▸ hlt)
      refine h1.ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae))
      have hb : e.2 = true := Set.mem_singleton_iff.mp he.2
      simp [erratum3Eta, hb]
    · by_contra hgt; push Not at hgt
      obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, -1 < c ∧ (c : EReal) ≤ jumpEssInf μ erratum3Eta := by
        induction hx : jumpEssInf μ erratum3Eta using EReal.rec with
        | bot => rw [hx] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
        | top => exact ⟨0, by norm_num, le_top⟩
        | coe r => rw [hx] at hgt; exact ⟨r, EReal.coe_lt_coe_iff.mp hgt, le_rfl⟩
      have hae : ∀ᵐ e ∂μ, (c : EReal) ≤ (erratum3Eta e : EReal) :=
        (ae_essInf_le (f := fun e ↦ (erratum3Eta e : EReal))).mono fun _ h ↦
          (jumpEssInf_def μ erratum3Eta ▸ hc).trans h
      refine (h2 c hc1).ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae))
      change ¬ (c : EReal) ≤ (erratum3Eta e : EReal)
      exact not_le.mpr (EReal.coe_lt_coe_iff.mpr he)
    · rw [jumpEssInf_def]
      exact le_essInf_of_ae_le ((-1 : ℝ) : EReal) (.of_forall fun e ↦ by
        rw [EReal.coe_le_coe_iff]; dsimp [erratum3Eta]
        split_ifs <;> linarith [e.1.2.2])
  have hO_U (t : Bool) (z : ℝ) :
      mfEtaOver ν erratum3Type hτ.measurable_η hτ.measurable_ζ t z = ((1 / 2 : ℝ) : EReal) ∧
        mfEtaUnder ν erratum3Type hτ.measurable_η hτ.measurable_ζ t z = ((-1 : ℝ) : EReal) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [mfEtaOver_zero, mfEtaUnder_zero]
      exact heta_ess _
        (by rw [Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_singleton true)),
              Set.inter_comm]; exact hpos_true t)
        (fun c hc ↦ by
          rw [Measure.restrict_apply (measurableSet_lt heta_m measurable_const),
            Set.inter_comm]; exact hpos_low t hc)
    · rw [mfEtaOver_of_ne_zero _ _ _ _ _ hz0, mfEtaUnder_of_ne_zero _ _ _ _ _ hz0]
      have h0_z : ν {e | (erratum3Type t).ζ e = z} = 0 := by
        have : {e : unitInterval × Bool | (erratum3Type t).ζ e = z} = ∅ := by
          ext e; simp [erratum3Type, Ne.symm hz0]
        simp [this]
      have hna : ν {e | (erratum3Type t).ζ e ≠ 0 ∧
          ν {e' | (erratum3Type t).ζ e' = (erratum3Type t).ζ e} = 0} = 0 := by
        simp [erratum3Type]
      have hpos0 : 0 < ν {e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} :=
        (hpos_true t).trans_le (measure_mono Set.inter_subset_left)
      have hfb : mfTypeKernel ν erratum3Type hτ.measurable_η hτ.measurable_ζ (t, z) =
          (ν {e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0})⁻¹ •
            ν.restrict {e | (erratum3Type t).ζ e = 0 ∧ (erratum3Type t).η e ≠ 0} := by
        rw [mfTypeKernel_def]
        exact paramSignalKernel_eq_unsignaled_fallback ν _ _ hτ.measurable_η hτ.measurable_ζ
          h0_z hna hpos0
      rw [hfb]
      exact heta_ess _
        (by rw [smul_apply, smul_eq_mul,
              Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_singleton true)),
              Set.inter_comm]
            exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
              (hpos_true t).ne')
        (fun c hc ↦ by
          rw [smul_apply, smul_eq_mul,
            Measure.restrict_apply (measurableSet_lt heta_m measurable_const),
            Set.inter_comm]
          exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
            (hpos_low t hc).ne')
  have hadm : IsAdmissibleMFTypeDist 𝕋 ν erratum3Type hτ.measurable_η hτ.measurable_ζ := by
    rw [isAdmissibleMFTypeDist_iff]
    refine ⟨.of_forall fun t ↦ ?_, .of_forall fun t z hz ↦ ?_, .of_forall fun t ↦ ?_,
      ⟨⟨3, .of_forall fun t ↦ by norm_num [erratum3Type]⟩, by simp [erratum3Type]⟩,
      ⟨1 / 2, by norm_num, .of_forall fun t z ↦ by
        rw [(hO_U t z).1, (hO_U t z).2]
        exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩,
      ⟨fun _ ↦ ⟨Finset.univ, by rw [Finset.coe_univ, Set.compl_univ, measure_empty],
        fun t _ p hp ↦ ?_⟩,
       fun hinf ↦ absurd (hasFiniteMeasureSupport_twoTypeDist 0.5) hinf⟩⟩
    · rw [nonnegJumpCond_iff]
      exact measure_mono_null (fun e (he : erratum3Eta e < -1) ↦ by
        dsimp [erratum3Eta] at he; split_ifs at he <;> linarith [e.1.2.2]) measure_empty
    · exfalso; simp [erratum3Type] at hz
    · exact (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; simp [erratum3Type])
    · refine Integrable.of_bound
        ((measurable_const.add (erratum3Type t).η_meas).pow_const p).aestronglyMeasurable
        ((3 / 2 : ℝ) ^ p) (.of_forall fun e ↦ ?_)
      have h0 : 0 ≤ 1 + (erratum3Type t).η e := by
        dsimp [erratum3Type, erratum3Eta]; split_ifs <;> linarith [e.1.2.2]
      have hhi : 1 + (erratum3Type t).η e ≤ 3 / 2 := by
        dsimp [erratum3Type, erratum3Eta]; split_ifs <;> linarith [e.1.2.1]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
      exact Real.rpow_le_rpow h0 hhi hp.le
  have h0_sig : IsSignalDrivenMFStrategy barPhi 0 :=
    (isSignalDrivenMFStrategy_iff barPhi 0).mpr ⟨measurable_const, fun t z ↦
      zero_mem_mfBarPhi_of_c0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
        (fun _ ↦ ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [(hO_U t z).1])
        (by rw [(hO_U t z).2]; exact EReal.coe_le_coe_iff.mpr (by norm_num))⟩
  have h1_mem_Phi :
      (1 : ℝ) ∈ mfAdmissiblePosRange ν erratum3Type hτ.measurable_η hτ.measurable_ζ false 0 := by
    rw [mfAdmissiblePosRange_def, admissiblePosRange_def]
    have hnz0 : ν {e | (erratum3Type false).ζ e = 0 ∧ (erratum3Type false).η e ≠ 0} ≠ 0 :=
      ((hpos_true false).trans_le (measure_mono Set.inter_subset_left)).ne'
    have hO0 := (hO_U false 0).1
    have hU0 := (hO_U false 0).2
    rw [mfEtaOver_def] at hO0; rw [mfEtaUnder_def] at hU0
    simp only [↓reduceIte, hnz0, hO0, hU0, erealInvReal_coe]
    norm_num
  refine ⟨hadm, h0_sig, h1_mem_Phi, ?_⟩
  rintro h_forall
  obtain ⟨g, hg_int, hg_pi⟩ := h_forall 1 h1_mem_Phi
  have hg_ae := hg_pi 0 h0_sig
  have hres_eq : ν.restrict {e | (erratum3Type false).ζ e = 0} = ν := by
    have : {e : unitInterval × Bool | (erratum3Type false).ζ e = 0} = Set.univ := by
      ext e; simp [erratum3Type]
    rw [this, Measure.restrict_univ]
  rw [hres_eq] at hg_ae
  have hg_prod : Integrable g (νc.prod νi) := by
    have h1 : Integrable g ((1 : ℝ≥0∞) • νc.prod νi) := by simpa [ν] using hg_int
    rwa [one_smul] at h1
  have hg_ae_prod : ∀ᵐ e ∂(νc.prod νi),
      ‖relUtilityReal 2 0 (1 + (erratum3Type false).η e)
          (mfMeanJump 𝕋 νi erratum3Type 0 e.1)‖ ≤ g e := by
    have h1 : ∀ᵐ e ∂ν,
        ‖relUtilityReal 2 0 (1 + (1 : ℝ) * (erratum3Type false).η e)
          (mfMeanJump 𝕋 νi erratum3Type 0 e.1)‖ ≤ g e := hg_ae
    simpa [ν, erratum3Type] using h1
  let symmUI (v : unitInterval) : unitInterval :=
    ⟨1 - (v : ℝ), sub_nonneg.mpr v.2.2, by linarith [v.2.1]⟩
  have hsymm_mp : MeasurePreserving symmUI volume volume := unitInterval.measurePreserving_symm
  have hg_false_int : Integrable (fun u : unitInterval ↦ g (u, false)) volume := by
    let g_ind : unitInterval × Bool → ℝ := (Set.univ ×ˢ ({false} : Set Bool)).indicator g
    have hg_ind_int : Integrable g_ind (νc.prod νi) :=
      hg_prod.indicator (MeasurableSet.univ.prod (measurableSet_singleton false))
    have heq_f : (fun u : unitInterval ↦ g (u, false)) =
        fun u : unitInterval ↦ (2 : ℝ) * ∫ b : Bool, g_ind (u, b) ∂νi := by
      ext u
      have hslice : (fun b : Bool ↦ g_ind (u, b)) =
          ({false} : Set Bool).indicator (fun _ ↦ g (u, false)) := by
        ext b; cases b <;> simp [g_ind]
      rw [hslice, integral_indicator (measurableSet_singleton false), setIntegral_const,
        smul_eq_mul, Measure.real_def]
      have hnu_f : (νi {false}).toReal = 1 / 2 := by
        dsimp [νi]; rw [twoTypeDist_def]; simp; norm_num
      rw [hnu_f]; ring
    rw [heq_f]
    exact hg_ind_int.integral_prod_left.const_mul 2
  have hae_u : ∀ᵐ u : unitInterval ∂volume,
      ‖relUtilityReal 2 0 (1 - (u : ℝ)) 1‖ ≤ g (u, false) := by
    rw [ae_iff]
    have hnull : (νc.prod νi) ({u : unitInterval |
        ¬ ‖relUtilityReal 2 0 (1 - (u : ℝ)) 1‖ ≤ g (u, false)} ×ˢ
        ({false} : Set Bool)) = 0 := by
      refine measure_mono_null (fun ⟨u, b⟩ ⟨hu, hb⟩ ↦ ?_) (ae_iff.mp hg_ae_prod)
      simp only [Set.mem_singleton_iff] at hb; subst hb
      intro hle; apply hu
      have hmj1 : mfMeanJump 𝕋 νi erratum3Type 0 u = 1 := by simp [mfMeanJump_def]
      have h1 : 1 + (erratum3Type false).η (u, false) = 1 - (u : ℝ) := by
        dsimp [erratum3Type, erratum3Eta]; ring
      rwa [hmj1, h1] at hle
    rwa [Measure.prod_prod, mul_eq_zero, or_iff_left (hb_pos false).ne'] at hnull
  let f_ref (v : unitInterval) : ℝ :=
    if (v : ℝ) = 0 then 0 else ‖relUtilityReal 2 0 (v : ℝ) 1‖
  have hf_ref_meas : Measurable f_ref := by
    have heq_f : f_ref = fun v : unitInterval ↦
        if (v : ℝ) = 0 then 0
        else ‖((v : ℝ) ^ (1 - (2 : ℝ))) / (1 - (2 : ℝ))‖ := by
      ext v; simp [f_ref, relUtilityReal_apply]
    rw [heq_f]
    exact Measurable.ite (continuous_subtype_val.measurable (measurableSet_singleton 0))
      measurable_const
      (((continuous_subtype_val.measurable.pow_const (1 - (2 : ℝ))).div_const
        (1 - (2 : ℝ))).norm)
  have hf_ref_ae : f_ref =ᵐ[volume] fun v ↦
      ‖relUtilityReal 2 0 (1 - (symmUI v : ℝ)) 1‖ := by
    have h0_null : (volume : Measure unitInterval) {(0 : unitInterval)} = 0 := by
      have h0_ic : (volume : Measure unitInterval) (Set.Iic (0 : unitInterval)) = 0 := by simp
      refine measure_mono_null (fun v hv ↦ ?_) h0_ic
      simp only [Set.mem_singleton_iff] at hv; subst hv; exact le_rfl
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr h0_null) fun v hv ↦ ?_
    have hv0 : (v : ℝ) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    dsimp [f_ref, symmUI]; simp only [hv0, ↓reduceIte]; ring_nf
  have hcomp_int : Integrable (fun v ↦ g (symmUI v, false)) volume :=
    hsymm_mp.integrable_comp_of_integrable hg_false_int
  have hle_comp : ∀ᵐ v ∂volume, f_ref v ≤ g (symmUI v, false) := by
    have hae_pull : ∀ᵐ v ∂volume,
        ‖relUtilityReal 2 0 (1 - (symmUI v : ℝ)) 1‖ ≤ g (symmUI v, false) :=
      hsymm_mp.quasiMeasurePreserving.ae hae_u
    filter_upwards [hf_ref_ae, hae_pull] with v hv1 hv2
    exact hv1.le.trans hv2
  have hf_ref_int : Integrable f_ref volume :=
    hcomp_int.mono' hf_ref_meas.aestronglyMeasurable
      (hle_comp.mono fun v hv ↦ by
        have hnn : 0 ≤ f_ref v := by dsimp [f_ref]; split_ifs <;> positivity
        rwa [Real.norm_of_nonneg hnn])
  refine not_integrable_unitInterval_of_ge_inv (c := 1) one_pos (fun v hv_pos ↦ ?_) hf_ref_int
  dsimp [f_ref]
  simp only [hv_pos.ne', ↓reduceIte, relUtilityReal_apply, Real.one_rpow, mul_one]
  have hv_rpow : (v : ℝ) ^ (1 - (2 : ℝ)) = (v : ℝ)⁻¹ := by
    rw [show (1 - (2 : ℝ)) = -1 by ring, Real.rpow_neg_one]
  rw [hv_rpow]
  have habs : |(v : ℝ)⁻¹ / (1 - 2)| = (v : ℝ)⁻¹ := by
    rw [show (v : ℝ)⁻¹ / (1 - 2) = -((v : ℝ)⁻¹) by ring, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  rw [habs, one_mul]

end Erratum3

/-! ### 4. Note 3: Signal Interval Typo `I(-1) := [-1, 0.5)` (`main.tex:1205`) -/

section Erratum5

/-- Literal printed signal interval family from `main.tex:1200` (with `I(-1) = [-1, 0.5)` at
`main.tex:1205` instead of `[-1, -0.5)`). -/
def printedTwoTypeI (z : ℝ) : Set ℝ :=
  if z = 2 then Set.Ioi 1 else if z = 1 then Set.Ioc 0.5 1
  else if z = 0.5 then Set.Ioc 0 0.5 else if z = -0.5 then Set.Ico (-0.5) 0
  else if z = -1 then Set.Ico (-1) 0.5 else if z = -2 then Set.Iio (-1) else ∅

/-- **Note 3 counterexample (`main.tex:1205` and `main.tex:1211`)**:
the literal printed interval `printedTwoTypeI (-1) = [-1, 0.5)` fails pairwise disjointness with
both `printedTwoTypeI (-0.5)` and `printedTwoTypeI 0.5`, and violates the signal-frequency formula
`\mu^{\mathtt{t}}(\{-1\}) = \lambda p_s^{\mathtt{t}} \nu^{\mathtt{c}}(I(-1))` (`main.tex:1211`)
for every `lam > 0`, `ps ∈ (0, 1]`, and `|ρ| ≤ 1`, whereas
`twoTypeI (-1) = [-1, -0.5)` satisfies it identically. -/
theorem erratum5_printed_twoTypeI_not_disjoint_and_signalMeasure_ne {lam : ℝ≥0} (hlam : 0 < lam)
    {ps ρ : ℝ} (hps : ps ∈ Set.Ioc (0 : ℝ) 1) (hρ : |ρ| ≤ 1) :
    ¬ Disjoint (printedTwoTypeI (-1)) (printedTwoTypeI (-0.5)) ∧
    ¬ Disjoint (printedTwoTypeI (-1)) (printedTwoTypeI 0.5) ∧
    signalMeasure (twoTypeNu lam) (twoTypeZeta ps ρ) {-1} =
      (lam : ℝ≥0∞) * (twoTypeNuC (twoTypeI (-1)) * ENNReal.ofReal ps) ∧
    signalMeasure (twoTypeNu lam) (twoTypeZeta ps ρ) {-1} ≠
      (lam : ℝ≥0∞) * (twoTypeNuC (printedTwoTypeI (-1)) * ENNReal.ofReal ps) := by
  have hd1 : ¬ Disjoint (printedTwoTypeI (-1)) (printedTwoTypeI (-0.5)) := by
    rw [Set.not_disjoint_iff]
    exact ⟨-0.25, by norm_num [printedTwoTypeI], by norm_num [printedTwoTypeI]⟩
  have hd2 : ¬ Disjoint (printedTwoTypeI (-1)) (printedTwoTypeI 0.5) := by
    rw [Set.not_disjoint_iff]
    exact ⟨0.25, by norm_num [printedTwoTypeI], by norm_num [printedTwoTypeI]⟩
  have hsig_eq : signalMeasure (twoTypeNu lam) (twoTypeZeta ps ρ) {-1} =
      (lam : ℝ≥0∞) * (twoTypeNuC (twoTypeI (-1)) * ENNReal.ofReal ps) := by
    rw [signalMeasure_apply _ (measurable_twoTypeZeta ps ρ).aemeasurable
      (measurableSet_singleton (-1)),
      show (twoTypeZeta ps ρ) ⁻¹' {-1} = {e | twoTypeZeta ps ρ e = -1} by ext e; simp]
    exact twoType_measure_zeta_eq_nonzero lam ⟨hps.1.le, hps.2⟩ hρ
      (mem_twoTypeNonzeroSignals_iff.mpr (by norm_num))
  refine ⟨hd1, hd2, hsig_eq, ?_⟩
  rw [hsig_eq]
  have hprt_eq : printedTwoTypeI (-1) = twoTypeI (-1) ∪ Set.Ico (-0.5 : ℝ) 0.5 := by
    have h1 : printedTwoTypeI (-1) = Set.Ico (-1 : ℝ) 0.5 := by norm_num [printedTwoTypeI]
    rw [h1, twoTypeI_neg_one]
    ext x; simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hlo, hhi⟩
      by_cases hx : x < -0.5
      · exact Or.inl ⟨hlo, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, hhi⟩
    · rintro (⟨hlo, hx⟩ | ⟨hx, hhi⟩) <;> constructor <;> linarith
  have hdisj_ivl : Disjoint (twoTypeI (-1)) (Set.Ico (-0.5 : ℝ) 0.5) := by
    rw [twoTypeI_neg_one, Set.disjoint_iff]
    rintro x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
  have hextra_pos : 0 < twoTypeNuC (Set.Ico (-0.5 : ℝ) 0.5) :=
    lt_of_lt_of_le (twoTypeNuC_pos_of_Ioo (by norm_num : (-0.5 : ℝ) < 0.5))
      (measure_mono Set.Ioo_subset_Ico_self)
  have hstrict : twoTypeNuC (twoTypeI (-1)) < twoTypeNuC (printedTwoTypeI (-1)) := by
    rw [hprt_eq, measure_union hdisj_ivl measurableSet_Ico]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hextra_pos.ne'
  intro heq
  have h1 := (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hlam.ne') ENNReal.coe_ne_top).mp heq
  have hps_ne0 : ENNReal.ofReal ps ≠ 0 := (ENNReal.ofReal_pos.mpr hps.1).ne'
  have hps_top : ENNReal.ofReal ps ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm (twoTypeNuC _) _, mul_comm (twoTypeNuC _) _] at h1
  have h2 := (ENNReal.mul_right_inj hps_ne0 hps_top).mp h1
  exact hstrict.ne h2

end Erratum5

/-! ### 5. Note 4: Infinite-Support Utility Integrability & `exp(C_bar)` Bound -/

section Erratum6

/-- Symmetric binary jump size `η(e) = ±1/2` on `Bool × Bool`. -/
def erratum6JumpEta (e : Bool × Bool) : ℝ :=
  if e.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

/-- Continuum investor-type family on `unitInterval` with `α(t) = 1 - t/2 ∈ [1/2, 1)` for `t > 0`
(`1/2` at `t = 0`), satisfying `Assumption 3.1` (`IsAdmissibleMFTypeDist`) in full. -/
def erratum6aParam (t : unitInterval) : InvestorType (Bool × Bool) where
  x₀ := 1
  r := 0
  κ := 0
  σ := 0.2
  σ₀ := 0.3
  η := erratum6JumpEta
  ζ := fun _ ↦ 0
  α := if (t : ℝ) = 0 then (1 / 2 : ℝ) else 1 - (t : ℝ) / 2
  θ := 0
  η_meas := .of_discrete
  ζ_meas := measurable_const
  x₀_pos := one_pos
  σ_nonneg := by norm_num
  σ₀_nonneg := by norm_num
  α_pos := by split_ifs <;> linarith [t.2.2]
  α_ne_one := by
    split_ifs with h0
    · norm_num
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      linarith
  θ_nonneg := le_rfl
  θ_le_one := zero_le_one

theorem erratum6a_isMeasurableTypeParam : IsMeasurableTypeParam erratum6aParam := by
  have hα_m : Measurable (fun t : unitInterval ↦ (erratum6aParam t).α) :=
    Measurable.ite (continuous_subtype_val.measurable (measurableSet_singleton 0))
      measurable_const (measurable_const.sub (continuous_subtype_val.measurable.div_const 2))
  rw [isMeasurableTypeParam_iff]
  exact ⟨measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
    hα_m, measurable_const, Measurable.comp .of_discrete measurable_snd, measurable_const⟩

/-- **Note 4(a) counterexample (`Theorem 3.10`, `main.tex:1021` / `Theorem 3.13`,
`main.tex:1113`)**:
on `(unitInterval, volume)` (`¬ HasFiniteMeasureSupport volume`), `erratum6aParam` satisfies
`Assumption 3.1` (`IsAdmissibleMFTypeDist`) in full (`log x₀ = 0 ∈ L¹`, `α(t) ≤ 1`), yet initial
relative utility `u_t(x₀^t, \bar{x}_0) = 2 / t` is NOT `L¹(𝕋)`-integrable (necessitating
`hu0_int` in `mfBestResponse_isOptimal` and `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport`).
-/
theorem erratum6a_infinite_support_utility_not_integrable :
    let 𝕋 := (volume : Measure unitInterval)
    let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
    let hτ := erratum6a_isMeasurableTypeParam
    have : IsProbabilityMeasure (twoTypeDist 0.5) := isProbabilityMeasure_twoTypeDist (by norm_num)
    have : IsFiniteMeasure ν :=
      ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    ¬ HasFiniteMeasureSupport 𝕋 ∧
    IsAdmissibleMFTypeDist 𝕋 ν erratum6aParam hτ.measurable_η hτ.measurable_ζ ∧
    ¬ Integrable (fun t ↦
      relUtilityReal (erratum6aParam t).α (erratum6aParam t).θ (erratum6aParam t).x₀
        (mfMeanX0 𝕋 erratum6aParam)) 𝕋 := by
  let 𝕋 := (volume : Measure unitInterval)
  let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
  have : IsProbabilityMeasure (twoTypeDist 0.5) := isProbabilityMeasure_twoTypeDist (by norm_num)
  have : IsFiniteMeasure ν :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  dsimp only
  let hτ := erratum6a_isMeasurableTypeParam
  have hsing_pos (b₁ b₂ : Bool) : 0 < ν {(b₁, b₂)} := by
    have hb (b : Bool) : 0 < (twoTypeDist 0.5) {b} := by
      rw [twoTypeDist_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      cases b <;> simp <;> norm_num
    have hsing : ({(b₁, b₂)} : Set (Bool × Bool)) = ({b₁} : Set Bool) ×ˢ ({b₂} : Set Bool) := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [smul_apply, one_smul, hsing, Measure.prod_prod]
    exact ENNReal.mul_pos (hb b₁).ne' (hb b₂).ne'
  have hS0_univ (t : unitInterval) :
      {e : Bool × Bool | (erratum6aParam t).ζ e = 0 ∧ (erratum6aParam t).η e ≠ 0} = Set.univ := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> norm_num [erratum6aParam, erratum6JumpEta]
  have hess_nu : ((1 / 2 : ℝ) : EReal) ≤ jumpEssSup ν erratum6JumpEta ∧
      jumpEssInf ν erratum6JumpEta ≤ ((-(1 / 2 : ℝ)) : EReal) := by
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hae : ∀ᵐ e ∂ν, (erratum6JumpEta e : EReal) < ((1 / 2 : ℝ) : EReal) :=
        (ae_le_essSup (f := fun e ↦ (erratum6JumpEta e : EReal))).mono fun _ h ↦
          lt_of_le_of_lt h (jumpEssSup_def ν erratum6JumpEta ▸ hlt)
      exact (hsing_pos true false).ne' (measure_mono_null (fun e he ↦ by
        simp only [Set.mem_singleton_iff] at he; subst he; simp [erratum6JumpEta])
        (ae_iff.mp hae))
    · by_contra hgt; push Not at hgt
      have hae : ∀ᵐ e ∂ν, ((-(1 / 2 : ℝ)) : EReal) < (erratum6JumpEta e : EReal) :=
        (ae_essInf_le (f := fun e ↦ (erratum6JumpEta e : EReal))).mono fun _ h ↦
          lt_of_lt_of_le (jumpEssInf_def ν erratum6JumpEta ▸ hgt) h
      exact (hsing_pos false false).ne' (measure_mono_null (fun e he ↦ by
        simp only [Set.mem_singleton_iff] at he; subst he; simp [erratum6JumpEta]; norm_num)
        (ae_iff.mp hae))
  have hbds (t : unitInterval) (z : ℝ) :
      ((1 / 2 : ℝ) : EReal) ≤ mfEtaOver ν erratum6aParam hτ.measurable_η hτ.measurable_ζ t z ∧
        mfEtaUnder ν erratum6aParam hτ.measurable_η hτ.measurable_ζ t z ≤
          ((-(1 / 2 : ℝ)) : EReal) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [mfEtaOver_zero, mfEtaUnder_zero, hS0_univ t, Measure.restrict_univ]
      exact hess_nu
    · rw [mfEtaOver_of_ne_zero _ _ _ _ _ hz0, mfEtaUnder_of_ne_zero _ _ _ _ _ hz0]
      have h0_z : ν {e | (erratum6aParam t).ζ e = z} = 0 := by
        have : {e : Bool × Bool | (erratum6aParam t).ζ e = z} = ∅ := by
          ext e; simp [erratum6aParam, Ne.symm hz0]
        simp [this]
      have hna : ν {e | (erratum6aParam t).ζ e ≠ 0 ∧
          ν {e' | (erratum6aParam t).ζ e' = (erratum6aParam t).ζ e} = 0} = 0 := by
        simp [erratum6aParam]
      have hnu_univ : ν Set.univ = 1 := by
        rw [smul_apply, one_smul, measure_univ]
      have hpos0 : 0 < ν {e | (erratum6aParam t).ζ e = 0 ∧ (erratum6aParam t).η e ≠ 0} := by
        rw [hS0_univ t, hnu_univ]; exact zero_lt_one
      have hfb : mfTypeKernel ν erratum6aParam hτ.measurable_η hτ.measurable_ζ (t, z) = ν := by
        rw [mfTypeKernel_def, paramSignalKernel_eq_unsignaled_fallback ν _ _
          hτ.measurable_η hτ.measurable_ζ h0_z hna hpos0, hS0_univ t, Measure.restrict_univ,
          hnu_univ, inv_one, one_smul]
      rw [hfb]
      exact hess_nu
  have hadm : IsAdmissibleMFTypeDist 𝕋 ν erratum6aParam hτ.measurable_η hτ.measurable_ζ := by
    rw [isAdmissibleMFTypeDist_iff]
    refine ⟨.of_forall fun t ↦ ?_, .of_forall fun t z hz ↦ ?_, .of_forall fun _ ↦ Set.toFinite _,
      ⟨⟨2, .of_forall fun t ↦ ?_⟩, by simp [erratum6aParam]⟩,
      ⟨1 / 2, by norm_num, .of_forall fun t z ↦ hbds t z⟩,
      ⟨fun hfin ↦ absurd hfin unitInterval_volume_not_hasFiniteMeasureSupport,
       fun _ ↦ ⟨1 / 2, .of_forall fun q ↦ by
         rcases q.2 with ⟨b1, b2⟩
         cases b1 <;> norm_num [erratum6aParam, erratum6JumpEta]⟩⟩⟩
    · rw [nonnegJumpCond_iff]
      exact measure_mono_null (fun e (he : (erratum6aParam t).η e < -1) ↦ by
        rcases e with ⟨b1, b2⟩
        cases b1 <;> norm_num [erratum6aParam, erratum6JumpEta] at he) measure_empty
    · exfalso; simp [erratum6aParam] at hz
    · dsimp [erratum6aParam]
      split_ifs
      · norm_num
      · linarith [t.2.1]
  refine ⟨unitInterval_volume_not_hasFiniteMeasureSupport, hadm, ?_⟩
  have hx0_eq : mfMeanX0 𝕋 erratum6aParam = 1 := by simp [mfMeanX0_def, erratum6aParam]
  rw [hx0_eq]
  refine not_integrable_unitInterval_of_ge_inv (c := 2) two_pos fun u hu_pos ↦ ?_
  rw [relUtilityReal_apply]
  dsimp [erratum6aParam]
  simp only [hu_pos.ne', ↓reduceIte, Real.one_rpow, mul_one]
  have h1 : (1 : ℝ) - (1 - (u : ℝ) / 2) = (u : ℝ) / 2 := by ring
  rw [h1, one_div_div]
  exact le_of_eq (by ring)

/-- Concrete two-type investor parameter on `Bool × Bool` with jump `erratum6JumpEta` (`±1/2`). -/
def erratum6bParam (_ : Bool) : InvestorType (Bool × Bool) where
  x₀ := 1
  r := 0.02
  κ := 0.08
  σ := 0.2
  σ₀ := 0.3
  η := erratum6JumpEta
  ζ := fun _ ↦ 0
  α := 2
  θ := 0
  η_meas := .of_discrete
  ζ_meas := measurable_const
  x₀_pos := one_pos
  σ_nonneg := by norm_num
  σ₀_nonneg := by norm_num
  α_pos := by norm_num
  α_ne_one := by norm_num
  θ_nonneg := le_rfl
  θ_le_one := zero_le_one

/-- **Note 4(b) counterexample (`Lemma 3.12`, `main.tex:1106`)**:
for `C_bar = Real.log 2 > 0` and strategy `π ≡ 1` on `(Bool, twoTypeDist 0.5)` with
`erratum6bParam`, the log-jump bound `|log(1 + π η)| ≤ C_bar` holds everywhere on
`Bool × (Bool × Bool)`, yet `mfMeanJump ... true = 3 / 2 > C_bar` (`¬ mfMeanJump ≤ C_bar`),
whereas the exponential upper bound `mfMeanJump ... true ≤ Real.exp C_bar` (`3 / 2 ≤ 2`)
holds (`mfCompactEnvSet_exists`). -/
theorem erratum6b_mfMeanJump_exceeds_log_bound :
    let 𝕋 := twoTypeDist 0.5
    let νi := twoTypeDist 0.5
    let τ := erratum6bParam
    let π : Bool → ℝ → ℝ := fun _ _ ↦ 1
    let C_bar : ℝ := Real.log 2
    0 < C_bar ∧
    (∀ t : Bool, ∀ e : Bool × Bool,
      |Real.log (1 + π t ((τ t).ζ e) * (τ t).η e)| ≤ C_bar) ∧
    mfMeanJump 𝕋 νi τ π true ≤ Real.exp C_bar ∧
    ¬ (mfMeanJump 𝕋 νi τ π true ≤ C_bar) := by
  have : IsProbabilityMeasure (twoTypeDist 0.5) := isProbabilityMeasure_twoTypeDist (by norm_num)
  dsimp only
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmj : mfMeanJump (twoTypeDist 0.5) (twoTypeDist 0.5) erratum6bParam (fun _ _ ↦ 1) true =
      3 / 2 := by
    rw [mfMeanJump_def]
    have hfn : (fun r : Bool × Bool ↦
        Real.log (1 + (1 : ℝ) * (erratum6bParam r.1).η (true, r.2))) =
        fun _ ↦ Real.log (3 / 2) := by
      ext r; dsimp [erratum6bParam, erratum6JumpEta]; norm_num
    rw [hfn, integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul, Real.exp_log (by norm_num)]
  refine ⟨hlog2_pos, fun _ ⟨b1, _⟩ ↦ ?_, ?_, ?_⟩
  · cases b1
    · dsimp [erratum6bParam, erratum6JumpEta]
      rw [show (1 + 1 * (-1 / 2) : ℝ) = 2⁻¹ by norm_num, Real.log_inv, abs_neg,
        abs_of_pos hlog2_pos]
    · dsimp [erratum6bParam, erratum6JumpEta]
      have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      rw [show (1 + 1 * (1 / 2) : ℝ) = 3 / 2 by norm_num, abs_of_pos hpos]
      exact Real.log_le_log (by norm_num) (by norm_num)
  · rw [hmj, Real.exp_log two_pos]
    norm_num
  · rw [hmj]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (x := 2) two_pos
      linarith
    linarith

end Erratum6

end Papers.arxiv_2503_16039

end
