module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.UpperBound
public import Papers.arxiv_2503_22518.LowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Limit Theorem for Multi-Type Total Progeny (`arXiv:2503.22518`)

Formalizes Theorem 2.3 (`\label{thm:main_theorem}`, equation `\label{eq:eq}`) of Hoogendijk,
Kryven, and Versendaal (`arXiv:2503.22518`), establishing logarithmic and exponential-scale
asymptotics for the total progeny distribution `P(T = n_N)` of a discrete-time multi-type
Galton–Watson branching process under literal `OffspringAssumption μ` along sequences `(n_N)`
concentrating in an interior simplex direction `ρ ∈ Δ_m`:
$$\lim_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
  = -\Gamma(\boldsymbol{\rho}), \qquad
  \lim_{N \to \infty} \mathbb{P}(\mathbf{T} = \mathbf{n}_N)^{1/|\mathbf{n}_N|}
  = \exp(-\Gamma(\boldsymbol{\rho})).$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.tendsto_inv_totalSize_mul_log_totalProgenyProb`: logarithmic total
  progeny limit theorem under `OffspringAssumption μ` and `∀ i, 0 < ρ.weights i`.
- `Papers.arxiv_2503_22518.tendsto_totalProgenyProb_rpow_inv_totalSize`: exponential-scale
  total progeny decay corollary `P(T = n_N)^{1 / |n_N|} → exp(-Γ(ρ))`.
- `Papers.arxiv_2503_22518.exists_multitype_limit_theorem_witness`: concrete `m = 2`
  unit-rate Poisson instantiation with `ρ = (1/2, 1/2)` and `Γ(ρ) = 1 - log 2 > 0`.
- `Papers.arxiv_2503_22518.exists_geometric_limit_theorem_witness`: concrete `m = 2`
  geometric (`Geom(1/2)`) instantiation satisfying `OffspringAssumption μ` and
  `¬ StrongOffspringAssumption μ`, with `ρ = (1/2, 1/2)` and `Γ(ρ) = log (32 / 27) > 0`.

## Source correspondence

`mixing_in_multitype_bps.tex`:
- `\label{eq:eq}` (line 110): `tendsto_inv_totalSize_mul_log_totalProgenyProb`,
  `tendsto_totalProgenyProb_rpow_inv_totalSize`.
- `\label{thm:main_theorem}` (lines 178–187): `tendsto_inv_totalSize_mul_log_totalProgenyProb`,
  `tendsto_totalProgenyProb_rpow_inv_totalSize`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_22518

/-- **Logarithmic limit theorem for multi-type total progeny.** For a discrete-time multi-type
Galton–Watson branching process with `m ≥ 1` types satisfying `OffspringAssumption μ`, any initial
type distribution `p ∈ Δ_m`, any interior target direction `ρ ∈ Δ_m` (`ρ i > 0` for all `i`),
and any sequence `(nSeq N)` satisfying `SequenceAssumption nSeq ρ`,
$$\lim_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
  = -\Gamma(\boldsymbol{\rho}).$$ -/
theorem tendsto_inv_totalSize_mul_log_totalProgenyProb {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ) (hμ : OffspringAssumption μ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (ρ : Convexity.StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hSeq : SequenceAssumption nSeq ρ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop (𝓝 (-rateFunction μ ρ)) := by
  let a : ℕ → ℝ := fun N ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N))
  have hup : Filter.limsup a Filter.atTop ≤ -rateFunction μ ρ :=
    limsup_inv_totalSize_mul_log_totalProgenyProb_le hμ p ρ hρ_pos nSeq hSeq
  have hlow : -rateFunction μ ρ ≤ Filter.liminf a Filter.atTop :=
    le_liminf_inv_totalSize_mul_log_totalProgenyProb μ hμ p ρ hρ_pos nSeq hSeq
  have ha_le_zero : ∀ N : ℕ, a N ≤ 0 := fun N ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (totalProgenyProb_nonneg μ p (nSeq N))
        (totalProgenyProb_le_one μ p (nSeq N)))
  have ha_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a :=
    Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall ha_le_zero)
  have ha_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a := by
    have hpos1 : ∀ (i j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ i j l).toReal :=
      fun i j l _ ↦ hμ.2 i j l
    obtain ⟨a₀, a₁, ha₀, ha₁, hgeom⟩ := totalProgenyProb_ge_exp_lower hpos1 p
    have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hSeq.1
    have hinv_zero : Tendsto (fun N : ℕ ↦ 1 / (totalSize (nSeq N) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htot_top
    have hlim_low : Tendsto
        (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁) atTop
        (𝓝 (0 * Real.log a₀ + Real.log a₁)) :=
      (hinv_zero.mul_const _).add tendsto_const_nhds
    refine ⟨Real.log a₁ - 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq,
      htot_top.eventually_gt_atTop 0,
      hlim_low.eventually
        (eventually_gt_nhds (by linarith : Real.log a₁ - 1 < 0 * Real.log a₀ + Real.log a₁))] with
      N hnN htot hlim
    have hlog := Real.log_le_log (mul_pos ha₀ (pow_pos ha₁ _)) (hgeom (nSeq N) hnN)
    rw [Real.log_mul ha₀.ne' (pow_pos ha₁ _).ne', Real.log_pow] at hlog
    have hmul : (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁ ≤ a N := by
      dsimp only [a]
      calc (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁
          = (1 / (totalSize (nSeq N) : ℝ)) *
              (Real.log a₀ + (totalSize (nSeq N) : ℝ) * Real.log a₁) := by
            field_simp [htot.ne']
        _ ≤ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hlow hup ha_bdd_above ha_bdd_below

/-- **Exponential-scale total progeny decay corollary.** Under `OffspringAssumption μ`, for any
root distribution `p ∈ Δ_m`, interior direction `ρ ∈ Δ_m`, and sequence `(nSeq N)` satisfying
`SequenceAssumption nSeq ρ`,
$$\lim_{N \to \infty} \mathbb{P}(\mathbf{T} = \mathbf{n}_N)^{1/|\mathbf{n}_N|}
  = \exp(-\Gamma(\boldsymbol{\rho})).$$ -/
theorem tendsto_totalProgenyProb_rpow_inv_totalSize {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ) (hμ : OffspringAssumption μ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (ρ : Convexity.StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hSeq : SequenceAssumption nSeq ρ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (totalProgenyProb μ p (nSeq N)) ^ (1 / (totalSize (nSeq N) : ℝ)))
      Filter.atTop (𝓝 (Real.exp (-rateFunction μ ρ))) := by
  have hexp_lim : Filter.Tendsto
      (fun N : ℕ ↦
        Real.exp ((1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N))))
      Filter.atTop (𝓝 (Real.exp (-rateFunction μ ρ))) :=
    (Real.continuous_exp.tendsto _).comp
      (tendsto_inv_totalSize_mul_log_totalProgenyProb μ hμ p ρ hρ_pos nSeq hSeq)
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq] with N hnN
  have hpos : 0 < totalProgenyProb μ p (nSeq N) :=
    totalProgenyProb_pos_of_pos (fun i j l _ ↦ hμ.2 i j l) p (nSeq N) hnN
  rw [Real.rpow_def_of_pos hpos, mul_comm]

private lemma poissonOne_marginalMGF {ν : PMF ℕ}
    (hν : ∀ l : ℕ, (ν l).toReal = Real.exp (-1) / (l.factorial : ℝ)) (t : ℝ) :
    marginalMGF ν t = Real.exp (Real.exp t - 1) := by
  rw [marginalMGF_def]
  have hsum : HasSum (fun l : ℕ ↦ (Real.exp t) ^ l / (l.factorial : ℝ))
      (Real.exp (Real.exp t)) := by
    nth_rw 2 [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (Real.exp t)
  have hmul : HasSum (fun l : ℕ ↦ (ν l).toReal * Real.exp (t * (l : ℝ)))
      (Real.exp (-1) * Real.exp (Real.exp t)) := by
    have hfun : (fun l : ℕ ↦ (ν l).toReal * Real.exp (t * (l : ℝ))) =
        fun l : ℕ ↦ Real.exp (-1) * ((Real.exp t) ^ l / (l.factorial : ℝ)) := by
      ext l
      rw [hν l, mul_comm t (l : ℝ), Real.exp_nat_mul]
      ring
    rw [hfun]
    exact hsum.mul_left (Real.exp (-1))
  rw [hmul.tsum_eq, ← Real.exp_add]
  ring_nf

private lemma poissonTwoType_rateFunction_eq
    {μ : Fin 2 → Fin 2 → PMF ℕ} (hStrong : StrongOffspringAssumption μ)
    (hμ : ∀ (k j : Fin 2) (l : ℕ), (μ k j l).toReal = Real.exp (-1) / (l.factorial : ℝ))
    {ρ : Convexity.StdSimplex ℝ (Fin 2)} (hρ : ∀ j : Fin 2, ρ.weights j = 1 / 2) :
    rateFunction μ ρ = 1 - Real.log 2 := by
  have hmgf (k : Fin 2) (lam : Fin 2 → ℝ) :
      Real.log (offspringMGF μ k lam) = Real.exp (lam 0) + Real.exp (lam 1) - 2 := by
    rw [hStrong.offspringMGF_eq_prod k lam, Fin.prod_univ_two,
      poissonOne_marginalMGF (hμ k 0), poissonOne_marginalMGF (hμ k 1),
      ← Real.exp_add, Real.log_exp]
    ring
  have hobj (lam : Fin 2 → ℝ) :
      (∑ j : Fin 2, lam j * ρ.weights j) -
        ∑ k : Fin 2, ρ.weights k * Real.log (offspringMGF μ k lam) =
      ((1 / 2) * lam 0 - Real.exp (lam 0) + 1) + ((1 / 2) * lam 1 - Real.exp (lam 1) + 1) := by
    simp only [Fin.sum_univ_two, hρ, hmgf]
    ring
  have hcoord_le (x : ℝ) : (1 / 2) * x - Real.exp x + 1 ≤ (1 - Real.log 2) / 2 := by
    have hexp_bound : x + Real.log 2 + 1 ≤ Real.exp (x + Real.log 2) := Real.add_one_le_exp _
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp_bound
    linarith
  have hupper : ∀ lam : Fin 2 → ℝ,
      (∑ j : Fin 2, lam j * ρ.weights j) -
        ∑ k : Fin 2, ρ.weights k * Real.log (offspringMGF μ k lam) ≤ 1 - Real.log 2 := by
    intro lam
    rw [hobj lam]
    linarith [hcoord_le (lam 0), hcoord_le (lam 1)]
  let lamStar : Fin 2 → ℝ := fun _ ↦ -Real.log 2
  have hat_star :
      (∑ j : Fin 2, lamStar j * ρ.weights j) -
        ∑ k : Fin 2, ρ.weights k * Real.log (offspringMGF μ k lamStar) = 1 - Real.log 2 := by
    rw [hobj lamStar]
    simp only [lamStar, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hStrong.toGlobalMGFSupportTwo.rateFunction_eq_sSup_range ρ]
  exact le_antisymm
    (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hupper))
    (le_csSup ⟨1 - Real.log 2, Set.forall_mem_range.mpr hupper⟩ ⟨lamStar, hat_star⟩)

/-- **Concrete `m = 2` Poisson limit-theorem instantiation.** Instantiates the total progeny
limit theorem on the explicit `m = 2` unit-rate Poisson offspring family (`μ k j = Poisson(1)`),
uniform initial type distribution `p = (1/2, 1/2)`, interior target direction `ρ = (1/2, 1/2)`,
and balanced sequence `nSeq N = (N + 1, N + 1)`. In this supercritical regime, the rate function
evaluates explicitly to `Γ(ρ) = 1 - log 2 > 0`, giving both logarithmic decay rate `log 2 - 1`
and exponential-scale decay `exp(log 2 - 1)`. -/
theorem exists_multitype_limit_theorem_witness :
    ∃ (μ : Fin 2 → Fin 2 → PMF ℕ) (p ρ : Convexity.StdSimplex ℝ (Fin 2))
      (nSeq : ℕ → (Fin 2 → ℕ)),
      StrongOffspringAssumption μ ∧
      SequenceAssumption nSeq ρ ∧
      (∀ j : Fin 2, 0 < ρ.weights j) ∧
      (∀ N : ℕ, nSeq N = fun _ ↦ N + 1) ∧
      0 < rateFunction μ ρ ∧
      rateFunction μ ρ = 1 - Real.log 2 ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
        Filter.atTop (𝓝 (-(1 - Real.log 2))) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (1 / ((2 * (N + 1) : ℕ) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
        Filter.atTop (𝓝 (Real.log 2 - 1)) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (totalProgenyProb μ p (nSeq N)) ^ (1 / (totalSize (nSeq N) : ℝ)))
        Filter.atTop (𝓝 (Real.exp (-(1 - Real.log 2)))) := by
  obtain ⟨μ, p, ρ, nSeq, hμ_val, _, hρ_val, hnSeq_val, hStrong, _, hSeq, hρ_pos⟩ :=
    exists_nondegenerate_multitype_setting
  have hrate : rateFunction μ ρ = 1 - Real.log 2 :=
    poissonTwoType_rateFunction_eq hStrong hμ_val hρ_val
  have hrate_pos : 0 < rateFunction μ ρ := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlog2 : Real.log 2 < 1 := by
      simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hexp1
    linarith
  have hlim_log :=
    tendsto_inv_totalSize_mul_log_totalProgenyProb μ hStrong.toOffspringAssumption p ρ hρ_pos nSeq
      hSeq
  rw [hrate] at hlim_log
  have hlim_rpow :=
    tendsto_totalProgenyProb_rpow_inv_totalSize μ hStrong.toOffspringAssumption p ρ hρ_pos nSeq hSeq
  rw [hrate] at hlim_rpow
  have hlim_explicit : Filter.Tendsto
      (fun N : ℕ ↦ (1 / ((2 * (N + 1) : ℕ) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop (𝓝 (Real.log 2 - 1)) := by
    have hfun : (fun N : ℕ ↦ (1 / ((2 * (N + 1) : ℕ) : ℝ)) *
        Real.log (totalProgenyProb μ p (nSeq N))) =
        fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)) := by
      ext N
      have htot : totalSize (nSeq N) = 2 * (N + 1) := by
        simp [totalSize_def, hnSeq_val N, two_mul]
      rw [htot]
    rw [hfun]
    convert hlim_log using 2
    ring
  exact ⟨μ, p, ρ, nSeq, hStrong, hSeq, hρ_pos, hnSeq_val, hrate_pos, hrate,
    hlim_log, hlim_explicit, hlim_rpow⟩

private lemma hasSum_geomHalf_real :
    HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) ^ (l + 1)) 1 := by
  have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hval] at h1
  refine h1.congr fun l ↦ ?_
  ring

private lemma hasSum_geomHalf_ennreal :
    HasSum (fun l : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (l + 1))) 1 := by
  refine ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp ?_)
  convert hasSum_geomHalf_real using 1
  · ext l
    exact Real.coe_toNNReal _ (by positivity)
  · rfl

private def geomHalfPMF : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (l + 1)), hasSum_geomHalf_ennreal⟩

private lemma geomHalfPMF_apply_toReal (l : ℕ) :
    (geomHalfPMF l).toReal = (1 / 2 : ℝ) ^ (l + 1) :=
  ENNReal.toReal_ofReal (by positivity)

private lemma summable_geomHalf_mul_exp {t : ℝ} (ht : t < Real.log 2) :
    Summable fun l : ℕ ↦ (geomHalfPMF l).toReal * Real.exp (t * (l : ℝ)) := by
  have hexp : Real.exp t < 2 := by
    calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht
      _ = 2 := Real.exp_log (by norm_num)
  have hlt : (1 / 2 : ℝ) * Real.exp t < 1 := by linarith
  refine ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (1 / 2 : ℝ)).congr
    fun l ↦ ?_
  rw [geomHalfPMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
  ring

private lemma marginalMGF_geomHalf {t : ℝ} (ht : t < Real.log 2) :
    marginalMGF geomHalfPMF t = 1 / (2 - Real.exp t) := by
  have hexp : Real.exp t < 2 := by
    calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht
      _ = 2 := Real.exp_log (by norm_num)
  have hlt : (1 / 2 : ℝ) * Real.exp t < 1 := by linarith
  have hsum := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left (1 / 2 : ℝ)
  have hcongr : HasSum (fun l : ℕ ↦ (geomHalfPMF l).toReal * Real.exp (t * (l : ℝ)))
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * Real.exp t)⁻¹) := by
    convert hsum using 1
    ext l
    rw [geomHalfPMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
    ring
  rw [marginalMGF_def, hcongr.tsum_eq]
  have hne : 2 - Real.exp t ≠ 0 := by linarith
  field_simp [hne]

private lemma not_summable_geomHalf {t : ℝ} (ht : Real.log 2 ≤ t) :
    ¬ Summable fun l : ℕ ↦ (geomHalfPMF l).toReal * Real.exp (t * (l : ℝ)) := by
  intro hsum
  have hexp : (2 : ℝ) ≤ Real.exp t := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have hterm : ∀ l : ℕ, (1 / 2 : ℝ) ≤ (geomHalfPMF l).toReal * Real.exp (t * (l : ℝ)) := by
    intro l
    have hpow : (2 : ℝ) ^ l ≤ (Real.exp t) ^ l := pow_le_pow_left₀ (by norm_num) hexp l
    rw [geomHalfPMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
    have hmul : (1 / 2 : ℝ) ^ (l + 1) * (2 : ℝ) ^ l = 1 / 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (l + 1) * (2 : ℝ) ^ l := hmul.symm
      _ ≤ (1 / 2 : ℝ) ^ (l + 1) * (Real.exp t) ^ l :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hzero := hsum.tendsto_atTop_zero
  have hge := ge_of_tendsto hzero (Eventually.of_forall hterm)
  linarith

private def geomUniformSimplex : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ)
  nonneg _ := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp

/-- **Concrete `m = 2` geometric (`Geom(1/2)`) limit-theorem instantiation.** Constructs a
two-type offspring family with `μ k j = Geom(1/2)` (`P(X_{k,j} = l) = 2^{-(l + 1)}`), uniform
root distribution `p = (1/2, 1/2)`, interior target direction `ρ = (1/2, 1/2)`, and balanced
sequence `nSeq N = (N + 1, N + 1)`. This family satisfies `OffspringAssumption` (with MGF finite on
`‖λ‖₂ < log 2`) while failing `StrongOffspringAssumption` (since the MGF diverges at `λ = log 2`),
and attains the exact nonzero asymptotic rate `Γ(ρ) = log (32 / 27) > 0`. -/
theorem exists_geometric_limit_theorem_witness :
    ∃ (μ : Fin 2 → Fin 2 → PMF ℕ) (p ρ : Convexity.StdSimplex ℝ (Fin 2))
      (nSeq : ℕ → (Fin 2 → ℕ)),
      OffspringAssumption μ ∧
      ¬ StrongOffspringAssumption μ ∧
      SequenceAssumption nSeq ρ ∧
      (∀ j : Fin 2, 0 < ρ.weights j) ∧
      (∀ N : ℕ, nSeq N = fun _ ↦ N + 1) ∧
      0 < rateFunction μ ρ ∧
      rateFunction μ ρ = Real.log (32 / 27) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
        Filter.atTop (𝓝 (-Real.log (32 / 27))) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (totalProgenyProb μ p (nSeq N)) ^ (1 / (totalSize (nSeq N) : ℝ)))
        Filter.atTop (𝓝 (Real.exp (-Real.log (32 / 27)))) := by
  let μ : Fin 2 → Fin 2 → PMF ℕ := fun _ _ ↦ geomHalfPMF
  let ρ : Convexity.StdSimplex ℝ (Fin 2) := geomUniformSimplex
  let nSeq : ℕ → (Fin 2 → ℕ) := fun N _ ↦ N + 1
  have hρ_val : ∀ j : Fin 2, ρ.weights j = 1 / 2 := fun j ↦ by
    simp [ρ, geomUniformSimplex]
  have hρ_pos : ∀ j : Fin 2, 0 < ρ.weights j := fun j ↦ by
    rw [hρ_val j]
    norm_num
  have hoff : OffspringAssumption μ := by
    refine ⟨⟨Real.log 2, Real.log_pos (by norm_num), fun lam hlam _ j ↦ ?_⟩, fun _ _ l ↦ ?_⟩
    · have habs : |lam j| ≤ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm lam‖ := by
        simpa using PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 2 → ℝ)).symm lam) j
      have hj : lam j < Real.log 2 := (le_abs_self (lam j)).trans_lt (habs.trans_lt hlam)
      exact summable_geomHalf_mul_exp hj
    · rw [geomHalfPMF_apply_toReal]
      positivity
  have hnot_strong : ¬ StrongOffspringAssumption μ := by
    intro hS
    exact not_summable_geomHalf le_rfl (hS.1 (fun _ ↦ Real.log 2) 0 0)
  have hSeq : SequenceAssumption nSeq ρ := by
    refine ⟨?_, 0, le_rfl, fun N ↦ ?_⟩
    · have hsz : (fun N ↦ totalSize (nSeq N)) = fun N ↦ 2 * (N + 1) := by
        ext N
        simp [totalSize_def, nSeq, two_mul]
      rw [hsz]
      exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    · have hzero : (fun j : Fin 2 ↦
          (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j) = 0 := by
        ext j
        simp only [nSeq, totalSize_def, hρ_val, Fin.sum_univ_two, Pi.zero_apply]
        push_cast
        ring
      rw [hzero]
      simp
  let obj : (Fin 2 → ℝ) → ℝ := fun lam ↦
    (∑ j : Fin 2, lam j * ρ.weights j) -
      ∑ k : Fin 2, ρ.weights k * Real.log (offspringMGF μ k lam)
  have hdom : ∀ lam : Fin 2 → ℝ,
      (∀ k : Fin 2, 0 < ρ.weights k → SummableOffspringMGF μ k lam) ↔
        ∀ j : Fin 2, lam j < Real.log 2 := by
    intro lam
    constructor
    · intro hlam j
      have hmarg := (summableOffspringMGF_iff_marginal μ 0 lam).mp (hlam 0 (hρ_pos 0)) j
      by_contra hle
      exact not_summable_geomHalf (not_lt.mp hle) hmarg
    · intro hj k _
      exact (summableOffspringMGF_iff_marginal μ k lam).mpr fun j ↦
        summable_geomHalf_mul_exp (hj j)
  have hobj_eval : ∀ lam : Fin 2 → ℝ, (∀ j : Fin 2, lam j < Real.log 2) →
      obj lam =
        ((1 / 2 : ℝ) * lam 0 + Real.log (2 - Real.exp (lam 0))) +
        ((1 / 2 : ℝ) * lam 1 + Real.log (2 - Real.exp (lam 1))) := by
    intro lam hlam
    have hmgf (k : Fin 2) : Real.log (offspringMGF μ k lam) =
        -Real.log (2 - Real.exp (lam 0)) - Real.log (2 - Real.exp (lam 1)) := by
      have hm (j : Fin 2) :
          Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ)) :=
        summable_geomHalf_mul_exp (hlam j)
      have h2_0 : 0 < 2 - Real.exp (lam 0) := by
        have := Real.exp_lt_exp.mpr (hlam 0)
        rw [Real.exp_log (by norm_num)] at this
        linarith
      have h2_1 : 0 < 2 - Real.exp (lam 1) := by
        have := Real.exp_lt_exp.mpr (hlam 1)
        rw [Real.exp_log (by norm_num)] at this
        linarith
      rw [offspringMGF_eq_prod μ k lam hm, Fin.prod_univ_two]
      change Real.log (marginalMGF geomHalfPMF (lam 0) * marginalMGF geomHalfPMF (lam 1)) = _
      rw [marginalMGF_geomHalf (hlam 0), marginalMGF_geomHalf (hlam 1),
        Real.log_mul (div_pos one_pos h2_0).ne' (div_pos one_pos h2_1).ne',
        one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    dsimp only [obj]
    simp only [Fin.sum_univ_two, hρ_val, hmgf]
    ring
  have hcoord_le : ∀ x : ℝ, x < Real.log 2 →
      (1 / 2 : ℝ) * x + Real.log (2 - Real.exp x) ≤ (1 / 2 : ℝ) * Real.log (32 / 27) := by
    intro x hx
    have hexp_lt : Real.exp x < 2 := by
      calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
        _ = 2 := Real.exp_log (by norm_num)
    have h2_pos : 0 < 2 - Real.exp x := by linarith
    have hprod_pos : 0 < Real.exp x * (2 - Real.exp x) ^ 2 := by positivity
    have hpoly : (32 : ℝ) / 27 - Real.exp x * (2 - Real.exp x) ^ 2 =
        (8 - 3 * Real.exp x) * (3 * Real.exp x - 2) ^ 2 / 27 := by ring
    have hprod_le : Real.exp x * (2 - Real.exp x) ^ 2 ≤ 32 / 27 := by
      have hfactor : 0 ≤ (8 - 3 * Real.exp x) * (3 * Real.exp x - 2) ^ 2 / 27 := by
        have h8 : 0 ≤ 8 - 3 * Real.exp x := by linarith
        positivity
      linarith
    have hlog_le := Real.log_le_log hprod_pos hprod_le
    rw [Real.log_mul (Real.exp_pos x).ne' (pow_pos h2_pos 2).ne', Real.log_exp,
      Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  have hupper : ∀ lam : Fin 2 → ℝ,
      (∀ k : Fin 2, 0 < ρ.weights k → SummableOffspringMGF μ k lam) →
      obj lam ≤ Real.log (32 / 27) := by
    intro lam hlam
    have hlt := (hdom lam).mp hlam
    rw [hobj_eval lam hlt]
    linarith [hcoord_le (lam 0) (hlt 0), hcoord_le (lam 1) (hlt 1)]
  let lamStar : Fin 2 → ℝ := fun _ ↦ Real.log (2 / 3)
  have hlamStar_lt : ∀ j : Fin 2, lamStar j < Real.log 2 := fun _ ↦
    Real.log_lt_log (by norm_num) (by norm_num)
  have hat_star : obj lamStar = Real.log (32 / 27) := by
    rw [hobj_eval lamStar hlamStar_lt]
    simp only [lamStar, Real.exp_log (by norm_num : (0 : ℝ) < 2 / 3)]
    have hnum1 : (2 : ℝ) - 2 / 3 = 4 / 3 := by norm_num
    rw [hnum1]
    have hmul : (1 / 2 : ℝ) * Real.log (2 / 3) + Real.log (4 / 3) +
        ((1 / 2 : ℝ) * Real.log (2 / 3) + Real.log (4 / 3)) =
        Real.log (2 / 3) + Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hmul, ← Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hrate : rateFunction μ ρ = Real.log (32 / 27) := by
    rw [rateFunction_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨obj lamStar, lamStar, (hdom lamStar).mpr hlamStar_lt, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      exact hupper lam hlam
    · refine le_csSup ⟨Real.log (32 / 27), ?_⟩ ⟨lamStar, (hdom lamStar).mpr hlamStar_lt, hat_star⟩
      rintro _ ⟨lam, hlam, rfl⟩
      exact hupper lam hlam
  have hrate_pos : 0 < rateFunction μ ρ := by
    rw [hrate]
    exact Real.log_pos (by norm_num)
  have hlim_log :=
    tendsto_inv_totalSize_mul_log_totalProgenyProb μ hoff ρ ρ hρ_pos nSeq hSeq
  rw [hrate] at hlim_log
  have hlim_rpow :=
    tendsto_totalProgenyProb_rpow_inv_totalSize μ hoff ρ ρ hρ_pos nSeq hSeq
  rw [hrate] at hlim_rpow
  exact ⟨μ, ρ, ρ, nSeq, hoff, hnot_strong, hSeq, hρ_pos, fun _ ↦ rfl, hrate_pos, hrate,
    hlim_log, hlim_rpow⟩

end Papers.arxiv_2503_22518
