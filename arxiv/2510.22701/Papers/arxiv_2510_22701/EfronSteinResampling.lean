module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.MartingaleDecomp

/-!
# Efron–Stein Resampling Variance Inequality and Polynomial Moment Bounds

Efron–Stein resampling variance inequality for the bulk Weibull$(d)$ matching cost $W_{n,2}$,
together with polynomial-in-$n$ integrability bounds for resampled differences and a
Cauchy–Schwarz set-integral estimate under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.variance_bulkCost_le_half_sum_resampled`: Efron–Stein variance
  inequality $\mathrm{Var}(W_{n,2}) \le \frac{1}{2} \sum_{k=1}^{m_n}
  \mathbb{E}[(W_{n,2} - W_{n,2}^k)^2]$.
* `Papers.arxiv_2510_22701.add_pow_le_mul_pow`,
  `Papers.arxiv_2510_22701.bulkCost_sub_pow_integrable_and_le`,
  `Papers.arxiv_2510_22701.setIntegral_pow_le_sqrt_mul`: polynomial-in-$n$ resampling
  moment integrability and set-integral Cauchy–Schwarz bound used in Lemma 3.1.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 4: Efron–Stein resampling variance step in Lemma 4.2.
* Section 7: preliminary polynomial moment bound and bad-event Cauchy–Schwarz
  step in the proof of Lemma 3.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-- Efron–Stein resampling variance inequality for the bulk Weibull matching cost: for $d > 0$,
$\mathrm{Var}(W_{n,2}) \le \frac{1}{2} \sum_{k=1}^{m_n} \mathbb{E}[(W_{n,2} - W_{n,2}^k)^2]$. -/
theorem variance_bulkCost_le_half_sum_resampled {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ : ℕ) :
    Var[bulkCost (n := n) d α κ; expResampleMeasure n] ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ),
        ∫ ω, (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ 2 ∂expResampleMeasure n := by
  rw [variance_bulkCost_eq_sum_martingaleDiff_sq hd α κ, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  let D : ExpResampleSample n → ℝ := fun ω ↦ bulkCost d α κ ω - bulkCostResampled d α κ k ω
  let Δ : ExpResampleSample n → ℝ := martingaleDiff d α κ k
  let Δ' : ExpResampleSample n → ℝ := Δ ∘ expSwap n k
  have hmp_sw := measurePreserving_expSwap n k
  have hW_mem := memLp_bulkCost (n := n) hd α κ
  have hWk_mem : MemLp (bulkCostResampled (n := n) d α κ k) 2 (expResampleMeasure n) := by
    have heq : bulkCostResampled (n := n) d α κ k = bulkCost d α κ ∘ expSwap n k :=
      funext (bulkCostResampled_eq_comp_expSwap d α κ hk1)
    rw [heq]; exact hW_mem.comp_measurePreserving hmp_sw
  have hD_mem : MemLp D 2 (expResampleMeasure n) := hW_mem.sub hWk_mem
  have hΔ_mem : MemLp Δ 2 (expResampleMeasure n) := memLp_two_martingaleDiff hd α κ k
  have hΔ'_mem : MemLp Δ' 2 (expResampleMeasure n) := hΔ_mem.comp_measurePreserving hmp_sw
  have hD_swap : ∀ ω, D (expSwap n k ω) = -D ω := fun ω ↦ by
    have hinv : expSwap n k (expSwap n k ω) = ω := by
      by_cases hkn : k ≤ n
      · have hk_and : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
        rw [expSwap_def, expSwap_def]; simp only [hk_and]
        apply Prod.ext <;> funext i <;> by_cases hi : i = ⟨k - 1, by omega⟩ <;> simp [hi]
      · have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by omega
        rw [expSwap_def, expSwap_def]; simp [hnot]
    dsimp only [D]
    rw [bulkCostResampled_eq_comp_expSwap d α κ hk1 (expSwap n k ω), hinv,
      bulkCostResampled_eq_comp_expSwap d α κ hk1 ω]
    ring
  have h_DΔ : ∫ ω, D ω * Δ ω ∂expResampleMeasure n = ∫ ω, (Δ ω) ^ 2 ∂expResampleMeasure n := by
    have hmp_fst : MeasurePreserving Prod.fst
        ((expResampleMeasure n).prod (expResampleMeasure n)) (expResampleMeasure n) :=
      measurePreserving_fst
    have hmp_cs := hmp_fst.comp (measurePreserving_coupleSpliceSwap n k)
    let G : ExpResampleSample n → ℝ := fun u ↦ Δ u * D u
    have hG_int : Integrable G (expResampleMeasure n) := hΔ_mem.integrable_mul hD_mem
    have hG_prod : Integrable (G ∘ (Prod.fst ∘ coupleSpliceSwap n k))
        ((expResampleMeasure n).prod (expResampleMeasure n)) :=
      hmp_cs.integrable_comp_of_integrable hG_int
    have hΔ_inv : ∀ ω z, Δ (coupleSpliceSwap n k (ω, z)).1 = Δ ω := fun ω z ↦ by
      dsimp only [Δ]
      rw [martingaleDiff_def, martingaleDiff_def,
        bulkCondExp_eq_comp_expPrefix d α κ k, bulkCondExp_eq_comp_expPrefix d α κ k ω,
        expPrefix_coupleSpliceSwap_fst k (ω, z),
        bulkCondExp_eq_comp_expPrefix d α κ (k - 1),
        bulkCondExp_eq_comp_expPrefix d α κ (k - 1) ω]
      have hpref1 : expPrefix (k - 1) (coupleSpliceSwap n k (ω, z)).1 = expPrefix (k - 1) ω := by
        rw [coupleSpliceSwap_fst]
        ext i; by_cases hi : i.1 < k - 1
        · have hik : i.1 < k := by omega
          simp [expPrefix_def, hi, hik]
        · simp [expPrefix_def, hi]
      rw [hpref1]
    calc ∫ ω, D ω * Δ ω ∂expResampleMeasure n
        = ∫ u, G u ∂expResampleMeasure n :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = ∫ u, G u ∂((expResampleMeasure n).prod (expResampleMeasure n)).map
            (Prod.fst ∘ coupleSpliceSwap n k) := by rw [hmp_cs.map_eq]
      _ = ∫ q, (G ∘ (Prod.fst ∘ coupleSpliceSwap n k)) q
            ∂(expResampleMeasure n).prod (expResampleMeasure n) :=
          integral_map hmp_cs.measurable.aemeasurable
            (hmp_cs.map_eq.symm ▸ hG_int.aestronglyMeasurable)
      _ = ∫ ω, ∫ z, Δ (coupleSpliceSwap n k (ω, z)).1 * D (coupleSpliceSwap n k (ω, z)).1
            ∂expResampleMeasure n ∂expResampleMeasure n := integral_prod _ hG_prod
      _ = ∫ ω, (Δ ω) ^ 2 ∂expResampleMeasure n := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp_rw [hΔ_inv ω, integral_const_mul]
          rw [show (fun z ↦ D (coupleSpliceSwap n k (ω, z)).1) =
              fun z ↦ bulkCost d α κ (spliceExp k ω.1 z.1, z.2) -
                bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) from
              funext fun z ↦ by simp only [D, coupleSpliceSwap_fst],
            ← martingaleDiff_eq_integral_sub hd α κ k hk1 ω, sq]
  have h_DΔ' : ∫ ω, D ω * Δ' ω ∂expResampleMeasure n =
      -(∫ ω, (Δ ω) ^ 2 ∂expResampleMeasure n) := by
    let H : ExpResampleSample n → ℝ := fun u ↦ D u * Δ u
    have hH_int : Integrable H (expResampleMeasure n) := hD_mem.integrable_mul hΔ_mem
    have hcomp_int : ∫ ω, D (expSwap n k ω) * Δ (expSwap n k ω) ∂expResampleMeasure n =
        ∫ ω, D ω * Δ ω ∂expResampleMeasure n := by
      calc ∫ ω, (H ∘ expSwap n k) ω ∂expResampleMeasure n
          = ∫ u, H u ∂(expResampleMeasure n).map (expSwap n k) :=
            (integral_map hmp_sw.measurable.aemeasurable
              (hmp_sw.map_eq.symm ▸ hH_int.aestronglyMeasurable)).symm
        _ = ∫ u, H u ∂expResampleMeasure n := by rw [hmp_sw.map_eq]
    have hneg : (fun ω ↦ D (expSwap n k ω) * Δ (expSwap n k ω)) =
        fun ω ↦ -(D ω * Δ' ω) := funext fun ω ↦ by
      rw [hD_swap ω]; dsimp only [Δ', Function.comp_apply]; ring
    rw [hneg, integral_neg, h_DΔ] at hcomp_int
    linarith
  have h_Δ'sq : ∫ ω, (Δ' ω) ^ 2 ∂expResampleMeasure n =
      ∫ ω, (Δ ω) ^ 2 ∂expResampleMeasure n := by
    let H : ExpResampleSample n → ℝ := fun u ↦ (Δ u) ^ 2
    have hH_int : Integrable H (expResampleMeasure n) := hΔ_mem.integrable_sq
    calc ∫ ω, (H ∘ expSwap n k) ω ∂expResampleMeasure n
        = ∫ u, H u ∂(expResampleMeasure n).map (expSwap n k) :=
          (integral_map hmp_sw.measurable.aemeasurable
            (hmp_sw.map_eq.symm ▸ hH_int.aestronglyMeasurable)).symm
      _ = ∫ u, H u ∂expResampleMeasure n := by rw [hmp_sw.map_eq]
  have h_ΔΔ' : ∫ ω, Δ ω * Δ' ω ∂expResampleMeasure n = 0 := by
    have hprod_int : Integrable (fun p : ExpSample n × ExpSample n ↦ Δ p * Δ' p)
        ((expIncrementMeasure n).prod (expIncrementMeasure n)) := by
      rw [← expResampleMeasure_def]; exact hΔ_mem.integrable_mul hΔ'_mem
    have hswap_prod := hprod_int.swap
    have hae_y : ∀ᵐ y ∂expIncrementMeasure n,
        Integrable (fun x : ExpSample n ↦ Δ (x, y) * Δ' (x, y)) (expIncrementMeasure n) :=
      ((integrable_prod_iff hswap_prod.aestronglyMeasurable).mp hswap_prod).1
    rw [expResampleMeasure_def, integral_prod_symm _ hprod_int,
      integral_congr_ae (hae_y.mono fun y hy_int ↦ ?_), integral_zero]
    have hmp_fst : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
      rw [expResampleMeasure_def]; exact measurePreserving_fst
    let ψ : ExpResampleSample n → ℝ := fun ω ↦ Δ (expSwap n k (ω.1, y))
    have hΔ_fst : ∀ x u v : ExpSample n, Δ (x, u) = Δ (x, v) := fun x u v ↦ by
      have hp : expPrefix k (x, u) = expPrefix k (x, v) := by ext i; simp [expPrefix_def]
      have hp1 : expPrefix (k - 1) (x, u) = expPrefix (k - 1) (x, v) := by
        ext i; simp [expPrefix_def]
      dsimp only [Δ]
      rw [martingaleDiff_def, martingaleDiff_def,
        bulkCondExp_eq_comp_expPrefix d α κ k (x, u),
        bulkCondExp_eq_comp_expPrefix d α κ k (x, v), hp,
        bulkCondExp_eq_comp_expPrefix d α κ (k - 1) (x, u),
        bulkCondExp_eq_comp_expPrefix d α κ (k - 1) (x, v), hp1]
    have hψ_sm : StronglyMeasurable[MeasurableSpace.comap (expPrefix (n := n) (k - 1))
        inferInstance] ψ := by
      let ins : ExpSample n → ExpSample n := fun u i ↦
        if hk_in : 1 ≤ k ∧ k ≤ n then
          if i = ⟨k - 1, by omega⟩ then y ⟨k - 1, by omega⟩
          else if i.1 < k - 1 then u i else 0
        else u i
      have hins : Measurable ins := Measurable.of_eval fun i : Fin n ↦ by
        by_cases hk_in : 1 ≤ k ∧ k ≤ n
        · by_cases hi : i = ⟨k - 1, by omega⟩
          · have hfn : (fun u : ExpSample n ↦ ins u i) = fun _ ↦ y ⟨k - 1, by omega⟩ := by
              ext u; simp [ins, hk_in, hi]
            rw [hfn]; exact measurable_const
          · by_cases hlt : i.1 < k - 1
            · have hfn : (fun u : ExpSample n ↦ ins u i) = Function.eval i := by
                ext u; simp [ins, hk_in, hi, hlt]
              rw [hfn]; exact measurable_pi_apply i
            · have hfn : (fun u : ExpSample n ↦ ins u i) = fun _ ↦ 0 := by
                ext u; simp [ins, hk_in, hi, hlt]
              rw [hfn]; exact measurable_const
        · have hfn : (fun u : ExpSample n ↦ ins u i) = Function.eval i := by
            ext u; simp [ins, hk_in]
          rw [hfn]; exact measurable_pi_apply i
      have hpref_eq : ∀ ω : ExpResampleSample n,
          expPrefix k (expSwap n k (ω.1, y)) = ins (expPrefix (k - 1) ω) := fun ω ↦ by
        ext i
        by_cases hk_in : 1 ≤ k ∧ k ≤ n
        · rw [expSwap_def]
          simp only [hk_in, and_self, ↓reduceDIte, expPrefix_def, ins]
          by_cases hi : i = ⟨k - 1, by omega⟩
          · have hlt : i.1 < k := by rw [hi]; dsimp; omega
            simp only [hlt, ↓reduceIte]
            simp only [hi, ↓reduceIte]
          · have hne_val : i.1 ≠ k - 1 := fun h ↦ hi (Fin.ext h)
            by_cases hlt : i.1 < k - 1
            · have hlt_k : i.1 < k := by omega
              simp [hi, hlt, hlt_k]
            · have hnot_k : ¬ i.1 < k := by omega
              simp [hi, hlt, hnot_k]
        · have hlt_k : i.1 < k := by have := i.2; omega
          have hlt_k1 : i.1 < k - 1 := by have := i.2; omega
          rw [expSwap_def]; simp [hk_in, expPrefix_def, ins, hlt_k, hlt_k1]
      let gΔ : ExpSample n → ℝ := fun u ↦
        bulkCondExp d α κ k (u, 0) - bulkCondExp d α κ (k - 1) (u, 0)
      have hgΔ : StronglyMeasurable gΔ :=
        (stronglyMeasurable_bulkCondExp_sample d α κ k).sub
          (stronglyMeasurable_bulkCondExp_sample d α κ (k - 1))
      have hψ_eq : ψ = (gΔ ∘ ins) ∘ expPrefix (k - 1) := by
        ext ω; simp only [ψ, Δ, gΔ, Function.comp_apply, ← hpref_eq ω]
        have hp1 : expPrefix (k - 1) (expPrefix k (expSwap n k (ω.1, y)), 0) =
            expPrefix (k - 1) (expSwap n k (ω.1, y)) := by
          ext i; by_cases hi : i.1 < k - 1
          · have hik : i.1 < k := by omega
            simp [expPrefix_def, hi, hik]
          · simp [expPrefix_def, hi]
        rw [martingaleDiff_def,
          bulkCondExp_eq_comp_expPrefix d α κ k (expSwap n k (ω.1, y)),
          bulkCondExp_eq_comp_expPrefix d α κ (k - 1) (expSwap n k (ω.1, y)),
          bulkCondExp_eq_comp_expPrefix d α κ (k - 1) (expPrefix k (expSwap n k (ω.1, y)), 0),
          hp1]
      rw [hψ_eq]
      exact (hgΔ.comp_measurable hins).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    have hm := (measurable_expPrefix (n := n) (k - 1)).comap_le
    let f_slice : ExpSample n → ℝ := fun x ↦ Δ (x, y) * Δ' (x, y)
    have hcomp_prod : ψ * Δ = f_slice ∘ Prod.fst := by
      ext ω; simp only [Pi.mul_apply, Function.comp_apply, ψ, Δ', f_slice]
      rw [hΔ_fst ω.1 ω.2 y, mul_comm]
    have hψΔ_int : Integrable (ψ * Δ) (expResampleMeasure n) := by
      rw [hcomp_prod]; exact hmp_fst.integrable_comp_of_integrable hy_int
    have hcond : (expResampleMeasure n)[ψ * Δ |
        MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance]
        =ᵐ[expResampleMeasure n] 0 :=
      (condExp_mul_of_stronglyMeasurable_left hψ_sm hψΔ_int
        (integrable_martingaleDiff hd α κ k)).trans
        ((condExp_comap_expPrefix_martingaleDiff_ae_eq_zero hd α κ k hk1).mono
          fun ω hω ↦ by
            have hω' : (expResampleMeasure n)[Δ |
                MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance] ω = 0 := hω
            simp only [Pi.mul_apply, Pi.zero_apply, hω', mul_zero])
    have heq_int : ∫ x, f_slice x ∂expIncrementMeasure n =
        ∫ ω, (ψ * Δ) ω ∂expResampleMeasure n := by
      calc ∫ x, f_slice x ∂expIncrementMeasure n
          = ∫ x, f_slice x ∂(expResampleMeasure n).map Prod.fst := by rw [hmp_fst.map_eq]
        _ = ∫ ω, f_slice ω.1 ∂expResampleMeasure n :=
            integral_map hmp_fst.measurable.aemeasurable
              (hmp_fst.map_eq.symm ▸ hy_int.aestronglyMeasurable)
        _ = ∫ ω, (ψ * Δ) ω ∂expResampleMeasure n :=
            integral_congr_ae (.of_forall fun ω ↦ (congrFun hcomp_prod ω).symm)
    change ∫ x, f_slice x ∂expIncrementMeasure n = 0
    rw [heq_int, ← integral_condExp hm, integral_congr_ae hcond]; simp
  have h0_le : 0 ≤ ∫ ω, (D ω - (Δ ω - Δ' ω)) ^ 2 ∂expResampleMeasure n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hi_sq : Integrable (fun ω ↦ (D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2))
      (expResampleMeasure n) :=
    hD_mem.integrable_sq.add (hΔ_mem.integrable_sq.add hΔ'_mem.integrable_sq)
  have hi_cr : Integrable (fun ω ↦ (D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω)
      (expResampleMeasure n) :=
    ((hD_mem.integrable_mul hΔ_mem).sub (hD_mem.integrable_mul hΔ'_mem)).add
      (hΔ_mem.integrable_mul hΔ'_mem)
  have hexp : (fun ω ↦ (D ω - (Δ ω - Δ' ω)) ^ 2) =
      fun ω ↦ ((D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2)) -
        2 * ((D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω) := funext fun _ ↦ by ring
  rw [hexp, integral_sub hi_sq (hi_cr.const_mul 2)] at h0_le
  have hint_sq : ∫ ω, ((D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2)) ∂expResampleMeasure n =
      (∫ ω, (D ω) ^ 2 ∂expResampleMeasure n) +
        ((∫ ω, (Δ ω) ^ 2 ∂expResampleMeasure n) +
          (∫ ω, (Δ' ω) ^ 2 ∂expResampleMeasure n)) := by
    have h1 := integral_add hD_mem.integrable_sq (hΔ_mem.integrable_sq.add hΔ'_mem.integrable_sq)
    have h2 := integral_add hΔ_mem.integrable_sq hΔ'_mem.integrable_sq
    exact h1.trans (congrArg _ h2)
  have hint_cr : ∫ ω, 2 * ((D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω) ∂expResampleMeasure n =
      2 * (((∫ ω, D ω * Δ ω ∂expResampleMeasure n) -
        (∫ ω, D ω * Δ' ω ∂expResampleMeasure n)) +
          (∫ ω, Δ ω * Δ' ω ∂expResampleMeasure n)) := by
    have h1 := integral_const_mul (2 : ℝ) (fun ω ↦ (D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω)
      (μ := expResampleMeasure n)
    have h2 := integral_add ((hD_mem.integrable_mul hΔ_mem).sub (hD_mem.integrable_mul hΔ'_mem))
      (hΔ_mem.integrable_mul hΔ'_mem)
    have h3 := integral_sub (hD_mem.integrable_mul hΔ_mem) (hD_mem.integrable_mul hΔ'_mem)
    exact h1.trans (congrArg (2 * ·) (h2.trans (congrArg (· + _) h3)))
  rw [hint_sq, hint_cr, h_DΔ, h_DΔ', h_ΔΔ', h_Δ'sq] at h0_le
  linarith

/-- Elementary convexity bound $(a + b)^p \le 2^p (a^p + b^p)$ for $a, b \ge 0$ and
$p \in \mathbb{N}$. -/
theorem add_pow_le_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = 2 ^ p * b ^ p := mul_pow 2 b p
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha p]) (by positivity)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = 2 ^ p * a ^ p := mul_pow 2 a p
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb p]) (by positivity)

/-- Polynomial-in-$n$ integrability and moment bound for $|W_{n,2} - W_{n,2}^k|^p$ with $d > 0$
and $p \ge 1$. -/
theorem bulkCost_sub_pow_integrable_and_le {d : ℝ} (hd : 0 < d) (α : ℝ)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (n κ k : ℕ), 1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p)
        (expResampleMeasure n) ∧
        ∫ ω, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p ∂expResampleMeasure n ≤
          C * (n : ℝ) ^ ((p : ℝ) * (1 + 1 / d)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := integral_weibullMatchedCost_rpow_le_poly (r := (p : ℝ)) hp_pos hd
  refine ⟨(2 : ℝ) ^ (p + 1) * C₀, by positivity, fun n κ k hk1 hkm ↦ ?_⟩
  rw [bulkCutoff_def] at hkm
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := bulkCutoff n κ
  have hm_le_n : m ≤ n := by dsimp [m]; rw [bulkCutoff_def]; exact Nat.sub_le n κ
  have hlam1 : 1 ≤ lambdaCutoff α n := by
    rw [lambdaCutoff_def]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
  have hcard_le : ((Finset.Icc (lambdaCutoff α n) m).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (Finset.Icc (lambdaCutoff α n) m).card ≤ n by
      rw [Nat.card_Icc]; omega)
  have hmp_sw := measurePreserving_expSwap n k
  have hint_m : Integrable (fun ω : ExpResampleSample n ↦ (weibullMatchedCost d m ω) ^ p)
      (expResampleMeasure n) :=
    (integrable_weibullMatchedCost_rpow hp_pos hd m).congr
      (.of_forall fun ω ↦ Real.rpow_natCast _ p)
  have hint_mk : Integrable
      (fun ω : ExpResampleSample n ↦ (weibullMatchedCostResampled d k m ω) ^ p)
      (expResampleMeasure n) := by
    have heq : (fun ω : ExpResampleSample n ↦ (weibullMatchedCostResampled d k m ω) ^ p) =
        (fun ω : ExpResampleSample n ↦ (weibullMatchedCost d m ω) ^ p) ∘ expSwap n k :=
      funext fun ω ↦ by
        simp only [Function.comp_apply, weibullMatchedCostResampled_eq_comp_expSwap d hk1 ω]
    rw [heq]; exact hmp_sw.integrable_comp_of_integrable hint_m
  let dom : ExpResampleSample n → ℝ := fun ω ↦
    (2 * (n : ℝ)) ^ p *
      ((weibullMatchedCost d m ω) ^ p + (weibullMatchedCostResampled d k m ω) ^ p)
  have hdom_int : Integrable dom (expResampleMeasure n) :=
    (hint_m.add hint_mk).const_mul ((2 * (n : ℝ)) ^ p)
  have hdiff_meas : Measurable
      (fun ω : ExpResampleSample n ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p) :=
    (((measurable_bulkCost d α κ).sub (measurable_bulkCostResampled d α κ k)).norm).pow_const p
  have hae_le : ∀ᵐ ω ∂expResampleMeasure n,
      |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p ≤ dom ω := by
    have hall : ∀ᵐ ω ∂expResampleMeasure n, ∀ j : ℕ, 0 ≤ expStep (n := n) j ω :=
      ae_all_iff.mpr fun j ↦ ae_nonneg_expStep j
    have hall_sw : ∀ᵐ ω ∂expResampleMeasure n, ∀ j : ℕ, 0 ≤ expStep (n := n) j (expSwap n k ω) :=
      hmp_sw.quasiMeasurePreserving.ae hall
    filter_upwards [hall, hall_sw] with ω hω hω_sw
    have hY_mono : ∀ {a b : ℕ}, a ≤ b → ∀ u : ExpResampleSample n,
        (∀ j, 0 ≤ expStep j u) → 0 ≤ weibullMatchedCost d a u ∧
          weibullMatchedCost d a u ≤ weibullMatchedCost d b u := fun {a b} hab u hu ↦ by
      have ha0 : 0 ≤ expMatchedCost a u := by
        rw [expMatchedCost_def]; exact Finset.sum_nonneg fun j _ ↦ hu j
      have hab_le : expMatchedCost a u ≤ expMatchedCost b u := by
        rw [expMatchedCost_def, expMatchedCost_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
          fun j _ _ ↦ hu j
      rw [weibullMatchedCost_def, weibullMatchedCost_def]
      exact ⟨Real.rpow_nonneg ha0 _, Real.rpow_le_rpow ha0 hab_le (div_pos one_pos hd).le⟩
    obtain ⟨hm1_nn, _⟩ := hY_mono (le_refl m) ω hω
    obtain ⟨hm2_nn, _⟩ := hY_mono (le_refl m) (expSwap n k ω) hω_sw
    have hm2_nn' : 0 ≤ weibullMatchedCostResampled d k m ω := by
      rw [weibullMatchedCostResampled_eq_comp_expSwap d hk1 ω]; exact hm2_nn
    have hsum_le : |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ≤
        (n : ℝ) * (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω) := by
      rw [bulkCost_def, bulkCostResampled_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.Icc (lambdaCutoff α n) m,
          |weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω| ≤
            weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω := fun i hi ↦ by
        have him : i ≤ m := (Finset.mem_Icc.mp hi).2
        obtain ⟨h1_nn, h1_le⟩ := hY_mono him ω hω
        obtain ⟨h2_nn, h2_le⟩ := hY_mono him (expSwap n k ω) hω_sw
        rw [weibullMatchedCostResampled_eq_comp_expSwap d hk1 ω,
          weibullMatchedCostResampled_eq_comp_expSwap d hk1 ω]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]; linarith)
      calc |∑ i ∈ Finset.Icc (lambdaCutoff α n) m,
              (weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω)|
          ≤ ∑ i ∈ Finset.Icc (lambdaCutoff α n) m,
              |weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc (lambdaCutoff α n) m,
              (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (lambdaCutoff α n) m).card : ℝ) *
              (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω) := by
            simp [nsmul_eq_mul]; ring
        _ ≤ (n : ℝ) * (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω) :=
            mul_le_mul_of_nonneg_right hcard_le (by linarith)
    calc |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p
        ≤ ((n : ℝ) * (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω)) ^ p :=
          pow_le_pow_left₀ (abs_nonneg _) hsum_le p
      _ = (n : ℝ) ^ p * (weibullMatchedCost d m ω + weibullMatchedCostResampled d k m ω) ^ p :=
          mul_pow _ _ p
      _ ≤ (n : ℝ) ^ p * (2 ^ p * ((weibullMatchedCost d m ω) ^ p +
            (weibullMatchedCostResampled d k m ω) ^ p)) :=
          mul_le_mul_of_nonneg_left (add_pow_le_mul_pow hm1_nn hm2_nn' p) (by positivity)
      _ = dom ω := by dsimp only [dom]; rw [mul_pow]; ring
  have hint_diff : Integrable
      (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p) (expResampleMeasure n) :=
    hdom_int.mono' hdiff_meas.aestronglyMeasurable
      (hae_le.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)])
  refine ⟨hint_diff, ?_⟩
  have hm_int_eq : ∫ ω, (weibullMatchedCostResampled d k m ω) ^ p ∂expResampleMeasure n =
      ∫ ω, (weibullMatchedCost d m ω) ^ p ∂expResampleMeasure n := by
    let H : ExpResampleSample n → ℝ := fun u ↦ (weibullMatchedCost d m u) ^ p
    have heq : (fun ω : ExpResampleSample n ↦ (weibullMatchedCostResampled d k m ω) ^ p) =
        H ∘ expSwap n k := funext fun ω ↦ by
      simp only [H, Function.comp_apply, weibullMatchedCostResampled_eq_comp_expSwap d hk1 ω]
    rw [heq]
    calc ∫ ω, (H ∘ expSwap n k) ω ∂expResampleMeasure n
        = ∫ u, H u ∂(expResampleMeasure n).map (expSwap n k) :=
          (integral_map hmp_sw.measurable.aemeasurable
            (hmp_sw.map_eq.symm ▸ hint_m.aestronglyMeasurable)).symm
      _ = ∫ u, H u ∂expResampleMeasure n := by rw [hmp_sw.map_eq]
  have hm_le : ∫ ω, (weibullMatchedCost d m ω) ^ p ∂expResampleMeasure n ≤
      C₀ * (n : ℝ) ^ ((p : ℝ) / d) := by
    rw [show (fun ω : ExpResampleSample n ↦ (weibullMatchedCost d m ω) ^ p) =
        fun ω ↦ (weibullMatchedCost d m ω) ^ (p : ℝ) from
      funext fun ω ↦ (Real.rpow_natCast _ p).symm]
    exact hpoly n hn1 m hm_le_n
  calc ∫ ω, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ p ∂expResampleMeasure n
      ≤ ∫ ω, dom ω ∂expResampleMeasure n := integral_mono_ae hint_diff hdom_int hae_le
    _ = (2 * (n : ℝ)) ^ p * (2 * ∫ ω, (weibullMatchedCost d m ω) ^ p ∂expResampleMeasure n) := by
        dsimp only [dom]
        rw [integral_const_mul, integral_add hint_m hint_mk, hm_int_eq]; ring
    _ ≤ (2 * (n : ℝ)) ^ p * (2 * (C₀ * (n : ℝ) ^ ((p : ℝ) / d))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 : ℝ) ^ (p + 1) * C₀) * ((n : ℝ) ^ (p : ℝ) * (n : ℝ) ^ ((p : ℝ) / d)) := by
        rw [mul_pow, ← Real.rpow_natCast (n : ℝ) p, pow_succ]; ring
    _ = ((2 : ℝ) ^ (p + 1) * C₀) * (n : ℝ) ^ ((p : ℝ) * (1 + 1 / d)) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

/-- Cauchy–Schwarz set-integral bound $\int_E |f|^r\,\mathrm{d}\mu \le \sqrt{M B}$ when
$\int |f|^{2r}\,\mathrm{d}\mu \le M$ and $\mu_{\mathbb{R}}(E) \le B$. -/
theorem setIntegral_pow_le_sqrt_mul {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {f : Ω₀ → ℝ} {E : Set Ω₀}
    (hE : MeasurableSet E) {r : ℕ} {M B : ℝ} (hM_pos : 0 < M) (hB_pos : 0 < B)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ r) μ)
    (hf2_int : Integrable (fun ω ↦ |f ω| ^ (2 * r)) μ)
    (hM : ∫ ω, |f ω| ^ (2 * r) ∂μ ≤ M) (hB : μ.real E ≤ B) :
    ∫ ω in E, |f ω| ^ r ∂μ ≤ Real.sqrt (M * B) := by
  let t : ℝ := Real.sqrt (M / B)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM_pos hB_pos)
  have ht_sq : t ^ 2 = M / B := Real.sq_sqrt (div_nonneg hM_pos.le hB_pos.le)
  have hpt : ∀ ω, |f ω| ^ r ≤ (2 * t)⁻¹ * |f ω| ^ (2 * r) + t / 2 := fun ω ↦ by
    have hsq : 0 ≤ (|f ω| ^ r - t) ^ 2 := sq_nonneg _
    have hexp : (|f ω| ^ r - t) ^ 2 = |f ω| ^ (2 * r) - 2 * t * |f ω| ^ r + t ^ 2 := by
      rw [mul_comm 2 r, pow_mul]; ring
    rw [hexp] at hsq
    have hdiv : 2 * t * |f ω| ^ r ≤ |f ω| ^ (2 * r) + t ^ 2 := by linarith
    calc |f ω| ^ r = (2 * t)⁻¹ * (2 * t * |f ω| ^ r) := by field_simp [ht_pos.ne']
      _ ≤ (2 * t)⁻¹ * (|f ω| ^ (2 * r) + t ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (2 * t)⁻¹ * |f ω| ^ (2 * r) + t / 2 := by field_simp [ht_pos.ne']
  have hdom_int : IntegrableOn (fun ω ↦ (2 * t)⁻¹ * |f ω| ^ (2 * r) + t / 2) E μ :=
    ((hf2_int.const_mul (2 * t)⁻¹).add (integrable_const (t / 2))).integrableOn
  have hmono := setIntegral_mono_on hf_int.integrableOn hdom_int hE fun ω _ ↦ hpt ω
  rw [integral_add (hf2_int.const_mul (2 * t)⁻¹).integrableOn
      (integrable_const (t / 2)).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  have hset_le : ∫ ω in E, |f ω| ^ (2 * r) ∂μ ≤ M :=
    (setIntegral_le_integral hf2_int (.of_forall fun _ ↦ by positivity)).trans hM
  have hcomb : (2 * t)⁻¹ * M + μ.real E * (t / 2) ≤ M / t := by
    have h1 : (2 * t)⁻¹ * M + B * (t / 2) = M / t := by
      have hBt : B * t ^ 2 = M := by rw [ht_sq]; field_simp [hB_pos.ne']
      field_simp [ht_pos.ne']; linarith
    nlinarith [ht_pos]
  have hMt_eq : M / t = Real.sqrt (M * B) := by
    rw [← Real.sqrt_sq (div_pos hM_pos ht_pos).le]
    congr 1
    rw [div_pow, ht_sq]; field_simp [hB_pos.ne', hM_pos.ne']
  rw [← hMt_eq]
  have hstep1 : (2 * t)⁻¹ * ∫ ω in E, |f ω| ^ (2 * r) ∂μ ≤ (2 * t)⁻¹ * M :=
    mul_le_mul_of_nonneg_left hset_le (by positivity)
  linarith

end Papers.arxiv_2510_22701
