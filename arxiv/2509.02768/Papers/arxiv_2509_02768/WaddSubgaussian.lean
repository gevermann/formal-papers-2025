module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02768.RenewalOvershoot

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sub-Gaussian Post-Change ARL Bounds for Relaxed DP-CUSUM (`arXiv:2509.02768`)

Master sub-Gaussian post-change ARL upper bound for warm-start relaxed DP-CUSUM (Theorem 3,
Remark 1, and Corollary 2 in Liyan Xie and Ruizhi Zhang, *Sequential Change Detection with
Differential Privacy*, `TIT_final.tex`, `arXiv:2509.02768`),
uniform across all warm-start horizons $m_0 \in \mathbb{N}$ and thresholds $b > 0$.

## Main declarations

- `Papers.arxiv_2509_02768.relaxedDpCusum_postChangeArl_le_of_subgaussian_scale`
- `Papers.arxiv_2509_02768.relaxedDpCusum_postChangeArl_le_of_subgaussian`

## Source correspondence

From `TIT_final.tex`:

- Proof of Theorem 3, Remark 1 (`n > n_0`), and
  Corollary 2:
  `Papers.arxiv_2509_02768.relaxedDpCusum_postChangeArl_le_of_subgaussian_scale`,
  `Papers.arxiv_2509_02768.relaxedDpCusum_postChangeArl_le_of_subgaussian`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_02768

/-! ### Sub-Gaussian overshoot expectation bound -/

section OvershootBound

variable {E : Type*} [MeasurableSpace E]

private noncomputable def stepTriple (ℓ : E → ℝ) (m₀ n : ℕ) (p : (ℕ → E) × (ℕ → ℝ)) :
    ℝ × ℝ × ℝ :=
  (ℓ (p.1 n), (relaxedNoise m₀ n p.2, relaxedNoise m₀ (n + 1) p.2))

private lemma measurable_stepTriple {ℓ : E → ℝ} (hℓ : Measurable ℓ) (m₀ n : ℕ) :
    Measurable (stepTriple ℓ m₀ n) :=
  (hℓ.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
    (((measurable_relaxedNoise m₀ n).comp measurable_snd).prodMk
      ((measurable_relaxedNoise m₀ (n + 1)).comp measurable_snd))

private lemma indepFun_auxPartialSum_stepTriple {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (scale : ℝ) (m₀ n : ℕ) :
    (fun p : (ℕ → E) × (ℕ → ℝ) ↦ auxPartialSum ℓ n p.1) ⟂ᵢ[
      (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)]
      stepTriple ℓ m₀ n := by
  have hind_x : auxPartialSum ℓ n ⟂ᵢ[preChangeStreamLaw μ₁] fun x : ℕ → E ↦ ℓ (x n) :=
    indep_of_indep_of_le (indep_dataFiltration_eval_preChange μ₁ n)
      (auxPartialSum_measurable hℓ n).comap_le (hℓ.comp (comap_measurable _)).comap_le
  exact indepFun_prod_snd_of_indepFun_aux (auxPartialSum ℓ n) (fun x : ℕ → E ↦ ℓ (x n))
    (fun z : ℕ → ℝ ↦ (relaxedNoise m₀ n z, relaxedNoise m₀ (n + 1) z))
    ((auxPartialSum_measurable hℓ n).mono ((dataFiltration E).le n) le_rfl)
    (hℓ.comp (measurable_pi_apply n))
    ((measurable_relaxedNoise m₀ n).prodMk (measurable_relaxedNoise m₀ (n + 1))) hind_x

private lemma map_stepTriple_of_lt {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (scale : ℝ) {m₀ n : ℕ} (hn : 1 ≤ n) (hnm : n < m₀) :
    ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)).map
        (stepTriple ℓ m₀ n) =
      (μ₁.map ℓ).prod ((Measure.dirac 0).prod (Measure.dirac 0)) := by
  let P₁ := preChangeStreamLaw μ₁
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have h_eq : stepTriple ℓ m₀ (k + 1) =
      Prod.map (fun x : ℕ → E ↦ ℓ (x (k + 1))) (fun _ : ℕ → ℝ ↦ ((0 : ℝ), (0 : ℝ))) := by
    ext ⟨x, z⟩ <;> simp [stepTriple, show ¬ m₀ < k + 1 by omega, show ¬ m₀ < k + 1 + 1 by omega]
  rw [h_eq]
  change (P₁.prod Zlaw).map
      (Prod.map (ℓ ∘ fun x : ℕ → E ↦ x (k + 1)) (fun _ : ℕ → ℝ ↦ ((0 : ℝ), (0 : ℝ)))) = _
  rw [← Measure.map_prod_map P₁ Zlaw (hℓ.comp (measurable_pi_apply (k + 1))) measurable_const,
    Measure.map_const, measure_univ, one_smul, Measure.dirac_prod_dirac]
  congr 1
  rw [← Measure.map_map hℓ (measurable_pi_apply (k + 1)), preChangeStreamLaw_map_eval]

private lemma map_stepTriple_of_gt {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (scale : ℝ) {m₀ n : ℕ} (hn : 1 ≤ n) (hmn : m₀ < n) :
    ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)).map
        (stepTriple ℓ m₀ n) =
      (μ₁.map ℓ).prod ((dpNoiseMeasure scale).prod (dpNoiseMeasure scale)) := by
  let P₁ := preChangeStreamLaw μ₁
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have h_eq : stepTriple ℓ m₀ (k + 1) =
      Prod.map (fun x : ℕ → E ↦ ℓ (x (k + 1))) (fun z : ℕ → ℝ ↦ (z k, z (k + 1))) := by
    ext ⟨x, z⟩ <;> simp [stepTriple, hmn, hmn.trans (Nat.lt_succ_self (k + 1))]
  have hind_z : (fun z : ℕ → ℝ ↦ z k) ⟂ᵢ[Zlaw] (fun z : ℕ → ℝ ↦ z (k + 1)) :=
    (iIndepFun_infinitePi (X := fun _ (y : ℝ) ↦ y) fun _ ↦ measurable_id).indepFun (by omega)
  have hz_map : Zlaw.map (fun z : ℕ → ℝ ↦ (z k, z (k + 1))) =
      (dpNoiseMeasure scale).prod (dpNoiseMeasure scale) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
        (measurable_pi_apply (k + 1)).aemeasurable).mp hind_z,
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  rw [h_eq]
  change (P₁.prod Zlaw).map
      (Prod.map (ℓ ∘ fun x : ℕ → E ↦ x (k + 1)) (fun z : ℕ → ℝ ↦ (z k, z (k + 1)))) = _
  rw [← Measure.map_prod_map P₁ Zlaw (hℓ.comp (measurable_pi_apply (k + 1)))
      ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))), hz_map]
  congr 1
  rw [← Measure.map_map hℓ (measurable_pi_apply (k + 1)), preChangeStreamLaw_map_eval]

private noncomputable def overMomentConst (μ₁ : Measure E) (ℓ : E → ℝ) (c : ℝ≥0)
    (scale : ℝ) : ℝ :=
  ((∫ y, ℓ y ^ 2 ∂μ₁) + 2 * (∫ y, |ℓ y| ∂μ₁) * scale + (∫ y, |ℓ y| ∂μ₁)) *
    potentialConst (∫ y, ℓ y ∂μ₁) c

private lemma lintegral_overshoot_subset_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (m₀ : ℕ)
    {S : Set ℕ} (hS_pos : ∀ n ∈ S, 1 ≤ n)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ_abs : ∫⁻ z : ℝ, ENNReal.ofReal |z| ∂ρ ≤ ENNReal.ofReal scale)
    (hS_map : ∀ n ∈ S,
      ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)).map
        (stepTriple ℓ m₀ n) = (μ₁.map ℓ).prod (ρ.prod ρ)) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    ∑' n : ℕ, S.indicator (fun n ↦ ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
      {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ∂Q) n ≤
      ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) := by
  let P₁ := preChangeStreamLaw μ₁
  let Q := P₁.prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let M : Measure (ℝ × ℝ × ℝ) := (μ₁.map ℓ).prod (ρ.prod ρ)
  let I : ℕ → ℝ × ℝ × ℝ → Set (ℕ → E) := fun n q ↦
    {x | (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ auxPartialSum ℓ n x ∧
      auxPartialSum ℓ n x < btilde - q.2.1}
  have h_step : ∀ n ∈ S, ∫⁻ p,
      {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ∂Q ≤
      ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (max q.1 0) * P₁ (I n q) ∂M := by
    intro n hnS
    have hn1 : 1 ≤ n := hS_pos n hnS
    let B : Set (ℝ × (ℝ × ℝ × ℝ)) :=
      {r | (btilde - r.2.2.1) - (max r.2.1 0 + |r.2.2.1| + |r.2.2.2|) ≤ r.1 ∧
        r.1 < btilde - r.2.2.1}
    have hB_meas : MeasurableSet B :=
      (measurableSet_le (by fun_prop) measurable_fst).inter
        (measurableSet_lt measurable_fst (by fun_prop))
    have h_pt : ∀ p : (ℕ → E) × (ℕ → ℝ),
        {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ≤
        B.indicator (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0))
          (auxPartialSum ℓ n p.1, stepTriple ℓ m₀ n p) := by
      intro p
      by_cases hp : auxStop ℓ m₀ btilde p = ((n + 1 : ℕ) : WithTop ℕ)
      · obtain ⟨hlt, hge⟩ := (auxStop_eq_nat_iff (Nat.succ_pos n)).mp hp
        have hlt_n : auxStat ℓ m₀ n p < btilde := hlt n hn1 (Nat.lt_succ_self n)
        have hge' : btilde ≤ auxPartialSum ℓ n p.1 + ℓ (p.1 n) + relaxedNoise m₀ (n + 1) p.2 := by
          rw [auxStat_def, auxPartialSum_succ] at hge
          exact hge
        have hlt' : auxPartialSum ℓ n p.1 + relaxedNoise m₀ n p.2 < btilde := by
          rw [auxStat_def] at hlt_n
          exact hlt_n
        have hmem : (auxPartialSum ℓ n p.1, stepTriple ℓ m₀ n p) ∈ B := by
          refine ⟨?_, ?_⟩
          · dsimp [B, stepTriple]
            linarith [le_max_left (ℓ (p.1 n)) 0,
              le_abs_self (relaxedNoise m₀ (n + 1) p.2),
              neg_abs_le (relaxedNoise m₀ n p.2)]
          · dsimp [B, stepTriple]; linarith
        have hp' : p ∈ {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)} := hp
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem hmem]
        dsimp [stepTriple]
        exact le_rfl
      · have hp' : p ∉ {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)} := hp
        rw [Set.indicator_of_notMem hp']
        exact bot_le
    have hU_meas' : Measurable (auxPartialSum ℓ n) :=
      (auxPartialSum_measurable hℓ n).mono ((dataFiltration E).le n) le_rfl
    have hU_meas : Measurable (fun p : (ℕ → E) × (ℕ → ℝ) ↦ auxPartialSum ℓ n p.1) :=
      hU_meas'.comp measurable_fst
    have hind_map : Q.map (fun p ↦ (auxPartialSum ℓ n p.1, stepTriple ℓ m₀ n p)) =
        (P₁.map (auxPartialSum ℓ n)).prod M := by
      dsimp [M, Q, P₁]
      rw [← hS_map n hnS]
      have hmap_U : ((preChangeStreamLaw μ₁).prod
          (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)).map
            (fun p : (ℕ → E) × (ℕ → ℝ) ↦ auxPartialSum ℓ n p.1) =
          (preChangeStreamLaw μ₁).map (auxPartialSum ℓ n) := by
        change ((preChangeStreamLaw μ₁).prod
          (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)).map
            ((auxPartialSum ℓ n) ∘ Prod.fst) = _
        rw [← Measure.map_map hU_meas' measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      rw [← hmap_U]
      exact (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
        (measurable_stepTriple hℓ m₀ n).aemeasurable).mp
        (indepFun_auxPartialSum_stepTriple hℓ scale m₀ n)
    have hfB_meas : Measurable (B.indicator
        (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0))) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_fst.comp measurable_snd).max measurable_const)).indicator hB_meas
    calc ∫⁻ p, {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ∂Q
        ≤ ∫⁻ p, B.indicator (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0))
            (auxPartialSum ℓ n p.1, stepTriple ℓ m₀ n p) ∂Q := lintegral_mono h_pt
      _ = ∫⁻ r, B.indicator (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0)) r
            ∂((P₁.map (auxPartialSum ℓ n)).prod M) := by
          rw [← hind_map, lintegral_map hfB_meas (hU_meas.prodMk (measurable_stepTriple hℓ m₀ n))]
      _ = ∫⁻ q : ℝ × ℝ × ℝ, ∫⁻ u : ℝ,
            B.indicator (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0)) (u, q)
              ∂(P₁.map (auxPartialSum ℓ n)) ∂M := lintegral_prod_symm' _ hfB_meas
      _ = ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (max q.1 0) * P₁ (I n q) ∂M := by
          refine lintegral_congr fun q ↦ ?_
          have hslice : (fun u : ℝ ↦ B.indicator
              (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ENNReal.ofReal (max r.2.1 0)) (u, q)) =
              {u : ℝ | (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ u ∧
                u < btilde - q.2.1}.indicator (fun _ ↦ ENNReal.ofReal (max q.1 0)) := by
            ext u
            by_cases hu : (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ u ∧
                u < btilde - q.2.1
            · have hB : (u, q) ∈ B := by dsimp [B]; exact hu
              have hu' : u ∈ {u : ℝ |
                  (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ u ∧
                    u < btilde - q.2.1} := hu
              rw [Set.indicator_of_mem hB, Set.indicator_of_mem hu']
            · have hB : (u, q) ∉ B := by dsimp [B]; exact hu
              have hu' : u ∉ {u : ℝ |
                  (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ u ∧
                    u < btilde - q.2.1} := hu
              rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hu']
          have hset_meas : MeasurableSet
              {u : ℝ | (btilde - q.2.1) - (max q.1 0 + |q.2.1| + |q.2.2|) ≤ u ∧
                u < btilde - q.2.1} :=
            (measurableSet_le measurable_const measurable_id).inter
              (measurableSet_lt measurable_id measurable_const)
          rw [hslice, lintegral_indicator hset_meas, setLIntegral_const,
            Measure.map_apply hU_meas' hset_meas]
          rfl
  have h_sum_M : ∑' n : ℕ, S.indicator (fun n ↦ ∫⁻ p,
      {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ∂Q) n ≤
      ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal ((q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1|) *
        potentialConst (∫ y, ℓ y ∂μ₁) c) ∂M := by
    have h_meas_fn : ∀ n : ℕ, Measurable (fun q : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (max q.1 0) * P₁ (I n q)) := fun n ↦ by
      have hm_set : MeasurableSet {r : (ℝ × ℝ × ℝ) × (ℕ → E) | r.2 ∈ I n r.1} :=
        (measurableSet_le (by fun_prop)
            ((auxPartialSum_measurable hℓ n).mono ((dataFiltration E).le n) le_rfl |>.comp
              measurable_snd)).inter
          (measurableSet_lt
            ((auxPartialSum_measurable hℓ n).mono ((dataFiltration E).le n) le_rfl |>.comp
              measurable_snd) (by fun_prop))
      exact (ENNReal.measurable_ofReal.comp (measurable_fst.max measurable_const)).mul
        (measurable_measure_prodMk_left hm_set)
    calc ∑' n : ℕ, S.indicator (fun n ↦ ∫⁻ p,
          {p' | auxStop ℓ m₀ btilde p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
            (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p ∂Q) n
        ≤ ∑' n : ℕ, ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (max q.1 0) * P₁ (I n q) ∂M := by
          refine tsum_le_tsum fun n ↦ ?_
          by_cases hn : n ∈ S
          · rw [Set.indicator_of_mem hn]; exact h_step n hn
          · simp [hn]
      _ = ∫⁻ q : ℝ × ℝ × ℝ, ∑' n : ℕ, ENNReal.ofReal (max q.1 0) * P₁ (I n q) ∂M :=
          (lintegral_tsum fun n ↦ (h_meas_fn n).aemeasurable).symm
      _ ≤ ∫⁻ q : ℝ × ℝ × ℝ,
            ENNReal.ofReal ((q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1|) *
              potentialConst (∫ y, ℓ y ∂μ₁) c) ∂M := by
          refine lintegral_mono fun q ↦ ?_
          rw [ENNReal.tsum_mul_left]
          have hL : 0 ≤ max q.1 0 + |q.2.1| + |q.2.2| := by positivity
          have htsum := tsum_measure_auxPartialSum_Ico_le hℓ hsubG hI₀ (btilde - q.2.1) hL
          refine (mul_le_mul_of_nonneg_left htsum zero_le).trans ?_
          rw [← ENNReal.ofReal_mul (le_max_right q.1 0)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmax_le : max q.1 0 ≤ |q.1| := max_le (le_abs_self q.1) (abs_nonneg q.1)
          have hmax_nn : 0 ≤ max q.1 0 := le_max_right q.1 0
          have hpc_nn : 0 ≤ potentialConst (∫ y, ℓ y ∂μ₁) c := (potentialConst_pos hI₀ c).le
          have hquad : max q.1 0 * (max q.1 0 + |q.2.1| + |q.2.2| + 1) ≤
              q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1| := by
            nlinarith [sq_abs q.1]
          calc max q.1 0 * ((max q.1 0 + |q.2.1| + |q.2.2| + 1) *
                potentialConst (∫ y, ℓ y ∂μ₁) c)
              = (max q.1 0 * (max q.1 0 + |q.2.1| + |q.2.2| + 1)) *
                  potentialConst (∫ y, ℓ y ∂μ₁) c := by ring
            _ ≤ (q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1|) *
                  potentialConst (∫ y, ℓ y ∂μ₁) c :=
                mul_le_mul_of_nonneg_right hquad hpc_nn
  have hℓ_int := integrable_llr_of_hasSubgaussianMGF hsubG
  have hℓ2_int := integrable_sq_llr_of_hasSubgaussianMGF hsubG
  have h_eval_M : ∫⁻ q : ℝ × ℝ × ℝ,
      ENNReal.ofReal ((q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1|) *
        potentialConst (∫ y, ℓ y ∂μ₁) c) ∂M ≤ ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) := by
    let pc := potentialConst (∫ y, ℓ y ∂μ₁) c
    have hpc_nn : 0 ≤ pc := (potentialConst_pos hI₀ c).le
    have h1 : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(μ₁.map ℓ) =
        ENNReal.ofReal (∫ y, ℓ y ^ 2 ∂μ₁) := by
      rw [lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) hℓ,
        ← ofReal_integral_eq_lintegral_ofReal hℓ2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have h2 : ∫⁻ y : ℝ, ENNReal.ofReal |y| ∂(μ₁.map ℓ) =
        ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) := by
      rw [lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal |y|)
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable) hℓ,
        ← ofReal_integral_eq_lintegral_ofReal hℓ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    have h_split : ∀ q : ℝ × ℝ × ℝ,
        ENNReal.ofReal ((q.1 ^ 2 + |q.1| * |q.2.1| + |q.1| * |q.2.2| + |q.1|) * pc) =
          (ENNReal.ofReal (q.1 ^ 2) + ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1| +
            ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.2| + ENNReal.ofReal |q.1|) *
            ENNReal.ofReal pc := fun q ↦ by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (abs_nonneg q.1),
        ENNReal.ofReal_add (by positivity) (mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2.2)),
        ENNReal.ofReal_add (sq_nonneg q.1) (mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2.1)),
        ENNReal.ofReal_mul (abs_nonneg q.1),
        ENNReal.ofReal_mul (abs_nonneg q.1)]
    rw [lintegral_congr h_split]
    rw [lintegral_mul_const (ENNReal.ofReal pc) (by fun_prop),
      lintegral_add_right
        (f := fun q : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (q.1 ^ 2) + ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1| +
            ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.2|)
        (g := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst)),
      lintegral_add_right
        (f := fun q : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (q.1 ^ 2) + ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1|)
        (g := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.2|)
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)))),
      lintegral_add_right
        (f := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 2))
        (g := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1|)
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))))]
    have h_prod1 : ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2) ∂M =
        ENNReal.ofReal (∫ y, ℓ y ^ 2 ∂μ₁) := by
      dsimp [M]
      rw [lintegral_prod (f := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 2))
        (ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const 2).comp measurable_fst)).aemeasurable]
      simp [lintegral_const, measure_univ, h1]
    have h_prod3 : ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal |q.1| ∂M =
        ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) := by
      dsimp [M]
      rw [lintegral_prod (f := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1|)
        (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp measurable_fst)).aemeasurable]
      simp [lintegral_const, measure_univ, h2]
    have h_prod2a : ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1| ∂M ≤
        ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale := by
      dsimp [M]
      rw [lintegral_prod (f := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.1|)
        ((ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)))).aemeasurable]
      have h_in : ∀ y : ℝ, ∫⁻ p₂ : ℝ × ℝ, ENNReal.ofReal |y| * ENNReal.ofReal |p₂.1| ∂(ρ.prod ρ) ≤
          ENNReal.ofReal |y| * ENNReal.ofReal scale := fun y ↦ by
        rw [lintegral_const_mul (ENNReal.ofReal |y|)
          (f := fun p₂ : ℝ × ℝ ↦ ENNReal.ofReal |p₂.1|)
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst))]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [lintegral_prod (f := fun p₂ : ℝ × ℝ ↦ ENNReal.ofReal |p₂.1|)
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp measurable_fst)).aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
        exact hρ_abs
      calc ∫⁻ y : ℝ, ∫⁻ p₂ : ℝ × ℝ, ENNReal.ofReal |y| * ENNReal.ofReal |p₂.1|
              ∂(ρ.prod ρ) ∂(μ₁.map ℓ)
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal |y| * ENNReal.ofReal scale ∂(μ₁.map ℓ) :=
            lintegral_mono h_in
        _ = (∫⁻ y : ℝ, ENNReal.ofReal |y| ∂(μ₁.map ℓ)) * ENNReal.ofReal scale :=
            lintegral_mul_const _ (ENNReal.measurable_ofReal.comp continuous_abs.measurable)
        _ = ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale := by rw [h2]
    have h_prod2b : ∫⁻ q : ℝ × ℝ × ℝ, ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.2| ∂M ≤
        ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale := by
      dsimp [M]
      rw [lintegral_prod (f := fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.1| * ENNReal.ofReal |q.2.2|)
        ((ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)))).aemeasurable]
      have h_in : ∀ y : ℝ, ∫⁻ p₂ : ℝ × ℝ, ENNReal.ofReal |y| * ENNReal.ofReal |p₂.2| ∂(ρ.prod ρ) ≤
          ENNReal.ofReal |y| * ENNReal.ofReal scale := fun y ↦ by
        rw [lintegral_const_mul (ENNReal.ofReal |y|)
          (f := fun p₂ : ℝ × ℝ ↦ ENNReal.ofReal |p₂.2|)
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd))]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [lintegral_prod (f := fun p₂ : ℝ × ℝ ↦ ENNReal.ofReal |p₂.2|)
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp measurable_snd)).aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
        exact hρ_abs
      calc ∫⁻ y : ℝ, ∫⁻ p₂ : ℝ × ℝ, ENNReal.ofReal |y| * ENNReal.ofReal |p₂.2|
              ∂(ρ.prod ρ) ∂(μ₁.map ℓ)
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal |y| * ENNReal.ofReal scale ∂(μ₁.map ℓ) :=
            lintegral_mono h_in
        _ = (∫⁻ y : ℝ, ENNReal.ofReal |y| ∂(μ₁.map ℓ)) * ENNReal.ofReal scale :=
            lintegral_mul_const _ (ENNReal.measurable_ofReal.comp continuous_abs.measurable)
        _ = ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale := by rw [h2]
    rw [h_prod1, h_prod3]
    refine (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add (add_le_add le_rfl h_prod2a) h_prod2b) le_rfl) zero_le).trans_eq ?_
    dsimp [overMomentConst, pc]
    have h_two : ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale +
        ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) * ENNReal.ofReal scale =
        ENNReal.ofReal (2 * (∫ y, |ℓ y| ∂μ₁) * scale) := by
      rw [← two_mul, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [add_assoc (ENNReal.ofReal (∫ y, ℓ y ^ 2 ∂μ₁)), h_two,
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
  exact h_sum_M.trans h_eval_M

private noncomputable def overshootConst (μ₁ : Measure E) (ℓ : E → ℝ) (c : ℝ≥0)
    (scale : ℝ) : ℝ :=
  2 * (∫ y, |ℓ y| ∂μ₁) + 2 * overMomentConst μ₁ ℓ c scale

private lemma lintegral_overshoot_auxStop_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 < btilde)
    (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        ENNReal.ofReal (max (ℓ (p.1 ((auxStop ℓ m₀ btilde p).untopA - 1))) 0) ∂Q ≤
      ENNReal.ofReal (overshootConst μ₁ ℓ c scale) := by
  let P₁ := preChangeStreamLaw μ₁
  let Q := P₁.prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let ν := auxStop ℓ m₀ btilde
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  have hae_fin := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_auxStop_ne_top hℓ hsubG hI₀ hscale hbt.le m₀)
  let O : ℕ → (ℕ → E) × (ℕ → ℝ) → ℝ≥0∞ := fun n p ↦
    {p' | ν p' = ((n + 1 : ℕ) : WithTop ℕ)}.indicator
      (fun p' ↦ ENNReal.ofReal (max (ℓ (p'.1 n)) 0)) p
  have hO_meas : ∀ n, Measurable (O n) := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((hℓ.comp ((measurable_pi_apply n).comp measurable_fst)).max measurable_const)).indicator
      (hτ.measurable' (measurableSet_singleton _))
  have hae_le : (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0)) ≤ᵐ[Q] fun p ↦ ∑' n : ℕ, O n p := by
    filter_upwards [hae_fin] with p hp
    have h1 := one_le_auxStop ℓ m₀ btilde p
    lift ν p to ℕ using hp with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
    rw [show (WithTop.some k).untopA = k from rfl]
    obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    subst hn
    have hterm : ENNReal.ofReal (max (ℓ (p.1 (n + 1 - 1))) 0) ≤ O n p := by
      have hp' : p ∈ {p' | ν p' = ((n + 1 : ℕ) : WithTop ℕ)} := hk.symm
      dsimp [O]
      rw [Set.indicator_of_mem hp']
    exact hterm.trans (le_tsum (fun m ↦ O m p) n)
  let a : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ p, O n p ∂Q
  have h_single : ∀ n : ℕ, a n ≤ ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) := fun n ↦ by
    have hℓ_int := integrable_llr_of_hasSubgaussianMGF hsubG
    have hmap_n : Q.map (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 n) = μ₁ := by
      change Q.map ((fun x : ℕ → E ↦ x n) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply n) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, preChangeStreamLaw_map_eval]
    calc a n ≤ ∫⁻ p, ENNReal.ofReal |ℓ (p.1 n)| ∂Q :=
          lintegral_mono fun p ↦ (Set.indicator_le_self _ _ p).trans
            (ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _)))
      _ = ∫⁻ y, ENNReal.ofReal |ℓ y| ∂μ₁ := by
          change ∫⁻ p, (fun y : E ↦ ENNReal.ofReal |ℓ y|) ((fun q : (ℕ → E) × (ℕ → ℝ) ↦ q.1 n) p)
            ∂Q = _
          rw [← lintegral_map (f := fun y : E ↦ ENNReal.ofReal |ℓ y|)
            (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hℓ))
            ((measurable_pi_apply n).comp measurable_fst), hmap_n]
      _ = ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) :=
          (ofReal_integral_eq_lintegral_ofReal hℓ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  let S_lt : Set ℕ := {n | 1 ≤ n ∧ n < m₀}
  let S_gt : Set ℕ := {n | 1 ≤ n ∧ m₀ < n}
  have h_decomp : ∀ n : ℕ, a n ≤
      (if n = 0 then a 0 else 0) + (if n = m₀ ∧ 0 < m₀ then a m₀ else 0) +
        S_lt.indicator a n + S_gt.indicator a n := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simp [S_lt, S_gt]
    · by_cases hnm : n = m₀
      · subst hnm
        have hm0 : 0 < n := Nat.pos_of_ne_zero hn0
        simp [hn0, hm0, S_lt, S_gt]
      · rcases lt_or_gt_of_ne hnm with hlt | hgt
        · have hmem : n ∈ S_lt := ⟨Nat.one_le_iff_ne_zero.mpr hn0, hlt⟩
          simp [hn0, hnm, hmem]
        · have hmem : n ∈ S_gt := ⟨Nat.one_le_iff_ne_zero.mpr hn0, hgt⟩
          simp [hn0, hnm, hmem]
  have h_sum_lt : ∑' n : ℕ, S_lt.indicator a n ≤ ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) :=
    lintegral_overshoot_subset_le hℓ hsubG hI₀ hscale m₀ (fun _ hn ↦ hn.1)
      (by simp) (fun _ hn ↦ map_stepTriple_of_lt hℓ scale hn.1 hn.2)
  have h_sum_gt : ∑' n : ℕ, S_gt.indicator a n ≤ ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) :=
    lintegral_overshoot_subset_le hℓ hsubG hI₀ hscale m₀ (fun _ hn ↦ hn.1)
      (lintegral_abs_dpNoiseMeasure hscale).le
      (fun _ hn ↦ map_stepTriple_of_gt hℓ scale hn.1 hn.2)
  have h_s0 : ∑' n : ℕ, (if n = 0 then a 0 else 0) ≤ ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) := by
    rw [tsum_ite_eq]; exact h_single 0
  have h_sm : ∑' n : ℕ, (if n = m₀ ∧ 0 < m₀ then a m₀ else 0) ≤
      ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) := by
    by_cases hm0 : 0 < m₀
    · simp only [hm0, and_true, tsum_ite_eq]; exact h_single m₀
    · simp [hm0]
  calc ∫⁻ p, ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0) ∂Q
      ≤ ∫⁻ p, ∑' n : ℕ, O n p ∂Q := lintegral_mono_ae hae_le
    _ = ∑' n : ℕ, a n := lintegral_tsum fun n ↦ (hO_meas n).aemeasurable
    _ ≤ ∑' n : ℕ, ((if n = 0 then a 0 else 0) + (if n = m₀ ∧ 0 < m₀ then a m₀ else 0) +
          S_lt.indicator a n + S_gt.indicator a n) := tsum_le_tsum h_decomp
    _ = (∑' n : ℕ, (if n = 0 then a 0 else 0)) +
          (∑' n : ℕ, (if n = m₀ ∧ 0 < m₀ then a m₀ else 0)) +
          (∑' n : ℕ, S_lt.indicator a n) + (∑' n : ℕ, S_gt.indicator a n) := by
        rw [tsum_add, tsum_add, tsum_add]
    _ ≤ ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) + ENNReal.ofReal (∫ y, |ℓ y| ∂μ₁) +
          ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) +
          ENNReal.ofReal (overMomentConst μ₁ ℓ c scale) :=
        add_le_add (add_le_add (add_le_add h_s0 h_sm) h_sum_lt) h_sum_gt
    _ = ENNReal.ofReal (overshootConst μ₁ ℓ c scale) := by
        have h1 : 0 ≤ ∫ y, |ℓ y| ∂μ₁ := integral_nonneg fun _ ↦ abs_nonneg _
        have hsq : 0 ≤ ∫ y, ℓ y ^ 2 ∂μ₁ := integral_nonneg fun _ ↦ sq_nonneg _
        have h2 : 0 ≤ overMomentConst μ₁ ℓ c scale :=
          mul_nonneg (by positivity) (potentialConst_pos hI₀ c).le
        dsimp [overshootConst]
        rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add (by positivity) h2,
          ← ENNReal.ofReal_add (by positivity) h2]
        congr 1; ring

end OvershootBound

/-! ### Conditional and integrated post-change ARL upper bounds -/

section PostChangeArlBounds

variable {E : Type*} [MeasurableSpace E]

private noncomputable def innerArlConst (μ₁ : Measure E) (ℓ : E → ℝ) (c : ℝ≥0)
    (scale : ℝ) : ℝ :=
  let I₀ := ∫ y, ℓ y ∂μ₁
  let C₁ := rateOpt I₀ c scale
  (Real.sqrt 2 * scale + 2 * scale / (1 - Real.exp (-C₁ / 2)) +
    overshootConst μ₁ ℓ c scale) / I₀

private lemma innerArlConst_nonneg {μ₁ : Measure E} {ℓ : E → ℝ} {c : ℝ≥0}
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale : ℝ} (hscale : 0 ≤ scale) :
    0 ≤ innerArlConst μ₁ ℓ c scale := by
  dsimp [innerArlConst]
  have hC₁ : 0 < rateOpt (∫ y, ℓ y ∂μ₁) c scale := rateOpt_pos hI₀ c hscale
  have hden : 0 < 1 - Real.exp (-rateOpt (∫ y, ℓ y ∂μ₁) c scale / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsq : 0 ≤ ∫ y, ℓ y ^ 2 ∂μ₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs : 0 ≤ ∫ y, |ℓ y| ∂μ₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hov : 0 ≤ overshootConst μ₁ ℓ c scale :=
    add_nonneg (mul_nonneg two_pos.le habs)
      (mul_nonneg two_pos.le (mul_nonneg (by positivity) (potentialConst_pos hI₀ c).le))
  positivity

private lemma lintegral_auxStop_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 < btilde)
    (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    let I₀ := ∫ y, ℓ y ∂μ₁
    ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (auxStop ℓ m₀ btilde p) ∂Q ≤
      ENNReal.ofReal (btilde / I₀ + (2 * scale / (I₀ * Real.sqrt I₀)) * Real.sqrt btilde +
        innerArlConst μ₁ ℓ c scale) := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let I₀ := ∫ y, ℓ y ∂μ₁
  let C₁ := rateOpt I₀ c scale
  let ν := auxStop ℓ m₀ btilde
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  have hτ_int := lintegral_auxStop_ne_top hℓ hsubG hI₀ hscale hbt.le m₀
  have hae_fin := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have hae_path : ∀ᵐ p ∂Q,
      ENNReal.ofReal (auxPartialSum ℓ ((ν p).untopA) p.1) ≤
        ENNReal.ofReal btilde +
          ENNReal.ofReal |relaxedNoise m₀ ((ν p).untopA - 1) p.2| +
          ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0) := by
    filter_upwards [hae_fin] with p hp
    have h1 := one_le_auxStop ℓ m₀ btilde p
    lift ν p to ℕ using hp with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
    rw [show (WithTop.some k).untopA = k from rfl]
    obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    subst hn
    rw [Nat.add_sub_cancel]
    have hreal : auxPartialSum ℓ (n + 1) p.1 ≤
        btilde + |relaxedNoise m₀ n p.2| + max (ℓ (p.1 n)) 0 := by
      rw [auxPartialSum_succ]
      have hℓ_le : ℓ (p.1 n) ≤ max (ℓ (p.1 n)) 0 := le_max_left _ 0
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp; linarith
      · obtain ⟨hlt, _⟩ := (auxStop_eq_nat_iff (Nat.succ_pos n)).mp hk.symm
        have hlt_n : auxStat ℓ m₀ n p < btilde := hlt n hn_pos (Nat.lt_succ_self n)
        rw [auxStat_def] at hlt_n
        linarith [neg_le_abs (relaxedNoise m₀ n p.2)]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (le_max_right _ 0),
      ENNReal.ofReal_add hbt.le (abs_nonneg _)]
  obtain ⟨hint_S, heq_S⟩ := wald_auxStop hℓ hsubG hI₀ hscale hbt.le m₀
  let R_num : ℝ := btilde + 2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale +
    2 * scale / (1 - Real.exp (-C₁ / 2)) + overshootConst μ₁ ℓ c scale
  have hC₁ : 0 < C₁ := rateOpt_pos hI₀ c hscale
  have hden : 0 < 1 - Real.exp (-C₁ / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsq : 0 ≤ ∫ y, ℓ y ^ 2 ∂μ₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs : 0 ≤ ∫ y, |ℓ y| ∂μ₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hov : 0 ≤ overshootConst μ₁ ℓ c scale :=
    add_nonneg (mul_nonneg two_pos.le habs)
      (mul_nonneg two_pos.le (mul_nonneg (by positivity) (potentialConst_pos hI₀ c).le))
  have hR_nn : 0 ≤ R_num := by dsimp [R_num]; positivity
  have hm_over : Measurable (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0)) := by
    have huntop_m : Measurable (fun p : (ℕ → E) × (ℕ → ℝ) ↦ (ν p).untopA - 1) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ t.untopA - 1)).comp hτ.measurable'
    have hidx_m : Measurable (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 ((ν p).untopA - 1)) := by
      intro s hs
      have heq : (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 ((ν p).untopA - 1)) ⁻¹' s =
          ⋃ k : ℕ, ({p | (ν p).untopA - 1 = k} ∩ {p | p.1 k ∈ s}) := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (huntop_m (measurableSet_singleton k)).inter
          (((measurable_pi_apply k).comp measurable_fst) hs)
    exact ENNReal.measurable_ofReal.comp ((hℓ.comp hidx_m).max measurable_const)
  have h_enn_le : ENNReal.ofReal (I₀ * (∫⁻ p, ENat.toENNReal (ν p) ∂Q).toReal) ≤
      ENNReal.ofReal R_num := by
    rw [← heq_S]
    calc ENNReal.ofReal (∫ p, auxPartialSum ℓ ((ν p).untopA) p.1 ∂Q)
        ≤ ENNReal.ofReal (∫ p, max (auxPartialSum ℓ ((ν p).untopA) p.1) 0 ∂Q) :=
          ENNReal.ofReal_le_ofReal
            (integral_mono hint_S (hint_S.sup (integrable_const 0)) fun _ ↦ le_max_left _ _)
      _ = ∫⁻ p, ENNReal.ofReal (max (auxPartialSum ℓ ((ν p).untopA) p.1) 0) ∂Q :=
          ofReal_integral_eq_lintegral_ofReal (hint_S.sup (integrable_const 0))
            (ae_of_all _ fun _ ↦ le_max_right _ _)
      _ = ∫⁻ p, ENNReal.ofReal (auxPartialSum ℓ ((ν p).untopA) p.1) ∂Q :=
          lintegral_congr fun p ↦ by
            rcases le_total (auxPartialSum ℓ ((ν p).untopA) p.1) 0 with h | h <;> simp [h]
      _ ≤ ∫⁻ p, (ENNReal.ofReal btilde +
            ENNReal.ofReal |relaxedNoise m₀ ((ν p).untopA - 1) p.2| +
            ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0)) ∂Q :=
          lintegral_mono_ae hae_path
      _ = ENNReal.ofReal btilde +
            (∫⁻ p, ENNReal.ofReal |relaxedNoise m₀ ((ν p).untopA - 1) p.2| ∂Q) +
            (∫⁻ p, ENNReal.ofReal (max (ℓ (p.1 ((ν p).untopA - 1))) 0) ∂Q) := by
          rw [lintegral_add_right _ hm_over, lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal btilde +
            ENNReal.ofReal (2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale +
              2 * scale / (1 - Real.exp (-C₁ / 2))) +
            ENNReal.ofReal (overshootConst μ₁ ℓ c scale) :=
          add_le_add
            (add_le_add le_rfl (lintegral_relaxedNoise_stopped_le hℓ hsubG hI₀ hscale hbt m₀))
            (lintegral_overshoot_auxStop_le hℓ hsubG hI₀ hscale hbt m₀)
      _ = ENNReal.ofReal R_num := by
          rw [← ENNReal.ofReal_add hbt.le (by positivity), ← ENNReal.ofReal_add (by positivity) hov]
          dsimp [R_num]; congr 1; ring
  have h_real_le : I₀ * (∫⁻ p, ENat.toENNReal (ν p) ∂Q).toReal ≤ R_num :=
    (ENNReal.ofReal_le_ofReal_iff hR_nn).mp h_enn_le
  have h_div_le : (∫⁻ p, ENat.toENNReal (ν p) ∂Q).toReal ≤
      btilde / I₀ + (2 * scale / (I₀ * Real.sqrt I₀)) * Real.sqrt btilde +
        innerArlConst μ₁ ℓ c scale := by
    have h_eq : R_num / I₀ = btilde / I₀ +
        (2 * scale / (I₀ * Real.sqrt I₀)) * Real.sqrt btilde + innerArlConst μ₁ ℓ c scale := by
      dsimp [R_num, innerArlConst, C₁, I₀]
      rw [Real.sqrt_div hbt.le]
      have hI₀_ne : (∫ y, ℓ y ∂μ₁) ≠ 0 := hI₀.ne'
      have hsq_ne : Real.sqrt (∫ y, ℓ y ∂μ₁) ≠ 0 := (Real.sqrt_pos.mpr hI₀).ne'
      field_simp; ring
    rw [← h_eq, le_div_iff₀' hI₀]
    exact h_real_le
  change ∫⁻ p, ENat.toENNReal (ν p) ∂Q ≤ _
  rw [← ENNReal.ofReal_toReal hτ_int]
  exact ENNReal.ofReal_le_ofReal h_div_le

/-- Master post-change ARL upper bound for warm-start relaxed DP-CUSUM (`m₀ : ℕ`, `b > 0`) under
any sub-Gaussian centered LLR and arbitrary Laplace noise scale `scale ≥ 0`, with additive constant
`C` independent of both the threshold `b` and the warm-start horizon `m₀`. -/
theorem relaxedDpCusum_postChangeArl_le_of_subgaussian_scale {μ₁ : Measure E}
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale : ℝ} (hscale : 0 ≤ scale) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m₀ : ℕ) {b : ℝ}, 0 < b →
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)) ≤
        ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
          (2 * scale / ((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁))) * Real.sqrt b + C) := by
  let I₀ := ∫ y, ℓ y ∂μ₁
  let α : ℝ := 2 * scale / (I₀ * Real.sqrt I₀)
  have hα_nn : 0 ≤ α := by positivity
  let C : ℝ := scale / I₀ + α + α * scale + innerArlConst μ₁ ℓ c scale
  have hC_nn : 0 ≤ C := by
    have := innerArlConst_nonneg (ℓ := ℓ) (c := c) hI₀ hscale
    dsimp [C]; positivity
  refine ⟨C, hC_nn, fun m₀ {b} hb ↦ ?_⟩
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  have h_assoc : arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)) =
      ∫⁻ w : ℝ, ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        ENat.toENNReal (relaxedDpCusumStop ℓ m₀ b (p.1, p.2, w)) ∂Q ∂(dpNoiseMeasure scale) := by
    let f : (ℕ → E) × (ℕ → ℝ) × ℝ → ℝ≥0∞ :=
      fun ω ↦ ENat.toENNReal (relaxedDpCusumStop ℓ m₀ b ω)
    have hf_meas : Measurable f :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_relaxedDpCusumStop hℓ m₀ b).measurable'
    have hmp := measurePreserving_prodAssoc (preChangeStreamLaw μ₁)
      (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale) (dpNoiseMeasure scale)
    rw [arl_def, dpNoiseLaw_def,
      ← hmp.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding f]
    exact lintegral_prod_symm' _ (hf_meas.comp MeasurableEquiv.prodAssoc.measurable)
  have h_w : ∀ w : ℝ, ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
      ENat.toENNReal (relaxedDpCusumStop ℓ m₀ b (p.1, p.2, w)) ∂Q ≤
      ENNReal.ofReal (b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) +
        ENNReal.ofReal (1 / I₀ + α) * ENNReal.ofReal |w| := fun w ↦ by
    have hbw_pos : 0 < b + |w| := by positivity
    have h_sqrt : Real.sqrt (b + |w|) ≤ Real.sqrt b + 1 + |w| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
      have hsb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
      have hw_nn : 0 ≤ |w| := abs_nonneg w
      nlinarith
    have h_real : (b + |w|) / I₀ + α * Real.sqrt (b + |w|) + innerArlConst μ₁ ℓ c scale ≤
        (b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) + (1 / I₀ + α) * |w| := by
      have h1 : (b + |w|) / I₀ = b / I₀ + (1 / I₀) * |w| := by ring
      have h2 : α * Real.sqrt (b + |w|) ≤ α * Real.sqrt b + α + α * |w| :=
        (mul_le_mul_of_nonneg_left h_sqrt hα_nn).trans_eq (by ring)
      have h3 : (1 / I₀ + α) * |w| = (1 / I₀) * |w| + α * |w| := by ring
      linarith
    calc ∫⁻ p, ENat.toENNReal (relaxedDpCusumStop ℓ m₀ b (p.1, p.2, w)) ∂Q
        ≤ ∫⁻ p, ENat.toENNReal (auxStop ℓ m₀ (b + |w|) p) ∂Q :=
          lintegral_mono fun p ↦ ENat.toENNReal_mono
            (relaxedDpCusumStop_le_auxStop_add_abs ℓ m₀ b w p.1 p.2)
      _ ≤ ENNReal.ofReal ((b + |w|) / I₀ + α * Real.sqrt (b + |w|) +
            innerArlConst μ₁ ℓ c scale) :=
          lintegral_auxStop_le hℓ hsubG hI₀ hscale hbw_pos m₀
      _ ≤ ENNReal.ofReal ((b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) +
            (1 / I₀ + α) * |w|) := ENNReal.ofReal_le_ofReal h_real
      _ = ENNReal.ofReal (b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) +
            ENNReal.ofReal (1 / I₀ + α) * ENNReal.ofReal |w| := by
          have := innerArlConst_nonneg (ℓ := ℓ) (c := c) hI₀ hscale
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
  rw [h_assoc]
  calc ∫⁻ w : ℝ, ∫⁻ p, ENat.toENNReal (relaxedDpCusumStop ℓ m₀ b (p.1, p.2, w)) ∂Q
        ∂(dpNoiseMeasure scale)
      ≤ ∫⁻ w : ℝ, (ENNReal.ofReal (b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) +
          ENNReal.ofReal (1 / I₀ + α) * ENNReal.ofReal |w|) ∂(dpNoiseMeasure scale) :=
        lintegral_mono h_w
    _ = ENNReal.ofReal
            (b / I₀ + α * Real.sqrt b + α + innerArlConst μ₁ ℓ c scale) +
          ENNReal.ofReal (1 / I₀ + α) *
            ∫⁻ w : ℝ, ENNReal.ofReal |w| ∂(dpNoiseMeasure scale) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul (ENNReal.ofReal (1 / I₀ + α))
            (f := fun w : ℝ ↦ ENNReal.ofReal |w|)
            (ENNReal.measurable_ofReal.comp continuous_abs.measurable)]
    _ = ENNReal.ofReal (b / I₀ + α * Real.sqrt b + C) := by
        have := innerArlConst_nonneg (ℓ := ℓ) (c := c) hI₀ hscale
        rw [lintegral_abs_dpNoiseMeasure hscale, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        dsimp [C]; congr 1; ring

/-- Master post-change ARL upper bound for warm-start relaxed DP-CUSUM (`m₀ : ℕ`, `b > 0`) with
noise scale `2 * param / ε`, uniform across all `b > 0` and `m₀ : ℕ`. -/
theorem relaxedDpCusum_postChangeArl_le_of_subgaussian {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε param : ℝ} (hε : 0 < ε) (hparam : 0 ≤ param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m₀ : ℕ) {b : ℝ}, 0 < b →
      arl μ₁ (dpNoiseLaw (2 * param / ε)) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)) ≤
        ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
          (4 * param / (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) * Real.sqrt b + C) := by
  obtain ⟨C, hC_nn, hC⟩ := relaxedDpCusum_postChangeArl_le_of_subgaussian_scale hℓ hsubG hI₀
    (div_nonneg (mul_nonneg two_pos.le hparam) hε.le)
  refine ⟨C, hC_nn, fun m₀ {b} hb ↦ (hC m₀ hb).trans_eq ?_⟩
  congr 1
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp; ring

end PostChangeArlBounds

end Papers.arxiv_2509_02768
