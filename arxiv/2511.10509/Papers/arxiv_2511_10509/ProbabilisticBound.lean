module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Logunov and Dmitrii Zakharov,
   "A fractal-like configuration of point-line pairs for the minimal distance problem",
   arXiv:2511.10509 (v1, main.tex), https://arxiv.org/abs/2511.10509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_10509.StripGeometry
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probabilistic Logarithmic Lower Bound for Point-Line Configurations (`arXiv:2511.10509v1`)

This module formalizes, under standard Lean axioms, the random point-configuration and
second-moment construction proving the logarithmic improvement $n(\delta) \ge c_1 \delta^{-1} \log
(1 / \delta)$ from *A fractal-like configuration of point-line pairs for the
minimal distance problem* by Alexander Logunov and Dmitrii Zakharov (`arXiv:2511.10509v1`),
building on the vertical strip geometry and exponential estimates in
`Papers.arxiv_2511_10509.StripGeometry`.

## Main declarations

- **Probabilistic logarithmic bound**:
  - `Papers.arxiv_2511_10509.exists_const_maxConfigCard_log_lower`: existence of $c_1 > 0$ such
    that $n(\delta) \ge c_1 \delta^{-1} \log(1 / \delta)$ for every $\delta \in (0, 1)$.

## Source correspondence

- Section 2 (`arXiv:2511.10509v1`, `\label{lem1}` and its proof):
  `Papers.arxiv_2511_10509.exists_const_maxConfigCard_log_lower` (using
  `Papers.arxiv_2511_10509.vertStrip`, `Papers.arxiv_2511_10509.localSquare`,
  `Papers.arxiv_2511_10509.vertStrip_inter_subset_localSquare`, and
  `Papers.arxiv_2511_10509.exp_neg_three_mul_le_one_sub_two_mul_pow` from
  `Papers.arxiv_2511_10509.StripGeometry`).

## Formalization Notes

- In the proof of `\label{lem1}` (`main.tex`, line 219), the displayed estimate writes
  $(1 - 2\delta)^{N - 1} \ge \exp(-2\delta(N - 1))$, which reverses the standard convexity
  inequality $1 - x < e^{-x}$ for $x = 2\delta > 0$
  (`Papers.arxiv_2511_10509.one_sub_two_mul_pow_lt_exp` in
  `Papers.arxiv_2511_10509.StripGeometry`). For $0 \le \delta \le 1 / 6$, the elementary bound
  $(1 - 2\delta)^k \ge \exp(-3\delta k)$
  (`Papers.arxiv_2511_10509.exp_neg_three_mul_le_one_sub_two_mul_pow` in
  `Papers.arxiv_2511_10509.StripGeometry`) yields $(1 - 2\delta)^{N - 1} \ge \delta^{0.3}$ for
  $N = \lfloor 0.1 \delta^{-1} \log(1 / \delta) \rfloor$, preserving $M q \ge 16$ for sufficiently
  small $\delta$ and leaving the statement of `\label{lem1}` unchanged.
-/

public section

namespace Papers.arxiv_2511_10509

open MeasureTheory EuclideanGeometry
open scoped ENNReal

/-! ### Probabilistic construction and proof of `\label{lem1}` -/

private def unitSq : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_unitSq : MeasurableSet unitSq :=
  measurableSet_Icc.prod measurableSet_Icc

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Icc]

private noncomputable def unitSqMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod unitIntervalMeasure

private instance : IsProbabilityMeasure unitSqMeasure := by
  dsimp only [unitSqMeasure]
  infer_instance

private noncomputable abbrev unitSqPiMeasure (m : ℕ) : Measure (Fin m → ℝ × ℝ) :=
  Measure.pi fun _ : Fin m ↦ unitSqMeasure

private lemma unitSqMeasure_unitSq : unitSqMeasure unitSq = 1 := by
  rw [unitSqMeasure, unitSq, Measure.prod_prod]
  simp [unitIntervalMeasure, Real.volume_Icc]

private lemma unitSqMeasure_box_le (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    unitSqMeasure.real
        {q : ℝ × ℝ | planarPoint q.1 q.2 ∈ localSquare (planarPoint p₀.1 p₀.2) r} ≤
      (2 * r) ^ 2 := by
  have hset : {q : ℝ × ℝ | planarPoint q.1 q.2 ∈ localSquare (planarPoint p₀.1 p₀.2) r} =
      Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, mem_localSquare_iff, planarPoint_apply_zero,
      planarPoint_apply_one, Set.mem_prod, Set.mem_Icc, abs_le]
    exact ⟨fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hint : ∀ a : ℝ, unitIntervalMeasure (Set.Icc (a - r) (a + r)) ≤ ENNReal.ofReal (2 * r) := by
    intro a
    refine (Measure.restrict_le_self (s := Set.Icc (0 : ℝ) 1) _).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1; ring
  have hprod : unitSqMeasure
      {q : ℝ × ℝ | planarPoint q.1 q.2 ∈ localSquare (planarPoint p₀.1 p₀.2) r} ≤
      ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [hset, unitSqMeasure, Measure.prod_prod]
    calc unitIntervalMeasure (Set.Icc (p₀.1 - r) (p₀.1 + r)) *
          unitIntervalMeasure (Set.Icc (p₀.2 - r) (p₀.2 + r))
        ≤ ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := mul_le_mul' (hint p₀.1) (hint p₀.2)
      _ = ENNReal.ofReal ((2 * r) * (2 * r)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((2 * r) ^ 2) := by congr 1; ring
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private def truncStrip (δ : ℝ) (p₀ : ℝ × ℝ) (θ r : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    planarPoint q.1 q.2 ∈
      vertStrip δ (planarPoint p₀.1 p₀.2) θ \ localSquare (planarPoint p₀.1 p₀.2) r}

private lemma measurableSet_truncStrip (δ : ℝ) (p₀ : ℝ × ℝ) (θ r : ℝ) :
    MeasurableSet (truncStrip δ p₀ θ r) := by
  have heq : truncStrip δ p₀ θ r =
      {q : ℝ × ℝ | |q.2 - p₀.2 - θ * (q.1 - p₀.1)| ≤ δ} ∩
        ({q : ℝ × ℝ | |q.1 - p₀.1| ≤ r} ∩ {q : ℝ × ℝ | |q.2 - p₀.2| ≤ r})ᶜ := by
    ext q
    simp only [truncStrip, Set.mem_ofPred_eq, Set.mem_sdiff, mem_vertStrip_iff,
      mem_localSquare_iff, planarPoint_apply_zero, planarPoint_apply_one, Set.mem_inter_iff,
      Set.mem_compl_iff]
  rw [heq]
  have hc1 : Continuous fun q : ℝ × ℝ ↦ |q.2 - p₀.2 - θ * (q.1 - p₀.1)| := by fun_prop
  have hc2 : Continuous fun q : ℝ × ℝ ↦ |q.1 - p₀.1| := by fun_prop
  have hc3 : Continuous fun q : ℝ × ℝ ↦ |q.2 - p₀.2| := by fun_prop
  exact (isClosed_le hc1 continuous_const).measurableSet.inter
    ((isClosed_le hc2 continuous_const).measurableSet.inter
      (isClosed_le hc3 continuous_const).measurableSet).compl

private lemma unitSqMeasure_truncStrip_le {δ : ℝ} (hδ : 0 ≤ δ) (p₀ : ℝ × ℝ) (θ r : ℝ) :
    unitSqMeasure.real (truncStrip δ p₀ θ r) ≤ 2 * δ := by
  have hm := measurableSet_truncStrip δ p₀ θ r
  have hprod : unitSqMeasure (truncStrip δ p₀ θ r) ≤ ENNReal.ofReal (2 * δ) := by
    rw [unitSqMeasure, Measure.prod_apply hm]
    have hslice : ∀ x : ℝ,
        unitIntervalMeasure (Prod.mk x ⁻¹' truncStrip δ p₀ θ r) ≤ ENNReal.ofReal (2 * δ) := by
      intro x
      set c := p₀.2 + θ * (x - p₀.1)
      have hsub : Prod.mk x ⁻¹' truncStrip δ p₀ θ r ⊆ Set.Icc (c - δ) (c + δ) := by
        intro y hy
        simp only [Set.mem_preimage, truncStrip, Set.mem_ofPred_eq, Set.mem_sdiff,
          mem_vertStrip_iff, planarPoint_apply_zero, planarPoint_apply_one, abs_le] at hy
        exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
      calc unitIntervalMeasure (Prod.mk x ⁻¹' truncStrip δ p₀ θ r)
          ≤ unitIntervalMeasure (Set.Icc (c - δ) (c + δ)) := measure_mono hsub
        _ ≤ volume (Set.Icc (c - δ) (c + δ)) :=
            Measure.restrict_le_self (s := Set.Icc (0 : ℝ) 1) _
        _ = ENNReal.ofReal ((c + δ) - (c - δ)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * δ) := by congr 1; ring
    calc ∫⁻ x, unitIntervalMeasure (Prod.mk x ⁻¹' truncStrip δ p₀ θ r) ∂unitIntervalMeasure
        ≤ ∫⁻ _, ENNReal.ofReal (2 * δ) ∂unitIntervalMeasure := lintegral_mono hslice
      _ = ENNReal.ofReal (2 * δ) := by simp
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private noncomputable def avoidProd (m : ℕ) (s : Set (ℝ × ℝ)) (p' : Fin m → ℝ × ℝ) : ℝ :=
  ∏ k : Fin m, sᶜ.indicator (fun _ ↦ (1 : ℝ)) (p' k)

private lemma integrable_avoidProd (m : ℕ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    Integrable (avoidProd m s) (unitSqPiMeasure m) := by
  refine Integrable.fintype_prod fun _ ↦ ?_
  exact (integrable_indicator_iff hs.compl).mpr integrableOn_const

private lemma integral_avoidProd (m : ℕ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    ∫ p', avoidProd m s p' ∂(unitSqPiMeasure m) =
      (1 - unitSqMeasure.real s) ^ m := by
  unfold avoidProd
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin, integral_indicator_const _ hs.compl,
    smul_eq_mul, mul_one, probReal_compl_eq_one_sub hs]

private lemma avoidProd_ne_zero_iff (m : ℕ) (s : Set (ℝ × ℝ)) (p' : Fin m → ℝ × ℝ) :
    avoidProd m s p' ≠ 0 ↔ ∀ k : Fin m, p' k ∉ s := by
  unfold avoidProd
  rw [Finset.prod_ne_zero_iff]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : p' k ∈ s <;> simp [hk]

private lemma avoidProd_mul_self (m : ℕ) (s : Set (ℝ × ℝ)) (p' : Fin m → ℝ × ℝ) :
    avoidProd m s p' * avoidProd m s p' = avoidProd m s p' := by
  unfold avoidProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : p' k ∈ sᶜ <;> simp [hk]

private lemma avoidProd_mul (m : ℕ) (s t : Set (ℝ × ℝ)) (p' : Fin m → ℝ × ℝ) :
    avoidProd m s p' * avoidProd m t p' = avoidProd m (s ∪ t) p' := by
  unfold avoidProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hs : p' k ∈ s <;> by_cases ht : p' k ∈ t <;> simp [hs, ht]

/-- Numerical parameter estimates at $\delta \in (0, e^{-100}]$: for
$N = \lfloor \frac{1}{10} \delta^{-1} \log(1 / \delta) \rfloor$ and
$M = \lfloor \frac{1}{8\delta\sqrt{N}} \rfloor$, we have $N \ge 2$, $\delta \le 1 / 6$,
$(N : \mathbb{R}) \ge \frac{1}{20} \delta^{-1} \log(1 / \delta)$, and
$(M : \mathbb{R}) (1 - 2\delta)^{N - 1} \ge 16$. -/
private lemma param_estimates_of_le_exp_neg_100 {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.exp (-100)) :
    let L := Real.log (1 / δ)
    let N := ⌊(1 / 10 : ℝ) * δ⁻¹ * L⌋₊
    let M := ⌊1 / (8 * δ * Real.sqrt (N : ℝ))⌋₊
    2 ≤ N ∧ δ ≤ 1 / 6 ∧ (1 / 20 : ℝ) * δ⁻¹ * L ≤ (N : ℝ) ∧
      (16 : ℝ) ≤ (M : ℝ) * (1 - 2 * δ) ^ (N - 1) := by
  intro L N M
  have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ0
  have hexp_ge : Real.exp 100 ≤ 1 / δ := by
    have h1 : 1 / Real.exp (-100) ≤ 1 / δ := one_div_le_one_div_of_le hδ0 hδ
    rwa [one_div, ← Real.exp_neg, neg_neg] at h1
  have hL_ge : 100 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 100) hexp_ge
    rwa [Real.log_exp] at this
  have hexpL : Real.exp L = δ⁻¹ := by
    rw [← one_div]
    exact Real.exp_log hinv_pos
  have hexp_negL : Real.exp (-L) = δ := by
    rw [Real.exp_neg, hexpL, inv_inv]
  have hδ_inv_ge : 101 ≤ δ⁻¹ := by
    rw [← hexpL]
    linarith [Real.add_one_le_exp L]
  have hδ_le_six : δ ≤ 1 / 6 := by
    have hmul : 6 * δ ≤ 1 := by
      have : (6 : ℝ) * δ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      rwa [inv_mul_cancel₀ hδ0.ne'] at this
    linarith
  have hNL_ge : 1010 ≤ (1 / 10 : ℝ) * δ⁻¹ * L := by nlinarith
  have hN_ge_two : 2 ≤ N := by
    have h2 : ((2 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * δ⁻¹ * L := by norm_num; linarith
    exact Nat.le_floor h2
  have hN_lower : (1 / 20 : ℝ) * δ⁻¹ * L ≤ (N : ℝ) := by
    have hlt : (1 / 10 : ℝ) * δ⁻¹ * L - 1 < (N : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 / 10 : ℝ) * δ⁻¹ * L)]
    nlinarith
  have hN_upper : (N : ℝ) ≤ (1 / 10 : ℝ) * δ⁻¹ * L :=
    Nat.floor_le (by positivity)
  have hN_exp : (N : ℝ) ≤ (Real.exp (11 * L / 20)) ^ 2 := by
    have hL10 : (1 / 10 : ℝ) * L ≤ Real.exp (L / 10) := by
      linarith [Real.add_one_le_exp (L / 10)]
    calc (N : ℝ)
        ≤ (1 / 10 : ℝ) * δ⁻¹ * L := hN_upper
      _ = ((1 / 10 : ℝ) * L) * Real.exp L := by rw [hexpL]; ring
      _ ≤ Real.exp (L / 10) * Real.exp L :=
          mul_le_mul_of_nonneg_right hL10 (Real.exp_nonneg L)
      _ = Real.exp (L / 10 + L) := (Real.exp_add _ _).symm
      _ = (Real.exp (11 * L / 20)) ^ 2 := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
  have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.exp (11 * L / 20) :=
    (Real.sqrt_le_sqrt hN_exp).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hdenom_le : 8 * δ * Real.sqrt (N : ℝ) ≤ 8 * Real.exp (-9 * L / 20) := by
    calc 8 * δ * Real.sqrt (N : ℝ)
        ≤ 8 * δ * Real.exp (11 * L / 20) := by gcongr
      _ = 8 * (Real.exp (-L) * Real.exp (11 * L / 20)) := by rw [hexp_negL]; ring
      _ = 8 * Real.exp (-9 * L / 20) := by
          rw [← Real.exp_add]
          congr 2; ring
  have hratio_ge : (1 / 8 : ℝ) * Real.exp (9 * L / 20) ≤ 1 / (8 * δ * Real.sqrt (N : ℝ)) := by
    have h1 : 1 / (8 * Real.exp (-9 * L / 20)) ≤ 1 / (8 * δ * Real.sqrt (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hdenom_le
    have h2 : 1 / (8 * Real.exp (-9 * L / 20)) = (1 / 8 : ℝ) * Real.exp (9 * L / 20) := by
      have hexp_prod : Real.exp (-9 * L / 20) * Real.exp (9 * L / 20) = 1 := by
        rw [← Real.exp_add]
        have hzero : -9 * L / 20 + 9 * L / 20 = 0 := by ring
        rw [hzero, Real.exp_zero]
      rw [div_eq_iff (by positivity)]
      calc (1 : ℝ)
          = Real.exp (-9 * L / 20) * Real.exp (9 * L / 20) := hexp_prod.symm
        _ = (1 / 8 : ℝ) * Real.exp (9 * L / 20) * (8 * Real.exp (-9 * L / 20)) := by ring
    rwa [h2] at h1
  have hexp9_ge : 46 ≤ Real.exp (9 * L / 20) := by
    have := Real.add_one_le_exp (9 * L / 20)
    linarith
  have hM_ge : (1 / 16 : ℝ) * Real.exp (9 * L / 20) ≤ (M : ℝ) := by
    have hlt : 1 / (8 * δ * Real.sqrt (N : ℝ)) - 1 < (M : ℝ) := by
      linarith [Nat.lt_floor_add_one (1 / (8 * δ * Real.sqrt (N : ℝ)))]
    linarith
  have hq_ge : Real.exp (-3 * L / 10) ≤ (1 - 2 * δ) ^ (N - 1) := by
    have hpow := exp_neg_three_mul_le_one_sub_two_mul_pow hδ0.le hδ_le_six (N - 1)
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sub_le N 1
    have hexp_arg : -3 * L / 10 ≤ -3 * δ * ((N - 1 : ℕ) : ℝ) := by
      have hmul1 : 3 * δ * ((N - 1 : ℕ) : ℝ) ≤ 3 * δ * ((1 / 10 : ℝ) * δ⁻¹ * L) :=
        mul_le_mul_of_nonneg_left (hN1_le.trans hN_upper) (by positivity)
      have hsimp : 3 * δ * ((1 / 10 : ℝ) * δ⁻¹ * L) = 3 * L / 10 := by
        field_simp
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans hpow
  have hexp3_ge : 256 ≤ Real.exp (3 * L / 20) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
        _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    exact h256.trans (Real.exp_le_exp.mpr (by linarith))
  have hMq : (16 : ℝ) ≤ (M : ℝ) * (1 - 2 * δ) ^ (N - 1) := by
    calc (16 : ℝ)
        ≤ (1 / 16 : ℝ) * Real.exp (3 * L / 20) := by linarith
      _ = ((1 / 16 : ℝ) * Real.exp (9 * L / 20)) * Real.exp (-3 * L / 10) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ (M : ℝ) * (1 - 2 * δ) ^ (N - 1) :=
          mul_le_mul hM_ge hq_ge (Real.exp_nonneg _) (by positivity)
  exact ⟨hN_ge_two, hδ_le_six, hN_lower, hMq⟩

private def fiberGoodSet (δ : ℝ) (M m : ℕ) (p₀ : ℝ × ℝ) : Set (Fin m → ℝ × ℝ) :=
  {p' : Fin m → ℝ × ℝ |
    ∃ j ∈ Finset.Icc 1 M,
      ∀ k : Fin m,
        planarPoint (p' k).1 (p' k).2 ∉
          vertStrip δ (planarPoint p₀.1 p₀.2)
            (8 * (j : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ))}

/-- Second-moment (Chebyshev) bound for pairwise disjoint sets $B_j$: if each $B_j$ has probability
at most $2\delta$ under `unitSqMeasure` and $|I| (1 - 2\delta)^m \ge 16$, then the event that all
indicators `avoidProd m (B j)` vanish has probability at most $1 / 4$. -/
private lemma measureReal_sum_avoidProd_eq_zero_le {δ : ℝ} {m : ℕ} {I : Finset ℕ}
    {B : ℕ → Set (ℝ × ℝ)} (hδ6 : δ ≤ 1 / 6) (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : Set.PairwiseDisjoint (I : Set ℕ) B)
    (ha_le : ∀ j, unitSqMeasure.real (B j) ≤ 2 * δ)
    (hIq : (16 : ℝ) ≤ (I.card : ℝ) * (1 - 2 * δ) ^ m) :
    (unitSqPiMeasure m).real {p' : Fin m → ℝ × ℝ | ∑ j ∈ I, avoidProd m (B j) p' = 0} ≤
      1 / 4 := by
  let Z : ℕ → (Fin m → ℝ × ℝ) → ℝ := fun j ↦ avoidProd m (B j)
  let Zsum : (Fin m → ℝ × ℝ) → ℝ := fun p' ↦ ∑ j ∈ I, Z j p'
  have hZ_int : ∀ j, Integrable (Z j) (unitSqPiMeasure m) :=
    fun j ↦ integrable_avoidProd m (hB_meas j)
  have hZsum_int : Integrable Zsum (unitSqPiMeasure m) :=
    integrable_finsetSum I fun j _ ↦ hZ_int j
  let a : ℕ → ℝ := fun j ↦ unitSqMeasure.real (B j)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun _ ↦ measureReal_nonneg
  have hZ_exp : ∀ j, ∫ p', Z j p' ∂(unitSqPiMeasure m) = (1 - a j) ^ m :=
    fun j ↦ integral_avoidProd m (hB_meas j)
  let E : ℝ := ∫ p', Zsum p' ∂(unitSqPiMeasure m)
  have hE_eq : E = ∑ j ∈ I, ∫ p', Z j p' ∂(unitSqPiMeasure m) :=
    integral_finsetSum I fun j _ ↦ hZ_int j
  have hE_ge : 16 ≤ E := by
    have h12_nonneg : 0 ≤ 1 - 2 * δ := by linarith
    have hterm : ∀ j ∈ I, (1 - 2 * δ) ^ m ≤ ∫ p', Z j p' ∂(unitSqPiMeasure m) := by
      intro j _
      rw [hZ_exp j]
      exact pow_le_pow_left₀ h12_nonneg (by linarith [ha_le j]) m
    calc (16 : ℝ)
        ≤ (I.card : ℝ) * (1 - 2 * δ) ^ m := hIq
      _ = ∑ _ ∈ I, (1 - 2 * δ) ^ m := by simp
      _ ≤ ∑ j ∈ I, ∫ p', Z j p' ∂(unitSqPiMeasure m) := Finset.sum_le_sum hterm
      _ = E := hE_eq.symm
  have hZZ_int : ∀ j j', Integrable (fun p' ↦ Z j p' * Z j' p') (unitSqPiMeasure m) := by
    intro j j'
    rw [funext (avoidProd_mul m (B j) (B j'))]
    exact integrable_avoidProd m ((hB_meas j).union (hB_meas j'))
  have hcov_le : ∀ j ∈ I, ∀ j' ∈ I,
      (∫ p', Z j p' * Z j' p' ∂(unitSqPiMeasure m)) -
        (∫ p', Z j p' ∂(unitSqPiMeasure m)) * (∫ p', Z j' p' ∂(unitSqPiMeasure m)) ≤
          if j = j' then ∫ p', Z j p' ∂(unitSqPiMeasure m) else 0 := by
    intro j hj j' hj'
    by_cases hjj' : j = j'
    · subst hjj'
      simp only [↓reduceIte]
      rw [funext (avoidProd_mul_self m (B j))]
      nlinarith [sq_nonneg (∫ p', Z j p' ∂(unitSqPiMeasure m))]
    · simp only [hjj', ↓reduceIte]
      have hdisj : Disjoint (B j) (B j') := hB_disj hj hj' hjj'
      rw [funext (avoidProd_mul m (B j) (B j')),
        integral_avoidProd m ((hB_meas j).union (hB_meas j')),
        measureReal_union hdisj (hB_meas j'), hZ_exp j, hZ_exp j', ← mul_pow]
      have hsum_le_one : a j + a j' ≤ 1 := by
        rw [← measureReal_union hdisj (hB_meas j')]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hbase_le : 1 - (a j + a j') ≤ (1 - a j) * (1 - a j') := by
        nlinarith [ha_nonneg j, ha_nonneg j']
      linarith [pow_le_pow_left₀ (by linarith) hbase_le m]
  have hZsq_eq : ∀ p', (Zsum p') ^ 2 = ∑ j ∈ I, ∑ j' ∈ I, Z j p' * Z j' p' := by
    intro p'
    simp only [Zsum, sq]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hZsq_int : Integrable (fun p' ↦ (Zsum p') ^ 2) (unitSqPiMeasure m) := by
    rw [funext hZsq_eq]
    exact integrable_finsetSum I fun j _ ↦ integrable_finsetSum I fun j' _ ↦ hZZ_int j j'
  have hexpand : (fun p' ↦ (Zsum p' - E) ^ 2) =
      fun p' ↦ ((Zsum p') ^ 2 - (2 * E) * Zsum p') + E ^ 2 := by
    ext p'; ring
  have hint1 : Integrable (fun p' ↦ (Zsum p') ^ 2 - (2 * E) * Zsum p') (unitSqPiMeasure m) :=
    hZsq_int.sub (hZsum_int.const_mul (2 * E))
  have hvar_int : Integrable (fun p' ↦ (Zsum p' - E) ^ 2) (unitSqPiMeasure m) := by
    rw [hexpand]
    exact hint1.add (integrable_const (E ^ 2))
  have hvar_le : ∫ p', (Zsum p' - E) ^ 2 ∂(unitSqPiMeasure m) ≤ E := by
    have h1 : ∫ p', (Zsum p' - E) ^ 2 ∂(unitSqPiMeasure m) =
        (∫ p', (Zsum p') ^ 2 ∂(unitSqPiMeasure m)) - E ^ 2 := by
      rw [hexpand, integral_add hint1 (integrable_const (E ^ 2)),
        integral_sub hZsq_int (hZsum_int.const_mul (2 * E)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ p', Zsum p' ^ 2 ∂(unitSqPiMeasure m)) - 2 * E * E + E ^ 2 = _
      ring
    have h2 : ∫ p', (Zsum p') ^ 2 ∂(unitSqPiMeasure m) =
        ∑ j ∈ I, ∑ j' ∈ I, ∫ p', Z j p' * Z j' p' ∂(unitSqPiMeasure m) := by
      rw [funext hZsq_eq, integral_finsetSum I (fun j _ ↦
        integrable_finsetSum I fun j' _ ↦ hZZ_int j j')]
      exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum I fun j' _ ↦ hZZ_int j j'
    have hEsq : E ^ 2 =
        ∑ j ∈ I, ∑ j' ∈ I,
          (∫ p', Z j p' ∂(unitSqPiMeasure m)) * (∫ p', Z j' p' ∂(unitSqPiMeasure m)) := by
      rw [hE_eq, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have hdiff : (∫ p', (Zsum p') ^ 2 ∂(unitSqPiMeasure m)) - E ^ 2 =
        ∑ j ∈ I, ∑ j' ∈ I,
          ((∫ p', Z j p' * Z j' p' ∂(unitSqPiMeasure m)) -
            (∫ p', Z j p' ∂(unitSqPiMeasure m)) * (∫ p', Z j' p' ∂(unitSqPiMeasure m))) := by
      rw [h2, hEsq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [h1, hdiff]
    calc ∑ j ∈ I, ∑ j' ∈ I,
          ((∫ p', Z j p' * Z j' p' ∂(unitSqPiMeasure m)) -
            (∫ p', Z j p' ∂(unitSqPiMeasure m)) * (∫ p', Z j' p' ∂(unitSqPiMeasure m)))
        ≤ ∑ j ∈ I, ∑ j' ∈ I, (if j = j' then ∫ p', Z j p' ∂(unitSqPiMeasure m) else 0) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun j' hj' ↦ hcov_le j hj j' hj'
      _ = ∑ j ∈ I, ∫ p', Z j p' ∂(unitSqPiMeasure m) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      _ = E := hE_eq.symm
  let S₀ : Set (Fin m → ℝ × ℝ) := {p' | Zsum p' = 0}
  have hZsum_meas : Measurable Zsum := by
    refine Finset.measurable_sum I fun j _ ↦ ?_
    refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
    exact (measurable_const.indicator (hB_meas j).compl).comp (measurable_pi_apply k)
  have hS₀_meas : MeasurableSet S₀ := hZsum_meas (measurableSet_singleton 0)
  have hind_int : Integrable (S₀.indicator fun _ ↦ E ^ 2) (unitSqPiMeasure m) :=
    (integrable_indicator_iff hS₀_meas).mpr integrableOn_const
  have hpt : ∀ p', S₀.indicator (fun _ ↦ E ^ 2) p' ≤ (Zsum p' - E) ^ 2 := by
    intro p'
    by_cases hp' : p' ∈ S₀
    · have hz : Zsum p' = 0 := hp'
      simp [hp', hz]
    · simp only [hp', not_false_eq_true, Set.indicator_of_notMem]
      exact sq_nonneg _
  have hmarkov : (unitSqPiMeasure m).real S₀ * E ^ 2 ≤ E := by
    have hmono := integral_mono hind_int hvar_int hpt
    rw [integral_indicator_const _ hS₀_meas, smul_eq_mul] at hmono
    exact hmono.trans hvar_le
  nlinarith [(measureReal_nonneg : 0 ≤ (unitSqPiMeasure m).real S₀)]

/-- Pointwise bound for any fixed center $p_0 \in \mathbb{R}^2$: under `m` independent uniform
draws in $[0, 1]^2$, with probability at least $1 / 2$ some grid slope $\theta_j$ ($1 \le j \le M$)
avoids all `m` random points. -/
private lemma half_le_measureReal_fiberGoodSet {δ : ℝ} {M m : ℕ} (p₀ : ℝ × ℝ)
    (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 6)
    (hM_ub : (M : ℝ) ≤ 1 / (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)))
    (hMq : (16 : ℝ) ≤ (M : ℝ) * (1 - 2 * δ) ^ m) :
    (1 / 2 : ℝ) ≤
      (unitSqPiMeasure m).real (fiberGoodSet δ M m p₀) := by
  let N : ℕ := m + 1
  have hN_pos : 0 < N := Nat.succ_pos m
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let r : ℝ := 1 / (4 * Real.sqrt (N : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  let boxSet : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | planarPoint q.1 q.2 ∈ localSquare (planarPoint p₀.1 p₀.2) r}
  have hbox_meas : MeasurableSet boxSet := by
    have heq : boxSet = {q : ℝ × ℝ | |q.1 - p₀.1| ≤ r} ∩ {q : ℝ × ℝ | |q.2 - p₀.2| ≤ r} := by
      ext q
      simp only [boxSet, Set.mem_ofPred_eq, mem_localSquare_iff, planarPoint_apply_zero,
        planarPoint_apply_one, Set.mem_inter_iff]
    rw [heq]
    have hc1 : Continuous fun q : ℝ × ℝ ↦ |q.1 - p₀.1| := by fun_prop
    have hc2 : Continuous fun q : ℝ × ℝ ↦ |q.2 - p₀.2| := by fun_prop
    exact (isClosed_le hc1 continuous_const).measurableSet.inter
      (isClosed_le hc2 continuous_const).measurableSet
  let badSqEvent : Set (Fin m → ℝ × ℝ) := ⋃ k : Fin m, {p' | p' k ∈ boxSet}
  have hbadSq_meas : MeasurableSet badSqEvent :=
    MeasurableSet.iUnion fun k ↦ hbox_meas.preimage (measurable_pi_apply k)
  have hbox_area : unitSqMeasure.real boxSet ≤ 1 / (4 * (N : ℝ)) := by
    refine (unitSqMeasure_box_le p₀ hr_nonneg).trans_eq ?_
    have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_real_pos.le
    calc (2 * r) ^ 2
        = 4 / (16 * (Real.sqrt (N : ℝ)) ^ 2) := by simp only [r]; ring
      _ = 4 / (16 * (N : ℝ)) := by rw [hsqN]
      _ = 1 / (4 * (N : ℝ)) := by ring
  have hbadSq_prob : (unitSqPiMeasure m).real badSqEvent ≤ 1 / 4 := by
    have coord_prob :
        ∀ k : Fin m, (unitSqPiMeasure m).real {p' : Fin m → ℝ × ℝ | p' k ∈ boxSet} ≤
          1 / (4 * (N : ℝ)) := by
      intro k
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ unitSqMeasure) k
      have heq : unitSqPiMeasure m {p' : Fin m → ℝ × ℝ | p' k ∈ boxSet} = unitSqMeasure boxSet :=
        hmp.measure_preimage hbox_meas.nullMeasurableSet
      rw [measureReal_def, heq, ← measureReal_def]
      exact hbox_area
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by simp [N]
    calc (unitSqPiMeasure m).real badSqEvent
        ≤ ∑ k : Fin m, (unitSqPiMeasure m).real {p' : Fin m → ℝ × ℝ | p' k ∈ boxSet} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin m, (1 / (4 * (N : ℝ))) := Finset.sum_le_sum fun k _ ↦ coord_prob k
      _ = (m : ℝ) * (1 / (4 * (N : ℝ))) := by simp
      _ ≤ (N : ℝ) * (1 / (4 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_le_N (by positivity)
      _ = 1 / 4 := by field_simp
  let θ : ℕ → ℝ := fun j ↦ 8 * (j : ℝ) * δ * Real.sqrt (N : ℝ)
  let B : ℕ → Set (ℝ × ℝ) := fun j ↦ truncStrip δ p₀ (θ j) r
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ measurableSet_truncStrip δ p₀ (θ j) r
  let I : Finset ℕ := Finset.Icc 1 M
  have hB_disj : Set.PairwiseDisjoint (I : Set ℕ) B := by
    intro j hj j' hj' hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hj hj'
    change Disjoint (B j) (B j')
    rw [Set.disjoint_left]
    intro q hqj hqj'
    have hsub := vertStrip_inter_subset_localSquare (planarPoint p₀.1 p₀.2)
      hδ0 hN_pos hj.2 hj'.2 hne hM_ub ⟨hqj.1, hqj'.1⟩
    exact hqj.2 hsub
  have hIq : (16 : ℝ) ≤ (I.card : ℝ) * (1 - 2 * δ) ^ m := by
    simpa [I, Nat.card_Icc] using hMq
  let S₀ : Set (Fin m → ℝ × ℝ) := {p' | ∑ j ∈ I, avoidProd m (B j) p' = 0}
  have hS₀_meas : MeasurableSet S₀ := by
    have hZsum_meas : Measurable fun p' : Fin m → ℝ × ℝ ↦ ∑ j ∈ I, avoidProd m (B j) p' := by
      refine Finset.measurable_sum I fun j _ ↦ ?_
      refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
      exact (measurable_const.indicator (hB_meas j).compl).comp (measurable_pi_apply k)
    exact hZsum_meas (measurableSet_singleton 0)
  have hS₀_prob : (unitSqPiMeasure m).real S₀ ≤ 1 / 4 :=
    measureReal_sum_avoidProd_eq_zero_le hδ6 hB_meas hB_disj
      (fun j ↦ unitSqMeasure_truncStrip_le hδ0.le p₀ (θ j) r) hIq
  have hsub : (badSqEvent ∪ S₀)ᶜ ⊆ fiberGoodSet δ M m p₀ := by
    intro p' hp'
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hp'
    rcases hp' with ⟨hnot_sq, hnot_zero⟩
    have hexists_j : ∃ j ∈ I, avoidProd m (B j) p' ≠ 0 := by
      by_contra! hall
      exact hnot_zero (Finset.sum_eq_zero hall)
    obtain ⟨j, hj, hZj⟩ := hexists_j
    have hall_B : ∀ k : Fin m, p' k ∉ B j := (avoidProd_ne_zero_iff m (B j) p').mp hZj
    refine ⟨j, hj, fun k hk_in ↦ ?_⟩
    have hnot_box : p' k ∉ boxSet := fun hbox ↦ hnot_sq (Set.mem_iUnion.mpr ⟨k, hbox⟩)
    exact hall_B k ⟨hk_in, hnot_box⟩
  have hcompl_meas : MeasurableSet (badSqEvent ∪ S₀) := hbadSq_meas.union hS₀_meas
  have hunion_prob : (unitSqPiMeasure m).real (badSqEvent ∪ S₀) ≤ 1 / 2 :=
    (measureReal_union_le badSqEvent S₀).trans (by linarith)
  calc (1 / 2 : ℝ)
      ≤ 1 - (unitSqPiMeasure m).real (badSqEvent ∪ S₀) := by linarith
    _ = (unitSqPiMeasure m).real (badSqEvent ∪ S₀)ᶜ := (probReal_compl_eq_one_sub hcompl_meas).symm
    _ ≤ (unitSqPiMeasure m).real (fiberGoodSet δ M m p₀) := measureReal_mono hsub

private def pairGoodSet (δ : ℝ) (M m : ℕ) : Set ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
  {z | z.1 ∈ unitSq ∧ z.2 ∈ fiberGoodSet δ M m z.1}

private lemma measurableSet_pairGoodSet (δ : ℝ) (M m : ℕ) :
    MeasurableSet (pairGoodSet δ M m) := by
  have heq : pairGoodSet δ M m =
      (Prod.fst ⁻¹' unitSq) ∩
        ⋃ j ∈ Finset.Icc 1 M, ⋂ k : Fin m,
          {z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) |
            |(z.2 k).2 - z.1.2 -
              (8 * (j : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                ((z.2 k).1 - z.1.1)| ≤ δ}ᶜ := by
    ext z
    simp [pairGoodSet, fiberGoodSet]
  rw [heq]
  refine (measurableSet_unitSq.preimage measurable_fst).inter ?_
  refine Finset.measurableSet_biUnion (Finset.Icc 1 M) fun j _ ↦ ?_
  refine MeasurableSet.iInter fun k ↦ ?_
  have hcont : Continuous fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦
      |(z.2 k).2 - z.1.2 -
        (8 * (j : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) * ((z.2 k).1 - z.1.1)| := by
    have hk : Continuous fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ z.2 k :=
      (continuous_apply k).comp continuous_snd
    have hk1 : Continuous fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ (z.2 k).1 :=
      continuous_fst.comp hk
    have hk2 : Continuous fun z : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ (z.2 k).2 :=
      continuous_snd.comp hk
    fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet.compl

private def goodCoordEvent (δ : ℝ) (M m : ℕ) (i : Fin (m + 1)) :
    Set (Fin (m + 1) → ℝ × ℝ) :=
  {p | p i ∈ unitSq ∧
    ∃ j ∈ Finset.Icc 1 M,
      ∀ k : Fin (m + 1), k ≠ i →
        planarPoint (p k).1 (p k).2 ∉
          vertStrip δ (planarPoint (p i).1 (p i).2)
            (8 * (j : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ))}

private lemma goodCoordEvent_eq_preimage (δ : ℝ) (M m : ℕ) (i : Fin (m + 1)) :
    goodCoordEvent δ M m i =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) i) ⁻¹'
        pairGoodSet δ M m := by
  ext p
  simp only [goodCoordEvent, Set.mem_ofPred_eq, Set.mem_preimage, pairGoodSet, fiberGoodSet,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
  refine and_congr_right' (exists_congr fun j ↦ and_congr_right' ⟨fun h k ↦ ?_, fun h k hki ↦ ?_⟩)
  · exact h (i.succAbove k) (Fin.succAbove_ne i k)
  · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
    exact h k'

/-- If every coordinate event `goodCoordEvent δ M m i` has probability at least $1 / 2$ under
`unitSqPiMeasure (m + 1)` and $M \le \frac{1}{8\delta\sqrt{m + 1}}$, then some deterministic draw
yields a $\delta$-separated configuration in `configSpace` of size at least $(m + 1) / 2$. -/
private lemma half_le_maxConfigCard_of_goodCoordEvent {δ : ℝ} {M m : ℕ} (hδ0 : 0 < δ)
    (hM_ub : (M : ℝ) ≤ 1 / (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)))
    (hgood_meas : ∀ i : Fin (m + 1), MeasurableSet (goodCoordEvent δ M m i))
    (hcoord_prob : ∀ i : Fin (m + 1),
      (1 / 2 : ℝ) ≤ (unitSqPiMeasure (m + 1)).real (goodCoordEvent δ M m i)) :
    ((m + 1 : ℕ) : ℝ) / 2 ≤ (maxConfigCard δ : ℝ) := by
  classical
  let S : (Fin (m + 1) → ℝ × ℝ) → Finset (Fin (m + 1)) :=
    fun p ↦ Finset.univ.filter (fun i ↦ p ∈ goodCoordEvent δ M m i)
  let countFn : (Fin (m + 1) → ℝ × ℝ) → ℝ :=
    fun p ↦ ∑ i : Fin (m + 1), (goodCoordEvent δ M m i).indicator (fun _ ↦ (1 : ℝ)) p
  have hcount_eq : ∀ p, countFn p = ((S p).card : ℝ) := by
    intro p
    simp only [countFn, S, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : p ∈ goodCoordEvent δ M m i <;> simp [hi]
  have hcount_int : Integrable countFn (unitSqPiMeasure (m + 1)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_indicator_iff (hgood_meas i)).mpr integrableOn_const
  have hcount_exp : ((m + 1 : ℕ) : ℝ) / 2 ≤ ∫ p, countFn p ∂(unitSqPiMeasure (m + 1)) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_indicator_iff (hgood_meas i)).mpr integrableOn_const]
    calc ((m + 1 : ℕ) : ℝ) / 2
        = ∑ _ : Fin (m + 1), (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ i : Fin (m + 1),
            ∫ p, (goodCoordEvent δ M m i).indicator (fun _ ↦ (1 : ℝ)) p
              ∂(unitSqPiMeasure (m + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_indicator_const _ (hgood_meas i), smul_eq_mul, mul_one]
          exact hcoord_prob i
  have hexists_p : ∃ p : Fin (m + 1) → ℝ × ℝ, ((m + 1 : ℕ) : ℝ) / 2 ≤ ((S p).card : ℝ) := by
    by_contra! hall
    have hpt : ∀ p : Fin (m + 1) → ℝ × ℝ, countFn p ≤ (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      intro p
      rw [hcount_eq p]
      have hlt_real : (2 : ℝ) * ((S p).card : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith [hall p]
      have hlt_nat : 2 * (S p).card < m + 1 := by exact_mod_cast hlt_real
      have hle_real : (2 : ℝ) * ((S p).card : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      linarith
    have hint_ub : ∫ p, countFn p ∂(unitSqPiMeasure (m + 1)) ≤ (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      have hmono := integral_mono hcount_int (integrable_const _) hpt
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
      exact hmono
    linarith
  obtain ⟨p, hp_card⟩ := hexists_p
  let jChoice : {i : Fin (m + 1) // i ∈ S p} → ℕ := fun u ↦
    ((Finset.mem_filter.mp u.2).2.2).choose
  have hjChoice_spec : ∀ u : {i : Fin (m + 1) // i ∈ S p},
      jChoice u ∈ Finset.Icc 1 M ∧
        ∀ k : Fin (m + 1), k ≠ u.1 →
          planarPoint (p k).1 (p k).2 ∉
            vertStrip δ (planarPoint (p u.1).1 (p u.1).2)
              (8 * (jChoice u : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
    fun u ↦ ((Finset.mem_filter.mp u.2).2.2).choose_spec
  let ω : {i : Fin (m + 1) // i ∈ S p} → EuclideanSpace ℝ (Fin 2) × ℝ := fun u ↦
    (planarPoint (p u.1).1 (p u.1).2,
      8 * (jChoice u : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ))
  let X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := Finset.univ.image ω
  have hX_sub : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨u, _, rfl⟩ := hz
    rcases (Finset.mem_filter.mp u.2).2.1 with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases Finset.mem_Icc.mp (hjChoice_spec u).1 with ⟨_, hjM⟩
    have hstep_pos : 0 < 8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    have hθ0 : 0 ≤ 8 * (jChoice u : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
    have hθ1 : 8 * (jChoice u : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      have hM_mul : (M : ℝ) * (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ 1 :=
        (le_div_iff₀ hstep_pos).mp hM_ub
      have hjM_real : (jChoice u : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
      calc 8 * (jChoice u : ℝ) * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)
          = (jChoice u : ℝ) * (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (M : ℝ) * (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hjM_real hstep_pos.le
        _ ≤ 1 := hM_mul
    rw [mem_configSpace_iff]
    simp only [ω, planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, hθ1⟩⟩
  have hω_inj : Function.Injective ω := by
    intro u v huv
    by_contra hne
    have hne_val : v.1 ≠ u.1 := fun h ↦ hne (Subtype.ext h.symm)
    have hmem : (ω v).1 ∈ vertStrip δ (ω u).1 (ω u).2 := by
      rw [huv]
      exact self_mem_vertStrip hδ0.le _ _
    exact (hjChoice_spec u).2 v.1 hne_val hmem
  have hX_sep : IsVertSeparated δ X := by
    rw [isVertSeparated_iff]
    intro z hz z' hz' hne
    rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨v, _, rfl⟩
    have huv : u.1 ≠ v.1 := fun h ↦ hne (congrArg ω (Subtype.ext h))
    have hnotmem := (hjChoice_spec v).2 u.1 huv
    rw [mem_vertStrip_iff, not_le] at hnotmem
    rw [vertDist_def]
    exact hnotmem.le
  have hcard_X : X.card = (S p).card := by
    rw [Finset.card_image_of_injective _ hω_inj, Finset.card_univ, Fintype.card_coe]
  have hle_max : (S p).card ≤ maxConfigCard δ :=
    hcard_X ▸ le_maxConfigCard hδ0 hX_sub hX_sep
  exact hp_card.trans (by exact_mod_cast hle_max)

/-- There exists an absolute constant $c_1 > 0$ such that for every $\delta \in (0, 1)$, the
maximum cardinality `Papers.arxiv_2511_10509.maxConfigCard δ` of a $\delta$-vertically separated
point-line configuration in $\Omega$ satisfies $n(\delta) \ge c_1 \delta^{-1} \log(1 / \delta)$. -/
theorem exists_const_maxConfigCard_log_lower :
    ∃ c₁ > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (maxConfigCard δ : ℝ) ≥ c₁ * δ⁻¹ * Real.log (1 / δ) := by
  let c₁ : ℝ := min (1 / 40) (2 / (100 * Real.exp 100))
  have hc₁_pos : 0 < c₁ := by
    simp only [c₁, lt_min_iff]
    exact ⟨by norm_num, by positivity⟩
  refine ⟨c₁, hc₁_pos, fun δ hδ ↦ ?_⟩
  rcases hδ with ⟨hδ0, hδ1⟩
  by_cases hsmall : δ ≤ Real.exp (-100)
  · obtain ⟨hN2, hδ6, hN_lower, hMq⟩ := param_estimates_of_le_exp_neg_100 hδ0 hsmall
    set L := Real.log (1 / δ)
    set N := ⌊(1 / 10 : ℝ) * δ⁻¹ * L⌋₊
    set M := ⌊1 / (8 * δ * Real.sqrt (N : ℝ))⌋₊
    have hN2' : 2 ≤ N := hN2
    let m : ℕ := N - 1
    have hm1 : m + 1 = N := Nat.sub_add_cancel (by omega)
    have hM_ub : (M : ℝ) ≤ 1 / (8 * δ * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      rw [hm1]
      exact Nat.floor_le (by positivity)
    have hMq' : (16 : ℝ) ≤ (M : ℝ) * (1 - 2 * δ) ^ m := hMq
    have hgood_meas : ∀ i : Fin (m + 1), MeasurableSet (goodCoordEvent δ M m i) := by
      intro i
      rw [goodCoordEvent_eq_preimage]
      exact (measurableSet_pairGoodSet δ M m).preimage (MeasurableEquiv.measurable _)
    have hpair_prob : ENNReal.ofReal (1 / 2) ≤
        (unitSqMeasure.prod (unitSqPiMeasure m)) (pairGoodSet δ M m) := by
      rw [Measure.prod_apply (measurableSet_pairGoodSet δ M m)]
      have hslice : ∀ p₀ : ℝ × ℝ,
          unitSq.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) p₀ ≤
            unitSqPiMeasure m (Prod.mk p₀ ⁻¹' pairGoodSet δ M m) := by
        intro p₀
        by_cases hp₀ : p₀ ∈ unitSq
        · simp only [hp₀, Set.indicator_of_mem]
          have hpre : Prod.mk p₀ ⁻¹' pairGoodSet δ M m = fiberGoodSet δ M m p₀ := by
            ext p'
            simp [pairGoodSet, hp₀]
          rw [hpre, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal
            (half_le_measureReal_fiberGoodSet p₀ hδ0 hδ6 hM_ub hMq')
        · simp [hp₀]
      calc ENNReal.ofReal (1 / 2)
          = ENNReal.ofReal (1 / 2) * unitSqMeasure unitSq := by rw [unitSqMeasure_unitSq, mul_one]
        _ = ∫⁻ p₀, unitSq.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) p₀ ∂unitSqMeasure := by
            rw [lintegral_indicator measurableSet_unitSq, setLIntegral_const]
        _ ≤ ∫⁻ p₀, unitSqPiMeasure m (Prod.mk p₀ ⁻¹' pairGoodSet δ M m) ∂unitSqMeasure :=
            lintegral_mono hslice
    have hcoord_prob : ∀ i : Fin (m + 1),
        (1 / 2 : ℝ) ≤ (unitSqPiMeasure (m + 1)).real (goodCoordEvent δ M m i) := by
      intro i
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unitSqMeasure) i
      have heq : unitSqPiMeasure (m + 1) (goodCoordEvent δ M m i) =
          (unitSqMeasure.prod (unitSqPiMeasure m)) (pairGoodSet δ M m) := by
        rw [goodCoordEvent_eq_preimage]
        exact hmp.measure_preimage (measurableSet_pairGoodSet δ M m).nullMeasurableSet
      rw [measureReal_def, heq]
      have hle := ENNReal.toReal_mono (measure_ne_top _ _) hpair_prob
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle
    have hhalf_le := half_le_maxConfigCard_of_goodCoordEvent hδ0 hM_ub hgood_meas hcoord_prob
    have hc₁_le : c₁ ≤ 1 / 40 := min_le_left _ _
    have hinvL_nonneg : 0 ≤ δ⁻¹ * L := by
      have h1div : 1 ≤ 1 / δ := one_le_one_div hδ0 hδ1.le
      exact mul_nonneg (by positivity) (Real.log_nonneg h1div)
    have hN_eq : ((m + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hm1
    calc c₁ * δ⁻¹ * Real.log (1 / δ)
        = c₁ * (δ⁻¹ * L) := by ring
      _ ≤ (1 / 40 : ℝ) * (δ⁻¹ * L) := mul_le_mul_of_nonneg_right hc₁_le hinvL_nonneg
      _ = ((1 / 20 : ℝ) * δ⁻¹ * L) / 2 := by ring
      _ ≤ (N : ℝ) / 2 := by linarith
      _ = ((m + 1 : ℕ) : ℝ) / 2 := by rw [hN_eq]
      _ ≤ (maxConfigCard δ : ℝ) := hhalf_le
  · push Not at hsmall
    have hexp_gt : 1 / δ < Real.exp 100 := by
      have h1 : 1 / δ < 1 / Real.exp (-100) :=
        one_div_lt_one_div_of_lt (Real.exp_pos (-100)) hsmall
      rwa [one_div (Real.exp (-100)), ← Real.exp_neg, neg_neg] at h1
    have h1div_gt : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1div_gt
    have hlog_le : Real.log (1 / δ) ≤ 100 := by
      have := Real.log_le_log (by positivity) hexp_gt.le
      rwa [Real.log_exp] at this
    have hprod_le : δ⁻¹ * Real.log (1 / δ) ≤ 100 * Real.exp 100 := by
      rw [← one_div]
      calc (1 / δ) * Real.log (1 / δ)
          ≤ Real.exp 100 * 100 :=
            mul_le_mul hexp_gt.le hlog_le hlog_pos.le (Real.exp_nonneg 100)
        _ = 100 * Real.exp 100 := by ring
    have hc₁_le : c₁ ≤ 2 / (100 * Real.exp 100) := min_le_right _ _
    have h2_le : (2 : ℝ) ≤ (maxConfigCard δ : ℝ) := by
      exact_mod_cast two_le_maxConfigCard hδ0 (by linarith)
    calc c₁ * δ⁻¹ * Real.log (1 / δ)
        = c₁ * (δ⁻¹ * Real.log (1 / δ)) := by ring
      _ ≤ (2 / (100 * Real.exp 100)) * (100 * Real.exp 100) :=
          mul_le_mul hc₁_le hprod_le (by positivity) (by positivity)
      _ = 2 := by field_simp
      _ ≤ (maxConfigCard δ : ℝ) := h2_le

end Papers.arxiv_2511_10509

end
