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

public import Papers.arxiv_2511_17281.ProcessDefinitions
public import TauCeti.Probability.Renewal.StrongLaw

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# $L^p$ Maximal Bounds, Renewal Law of Large Numbers, and Remainder Convergence

Proves the $L^p$ maximal bound ($p > 2$) for i.i.d. inter-arrival times, the uniform renewal law
of large numbers on $[0, M]$ for the random time change $\Phi_n$, and uniform-in-probability
convergence to zero of the boundary remainder $R_n$ and the odd-index pairing remainder $E_n$.

## Main declarations

* `Papers.«arxiv-2511.17281».rpow_integrable_imp_integrable`,
  `Papers.«arxiv-2511.17281».rpow_integrable_imp_memLp_two`: $L^1$ and $L^2$ integrability from
  finite $p$-th moment ($p > 2$) on a probability space.
* `Papers.«arxiv-2511.17281».integral_finset_sup'_le_rpow_mul`,
  `Papers.«arxiv-2511.17281».tendsto_mul_sqrt_inv_finset_sup'_inMeasure`: Jensen $L^p$ maximal
  bound $\mathbb{E}[\max_{0 \le i \le n} U_{i+1}] \le (n+1)^{1/p} (\mathbb{E}[U_1^p])^{1/p}$
  and convergence in probability of $n^{-1/2} \max_{0 \le i \le n} U_{i+1}$ to zero.
* `Papers.«arxiv-2511.17281».tendsto_measure_not_renewalCountNat_le`,
  `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_randomTimeChange_sub`: functional renewal law
  of large numbers showing $\mathbb{P}(L(nM) \le n) \to 1$ and
  $\sup_{t \in [0, M]} |\Phi_n(t) - t/\mu| \to 0$ in probability when $\mu > M > 0$.
* `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_boundaryRemainder`,
  `Papers.«arxiv-2511.17281».tendstoInMeasure_sup_oddTermRemainder`: uniform-in-probability
  vanishing of the boundary remainder $R_n$ and odd pairing remainder $E_n$ on $[0, M]$.

## Source correspondence

Corresponds to Section 2 (`arXiv:2511.17281`, `main.tex`):
* $L^p$ maximal bound and $L^1$ decay of $\tilde{\tilde{R}}_n$ (lines 173–190):
  `integral_finset_sup'_le_rpow_mul`, `tendsto_mul_sqrt_inv_finset_sup'_inMeasure`.
* Functional LLN for $\Phi_n$ (lines 191–198): `tendsto_measure_not_renewalCountNat_le`,
  `tendstoInMeasure_sup_randomTimeChange_sub`.
* Uniform-in-probability convergence of $R_n$ and $E_n$ to $0$ (lines 162–198, 208–210):
  `tendstoInMeasure_sup_boundaryRemainder`, `tendstoInMeasure_sup_oddTermRemainder`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_17281

/-! ### 1. Moment implications and Jensen $L^p$ maximal bound -/

section LpMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma rpow_le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ≤ 1 + x ^ p := by
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx1.le hp
      _ ≤ 1 + x ^ p := by linarith

private lemma sq_le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) :
    x ^ 2 ≤ 1 + x ^ p := by
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  rcases le_or_gt x 1 with hx1 | hx1
  · have hsq : x ^ 2 ≤ 1 := by nlinarith
    linarith
  · have h1 : x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
    have h2 : x ^ (2 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx1.le hp
    rw [h1]
    linarith [h2]

/-- On a probability space, finite `p`-th absolute moment (`2 < p`) implies Bochner
integrability. -/
theorem rpow_integrable_imp_integrable {X : Ω → ℝ} (hX : AEMeasurable X P)
    {p : ℝ} (hp : 2 < p) (hLp : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Integrable X P := by
  refine ((integrable_const (1 : ℝ)).add hLp).mono' hX.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using rpow_le_one_add_rpow (abs_nonneg (X ω)) (by linarith)

/-- On a probability space, finite `p`-th absolute moment (`2 < p`) implies `MemLp X 2 P`. -/
theorem rpow_integrable_imp_memLp_two {X : Ω → ℝ} (hX : AEMeasurable X P)
    {p : ℝ} (hp : 2 < p) (hLp : Integrable (fun ω ↦ |X ω| ^ p) P) :
    MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable]
  refine ((integrable_const (1 : ℝ)).add hLp).mono'
    ((hX.norm.pow_const 2).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω ↦ by
    have hnn : 0 ≤ ‖X ω‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    exact sq_le_one_add_rpow (abs_nonneg (X ω)) hp.le

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  classical
  induction s using Finset.induction with
  | empty => rcases hs with ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
  | @insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp [hf a (Finset.mem_singleton_self a)]
      · have heq : (fun ω ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun i ↦ f i ω)) =
            fun ω ↦ max (f a ω) (t.sup' ht (fun i ↦ f i ω)) := by
          ext ω; exact Finset.sup'_insert ht (fun i ↦ f i ω)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a t)).sup
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure P] in
private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure P] in
private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_fun t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Jensen $L^p$ maximal inequality (`main.tex` lines 181–188)**:
for identically distributed nonnegative random variables with finite `p`-th moment (`2 < p`),
`E[max_{0 ≤ i ≤ n} T_i] ≤ (n + 1)^{1/p} (E[T_0^p])^{1/p}`. -/
theorem integral_finset_sup'_le_rpow_mul {T : ℕ → Ω → ℝ≥0}
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) (n : ℕ) :
    (∫ ω, Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
        (fun i ↦ (T i ω : ℝ)) ∂P) ≤
      ((n : ℝ) + 1) ^ (1 / p) * (∫ ω, (T 0 ω : ℝ) ^ p ∂P) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let M : Ω → ℝ := fun ω ↦
    Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ))
  have hT_meas (i : ℕ) : AEMeasurable (fun ω ↦ (T i ω : ℝ)) P :=
    measurable_coe_nnreal_real.comp_aemeasurable (hid i).aemeasurable_fst
  have hT_rpow_int (i : ℕ) : Integrable (fun ω ↦ (T i ω : ℝ) ^ p) P := by
    have hid_rpow : IdentDistrib (fun ω ↦ (T i ω : ℝ) ^ p) (fun ω ↦ (T 0 ω : ℝ) ^ p) P P :=
      (hid i).comp (measurable_coe_nnreal_real.pow_const p)
    exact hid_rpow.integrable_iff.mpr hLp
  have hT_int (i : ℕ) : Integrable (fun ω ↦ (T i ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable (hT_meas i) hp ?_
    simpa [abs_of_nonneg (T i _).coe_nonneg] using hT_rpow_int i
  have hM_nonneg (ω : Ω) : 0 ≤ M ω :=
    le_trans (T 0 ω).coe_nonneg
      (Finset.le_sup' (fun i ↦ (T i ω : ℝ)) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hM_meas : AEMeasurable M P :=
    aemeasurable_finset_sup' _ _ fun i _ ↦ hT_meas i
  have hM_le_sum (ω : Ω) : M ω ≤ ∑ i ∈ Finset.range (n + 1), (T i ω : ℝ) :=
    Finset.sup'_le _ _ fun i hi ↦
      Finset.single_le_sum (fun j _ ↦ (T j ω).coe_nonneg) hi
  have hM_int : Integrable M P := by
    refine (integrable_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦ hT_int i).mono'
      hM_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hM_nonneg ω)]
      exact hM_le_sum ω
  have hMp_le_sum (ω : Ω) : M ω ^ p ≤ ∑ i ∈ Finset.range (n + 1), (T i ω : ℝ) ^ p := by
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun i ↦ (T i ω : ℝ))
    change M ω = (T i₀ ω : ℝ) at hmax
    rw [hmax]
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (T j ω).coe_nonneg p) hi₀
  have hMp_int : Integrable (fun ω ↦ M ω ^ p) P := by
    refine (integrable_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦ hT_rpow_int i).mono'
      ((hM_meas.pow_const p).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_nonneg ω) p)]
      exact hMp_le_sum ω
  have hjensen : (∫ ω, M ω ∂P) ^ p ≤ ∫ ω, M ω ^ p ∂P := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have havg := (convexOn_rpow hp1).map_average_le hcont isClosed_Ici
      (Eventually.of_forall hM_nonneg) hM_int hMp_int
    simpa [average_eq_integral] using havg
  have hsum_int : (∫ ω, ∑ i ∈ Finset.range (n + 1), (T i ω : ℝ) ^ p ∂P) =
      ((n : ℝ) + 1) * ∫ ω, (T 0 ω : ℝ) ^ p ∂P := by
    rw [integral_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦ hT_rpow_int i]
    have heq (i : ℕ) : (∫ ω, (T i ω : ℝ) ^ p ∂P) = ∫ ω, (T 0 ω : ℝ) ^ p ∂P :=
      ((hid i).comp (measurable_coe_nnreal_real.pow_const p)).integral_eq
    simp_rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpow_le : (∫ ω, M ω ∂P) ^ p ≤ ((n : ℝ) + 1) * ∫ ω, (T 0 ω : ℝ) ^ p ∂P :=
    hjensen.trans ((integral_mono hMp_int
      (integrable_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦ hT_rpow_int i)
      hMp_le_sum).trans_eq hsum_int)
  have hint_nonneg : 0 ≤ ∫ ω, M ω ∂P := integral_nonneg hM_nonneg
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg p) hpow_le
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul hint_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (T 0 ω).coe_nonneg p)]
    at hrpow
  exact hrpow

private lemma tendsto_rpow_one_div_div_sqrt {p : ℝ} (hp : 2 < p) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hexp_pos : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos, one_div_lt_one_div hp_pos (by norm_num)]
    exact hp
  have hbase :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / p) * (n : ℝ) ^ (-(1 / 2 - 1 / p))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul
      ((2 : ℝ) ^ (1 / p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle2 : ((n : ℝ) + 1) ^ (1 / p) ≤ (2 * (n : ℝ)) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
      (by positivity)
  rw [Real.mul_rpow (by norm_num) hn_pos.le] at hle2
  rw [Real.sqrt_eq_rpow]
  calc ((n : ℝ) + 1) ^ (1 / p) / (n : ℝ) ^ (1 / 2 : ℝ)
    _ ≤ ((2 : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / p)) / (n : ℝ) ^ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hle2 (by positivity)
    _ = (2 : ℝ) ^ (1 / p) * ((n : ℝ) ^ (1 / p) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (1 / p) * (n : ℝ) ^ (-(1 / 2 - 1 / p)) := by
        rw [← Real.rpow_sub hn_pos]
        congr 2
        ring

/-- Under finite `p`-th moment (`p > 2`), `(|c| / √n) * max_{0 ≤ i ≤ n} T_i → 0` in
probability. -/
theorem tendsto_mul_sqrt_inv_finset_sup'_inMeasure {T : ℕ → Ω → ℝ≥0}
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P) {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε ≤ (|c| / √(n : ℝ)) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun i ↦ (T i ω : ℝ))})
      atTop (𝓝 0) := by
  let C₀ : ℝ := |c| * (∫ ω, (T 0 ω : ℝ) ^ p ∂P) ^ (1 / p)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (abs_nonneg c)
    (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (T 0 ω).coe_nonneg p) _)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((C₀ / ε) * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (C₀ / ε) * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_one_div_div_sqrt hp).const_mul (C₀ / ε)
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  let M : Ω → ℝ := fun ω ↦
    Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ))
  have hT_meas (i : ℕ) : AEMeasurable (fun ω ↦ (T i ω : ℝ)) P :=
    measurable_coe_nnreal_real.comp_aemeasurable (hid i).aemeasurable_fst
  have hT_int (i : ℕ) : Integrable (fun ω ↦ (T i ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable (hT_meas i) hp ?_
    have hid_rpow : IdentDistrib (fun ω ↦ (T i ω : ℝ) ^ p) (fun ω ↦ (T 0 ω : ℝ) ^ p) P P :=
      (hid i).comp (measurable_coe_nnreal_real.pow_const p)
    simpa [abs_of_nonneg (T i _).coe_nonneg] using hid_rpow.integrable_iff.mpr hLp
  have hM_nonneg (ω : Ω) : 0 ≤ M ω :=
    le_trans (T 0 ω).coe_nonneg
      (Finset.le_sup' (fun i ↦ (T i ω : ℝ)) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hM_meas : AEMeasurable M P := aemeasurable_finset_sup' _ _ fun i _ ↦ hT_meas i
  have hM_int : Integrable M P := by
    refine (integrable_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦ hT_int i).mono'
      hM_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hM_nonneg ω)]
      exact Finset.sup'_le _ _ fun i hi ↦ Finset.single_le_sum (fun j _ ↦ (T j ω).coe_nonneg) hi
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity : 0 ≤ |c| / √(n : ℝ)) (hM_nonneg ω))
    (hM_int.const_mul (|c| / √(n : ℝ))) ε
  have hbound : (∫ ω, (|c| / √(n : ℝ)) * M ω ∂P) ≤
      C₀ * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)) := by
    rw [integral_const_mul]
    calc (|c| / √(n : ℝ)) * ∫ ω, M ω ∂P
      _ ≤ (|c| / √(n : ℝ)) * (((n : ℝ) + 1) ^ (1 / p) * (∫ ω, (T 0 ω : ℝ) ^ p ∂P) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (integral_finset_sup'_le_rpow_mul hid hp hLp n) (by positivity)
      _ = C₀ * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)) := by dsimp only [C₀]; ring
  rw [measureReal_def, mul_comm, ← le_div_iff₀ hε] at hmarkov
  rw [← ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  calc (P {ω | ε ≤ (|c| / √(n : ℝ)) * M ω}).toReal
    _ ≤ (∫ ω, (|c| / √(n : ℝ)) * M ω ∂P) / ε := hmarkov
    _ ≤ (C₀ * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ))) / ε :=
        div_le_div_of_nonneg_right hbound hε.le
    _ = (C₀ / ε) * (((n : ℝ) + 1) ^ (1 / p) / √(n : ℝ)) := by ring

end LpMaximal

/-! ### 2. Functional renewal law of large numbers and remainder convergence -/

section RenewalLLNAndRemainder

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_measure_zero_of_eventually_nmem {s : ℕ → Set Ω}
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

private lemma ae_tendsto_renewalCountNat_mul_div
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

/-- When `M < μ = E[T_0]`, the probability of `{L(nM) > n}` converges to `0` as `n → ∞`. -/
theorem tendsto_measure_not_renewalCountNat_le
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {M : ℝ≥0} (hμM : (M : ℝ) < P[fun ω ↦ (T 0 ω : ℝ)]) :
    Tendsto (fun n : ℕ ↦
        P {ω | ¬ ((renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hμ_pos : 0 < μ := lt_of_le_of_lt M.coe_nonneg hμM
  have hratio_lt : (M : ℝ) / μ < 1 := (div_lt_one hμ_pos).mpr hμM
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω | ¬ ((renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))} := by
    filter_upwards [ae_tendsto_renewalCountNat_mul_div hindep hid hzero hint M] with ω hω
    filter_upwards [hω.eventually (gt_mem_nhds hratio_lt), Filter.eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [not_not]
    exact ((div_lt_one hn_pos).mp hn).le
  refine tendsto_measure_zero_of_eventually_nmem (fun n ↦ ?_) hae
  have heq : {ω | ¬ ((renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))} =
      ((fun k : ℕ ↦ (k : ℝ)) ∘ renewalCountNat T ((n : ℝ≥0) * M)) ⁻¹' (Set.Iic (n : ℝ))ᶜ := by
    ext ω
    simp
  rw [heq]
  exact (measurable_from_nat.comp_aemeasurable
    (aemeasurable_renewalCountNat (fun k ↦ (hid k).aemeasurable_fst) _)).nullMeasurable
    measurableSet_Iic.compl

private lemma ae_eventually_sup_randomTimeChange_lt
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {M : ℝ≥0} (hM : 0 < M) (hμM : (M : ℝ) < P[fun ω ↦ (T 0 ω : ℝ)])
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ ∃ t ≤ M, ε ≤ |(randomTimeChange T M (P[fun ω ↦ (T 0 ω : ℝ)]) n ω t : ℝ) -
        (t : ℝ) / (P[fun ω ↦ (T 0 ω : ℝ)])| := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hμ_pos : 0 < μ := lt_of_le_of_lt M.coe_nonneg hμM
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((M : ℝ) / (μ * (ε / 2)))
  let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (le_max_right K₀ 1)
  have hmesh : (M : ℝ) / (μ * (K : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hμ_pos hK_pos)]
    have h1 : (M : ℝ) / (μ * (ε / 2)) < (K : ℝ) :=
      hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  let grid (j : ℕ) : ℝ≥0 := Real.toNNReal ((j : ℝ) / (K : ℝ) * (M : ℝ))
  have hgrid_coe (j : ℕ) : (grid j : ℝ) = (j : ℝ) / (K : ℝ) * (M : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hae_grid : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (K + 1),
      Tendsto (fun n : ℕ ↦ (renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ))
        atTop (𝓝 ((grid j : ℝ) / μ)) := by
    rw [eventually_all_finset]
    intro j _
    exact ae_tendsto_renewalCountNat_mul_div hindep hid hzero hint (grid j)
  filter_upwards [hae_grid, ae_tendsto_renewalCountNat_mul_div hindep hid hzero hint M]
    with ω hgrid_ω hM_ω
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (K + 1),
      |(renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ) - (grid j : ℝ) / μ| <
        ε / 2 := by
    rw [eventually_all_finset]
    intro j hj
    exact (hgrid_ω j hj).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hratio_lt : (M : ℝ) / μ < 1 := (div_lt_one hμ_pos).mpr hμM
  filter_upwards [hev_all, hM_ω.eventually (gt_mem_nhds hratio_lt),
    Filter.eventually_ge_atTop 1] with n hn_grid hn_M hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ) :=
    ((div_lt_one hn_pos).mp hn_M).le
  push Not
  intro t ht
  have hphi_t : (randomTimeChange T M μ n ω t : ℝ) =
      (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
    simp only [randomTimeChange_def, hgood, ↓reduceIte]
    exact Real.coe_toNNReal _ (by positivity)
  rw [hphi_t]
  let j : ℕ := min ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ (K - 1)
  have hj_lt_K : j < K :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (le_max_right K₀ 1) zero_lt_one)
  have hj1_mem : j + 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := hM
  have hj_le_t : grid j ≤ t := by
    rw [← NNReal.coe_le_coe, hgrid_coe]
    by_cases hfl : ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ ≤ K - 1
    · have hj_eq : (j : ℝ) = ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ := by
        simp [j, Nat.min_eq_left hfl]
      rw [hj_eq]
      calc (⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ : ℝ) / (K : ℝ) * (M : ℝ)
        _ ≤ ((K : ℝ) * ((t : ℝ) / (M : ℝ))) / (K : ℝ) * (M : ℝ) := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = (t : ℝ) := by field_simp [hK_pos.ne', hM_pos.ne']
    · push Not at hfl
      have hj_eq : j = K - 1 := Nat.min_eq_right hfl.le
      have hfl_ge : (K : ℝ) ≤ (⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ : ℝ) := by
        exact_mod_cast (show K ≤ ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ by omega)
      have hfl_le : (⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ : ℝ) ≤ (K : ℝ) * ((t : ℝ) / (M : ℝ)) :=
        Nat.floor_le (by positivity)
      have htM : (t : ℝ) = (M : ℝ) := by
        have h1 : (K : ℝ) ≤ (K : ℝ) * ((t : ℝ) / (M : ℝ)) := hfl_ge.trans hfl_le
        have h2 : 1 ≤ (t : ℝ) / (M : ℝ) := by nlinarith
        have h3 : (M : ℝ) ≤ (t : ℝ) := (one_le_div hM_pos).mp h2
        exact le_antisymm (NNReal.coe_le_coe.mpr ht) h3
      rw [hj_eq, htM]
      have hle1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
        rw [div_le_one hK_pos]; exact_mod_cast Nat.sub_le K 1
      nlinarith
  have ht_le_j1 : t ≤ grid (j + 1) := by
    rw [← NNReal.coe_le_coe, hgrid_coe]
    by_cases hfl : ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ ≤ K - 1
    · have hj_eq : j = ⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ := Nat.min_eq_left hfl
      rw [hj_eq, Nat.cast_add, Nat.cast_one]
      have hlt : (K : ℝ) * ((t : ℝ) / (M : ℝ)) <
          (⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      calc (t : ℝ) = ((K : ℝ) * ((t : ℝ) / (M : ℝ))) / (K : ℝ) * (M : ℝ) := by
            field_simp [hK_pos.ne', hM_pos.ne']
        _ ≤ ((⌊(K : ℝ) * ((t : ℝ) / (M : ℝ))⌋₊ : ℝ) + 1) / (K : ℝ) * (M : ℝ) := by
            gcongr
    · push Not at hfl
      have hj_eq : j + 1 = K := by
        have : j = K - 1 := Nat.min_eq_right hfl.le
        omega
      rw [hj_eq, div_self hK_pos.ne', one_mul]
      exact NNReal.coe_le_coe.mpr ht
  have hL_low : (renewalCountNat T ((n : ℝ≥0) * grid j) ω : ℝ) / (n : ℝ) ≤
      (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
    gcongr
    exact monotone_renewalCountNat T ω
      (mul_le_mul_of_nonneg_left hj_le_t (zero_le : (0 : ℝ≥0) ≤ _))
  have hL_high : (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) ≤
      (renewalCountNat T ((n : ℝ≥0) * grid (j + 1)) ω : ℝ) / (n : ℝ) := by
    gcongr
    exact monotone_renewalCountNat T ω
      (mul_le_mul_of_nonneg_left ht_le_j1 (zero_le : (0 : ℝ≥0) ≤ _))
  have hstep_diff : (grid (j + 1) : ℝ) / μ - (grid j : ℝ) / μ = (M : ℝ) / (μ * (K : ℝ)) := by
    rw [hgrid_coe, hgrid_coe, Nat.cast_add, Nat.cast_one]
    field_simp [hμ_pos.ne', hK_pos.ne']
    ring
  have hg1 := (abs_lt.mp (hn_grid j hj_mem)).1
  have hg2 := (abs_lt.mp (hn_grid (j + 1) hj1_mem)).2
  have ht_low : (grid j : ℝ) / μ ≤ (t : ℝ) / μ :=
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hj_le_t) hμ_pos.le
  have ht_high : (t : ℝ) / μ ≤ (grid (j + 1) : ℝ) / μ :=
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr ht_le_j1) hμ_pos.le
  rw [abs_lt]
  constructor <;> linarith

omit [MeasurableSpace Ω] in
private lemma continuousWithinAt_randomTimeChange_Ici
    (T : ℕ → Ω → ℝ≥0) (M : ℝ≥0) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ (randomTimeChange T M μ n ω s : ℝ)) (Set.Ici t) t := by
  by_cases hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ)
  · have heq : (fun s : ℝ≥0 ↦ (randomTimeChange T M μ n ω s : ℝ)) =
        fun s : ℝ≥0 ↦ (renewalCountNat T ((n : ℝ≥0) * s) ω : ℝ) / (n : ℝ) := by
      ext s
      simp only [randomTimeChange_def, hgood, ↓reduceIte]
      exact Real.coe_toNNReal _ (by positivity)
    rw [heq]
    have hmul : ContinuousWithinAt (fun s : ℝ≥0 ↦ (n : ℝ≥0) * s) (Set.Ici t) t :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hmaps : MapsTo (fun s : ℝ≥0 ↦ (n : ℝ≥0) * s) (Set.Ici t) (Set.Ici ((n : ℝ≥0) * t)) :=
      fun s hs ↦ mul_le_mul_of_nonneg_left hs (zero_le : (0 : ℝ≥0) ≤ _)
    have hrc := (continuousWithinAt_renewalCountNat_Ici T ((n : ℝ≥0) * t) ω).comp hmul hmaps
    have hcast : Continuous (fun k : ℕ ↦ (k : ℝ)) := continuous_of_discreteTopology
    exact (hcast.continuousAt.comp_continuousWithinAt hrc).div_const (n : ℝ)
  · have heq : (fun s : ℝ≥0 ↦ (randomTimeChange T M μ n ω s : ℝ)) =
        fun s : ℝ≥0 ↦ max ((s : ℝ) / μ) 0 := by
      ext s
      simp only [randomTimeChange_def, hgood, ↓reduceIte, Real.coe_toNNReal']
    rw [heq]
    exact (((NNReal.continuous_coe.div_const μ).max continuous_const)).continuousWithinAt

/-- **Functional renewal law of large numbers on `[0, M]`**: when `0 < M < μ`,
`sup_{t ≤ M} |\Phi_n(t) - t / μ| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_randomTimeChange_sub
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {M : ℝ≥0} (hM : 0 < M) (hμM : (M : ℝ) < P[fun ω ↦ (T 0 ω : ℝ)])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ≤ M,
        ε ≤ |(randomTimeChange T M (P[fun ω ↦ (T 0 ω : ℝ)]) n ω t : ℝ) -
          (t : ℝ) / (P[fun ω ↦ (T 0 ω : ℝ)])|})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  let Q_M := {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (M : ℝ)}
  let B (n : ℕ) : Set Ω :=
    {ω | ε / 2 ≤ |(randomTimeChange T M μ n ω M : ℝ) - (M : ℝ) / μ|} ∪
    ⋃ q : Q_M, {ω | ε / 2 ≤
      |(randomTimeChange T M μ n ω (Real.toNNReal (q.1 : ℝ)) : ℝ) - (q.1 : ℝ) / μ|}
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦ (hid k).aemeasurable_fst
  have h_eval_null (n : ℕ) (s : ℝ≥0) :
      NullMeasurableSet
        {ω | ε / 2 ≤ |(randomTimeChange T M μ n ω s : ℝ) - (s : ℝ) / μ|} P := by
    have hL_M : AEMeasurable (fun ω ↦ (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ)) P :=
      measurable_from_nat.comp_aemeasurable (aemeasurable_renewalCountNat hT_meas _)
    have hL_s : AEMeasurable (fun ω ↦ (renewalCountNat T ((n : ℝ≥0) * s) ω : ℝ)) P :=
      measurable_from_nat.comp_aemeasurable (aemeasurable_renewalCountNat hT_meas _)
    have hset_good : MeasurableSet {ω | (hL_M.mk _) ω ≤ (n : ℝ)} :=
      hL_M.measurable_mk measurableSet_Iic
    have hphi_meas : AEMeasurable (fun ω ↦ (randomTimeChange T M μ n ω s : ℝ)) P := by
      have hae_eq : (fun ω ↦ (randomTimeChange T M μ n ω s : ℝ)) =ᵐ[P]
          Set.indicator {ω | (hL_M.mk _) ω ≤ (n : ℝ)}
            (fun ω ↦ (renewalCountNat T ((n : ℝ≥0) * s) ω : ℝ) / (n : ℝ)) +
          Set.indicator {ω | (hL_M.mk _) ω ≤ (n : ℝ)}ᶜ
            (fun _ ↦ max ((s : ℝ) / μ) 0) := by
        filter_upwards [hL_M.ae_eq_mk] with ω hω
        simp only [Pi.add_apply]
        by_cases hgood' : (hL_M.mk _) ω ≤ (n : ℝ)
        · have hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ) := by
            rwa [hω]
          have hmem : ω ∈ {ω | (hL_M.mk _) ω ≤ (n : ℝ)} := hgood'
          have hnot : ω ∉ {ω | (hL_M.mk _) ω ≤ (n : ℝ)}ᶜ :=
            Set.notMem_compl_iff.mpr hgood'
          simp only [randomTimeChange_def, hgood, ↓reduceIte]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
          exact Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        · have hgood : ¬ (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ) := by
            rwa [hω]
          have hnot : ω ∉ {ω | (hL_M.mk _) ω ≤ (n : ℝ)} := hgood'
          have hmem : ω ∈ {ω | (hL_M.mk _) ω ≤ (n : ℝ)}ᶜ := hgood'
          simp only [randomTimeChange_def, hgood, ↓reduceIte, Real.coe_toNNReal']
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
      exact (((hL_s.div_const (n : ℝ)).indicator hset_good).add
        (aemeasurable_const.indicator hset_good.compl)).congr hae_eq.symm
    exact ((continuous_abs.measurable.comp_aemeasurable
      (hphi_meas.sub aemeasurable_const)).nullMeasurable measurableSet_Ici)
  have hB_meas (n : ℕ) : NullMeasurableSet (B n) P :=
    (h_eval_null n M).union (NullMeasurableSet.iUnion fun q ↦ by
      have hq_coe : ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ) = (q.1 : ℝ) :=
        Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2.1)
      simpa only [hq_coe] using h_eval_null n (Real.toNNReal (q.1 : ℝ)))
  have hae_B : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ B n := by
    filter_upwards [ae_eventually_sup_randomTimeChange_lt hindep hid hzero hint hM hμM
      (half_pos hε)] with ω hω
    filter_upwards [hω] with n hn hmem
    rcases hmem with hM_mem | hq_mem
    · exact hn ⟨M, le_rfl, hM_mem⟩
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hq_mem
      rw [Set.mem_ofPred_eq] at hq
      have hq_coe : ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ) = (q.1 : ℝ) :=
        Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2.1)
      have hq_le : Real.toNNReal (q.1 : ℝ) ≤ M := by
        rw [← NNReal.coe_le_coe, hq_coe]
        exact q.2.2
      exact hn ⟨Real.toNNReal (q.1 : ℝ), hq_le, by simpa only [hq_coe] using hq⟩
  have hB_lim : Tendsto (fun n : ℕ ↦ P (B n)) atTop (𝓝 0) :=
    tendsto_measure_zero_of_eventually_nmem hB_meas hae_B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
  rintro ω ⟨t, ht, hε_le⟩
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · exact Or.inl ((by linarith : ε / 2 ≤ ε).trans hε_le)
  · right
    let g : ℝ≥0 → ℝ := fun s ↦ |(randomTimeChange T M μ n ω s : ℝ) - (s : ℝ) / μ|
    have hg_rc : ContinuousWithinAt g (Set.Ici t) t :=
      continuous_abs.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_randomTimeChange_Ici T M μ n ω t).sub
          (NNReal.continuous_coe.div_const μ).continuousWithinAt)
    have hgt : ε / 2 < g t := (by linarith : ε / 2 < ε).trans_le hε_le
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hg_rc (ε / 2) (half_pos hε)
    have hlt_min : (t : ℝ) < min ((t : ℝ) + δ) (M : ℝ) :=
      lt_min (by linarith) (NNReal.coe_lt_coe.mpr ht_lt)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_min
    have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.mp (le_trans t.coe_nonneg hq1.le)
    have hq_le_M : (q : ℝ) ≤ (M : ℝ) := (hq2.trans_le (min_le_right _ _)).le
    let s : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hs_coe : (s : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq_nonneg)
    have hts : t ≤ s := by
      rw [← NNReal.coe_le_coe, hs_coe]
      exact hq1.le
    have hdist : dist s t < δ := by
      rw [NNReal.dist_eq, hs_coe, abs_of_pos (sub_pos.mpr hq1)]
      linarith [hq2.trans_le (min_le_left _ _)]
    have hgs_dist := hball hts hdist
    rw [Real.dist_eq] at hgs_dist
    have hgs_ge : ε / 2 ≤ g s := by linarith [(abs_lt.mp hgs_dist).1]
    dsimp only [g, s] at hgs_ge
    rw [hs_coe] at hgs_ge
    exact Set.mem_iUnion.mpr ⟨⟨q, hq_nonneg, hq_le_M⟩, hgs_ge⟩

/-- **Uniform-in-probability vanishing of the boundary remainder `R_n` on `[0, M]`**
(`main.tex` lines 162–198): when `0 < M < μ` and `E[T_0^p] < ∞` (`p > 2`),
`sup_{t ≤ M} |R_n(t)| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_boundaryRemainder
    {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (C : ℝ) {M : ℝ≥0} (hμM : (M : ℝ) < P[fun ω ↦ (T 0 ω : ℝ)])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ≤ M, ε ≤ |boundaryRemainder T C n ω t|})
      atTop (𝓝 0) := by
  let μ : ℝ := P[fun ω ↦ (T 0 ω : ℝ)]
  have hint : Integrable (fun ω ↦ (T 0 ω : ℝ)) P := by
    refine rpow_integrable_imp_integrable
      (measurable_coe_nnreal_real.comp_aemeasurable (hid 0).aemeasurable_fst) hp ?_
    simpa [abs_of_nonneg (T 0 _).coe_nonneg] using hLp
  have hnonexp : P {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop} = 0 :=
    ae_iff.mp (ae_tendsto_arrival_atTop hindep hid hzero)
  have hlim_sum : Tendsto (fun n : ℕ ↦
      P {ω | ¬ ((renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))} +
      P {ω | ε ≤ (|C| / √(n : ℝ)) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun i ↦ (T i ω : ℝ))})
      atTop (𝓝 0) := by
    simpa using (tendsto_measure_not_renewalCountNat_le hindep hid hzero hint hμM).add
      (tendsto_mul_sqrt_inv_finset_sup'_inMeasure hid hp hLp C hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E_nonexp := {ω | ¬ Tendsto (fun k ↦ arrival T k ω) atTop atTop}
  let E_bad := {ω | ¬ ((renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))}
  let E_max := {ω | ε ≤ (|C| / √(n : ℝ)) *
    Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one (fun i ↦ (T i ω : ℝ))}
  have hsub : {ω | ∃ t ≤ M, ε ≤ |boundaryRemainder T C n ω t|} ⊆
      E_nonexp ∪ (E_bad ∪ E_max) := by
    rintro ω ⟨t, ht, hε_le⟩
    by_cases hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop
    · right
      by_cases hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ)
      · right
        have h1 := hε_le.trans (abs_boundaryRemainder_le_overshootMajorant hω C hn t.coe_nonneg)
        rw [overshootMajorant_eq_floorOvershootMajorant_comp_randomTimeChange C μ hn hgood ht,
          floorOvershootMajorant_def] at h1
        have hphi_le : (randomTimeChange T M μ n ω t : ℝ) ≤ 1 := by
          simp only [randomTimeChange_def, hgood, ↓reduceIte]
          rw [Real.coe_toNNReal _ (by positivity), div_le_one hn_pos]
          exact (Nat.cast_le.mpr (monotone_renewalCountNat T ω
            (mul_le_mul_of_nonneg_left ht (zero_le : (0 : ℝ≥0) ≤ _)))).trans hgood
        have hidx_le : ⌊(n : ℝ) * (randomTimeChange T M μ n ω t : ℝ)⌋₊ ≤ n :=
          Nat.floor_le_of_le (by nlinarith)
        have hidx_mem : ⌊(n : ℝ) * (randomTimeChange T M μ n ω t : ℝ)⌋₊ ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Finset.le_sup' (fun i ↦ (T i ω : ℝ)) hidx_mem
      · exact Or.inl hgood
    · exact Or.inl hω
  calc P {ω | ∃ t ≤ M, ε ≤ |boundaryRemainder T C n ω t|}
    _ ≤ P (E_nonexp ∪ (E_bad ∪ E_max)) := measure_mono hsub
    _ ≤ P E_nonexp + P (E_bad ∪ E_max) := measure_union_le _ _
    _ ≤ 0 + (P E_bad + P E_max) := by rw [hnonexp]; gcongr; exact measure_union_le _ _
    _ = P E_bad + P E_max := zero_add _

/-- **Uniform-in-probability vanishing of the odd pairing remainder `E_n` on `[0, K]`**
(`main.tex` lines 208–210): for any horizon `K : ℝ≥0` and `E[T_0^p] < ∞` (`p > 2`),
`sup_{t ≤ K} |E_n(t)| → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_sup_oddTermRemainder
    {T : ℕ → Ω → ℝ≥0} (hid : ∀ k, IdentDistrib (T k) (T 0) P P)
    {p : ℝ} (hp : 2 < p)
    (hLp : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ p) P)
    (C : ℝ) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ≤ K, ε ≤ |oddTermRemainder T C n ω t|})
      atTop (𝓝 0) := by
  let m : ℕ := ⌊(K : ℝ)⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : (K : ℝ) < (m : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmul_top : Tendsto (fun n : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_right n hm_pos)⟩
  have hbase := (tendsto_mul_sqrt_inv_finset_sup'_inMeasure hid hp hLp
    (|C| * √(m : ℝ)) hε).comp hmul_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine measure_mono fun ω ⟨t, ht, hε_le⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  rw [oddTermRemainder_def] at hε_le
  split_ifs at hε_le with hodd
  · rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (T _ ω).coe_nonneg] at hε_le
    have hfl_le : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n * m := by
      refine Nat.floor_le_of_le ?_
      rw [Nat.cast_mul]
      calc (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hn_pos.le
        _ ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_gt.le hn_pos.le
    have hidx_mem : ⌊(n : ℝ) * (t : ℝ)⌋₊ - 1 ∈ Finset.range (n * m + 1) :=
      Finset.mem_range.mpr (by omega)
    have hcoeff : |C| / √(n : ℝ) = |(|C| * √(m : ℝ))| / √((n * m : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ |C| * √(m : ℝ)), Nat.cast_mul,
        Real.sqrt_mul hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne']
    rw [hcoeff] at hε_le
    exact hε_le.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ (T i ω : ℝ)) hidx_mem) (by positivity))
  · simp at hε_le
    linarith

end RenewalLLNAndRemainder

end Papers.arxiv_2511_17281
