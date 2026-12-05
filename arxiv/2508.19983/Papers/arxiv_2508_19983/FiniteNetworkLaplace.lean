module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_19983.FiniteNetworkODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Response Probability and Finite-Network Laplace Transform System

This module formalizes the finite-$N$ response probability, loss of discrimination when $\mu = 0$,
complex and zero-frequency Laplace transforms on $\{\mathrm{Re}(z) > -\mu\}$, strict positivity at
$z = 0$, exact finite-$N$ Laplace algebraic system, and erratum counterexamples for Section 2.3 and
Section 6 of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.responseProbN`, `Papers.arxiv_2508_19983.responseProbN_nonneg`,
  `Papers.arxiv_2508_19983.responseProbN_le_one`,
  `Papers.arxiv_2508_19983.responseProbN_zero_mu`: response probability $p_{\mathrm{res}, N} \in
  [0, 1]$ for $\mu > 0$ and loss of discrimination ($p_{\mathrm{res}, N} \equiv 1$) when $\mu = 0$.
- `Papers.arxiv_2508_19983.laplaceS`, `Papers.arxiv_2508_19983.laplaceC`,
  `Papers.arxiv_2508_19983.laplaceM`, `Papers.arxiv_2508_19983.laplaceZeroS`,
  `Papers.arxiv_2508_19983.laplaceZeroC`, `Papers.arxiv_2508_19983.laplaceZeroM`: complex and
  zero-frequency Laplace transforms of the finite-$N$ ODE solution.
- `Papers.arxiv_2508_19983.laplaceZeroM_conservation`,
  `Papers.arxiv_2508_19983.laplaceZeroS_pos`, `Papers.arxiv_2508_19983.laplaceZeroC_pos`,
  `Papers.arxiv_2508_19983.laplaceZeroM_pos`: zero-frequency conservation
  $\mu \hat{M}(0) + \alpha e^\Delta \hat{n}_N(0) = 1$ and strict positivity of $\hat{n}_S(0),
  \hat{n}_k(0), \hat{M}(0)$ for $\alpha > 0, \mu > 0$.
- `Papers.arxiv_2508_19983.laplaceS_eq`, `Papers.arxiv_2508_19983.laplaceC_zero_eq`,
  `Papers.arxiv_2508_19983.laplaceC_succ_eq`, `Papers.arxiv_2508_19983.laplaceZeroS_eq`,
  `Papers.arxiv_2508_19983.laplaceZeroC_zero_eq`,
  `Papers.arxiv_2508_19983.laplaceZeroC_succ_eq`: exact complex and zero-frequency finite-$N$
  Laplace transform system.
- `Papers.arxiv_2508_19983.writtenLaplaceS_erratum`,
  `Papers.arxiv_2508_19983.writtenLaplaceC_succ_erratum`: counterexamples verifying the two
  coefficient discrepancies in `\eqref{Laplace eq}`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 2.1: response probability `\eqref{prob response}` (`responseProbN`).
- Section 2.3 (line 1077): loss of discrimination when $\mu = 0$ (`responseProbN_zero_mu`).
- Section 6: finite-$N$ Laplace system `\eqref{Laplace eq}` (`laplaceS_eq`,
  `laplaceC_zero_eq`, `laplaceC_succ_eq`) and zero-frequency conservation `\eqref{M}`
  (`laplaceZeroM_conservation`).

## Formalization Notes

In Section 6 (`\eqref{Laplace eq}`, lines 1718 and 1720 of `main.tex`), the free-ligand
coefficient is written $z + \frac{e^{-NE}-1}{1-e^{-E}} + \mu + e^\sigma = z - S_N(E) + \mu +
e^\sigma$ rather than $z + 1 + S_N(E) + \mu + e^\sigma = z + \frac{1 - e^{-(N+1)E}}{1 - e^{-E}}
+ \mu + e^\sigma$ (`writtenLaplaceS_erratum`), and $\Omega(z)$ in line 1720 omits the $+\mu$
degradation shift from `\eqref{ODEs}` (`writtenLaplaceC_succ_erratum`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2508_19983

/-! ### Response Probability and Laplace Transform System -/

section LaplaceTransform

/-- Total probability $p_{\mathrm{res}, N}(\sigma) = \alpha e^\Delta \int_0^\infty n_N(t)\,dt$
that a single ligand triggers a response in the $N$-step proofreading network. -/
@[expose] noncomputable def responseProbN (N : ℕ) (α E Δ σ μ : ℝ) : ℝ :=
  α * Real.exp Δ *
    ∫ t in Ioi (0 : ℝ), stateC (solN N α E Δ σ μ t) ⟨N, Nat.lt_succ_self N⟩

/-- Defining equality for `responseProbN`. -/
theorem responseProbN_def (N : ℕ) (α E Δ σ μ : ℝ) :
    responseProbN N α E Δ σ μ =
      α * Real.exp Δ *
        ∫ t in Ioi (0 : ℝ), stateC (solN N α E Δ σ μ t) ⟨N, Nat.lt_succ_self N⟩ := rfl

private lemma integrableOn_exp_mul_coord_solN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) (i : Option (Fin (N + 1))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t i : ℂ))
      (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t i : ℂ)) (Ici 0) :=
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ici 0)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((EuclideanSpace.proj i).continuous.comp_continuousOn (continuousOn_solN N α E Δ σ μ)))
  refine (integrableOn_exp_mul_Ioi (by linarith : (-(z.re + μ) : ℝ) < 0) 0).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hi_le := (PiLp.norm_apply_le (solN N α E Δ σ μ t) i).trans
    (norm_solN_le_exp hα E Δ σ μ ht.le)
  calc
    ‖Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t i : ℂ)‖
    _ = Real.exp (-z.re * t) * |solN N α E Δ σ μ t i| := by
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
    _ ≤ Real.exp (-z.re * t) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_left hi_le (Real.exp_pos _).le
    _ = Real.exp (-(z.re + μ) * t) := by rw [← Real.exp_add]; congr 1; ring

private lemma integrableOn_real_coord_solN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (i : Option (Fin (N + 1))) :
    IntegrableOn (fun t : ℝ ↦ solN N α E Δ σ μ t i) (Ioi (0 : ℝ)) := by
  have hc := integrableOn_exp_mul_coord_solN hα E Δ σ μ (by simp [hμ] : -μ < (0 : ℂ).re) i
  exact hc.re.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi

/-- Integrability of $n_S$ on $(0, \infty)$ for $\alpha \ge 0, \mu > 0$. -/
theorem integrableOn_stateS_solN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ stateS (solN N α E Δ σ μ t)) (Ioi (0 : ℝ)) :=
  integrableOn_real_coord_solN hα E Δ σ hμ none

/-- Integrability of $n_k$ on $(0, \infty)$ for $\alpha \ge 0, \mu > 0$. -/
theorem integrableOn_stateC_solN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (N + 1)) :
    IntegrableOn (fun t : ℝ ↦ stateC (solN N α E Δ σ μ t) k) (Ioi (0 : ℝ)) :=
  integrableOn_real_coord_solN hα E Δ σ hμ (some k)

/-- Integrability of total mass $M$ on $(0, \infty)$ for $\alpha \ge 0, \mu > 0$. -/
theorem integrableOn_totalMassN_solN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ totalMassN (solN N α E Δ σ μ t)) (Ioi (0 : ℝ)) := by
  simp_rw [totalMassN_def]
  exact (integrableOn_stateS_solN hα E Δ σ hμ).add
    (integrable_finsetSum Finset.univ
      fun k _ ↦ (integrableOn_stateC_solN hα E Δ σ hμ k).integrable)

/-- Nonnegativity of response probability $0 \le p_{\mathrm{res}, N}(\sigma)$ for $\alpha \ge 0$. -/
theorem responseProbN_nonneg {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ) :
    0 ≤ responseProbN N α E Δ σ μ :=
  mul_nonneg (mul_nonneg hα (Real.exp_pos Δ).le)
    (setIntegral_nonneg measurableSet_Ioi fun _ (ht : 0 < _) ↦
      stateC_solN_nonneg hα E Δ σ μ _ ht.le)

/-- Upper bound $p_{\mathrm{res}, N}(\sigma) \le 1$ for $\alpha \ge 0, \mu > 0$. -/
theorem responseProbN_le_one {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    responseProbN N α E Δ σ μ ≤ 1 := by
  rw [responseProbN_def]
  have htend := (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_stateC_solN hα E Δ σ hμ ⟨N, Nat.lt_succ_self N⟩) tendsto_id).const_mul
    (α * Real.exp Δ)
  refine le_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun T (hT : 0 ≤ T) ↦ ?_)
  have hcons := probConservationN N α E Δ σ μ hT
  have hm_int : 0 ≤ ∫ s in (0 : ℝ)..T, totalMassN (solN N α E Δ σ μ s) :=
    intervalIntegral.integral_nonneg hT fun s hs ↦ totalMassN_solN_nonneg (N := N) hα E Δ σ μ hs.1
  have hm : 0 ≤ totalMassN (solN N α E Δ σ μ T) :=
    totalMassN_solN_nonneg (N := N) hα E Δ σ μ hT
  have hmu := mul_nonneg hμ.le hm_int
  change α * Real.exp Δ * (∫ s in (0 : ℝ)..T,
    stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩) ≤ 1
  linarith

private lemma tendsto_sum_fin {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i : ι, f i t) atTop (𝓝 (∑ i : ι, a i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

private lemma intervalIntegral_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨h1.add h2.1, (intervalIntegral.integral_add h1 h2.1).trans (congrArg _ h2.2)⟩

private lemma lip_step_bound {L ε d : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hd : d ≤ min 1 (ε / (2 * (L + 1)))) :
    L * d ≤ ε / 2 := by
  have h1 : d ≤ ε / (2 * (L + 1)) := hd.trans (min_le_right _ _)
  calc
    L * d
    _ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL
    _ ≤ (L + 1) * (ε / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by positivity))
    _ = ε / 2 := by field_simp

private lemma stateC_kineticFieldN_succ_bound {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {x : StateN N} (hx : x ∈ ODE.nonnegOrthant (Option (Fin (N + 1))))
    {k : ℕ} (hk0 : 0 < k) (hkN : k < N + 1) :
    α * Real.exp Δ * stateC x ⟨k - 1, by omega⟩ ≤
      stateC (kineticFieldN N α E Δ σ μ x) ⟨k, hkN⟩ +
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ + μ) * stateC x ⟨k, hkN⟩ := by
  rw [stateC_kineticFieldN]; simp only [hk0, ↓reduceDIte]
  have h1 : 0 ≤ stateS x * Real.exp (-(k : ℝ) * E) := mul_nonneg (hx none) (Real.exp_pos _).le
  have h2 : 0 ≤ (if hkN' : k < N then
      α * Real.exp E * stateC x ⟨k + 1, by omega⟩ else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg hα (Real.exp_pos E).le) (hx (some _))
    · exact le_rfl
  linarith

private lemma tendsto_zero_of_nonneg_lipschitz_bounded_integral {f : ℝ → ℝ} {L B : ℝ}
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_lip : ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ L * |t - s|)
    (hf_int : ∀ T ≥ 0, (∫ s in (0 : ℝ)..T, f s) ≤ B)
    (hf_cont : ContinuousOn f (Ici 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hL : 0 ≤ L := by
    have := hf_lip 0 le_rfl 1 zero_le_one
    simp only [sub_zero, abs_one, mul_one] at this; exact (abs_nonneg _).trans this
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  let F : ℝ → ℝ := fun T ↦ ∫ s in (0 : ℝ)..T, f s
  have hF_mono : MonotoneOn F (Ici 0) := by
    intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    have hint : IntervalIntegrable f volume 0 b :=
      (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by rw [uIcc_of_le ha, uIcc_of_le hb]; exact Icc_subset_Icc_right hab))
      (hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc_left ha))
    have hpos : 0 ≤ ∫ s in a..b, f s :=
      intervalIntegral.integral_nonneg hab fun s hs ↦ hf_nonneg s (ha.trans hs.1)
    dsimp [F]; linarith
  have hF_tendsto : Tendsto F atTop (𝓝 (sSup (range fun T ↦ F (max T 0)))) := by
    refine (tendsto_atTop_ciSup
      (fun a b hab ↦ hF_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab))
      ⟨B, fun _ ⟨T, hT⟩ ↦ hT ▸ hf_int (max T 0) (le_max_right T 0)⟩).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; simp [max_eq_left hT]
  obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hF_tendsto.cauchySeq) (δ * ε / 2) (by positivity)
  refine ⟨max N₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right N₀ 0).trans ht
  have htN : N₀ ≤ t := (le_max_left N₀ 0).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg t ht0)]
  by_contra! hge
  have htd : t ≤ t + δ := le_add_of_nonneg_right hδ_pos.le
  have h0d : 0 ≤ t + δ := ht0.trans htd
  have hint : IntervalIntegrable f volume 0 (t + δ) :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc h0d
  have h2 := hint.mono_set (by rw [uIcc_of_le htd, uIcc_of_le h0d]; exact Icc_subset_Icc_left ht0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le h0d]; exact Icc_subset_Icc_right htd)) h2
  have hsub_le : δ * (ε / 2) ≤ F (t + δ) - F t := by
    have heq : F (t + δ) - F t = ∫ s in t..(t + δ), f s := by dsimp [F]; linarith
    have hconst : (∫ _ in t..(t + δ), (ε / 2 : ℝ)) = δ * (ε / 2) := by simp; ring
    rw [heq, ← hconst]
    refine intervalIntegral.integral_mono_on htd intervalIntegrable_const h2 fun s hs ↦ ?_
    have hdiff := hf_lip t ht0 s (ht0.trans hs.1)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hdiff
    have hLδ := lip_step_bound hL hε (by linarith [hs.2] : s - t ≤ δ)
    linarith [(abs_sub_le_iff.mp hdiff).2]
  have hdist := hN₀ (t + δ) (by linarith) t htN
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono ht0 h0d htd))] at hdist
  have hmul : δ * ε / 2 = δ * (ε / 2) := by ring
  linarith

private lemma tendsto_deriv_zero_of_tendsto_zero_lipschitz {g g' : ℝ → ℝ} {L : ℝ}
    (hg_tendsto : Tendsto g atTop (𝓝 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg'_lip : ∀ s > 0, ∀ t > 0, |g' t - g' s| ≤ L * |t - s|) :
    Tendsto g' atTop (𝓝 0) := by
  have hL : 0 ≤ L := by
    have := hg'_lip 1 zero_lt_one 2 (by norm_num)
    have h21 : |(2 : ℝ) - 1| = 1 := by norm_num
    rw [h21, mul_one] at this; exact (abs_nonneg _).trans this
  rw [Metric.tendsto_atTop] at hg_tendsto ⊢
  intro ε hε
  let h : ℝ := min 1 (ε / (2 * (L + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := hg_tendsto (h * ε / 4) (by positivity)
  refine ⟨max N₀ 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right N₀ 1).trans ht)
  have htN : N₀ ≤ t := (le_max_left N₀ 1).trans ht
  have hth : t < t + h := lt_add_of_pos_right t hh_pos
  have hdiff : DifferentiableOn ℝ g (Icc t (t + h)) :=
    fun s hs ↦ (hg_deriv s (ht_pos.trans_le hs.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hth hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  have hc_pos : 0 < c := ht_pos.trans hc.1
  rw [(hg_deriv c hc_pos).deriv] at hslope
  have hlip := hg'_lip t ht_pos c hc_pos
  rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le)] at hlip
  have hLh := lip_step_bound hL hε (by linarith [hc.2] : c - t ≤ h)
  have hg1 : |g (t + h)| < h * ε / 4 := by simpa [Real.dist_eq] using hN₀ (t + h) (by linarith)
  have hg2 : |g t| < h * ε / 4 := by simpa [Real.dist_eq] using hN₀ t htN
  have hg'_bound : |g' c| < ε / 2 := by
    have hsub : t + h - t = h := by ring
    rw [hsub] at hslope
    rw [hslope, abs_div, abs_of_pos hh_pos, div_lt_iff₀ hh_pos]
    calc
      |g (t + h) - g t|
      _ ≤ |g (t + h)| + |g t| := abs_sub _ _
      _ < h * ε / 4 + h * ε / 4 := add_lt_add hg1 hg2
      _ = (ε / 2) * h := by ring
  rw [Real.dist_eq, sub_zero]
  calc
    |g' t|
    _ ≤ |g' t - g' c| + |g' c| := by
        simpa [sub_add_cancel] using abs_add_le (g' t - g' c) (g' c)
    _ < ε / 2 + ε / 2 :=
        add_lt_add_of_le_of_lt ((abs_sub_comm _ _).trans_le (hlip.trans hLh)) hg'_bound
    _ = ε := add_halves ε

private lemma solN_zero_mu_lipschitz (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ) :
    ∃ L : ℝ,
      (∀ (i : Option (Fin (N + 1))) (s : ℝ), 0 ≤ s → ∀ t ≥ 0,
        |solN N α E Δ σ 0 t i - solN N α E Δ σ 0 s i| ≤ L * |t - s|) ∧
      (∀ (i : Option (Fin (N + 1))) (s : ℝ), 0 < s → ∀ t > 0,
        |kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t) i -
          kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 s) i| ≤ L ^ 2 * |t - s|) := by
  let K := kineticFieldN N α E Δ σ 0
  let x := solN N α E Δ σ 0
  have hx_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ‖x t - x s‖ ≤ ‖K‖ * |t - s| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    have hnorm : ∀ r ∈ Icc s t, ‖K (x r)‖ ≤ ‖K‖ := fun r hr ↦
      (K.le_opNorm (x r)).trans (mul_le_of_le_one_right (norm_nonneg K)
        (by simpa using norm_solN_le_exp hα E Δ σ 0 (hs.trans (mem_Icc.mp hr).1)))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hasDerivWithinAt_solN N α E Δ σ 0 (hs.trans (mem_Icc.mp hr).1)).mono
        (fun u hu ↦ hs.trans (mem_Icc.mp hu).1))
      hnorm (convex_Icc s t) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hmvt
  refine ⟨‖K‖, fun i s hs t ht ↦ (PiLp.norm_apply_le (x t - x s) i).trans (hx_lip s hs t ht),
    fun i s hs t ht ↦ ?_⟩
  have hsub : K (x t) - K (x s) = K (x t - x s) := (K.map_sub (x t) (x s)).symm
  calc
    |(K (x t)) i - (K (x s)) i|
    _ = ‖(K (x t - x s)) i‖ := by rw [← PiLp.sub_apply, hsub, Real.norm_eq_abs]
    _ ≤ ‖K (x t - x s)‖ := PiLp.norm_apply_le (K (x t - x s)) i
    _ ≤ ‖K‖ * ‖x t - x s‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖K‖ * |t - s|) := mul_le_mul_of_nonneg_left (hx_lip s hs.le t ht.le) (norm_nonneg K)
    _ = ‖K‖ ^ 2 * |t - s| := by ring

private lemma tendsto_deriv_stateC_zero_mu {N : ℕ} (α E Δ σ L : ℝ) (k : Fin (N + 1))
    (hcur : Tendsto (fun t ↦ stateC (solN N α E Δ σ 0 t) k) atTop (𝓝 0))
    (hlip : ∀ s > 0, ∀ t > 0,
      |kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t) (some k) -
        kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 s) (some k)| ≤ L * |t - s|) :
    Tendsto (fun t ↦ stateC (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t)) k) atTop (𝓝 0) := by
  refine tendsto_deriv_zero_of_tendsto_zero_lipschitz hcur (fun t ht ↦ ?_) hlip
  change HasDerivAt (EuclideanSpace.proj (some k) ∘ solN N α E Δ σ 0)
    (EuclideanSpace.proj (some k) (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t))) t
  exact (EuclideanSpace.proj (some k)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_solN N α E Δ σ 0 ht)

private lemma tendsto_stateC_zero_mu (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    ∀ m : ℕ, m ≤ N →
      Tendsto (fun t ↦ stateC (solN N α E Δ σ 0 t) ⟨N - m, by omega⟩) atTop (𝓝 0) := by
  obtain ⟨L, hcoord_lip, hderiv_lip⟩ := solN_zero_mu_lipschitz N hα.le E Δ σ
  intro m
  induction m with
  | zero =>
    intro _
    let kN : Fin (N + 1) := ⟨N - 0, by omega⟩
    have hnN_bdd : ∀ T ≥ 0,
        (∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ 0 s) kN) ≤ (α * Real.exp Δ)⁻¹ := by
      intro T hT
      have hcons := probConservationN N α E Δ σ 0 hT
      rw [zero_mul, zero_add] at hcons
      have hm : 0 ≤ totalMassN (solN N α E Δ σ 0 T) :=
        totalMassN_solN_nonneg (N := N) hα.le E Δ σ 0 hT
      have hpos : 0 < α * Real.exp Δ := mul_pos hα (Real.exp_pos Δ)
      have hlast : kN = ⟨N, Nat.lt_succ_self N⟩ := rfl
      rw [hlast]; nlinarith [mul_inv_cancel₀ hpos.ne']
    exact tendsto_zero_of_nonneg_lipschitz_bounded_integral
      (fun t ht ↦ stateC_solN_nonneg hα.le E Δ σ 0 kN ht)
      (hcoord_lip (some kN)) hnN_bdd
      ((EuclideanSpace.proj (some kN)).continuous.comp_continuousOn (continuousOn_solN N α E Δ σ 0))
  | succ m ih =>
    intro hmN
    have hcur := ih (by omega)
    have hcur_d := tendsto_deriv_stateC_zero_mu α E Δ σ (L ^ 2) ⟨N - m, by omega⟩ hcur
      (hderiv_lip (some ⟨N - m, by omega⟩))
    have hpos : 0 < α * Real.exp Δ := mul_pos hα (Real.exp_pos Δ)
    have hprev_le : ∀ t ≥ 0, stateC (solN N α E Δ σ 0 t) ⟨N - (m + 1), by omega⟩ ≤
        (α * Real.exp Δ)⁻¹ *
          (stateC (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t)) ⟨N - m, by omega⟩ +
            (Real.exp σ + α * Real.exp E + α * Real.exp Δ) *
              stateC (solN N α E Δ σ 0 t) ⟨N - m, by omega⟩) := by
      intro t ht
      have hineq := stateC_kineticFieldN_succ_bound hα.le E Δ σ 0
        (solN_mem_nonnegOrthant hα.le E Δ σ 0 ht) (by omega : 0 < N - m) (by omega : N - m < N + 1)
      have hidx : (⟨(N - m) - 1, by omega⟩ : Fin (N + 1)) = ⟨N - (m + 1), by omega⟩ := by
        ext; simp; omega
      rw [hidx, add_zero] at hineq
      rw [← inv_mul_cancel_left₀ hpos.ne'
        (stateC (solN N α E Δ σ 0 t) ⟨N - (m + 1), by omega⟩)]
      exact mul_le_mul_of_nonneg_left hineq (inv_pos.mpr hpos).le
    have hupper : Tendsto (fun t ↦ (α * Real.exp Δ)⁻¹ *
        (stateC (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t)) ⟨N - m, by omega⟩ +
          (Real.exp σ + α * Real.exp E + α * Real.exp Δ) *
            stateC (solN N α E Δ σ 0 t) ⟨N - m, by omega⟩)) atTop (𝓝 0) := by
      simpa using (hcur_d.add (hcur.const_mul _)).const_mul (α * Real.exp Δ)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        stateC_solN_nonneg hα.le E Δ σ 0 ⟨N - (m + 1), by omega⟩ ht)
      (eventually_ge_atTop (0 : ℝ) |>.mono hprev_le)

/-- Loss of discrimination when degradation vanishes ($\mu = 0$): for every $N \ge 0$ and
every $\sigma \in \mathbb{R}$, $p_{\mathrm{res}, N}(\sigma) = 1$ whenever $\alpha > 0$. -/
theorem responseProbN_zero_mu (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    responseProbN N α E Δ σ 0 = 1 := by
  obtain ⟨L, _, hderiv_lip⟩ := solN_zero_mu_lipschitz N hα.le E Δ σ
  let lastIdx : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hC0 : Tendsto (fun t ↦ stateC (solN N α E Δ σ 0 t) ⟨0, Nat.succ_pos N⟩) atTop (𝓝 0) := by
    have hidx : (⟨N - N, by omega⟩ : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ := by ext; simp
    simpa [hidx] using tendsto_stateC_zero_mu N hα E Δ σ N le_rfl
  have hC0_d := tendsto_deriv_stateC_zero_mu α E Δ σ (L ^ 2) ⟨0, Nat.succ_pos N⟩ hC0
    (hderiv_lip (some ⟨0, Nat.succ_pos N⟩))
  have hS : Tendsto (fun t ↦ stateS (solN N α E Δ σ 0 t)) atTop (𝓝 0) := by
    have hle : ∀ t ≥ 0, stateS (solN N α E Δ σ 0 t) ≤
        stateC (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t)) ⟨0, Nat.succ_pos N⟩ +
          (Real.exp σ + α * Real.exp Δ) *
            stateC (solN N α E Δ σ 0 t) ⟨0, Nat.succ_pos N⟩ := by
      intro t ht
      have hK := stateC_kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t) ⟨0, Nat.succ_pos N⟩
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, lt_self_iff_false,
        ↓reduceDIte, zero_add] at hK
      have h2 : 0 ≤ (if hN : 0 < N then
          α * Real.exp E * stateC (solN N α E Δ σ 0 t) ⟨0 + 1, by omega⟩ else 0) := by
        split_ifs
        · exact mul_nonneg (mul_nonneg hα.le (Real.exp_pos E).le)
            (stateC_solN_nonneg hα.le E Δ σ 0 _ ht)
        · exact le_rfl
      linarith
    have hupper : Tendsto (fun t ↦
        stateC (kineticFieldN N α E Δ σ 0 (solN N α E Δ σ 0 t)) ⟨0, Nat.succ_pos N⟩ +
          (Real.exp σ + α * Real.exp Δ) *
            stateC (solN N α E Δ σ 0 t) ⟨0, Nat.succ_pos N⟩) atTop (𝓝 0) := by
      simpa using hC0_d.add (hC0.const_mul _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ stateS_solN_nonneg hα.le E Δ σ 0 ht)
      (eventually_ge_atTop (0 : ℝ) |>.mono hle)
  have hCall : ∀ k : Fin (N + 1), Tendsto (fun t ↦ stateC (solN N α E Δ σ 0 t) k) atTop (𝓝 0) := by
    intro k
    have hidx : (⟨N - (N - k.1), by omega⟩ : Fin (N + 1)) = k := by ext; dsimp; omega
    simpa [hidx] using tendsto_stateC_zero_mu N hα E Δ σ (N - k.1) (Nat.sub_le N k.1)
  have hM : Tendsto (fun t ↦ totalMassN (solN N α E Δ σ 0 t)) atTop (𝓝 0) := by
    simp_rw [totalMassN_def]
    simpa using hS.add (tendsto_sum_fin (fun k t ↦ stateC (solN N α E Δ σ 0 t) k)
      (fun _ ↦ 0) hCall)
  have hint1 : Tendsto (fun T : ℝ ↦ α * Real.exp Δ *
      ∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ 0 s) lastIdx) atTop (𝓝 1) := by
    have heq : (fun T : ℝ ↦ α * Real.exp Δ *
        ∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ 0 s) lastIdx) =ᶠ[atTop]
        (fun T : ℝ ↦ 1 - totalMassN (solN N α E Δ σ 0 T)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hcons := probConservationN N α E Δ σ 0 hT
      rw [zero_mul, zero_add] at hcons; linarith
    exact (by simpa using tendsto_const_nhds.sub hM :
      Tendsto (fun T : ℝ ↦ 1 - totalMassN (solN N α E Δ σ 0 T)) atTop (𝓝 1)).congr' heq.symm
  have hint_ioi : IntegrableOn (fun t : ℝ ↦ stateC (solN N α E Δ σ 0 t) lastIdx)
      (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((α * Real.exp Δ)⁻¹) 0
      (fun n : ℕ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        ((((EuclideanSpace.proj (some lastIdx)).continuous.comp_continuousOn
          (continuousOn_solN N α E Δ σ 0)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          (Nat.cast_nonneg n)))
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n : ℕ ↦ ?_)
    have habs : (∫ s in (0 : ℝ)..(n : ℝ), ‖stateC (solN N α E Δ σ 0 s) lastIdx‖) =
        ∫ s in (0 : ℝ)..(n : ℝ), stateC (solN N α E Δ σ 0 s) lastIdx := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (Nat.cast_nonneg n)] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (stateC_solN_nonneg hα.le E Δ σ 0 lastIdx hs.1)]
    rw [habs]
    have hcons := probConservationN N α E Δ σ 0 (Nat.cast_nonneg n)
    rw [zero_mul, zero_add] at hcons
    have hm : 0 ≤ totalMassN (solN N α E Δ σ 0 (n : ℝ)) :=
      totalMassN_solN_nonneg (N := N) hα.le E Δ σ 0 (Nat.cast_nonneg n)
    have hpos : 0 < α * Real.exp Δ := mul_pos hα (Real.exp_pos Δ)
    nlinarith [mul_inv_cancel₀ hpos.ne']
  exact tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_id).const_mul (α * Real.exp Δ))
    hint1

/-- Complex Laplace transform $\hat{n}_S(z) = \int_0^\infty e^{-zt} n_S(t)\,dt$ of the free
ligand concentration. -/
@[expose] noncomputable def laplaceS (N : ℕ) (α E Δ σ μ : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ)

/-- Defining equality for `laplaceS`. -/
theorem laplaceS_def (N : ℕ) (α E Δ σ μ : ℝ) (z : ℂ) :
    laplaceS N α E Δ σ μ z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ) := rfl

/-- Complex Laplace transform $\hat{n}_k(z) = \int_0^\infty e^{-zt} n_k(t)\,dt$ of the $k$-th
complex concentration ($0 \le k \le N$). -/
@[expose] noncomputable def laplaceC (N : ℕ) (α E Δ σ μ : ℝ) (k : Fin (N + 1)) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ)

/-- Defining equality for `laplaceC`. -/
theorem laplaceC_def (N : ℕ) (α E Δ σ μ : ℝ) (k : Fin (N + 1)) (z : ℂ) :
    laplaceC N α E Δ σ μ k z =
      ∫ t in Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ) := rfl

/-- Complex Laplace transform $\hat{M}(z) = \hat{n}_S(z) + \sum_{k=0}^N \hat{n}_k(z)$ of the
total ligand mass. -/
@[expose] noncomputable def laplaceM (N : ℕ) (α E Δ σ μ : ℝ) (z : ℂ) : ℂ :=
  laplaceS N α E Δ σ μ z + ∑ k : Fin (N + 1), laplaceC N α E Δ σ μ k z

/-- Defining equality for `laplaceM`. -/
theorem laplaceM_def (N : ℕ) (α E Δ σ μ : ℝ) (z : ℂ) :
    laplaceM N α E Δ σ μ z =
      laplaceS N α E Δ σ μ z + ∑ k : Fin (N + 1), laplaceC N α E Δ σ μ k z := rfl

/-- Zero-frequency real Laplace transform $\hat{n}_S(0) = \int_0^\infty n_S(t)\,dt$. -/
@[expose] noncomputable def laplaceZeroS (N : ℕ) (α E Δ σ μ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), stateS (solN N α E Δ σ μ t)

/-- Defining equality for `laplaceZeroS`. -/
theorem laplaceZeroS_def (N : ℕ) (α E Δ σ μ : ℝ) :
    laplaceZeroS N α E Δ σ μ = ∫ t in Ioi (0 : ℝ), stateS (solN N α E Δ σ μ t) := rfl

/-- Zero-frequency real Laplace transform $\hat{n}_k(0) = \int_0^\infty n_k(t)\,dt$ for
$0 \le k \le N$. -/
@[expose] noncomputable def laplaceZeroC (N : ℕ) (α E Δ σ μ : ℝ) (k : Fin (N + 1)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), stateC (solN N α E Δ σ μ t) k

/-- Defining equality for `laplaceZeroC`. -/
theorem laplaceZeroC_def (N : ℕ) (α E Δ σ μ : ℝ) (k : Fin (N + 1)) :
    laplaceZeroC N α E Δ σ μ k = ∫ t in Ioi (0 : ℝ), stateC (solN N α E Δ σ μ t) k := rfl

/-- Zero-frequency real Laplace transform
$\hat{M}(0) = \hat{n}_S(0) + \sum_{k=0}^N \hat{n}_k(0)$. -/
@[expose] noncomputable def laplaceZeroM (N : ℕ) (α E Δ σ μ : ℝ) : ℝ :=
  laplaceZeroS N α E Δ σ μ + ∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k

/-- Defining equality for `laplaceZeroM`. -/
theorem laplaceZeroM_def (N : ℕ) (α E Δ σ μ : ℝ) :
    laplaceZeroM N α E Δ σ μ =
      laplaceZeroS N α E Δ σ μ + ∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k := rfl

@[simp]
theorem ofReal_laplaceZeroS (N : ℕ) (α E Δ σ μ : ℝ) :
    (laplaceZeroS N α E Δ σ μ : ℂ) = laplaceS N α E Δ σ μ 0 := by
  rw [laplaceZeroS_def, laplaceS_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  exact integral_ofReal.symm

@[simp]
theorem ofReal_laplaceZeroC (N : ℕ) (α E Δ σ μ : ℝ) (k : Fin (N + 1)) :
    (laplaceZeroC N α E Δ σ μ k : ℂ) = laplaceC N α E Δ σ μ k 0 := by
  rw [laplaceZeroC_def, laplaceC_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  exact integral_ofReal.symm

@[simp]
theorem ofReal_laplaceZeroM (N : ℕ) (α E Δ σ μ : ℝ) :
    (laplaceZeroM N α E Δ σ μ : ℂ) = laplaceM N α E Δ σ μ 0 := by
  rw [laplaceZeroM_def, laplaceM_def, Complex.ofReal_add, Complex.ofReal_sum]; simp

/-- Relation $p_{\mathrm{res}, N}(\sigma) = \alpha e^\Delta \hat{n}_N(0)$. -/
theorem responseProbN_eq_mul_laplaceZeroC (N : ℕ) (α E Δ σ μ : ℝ) :
    responseProbN N α E Δ σ μ =
      α * Real.exp Δ * laplaceZeroC N α E Δ σ μ ⟨N, Nat.lt_succ_self N⟩ := rfl

/-- Zero-frequency mass conservation identity $\mu \hat{M}(0) + \alpha e^\Delta \hat{n}_N(0) = 1$
for $\alpha \ge 0, \mu > 0$. -/
theorem laplaceZeroM_conservation (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    μ * laplaceZeroM N α E Δ σ μ +
      α * Real.exp Δ * laplaceZeroC N α E Δ σ μ ⟨N, Nat.lt_succ_self N⟩ = 1 := by
  have h1 : Tendsto (fun T : ℝ ↦ μ * ∫ s in (0 : ℝ)..T, stateS (solN N α E Δ σ μ s))
      atTop (𝓝 (μ * laplaceZeroS N α E Δ σ μ)) :=
    (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_stateS_solN hα E Δ σ hμ) tendsto_id).const_mul μ
  have h2 : Tendsto
      (fun T : ℝ ↦ μ * ∑ k : Fin (N + 1), (∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ μ s) k))
      atTop (𝓝 (μ * ∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k)) :=
    (tendsto_sum_fin (fun k T ↦ ∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ μ s) k)
      (fun k ↦ laplaceZeroC N α E Δ σ μ k)
      (fun k ↦ intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_stateC_solN hα E Δ σ hμ k) tendsto_id)).const_mul μ
  have h3 : Tendsto
      (fun T : ℝ ↦ α * Real.exp Δ *
        ∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩)
      atTop (𝓝 (α * Real.exp Δ * laplaceZeroC N α E Δ σ μ ⟨N, Nat.lt_succ_self N⟩)) :=
    (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_stateC_solN hα E Δ σ hμ ⟨N, Nat.lt_succ_self N⟩) tendsto_id).const_mul
      (α * Real.exp Δ)
  have h4 : Tendsto (fun T : ℝ ↦ totalMassN (solN N α E Δ σ μ T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ totalMassN_solN_nonneg hα E Δ σ μ hT)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ totalMassN_solN_le_exp hα E Δ σ μ hT)
  have heq : (fun T : ℝ ↦ μ * (∫ s in (0 : ℝ)..T, stateS (solN N α E Δ σ μ s)) +
      μ * ∑ k : Fin (N + 1), (∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ μ s) k) +
      α * Real.exp Δ * (∫ s in (0 : ℝ)..T,
        stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩) +
      totalMassN (solN N α E Δ σ μ T)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hcons := probConservationN N α E Δ σ μ hT
    have hint_S : IntervalIntegrable (fun s ↦ stateS (solN N α E Δ σ μ s)) volume 0 T :=
      ((EuclideanSpace.proj none).continuous.comp_continuousOn
        ((continuousOn_solN N α E Δ σ μ).mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
    have hint_C : ∀ k : Fin (N + 1),
        IntervalIntegrable (fun s ↦ stateC (solN N α E Δ σ μ s) k) volume 0 T := fun k ↦
      ((EuclideanSpace.proj (some k)).continuous.comp_continuousOn
        ((continuousOn_solN N α E Δ σ μ).mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
    have hsum := intervalIntegral_sum_fin Finset.univ (fun k s ↦ stateC (solN N α E Δ σ μ s) k)
      fun k _ ↦ hint_C k
    have hint_add : (∫ s in (0 : ℝ)..T, stateS (solN N α E Δ σ μ s) +
        ∑ k : Fin (N + 1), stateC (solN N α E Δ σ μ s) k) =
        (∫ s in (0 : ℝ)..T, stateS (solN N α E Δ σ μ s)) +
        ∫ s in (0 : ℝ)..T, ∑ k : Fin (N + 1), stateC (solN N α E Δ σ μ s) k :=
      intervalIntegral.integral_add hint_S hsum.1
    have hm_split : (∫ s in (0 : ℝ)..T, totalMassN (solN N α E Δ σ μ s)) =
        (∫ s in (0 : ℝ)..T, stateS (solN N α E Δ σ μ s)) +
        ∑ k : Fin (N + 1), (∫ s in (0 : ℝ)..T, stateC (solN N α E Δ σ μ s) k) := by
      simp_rw [totalMassN_def]; rw [hint_add, hsum.2]
    rw [hm_split] at hcons; linarith
  have hlim := tendsto_nhds_unique (((h1.add h2).add h3).add h4)
    (tendsto_const_nhds.congr' heq.symm)
  rw [laplaceZeroM_def]; linarith

private lemma eq_zero_on_Ici_of_integral_Ioi_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioi 0))
    (hf_zero : ∫ t in Ioi (0 : ℝ), f t = 0) :
    ∀ t ≥ 0, f t = 0 := by
  have hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hf_nonneg t ht.le) hf_int).mp
      hf_zero
  intro t ht
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hf_cont t ht)) |f t| (abs_pos.mpr hne)
  let a : ℝ := max (0 : ℝ) (t - δ / 2)
  let b : ℝ := t + δ / 2
  have hab : a < b := by
    dsimp [a, b]
    rcases le_total 0 (t - δ / 2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ (le_max_left (0 : ℝ) (t - δ / 2)).trans_lt hs.1
  have hpos_meas : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hex : ∃ s ∈ Ioo a b, f s = 0 := by
    by_contra! hne_all
    have hsub_null : Ioo a b ⊆ {s | ¬ (s ∈ Ioi (0 : ℝ) → f s = 0)} :=
      fun s hs h ↦ hne_all s hs (h (hsub hs))
    exact hpos_meas.ne'
      (measure_mono_null hsub_null (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae)))
  obtain ⟨s, hs_mem, hs_zero⟩ := hex
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : t - δ / 2 ≤ s := le_trans (le_max_right 0 (t - δ / 2)) hs_mem.1.le
    have h2 : s ≤ t + δ / 2 := hs_mem.2.le
    constructor <;> linarith
  have hlt := hδ (hsub hs_mem).le hs_dist
  rw [hs_zero, Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

private lemma kineticFieldN_stateC_eq_zero_of_zero {N : ℕ} {α : ℝ}
    (E Δ σ μ : ℝ) (k : Fin (N + 1)) (hzero : ∀ t ≥ 0, stateC (solN N α E Δ σ μ t) k = 0)
    {s : ℝ} (hs : 0 < s) :
    stateC (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ s)) k = 0 := by
  have hds0 : HasDerivAt (fun r ↦ stateC (solN N α E Δ σ μ r) k) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun r (hr : 0 < r) ↦ hzero r hr.le)
  have hds1 : HasDerivAt (fun r ↦ stateC (solN N α E Δ σ μ r) k)
      (stateC (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ s)) k) s := by
    change HasDerivAt (EuclideanSpace.proj (some k) ∘ solN N α E Δ σ μ)
      (EuclideanSpace.proj (some k) (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ s))) s
    exact (EuclideanSpace.proj (some k)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_solN N α E Δ σ μ hs)
  exact (hds0.unique hds1).symm

private lemma laplaceZeroC_pos_of_imp {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (N + 1))
    (himp : (∀ t ≥ 0, stateC (solN N α E Δ σ μ t) k = 0) → False) :
    0 < laplaceZeroC N α E Δ σ μ k :=
  lt_of_le_of_ne
    (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ stateC_solN_nonneg hα E Δ σ μ k ht.le)
    (fun h0 ↦ himp (eq_zero_on_Ici_of_integral_Ioi_eq_zero
      ((EuclideanSpace.proj (some k)).continuous.comp_continuousOn (continuousOn_solN N α E Δ σ μ))
      (fun _ ht ↦ stateC_solN_nonneg hα E Δ σ μ k ht)
      (integrableOn_stateC_solN hα E Δ σ hμ k) h0.symm))

/-- Strict positivity $\hat{n}_S(0) > 0$ for $\alpha > 0, \mu > 0$. -/
theorem laplaceZeroS_pos (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    0 < laplaceZeroS N α E Δ σ μ := by
  have hnonneg : 0 ≤ laplaceZeroS N α E Δ σ μ :=
    setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ stateS_solN_nonneg hα.le E Δ σ μ ht.le
  refine lt_of_le_of_ne hnonneg (fun h0 ↦ ?_)
  have hzero := eq_zero_on_Ici_of_integral_Ioi_eq_zero
    ((EuclideanSpace.proj none).continuous.comp_continuousOn (continuousOn_solN N α E Δ σ μ))
    (fun _ ht ↦ stateS_solN_nonneg hα.le E Δ σ μ ht)
    (integrableOn_stateS_solN hα.le E Δ σ hμ) h0.symm 0 le_rfl
  change stateS (solN N α E Δ σ μ 0) = 0 at hzero
  rw [solN_zero, stateS_initStateN] at hzero
  norm_num at hzero

/-- Strict positivity $\hat{n}_k(0) > 0$ for all $0 \le k \le N$ when $\alpha > 0, \mu > 0$. -/
theorem laplaceZeroC_pos (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (N + 1)) :
    0 < laplaceZeroC N α E Δ σ μ k := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, ∃ hm : m < N + 1, k = ⟨m, hm⟩ := ⟨k.1, k.2, Fin.eta k _⟩
  induction m with
  | zero =>
    let k0 : Fin (N + 1) := ⟨0, hm⟩
    refine laplaceZeroC_pos_of_imp hα.le E Δ σ hμ k0 fun hzero ↦ ?_
    have hS_pos := laplaceZeroS_pos N hα E Δ σ hμ
    have hS_zero : laplaceZeroS N α E Δ σ μ = 0 := by
      rw [laplaceZeroS_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s (hs : 0 < s) ↦ ?_
      have hKs := kineticFieldN_stateC_eq_zero_of_zero (α := α) E Δ σ μ k0 hzero hs
      rw [stateC_kineticFieldN, hzero s hs.le] at hKs
      simp only [k0, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
        lt_self_iff_false, ↓reduceDIte, zero_add] at hKs
      have h1s : 0 ≤ (if hN : 0 < N then
          α * Real.exp E * stateC (solN N α E Δ σ μ s) ⟨1, Nat.succ_lt_succ hN⟩ else 0) := by
        split_ifs
        · exact mul_nonneg (mul_nonneg hα.le (Real.exp_pos E).le)
            (stateC_solN_nonneg hα.le E Δ σ μ _ hs.le)
        · exact le_rfl
      have hSs : 0 ≤ stateS (solN N α E Δ σ μ s) :=
        stateS_solN_nonneg (N := N) hα.le E Δ σ μ hs.le
      linarith
    linarith
  | succ m ih =>
    have hm_prev : m < N + 1 := Nat.lt_of_succ_lt hm
    have ih_pos : 0 < laplaceZeroC N α E Δ σ μ ⟨m, hm_prev⟩ := ih hm_prev
    let km : Fin (N + 1) := ⟨m + 1, hm⟩
    refine laplaceZeroC_pos_of_imp hα.le E Δ σ hμ km fun hzero ↦ ?_
    have hprev_zero : laplaceZeroC N α E Δ σ μ ⟨m, hm_prev⟩ = 0 := by
      rw [laplaceZeroC_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s (hs : 0 < s) ↦ ?_
      have hbound := stateC_kineticFieldN_succ_bound hα.le E Δ σ μ
        (solN_mem_nonnegOrthant hα.le E Δ σ μ hs.le) (Nat.succ_pos m) hm
      have hkm_zero : stateC (solN N α E Δ σ μ s) km = 0 := hzero s hs.le
      have hKs := kineticFieldN_stateC_eq_zero_of_zero (α := α) E Δ σ μ km hzero hs
      have hidx : (⟨(m + 1) - 1, by omega⟩ : Fin (N + 1)) = ⟨m, hm_prev⟩ := by ext; simp
      dsimp [km] at hkm_zero hKs
      rw [hkm_zero, hKs, hidx, mul_zero, add_zero] at hbound
      exact le_antisymm (nonpos_of_mul_nonpos_right hbound (mul_pos hα (Real.exp_pos Δ)))
        (stateC_solN_nonneg hα.le E Δ σ μ ⟨m, hm_prev⟩ hs.le)
    linarith

/-- Strict positivity $\hat{M}(0) > 0$ for $\alpha > 0, \mu > 0$. -/
theorem laplaceZeroM_pos (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    0 < laplaceZeroM N α E Δ σ μ := by
  rw [laplaceZeroM_def]
  have h1 := laplaceZeroS_pos N hα E Δ σ hμ
  have h2 : 0 ≤ ∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k :=
    Finset.sum_nonneg fun k _ ↦ (laplaceZeroC_pos N hα E Δ σ hμ k).le
  linarith

/-- Closed-form geometric identity $1 + S_N(E) = \frac{1 - e^{-(N+1)E}}{1 - e^{-E}}$ for
$E \neq 0$. -/
theorem one_add_seriesSN_eq_div {E : ℝ} (hE : E ≠ 0) (N : ℕ) :
    1 + seriesSN E N = (1 - Real.exp (-((N + 1 : ℕ) : ℝ) * E)) / (1 - Real.exp (-E)) := by
  rw [seriesSN_eq_div hE]
  have hE1 : Real.exp E - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hE (Real.exp_injective (by simpa using h : Real.exp E = Real.exp 0)))
  have hEm1 : 1 - Real.exp (-E) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hE (by
      linarith [Real.exp_injective (by simpa using h.symm : Real.exp (-E) = Real.exp 0)]))
  have hexp : Real.exp (-((N + 1 : ℕ) : ℝ) * E) =
      Real.exp (-(N : ℝ) * E) * Real.exp (-E) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp, Real.exp_neg]
  have hEnz : Real.exp E ≠ 0 := Real.exp_ne_zero E
  field_simp; ring

private lemma integrable_dite_exp_stateC {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) (P : Prop) [Decidable P] (c : ℂ) (j : P → Fin (N + 1)) :
    Integrable (fun t : ℝ ↦ if h : P then
      c * (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) (j h) : ℂ)) else 0)
      (volume.restrict (Ioi 0)) := by
  split_ifs with h
  · exact (integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some (j h))).integrable.const_mul c
  · exact integrable_zero _ _ _

private lemma integral_dite_exp_stateC {N : ℕ} (α E Δ σ μ : ℝ)
    (z : ℂ) (P : Prop) [Decidable P] (c : ℂ) (j : P → Fin (N + 1)) :
    (∫ t in Ioi (0 : ℝ), if h : P then
      c * (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) (j h) : ℂ)) else 0) =
      if h : P then c * laplaceC N α E Δ σ μ (j h) z else 0 := by
  split_ifs with h
  · rw [MeasureTheory.integral_const_mul, laplaceC_def]
  · exact MeasureTheory.integral_zero _ _

private lemma integrableOn_exp_kineticFieldN {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) (i : Option (Fin (N + 1))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) i : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  cases i with
  | none =>
    have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) none : ℝ) : ℂ)) =
        fun t : ℝ ↦ (-(1 + seriesSN E N + μ) : ℂ) *
          (Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t none : ℂ)) +
          Complex.exp σ * ∑ k : Fin (N + 1),
            (Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t (some k) : ℂ)) := by
      ext t
      change Complex.exp (-z * (t : ℂ)) *
        (stateS (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) : ℂ) = _
      rw [stateS_kineticFieldN]
      simp only [stateS_def, stateC_def, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hsum : (∑ k : Fin (N + 1), Complex.exp (-z * (t : ℂ)) *
          (Complex.exp (σ : ℂ) * (solN N α E Δ σ μ t (some k) : ℂ))) =
          ∑ k : Fin (N + 1), Complex.exp (σ : ℂ) *
            (Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t (some k) : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]; ring
    rw [heq]
    exact ((integrableOn_exp_mul_coord_solN hα E Δ σ μ hz none).const_mul _).add
      ((integrable_finsetSum Finset.univ
        fun k _ ↦ (integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some k)).integrable).const_mul _)
  | some k =>
    have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) (some k) : ℝ) : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-(k : ℂ) * E) *
          (Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ)) -
          (Complex.exp σ + α * Complex.exp Δ + μ) *
            (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ)) +
          ((if hk : 0 < (k : ℕ) then ((α : ℂ) * Complex.exp Δ) *
            (Complex.exp (-z * (t : ℂ)) *
              (stateC (solN N α E Δ σ μ t) ⟨(k : ℕ) - 1, by omega⟩ : ℂ)) else 0) -
          (if hk : 0 < (k : ℕ) then ((α : ℂ) * Complex.exp E) *
            (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ)) else 0)) +
          (if hkN : (k : ℕ) < N then ((α : ℂ) * Complex.exp E) *
            (Complex.exp (-z * (t : ℂ)) *
              (stateC (solN N α E Δ σ μ t) ⟨(k : ℕ) + 1, by omega⟩ : ℂ)) else 0) := by
      ext t
      change Complex.exp (-z * (t : ℂ)) *
        (stateC (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) k : ℂ) = _
      rw [stateC_kineticFieldN]
      split_ifs <;> simp only [stateS_def, stateC_def, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_exp,
        Complex.ofReal_zero] <;> ring
    rw [heq]
    exact (((integrableOn_exp_mul_coord_solN hα E Δ σ μ hz none).const_mul _).sub
      ((integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some k)).const_mul _)).add
      ((integrable_dite_exp_stateC hα E Δ σ μ hz (0 < (k : ℕ))
        ((α : ℂ) * Complex.exp Δ) (fun _ ↦ ⟨(k : ℕ) - 1, by omega⟩)).sub
        (integrable_dite_exp_stateC hα E Δ σ μ hz (0 < (k : ℕ))
          ((α : ℂ) * Complex.exp E) (fun _ ↦ k))) |>.add
      (integrable_dite_exp_stateC hα E Δ σ μ hz ((k : ℕ) < N)
        ((α : ℂ) * Complex.exp E) (fun _ ↦ ⟨(k : ℕ) + 1, by omega⟩))

private lemma laplace_ibp_coord {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) (i : Option (Fin (N + 1))) :
    z * (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t i : ℂ)) -
      (initStateN N i : ℂ) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) i : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t i : ℂ)
  let g' : ℝ → ℂ := fun t ↦ -z * g t + Complex.exp (-z * (t : ℂ)) *
    ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) i : ℝ) : ℂ)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ici 0)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((EuclideanSpace.proj i).continuous.comp_continuousOn (continuousOn_solN N α E Δ σ μ)))
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    (continuousOn_const.mul hg_cont).add
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ici 0)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (((EuclideanSpace.proj i).comp (kineticFieldN N α E Δ σ μ)).continuous.comp_continuousOn
            (continuousOn_solN N α E Δ σ μ))))
  have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_exp _).comp t
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul (-z))
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_solN N α E Δ σ μ ht))
    refine (h1.mul h2).congr_deriv ?_; dsimp [g', g]; ring
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : (-(z.re + μ) : ℝ) < 0) tendsto_id))
      (Eventually.of_forall fun T ↦ norm_nonneg (g T))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun T (hT : 0 ≤ T) ↦ ?_)
    have hi_le := (PiLp.norm_apply_le (solN N α E Δ σ μ T) i).trans
      (norm_solN_le_exp hα E Δ σ μ hT)
    calc
      ‖g T‖
      _ = Real.exp (-z.re * T) * |solN N α E Δ σ μ T i| := by
          dsimp [g]; rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
      _ ≤ Real.exp (-z.re * T) * Real.exp (-μ * T) :=
          mul_le_mul_of_nonneg_left hi_le (Real.exp_pos _).le
      _ = Real.exp (-(z.re + μ) * T) := by rw [← Real.exp_add]; congr 1; ring
  have hg_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz i
  have hK_ioi := integrableOn_exp_kineticFieldN hα E Δ σ μ hz i
  have hg'_ioi : IntegrableOn g' (Ioi (0 : ℝ)) := (hg_ioi.const_mul (-z)).add hK_ioi
  have htend2 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g' t) atTop
      (𝓝 (0 - (initStateN N i : ℂ))) := by
    have heq : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g' t) =ᶠ[atTop]
        (fun T : ℝ ↦ g T - (initStateN N i : ℂ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
        (hg_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hg_deriv t ht.1)
        ((hg'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
      have hg0 : g 0 = (initStateN N i : ℂ) := by dsimp [g]; rw [solN_zero]; simp
      rw [hftc, hg0]
    exact (hg_tendsto.sub_const _).congr' heq.symm
  have hval : ∫ t in Ioi (0 : ℝ), g' t = -(initStateN N i : ℂ) := by
    simpa using tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0 hg'_ioi tendsto_id) htend2
  have hsplit : (∫ t in Ioi (0 : ℝ), g' t) =
      -z * (∫ t in Ioi (0 : ℝ), g t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
          ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) i : ℝ) : ℂ) := by
    dsimp [g']
    rw [integral_add (hg_ioi.integrable.const_mul (-z)) hK_ioi.integrable,
      MeasureTheory.integral_const_mul]
  rw [hsplit] at hval
  linear_combination -hval

private lemma integral_sub_const_mul {f g : ℝ → ℂ} {μ : Measure ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℂ) :
    (∫ t, a * f t - b * g t ∂μ) = a * (∫ t, f t ∂μ) - b * (∫ t, g t ∂μ) := by
  have h1 : (∫ t, a * f t - b * g t ∂μ) = (∫ t, a * f t ∂μ) - ∫ t, b * g t ∂μ :=
    integral_sub (hf.const_mul a) (hg.const_mul b)
  rw [h1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- First equation of the finite-$N$ Laplace system on $\{\mathrm{Re}(z) > -\mu\}$:
$(z + 1 + S_N(E) + \mu + e^\sigma) \hat{n}_S(z) = 1 + e^\sigma \hat{M}(z)$. -/
theorem laplaceS_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) :
    (z + (1 + (seriesSN E N : ℂ) + (μ : ℂ) + Complex.exp σ)) * laplaceS N α E Δ σ μ z =
      1 + Complex.exp σ * laplaceM N α E Δ σ μ z := by
  have hibp := laplace_ibp_coord hα E Δ σ μ hz (none : Option (Fin (N + 1)))
  have hS_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (none : Option (Fin (N + 1)))
  have hC_ioi := fun k : Fin (N + 1) ↦ integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some k)
  let cS : ℂ := -(1 + (seriesSN E N : ℂ) + (μ : ℂ))
  let fS : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ)
  let fSum : ℝ → ℂ := fun t ↦ ∑ k : Fin (N + 1),
    Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ)
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) none : ℝ) : ℂ)) =
      fun t : ℝ ↦ cS * fS t + Complex.exp σ * fSum t := by
    ext t
    change Complex.exp (-z * (t : ℂ)) *
      (stateS (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) : ℂ) = _
    rw [stateS_kineticFieldN]
    simp only [cS, fS, fSum, stateS_def, stateC_def, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum : (∑ k : Fin (N + 1), Complex.exp (-z * (t : ℂ)) *
        (Complex.exp (σ : ℂ) * (solN N α E Δ σ μ t (some k) : ℂ))) =
        ∑ k : Fin (N + 1), Complex.exp (σ : ℂ) *
          (Complex.exp (-z * (t : ℂ)) * (solN N α E Δ σ μ t (some k) : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  have hsum_int : Integrable fSum (volume.restrict (Ioi 0)) :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hC_ioi k).integrable
  have hadd : (∫ t in Ioi (0 : ℝ), cS * fS t + Complex.exp σ * fSum t) =
      (∫ t in Ioi (0 : ℝ), cS * fS t) + ∫ t in Ioi (0 : ℝ), Complex.exp σ * fSum t :=
    integral_add (hS_ioi.integrable.const_mul cS) (hsum_int.const_mul (Complex.exp σ))
  have hsum_val : (∫ t in Ioi (0 : ℝ), fSum t) = ∑ k : Fin (N + 1), laplaceC N α E Δ σ μ k z :=
    integral_finsetSum Finset.univ fun k _ ↦ (hC_ioi k).integrable
  rw [heq, hadd, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hsum_val] at hibp
  have hinit : (initStateN N none : ℂ) = 1 := Complex.ofReal_one
  rw [hinit] at hibp
  rw [laplaceM_def]
  change z * laplaceS N α E Δ σ μ z - 1 =
    cS * laplaceS N α E Δ σ μ z +
      Complex.exp σ * ∑ k : Fin (N + 1), laplaceC N α E Δ σ μ k z at hibp
  dsimp [cS] at hibp
  linear_combination hibp

/-- Second equation ($k = 0$) of the finite-$N$ Laplace system on $\{\mathrm{Re}(z) > -\mu\}$. -/
theorem laplaceC_zero_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) :
    (z + Complex.exp σ + (α : ℂ) * Complex.exp Δ + (μ : ℂ)) *
        laplaceC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩ z =
      laplaceS N α E Δ σ μ z +
        (if hN : 0 < N then
          (α : ℂ) * Complex.exp E * laplaceC N α E Δ σ μ ⟨1, Nat.succ_lt_succ hN⟩ z
        else 0) := by
  let k0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  have hibp := laplace_ibp_coord hα E Δ σ μ hz (some k0)
  have hS_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (none : Option (Fin (N + 1)))
  have hk0_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some k0)
  let c0 : ℂ := Complex.exp σ + (α : ℂ) * Complex.exp Δ + (μ : ℂ)
  let fS : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ)
  let fC0 : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k0 : ℂ)
  let fNext : ℝ → ℂ := fun t ↦ if hN : 0 < N then ((α : ℂ) * Complex.exp E) *
    (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) ⟨1, Nat.succ_lt_succ hN⟩ : ℂ))
    else 0
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) (some k0) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (1 * fS t - c0 * fC0 t) + fNext t := by
    ext t
    change Complex.exp (-z * (t : ℂ)) *
      (stateC (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) k0 : ℂ) = _
    rw [stateC_kineticFieldN]
    simp only [k0, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
      lt_self_iff_false, ↓reduceDIte, zero_add, fS, c0, fC0, fNext, one_mul]
    split_ifs <;> simp only [stateS_def, stateC_def, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_zero] <;> ring
  have hadd : (∫ t in Ioi (0 : ℝ), (1 * fS t - c0 * fC0 t) + fNext t) =
      (∫ t in Ioi (0 : ℝ), 1 * fS t - c0 * fC0 t) + ∫ t in Ioi (0 : ℝ), fNext t :=
    integral_add ((hS_ioi.integrable.const_mul 1).sub (hk0_ioi.integrable.const_mul c0))
      (integrable_dite_exp_stateC hα E Δ σ μ hz (0 < N) ((α : ℂ) * Complex.exp E)
        (fun hN ↦ ⟨1, Nat.succ_lt_succ hN⟩))
  have hsub_val := integral_sub_const_mul (f := fS) (g := fC0)
    hS_ioi.integrable hk0_ioi.integrable 1 c0
  have hnext_val := integral_dite_exp_stateC (N := N) α E Δ σ μ z (0 < N) ((α : ℂ) * Complex.exp E)
    (fun hN ↦ ⟨1, Nat.succ_lt_succ hN⟩)
  have hinit : (initStateN N (some k0) : ℂ) = 0 := Complex.ofReal_zero
  rw [hinit, sub_zero, heq, hadd, hsub_val, hnext_val] at hibp
  change z * laplaceC N α E Δ σ μ k0 z =
    1 * laplaceS N α E Δ σ μ z - c0 * laplaceC N α E Δ σ μ k0 z + _ at hibp
  dsimp [c0] at hibp
  linear_combination hibp

/-- Recurrence equation ($1 \le k \le N$) of the finite-$N$ Laplace system on
$\{\mathrm{Re}(z) > -\mu\}$. -/
theorem laplaceC_succ_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {z : ℂ} (hz : -μ < z.re) (k : Fin (N + 1)) (hk : 0 < (k : ℕ)) :
    (z + (μ : ℂ) + Complex.exp σ + (α : ℂ) * Complex.exp Δ + (α : ℂ) * Complex.exp E) *
        laplaceC N α E Δ σ μ k z =
      Complex.exp (-(k : ℂ) * E) * laplaceS N α E Δ σ μ z +
        (if hkN : (k : ℕ) < N then
          (α : ℂ) * Complex.exp E *
            laplaceC N α E Δ σ μ ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩ z
        else 0) +
        (α : ℂ) * Complex.exp Δ *
          laplaceC N α E Δ σ μ ⟨(k : ℕ) - 1, by omega⟩ z := by
  have hibp := laplace_ibp_coord hα E Δ σ μ hz (some k)
  have hS_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (none : Option (Fin (N + 1)))
  have hk_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz (some k)
  have hprev_ioi := integrableOn_exp_mul_coord_solN hα E Δ σ μ hz
    (some ⟨(k : ℕ) - 1, by omega⟩ : Option (Fin (N + 1)))
  let cDiag : ℂ := (μ : ℂ) + Complex.exp σ + (α : ℂ) * Complex.exp Δ + (α : ℂ) * Complex.exp E
  let fS : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (stateS (solN N α E Δ σ μ t) : ℂ)
  let fCk : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) k : ℂ)
  let fNext : ℝ → ℂ := fun t ↦ if hkN : (k : ℕ) < N then ((α : ℂ) * Complex.exp E) *
    (Complex.exp (-z * (t : ℂ)) *
      (stateC (solN N α E Δ σ μ t) ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩ : ℂ)) else 0
  let fPrev : ℝ → ℂ := fun t ↦ ((α : ℂ) * Complex.exp Δ) *
    (Complex.exp (-z * (t : ℂ)) * (stateC (solN N α E Δ σ μ t) ⟨(k : ℕ) - 1, by omega⟩ : ℂ))
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t) (some k) : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t) + fNext t) + fPrev t := by
    ext t
    change Complex.exp (-z * (t : ℂ)) *
      (stateC (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) k : ℂ) = _
    rw [stateC_kineticFieldN]
    simp only [hk, ↓reduceDIte, fS, cDiag, fCk, fNext, fPrev]
    split_ifs <;> simp only [stateS_def, stateC_def, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_exp,
      Complex.ofReal_zero] <;> ring
  have h12 : Integrable (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t)
      (volume.restrict (Ioi 0)) :=
    (hS_ioi.integrable.const_mul (Complex.exp (-(k : ℂ) * E))).sub
      (hk_ioi.integrable.const_mul cDiag)
  have hnext_int : Integrable fNext (volume.restrict (Ioi 0)) :=
    integrable_dite_exp_stateC hα E Δ σ μ hz ((k : ℕ) < N) ((α : ℂ) * Complex.exp E)
      (fun hkN ↦ ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩)
  have hadd1 : (∫ t in Ioi (0 : ℝ),
      ((Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t) + fNext t) + fPrev t) =
      (∫ t in Ioi (0 : ℝ), (Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t) + fNext t) +
        ∫ t in Ioi (0 : ℝ), fPrev t :=
    integral_add (h12.add hnext_int) (hprev_ioi.integrable.const_mul ((α : ℂ) * Complex.exp Δ))
  have hadd2 : (∫ t in Ioi (0 : ℝ),
      (Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t) + fNext t) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(k : ℂ) * E) * fS t - cDiag * fCk t) +
        ∫ t in Ioi (0 : ℝ), fNext t :=
    integral_add h12 hnext_int
  have h12_val := integral_sub_const_mul (f := fS) (g := fCk) hS_ioi.integrable hk_ioi.integrable
    (Complex.exp (-(k : ℂ) * E)) cDiag
  have hnext_val := integral_dite_exp_stateC (N := N) α E Δ σ μ z ((k : ℕ) < N)
    ((α : ℂ) * Complex.exp E) (fun hkN ↦ ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩)
  have hprev_val : (∫ t in Ioi (0 : ℝ), fPrev t) =
      (α : ℂ) * Complex.exp Δ * laplaceC N α E Δ σ μ ⟨(k : ℕ) - 1, by omega⟩ z := by
    dsimp [fPrev]; rw [MeasureTheory.integral_const_mul, laplaceC_def]
  have hinit : (initStateN N (some k) : ℂ) = 0 := Complex.ofReal_zero
  rw [hinit, sub_zero, heq, hadd1, hadd2, h12_val, hnext_val, hprev_val] at hibp
  change z * laplaceC N α E Δ σ μ k z =
    Complex.exp (-(k : ℂ) * E) * laplaceS N α E Δ σ μ z -
      cDiag * laplaceC N α E Δ σ μ k z +
      (if hkN : (k : ℕ) < N then
        (α : ℂ) * Complex.exp E * laplaceC N α E Δ σ μ ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩ z
      else 0) +
      (α : ℂ) * Complex.exp Δ * laplaceC N α E Δ σ μ ⟨(k : ℕ) - 1, by omega⟩ z at hibp
  dsimp [cDiag] at hibp
  linear_combination hibp

/-- Zero-frequency real equation for $\hat{n}_S(0)$ when $\alpha \ge 0, \mu > 0$. -/
theorem laplaceZeroS_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    (1 + seriesSN E N + μ + Real.exp σ) * laplaceZeroS N α E Δ σ μ =
      1 + Real.exp σ * laplaceZeroM N α E Δ σ μ := by
  have hc := laplaceS_eq N hα E Δ σ μ (by simp [hμ] : -μ < (0 : ℂ).re)
  rw [← ofReal_laplaceZeroS, ← ofReal_laplaceZeroM, zero_add] at hc
  exact_mod_cast hc

/-- Zero-frequency real equation for $\hat{n}_0(0)$ when $\alpha \ge 0, \mu > 0$. -/
theorem laplaceZeroC_zero_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    (Real.exp σ + α * Real.exp Δ + μ) * laplaceZeroC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩ =
      laplaceZeroS N α E Δ σ μ +
        (if hN : 0 < N then
          α * Real.exp E * laplaceZeroC N α E Δ σ μ ⟨1, Nat.succ_lt_succ hN⟩
        else 0) := by
  have hc := laplaceC_zero_eq N hα E Δ σ μ (by simp [hμ] : -μ < (0 : ℂ).re)
  rw [← ofReal_laplaceZeroS, ← ofReal_laplaceZeroC, zero_add] at hc
  split_ifs at hc ⊢
  · rw [← ofReal_laplaceZeroC] at hc; exact_mod_cast hc
  · exact_mod_cast hc

/-- Zero-frequency real recurrence for $\hat{n}_k(0)$ ($1 \le k \le N$) when
$\alpha \ge 0, \mu > 0$. -/
theorem laplaceZeroC_succ_eq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (N + 1)) (hk : 0 < (k : ℕ)) :
    (μ + Real.exp σ + α * Real.exp Δ + α * Real.exp E) * laplaceZeroC N α E Δ σ μ k =
      Real.exp (-(k : ℝ) * E) * laplaceZeroS N α E Δ σ μ +
        (if hkN : (k : ℕ) < N then
          α * Real.exp E * laplaceZeroC N α E Δ σ μ ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩
        else 0) +
        α * Real.exp Δ * laplaceZeroC N α E Δ σ μ ⟨(k : ℕ) - 1, by omega⟩ := by
  have hc := laplaceC_succ_eq N hα E Δ σ μ (by simp [hμ] : -μ < (0 : ℂ).re) k hk
  rw [← ofReal_laplaceZeroS, ← ofReal_laplaceZeroC, ← ofReal_laplaceZeroC, zero_add] at hc
  split_ifs at hc ⊢
  · rw [← ofReal_laplaceZeroC] at hc; exact_mod_cast hc
  · exact_mod_cast hc

/-- Erratum counterexample for the first line of `\eqref{Laplace eq}` (Section 6, line 1718 of
`main.tex`): at $z = 0$, the written coefficient $\frac{e^{-NE} - 1}{1 - e^{-E}} + \mu + e^\sigma$
is strictly smaller than the true coefficient $1 + S_N(E) + \mu + e^\sigma$, so the written
identity fails on every valid solution with $N \ge 1$ and $\alpha, E, \mu > 0$. -/
theorem writtenLaplaceS_erratum {N : ℕ} (hN : 1 ≤ N) {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ((Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E)) + μ + Real.exp σ) *
        laplaceZeroS N α E Δ σ μ ≠
      1 + Real.exp σ * laplaceZeroM N α E Δ σ μ := by
  have htrue := laplaceZeroS_eq N hα.le E Δ σ hμ
  have hS_pos : 0 < laplaceZeroS N α E Δ σ μ := laplaceZeroS_pos N hα E Δ σ hμ
  have hden_pos : 0 < 1 - Real.exp (-E) := by
    have : Real.exp (-E) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE)
    linarith
  have hnum_neg : Real.exp (-(N : ℝ) * E) - 1 < 0 := by
    have hNE : 0 < (N : ℝ) * E := mul_pos (Nat.cast_pos.mpr (by omega)) hE
    have : Real.exp (-(N : ℝ) * E) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hfrac_neg : (Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E)) < 0 :=
    div_neg_of_neg_of_pos hnum_neg hden_pos
  have hcoeff_lt :
      (Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E)) + μ + Real.exp σ <
        1 + seriesSN E N + μ + Real.exp σ := by
    linarith [seriesSN_nonneg E N]
  have hlt := mul_lt_mul_of_pos_right hcoeff_lt hS_pos
  linarith

/-- Erratum counterexample for the third line of `\eqref{Laplace eq}` (Section 6, line 1720 of
`main.tex`): at $z = 0$ and $k = 1$, using $\Omega(0) = e^\sigma + \alpha(e^E + e^\Delta)$ without
the degradation shift $+\mu$ misses the positive term $\mu \hat{n}_1(0)$ for every $N \ge 1$ and
$\alpha, \mu > 0$. -/
theorem writtenLaplaceC_succ_erratum {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    omegaZero α E Δ σ * laplaceZeroC N α E Δ σ μ ⟨1, by omega⟩ ≠
      Real.exp (-E) * laplaceZeroS N α E Δ σ μ +
        (if h1N : 1 < N then
          α * Real.exp E * laplaceZeroC N α E Δ σ μ ⟨2, by omega⟩
        else 0) +
        α * Real.exp Δ * laplaceZeroC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩ := by
  have htrue := laplaceZeroC_succ_eq N hα.le E Δ σ hμ ⟨1, by omega⟩ Nat.zero_lt_one
  have hpos : 0 < laplaceZeroC N α E Δ σ μ ⟨1, by omega⟩ :=
    laplaceZeroC_pos N hα E Δ σ hμ ⟨1, by omega⟩
  have hmu_pos : 0 < μ * laplaceZeroC N α E Δ σ μ ⟨1, by omega⟩ := mul_pos hμ hpos
  have hE_eq : Real.exp (-(1 : ℝ) * E) = Real.exp (-E) := by rw [neg_one_mul]
  have hω : μ + Real.exp σ + α * Real.exp Δ + α * Real.exp E = μ + omegaZero α E Δ σ := by
    rw [omegaZero_def]; ring
  simp only [Nat.cast_one, hE_eq, Nat.sub_self, hω] at htrue
  intro heq
  linarith

end LaplaceTransform

end Papers.arxiv_2508_19983
