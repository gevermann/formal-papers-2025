module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13533.ReducedForm
public import Papers.arxiv_2504_13533.ScalingGap
public import Papers.arxiv_2504_13533.Simplex
public import Papers.arxiv_2504_13533.TrialDecomposition

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2504_13533.Chaoticity
import Papers.arxiv_2504_13533.CorrelationOp
import Papers.arxiv_2504_13533.Induction
import Papers.arxiv_2504_13533.Slice
import Papers.arxiv_2504_13533.SmallN
import Papers.arxiv_2504_13533.SpectrumP0

/-!
# Large-`N` reduced spectral gap and uniform spectral gap for all `γ ∈ [0, 1]`

This module formalizes Section 6 together with the two main theorems of `arXiv:2504.13533v2`
(`SESGv2.tex`) under standard Lean axioms: the quadratic-form expansion along the trial function
decomposition `f = s + g + h = p + h`, the almost-orthogonality estimate for the cross terms
`G̃(p, h)` and `G̃(g, s)` (Lemma `\label{almorth}`), the repaired non-additive lower bound on
`G̃(h, h)` (Lemma `\label{HHBND}`) together with a formal counterexample to the literal sign-error
statement (Erratum #4), the higher-mode and linear-mode diagonal lower bounds on `G̃(g, g)` and
`G̃(s, s)` (Lemmas `\label{GGBND}` and `\label{SSBND}`), the `1 - 1 / N - C / N ^ (3 / 2)` lower
bound on the reduced spectral gap `Γ_{γ,N}` (Theorem `\label{CONJMAIN2}`), and the uniform
positive lower bound on the spectral gap `Δ_{γ,N}` for all `γ ∈ [0, 1]` and `N ≥ 2`
(Theorem `\label{CONJMAIN3}`).

## Main declarations

* `Papers.«arxiv-2504.13533».polyReducedForm_trial_decomp`: expansion of `G̃(f, f)` into diagonal
  and cross terms (`\label{ORDECA}`–`\label{ORDECB}`).
* `Papers.«arxiv-2504.13533».polyReducedForm_cross_terms_le`: Lemma `\label{almorth}`
  (`\label{wabnd17}`).
* `Papers.«arxiv-2504.13533».polyReducedForm_trialH_ge`: repaired Lemma `\label{HHBND}`
  (`\label{HHBND1}`).
* `Papers.«arxiv-2504.13533».hhbnd_literal_counterexample`: Erratum #4 counterexample showing
  that the literal sign `1 - (γ - 1) / (N - 1)` in `\label{HHBND1}` fails for every `N ≥ 3` and
  `γ ∈ [0, 1)`.
* `Papers.«arxiv-2504.13533».polyWeight_add_quad_le`,
  `Papers.«arxiv-2504.13533».polyReducedForm_trialG_ge`, and
  `Papers.«arxiv-2504.13533».polyReducedForm_trialS_ge`: Lemmas `\label{GGBND}` (`\label{GGBND1}`,
  `\label{GGBND2S}`) and `\label{SSBND}` (`\label{SSBND1}`).
* `Papers.«arxiv-2504.13533».reducedGap_uniform_lower_bound_univ` and
  `Papers.«arxiv-2504.13533».reducedGap_uniform_lower_bound`: Theorem `\label{CONJMAIN2}`
  (`\label{SMNJK!2N}`).
* `Papers.«arxiv-2504.13533».spectralGap_uniform_lower_bound`,
  `Papers.«arxiv-2504.13533».spectralGap_uniform_lower_bound_of_energy`, and
  `Papers.«arxiv-2504.13533».spectralGap_half_uniform_lower_bound`: Theorem `\label{CONJMAIN3}`
  (`\label{SMNJK!2NM}`).

## Formalization notes

* Note on Lemma 6.2 (Eq. (6.8)): The literal inequality
  states `G̃(h, h) ≥ ‖h‖² (1 - (γ - 1) / (N - 1)) = ‖h‖² (1 + (1 - γ) / (N - 1))`, reversing the
  numerator sign from equation `\label{wabnd1}` (`W̃^{(γ)} ≥ 1 - (1 - γ) / (N - 1)`). Since
  `W̃^{(γ)} ≤ 1` pointwise on `S_{N,1}`, `G̃(h, h) ≤ ‖h‖²`, so the literal inequality fails for
  every `N ≥ 3`, `γ ∈ [0, 1)`, and nonzero `h ∈ ⋂_k ker P_k` (`hhbnd_literal_counterexample`).
  The repaired bound `polyReducedForm_trialH_ge` suffices for Theorem `\label{CONJMAIN2}` since
  `1 - (1 - γ) / (N - 1) ≥ 1 - 1 / N - 2 / N²`.
* In the proof of Lemma `\label{SSBND}`, the remainder term prints `‖g‖²` as a typographical copy
  from Lemma `\label{GGBND}` where `‖s‖²` is intended; the statement `\label{SSBND1}` itself is
  unaffected.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Private analytic, algebraic, and measure helpers -/

section PrivateHelpers

private theorem coord_mem_Icc {N : ℕ} {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N 1) (k : Fin N) : η k ∈ Set.Icc (0 : ℝ) N :=
  ⟨(mem_energySimplex_iff.mp hη).1 k,
    by simpa only [mul_one] using coord_le_of_mem_energySimplex hη k⟩

private theorem coeFn_finset_sum_energySpace {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EnergySpace N 1) :
    ((∑ j ∈ s, g j : EnergySpace N 1) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N 1] fun η ↦ ∑ j ∈ s, g j η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure N 1)).mono fun _ h ↦ by rw [h, Pi.zero_apply]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ t, g j), ih] with η hadd hrest
    simp only [Pi.add_apply] at hadd ⊢; rw [hadd, hrest, Finset.sum_insert hat]

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    obtain ⟨hft_int, hft_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert hat, Finset.sum_insert hat]
    exact ⟨hfa.add hft_int, by rw [integral_add hfa hft_int, hft_eq]⟩

private theorem ae_abs_coord_pow_le_simplex {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (m : ℕ) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, |η k ^ m| ≤ (N : ℝ) ^ m :=
  (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
    have hIcc := coord_mem_Icc hη k
    rw [abs_of_nonneg (pow_nonneg hIcc.1 m)]; exact pow_le_pow_left₀ hIcc.1 hIcc.2 m

private theorem integrable_coord_pow {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (m : ℕ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ η k ^ m) (uniformSimplexMeasure N 1) :=
  Integrable.of_bound
    ((PiLp.continuous_apply 2 _ k).measurable.pow_const m).aestronglyMeasurable ((N : ℝ) ^ m)
    ((ae_abs_coord_pow_le_simplex hN k m).mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private theorem ae_abs_polyWeight_le_two {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : Fin N) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, |polyWeight γ N (η k)| ≤ 2 :=
  (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
    have hIcc := coord_mem_Icc hη k
    rw [abs_of_nonneg (polyWeight_nonneg (by omega) hγ hIcc)]; exact polyWeight_le_two hN hγ hIcc

private theorem ae_abs_polyAvgWeight_le_one {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, |polyAvgWeight γ N η| ≤ 1 :=
  (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
    rw [abs_of_nonneg (polyAvgWeight_nonneg hN hγ hη)]; exact polyAvgWeight_le_one hN hγ hη

private theorem integrable_polyAvgWeight_mul_pair {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f g : EnergySpace N 1) :
    Integrable (fun η ↦ polyAvgWeight γ N η * (f η * g η)) (uniformSimplexMeasure N 1) :=
  ((memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) (polyAvgWeight γ N) 1
    (measurable_polyAvgWeight γ N) (ae_abs_polyAvgWeight_le_one hN hγ) f).integrable_mul
      (Lp.memLp g)).congr (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private theorem abs_integral_mul_le_sqrt_mul_sqrt {N : ℕ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemLp u 2 (uniformSimplexMeasure N 1))
    (hv : MemLp v 2 (uniformSimplexMeasure N 1)) :
    |∫ η, u η * v η ∂uniformSimplexMeasure N 1| ≤
      Real.sqrt (∫ η, u η ^ 2 ∂uniformSimplexMeasure N 1) *
        Real.sqrt (∫ η, v η ^ 2 ∂uniformSimplexMeasure N 1) := by
  let U : EnergySpace N 1 := hu.toLp u; let V : EnergySpace N 1 := hv.toLp v
  have hUV : ⟪U, V⟫_ℝ = ∫ η, u η * v η ∂uniformSimplexMeasure N 1 := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with _ h1 h2
    rw [Real.inner_apply, h1, h2, mul_comm]
  have hU : ‖U‖ = Real.sqrt (∫ η, u η ^ 2 ∂uniformSimplexMeasure N 1) := by
    rw [← Real.sqrt_sq (norm_nonneg U), norm_sq_eq_integral_sq]
    exact congrArg Real.sqrt (integral_congr_ae (hu.coeFn_toLp.mono fun _ h ↦ by dsimp; rw [h]))
  have hV : ‖V‖ = Real.sqrt (∫ η, v η ^ 2 ∂uniformSimplexMeasure N 1) := by
    rw [← Real.sqrt_sq (norm_nonneg V), norm_sq_eq_integral_sq]
    exact congrArg Real.sqrt (integral_congr_ae (hv.coeFn_toLp.mono fun _ h ↦ by dsimp; rw [h]))
  rw [← hUV, ← hU, ← hV]; exact abs_real_inner_le_norm U V

private theorem mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hpos]; norm_num

private theorem sq_div_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ 2 / Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rw [← mul_sqrt_eq_rpow_three_halves hx.le, div_eq_iff (Real.sqrt_pos.mpr hx).ne']
  nlinarith [Real.mul_self_sqrt hx.le]

private theorem inv_sq_le_inv_rpow_three_halves {N : ℕ} (hN : 1 ≤ N) :
    1 / ((N : ℝ) ^ 2) ≤ 1 / ((N : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) ?_
  rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

private theorem one_sub_mul_div_sub_one_sq_le {γ C : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) :
    (1 - γ) * C / ((N : ℝ) - 1) ^ 2 ≤ ((9 / 4 : ℝ) * C) / ((N : ℝ) ^ 2) := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h1 : (1 - γ) * C / ((N : ℝ) - 1) ^ 2 ≤ C / ((N : ℝ) - 1) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [hγ.1]) (sq_nonneg _)
  have hsq : (N : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * ((N : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : C / ((N : ℝ) - 1) ^ 2 ≤ ((9 / 4 : ℝ) * C) / ((N : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hNm1) (sq_pos_of_pos hNpos)]; nlinarith
  exact h1.trans h2

private theorem sub_one_pow_le_pow_add_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hn : Even n) :
    (t - 1) ^ n ≤ t ^ n + 1 := by
  obtain ⟨m, rfl⟩ := hn
  have habs : |t - 1| ≤ max t 1 :=
    abs_le.mpr ⟨by linarith [le_max_right t 1], by linarith [le_max_left t 1]⟩
  have hpow : (t - 1) ^ (m + m) ≤ (max t 1) ^ (m + m) := by
    rw [show (t - 1) ^ (m + m) = |t - 1| ^ (m + m) by
      rw [← two_mul, pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) habs (m + m)
  rcases le_total t 1 with hle | hge
  · rw [max_eq_right hle, one_pow] at hpow; linarith [pow_nonneg ht (m + m)]
  · rw [max_eq_left hge] at hpow; linarith

private theorem sum_abs_le_sqrt_mul_sqrt_sum_sq {N : ℕ} (a : Fin N → ℝ) :
    ∑ j : Fin N, |a j| ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ j : Fin N, a j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |a j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnn : 0 ≤ ∑ j : Fin N, a j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ j : Fin N, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : (∑ j : Fin N, |a j|) ^ 2 ≤
      (Real.sqrt (N : ℝ) * Real.sqrt (∑ j : Fin N, a j ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hnn]; exact hcs
  nlinarith [mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (Real.sqrt_nonneg (∑ j : Fin N, a j ^ 2))]

end PrivateHelpers

/-! ### Expansion along the trial function decomposition (`\label{ORDECA}`–`\label{ORDECB}`) -/

section TrialExpansion

/-- Equations `\label{ORDECA}`–`\label{ORDECB}`: quadratic-form expansion of `G̃_{γ,N}(f, f)`
along the trial function decomposition `f = p + h = s + g + h`. -/
theorem polyReducedForm_trial_decomp {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    polyReducedForm γ N (by omega) hγ f f =
      polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialG N hN f) +
        polyReducedForm γ N (by omega) hγ (trialS N hN f) (trialS N hN f) +
        polyReducedForm γ N (by omega) hγ (trialH N hN f) (trialH N hN f) +
        2 * polyReducedForm γ N (by omega) hγ (trialP N hN f) (trialH N hN f) +
        2 * polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialS N hN f) := by
  have hN2 : 2 ≤ N := by omega
  set p := trialP N hN f; set s := trialS N hN f; set g := trialG N hN f; set h := trialH N hN f
  conv_lhs => rw [← trialP_add_trialH N hN f]
  rw [polyReducedForm_add_left, polyReducedForm_add_right, polyReducedForm_add_right,
    polyReducedForm_symm γ N hN2 hγ h p]
  conv_lhs => arg 1; arg 1; rw [← trialS_add_trialG N hN f]
  rw [polyReducedForm_add_left, polyReducedForm_add_right, polyReducedForm_add_right,
    polyReducedForm_symm γ N hN2 hγ s g]
  ring

end TrialExpansion

/-! ### Almost-orthogonality of the cross terms (Lemma `\label{almorth}`) -/

section AlmostOrthogonality

private theorem integral_coord_pow_four_mul_sq_le {N : ℕ} (hN : 3 ≤ N) {j k : Fin N}
    (hjk : j ≠ k) (u : MarginalSpace N) :
    ∫ η, (η k ^ 2 * u (η j)) ^ 2 ∂uniformSimplexMeasure N 1 ≤ 24 * ‖u‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hden_pos : (0 : ℝ) < ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hsm : AEStronglyMeasurable[coordSigma N j]
      (fun η : EuclideanSpace ℝ (Fin N) ↦ u (η j) ^ 2) μ := by
    rw [coordSigma_def]
    exact (((Lp.stronglyMeasurable u).pow 2).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  have hint_prod : Integrable (fun η ↦ u (η j) ^ 2 * η k ^ 4) μ :=
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ η k ^ 4) ((N : ℝ) ^ 4)
      ((PiLp.continuous_apply 2 _ k).measurable.pow_const 4)
      (ae_abs_coord_pow_le_simplex hN2 k 4) (coordEmbed N hN2 j u)).integrable_mul
      (Lp.memLp (coordEmbed N hN2 j u))).congr
      ((coeFn_coordEmbed N hN2 j u).mono fun _ hη ↦ by simp only [Pi.mul_apply, hη]; ring)
  have hpull : μ[fun η ↦ u (η j) ^ 2 * η k ^ 4 | coordSigma N j] =ᵐ[μ]
      fun η ↦ u (η j) ^ 2 * μ[fun η ↦ η k ^ 4 | coordSigma N j] η :=
    condExp_mul_of_aestronglyMeasurable_left hsm hint_prod (integrable_coord_pow hN2 k 4)
  have hint_u2 : Integrable (fun η ↦ u (η j) ^ 2) μ :=
    ((Lp.memLp (coordEmbed N hN2 j u)).integrable_sq).congr
      ((coeFn_coordEmbed N hN2 j u).mono fun _ h ↦ by dsimp only; rw [h])
  have hce_le : ∀ᵐ η ∂μ, u (η j) ^ 2 * (24 * ((N : ℝ) - η j) ^ 4 /
      (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) ≤ 24 * u (η j) ^ 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun η hη ↦ by
      have hIcc := coord_mem_Icc hη j
      nlinarith [sq_nonneg (u (η j)), condExp_coord_pow_four_given_coord_le hN hIcc.1 hIcc.2]
  have hint_ce : Integrable (fun η ↦ u (η j) ^ 2 * (24 * ((N : ℝ) - η j) ^ 4 /
      (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)))) μ :=
    (hint_u2.const_mul 24).mono' (((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (measurePreserving_coordProj hN2 j).quasiMeasurePreserving).pow 2 |>.mul (by fun_prop))
      (hce_le.mono fun _ h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (div_nonneg (by positivity) hden_pos.le))]; exact h)
  calc ∫ η, (η k ^ 2 * u (η j)) ^ 2 ∂μ
      = ∫ η, u (η j) ^ 2 * η k ^ 4 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = ∫ η, μ[fun η ↦ u (η j) ^ 2 * η k ^ 4 | coordSigma N j] η ∂μ :=
        (integral_condExp (coordSigma_le N j)).symm
    _ = ∫ η, u (η j) ^ 2 * (24 * ((N : ℝ) - η j) ^ 4 /
          (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, condExp_coord_pow_four_given_coord hN hjk.symm] with _ h1 h2
        rw [h1, h2]
    _ ≤ ∫ η, 24 * u (η j) ^ 2 ∂μ := integral_mono_ae hint_ce (hint_u2.const_mul 24) hce_le
    _ = 24 * ‖u‖ ^ 2 := by
        rw [integral_const_mul, ← (coordEmbed N hN2 j).norm_map, norm_sq_eq_integral_sq]
        exact congrArg (24 * ·) (integral_congr_ae
          ((coeFn_coordEmbed N hN2 j u).mono fun _ h ↦ by dsimp only; rw [h]))

private theorem abs_polyReducedForm_trialP_trialH_le {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {f : EnergySpace N 1} (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    |polyReducedForm γ N (by omega) hγ (trialP N hN f) (trialH N hN f)| ≤
      (7 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set p := trialP N hN f; set h := trialH N hN f; let ρ := trialRho N hN f
  have hp_coe : (p : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun η ↦ ∑ j : Fin N, ρ j (η j) := by
    rw [show p = ∑ j : Fin N, coordEmbed N hN2 j (ρ j) from (sum_coordEmbed_trialRho N hN f).symm]
    exact (coeFn_finset_sum_energySpace Finset.univ _).trans
      ((ae_all_iff.mpr fun j ↦ coeFn_coordEmbed N hN2 j (ρ j)).mono fun _ hη ↦
        Finset.sum_congr rfl fun j _ ↦ hη j)
  have hint_ph : Integrable (fun η ↦ p η * h η) μ :=
    ((Lp.memLp p).integrable_mul (Lp.memLp h)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply])
  have hint_ph_zero : ∫ η, p η * h η ∂μ = 0 := by
    have h0 := inner_trialP_trialH N hN f; rw [L2.inner_def] at h0
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.inner_apply, mul_comm])).trans h0
  have hint_k : ∀ k : Fin N, Integrable (fun η ↦ η k ^ 2 * (p η * h η)) μ := fun k ↦
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
      ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2) p).integrable_mul (Lp.memLp h)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hGph : polyReducedForm γ N hN2 hγ p h =
      -((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) *
        ∑ k : Fin N, ∫ η, η k ^ 2 * (p η * h η) ∂μ := by
    rw [polyReducedForm_def, polyWeightedProjOp_trialH_eq_zero hN hγ hf, inner_zero_right, sub_zero]
    have hae : (fun η ↦ polyAvgWeight γ N η * (p η * h η)) =ᵐ[μ]
        fun η ↦ (1 + (1 - γ) / ((N : ℝ) - 1) ^ 2) * (p η * h η) -
          ((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) * ∑ k : Fin N, η k ^ 2 * (p η * h η) :=
      (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
        dsimp only
        rw [polyAvgWeight_eq_sum_sq γ hN2 hη, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
        field_simp [hNpos.ne', hNm1_pos.ne']; ring
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_fun Finset.univ fun k _ ↦ hint_k k
    rw [integral_congr_ae hae, integral_sub (hint_ph.const_mul _) (hsum_int.const_mul _),
      integral_const_mul, hint_ph_zero, mul_zero, zero_sub, integral_const_mul, hsum_eq, neg_mul]
  have hjk_int : ∀ k j : Fin N, Integrable (fun η ↦ η k ^ 2 * ρ j (η j) * h η) μ := fun k j ↦
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
      ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2) (coordEmbed N hN2 j (ρ j))).integrable_mul
      (Lp.memLp h)).congr ((coeFn_coordEmbed N hN2 j (ρ j)).mono fun _ hη ↦ by
        simp only [Pi.mul_apply, hη])
  have hdiag_zero : ∀ k : Fin N, ∫ η, η k ^ 2 * ρ k (η k) * h η ∂μ = 0 := fun k ↦ by
    let Mk := mulBoundedOp μ (fun η : EuclideanSpace ℝ (Fin N) ↦ η k ^ 2) ((N : ℝ) ^ 2)
      (by positivity) ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2)
    have heq : ∫ η, η k ^ 2 * ρ k (η k) * h η ∂μ = ⟪coordEmbed N hN2 k (ρ k), Mk h⟫_ℝ := by
      rw [inner_mulBoundedOp_eq_integral]
      exact integral_congr_ae ((coeFn_coordEmbed N hN2 k (ρ k)).mono fun _ hη ↦ by
        dsimp only at hη ⊢; rw [hη])
    have hcomm := DFunLike.congr_fun (mulBoundedOp_coord_comm_coordProjOp N k (fun t : ℝ ↦ t ^ 2)
      ((N : ℝ) ^ 2) (by positivity) (measurable_id.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2)) h
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [heq, ← coordProjOp_coordEmbed N hN2 k (ρ k), coordProjOp_symm]
    change ⟪coordEmbed N hN2 k (ρ k), coordProjOp N k (Mk h)⟫_ℝ = 0
    rw [← hcomm, coordProjOp_trialH_eq_zero hN hf k, map_zero, inner_zero_right]
  have hoff_le : ∀ k : Fin N, ∀ j ∈ Finset.univ.erase k,
      |∫ η, η k ^ 2 * ρ j (η j) * h η ∂μ| ≤ Real.sqrt 24 * ‖ρ j‖ * ‖h‖ := fun k j hj ↦ by
    have hmem : MemLp (fun η : EuclideanSpace ℝ (Fin N) ↦ η k ^ 2 * ρ j (η j)) 2 μ :=
      (memLp_mul_of_ae_abs_le μ (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
        ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
        (ae_abs_coord_pow_le_simplex hN2 k 2) (coordEmbed N hN2 j (ρ j))).ae_eq
        ((coeFn_coordEmbed N hN2 j (ρ j)).mono fun _ hη ↦ by rw [hη])
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hmem (Lp.memLp h)
    rw [← norm_sq_eq_integral_sq h, Real.sqrt_sq (norm_nonneg h)] at hcs
    have hbd := Real.sqrt_le_sqrt (integral_coord_pow_four_mul_sq_le hN
      (Finset.ne_of_mem_erase hj) (ρ j))
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg (ρ j))] at hbd
    exact hcs.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg h))
  have hterm_k : ∀ k : Fin N, |∫ η, η k ^ 2 * (p η * h η) ∂μ| ≤
      Real.sqrt 24 * ‖h‖ * ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ := fun k ↦ by
    have hae : (fun η ↦ η k ^ 2 * (p η * h η)) =ᵐ[μ]
        fun η ↦ ∑ j : Fin N, η k ^ 2 * ρ j (η j) * h η := hp_coe.mono fun _ hη ↦ by
      dsimp only at hη ⊢; rw [hη, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [integral_congr_ae hae, (integral_finset_sum_fun Finset.univ fun j _ ↦ hjk_int k j).2,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hdiag_zero k, zero_add]
    calc |∑ j ∈ Finset.univ.erase k, ∫ η, η k ^ 2 * ρ j (η j) * h η ∂μ|
        ≤ ∑ j ∈ Finset.univ.erase k, |∫ η, η k ^ 2 * ρ j (η j) * h η ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, Real.sqrt 24 * ‖ρ j‖ * ‖h‖ :=
          Finset.sum_le_sum fun j hj ↦ hoff_le k j hj
      _ = Real.sqrt 24 * ‖h‖ * ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_er : ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ =
      ((N : ℝ) - 1) * ∑ j : Fin N, ‖ρ j‖ := by
    have hrow : ∀ k : Fin N, ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ = (∑ j : Fin N, ‖ρ j‖) - ‖ρ k‖ :=
      fun k ↦ by linarith [Finset.add_sum_erase Finset.univ (fun j ↦ ‖ρ j‖) (Finset.mem_univ k)]
    simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hsum_ρ : ∑ j : Fin N, ‖ρ j‖ ≤ Real.sqrt (N : ℝ) * (Real.sqrt 3 * ‖p‖) := by
    have hcs := sum_abs_le_sqrt_mul_sqrt_sum_sq (fun j ↦ ‖ρ j‖)
    simp only [abs_of_nonneg (norm_nonneg _)] at hcs
    have hchaos :=
      sum_norm_sq_le_three_mul_of_isCanonicalCoeff hN (trialRho_isCanonicalCoeff N hN f)
    rw [sum_coordEmbed_trialRho] at hchaos
    have hsq := Real.sqrt_le_sqrt hchaos
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg p)] at hsq
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  have hS_abs : |∑ k : Fin N, ∫ η, η k ^ 2 * (p η * h η) ∂μ| ≤
      ((N : ℝ) - 1) * Real.sqrt (N : ℝ) * (Real.sqrt 24 * Real.sqrt 3) * (‖h‖ * ‖p‖) := by
    calc |∑ k : Fin N, ∫ η, η k ^ 2 * (p η * h η) ∂μ|
        ≤ ∑ k : Fin N, Real.sqrt 24 * ‖h‖ * ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_k k)
      _ = Real.sqrt 24 * ‖h‖ * (((N : ℝ) - 1) * ∑ j : Fin N, ‖ρ j‖) := by
          rw [← Finset.mul_sum, hsum_er]
      _ ≤ Real.sqrt 24 * ‖h‖ * (((N : ℝ) - 1) * (Real.sqrt (N : ℝ) * (Real.sqrt 3 * ‖p‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ρ hNm1_pos.le) (by positivity)
      _ = _ := by ring
  have hsqrt72 : Real.sqrt 24 * Real.sqrt 3 ≤ 9 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hNm1_le : 1 / ((N : ℝ) - 1) ≤ (3 / 2 : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ hNm1_pos hNpos]; linarith
  have hamgm : ‖h‖ * ‖p‖ ≤ ‖f‖ ^ 2 / 2 := by
    nlinarith [norm_sq_trialP_add_norm_sq_trialH N hN f, sq_nonneg (‖h‖ - ‖p‖)]
  rw [hGph, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hγ.2]) (by positivity))]
  calc (1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2) * |∑ k : Fin N, ∫ η, η k ^ 2 * (p η * h η) ∂μ|
      ≤ 1 / ((N : ℝ) * ((N : ℝ) - 1) ^ 2) *
          (((N : ℝ) - 1) * Real.sqrt (N : ℝ) * 9 * (‖f‖ ^ 2 / 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith [hγ.1]) (by positivity))
          (hS_abs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt72 (by positivity))
            hamgm (by positivity) (by positivity))) (abs_nonneg _) (by positivity)
    _ = (9 / 2 : ℝ) * (1 / ((N : ℝ) - 1)) * (Real.sqrt (N : ℝ) / (N : ℝ)) * ‖f‖ ^ 2 := by
        field_simp [hNpos.ne', hNm1_pos.ne']
    _ ≤ (9 / 2 : ℝ) * ((3 / 2 : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) / (N : ℝ)) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNm1_le (by norm_num)) (by positivity)) (sq_nonneg _)
    _ = (27 / 4 : ℝ) * (1 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
        rw [← sq_div_sqrt_eq_rpow_three_halves hNpos]
        field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']; ring
    _ ≤ (7 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hNpos _).le) (sq_nonneg _)

private theorem integral_polyWeight_sub_one_sq_mul_orthoPoly_one_sq_le {γ : ℝ} {N : ℕ}
    (hN : 3 ≤ N) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t, (polyWeight γ N t - 1) ^ 2 * (orthoPoly N (by omega) 1 t) ^ 2 ∂marginalMeasure N ≤
      (29 / ((N : ℝ) - 1)) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hratio : ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hNm1_pos]; linarith
  have h4i := (memLp_pow_marginalMeasure hN2 4 1).integrable le_rfl
  have h6i := (memLp_pow_marginalMeasure hN2 6 1).integrable le_rfl
  have _ := isProbabilityMeasure_marginalMeasure hN2
  have h41 : Integrable (fun t : ℝ ↦ t ^ 4 + 1) (marginalMeasure N) :=
    h4i.add (integrable_const 1)
  have h61 : Integrable (fun t : ℝ ↦ (t ^ 6 + 1) / 4) (marginalMeasure N) :=
    (h6i.add (integrable_const 1)).div_const 4
  have hbound_int : Integrable (fun t : ℝ ↦
      (4 / ((N : ℝ) - 1) ^ 2) * ((t ^ 4 + 1) + (t ^ 6 + 1) / 4)) (marginalMeasure N) :=
    (h41.add h61).const_mul _
  have hpt : ∀ᵐ t ∂marginalMeasure N,
      (polyWeight γ N t - 1) ^ 2 * (orthoPoly N hN2 1 t) ^ 2 ≤
        (4 / ((N : ℝ) - 1) ^ 2) * ((t ^ 4 + 1) + (t ^ 6 + 1) / 4) := by
    filter_upwards [ae_mem_Icc_marginalMeasure hN2, coeFn_orthoPoly_one hN2] with t ht hϕ1
    rw [hϕ1, mul_pow, Real.sq_sqrt (by positivity), polyWeight_def]
    set x : ℝ := (1 - t) / ((N : ℝ) - 1)
    have hsub : 1 + γ * x - (1 - γ) * x ^ 2 - 1 = γ * x - (1 - γ) * x ^ 2 := by ring
    rw [hsub]
    have hsq1 : (γ * x - (1 - γ) * x ^ 2) ^ 2 ≤ 2 * (γ * x) ^ 2 + 2 * ((1 - γ) * x ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (γ * x + (1 - γ) * x ^ 2)]
    have hsq2 : (γ * x - (1 - γ) * x ^ 2) ^ 2 ≤ 2 * x ^ 2 + 2 * x ^ 4 := by
      rw [mul_pow, mul_pow] at hsq1
      have hγ2 : γ ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
      have h1γ2 : (1 - γ) ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have hx2 : x ^ 2 = (t - 1) ^ 2 / ((N : ℝ) - 1) ^ 2 := by
      dsimp only [x]; rw [div_pow]; congr 1; ring
    have hx4 : x ^ 4 = (t - 1) ^ 4 / ((N : ℝ) - 1) ^ 4 := by
      dsimp only [x]; rw [div_pow]; congr 1; ring
    have hdiv4 : (t - 1) ^ 6 / ((N : ℝ) - 1) ^ 2 ≤ (t - 1) ^ 6 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have hp4 : (t - 1) ^ 4 ≤ t ^ 4 + 1 := sub_one_pow_le_pow_add_one ht.1 4 ⟨2, rfl⟩
    have hp6 : (t - 1) ^ 6 ≤ t ^ 6 + 1 := sub_one_pow_le_pow_add_one ht.1 6 ⟨3, rfl⟩
    have hprod : (2 * x ^ 2 + 2 * x ^ 4) * (2 * (t - 1) ^ 2) =
        (4 / ((N : ℝ) - 1) ^ 2) * ((t - 1) ^ 4 + (t - 1) ^ 6 / ((N : ℝ) - 1) ^ 2) := by
      rw [hx2, hx4]; field_simp [hNm1_pos.ne']; ring
    calc (γ * x - (1 - γ) * x ^ 2) ^ 2 * (((N : ℝ) + 1) / ((N : ℝ) - 1) * (t - 1) ^ 2)
        ≤ (2 * x ^ 2 + 2 * x ^ 4) * (2 * (t - 1) ^ 2) :=
          mul_le_mul hsq2 (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))
            (by positivity) (by positivity)
      _ = (4 / ((N : ℝ) - 1) ^ 2) * ((t - 1) ^ 4 + (t - 1) ^ 6 / ((N : ℝ) - 1) ^ 2) := hprod
      _ ≤ (4 / ((N : ℝ) - 1) ^ 2) * ((t ^ 4 + 1) + (t ^ 6 + 1) / 4) :=
          mul_le_mul_of_nonneg_left (by
            linarith [div_le_div_of_nonneg_right hp6 (by norm_num : (0 : ℝ) ≤ 4)]) (by positivity)
  have hint_lhs : Integrable
      (fun t ↦ (polyWeight γ N t - 1) ^ 2 * (orthoPoly N hN2 1 t) ^ 2) (marginalMeasure N) :=
    hbound_int.mono' ((((measurable_polyWeight γ N).sub measurable_const).pow_const
      2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (orthoPoly N hN2 1)).pow 2))
      (hpt.mono fun _ h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact h)
  have h4le : ∫ t : ℝ, t ^ 4 ∂marginalMeasure N ≤ 24 :=
    (integral_pow_marginalMeasure_le_factorial hN2 4).trans_eq (by norm_num [Nat.factorial])
  have h6le : ∫ t : ℝ, t ^ 6 ∂marginalMeasure N ≤ 720 :=
    (integral_pow_marginalMeasure_le_factorial hN2 6).trans_eq (by norm_num [Nat.factorial])
  have h1 : ∫ _t : ℝ, (1 : ℝ) ∂marginalMeasure N = 1 := by simp
  refine (integral_mono_ae hint_lhs hbound_int hpt).trans ?_
  rw [integral_const_mul, integral_add h41 h61, integral_add h4i (integrable_const 1),
    integral_div, integral_add h6i (integrable_const 1), h1]
  calc (4 / ((N : ℝ) - 1) ^ 2) * (((∫ t : ℝ, t ^ 4 ∂marginalMeasure N) + 1) +
        ((∫ t : ℝ, t ^ 6 ∂marginalMeasure N) + 1) / 4)
      ≤ (4 / ((N : ℝ) - 1) ^ 2) * (821 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (29 / ((N : ℝ) - 1)) ^ 2 := by rw [div_pow]; field_simp [hNm1_pos.ne']; norm_num

private theorem abs_inner_trialG_polyWeightedProjOp_trialS_le {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    |⟪trialG N hN f, polyWeightedProjOp γ N (by omega) hγ (trialS N hN f)⟫_ℝ| ≤
      (66 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set g := trialG N hN f; set s := trialS N hN f
  let ψ := trialPsi N hN f; let α := trialAlpha N hN f
  have hterm_eq : ∀ k : Fin N,
      ∫ η, polyWeight γ N (η k) * ((coordProjOp N k g η) * (coordProjOp N k s η)) ∂μ =
        ((N : ℝ) / ((N : ℝ) - 1)) * ∫ η, polyWeight γ N (η k) * (g η * ψ k (η k)) ∂μ := fun k ↦ by
    have hwb := ae_abs_polyWeight_le_two hN hγ k
    let Mk := mulBoundedOp μ (fun η : EuclideanSpace ℝ (Fin N) ↦ polyWeight γ N (η k)) 2
      (by norm_num) ((measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable) hwb
    have hcomm := DFunLike.congr_fun (mulBoundedOp_coord_comm_coordProjOp N k (polyWeight γ N) 2
      (by norm_num) (measurable_polyWeight γ N) hwb) (coordEmbed N hN2 k (ψ k))
    simp only [ContinuousLinearMap.comp_apply, coordProjOp_coordEmbed] at hcomm
    have h1 : ∫ η, polyWeight γ N (η k) * ((coordProjOp N k g η) * (coordProjOp N k s η)) ∂μ =
        ((N : ℝ) / ((N : ℝ) - 1)) * ⟪coordProjOp N k g, Mk (coordEmbed N hN2 k (ψ k))⟫_ℝ := by
      rw [inner_mulBoundedOp_eq_integral, ← integral_const_mul, coordProjOp_trialS hN f k]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((N : ℝ) / ((N : ℝ) - 1)) (coordEmbed N hN2 k (ψ k)),
        coeFn_coordEmbed N hN2 k (ψ k)] with _ hsmul hcoe
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hcoe]; ring
    have h2 : ⟪coordProjOp N k g, Mk (coordEmbed N hN2 k (ψ k))⟫_ℝ =
        ⟪g, Mk (coordEmbed N hN2 k (ψ k))⟫_ℝ := by
      rw [coordProjOp_symm, ← hcomm]
    rw [h1, h2, inner_mulBoundedOp_eq_integral]; congr 1
    exact integral_congr_ae ((coeFn_coordEmbed N hN2 k (ψ k)).mono fun _ hcoe ↦ by
      dsimp only at hcoe ⊢; rw [hcoe]; ring)
  have hgs_sum : ∑ k : Fin N, ∫ η, g η * ψ k (η k) ∂μ = 0 := by
    have h0 : ⟪g, s⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_trialS_trialG N hN f
    rw [show s = ∑ k : Fin N, coordEmbed N hN2 k (ψ k) from trialS_def N hN f, inner_sum] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_coordEmbed N hN2 k (ψ k)).mono fun _ hcoe ↦ by
      dsimp only at hcoe ⊢; rw [Real.inner_apply, hcoe, mul_comm])
  have hrepr : ⟪g, polyWeightedProjOp γ N hN2 hγ s⟫_ℝ =
      (1 / ((N : ℝ) - 1)) *
        ∑ k : Fin N, ∫ η, ((polyWeight γ N (η k) - 1) * ψ k (η k)) * g η ∂μ := by
    rw [inner_polyWeightedProjOp_eq]
    have hsum1 : ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * ((coordProjOp N k g η) * (coordProjOp N k s η)) ∂μ =
        ((N : ℝ) / ((N : ℝ) - 1)) *
          ∑ k : Fin N, ∫ η, polyWeight γ N (η k) * (g η * ψ k (η k)) ∂μ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k
    rw [hsum1, ← mul_assoc, show (1 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 1)) = 1 / ((N : ℝ) - 1) by
        field_simp [hNpos.ne', hNm1_pos.ne']]
    congr 1
    rw [← sub_zero (∑ k : Fin N, ∫ η, polyWeight γ N (η k) * (g η * ψ k (η k)) ∂μ),
      ← hgs_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi1 : Integrable (fun η ↦ polyWeight γ N (η k) * (g η * ψ k (η k))) μ :=
      ((memLp_mul_of_ae_abs_le μ (fun η ↦ polyWeight γ N (η k)) 2
        ((measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)
        (ae_abs_polyWeight_le_two hN hγ k) (coordEmbed N hN2 k (ψ k))).integrable_mul
        (Lp.memLp g)).congr ((coeFn_coordEmbed N hN2 k (ψ k)).mono fun _ hcoe ↦ by
          simp only [Pi.mul_apply, hcoe]; ring)
    have hi2 : Integrable (fun η ↦ g η * ψ k (η k)) μ :=
      ((Lp.memLp g).integrable_mul (Lp.memLp (coordEmbed N hN2 k (ψ k)))).congr
        ((coeFn_coordEmbed N hN2 k (ψ k)).mono fun _ hcoe ↦ by simp only [Pi.mul_apply, hcoe])
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hterm_bd : ∀ k : Fin N,
      |∫ η, ((polyWeight γ N (η k) - 1) * ψ k (η k)) * g η ∂μ| ≤
        (29 / ((N : ℝ) - 1)) * |α k| * ‖g‖ := fun k ↦ by
    have hwb : ∀ᵐ η ∂μ, |polyWeight γ N (η k) - 1| ≤ 3 :=
      (ae_abs_polyWeight_le_two hN hγ k).mono fun _ h ↦ by
        have := abs_le.mp h; rw [abs_le]; constructor <;> linarith
    have hmem : MemLp (fun η : EuclideanSpace ℝ (Fin N) ↦
        (polyWeight γ N (η k) - 1) * ψ k (η k)) 2 μ :=
      (memLp_mul_of_ae_abs_le μ (fun η ↦ polyWeight γ N (η k) - 1) 3
        (((measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable).sub
          measurable_const) hwb (coordEmbed N hN2 k (ψ k))).ae_eq
        ((coeFn_coordEmbed N hN2 k (ψ k)).mono fun _ hcoe ↦ by rw [hcoe])
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hmem (Lp.memLp g)
    rw [← norm_sq_eq_integral_sq g, Real.sqrt_sq (norm_nonneg g)] at hcs
    have hmp := (measurePreserving_coordProj hN2 k).map_eq
    have haesm : AEStronglyMeasurable (fun t : ℝ ↦ ((polyWeight γ N t - 1) * ψ k t) ^ 2)
        (marginalMeasure N) := (((measurable_polyWeight γ N).sub
      measurable_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (ψ k))).pow 2
    have hmap := integral_map (μ := μ) (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).aemeasurable
      (f := fun t : ℝ ↦ ((polyWeight γ N t - 1) * ψ k t) ^ 2) (hmp.symm ▸ haesm)
    rw [hmp] at hmap
    have hint_eq : ∫ η, ((polyWeight γ N (η k) - 1) * ψ k (η k)) ^ 2 ∂μ =
        α k ^ 2 * ∫ t, (polyWeight γ N t - 1) ^ 2 * (orthoPoly N hN2 1 t) ^ 2
          ∂marginalMeasure N := by
      rw [← hmap, ← integral_const_mul]; refine integral_congr_ae ?_
      have hsm : (ψ k : ℝ → ℝ) =ᵐ[marginalMeasure N] fun t ↦ α k * (orthoPoly N hN2 1) t := by
        dsimp only [ψ, α]; rw [trialPsi_def]
        exact (Lp.coeFn_smul (trialAlpha N hN f k) (orthoPoly N hN2 1)).mono fun _ ht ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using ht
      filter_upwards [hsm] with _ ht; rw [ht]; ring
    have hsq_le : ∫ η, ((polyWeight γ N (η k) - 1) * ψ k (η k)) ^ 2 ∂μ ≤
        ((29 / ((N : ℝ) - 1)) * |α k|) ^ 2 := by
      rw [hint_eq, mul_pow, sq_abs, mul_comm (α k ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (integral_polyWeight_sub_one_sq_mul_orthoPoly_one_sq_le hN hγ) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))) (norm_nonneg g))
  have hsum_α : ∑ k : Fin N, |α k| ≤ Real.sqrt (N : ℝ) * (2 * ‖s‖) := by
    have hcs := sum_abs_le_sqrt_mul_sqrt_sum_sq α
    have hchaos :=
      sum_norm_sq_le_three_mul_of_isCanonicalCoeff hN (isCanonicalCoeff_trialPsi N hN f)
    rw [← trialS_def] at hchaos; simp only [norm_trialPsi, sq_abs] at hchaos
    have hrt := Real.sqrt_le_sqrt hchaos
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg s)] at hrt
    have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (hrt.trans (mul_le_mul_of_nonneg_right hsqrt3 (norm_nonneg s))) (Real.sqrt_nonneg _))
  have hNm1_sq_le : 1 / ((N : ℝ) - 1) ^ 2 ≤ (9 / 4 : ℝ) / ((N : ℝ) ^ 2) := by
    simpa only [sub_zero, one_mul, mul_one] using
      one_sub_mul_div_sub_one_sq_le (γ := 0) (C := 1) hN ⟨le_rfl, zero_le_one⟩ zero_le_one
  have hamgm : ‖g‖ * ‖s‖ ≤ ‖f‖ ^ 2 / 2 := by
    nlinarith [norm_sq_trial_decomp N hN f, sq_nonneg (‖g‖ - ‖s‖), sq_nonneg ‖trialH N hN f‖]
  rw [hrepr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((N : ℝ) - 1))]
  calc 1 / ((N : ℝ) - 1) * |∑ k : Fin N, ∫ η, ((polyWeight γ N (η k) - 1) * ψ k (η k)) * g η ∂μ|
      ≤ 1 / ((N : ℝ) - 1) * ∑ k : Fin N, ((29 / ((N : ℝ) - 1)) * |α k| * ‖g‖) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hterm_bd k)) (by positivity)
    _ = 29 * (1 / ((N : ℝ) - 1) ^ 2) * (‖g‖ * ∑ k : Fin N, |α k|) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; field_simp [hNm1_pos.ne']
    _ ≤ 29 * ((9 / 4 : ℝ) / ((N : ℝ) ^ 2)) * (‖g‖ * (Real.sqrt (N : ℝ) * (2 * ‖s‖))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNm1_sq_le (by norm_num))
          (mul_le_mul_of_nonneg_left hsum_α (norm_nonneg g)) (by positivity) (by positivity)
    _ = (261 / 2 : ℝ) * (Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) * (‖g‖ * ‖s‖) := by ring
    _ ≤ (261 / 2 : ℝ) * (Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) * (‖f‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = (261 / 4 : ℝ) * (1 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
        rw [← sq_div_sqrt_eq_rpow_three_halves hNpos]
        field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']; ring
    _ ≤ (66 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hNpos _).le) (sq_nonneg _)

private theorem integral_avg_sq_sub_one_pow_four_le {N : ℕ} (hN : 3 ≤ N) :
    ∫ η, ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 4 ∂uniformSimplexMeasure N 1 ≤
      15 ^ 4 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN; have hNpos : (0 : ℝ) < N := by linarith
  have _ := isProbabilityMeasure_marginalMeasure hN2
  have hpt : ∀ η : EuclideanSpace ℝ (Fin N),
      ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 4 ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 4 := fun η ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ η k ^ 2 - 1)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ (η k ^ 2 - 1) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1 h2
    have hsq1 : ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 2 ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 2 := by
      rw [mul_pow, one_div_pow]
      calc (1 / (N : ℝ) ^ 2) * (∑ k : Fin N, (η k ^ 2 - 1)) ^ 2
          ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 2 := by field_simp [hNpos.ne']
    have hsq2 : ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 2) ^ 2 ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 4 := by
      rw [show ∑ k : Fin N, ((η k ^ 2 - 1) ^ 2) ^ 2 = ∑ k : Fin N, (η k ^ 2 - 1) ^ 4 from
        Finset.sum_congr rfl fun _ _ ↦ by ring] at h2
      rw [mul_pow, one_div_pow]
      calc (1 / (N : ℝ) ^ 2) * (∑ k : Fin N, (η k ^ 2 - 1) ^ 2) ^ 2
          ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 4) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 4 := by field_simp [hNpos.ne']
    calc ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 4
        = (((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 2) ^ 2 := by ring
      _ ≤ ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq1 2
      _ ≤ (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1) ^ 4 := hsq2
  have hint_k : ∀ k : Fin N, Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ (η k ^ 2 - 1) ^ 4) μ :=
    fun k ↦ Integrable.of_bound ((((PiLp.continuous_apply 2 _ k).measurable.pow_const 2).sub
      measurable_const).pow_const 4).aestronglyMeasurable (((N : ℝ) ^ 2 + 1) ^ 4)
      ((ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun η hη ↦ by
        have hIcc := coord_mem_Icc hη k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show (η k ^ 2 - 1) ^ 4 = |η k ^ 2 - 1| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by nlinarith [hIcc.1, hIcc.2], by nlinarith [hIcc.1, hIcc.2]⟩) 4)
  obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_fun Finset.univ fun k _ ↦ hint_k k
  have hint_lhs : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
      ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 4) μ :=
    (hsum_int.const_mul (1 / (N : ℝ))).mono' (by fun_prop) (Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt η)
  have hmarg : ∀ k : Fin N, ∫ η, (η k ^ 2 - 1) ^ 4 ∂μ ≤ 15 ^ 4 := fun k ↦ by
    have hmap := integral_map (μ := μ)
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).aemeasurable
      (f := fun t : ℝ ↦ (t ^ 2 - 1) ^ 4) (by fun_prop)
    rw [(measurePreserving_coordProj hN2 k).map_eq] at hmap; rw [← hmap]
    have h8i := (memLp_pow_marginalMeasure hN2 8 1).integrable le_rfl
    have hpt_m : ∀ᵐ t ∂marginalMeasure N, (t ^ 2 - 1) ^ 4 ≤ t ^ 8 + 1 :=
      (ae_mem_Icc_marginalMeasure hN2).mono fun t _ ↦ by
        simpa only [show (t ^ 2) ^ 4 = t ^ 8 by ring] using
          sub_one_pow_le_pow_add_one (sq_nonneg t) 4 ⟨2, rfl⟩
    have hint_m : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 4) (marginalMeasure N) :=
      (h8i.add (integrable_const 1)).mono' (by fun_prop) (hpt_m.mono fun _ h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h)
    have h8le : ∫ t : ℝ, t ^ 8 ∂marginalMeasure N ≤ 40320 :=
      (integral_pow_marginalMeasure_le_factorial hN2 8).trans_eq (by norm_num [Nat.factorial])
    calc ∫ t, (t ^ 2 - 1) ^ 4 ∂marginalMeasure N
        ≤ ∫ t, (t ^ 8 + 1) ∂marginalMeasure N :=
          integral_mono_ae hint_m (h8i.add (integrable_const 1)) hpt_m
      _ = (∫ t : ℝ, t ^ 8 ∂marginalMeasure N) + 1 := by
          rw [integral_add h8i (integrable_const 1), integral_const]; simp
      _ ≤ 15 ^ 4 := by linarith
  calc ∫ η, ((1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)) ^ 4 ∂μ
      ≤ (1 / (N : ℝ)) * ∑ k : Fin N, ∫ η, (η k ^ 2 - 1) ^ 4 ∂μ := by
        rw [← hsum_eq, ← integral_const_mul]
        exact integral_mono_ae hint_lhs (hsum_int.const_mul _) (Filter.Eventually.of_forall hpt)
    _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (15 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hmarg k) (by positivity)
    _ = 15 ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

private theorem abs_integral_polyAvgWeight_trialG_trialS_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 → ∀ (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          |∫ η, polyAvgWeight γ N η * (trialG N hN f η * trialS N hN f η)
              ∂uniformSimplexMeasure N 1| ≤
            (C / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
  obtain ⟨Cs, hCs_nn, hCs⟩ := eLpNorm_four_trialS_le
  refine ⟨(135 / 8 : ℝ) * Cs, by positivity, fun N hN γ hγ f hf ↦ ?_⟩
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN; have hNpos : (0 : ℝ) < N := by linarith
  set g := trialG N hN f; set s := trialS N hN f
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ (1 / (N : ℝ)) * ∑ k : Fin N, (η k ^ 2 - 1)
  have hF_meas : Measurable F := measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2).sub measurable_const)
  have hF_bd : ∀ᵐ η ∂μ, |F η| ≤ (N : ℝ) ^ 2 + 1 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun η hη ↦ by
      dsimp only [F]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |∑ k : Fin N, (η k ^ 2 - 1)|
          ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, ((N : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ by
                have hIcc := coord_mem_Icc hη k
                exact abs_le.mpr ⟨by nlinarith [hIcc.1, hIcc.2], by nlinarith [hIcc.1, hIcc.2]⟩))
              (by positivity)
        _ = (N : ℝ) ^ 2 + 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
  have hgs_zero : ∫ η, g η * s η ∂μ = 0 := by
    have h0 : ⟪g, s⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_trialS_trialG N hN f
    rw [L2.inner_def] at h0
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.inner_apply, mul_comm])).trans h0
  have hint_gs : Integrable (fun η ↦ g η * s η) μ :=
    ((Lp.memLp g).integrable_mul (Lp.memLp s)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply])
  have hFs_memLp : MemLp (fun η ↦ F η * s η) 2 μ :=
    memLp_mul_of_ae_abs_le μ F ((N : ℝ) ^ 2 + 1) hF_meas hF_bd s
  have hint_Fgs : Integrable (fun η ↦ F η * (g η * s η)) μ :=
    (hFs_memLp.integrable_mul (Lp.memLp g)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hrew : ∫ η, polyAvgWeight γ N η * (g η * s η) ∂μ =
      -((1 - γ) / ((N : ℝ) - 1) ^ 2) * ∫ η, (F η * s η) * g η ∂μ := by
    have hae : (fun η ↦ polyAvgWeight γ N η * (g η * s η)) =ᵐ[μ]
        fun η ↦ g η * s η - ((1 - γ) / ((N : ℝ) - 1) ^ 2) * (F η * (g η * s η)) :=
      (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
        dsimp only [F]; rw [polyAvgWeight_eq_sum_sq γ hN2 hη]; ring
    rw [integral_congr_ae hae, integral_sub hint_gs (hint_Fgs.const_mul _), hgs_zero, zero_sub,
      integral_const_mul, neg_mul]
    congr 2; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hcs1 : |∫ η, (F η * s η) * g η ∂μ| ≤ Real.sqrt (∫ η, F η ^ 2 * s η ^ 2 ∂μ) * ‖g‖ := by
    have h := abs_integral_mul_le_sqrt_mul_sqrt hFs_memLp (Lp.memLp g)
    rw [← norm_sq_eq_integral_sq g, Real.sqrt_sq (norm_nonneg g)] at h
    exact h.trans_eq (by
      congr 2; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  have hF2_memLp : MemLp (fun η ↦ F η ^ 2) 2 μ :=
    MemLp.of_bound (hF_meas.pow_const 2).aestronglyMeasurable (((N : ℝ) ^ 2 + 1) ^ 2)
      (hF_bd.mono fun _ hη ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hη 2)
  have hs2_memLp : MemLp (fun η ↦ s η ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable s).pow 2)).mpr
      (((memLp_four_trialS hN f).integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [Pi.pow_apply, Real.norm_eq_abs, abs_pow]; ring))
  have hcs2 : ∫ η, F η ^ 2 * s η ^ 2 ∂μ ≤
      Real.sqrt (∫ η, F η ^ 4 ∂μ) * Real.sqrt (∫ η, s η ^ 4 ∂μ) :=
    ((le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hF2_memLp hs2_memLp)).trans_eq (by
      congr 1 <;> exact congrArg Real.sqrt
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)))
  have hs4_eq : ∫ η, s η ^ 4 ∂μ =
      ((eLpNorm (s : EuclideanSpace ℝ (Fin N) → ℝ) 4 μ).toReal) ^ 4 := by
    have hint_s4 : Integrable (fun η ↦ s η ^ 4) μ :=
      ((memLp_four_trialS hN f).integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun η ↦ by
          dsimp only; rw [Real.norm_eq_abs,
            show |s η| ^ 4 = (|s η| ^ 2) ^ 2 by ring, sq_abs]; ring)
    have hlint : ∫⁻ η, ‖s η‖ₑ ^ (4 : ℝ) ∂μ = ENNReal.ofReal (∫ η, s η ^ 4 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_s4
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun η ↦ ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        show |s η| ^ 4 = (|s η| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div, hlint,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]; norm_num
  have hs4_le : Real.sqrt (∫ η, s η ^ 4 ∂μ) ≤ (Cs * Real.sqrt (N : ℝ) * ‖s‖) ^ 2 := by
    rw [hs4_eq, show ((eLpNorm (s : EuclideanSpace ℝ (Fin N) → ℝ) 4 μ).toReal) ^ 4 =
        (((eLpNorm (s : EuclideanSpace ℝ (Fin N) → ℝ) 4 μ).toReal) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hCs N hN f hf) 2
  have hF4_le : Real.sqrt (∫ η, F η ^ 4 ∂μ) ≤ 15 ^ 2 :=
    (Real.sqrt_le_sqrt (integral_avg_sq_sub_one_pow_four_le hN)).trans_eq (by
      rw [show (15 : ℝ) ^ 4 = ((15 : ℝ) ^ 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hFs_sqrt : Real.sqrt (∫ η, F η ^ 2 * s η ^ 2 ∂μ) ≤ 15 * (Cs * Real.sqrt (N : ℝ) * ‖s‖) :=
    (Real.sqrt_le_sqrt (hcs2.trans ((mul_le_mul hF4_le hs4_le (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (mul_pow _ _ 2).symm))).trans_eq (Real.sqrt_sq (by positivity))
  have h1γ : (1 - γ) / ((N : ℝ) - 1) ^ 2 ≤ (9 / 4 : ℝ) / ((N : ℝ) ^ 2) := by
    simpa only [mul_one] using one_sub_mul_div_sub_one_sq_le (C := 1) hN hγ zero_le_one
  have hamgm : ‖s‖ * ‖g‖ ≤ ‖f‖ ^ 2 / 2 := by
    nlinarith [norm_sq_trial_decomp N hN f, sq_nonneg (‖s‖ - ‖g‖), sq_nonneg ‖trialH N hN f‖]
  rw [hrew, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hγ.2]) (sq_nonneg _))]
  calc (1 - γ) / ((N : ℝ) - 1) ^ 2 * |∫ η, (F η * s η) * g η ∂μ|
      ≤ ((9 / 4 : ℝ) / ((N : ℝ) ^ 2)) * (15 * (Cs * Real.sqrt (N : ℝ) * ‖s‖) * ‖g‖) :=
        mul_le_mul h1γ (hcs1.trans (mul_le_mul_of_nonneg_right hFs_sqrt (norm_nonneg g)))
          (abs_nonneg _) (by positivity)
    _ = ((135 / 4 : ℝ) * Cs) * (Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) * (‖s‖ * ‖g‖) := by ring
    _ ≤ ((135 / 4 : ℝ) * Cs) * (Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) * (‖f‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = (((135 / 8 : ℝ) * Cs) / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
        rw [← sq_div_sqrt_eq_rpow_three_halves hNpos]
        field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']; ring

/-- Lemma `\label{almorth}` (equation `\label{wabnd17}`): there exists an absolute constant
`C ≥ 0` independent of `N` and `γ` such that for all `3 ≤ N`, `γ ∈ [0, 1]`, and `f ⊥ 1`,
`2 |G̃_{γ,N}(p, h)| + 2 |G̃_{γ,N}(g, s)| ≤ (C / N ^ (3 / 2)) ‖f‖²`. -/
theorem polyReducedForm_cross_terms_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          2 * |polyReducedForm γ N (by omega) hγ (trialP N hN f) (trialH N hN f)| +
            2 * |polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialS N hN f)| ≤
              (C / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
  obtain ⟨Cw, hCw_nn, hCw⟩ := abs_integral_polyAvgWeight_trialG_trialS_le
  refine ⟨2 * (7 + 66 + Cw), by positivity, fun N hN γ hγ f hf ↦ ?_⟩
  have h1 := abs_polyReducedForm_trialP_trialH_le hN hγ hf
  have h2 := abs_inner_trialG_polyWeightedProjOp_trialS_le hN hγ f
  have h3 := hCw N hN γ hγ f hf
  have hgs : |polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialS N hN f)| ≤
      ((66 + Cw) / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by
    rw [polyReducedForm_def]
    have htri := abs_sub
      (∫ η, polyAvgWeight γ N η * (trialG N hN f η * trialS N hN f η) ∂uniformSimplexMeasure N 1)
      ⟪trialG N hN f, polyWeightedProjOp γ N (by omega) hγ (trialS N hN f)⟫_ℝ
    have heq : (66 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 +
        (Cw / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 =
        ((66 + Cw) / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by ring
    linarith
  have heq : 2 * ((7 / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2) +
      2 * (((66 + Cw) / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2) =
      (2 * (7 + 66 + Cw) / ((N : ℝ) ^ ((3 : ℝ) / 2))) * ‖f‖ ^ 2 := by ring
  linarith

end AlmostOrthogonality

/-! ### Repaired Lemma `\label{HHBND}` and Erratum #4 counterexample -/

section NonAdditiveBound

/-- Repaired Lemma `\label{HHBND}` (equation `\label{HHBND1}`): for `3 ≤ N`, `γ ∈ [0, 1]`, and
`f ⊥ 1`, `‖h‖² (1 - (1 - γ) / (N - 1)) ≤ G̃_{γ,N}(h, h)`. -/
theorem polyReducedForm_trialH_ge {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {f : EnergySpace N 1} (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    ‖trialH N hN f‖ ^ 2 * (1 - (1 - γ) / ((N : ℝ) - 1)) ≤
      polyReducedForm γ N (by omega) hγ (trialH N hN f) (trialH N hN f) := by
  let μ := uniformSimplexMeasure N 1; set h := trialH N hN f
  rw [polyReducedForm_def, polyWeightedProjOp_trialH_eq_zero hN hγ hf, inner_zero_right, sub_zero]
  calc ‖h‖ ^ 2 * (1 - (1 - γ) / ((N : ℝ) - 1))
      = ∫ η, (1 - (1 - γ) / ((N : ℝ) - 1)) * h η ^ 2 ∂μ := by
        rw [norm_sq_eq_integral_sq, integral_const_mul, mul_comm]
    _ ≤ ∫ η, polyAvgWeight γ N η * (h η * h η) ∂μ := by
        refine integral_mono_ae ((Lp.memLp h).integrable_sq.const_mul _)
          (integrable_polyAvgWeight_mul_pair (by omega : 2 ≤ N) hγ h h) ?_
        filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
          with η hη
        rw [← sq]
        exact mul_le_mul_of_nonneg_right (polyAvgWeight_ge (by omega) hγ hη) (sq_nonneg _)

/-- Erratum #4 counterexample to the literal inequality `\label{HHBND1}`: for every `3 ≤ N` and
`γ ∈ [0, 1)`, there exists `f ⊥ 1` with `h = trialH N hN f ≠ 0` such that
`G̃_{γ,N}(h, h) < ‖h‖² (1 - (γ - 1) / (N - 1))`. -/
theorem hhbnd_literal_counterexample {N : ℕ} (hN : 3 ≤ N) {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ f : EnergySpace N 1, ⟪f, constOne N 1⟫_ℝ = 0 ∧ trialH N hN f ≠ 0 ∧
      polyReducedForm γ N (by omega) ⟨hγ.1, hγ.2.le⟩ (trialH N hN f) (trialH N hN f) <
        ‖trialH N hN f‖ ^ 2 * (1 - (γ - 1) / ((N : ℝ) - 1)) := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hγIcc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1, hγ.2.le⟩
  obtain ⟨g, hg_ne, hg_eig⟩ := exists_eigenvec_zero_weightedProjOp_zero hN
  rw [zero_smul] at hg_eig
  have hPk : ∀ k : Fin N, coordProjOp N k g = 0 := by
    have h0 : ⟪g, weightedProjOp 0 N hN2 le_rfl g⟫_ℝ = 0 := by rw [hg_eig, inner_zero_right]
    rw [inner_weightedProjOp_self_eq] at h0
    have hsum0 : ∑ k : Fin N, ∫ η, sliceWeight 0 N (η k) * (coordProjOp N k g η) ^ 2 ∂μ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity : (0 : ℝ) < 1 / (N : ℝ)).ne'
    have hterm_eq : ∀ k : Fin N,
        ∫ η, sliceWeight 0 N (η k) * (coordProjOp N k g η) ^ 2 ∂μ = ‖coordProjOp N k g‖ ^ 2 :=
      fun k ↦ by
        rw [norm_sq_eq_integral_sq]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [sliceWeight_zero_exponent, one_mul])
    simp only [hterm_eq] at hsum0
    intro k
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg ‖coordProjOp N j g‖).mp hsum0 k (Finset.mem_univ k)))
  have hg_orth1 : ⟪g, constOne N 1⟫_ℝ = 0 := by
    let k0 : Fin N := ⟨0, by omega⟩
    rw [← coordProjOp_constOne N k0, ← coordProjOp_symm, hPk k0, inner_zero_left]
  have hg_mem_orth : g ∈ (additiveSubspace N hN2 ⊔ (ℝ ∙ constOne N 1))ᗮ := by
    rw [orthogonal_additiveSubspace_sup_constOne hN2, Submodule.mem_iInf]
    intro k; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hPk k
  have hp0 : trialP N hN g = 0 := by
    have hpg : ⟪trialP N hN g, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg_mem_orth (trialP N hN g)
        (Submodule.mem_sup_left (trialP_mem_additiveSubspace N hN g))
    have hdecomp : trialP N hN g = g - trialH N hN g := by rw [trialH_def, sub_sub_cancel]
    have hsq : ‖trialP N hN g‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪trialP N hN g, trialP N hN g⟫_ℝ = ⟪trialP N hN g, g - trialH N hN g⟫_ℝ by
          rw [← hdecomp],
        inner_sub_right, hpg, inner_trialP_trialH, sub_self]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hh_eq : trialH N hN g = g := by rw [trialH_def, hp0, sub_zero]
  refine ⟨g, hg_orth1, by rwa [hh_eq], ?_⟩
  rw [hh_eq]
  change polyReducedForm γ N hN2 hγIcc g g < ‖g‖ ^ 2 * (1 - (γ - 1) / ((N : ℝ) - 1))
  rw [polyReducedForm_def]
  have hPtg : polyWeightedProjOp γ N hN2 hγIcc g = 0 := by
    rw [← hh_eq]; exact polyWeightedProjOp_trialH_eq_zero hN hγIcc hg_orth1
  rw [hPtg, inner_zero_right, sub_zero]
  have hle : ∫ η, polyAvgWeight γ N η * (g η * g η) ∂μ ≤ ‖g‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq]
    refine integral_mono_ae (integrable_polyAvgWeight_mul_pair hN2 hγIcc g g)
      (Lp.memLp g).integrable_sq ?_
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
      with η hη
    rw [← sq]
    exact (mul_le_mul_of_nonneg_right (polyAvgWeight_le_one hN2 hγIcc hη) (sq_nonneg _)).trans_eq
      (one_mul _)
  have hnorm_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  have hfac_gt : 1 < 1 - (γ - 1) / ((N : ℝ) - 1) := by
    have hpos : 0 < (1 - γ) / ((N : ℝ) - 1) := div_pos (by linarith [hγ.2]) (by linarith)
    linarith [show 1 - (γ - 1) / ((N : ℝ) - 1) = 1 + (1 - γ) / ((N : ℝ) - 1) by ring]
  nlinarith

end NonAdditiveBound

/-! ### Diagonal lower bounds on `g` and `s` (Lemmas `\label{GGBND}` and `\label{SSBND}`) -/

section DiagonalBounds

/-- Pointwise quadratic-weight upper bound from the proof of Lemma `\label{GGBND}`
(equation `\label{GGBND2S}`): for `2 ≤ N`, `γ ∈ [0, 1]`, and `η ∈ [0, N]`,
`((1 - γ) / (N - 1)²) η² + m_N^{(γ)}(η) ≤ 1 + 6 / N`. -/
theorem polyWeight_add_quad_le {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) N) :
    ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η ^ 2 + polyWeight γ N η ≤ 1 + 6 / (N : ℝ) := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let y : ℝ := η / ((N : ℝ) - 1)
  have hy0 : 0 ≤ y := div_nonneg hη.1 hNm1.le
  have hyU : y ≤ (N : ℝ) / ((N : ℝ) - 1) := div_le_div_of_nonneg_right hη.2 hNm1.le
  have hid : ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η ^ 2 + polyWeight γ N η =
      1 + γ / ((N : ℝ) - 1) - (1 - γ) / ((N : ℝ) - 1) ^ 2 +
        ((1 - γ) * 2 / ((N : ℝ) - 1) - γ) * y := by
    rw [polyWeight_def]; dsimp only [y]; field_simp [hNm1.ne']; ring
  rw [hid]
  by_cases hsign : (1 - γ) * 2 / ((N : ℝ) - 1) - γ ≤ 0
  · have hterm1 := mul_nonpos_of_nonpos_of_nonneg hsign hy0
    have hterm2 : 0 ≤ (1 - γ) / ((N : ℝ) - 1) ^ 2 := div_nonneg (by linarith [hγ.2]) (sq_nonneg _)
    have hterm3 : γ / ((N : ℝ) - 1) ≤ 6 / (N : ℝ) :=
      (div_le_div_of_nonneg_right hγ.2 hNm1.le).trans
        ((div_le_div_iff₀ hNm1 hNpos).mpr (by linarith))
    linarith
  · push Not at hsign
    have hstep1 : 1 + γ / ((N : ℝ) - 1) - (1 - γ) / ((N : ℝ) - 1) ^ 2 +
          ((1 - γ) * 2 / ((N : ℝ) - 1) - γ) * y ≤
        (1 - γ) * (1 + (2 * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) := by
      have halg : 1 + γ / ((N : ℝ) - 1) - (1 - γ) / ((N : ℝ) - 1) ^ 2 +
            ((1 - γ) * 2 / ((N : ℝ) - 1) - γ) * ((N : ℝ) / ((N : ℝ) - 1)) =
          (1 - γ) * (1 + (2 * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) := by
        field_simp [hNm1.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hyU hsign.le]
    have hfrac : (2 * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2 ≤ 6 / (N : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hNm1) hNpos]; nlinarith
    have hbound : (1 - γ) * (1 + (2 * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) ≤ 1 + 6 / (N : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hγ.2])).trans
        ((mul_le_mul_of_nonneg_right (by linarith [hγ.1]) (by positivity)).trans_eq (one_mul _))
    linarith

private theorem integral_polyAvgWeight_sub_coord_le {γ C₁ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (U : EnergySpace N 1) (u : Fin N → MarginalSpace N)
    (hgv : ∑ k : Fin N, ∫ η, η k ^ 2 * U η ^ 2 ∂uniformSimplexMeasure N 1 ≤
      ∑ k : Fin N, ∫ η, (u k (η k)) ^ 2 * η k ^ 2 ∂uniformSimplexMeasure N 1 +
        C₁ * (N : ℝ) * ‖U‖ ^ 2) :
    ‖U‖ ^ 2 - (1 / (N : ℝ)) * ∑ k : Fin N,
          ∫ η, ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (u k (η k)) ^ 2
            ∂uniformSimplexMeasure N 1 -
        ((1 - γ) * C₁ / ((N : ℝ) - 1) ^ 2) * ‖U‖ ^ 2 ≤
      ∫ η, polyAvgWeight γ N η * (U η * U η) ∂uniformSimplexMeasure N 1 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hint_k : ∀ k : Fin N, Integrable (fun η ↦ η k ^ 2 * U η ^ 2) μ := fun k ↦
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
      ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2) U).integrable_mul (Lp.memLp U)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_fun Finset.univ fun k _ ↦ hint_k k
  have hae : (fun η ↦ polyAvgWeight γ N η * (U η * U η)) =ᵐ[μ]
      fun η ↦ (1 + (1 - γ) / ((N : ℝ) - 1) ^ 2) * U η ^ 2 -
        ((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) * ∑ k : Fin N, η k ^ 2 * U η ^ 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
      dsimp only
      rw [polyAvgWeight_eq_sum_sq γ hN2 hη, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      field_simp [hNpos.ne', hNm1_pos.ne']; ring
  have hW : ‖U‖ ^ 2 - ((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) *
      ∑ k : Fin N, ∫ η, η k ^ 2 * U η ^ 2 ∂μ ≤ ∫ η, polyAvgWeight γ N η * (U η * U η) ∂μ := by
    rw [integral_congr_ae hae, integral_sub ((Lp.memLp U).integrable_sq.const_mul _)
      (hsum_int.const_mul _), integral_const_mul, ← norm_sq_eq_integral_sq, integral_const_mul,
      hsum_eq]
    have hnn : 0 ≤ (1 - γ) / ((N : ℝ) - 1) ^ 2 * ‖U‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith [hγ.2]) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgv
    (div_nonneg (by linarith [hγ.2]) (by positivity) :
      0 ≤ (1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2))
  have hrew1 : ((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) *
      ∑ k : Fin N, ∫ η, (u k (η k)) ^ 2 * η k ^ 2 ∂μ =
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (u k (η k)) ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      field_simp [hNpos.ne', hNm1_pos.ne'])
  have hrew2 : ((1 - γ) / ((N : ℝ) * ((N : ℝ) - 1) ^ 2)) * (C₁ * (N : ℝ) * ‖U‖ ^ 2) =
      ((1 - γ) * C₁ / ((N : ℝ) - 1) ^ 2) * ‖U‖ ^ 2 := by field_simp [hNpos.ne', hNm1_pos.ne']
  linarith

private theorem sum_integral_quad_add_polyWeight_le {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (u : Fin N → MarginalSpace N) :
    (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (u k (η k)) ^ 2
          ∂uniformSimplexMeasure N 1 +
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * (u k (η k)) ^ 2 ∂uniformSimplexMeasure N 1 ≤
      (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ∑ k : Fin N, ‖u k‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hi1 : Integrable (fun η ↦ ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (u k (η k)) ^ 2) μ :=
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2)
      (((1 - γ) / ((N : ℝ) - 1) ^ 2) * (N : ℝ) ^ 2)
      (measurable_const.mul ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2))
      ((ae_abs_coord_pow_le_simplex hN2 k 2).mono fun _ h ↦ by
        rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith [hγ.2]) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left h (div_nonneg (by linarith [hγ.2]) (sq_nonneg _)))
      (coordEmbed N hN2 k (u k))).integrable_mul (Lp.memLp (coordEmbed N hN2 k (u k)))).congr
      ((coeFn_coordEmbed N hN2 k (u k)).mono fun _ h ↦ by simp only [Pi.mul_apply, h]; ring)
  have hi2 : Integrable (fun η ↦ polyWeight γ N (η k) * (u k (η k)) ^ 2) μ :=
    ((memLp_mul_of_ae_abs_le μ (fun η ↦ polyWeight γ N (η k)) 2
      ((measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)
      (ae_abs_polyWeight_le_two hN hγ k) (coordEmbed N hN2 k (u k))).integrable_mul
      (Lp.memLp (coordEmbed N hN2 k (u k)))).congr
      ((coeFn_coordEmbed N hN2 k (u k)).mono fun _ h ↦ by simp only [Pi.mul_apply, h]; ring)
  have hint_u : Integrable (fun η ↦ (u k (η k)) ^ 2) μ :=
    ((Lp.memLp (coordEmbed N hN2 k (u k))).integrable_sq).congr
      ((coeFn_coordEmbed N hN2 k (u k)).mono fun _ h ↦ by dsimp only; rw [h])
  calc (∫ η, ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (u k (η k)) ^ 2 ∂μ) +
        ∫ η, polyWeight γ N (η k) * (u k (η k)) ^ 2 ∂μ
      = ∫ η, (((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 + polyWeight γ N (η k)) *
          (u k (η k)) ^ 2 ∂μ := by
        rw [← integral_add hi1 hi2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ ≤ ∫ η, (1 + 6 / (N : ℝ)) * (u k (η k)) ^ 2 ∂μ := by
        refine integral_mono_ae ((hi1.add hi2).congr (Filter.Eventually.of_forall fun _ ↦ by
          simp only [Pi.add_apply]; ring)) (hint_u.const_mul _) ?_
        filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
          with η hη
        exact mul_le_mul_of_nonneg_right (polyWeight_add_quad_le hN2 hγ (coord_mem_Icc hη k))
          (sq_nonneg _)
    _ = (1 + 6 / (N : ℝ)) * ‖u k‖ ^ 2 := by
        rw [integral_const_mul, ← (coordEmbed N hN2 k).norm_map, norm_sq_eq_integral_sq]
        exact congrArg ((1 + 6 / (N : ℝ)) * ·) (integral_congr_ae
          ((coeFn_coordEmbed N hN2 k (u k)).mono fun _ h ↦ by dsimp only; rw [h]))

/-- Lemma `\label{GGBND}` (equation `\label{GGBND1}`): there exists an absolute constant `C ≥ 0`
independent of `N` and `γ` such that for all `3 ≤ N`, `γ ∈ [0, 1]`, and `f ⊥ 1`,
`‖g‖² (1 - 1 / N - C / N²) ≤ G̃_{γ,N}(g, g)`. -/
theorem polyReducedForm_trialG_ge :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          ‖trialG N hN f‖ ^ 2 * (1 - 1 / (N : ℝ) - C / ((N : ℝ) ^ 2)) ≤
            polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialG N hN f) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := sum_integral_sq_mul_trialG_sq_le
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := inner_polyWeightedProjOp_trialG_le
  refine ⟨(9 / 4 : ℝ) * C₁ + C₂ + 24, by positivity, fun N hN γ hγ f hf ↦ ?_⟩
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set g := trialG N hN f; let φ := trialPhi N hN f
  have hW_step := integral_polyAvgWeight_sub_coord_le hN hγ g φ (hC₁ N hN f hf)
  have hP := hC₂ N hN γ hγ f hf
  have hsum_bd := sum_integral_quad_add_polyWeight_le hN hγ φ
  have hchaos : ∑ k : Fin N, ‖φ k‖ ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 2)) * ‖g‖ ^ 2 := by
    simpa only [g, trialG_def] using
      sum_norm_sq_le_of_isCanonicalCoeff hN (isCanonicalCoeff_trialPhi N hN f)
  have hcoeff1 : (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 2)) ≤
      1 / (N : ℝ) + 24 / ((N : ℝ) ^ 2) := by
    rw [show (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 2)) =
        ((N : ℝ) + 6) / ((N : ℝ) * ((N : ℝ) - 2)) by field_simp [hNpos.ne', hNm2_pos.ne'],
      show 1 / (N : ℝ) + 24 / ((N : ℝ) ^ 2) = ((N : ℝ) + 24) / ((N : ℝ) ^ 2) by
        field_simp [hNpos.ne'],
      div_le_div_iff₀ (mul_pos hNpos hNm2_pos) (sq_pos_of_pos hNpos)]
    nlinarith
  have hcoeff2 := one_sub_mul_div_sub_one_sq_le hN hγ hC₁_nn
  have hquad_le : (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ∑ k : Fin N, ‖φ k‖ ^ 2 ≤
      (1 / (N : ℝ) + 24 / ((N : ℝ) ^ 2)) * ‖g‖ ^ 2 :=
    calc (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ∑ k : Fin N, ‖φ k‖ ^ 2
        ≤ (1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * (((N : ℝ) / ((N : ℝ) - 2)) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hchaos (by positivity)
      _ = ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 2))) * ‖g‖ ^ 2 := by ring
      _ ≤ (1 / (N : ℝ) + 24 / ((N : ℝ) ^ 2)) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
  rw [polyReducedForm_def]
  have hfinal : ‖g‖ ^ 2 * (1 - 1 / (N : ℝ) - ((9 / 4 : ℝ) * C₁ + C₂ + 24) / ((N : ℝ) ^ 2)) =
      ‖g‖ ^ 2 - (1 / (N : ℝ) + 24 / ((N : ℝ) ^ 2)) * ‖g‖ ^ 2 -
        (((9 / 4 : ℝ) * C₁) / ((N : ℝ) ^ 2)) * ‖g‖ ^ 2 - (C₂ / ((N : ℝ) ^ 2)) * ‖g‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖g‖]

/-- Lemma `\label{SSBND}` (equation `\label{SSBND1}`): there exists an absolute constant `C ≥ 0`
independent of `N` and `γ` such that for all `3 ≤ N`, `γ ∈ [0, 1]`, and `f ⊥ 1`,
`‖s‖² (1 - 1 / N - C / N²) ≤ G̃_{γ,N}(s, s)`. -/
theorem polyReducedForm_trialS_ge :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          ‖trialS N hN f‖ ^ 2 * (1 - 1 / (N : ℝ) - C / ((N : ℝ) ^ 2)) ≤
            polyReducedForm γ N (by omega) hγ (trialS N hN f) (trialS N hN f) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := sum_integral_sq_mul_trialS_sq_le
  refine ⟨(9 / 4 : ℝ) * C₁ + 60, by positivity, fun N hN γ hγ f hf ↦ ?_⟩
  let μ := uniformSimplexMeasure N 1
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN; have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set s := trialS N hN f; let ψ := trialPsi N hN f
  have hW_step := integral_polyAvgWeight_sub_coord_le hN hγ s ψ (hC₁ N hN f hf)
  have hP := inner_polyWeightedProjOp_trialS_eq (γ := γ) hN hγ f
  have hratio_ge : (1 : ℝ) ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / ((N : ℝ) - 1) := (one_le_div hNm1_pos).mpr (by linarith)
    nlinarith
  have hnn_int : 0 ≤ (1 / (N : ℝ)) * ∑ k : Fin N,
      ∫ η, ((1 - γ) / ((N : ℝ) - 1) ^ 2) * η k ^ 2 * (ψ k (η k)) ^ 2 ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (div_nonneg (by linarith [hγ.2]) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _))
  have hscale := (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hratio_ge hnn_int)
  have hsum_bd := mul_le_mul_of_nonneg_left (sum_integral_quad_add_polyWeight_le hN hγ ψ)
    (sq_nonneg ((N : ℝ) / ((N : ℝ) - 1)))
  rw [mul_add] at hsum_bd
  have hchaos : ∑ k : Fin N, ‖ψ k‖ ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 2)) * ‖s‖ ^ 2 := by
    simpa only [s, trialS_def] using
      sum_norm_sq_le_of_isCanonicalCoeff hN (isCanonicalCoeff_trialPsi N hN f)
  have hcoeff1 : ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ))) *
      ((N : ℝ) / ((N : ℝ) - 2)) ≤ 1 / (N : ℝ) + 60 / ((N : ℝ) ^ 2) := by
    rw [show ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ))) *
        ((N : ℝ) / ((N : ℝ) - 2)) =
        ((N : ℝ) * ((N : ℝ) + 6)) / (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2)) by
          field_simp [hNpos.ne', hNm1_pos.ne', hNm2_pos.ne'],
      show 1 / (N : ℝ) + 60 / ((N : ℝ) ^ 2) = ((N : ℝ) + 60) / ((N : ℝ) ^ 2) by
        field_simp [hNpos.ne'],
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hNm1_pos) hNm2_pos) (sq_pos_of_pos hNpos)]
    set x : ℝ := (N : ℝ) - 3; have hx : 0 ≤ x := by linarith
    have hpoly : ((N : ℝ) + 60) * (((N : ℝ) - 1) ^ 2 * ((N : ℝ) - 2)) -
        ((N : ℝ) * ((N : ℝ) + 6)) * ((N : ℝ) ^ 2) =
        50 * x ^ 3 + 215 * x ^ 2 + 238 * x + 9 := by dsimp only [x]; ring
    have hpos : 0 ≤ 50 * x ^ 3 + 215 * x ^ 2 + 238 * x + 9 := by positivity
    linarith
  have hcoeff2 := one_sub_mul_div_sub_one_sq_le hN hγ hC₁_nn
  have hquad_le : ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 *
        ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ∑ k : Fin N, ‖ψ k‖ ^ 2) ≤
      (1 / (N : ℝ) + 60 / ((N : ℝ) ^ 2)) * ‖s‖ ^ 2 :=
    calc ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 *
            ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * ∑ k : Fin N, ‖ψ k‖ ^ 2)
        ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 *
            ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ)) * (((N : ℝ) / ((N : ℝ) - 2)) * ‖s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchaos (by positivity))
            (sq_nonneg _)
      _ = (((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * ((1 / (N : ℝ)) * (1 + 6 / (N : ℝ))) *
            ((N : ℝ) / ((N : ℝ) - 2))) * ‖s‖ ^ 2 := by ring
      _ ≤ (1 / (N : ℝ) + 60 / ((N : ℝ) ^ 2)) * ‖s‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
  rw [polyReducedForm_def]
  have hfinal : ‖s‖ ^ 2 * (1 - 1 / (N : ℝ) - ((9 / 4 : ℝ) * C₁ + 60) / ((N : ℝ) ^ 2)) =
      ‖s‖ ^ 2 - (1 / (N : ℝ) + 60 / ((N : ℝ) ^ 2)) * ‖s‖ ^ 2 -
        (((9 / 4 : ℝ) * C₁) / ((N : ℝ) ^ 2)) * ‖s‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖s‖]

end DiagonalBounds

/-! ### Main theorems: Theorem `\label{CONJMAIN2}` and Theorem `\label{CONJMAIN3}` -/

section MainTheorems

/-- Theorem `\label{CONJMAIN2}` (universal-constant version of `\label{SMNJK!2N}`): there exists
`C > 0` independent of both `γ` and `N` such that for all `γ ∈ [0, 1]` and `3 ≤ N`,
`1 - 1 / N - C / N ^ (3 / 2) ≤ Γ_{γ,N}`. -/
theorem reducedGap_uniform_lower_bound_univ :
    ∃ C > 0, ∀ (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (hN : 3 ≤ N),
      1 - 1 / (N : ℝ) - C / ((N : ℝ) ^ ((3 : ℝ) / 2)) ≤ reducedGap γ N (by omega) hγ.1 := by
  obtain ⟨Cc, hCc_nn, hcross⟩ := polyReducedForm_cross_terms_le
  obtain ⟨Cg, _, hG⟩ := polyReducedForm_trialG_ge
  obtain ⟨Cs, _, hS⟩ := polyReducedForm_trialS_ge
  let Cd : ℝ := max (max Cg Cs) 2
  have hCd_pos : 0 < Cd := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨Cd + Cc, by linarith, fun γ hγ N hN ↦ ?_⟩
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  refine le_reducedGap_of_polyReducedForm (by omega) hγ fun f hnorm hperp ↦ ?_
  rw [polyReducedForm_trial_decomp hN hγ f]
  have hGg := hG N hN γ hγ f hperp; have hGs := hS N hN γ hγ f hperp
  have hGh := polyReducedForm_trialH_ge hN hγ hperp
  have hcr := hcross N hN γ hγ f hperp; rw [hnorm, one_pow, mul_one] at hcr
  have hH_coeff : 1 - 1 / (N : ℝ) - 2 / ((N : ℝ) ^ 2) ≤ 1 - (1 - γ) / ((N : ℝ) - 1) := by
    have h1 : (1 - γ) / ((N : ℝ) - 1) ≤ 1 / ((N : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith [hγ.1]) hNm1_pos.le
    have h2 : 1 / ((N : ℝ) - 1) ≤ 1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2) := by
      rw [show 1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2) = ((N : ℝ) + 2) / ((N : ℝ) ^ 2) by
        field_simp [hNpos.ne'], div_le_div_iff₀ hNm1_pos (sq_pos_of_pos hNpos)]
      nlinarith
    linarith
  have hCg_div : Cg / ((N : ℝ) ^ 2) ≤ Cd / ((N : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right ((le_max_left Cg Cs).trans (le_max_left _ _)) (sq_nonneg _)
  have hCs_div : Cs / ((N : ℝ) ^ 2) ≤ Cd / ((N : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right ((le_max_right Cg Cs).trans (le_max_left _ _)) (sq_nonneg _)
  have h2_div : 2 / ((N : ℝ) ^ 2) ≤ Cd / ((N : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hpyth : ‖trialS N hN f‖ ^ 2 + ‖trialG N hN f‖ ^ 2 + ‖trialH N hN f‖ ^ 2 = 1 := by
    rw [← norm_sq_trial_decomp N hN f, hnorm, one_pow]
  have hCd_pow : Cd / ((N : ℝ) ^ 2) ≤ Cd / ((N : ℝ) ^ ((3 : ℝ) / 2)) := by
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (inv_sq_le_inv_rpow_three_halves (by omega : 1 ≤ N)) hCd_pos.le
  have hph_ge := neg_abs_le (polyReducedForm γ N (by omega) hγ (trialP N hN f) (trialH N hN f))
  have hgs_ge := neg_abs_le (polyReducedForm γ N (by omega) hγ (trialG N hN f) (trialS N hN f))
  have hsplit : (Cd + Cc) / ((N : ℝ) ^ ((3 : ℝ) / 2)) =
      Cd / ((N : ℝ) ^ ((3 : ℝ) / 2)) + Cc / ((N : ℝ) ^ ((3 : ℝ) / 2)) := add_div _ _ _
  have hdiag : 1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2) =
      ‖trialG N hN f‖ ^ 2 * (1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2)) +
        ‖trialS N hN f‖ ^ 2 * (1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2)) +
        ‖trialH N hN f‖ ^ 2 * (1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2)) := by
    calc 1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2)
        = (‖trialS N hN f‖ ^ 2 + ‖trialG N hN f‖ ^ 2 + ‖trialH N hN f‖ ^ 2) *
            (1 - 1 / (N : ℝ) - Cd / ((N : ℝ) ^ 2)) := by rw [hpyth, one_mul]
      _ = _ := by ring
  nlinarith [sq_nonneg ‖trialG N hN f‖, sq_nonneg ‖trialS N hN f‖, sq_nonneg ‖trialH N hN f‖]

/-- Theorem `\label{CONJMAIN2}` (equation `\label{SMNJK!2N}`): for every `γ ∈ [0, 1]`, there
exists `C > 0` such that `1 - 1 / N - C / N ^ (3 / 2) ≤ Γ_{γ,N}` for all `3 ≤ N`. -/
theorem reducedGap_uniform_lower_bound (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 3 ≤ N),
      1 - 1 / (N : ℝ) - C / ((N : ℝ) ^ ((3 : ℝ) / 2)) ≤ reducedGap γ N (by omega) hγ.1 := by
  obtain ⟨C, hC_pos, hC⟩ := reducedGap_uniform_lower_bound_univ
  exact ⟨C, hC_pos, fun N hN ↦ hC γ hγ N hN⟩

/-- Theorem `\label{CONJMAIN3}` (equation `\label{SMNJK!2NM}`): for every `γ ∈ [0, 1]`, there
exists a strictly positive constant `C > 0` independent of `N` such that `C ≤ Δ_{γ,N,1}` for all
`2 ≤ N`. -/
theorem spectralGap_uniform_lower_bound (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 2 ≤ N), C ≤ spectralGap γ N 1 hN hγ.1 one_pos := by
  obtain ⟨C, hC_pos, hΓ⟩ := reducedGap_uniform_lower_bound γ hγ
  let N₀ : ℕ := Nat.ceil ((4 * C) ^ 2) + 3
  have hN₀3 : 3 ≤ N₀ := Nat.le_add_left 3 _
  have hN₀_ge : (4 * C) ^ 2 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [N₀]; push_cast; linarith)
  have hsqrt_N₀ : 4 * C ≤ Real.sqrt (N₀ : ℝ) := by
    have h := Real.sqrt_le_sqrt hN₀_ge; rwa [Real.sqrt_sq (by positivity)] at h
  let a : ℕ → ℝ := fun j ↦ ((j : ℝ) / ((j : ℝ) - 1)) * (C / ((j : ℝ) ^ ((3 : ℝ) / 2)))
  let a_shift : ℕ → ℝ := fun k ↦ a (k + N₀ + 1)
  have ha_nn : ∀ j, N₀ < j → 0 ≤ a j := fun j hj ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _))
  have ha_lt_one : ∀ j, N₀ < j → a j < 1 := fun j hj ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    have hjN₀ : (N₀ : ℝ) ≤ j := by exact_mod_cast (by omega : N₀ ≤ j)
    have hjpos : (0 : ℝ) < j := by linarith
    have hj1pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hratio : (j : ℝ) / ((j : ℝ) - 1) ≤ 2 := (div_le_iff₀ hj1pos).mpr (by linarith)
    have hpow : 4 * C ≤ (j : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← mul_sqrt_eq_rpow_three_halves hjpos.le]
      nlinarith [hsqrt_N₀.trans (Real.sqrt_le_sqrt hjN₀)]
    have hdiv : C / ((j : ℝ) ^ ((3 : ℝ) / 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hjpos _) (by norm_num)]; linarith
    have hmul := mul_le_mul hratio hdiv
      (div_nonneg hC_pos.le (Real.rpow_nonneg hjpos.le _)) (by norm_num)
    dsimp only [a]; linarith
  have ha_shift_nn : ∀ k : ℕ, 0 ≤ a_shift k := fun k ↦ ha_nn (k + N₀ + 1) (by omega)
  have ha_shift_lt : ∀ k : ℕ, a_shift k < 1 := fun k ↦ ha_lt_one (k + N₀ + 1) (by omega)
  have hsummable : Summable a_shift := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hdom : Summable (fun k : ℕ ↦ (2 * C) * (((k + (N₀ + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      ((summable_nat_add_iff (N₀ + 1)).mpr hbase).mul_left (2 * C)
    refine Summable.of_nonneg_of_le ha_shift_nn (fun k ↦ ?_) hdom
    have hj3 : (3 : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + N₀ + 1)
    have hratio : ((k + N₀ + 1 : ℕ) : ℝ) / (((k + N₀ + 1 : ℕ) : ℝ) - 1) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hcast : ((k + (N₀ + 1) : ℕ) : ℝ) = ((k + N₀ + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp only [a_shift, a]; rw [hcast]
    have hk_nn : (0 : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hratio
      (div_nonneg hC_pos.le (Real.rpow_nonneg hk_nn ((3 : ℝ) / 2)))
    exact hmul.trans_eq (by rw [div_eq_mul_inv]; ring)
  let P_tail : ℝ := ∏' k : ℕ, (1 - a_shift k)
  have hC1_pos : 0 < (4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)) *
      (N₀ : ℝ) ^ (γ - 1) :=
    mul_pos spectralGap_one_const_pos (Real.rpow_pos_of_pos (by positivity) (γ - 1))
  have hC2_pos : 0 < spectralGap γ N₀ 1 (by omega) hγ.1 one_pos * P_tail :=
    mul_pos (spectralGap_pos hγ (by omega)) (tprod_one_sub_pos ha_shift_lt hsummable)
  refine ⟨min ((4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)) * (N₀ : ℝ) ^ (γ - 1))
      (spectralGap γ N₀ 1 (by omega) hγ.1 one_pos * P_tail),
    lt_min hC1_pos hC2_pos, fun N hN ↦ ?_⟩
  by_cases hle : N ≤ N₀
  · refine (min_le_left _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr hle) (by linarith [hγ.2])) spectralGap_one_const_pos.le).trans
      (spectralGap_poly_lower_bound_explicit hγ hN)
  · push Not at hle; refine (min_le_right _ _).trans ?_
    have hprod_le : P_tail ≤ ∏ j ∈ Finset.Ioc N₀ N, (1 - a j) :=
      (tprod_one_sub_le_finset_prod ha_shift_nn ha_shift_lt hsummable
        (Finset.range (N - N₀))).trans_eq (Finset.prod_nbij' (fun k ↦ k + N₀ + 1)
          (fun j ↦ j - N₀ - 1)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
          (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega)
          (fun k _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; omega) (fun _ _ ↦ rfl))
    have hind := spectralGap_ge_mul_prod_Ioc hγ (N₀ := N₀) (N := N) (by omega) hle.le
      (b := fun j ↦ 1 - a j) (fun j hj _ ↦ by linarith [ha_lt_one j hj]) (fun j hj _ ↦ by
        have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
        have hjpos : (0 : ℝ) < j := by linarith
        have hj1pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
        have hid : 1 - a j =
            ((j : ℝ) / ((j : ℝ) - 1)) * (1 - 1 / (j : ℝ) - C / ((j : ℝ) ^ ((3 : ℝ) / 2))) := by
          have hjpow : (j : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hjpos _).ne'
          dsimp only [a]; field_simp [hjpos.ne', hj1pos.ne', hjpow]
        rw [hid]
        exact mul_le_mul_of_nonneg_left (hΓ j (by omega)) (div_nonneg hjpos.le hj1pos.le))
    exact (mul_le_mul_of_nonneg_left hprod_le
      (spectralGap_nonneg γ N₀ 1 (by omega) hγ.1 one_pos)).trans hind

/-- Scaled version of Theorem `\label{CONJMAIN3}` for arbitrary positive energy per particle
`E > 0`: for every `γ ∈ [0, 1]` and `0 < E`, there exists `C > 0` independent of `N` such that
`C ≤ Δ_{γ,N,E}` for all `2 ≤ N`. -/
theorem spectralGap_uniform_lower_bound_of_energy (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {E : ℝ} (hE : 0 < E) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 2 ≤ N), C ≤ spectralGap γ N E hN hγ.1 hE := by
  obtain ⟨C, hC_pos, hC⟩ := spectralGap_uniform_lower_bound γ hγ
  refine ⟨E ^ γ * C, mul_pos (Real.rpow_pos_of_pos hE γ) hC_pos, fun N hN ↦ ?_⟩
  rw [spectralGap_scaling γ N hN hγ.1 hE one_pos, div_one]
  exact mul_le_mul_of_nonneg_left (hC N hN) (Real.rpow_nonneg hE.le γ)

/-- Physical Gaspard–Gilbert / Grigo–Khanin–Szász specialization (`γ = 1 / 2`) of Theorem
`\label{CONJMAIN3}`: there exists `C > 0` independent of `N` such that `C ≤ Δ_{1/2,N,1}` for all
`2 ≤ N`. -/
theorem spectralGap_half_uniform_lower_bound :
    ∃ C > 0, ∀ (N : ℕ) (hN : 2 ≤ N),
      C ≤ spectralGap (1 / 2 : ℝ) N 1 hN (by norm_num) one_pos :=
  spectralGap_uniform_lower_bound (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩

end MainTheorems

end Papers.arxiv_2504_13533
