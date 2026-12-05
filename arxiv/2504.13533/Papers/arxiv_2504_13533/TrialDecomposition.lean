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

public import Papers.arxiv_2504_13533.Chaoticity
public import Papers.arxiv_2504_13533.CorrelationOp
public import Papers.arxiv_2504_13533.ReducedForm
public import Papers.arxiv_2504_13533.Simplex
public import Papers.arxiv_2504_13533.Slice

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Trial function decomposition and Section 5 structural estimates

This module formalizes Section 5 of `arXiv:2504.13533v2` (`SESGv2.tex`): the kernel and closed
range of `P̃^{(γ)}` (Lemma `\label{nullalpha}` and its range-closure erratum witness), the
orthogonal three-way trial function decomposition `f = p + h = s + g + h` (Definition
`\label{decompdef}`), the quadratic form upper bound on `g` (Lemma `\label{gPUB}`), the exact
projection identity on `s` (Lemma `\label{SEIG}` and equation `\label{sPUB1}`), the `L⁴` norm
bound on `s` (Lemma `\label{sL4B}`), and the weighted second-moment bounds on `g` and `s`
(Lemma `\label{gv4lem}`). All results are proved under standard Lean axioms.

## Source correspondence (`arXiv:2504.13533v2`, `SESGv2.tex`, Section 5)

* Lemma `\label{nullalpha}` -> `ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp`,
  `closure_range_polyWeightedProjOp_eq`, `polyWeightedProjOp_constOne_not_mem_additiveSubspace`.
* Equations `\label{red2Y}`, `\label{red2X}`, Definition `\label{decompdef}` (`\label{sDEF}`,
  `\label{sDEFB}`, `\label{pdecomp}`) -> `trialP`, `trialH`, `trialRho`, `trialAlpha`, `trialPsi`,
  `trialPhi`, `trialS`, `trialG`, `trial_decomp`, `norm_sq_trial_decomp`,
  `inner_polyWeightedProjOp_eq_trialP`, `polyReducedForm_eq_sub_trialP`.
* Lemma `\label{gPUB}` (`\label{gPUB1}`) -> `inner_polyWeightedProjOp_trialG_le`.
* Lemma `\label{SEIG}` (`\label{SEIG1}`) and `\label{sPUB1}` -> `coordProjOp_trialS`,
  `inner_polyWeightedProjOp_trialS_eq`.
* Lemma `\label{sL4B}` (`\label{sL4B1}`) -> `memLp_four_trialS`, `eLpNorm_four_trialS_le`.
* Lemma `\label{gv4lem}` (`\label{gv4}`, `\label{gv4B}`) -> `sum_integral_sq_mul_trialG_sq_le`,
  `sum_integral_sq_mul_trialS_sq_le`.

## Formalization notes

* In Lemma `\label{nullalpha}`, the closure of the range of `P̃^{(γ)}` is stated to be `A_N`,
  whereas `A_N` consists of mean-zero additive functions while
  `E[P̃^{(γ)}(1)] = E[W̃^{(γ)}] ≥ 1 / 2` for `3 ≤ N` and `γ ∈ [0, 1]`. The true range closure is
  `A_N ⊔ (ℝ ∙ 1)`, proved in `closure_range_polyWeightedProjOp_eq`, with witness
  `P̃^{(γ)}(1) ∉ A_N` in `polyWeightedProjOp_constOne_not_mem_additiveSubspace`.
* In the proof of Lemma `\label{gv4lem}`, the expansion of `E[η_k^2 | η_i, η_j]` carries a `+`
  sign on `4N(η_i + η_j)/((N - 2)(N - 1))` instead of `-`, which is harmless since each term is
  bounded in absolute value.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Private auxiliary lemmas -/

section PrivateHelpers

private theorem coord_mem_Icc {N : ℕ} {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N 1) (k : Fin N) : η k ∈ Set.Icc (0 : ℝ) N :=
  ⟨(mem_energySimplex_iff.mp hη).1 k,
    by simpa only [mul_one] using coord_le_of_mem_energySimplex hη k⟩

private theorem norm_orthoPoly {N : ℕ} (hN : 2 ≤ N) (n : ℕ) : ‖orthoPoly N hN n‖ = 1 := by
  simpa [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.1 n

private theorem inner_orthoPoly_self {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ⟪orthoPoly N hN n, orthoPoly N hN n⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_orthoPoly hN n, one_pow]

private theorem inner_orthoPoly_one_marginalConstOne {N : ℕ} (hN : 2 ≤ N) :
    ⟪orthoPoly N hN 1, marginalConstOne N⟫_ℝ = 0 := by
  rw [← orthoPoly_zero hN]
  simpa [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.2 (by decide : (1 : ℕ) ≠ 0)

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

private theorem ae_abs_polyWeight_le_two {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : Fin N) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, |polyWeight γ N (η k)| ≤ 2 := by
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  have hIcc := coord_mem_Icc hη k
  rw [abs_of_nonneg (polyWeight_nonneg (by omega) hγ hIcc)]; exact polyWeight_le_two hN hγ hIcc

private theorem integrable_polyWeight_mul_sq {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : Fin N) (g : EnergySpace N 1) :
    Integrable (fun η ↦ polyWeight γ N (η k) * g η ^ 2) (uniformSimplexMeasure N 1) :=
  ((memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) (fun η ↦ polyWeight γ N (η k)) 2
    ((measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)
    (ae_abs_polyWeight_le_two hN hγ k) g).integrable_mul (Lp.memLp g)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private theorem integrable_mul_coordEmbed_pair {N : ℕ} (hN : 2 ≤ N)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) (C : ℝ) (hwm : Measurable w)
    (hwb : ∀ᵐ η ∂uniformSimplexMeasure N 1, |w η| ≤ C)
    (i j : Fin N) (φ ψ : MarginalSpace N) :
    Integrable (fun η ↦ φ (η i) * ψ (η j) * w η) (uniformSimplexMeasure N 1) := by
  refine ((memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) w C hwm hwb
    (coordEmbed N hN i φ)).integrable_mul (Lp.memLp (coordEmbed N hN j ψ))).congr ?_
  filter_upwards [coeFn_coordEmbed N hN i φ, coeFn_coordEmbed N hN j ψ] with η hηi hηj
  simp only [Pi.mul_apply]; rw [hηi, hηj]; ring

private theorem ae_abs_pow_le_marginal {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ∀ᵐ t ∂marginalMeasure N, |t ^ m| ≤ (N : ℝ) ^ m := by
  filter_upwards [ae_mem_Icc_marginalMeasure hN] with t ht
  rw [abs_of_nonneg (pow_nonneg ht.1 m)]; exact pow_le_pow_left₀ ht.1 ht.2 m

private theorem ae_abs_coord_pow_le_simplex {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (m : ℕ) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, |η k ^ m| ≤ (N : ℝ) ^ m :=
  (measurePreserving_coordProj hN k).quasiMeasurePreserving.ae (ae_abs_pow_le_marginal hN m)

private theorem integrable_coord_sq {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ η k ^ 2) (uniformSimplexMeasure N 1) :=
  Integrable.of_bound
    ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
    ((ae_abs_coord_pow_le_simplex hN k 2).mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private theorem norm_monomialLp_sq_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ‖monomialLp N hN m‖ ^ 2 ≤ ((2 * m).factorial : ℝ) := by
  have hpow : ∫ t, (monomialLp N hN m) t ^ 2 ∂marginalMeasure N =
      ∫ t, t ^ (2 * m) ∂marginalMeasure N :=
    integral_congr_ae ((coeFn_monomialLp N hN m).mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht, ← pow_mul, mul_comm])
  rw [norm_sq_eq_integral_sq, hpow]; exact integral_pow_marginalMeasure_le_factorial hN (2 * m)

private def mulPowOp (N : ℕ) (hN : 2 ≤ N) (m : ℕ) : MarginalSpace N →L[ℝ] MarginalSpace N :=
  mulBoundedOp (marginalMeasure N) (fun t : ℝ ↦ t ^ m) ((N : ℝ) ^ m)
    (pow_nonneg (Nat.cast_nonneg _) m) (measurable_id.pow_const m) (ae_abs_pow_le_marginal hN m)

private theorem coeFn_mulPowOp {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (u : MarginalSpace N) :
    (mulPowOp N hN m u : ℝ → ℝ) =ᵐ[marginalMeasure N] fun t ↦ t ^ m * u t :=
  coeFn_mulBoundedOp (marginalMeasure N) (fun t : ℝ ↦ t ^ m) ((N : ℝ) ^ m)
    (pow_nonneg (Nat.cast_nonneg _) m) (measurable_id.pow_const m)
    (ae_abs_pow_le_marginal hN m) u

private theorem norm_mulPowOp_apply_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (φ : MarginalSpace N) :
    ‖mulPowOp N hN m φ‖ ≤ (N : ℝ) ^ m * ‖φ‖ :=
  ((mulPowOp N hN m).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
    (norm_mulBoundedOp_le (marginalMeasure N) _ _ _ _ (ae_abs_pow_le_marginal hN m))
    (norm_nonneg φ))

private theorem integral_coordEmbed_pair_eq_inner {N : ℕ} (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) (φ ψ : MarginalSpace N) :
    ∫ η, φ (η i) * ψ (η j) ∂uniformSimplexMeasure N 1 = ⟪φ, corrOp N hN ψ⟫_ℝ := by
  rw [← inner_coordEmbed_ne hN hij φ ψ, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_coordEmbed N hN i φ, coeFn_coordEmbed N hN j ψ] with η hηi hηj
  rw [Real.inner_apply, hηi, hηj, mul_comm]

private theorem integral_coordEmbed_pair_mul_pow {N : ℕ} (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) (m : ℕ) (φ ψ : MarginalSpace N) :
    ∫ η, φ (η i) * ψ (η j) * η j ^ m ∂uniformSimplexMeasure N 1 =
      ⟪corrOp N hN φ, mulPowOp N hN m ψ⟫_ℝ := by
  rw [corrOp_symm hN, ← integral_coordEmbed_pair_eq_inner hN hij φ (mulPowOp N hN m ψ)]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_coordProj hN j).quasiMeasurePreserving.ae
    (coeFn_mulPowOp hN m ψ)] with η hη; rw [hη]; ring

private theorem integral_coordEmbed_pair_mul_both {N : ℕ} (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) (φ ψ : MarginalSpace N) :
    ∫ η, φ (η i) * ψ (η j) * (η i * η j) ∂uniformSimplexMeasure N 1 =
      ⟪mulPowOp N hN 1 φ, corrOp N hN (mulPowOp N hN 1 ψ)⟫_ℝ := by
  rw [← integral_coordEmbed_pair_eq_inner hN hij (mulPowOp N hN 1 φ) (mulPowOp N hN 1 ψ)]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_coordProj hN i).quasiMeasurePreserving.ae
      (coeFn_mulPowOp hN 1 φ),
    (measurePreserving_coordProj hN j).quasiMeasurePreserving.ae (coeFn_mulPowOp hN 1 ψ)]
    with η hηi hηj; rw [hηi, hηj]; ring

private theorem sum_pair_add_sq {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℝ) :
    ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, (a j + a k) =
      2 * ((N : ℝ) - 1) * ∑ j : Fin N, a j := by
  set S : ℝ := ∑ j : Fin N, a j
  have hrow : ∀ k : Fin N, ∑ j ∈ Finset.univ.erase k, (a j + a k) =
      (S - a k) + ((N : ℝ) - 1) * a k := fun k ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change (N : ℝ) * S - S + ((N : ℝ) - 1) * S = 2 * ((N : ℝ) - 1) * S; ring

private theorem sum_triple_add_sq {N : ℕ} (hN : 3 ≤ N) (a : Fin N → ℝ) :
    ∑ k : Fin N, ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, (a i + a j) =
      2 * ((N : ℝ) - 2) * ((N : ℝ) - 1) * ∑ j : Fin N, a j := by
  set S : ℝ := ∑ j : Fin N, a j
  have hinner : ∀ k : Fin N,
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, (a i + a j) =
        2 * ((N : ℝ) - 2) * (S - a k) := fun k ↦ by
    have hk : ∑ i ∈ Finset.univ.erase k, a i = S - a k := by
      linarith [Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)]
    have hrow : ∀ i ∈ Finset.univ.erase k,
        ∑ j ∈ (Finset.univ.erase k).erase i, (a i + a j) =
          ((N : ℝ) - 2) * a i + ((S - a k) - a i) := fun i hi ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_one, sub_sub, show (1 : ℝ) + 1 = 2 by norm_num]
      linarith [Finset.add_sum_erase (Finset.univ.erase k) a hi]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one, hk]; ring
  simp only [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 2 * ((N : ℝ) - 2) * ((N : ℝ) * S - S) = 2 * ((N : ℝ) - 2) * ((N : ℝ) - 1) * S; ring

private theorem abs_lincomb4_le {c0 c1 c2 c3 x0 x1 x2 x3 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    |c0 * x0 - c1 * x1 + c2 * x2 + c3 * x3| ≤
      c0 * |x0| + c1 * |x1| + c2 * |x2| + c3 * |x3| := by
  have h1 := abs_add_le (c0 * x0 - c1 * x1 + c2 * x2) (c3 * x3)
  have h2 := abs_add_le (c0 * x0 - c1 * x1) (c2 * x2); have h3 := abs_sub (c0 * x0) (c1 * x1)
  simp only [abs_mul, abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonneg hc2,
    abs_of_nonneg hc3] at h1 h2 h3; linarith

end PrivateHelpers

/-! ### Kernel and range of `P̃^{(γ)}` (Lemma `\label{nullalpha}` and Erratum #3) -/

section NullAndRange

/-- Lemma `\label{nullalpha}` (kernel characterization): for `3 ≤ N` and `γ ∈ [0, 1]`, the kernel
of `P̃^{(γ)}` equals `⋂_k ker P_k`. -/
theorem ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    LinearMap.ker (polyWeightedProjOp γ N (by omega) hγ).toLinearMap =
      ⨅ k : Fin N, LinearMap.ker (coordProjOp N k).toLinearMap := by
  ext f; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
  refine ⟨fun hf k ↦ ?_, fun hfk ↦ ext_inner_left ℝ fun g ↦ ?_⟩
  · have hinner : ⟪f, polyWeightedProjOp γ N (by omega) hγ f⟫_ℝ = 0 := by
      rw [hf, inner_zero_right]
    rw [inner_polyWeightedProjOp_self_eq] at hinner
    have hsum0 : ∑ k : Fin N, ∫ η, polyWeight γ N (η k) * (coordProjOp N k f η) ^ 2
        ∂uniformSimplexMeasure N 1 = 0 :=
      (mul_eq_zero.mp hinner).resolve_left (by positivity : (0 : ℝ) < 1 / (N : ℝ)).ne'
    have hnn : ∀ j : Fin N, 0 ≤ᵐ[uniformSimplexMeasure N 1]
        fun η ↦ polyWeight γ N (η j) * (coordProjOp N j f η) ^ 2 := fun j ↦
      (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦
        mul_nonneg (polyWeight_nonneg (by omega) hγ (coord_mem_Icc hη j)) (sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hnn k)
      (integrable_polyWeight_mul_sq hN hγ k (coordProjOp N k f))).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg_of_ae (hnn j)).mp
          hsum0 k (Finset.mem_univ k))
    ext1
    filter_upwards [hae0, (measurePreserving_coordProj (by omega) k).quasiMeasurePreserving.ae
      (ae_mem_Ioo_marginalMeasure (by omega)), Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure N 1)]
      with η h0 hIoo hzero
    rw [hzero, Pi.zero_apply]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (polyWeight_pos hN hγ hIoo).ne')
  · rw [inner_zero_right, inner_polyWeightedProjOp_eq]
    have hsum0 : ∑ k : Fin N,
        ∫ η, polyWeight γ N (η k) * ((coordProjOp N k g η) * (coordProjOp N k f η))
          ∂uniformSimplexMeasure N 1 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have h0 : (coordProjOp N k f : EuclideanSpace ℝ (Fin N) → ℝ)
          =ᵐ[uniformSimplexMeasure N 1] 0 := by
        rw [hfk k]; exact Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure N 1)
      exact integral_eq_zero_of_ae (h0.mono fun _ hη ↦ by
        dsimp only; rw [hη, Pi.zero_apply, mul_zero, mul_zero])
    rw [hsum0, mul_zero]

/-- Lemma `\label{nullalpha}` (corrected closed-range characterization): for `3 ≤ N` and
`γ ∈ [0, 1]`, the closure of the range of `P̃^{(γ)}` equals `A_N ⊔ (ℝ ∙ 1)`. -/
theorem closure_range_polyWeightedProjOp_eq {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (LinearMap.range (polyWeightedProjOp γ N (by omega) hγ).toLinearMap).topologicalClosure =
      additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1) := by
  let T := polyWeightedProjOp γ N (by omega) hγ
  let M : Submodule ℝ (EnergySpace N 1) := LinearMap.range T.toLinearMap
  have hsym : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ :=
    fun u v ↦ polyWeightedProjOp_isSymmetric γ N (by omega) hγ u v
  have hM_orth : Mᗮ = LinearMap.ker T.toLinearMap := by
    ext x; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    refine ⟨fun hx ↦ ext_inner_left ℝ fun y ↦ ?_, fun hx _ ⟨y, hy⟩ ↦ ?_⟩
    · rw [inner_zero_right, ContinuousLinearMap.coe_coe, ← hsym y x]; exact hx (T y) ⟨y, rfl⟩
    · rw [← hy, ContinuousLinearMap.coe_coe, hsym y x, show T x = 0 from hx, inner_zero_right]
  have hcl_orth : M.topologicalClosureᗮ = Mᗮ :=
    le_antisymm (Submodule.orthogonal_le M.le_topologicalClosure) fun x hx ↦
      (Submodule.mem_orthogonal _ x).mpr fun _ hu ↦
        closure_minimal (fun _ hy ↦ (Submodule.mem_orthogonal _ x).mp hx _ hy)
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu
  have _ : CompleteSpace M.topologicalClosure := M.isClosed_topologicalClosure.completeSpace_coe
  have _ : M.topologicalClosure.HasOrthogonalProjection := inferInstance
  calc M.topologicalClosure
      = M.topologicalClosureᗮᗮ := (Submodule.orthogonal_orthogonal M.topologicalClosure).symm
    _ = (LinearMap.ker T.toLinearMap)ᗮ := by rw [hcl_orth, hM_orth]
    _ = (⨅ k : Fin N, LinearMap.ker (coordProjOp N k).toLinearMap)ᗮ := by
        rw [ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp hN hγ]
    _ = additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1) := orthogonal_iInf_ker_coordProjOp hN

/-- Erratum counterexample to Lemma `\label{nullalpha}`: for all `3 ≤ N` and `γ ∈ [0, 1]`,
`P̃^{(γ)}(1)` has expectation at least `1 / 2` and therefore does not lie in `A_N`. -/
theorem polyWeightedProjOp_constOne_not_mem_additiveSubspace {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    polyWeightedProjOp γ N (by omega) hγ (constOne N 1) ∉ additiveSubspace N (by omega) := by
  intro hmem
  have h0 := inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) hmem
  have _ := isProbabilityMeasure_uniformSimplexMeasure (by omega : 1 ≤ N) 1
  have hint_W : Integrable (polyAvgWeight γ N) (uniformSimplexMeasure N 1) :=
    Integrable.of_bound (measurable_polyAvgWeight γ N).aestronglyMeasurable 1
      ((ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (polyAvgWeight_nonneg (by omega) hγ hη)]
        exact polyAvgWeight_le_one (by omega) hγ hη)
  have hge_half : ∀ᵐ η ∂uniformSimplexMeasure N 1, (1 / 2 : ℝ) ≤ polyAvgWeight γ N η :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun _ hη ↦ by
      have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hfrac : (1 - γ) / ((N : ℝ) - 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) two_pos]; linarith [hγ.1, hγ.2]
      linarith [polyAvgWeight_ge (by omega) hγ hη]
  have hpos : (1 / 2 : ℝ) ≤
      ⟪polyWeightedProjOp γ N (by omega) hγ (constOne N 1), constOne N 1⟫_ℝ := by
    rw [inner_constOne_eq_integral,
      integral_congr_ae (polyWeightedProjOp_constOne γ N (by omega) hγ)]
    exact (by simp : (1 / 2 : ℝ) = ∫ _η, (1 / 2 : ℝ) ∂uniformSimplexMeasure N 1).trans_le
      (integral_mono_ae (integrable_const _) hint_W hge_half)
  linarith

/-- Consequence of `polyWeightedProjOp_constOne_not_mem_additiveSubspace`:
`closure (range P̃^{(γ)}) ≠ A_N`. -/
theorem closure_range_polyWeightedProjOp_ne_additiveSubspace {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (LinearMap.range (polyWeightedProjOp γ N (by omega) hγ).toLinearMap).topologicalClosure ≠
      additiveSubspace N (by omega) := fun heq ↦
  polyWeightedProjOp_constOne_not_mem_additiveSubspace hN hγ
    (heq ▸ Submodule.le_topologicalClosure _ ⟨constOne N 1, rfl⟩)

end NullAndRange

/-! ### Trial function decomposition `f = p + h = s + g + h` (Definition `\label{decompdef}`) -/

section TrialDecomp

/-- Additive component `p` of `f ∈ H_N`: orthogonal projection onto `A_N`
(Definition `\label{decompdef}`). -/
def trialP (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) : EnergySpace N 1 :=
  let _ := hasOrthogonalProjection_additiveSubspace hN
  (additiveSubspace N (Nat.le_of_succ_le hN)).starProjection f

/-- `trialP N hN f` lies in `additiveSubspace N (by omega)`. -/
theorem trialP_mem_additiveSubspace (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialP N hN f ∈ additiveSubspace N (by omega) := by
  have _ := hasOrthogonalProjection_additiveSubspace hN
  exact Submodule.starProjection_apply_mem (additiveSubspace N (Nat.le_of_succ_le hN)) f

/-- `trialP N hN f` is orthogonal to `constOne N 1`. -/
theorem trialP_ortho_constOne (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ⟪trialP N hN f, constOne N 1⟫_ℝ = 0 :=
  inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) (trialP_mem_additiveSubspace N hN f)

/-- Non-additive component `h = f - p` of `f ∈ H_N` (Definition `\label{decompdef}`). -/
def trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) : EnergySpace N 1 :=
  f - trialP N hN f

/-- Unfolding lemma for `trialH`. -/
theorem trialH_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialH N hN f = f - trialP N hN f := by rw [trialH]

/-- `trialH N hN f` lies in `(additiveSubspace N (by omega))ᗮ`. -/
theorem trialH_mem_orthogonal_additiveSubspace (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialH N hN f ∈ (additiveSubspace N (by omega))ᗮ := by
  have _ := hasOrthogonalProjection_additiveSubspace hN
  rw [trialH_def, trialP]; exact Submodule.sub_starProjection_mem_orthogonal f

/-- If `f ⊥ 1`, then `trialH N hN f ⊥ 1`. -/
theorem trialH_ortho_constOne {N : ℕ} (hN : 3 ≤ N) {f : EnergySpace N 1}
    (hf : ⟪f, constOne N 1⟫_ℝ = 0) : ⟪trialH N hN f, constOne N 1⟫_ℝ = 0 := by
  rw [trialH_def, inner_sub_left, hf, trialP_ortho_constOne, sub_self]

/-- Additive decomposition `p + h = f`. -/
theorem trialP_add_trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialP N hN f + trialH N hN f = f := by rw [trialH_def, add_sub_cancel]

/-- Canonical single-particle representation `ρ_j` of `p = ∑_j ι_j(ρ_j)`. -/
def trialRho (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) : Fin N → MarginalSpace N :=
  fun j ↦ ((sumOpEquiv N hN).symm ⟨trialP N hN f, trialP_mem_additiveSubspace N hN f⟩).1 j

/-- `trialRho N hN f` satisfies the canonical coefficient conditions. -/
theorem trialRho_isCanonicalCoeff (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    IsCanonicalCoeff N (by omega) (trialRho N hN f) :=
  (mem_canonicalCoeffSpace_iff (by omega)).mp
    ((sumOpEquiv N hN).symm ⟨trialP N hN f, trialP_mem_additiveSubspace N hN f⟩).2

/-- Reconstructing `trialP N hN f` from its canonical coefficients `trialRho N hN f`. -/
theorem sum_coordEmbed_trialRho (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ∑ j : Fin N, coordEmbed N (by omega) j (trialRho N hN f j) = trialP N hN f :=
  sum_coordEmbed_sumOpEquiv_symm N hN ⟨trialP N hN f, trialP_mem_additiveSubspace N hN f⟩

/-- Linear-mode coefficients `α_j = ⟪ϕ_1, ρ_j⟫` (equation `\label{sDEFB}`). -/
def trialAlpha (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) : ℝ :=
  ⟪orthoPoly N (by omega) 1, trialRho N hN f j⟫_ℝ

/-- Unfolding lemma for `trialAlpha`. -/
theorem trialAlpha_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    trialAlpha N hN f j = ⟪orthoPoly N (by omega) 1, trialRho N hN f j⟫_ℝ := by rw [trialAlpha]

/-- The linear-mode coefficients `α_j` sum to zero. -/
theorem sum_trialAlpha_eq_zero (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ∑ j : Fin N, trialAlpha N hN f j = 0 := by
  have h := ((isCanonicalCoeff_iff N (by omega) _).mp (trialRho_isCanonicalCoeff N hN f)).2
  simpa only [trialAlpha_def, real_inner_comm (orthoPoly N (by omega) 1)] using h

/-- Linear-mode coordinate functions `ψ_j = α_j • ϕ_1` (equation `\label{sDEFB}`). -/
def trialPsi (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) : MarginalSpace N :=
  trialAlpha N hN f j • orthoPoly N (by omega) 1

/-- Unfolding lemma for `trialPsi`. -/
theorem trialPsi_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    trialPsi N hN f j = trialAlpha N hN f j • orthoPoly N (by omega) 1 := by rw [trialPsi]

/-- Norm of `trialPsi N hN f j` equals `|trialAlpha N hN f j|`. -/
theorem norm_trialPsi (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    ‖trialPsi N hN f j‖ = |trialAlpha N hN f j| := by
  rw [trialPsi_def, norm_smul, Real.norm_eq_abs, norm_orthoPoly (by omega) 1, mul_one]

/-- Higher-mode coordinate functions `φ_j = ρ_j - ψ_j` (equation `\label{sDEFB}`). -/
def trialPhi (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) : MarginalSpace N :=
  trialRho N hN f j - trialPsi N hN f j

/-- Unfolding lemma for `trialPhi`. -/
theorem trialPhi_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    trialPhi N hN f j = trialRho N hN f j - trialPsi N hN f j := by rw [trialPhi]

/-- Each `φ_j` is orthogonal to `ϕ_0 = 1`. -/
theorem trialPhi_ortho_zero (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    ⟪trialPhi N hN f j, orthoPoly N (by omega) 0⟫_ℝ = 0 := by
  have hN2 : 2 ≤ N := by omega
  have h0 := ((isCanonicalCoeff_iff N hN2 _).mp (trialRho_isCanonicalCoeff N hN f)).1 j
  rw [orthoPoly_zero hN2, trialPhi_def, trialPsi_def, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, h0, inner_orthoPoly_one_marginalConstOne hN2, mul_zero, sub_self]

/-- Each `φ_j` is orthogonal to `ϕ_1`. -/
theorem trialPhi_ortho_one (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) (j : Fin N) :
    ⟪trialPhi N hN f j, orthoPoly N (by omega) 1⟫_ℝ = 0 := by
  rw [trialPhi_def, trialPsi_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_orthoPoly_self (by omega : 2 ≤ N) 1, mul_one, trialAlpha_def, real_inner_comm, sub_self]

/-- `trialPsi N hN f` satisfies the canonical coefficient conditions. -/
theorem isCanonicalCoeff_trialPsi (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    IsCanonicalCoeff N (by omega) (trialPsi N hN f) := by
  have hN2 : 2 ≤ N := by omega
  rw [isCanonicalCoeff_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [trialPsi_def, inner_smul_left, RCLike.conj_to_real,
      inner_orthoPoly_one_marginalConstOne hN2, mul_zero]
  · simp only [trialPsi_def, inner_smul_left, RCLike.conj_to_real, inner_orthoPoly_self hN2 1,
      mul_one, sum_trialAlpha_eq_zero]

/-- `trialPhi N hN f` satisfies the canonical coefficient conditions. -/
theorem isCanonicalCoeff_trialPhi (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    IsCanonicalCoeff N (by omega) (trialPhi N hN f) := by
  have hN2 : 2 ≤ N := by omega
  rw [isCanonicalCoeff_iff]
  refine ⟨fun j ↦ ?_, Finset.sum_eq_zero fun j _ ↦ trialPhi_ortho_one N hN f j⟩
  simpa only [orthoPoly_zero hN2] using trialPhi_ortho_zero N hN f j

/-- Affine additive component `s = ∑_j ι_j(ψ_j)` (equation `\label{sDEF}`). -/
def trialS (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) : EnergySpace N 1 :=
  ∑ j : Fin N, coordEmbed N (by omega) j (trialPsi N hN f j)

/-- Unfolding lemma for `trialS`. -/
theorem trialS_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialS N hN f = ∑ j : Fin N, coordEmbed N (by omega) j (trialPsi N hN f j) := by rw [trialS]

/-- Higher-mode additive component `g = ∑_j ι_j(φ_j)` (equation `\label{sDEF}`). -/
def trialG (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) : EnergySpace N 1 :=
  ∑ j : Fin N, coordEmbed N (by omega) j (trialPhi N hN f j)

/-- Unfolding lemma for `trialG`. -/
theorem trialG_def (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialG N hN f = ∑ j : Fin N, coordEmbed N (by omega) j (trialPhi N hN f j) := by rw [trialG]

/-- `trialS N hN f` belongs to `additiveSubspace N (by omega)`. -/
theorem trialS_mem_additiveSubspace (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialS N hN f ∈ additiveSubspace N (by omega) :=
  trialS_def N hN f ▸ sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff (by omega)
    (isCanonicalCoeff_trialPsi N hN f)

/-- `trialG N hN f` belongs to `additiveSubspace N (by omega)`. -/
theorem trialG_mem_additiveSubspace (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialG N hN f ∈ additiveSubspace N (by omega) :=
  trialG_def N hN f ▸ sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff (by omega)
    (isCanonicalCoeff_trialPhi N hN f)

/-- Decomposition `s + g = p` (equation `\label{sDEF}`). -/
theorem trialS_add_trialG (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    trialS N hN f + trialG N hN f = trialP N hN f := by
  rw [trialS_def, trialG_def, ← Finset.sum_add_distrib]
  simp only [← map_add, trialPhi_def, add_sub_cancel, sum_coordEmbed_trialRho]

/-- Three-way trial function decomposition `f = s + g + h` (equation `\label{pdecomp}`). -/
theorem trial_decomp (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    f = trialS N hN f + trialG N hN f + trialH N hN f := by
  rw [trialS_add_trialG, trialP_add_trialH]

/-- For `f ⊥ 1`, `P_k h = 0` for every coordinate `k`. -/
theorem coordProjOp_trialH_eq_zero {N : ℕ} (hN : 3 ≤ N) {f : EnergySpace N 1}
    (hf : ⟪f, constOne N 1⟫_ℝ = 0) (k : Fin N) : coordProjOp N k (trialH N hN f) = 0 :=
  coordProjOp_eq_zero_of_mem_orthogonal_additiveSubspace (by omega)
    (trialH_mem_orthogonal_additiveSubspace N hN f) (trialH_ortho_constOne hN hf) k

/-- For `f ⊥ 1`, `P̃^{(γ)} h = 0` for every `γ ∈ [0, 1]`. -/
theorem polyWeightedProjOp_trialH_eq_zero {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {f : EnergySpace N 1} (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    polyWeightedProjOp γ N (by omega) hγ (trialH N hN f) = 0 := by
  have hmem : trialH N hN f ∈ ⨅ k : Fin N, LinearMap.ker (coordProjOp N k).toLinearMap := by
    rw [Submodule.mem_iInf]; intro k
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact coordProjOp_trialH_eq_zero hN hf k
  rw [← ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp hN hγ, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hmem; exact hmem

/-- `p` and `h` are orthogonal in `H_N`. -/
theorem inner_trialP_trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ⟪trialP N hN f, trialH N hN f⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (trialH_mem_orthogonal_additiveSubspace N hN f)
    (trialP N hN f) (trialP_mem_additiveSubspace N hN f)

/-- `s` and `h` are orthogonal in `H_N`. -/
theorem inner_trialS_trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ⟪trialS N hN f, trialH N hN f⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (trialH_mem_orthogonal_additiveSubspace N hN f)
    (trialS N hN f) (trialS_mem_additiveSubspace N hN f)

/-- `g` and `h` are orthogonal in `H_N`. -/
theorem inner_trialG_trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ⟪trialG N hN f, trialH N hN f⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (trialH_mem_orthogonal_additiveSubspace N hN f)
    (trialG N hN f) (trialG_mem_additiveSubspace N hN f)

/-- `s` and `g` are orthogonal in `H_N`. -/
theorem inner_trialS_trialG (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ⟪trialS N hN f, trialG N hN f⟫_ℝ = 0 := by
  rw [trialS_def, trialG_def, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [(coordEmbed N (by omega) i).inner_map_map, trialPsi_def, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm, trialPhi_ortho_one, mul_zero]
  · rw [inner_coordEmbed_ne (by omega) hij, ← corrOp_symm (by omega), trialPsi_def, map_smul,
      corrOp_orthoPoly (by omega) 1, smul_smul, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm, trialPhi_ortho_one, mul_zero]

/-- Pythagorean norm-squared identity `‖f‖^2 = ‖s‖^2 + ‖g‖^2 + ‖h‖^2`. -/
theorem norm_sq_trial_decomp (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ‖f‖ ^ 2 = ‖trialS N hN f‖ ^ 2 + ‖trialG N hN f‖ ^ 2 + ‖trialH N hN f‖ ^ 2 := by
  conv_lhs => rw [trial_decomp N hN f]
  have hsg_h : ⟪trialS N hN f + trialG N hN f, trialH N hN f⟫_ℝ = 0 := by
    rw [inner_add_left, inner_trialS_trialH, inner_trialG_trialH, add_zero]
  rw [norm_add_sq_real, hsg_h, mul_zero, add_zero, norm_add_sq_real, inner_trialS_trialG,
    mul_zero, add_zero]

/-- Two-way Pythagorean identity `‖f‖^2 = ‖p‖^2 + ‖h‖^2`. -/
theorem norm_sq_trialP_add_norm_sq_trialH (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ‖f‖ ^ 2 = ‖trialP N hN f‖ ^ 2 + ‖trialH N hN f‖ ^ 2 := by
  conv_lhs => rw [← trialP_add_trialH N hN f]
  rw [norm_add_sq_real, inner_trialP_trialH, mul_zero, add_zero]

/-- Equation `\label{red2Y}`: for `f ⊥ 1`, `⟪f, P̃^{(γ)} f⟫ = ⟪p, P̃^{(γ)} p⟫`. -/
theorem inner_polyWeightedProjOp_eq_trialP {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {f : EnergySpace N 1} (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    ⟪f, polyWeightedProjOp γ N (by omega) hγ f⟫_ℝ =
      ⟪trialP N hN f, polyWeightedProjOp γ N (by omega) hγ (trialP N hN f)⟫_ℝ := by
  have hTh := polyWeightedProjOp_trialH_eq_zero hN hγ hf
  have hsym := polyWeightedProjOp_isSymmetric γ N (by omega) hγ (trialH N hN f) (trialP N hN f)
  simp only [ContinuousLinearMap.coe_coe] at hsym
  conv_lhs => rw [← trialP_add_trialH N hN f]
  rw [map_add, hTh, add_zero, inner_add_left, ← hsym, hTh, inner_zero_left, add_zero]

/-- Equation `\label{red2X}`: for `f ⊥ 1`,
`G̃_{γ,N}(f, f) = ∫ W̃^{(γ)} f^2 dσ_N - ⟪p, P̃^{(γ)} p⟫`. -/
theorem polyReducedForm_eq_sub_trialP {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {f : EnergySpace N 1} (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    polyReducedForm γ N (by omega) hγ f f =
      ∫ η, polyAvgWeight γ N η * f η ^ 2 ∂uniformSimplexMeasure N 1 -
        ⟪trialP N hN f, polyWeightedProjOp γ N (by omega) hγ (trialP N hN f)⟫_ℝ := by
  rw [polyReducedForm_def, inner_polyWeightedProjOp_eq_trialP hN hγ hf]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

end TrialDecomp

/-! ### Quadratic form upper bound on `g` (Lemma `\label{gPUB}`) -/

section TrialGBound

/-- Lemma `\label{gPUB}` (equation `\label{gPUB1}`): there exists an absolute constant `C ≥ 0`
such that for all `3 ≤ N`, `γ ∈ [0, 1]`, and `f ⊥ 1`,
`⟪g, P̃^{(γ)} g⟫ ≤ (1 / N) ∑_k ∫ m_N^{(γ)}(η_k) φ_k(η_k)^2 dσ_N + (C / N^2) ‖g‖^2`. -/
theorem inner_polyWeightedProjOp_trialG_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          ⟪trialG N hN f, polyWeightedProjOp γ N (by omega) hγ (trialG N hN f)⟫_ℝ ≤
            (1 / (N : ℝ)) * ∑ k : Fin N,
              ∫ η, polyWeight γ N (η k) * (trialPhi N hN f k (η k)) ^ 2
                ∂uniformSimplexMeasure N 1 +
            (C / ((N : ℝ) ^ 2)) * ‖trialG N hN f‖ ^ 2 := by
  refine ⟨54, by norm_num, fun N hN γ hγ f _ ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let φ := trialPhi N hN f
  let v : Fin N → MarginalSpace N := fun k ↦ ∑ j ∈ Finset.univ.erase k, corrOp N hN2 (φ j)
  let κ : ℝ := 2 / ((N : ℝ) * ((N : ℝ) - 1))
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_le : κ ≤ 3 / (N : ℝ) ^ 2 := by
    dsimp only [κ]; rw [div_le_div_iff₀ (mul_pos hNpos hNm1_pos) (sq_pos_of_pos hNpos)]; nlinarith
  set T1 : ℝ := ∑ j : Fin N, ‖φ j‖; set S : ℝ := ∑ j : Fin N, ‖φ j‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT1_sq : T1 ^ 2 ≤ (N : ℝ) * S := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, T1, S] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (‖φ ·‖)
  have hv_norm : ∀ k : Fin N, ‖v k‖ ≤ κ * T1 := fun k ↦
    calc ‖v k‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖corrOp N hN2 (φ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, κ * ‖φ j‖ := Finset.sum_le_sum fun j _ ↦ by
          have hK := norm_corrOp_le_of_ortho_zero_one hN2
            (trialPhi_ortho_zero N hN f j) (trialPhi_ortho_one N hN f j)
          rwa [corrEigenval_two hN2, abs_of_nonneg hκ_nn] at hK
      _ ≤ κ * T1 := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _)
              fun _ _ _ ↦ norm_nonneg _) hκ_nn
  have hPk_g : ∀ k : Fin N, coordProjOp N k (trialG N hN f) =
      coordEmbed N hN2 k (φ k) + coordEmbed N hN2 k (v k) := fun k ↦ by
    rw [trialG_def, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      coordProjOp_coordEmbed]; congr 1; rw [map_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      coordProjOp_coordEmbed_ne hN2 (Finset.ne_of_mem_erase hj) (φ j)
  have hterm : ∀ k : Fin N,
      ∫ η, polyWeight γ N (η k) * (coordProjOp N k (trialG N hN f) η) ^ 2
        ∂uniformSimplexMeasure N 1 ≤
        ∫ η, polyWeight γ N (η k) * (φ k (η k)) ^ 2 ∂uniformSimplexMeasure N 1 +
          4 * κ * T1 * ‖φ k‖ + 2 * (κ * T1) ^ 2 := fun k ↦ by
    have hwm : Measurable (fun η : EuclideanSpace ℝ (Fin N) ↦ polyWeight γ N (η k)) :=
      (measurable_polyWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable
    have hwb := ae_abs_polyWeight_le_two hN hγ k
    let Mk := mulBoundedOp (uniformSimplexMeasure N 1) _ 2 (by norm_num) hwm hwb
    have hMk : ∀ x y : EnergySpace N 1, ⟪x, Mk y⟫_ℝ ≤ 2 * ‖x‖ * ‖y‖ := fun x y ↦ by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm x (Mk y))
      have h2 := (Mk.le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (norm_mulBoundedOp_le _ _ _ (by norm_num) hwm hwb) (norm_nonneg y))
      nlinarith [norm_nonneg x]
    let ak := coordEmbed N hN2 k (φ k); let bk := coordEmbed N hN2 k (v k)
    have hLHS : ∫ η, polyWeight γ N (η k) * (coordProjOp N k (trialG N hN f) η) ^ 2
        ∂uniformSimplexMeasure N 1 = ⟪ak, Mk ak⟫_ℝ + 2 * ⟪ak, Mk bk⟫_ℝ + ⟪bk, Mk bk⟫_ℝ := by
      rw [← inner_mulBoundedOp_self_eq_integral _ _ 2 (by norm_num) hwm hwb, hPk_g k]
      change ⟪ak + bk, Mk (ak + bk)⟫_ℝ = _
      have hsym := mulBoundedOp_isSymmetric _ _ 2 (by norm_num) hwm hwb bk ak
      simp only [ContinuousLinearMap.coe_coe] at hsym
      change ⟪Mk bk, ak⟫_ℝ = ⟪bk, Mk ak⟫_ℝ at hsym
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hsym,
        real_inner_comm (Mk bk) ak]; ring
    have hdiag : ⟪ak, Mk ak⟫_ℝ =
        ∫ η, polyWeight γ N (η k) * (φ k (η k)) ^ 2 ∂uniformSimplexMeasure N 1 := by
      rw [inner_mulBoundedOp_self_eq_integral]
      exact integral_congr_ae ((coeFn_coordEmbed N hN2 k (φ k)).mono fun _ h ↦ by dsimp; rw [h])
    have hab : ⟪ak, Mk bk⟫_ℝ ≤ 2 * ‖φ k‖ * ‖v k‖ := by
      have h := hMk ak bk
      change ⟪ak, Mk bk⟫_ℝ ≤ 2 * ‖coordEmbed N hN2 k (φ k)‖ * ‖coordEmbed N hN2 k (v k)‖ at h
      rwa [(coordEmbed N hN2 k).norm_map, (coordEmbed N hN2 k).norm_map] at h
    have hbb : ⟪bk, Mk bk⟫_ℝ ≤ 2 * ‖v k‖ * ‖v k‖ := by
      have h := hMk bk bk
      change ⟪bk, Mk bk⟫_ℝ ≤ 2 * ‖coordEmbed N hN2 k (v k)‖ * ‖coordEmbed N hN2 k (v k)‖ at h
      rwa [(coordEmbed N hN2 k).norm_map] at h
    rw [hLHS, hdiag]; nlinarith [hv_norm k, norm_nonneg (φ k), norm_nonneg (v k)]
  have hsum_le :
      ⟪trialG N hN f, polyWeightedProjOp γ N hN2 hγ (trialG N hN f)⟫_ℝ ≤
        (1 / (N : ℝ)) * ∑ k : Fin N,
          ∫ η, polyWeight γ N (η k) * (φ k (η k)) ^ 2 ∂uniformSimplexMeasure N 1 +
          ((4 * κ / (N : ℝ)) * T1 ^ 2 + 2 * κ ^ 2 * T1 ^ 2) := by
    rw [inner_polyWeightedProjOp_self_eq]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (N : ℝ))).trans_eq
      (by field_simp [hNpos.ne']; ring)
  have herr1 : (4 * κ / (N : ℝ)) * T1 ^ 2 ≤ (12 / (N : ℝ) ^ 2) * S := by
    have h1 : (4 * κ / (N : ℝ)) * T1 ^ 2 ≤ (4 * κ / (N : ℝ)) * ((N : ℝ) * S) :=
      mul_le_mul_of_nonneg_left hT1_sq (by positivity)
    rw [show (4 * κ / (N : ℝ)) * ((N : ℝ) * S) = 4 * κ * S by field_simp [hNpos.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hκ_le (by norm_num)).trans_eq (by ring)) hS_nn)
  have herr2 : 2 * κ ^ 2 * T1 ^ 2 ≤ (6 / (N : ℝ) ^ 2) * S := by
    have hN3 : 18 / (N : ℝ) ^ 3 ≤ 6 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hNpos 3) (sq_pos_of_pos hNpos)]; nlinarith
    have h1 :
        2 * κ ^ 2 * T1 ^ 2 ≤ 2 * (3 / (N : ℝ) ^ 2) ^ 2 * ((N : ℝ) * S) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_nn hκ_le 2) (by norm_num))
      hT1_sq (sq_nonneg _) (by positivity)
    rw [show 2 * (3 / (N : ℝ) ^ 2) ^ 2 * ((N : ℝ) * S) = (18 / (N : ℝ) ^ 3) * S by
      field_simp [hNpos.ne']; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hN3 hS_nn)
  have h18 : (18 / (N : ℝ) ^ 2) * S ≤ (54 / (N : ℝ) ^ 2) * ‖trialG N hN f‖ ^ 2 := by
    rw [trialG_def]
    exact (mul_le_mul_of_nonneg_left
      (sum_norm_sq_le_three_mul_of_isCanonicalCoeff hN (isCanonicalCoeff_trialPhi N hN f))
      (by positivity)).trans_eq (by ring)
  exact hsum_le.trans (by
    have hsum18 : (12 / (N : ℝ) ^ 2) * S + (6 / (N : ℝ) ^ 2) * S = (18 / (N : ℝ) ^ 2) * S := by
      ring
    linarith)

end TrialGBound

/-! ### Exact coordinate projection identity on `s` (Lemma `\label{SEIG}` and `\label{sPUB1}`) -/

section TrialSProjection

/-- Lemma `\label{SEIG}` (equation `\label{SEIG1}`): for `3 ≤ N`, `f ∈ H_N`, and every `k`,
`P_k s = (N / (N - 1)) • ι_k(ψ_k)`. -/
theorem coordProjOp_trialS {N : ℕ} (hN : 3 ≤ N) (f : EnergySpace N 1) (k : Fin N) :
    coordProjOp N k (trialS N hN f) =
      ((N : ℝ) / ((N : ℝ) - 1)) • coordEmbed N (by omega) k (trialPsi N hN f k) := by
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have herase : ∑ j ∈ Finset.univ.erase k, trialAlpha N hN f j = -trialAlpha N hN f k := by
    linarith [Finset.add_sum_erase Finset.univ (trialAlpha N hN f) (Finset.mem_univ k),
      sum_trialAlpha_eq_zero N hN f]
  have hoff : ∑ j ∈ Finset.univ.erase k,
      coordProjOp N k (coordEmbed N hN2 j (trialPsi N hN f j)) =
      (1 / ((N : ℝ) - 1)) • coordEmbed N hN2 k (trialPsi N hN f k) := by
    have hterm : ∀ j ∈ Finset.univ.erase k,
        coordProjOp N k (coordEmbed N hN2 j (trialPsi N hN f j)) =
          (trialAlpha N hN f j * (-1 / ((N : ℝ) - 1))) •
            coordEmbed N hN2 k (orthoPoly N hN2 1) := fun j hj ↦ by
      rw [coordProjOp_coordEmbed_ne hN2 (Finset.ne_of_mem_erase hj), trialPsi_def, map_smul,
        corrOp_orthoPoly hN2 1, corrEigenval_one hN2, smul_smul, map_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul, herase, trialPsi_def,
      map_smul, smul_smul]; congr 1; field_simp [hNm1]
  rw [trialS_def, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    coordProjOp_coordEmbed, hoff]
  simpa only [add_smul, one_smul] using
    congrArg (· • coordEmbed N hN2 k (trialPsi N hN f k))
      (by field_simp [hNm1]; ring : (1 : ℝ) + 1 / ((N : ℝ) - 1) = (N : ℝ) / ((N : ℝ) - 1))

/-- Equation `\label{sPUB1}`: exact identity for `⟪s, P̃^{(γ)} s⟫`. -/
theorem inner_polyWeightedProjOp_trialS_eq {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    ⟪trialS N hN f, polyWeightedProjOp γ N (by omega) hγ (trialS N hN f)⟫_ℝ =
      ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 *
        ((1 / (N : ℝ)) * ∑ k : Fin N,
          ∫ η, polyWeight γ N (η k) * (trialPsi N hN f k (η k)) ^ 2
            ∂uniformSimplexMeasure N 1) := by
  rw [inner_polyWeightedProjOp_self_eq, mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_const_mul, coordProjOp_trialS hN f k]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((N : ℝ) / ((N : ℝ) - 1))
      (coordEmbed N (by omega) k (trialPsi N hN f k)),
    coeFn_coordEmbed N (by omega) k (trialPsi N hN f k)] with η hsmul hcoe
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hcoe]; ring

end TrialSProjection

/-! ### `L⁴` norm estimate on `s` (Lemma `\label{sL4B}`) -/

section TrialSL4

private theorem coeFn_trialS_eq_sum {N : ℕ} (hN : 3 ≤ N) (f : EnergySpace N 1) :
    (trialS N hN f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N 1]
      fun η ↦ Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) *
        ∑ j : Fin N, trialAlpha N hN f j * (η j - 1) := by
  have hN2 : 2 ≤ N := by omega
  have hae : ∀ᵐ η ∂uniformSimplexMeasure N 1, ∀ j : Fin N,
      (coordEmbed N hN2 j (trialPsi N hN f j)) η =
        trialAlpha N hN f j * (Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) * (η j - 1)) :=
    ae_all_iff.mpr fun j ↦ by
      have hsm : (trialPsi N hN f j : ℝ → ℝ) =ᵐ[marginalMeasure N]
          fun t ↦ trialAlpha N hN f j * (orthoPoly N hN2 1) t := by
        rw [trialPsi_def]
        exact (Lp.coeFn_smul (trialAlpha N hN f j) (orthoPoly N hN2 1)).mono fun _ ht ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using ht
      filter_upwards [coeFn_coordEmbed N hN2 j (trialPsi N hN f j),
        (measurePreserving_coordProj hN2 j).quasiMeasurePreserving.ae hsm,
        (measurePreserving_coordProj hN2 j).quasiMeasurePreserving.ae (coeFn_orthoPoly_one hN2)]
        with η h1 h2 h3; rw [h1, h2, h3]
  rw [trialS_def]
  refine (coeFn_finset_sum_energySpace Finset.univ _).trans (hae.mono fun η hη ↦ ?_)
  dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hη j]; ring

/-- `trialS N hN f` belongs to `L⁴(σ_{N,1})` for all `3 ≤ N` and `f ∈ H_N`. -/
theorem memLp_four_trialS {N : ℕ} (hN : 3 ≤ N) (f : EnergySpace N 1) :
    MemLp (trialS N hN f : EuclideanSpace ℝ (Fin N) → ℝ) 4 (uniformSimplexMeasure N 1) := by
  refine MemLp.of_bound (Lp.aestronglyMeasurable (trialS N hN f))
    (Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) * (N : ℝ) * ∑ j : Fin N, |trialAlpha N hN f j|) ?_
  filter_upwards [coeFn_trialS_eq_sum hN f,
    ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos] with η hη hsimp
  rw [Real.norm_eq_abs, hη, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _); rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hIcc := coord_mem_Icc hsimp j; have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  rw [abs_mul, mul_comm (N : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩) (abs_nonneg _)

/-- Lemma `\label{sL4B}` (equation `\label{sL4B1}`): there exists an absolute constant `C ≥ 0`
such that for all `3 ≤ N` and `f ⊥ 1`, `‖s‖_{L⁴(σ_N)} ≤ C √N ‖s‖_{L²(σ_N)}`. -/
theorem eLpNorm_four_trialS_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          (eLpNorm (trialS N hN f : EuclideanSpace ℝ (Fin N) → ℝ) 4
              (uniformSimplexMeasure N 1)).toReal ≤
            C * Real.sqrt (N : ℝ) * ‖trialS N hN f‖ := by
  refine ⟨6, by norm_num, fun N hN f _ ↦ ?_⟩
  let μ := uniformSimplexMeasure N 1
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc_sq : Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) ^ 2 ≤ 2 := by
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ hNm1_pos]; linarith
  set A : ℝ := ∑ j : Fin N, trialAlpha N hN f j ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpt : ∀ᵐ η ∂μ, (trialS N hN f η) ^ 4 ≤ 4 * A ^ 2 * (∑ j : Fin N, η j ^ 2) ^ 2 := by
    filter_upwards [coeFn_trialS_eq_sum hN f,
      ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos] with η hη hsimp
    have hsumη : ∑ j : Fin N, η j = (N : ℝ) := by
      simpa only [mul_one] using sum_of_mem_energySimplex (by omega : 1 ≤ N) hsimp
    have hshift : ∑ j : Fin N, (η j - 1) ^ 2 ≤ ∑ j : Fin N, η j ^ 2 := by
      have hexp : ∑ j : Fin N, (η j - 1) ^ 2 = (∑ j : Fin N, η j ^ 2) - (N : ℝ) := by
        simp only [show ∀ j : Fin N, (η j - 1) ^ 2 = η j ^ 2 - 2 * η j + 1 from fun _ ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumη,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
      linarith
    have hsq : (trialS N hN f η) ^ 2 ≤ 2 * A * ∑ j : Fin N, η j ^ 2 := by
      rw [hη, mul_pow]
      have h1 := mul_le_mul hc_sq
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (trialAlpha N hN f) (fun j ↦ η j - 1))
        (sq_nonneg _) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hshift hA_nn]
    have hpow := pow_le_pow_left₀ (sq_nonneg (trialS N hN f η)) hsq 2
    linarith [show ((trialS N hN f η) ^ 2) ^ 2 = (trialS N hN f η) ^ 4 by ring,
      show (2 * A * ∑ j : Fin N, η j ^ 2) ^ 2 = 4 * A ^ 2 * (∑ j : Fin N, η j ^ 2) ^ 2 by ring]
  let q : Fin N → EnergySpace N 1 := fun j ↦ coordEmbed N hN2 j (monomialLp N hN2 2)
  have hq_coe : ((∑ j : Fin N, q j : EnergySpace N 1) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
      fun η ↦ ∑ j : Fin N, η j ^ 2 :=
    (coeFn_finset_sum_energySpace Finset.univ q).trans
      ((ae_all_iff.mpr fun j ↦ (coeFn_coordEmbed N hN2 j (monomialLp N hN2 2)).trans
        ((measurePreserving_coordProj hN2 j).quasiMeasurePreserving.ae
          (coeFn_monomialLp N hN2 2))).mono fun _ hη ↦ Finset.sum_congr rfl fun j _ ↦ hη j)
  have hint_sum_le : ∫ η, (∑ j : Fin N, η j ^ 2) ^ 2 ∂μ ≤ 24 * (N : ℝ) ^ 2 := by
    have hq_norm : ∀ j : Fin N, ‖q j‖ ≤ Real.sqrt 24 := fun j ↦ Real.le_sqrt_of_sq_le (by
      rw [(coordEmbed N hN2 j).norm_map]
      exact (norm_monomialLp_sq_le hN2 2).trans_eq (by norm_num [Nat.factorial]))
    have hnorm : ‖∑ j : Fin N, q j‖ ≤ (N : ℝ) * Real.sqrt 24 :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hq_norm j).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [show ∫ η, (∑ j : Fin N, η j ^ 2) ^ 2 ∂μ = ‖∑ j : Fin N, q j‖ ^ 2 by
      rw [norm_sq_eq_integral_sq]
      exact integral_congr_ae (hq_coe.mono fun _ h ↦ by dsimp only; rw [h])]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hpow; linarith
  have hint_s4 : Integrable (fun η ↦ (trialS N hN f η) ^ 4) μ :=
    ((memLp_four_trialS hN f).integrable_norm_pow (by norm_num)).congr
      (Filter.Eventually.of_forall fun η ↦ by
        dsimp only; rw [Real.norm_eq_abs,
          show |trialS N hN f η| ^ 4 = ((|trialS N hN f η|) ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hint_s4_le : ∫ η, (trialS N hN f η) ^ 4 ∂μ ≤
      (6 * Real.sqrt (N : ℝ) * ‖trialS N hN f‖) ^ 4 := by
    have hA_le : A ≤ 3 * ‖trialS N hN f‖ ^ 2 := by
      have h := sum_norm_sq_le_three_mul_of_isCanonicalCoeff hN (isCanonicalCoeff_trialPsi N hN f)
      rw [← trialS_def] at h; simpa only [A, norm_trialPsi, sq_abs] using h
    have hint_sum_sq :
        Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ (∑ j : Fin N, η j ^ 2) ^ 2) μ :=
      ((Lp.memLp (∑ j : Fin N, q j)).integrable_sq).congr (hq_coe.mono fun _ h ↦ by dsimp; rw [h])
    have hsqN : Real.sqrt (N : ℝ) ^ 4 = (N : ℝ) ^ 2 := by
      rw [show Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt hNpos.le]
    calc ∫ η, (trialS N hN f η) ^ 4 ∂μ
        ≤ 4 * A ^ 2 * ∫ η, (∑ j : Fin N, η j ^ 2) ^ 2 ∂μ := by
          rw [← integral_const_mul]; exact integral_mono_ae hint_s4 (hint_sum_sq.const_mul _) hpt
      _ ≤ 4 * (9 * ‖trialS N hN f‖ ^ 4) * (24 * (N : ℝ) ^ 2) := mul_le_mul
          (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hA_nn hA_le 2).trans_eq (by ring))
            (by norm_num)) hint_sum_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ ≤ (6 * Real.sqrt (N : ℝ) * ‖trialS N hN f‖) ^ 4 := by
          rw [mul_pow, mul_pow, hsqN]
          nlinarith [show 0 ≤ (N : ℝ) ^ 2 * ‖trialS N hN f‖ ^ 4 by positivity]
  have hlint : ∫⁻ η, ‖trialS N hN f η‖ₑ ^ (4 : ℝ) ∂μ =
      ENNReal.ofReal (∫ η, (trialS N hN f η) ^ 4 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_s4
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun η ↦ ?_
    rw [← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show |trialS N hN f η| ^ 4 = ((|trialS N hN f η|) ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div, hlint,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  have hRHS_nn : 0 ≤ 6 * Real.sqrt (N : ℝ) * ‖trialS N hN f‖ := by positivity
  calc (∫ η, (trialS N hN f η) ^ 4 ∂μ) ^ (4 : ℝ)⁻¹
      ≤ ((6 * Real.sqrt (N : ℝ) * ‖trialS N hN f‖) ^ (4 : ℕ)) ^ (4 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_s4_le (by norm_num)
    _ = 6 * Real.sqrt (N : ℝ) * ‖trialS N hN f‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRHS_nn]; norm_num

end TrialSL4

/-! ### Weighted second-moment bounds on `g` and `s` (Lemma `\label{gv4lem}`) -/

section WeightedSecondMoment

private theorem integral_sq_mul_coord_sq_le {N : ℕ} (hN : 3 ≤ N) {j k : Fin N} (hjk : j ≠ k)
    (u : MarginalSpace N) :
    ∫ η, (u (η j)) ^ 2 * η k ^ 2 ∂uniformSimplexMeasure N 1 ≤ 3 * ‖u‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have hsm : AEStronglyMeasurable[coordSigma N j]
      (fun η : EuclideanSpace ℝ (Fin N) ↦ u (η j) ^ 2) μ := by
    rw [coordSigma_def]
    exact (((Lp.stronglyMeasurable u).pow 2).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  have hint_prod : Integrable (fun η ↦ u (η j) ^ 2 * η k ^ 2) μ :=
    (integrable_mul_coordEmbed_pair hN2 (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
      ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
      (ae_abs_coord_pow_le_simplex hN2 k 2) j j u u).congr
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hpull : μ[fun η ↦ u (η j) ^ 2 * η k ^ 2 | coordSigma N j] =ᵐ[μ]
      fun η ↦ u (η j) ^ 2 * μ[fun η ↦ η k ^ 2 | coordSigma N j] η :=
    condExp_mul_of_aestronglyMeasurable_left hsm hint_prod (integrable_coord_sq hN2 k)
  have hint_u2 : Integrable (fun η ↦ u (η j) ^ 2) μ :=
    ((Lp.memLp (coordEmbed N hN2 j u)).integrable_sq).congr
      ((coeFn_coordEmbed N hN2 j u).mono fun _ h ↦ by dsimp only; rw [h])
  have hce_le : ∀ᵐ η ∂μ,
      u (η j) ^ 2 * (2 * ((N : ℝ) - η j) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1))) ≤ 3 * u (η j) ^ 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos).mono fun η hη ↦ by
      have hIcc := coord_mem_Icc hη j
      nlinarith [sq_nonneg (u (η j)), condExp_coord_sq_given_coord_le hN hIcc.1 hIcc.2]
  have hint_ce : Integrable (fun η ↦ u (η j) ^ 2 *
      (2 * ((N : ℝ) - η j) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)))) μ :=
    (hint_u2.const_mul 3).mono'
      (((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
        (measurePreserving_coordProj hN2 j).quasiMeasurePreserving).pow 2 |>.mul (by fun_prop))
      (hce_le.mono fun _ h ↦ by
        have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (div_nonneg (by positivity) (by nlinarith)))]; exact h)
  calc ∫ η, u (η j) ^ 2 * η k ^ 2 ∂μ
      = ∫ η, μ[fun η ↦ u (η j) ^ 2 * η k ^ 2 | coordSigma N j] η ∂μ :=
        (integral_condExp (coordSigma_le N j)).symm
    _ = ∫ η, u (η j) ^ 2 * (2 * ((N : ℝ) - η j) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1))) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, condExp_coord_sq_given_coord hN hjk.symm] with _ h1 h2; rw [h1, h2]
    _ ≤ ∫ η, 3 * u (η j) ^ 2 ∂μ := integral_mono_ae hint_ce (hint_u2.const_mul 3) hce_le
    _ = 3 * ‖u‖ ^ 2 := by
        rw [integral_const_mul, ← (coordEmbed N hN2 j).norm_map, norm_sq_eq_integral_sq]
        exact congrArg (3 * ·) (integral_congr_ae
          ((coeFn_coordEmbed N hN2 j u).mono fun _ h ↦ by dsimp only; rw [h]))

private theorem abs_integral_pair_mul_pow_le {N : ℕ} (hN : 3 ≤ N) {a b : Fin N} (hab : a ≠ b)
    (m : ℕ) {u v : MarginalSpace N} (hu0 : ⟪u, orthoPoly N (by omega) 0⟫_ℝ = 0) :
    |∫ η, u (η a) * v (η b) * η b ^ m ∂uniformSimplexMeasure N 1| ≤
      ((N : ℝ) ^ m / (2 * ((N : ℝ) - 1))) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [integral_coordEmbed_pair_mul_pow hN2 hab m u v]
  have hKu := norm_corrOp_le_of_ortho_zero hN2 hu0
  rw [corrEigenval_one hN2, abs_div, abs_neg, abs_one, abs_of_pos hNm1_pos] at hKu
  calc |⟪corrOp N hN2 u, mulPowOp N hN2 m v⟫_ℝ|
      ≤ ‖corrOp N hN2 u‖ * ‖mulPowOp N hN2 m v‖ := abs_real_inner_le_norm _ _
    _ ≤ ((1 / ((N : ℝ) - 1)) * ‖u‖) * ((N : ℝ) ^ m * ‖v‖) :=
        mul_le_mul hKu (norm_mulPowOp_apply_le hN2 m v) (norm_nonneg _) (by positivity)
    _ = ((N : ℝ) ^ m / (2 * ((N : ℝ) - 1))) * (2 * (‖u‖ * ‖v‖)) := by field_simp [hNm1_pos.ne']
    _ ≤ ((N : ℝ) ^ m / (2 * ((N : ℝ) - 1))) * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]) (by positivity)

private theorem abs_integral_pair_mul_both_le {N : ℕ} (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j)
    (φ ψ : MarginalSpace N) :
    |∫ η, φ (η i) * ψ (η j) * (η i * η j) ∂uniformSimplexMeasure N 1| ≤
      ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1)) + 1) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let wi := mulPowOp N hN2 1 φ; let wj := mulPowOp N hN2 1 ψ
  let mi : ℝ := ⟪wi, marginalConstOne N⟫_ℝ; let mj : ℝ := ⟪wj, marginalConstOne N⟫_ℝ
  let ξi := wi - mi • marginalConstOne N; let ξj := wj - mj • marginalConstOne N
  have hξ_orth : ∀ u : MarginalSpace N,
      ⟪mulPowOp N hN2 1 u - ⟪mulPowOp N hN2 1 u, marginalConstOne N⟫_ℝ • marginalConstOne N,
        marginalConstOne N⟫_ℝ = 0 := fun u ↦ by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_marginalConstOne hN2, one_pow, mul_one, sub_self]
  have hsplit : ⟪wi, corrOp N hN2 wj⟫_ℝ = ⟪ξi, corrOp N hN2 ξj⟫_ℝ + mi * mj := by
    have h2 : ⟪marginalConstOne N, corrOp N hN2 ξj⟫_ℝ = 0 := by
      rw [← corrOp_symm hN2, corrOp_marginalConstOne, real_inner_comm, hξ_orth ψ]
    conv_lhs => rw [show wi = ξi + mi • marginalConstOne N by simp [ξi],
      show wj = ξj + mj • marginalConstOne N by simp [ξj]]
    rw [map_add, map_smul, corrOp_marginalConstOne, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hξ_orth φ, h2, real_inner_self_eq_norm_sq, norm_marginalConstOne hN2,
      one_pow]; ring
  have hm_bound : ∀ u : MarginalSpace N,
      |⟪mulPowOp N hN2 1 u, marginalConstOne N⟫_ℝ| ≤ Real.sqrt 2 * ‖u‖ := fun u ↦ by
    have heq : ⟪mulPowOp N hN2 1 u, marginalConstOne N⟫_ℝ = ⟪monomialLp N hN2 1, u⟫_ℝ := by
      rw [inner_marginalConstOne_eq_integral, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_mulPowOp hN2 1 u, coeFn_monomialLp N hN2 1] with _ ht1 ht2
      rw [ht1, Real.inner_apply, ht2, pow_one, mul_comm]
    have hmon1 : ‖monomialLp N hN2 1‖ ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le
      ((norm_monomialLp_sq_le hN2 1).trans_eq (by norm_num [Nat.factorial]))
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hmon1 (norm_nonneg u))
  have hξ_norm : ∀ u : MarginalSpace N,
      ‖mulPowOp N hN2 1 u - ⟪mulPowOp N hN2 1 u, marginalConstOne N⟫_ℝ • marginalConstOne N‖ ≤
        (N : ℝ) * ‖u‖ := fun u ↦ by
    set w := mulPowOp N hN2 1 u
    have hpyth : ‖w - ⟪w, marginalConstOne N⟫_ℝ • marginalConstOne N‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        norm_marginalConstOne hN2, mul_one, sq_abs]
      nlinarith [sq_nonneg ⟪w, marginalConstOne N⟫_ℝ]
    have hle : ‖w - ⟪w, marginalConstOne N⟫_ℝ • marginalConstOne N‖ ≤ ‖w‖ := by
      nlinarith [norm_nonneg (w - ⟪w, marginalConstOne N⟫_ℝ • marginalConstOne N), norm_nonneg w]
    exact hle.trans (by simpa only [pow_one] using norm_mulPowOp_apply_le hN2 1 u)
  have hξ_term : |⟪ξi, corrOp N hN2 ξj⟫_ℝ| ≤
      ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1))) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
    have hK := norm_corrOp_le_of_ortho_zero hN2 (by rw [orthoPoly_zero hN2]; exact hξ_orth ψ)
    rw [corrEigenval_one hN2, abs_div, abs_neg, abs_one, abs_of_pos hNm1_pos] at hK
    calc |⟪ξi, corrOp N hN2 ξj⟫_ℝ| ≤ ‖ξi‖ * ‖corrOp N hN2 ξj‖ := abs_real_inner_le_norm _ _
      _ ≤ ((N : ℝ) * ‖φ‖) * ((1 / ((N : ℝ) - 1)) * ((N : ℝ) * ‖ψ‖)) := mul_le_mul (hξ_norm φ)
          (hK.trans (mul_le_mul_of_nonneg_left (hξ_norm ψ) (by positivity))) (norm_nonneg _)
          (by positivity)
      _ = ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1))) * (2 * (‖φ‖ * ‖ψ‖)) := by field_simp [hNm1_pos.ne']
      _ ≤ ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1))) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖φ‖ - ‖ψ‖)]) (by positivity)
  have hm_term : |mi * mj| ≤ ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 := by
    rw [abs_mul]; have h := mul_le_mul (hm_bound φ) (hm_bound ψ) (abs_nonneg _) (by positivity)
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [sq_nonneg (‖φ‖ - ‖ψ‖)]
  rw [integral_coordEmbed_pair_mul_both hN2 hij φ ψ]
  change |⟪wi, corrOp N hN2 wj⟫_ℝ| ≤ _; rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hξ_term hm_term).trans_eq (by ring))

private theorem abs_integral_triple_distinct_le {N : ℕ} (hN : 3 ≤ N)
    {i j k : Fin N} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) {φ ψ : MarginalSpace N}
    (hφ0 : ⟪φ, orthoPoly N (by omega) 0⟫_ℝ = 0) (hψ0 : ⟪ψ, orthoPoly N (by omega) 0⟫_ℝ = 0) :
    |∫ η, φ (η i) * ψ (η j) * η k ^ 2 ∂uniformSimplexMeasure N 1| ≤
      (15 * (N : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
  let μ := uniformSimplexMeasure N 1; have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set D : ℝ := ((N : ℝ) - 1) * ((N : ℝ) - 2); have hden_pos : (0 : ℝ) < D := by positivity
  have hint_pow : ∀ (l : Fin N) (m : ℕ), Integrable (fun η ↦ φ (η i) * ψ (η j) * η l ^ m) μ :=
    fun l m ↦ integrable_mul_coordEmbed_pair hN2 (fun η ↦ η l ^ m) ((N : ℝ) ^ m)
      ((PiLp.continuous_apply 2 _ l).measurable.pow_const m)
      (ae_abs_coord_pow_le_simplex hN2 l m) i j φ ψ
  have hsm : AEStronglyMeasurable[coordPairSigma N i j]
      (fun η : EuclideanSpace ℝ (Fin N) ↦ φ (η i) * ψ (η j)) μ := by
    rw [coordPairSigma_def]
    exact (((Lp.stronglyMeasurable φ).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable ψ).comp_measurable measurable_snd)).comp_measurable
      (measurable_iff_comap_le (f := fun η : EuclideanSpace ℝ (Fin N) ↦ (η i, η j)).mpr le_rfl)
      |>.aestronglyMeasurable
  have hpull : μ[fun η ↦ φ (η i) * ψ (η j) * η k ^ 2 | coordPairSigma N i j] =ᵐ[μ]
      fun η ↦ φ (η i) * ψ (η j) * μ[fun η ↦ η k ^ 2 | coordPairSigma N i j] η :=
    condExp_mul_of_aestronglyMeasurable_left hsm (hint_pow k 2) (integrable_coord_sq hN2 k)
  let c0 : ℝ := 2 * (N : ℝ) ^ 2 / D; let c1 : ℝ := 4 * (N : ℝ) / D
  let c2 : ℝ := 2 / D; let c3 : ℝ := 4 / D
  let f0 : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * η j ^ 0
  let f1i : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * η i ^ 1
  let f1j : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * η j ^ 1
  let f2i : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * η i ^ 2
  let f2j : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * η j ^ 2
  let f11 : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ φ (η i) * ψ (η j) * (η i * η j)
  have hint11 : Integrable f11 μ := integrable_mul_coordEmbed_pair hN2 (fun η ↦ η i * η j)
    ((N : ℝ) ^ 2) ((PiLp.continuous_apply 2 _ i).measurable.mul
      (PiLp.continuous_apply 2 _ j).measurable)
    (by filter_upwards [ae_abs_coord_pow_le_simplex hN2 i 1,
          ae_abs_coord_pow_le_simplex hN2 j 1] with η hi hj
        simp only [pow_one] at hi hj; rw [abs_mul, sq]
        exact mul_le_mul hi hj (abs_nonneg _) (Nat.cast_nonneg N)) i j φ ψ
  have hexp : ∫ η, φ (η i) * ψ (η j) * η k ^ 2 ∂μ =
      c0 * ∫ η, f0 η ∂μ - c1 * (∫ η, f1i η ∂μ + ∫ η, f1j η ∂μ) +
        c2 * (∫ η, f2i η ∂μ + ∫ η, f2j η ∂μ) + c3 * ∫ η, f11 η ∂μ := by
    have hA : Integrable (fun η ↦ c0 * f0 η) μ := (hint_pow j 0).const_mul c0
    have hB : Integrable (fun η ↦ c1 * (f1i η + f1j η)) μ :=
      ((hint_pow i 1).add (hint_pow j 1)).const_mul c1
    have hC : Integrable (fun η ↦ c2 * (f2i η + f2j η)) μ :=
      ((hint_pow i 2).add (hint_pow j 2)).const_mul c2
    have hAB : Integrable (fun η ↦ c0 * f0 η - c1 * (f1i η + f1j η)) μ := hA.sub hB
    have hABC : Integrable
        (fun η ↦ (c0 * f0 η - c1 * (f1i η + f1j η)) + c2 * (f2i η + f2j η)) μ := hAB.add hC
    calc ∫ η, φ (η i) * ψ (η j) * η k ^ 2 ∂μ
        = ∫ η, μ[fun η ↦ φ (η i) * ψ (η j) * η k ^ 2 | coordPairSigma N i j] η ∂μ :=
          (integral_condExp (coordPairSigma_le N i j)).symm
      _ = ∫ η, φ (η i) * ψ (η j) * (2 * ((N : ℝ) - η i - η j) ^ 2 / D) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hpull, condExp_coord_sq_given_pair hN hik.symm hjk.symm hij]
            with _ h1 h2; rw [h1, h2]
      _ = ∫ η, ((c0 * f0 η - c1 * (f1i η + f1j η)) + c2 * (f2i η + f2j η)) + c3 * f11 η ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only [c0, c1, c2, c3, f0, f1i, f1j, f2i, f2j, f11]; ring)
      _ = _ := by rw [integral_add hABC (hint11.const_mul c3), integral_add hAB hC,
          integral_sub hA hB, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_add (hint_pow i 1) (hint_pow j 1),
          integral_add (hint_pow i 2) (hint_pow j 2)]
  have hK_swap : ∀ m : ℕ, |∫ η, φ (η i) * ψ (η j) * η i ^ m ∂μ| ≤
      ((N : ℝ) ^ m / (2 * ((N : ℝ) - 1))) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := fun m ↦ by
    rw [show ∫ η, φ (η i) * ψ (η j) * η i ^ m ∂μ = ∫ η, ψ (η j) * φ (η i) * η i ^ m ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring), add_comm (‖φ‖ ^ 2)]
    exact abs_integral_pair_mul_pow_le hN hij.symm m hψ0
  have hcoef_le :
      c0 * ((N : ℝ) ^ 0 / (2 * ((N : ℝ) - 1))) + c1 * (2 * ((N : ℝ) ^ 1 / (2 * ((N : ℝ) - 1)))) +
        c2 * (2 * ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1)))) +
        c3 * ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1)) + 1) ≤ 15 * (N : ℝ) / D := by
    have heq : c0 * ((N : ℝ) ^ 0 / (2 * ((N : ℝ) - 1))) +
        c1 * (2 * ((N : ℝ) ^ 1 / (2 * ((N : ℝ) - 1)))) +
        c2 * (2 * ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1)))) +
        c3 * ((N : ℝ) ^ 2 / (2 * ((N : ℝ) - 1)) + 1) =
        (9 * (N : ℝ) ^ 2 / ((N : ℝ) - 1) + 4) / D := by
      dsimp only [c0, c1, c2, c3]; field_simp [hden_pos.ne', hNm1_pos.ne']; ring
    rw [heq]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hq : 9 * (N : ℝ) ^ 2 / ((N : ℝ) - 1) ≤ (27 / 2 : ℝ) * (N : ℝ) := by
      rw [div_le_iff₀ hNm1_pos]; nlinarith
    linarith
  have hc0 : 0 ≤ c0 := by positivity
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  rw [hexp]
  have htri := abs_lincomb4_le hc0 hc1 hc2 hc3 (x0 := ∫ η, f0 η ∂μ)
    (x1 := ∫ η, f1i η ∂μ + ∫ η, f1j η ∂μ) (x2 := ∫ η, f2i η ∂μ + ∫ η, f2j η ∂μ)
    (x3 := ∫ η, f11 η ∂μ)
  have hb0 := mul_le_mul_of_nonneg_left
    (abs_integral_pair_mul_pow_le hN hij 0 (u := φ) (v := ψ) hφ0) hc0
  have hb1 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hK_swap 1) (abs_integral_pair_mul_pow_le hN hij 1 (u := φ) (v := ψ) hφ0))) hc1
  have hb2 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hK_swap 2) (abs_integral_pair_mul_pow_le hN hij 2 (u := φ) (v := ψ) hφ0))) hc2
  have hb3 := mul_le_mul_of_nonneg_left (abs_integral_pair_mul_both_le hN hij φ ψ) hc3
  have hmul_P := mul_le_mul_of_nonneg_right hcoef_le (by positivity : 0 ≤ ‖φ‖ ^ 2 + ‖ψ‖ ^ 2)
  linarith

private theorem sum_integral_sq_mul_sum_coordEmbed_sq_le {N : ℕ} (hN : 3 ≤ N)
    {u : Fin N → MarginalSpace N} (hu : IsCanonicalCoeff N (by omega) u)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hchi2 : ∀ k : Fin N, ∀ j ∈ Finset.univ.erase k,
      |∫ η, u j (η j) * u k (η k) * η k ^ 2 ∂uniformSimplexMeasure N 1| ≤
        (C₂ * (N : ℝ) / ((N : ℝ) - 1)) * (‖u j‖ ^ 2 + ‖u k‖ ^ 2)) :
    ∑ k : Fin N,
      ∫ η, η k ^ 2 * ((∑ j : Fin N, coordEmbed N (by omega) j (u j)) η) ^ 2
        ∂uniformSimplexMeasure N 1 ≤
      ∑ k : Fin N,
        ∫ η, (u k (η k)) ^ 2 * η k ^ 2 ∂uniformSimplexMeasure N 1 +
      (3 * (4 * C₂ + 33)) * (N : ℝ) *
        ‖∑ j : Fin N, coordEmbed N (by omega) j (u j)‖ ^ 2 := by
  let μ := uniformSimplexMeasure N 1
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hu0 : ∀ j : Fin N, ⟪u j, orthoPoly N hN2 0⟫_ℝ = 0 := fun j ↦ by
    rw [orthoPoly_zero hN2]; exact ((isCanonicalCoeff_iff N hN2 u).mp hu).1 j
  set U : EnergySpace N 1 := ∑ j : Fin N, coordEmbed N hN2 j (u j)
  set S : ℝ := ∑ j : Fin N, ‖u j‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU_coe : (U : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun η ↦ ∑ j : Fin N, u j (η j) :=
    (coeFn_finset_sum_energySpace Finset.univ _).trans
      ((ae_all_iff.mpr fun j ↦ coeFn_coordEmbed N hN2 j (u j)).mono fun _ hη ↦
        Finset.sum_congr rfl fun j _ ↦ hη j)
  let F : Fin N → Fin N → Fin N → ℝ := fun k i j ↦ ∫ η, u i (η i) * u j (η j) * η k ^ 2 ∂μ
  have hdecomp_k : ∀ k : Fin N,
      ∫ η, η k ^ 2 * (U η) ^ 2 ∂μ = ∑ i : Fin N, ∑ j : Fin N, F k i j := fun k ↦ by
    have hrow : ∀ i : Fin N,
        Integrable (fun η ↦ ∑ j : Fin N, u i (η i) * u j (η j) * η k ^ 2) μ ∧
          ∫ η, (∑ j : Fin N, u i (η i) * u j (η j) * η k ^ 2) ∂μ = ∑ j : Fin N, F k i j :=
      fun i ↦ integral_finset_sum_fun Finset.univ fun j _ ↦
        integrable_mul_coordEmbed_pair hN2 (fun η ↦ η k ^ 2) ((N : ℝ) ^ 2)
          ((PiLp.continuous_apply 2 _ k).measurable.pow_const 2)
          (ae_abs_coord_pow_le_simplex hN2 k 2) i j (u i) (u j)
    have hae_sq : (fun η ↦ η k ^ 2 * (U η) ^ 2) =ᵐ[μ]
        fun η ↦ ∑ i : Fin N, ∑ j : Fin N, u i (η i) * u j (η j) * η k ^ 2 := by
      filter_upwards [hU_coe] with η hη
      rw [hη, sq (∑ j : Fin N, u j (η j)), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [integral_congr_ae hae_sq, (integral_finset_sum_fun Finset.univ fun i _ ↦ (hrow i).1).2]
    exact Finset.sum_congr rfl fun i _ ↦ (hrow i).2
  have hsplit_k : ∀ k : Fin N,
      ∑ i : Fin N, ∑ j : Fin N, F k i j =
        F k k k + 2 * ∑ j ∈ Finset.univ.erase k, F k j k +
          ∑ i ∈ Finset.univ.erase k, F k i i +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, F k i j := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ F k k j) (Finset.mem_univ k)]
    have hoff : ∑ i ∈ Finset.univ.erase k, ∑ j : Fin N, F k i j =
        (∑ i ∈ Finset.univ.erase k, F k i k) + (∑ i ∈ Finset.univ.erase k, F k i i) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, F k i j := by
      have h1 : ∀ i ∈ Finset.univ.erase k, ∑ j : Fin N, F k i j =
          F k i k + (F k i i + ∑ j ∈ (Finset.univ.erase k).erase i, F k i j) := fun i hi ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ.erase k) _ hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
    have hsym_sum : ∑ j ∈ Finset.univ.erase k, F k k j = ∑ j ∈ Finset.univ.erase k, F k j k :=
      Finset.sum_congr rfl fun _ _ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hoff, hsym_sum]; ring
  have hLHS : ∑ k : Fin N, ∫ η, η k ^ 2 * (U η) ^ 2 ∂μ =
      (∑ k : Fin N, ∫ η, (u k (η k)) ^ 2 * η k ^ 2 ∂μ) +
        2 * (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j k) +
        (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j j) +
        ∑ k : Fin N, ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, F k i j := by
    have hdiag : ∑ k : Fin N, F k k k = ∑ k : Fin N, ∫ η, (u k (η k)) ^ 2 * η k ^ 2 ∂μ :=
      Finset.sum_congr rfl fun _ _ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp only [hdecomp_k, hsplit_k, Finset.sum_add_distrib, ← Finset.mul_sum, hdiag]
  have hbound2 : ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j k ≤ 2 * C₂ * (N : ℝ) * S := by
    have hsum : ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j k ≤
        (C₂ * (N : ℝ) / ((N : ℝ) - 1)) * (2 * ((N : ℝ) - 1) * S) := by
      rw [← sum_pair_add_sq hN2 (fun j ↦ ‖u j‖ ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans (hchi2 k j hj)
    exact hsum.trans_eq (by field_simp [hNm1_pos.ne'])
  have hbound3 : ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j j ≤ 3 * (N : ℝ) * S := by
    have h1 : ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, F k j j ≤
        ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, (3 * ‖u j‖ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦ by
        rw [show F k j j = ∫ η, (u j (η j)) ^ 2 * η k ^ 2 ∂μ from
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)]
        exact integral_sq_mul_coord_sq_le hN (Finset.ne_of_mem_erase hj) (u j)
    have hrow : ∀ k : Fin N, ∑ j ∈ Finset.univ.erase k, ‖u j‖ ^ 2 = S - ‖u k‖ ^ 2 :=
      fun k ↦ by linarith [Finset.add_sum_erase Finset.univ (‖u ·‖ ^ 2) (Finset.mem_univ k)]
    have h2 :
        ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, (3 * ‖u j‖ ^ 2) = 3 * ((N : ℝ) - 1) * S := by
      simp only [← Finset.mul_sum, hrow, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 3 * ((N : ℝ) * S - S) = 3 * ((N : ℝ) - 1) * S; ring
    nlinarith
  have hbound4 :
      ∑ k : Fin N, ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, F k i j ≤
        30 * (N : ℝ) * S := by
    have hsum :
        ∑ k : Fin N, ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, F k i j ≤
          (15 * (N : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) *
            (2 * ((N : ℝ) - 2) * ((N : ℝ) - 1) * S) := by
      rw [← sum_triple_add_sq hN (fun j ↦ ‖u j‖ ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans
        (abs_integral_triple_distinct_le hN (Finset.ne_of_mem_erase hi)
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj).symm (hu0 i) (hu0 j))
    exact hsum.trans_eq (by field_simp [hNm1_pos.ne', hNm2_pos.ne']; ring)
  have htot : (4 * C₂ + 33) * (N : ℝ) * S ≤ (3 * (4 * C₂ + 33)) * (N : ℝ) * ‖U‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (sum_norm_sq_le_three_mul_of_isCanonicalCoeff hN hu)
      (by positivity)).trans_eq (by ring)
  linarith

/-- Lemma `\label{gv4lem}` (equation `\label{gv4}`): there exists an absolute constant `C ≥ 0`
such that for all `3 ≤ N` and `f ⊥ 1`,
`∑_k ∫ η_k^2 g^2 dσ_N ≤ ∑_k ∫ φ_k(η_k)^2 η_k^2 dσ_N + C N ‖g‖^2`. -/
theorem sum_integral_sq_mul_trialG_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          ∑ k : Fin N, ∫ η, η k ^ 2 * (trialG N hN f η) ^ 2 ∂uniformSimplexMeasure N 1 ≤
            ∑ k : Fin N, ∫ η, (trialPhi N hN f k (η k)) ^ 2 * η k ^ 2
              ∂uniformSimplexMeasure N 1 +
            C * (N : ℝ) * ‖trialG N hN f‖ ^ 2 := by
  refine ⟨111, by norm_num, fun N hN f _ ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let φ := trialPhi N hN f; rw [trialG_def]
  have hmain := sum_integral_sq_mul_sum_coordEmbed_sq_le hN (isCanonicalCoeff_trialPhi N hN f)
    (C₂ := 1) zero_le_one fun k j hj ↦ by
    rw [integral_coordEmbed_pair_mul_pow hN2 (Finset.ne_of_mem_erase hj) 2]
    have hK := norm_corrOp_le_of_ortho_zero_one hN2
      (trialPhi_ortho_zero N hN f j) (trialPhi_ortho_one N hN f j)
    rw [corrEigenval_two hN2, abs_of_nonneg (by positivity)] at hK
    have hcs := abs_real_inner_le_norm (corrOp N hN2 (φ j)) (mulPowOp N hN2 2 (φ k))
    have hmul :=
      mul_le_mul hK (norm_mulPowOp_apply_le hN2 2 (φ k)) (norm_nonneg _) (by positivity)
    have hsq : 2 * (‖φ j‖ * ‖φ k‖) ≤ ‖φ j‖ ^ 2 + ‖φ k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖φ j‖ - ‖φ k‖)]
    have heq : (2 / ((N : ℝ) * ((N : ℝ) - 1)) * ‖φ j‖) * ((N : ℝ) ^ 2 * ‖φ k‖) =
        (1 * (N : ℝ) / ((N : ℝ) - 1)) * (2 * (‖φ j‖ * ‖φ k‖)) := by
      field_simp [hNpos.ne', hNm1_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 * (N : ℝ) / ((N : ℝ) - 1))]
  simpa only [show (3 : ℝ) * (4 * 1 + 33) = 111 by norm_num] using hmain

/-- Lemma `\label{gv4lem}` (equation `\label{gv4B}`): there exists an absolute constant `C ≥ 0`
such that for all `3 ≤ N` and `f ⊥ 1`,
`∑_k ∫ η_k^2 s^2 dσ_N ≤ ∑_k ∫ ψ_k(η_k)^2 η_k^2 dσ_N + C N ‖s‖^2`. -/
theorem sum_integral_sq_mul_trialS_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 3 ≤ N) (f : EnergySpace N 1),
        ⟪f, constOne N 1⟫_ℝ = 0 →
          ∑ k : Fin N, ∫ η, η k ^ 2 * (trialS N hN f η) ^ 2 ∂uniformSimplexMeasure N 1 ≤
            ∑ k : Fin N, ∫ η, (trialPsi N hN f k (η k)) ^ 2 * η k ^ 2
              ∂uniformSimplexMeasure N 1 +
            C * (N : ℝ) * ‖trialS N hN f‖ ^ 2 := by
  refine ⟨207, by norm_num, fun N hN f _ ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let α := trialAlpha N hN f; let ψ := trialPsi N hN f; let ϕ₁ := orthoPoly N hN2 1
  have hinner_ϕ1 : |⟪ϕ₁, mulPowOp N hN2 2 ϕ₁⟫_ℝ| ≤ 52 := by
    have heq : ⟪ϕ₁, mulPowOp N hN2 2 ϕ₁⟫_ℝ =
        (((N : ℝ) + 1) / ((N : ℝ) - 1)) * ∫ t, (t - 1) ^ 2 * t ^ 2 ∂marginalMeasure N := by
      dsimp only [mulPowOp]; rw [inner_mulBoundedOp_self_eq_integral, ← integral_const_mul]
      refine integral_congr_ae ?_; filter_upwards [coeFn_orthoPoly_one hN2] with t ht
      dsimp only [ϕ₁]; rw [ht, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h4i := (memLp_pow_marginalMeasure hN2 4 1).integrable le_rfl
    have h3i := (memLp_pow_marginalMeasure hN2 3 1).integrable le_rfl
    have h2i := (memLp_pow_marginalMeasure hN2 2 1).integrable le_rfl
    have hint_poly : Integrable (fun t : ℝ ↦ (t - 1) ^ 2 * t ^ 2) (marginalMeasure N) :=
      ((h4i.sub (h3i.const_mul 2)).add h2i).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hint_le : ∫ t, (t - 1) ^ 2 * t ^ 2 ∂marginalMeasure N ≤ 26 := by
      have h4_le := (integral_pow_marginalMeasure_le_factorial hN2 4).trans_eq
        (by norm_num [Nat.factorial] : ((4 : ℕ).factorial : ℝ) = 24)
      have h2_le := (integral_pow_marginalMeasure_le_factorial hN2 2).trans_eq
        (by norm_num [Nat.factorial] : ((2 : ℕ).factorial : ℝ) = 2)
      have hle := integral_mono_ae hint_poly (h4i.add h2i)
        ((ae_mem_Icc_marginalMeasure hN2).mono fun t ht ↦ by
          simp only [Pi.add_apply]; nlinarith [pow_nonneg ht.1 3])
      have hadd : ∫ t, ((fun η : ℝ ↦ η ^ 4) + fun η : ℝ ↦ η ^ 2) t ∂marginalMeasure N =
          (∫ t : ℝ, t ^ 4 ∂marginalMeasure N) + ∫ t : ℝ, t ^ 2 ∂marginalMeasure N :=
        integral_add h4i h2i
      linarith
    have hint_nn : 0 ≤ ∫ t, (t - 1) ^ 2 * t ^ 2 ∂marginalMeasure N :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hratio : ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hNm1_pos]; linarith
    rw [heq, abs_of_nonneg (mul_nonneg (by positivity) hint_nn)]; nlinarith
  rw [trialS_def]
  have hmain := sum_integral_sq_mul_sum_coordEmbed_sq_le hN (isCanonicalCoeff_trialPsi N hN f)
    (C₂ := 9) (by norm_num) fun k j hj ↦ by
    rw [integral_coordEmbed_pair_mul_pow hN2 (Finset.ne_of_mem_erase hj) 2, trialPsi_def,
      trialPsi_def, map_smul, map_smul, corrOp_orthoPoly hN2 1, corrEigenval_one hN2,
      smul_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have habs : |α j * (-1 / ((N : ℝ) - 1)) * (α k * ⟪ϕ₁, mulPowOp N hN2 2 ϕ₁⟫_ℝ)| =
        (1 / ((N : ℝ) - 1)) * (|α j| * |α k|) * |⟪ϕ₁, mulPowOp N hN2 2 ϕ₁⟫_ℝ| := by
      simp only [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hNm1_pos]; ring
    have h2 : 2 * (‖ψ j‖ * ‖ψ k‖) ≤ ‖ψ j‖ ^ 2 + ‖ψ k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ψ j‖ - ‖ψ k‖)]
    have heq : (1 / ((N : ℝ) - 1)) * (|α j| * |α k|) * 52 =
        (26 / ((N : ℝ) - 1)) * (2 * (‖ψ j‖ * ‖ψ k‖)) := by
      rw [norm_trialPsi, norm_trialPsi]; ring
    have hbd : (1 / ((N : ℝ) - 1)) * (|α j| * |α k|) * |⟪ϕ₁, mulPowOp N hN2 2 ϕ₁⟫_ℝ| ≤
        (26 / ((N : ℝ) - 1)) * (‖ψ j‖ ^ 2 + ‖ψ k‖ ^ 2) := by
      have hnn : 0 ≤ (1 / ((N : ℝ) - 1)) * (|α j| * |α k|) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hinner_ϕ1 hnn
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 26 / ((N : ℝ) - 1))
      linarith
    exact (habs ▸ hbd).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hNm1_pos.le) (by positivity))
  simpa only [show (3 : ℝ) * (4 * 9 + 33) = 207 by norm_num] using hmain

end WeightedSecondMoment

end Papers.arxiv_2504_13533
