module

public import Papers.arxiv_2506_10354.Basic
public import Papers.arxiv_2506_10354.MinimaxEquivalence
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.CoveringNumbers
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Minimax Variance Bound for the Euclidean Projection MLE

Establishes the universal minimax rate-optimality of the variance of the Euclidean projection MLE
onto any nonempty closed convex set $\Theta \subset \mathbb{R}^d$ (`prop:variance-of-mle`),
together with its unbiasedness and minimax rate-optimality at the origin when $\Theta$ is
centrally symmetric.

## Main declarations

- `Papers.«arxiv-2506.10354».variance_mleProj_stdGaussian_le`,
  `Papers.«arxiv-2506.10354».variance_mleProj_le`
- `Papers.«arxiv-2506.10354».mleProj_neg_of_neg_eq`,
  `Papers.«arxiv-2506.10354».integral_mleProj_zero_eq_zero`,
  `Papers.«arxiv-2506.10354».estimatorRisk_mleProj_zero_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 3.3 (`prop:variance-of-mle`, centrally symmetric origin unbiasedness & optimality),
- Appendix B.2 (`sec:proof-of-variance-convex-MLE`, `ineq:desired-bound-gil`,
  `eqn:case-delta-small`, `eqn:case-delta-large`).
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

public section

/-! ### Variance Bound for the Euclidean Projection MLE (`prop:variance-of-mle`) -/

private lemma lipschitzWith_mleProj_affine {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (θStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    LipschitzWith (⟨σ, hσ.le⟩ : ℝ≥0) (fun ξ ↦ mleProj Θ (θStar + σ • ξ)) := by
  let K : ℝ≥0 := ⟨σ, hσ.le⟩
  have haff : LipschitzWith K (fun ξ : EuclideanSpace ℝ (Fin d) ↦ θStar + σ • ξ) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    have hsub : (θStar + σ • x) - (θStar + σ • y) = σ • (x - y) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    rfl
  have hcomp := (mleProj_lipschitzWith_one hne hcl hconv).comp haff
  rw [one_mul] at hcomp
  exact hcomp

private lemma memLp_two_of_lipschitzWith_stdGaussian {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LipschitzWith K f) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hid : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖) 2 ν :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := ν)).norm
  have hdom : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖f 0‖ + (K : ℝ) * ‖ξ‖) 2 ν :=
    (memLp_const ‖f 0‖).add (hid.const_mul (K : ℝ))
  refine hdom.mono' hf.continuous.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have h1 : ‖f ξ - f 0‖ ≤ (K : ℝ) * ‖ξ - 0‖ := lipschitzWith_iff_norm_sub_le.mp hf ξ 0
  rw [sub_zero] at h1
  have h2 : ‖f ξ‖ ≤ ‖f ξ - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add (f ξ) (f 0)
  linarith

private lemma integral_norm_sub_mean_sq_le {d : ℕ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (η : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, ‖X ξ - ∫ ζ, X ζ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ ξ, ‖X ξ - η‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μ : EuclideanSpace ℝ (Fin d) := ∫ ζ, X ζ ∂ν
  have hXμ : MemLp (fun ξ ↦ X ξ - μ) 2 ν := hX.sub (memLp_const μ)
  have hXη : MemLp (fun ξ ↦ X ξ - η) 2 ν := hX.sub (memLp_const η)
  have hinner_int : Integrable (fun ξ ↦ ⟪μ - η, X ξ - μ⟫) ν :=
    (innerSL ℝ (μ - η)).integrable_comp (hXμ.integrable one_le_two)
  have hinner_zero : ∫ ξ, ⟪μ - η, X ξ - μ⟫ ∂ν = 0 := by
    rw [integral_inner (hXμ.integrable one_le_two) (μ - η)]
    have hsub : ∫ ξ, X ξ - μ ∂ν = 0 := by
      rw [integral_sub (hX.integrable one_le_two) (integrable_const μ), integral_const]
      dsimp [μ]
      simp only [probReal_univ, one_smul]
      dsimp [ν]
      exact sub_self _
    rw [hsub, inner_zero_right]
  have hid : ∀ ξ, ‖X ξ - η‖ ^ 2 =
      ‖X ξ - μ‖ ^ 2 + 2 * ⟪μ - η, X ξ - μ⟫ + ‖μ - η‖ ^ 2 := fun ξ ↦ by
    have hdecomp : X ξ - η = (X ξ - μ) + (μ - η) := by abel
    rw [hdecomp, norm_add_sq_real, real_inner_comm (X ξ - μ) (μ - η)]
  have hle : ∀ ξ, ‖X ξ - μ‖ ^ 2 + 2 * ⟪μ - η, X ξ - μ⟫ ≤ ‖X ξ - η‖ ^ 2 := fun ξ ↦ by
    rw [hid ξ]
    linarith [sq_nonneg ‖μ - η‖]
  have hint_lhs : Integrable (fun ξ ↦ ‖X ξ - μ‖ ^ 2 + 2 * ⟪μ - η, X ξ - μ⟫) ν :=
    hXμ.norm.integrable_sq.add (hinner_int.const_mul 2)
  have hint_rhs : Integrable (fun ξ ↦ ‖X ξ - η‖ ^ 2) ν := hXη.norm.integrable_sq
  have hmono := integral_mono hint_lhs hint_rhs hle
  rw [integral_add hXμ.norm.integrable_sq (hinner_int.const_mul 2), integral_const_mul,
    hinner_zero, mul_zero, add_zero] at hmono
  exact hmono

/-- **Proposition `prop:variance-of-mle`** (standard-Gaussian coordinate form):
for every $\sigma > 0$, nonempty closed convex $\Theta \subset \mathbb{R}^d$, and
$\theta^\star \in \mathbb{R}^d$,
$\mathbb{E}_{\xi \sim \mathsf{N}(0, I_d)}[\|\Pi_\Theta(\theta^\star + \sigma \xi) -
\mathbb{E}[\Pi_\Theta(\theta^\star + \sigma \xi)]\|_2^2] \le
128991 \, \mathcal{M}(\Theta, \sigma)$. -/
theorem variance_mleProj_stdGaussian_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (θStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ ξ, ‖mleProj Θ (θStar + σ • ξ) -
        ∫ ζ, mleProj Θ (θStar + σ • ζ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      128991 * (minimaxMSE Θ σ).toReal := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin d))
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ mleProj Θ (θStar + σ • ξ)
  let K : ℝ≥0 := ⟨σ, hσ.le⟩
  have hXlip : LipschitzWith K X := lipschitzWith_mleProj_affine hne hcl hconv θStar hσ
  have hXmem : MemLp X 2 ν := memLp_two_of_lipschitzWith_stdGaussian hXlip
  set μ : EuclideanSpace ℝ (Fin d) := ∫ ζ, X ζ ∂ν
  have hμΘ : μ ∈ Θ := hconv.integral_mem hcl (.of_forall fun _ ↦ mleProj_mem hne hcl _)
    (hXmem.integrable one_le_two)
  set δSq : ℝ := ∫ ξ, ‖X ξ - μ‖ ^ 2 ∂ν
  have hδSq_nn : 0 ≤ δSq := integral_nonneg fun _ ↦ sq_nonneg _
  let c : ℝ := 4 * (4 * Real.log 2 + 1)
  have hc_ge1 : 1 ≤ c := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    dsimp [c]
    linarith
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxMSE_le_noise_dim Θ σ)
  by_cases hsmall : δSq ≤ c * σ ^ 2
  · have htriv := minimaxMSE_ge_trivial hconv hσ
    have h16triv : min (ENNReal.ofReal (σ ^ 2)) (Metric.ediam Θ ^ 2) ≤
        16 * minimaxMSE Θ σ := by
      have hinv : ENNReal.ofReal (1 / 16 : ℝ) = (16 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rwa [hinv, ENNReal.inv_mul_le_iff (by norm_num) (by simp)] at htriv
    have hdiam_bound : ENNReal.ofReal δSq ≤ Metric.ediam Θ ^ 2 := by
      have hXμ_mem : MemLp (fun ξ ↦ X ξ - μ) 2 ν := hXmem.sub (memLp_const μ)
      dsimp [δSq]
      rw [ofReal_integral_eq_lintegral_ofReal hXμ_mem.norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      calc ∫⁻ ξ, ENNReal.ofReal (‖X ξ - μ‖ ^ 2) ∂ν
          ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin d), Metric.ediam Θ ^ 2 ∂ν := by
            refine lintegral_mono fun ξ ↦ ?_
            have hed : ENNReal.ofReal ‖X ξ - μ‖ ≤ Metric.ediam Θ := by
              rw [← dist_eq_norm, ← edist_dist]
              exact Metric.edist_le_ediam_of_mem (mleProj_mem hne hcl _) hμΘ
            rw [ENNReal.ofReal_pow (norm_nonneg _)]
            exact pow_le_pow_left' hed 2
        _ = Metric.ediam Θ ^ 2 := by simp
    have hmin_le : ENNReal.ofReal δSq ≤
        ENNReal.ofReal c * min (ENNReal.ofReal (σ ^ 2)) (Metric.ediam Θ ^ 2) := by
      rcases le_total (ENNReal.ofReal (σ ^ 2)) (Metric.ediam Θ ^ 2) with h | h
      · rw [min_eq_left h, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hsmall
      · rw [min_eq_right h]
        have h1c : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc_ge1
        calc ENNReal.ofReal δSq ≤ Metric.ediam Θ ^ 2 := hdiam_bound
          _ = 1 * Metric.ediam Θ ^ 2 := (one_mul _).symm
          _ ≤ ENNReal.ofReal c * Metric.ediam Θ ^ 2 := by gcongr
    have hc16 : c * 16 ≤ 242 := by
      have hlog2 := Real.log_two_lt_d9
      dsimp [c]
      linarith
    have h242 : δSq ≤ 242 * (minimaxMSE Θ σ).toReal := by
      have h16_eq : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by norm_num
      have hle' : ENNReal.ofReal δSq ≤ ENNReal.ofReal 242 * minimaxMSE Θ σ := by
        calc ENNReal.ofReal δSq
            ≤ ENNReal.ofReal c * min (ENNReal.ofReal (σ ^ 2)) (Metric.ediam Θ ^ 2) := hmin_le
          _ ≤ ENNReal.ofReal c * (16 * minimaxMSE Θ σ) := by gcongr
          _ = ENNReal.ofReal (c * 16) * minimaxMSE Θ σ := by
              rw [h16_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
          _ ≤ ENNReal.ofReal 242 * minimaxMSE Θ σ := by gcongr
      rw [← ENNReal.ofReal_toReal hmin_top, ← ENNReal.ofReal_mul (by norm_num)] at hle'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle'
    exact h242.trans (mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg)
  · push Not at hsmall
    have hc_pos : 0 < c := by linarith
    have hδSq_pos : 0 < δSq := lt_trans (mul_pos hc_pos (sq_pos_of_pos hσ)) hsmall
    let δ : ℝ := Real.sqrt δSq
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hδSq_pos
    have hδ_sq : δ ^ 2 = δSq := Real.sq_sqrt hδSq_nn
    let τ : ℝ≥0 := ⟨δ / Real.sqrt 8, by positivity⟩
    have hτ_pos : 0 < τ := by
      change (0 : ℝ) < δ / Real.sqrt 8
      positivity
    let A : Set (EuclideanSpace ℝ (Fin d)) := Θ ∩ Metric.closedBall μ (2 * δ)
    have hpack_ne : Metric.packingNumber τ A ≠ ⊤ := packingNumber_local_ne_top Θ μ hτ_pos (2 * δ)
    obtain ⟨Mset, hMsub, hMfin, hMsep, hMcard⟩ :=
      Metric.exists_set_encard_eq_packingNumber hpack_ne
    let M : Finset (EuclideanSpace ℝ (Fin d)) := hMfin.toFinset
    have hM_eq : (Metric.packingNumber τ A).toNat = M.card := by
      have h := congrArg ENat.toNat hMcard
      rw [hMfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast] at h
      exact h.symm
    have hM_cov : Metric.IsCover τ A (Metric.maximalSeparatedSet τ A) :=
      Metric.isCover_maximalSeparatedSet hpack_ne
    have hM_nonempty : M.Nonempty := by
      have hpos_pack : 0 < Metric.packingNumber τ A := by
        rw [Metric.packingNumber_pos_iff]
        exact ⟨μ, hμΘ, Metric.mem_closedBall_self (by positivity)⟩
      have hcard_pos : 0 < M.card := by
        have h : (M.card : ℕ∞) = Metric.packingNumber τ A := by
          rw [← hMcard, hMfin.encard_eq_coe_toFinset_card]
        exact ENat.natCast_lt_natCast.mp (h ▸ hpos_pack)
      exact Finset.card_pos.mp hcard_pos
    have hM_card_pos : (0 : ℝ) < M.card := by
      exact_mod_cast Finset.card_pos.mpr hM_nonempty
    have hM_card_ge1 : 1 ≤ M.card := Finset.card_pos.mpr hM_nonempty
    have hpack_ge : δ ^ 2 / (16 * σ ^ 2) ≤ Real.log (M.card : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hmarkov : (3 / 4 : ℝ) ≤ ν.real {ξ | X ξ ∈ A} := by
        have hXμ_int : Integrable (fun ξ ↦ ‖X ξ - μ‖ ^ 2) ν :=
          (hXmem.sub (memLp_const μ)).norm.integrable_sq
        have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          hXμ_int (4 * δSq)
        have hle14 : ν.real {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2} ≤ 1 / 4 := by
          have h1 : ν.real {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2} * (4 * δSq) ≤ δSq := by linarith
          calc ν.real {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2}
              ≤ δSq / (4 * δSq) := (le_div_iff₀ (by positivity)).mpr h1
            _ = 1 / 4 := by field_simp [hδSq_pos.ne']
        have hsub : {ξ | ¬ (4 * δSq ≤ ‖X ξ - μ‖ ^ 2)} ⊆ {ξ | X ξ ∈ A} := by
          intro ξ hξ
          simp only [Set.mem_ofPred_eq, not_le] at hξ
          refine ⟨mleProj_mem hne hcl _, ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsq : ‖X ξ - μ‖ ^ 2 ≤ (2 * δ) ^ 2 := by
            rw [mul_pow, hδ_sq]
            linarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
        have hmeas_bad : MeasurableSet {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2} :=
          measurableSet_le measurable_const
            (((hXlip.continuous.sub continuous_const).norm.pow 2).measurable)
        have hcompl : ν.real {ξ | ¬ (4 * δSq ≤ ‖X ξ - μ‖ ^ 2)} =
            1 - ν.real {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2} := by
          have hset : {ξ | ¬ (4 * δSq ≤ ‖X ξ - μ‖ ^ 2)} =
              {ξ | 4 * δSq ≤ ‖X ξ - μ‖ ^ 2}ᶜ := rfl
          rw [hset, measureReal_compl hmeas_bad, probReal_univ]
        exact le_trans (by linarith) (measureReal_mono hsub (measure_ne_top ν _))
      have hA_cov : A ⊆ ⋃ η ∈ (Metric.maximalSeparatedSet τ A),
          Metric.closedBall η (δ / Real.sqrt 8) := by
        have hc := Metric.isCover_iff_subset_iUnion_closedBall.mp hM_cov
        have hcoe : (τ : ℝ) = δ / Real.sqrt 8 := rfl
        rwa [hcoe] at hc
      have hmax_set_card : ∃ Mfin : Finset (EuclideanSpace ℝ (Fin d)),
          (Mfin : Set _) = Metric.maximalSeparatedSet τ A ∧ Mfin.card = M.card := by
        have hfin : (Metric.maximalSeparatedSet τ A).Finite := by
          rw [← Set.encard_ne_top_iff, Metric.encard_maximalSeparatedSet hpack_ne]
          exact hpack_ne
        refine ⟨hfin.toFinset, by simp, ?_⟩
        have h1 : (hfin.toFinset.card : ℕ∞) = Metric.packingNumber τ A := by
          rw [← Metric.encard_maximalSeparatedSet hpack_ne,
            hfin.encard_eq_coe_toFinset_card]
        have h2 := congrArg ENat.toNat h1
        rw [ENat.toNat_natCast, hM_eq] at h2
        exact h2
      obtain ⟨Mfin, hMfin_eq, hMfin_card⟩ := hmax_set_card
      have hMfin_pos : 0 < Mfin.card := by omega
      have hX_cov : {ξ | X ξ ∈ A} ⊆ ⋃ η ∈ Mfin, {ξ | ‖X ξ - η‖ ≤ δ / Real.sqrt 8} := by
        intro ξ hξ
        have hmem := hA_cov hξ
        rw [← hMfin_eq, Set.mem_iUnion₂] at hmem
        obtain ⟨η, hη, hdist⟩ := hmem
        rw [Metric.mem_closedBall, dist_eq_norm] at hdist
        exact Set.mem_biUnion hη hdist
      have hunion : (3 / 4 : ℝ) ≤ ∑ η ∈ Mfin, ν.real {ξ | ‖X ξ - η‖ ≤ δ / Real.sqrt 8} := by
        calc (3 / 4 : ℝ) ≤ ν.real {ξ | X ξ ∈ A} := hmarkov
          _ ≤ ν.real (⋃ η ∈ Mfin, {ξ | ‖X ξ - η‖ ≤ δ / Real.sqrt 8}) :=
              measureReal_mono hX_cov (measure_ne_top ν _)
          _ ≤ ∑ η ∈ Mfin, ν.real {ξ | ‖X ξ - η‖ ≤ δ / Real.sqrt 8} :=
              measureReal_biUnion_finset_le Mfin _
      have hex_η : ∃ ηStar ∈ Mfin,
          (3 : ℝ) / (4 * M.card) ≤ ν.real {ξ | ‖X ξ - ηStar‖ ≤ δ / Real.sqrt 8} := by
        by_contra hno
        push Not at hno
        have hsum_lt : ∑ η ∈ Mfin, ν.real {ξ | ‖X ξ - η‖ ≤ δ / Real.sqrt 8} <
            ∑ _η ∈ Mfin, (3 : ℝ) / (4 * M.card) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hMfin_pos) hno
        have hconst_sum : ∑ _η ∈ Mfin, (3 : ℝ) / (4 * M.card) = 3 / 4 := by
          simp only [Finset.sum_const, nsmul_eq_mul, hMfin_card]
          field_simp [hM_card_pos.ne']
        linarith
      obtain ⟨ηStar, _, hηStar_prob⟩ := hex_η
      let hηStar : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖X ξ - ηStar‖
      have hh_lip : LipschitzWith K hηStar := by
        rw [lipschitzWith_iff_norm_sub_le]
        intro ξ₁ ξ₂
        rw [Real.norm_eq_abs]
        calc |‖X ξ₁ - ηStar‖ - ‖X ξ₂ - ηStar‖| ≤ ‖(X ξ₁ - ηStar) - (X ξ₂ - ηStar)‖ :=
              abs_norm_sub_norm_le _ _
          _ = ‖X ξ₁ - X ξ₂‖ := by congr 1; abel
          _ ≤ (K : ℝ) * ‖ξ₁ - ξ₂‖ := lipschitzWith_iff_norm_sub_le.mp hXlip ξ₁ ξ₂
      have hh_mem : MemLp hηStar 2 ν := memLp_two_of_lipschitzWith_stdGaussian hh_lip
      let ε : ℝ := σ * Real.sqrt (2 * Real.log (2 * M.card))
      have h2M_ge2 : (2 : ℝ) ≤ 2 * M.card := by
        have : (1 : ℝ) ≤ M.card := by exact_mod_cast hM_card_ge1
        linarith
      have hlog2M_pos : 0 < Real.log (2 * M.card) := Real.log_pos (by linarith)
      have hε_nn : 0 ≤ ε := by positivity
      have hconc := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
        hh_lip.neg hε_nn
      have hconc' : ν.real {ξ | ε ≤ (∫ ζ, hηStar ζ ∂ν) - hηStar ξ} ≤ 1 / (2 * M.card) := by
        have hint_neg : ∀ ξ, (-hηStar) ξ - ∫ ζ, (-hηStar) ζ ∂ν =
            (∫ ζ, hηStar ζ ∂ν) - hηStar ξ := fun ξ ↦ by
          change -hηStar ξ - ∫ ζ, -hηStar ζ ∂ν = (∫ ζ, hηStar ζ ∂ν) - hηStar ξ
          rw [integral_neg]
          ring
        have hconc_set : {x : EuclideanSpace ℝ (Fin d) |
              ε ≤ (-hηStar) x - ∫ y, (-hηStar) y ∂ν} =
            {ξ | ε ≤ (∫ ζ, hηStar ζ ∂ν) - hηStar ξ} := by
          ext ξ
          simp only [Set.mem_ofPred_eq, hint_neg]
        change ν.real {x | ε ≤ (-hηStar) x - ∫ y, (-hηStar) y ∂ν} ≤ _ at hconc
        rw [hconc_set] at hconc
        have hexp_eq : Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) = 1 / (2 * M.card) := by
          have hsq_ε : ε ^ 2 = σ ^ 2 * (2 * Real.log (2 * M.card)) := by
            dsimp [ε]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hpow_coe : (K : ℝ) ^ 2 = σ ^ 2 := rfl
          rw [hpow_coe, hsq_ε]
          have hcancel : -(σ ^ 2 * (2 * Real.log (2 * M.card))) / (2 * σ ^ 2) =
              -Real.log (2 * M.card) := by
            field_simp [hσ.ne']
          rw [hcancel, Real.exp_neg, Real.exp_log (by linarith), one_div]
        exact hconc.trans_eq hexp_eq
      let B : Set (EuclideanSpace ℝ (Fin d)) := {ξ | hηStar ξ ≤ δ / Real.sqrt 8}
      let C : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ε ≤ (∫ ζ, hηStar ζ ∂ν) - hηStar ξ}
      have hBC_pos : 0 < ν.real (B \ C) := by
        have hsub_union : B ⊆ (B \ C) ∪ C := fun ξ hξ ↦ by
          by_cases hC : ξ ∈ C
          · exact Or.inr hC
          · exact Or.inl ⟨hξ, hC⟩
        have hle_sum : ν.real B ≤ ν.real (B \ C) + ν.real C :=
          (measureReal_mono hsub_union (measure_ne_top ν _)).trans (measureReal_union_le _ _)
        have hB_ge : (3 : ℝ) / (4 * M.card) ≤ ν.real B := hηStar_prob
        have hC_le : ν.real C ≤ 1 / (2 * M.card) := hconc'
        have h14 : (1 : ℝ) / (4 * M.card) ≤ ν.real B - ν.real C := by
          calc (1 : ℝ) / (4 * M.card)
              = 3 / (4 * M.card) - 1 / (2 * M.card) := by
                  field_simp [hM_card_pos.ne']
                  ring
            _ ≤ ν.real B - ν.real C := sub_le_sub hB_ge hC_le
        have hpos14 : (0 : ℝ) < 1 / (4 * M.card) := by positivity
        linarith
      have hBC_ne : (B \ C).Nonempty := by
        by_contra hmt
        rw [Set.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, measureReal_empty] at hBC_pos
        exact lt_irrefl 0 hBC_pos
      obtain ⟨ξ₀, hξ₀B, hξ₀C⟩ := hBC_ne
      have hmean_lt : ∫ ζ, hηStar ζ ∂ν < ε + δ / Real.sqrt 8 := by
        have h1 : hηStar ξ₀ ≤ δ / Real.sqrt 8 := hξ₀B
        have h2 : (∫ ζ, hηStar ζ ∂ν) - hηStar ξ₀ < ε := by
          simpa [C] using hξ₀C
        linarith
      have hmean_nn : 0 ≤ ∫ ζ, hηStar ζ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
      have hmean_sq : (∫ ζ, hηStar ζ ∂ν) ^ 2 ≤
          δ ^ 2 / 4 + 4 * Real.log 2 * σ ^ 2 + 4 * σ ^ 2 * Real.log (M.card : ℝ) := by
        have hsq1 : (∫ ζ, hηStar ζ ∂ν) ^ 2 ≤ (ε + δ / Real.sqrt 8) ^ 2 :=
          pow_le_pow_left₀ hmean_nn hmean_lt.le 2
        have hsq2 : (ε + δ / Real.sqrt 8) ^ 2 ≤ 2 * (ε ^ 2 + (δ / Real.sqrt 8) ^ 2) := by
          nlinarith [sq_nonneg (ε - δ / Real.sqrt 8)]
        have hε_sq : ε ^ 2 = 2 * σ ^ 2 * (Real.log 2 + Real.log (M.card : ℝ)) := by
          dsimp [ε]
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.log_mul (by norm_num) hM_card_pos.ne']
          ring
        have hδ8 : (δ / Real.sqrt 8) ^ 2 = δ ^ 2 / 8 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
        rw [hε_sq, hδ8] at hsq2
        linarith
      have hvar_le : variance hηStar ν ≤ σ ^ 2 := by
        have hpoinc := (TauCeti.Probability.poincareInequality_stdGaussian
          (E := EuclideanSpace ℝ (Fin d))).variance_le_of_lipschitzWith
          zero_le_one hh_lip hh_mem
        have hK : (K : ℝ) = σ := rfl
        change variance hηStar (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ σ ^ 2
        rwa [hK, one_mul] at hpoinc
      have hδ_le_h2 : δSq ≤ (∫ ζ, hηStar ζ ∂ν) ^ 2 + variance hηStar ν := by
        have h2 := integral_norm_sub_mean_sq_le hXmem ηStar
        have hvar_eq : variance hηStar ν = (∫ ζ, hηStar ζ ^ 2 ∂ν) - (∫ ζ, hηStar ζ ∂ν) ^ 2 :=
          ProbabilityTheory.variance_eq_sub hh_mem
        have hnorm_eq : (fun ξ ↦ ‖X ξ - ηStar‖ ^ 2) = (fun ξ ↦ hηStar ξ ^ 2) := rfl
        rw [hnorm_eq] at h2
        linarith
      have hcontra : δSq < 3 / 4 * δSq := by
        calc δSq ≤ (∫ ζ, hηStar ζ ∂ν) ^ 2 + variance hηStar ν := hδ_le_h2
          _ ≤ (δ ^ 2 / 4 + 4 * Real.log 2 * σ ^ 2 + 4 * σ ^ 2 * Real.log (M.card : ℝ)) +
              σ ^ 2 := add_le_add hmean_sq hvar_le
          _ = δSq / 4 + (1 / 4) * (c * σ ^ 2) + 4 * σ ^ 2 * Real.log (M.card : ℝ) := by
              rw [hδ_sq]; dsimp [c]; ring
          _ < δSq / 4 + (1 / 4) * δSq + 4 * σ ^ 2 * (δ ^ 2 / (16 * σ ^ 2)) := by
              linarith [mul_lt_mul_of_pos_left hlt (by positivity : 0 < 4 * σ ^ 2)]
          _ = 3 / 4 * δSq := by rw [hδ_sq]; field_simp [hσ.ne']; ring
      linarith
    rw [← hM_eq] at hpack_ge
    rw [← hδ_sq]
    exact sq_le_minimaxMSE_128991 hconv hσ hδ_pos ⟨μ, hμΘ, hpack_ge⟩

/-- **Proposition `prop:variance-of-mle`**: for every $\sigma > 0$, nonempty closed convex
$\Theta \subset \mathbb{R}^d$, and $\theta^\star \in \mathbb{R}^d$,
$\mathbb{E}_{Y \sim \mathsf{N}(\theta^\star, \sigma^2 I_d)}[\|\Pi_\Theta(Y) -
\mathbb{E}[\Pi_\Theta(Y)]\|_2^2] \le 128991 \, \mathcal{M}(\Theta, \sigma)$. -/
theorem variance_mleProj_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (θStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y, ‖mleProj Θ y - ∫ z, mleProj Θ z ∂(isoGaussian d θStar σ)‖ ^ 2
        ∂(isoGaussian d θStar σ) ≤
      128991 * (minimaxMSE Θ σ).toReal := by
  rw [isoGaussian_eq_map_stdGaussian]
  have haff : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ θStar + σ • ξ) := by fun_prop
  have hmean : ∫ z, mleProj Θ z ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun ξ ↦ θStar + σ • ξ)) =
      ∫ ζ, mleProj Θ (θStar + σ • ζ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integral_map haff.aemeasurable (measurable_mleProj Θ).aestronglyMeasurable
  have hint_map :
      ∫ y, ‖mleProj Θ y -
          ∫ ζ, mleProj Θ (θStar + σ • ζ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ξ ↦ θStar + σ • ξ)) =
        ∫ ξ, ‖mleProj Θ (θStar + σ • ξ) -
          ∫ ζ, mleProj Θ (θStar + σ • ζ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integral_map haff.aemeasurable
      (((measurable_mleProj Θ).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
  rw [hmean, hint_map]
  exact variance_mleProj_stdGaussian_le hne hcl hconv θStar hσ

/-! ### Centrally Symmetric Unbiasedness & Origin Optimality (`main.tex:878-880`) -/

/-- Sign-equivariance of Euclidean projection onto a centrally symmetric nonempty closed convex set:
if $-\Theta = \Theta$, then $\Pi_\Theta(-y) = -\Pi_\Theta(y)$ for all $y \in \mathbb{R}^d$. -/
theorem mleProj_neg_of_neg_eq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (hsym : -Θ = Θ)
    (y : EuclideanSpace ℝ (Fin d)) :
    mleProj Θ (-y) = -mleProj Θ y := by
  symm
  rw [eq_mleProj_iff_inner_le_zero hne hcl hconv]
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · have hmem : mleProj Θ y ∈ Θ := mleProj_mem hne hcl y
    have hneg : -mleProj Θ y ∈ -Θ := Set.neg_mem_neg.mpr hmem
    rwa [hsym] at hneg
  · have hθ_neg : -θ ∈ Θ := by
      have hmem : -θ ∈ -Θ := Set.neg_mem_neg.mpr hθ
      rwa [hsym] at hmem
    have hle := inner_sub_mleProj_le_zero hne hcl hconv y hθ_neg
    have h1 : -y - -mleProj Θ y = -(y - mleProj Θ y) := by abel
    have h2 : θ - -mleProj Θ y = -(-θ - mleProj Θ y) := by abel
    rwa [h1, h2, inner_neg_neg]

/-- Unbiasedness of the MLE at the origin for centrally symmetric nonempty closed convex $\Theta$:
$\mathbb{E}_{Y \sim \mathsf{N}(0, \sigma^2 I_d)}[\Pi_\Theta(Y)] = 0$. -/
theorem integral_mleProj_zero_eq_zero {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (hsym : -Θ = Θ) (σ : ℝ) :
    ∫ y, mleProj Θ y ∂(isoGaussian d 0 σ) = 0 := by
  rw [isoGaussian_def]
  have hodd : Function.Odd (mleProj Θ) := mleProj_neg_of_neg_eq hne hcl hconv hsym
  have h := ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) hodd
  simpa [ProbabilityTheory.integral_id_multivariateGaussian] using h

/-- Minimax rate-optimality of the MLE at the origin for centrally symmetric nonempty closed convex
$\Theta$: $\mathbb{E}_{Y \sim \mathsf{N}(0, \sigma^2 I_d)}[\|\Pi_\Theta(Y) - 0\|_2^2] \le
128991 \, \mathcal{M}(\Theta, \sigma)$. -/
theorem estimatorRisk_mleProj_zero_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (hsym : -Θ = Θ)
    {σ : ℝ} (hσ : 0 < σ) :
    estimatorRisk (mleProj Θ) 0 σ ≤ ENNReal.ofReal 128991 * minimaxMSE Θ σ := by
  have hvar := variance_mleProj_le hne hcl hconv 0 hσ
  rw [integral_mleProj_zero_eq_zero hne hcl hconv hsym σ] at hvar
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxMSE_le_noise_dim Θ σ)
  have hint : Integrable (fun y ↦ ‖mleProj Θ y - 0‖ ^ 2) (isoGaussian d 0 σ) := by
    rw [isoGaussian_eq_map_stdGaussian]
    have haff : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)) +
        σ • ξ) := by fun_prop
    have hXlip := lipschitzWith_mleProj_affine hne hcl hconv 0 hσ
    have hXmem := memLp_two_of_lipschitzWith_stdGaussian hXlip
    refine (integrable_map_measure ?_ haff.aemeasurable).mpr ?_
    · exact (((measurable_mleProj Θ).sub measurable_const).norm.pow_const
        2).aestronglyMeasurable
    · change Integrable (fun ξ ↦ ‖mleProj Θ (0 + σ • ξ) - 0‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d)))
      simpa only [sub_zero] using hXmem.norm.integrable_sq
  rw [estimatorRisk_def, ← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_toReal hmin_top,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hvar

end

end Papers.arxiv_2506_10354
