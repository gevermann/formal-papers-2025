module

public import Papers.arxiv_2506_10354.MinimaxRateLower
public import Papers.arxiv_2506_10354.Variational
import PaperLib.Probability.Moments.Cantelli
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Hard-Regime MLE Suboptimality Lower Bound (`prop:suboptimality-of-erm-hard`)

Formalizes Section 4.4 and Proposition `prop:suboptimality-of-erm-hard` of `arXiv:2506.10354`
under standard Lean axioms:
- monotonicity of closed convex Euclidean projection risk in the noise level `σ`
  (`lem:monotonicity-risk`: `norm_mleProj_sub_mono`, `estimatorRisk_mleProj_mono`, `mleRisk_mono`),
- the minimum-block noise functional `noiseTerm d q ξ` on the half-block `[2r, 4r)` (`r = d / 4`),
- the elementary order-statistic lower tail bound (`lem:noise-term-lower-bound`,
  `noiseTerm_lower_prob`) for all `d ≥ 4`, `q ≥ 0`, and `t ∈ [0, 1]`, bypassing external
  Gaussian-order-statistic and Poincaré citations via explicit first- and second-moment bounds on
  the `(r / 2)`-th absolute Gaussian order statistic together with Paley–Zygmund,
- the constructive sparse-signal suboptimality bound (`lem:suboptimality-of-erm-hard`,
  `estimatorRisk_mleProj_hardSparse_ge`),
- the full moderate/low-noise suboptimality lower bound (`prop:suboptimality-of-erm-hard`,
  `mleRisk_unitLpBall_hard_lower`, constant `3 / 409600`).

## Main declarations

- `Papers.«arxiv-2506.10354».norm_mleProj_sub_mono`
- `Papers.«arxiv-2506.10354».estimatorRisk_mleProj_mono`, `Papers.«arxiv-2506.10354».mleRisk_mono`
- `Papers.«arxiv-2506.10354».halfBlock`, `Papers.«arxiv-2506.10354».noiseTerm`
- `Papers.«arxiv-2506.10354».noiseTerm_lower_prob`
- `Papers.«arxiv-2506.10354».hardSparseWitness`,
  `Papers.«arxiv-2506.10354».estimatorRisk_mleProj_hardSparse_ge`
- `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two`,
  `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_hard_lower`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Section 2.2
(`prop:suboptimality-of-erm-hard`) and Section 4.4 (`sec:proof-prop-hard`,
`lem:suboptimality-of-erm-hard`, `lem:noise-term-lower-bound`, `lem:monotonicity-risk`).
-/

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2506_10354

open Convex (lpNorm)

public section

/-! ### Risk Monotonicity (`lem:monotonicity-risk`) -/

/-- Pointwise monotonicity of Euclidean projection error along rays $\theta + \sigma \xi$ for a
closed convex set $\Theta \subset \mathbb{R}^d$ (`lem:monotonicity-risk`, first display). -/
theorem norm_mleProj_sub_mono {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {σ ν : ℝ} (hσ : 0 ≤ σ) (hσν : σ ≤ ν) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖mleProj Θ (θ + σ • ξ) - θ‖ ≤ ‖mleProj Θ (θ + ν • ξ) - θ‖ := by
  rcases hσν.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set pσ := mleProj Θ (θ + σ • ξ)
    set pν := mleProj Θ (θ + ν • ξ)
    have hvar : ⟪(θ + σ • ξ) - pσ, pν - pσ⟫ ≤ 0 :=
      inner_sub_mleProj_le_zero ⟨θ, hθ⟩ hcl hconv (θ + σ • ξ)
        (mleProj_mem ⟨θ, hθ⟩ hcl (θ + ν • ξ))
    have hfirm : ‖pν - pσ‖ ^ 2 ≤ ⟪(θ + ν • ξ) - (θ + σ • ξ), pν - pσ⟫ :=
      norm_mleProj_sub_sq_le_inner ⟨θ, hθ⟩ hcl hconv (θ + ν • ξ) (θ + σ • ξ)
    have hinner_diff : (θ + ν • ξ) - (θ + σ • ξ) = (ν - σ) • ξ := by module
    rw [hinner_diff, inner_smul_left, conj_trivial] at hfirm
    have hξ_nn : 0 ≤ ⟪ξ, pν - pσ⟫ := by
      have hsub_pos : 0 < ν - σ := sub_pos.mpr hlt
      nlinarith [sq_nonneg ‖pν - pσ‖]
    have hvar' : ⟪θ - pσ, pν - pσ⟫ + σ * ⟪ξ, pν - pσ⟫ ≤ 0 := by
      rwa [show (θ + σ • ξ) - pσ = (θ - pσ) + σ • ξ by module, inner_add_left,
        inner_smul_left, conj_trivial] at hvar
    have hsq_id : ‖pν - θ‖ ^ 2 - ‖pσ - θ‖ ^ 2 = ‖pν - pσ‖ ^ 2 - 2 * ⟪θ - pσ, pν - pσ⟫ := by
      rw [show pν - θ = (pν - pσ) - (θ - pσ) by module, norm_sub_sq_real,
        norm_sub_rev pσ θ, real_inner_comm (pν - pσ) (θ - pσ)]
      ring
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖pν - pσ‖, mul_nonneg hσ hξ_nn]) (norm_nonneg _)

/-- Pointwise MSE monotonicity of `mleProj Θ` in the noise level `σ` (`lem:monotonicity-risk`,
second display). -/
theorem estimatorRisk_mleProj_mono {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {σ ν : ℝ} (hσ : 0 ≤ σ) (hσν : σ ≤ ν) :
    estimatorRisk (mleProj Θ) θ σ ≤ estimatorRisk (mleProj Θ) θ ν := by
  rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ),
    estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ)]
  refine lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mleProj_sub_mono hcl hconv hθ hσ hσν ξ) 2

/-- **Lemma `lem:monotonicity-risk`**: for any closed convex set $\Theta \subset \mathbb{R}^d$
and $0 \le \sigma \le \nu$, $\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le
\mathcal{R}^{\mathsf{MLE}}(\Theta, \nu)$. -/
theorem mleRisk_mono {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {σ ν : ℝ} (hσ : 0 ≤ σ) (hσν : σ ≤ ν) :
    mleRisk Θ σ ≤ mleRisk Θ ν := by
  rw [mleRisk_def, mleRisk_def, supRisk_def, supRisk_def]
  exact iSup₂_le fun θ hθ ↦
    (estimatorRisk_mleProj_mono hcl hconv hθ hσ hσν).trans
      (le_iSup₂ (f := fun θ' (_ : θ' ∈ Θ) ↦ estimatorRisk (mleProj Θ) θ' ν) θ hθ)

/-! ### Minimum-Block Noise Functional `noiseTerm` -/

/-- The second-quarter/half coordinate block
$\{i \in [d] \mid 2 \lfloor d/4 \rfloor \le i < 4 \lfloor d/4 \rfloor\}$ of cardinality
$2 \lfloor d/4 \rfloor$. -/
def halfBlock (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ 2 * (d / 4) ≤ (i : ℕ) ∧ (i : ℕ) < 4 * (d / 4)

lemma halfBlock_def (d : ℕ) :
    halfBlock d =
      Finset.univ.filter fun i : Fin d ↦ 2 * (d / 4) ≤ (i : ℕ) ∧ (i : ℕ) < 4 * (d / 4) := by rfl

@[simp]
lemma mem_halfBlock_iff {d : ℕ} {i : Fin d} :
    i ∈ halfBlock d ↔ 2 * (d / 4) ≤ (i : ℕ) ∧ (i : ℕ) < 4 * (d / 4) := by
  simp [halfBlock_def]

lemma card_halfBlock (d : ℕ) : (halfBlock d).card = 2 * (d / 4) := by
  let emb : Fin (2 * (d / 4)) → Fin d := fun j ↦ ⟨2 * (d / 4) + j, by omega⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by have := congrArg (Fin.val : Fin d → ℕ) h; dsimp [emb] at this; omega)
  have himg : Finset.univ.image emb = halfBlock d := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_halfBlock_iff]
    refine ⟨by rintro ⟨j, rfl⟩; dsimp [emb]; omega, fun ⟨hlo, hhi⟩ ↦
      ⟨⟨(i : ℕ) - 2 * (d / 4), by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩⟩
  rw [← himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

lemma halfBlock_powersetCard_nonempty (d : ℕ) :
    (Finset.powersetCard (d / 4) (halfBlock d)).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by rw [card_halfBlock]; omega)

/-- The minimum-block noise functional
$\mathsf{NoiseTerm}_{q, m}(\xi) = \min_{I \subseteq [m/2, m), |I| = m/4}
\frac{4}{m} \sum_{i \in I} |\xi_i|^q$ with $m = 4 \lfloor d / 4 \rfloor$. -/
noncomputable def noiseTerm (d : ℕ) (q : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.inf' (Finset.powersetCard (d / 4) (halfBlock d)) (halfBlock_powersetCard_nonempty d)
    fun I ↦ ((d / 4 : ℕ) : ℝ)⁻¹ * ∑ i ∈ I, |ξ i| ^ q

lemma noiseTerm_def (d : ℕ) (q : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    noiseTerm d q ξ =
      Finset.inf' (Finset.powersetCard (d / 4) (halfBlock d)) (halfBlock_powersetCard_nonempty d)
        fun I ↦ ((d / 4 : ℕ) : ℝ)⁻¹ * ∑ i ∈ I, |ξ i| ^ q := by rfl

lemma noiseTerm_nonneg (d : ℕ) (q : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ noiseTerm d q ξ :=
  Finset.le_inf' (halfBlock_powersetCard_nonempty d) _ fun _ _ ↦ mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (abs_nonneg _) _)

lemma noiseTerm_le_of_mem {d : ℕ} (q : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} (hI : I ⊆ halfBlock d) (hIcard : I.card = d / 4) :
    noiseTerm d q ξ ≤ ((d / 4 : ℕ) : ℝ)⁻¹ * ∑ i ∈ I, |ξ i| ^ q :=
  Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨hI, hIcard⟩)

private lemma measurable_finset_inf' {α : Type*} [MeasurableSpace α] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ Finset.inf' s hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · rw [show (fun x ↦ Finset.inf' (insert a t) hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (Finset.inf' t ht (fun i ↦ f i x)) from
          funext fun x ↦ Finset.inf'_insert ht (fun i ↦ f i x)]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma measurable_noiseTerm (d : ℕ) (q : ℝ) : Measurable (noiseTerm d q) := by
  rw [show noiseTerm d q = fun ξ ↦
      Finset.inf' (Finset.powersetCard (d / 4) (halfBlock d)) (halfBlock_powersetCard_nonempty d)
        fun I ↦ ((d / 4 : ℕ) : ℝ)⁻¹ * ∑ i ∈ I, |ξ i| ^ q from funext (noiseTerm_def d q)]
  refine measurable_finset_inf' (halfBlock_powersetCard_nonempty d) _ fun I _ ↦
    measurable_const.mul (Finset.measurable_sum I fun i _ ↦ (continuous_abs.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).pow_const q)

lemma noiseTerm_eq_of_eqOn_halfBlock {d : ℕ} (q : ℝ) {ξ η : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i ∈ halfBlock d, ξ i = η i) :
    noiseTerm d q ξ = noiseTerm d q η := by
  rw [noiseTerm_def, noiseTerm_def]
  exact Finset.inf'_congr (halfBlock_powersetCard_nonempty d) rfl fun I hI ↦
    congrArg _ (Finset.sum_congr rfl fun i hi ↦
      by rw [h i ((Finset.mem_powersetCard.mp hI).1 hi)])

/-! ### Elementary Order-Statistic Lower Bound (`lem:noise-term-lower-bound`) -/

private noncomputable def foldedNormalCdf (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real {z : ℝ | |z| ≤ x}

private lemma foldedNormalCdf_monotone : Monotone foldedNormalCdf := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ le_trans hz hxy

private lemma foldedNormalCdf_eq_two_mul_cdf_sub_one {x : ℝ} (hx : 0 ≤ x) :
    foldedNormalCdf x = 2 * cdf (gaussianReal 0 1) x - 1 := by
  rw [foldedNormalCdf, show {z : ℝ | |z| ≤ x} = Set.Icc (-x) x by ext z; simp [abs_le],
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith) Set.Ioo_subset_Icc_self Set.Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

private lemma foldedNormalCdf_zero : foldedNormalCdf 0 = 0 := by
  rw [foldedNormalCdf_eq_two_mul_cdf_sub_one le_rfl,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal (0 : ℝ) 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma continuousOn_foldedNormalCdf_Ici : ContinuousOn foldedNormalCdf (Set.Ici 0) :=
  ((continuous_const.mul continuous_cdf_gaussianReal_zero_one).sub
    continuous_const).continuousOn.congr fun _ hx ↦ foldedNormalCdf_eq_two_mul_cdf_sub_one hx

private lemma tendsto_foldedNormalCdf_atTop : Tendsto foldedNormalCdf atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1) atTop (𝓝 (2 * 1 - 1)) :=
    (tendsto_const_nhds.mul (ProbabilityTheory.tendsto_cdf_atTop _)).sub tendsto_const_nhds
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hlim
  exact hlim.congr' ((eventually_ge_atTop 0).mono fun _ hx ↦
    (foldedNormalCdf_eq_two_mul_cdf_sub_one hx).symm)

private lemma strictMonoOn_foldedNormalCdf_Ici : StrictMonoOn foldedNormalCdf (Set.Ici 0) :=
  fun _ hx _ hy hxy ↦ by
    rw [foldedNormalCdf_eq_two_mul_cdf_sub_one hx, foldedNormalCdf_eq_two_mul_cdf_sub_one hy]
    linarith [TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy]

private lemma foldedNormalCdf_le_sqrt_two_div_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    foldedNormalCdf x ≤ Real.sqrt (2 / Real.pi) * x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [foldedNormalCdf_zero, mul_zero]
  · let g : ℝ → ℝ := fun t ↦ 2 * cdf (gaussianReal 0 1) t - 1
    have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
      ((continuous_const.mul continuous_cdf_gaussianReal_zero_one).sub
        continuous_const).continuousOn
    have hg_deriv : ∀ c ∈ Set.Ioo 0 x, HasDerivAt g (2 * gaussianPDFReal 0 1 c) c := fun c _ ↦ by
      simpa only [g, mul_zero, sub_zero] using
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero c).const_mul 2).sub_const 1
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g _ hpos hg_cont hg_deriv
    have hpdf_le : 2 * gaussianPDFReal 0 1 c ≤ Real.sqrt (2 / Real.pi) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp_le : Real.exp (-(c ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hsqrt_eq : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
        have hsq : (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = 2 / Real.pi := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      calc 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2 / 2)))
          ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * 1) := by gcongr
        _ = Real.sqrt (2 / Real.pi) := by rw [mul_one, hsqrt_eq]
    have hg_x : g x = foldedNormalCdf x := (foldedNormalCdf_eq_two_mul_cdf_sub_one hpos.le).symm
    have hg_0 : g 0 = 0 := by
      dsimp [g]; rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
    rw [hg_x, hg_0, sub_zero, sub_zero] at hc
    calc foldedNormalCdf x = 2 * gaussianPDFReal 0 1 c * x := by
          rw [hc, div_mul_cancel₀ _ hpos.ne']
      _ ≤ Real.sqrt (2 / Real.pi) * x := mul_le_mul_of_nonneg_right hpdf_le hpos.le

private lemma exists_foldedNormalCdf_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x > 0, foldedNormalCdf x = t := by
  obtain ⟨R, hR⟩ := (tendsto_foldedNormalCdf_atTop.eventually
    (eventually_ge_nhds ht1)).exists_forall_of_atTop
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc (le_max_right R 0)
    (continuousOn_foldedNormalCdf_Ici.mono Set.Icc_subset_Ici_self)
    ⟨by rw [foldedNormalCdf_zero]; exact ht0.le, hR _ (le_max_left _ _)⟩
  have hxpos : 0 < x := by
    rcases hxIcc.1.eq_or_lt with rfl | hpos
    · rw [foldedNormalCdf_zero] at hfx; linarith
    · exact hpos
  exact ⟨x, hxpos, hfx⟩

private lemma foldedNormalCdf_abs_le_iff {x t : ℝ} (hx : 0 ≤ x) (hfx : foldedNormalCdf x = t)
    (z : ℝ) : foldedNormalCdf |z| ≤ t ↔ |z| ≤ x :=
  ⟨fun hle ↦ by
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_foldedNormalCdf_Ici hx (abs_nonneg z) hlt],
   fun hle ↦ (foldedNormalCdf_monotone hle).trans_eq hfx⟩

private lemma intervalIntegral_binomial_term (k i : ℕ) (hi : i ≤ k) :
    ∫ t in (0 : ℝ)..1, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) = ((k : ℝ) + 1)⁻¹ := by
  induction i with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) 1]
    simp [integral_pow]
  | succ i ih =>
    have hik : i ≤ k := Nat.le_of_succ_le hi
    have hki_pos : 0 < k - i := by omega
    have hki_ne : ((k - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hki_pos.ne'
    let u : ℝ → ℝ := fun t ↦ t ^ (i + 1)
    let u' : ℝ → ℝ := fun t ↦ ((i + 1 : ℕ) : ℝ) * t ^ i
    let v : ℝ → ℝ := fun t ↦ -((1 - t) ^ (k - i) / ((k - i : ℕ) : ℝ))
    let v' : ℝ → ℝ := fun t ↦ (1 - t) ^ (k - (i + 1))
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa only [u, u', Nat.add_sub_cancel] using hasDerivAt_pow (i + 1) t
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k - i))
          (((k - i : ℕ) : ℝ) * (1 - t) ^ (k - i - 1) * (-1)) t :=
        HasDerivAt.comp t (hasDerivAt_pow (k - i) (1 - t)) ((hasDerivAt_id t).const_sub (1 : ℝ))
      convert (hpow.div_const ((k - i : ℕ) : ℝ)).neg using 1
      rw [show k - i - 1 = k - (i + 1) by omega]; field_simp [hki_ne]; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [show u 1 * v 1 = 0 by simp [u, v, zero_pow hki_pos.ne'],
      show u 0 * v 0 = 0 by simp [u, zero_pow (Nat.succ_ne_zero i)], sub_self, zero_sub] at hibp
    have hstep : ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ (k - (i + 1)) =
        (((i + 1 : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (k - i) := by
      calc ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ (k - (i + 1))
          = -∫ t in (0 : ℝ)..1, u' t * v t := hibp
        _ = ∫ t in (0 : ℝ)..1, -(u' t * v t) := (intervalIntegral.integral_neg).symm
        _ = ∫ t in (0 : ℝ)..1, (((i + 1 : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) *
              (t ^ i * (1 - t) ^ (k - i)) :=
            intervalIntegral.integral_congr fun t _ ↦ by dsimp [u', v]; ring
        _ = (((i + 1 : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (k - i) :=
            intervalIntegral.integral_const_mul _ _
    have hchoose : (k.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) =
        (k.choose i : ℝ) := by
      have hnat : (k.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq k i
      rw [← mul_div_assoc, hnat, mul_div_cancel_right₀ _ hki_ne]
    calc ∫ t in (0 : ℝ)..1, (k.choose (i + 1) : ℝ) * t ^ (i + 1) * (1 - t) ^ (k - (i + 1))
        = (k.choose (i + 1) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ (k - (i + 1)) := by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      _ = (k.choose i : ℝ) * ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (k - i) := by
          rw [hstep, ← mul_assoc, hchoose]
      _ = ∫ t in (0 : ℝ)..1, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) := by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      _ = ((k : ℝ) + 1)⁻¹ := ih hik

private noncomputable def halfBlockCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Fin (2 * (d / 4)) → ℝ :=
  fun j ↦ x ⟨2 * (d / 4) + j, by omega⟩

private lemma measurable_halfBlockCoord (d : ℕ) : Measurable (halfBlockCoord (d := d)) :=
  Measurable.of_eval fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨2 * (d / 4) + j, by omega⟩).measurable

private noncomputable def halfBlockEquiv (d : ℕ) :
    Fin (2 * (d / 4)) ≃ {i : Fin d // 2 * (d / 4) ≤ (i : ℕ) ∧ (i : ℕ) < 4 * (d / 4)} where
  toFun j := ⟨⟨2 * (d / 4) + j, by omega⟩,
    ⟨by dsimp; omega, by have := j.isLt; dsimp; omega⟩⟩
  invFun i := ⟨(i.1 : ℕ) - 2 * (d / 4), by have := i.2; omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv i := by ext; dsimp; have := i.2; omega

private lemma measurePreserving_halfBlockCoord (d : ℕ) :
    MeasurePreserving (halfBlockCoord (d := d)) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin (2 * (d / 4)) ↦ gaussianReal 0 1) := by
  let μ₀ : Fin d → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let p : Fin d → Prop := fun i ↦ 2 * (d / 4) ≤ (i : ℕ) ∧ (i : ℕ) < 4 * (d / 4)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) p
  let eCongr := MeasurableEquiv.piCongrLeft (fun _ : Subtype p ↦ ℝ) (halfBlockEquiv d)
  have hmp_pi := (measurePreserving_piCongrLeft (fun i : Subtype p ↦ μ₀ i)
    (halfBlockEquiv d)).symm.comp (measurePreserving_fst.comp
      (measurePreserving_piEquivPiSubtypeProd μ₀ p))
  have hmap_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi μ₀) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨WithLp.measurable_toLp 2 _, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hcomp : halfBlockCoord (d := d) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
      eCongr.symm ∘ Prod.fst ∘ eSplit := by funext x; ext j; rfl
  refine ⟨measurable_halfBlockCoord d, ?_⟩
  rw [← hmap_toLp.map_eq,
    Measure.map_map (measurable_halfBlockCoord d) (WithLp.measurable_toLp 2 _),
    hcomp, hmp_pi.map_eq]

private lemma halfBlock_orderStat_le_noiseTerm {d : ℕ} (hd : 4 ≤ d) {q : ℝ} (hq : 0 ≤ q)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (TauCeti.orderStatistic ⟨(d / 4) / 2, by omega⟩
      (fun j : Fin (2 * (d / 4)) ↦ |halfBlockCoord ξ j|)) ^ q ≤ noiseTerm d q ξ := by
  set r := d / 4
  have hr1 : 1 ≤ r := by omega
  set k := 2 * r
  set j₀ := r / 2
  have hj₀ : j₀ < k := by omega
  let y : Fin k → ℝ := fun j ↦ |halfBlockCoord ξ j|
  set a := TauCeti.orderStatistic ⟨j₀, hj₀⟩ y
  have ha_nn : 0 ≤ a := by dsimp [a]; rw [TauCeti.orderStatistic_def]; exact abs_nonneg _
  have hcard_lt : (Finset.univ.filter fun j : Fin k ↦ y j < a).card ≤ j₀ := by
    by_contra hlt; push Not at hlt
    exact lt_irrefl a ((TauCeti.orderStatistic_lt_iff ⟨j₀, hj₀⟩ y a).mpr hlt)
  rw [noiseTerm_def]
  refine Finset.le_inf' (halfBlock_powersetCard_nonempty d) _ fun I hI ↦ ?_
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  let J : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (halfBlockEquiv d j).1 ∈ I
  have hJ_img : J.image (fun j : Fin k ↦ (halfBlockEquiv d j).1) = I := by
    ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J]
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ?_⟩
    have himem := mem_halfBlock_iff.mp (hIsub hi)
    exact ⟨(halfBlockEquiv d).symm ⟨i, himem⟩, by simpa using hi,
      congrArg Subtype.val ((halfBlockEquiv d).apply_symm_apply ⟨i, himem⟩)⟩
  have hJ_inj : Function.Injective (fun j : Fin k ↦ (halfBlockEquiv d j).1) :=
    fun a b h ↦ (halfBlockEquiv d).injective (Subtype.ext h)
  have hJ_card : J.card = r := by
    rw [← Finset.card_image_of_injective J hJ_inj, hJ_img]; exact hIcard
  have hsum_eq : ∑ i ∈ I, |ξ i| ^ q = ∑ j ∈ J, (y j) ^ q := by
    rw [← hJ_img, Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)]; rfl
  let J_ge := J.filter fun j : Fin k ↦ a ≤ y j
  let J_lt := J.filter fun j : Fin k ↦ ¬ (a ≤ y j)
  have hJ_lt_card : J_lt.card ≤ j₀ := (Finset.card_le_card fun j hj ↦ by
    simp only [J_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj ⊢
    exact hj.2).trans hcard_lt
  have hJ_split : J_ge.card + J_lt.card = r := by
    rw [← hJ_card]; exact Finset.card_filter_add_card_filter_not (fun j ↦ a ≤ y j)
  have hJ_ge_card : r - j₀ ≤ J_ge.card := by omega
  have hsum_ge : ((r - j₀ : ℕ) : ℝ) * a ^ q ≤ ∑ i ∈ I, |ξ i| ^ q := by
    rw [hsum_eq]
    calc ((r - j₀ : ℕ) : ℝ) * a ^ q
        ≤ (J_ge.card : ℝ) * a ^ q := by gcongr
      _ = ∑ _j ∈ J_ge, a ^ q := by simp
      _ ≤ ∑ j ∈ J_ge, (y j) ^ q := Finset.sum_le_sum fun j hj ↦
          Real.rpow_le_rpow ha_nn (Finset.mem_filter.mp hj).2 hq
      _ ≤ ∑ j ∈ J, (y j) ^ q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hhalf : (1 / 2 : ℝ) ≤ ((r - j₀ : ℕ) : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    have hreal : (r : ℝ) ≤ 2 * ((r - j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * (r - j₀))
    linarith
  calc (1 / 2 : ℝ) * a ^ q
      ≤ (((r - j₀ : ℕ) : ℝ) / (r : ℝ)) * a ^ q :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg ha_nn _)
    _ = (r : ℝ)⁻¹ * (((r - j₀ : ℕ) : ℝ) * a ^ q) := by ring
    _ ≤ (r : ℝ)⁻¹ * ∑ i ∈ I, |ξ i| ^ q :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hr_pos.le)

private lemma orderStat_abs_second_moment_le {r : ℕ} (hr : 1 ≤ r) :
    let k := 2 * r
    let j₀ := r / 2
    let hj₀ : j₀ < k := by omega
    let ν : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let a : (Fin k → ℝ) → ℝ := fun x ↦ TauCeti.orderStatistic ⟨j₀, hj₀⟩ (fun j ↦ |x j|)
    MemLp a 2 ν ∧ ∫ x, (a x) ^ 2 ∂ν ≤ 4 / 3 := by
  intro k j₀ hj₀ ν a
  have hdiff_pos : 0 < k - j₀ := by omega
  have hdiff_r_pos : (0 : ℝ) < ((k - j₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hdiff_pos
  have hpw : ∀ x : Fin k → ℝ, ((k - j₀ : ℕ) : ℝ) * (a x) ^ 2 ≤ ∑ j : Fin k, (x j) ^ 2 := by
    intro x
    let y : Fin k → ℝ := fun j ↦ |x j|
    have ha_nn : 0 ≤ a x := by dsimp [a]; rw [TauCeti.orderStatistic_def]; exact abs_nonneg _
    have hcard_lt : (Finset.univ.filter fun j : Fin k ↦ y j < a x).card ≤ j₀ := by
      by_contra hlt; push Not at hlt
      exact lt_irrefl (a x) ((TauCeti.orderStatistic_lt_iff ⟨j₀, hj₀⟩ y (a x)).mpr hlt)
    let S := Finset.univ.filter fun j : Fin k ↦ a x ≤ y j
    let T := Finset.univ.filter fun j : Fin k ↦ ¬ (a x ≤ y j)
    have hT_card : T.card ≤ j₀ := (Finset.card_le_card fun j hj ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj ⊢; exact hj)
      |>.trans hcard_lt
    have hST_card : S.card + T.card = k := by
      simpa only [S, T, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (fun j : Fin k ↦ a x ≤ y j)
    have hS_ge : k - j₀ ≤ S.card := by omega
    calc ((k - j₀ : ℕ) : ℝ) * (a x) ^ 2
        ≤ (S.card : ℝ) * (a x) ^ 2 := by gcongr
      _ = ∑ _j ∈ S, (a x) ^ 2 := by simp
      _ ≤ ∑ j ∈ S, (x j) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          have hle : a x ≤ |x j| := (Finset.mem_filter.mp hj).2
          simpa only [sq_abs] using pow_le_pow_left₀ ha_nn hle 2
      _ ≤ ∑ j : Fin k, (x j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have ha_meas : Measurable a :=
    (TauCeti.measurable_orderStatistic ⟨j₀, hj₀⟩).comp
      (Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j))
  have hint : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
  have hcoord_int : ∀ j : Fin k, Integrable (fun x : Fin k → ℝ ↦ (x j) ^ 2) ν := fun j ↦ by
    dsimp [ν]
    exact (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1)
      j).integrable_comp_of_integrable hint
  have hsum_int : Integrable (fun x : Fin k → ℝ ↦ ∑ j : Fin k, (x j) ^ 2) ν :=
    integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
  have ha_sq_int : Integrable (fun x ↦ (a x) ^ 2) ν := by
    refine hsum_int.mono' (ha_meas.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : (1 : ℝ) ≤ ((k - j₀ : ℕ) : ℝ) := by exact_mod_cast hdiff_pos
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) h1) (hpw x)
  have hsum_eq : ∫ x, ∑ j : Fin k, (x j) ^ 2 ∂ν = (k : ℝ) := by
    rw [integral_finsetSum _ fun j _ ↦ hcoord_int j]
    have hterm : ∀ j : Fin k, ∫ x : Fin k → ℝ, (x j) ^ 2 ∂ν = 1 := fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j
      have h1 : ∫ x : Fin k → ℝ, (x j) ^ 2 ∂ν = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
      rw [h1, TauCeti.Probability.integral_sq_gaussianReal]; simp
    simp [hterm]
  have hint_le : ((k - j₀ : ℕ) : ℝ) * ∫ x, (a x) ^ 2 ∂ν ≤ (k : ℝ) := by
    rw [← integral_const_mul, ← hsum_eq]
    exact integral_mono (ha_sq_int.const_mul _) hsum_int hpw
  have hratio : (k : ℝ) / ((k - j₀ : ℕ) : ℝ) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hdiff_r_pos (by norm_num)]
    have hreal : (3 : ℝ) * (k : ℝ) ≤ 4 * ((k - j₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * k ≤ 4 * (k - j₀))
    linarith
  refine ⟨(memLp_two_iff_integrable_sq ha_meas.aestronglyMeasurable).mpr ha_sq_int, ?_⟩
  exact ((le_div_iff₀' hdiff_r_pos).mpr hint_le).trans hratio

private lemma binomial_tail_prob_eq {k j₀ : ℕ} (hj₀ : j₀ < k) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let ν : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let U : (Fin k → ℝ) → ℝ :=
      fun x ↦ TauCeti.orderStatistic ⟨j₀, hj₀⟩ (fun j ↦ foldedNormalCdf |x j|)
    ν.real {x | t < U x} =
      ∑ i ∈ Finset.Iic j₀, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) := by
  intro ν U
  have hU_meas : Measurable U :=
    (TauCeti.measurable_orderStatistic ⟨j₀, hj₀⟩).comp
      (Measurable.of_eval fun j ↦ foldedNormalCdf_monotone.measurable.comp
        (continuous_abs.measurable.comp (measurable_pi_apply j)))
  obtain ⟨xt, hxt_pos, hxt_eq⟩ := exists_foldedNormalCdf_eq ht0 ht1
  let A : Set ℝ := {z : ℝ | |z| ≤ xt}
  have hA_meas : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  let tP : unitInterval := ⟨t, ht0.le, ht1.le⟩
  let X : Fin k → (Fin k → ℝ) → ℕ := fun j x ↦ A.indicator (1 : ℝ → ℕ) (x j)
  have hf_law : HasLaw (A.indicator (1 : ℝ → ℕ)) (bernoulliMeasure (1 : ℕ) 0 tP)
      (gaussianReal 0 1) := by
    have h0 := ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (P := gaussianReal 0 1) hA_meas.nullMeasurableSet
    have heq_unit : (⟨(gaussianReal 0 1).real A, measureReal_nonneg,
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩ : unitInterval) = tP :=
      Subtype.ext hxt_eq
    rwa [heq_unit] at h0
  have hX_law : ∀ j : Fin k, HasLaw (X j) (bernoulliMeasure (1 : ℕ) 0 tP) ν := fun j ↦
    hf_law.comp (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j).hasLaw
  have hindep : iIndepFun X ν := iIndepFun_pi (μ := fun _ : Fin k ↦ gaussianReal 0 1)
    fun _ ↦ (measurable_const.indicator hA_meas).aemeasurable
  have hsum_law : HasLaw (fun x ↦ ∑ j : Fin k, X j x) Bin(k, tP) ν := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      hindep hX_law
  have hset_le : {x : Fin k → ℝ | U x ≤ t} = {x : Fin k → ℝ | j₀ < ∑ j : Fin k, X j x} := by
    ext x; simp only [Set.mem_ofPred_eq, U]
    rw [TauCeti.orderStatistic_le_iff ⟨j₀, hj₀⟩ (fun j ↦ foldedNormalCdf |x j|) t]
    have hcard_eq : (Finset.univ.filter fun j : Fin k ↦ foldedNormalCdf |x j| ≤ t).card =
        ∑ j : Fin k, X j x := by
      have hfilt : (Finset.univ.filter fun j : Fin k ↦ foldedNormalCdf |x j| ≤ t) =
          Finset.univ.filter fun j : Fin k ↦ x j ∈ A := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq]
        exact foldedNormalCdf_abs_le_iff hxt_pos.le hxt_eq (x j)
      rw [hfilt, Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [X]; rw [Set.indicator_apply]; simp
    rw [hcard_eq]
  have hprob_le : ν.real {x | U x ≤ t} = Bin(k, tP).real (Set.Ioi j₀) := by
    rw [hset_le]; exact hsum_law.measureReal_eq (p := fun n : ℕ ↦ j₀ < n) measurableSet_Ioi
  have hprob_gt : ν.real {x | t < U x} = Bin(k, tP).real (Set.Iic j₀) := by
    have hmeas_le : MeasurableSet {x : Fin k → ℝ | U x ≤ t} :=
      measurableSet_le hU_meas measurable_const
    rw [show {x : Fin k → ℝ | t < U x} = {x : Fin k → ℝ | U x ≤ t}ᶜ by ext x; simp,
      measureReal_compl hmeas_le, probReal_univ, hprob_le,
      show Set.Iic j₀ = (Set.Ioi j₀)ᶜ by ext n; simp,
      measureReal_compl measurableSet_Ioi, probReal_univ]
  rw [hprob_gt, show (Set.Iic j₀ : Set ℕ) = ↑(Finset.Iic j₀) by ext n; simp,
    show (↑(Finset.Iic j₀) : Set ℕ) = ⋃ i ∈ Finset.Iic j₀, ({i} : Set ℕ) by ext n; simp,
    measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]

private lemma orderStat_abs_first_moment_ge {r : ℕ} (hr : 1 ≤ r) :
    let k := 2 * r
    let j₀ := r / 2
    let hj₀ : j₀ < k := by omega
    let ν : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let a : (Fin k → ℝ) → ℝ := fun x ↦ TauCeti.orderStatistic ⟨j₀, hj₀⟩ (fun j ↦ |x j|)
    MemLp a 2 ν → Real.sqrt (Real.pi / 32) ≤ ∫ x, a x ∂ν := by
  intro k j₀ hj₀ ν a ha_mem
  let U : (Fin k → ℝ) → ℝ :=
    fun x ↦ TauCeti.orderStatistic ⟨j₀, hj₀⟩ (fun j ↦ foldedNormalCdf |x j|)
  have hU_eq : ∀ x, U x = foldedNormalCdf (a x) := fun x ↦
    TauCeti.orderStatistic_comp_of_monotone foldedNormalCdf foldedNormalCdf_monotone ⟨j₀, hj₀⟩
      (fun j ↦ |x j|)
  have hU_nn : ∀ x, 0 ≤ U x := fun x ↦ hU_eq x ▸ measureReal_nonneg
  have hU_le1 : ∀ x, U x ≤ 1 := fun x ↦
    hU_eq x ▸ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hU_meas : Measurable U :=
    (TauCeti.measurable_orderStatistic ⟨j₀, hj₀⟩).comp
      (Measurable.of_eval fun j ↦ foldedNormalCdf_monotone.measurable.comp
        (continuous_abs.measurable.comp (measurable_pi_apply j)))
  have hU_int : Integrable U ν :=
    Integrable.of_bound hU_meas.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hU_nn x)]; exact hU_le1 x)
  have hae_eq : (fun t : ℝ ↦ ν.real {x | t < U x}) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun t : ℝ ↦ ∑ i ∈ Finset.Iic j₀, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) := by
    have hnull : ({1} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 1)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton 1)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnull] with t ht ht1
    exact binomial_tail_prob_eq hj₀ ht.1 (lt_of_le_of_ne ht.2 (by simpa using ht1))
  have hU_expect : ∫ x, U x ∂ν = ((j₀ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
    calc ∫ x, U x ∂ν = ∫ t in Set.Ioc (0 : ℝ) 1, ν.real {x | t ≤ U x} :=
          hU_int.integral_eq_integral_Ioc_meas_le (.of_forall hU_nn) (.of_forall hU_le1)
      _ = ∫ t in Set.Ioc (0 : ℝ) 1, ν.real {x | t < U x} := MeasureTheory.integral_congr_ae
          ((MeasureTheory.meas_le_ae_eq_meas_lt (μ := ν) (volume.restrict (Set.Ioc 0 1)) U).mono
            fun _ ht ↦ congrArg ENNReal.toReal ht)
      _ = ∫ t in Set.Ioc (0 : ℝ) 1,
            ∑ i ∈ Finset.Iic j₀, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) :=
          MeasureTheory.integral_congr_ae hae_eq
      _ = ∫ t in (0 : ℝ)..1,
            ∑ i ∈ Finset.Iic j₀, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) :=
          (intervalIntegral.integral_of_le zero_le_one).symm
      _ = ∑ i ∈ Finset.Iic j₀, ∫ t in (0 : ℝ)..1, (k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i) :=
          intervalIntegral.integral_finsetSum fun _ _ ↦
            Continuous.intervalIntegrable (by fun_prop) 0 1
      _ = ∑ _i ∈ Finset.Iic j₀, ((k : ℝ) + 1)⁻¹ := Finset.sum_congr rfl fun i hi ↦
          intervalIntegral_binomial_term k i (le_trans (Finset.mem_Iic.mp hi) hj₀.le)
      _ = ((j₀ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
          simp only [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, div_eq_mul_inv]
  have hratio : (1 / 4 : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hreal : (k : ℝ) + 1 ≤ 4 * ((j₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ 4 * (j₀ + 1))
    linarith
  have hpi_le : ∀ x, Real.sqrt (Real.pi / 2) * U x ≤ a x := fun x ↦ by
    have ha_nn : 0 ≤ a x := by dsimp [a]; rw [TauCeti.orderStatistic_def]; exact abs_nonneg _
    have hF_le := foldedNormalCdf_le_sqrt_two_div_pi_mul ha_nn
    rw [← hU_eq x] at hF_le
    have hmul := mul_le_mul_of_nonneg_left hF_le (Real.sqrt_nonneg (Real.pi / 2))
    have hsq_id : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one]
    rwa [← mul_assoc, hsq_id, one_mul] at hmul
  have hsqrt_eq : Real.sqrt (Real.pi / 32) = Real.sqrt (Real.pi / 2) * (1 / 4 : ℝ) := by
    rw [show (Real.pi / 32 : ℝ) = (Real.pi / 2) * (1 / 4) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (Real.pi / 32)
      = Real.sqrt (Real.pi / 2) * (1 / 4 : ℝ) := hsqrt_eq
    _ ≤ Real.sqrt (Real.pi / 2) * ∫ x, U x ∂ν :=
        mul_le_mul_of_nonneg_left (hU_expect ▸ hratio) (Real.sqrt_nonneg _)
    _ = ∫ x, Real.sqrt (Real.pi / 2) * U x ∂ν := (integral_const_mul _ _).symm
    _ ≤ ∫ x, a x ∂ν := integral_mono (hU_int.const_mul _) (ha_mem.integrable one_le_two) hpi_le

/-- **Lemma `lem:noise-term-lower-bound`**: for all $d \ge 4$, $q \ge 0$, and $t \in [0, 1]$,
$$\mathbb{P}_{\xi \sim \mathsf{N}(0, I_d)}\!\left\{ \mathsf{NoiseTerm}_{q, m}(\xi) \ge
\frac{1}{2} \left(\frac{3 t}{10}\right)^q \right\} \ge \frac{(1 - t)^2}{80}.$$ -/
theorem noiseTerm_lower_prob {d : ℕ} (hd : 4 ≤ d) {q : ℝ} (hq : 0 ≤ q) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 / 80 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {ξ | (1 / 2 : ℝ) * (3 * t / 10) ^ q ≤ noiseTerm d q ξ} := by
  set r := d / 4
  have hr1 : 1 ≤ r := by omega
  set k := 2 * r
  set j₀ := r / 2
  have hj₀ : j₀ < k := by omega
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let a : (Fin k → ℝ) → ℝ := fun x ↦ TauCeti.orderStatistic ⟨j₀, hj₀⟩ (fun j ↦ |x j|)
  have ha_meas : Measurable a :=
    (TauCeti.measurable_orderStatistic ⟨j₀, hj₀⟩).comp
      (Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j))
  have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ by
    dsimp [a]; rw [TauCeti.orderStatistic_def]; exact abs_nonneg _
  obtain ⟨ha_mem2, ha_l2⟩ := orderStat_abs_second_moment_le hr1
  change MemLp a 2 ν at ha_mem2
  change ∫ x, (a x) ^ 2 ∂ν ≤ 4 / 3 at ha_l2
  have ha_l1 : Real.sqrt (Real.pi / 32) ≤ ∫ x, a x ∂ν :=
    orderStat_abs_first_moment_ge hr1 ha_mem2
  have ha_pos : 0 < ∫ x, a x ∂ν :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) ha_l1
  have ha_mem_real2 : MemLp a (ENNReal.ofReal 2) ν := by simpa using ha_mem2
  have hpz := ProbabilityTheory.paley_zygmund_rpow_ge_of_integral_pos (μ := ν) (p := 2)
    one_lt_two ha_meas (.of_forall ha_nn) ha_mem_real2 ht0 ht1 ha_pos
  rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one] at hpz
  simp only [Real.rpow_two] at hpz
  have ha_l2_pos : 0 < ∫ x, a x ^ 2 ∂ν := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall ha_nn) (.of_forall fun _ ↦ zero_le_one) ha_mem_real2 (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
      Real.rpow_two, Real.one_rpow] at hcs
    have hsq' := pow_le_pow_left₀ (integral_nonneg ha_nn) hcs 2
    have hrhs : ((∫ x, a x ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 = ∫ x, a x ^ 2 ∂ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦ sq_nonneg (a x)),
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact lt_of_lt_of_le (sq_pos_of_pos ha_pos) (hsq'.trans_eq hrhs)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpz_num : (1 - t) ^ 2 / 80 ≤ ν.real {x | t * ∫ x', a x' ∂ν ≤ a x} := by
    have h1 : (Real.pi / 32 : ℝ) ≤ (∫ x, a x ∂ν) ^ 2 :=
      calc Real.pi / 32 = (Real.sqrt (Real.pi / 32)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (∫ x, a x ∂ν) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha_l1 2
    have h3 : (1 / 80 : ℝ) ≤ (Real.pi / 32) / (4 / 3) := by linarith
    have hnum : (1 - t) ^ 2 / 80 ≤
        ((1 - t) ^ 2 * (∫ x, a x ∂ν) ^ 2) / ∫ x, a x ^ 2 ∂ν := by
      calc (1 - t) ^ 2 / 80 = (1 - t) ^ 2 * (1 / 80 : ℝ) := by ring
        _ ≤ (1 - t) ^ 2 * ((Real.pi / 32) / (4 / 3)) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ ≤ (1 - t) ^ 2 * ((∫ x, a x ∂ν) ^ 2 / (4 / 3)) := by gcongr
        _ ≤ (1 - t) ^ 2 * ((∫ x, a x ∂ν) ^ 2 / ∫ x, a x ^ 2 ∂ν) := by gcongr
        _ = ((1 - t) ^ 2 * (∫ x, a x ∂ν) ^ 2) / ∫ x, a x ^ 2 ∂ν := by ring
    exact hnum.trans hpz
  have h310 : (3 / 10 : ℝ) ≤ Real.sqrt (Real.pi / 32) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprob_a : (1 - t) ^ 2 / 80 ≤ ν.real {x | 3 * t / 10 ≤ a x} :=
    hpz_num.trans (measureReal_mono fun x (hx : t * ∫ x', a x' ∂ν ≤ a x) ↦
      le_trans (by nlinarith [h310, ha_l1, ht0]) hx)
  let S : Set (Fin k → ℝ) := {x | 3 * t / 10 ≤ a x}
  have hpre : (halfBlockCoord (d := d)) ⁻¹' S ⊆
      {ξ | (1 / 2 : ℝ) * (3 * t / 10) ^ q ≤ noiseTerm d q ξ} := fun ξ hξ ↦
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hξ hq) (by norm_num)).trans
      (halfBlock_orderStat_le_noiseTerm hd hq ξ)
  have hmap_eq : (stdGaussian (EuclideanSpace ℝ (Fin d))).real ((halfBlockCoord (d := d)) ⁻¹' S) =
      ν.real S :=
    (measurePreserving_halfBlockCoord d).measureReal_preimage
      (measurableSet_le measurable_const ha_meas).nullMeasurableSet
  exact hprob_a.trans (hmap_eq ▸ measureReal_mono hpre)

/-! ### Constructive Suboptimality Bound (`lem:suboptimality-of-erm-hard`) -/

/-- The `k`-sparse equal-coordinate witness vector
$\theta^\star = k^{-1/p} (\mathbf{1}_k, 0_{d-k}) \in \mathbb{R}^d$. -/
noncomputable def hardSparseWitness (d k : ℕ) (p : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) < k then (k : ℝ) ^ (-p⁻¹) else 0

lemma hardSparseWitness_def (d k : ℕ) (p : ℝ) :
    hardSparseWitness d k p =
      WithLp.toLp 2 fun i : Fin d ↦ if (i : ℕ) < k then (k : ℝ) ^ (-p⁻¹) else 0 := by rfl

@[simp]
lemma hardSparseWitness_apply (d k : ℕ) (p : ℝ) (i : Fin d) :
    hardSparseWitness d k p i = if (i : ℕ) < k then (k : ℝ) ^ (-p⁻¹) else 0 := by rfl

private lemma card_filter_lt {d k : ℕ} (hkd : k ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k).card = k := by
  let e : Fin k → Fin d := fun j ↦ ⟨j, lt_of_lt_of_le j.isLt hkd⟩
  have hinj : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
  have himg : Finset.univ.image e = Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.isLt, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

lemma hardSparseWitness_mem_unitLpBall {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {p : ℝ} (hp : 0 < p) :
    hardSparseWitness d k p ∈ unitLpBall d (ENNReal.ofReal p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rw [mem_unitLpBall_iff, lpNorm_ofReal hp]
  have hterm : ∀ i : Fin d, |hardSparseWitness d k p i| ^ p =
      if (i : ℕ) < k then (k : ℝ)⁻¹ else 0 := fun i ↦ by
    rw [hardSparseWitness_apply]
    split_ifs
    · rw [abs_of_pos (Real.rpow_pos_of_pos hk_pos _), ← Real.rpow_mul hk_pos.le, neg_mul,
        inv_mul_cancel₀ hp.ne', Real.rpow_neg_one]
    · simp [Real.zero_rpow hp.ne']
  have hsum : ∑ i : Fin d, |hardSparseWitness d k p i| ^ p = 1 := by
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun i : Fin d ↦ (i : ℕ) < k) (f := fun _ ↦ (k : ℝ)⁻¹),
      Finset.sum_const, card_filter_lt hkd, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  rw [hsum, Real.one_rpow]

private lemma measureReal_stdGaussian_inter_coord_nonpos {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_dep : ∀ ξ η : EuclideanSpace ℝ (Fin d), (∀ j ∈ halfBlock d, ξ j = η j) →
      (ξ ∈ E ↔ η ∈ E))
    {i₀ : Fin d} (hi₀ : i₀ ∉ halfBlock d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (E ∩ {ξ | ξ i₀ ≤ 0}) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real E / 2 := by
  let μ₀ : Fin d → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let p : Fin d → Prop := fun j ↦ 2 * (d / 4) ≤ (j : ℕ) ∧ (j : ℕ) < 4 * (d / 4)
  have hp_iff : ∀ j : Fin d, p j ↔ j ∈ halfBlock d := fun j ↦ (mem_halfBlock_iff).symm
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) p
  have hmp_split := measurePreserving_piEquivPiSubtypeProd μ₀ p
  let μ₁ : Measure (Subtype p → ℝ) := Measure.pi fun j : Subtype p ↦ μ₀ j
  let μ₂ : Measure ({j // ¬p j} → ℝ) := Measure.pi fun j : {j // ¬p j} ↦ μ₀ j
  let embed : (Subtype p → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 fun j : Fin d ↦ if h : p j then z ⟨j, h⟩ else 0
  have hembed_meas : Measurable embed := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun j ↦ by
      by_cases hj : p j
      · simpa [hj] using measurable_pi_apply (⟨j, hj⟩ : Subtype p)
      · simp [hj])
  let E₁ : Set (Subtype p → ℝ) := embed ⁻¹' E
  have hE₁_meas : MeasurableSet E₁ := hE_meas.preimage hembed_meas
  let i₀' : {j : Fin d // ¬p j} := ⟨i₀, fun h ↦ hi₀ ((hp_iff i₀).mp h)⟩
  let A₂ : Set ({j // ¬p j} → ℝ) := {w | w i₀' ≤ 0}
  let E' : Set (Fin d → ℝ) := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' E
  let C' : Set (Fin d → ℝ) := {x | x i₀ ≤ 0}
  have hdep_x : ∀ x : Fin d → ℝ, x ∈ E' ↔ embed (fun j : Subtype p ↦ x j.1) ∈ E := fun x ↦
    hE_dep (WithLp.toLp 2 x) (embed (fun j : Subtype p ↦ x j.1)) fun j hj ↦ by
      change x j = if h : p j then x j else 0; simp [(hp_iff j).mpr hj]
  have hE'_eq : E' = eSplit ⁻¹' (E₁ ×ˢ Set.univ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, E₁, eSplit]
    exact hdep_x x
  have hEC'_eq : E' ∩ C' = eSplit ⁻¹' (E₁ ×ˢ A₂) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
      C', E₁, A₂, eSplit]
    exact and_congr (hdep_x x) Iff.rfl
  have hE_real : (stdGaussian (EuclideanSpace ℝ (Fin d))).real E = μ₁.real E₁ := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
      map_measureReal_apply (WithLp.measurable_toLp 2 _) hE_meas]
    change (Measure.pi μ₀).real E' = μ₁.real E₁
    rw [hE'_eq, hmp_split.measureReal_preimage (hE₁_meas.prod MeasurableSet.univ).nullMeasurableSet,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, mul_one]
  have hA₂_real : μ₂.real A₂ = 1 / 2 := by
    have hmp_ev := measurePreserving_eval (fun j : {j // ¬p j} ↦ μ₀ j) i₀'
    rw [show A₂ = (fun w : {j // ¬p j} → ℝ ↦ w i₀') ⁻¹' Set.Iic 0 from rfl,
      hmp_ev.measureReal_preimage measurableSet_Iic.nullMeasurableSet, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hEC_meas : MeasurableSet (E ∩ {ξ : EuclideanSpace ℝ (Fin d) | ξ i₀ ≤ 0}) :=
    hE_meas.inter (measurableSet_le
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable) measurable_const)
  have hA₂_meas : MeasurableSet A₂ := measurableSet_le (measurable_pi_apply i₀') measurable_const
  have hEC_real : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      (E ∩ {ξ : EuclideanSpace ℝ (Fin d) | ξ i₀ ≤ 0}) = μ₁.real E₁ * (1 / 2) := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
      map_measureReal_apply (WithLp.measurable_toLp 2 _) hEC_meas]
    change (Measure.pi μ₀).real (E' ∩ C') = _
    rw [hEC'_eq, hmp_split.measureReal_preimage (hE₁_meas.prod hA₂_meas).nullMeasurableSet,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hA₂_real]
  rw [hEC_real, hE_real]; ring

private lemma hardSparse_lamLower_pow_ge {d : ℕ} (hd : 4 ≤ d) {p δ σ : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hδ0 : 0 < δ) (hσ : δ ^ (-(holderConjReal p)⁻¹) * 16 / (d : ℝ) ^ p⁻¹ ≤ σ) :
    let q := holderConjReal p
    let m := 4 * (d / 4)
    let lamLower := (σ * (m : ℝ) ^ q⁻¹ / 2) * (δ / 4) ^ q⁻¹
    4 / (m : ℝ) ≤ lamLower ^ (p / (2 - p)) := by
  intro q m lamLower
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge_half : (d : ℝ) / 2 ≤ m := by
    have hreal : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * m)
    linarith
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hq_pos : 0 < q := holderConjReal_pos hp1
  have hinv_sum : p⁻¹ + q⁻¹ = 1 := inv_add_inv_holderConjReal (by linarith) hp1.ne'
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hσ_ge' : 16 / ((d : ℝ) ^ p⁻¹ * δ ^ q⁻¹) ≤ σ := by
    rwa [← show δ ^ (-q⁻¹) * 16 / (d : ℝ) ^ p⁻¹ = 16 / ((d : ℝ) ^ p⁻¹ * δ ^ q⁻¹) by
      rw [Real.rpow_neg hδ0.le]; ring]
  have hm_rpow : (d : ℝ) ^ q⁻¹ * (2 : ℝ) ^ (-q⁻¹) ≤ (m : ℝ) ^ q⁻¹ := by
    have h1 := Real.rpow_le_rpow (by positivity) hm_ge_half (inv_nonneg.mpr hq_pos.le)
    rwa [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at h1
  have h8_pow : (8 : ℝ) ^ ((2 - p) / p) ≤ (8 : ℝ) ^ p⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by rw [div_le_iff₀ hp_pos, inv_mul_cancel₀ hp_pos.ne']; linarith)
  have h4m_le : 4 / (m : ℝ) ≤ 8 / (d : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hd_pos]; exact_mod_cast (by omega : 4 * d ≤ 8 * m)
  have h8d_ge : (4 / (m : ℝ)) ^ ((2 - p) / p) ≤ (8 / (d : ℝ)) ^ ((2 - p) / p) :=
    Real.rpow_le_rpow (by positivity) h4m_le (by positivity)
  have hsplit_δ : (δ / 4) ^ q⁻¹ = δ ^ q⁻¹ * (4 : ℝ) ^ (-q⁻¹) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ0.le (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hsplit_8 : (2 : ℝ) ^ (-q⁻¹) * (4 : ℝ) ^ (-q⁻¹) = (8 : ℝ) ^ (-q⁻¹) := by
    rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have h8_id : (8 : ℝ) * (8 : ℝ) ^ (-q⁻¹) = (8 : ℝ) ^ p⁻¹ := by
    conv_lhs => lhs; rw [← Real.rpow_one (8 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]; congr 1; linarith
  have hd_id : (d : ℝ) ^ q⁻¹ / (d : ℝ) ^ p⁻¹ = (d : ℝ) ^ (-((2 - p) / p)) := by
    rw [← Real.rpow_sub hd_pos]
    congr 1; have : q⁻¹ = 1 - p⁻¹ := by linarith
    rw [this]; field_simp [hp_pos.ne']; ring
  have hlam_pow_ge : (4 / (m : ℝ)) ^ ((2 - p) / p) ≤ lamLower := by
    refine h8d_ge.trans ?_
    calc (8 / (d : ℝ)) ^ ((2 - p) / p)
        = (8 : ℝ) ^ ((2 - p) / p) * (d : ℝ) ^ (-((2 - p) / p)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      _ ≤ (8 : ℝ) ^ p⁻¹ * (d : ℝ) ^ (-((2 - p) / p)) :=
          mul_le_mul_of_nonneg_right h8_pow (Real.rpow_nonneg hd_pos.le _)
      _ = (16 / ((d : ℝ) ^ p⁻¹ * δ ^ q⁻¹) * ((d : ℝ) ^ q⁻¹ * (2 : ℝ) ^ (-q⁻¹)) / 2) *
            (δ ^ q⁻¹ * (4 : ℝ) ^ (-q⁻¹)) := by
          have hdn : (d : ℝ) ^ p⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
          have hδn : δ ^ q⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hδ0 _).ne'
          rw [← h8_id, ← hd_id, ← hsplit_8]; field_simp [hdn, hδn]; ring
      _ ≤ (σ * (m : ℝ) ^ q⁻¹ / 2) * (δ / 4) ^ q⁻¹ := by rw [← hsplit_δ]; gcongr
  have hpow := Real.rpow_le_rpow (by positivity) hlam_pow_ge (by positivity : 0 ≤ p / (2 - p))
  rwa [← Real.rpow_mul (by positivity),
    show ((2 - p) / p) * (p / (2 - p)) = 1 by field_simp [hp_pos.ne', h2p_pos.ne'],
    Real.rpow_one] at hpow

private lemma hardSparse_lambdaStar_ge {d k : ℕ} (hd : 4 ≤ d) {p δ σ : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hδ0 : 0 < δ) (hσ_pos : 0 < σ) (hk_le_r : k ≤ d / 4)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : δ ≤ noiseTerm d (holderConjReal p) ξ) :
    let q := holderConjReal p
    let m := 4 * (d / 4)
    let lamLower := (σ * (m : ℝ) ^ q⁻¹ / 2) * (δ / 4) ^ q⁻¹
    4 / (m : ℝ) ≤ lamLower ^ (p / (2 - p)) →
      lamLower ≤ lambdaStar p (hardSparseWitness d k p + σ • ξ) := by
  intro q m lamLower hlam_p_ge
  set r := d / 4
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hq_pos : 0 < q := holderConjReal_pos hp1
  have hq_def : q = p / (p - 1) := holderConjReal_def p
  have hlam_pos : 0 < lamLower := by dsimp [lamLower]; positivity
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := unitLpBall d (ENNReal.ofReal p)
  have hΘ_cl : IsClosed Θ := by
    rw [show Θ = lpBall d (ENNReal.ofReal p) 1 from unitLpBall_def _ _]
    exact isClosed_lpBall d (ENNReal.ofReal p) 1
  set θStar := hardSparseWitness d k p
  set Y := θStar + σ • ξ
  set proj := mleProj Θ Y
  let Ψ : Fin d → ℝ := fun i ↦ |proj i|
  have hproj_mem : proj ∈ Θ := mleProj_mem ⟨0, zero_mem_unitLpBall _⟩ hΘ_cl Y
  have hproj_sum : ∑ i : Fin d, Ψ i ^ p ≤ 1 := by
    rw [mem_unitLpBall_iff, lpNorm_ofReal hp_pos] at hproj_mem
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hproj_mem hp_pos.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.one_rpow] at h1
  let Iset := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < m ∧ Ψ i ≤ lamLower * Ψ i ^ (p - 1)
  let Bset := (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < m) \ Iset
  have hB_elem : ∀ i ∈ Bset, lamLower ^ (p / (2 - p)) < Ψ i ^ p := fun i hi ↦ by
    have hi_mem := Finset.mem_sdiff.mp hi
    have hlt : lamLower * Ψ i ^ (p - 1) < Ψ i := by
      have hm_i : (i : ℕ) < m := (Finset.mem_filter.mp hi_mem.1).2
      exact not_le.mp fun hle ↦ hi_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm_i, hle⟩)
    have hΨ_pos : 0 < Ψ i := by
      rcases (abs_nonneg (proj i)).eq_or_lt with h0 | hpos
      · change 0 = Ψ i at h0
        rw [← h0, Real.zero_rpow hp1_pos.ne', mul_zero] at hlt
        exact (lt_irrefl (0 : ℝ) hlt).elim
      · exact hpos
    have hpow_div : lamLower < Ψ i ^ (2 - p) := by
      have hdiv := (lt_div_iff₀ (Real.rpow_pos_of_pos hΨ_pos _)).mpr hlt
      rw [show Ψ i / Ψ i ^ (p - 1) = Ψ i ^ (2 - p) by
        conv_lhs => lhs; rw [← Real.rpow_one (Ψ i)]
        rw [← Real.rpow_sub hΨ_pos]; congr 1; ring] at hdiv
      exact hdiv
    have hpow_p := Real.rpow_lt_rpow hlam_pos.le hpow_div (by positivity : 0 < p / (2 - p))
    rwa [← Real.rpow_mul hΨ_pos.le,
      show (2 - p) * (p / (2 - p)) = p by field_simp [h2p_pos.ne']] at hpow_p
  have hB_card : Bset.card ≤ r := by
    have hsum_B : (Bset.card : ℝ) * lamLower ^ (p / (2 - p)) ≤ 1 := by
      have h1 : (Bset.card : ℝ) * lamLower ^ (p / (2 - p)) ≤ ∑ i ∈ Bset, Ψ i ^ p := by
        simpa using Finset.sum_le_sum fun i hi ↦ (hB_elem i hi).le
      exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hproj_sum)
    have hle_m : (Bset.card : ℝ) * (4 / (m : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlam_p_ge (Nat.cast_nonneg _)).trans hsum_B
    have hnat_m : 4 * Bset.card ≤ m := by
      have h1 := (mul_le_mul_iff_of_pos_right hm_pos).mpr hle_m
      have heq : (Bset.card : ℝ) * (4 / (m : ℝ)) * (m : ℝ) = 4 * (Bset.card : ℝ) := by
        field_simp [hm_pos.ne']
      exact_mod_cast (by linarith : (4 : ℝ) * Bset.card ≤ m)
    omega
  have hhalf_inter_card : r ≤ (halfBlock d ∩ Iset).card := by
    have hdiff_card : (halfBlock d \ Iset).card ≤ r :=
      (Finset.card_le_card fun i hi ↦ by
        rcases Finset.mem_sdiff.mp hi with ⟨h1, h2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_halfBlock_iff.mp h1).2⟩, h2⟩).trans hB_card
    have hsplit := Finset.card_inter_add_card_sdiff (halfBlock d) Iset
    rw [card_halfBlock] at hsplit; omega
  obtain ⟨Istar, hIstar_sub, hIstar_card⟩ := Finset.exists_subset_card_eq hhalf_inter_card
  have hIstar_half : Istar ⊆ halfBlock d := hIstar_sub.trans Finset.inter_subset_left
  have hIstar_I : Istar ⊆ Iset := hIstar_sub.trans Finset.inter_subset_right
  have hnoise_ge : δ ≤ (r : ℝ)⁻¹ * ∑ i ∈ Istar, |ξ i| ^ q :=
    le_trans hξ (noiseTerm_le_of_mem q ξ hIstar_half hIstar_card)
  have hsum_pos : 0 < ∑ i ∈ Istar, |ξ i| ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hnoise_ge hr_pos.le
    rw [mul_inv_cancel_left₀ hr_pos.ne'] at h1
    linarith [mul_pos hr_pos hδ0]
  obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ : ∃ i₀ ∈ Istar, ξ i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∑ i ∈ Istar, |ξ i| ^ q = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [hall i hi, Real.zero_rpow hq_pos.ne']
    linarith
  by_contra hlt_lam; push Not at hlt_lam
  have hY_eq : ∀ i ∈ Istar, |Y i| = σ * |ξ i| := fun i hi ↦ by
    have hhalf := mem_halfBlock_iff.mp (hIstar_half hi)
    have hθ0 : θStar i = 0 := by
      dsimp [θStar]; rw [hardSparseWitness_apply, ite_eq_right_iff.mpr (by omega)]
    change |θStar i + σ * ξ i| = σ * |ξ i|
    rw [hθ0, zero_add, abs_mul, abs_of_pos hσ_pos]
  have hcoord_le : ∀ i ∈ Istar, ((σ / (2 * lamLower)) * |ξ i|) ^ q ≤ Ψ i ^ p := fun i hi ↦ by
    have hfix := abs_eq_abs_mleProj_add_lambdaStar hp1 Y i
    change |Y i| = Ψ i + lambdaStar p Y * Ψ i ^ (p - 1) at hfix
    have hiI : Ψ i ≤ lamLower * Ψ i ^ (p - 1) := (Finset.mem_filter.mp (hIstar_I hi)).2.2
    have hlam_part : lambdaStar p Y * Ψ i ^ (p - 1) ≤ lamLower * Ψ i ^ (p - 1) :=
      mul_le_mul_of_nonneg_right hlt_lam.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hY_le : σ * |ξ i| ≤ 2 * lamLower * Ψ i ^ (p - 1) := by linarith [hY_eq i hi]
    have hdiv_le : (σ / (2 * lamLower)) * |ξ i| ≤ Ψ i ^ (p - 1) := by
      rw [mul_comm (σ / (2 * lamLower)), ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    have hpow_le := Real.rpow_le_rpow (by positivity) hdiv_le hq_pos.le
    rw [← Real.rpow_mul (abs_nonneg _), hq_def, mul_div_cancel₀ _ hp1_pos.ne'] at hpow_le
    rwa [hq_def]
  have hcoord_lt : ((σ / (2 * lamLower)) * |ξ i₀|) ^ q < Ψ i₀ ^ p := by
    have hfix := abs_eq_abs_mleProj_add_lambdaStar hp1 Y i₀
    change |Y i₀| = Ψ i₀ + lambdaStar p Y * Ψ i₀ ^ (p - 1) at hfix
    have hiI : Ψ i₀ ≤ lamLower * Ψ i₀ ^ (p - 1) := (Finset.mem_filter.mp (hIstar_I hi₀_mem)).2.2
    have hΨ_pos : 0 < Ψ i₀ := by
      rcases (abs_nonneg (proj i₀)).eq_or_lt with h0 | hpos
      · change 0 = Ψ i₀ at h0
        rw [← h0, Real.zero_rpow hp1_pos.ne', mul_zero, add_zero, hY_eq i₀ hi₀_mem] at hfix
        exact absurd (mul_pos hσ_pos (abs_pos.mpr hi₀_ne)) (by linarith)
      · exact hpos
    have hlam_part : lambdaStar p Y * Ψ i₀ ^ (p - 1) < lamLower * Ψ i₀ ^ (p - 1) :=
      mul_lt_mul_of_pos_right hlt_lam (Real.rpow_pos_of_pos hΨ_pos _)
    have hY_lt : σ * |ξ i₀| < 2 * lamLower * Ψ i₀ ^ (p - 1) := by linarith [hY_eq i₀ hi₀_mem]
    have hdiv_lt : (σ / (2 * lamLower)) * |ξ i₀| < Ψ i₀ ^ (p - 1) := by
      rw [mul_comm (σ / (2 * lamLower)), ← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    have hpow_lt := Real.rpow_lt_rpow (by positivity) hdiv_lt hq_pos
    rw [← Real.rpow_mul (abs_nonneg _), hq_def, mul_div_cancel₀ _ hp1_pos.ne'] at hpow_lt
    rwa [hq_def]
  have hsum_lt := Finset.sum_lt_sum hcoord_le ⟨i₀, hi₀_mem, hcoord_lt⟩
  have hsum_factor : ∑ i ∈ Istar, ((σ / (2 * lamLower)) * |ξ i|) ^ q =
      (σ / (2 * lamLower)) ^ q * ∑ i ∈ Istar, |ξ i| ^ q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow (by positivity) (abs_nonneg _)
  have hcoef : (σ / (2 * lamLower)) ^ q * (r : ℝ) * δ = 1 := by
    have h2lam : 2 * lamLower = σ * ((r : ℝ) * δ) ^ q⁻¹ := by
      have hmr : (m : ℝ) = 4 * (r : ℝ) := by exact_mod_cast (rfl : m = 4 * r)
      dsimp [lamLower]
      rw [hmr, Real.mul_rpow (by positivity) hr_pos.le, Real.div_rpow hδ0.le (by norm_num),
        Real.mul_rpow hr_pos.le hδ0.le]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) q⁻¹).ne']
    rw [h2lam, show σ / (σ * ((r : ℝ) * δ) ^ q⁻¹) = (((r : ℝ) * δ) ^ q⁻¹)⁻¹ by
        field_simp [hσ_pos.ne'],
      Real.inv_rpow (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one, mul_assoc,
      inv_mul_cancel₀ (mul_pos hr_pos hδ0).ne']
  have hlhs_ge : 1 ≤ ∑ i ∈ Istar, ((σ / (2 * lamLower)) * |ξ i|) ^ q := by
    rw [hsum_factor]
    calc (1 : ℝ) = (σ / (2 * lamLower)) ^ q * ((r : ℝ) * δ) := by rw [← mul_assoc]; exact hcoef.symm
      _ ≤ (σ / (2 * lamLower)) ^ q * ∑ i ∈ Istar, |ξ i| ^ q := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          have h1 := mul_le_mul_of_nonneg_left hnoise_ge hr_pos.le
          rwa [mul_inv_cancel_left₀ hr_pos.ne'] at h1
  have hrhs_le : ∑ i ∈ Istar, Ψ i ^ p ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hproj_sum
  linarith

private lemma hardSparse_coord_sq_ge {d k : ℕ} (hk1 : 1 ≤ k) {p lamLower σ : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam_pos : 0 < lamLower)
    (hk_ge : lamLower ^ (-(p / (2 - p))) ≤ (k : ℝ)) (hσ_pos : 0 < σ)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hlam_ge : lamLower ≤ lambdaStar p (hardSparseWitness d k p + σ • ξ))
    {i : Fin d} (hik : (i : ℕ) < k) (hξi : ξ i ≤ 0) :
    (k : ℝ) ^ (-(2 / p)) / 4 ≤
      (mleProj (unitLpBall d (ENNReal.ofReal p)) (hardSparseWitness d k p + σ • ξ) i -
        hardSparseWitness d k p i) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  set θStar := hardSparseWitness d k p
  set Y := θStar + σ • ξ
  set proj := mleProj (unitLpBall d (ENNReal.ofReal p)) Y
  have hθi : θStar i = (k : ℝ) ^ (-p⁻¹) := by
    dsimp [θStar]; rw [hardSparseWitness_apply, ite_eq_left_iff.mpr fun h ↦ absurd hik h]
  have hθi_pos : 0 < θStar i := by rw [hθi]; exact Real.rpow_pos_of_pos hk_pos _
  have hθi_sq : (θStar i) ^ 2 = (k : ℝ) ^ (-(2 / p)) := by
    rw [hθi, ← Real.rpow_natCast ((k : ℝ) ^ (-p⁻¹)) 2, ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat]
    congr 1; ring
  have hYi_le : Y i ≤ θStar i := by change θStar i + σ * ξ i ≤ θStar i; nlinarith
  rcases le_or_gt (Y i) 0 with hY_nonpos | hY_pos
  · have hproj_nonpos : proj i ≤ 0 := mleProj_unitLpBall_nonpos_of_nonpos hp1 Y hY_nonpos
    have hsq : (θStar i) ^ 2 ≤ (proj i - θStar i) ^ 2 := by nlinarith
    linarith [sq_nonneg (θStar i), hθi_sq]
  · have hproj_nn : 0 ≤ proj i := mleProj_unitLpBall_nonneg_of_nonneg hp1 Y hY_pos.le
    have hfix := abs_eq_abs_mleProj_add_lambdaStar hp1 Y i
    rw [abs_of_pos hY_pos, abs_of_nonneg hproj_nn] at hfix
    have hθp2 : 1 ≤ lamLower * (θStar i) ^ (p - 2) := by
      have hpow_ge : lamLower⁻¹ ≤ (k : ℝ) ^ ((2 - p) / p) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hlam_pos.le _) hk_ge
          (by positivity : 0 ≤ (2 - p) / p)
        rwa [← Real.rpow_mul hlam_pos.le,
          show -(p / (2 - p)) * ((2 - p) / p) = -1 by field_simp [hp_pos.ne', h2p_pos.ne'],
          Real.rpow_neg_one] at h1
      rw [show (θStar i) ^ (p - 2) = (k : ℝ) ^ ((2 - p) / p) by
        rw [hθi, ← Real.rpow_mul hk_pos.le]; congr 1; ring]
      calc (1 : ℝ) = lamLower * lamLower⁻¹ := (mul_inv_cancel₀ hlam_pos.ne').symm
        _ ≤ lamLower * (k : ℝ) ^ ((2 - p) / p) := mul_le_mul_of_nonneg_left hpow_ge hlam_pos.le
    have hhalf_ge : θStar i ≤ θStar i / 2 + lamLower * (θStar i / 2) ^ (p - 1) := by
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) := Real.one_le_rpow one_le_two h2p_pos.le
      have hsplit : (θStar i / 2) ^ (p - 1) =
          (θStar i / 2) * (θStar i) ^ (p - 2) * (2 : ℝ) ^ (2 - p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hθi_pos.le (by norm_num)]
        have h1 : θStar i * (θStar i) ^ (p - 2) = (θStar i) ^ (p - 1) := by
          conv_lhs => lhs; rw [← Real.rpow_one (θStar i)]
          rw [← Real.rpow_add hθi_pos]; congr 1; ring
        have h2 : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - p) = ((2 : ℝ)⁻¹) ^ (p - 1) := by
          conv_lhs => lhs; rw [← Real.rpow_neg_one (2 : ℝ)]
          rw [← Real.rpow_add zero_lt_two, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
          congr 1; ring
        calc (θStar i) ^ (p - 1) * ((2 : ℝ)⁻¹) ^ (p - 1)
            = (θStar i * (θStar i) ^ (p - 2)) * ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - p)) := by rw [h1, h2]
          _ = (θStar i / 2) * (θStar i) ^ (p - 2) * (2 : ℝ) ^ (2 - p) := by
              rw [div_eq_mul_inv]; ring
      have hmul_ge : θStar i / 2 ≤ lamLower * (θStar i / 2) ^ (p - 1) := by
        rw [hsplit]
        calc θStar i / 2 = (θStar i / 2) * 1 * 1 := by ring
          _ ≤ (θStar i / 2) * (lamLower * (θStar i) ^ (p - 2)) * (2 : ℝ) ^ (2 - p) := by gcongr
          _ = lamLower * ((θStar i / 2) * (θStar i) ^ (p - 2) * (2 : ℝ) ^ (2 - p)) := by ring
      linarith
    have hproj_le : proj i ≤ θStar i / 2 := by
      by_contra hlt; push Not at hlt
      have hpow_lt : (θStar i / 2) ^ (p - 1) < proj i ^ (p - 1) :=
        Real.rpow_lt_rpow (by positivity) hlt hp1_pos
      have hlam_lt : lamLower * (θStar i / 2) ^ (p - 1) < lambdaStar p Y * proj i ^ (p - 1) :=
        (mul_lt_mul_of_pos_left hpow_lt hlam_pos).trans_le
          (mul_le_mul_of_nonneg_right hlam_ge (Real.rpow_nonneg hproj_nn _))
      linarith
    have hsq : (θStar i / 2) ^ 2 ≤ (proj i - θStar i) ^ 2 := by
      have hdiff : θStar i / 2 ≤ θStar i - proj i := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity) hdiff 2,
        show (proj i - θStar i) ^ 2 = (θStar i - proj i) ^ 2 by ring]
    linarith [show (θStar i / 2) ^ 2 = (θStar i) ^ 2 / 4 by ring, hθi_sq]

private lemma hardSparse_k_rpow_ge {d : ℕ} (hd : 4 ≤ d) {p δ σ : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ_pos : 0 < σ) :
    let q := holderConjReal p
    let m := 4 * (d / 4)
    let lamLower := (σ * (m : ℝ) ^ q⁻¹ / 2) * (δ / 4) ^ q⁻¹
    let k := Nat.ceil (lamLower ^ (-(p / (2 - p))))
    (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ * min 1 (σ * (d : ℝ) ^ q⁻¹) ≤ (k : ℝ) ^ (1 - 2 / p) := by
  intro q m lamLower k
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge_half : (d : ℝ) / 2 ≤ (m : ℝ) := by
    have hreal : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * m)
    linarith
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hq_pos : 0 < q := holderConjReal_pos hp1
  have hinv_sum : p⁻¹ + q⁻¹ = 1 := inv_add_inv_holderConjReal (by linarith) hp1.ne'
  have hlam_pos : 0 < lamLower := by dsimp [lamLower]; positivity
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hlam_pos _)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let s := p / (2 - p)
  have hs_pos : 0 < s := div_pos hp_pos h2p_pos
  have hs_inv : s⁻¹ = (2 - p) / p := inv_div p (2 - p)
  have hs_inv_lt1 : s⁻¹ < 1 := by rw [hs_inv, div_lt_one hp_pos]; linarith
  have hk_le_max : (k : ℝ) ≤ 2 * max 1 (lamLower ^ (-s)) := by
    have hk_le_add : (k : ℝ) ≤ lamLower ^ (-s) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hlam_pos.le _)).le
    rcases le_total 1 (lamLower ^ (-s)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hlam_s_pos : 0 < max 1 (lamLower ^ (-s)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_ge_rpow : (2 : ℝ) ^ (-s⁻¹) * min 1 lamLower ≤ (k : ℝ) ^ (1 - 2 / p) := by
    rw [show 1 - 2 / p = -s⁻¹ by rw [hs_inv]; field_simp [hp_pos.ne']; ring]
    have h1 := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_max (z := -s⁻¹)
      (neg_nonpos.mpr (inv_pos.mpr hs_pos).le)
    have h2 : (2 * max 1 (lamLower ^ (-s))) ^ (-s⁻¹) = (2 : ℝ) ^ (-s⁻¹) * min 1 lamLower := by
      rw [Real.mul_rpow zero_le_two hlam_s_pos.le]; congr 1
      rcases le_total 1 lamLower with h | h
      · have hle1 : lamLower ^ (-s) ≤ 1 := by
          rw [Real.rpow_neg hlam_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow h hs_pos.le)
        rw [max_eq_left hle1, min_eq_left h, Real.one_rpow]
      · have hge1 : 1 ≤ lamLower ^ (-s) := by
          rw [Real.rpow_neg hlam_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hlam_pos _)).mpr
            (Real.rpow_le_one hlam_pos.le h hs_pos.le)
        rw [max_eq_right hge1, min_eq_right h, ← Real.rpow_mul hlam_pos.le,
          neg_mul_neg, mul_inv_cancel₀ hs_pos.ne', Real.rpow_one]
    exact h2.symm.trans_le h1
  have hlam_min : (σ * (d : ℝ) ^ q⁻¹ / 2) * (δ / 8) ^ q⁻¹ ≤ lamLower := by
    have hrpow_ge := Real.rpow_le_rpow (by positivity) hm_ge_half (inv_nonneg.mpr hq_pos.le)
    rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by positivity)] at hrpow_ge
    calc (σ * (d : ℝ) ^ q⁻¹ / 2) * (δ / 8) ^ q⁻¹
        = (σ * ((d : ℝ) ^ q⁻¹ * (2⁻¹ : ℝ) ^ q⁻¹) / 2) * (δ ^ q⁻¹ * (4⁻¹ : ℝ) ^ q⁻¹) := by
          rw [show (δ / 8 : ℝ) = δ * (2⁻¹ * 4⁻¹) by ring, Real.mul_rpow hδ0.le (by positivity),
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
          ring
      _ ≤ lamLower := by
          dsimp [lamLower]
          rw [div_eq_mul_inv δ 4, Real.mul_rpow hδ0.le (by norm_num)]
          gcongr
  have hterm1 : (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ ≤ (2 : ℝ) ^ (-s⁻¹) := by
    have h1 : (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ ≤ 1 / 2 := by
      have hδq : δ ^ q⁻¹ ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (inv_nonneg.mpr hq_pos.le)
      have hsq32 : (2 : ℝ) ≤ Real.sqrt 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      calc (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ ≤ (1 / Real.sqrt 32 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hδq (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one]; exact one_div_le_one_div_of_le (by norm_num) hsq32
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-s⁻¹) := by
      rw [one_div, ← Real.rpow_neg_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    exact h1.trans h2
  have hterm2 : (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ * (σ * (d : ℝ) ^ q⁻¹) ≤
      (2 : ℝ) ^ (-s⁻¹) * ((σ * (d : ℝ) ^ q⁻¹ / 2) * (δ / 8) ^ q⁻¹) := by
    have hcoef2 : (1 / Real.sqrt 32 : ℝ) ≤ (2 : ℝ) ^ (-s⁻¹) * (1 / 2 * (1 / 8) ^ q⁻¹) := by
      have hexp_eq : -s⁻¹ + (-1 + -3 * q⁻¹) = -(3 - p⁻¹) := by
        have hqi : q⁻¹ = 1 - p⁻¹ := by linarith
        rw [hs_inv, hqi]; field_simp [hp_pos.ne']; ring
      have h2_id : (2 : ℝ) ^ (-s⁻¹) * (1 / 2 * (1 / 8) ^ q⁻¹) = (2 : ℝ) ^ (-(3 - p⁻¹)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_add zero_lt_two, hexp_eq]
      have hsqrt32_eq : (1 / Real.sqrt 32 : ℝ) = (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, Real.sqrt_eq_rpow,
          ← Real.rpow_mul zero_le_two, one_div, ← Real.rpow_neg zero_le_two]
        norm_num
      rw [h2_id, hsqrt32_eq]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hp_inv2 : (1 / 2 : ℝ) < p⁻¹ := by
        rw [one_div]; exact (inv_lt_inv₀ zero_lt_two hp_pos).mpr hp2
      linarith
    calc (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ * (σ * (d : ℝ) ^ q⁻¹)
        = (1 / Real.sqrt 32 : ℝ) * (δ ^ q⁻¹ * (σ * (d : ℝ) ^ q⁻¹)) := by ring
      _ ≤ ((2 : ℝ) ^ (-s⁻¹) * (1 / 2 * (1 / 8) ^ q⁻¹)) * (δ ^ q⁻¹ * (σ * (d : ℝ) ^ q⁻¹)) :=
          mul_le_mul_of_nonneg_right hcoef2 (by positivity)
      _ = (2 : ℝ) ^ (-s⁻¹) * ((σ * (d : ℝ) ^ q⁻¹ / 2) * (δ ^ q⁻¹ * (1 / 8 : ℝ) ^ q⁻¹)) := by ring
      _ = (2 : ℝ) ^ (-s⁻¹) * ((σ * (d : ℝ) ^ q⁻¹ / 2) * (δ / 8) ^ q⁻¹) := by
          rw [one_div, ← Real.mul_rpow hδ0.le (by positivity), ← div_eq_mul_inv]
  have hmin_le : (1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ * min 1 (σ * (d : ℝ) ^ q⁻¹) ≤
      (2 : ℝ) ^ (-s⁻¹) * min 1 lamLower := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (by simpa using hterm1)
      (hterm2.trans (mul_le_mul_of_nonneg_left hlam_min (by positivity)))
  exact hmin_le.trans hk_ge_rpow

/-- **Lemma `lem:suboptimality-of-erm-hard`**: constructive sparse-signal MSE lower bound for the
unit-$\ell_p$ ball MLE when $p \in (1, 2)$, $d \ge 4$, $\delta \in (0, 1)$, and
$\sigma \ge 16 \, \delta^{-1/q} d^{-1/p}$. -/
theorem estimatorRisk_mleProj_hardSparse_ge {d : ℕ} (hd : 4 ≤ d) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {σ : ℝ}
    (hσ : δ ^ (-(holderConjReal p)⁻¹) * 16 / (d : ℝ) ^ p⁻¹ ≤ σ) :
    let q := holderConjReal p
    let m := 4 * (d / 4)
    let lamLower := (σ * (m : ℝ) ^ q⁻¹ / 2) * (δ / 4) ^ q⁻¹
    let k := Nat.ceil (lamLower ^ (-(p / (2 - p))))
    let θStar := hardSparseWitness d k p
    let E : Set (EuclideanSpace ℝ (Fin d)) := {ξ | δ ≤ noiseTerm d q ξ}
    1 ≤ k ∧ k ≤ d / 4 ∧ θStar ∈ unitLpBall d (ENNReal.ofReal p) ∧
      ENNReal.ofReal (((stdGaussian (EuclideanSpace ℝ (Fin d))).real E * δ ^ q⁻¹ /
        (8 * Real.sqrt 32)) * min 1 (σ * (d : ℝ) ^ q⁻¹)) ≤
        estimatorRisk (mleProj (unitLpBall d (ENNReal.ofReal p))) θStar σ := by
  intro q m lamLower k θStar E
  set r := d / 4
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hq_pos : 0 < q := holderConjReal_pos hp1
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hlam_pos : 0 < lamLower := by dsimp [lamLower]; positivity
  have hlam_p_ge : 4 / (m : ℝ) ≤ lamLower ^ (p / (2 - p)) :=
    hardSparse_lamLower_pow_ge hd hp1 hp2 hδ0 hσ
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hlam_pos _)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_le_r : k ≤ r := by
    rw [Nat.ceil_le]
    have hinv : lamLower ^ (-(p / (2 - p))) ≤ (m : ℝ) / 4 := by
      rw [Real.rpow_neg hlam_pos.le, ← one_div]
      calc (1 : ℝ) / lamLower ^ (p / (2 - p)) ≤ 1 / (4 / (m : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hlam_p_ge
        _ = (m : ℝ) / 4 := by field_simp
    simpa [m, Nat.cast_mul, Nat.cast_ofNat] using hinv
  have hkd : k ≤ d := le_trans hk_le_r (by omega)
  have hmem : θStar ∈ unitLpBall d (ENNReal.ofReal p) :=
    hardSparseWitness_mem_unitLpBall hk1 hkd hp_pos
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := unitLpBall d (ENNReal.ofReal p)
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (measurable_noiseTerm d q)
  have hE_dep : ∀ ξ η : EuclideanSpace ℝ (Fin d), (∀ j ∈ halfBlock d, ξ j = η j) →
      (ξ ∈ E ↔ η ∈ E) := fun ξ η h ↦ by
    change δ ≤ noiseTerm d q ξ ↔ δ ≤ noiseTerm d q η
    rw [noiseTerm_eq_of_eqOn_halfBlock q h]
  let Kset : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k
  have hmeas_term : ∀ i : Fin d, Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) := fun i ↦
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      ((measurable_mleProj Θ).comp (measurable_const.add (measurable_const_smul σ)))).sub
        measurable_const).pow_const 2).ennreal_ofReal
  have hcoord_risk : ∀ i ∈ Kset,
      ENNReal.ofReal ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2)) ≤
        ∫⁻ ξ, ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) ∂μ := fun i hi ↦ by
    have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    have hi_not_half : i ∉ halfBlock d := by rw [mem_halfBlock_iff]; omega
    let Ei := E ∩ {ξ : EuclideanSpace ℝ (Fin d) | ξ i ≤ 0}
    calc ENNReal.ofReal ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2))
        = ENNReal.ofReal ((k : ℝ) ^ (-(2 / p)) / 4) * ENNReal.ofReal (μ.real Ei) := by
          rw [measureReal_stdGaussian_inter_coord_nonpos hE_meas hE_dep hi_not_half,
            ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in Ei, ENNReal.ofReal ((k : ℝ) ^ (-(2 / p)) / 4) ∂μ := by
          rw [setLIntegral_const, ofReal_measureReal (measure_ne_top μ Ei)]
      _ ≤ ∫⁻ ξ in Ei, ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) ∂μ :=
          setLIntegral_mono_ae (hmeas_term i).aemeasurable (ae_of_all _ fun ξ ⟨hξE, hξi⟩ ↦ by
            have hlam := hardSparse_lambdaStar_ge hd hp1 hp2 hδ0 hσ_pos hk_le_r hξE hlam_p_ge
            exact ENNReal.ofReal_le_ofReal (hardSparse_coord_sq_ge hk1 hp1 hp2 hlam_pos
              (Nat.le_ceil _) hσ_pos hlam hik hξi))
      _ ≤ ∫⁻ ξ, ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) ∂μ :=
          setLIntegral_le_lintegral Ei _
  have hrisk_k : ENNReal.ofReal ((k : ℝ) ^ (1 - 2 / p) * μ.real E / 8) ≤
      estimatorRisk (mleProj Θ) θStar σ := by
    have hsum_eq : (k : ℝ) * ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2)) =
        (k : ℝ) ^ (1 - 2 / p) * μ.real E / 8 := by
      have hk_pow : (k : ℝ) * (k : ℝ) ^ (-(2 / p)) = (k : ℝ) ^ (1 - 2 / p) := by
        conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1
      calc (k : ℝ) * ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2))
          = ((k : ℝ) * (k : ℝ) ^ (-(2 / p))) * μ.real E / 8 := by ring
        _ = (k : ℝ) ^ (1 - 2 / p) * μ.real E / 8 := by rw [hk_pow]
    rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ) θStar σ]
    calc ENNReal.ofReal ((k : ℝ) ^ (1 - 2 / p) * μ.real E / 8)
        = ENNReal.ofReal ((k : ℝ) * ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2))) := by
          rw [hsum_eq]
      _ = ∑ _i ∈ Kset, ENNReal.ofReal ((k : ℝ) ^ (-(2 / p)) / 4 * (μ.real E / 2)) := by
          rw [Finset.sum_const, card_filter_lt hkd, nsmul_eq_mul, ← ENNReal.ofReal_natCast k,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      _ ≤ ∑ i ∈ Kset, ∫⁻ ξ, ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) ∂μ :=
          Finset.sum_le_sum hcoord_risk
      _ = ∫⁻ ξ, ∑ i ∈ Kset, ENNReal.ofReal ((mleProj Θ (θStar + σ • ξ) i - θStar i) ^ 2) ∂μ :=
          (lintegral_finsetSum Kset fun i _ ↦ hmeas_term i).symm
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (‖mleProj Θ (θStar + σ • ξ) - θStar‖ ^ 2) ∂μ := by
          refine lintegral_mono fun ξ ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
            EuclideanSpace.real_norm_sq_eq]
          exact ENNReal.ofReal_le_ofReal (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  have hfinal_real : ((μ.real E * δ ^ q⁻¹ / (8 * Real.sqrt 32)) * min 1 (σ * (d : ℝ) ^ q⁻¹)) ≤
      (k : ℝ) ^ (1 - 2 / p) * μ.real E / 8 := by
    rw [show (μ.real E * δ ^ q⁻¹ / (8 * Real.sqrt 32)) * min 1 (σ * (d : ℝ) ^ q⁻¹) =
        ((1 / Real.sqrt 32 : ℝ) * δ ^ q⁻¹ * min 1 (σ * (d : ℝ) ^ q⁻¹)) * (μ.real E / 8) by ring,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hardSparse_k_rpow_ge hd hp1 hp2 hδ0 hδ1 hσ_pos)
      (div_nonneg measureReal_nonneg (by norm_num))
  exact ⟨hk1, hk_le_r, hmem, (ENNReal.ofReal_le_ofReal hfinal_real).trans hrisk_k⟩

/-! ### Proposition `prop:suboptimality-of-erm-hard` -/

/-- **Proposition `prop:suboptimality-of-erm-hard`** (extended to all $p \in (1, 2)$):
for $d \ge 4$, $p \in (1, 2)$, and $\sigma \ge d^{-1/p}$,
$$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \ge
\frac{3}{409600} \min\{1, \sigma d^{1/q}\}.$$ -/
theorem mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two {d : ℕ} (hd : 4 ≤ d) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) {σ : ℝ} (hσ : (d : ℝ) ^ (-p⁻¹) ≤ σ) :
    ENNReal.ofReal ((3 / 409600 : ℝ) * min 1 (σ * (d : ℝ) ^ (holderConjReal p)⁻¹)) ≤
      mleRisk (unitLpBall d (ENNReal.ofReal p)) σ := by
  set q := holderConjReal p
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hq2 : 2 < q := two_lt_holderConjReal hp1 hp2
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hinv_sum : p⁻¹ + q⁻¹ = 1 := inv_add_inv_holderConjReal (by linarith) hp1.ne'
  by_cases hhi : 151 / (d : ℝ) ^ p⁻¹ ≤ σ
  · let δ : ℝ := (1 / 2 : ℝ) * (3 / 20 : ℝ) ^ q
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := by
      have := Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 3 / 20) (by norm_num) hq_pos.le
      dsimp [δ]; linarith
    have hδq : δ ^ q⁻¹ = (2 : ℝ) ^ (-q⁻¹) * (3 / 20 : ℝ) := by
      dsimp [δ]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
        mul_inv_cancel₀ hq_pos.ne', Real.rpow_one, one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
    have h2q_le : (2 : ℝ) ^ q⁻¹ ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (by rw [one_div]; exact ((inv_lt_inv₀ hq_pos zero_lt_two).mpr hq2).le)
    have h2nq_ge : (Real.sqrt 2)⁻¹ ≤ (2 : ℝ) ^ (-q⁻¹) := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) h2q_le
    have h151 : δ ^ (-q⁻¹) * 16 ≤ 151 := by
      rw [Real.rpow_neg hδ0.le, hδq,
        show (2 ^ (-q⁻¹) * (3 / 20 : ℝ))⁻¹ * 16 = (320 / 3 : ℝ) * (2 : ℝ) ^ q⁻¹ by
          rw [mul_inv_rev, ← Real.rpow_neg zero_le_two, neg_neg]; ring]
      have hsq : 320 * Real.sqrt 2 ≤ 453 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 453),
          show 320 * Real.sqrt 2 = Real.sqrt (320 ^ 2 * 2) by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc (320 / 3 : ℝ) * (2 : ℝ) ^ q⁻¹ ≤ (320 / 3 : ℝ) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left h2q_le (by norm_num)
        _ ≤ 151 := by linarith
    obtain ⟨_, _, hmem, hrisk⟩ := estimatorRisk_mleProj_hardSparse_ge hd hp1 hp2 hδ0 hδ1
      ((div_le_div_of_nonneg_right h151 (Real.rpow_pos_of_pos hd_pos _).le).trans hhi)
    have hprob := noiseTerm_lower_prob hd hq_pos.le (t := 1 / 2) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) * (3 * (1 / 2 : ℝ) / 10) ^ q = δ by dsimp [δ]; norm_num] at hprob
    have hprob' : (1 / 320 : ℝ) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real {ξ | δ ≤ noiseTerm d q ξ} := by linarith
    have hconst : (3 / 409600 : ℝ) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real {ξ | δ ≤ noiseTerm d q ξ} * δ ^ q⁻¹ /
          (8 * Real.sqrt 32) := by
      have h32_64 : Real.sqrt 2 * Real.sqrt 32 = 8 := by
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 32 = 8 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hden : 0 < (Real.sqrt 2 : ℝ) * (8 * Real.sqrt 32) := by positivity
      calc (3 / 409600 : ℝ)
          = (1 / 320 : ℝ) * ((Real.sqrt 2)⁻¹ * (3 / 20 : ℝ)) / (8 * Real.sqrt 32) := by
            field_simp [hden.ne']; linarith [h32_64]
        _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real {ξ | δ ≤ noiseTerm d q ξ} *
              δ ^ q⁻¹ / (8 * Real.sqrt 32) := by rw [hδq]; gcongr
    have hmin_nn : 0 ≤ min 1 (σ * (d : ℝ) ^ q⁻¹) :=
      le_min zero_le_one (mul_nonneg (lt_of_lt_of_le (by positivity) hσ).le
        (Real.rpow_nonneg hd_pos.le _))
    rw [mleRisk_def, supRisk_def]
    exact ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst hmin_nn)).trans hrisk).trans
      (le_iSup₂ (f := fun θ (_ : θ ∈ unitLpBall d (ENNReal.ofReal p)) ↦
        estimatorRisk (mleProj (unitLpBall d (ENNReal.ofReal p))) θ σ) _ hmem)
  · push Not at hhi
    set σ₀ : ℝ := (d : ℝ) ^ (-p⁻¹)
    have hσ₀_pos : 0 < σ₀ := Real.rpow_pos_of_pos hd_pos _
    have hp_e0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hp_e2 : ENNReal.ofReal p < 2 := by
      rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp2
    have hΘ_cl : IsClosed (unitLpBall d (ENNReal.ofReal p)) := by
      rw [unitLpBall_def]; exact isClosed_lpBall d (ENNReal.ofReal p) 1
    have hΘ_conv : Convex ℝ (unitLpBall d (ENNReal.ofReal p)) := by
      rw [unitLpBall_def]
      exact convex_lpBall d (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1.le) 1
    have hmono := mleRisk_mono hΘ_cl hΘ_conv hσ₀_pos.le hσ
    have hmin_le := minimaxMSE_le_mleRisk (unitLpBall d (ENNReal.ofReal p)) σ₀
    have hlower := minimaxMSE_unitLpBall_lower (by omega : 1 ≤ d) hp_e0 hσ₀_pos
    have hlog_lt : 1 + Real.log (d : ℝ) < (d : ℝ) ^ (2 / p) := by
      have hlog_le := Real.log_le_sub_one_of_pos hd_pos
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hpow : (d : ℝ) < (d : ℝ) ^ (2 / p) := by
        conv_lhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hd1 ((one_lt_div hp_pos).mpr hp2)
      linarith
    have hσ₀_sq : σ₀ ^ 2 = (d : ℝ) ^ (-(2 / p)) := by
      dsimp [σ₀]
      rw [← Real.rpow_natCast ((d : ℝ) ^ (-p⁻¹)) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
      congr 1; ring
    have hhi_cond : σ₀ ^ 2 < (1 + Real.log (d : ℝ))⁻¹ := by
      have hlog_pos : 0 < 1 + Real.log (d : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d); linarith
      rw [hσ₀_sq, Real.rpow_neg hd_pos.le, inv_lt_inv₀ (Real.rpow_pos_of_pos hd_pos _) hlog_pos]
      exact hlog_lt
    have hctrl : controlFn d (ENNReal.ofReal p) σ₀ = (d : ℝ) ^ (1 - 2 / p) := by
      rw [controlFn_mid_noise hp_e2 (by rw [ENNReal.toReal_ofReal hp_pos.le, hσ₀_sq]) hhi_cond,
        ENNReal.toReal_ofReal hp_pos.le]
      have hσp : σ₀ ^ p = (d : ℝ)⁻¹ := by
        dsimp [σ₀]
        rw [← Real.rpow_mul hd_pos.le, neg_mul, inv_mul_cancel₀ hp_pos.ne', Real.rpow_neg_one]
      rw [show Real.log (Real.exp 1 * (d : ℝ) * σ₀ ^ p) = 1 by
          rw [mul_assoc, hσp, mul_inv_cancel₀ hd_pos.ne', mul_one, Real.log_exp],
        mul_one, hσ₀_sq, ← Real.rpow_mul hd_pos.le]
      congr 1; field_simp [hp_pos.ne']; ring
    have hcmp : (3 / 409600 : ℝ) * min 1 (σ * (d : ℝ) ^ q⁻¹) ≤
        (1 / 868 : ℝ) * controlFn d (ENNReal.ofReal p) σ₀ := by
      rw [hctrl, show (d : ℝ) ^ (1 - 2 / p) = σ₀ * (d : ℝ) ^ q⁻¹ by
        dsimp [σ₀]; rw [← Real.rpow_add hd_pos]; congr 1; rw [div_eq_mul_inv]; linarith]
      have hσ_lt : σ < 151 * σ₀ := by
        simpa only [σ₀, Real.rpow_neg hd_pos.le, div_eq_mul_inv] using hhi
      calc (3 / 409600 : ℝ) * min 1 (σ * (d : ℝ) ^ q⁻¹)
          ≤ (3 / 409600 : ℝ) * (σ * (d : ℝ) ^ q⁻¹) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (1 / 131068 : ℝ) * (σ * (d : ℝ) ^ q⁻¹) :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (mul_nonneg (hσ₀_pos.le.trans hσ) (Real.rpow_nonneg hd_pos.le _))
        _ ≤ (1 / 868 : ℝ) * (σ₀ * (d : ℝ) ^ q⁻¹) := by
            have h1 : σ ≤ 151 * σ₀ := hσ_lt.le
            have h2 : (1 / 131068 : ℝ) * (151 * σ₀) = (1 / 868 : ℝ) * σ₀ := by ring
            nlinarith [Real.rpow_nonneg hd_pos.le q⁻¹]
    exact (ENNReal.ofReal_le_ofReal hcmp).trans (hlower.trans (hmin_le.trans hmono))

/-- **Proposition `prop:suboptimality-of-erm-hard`**: for $d \ge 4$, $p \in [\underline{p}(d), 2)$,
and $\sigma \ge d^{-1/p}$:
$$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \ge
\frac{3}{409600} \min\{1, \sigma d^{1/q}\}.$$ -/
theorem mleRisk_unitLpBall_hard_lower {d : ℕ} (hd : 4 ≤ d) {p : ℝ}
    (hp_lo : lowerP d ≤ p) (hp_hi : p < 2) {σ : ℝ} (hσ : (d : ℝ) ^ (-p⁻¹) ≤ σ) :
    ENNReal.ofReal ((3 / 409600 : ℝ) * min 1 (σ * (d : ℝ) ^ (holderConjReal p)⁻¹)) ≤
      mleRisk (unitLpBall d (ENNReal.ofReal p)) σ :=
  mleRisk_unitLpBall_hard_lower_of_one_lt_lt_two hd
    (lt_of_lt_of_le (one_lt_lowerP (by omega)) hp_lo) hp_hi hσ

end

end Papers.arxiv_2506_10354
