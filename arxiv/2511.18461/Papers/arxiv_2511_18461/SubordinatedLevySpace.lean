module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2511_18461.RandomDynamicalSystem
public import Papers.arxiv_2511_18461.SubordinatedLevyMoments
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Subordinated Lévy Canonical Probability Space, Skew-Product Flows, and Sublinear Growth

Formalizes Section 2.3 and Lemma 3.1(i) (`\label{lem:3-2.1}`) of Wu and Shu (`arXiv:2511.18461v1`),
re-exporting `SubordinatedLevyMoments` for Section 1 normalization asymptotics, two-sided Wiener
increment shifts, and Brownian moment estimates:

- Coupled Poisson random measure `prmMeasure` with intensity `prmIntensity` on
  $\mathbb{R} \times (0, \infty)$, shift-invariant full-measure support `goodPRMSet`, time shift
  `prmTimeShift`, and coupled $(\alpha/2)$-stable subordinators `coupledSubordinator` with exact
  Laplace transform $\mathbb{E}[e^{-u S_t^\alpha}] = e^{-t u^{\alpha/2}}$ and $L^q$ uniform
  convergence $\mathbb{E}[\sup_{[-T, T]} |S_t^\alpha - t|^q] \to 0$ as $\alpha \to 2^-$.
- Canonical product space `LevySampleSpace` with `levyProbMeasure`, skew-product metric dynamical
  systems `levyShift` and `brownianShift`, subordinated Brownian motion `subordinatedBrownian`, and
  Lemma 3.1(i) (`levyTemperedSet`, `brownianTemperedSet`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Coupled Poisson Random Measure $(\alpha/2)$-Stable Subordinator -/

section CoupledSubordinator

/-- Unit Lebesgue intensity measure on $\mathbb{R} \times (0, \infty)$ driving the coupled family
of $(\alpha/2)$-stable subordinators. -/
noncomputable def prmIntensity : Measure (ℝ × ℝ) :=
  volume.prod (volume.restrict (Ioi (0 : ℝ)))

lemma prmIntensity_def :
    prmIntensity = volume.prod (volume.restrict (Ioi (0 : ℝ))) := by rfl

instance instSigmaFinitePrmIntensity : SigmaFinite prmIntensity := by
  rw [prmIntensity_def]; infer_instance

/-- Canonical Poisson random measure law on $\mathrm{Measure}(\mathbb{R} \times \mathbb{R})$ with
intensity `prmIntensity`. -/
noncomputable def prmMeasure : Measure (Measure (ℝ × ℝ)) :=
  prmIntensity.poissonLaw

lemma prmMeasure_def : prmMeasure = prmIntensity.poissonLaw := by rfl

instance instIsProbabilityMeasurePrmMeasure : IsProbabilityMeasure prmMeasure := by
  rw [prmMeasure_def]; infer_instance

/-- Decreasing jump-size profile $j_\alpha(y) = (\Gamma(1 - \alpha/2)\, y)^{-2/\alpha}$ on
$y > 0$ for $\alpha \in (0, 2)$, pushing Lebesgue measure on $(0, \infty)$ forward to the
unit-scale $(\alpha/2)$-stable Lévy measure $c(\alpha)\, x^{-1 - \alpha/2}\, dx$. -/
noncomputable def subordinatorJump (α y : ℝ) : ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < y then (Real.Gamma (1 - α / 2) * y) ^ (-2 / α) else 0

lemma subordinatorJump_def (α y : ℝ) :
    subordinatorJump α y =
      if 0 < α ∧ α < 2 ∧ 0 < y then (Real.Gamma (1 - α / 2) * y) ^ (-2 / α) else 0 := by rfl

lemma subordinatorJump_of_mem {α y : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hy : 0 < y) :
    subordinatorJump α y = (Real.Gamma (1 - α / 2) * y) ^ (-2 / α) := by
  rw [subordinatorJump_def, ite_eq_left ⟨hα0, hα2, hy⟩]

lemma subordinatorJump_nonneg (α y : ℝ) : 0 ≤ subordinatorJump α y := by
  rw [subordinatorJump_def]
  split_ifs with h
  · obtain ⟨h1, h2, hy⟩ := h
    have hg : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  · exact le_rfl

private lemma measurable_uncurry_subordinatorJump :
    Measurable (Function.uncurry subordinatorJump) := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases lt_or_ge a 0 with ha | ha
  · convert MeasurableSet.univ
    ext ⟨α, y⟩
    simp only [mem_preimage, Function.uncurry_apply_pair, mem_Ioi, mem_univ, iff_true]
    exact ha.trans_le (subordinatorJump_nonneg α y)
  · have hopen : IsOpen {p : ℝ × ℝ | a < subordinatorJump p.1 p.2} := by
      refine isOpen_iff_mem_nhds.mpr fun p (hp : a < subordinatorJump p.1 p.2) ↦ ?_
      have hpU : 0 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 := by
        by_contra hnot
        rw [subordinatorJump_def, ite_eq_right hnot] at hp
        linarith
      let f : ℝ × ℝ → ℝ := fun q ↦ (Real.Gamma (1 - q.1 / 2) * q.2) ^ (-2 / q.1)
      have hg_pos : 0 < Real.Gamma (1 - p.1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg_cont : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma (1 - q.1 / 2)) p :=
        (Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
          (continuousAt_const.sub (continuousAt_fst.div_const 2))
      have hf_cont : ContinuousAt f p :=
        ((hg_cont.mul continuousAt_snd).rpow
          (continuousAt_const.div continuousAt_fst hpU.1.ne')
          (Or.inl (mul_pos hg_pos hpU.2.2).ne'))
      have hfp : a < f p := by
        rwa [subordinatorJump_of_mem hpU.1 hpU.2.1 hpU.2.2] at hp
      have hU_nhds : (Ioo (0 : ℝ) 2 ×ˢ Ioi (0 : ℝ)) ∈ 𝓝 p :=
        (isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨⟨hpU.1, hpU.2.1⟩, hpU.2.2⟩
      filter_upwards [hU_nhds, hf_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfp)] with q hqU hqf
      rwa [subordinatorJump_of_mem hqU.1.1 hqU.1.2 hqU.2]
    exact hopen.measurableSet

private def prmRawBox (nm : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioc (-(nm.1 : ℝ) - 1) ((nm.1 : ℝ) + 1) ×ˢ Ioo (0 : ℝ) ((nm.2 : ℝ) + 2)

private def prmPiece (k : ℕ) : Set (ℝ × ℝ) :=
  disjointed (fun j ↦ prmRawBox (Nat.unpair j)) k

private lemma measurableSet_prmRawBox (nm : ℕ × ℕ) : MeasurableSet (prmRawBox nm) :=
  measurableSet_Ioc.prod measurableSet_Ioo

private lemma measurableSet_prmPiece (k : ℕ) : MeasurableSet (prmPiece k) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_prmRawBox _) k

private lemma iUnion_prmPiece : (⋃ k : ℕ, prmPiece k) = univ ×ˢ Ioi (0 : ℝ) := by
  dsimp only [prmPiece]
  rw [iUnion_disjointed]
  ext ⟨s, y⟩
  simp only [mem_iUnion, prmRawBox, mem_prod, mem_Ioc, mem_Ioo, mem_univ, mem_Ioi, true_and]
  constructor
  · rintro ⟨j, _, hy0, _⟩; exact hy0
  · intro hy0
    let N : ℕ := ⌈|s|⌉₊ + 1
    let M : ℕ := ⌈y⌉₊
    refine ⟨Nat.pair N M, ?_⟩
    rw [Nat.unpair_pair]
    have hs1 : -(N : ℝ) - 1 < s := by
      dsimp only [N]; push_cast; linarith [neg_abs_le s, Nat.le_ceil |s|]
    have hs2 : s ≤ (N : ℝ) + 1 := by
      dsimp only [N]; push_cast; linarith [le_abs_self s, Nat.le_ceil |s|]
    have hy2 : y < (M : ℝ) + 2 := by
      dsimp only [M]; linarith [Nat.le_ceil y]
    exact ⟨⟨hs1, hs2⟩, hy0, hy2⟩

/-- Shift-invariant measurable full-`prmMeasure` support of point configurations on
$\mathbb{R} \times (0, \infty)$ on which the uncompensated $(\alpha/2)$-stable subordinator
integrals are finite simultaneously for all $\alpha \in (1, 2)$ and all bounded intervals. -/
def goodPRMSet : Set (Measure (ℝ × ℝ)) :=
  {π | π (univ ×ˢ Iic (0 : ℝ)) = 0 ∧
    (∀ N M : ℕ, π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) ((M : ℝ) + 2)) < ∞) ∧
    (∀ N : ℕ, ∃ K : ℕ,
      π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) (((K : ℝ) + 1)⁻¹)) = 0) ∧
    (∀ N m : ℕ, ∫⁻ q in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ),
      ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π < ∞)}

lemma goodPRMSet_def :
    goodPRMSet =
      {π | π (univ ×ˢ Iic (0 : ℝ)) = 0 ∧
        (∀ N M : ℕ, π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) ((M : ℝ) + 2)) < ∞) ∧
        (∀ N : ℕ, ∃ K : ℕ,
          π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) (((K : ℝ) + 1)⁻¹)) = 0) ∧
        (∀ N m : ℕ, ∫⁻ q in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ),
          ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π < ∞)} := by rfl

theorem measurableSet_goodPRMSet : MeasurableSet goodPRMSet := by
  have hm_eval {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
      Measurable fun π : Measure (ℝ × ℝ) ↦ π A :=
    Measure.measurable_measure.mp measurable_id A hA
  have h1 : MeasurableSet {π : Measure (ℝ × ℝ) | π (univ ×ˢ Iic (0 : ℝ)) = 0} :=
    measurableSet_eq_fun (hm_eval (MeasurableSet.univ.prod measurableSet_Iic)) measurable_const
  have h2 : MeasurableSet {π : Measure (ℝ × ℝ) |
      ∀ N M : ℕ, π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) ((M : ℝ) + 2)) < ∞} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun M ↦
      measurableSet_lt (hm_eval (measurableSet_prmRawBox (N, M))) measurable_const
  have h3 : MeasurableSet {π : Measure (ℝ × ℝ) | ∀ N : ℕ, ∃ K : ℕ,
      π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) (((K : ℝ) + 1)⁻¹)) = 0} := by
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun K ↦
      measurableSet_eq_fun (hm_eval (measurableSet_Ioc.prod measurableSet_Ioo)) measurable_const
  have h4 : MeasurableSet {π : Measure (ℝ × ℝ) | ∀ N m : ℕ,
      ∫⁻ q in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ),
        ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π < ∞} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun m ↦ ?_
    let B : Set (ℝ × ℝ) := Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ)
    have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioi
    have hf : Measurable fun q : ℝ × ℝ ↦
        B.indicator (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹))))) q :=
      ((measurable_snd.pow_const _).ennreal_ofReal).indicator hB
    have heq : (fun π : Measure (ℝ × ℝ) ↦ ∫⁻ q in B,
        ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π) =
        fun π ↦ ∫⁻ q, B.indicator (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹))))) q ∂π :=
      funext fun π ↦ (lintegral_indicator hB _).symm
    rw [show {π : Measure (ℝ × ℝ) | ∫⁻ q in B,
        ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π < ∞} =
      {π | (fun π ↦ ∫⁻ q in B,
        ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π) π < ∞} from rfl, heq]
    exact measurableSet_lt (Measure.measurable_lintegral hf) measurable_const
  simpa only [goodPRMSet_def, ofPred_and] using h1.inter (h2.inter (h3.inter h4))

lemma prmIntensity_Ioc_prod {a b : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    prmIntensity (Ioc a b ×ˢ S) = ENNReal.ofReal (b - a) * volume (S ∩ Ioi (0 : ℝ)) := by
  rw [prmIntensity_def, Measure.prod_prod, Real.volume_Ioc, Measure.restrict_apply hS]

theorem ae_mem_goodPRMSet : ∀ᵐ π ∂prmMeasure, π ∈ goodPRMSet := by
  have hP := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw prmIntensity
  rw [prmMeasure_def, goodPRMSet_def]
  have h1 : ∀ᵐ π ∂prmIntensity.poissonLaw, π (univ ×ˢ Iic (0 : ℝ)) = 0 := by
    let S0 : Set (ℝ × ℝ) := univ ×ˢ Iic (0 : ℝ)
    have hS0 : MeasurableSet S0 := MeasurableSet.univ.prod measurableSet_Iic
    have h0 : prmIntensity S0 = 0 := by
      rw [prmIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
        show Iic (0 : ℝ) ∩ Ioi (0 : ℝ) = ∅ by ext x; simp, measure_empty, mul_zero]
    have hlt : ∫⁻ π, π S0 ∂prmIntensity.poissonLaw = 0 := by
      have heq := hP.lintegral_lintegral_eq
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS0)
      have h_ind (μ : Measure (ℝ × ℝ)) :
          (∫⁻ x, S0.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) = μ S0 := by
        rw [lintegral_indicator hS0, lintegral_const, one_mul, Measure.restrict_apply_univ]
      simp_rw [id_eq, h_ind] at heq
      exact heq.trans h0
    exact (lintegral_eq_zero_iff (Measure.measurable_measure.mp measurable_id _ hS0)).mp hlt
  have h2 : ∀ᵐ π ∂prmIntensity.poissonLaw, ∀ N M : ℕ, π (prmRawBox (N, M)) < ∞ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ by
      refine hP.ae_lt_top (measurableSet_prmRawBox (N, M)) ?_
      rw [prmRawBox, prmIntensity_Ioc_prod measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h3 : ∀ᵐ π ∂prmIntensity.poissonLaw, ∀ N : ℕ, ∃ K : ℕ,
      π (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) (((K : ℝ) + 1)⁻¹)) = 0 :=
    ae_all_iff.mpr fun N ↦ by
      let B (K : ℕ) : Set (ℝ × ℝ) :=
        Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioo (0 : ℝ) (((K : ℝ) + 1)⁻¹)
      have hB_anti : Antitone B := fun i j hij q hq ↦
        ⟨hq.1, hq.2.1, hq.2.2.trans_le
          (inv_anti₀ (Nat.cast_add_one_pos i) (by exact_mod_cast Nat.add_le_add_right hij 1))⟩
      have hB0 : prmIntensity (B 0) < ∞ := by
        rw [prmIntensity_Ioc_prod measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
          Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      filter_upwards [hP.ae_isIntegerValued,
        hP.ae_lt_top (measurableSet_Ioc.prod measurableSet_Ioo) hB0] with π hInt hfin0
      dsimp only [id_eq] at hInt hfin0
      have hInter : (⋂ K : ℕ, B K) = ∅ := by
        ext ⟨s, y⟩
        simp only [mem_iInter, mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (h 0).2.1
        exact not_lt_of_ge (h K).2.2.le (by simpa [one_div] using hK)
      have hten : Tendsto (π ∘ B) atTop (𝓝 0) := by
        have h0 := tendsto_measure_iInter_atTop
          (fun K ↦ (measurableSet_Ioc.prod measurableSet_Ioo).nullMeasurableSet)
          hB_anti ⟨0, hfin0.ne⟩
        rwa [hInter, measure_empty] at h0
      obtain ⟨K, hK⟩ := (hten.eventually (gt_mem_nhds zero_lt_one)).exists
      refine ⟨K, ?_⟩
      by_contra hne
      exact not_lt_of_ge (hInt.one_le_apply hne) hK
  have h4 : ∀ᵐ π ∂prmIntensity.poissonLaw, ∀ N m : ℕ,
      ∫⁻ q in Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ),
        ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹)))) ∂π < ∞ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun m ↦ by
      let B : Set (ℝ × ℝ) := Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ×ˢ Ioi (1 : ℝ)
      have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioi
      let p : ℝ := -2 / (2 - (((m : ℝ) + 2)⁻¹))
      have hp_lt : p < -1 := by
        dsimp only [p]
        have hm1 : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
        have hm2 : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hden : 0 < 2 - ((m : ℝ) + 2)⁻¹ := by linarith
        rw [div_lt_iff₀ hden]; linarith
      let g : ℝ × ℝ → ℝ≥0∞ := B.indicator (fun q ↦ ENNReal.ofReal (q.2 ^ p))
      have hg : Measurable g := ((measurable_snd.pow_const p).ennreal_ofReal).indicator hB
      have hlt : ∫⁻ π, ∫⁻ q, g q ∂π ∂prmIntensity.poissonLaw < ∞ := by
        have heq : (∫⁻ π, ∫⁻ q, g q ∂π ∂prmIntensity.poissonLaw) = ∫⁻ q, g q ∂prmIntensity := by
          simpa only [id_eq] using hP.lintegral_lintegral_eq hg
        rw [heq, lintegral_indicator hB, prmIntensity_def,
          setLIntegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ ↦
            ENNReal.ofReal (q.2 ^ p)).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        rw [Measure.restrict_restrict measurableSet_Ioi,
          show Ioi (1 : ℝ) ∩ Ioi 0 = Ioi 1 by ext y; simp]
        have hint : IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one
        have hy_lt : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (y ^ p) < ∞ := by
          refine (lintegral_mono_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_)).trans_lt hint.2
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) p)]
        exact ENNReal.mul_lt_top hy_lt ENNReal.ofReal_lt_top
      filter_upwards [ae_lt_top (Measure.measurable_lintegral hg) hlt.ne] with π hπ
      rwa [lintegral_indicator hB] at hπ
  filter_upwards [h1, h2, h3, h4] with π h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem prmMeasure_compl_goodPRMSet : prmMeasure goodPRMSetᶜ = 0 :=
  ae_iff.mp ae_mem_goodPRMSet

private def prmCoordShift (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - t, q.2)

private lemma measurable_prmCoordShift (t : ℝ) : Measurable (prmCoordShift t) :=
  (measurable_fst.sub_const t).prodMk measurable_snd

private lemma measurePreserving_prmCoordShift (t : ℝ) :
    MeasurePreserving (prmCoordShift t) prmIntensity prmIntensity := by
  rw [prmIntensity_def]
  exact (measurePreserving_sub_right volume t).prod (MeasurePreserving.id _)

private lemma mem_goodPRMSet_map_prmCoordShift {t : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : π ∈ goodPRMSet) :
    π.map (prmCoordShift t) ∈ goodPRMSet := by
  obtain ⟨h1, h2, h3, h4⟩ := hπ
  have hm := measurable_prmCoordShift t
  let L : ℕ := ⌈|t|⌉₊ + 1
  have hsub_Ioc (N : ℕ) : (fun x : ℝ ↦ x - t) ⁻¹' Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) ⊆
      Ioc (-((N + L : ℕ) : ℝ) - 1) (((N + L : ℕ) : ℝ) + 1) := fun x hx ↦ by
    dsimp only [L]; push_cast
    exact ⟨by linarith [hx.1, neg_abs_le t, le_abs_self t, Nat.le_ceil |t|],
      by linarith [hx.2, neg_abs_le t, le_abs_self t, Nat.le_ceil |t|]⟩
  refine ⟨?_, fun N M ↦ ?_, fun N ↦ ?_, fun N m ↦ ?_⟩
  · rw [Measure.map_apply hm (MeasurableSet.univ.prod measurableSet_Iic),
      show prmCoordShift t ⁻¹' (univ ×ˢ Iic (0 : ℝ)) = univ ×ˢ Iic 0 by
        ext ⟨s, y⟩; simp [prmCoordShift]]
    exact h1
  · rw [Measure.map_apply hm (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine (measure_mono ?_).trans_lt (h2 (N + L) M)
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hsub_Ioc N hs, hy⟩
  · obtain ⟨K, hK⟩ := h3 (N + L)
    refine ⟨K, le_antisymm ?_ zero_le⟩
    rw [Measure.map_apply hm (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine (measure_mono ?_).trans hK.le
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hsub_Ioc N hs, hy⟩
  · let B (R : ℕ) : Set (ℝ × ℝ) := Ioc (-(R : ℝ) - 1) ((R : ℝ) + 1) ×ˢ Ioi (1 : ℝ)
    have hB (R : ℕ) : MeasurableSet (B R) := measurableSet_Ioc.prod measurableSet_Ioi
    let f : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (q.2 ^ (-2 / (2 - (((m : ℝ) + 2)⁻¹))))
    have hf : Measurable f := (measurable_snd.pow_const _).ennreal_ofReal
    rw [← lintegral_indicator (hB N), lintegral_map (hf.indicator (hB N)) hm]
    refine (lintegral_mono fun q ↦ ?_).trans_lt
      (lintegral_indicator (hB (N + L)) f ▸ h4 (N + L) m)
    by_cases hq : prmCoordShift t q ∈ B N
    · have hq' : q ∈ B (N + L) := ⟨hsub_Ioc N hq.1, hq.2⟩
      rw [indicator_of_mem hq, indicator_of_mem hq']; exact le_rfl
    · rw [indicator_of_notMem hq]; exact zero_le

private lemma mem_goodPRMSet_map_prmCoordShift_iff (t : ℝ) (π : Measure (ℝ × ℝ)) :
    π.map (prmCoordShift t) ∈ goodPRMSet ↔ π ∈ goodPRMSet := by
  refine ⟨fun h ↦ ?_, mem_goodPRMSet_map_prmCoordShift⟩
  have hcomp : (π.map (prmCoordShift t)).map (prmCoordShift (-t)) = π := by
    rw [Measure.map_map (measurable_prmCoordShift (-t)) (measurable_prmCoordShift t),
      show prmCoordShift (-t) ∘ prmCoordShift t = id by ext ⟨s, y⟩ <;> simp [prmCoordShift],
      Measure.map_id]
  exact hcomp ▸ mem_goodPRMSet_map_prmCoordShift h

private lemma sum_restrict_prmPiece_of_mem_goodPRMSet {π : Measure (ℝ × ℝ)}
    (hπ : π ∈ goodPRMSet) :
    Measure.sum (fun k : ℕ ↦ π.restrict (prmPiece k)) = π := by
  have hdisj : Pairwise (Disjoint on prmPiece) := disjoint_disjointed _
  rw [← Measure.restrict_iUnion hdisj measurableSet_prmPiece, iUnion_prmPiece]
  ext S hS
  rw [Measure.restrict_apply hS]
  have hsub : S \ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ⊆ (univ : Set ℝ) ×ˢ Iic (0 : ℝ) :=
    fun ⟨_, y⟩ hq ↦ ⟨trivial, not_lt.mp fun hy ↦ hq.2 ⟨trivial, hy⟩⟩
  have hnull : π (S \ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))) = 0 := measure_mono_null hsub hπ.1
  have hu := measure_inter_add_sdiff (t := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) S
    (MeasurableSet.univ.prod measurableSet_Ioi) (μ := π)
  rw [hnull, add_zero] at hu
  exact hu

/-- Measurable two-sided time-translation flow on $\mathrm{Measure}(\mathbb{R} \times \mathbb{R})$
acting by $(s, y) \mapsto (s - t, y)$ on `goodPRMSet` and the identity off `goodPRMSet`. -/
noncomputable def prmTimeShift (t : ℝ) (π : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) := by
  classical
  exact if π ∈ goodPRMSet then π.map (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) else π

theorem prmTimeShift_eq_of_mem {t : ℝ} {π : Measure (ℝ × ℝ)} (hπ : π ∈ goodPRMSet) :
    prmTimeShift t π = π.map (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) := by
  classical
  change (if π ∈ goodPRMSet then π.map (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) else π) = _
  rw [ite_eq_left hπ]

theorem prmTimeShift_eq_of_notMem {t : ℝ} {π : Measure (ℝ × ℝ)} (hπ : π ∉ goodPRMSet) :
    prmTimeShift t π = π := by
  classical
  change (if π ∈ goodPRMSet then π.map (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) else π) = _
  rw [ite_eq_right hπ]

private lemma prmTimeShift_eq_ite (t : ℝ) (π : Measure (ℝ × ℝ))
    [Decidable (π ∈ goodPRMSet)] :
    prmTimeShift t π =
      if π ∈ goodPRMSet then π.map (prmCoordShift t) else π := by
  by_cases hπ : π ∈ goodPRMSet
  · rw [ite_eq_left hπ, prmTimeShift_eq_of_mem hπ]; rfl
  · rw [ite_eq_right hπ, prmTimeShift_eq_of_notMem hπ]

@[simp]
theorem prmTimeShift_zero (π : Measure (ℝ × ℝ)) : prmTimeShift 0 π = π := by
  classical
  rw [prmTimeShift_eq_ite]
  split_ifs with h
  · rw [show prmCoordShift 0 = id by ext ⟨s, y⟩ <;> simp [prmCoordShift], Measure.map_id]
  · rfl

theorem mem_goodPRMSet_prmTimeShift_iff (t : ℝ) (π : Measure (ℝ × ℝ)) :
    prmTimeShift t π ∈ goodPRMSet ↔ π ∈ goodPRMSet := by
  classical
  rw [prmTimeShift_eq_ite]
  split_ifs with h
  · exact mem_goodPRMSet_map_prmCoordShift_iff t π
  · rfl

theorem prmTimeShift_add (t s : ℝ) (π : Measure (ℝ × ℝ)) :
    prmTimeShift (t + s) π = prmTimeShift t (prmTimeShift s π) := by
  classical
  by_cases hπ : π ∈ goodPRMSet
  · have hs : prmTimeShift s π ∈ goodPRMSet := (mem_goodPRMSet_prmTimeShift_iff s π).mpr hπ
    rw [prmTimeShift_eq_ite (t + s) π, ite_eq_left hπ, prmTimeShift_eq_ite t, ite_eq_left hs,
      prmTimeShift_eq_ite s π, ite_eq_left hπ,
      Measure.map_map (measurable_prmCoordShift t) (measurable_prmCoordShift s)]
    congr 1; ext ⟨u, y⟩ <;> simp [prmCoordShift]; ring
  · rw [prmTimeShift_eq_ite (t + s) π, ite_eq_right hπ, prmTimeShift_eq_ite s π,
      ite_eq_right hπ, prmTimeShift_eq_ite t π, ite_eq_right hπ]

theorem measurable_uncurry_prmTimeShift : Measurable (Function.uncurry prmTimeShift) := by
  classical
  let pieceMeas (k : ℕ) (π : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
    if π (prmPiece k) < ∞ then π.restrict (prmPiece k) else 0
  have hpiece_meas (k : ℕ) : Measurable (pieceMeas k) := by
    have hm_rest : Measurable fun π : Measure (ℝ × ℝ) ↦ π.restrict (prmPiece k) :=
      Measure.measurable_measure.mpr fun s hs ↦ by
        simp_rw [Measure.restrict_apply hs]
        exact Measure.measurable_measure.mp measurable_id _ (hs.inter (measurableSet_prmPiece k))
    exact Measurable.ite
      (measurableSet_lt (Measure.measurable_measure.mp measurable_id _ (measurableSet_prmPiece k))
        measurable_const) hm_rest measurable_const
  have hpiece_fin (k : ℕ) (π : Measure (ℝ × ℝ)) : IsFiniteMeasure (pieceMeas k π) := by
    dsimp only [pieceMeas]; split_ifs with h
    · exact ⟨by rwa [Measure.restrict_apply_univ]⟩
    · infer_instance
  let pieceFin (k : ℕ) (π : Measure (ℝ × ℝ)) : FiniteMeasure (ℝ × ℝ) :=
    ⟨pieceMeas k π, hpiece_fin k π⟩
  have hfin_meas (k : ℕ) : Measurable (pieceFin k) := (hpiece_meas k).subtype_mk
  have hcoord_meas : Measurable (Function.uncurry prmCoordShift) :=
    ((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hmap_k (k : ℕ) : Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      (pieceMeas k p.2).map (prmCoordShift p.1) :=
    (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry hcoord_meas).comp
      ((hfin_meas k |>.comp measurable_snd).prodMk measurable_fst)
  have hsum_meas : Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      Measure.sum (fun k : ℕ ↦ (pieceMeas k p.2).map (prmCoordShift p.1)) :=
    Measure.measurable_sum.comp (Measurable.of_eval hmap_k)
  have heq : Function.uncurry prmTimeShift = fun p : ℝ × Measure (ℝ × ℝ) ↦
      if p.2 ∈ goodPRMSet then
        Measure.sum (fun k : ℕ ↦ (pieceMeas k p.2).map (prmCoordShift p.1))
      else p.2 := by
    ext ⟨t, π⟩
    simp only [Function.uncurry_apply_pair, prmTimeShift_eq_ite]
    split_ifs with hπ
    · have hfin_all (k : ℕ) : π (prmPiece k) < ∞ :=
        (measure_mono (disjointed_subset _ k)).trans_lt (hπ.2.1 _ _)
      have hp_eq (k : ℕ) : pieceMeas k π = π.restrict (prmPiece k) := ite_eq_left (hfin_all k)
      conv_lhs => rw [← sum_restrict_prmPiece_of_mem_goodPRMSet hπ]
      rw [Measure.map_sum (measurable_prmCoordShift t).aemeasurable]
      simp_rw [hp_eq]
    · rfl
  rw [heq]
  exact Measurable.ite (measurableSet_goodPRMSet.preimage measurable_snd) hsum_meas measurable_snd

/-- Each `prmTimeShift t` preserves `prmMeasure`. -/
theorem measurePreserving_prmTimeShift (t : ℝ) :
    MeasurePreserving (prmTimeShift t) prmMeasure prmMeasure := by
  classical
  have hm : Measurable (prmTimeShift t) :=
    measurable_uncurry_prmTimeShift.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hT := measurable_prmCoordShift t
  have hmap_m : Measurable (fun π : Measure (ℝ × ℝ) ↦ π.map (prmCoordShift t)) :=
    Measure.measurable_measure.mpr fun s hs ↦ by
      simp_rw [Measure.map_apply hT hs]
      exact Measure.measurable_measure.mp measurable_id _ (hT hs)
  have hP_map : TauCeti.Probability.IsPoissonRandomMeasure prmMeasure
      (fun π : Measure (ℝ × ℝ) ↦ π.map (prmCoordShift t)) prmIntensity := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hmap_m fun f hf ↦ ?_
    change prmMeasure.laplaceFunctional (fun ω ↦ (id ω).map (prmCoordShift t)) f = _
    rw [Measure.laplaceFunctional_map_measure prmMeasure id hT hf, prmMeasure_def,
      Measure.laplaceFunctional_poissonLaw prmIntensity (hf.comp hT)]
    congr 2
    have hemb : MeasurableEmbedding (prmCoordShift t) :=
      ((MeasurableEquiv.subRight t).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
    exact (measurePreserving_prmCoordShift t).lintegral_comp_emb hemb
      (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞))
  have hmap_eq : prmMeasure.map (fun π ↦ π.map (prmCoordShift t)) = prmMeasure := by
    rw [hP_map.map_eq_poissonLaw, prmMeasure_def]
  refine ⟨hm, (Measure.map_congr ?_).trans hmap_eq⟩
  filter_upwards [ae_mem_goodPRMSet] with π hπ
  rw [prmTimeShift_eq_ite, ite_eq_left hπ]

/-- Coupled two-sided $(\alpha/2)$-stable subordinator $S_t^\alpha(\pi)$ on `goodPRMSet` for
$\alpha \in (1, 2)$, defined by integrating `subordinatorJump α` over $(0, t] \times (0, \infty)$
for $t \ge 0$ and negatively over $(t, 0] \times (0, \infty)$ for $t < 0$. -/
noncomputable def coupledSubordinator (α t : ℝ) (π : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact if 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet then
    if 0 ≤ t then
      (∫⁻ q in Ioc 0 t ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal
    else
      -(∫⁻ q in Ioc t 0 ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal
  else 0

theorem coupledSubordinator_eq_nonneg {α t : ℝ} {π : Measure (ℝ × ℝ)}
    (hα1 : 1 < α) (hα2 : α < 2) (hπ : π ∈ goodPRMSet) (ht : 0 ≤ t) :
    coupledSubordinator α t π =
      (∫⁻ q in Ioc 0 t ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal := by
  classical
  change (if 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet then _ else _) = _
  rw [ite_eq_left ⟨hα1, hα2, hπ⟩, ite_eq_left ht]

theorem coupledSubordinator_eq_neg {α t : ℝ} {π : Measure (ℝ × ℝ)}
    (hα1 : 1 < α) (hα2 : α < 2) (hπ : π ∈ goodPRMSet) (ht : t < 0) :
    coupledSubordinator α t π =
      -(∫⁻ q in Ioc t 0 ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal := by
  classical
  change (if 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet then _ else _) = _
  rw [ite_eq_left ⟨hα1, hα2, hπ⟩, ite_eq_right (not_le.mpr ht)]

theorem coupledSubordinator_eq_zero_of_not {α t : ℝ} {π : Measure (ℝ × ℝ)}
    (h : ¬ (1 < α ∧ α < 2 ∧ π ∈ goodPRMSet)) :
    coupledSubordinator α t π = 0 := by
  classical
  change (if 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet then _ else _) = _
  rw [ite_eq_right h]

private lemma coupledSubordinator_eq_ite (α t : ℝ) (π : Measure (ℝ × ℝ))
    [Decidable (1 < α ∧ α < 2 ∧ π ∈ goodPRMSet)] :
    coupledSubordinator α t π =
      if 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet then
        if 0 ≤ t then
          (∫⁻ q in Ioc 0 t ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal
        else
          -(∫⁻ q in Ioc t 0 ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal
      else 0 := by
  by_cases h : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet
  · rw [ite_eq_left h]
    split_ifs with ht
    · exact coupledSubordinator_eq_nonneg h.1 h.2.1 h.2.2 ht
    · exact coupledSubordinator_eq_neg h.1 h.2.1 h.2.2 (lt_of_not_ge ht)
  · rw [ite_eq_right h, coupledSubordinator_eq_zero_of_not h]

@[simp]
theorem coupledSubordinator_zero (α : ℝ) (π : Measure (ℝ × ℝ)) :
    coupledSubordinator α 0 π = 0 := by
  classical
  simp [coupledSubordinator_eq_ite]

lemma measurable_subordinatorJump_right (α : ℝ) : Measurable (subordinatorJump α) :=
  measurable_uncurry_subordinatorJump.comp ((measurable_const (a := α)).prodMk measurable_id)

lemma setLIntegral_subordinatorJump_lt_top {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {π : Measure (ℝ × ℝ)} (hπ : π ∈ goodPRMSet) (a b : ℝ) :
    ∫⁻ q in Ioc a b ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π < ∞ := by
  let N : ℕ := ⌈max |a| |b|⌉₊
  have hsub_Ioc : Ioc a b ⊆ Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) := fun s hs ↦ by
    have haN : |a| ≤ (N : ℝ) := (le_max_left |a| |b|).trans (Nat.le_ceil _)
    have hbN : |b| ≤ (N : ℝ) := (le_max_right |a| |b|).trans (Nat.le_ceil _)
    exact ⟨by linarith [hs.1, neg_abs_le a], by linarith [hs.2, le_abs_self b]⟩
  let I_N : Set ℝ := Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1)
  have hsplit : Ioc a b ×ˢ Ioi (0 : ℝ) ⊆ (I_N ×ˢ Ioc (0 : ℝ) 1) ∪ (I_N ×ˢ Ioi (1 : ℝ)) := by
    rintro ⟨s, y⟩ ⟨hs, (hy : 0 < y)⟩
    rcases le_or_gt y 1 with hy1 | hy1
    · exact Or.inl ⟨hsub_Ioc hs, hy, hy1⟩
    · exact Or.inr ⟨hsub_Ioc hs, hy1⟩
  refine (lintegral_mono_set hsplit).trans_lt ?_
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · obtain ⟨K, hK⟩ := hπ.2.2.1 N
    let δ : ℝ := ((K : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hpart : I_N ×ˢ Ioc (0 : ℝ) 1 ⊆ (I_N ×ˢ Ioo 0 δ) ∪ (I_N ×ˢ Icc δ 1) := by
      rintro ⟨s, y⟩ ⟨hs, hy0, hy1⟩
      rcases lt_or_ge y δ with hlt | hge
      · exact Or.inl ⟨hs, hy0, hlt⟩
      · exact Or.inr ⟨hs, hge, hy1⟩
    refine (lintegral_mono_set hpart).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [setLIntegral_measure_zero _ _ hK]; exact ENNReal.zero_lt_top
    · have hg : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
      let M_bd : ℝ≥0∞ := ENNReal.ofReal ((Real.Gamma (1 - α / 2) * δ) ^ (-2 / α))
      have hle : ∀ q ∈ I_N ×ˢ Icc δ 1, ENNReal.ofReal (subordinatorJump α q.2) ≤ M_bd := by
        rintro ⟨s, y⟩ ⟨_, hyδ, _⟩
        have hy0 : 0 < y := hδ.trans_le hyδ
        rw [subordinatorJump_of_mem (by linarith) hα2 hy0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hα0 : 0 < α := by linarith
        rw [show (-2 : ℝ) / α = -(2 / α) by ring, Real.rpow_neg (mul_nonneg hg.le hy0.le),
          Real.rpow_neg (mul_nonneg hg.le hδ.le)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hyδ hg.le) (by positivity))
      have hsub_box : I_N ×ˢ Icc δ 1 ⊆ prmRawBox (N, 0) := by
        rintro ⟨s, y⟩ ⟨hs, hyδ, hy1⟩
        exact ⟨hs, hδ.trans_le hyδ, by dsimp [prmRawBox]; norm_num; linarith⟩
      have hfin : π (I_N ×ˢ Icc δ 1) < ∞ := (measure_mono hsub_box).trans_lt (hπ.2.1 N 0)
      exact (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Icc) hle).trans_lt
        (by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hα2)
    have hα_le : α ≤ 2 - (((m : ℝ) + 2)⁻¹) := by
      have h1 : (((m : ℝ) + 2)⁻¹) ≤ 1 / ((m : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (Nat.cast_add_one_pos m) (by linarith)
      linarith
    let α_m : ℝ := 2 - (((m : ℝ) + 2)⁻¹)
    have hαm_pos : 0 < α_m := by linarith
    have hg : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
    let c_α : ℝ≥0∞ := ENNReal.ofReal (Real.Gamma (1 - α / 2) ^ (-2 / α))
    have hle : ∀ q ∈ I_N ×ˢ Ioi (1 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ≤
        c_α * ENNReal.ofReal (q.2 ^ (-2 / α_m)) := by
      rintro ⟨s, y⟩ ⟨_, (hy1 : 1 < y)⟩
      rw [subordinatorJump_of_mem (by linarith) hα2 (by linarith),
        Real.mul_rpow hg.le (by linarith), ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
      refine Real.rpow_le_rpow_of_exponent_le hy1.le ?_
      have : 2 / α_m ≤ 2 / α := div_le_div_of_nonneg_left zero_le_two (by linarith) hα_le
      rw [neg_div, neg_div]; linarith
    refine (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ioi) hle).trans_lt ?_
    rw [lintegral_const_mul _ (measurable_snd.pow_const _).ennreal_ofReal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hπ.2.2.2 N m)

private lemma coupledSubordinator_sub_eq_toReal {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {π : Measure (ℝ × ℝ)} (hπ : π ∈ goodPRMSet) {a b : ℝ} (hab : a ≤ b) :
    coupledSubordinator α b π - coupledSubordinator α a π =
      (∫⁻ q in Ioc a b ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2) ∂π).toReal := by
  classical
  let ν : Measure (ℝ × ℝ) := π.withDensity (fun q ↦ ENNReal.ofReal (subordinatorJump α q.2))
  have hν_eq (u v : ℝ) : ∫⁻ q in Ioc u v ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal (subordinatorJump α q.2) ∂π = ν (Ioc u v ×ˢ Ioi (0 : ℝ)) :=
    (withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)).symm
  have hν_fin (u v : ℝ) : ν (Ioc u v ×ˢ Ioi (0 : ℝ)) ≠ ∞ :=
    (hν_eq u v ▸ setLIntegral_subordinatorJump_lt_top hα1 hα2 hπ u v).ne
  have hν_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
      ν (Ioc u w ×ˢ Ioi (0 : ℝ)) = ν (Ioc u v ×ˢ Ioi (0 : ℝ)) + ν (Ioc v w ×ˢ Ioi (0 : ℝ)) := by
    have hu : Ioc u w ×ˢ Ioi (0 : ℝ) =
        (Ioc u v ×ˢ Ioi (0 : ℝ)) ∪ (Ioc v w ×ˢ Ioi (0 : ℝ)) := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc huv hvw]
    have hdisj : Disjoint (Ioc u v ×ˢ Ioi (0 : ℝ)) (Ioc v w ×ˢ Ioi (0 : ℝ)) :=
      Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le le_rfl) _ _
    rw [hu, measure_union hdisj (measurableSet_Ioc.prod measurableSet_Ioi)]
  have hv : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet := ⟨hα1, hα2, hπ⟩
  rw [coupledSubordinator_eq_ite α b π, ite_eq_left hv,
    coupledSubordinator_eq_ite α a π, ite_eq_left hv]
  simp_rw [hν_eq]
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [ite_eq_left (ha0.trans hab), ite_eq_left ha0, hν_add ha0 hab,
      ENNReal.toReal_add (hν_fin 0 a) (hν_fin a b), add_sub_cancel_left]
  · rcases le_or_gt 0 b with hb0 | hb0
    · rw [ite_eq_left hb0, ite_eq_right (not_le.mpr ha0), sub_neg_eq_add, hν_add ha0.le hb0,
        ENNReal.toReal_add (hν_fin a 0) (hν_fin 0 b), add_comm]
    · rw [ite_eq_right (not_le.mpr hb0), ite_eq_right (not_le.mpr ha0), neg_sub_neg,
        hν_add hab hb0.le, ENNReal.toReal_add (hν_fin a b) (hν_fin b 0), add_sub_cancel_right]

/-- Sample-path monotonicity of `t ↦ coupledSubordinator α t π`. -/
theorem monotone_coupledSubordinator (α : ℝ) (π : Measure (ℝ × ℝ)) :
    Monotone (fun t ↦ coupledSubordinator α t π) := by
  classical
  intro a b hab
  dsimp only
  by_cases h : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet
  · rw [← sub_nonneg, coupledSubordinator_sub_eq_toReal h.1 h.2.1 h.2.2 hab]
    exact ENNReal.toReal_nonneg
  · rw [coupledSubordinator_eq_ite α a π, ite_eq_right h,
      coupledSubordinator_eq_ite α b π, ite_eq_right h]

/-- Every trajectory `t ↦ coupledSubordinator α t π` is càdlàg on $\mathbb{R}$. -/
theorem isCadlag_coupledSubordinator (α : ℝ) (π : Measure (ℝ × ℝ)) :
    IsCadlag (fun t ↦ coupledSubordinator α t π) := by
  classical
  by_cases h : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet
  · refine ⟨fun t ↦ ?_, fun x ↦ ⟨_, (monotone_coupledSubordinator α π).tendsto_nhdsLT x⟩⟩
    let ν : Measure (ℝ × ℝ) := π.withDensity (fun q ↦ ENNReal.ofReal (subordinatorJump α q.2))
    let E (n : ℕ) : Set (ℝ × ℝ) := Ioc t (t + ((n : ℝ) + 1)⁻¹) ×ˢ Ioi (0 : ℝ)
    have hE_anti : Antitone E := fun i j hij q hq ↦ by
      have hij' : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
        inv_anti₀ (Nat.cast_add_one_pos i) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
    have hE0 : ν (E 0) ≠ ∞ := by
      rw [withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)]
      exact (setLIntegral_subordinatorJump_lt_top h.1 h.2.1 h.2.2 _ _).ne
    have hInter : (⋂ n : ℕ, E n) = ∅ := by
      ext ⟨s, y⟩
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hall 0).1.1)
      have h1 : s - t ≤ ((n : ℝ) + 1)⁻¹ := by linarith [(hall n).1.2]
      exact not_lt_of_ge h1 (by simpa [one_div] using hn)
    have hinf : Tendsto (fun n : ℕ ↦ (ν (E n)).toReal) atTop (𝓝 0) := by
      have henn : Tendsto (ν ∘ E) atTop (𝓝 0) := by
        have h0 := tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_Ioc.prod measurableSet_Ioi).nullMeasurableSet) hE_anti ⟨0, hE0⟩
        rwa [hInter, measure_empty] at h0
      exact ENNReal.toReal_zero ▸
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp henn
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hinf ε hε)
    have hn_lt : (ν (E n)).toReal < ε := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hn n le_rfl
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨((n : ℝ) + 1)⁻¹, by positivity, fun s hs_ball (hts : t < s) ↦ ?_⟩
    have hsub : s ≤ t + ((n : ℝ) + 1)⁻¹ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hs_ball
      linarith
    have hmono := monotone_coupledSubordinator α π
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hts.le))]
    have hle : coupledSubordinator α s π - coupledSubordinator α t π ≤
        coupledSubordinator α (t + ((n : ℝ) + 1)⁻¹) π - coupledSubordinator α t π := by
      linarith [hmono hsub]
    have htn : t ≤ t + ((n : ℝ) + 1)⁻¹ :=
      le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
    rw [coupledSubordinator_sub_eq_toReal h.1 h.2.1 h.2.2 htn,
      ← withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)] at hle
    exact lt_of_le_of_lt hle hn_lt
  · have hconst : (fun t ↦ coupledSubordinator α t π) = fun _ ↦ 0 := by
      ext t; rw [coupledSubordinator_eq_ite α t π, ite_eq_right h]
    rw [hconst]; exact IsCadlag.const

/-- Joint measurability of `(α, t, π) ↦ coupledSubordinator α t π`. -/
theorem measurable_uncurry_coupledSubordinator :
    Measurable (fun p : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      coupledSubordinator p.1.1 p.1.2 p.2) := by
  classical
  let gPos : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ :=
    fun r ↦ if 0 < r.2.1.1 ∧ r.2.1.1 ≤ r.1.2 ∧ 0 < r.2.1.2 then
      ENNReal.ofReal (subordinatorJump r.1.1 r.2.1.2) else 0
  let gNeg : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ :=
    fun r ↦ if r.1.2 < r.2.1.1 ∧ r.2.1.1 ≤ 0 ∧ 0 < r.2.1.2 then
      ENNReal.ofReal (subordinatorJump r.1.1 r.2.1.2) else 0
  have hjmp : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      ENNReal.ofReal (subordinatorJump r.1.1 r.2.1.2) :=
    (measurable_uncurry_subordinatorJump.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))).ennreal_ofReal
  have hm_s : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ r.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hm_y : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ r.2.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hm_t : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ r.1.2 :=
    measurable_snd.comp measurable_fst
  have hgPos : Measurable gPos := Measurable.ite
    (by
      simp only [ofPred_and]
      exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm_s).inter
        ((measurableSet_le hm_s hm_t).inter
          (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm_y)))
    hjmp measurable_const
  have hgNeg : Measurable gNeg := Measurable.ite
    (by
      simp only [ofPred_and]
      exact (measurableSet_lt hm_t hm_s).inter
        ((measurableSet_le hm_s (measurable_const (a := (0 : ℝ)))).inter
          (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm_y)))
    hjmp measurable_const
  let sumG (g : (ℝ × ℝ) × (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞)
      (p : (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ∑' k : ℕ, {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (prmPiece k) < ∞}.indicator
      (fun q ↦ ∫⁻ x in prmPiece k, g (q.1, x, q.2) ∂q.2) p
  have hm_sumPos : Measurable (fun p ↦ (sumG gPos p).toReal) :=
    (Measurable.tsum fun k ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
      (measurableSet_prmPiece k) hgPos).ennreal_toReal
  have hm_sumNeg : Measurable (fun p ↦ -(sumG gNeg p).toReal) :=
    (Measurable.tsum fun k ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
      (measurableSet_prmPiece k) hgNeg).ennreal_toReal.neg
  have hm_α : Measurable fun p : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have hvalid : MeasurableSet {p : (ℝ × ℝ) × Measure (ℝ × ℝ) |
      1 < p.1.1 ∧ p.1.1 < 2 ∧ p.2 ∈ goodPRMSet} := by
    simp only [ofPred_and]
    exact (measurableSet_lt (measurable_const (a := (1 : ℝ))) hm_α).inter
      ((measurableSet_lt hm_α (measurable_const (a := (2 : ℝ)))).inter
        (measurableSet_goodPRMSet.preimage measurable_snd))
  have heq : (fun p : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦ coupledSubordinator p.1.1 p.1.2 p.2) =
      fun p ↦ if 1 < p.1.1 ∧ p.1.1 < 2 ∧ p.2 ∈ goodPRMSet then
        if 0 ≤ p.1.2 then (sumG gPos p).toReal else -(sumG gNeg p).toReal
      else 0 := by
    ext ⟨⟨α, t⟩, π⟩
    simp only [coupledSubordinator_eq_ite]
    split_ifs with hv ht
    · have hfin (k : ℕ) : π (prmPiece k) < ∞ :=
        (measure_mono (disjointed_subset _ k)).trans_lt (hv.2.2.2.1 _ _)
      have hsum_eq : sumG gPos ((α, t), π) = ∫⁻ x, gPos ((α, t), x, π) ∂π := by
        dsimp only [sumG]
        simp_rw [indicator_of_mem (show ((α, t), π) ∈ {q : (ℝ × ℝ) × Measure (ℝ × ℝ) |
          q.2 (prmPiece _) < ∞} from hfin _)]
        rw [← lintegral_sum_measure, sum_restrict_prmPiece_of_mem_goodPRMSet hv.2.2]
      rw [hsum_eq, ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
      congr 2; ext ⟨s, y⟩
      simp only [gPos, indicator_apply, mem_prod, mem_Ioc, mem_Ioi, and_assoc]
    · have hfin (k : ℕ) : π (prmPiece k) < ∞ :=
        (measure_mono (disjointed_subset _ k)).trans_lt (hv.2.2.2.1 _ _)
      have hsum_eq : sumG gNeg ((α, t), π) = ∫⁻ x, gNeg ((α, t), x, π) ∂π := by
        dsimp only [sumG]
        simp_rw [indicator_of_mem (show ((α, t), π) ∈ {q : (ℝ × ℝ) × Measure (ℝ × ℝ) |
          q.2 (prmPiece _) < ∞} from hfin _)]
        rw [← lintegral_sum_measure, sum_restrict_prmPiece_of_mem_goodPRMSet hv.2.2]
      rw [hsum_eq, ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
      congr 3; ext ⟨s, y⟩
      simp only [gNeg, indicator_apply, mem_prod, mem_Ioc, mem_Ioi, and_assoc]
    · rfl
  rw [heq]
  exact Measurable.ite hvalid
    (Measurable.ite
      (measurableSet_le (measurable_const (a := (0 : ℝ))) (measurable_snd.comp measurable_fst))
      hm_sumPos hm_sumNeg) measurable_const

/-- Shift cocycle identity for `coupledSubordinator` over `prmTimeShift`. -/
theorem coupledSubordinator_prmTimeShift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (t s : ℝ) (π : Measure (ℝ × ℝ)) :
    coupledSubordinator α s (prmTimeShift t π) =
      coupledSubordinator α (t + s) π - coupledSubordinator α t π := by
  classical
  by_cases hπ : π ∈ goodPRMSet
  · have htπ : prmTimeShift t π ∈ goodPRMSet := (mem_goodPRMSet_prmTimeShift_iff t π).mpr hπ
    have hvt : 1 < α ∧ α < 2 ∧ prmTimeShift t π ∈ goodPRMSet := ⟨hα1, hα2, htπ⟩
    have hmap_Ioc (a b : ℝ) :
        ∫⁻ q in Ioc a b ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (subordinatorJump α q.2)
          ∂(prmTimeShift t π) =
        ∫⁻ q in Ioc (t + a) (t + b) ×ˢ Ioi (0 : ℝ),
          ENNReal.ofReal (subordinatorJump α q.2) ∂π := by
      rw [prmTimeShift_eq_ite, ite_eq_left hπ]
      have hB1 : MeasurableSet (Ioc a b ×ˢ Ioi (0 : ℝ)) :=
        measurableSet_Ioc.prod measurableSet_Ioi
      have hB2 : MeasurableSet (Ioc (t + a) (t + b) ×ˢ Ioi (0 : ℝ)) :=
        measurableSet_Ioc.prod measurableSet_Ioi
      have hf : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (subordinatorJump α q.2) :=
        ((measurable_subordinatorJump_right α).comp measurable_snd).ennreal_ofReal
      rw [← lintegral_indicator hB1, lintegral_map (hf.indicator hB1) (measurable_prmCoordShift t),
        ← lintegral_indicator hB2]
      refine lintegral_congr fun ⟨u, y⟩ ↦ ?_
      simp only [indicator_apply, mem_prod, mem_Ioc, mem_Ioi, prmCoordShift]
      congr 1; exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [coupledSubordinator_sub_eq_toReal hα1 hα2 hπ (by linarith : t ≤ t + s),
        coupledSubordinator_eq_ite α s, ite_eq_left hvt, ite_eq_left hs0, hmap_Ioc 0 s, add_zero]
    · have hsub := coupledSubordinator_sub_eq_toReal hα1 hα2 hπ (by linarith : t + s ≤ t)
      rw [coupledSubordinator_eq_ite α s, ite_eq_left hvt, ite_eq_right (not_le.mpr hs0),
        hmap_Ioc s 0, add_zero]
      linarith
  · have htπ : prmTimeShift t π ∉ goodPRMSet := mt (mem_goodPRMSet_prmTimeShift_iff t π).mp hπ
    rw [coupledSubordinator_eq_ite α s, ite_eq_right (by tauto),
      coupledSubordinator_eq_ite α (t + s), ite_eq_right (by tauto),
      coupledSubordinator_eq_ite α t, ite_eq_right (by tauto), sub_zero]

private lemma lintegral_one_sub_exp_subordinatorJump {α u : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hu : 0 < u) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1 - Real.exp (-(u * subordinatorJump α y))) =
      ENNReal.ofReal (u ^ (α / 2)) := by
  let c : ℝ := Real.Gamma (1 - α / 2)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have h1sub (a : ℝ) (ha : 0 < a) :
      ENNReal.ofReal (1 - Real.exp (-a)) =
        ∫⁻ z in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) a).indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z))) z := by
    have hcont_exp : Continuous (fun x : ℝ ↦ Real.exp (-x)) := continuous_neg.rexp
    have hftc : ∫ z in (0 : ℝ)..a, Real.exp (-z) = 1 - Real.exp (-a) := by
      have hd : ∀ z ∈ uIcc (0 : ℝ) a, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-z)) z :=
        fun z _ ↦ by convert ((hasDerivAt_neg z).exp).neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_exp.intervalIntegrable 0 a)]
      simp; ring
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hind : ∫⁻ z in Ioi (0 : ℝ),
        (Ioo (0 : ℝ) a).indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z))) z =
        ∫⁻ z in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.exp (-z)) := by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
    rw [← hftc, ofReal_integral_eq_lintegral_ofReal
      (hcont_exp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hind]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 ∧ p.2 < u * (c * p.1) ^ (-2 / α) then
      ENNReal.ofReal (Real.exp (-p.2)) else 0
  have hK : Measurable K := by
    let V : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    let ψ : ℝ × ℝ → ℝ := fun p ↦ p.2 - u * (c * p.1) ^ (-2 / α)
    have hψ : ContinuousOn ψ V := fun p ⟨hp1, _⟩ ↦
      (continuousAt_snd.sub (continuousAt_const.mul
        ((continuousAt_const.mul continuousAt_fst).rpow continuousAt_const
          (Or.inl (mul_pos hc hp1).ne')))).continuousWithinAt
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < u * (c * p.1) ^ (-2 / α)} := by
      convert hψ.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_Ioi) (isOpen_Iio (a := (0 : ℝ)))
        using 1
      ext ⟨y, z⟩
      simp [V, ψ, and_assoc]
    exact Measurable.ite hopen.measurableSet
      ((continuous_neg.rexp.measurable.comp measurable_snd)).ennreal_ofReal
      measurable_const
  have hlhs : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1 - Real.exp (-(u * subordinatorJump α y))) =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), K (y, z) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have ha : 0 < u * (c * y) ^ (-2 / α) := by positivity
    rw [subordinatorJump_of_mem (by linarith) hα2 hy, show Real.Gamma (1 - α / 2) = c from rfl,
      h1sub _ ha]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    simp only [K, indicator_apply, mem_Ioo, hy, hz, true_and]
  rw [hlhs, ← lintegral_prod _ hK.aemeasurable, lintegral_prod_symm _ hK.aemeasurable]
  have hzu_pow {z : ℝ} (hz : 0 < z) :
      (z / u) ^ (-(α / 2)) = u ^ (α / 2) * z ^ (-α / 2) := by
    rw [Real.div_rpow hz.le hu.le, Real.rpow_neg hu.le, div_inv_eq_mul, mul_comm,
      show -(α / 2) = -α / 2 by ring]
  have hiff {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
      z < u * (c * y) ^ (-2 / α) ↔ y < c⁻¹ * u ^ (α / 2) * z ^ (-α / 2) := by
    rw [← div_lt_iff₀' hu]
    have hpos1 : 0 < z / u := div_pos hz hu
    have hpos2 : 0 < c * y := mul_pos hc hy
    constructor
    · intro hlt
      have hrp : ((c * y) ^ (-2 / α)) ^ (-(α / 2)) < (z / u) ^ (-(α / 2)) :=
        Real.rpow_lt_rpow_of_neg hpos1 hlt (by linarith)
      rw [← Real.rpow_mul hpos2.le,
        show (-2 / α) * -(α / 2) = 1 by field_simp [show α ≠ 0 by linarith],
        Real.rpow_one, hzu_pow hz] at hrp
      have hmul := mul_lt_mul_of_pos_left hrp (inv_pos.mpr hc)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← mul_assoc] at hmul
    · intro hlt
      have hcy : c * y < (z / u) ^ (-(α / 2)) := by
        rw [hzu_pow hz]
        have hmul := mul_lt_mul_of_pos_left hlt hc
        rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
      have hexp_neg : -2 / α < 0 := by
        have : 0 < 2 / α := by positivity
        rw [neg_div]; linarith
      have hrp := Real.rpow_lt_rpow_of_neg hpos2 hcy hexp_neg
      rwa [← Real.rpow_mul hpos1.le,
        show -(α / 2) * (-2 / α) = 1 by field_simp [show α ≠ 0 by linarith],
        Real.rpow_one] at hrp
  have dinner : ∀ z ∈ Ioi (0 : ℝ), (∫⁻ y in Ioi (0 : ℝ), K (y, z)) =
      ENNReal.ofReal (c⁻¹ * u ^ (α / 2)) *
        ENNReal.ofReal (Real.exp (-z) * z ^ ((1 - α / 2) - 1)) := by
    intro z (hz : 0 < z)
    let Bz : ℝ := c⁻¹ * u ^ (α / 2) * z ^ (-α / 2)
    have hBz : 0 < Bz := by positivity
    have hcongr : ∫⁻ y in Ioi (0 : ℝ), K (y, z) =
        ∫⁻ y in Ioi (0 : ℝ), (Ioo 0 Bz).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-z))) y := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      simp only [K, indicator_apply, mem_Ioo, hy, hz, true_and, hiff hy hz, Bz]
    rw [hcongr, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self,
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [Bz]
    rw [show (1 - α / 2) - 1 = -α / 2 by ring]; ring
  have hm_gam : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (-z) * z ^ (1 - α / 2 - 1))) :=
    ((continuous_neg.rexp.measurable.mul (measurable_id.pow_const _))).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi dinner, lintegral_const_mul _ hm_gam]
  have hgam_pos : 0 < 1 - α / 2 := by linarith
  have hgam_int : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * z ^ ((1 - α / 2) - 1)) =
      ENNReal.ofReal c := by
    dsimp only [c]
    rw [Real.Gamma_eq_integral hgam_pos, ofReal_integral_eq_lintegral_ofReal
      (Real.GammaIntegral_convergent hgam_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by positivity)]
  rw [hgam_int, ← ENNReal.ofReal_mul (by positivity), mul_right_comm, inv_mul_cancel₀ hc.ne',
    one_mul]

/-- Exact $(\alpha/2)$-stable subordinator Laplace transform
$\mathbb{E}[e^{-u S_t^\alpha}] = e^{-t u^{\alpha/2}}$ for $\alpha \in (1, 2)$, $t \ge 0$, and
$u \ge 0$. -/
theorem integral_exp_neg_coupledSubordinator {α t u : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∫ π : Measure (ℝ × ℝ), Real.exp (-u * coupledSubordinator α t π) ∂prmMeasure =
      Real.exp (-t * u ^ (α / 2)) := by
  classical
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [Real.zero_rpow (by linarith : α / 2 ≠ 0), probReal_univ]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [probReal_univ]
  have hm_sub : Measurable (coupledSubordinator α t) :=
    measurable_uncurry_coupledSubordinator.comp
      ((measurable_const (a := (α, t))).prodMk measurable_id)
  have hnn_sub (π : Measure (ℝ × ℝ)) : 0 ≤ coupledSubordinator α t π := by
    simpa only [coupledSubordinator_zero] using monotone_coupledSubordinator α π ht
  have hint : Integrable (fun π ↦ Real.exp (-u * coupledSubordinator α t π)) prmMeasure :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (hm_sub.const_mul (-u)))).aestronglyMeasurable
      1 (.of_forall fun π ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [hnn_sub π])
  have hm_jmp : Measurable (fun q : ℝ × ℝ ↦ subordinatorJump α q.2) :=
    (measurable_subordinatorJump_right α).comp measurable_snd
  let f : ℝ × ℝ → ℝ≥0∞ := (Ioc 0 t ×ˢ Ioi (0 : ℝ)).indicator
    (fun q ↦ ENNReal.ofReal (u * subordinatorJump α q.2))
  have hf : Measurable f :=
    ((hm_jmp.const_mul u).ennreal_ofReal).indicator (measurableSet_Ioc.prod measurableSet_Ioi)
  have hexpNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
      ((ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
    rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hx, ENNReal.ofReal]
  have hlhs : ENNReal.ofReal (∫ π, Real.exp (-u * coupledSubordinator α t π) ∂prmMeasure) =
      prmMeasure.laplaceFunctional id f := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
      Measure.laplaceFunctional_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_goodPRMSet] with π hπ
    dsimp only [id_eq]
    have hfin := setLIntegral_subordinatorJump_lt_top hα1 hα2 hπ 0 t
    have hv : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet := ⟨hα1, hα2, hπ⟩
    rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
      setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioi) (fun q _ ↦
        ENNReal.ofReal_mul hu_pos.le),
      lintegral_const_mul _ hm_jmp.ennreal_ofReal,
      coupledSubordinator_eq_ite, ite_eq_left hv, ite_eq_left ht_pos.le,
      ← ENNReal.ofReal_toReal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hu_pos.le, hexpNeg_ofReal (by positivity),
      neg_mul]
  have hrhs : prmMeasure.laplaceFunctional id f =
      ENNReal.ofReal (Real.exp (-t * u ^ (α / 2))) := by
    rw [prmMeasure_def, Measure.laplaceFunctional_poissonLaw prmIntensity hf]
    have hint_eq : (∫⁻ q, 1 - (ENNReal.expNeg (f q) : ℝ≥0∞) ∂prmIntensity) =
        ENNReal.ofReal (t * u ^ (α / 2)) := by
      have hcongr : (fun q ↦ 1 - (ENNReal.expNeg (f q) : ℝ≥0∞)) =
          (Ioc 0 t ×ˢ Ioi (0 : ℝ)).indicator
            (fun q ↦ ENNReal.ofReal (1 - Real.exp (-(u * subordinatorJump α q.2)))) := by
        ext q
        by_cases hq : q ∈ Ioc 0 t ×ˢ Ioi (0 : ℝ)
        · simp only [f, indicator_of_mem hq]
          rw [hexpNeg_ofReal (mul_nonneg hu_pos.le (subordinatorJump_nonneg _ _)),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
        · simp [f, indicator_of_notMem hq, ENNReal.expNeg_zero]
      have hm_1sub : Measurable (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (1 - Real.exp (-(u * subordinatorJump α q.2)))) := by fun_prop
      rw [hcongr, lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi), prmIntensity_def,
        setLIntegral_prod _ hm_1sub.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_self,
        lintegral_one_sub_exp_subordinatorJump hα1 hα2 hu_pos, mul_comm,
        ← ENNReal.ofReal_mul ht_pos.le]
    rw [hint_eq, hexpNeg_ofReal (by positivity), neg_mul]
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le), hlhs, hrhs,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

end CoupledSubordinator

end Papers.arxiv_2511_18461
