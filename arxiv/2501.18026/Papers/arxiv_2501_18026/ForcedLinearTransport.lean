module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.FlowSemigroup

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational

/-!
# Existence and Uniqueness for Forced Linear Transport (Proposition 2.3)

Formalizes Proposition 2.3 (`prop:existence solution forced eq`, Ackleh & Saintier
Proposition 5.1): existence and uniqueness of weak solutions to the forced linear transport
equation $\partial_t \mu_t + \mathrm{div}_x(v_t \mu_t) = \sigma_t$, $\mu_{t_0} = \nu$,
via the mild variation-of-constants formula and mollified backward flow duality, under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff Convolution

private theorem integral_boundedContinuous_sub {X : Type*} [MeasurableSpace X]
    (μ : FortetMourierMeasure X) {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    μ.integral f - μ.integral g = μ.integral (fun x ↦ f x - g x) := by
  obtain ⟨C, hC⟩ := hg_bdd
  rw [show (fun x ↦ f x - g x) = f + (-g) from rfl,
    μ.integral_add_right hf_meas hf_bdd hg_meas.neg ⟨C, fun x ↦ by simpa using hC x⟩,
    show (-g) = (fun x ↦ -g x) from rfl, μ.integral_neg_right, sub_eq_add_neg]

/-! ## Section 4: Existence and Uniqueness for Forced Linear Transport (Proposition 2.3) -/

/-- Pairing `measureBochnerIntegral ν h` with a bounded uniformly continuous function `g : X →ᵇ ℝ`
commutes with Bochner integration over `ν`. -/
theorem measureBochnerIntegral_integral_of_uniformContinuous {X S' : Type*}
    [MetricSpace X] [CompleteSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν]
    {h : S' → FortetMourierMeasure X}
    (hh_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (h s')) ν)
    (hh_int : Integrable (fun s' ↦ (h s').tvNorm) ν)
    (g : X →ᵇ ℝ) (hg : UniformContinuous g) :
    (measureBochnerIntegral ν h).integral g = ∫ s', (h s').integral g ∂ν := by
  choose f hf_diff hf_bd using fun n : ℕ ↦
    BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous g hg
      (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  have htend_mu : ∀ μ : FortetMourierMeasure X,
      Tendsto (fun n : ℕ ↦ μ.integral (f n)) atTop (𝓝 (μ.integral g)) := fun μ ↦ by
    have htv1 : 0 < μ.tvNorm + 1 := add_pos_of_nonneg_of_pos μ.tvNorm_nonneg zero_lt_one
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε htv1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff : μ.integral (f n) - μ.integral g = -μ.integral (fun x ↦ g x - f n x) := by
      rw [← integral_boundedContinuous_sub μ g.continuous.measurable ⟨‖g‖, g.norm_coe_le_norm⟩
        (f n).continuous.measurable ⟨‖g‖, hf_bd n⟩]; ring
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) < ε / (μ.tvNorm + 1) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    rw [Real.dist_eq, hdiff, abs_neg]
    exact ((μ.abs_integral_le_tvNorm_mul (by positivity) fun x ↦ (hf_diff n x).le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans_lt
      ((mul_lt_mul_of_pos_left h1n htv1).trans_eq (mul_div_cancel₀ ε htv1.ne'))
  have htend_rhs : Tendsto (fun n : ℕ ↦ ∫ s', (h s').integral (f n) ∂ν) atTop
      (𝓝 (∫ s', (h s').integral g ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun s' ↦ (h s').tvNorm * ‖g‖)
      (fun n ↦ (integrable_integral_boundedLipschitz ν hh_meas hh_int (f n)).aestronglyMeasurable)
      (hh_int.mul_const ‖g‖) (fun n ↦ Eventually.of_forall fun s' ↦ by
        rw [Real.norm_eq_abs]; exact (h s').abs_integral_le_tvNorm_mul (norm_nonneg g) (hf_bd n))
      (Eventually.of_forall fun s' ↦ htend_mu (h s'))
  exact tendsto_nhds_unique (htend_mu (measureBochnerIntegral ν h))
    (htend_rhs.congr fun n ↦ (measureBochnerIntegral_evalBL ν hh_meas hh_int (f n)).symm)

private def weakTransportOp {d : ℕ} (k : DomainKind)
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (φ : ℝ → DomainType d k → ℝ)
    (s : ℝ) (x : DomainType d k) : ℝ :=
  deriv (fun u ↦ φ u x) s +
    (fderiv ℝ (fun y ↦ φ s (domainMk d k y)) (domainLift d k x)) (v s.toNNReal x)

private theorem isQuotientMap_prod_domainMk (d : ℕ) (k : DomainKind) :
    IsQuotientMap (Prod.map (id : ℝ → ℝ) (domainMk d k)) := by
  cases k with
  | euclidean => exact IsQuotientMap.id
  | torus =>
    exact (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

private theorem continuous_isWeakTransportTestFun {d : ℕ} {k : DomainKind} {t₀ T : ℝ}
    {φ : ℝ → DomainType d k → ℝ} (hφ : IsWeakTransportTestFun k t₀ T φ) :
    Continuous (Function.uncurry φ) := by
  rw [(isQuotientMap_prod_domainMk d k).continuous_iff]; exact hφ.1.continuous

private theorem weakTransportOp_domainMk {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} {t₀ T : ℝ}
    {φ : ℝ → DomainType d k → ℝ} (hφ : IsWeakTransportTestFun k t₀ T φ)
    (s : ℝ) (y : EuclideanDomain d) :
    weakTransportOp k v φ s (domainMk d k y) =
      fderiv ℝ (fun p : ℝ × EuclideanDomain d ↦ φ p.1 (domainMk d k p.2)) (s, y)
        (1, v s.toNNReal (domainMk d k y)) := by
  let φt : ℝ × EuclideanDomain d → ℝ := fun p ↦ φ p.1 (domainMk d k p.2)
  have hdiff : ∀ p, DifferentiableAt ℝ φt p := fun p ↦ hφ.1.differentiable one_ne_zero p
  have hshift : fderiv ℝ φt (s, domainLift d k (domainMk d k y)) = fderiv ℝ φt (s, y) := by
    cases k with
    | euclidean => rfl
    | torus =>
      let z : EuclideanDomain d := domainLift d .torus (FlatTorus.mk y) - y
      have hcomp : φt ∘ (fun p : ℝ × EuclideanDomain d ↦ (p.1, p.2 + z)) = φt := by
        ext ⟨τ, u⟩; change φ τ (FlatTorus.mk (u + z)) = φ τ (FlatTorus.mk u)
        rw [congrArg (φ τ) (FlatTorus.mk_eq_mk_iff.mpr (by
          rw [add_sub_cancel_left]; exact domainLift_sub_mem_integerLattice y))]
      have htrans : HasFDerivAt (fun p : ℝ × EuclideanDomain d ↦ (p.1, p.2 + z))
          (ContinuousLinearMap.id ℝ (ℝ × EuclideanDomain d)) (s, y) :=
        ((hasFDerivAt_id (s, y)).add_const ((0 : ℝ), z)).congr_of_eventuallyEq
          (Eventually.of_forall fun p ↦ Prod.ext (add_zero p.1).symm rfl)
      have hfd := (hdiff (s, y + z)).hasFDerivAt.comp (s, y) htrans
      rw [ContinuousLinearMap.comp_id, hcomp] at hfd
      change fderiv ℝ φt (s, domainLift d .torus (FlatTorus.mk y)) = fderiv ℝ φt (s, y)
      rw [show domainLift d .torus (FlatTorus.mk y) = y + z by dsimp only [z]; abel, hfd.fderiv]
  have ht : deriv (fun u ↦ φ u (domainMk d k y)) s = fderiv ℝ φt (s, y) (1, 0) := by
    simpa only [Function.comp_def] using ((hdiff (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).deriv
  have hx : (fderiv ℝ (fun z ↦ φ s (domainMk d k z))
        (domainLift d k (domainMk d k y))) (v s.toNNReal (domainMk d k y)) =
      fderiv ℝ φt (s, y) (0, v s.toNNReal (domainMk d k y)) := by
    have hd : HasFDerivAt (fun z ↦ φ s (domainMk d k z))
        ((fderiv ℝ φt (s, domainLift d k (domainMk d k y))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanDomain d)))
        (domainLift d k (domainMk d k y)) :=
      (hdiff (s, domainLift d k (domainMk d k y))).hasFDerivAt.comp _
        ((hasFDerivAt_const s _).prodMk (hasFDerivAt_id _))
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hshift]
  rw [weakTransportOp, ht, hx, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem continuous_weakTransportOp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ T : ℝ} {φ : ℝ → DomainType d k → ℝ} (hφ : IsWeakTransportTestFun k t₀ T φ) :
    Continuous (Function.uncurry (weakTransportOp k v φ)) := by
  rw [(isQuotientMap_prod_domainMk d k).continuous_iff,
    show Function.uncurry (weakTransportOp k v φ) ∘ Prod.map (id : ℝ → ℝ) (domainMk d k) =
      fun p : ℝ × EuclideanDomain d ↦
        fderiv ℝ (fun q : ℝ × EuclideanDomain d ↦ φ q.1 (domainMk d k q.2)) p
          (1, v p.1.toNNReal (domainMk d k p.2)) by
      ext ⟨s, y⟩; exact weakTransportOp_domainMk hφ s y]
  exact (hφ.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk (hv.1.comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk
      ((continuous_domainMk d k).comp continuous_snd))))

private theorem weakTransportOp_eq_zero_of_notMem {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) {t₀ T : ℝ} (ht₀T : t₀ < T)
    {φ : ℝ → DomainType d k → ℝ} (hφ : IsWeakTransportTestFun k t₀ T φ)
    {K : Set (DomainType d k)} (hK : IsCompact K)
    (hsupp : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, φ s x = 0)
    {s : ℝ} (hs : s ∈ Set.Icc t₀ T) {x : DomainType d k} (hx : x ∉ K) :
    weakTransportOp k v φ s x = 0 := by
  have hderiv0 : deriv (fun u ↦ φ u x) s = 0 := by
    have hdiff : DifferentiableAt ℝ (fun u ↦ φ u x) s := by
      convert (hφ.1.differentiable one_ne_zero (s, domainLift d k x)).comp s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (domainLift d k x))).differentiableAt
        using 1
      ext u; simp [domainMk_domainLift]
    exact (uniqueDiffOn_Icc ht₀T s hs).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const s (Set.Icc t₀ T) (0 : ℝ)).congr
        (fun u hu ↦ hsupp u hu x hx) (hsupp s hs x hx))
  have hfderiv0 : fderiv ℝ (fun y ↦ φ s (domainMk d k y)) (domainLift d k x) = 0 := by
    have hev : (fun y ↦ φ s (domainMk d k y)) =ᶠ[𝓝 (domainLift d k x)] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem ((hK.isClosed.isOpen_compl.preimage
        (continuous_domainMk d k)).mem_nhds (by simpa [domainMk_domainLift] using hx))
        fun y hy ↦ hsupp s hs _ hy
    rw [hev.fderiv_eq, fderiv_const_apply]
  rw [weakTransportOp, hderiv0, hfderiv0, zero_apply, add_zero]

private theorem hasDerivAt_comp_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ T : ℝ} {φ : ℝ → DomainType d k → ℝ} (hφ : IsWeakTransportTestFun k t₀ T φ)
    (s u : ℝ) (x : DomainType d k) :
    HasDerivAt (fun τ ↦ φ τ (velocityFlow v hv s τ x))
      (weakTransportOp k v φ u (velocityFlow v hv s u x)) u := by
  have hcomp := (hφ.1.differentiable one_ne_zero
    (u, velocityLiftFlow v hv s u (domainLift d k x))).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_velocityLiftFlow hv s u (domainLift d k x)))
  rw [show (fun p : ℝ × EuclideanDomain d ↦ φ p.1 (domainMk d k p.2)) ∘
      (fun τ ↦ (τ, velocityLiftFlow v hv s τ (domainLift d k x))) =
      fun τ ↦ φ τ (velocityFlow v hv s τ x) from funext fun τ ↦ by
    dsimp [Function.comp_def]
    rw [domainMk_velocityLiftFlow hv s τ (domainLift d k x), domainMk_domainLift]] at hcomp
  refine hcomp.congr_deriv ?_
  have hmk : domainMk d k (velocityLiftFlow v hv s u (domainLift d k x)) =
      velocityFlow v hv s u x := by
    rw [domainMk_velocityLiftFlow hv s u (domainLift d k x), domainMk_domainLift]
  rw [velocityLift_apply, hmk, ← hmk, ← weakTransportOp_domainMk (v := v) hφ u]

private theorem isCompact_univ_domainType_torus (d : ℕ) :
    IsCompact (Set.univ : Set (DomainType d .torus)) := by
  let K : Set (EuclideanDomain d) :=
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ) ⁻¹' (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [← show domainMk d .torus '' K = Set.univ from by
    ext y; simp only [mem_image, mem_univ, iff_true]
    refine ⟨domainLift d .torus y, fun i _ ↦ ?_, domainMk_domainLift .torus y⟩
    have hy := domainLift_mem_torusUnitCube y; rw [torusUnitCube_def] at hy
    exact Ico_subset_Icc_self (hy i trivial)]
  exact hK.image (continuous_domainMk d .torus)

private theorem isCompact_closedBall_domainType_euclidean (d : ℕ) (R : ℝ) :
    IsCompact (closedBall (0 : DomainType d .euclidean) R) := by
  change IsCompact (closedBall (0 : EuclideanDomain d) R); exact isCompact_closedBall _ R

private theorem dist_domainMk_euclidean {d : ℕ} (x y : EuclideanDomain d) :
    dist (domainMk d .euclidean x) (domainMk d .euclidean y) = dist x y := by
  change dist x y = dist x y; rfl

private theorem uniformContinuousOn_of_isCompact_support {d : ℕ} {k : DomainKind}
    {a b : ℝ} {K : Set (DomainType d k)} (hK : IsCompact K)
    {F : ℝ → DomainType d k → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, F s x = 0) :
    UniformContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.univ) := by
  cases k with
  | torus => exact (isCompact_Icc.prod
      (isCompact_univ_domainType_torus d)).uniformContinuousOn_of_continuous hF_cont.continuousOn
  | euclidean =>
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : DomainType d .euclidean)
    let R : ℝ := max R₀ 0
    have huc := ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_closedBall_domainType_euclidean d (R + 1))).uniformContinuousOn_of_continuous
        hF_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc ⊢; intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun p hp q hq hpq ↦ ?_⟩
    have hpq_δ : dist p q < δ := hpq.trans_le (min_le_left _ _)
    have hpq_1 : dist p.2 q.2 < 1 :=
      (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_lt (hpq.trans_le (min_le_right _ _))
    have hsub : K ⊆ closedBall (0 : DomainType d .euclidean) R := fun x hx ↦
      mem_closedBall.mpr ((mem_closedBall.mp (hR₀ hx)).trans (le_max_left _ _))
    by_cases hpR : p.2 ∈ closedBall (0 : DomainType d .euclidean) R
    · exact hδ_uc p ⟨hp.1, mem_closedBall.mpr (by linarith [mem_closedBall.mp hpR])⟩ q
        ⟨hq.1, mem_closedBall.mpr ((dist_triangle q.2 p.2 0).trans (by
          rw [dist_comm q.2 p.2]; linarith [mem_closedBall.mp hpR]))⟩ hpq_δ
    · by_cases hqR : q.2 ∈ closedBall (0 : DomainType d .euclidean) R
      · exact hδ_uc p ⟨hp.1, mem_closedBall.mpr ((dist_triangle p.2 q.2 0).trans (by
          linarith [mem_closedBall.mp hqR]))⟩ q
          ⟨hq.1, mem_closedBall.mpr (by linarith [mem_closedBall.mp hqR])⟩ hpq_δ
      · simpa [Function.uncurry_def, hF_supp p.1 hp.1 p.2 (fun h ↦ hpR (hsub h)),
          hF_supp q.1 hq.1 q.2 (fun h ↦ hqR (hsub h))] using hε

private theorem bdd_of_isCompact_support {d : ℕ} {k : DomainKind}
    {a b : ℝ} (hab : a ≤ b) {K : Set (DomainType d k)} (hK : IsCompact K)
    {F : ℝ → DomainType d k → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, F s x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc a b, ∀ x, |F s x| ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact ⟨0, le_rfl, fun s hs x ↦ by simp [hF_supp s hs x (notMem_empty _)]⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(a, k₀), left_mem_Icc.mpr hab, hk₀⟩ hF_cont.abs.continuousOn
  refine ⟨|F p₀.1 p₀.2|, abs_nonneg _, fun s hs x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hp₀ (Set.mk_mem_prod hs hx)
  · simp [hF_supp s hs x hx, abs_nonneg]

private theorem uniformContinuous_slice_of_isCompact_support {d : ℕ} {k : DomainKind}
    {a b : ℝ} {K : Set (DomainType d k)} (hK : IsCompact K)
    {F : ℝ → DomainType d k → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, F s x = 0) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    UniformContinuous (F s) := by
  rw [Metric.uniformContinuous_iff]; intro η hη
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_of_isCompact_support hK hF_cont hF_supp) η hη
  exact ⟨δ, hδ, fun {x y} hxy ↦ hδ_uc (s, x) ⟨hs, trivial⟩ (s, y) ⟨hs, trivial⟩
    (by simpa [Prod.dist_eq] using hxy)⟩

private theorem continuousOn_integral_of_isCompact_support {d : ℕ} {k : DomainKind}
    {a b : ℝ} (hab : a ≤ b) {K : Set (DomainType d k)} (hK : IsCompact K)
    {F : ℝ → DomainType d k → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, F s x = 0)
    {α : Type*} [TopologicalSpace α] {A : Set α}
    {μ : α → FortetMourierMeasure (DomainType d k)} {τ : α → ℝ} {R : ℝ}
    (hμ_cont : ContinuousOn μ A) (hτ_cont : ContinuousOn τ A)
    (hτ_mem : ∀ z ∈ A, τ z ∈ Set.Icc a b) (hμ_tv : ∀ z ∈ A, (μ z).tvNorm ≤ R) :
    ContinuousOn (fun z ↦ (μ z).integral (F (τ z))) A := by
  obtain ⟨B, _, hB⟩ := bdd_of_isCompact_support hab hK hF_cont hF_supp
  have huc := uniformContinuousOn_of_isCompact_support hK hF_cont hF_supp
  intro z₀ hz₀; rw [ContinuousWithinAt, Filter.tendsto_def]; intro s hs
  obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hs
  let R' : ℝ := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hR_lt : R < R' := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let f₀ : DomainType d k →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (F (τ z₀))
    (hF_cont.comp (continuous_const.prodMk continuous_id)) B fun x ↦ hB _ (hτ_mem z₀ hz₀) x
  let r_g : ℝ := ε / (8 * R'); have hr_g : 0 < r_g := by positivity
  obtain ⟨g, hg_diff, hg_bd⟩ := BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous f₀
    (uniformContinuous_slice_of_isCompact_support hK hF_cont hF_supp (hτ_mem z₀ hz₀)) hr_g
  obtain ⟨δ_F, hδ_F, hF_ball⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * R')) (by positivity)
  let r_mu : ℝ := (ε / 4) / (‖g‖ + 1); have hr_mu : 0 < r_mu := by positivity
  filter_upwards [(hτ_cont z₀ hz₀).preimage_mem_nhdsWithin (ball_mem_nhds (τ z₀) hδ_F),
    (hμ_cont z₀ hz₀).preimage_mem_nhdsWithin (ball_mem_nhds (μ z₀) hr_mu),
    self_mem_nhdsWithin] with z htz hμz hzA
  refine hε_ball ?_; rw [Metric.mem_ball, Real.dist_eq]
  have hf_meas : ∀ r ∈ Set.Icc a b, Measurable (F r) := fun _ _ ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hsplit : (μ z).integral (F (τ z)) - (μ z₀).integral (F (τ z₀)) =
      (μ z).integral (fun x ↦ F (τ z) x - F (τ z₀) x) + (μ z - μ z₀).integral (F (τ z₀)) := by
    have h1 := integral_boundedContinuous_sub (μ z) (hf_meas _ (hτ_mem z hzA))
      ⟨B, hB _ (hτ_mem z hzA)⟩ (hf_meas _ (hτ_mem z₀ hz₀)) ⟨B, hB _ (hτ_mem z₀ hz₀)⟩
    have h2 := FortetMourierMeasure.integral_sub (hf_meas _ (hτ_mem z₀ hz₀))
      ⟨B, hB _ (hτ_mem z₀ hz₀)⟩ (μ z) (μ z₀)
    linarith
  have ht1 : |(μ z).integral (fun x ↦ F (τ z) x - F (τ z₀) x)| < ε / 2 := by
    have hbd : ∀ x, |F (τ z) x - F (τ z₀) x| ≤ ε / (2 * R') := fun x ↦ by
      simpa [Real.dist_eq] using (hF_ball (τ z, x) ⟨hτ_mem z hzA, trivial⟩
        (τ z₀, x) ⟨hτ_mem z₀ hz₀, trivial⟩ (by simpa [Prod.dist_eq] using mem_ball.mp htz)).le
    exact ((μ z).abs_integral_le_tvNorm_mul (by positivity) hbd).trans_lt
      ((mul_lt_mul_of_pos_right ((hμ_tv z hzA).trans_lt hR_lt) (by positivity)).trans_eq
        (by field_simp [hR'.ne']))
  have ht2 : |(μ z - μ z₀).integral (F (τ z₀))| < ε / 2 := by
    have hsub_eq : (μ z - μ z₀).integral (F (τ z₀)) =
        (μ z - μ z₀).integral (fun x ↦ F (τ z₀) x - g x) + (μ z - μ z₀).integral g := by
      have h1 := integral_boundedContinuous_sub (μ z - μ z₀) (hf_meas _ (hτ_mem z₀ hz₀))
        ⟨B, hB _ (hτ_mem z₀ hz₀)⟩ g.continuous.measurable ⟨‖f₀‖, hg_bd⟩
      linarith
    have htv : (μ z - μ z₀).tvNorm < 2 * R' := by
      rw [sub_eq_add_neg]
      exact (FortetMourierMeasure.tvNorm_add_le _ _).trans_lt (by
        rw [FortetMourierMeasure.tvNorm_neg]; linarith [hμ_tv z hzA, hμ_tv z₀ hz₀, hR_lt])
    have ha : |(μ z - μ z₀).integral (fun x ↦ F (τ z₀) x - g x)| < ε / 4 :=
      ((μ z - μ z₀).abs_integral_le_tvNorm_mul hr_g.le fun x ↦ (hg_diff x).le).trans_lt
        ((mul_lt_mul_of_pos_right htv hr_g).trans_eq
          (by dsimp only [r_g]; field_simp [hR'.ne']; ring))
    have hb : |(μ z - μ z₀).integral g| < ε / 4 :=
      (FortetMourierMeasure.abs_integral_boundedLipschitz_le (μ z - μ z₀) g).trans_lt (by
        rw [← dist_eq_norm]
        exact ((mul_le_mul_of_nonneg_left (by linarith) dist_nonneg).trans_lt
          (mul_lt_mul_of_pos_right (mem_ball.mp hμz) (by positivity))).trans_eq
          (div_mul_cancel₀ _ (by positivity)))
    rw [hsub_eq]; exact (abs_add_le _ _).trans_lt ((add_lt_add ha hb).trans_eq (by ring))
  rw [hsplit]; exact (abs_add_le _ _).trans_lt ((add_lt_add ht1 ht2).trans_eq (add_halves ε))

private theorem intervalIntegrable_integral_of_isCompact_support {d : ℕ} {k : DomainKind}
    {t₀ a b T : ℝ} (ht₀T : t₀ ≤ T) (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {K : Set (DomainType d k)} (hK : IsCompact K) {F : ℝ → DomainType d k → ℝ}
    (hFc : Continuous (Function.uncurry F)) (hFs : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, F s x = 0)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)} {R : ℝ}
    (hμ : ContinuousOn μ (Set.Icc a b)) (hR : ∀ s ∈ Set.Icc a b, (μ s).tvNorm ≤ R) :
    IntervalIntegrable (fun s ↦ (μ s).integral (F s)) volume a b :=
  (continuousOn_integral_of_isCompact_support ht₀T hK hFc hFs hμ continuousOn_id
    (fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩) hR).intervalIntegrable_of_Icc
      (μ := volume) hab

private theorem measureBochnerIntegral_integral_of_isCompact_support {d : ℕ} {k : DomainKind}
    {S' : Type*} [MeasurableSpace S'] (ν : Measure S') [SigmaFinite ν]
    {h : S' → FortetMourierMeasure (DomainType d k)}
    (hh_meas : AEStronglyMeasurable (fun s' ↦ FortetMourierMeasure.toCompletionₗᵢ (h s')) ν)
    (hh_int : Integrable (fun s' ↦ (h s').tvNorm) ν)
    {a b : ℝ} (hab : a ≤ b) {K : Set (DomainType d k)} (hK : IsCompact K)
    {F : ℝ → DomainType d k → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, F s x = 0) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (measureBochnerIntegral ν h).integral (F s) = ∫ s', (h s').integral (F s) ∂ν := by
  obtain ⟨B, _, hB⟩ := bdd_of_isCompact_support hab hK hF_cont hF_supp
  exact measureBochnerIntegral_integral_of_uniformContinuous ν hh_meas hh_int
    (BoundedContinuousFunction.ofNormedAddCommGroup (F s)
      (hF_cont.comp (continuous_const.prodMk continuous_id)) B fun x ↦ hB s hs x)
    (uniformContinuous_slice_of_isCompact_support hK hF_cont hF_supp hs)

/-- **Proposition 2.3 (Existence)**: for any admissible velocity field `v` and bounded strongly
continuous forcing `σ` on `[t₀, T]`, the mild variation-of-constants curve
`μ t = P^v_{t₀,t} ν + ∫_{t₀}^t P^v_{s,t} σ_s ds` is a weak solution to
`∂_t μ_t + div_x(v_t μ_t) = σ_t`, `μ_{t₀} = ν`. -/
theorem forcedLinearTransport_mild_isWeakSolution {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ T M : ℝ} (_ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc t₀ T))
    (hσ_bdd : ∀ s ∈ Set.Icc t₀ T, (σ s).tvNorm ≤ M)
    (ν : FortetMourierMeasure (DomainType d k)) :
    IsWeakLinearTransportSolution v σ (fun t ↦ flowMarkov v hv t₀ t ν +
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ flowMarkov v hv s t (σ s))) t₀ T ν := by
  let I : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t)) (fun s ↦ flowMarkov v hv s t (σ s))
  let μ : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦ flowMarkov v hv t₀ t ν + I t
  have hhom_cont : ContinuousOn (fun t : ℝ ↦ flowMarkov v hv t₀ t ν) (Set.Icc t₀ T) :=
    continuousOn_flowMarkov_comp hv continuousOn_const continuousOn_id continuousOn_const
  have hI_cont : ContinuousOn I (Set.Icc t₀ T) :=
    continuousOn_measureBochnerIntegral_flowMarkov hv hσ_cont hσ_bdd
  have hμ_t₀ : μ t₀ = ν := by
    dsimp only [μ, I]; rw [flowMarkov_self, ContinuousLinearMap.id_apply,
      measureBochnerIntegral_restrict_eq_zero_of_le volume le_rfl, add_zero]
  let R : ℝ := ν.tvNorm + max M 0 * (T - t₀)
  have hI_tv : ∀ t ∈ Set.Icc t₀ T, (I t).tvNorm ≤ max M 0 * (T - t₀) := fun t ht ↦
    (tvNorm_measureBochnerIntegral_flowMarkov_le hv hσ_cont hσ_bdd ht).trans
      (mul_le_mul (le_max_left M 0) (sub_le_sub_right ht.2 t₀)
        (sub_nonneg.mpr ht.1) (le_max_right M 0))
  have hμ_tv : ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R := fun t ht ↦
    (FortetMourierMeasure.tvNorm_add_le _ _).trans
      (by rw [tvNorm_flowMarkov_eq]; exact add_le_add le_rfl (hI_tv t ht))
  refine ⟨hhom_cont.add hI_cont, hμ_t₀, ⟨R, hμ_tv⟩, fun φ hφ t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_lt
  · change (μ t₀).integral (φ t₀) - ν.integral (φ t₀) = _
    rw [hμ_t₀, sub_self, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
  have ht₀T_lt : t₀ < T := ht_lt.trans_le ht.2
  rcases hφ.2 with ⟨K, hK, hK_supp⟩
  have hφ_cont := continuous_isWeakTransportTestFun hφ
  let op : ℝ → DomainType d k → ℝ := weakTransportOp k v φ
  have hop_cont : Continuous (Function.uncurry op) := continuous_weakTransportOp hv hφ
  have hop_supp : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, op s x = 0 :=
    fun s hs x hx ↦ weakTransportOp_eq_zero_of_notMem v ht₀T_lt hφ hK hK_supp hs hx
  obtain ⟨B_φ, _, hB_φ⟩ := bdd_of_isCompact_support ht₀T hK hφ_cont hK_supp
  obtain ⟨B_op, hB_op0, hB_op⟩ := bdd_of_isCompact_support ht₀T hK hop_cont hop_supp
  have hmeas_φ : ∀ s ∈ Set.Icc t₀ T, Measurable (φ s) := fun _ _ ↦
    (hφ_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hmeas_op : ∀ s ∈ Set.Icc t₀ T, Measurable (op s) := fun _ _ ↦
    (hop_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hhom_id : ∀ {a b : ℝ} (hab : a ≤ b), a ∈ Set.Icc t₀ T → b ∈ Set.Icc t₀ T →
      ∀ ν₀ : FortetMourierMeasure (DomainType d k),
        (flowMarkov v hv a b ν₀).integral (φ b) - ν₀.integral (φ a) =
          ∫ u in a..b, (flowMarkov v hv a u ν₀).integral (op u) := fun {a b} hab ha hb ν₀ ↦ by
    have hsub_eq : (flowMarkov v hv a b ν₀).integral (φ b) - ν₀.integral (φ a) =
        ν₀.integral (fun x ↦ φ b (velocityFlow v hv a b x) - φ a (velocityFlow v hv a a x)) := by
      rw [integral_flowMarkov v hv a b ν₀ (hmeas_φ b hb) ⟨B_φ, hB_φ b hb⟩,
        show ν₀.integral (φ a) = ν₀.integral (fun x ↦ φ a (velocityFlow v hv a a x)) from
          congrArg ν₀.integral (funext fun x ↦ by simp [velocityFlow_self])]
      exact integral_boundedContinuous_sub ν₀
        ((hmeas_φ b hb).comp (lipschitzWith_velocityFlow_any hv a b).continuous.measurable)
        ⟨B_φ, fun _ ↦ hB_φ b hb _⟩
        ((hmeas_φ a ha).comp (lipschitzWith_velocityFlow_any hv a a).continuous.measurable)
        ⟨B_φ, fun _ ↦ hB_φ a ha _⟩
    have hcont_F : Continuous fun p : ℝ × DomainType d k ↦
        op p.1 (velocityFlow v hv a p.1 p.2) :=
      hop_cont.comp (continuous_fst.prodMk ((continuous_velocityFlow hv).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))
    have hftc : ∀ x, φ b (velocityFlow v hv a b x) - φ a (velocityFlow v hv a a x) =
        ∫ u in a..b, op u (velocityFlow v hv a u x) := fun x ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_comp_velocityFlow hv hφ a u x)
        ((hcont_F.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)).symm
    have hcongr : ∫ u in a..b, (flowMarkov v hv a u ν₀).integral (op u) =
        ∫ u in a..b, ν₀.integral (fun x ↦ op u (velocityFlow v hv a u x)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        have huT : u ∈ Set.Icc t₀ T := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
        exact integral_flowMarkov v hv a u ν₀ (hmeas_op u huT) ⟨B_op, hB_op u huT⟩
    rw [hsub_eq, hcongr]; simp_rw [hftc, FortetMourierMeasure.integral_def]
    have hswap : ∀ (ρ : Measure (DomainType d k)) [IsFiniteMeasure ρ],
        ∫ x, (∫ u in a..b, op u (velocityFlow v hv a u x)) ∂ρ =
          ∫ u in a..b, ∫ x, op u (velocityFlow v hv a u x) ∂ρ := fun ρ _ ↦ by
      refine (intervalIntegral_integral_swap ?_).symm
      rw [Set.uIoc_of_le hab, ← Measure.restrict_univ (μ := ρ), Measure.prod_restrict]
      refine IntegrableOn.of_bound (by
        rw [Measure.prod_prod (μ := volume) (ν := ρ)]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top (measure_lt_top _ _))
        hcont_F.aestronglyMeasurable B_op ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      rw [Real.norm_eq_abs]; exact hB_op p.1 ⟨ha.1.trans hp.1.1.le, hp.1.2.trans hb.2⟩ _
    have hint_rho : ∀ (ρ : Measure (DomainType d k)) [IsFiniteMeasure ρ],
        IntervalIntegrable (fun u ↦ ∫ x, op u (velocityFlow v hv a u x) ∂ρ) volume a b :=
      fun ρ _ ↦ (continuousOn_of_dominated (bound := fun _ ↦ B_op)
        (fun u _ ↦ (hcont_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun u hu ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact hB_op u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩ _)
        (integrable_const _) (Eventually.of_forall fun x ↦
          (hcont_F.comp (continuous_id.prodMk continuous_const)).continuousOn)
        ).intervalIntegrable_of_Icc (μ := volume) hab
    rw [hswap _, hswap _, ← intervalIntegral.integral_sub (hint_rho _) (hint_rho _)]
  have hI_int : ∀ {u : ℝ} (hu : u ∈ Set.Icc t₀ t) {F : ℝ → DomainType d k → ℝ},
      Continuous (Function.uncurry F) → (∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, F s x = 0) →
      (I u).integral (F u) = ∫ s in Set.Ioc t₀ u, (flowMarkov v hv s u (σ s)).integral (F u) :=
    fun {u} hu {F} hFc hFs ↦
      have hsub := Set.Icc_subset_Icc_right (hu.2.trans ht.2)
      measureBochnerIntegral_integral_of_isCompact_support (volume.restrict (Set.Ioc t₀ u))
        (aestronglyMeasurable_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub))
        (integrable_tvNorm_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub)
          fun s hs ↦ hσ_bdd s (hsub hs)) ht₀T hK hFc hFs ⟨hu.1, hu.2.trans ht.2⟩
  let G : ℝ → ℝ → ℝ := fun s u ↦ (flowMarkov v hv s u (σ s)).integral (op u)
  let H : ℝ → ℝ → ℝ := fun s u ↦ if s < u then G s u else 0
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc t₀ t ×ˢ Set.Icc t₀ t) :=
    continuousOn_integral_of_isCompact_support ht₀T hK hop_cont hop_supp
      (continuousOn_flowMarkov_comp hv continuousOn_fst continuousOn_snd
        ((hσ_cont.mono (Set.Icc_subset_Icc_right ht.2)).comp continuousOn_fst fun _ hp ↦ hp.1))
      continuousOn_snd (fun p hp ↦ ⟨hp.2.1, hp.2.2.trans ht.2⟩)
      (fun p hp ↦ by rw [tvNorm_flowMarkov_eq]; exact hσ_bdd p.1 ⟨hp.1.1, hp.1.2.trans ht.2⟩)
  have hH_int : IntegrableOn (Function.uncurry H) (Set.uIoc t₀ t ×ˢ Set.uIoc t₀ t) := by
    have hsub : Set.uIoc t₀ t ×ˢ Set.uIoc t₀ t ⊆ Set.Icc t₀ t ×ˢ Set.Icc t₀ t := by
      rw [Set.uIoc_of_le ht_lt.le]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have haesm : AEStronglyMeasurable (Function.uncurry H)
        (volume.restrict (Set.uIoc t₀ t ×ˢ Set.uIoc t₀ t)) := by
      rw [show Function.uncurry H = {p : ℝ × ℝ | p.1 < p.2}.indicator (Function.uncurry G) from
        funext fun ⟨s, u⟩ ↦ by simp [H, Set.indicator_apply]]
      exact (hG_cont.mono hsub).aestronglyMeasurable
        (measurableSet_uIoc.prod measurableSet_uIoc) |>.indicator
        (isOpen_lt continuous_fst continuous_snd).measurableSet
    refine IntegrableOn.of_bound (by
      rw [Measure.volume_eq_prod,
        Measure.prod_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top) haesm (max M 0 * B_op) ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
    have hp' := hsub hp; dsimp only [H, Function.uncurry_def]; rw [Real.norm_eq_abs]
    split_ifs
    · exact ((flowMarkov v hv p.1 p.2 (σ p.1)).abs_integral_le_tvNorm_mul hB_op0
          (hB_op p.2 ⟨hp'.2.1, hp'.2.2.trans ht.2⟩)).trans (mul_le_mul_of_nonneg_right (by
            rw [tvNorm_flowMarkov_eq]
            exact (hσ_bdd p.1 ⟨hp'.1.1, hp'.1.2.trans ht.2⟩).trans (le_max_left M 0)) hB_op0)
    · rw [abs_zero]; positivity
  have hI_split : (I t).integral (φ t) =
      (∫ s in t₀..t, (σ s).integral (φ s)) + ∫ s in t₀..t, ∫ u in t₀..t, H s u := by
    have hcongr : ∫ s in t₀..t, (flowMarkov v hv s t (σ s)).integral (φ t) =
        ∫ s in t₀..t, ((σ s).integral (φ s) + ∫ u in t₀..t, H s u) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht_lt.le] at hs
      have h_id_s := hhom_id hs.2 ⟨hs.1, hs.2.trans ht.2⟩ ht (σ s)
      have h_eq_rhs : ∫ u in s..t, G s u = ∫ u in t₀..t, H s u := by
        rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le ht_lt.le,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hut : u ≤ t <;> by_cases hsu : s < u
        · simp [H, G, hut, hsu, hs.1.trans_lt hsu]
        · simp [H, hut, hsu]
        · simp [hut]
        · simp [hut]
      linarith
    have hint1 := intervalIntegrable_integral_of_isCompact_support ht₀T le_rfl ht_lt.le ht.2 hK
      hφ_cont hK_supp (hσ_cont.mono (Set.Icc_subset_Icc_right ht.2))
      fun s hs ↦ hσ_bdd s ⟨hs.1, hs.2.trans ht.2⟩
    have hint2 : IntervalIntegrable (fun s ↦ ∫ u in t₀..t, H s u) volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_lt.le]
      have hH_prod : Integrable H.uncurry
          ((volume.restrict (Set.Ioc t₀ t)).prod (volume.restrict (Set.Ioc t₀ t))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Set.uIoc_of_le ht_lt.le] at hH_int
      simpa only [IntegrableOn, intervalIntegral.integral_of_le ht_lt.le,
        Function.uncurry_apply_pair] using hH_prod.integral_prod_left
    rw [hI_int (right_mem_Icc.mpr ht_lt.le) hφ_cont hK_supp,
      ← intervalIntegral.integral_of_le ht_lt.le, hcongr, intervalIntegral.integral_add hint1 hint2]
  have hI_op : ∫ u in t₀..t, ∫ s in t₀..t, H s u = ∫ u in t₀..t, (I u).integral (op u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht_lt.le] at hu
    rw [hI_int hu hop_cont hop_supp, intervalIntegral.integral_of_le ht_lt.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) u] with s hsu
    simp only [Set.indicator_apply, Set.mem_Ioc]
    by_cases hst₀ : t₀ < s <;> by_cases hsle : s ≤ u
    · simp [H, G, hst₀, hsle, hsle.trans hu.2, lt_of_le_of_ne hsle hsu]
    · have hnot : ¬s < u := fun h ↦ hsle h.le
      by_cases hst : s ≤ t <;> simp [H, hst₀, hsle, hst, hnot]
    · simp [hst₀]
    · simp [hst₀]
  have hLHS : (μ t).integral (φ t) - ν.integral (φ t₀) =
      ((flowMarkov v hv t₀ t ν).integral (φ t) - ν.integral (φ t₀)) + (I t).integral (φ t) := by
    change (flowMarkov v hv t₀ t ν + I t).integral (φ t) - ν.integral (φ t₀) = _
    rw [FortetMourierMeasure.integral_add (hmeas_φ t ht) ⟨B_φ, hB_φ t ht⟩]; ring
  have hRHS_split : ∫ s in t₀..t, (μ s).integral (op s) =
      (∫ u in t₀..t, (flowMarkov v hv t₀ u ν).integral (op u)) +
        ∫ u in t₀..t, (I u).integral (op u) := by
    have hcongr : ∫ s in t₀..t, (μ s).integral (op s) =
        ∫ s in t₀..t, ((flowMarkov v hv t₀ s ν).integral (op s) + (I s).integral (op s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht_lt.le] at hs
        have hsT : s ∈ Set.Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
        exact FortetMourierMeasure.integral_add (hmeas_op s hsT) ⟨B_op, hB_op s hsT⟩ _ _
    rw [hcongr, intervalIntegral.integral_add
      (intervalIntegrable_integral_of_isCompact_support ht₀T le_rfl ht_lt.le ht.2 hK hop_cont
        hop_supp (hhom_cont.mono (Set.Icc_subset_Icc_right ht.2))
        fun _ _ ↦ by rw [tvNorm_flowMarkov_eq])
      (intervalIntegrable_integral_of_isCompact_support ht₀T le_rfl ht_lt.le ht.2 hK hop_cont
        hop_supp (hI_cont.mono (Set.Icc_subset_Icc_right ht.2))
        fun u hu ↦ hI_tv u ⟨hu.1, hu.2.trans ht.2⟩)]
  change (μ t).integral (φ t) - ν.integral (φ t₀) =
    (∫ s in t₀..t, (μ s).integral (op s)) + ∫ s in t₀..t, (σ s).integral (φ s)
  rw [hLHS, hRHS_split, hhom_id ht_lt.le (left_mem_Icc.mpr ht₀T) ht ν, hI_split,
    intervalIntegral_intervalIntegral_swap hH_int, hI_op]; ring

private def flowTimeBump (n : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n
private def flowSpaceBump (d n : ℕ) : ContDiffBump (0 : EuclideanDomain d) :=
  ContDiffBump.shrinking one_pos n

private def flowMollKernel (d n : ℕ) (p : ℝ × EuclideanDomain d) : ℝ :=
  (flowTimeBump n).normed volume p.1 * (flowSpaceBump d n).normed volume p.2

private theorem flowMollKernel_nonneg (d n : ℕ) (p : ℝ × EuclideanDomain d) :
    0 ≤ flowMollKernel d n p :=
  mul_nonneg ((flowTimeBump n).nonneg_normed p.1) ((flowSpaceBump d n).nonneg_normed p.2)

private theorem contDiff_flowMollKernel (d n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (flowMollKernel d n) :=
  ((flowTimeBump n).contDiff_normed.comp contDiff_fst).mul
    ((flowSpaceBump d n).contDiff_normed.comp contDiff_snd)

private theorem support_flowMollKernel_subset (d n : ℕ) :
    Function.support (flowMollKernel d n) ⊆
      closedBall (0 : ℝ) (1 / ((n : ℝ) + 1)) ×ˢ
        closedBall (0 : EuclideanDomain d) (1 / ((n : ℝ) + 1)) := by
  rintro ⟨t, x⟩ hp
  have h1 : t ∈ Function.support ((flowTimeBump n).normed volume) :=
    fun h ↦ hp (by simp [flowMollKernel, h])
  have h2 : x ∈ Function.support ((flowSpaceBump d n).normed volume) :=
    fun h ↦ hp (by simp [flowMollKernel, h])
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h1 h2
  exact ⟨mem_closedBall_zero_iff.mpr (h1.le.trans_eq (by simp [flowTimeBump,
    ContDiffBump.rOut_shrinking])), mem_closedBall_zero_iff.mpr (h2.le.trans_eq
    (by simp [flowSpaceBump, ContDiffBump.rOut_shrinking]))⟩

private theorem hasCompactSupport_flowMollKernel (d n : ℕ) :
    HasCompactSupport (flowMollKernel d n) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (support_flowMollKernel_subset d n)

private theorem integral_flowMollKernel (d n : ℕ) :
    ∫ p : ℝ × EuclideanDomain d, flowMollKernel d n p = 1 := by
  rw [Measure.volume_eq_prod]
  exact (integral_prod_mul ((flowTimeBump n).normed volume)
    ((flowSpaceBump d n).normed volume)).trans (by simp [ContDiffBump.integral_normed])

private lemma integrable_flowMollKernel_smul {d n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ × EuclideanDomain d → F} (hg : Continuous g) :
    Integrable (fun q ↦ flowMollKernel d n q • g q) volume :=
  ((contDiff_flowMollKernel d n).continuous.smul hg).integrable_of_hasCompactSupport
    ((hasCompactSupport_flowMollKernel d n).smul_right (f' := g))

private def smoothClampedVel {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (τ : ℝ)
    (x : EuclideanDomain d) : EuclideanDomain d :=
  (flowMollKernel d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    Function.uncurry (vClamped v T)) (τ, x)

private lemma smoothClampedVel_eq {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (τ : ℝ)
    (x : EuclideanDomain d) :
    smoothClampedVel v T n τ x =
      ∫ q : ℝ × EuclideanDomain d, flowMollKernel d n q • vClamped v T (τ - q.1) (x - q.2) := by
  rw [smoothClampedVel, convolution_def]; rfl

private theorem contDiff_smoothClampedVel {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (smoothClampedVel v T n)) :=
  have : (volume : Measure (ℝ × EuclideanDomain d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  (hasCompactSupport_flowMollKernel d n).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure (ℝ × EuclideanDomain d)))
    (contDiff_flowMollKernel d n) (continuous_vClamped hv T).locallyIntegrable

private theorem lipschitzWith_smoothClampedVel_susp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (TauCeti.timeDependentSuspension (smoothClampedVel v T n)) := by
  have : (volume : Measure (ℝ × EuclideanDomain d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨M, hM⟩ := vClamped_norm_bound hv T
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, LipschitzWith C (Function.uncurry (smoothClampedVel v T n)) :=
    ⟨_, (hasCompactSupport_flowMollKernel d n).lipschitzWith_convolution_left
      ((contDiff_flowMollKernel d n).of_le (by simp))
      (continuous_vClamped hv T).locallyIntegrable fun p ↦ hM p.1 p.2⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self]
  exact max_le (mul_nonneg C.2 dist_nonneg) (hC.dist_le_mul p q)

private theorem norm_integral_flowMollKernel_smul_le {d n : ℕ} {B : ℝ}
    {g : ℝ × EuclideanDomain d → EuclideanDomain d}
    (hgB : ∀ q ∈ Function.support (flowMollKernel d n), ‖g q‖ ≤ B) :
    ‖∫ q : ℝ × EuclideanDomain d, flowMollKernel d n q • g q‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (((contDiff_flowMollKernel d n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_flowMollKernel d n)).mul_const _)
    (Eventually.of_forall fun q ↦ by
      dsimp only; by_cases hq : q ∈ Function.support (flowMollKernel d n)
      · rw [norm_smul, Real.norm_of_nonneg (flowMollKernel_nonneg d n q)]
        exact mul_le_mul_of_nonneg_left (hgB q hq) (flowMollKernel_nonneg d n q)
      · simp [Function.notMem_support.mp hq])).trans_eq ?_)
  rw [integral_mul_const, integral_flowMollKernel, one_mul]

private theorem lipschitzWith_smoothClampedVel_slice {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) :
    LipschitzWith (vClamped_lip_bound hv T).choose (smoothClampedVel v T n τ) := by
  have hL := (vClamped_lip_bound hv T).choose_spec
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hint : ∀ z, Integrable (fun q : ℝ × EuclideanDomain d ↦
      flowMollKernel d n q • vClamped v T (τ - q.1) (z - q.2)) volume := fun z ↦
    integrable_flowMollKernel_smul ((continuous_vClamped hv T).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
  rw [dist_eq_norm, smoothClampedVel_eq, smoothClampedVel_eq, ← integral_sub (hint x) (hint y)]
  simp_rw [← smul_sub]
  exact norm_integral_flowMollKernel_smul_le fun q _ ↦ by
    simpa [dist_eq_norm] using (hL (τ - q.1)).dist_le_mul (x - q.2) (y - q.2)

private theorem norm_smoothClampedVel_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) (x : EuclideanDomain d) :
    ‖smoothClampedVel v T n τ x‖ ≤ (vClamped_norm_bound hv T).choose := by
  rw [smoothClampedVel_eq]
  exact norm_integral_flowMollKernel_smul_le fun q _ ↦
    (vClamped_norm_bound hv T).choose_spec (τ - q.1) (x - q.2)

private theorem smoothClampedVel_add_of_mem_integerLattice {d : ℕ}
    (v : ℝ≥0 → DomainType d .torus → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (τ : ℝ)
    (x : EuclideanDomain d) {z : EuclideanDomain d} (hz : z ∈ integerLattice d) :
    smoothClampedVel v T n τ (x + z) = smoothClampedVel v T n τ x := by
  rw [smoothClampedVel_eq, smoothClampedVel_eq]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only; rw [show x + z - q.2 = (x - q.2) + z by abel, vClamped_def]
  dsimp only; rw [velocityLift_add_of_mem_integerLattice v _ _ hz]

private theorem exists_norm_smoothClampedVel_sub_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ τ x, ‖smoothClampedVel v T n τ x - vClamped v T τ x‖ ≤ ε := by
  have huc_v : UniformContinuous (Function.uncurry (vClamped v T)) := by
    rw [Metric.uniformContinuous_iff]; intro η hη
    obtain ⟨δ₁, hδ₁, hV⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
        (continuous_velocityToBL v hv).continuousOn)
      (η / 2) (half_pos hη)
    obtain ⟨L, hL⟩ := vClamped_lip_bound hv T
    refine ⟨min δ₁ (η / (2 * ((L : ℝ) + 1))), lt_min hδ₁ (div_pos hη (by positivity)),
      fun {p q} hpq ↦ ?_⟩
    have hmin : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := fun a b c ↦ by
      rcases le_total a c with h | h <;> rcases le_total b c with h' | h' <;>
        simp only [min_eq_left, min_eq_right, h, h'] <;>
        rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
      rcases le_total a 0 with h | h <;> rcases le_total b 0 with h' | h' <;>
        simp only [max_eq_left, max_eq_right, h, h'] <;>
        rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have ht_le : dist (min p.1 (T : ℝ)).toNNReal (min q.1 (T : ℝ)).toNNReal < δ₁ := by
      have h1 : dist (min p.1 (T : ℝ)).toNNReal (min q.1 (T : ℝ)).toNNReal ≤ |p.1 - q.1| := by
        rw [NNReal.dist_eq]; simpa only [Real.coe_toNNReal'] using (hmax _ _).trans (hmin _ _ _)
      exact (h1.trans (le_max_left (dist p.1 q.1) (dist p.2 q.2))).trans_lt
        (hpq.trans_le (min_le_left _ _))
    have hmem : ∀ r : ℝ, (min r (T : ℝ)).toNNReal ∈ Set.Icc (0 : ℝ≥0) T := fun r ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩
    have h1 : dist (vClamped v T p.1 p.2) (vClamped v T q.1 p.2) < η / 2 := by
      simpa [vClamped_def, velocityLift_apply, dist_eq_norm, BoundedLipschitzMap.sub_apply] using
        ((velocityToBL v hv (min p.1 (T : ℝ)).toNNReal -
          velocityToBL v hv (min q.1 (T : ℝ)).toNNReal).norm_apply_le (domainMk d k p.2)).trans_lt
          (by simpa [dist_eq_norm] using hV _ (hmem p.1) _ (hmem q.1) ht_le)
    have h2 : dist (vClamped v T q.1 p.2) (vClamped v T q.1 q.2) < η / 2 := by
      have hx : dist p.2 q.2 < η / (2 * ((L : ℝ) + 1)) :=
        (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _))
      refine (((hL q.1).dist_le_mul p.2 q.2).trans
        (mul_le_mul_of_nonneg_left hx.le L.2)).trans_lt ?_
      rw [show (L : ℝ) * (η / (2 * ((L : ℝ) + 1))) = ((L : ℝ) / ((L : ℝ) + 1)) * (η / 2) by
        field_simp]
      exact (mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith))
        (half_pos hη)).trans_eq (one_mul _)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp huc_v ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn τ x ↦ ?_⟩
  have h1n : (1 : ℝ) / ((n : ℝ) + 1) < δ := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have hc : ∫ q : ℝ × EuclideanDomain d, flowMollKernel d n q • vClamped v T τ x =
      vClamped v T τ x := by rw [integral_smul_const, integral_flowMollKernel, one_smul]
  rw [smoothClampedVel_eq]; conv_lhs => arg 1; rhs; rw [← hc]
  have hi1 : Integrable (fun q : ℝ × EuclideanDomain d ↦
      flowMollKernel d n q • vClamped v T (τ - q.1) (x - q.2)) :=
    integrable_flowMollKernel_smul (d := d) (n := n) ((continuous_vClamped hv T).comp
      ((continuous_const (y := τ).sub continuous_fst).prodMk
        (continuous_const (y := x).sub continuous_snd)))
  rw [← integral_sub hi1
    (((contDiff_flowMollKernel d n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_flowMollKernel d n)).smul_const _)]
  simp_rw [← smul_sub]
  refine norm_integral_flowMollKernel_smul_le fun q hq ↦ ?_
  have hmem := support_flowMollKernel_subset d n hq
  have hd : dist (τ - q.1, x - q.2) (τ, x) ≤ 1 / ((n : ℝ) + 1) := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_le_iff]
    exact ⟨by simpa using mem_closedBall_zero_iff.mp hmem.1,
      by simpa using mem_closedBall_zero_iff.mp hmem.2⟩
  simpa [dist_eq_norm] using (huc (hd.trans_lt h1n)).le

private theorem backwardFlow_testFun_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ t T : ℝ} (ht : t ∈ Set.Icc t₀ T) (T₀ : ℝ≥0) (hT₀ : (T₀ : ℝ) = T) (N : ℕ)
    {C_g err : ℝ} (hCg0 : 0 ≤ C_g)
    (gm_tilde : EuclideanDomain d → ℝ) (hgm_smooth : ContDiff ℝ 1 gm_tilde)
    (hgm_lip : LipschitzWith C_g.toNNReal gm_tilde)
    (hgm_per : k = .torus → ∀ y z, z ∈ integerLattice d → gm_tilde (y + z) = gm_tilde y)
    {K₁ : Set (DomainType d k)} (hK₁ : IsCompact K₁)
    (hK₁_supp : ∀ x ∉ K₁, gm_tilde (domainLift d k x) = 0)
    (hvel_err : ∀ τ y, ‖smoothClampedVel v T₀ N τ y - vClamped v T₀ τ y‖ ≤ err) :
    ∃ φ : ℝ → DomainType d k → ℝ, IsWeakTransportTestFun k t₀ T φ ∧
      (∀ x, φ t x = gm_tilde (domainLift d k x)) ∧
      ∀ s ∈ Set.Icc t₀ t, ∀ x : DomainType d k, |weakTransportOp k v φ s x| ≤
        C_g * Real.exp (((vClamped_lip_bound hv T₀).choose : ℝ) * (T - t₀)) * err := by
  let L_v : ℝ≥0 := (vClamped_lip_bound hv T₀).choose
  let M_v : ℝ := (vClamped_norm_bound hv T₀).choose
  have hMv0 : 0 ≤ M_v := (norm_nonneg _).trans ((vClamped_norm_bound hv T₀).choose_spec 0 0)
  have hcont_sm : Continuous (Function.uncurry (smoothClampedVel v T₀ N)) :=
    (contDiff_smoothClampedVel hv T₀ N).continuous
  obtain ⟨Ks, hKs⟩ := lipschitzWith_smoothClampedVel_susp hv T₀ N
  let Ψ := TauCeti.timeDependentFlow (smoothClampedVel v T₀ N) hKs
  have hΨ_eq : ∀ s₁ s₂, Ψ s₁ s₂ = ODE.nonautonomousFlow (smoothClampedVel v T₀ N) hcont_sm
      (lipschitzWith_smoothClampedVel_slice hv T₀ N)
      ⟨M_v, fun τ ↦ norm_smoothClampedVel_le hv T₀ N τ 0⟩ s₁ s₂ := fun s₁ s₂ ↦
    funext fun y ↦ (ODE.nonautonomousFlow_eq_timeDependentFlow _ _ _ _ hKs s₁ s₂ y).symm
  have hΨ_lip : ∀ s₁ s₂,
      LipschitzWith ⟨Real.exp ((L_v : ℝ) * |s₂ - s₁|), (Real.exp_pos _).le⟩ (Ψ s₁ s₂) :=
    fun s₁ s₂ ↦ by
      have h := ODE.lipschitzWith_nonautonomousFlow (smoothClampedVel v T₀ N) hcont_sm
        (lipschitzWith_smoothClampedVel_slice hv T₀ N)
        ⟨M_v, fun τ ↦ norm_smoothClampedVel_le hv T₀ N τ 0⟩ s₁ s₂
      change LipschitzWith _ (Ψ s₁ s₂); rwa [hΨ_eq s₁ s₂]
  have hΨ_disp : ∀ s₁ s₂ y, dist (Ψ s₁ s₂ y) y ≤ |s₂ - s₁| * M_v := fun s₁ s₂ y ↦ by
    rw [hΨ_eq s₁ s₂]
    exact ODE.dist_nonautonomousFlow_self_le (smoothClampedVel v T₀ N) hcont_sm
      (lipschitzWith_smoothClampedVel_slice hv T₀ N)
      ⟨M_v, fun τ ↦ norm_smoothClampedVel_le hv T₀ N τ 0⟩
      (norm_smoothClampedVel_le hv T₀ N) s₁ s₂ y
  have hΨ_per : k = .torus → ∀ s₁ s₂ y z, z ∈ integerLattice d →
      Ψ s₁ s₂ (y + z) = Ψ s₁ s₂ y + z := by
    rintro rfl s₁ s₂ y z hz
    let γ : ℝ → EuclideanDomain d := fun u ↦ Ψ s₁ u y + z
    have hγ : ∀ u, HasDerivAt γ (smoothClampedVel v T₀ N u (γ u)) u := fun u ↦
      ((TauCeti.hasDerivAt_timeDependentFlow _ hKs s₁ u y).add_const z).congr_deriv
        (smoothClampedVel_add_of_mem_integerLattice v T₀ N u _ hz).symm
    have huniq := TauCeti.eq_timeDependentFlow (smoothClampedVel v T₀ N) hKs hγ s₁ s₂
    dsimp only [γ, Ψ] at huniq; rw [TauCeti.timeDependentFlow_self] at huniq; exact huniq.symm
  let φ : ℝ → DomainType d k → ℝ := fun s x ↦ gm_tilde (Ψ s t (domainLift d k x))
  have hφ_mk : ∀ s y, φ s (domainMk d k y) = gm_tilde (Ψ s t y) := fun s y ↦ by
    cases k with
    | euclidean => rfl
    | torus =>
      change gm_tilde (Ψ s t (domainLift d .torus (FlatTorus.mk y))) = gm_tilde (Ψ s t y)
      rw [show domainLift d .torus (FlatTorus.mk y) =
        y + (domainLift d .torus (FlatTorus.mk y) - y) by abel,
        hΨ_per rfl s t y _ (domainLift_sub_mem_integerLattice y)]
      exact hgm_per rfl (Ψ s t y) _ (domainLift_sub_mem_integerLattice y)
  have hφ_test : IsWeakTransportTestFun k t₀ T φ := by
    refine ⟨?_, ?_⟩
    · rw [show (fun p : ℝ × EuclideanDomain d ↦ φ p.1 (domainMk d k p.2)) =
        fun p ↦ gm_tilde (Ψ p.1 t p.2) from funext fun ⟨s, y⟩ ↦ hφ_mk s y]
      exact hgm_smooth.comp (((TauCeti.contDiff_timeDependentFlow hKs 0
        ((contDiff_smoothClampedVel hv T₀ N).of_le (by simp))).of_le (by simp)).comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    · cases k with
      | torus =>
        exact ⟨Set.univ, isCompact_univ_domainType_torus d, fun _ _ _ hx ↦ (hx trivial).elim⟩
      | euclidean =>
        obtain ⟨R₁, hR₁_sub⟩ := hK₁.isBounded.subset_closedBall (0 : DomainType d .euclidean)
        refine ⟨closedBall (0 : DomainType d .euclidean) (max R₁ 0 + (T - t₀) * M_v),
          isCompact_closedBall_domainType_euclidean d _, fun s hs x hx ↦ hK₁_supp _ fun hm ↦ ?_⟩
        let z : DomainType d .euclidean :=
          domainMk d .euclidean (Ψ s t (domainLift d .euclidean x))
        have hst : |t - s| ≤ T - t₀ :=
          abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
        have hd_le : dist z x ≤ (T - t₀) * M_v := by
          have h1 := (hΨ_disp s t (domainLift d .euclidean x)).trans
            (mul_le_mul_of_nonneg_right hst hMv0)
          rwa [← dist_domainMk_euclidean, domainMk_domainLift] at h1
        have h1 : dist z 0 ≤ R₁ := mem_closedBall.mp (hR₁_sub hm)
        have h2 : max R₁ 0 + (T - t₀) * M_v < dist x (0 : DomainType d .euclidean) :=
          not_le.mp fun hle ↦ hx (mem_closedBall.mpr hle)
        have htri := dist_triangle x z 0; rw [dist_comm x z] at htri; linarith [le_max_left R₁ 0]
  refine ⟨φ, hφ_test, fun x ↦ by
      dsimp only [φ, Ψ]; rw [TauCeti.timeDependentFlow_self], fun s hs x ↦ ?_⟩
  let y : EuclideanDomain d := domainLift d k x
  let φt : ℝ × EuclideanDomain d → ℝ := fun p ↦ φ p.1 (domainMk d k p.2)
  have hdiff_φt : DifferentiableAt ℝ φt (s, y) := hφ_test.1.differentiable one_ne_zero (s, y)
  have hzero : fderiv ℝ φt (s, y) (1, smoothClampedVel v T₀ N s y) = 0 := by
    have hγ : HasDerivAt (fun u ↦ (u, Ψ s u y)) (1, smoothClampedVel v T₀ N s y) s := by
      simpa [TauCeti.timeDependentFlow_self] using
        (hasDerivAt_id' s).prodMk (TauCeti.hasDerivAt_timeDependentFlow _ hKs s s y)
    have hcomp := hdiff_φt.hasFDerivAt.comp_hasDerivAt_of_eq s hγ
      (Prod.ext rfl (TauCeti.timeDependentFlow_self _ hKs s y).symm)
    rw [show (φt ∘ fun u ↦ (u, Ψ s u y)) = fun _ ↦ gm_tilde (Ψ s t y) from funext fun u ↦ by
      dsimp only [φt, Function.comp_def]
      rw [hφ_mk]
      dsimp only [Ψ]
      rw [TauCeti.timeDependentFlow_trans]] at hcomp
    exact hcomp.unique (hasDerivAt_const s _)
  have hop_sub : weakTransportOp k v φ s x = fderiv ℝ (fun z ↦ gm_tilde (Ψ s t z)) y
      (v s.toNNReal x - smoothClampedVel v T₀ N s y) := by
    have hmk_y : domainMk d k y = x := domainMk_domainLift k x
    have hop_eq : weakTransportOp k v φ s x = fderiv ℝ φt (s, y) (1, v s.toNNReal x) := by
      conv_lhs => rw [← hmk_y, weakTransportOp_domainMk hφ_test s y, hmk_y]
    have hfd : HasFDerivAt (fun z ↦ φt (s, z))
        ((fderiv ℝ φt (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanDomain d))) y :=
      hdiff_φt.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    rw [← show (fun z ↦ φt (s, z)) = fun z ↦ gm_tilde (Ψ s t z) from funext fun z ↦ hφ_mk s z,
      hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← sub_zero (fderiv ℝ φt (s, y) (1, v s.toNNReal x)), ← hzero, ← map_sub,
      Prod.mk_sub_mk, sub_self] at hop_eq
    exact hop_eq
  have hfd_norm : ‖fderiv ℝ (fun z ↦ gm_tilde (Ψ s t z)) y‖ ≤
      C_g * Real.exp ((L_v : ℝ) * (T - t₀)) := by
    refine ((norm_fderiv_le_of_lipschitz ℝ (hgm_lip.comp (hΨ_lip s t)) (x₀ := y)).trans_eq (by
      change (C_g.toNNReal : ℝ) * _ = _; rw [Real.coe_toNNReal _ hCg0])).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ L_v.2)) hCg0)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1, ht.2]
  have hv_eq : v s.toNNReal x = vClamped v T₀ s y := by
    rw [vClamped_def]; dsimp only
    rw [velocityLift_apply, min_eq_left (by rw [hT₀]; exact hs.2.trans ht.2), domainMk_domainLift]
  rw [hop_sub, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hfd_norm ?_
    (norm_nonneg _) (mul_nonneg hCg0 (Real.exp_pos _).le))
  rw [hv_eq, norm_sub_rev]; exact hvel_err s y

/-- **Proposition 2.3 (Uniqueness)**: any weak solution `μ` to
`∂_t μ_t + div_x(v_t μ_t) = σ_t`, `μ_{t₀} = ν` on `[t₀, T]` equals the mild variation-of-constants
formula at every `t ∈ [t₀, T]`. -/
theorem forcedLinearTransport_unique {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ T M : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc t₀ T))
    (hσ_bdd : ∀ s ∈ Set.Icc t₀ T, (σ s).tvNorm ≤ M)
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsWeakLinearTransportSolution v σ μ t₀ T ν)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    μ t = flowMarkov v hv t₀ t ν +
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ flowMarkov v hv s t (σ s)) := by
  let μ_mild : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦
    flowMarkov v hv t₀ s ν +
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s))
        (fun r ↦ flowMarkov v hv r s (σ r))
  have hmild := forcedLinearTransport_mild_isWeakSolution hv ht₀ ht₀T hσ_cont hσ_bdd ν
  rcases eq_or_lt_of_le ht.1 with rfl | ht_lt
  · rw [hμ.2.1, flowMarkov_self, ContinuousLinearMap.id_apply,
      measureBochnerIntegral_restrict_eq_zero_of_le volume le_rfl, add_zero]
  have ht₀T_lt : t₀ < T := ht_lt.trans_le ht.2
  let T₀ : ℝ≥0 := T.toNNReal
  have hT₀_coe : (T₀ : ℝ) = T := Real.coe_toNNReal T (ht₀.trans ht₀T)
  let ρ : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦ μ s - μ_mild s
  obtain ⟨R₁, hR₁⟩ := hμ.2.2.1; obtain ⟨R₂, hR₂⟩ := hmild.2.2.1
  let R : ℝ := max R₁ 0 + max R₂ 0
  have hρ_tv : ∀ s ∈ Set.Icc t₀ T, (ρ s).tvNorm ≤ R := fun s hs ↦ by
    dsimp only [ρ]; rw [sub_eq_add_neg]
    exact (FortetMourierMeasure.tvNorm_add_le _ _).trans (by
      rw [FortetMourierMeasure.tvNorm_neg]
      exact add_le_add ((hR₁ s hs).trans (le_max_left _ _)) ((hR₂ s hs).trans (le_max_left _ _)))
  have hρ_weak : ∀ φ : ℝ → DomainType d k → ℝ, IsWeakTransportTestFun k t₀ T φ →
      |(ρ t).integral (φ t)| ≤
        ∫ s in t₀..t, |(ρ s).integral (weakTransportOp k v φ s)| := fun φ hφ ↦ by
    rcases hφ.2 with ⟨K, hK, hK_supp⟩
    have hφ_cont := continuous_isWeakTransportTestFun hφ
    let op : ℝ → DomainType d k → ℝ := weakTransportOp k v φ
    have hop_cont : Continuous (Function.uncurry op) := continuous_weakTransportOp hv hφ
    have hop_supp : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, op s x = 0 :=
      fun s hs x hx ↦ weakTransportOp_eq_zero_of_notMem v ht₀T_lt hφ hK hK_supp hs hx
    obtain ⟨B_φ, _, hB_φ⟩ := bdd_of_isCompact_support ht₀T hK hφ_cont hK_supp
    obtain ⟨B_op, _, hB_op⟩ := bdd_of_isCompact_support ht₀T hK hop_cont hop_supp
    have hsub_int : (ρ t).integral (φ t) = ∫ s in t₀..t, (ρ s).integral (op s) := by
      have hsub_t : (ρ t).integral (φ t) = ((μ t).integral (φ t) - ν.integral (φ t₀)) -
          ((μ_mild t).integral (φ t) - ν.integral (φ t₀)) := by
        dsimp only [ρ]
        have hmeas_φt : Measurable (φ t) :=
          (hφ_cont.comp (continuous_const.prodMk continuous_id)).measurable
        rw [FortetMourierMeasure.integral_sub hmeas_φt ⟨B_φ, hB_φ t ht⟩ (μ t) (μ_mild t)]; ring
      rw [hsub_t, hμ.2.2.2 φ hφ t ht, hmild.2.2.2 φ hφ t ht]
      change ((∫ s in t₀..t, (μ s).integral (op s)) + ∫ s in t₀..t, (σ s).integral (φ s)) -
          ((∫ s in t₀..t, (μ_mild s).integral (op s)) + ∫ s in t₀..t, (σ s).integral (φ s)) =
        ∫ s in t₀..t, (ρ s).integral (op s)
      rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_integral_of_isCompact_support ht₀T le_rfl ht_lt.le ht.2 hK hop_cont
          hop_supp (hμ.1.mono (Set.Icc_subset_Icc_right ht.2))
          fun s hs ↦ hR₁ s ⟨hs.1, hs.2.trans ht.2⟩)
        (intervalIntegrable_integral_of_isCompact_support ht₀T le_rfl ht_lt.le ht.2 hK hop_cont
          hop_supp (hmild.1.mono (Set.Icc_subset_Icc_right ht.2))
          fun s hs ↦ hR₂ s ⟨hs.1, hs.2.trans ht.2⟩)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht_lt.le] at hs
      have hsT : s ∈ Set.Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
      exact (FortetMourierMeasure.integral_sub
        (hop_cont.comp (continuous_const.prodMk continuous_id)).measurable
        ⟨B_op, hB_op s hsT⟩ _ _).symm
    rw [hsub_int, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun s ↦ (ρ s).integral (op s)) ht_lt.le
  refine sub_eq_zero.mp (FortetMourierMeasure.eq_zero_of_forall_integral_boundedLipschitz_eq_zero
    fun g ↦ ?_)
  have hcompact_case : ∀ g₀ : BoundedLipschitzMap (DomainType d k) ℝ,
      (∃ K₀ : Set (DomainType d k), IsCompact K₀ ∧ ∀ x ∉ K₀, g₀ x = 0) →
      (ρ t).integral g₀ = 0 := fun g₀ ⟨K₀, hK₀, hg₀_supp⟩ ↦ by
    let gtilde : EuclideanDomain d → ℝ := fun y ↦ g₀ (domainMk d k y)
    have hgtilde_lip : LipschitzWith g₀.lipConst.toNNReal gtilde :=
      ((g₀.lipschitzWith_lipConst.comp (lipschitzWith_one_domainMk d k)).weaken (by simp) :
        LipschitzWith g₀.lipConst.toNNReal (g₀ ∘ domainMk d k))
    let gm_tilde : ℕ → EuclideanDomain d → ℝ := fun m ↦
      (flowSpaceBump d m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gtilde
    have hgm_smooth : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (gm_tilde m) := fun m ↦
      (flowSpaceBump d m).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (flowSpaceBump d m).contDiff_normed
        hgtilde_lip.continuous.locallyIntegrable
    have hgm_per : k = .torus → ∀ m y z, z ∈ integerLattice d →
        gm_tilde m (y + z) = gm_tilde m y := by
      rintro rfl m y z hz
      simp only [gm_tilde, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      have hmk : FlatTorus.mk ((y + z) - q) = FlatTorus.mk (y - q) :=
        FlatTorus.mk_eq_mk_iff.mpr (by simpa [show (y + z - q) - (y - q) = z by abel] using hz)
      change (flowSpaceBump d m).normed volume q * g₀ (FlatTorus.mk (y + z - q)) =
        (flowSpaceBump d m).normed volume q * g₀ (FlatTorus.mk (y - q))
      rw [hmk]
    let gm : ℕ → DomainType d k → ℝ := fun m x ↦ gm_tilde m (domainLift d k x)
    have hgm_mk : ∀ m y, gm m (domainMk d k y) = gm_tilde m y := fun m y ↦ by
      cases k with
      | euclidean => rfl
      | torus =>
        change gm_tilde m (domainLift d .torus (FlatTorus.mk y)) = gm_tilde m y
        rw [show domainLift d .torus (FlatTorus.mk y) =
          y + (domainLift d .torus (FlatTorus.mk y) - y) by abel]
        exact hgm_per rfl m y _ (domainLift_sub_mem_integerLattice y)
    have hgm_supp : ∃ K₁ : Set (DomainType d k), IsCompact K₁ ∧
        ∀ m x, x ∉ K₁ → gm m x = 0 := by
      cases k with
      | torus =>
        exact ⟨Set.univ, isCompact_univ_domainType_torus d, fun _ _ hx ↦ (hx trivial).elim⟩
      | euclidean =>
        obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall (0 : DomainType d .euclidean)
        refine ⟨closedBall (0 : DomainType d .euclidean) (max R₀ 0 + 1),
          isCompact_closedBall_domainType_euclidean d _, fun m x hx ↦ ?_⟩
        change gm_tilde m (domainLift d .euclidean x) = 0
        dsimp only [gm_tilde]; rw [convolution_def]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
        by_cases hq : q ∈ Function.support ((flowSpaceBump d m).normed volume)
        · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hq
          have hq1 : dist q 0 ≤ 1 := by
            rw [dist_zero_right]; exact hq.le.trans (by
              simp only [flowSpaceBump, ContDiffBump.rOut_shrinking]
              exact div_le_self zero_le_one (by linarith))
          have hxq_not : domainMk d .euclidean (domainLift d .euclidean x - q) ∉ K₀ := fun hm ↦ by
            have h1 := mem_closedBall.mp (hR₀ hm)
            have h2 : dist x (domainMk d .euclidean (domainLift d .euclidean x - q)) ≤ 1 := by
              have hd := dist_domainMk_euclidean (domainLift d .euclidean x)
                (domainLift d .euclidean x - q)
              rw [domainMk_domainLift] at hd
              rwa [hd, dist_eq_norm, sub_sub_cancel, ← dist_zero_right q]
            exact hx (mem_closedBall.mpr
              ((dist_triangle x _ 0).trans (by linarith [le_max_left R₀ 0])))
          have hg0 : gtilde (domainLift d .euclidean x - q) = 0 := hg₀_supp _ hxq_not
          dsimp only; rw [hg0, map_zero]; rfl
        · simp [Function.notMem_support.mp hq]
    rcases hgm_supp with ⟨K₁, hK₁, hK₁_supp⟩
    have hgm_zero : ∀ m : ℕ, (ρ t).integral (gm m) = 0 := fun m ↦ by
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
      rw [zero_add]
      let L_v : ℝ≥0 := (vClamped_lip_bound hv T₀).choose
      let C_op : ℝ := (g₀.lipConst + 1) * Real.exp ((L_v : ℝ) * (T - t₀)) * (R + 1) * (t - t₀ + 1)
      have hC_op : 0 < C_op := by
        have := g₀.lipConst_nonneg; have : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1; positivity
      obtain ⟨N, hN⟩ := exists_norm_smoothClampedVel_sub_le hv T₀ (ε := ε / C_op) (div_pos hε hC_op)
      obtain ⟨φ, hφ_test, hφ_t, hop_bd⟩ := backwardFlow_testFun_bound hv ht T₀ hT₀_coe N
        g₀.lipConst_nonneg (gm_tilde m) ((hgm_smooth m).of_le (by simp))
        (hgtilde_lip.normed_convolution (flowSpaceBump d m))
        (fun hk y z hz ↦ hgm_per hk m y z hz) hK₁ (hK₁_supp m) (hN N le_rfl)
      have hint_op : IntervalIntegrable (fun s ↦ |(ρ s).integral (weakTransportOp k v φ s)|)
          volume t₀ t := by
        rcases hφ_test.2 with ⟨Kφ, hKφ, hKφ_supp⟩
        exact (continuousOn_integral_of_isCompact_support ht₀T hKφ
          (continuous_weakTransportOp hv hφ_test)
          (fun s hs x hx ↦ weakTransportOp_eq_zero_of_notMem v ht₀T_lt hφ_test hKφ hKφ_supp hs hx)
          ((hμ.1.sub hmild.1).mono (Set.Icc_subset_Icc_right ht.2)) continuousOn_id
          (fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
          (fun s hs ↦ hρ_tv s ⟨hs.1, hs.2.trans ht.2⟩)).abs.intervalIntegrable_of_Icc
            (μ := volume) ht_lt.le
      let M_int : ℝ := g₀.lipConst * Real.exp ((L_v : ℝ) * (T - t₀)) * (ε / C_op)
      have hM0 : 0 ≤ M_int := by have := g₀.lipConst_nonneg; positivity
      have hR0 : 0 ≤ R := (ρ t₀).tvNorm_nonneg.trans (hρ_tv t₀ (left_mem_Icc.mpr ht₀T))
      calc |(ρ t).integral (gm m)| = |(ρ t).integral (φ t)| := by
            rw [show φ t = gm m from funext hφ_t]
        _ ≤ ∫ s in t₀..t, |(ρ s).integral (weakTransportOp k v φ s)| := hρ_weak φ hφ_test
        _ ≤ ∫ _ in t₀..t, R * M_int := intervalIntegral.integral_mono_on ht_lt.le hint_op
            intervalIntegrable_const fun s hs ↦
              ((ρ s).abs_integral_le_tvNorm_mul hM0 (hop_bd s hs)).trans
                (mul_le_mul_of_nonneg_right (hρ_tv s ⟨hs.1, hs.2.trans ht.2⟩) hM0)
        _ = (t - t₀) * (R * M_int) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ C_op * (ε / C_op) := by
            have htt : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
            have hmul : g₀.lipConst * Real.exp ((L_v : ℝ) * (T - t₀)) * R * (t - t₀) ≤ C_op := by
              have := g₀.lipConst_nonneg; dsimp only [C_op]; gcongr <;> linarith
            exact (show (t - t₀) * (R * M_int) =
              (g₀.lipConst * Real.exp ((L_v : ℝ) * (T - t₀)) * R * (t - t₀)) * (ε / C_op)
              from by dsimp only [M_int]; ring).trans_le
                (mul_le_mul_of_nonneg_right hmul (div_nonneg hε.le hC_op.le))
        _ = ε := mul_div_cancel₀ ε hC_op.ne'
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    rw [zero_add]
    have hR0 : 0 ≤ R := (ρ t₀).tvNorm_nonneg.trans (hρ_tv t₀ (left_mem_Icc.mpr ht₀T))
    obtain ⟨m, hm⟩ := ((Metric.tendstoUniformly_iff.mp
      (ContDiffBump.tendstoUniformly_normed_convolution
        (μ := (volume : Measure (EuclideanDomain d)))
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hgtilde_lip.uniformContinuous))
      (ε / (R + 1)) (by positivity)).exists
    have hgm_cont : Continuous (gm m) := by
      have hq : IsQuotientMap (domainMk d k) := by
        cases k with
        | euclidean => exact IsQuotientMap.id
        | torus => exact QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
      rw [hq.continuous_iff, show gm m ∘ domainMk d k = gm_tilde m from funext (hgm_mk m)]
      exact (hgm_smooth m).continuous
    have hdiff_pt : ∀ x : DomainType d k, |g₀ x - gm m x| ≤ ε / (R + 1) := fun x ↦ by
      rw [show g₀ x = gtilde (domainLift d k x) by simp [gtilde, domainMk_domainLift],
        show gm m x = gm_tilde m (domainLift d k x) from rfl, ← Real.dist_eq]
      exact (hm (domainLift d k x)).le
    have hgm_bdd : ∃ C, ∀ x, |gm m x| ≤ C := ⟨‖g₀‖ + ε / (R + 1), fun x ↦ by
      have h1 := hdiff_pt x; rw [abs_sub_comm] at h1
      have h2 : |g₀ x| ≤ ‖g₀‖ := by simpa [Real.norm_eq_abs] using g₀.norm_apply_le x
      linarith [abs_sub_abs_le_abs_sub (gm m x) (g₀ x)]⟩
    have hsub : (ρ t).integral g₀ = (ρ t).integral (fun x ↦ g₀ x - gm m x) := by
      have h1 := integral_boundedContinuous_sub (ρ t) g₀.continuous.measurable
        ⟨‖g₀‖, fun x ↦ g₀.norm_apply_le x⟩ hgm_cont.measurable hgm_bdd
      rwa [hgm_zero m, sub_zero] at h1
    rw [hsub]
    exact ((ρ t).abs_integral_le_tvNorm_mul (by positivity) hdiff_pt).trans
      ((mul_le_mul_of_nonneg_right ((hρ_tv t ht).trans (by linarith)) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity)))
  have hfinish : ∀ {k' : DomainKind} (ρ₀ : FortetMourierMeasure (DomainType d k'))
      (hc : ∀ g₀ : BoundedLipschitzMap (DomainType d k') ℝ,
        (∃ K₀ : Set (DomainType d k'), IsCompact K₀ ∧ ∀ x ∉ K₀, g₀ x = 0) →
        ρ₀.integral g₀ = 0) (g₀ : BoundedLipschitzMap (DomainType d k') ℝ),
      ρ₀.integral g₀ = 0 := by
    intro k' ρ₀ hc g₀
    cases k' with
    | torus =>
      exact hc g₀ ⟨Set.univ, isCompact_univ_domainType_torus d, fun _ hx ↦ (hx trivial).elim⟩
    | euclidean =>
      let g_r : ℕ → BoundedLipschitzMap (DomainType d .euclidean) ℝ := fun r ↦
        g₀ * BoundedLipschitzMap.cutoffBall 0 (r : ℝ)
      have hg_r_zero : ∀ r : ℕ, ρ₀.integral (g_r r) = 0 := fun r ↦
        hc (g_r r) ⟨closedBall (0 : DomainType d .euclidean) ((r : ℝ) + 1),
          isCompact_closedBall_domainType_euclidean d _, fun x hx ↦ by
            dsimp only [g_r]; rw [BoundedLipschitzMap.mul_apply,
              BoundedLipschitzMap.cutoffBall_eq_zero_of_notMem_ball 0 (r : ℝ)
                (fun hb ↦ hx (ball_subset_closedBall hb)), mul_zero]⟩
      have hpart : ∀ (m₀ : Measure (DomainType d .euclidean)) [IsFiniteMeasure m₀],
          Tendsto (fun r : ℕ ↦ ∫ x, (g_r r) x ∂m₀) atTop (𝓝 (∫ x, g₀ x ∂m₀)) := fun m₀ _ ↦
        tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g₀‖)
          (fun r ↦ (g_r r).continuous.aestronglyMeasurable) (integrable_const _)
          (fun r ↦ Eventually.of_forall fun x ↦ by
            dsimp only [g_r]; rw [Real.norm_eq_abs, BoundedLipschitzMap.mul_apply, abs_mul]
            exact (mul_le_mul (g₀.norm_apply_le x) (by
              rw [abs_of_nonneg (BoundedLipschitzMap.cutoffBall_nonneg 0 (r : ℝ) x)]
              exact BoundedLipschitzMap.cutoffBall_le_one 0 (r : ℝ) x)
              (abs_nonneg _) (norm_nonneg g₀)).trans_eq (mul_one _))
          (Eventually.of_forall fun x ↦ by
            obtain ⟨N, hN⟩ := exists_nat_ge (dist x (0 : DomainType d .euclidean))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩)
            dsimp only [g_r]; rw [BoundedLipschitzMap.mul_apply,
              BoundedLipschitzMap.cutoffBall_eq_one_of_mem_closedBall 0 (r : ℝ)
                (mem_closedBall.mpr (hN.trans (by exact_mod_cast hr))), mul_one])
      have htend : Tendsto (fun r : ℕ ↦ ρ₀.integral (g_r r)) atTop (𝓝 (ρ₀.integral g₀)) := by
        simp_rw [FortetMourierMeasure.integral_def]; exact (hpart _).sub (hpart _)
      exact tendsto_nhds_unique (htend.congr fun r ↦ hg_r_zero r) tendsto_const_nhds
  exact hfinish (ρ t) hcompact_case g

end Papers.arxiv_2501_18026

end
