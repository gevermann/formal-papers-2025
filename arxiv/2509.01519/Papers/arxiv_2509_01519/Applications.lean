module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.DissipativeStability
public import Papers.arxiv_2509_01519.SolutionMeasurability
public import Papers.arxiv_2509_01519.WeakIrreducibility

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.SetTheory.Descriptive.Vitali

/-!
# Weak Irreducibility Under Weak Dissipativity and Nonlinear Delay Example

This module completes the formalization of Section 3 of Hao Yang and Jian Wang, *Weak
irreducibility of stochastic delay differential equation driven by pure jump noise*
(`arXiv:2509.01519`):

1. `assumptionA_of_weakDissipative`: under `(H1)`, `(H2)`, parameter stability
   ($\bar\lambda_2 - 2r - \bar\lambda_1 \mu_2^{(2r)} \ge 0$ and
   $\bar K_2 - \bar K_1 \mu_1^{(2r)} \ge 0$), symmetry of $\nu$, and $f(0) = 0$, the global
   solutions `fullSolution`, `smallJumpSolution`, and `detSolution` satisfy `AssumptionA`.
2. `weakIrreducibility_to_zero_of_weakDissipative` and
   `weakIrreducibility_to_zero_ball_of_weakDissipative`: **Proposition 3.1** (`\label{prop 1}`),
   establishing weak irreducibility (`IsWeaklyIrreducibleTo`) to $0 \in D_r$.
3. Section 3 Example (`8-31.tex`, Eq. `(3.13)`):
   $$dx(t) = \Big[c - 2x(t) - 2x^3(t) +
     \int_{-\infty}^0 x^2(t+\theta)\,d\mu_1(\theta)\Big]\,dt + dL(t),$$
   verifying cylindrical measurability (`measurable_exampleDrift`), local Lipschitz continuity
   `(H1)` (`isLocalLipschitz_exampleDrift`), weak dissipativity `(H2)`
   (`weakDissipativeData_exampleDrift`), weak irreducibility to $0 \in D_r$ when $c = 0$
   (`example_weakIrreducibility_to_zero`), and the nonzero stationary equilibrium counterexample
   (`example_nonzero_offset_stationary_point`) showing why $f(0) = 0$ (i.e., $c = 0$) is
   necessary for `(A1-1)` when $c = 1$ as printed in Eq. `(3.13)`.
4. Non-separability of $D_r$ (`not_separableSpace_expCadlagPath`), strict inclusion of the
   cylindrical $\sigma$-algebra inside the uniform Borel $\sigma$-algebra
   (`cylindricalMeasurableSpace_lt_borel`), non-measurability of drift compositions for merely
   uniform-Borel drifts (`exists_borel_drift_not_aestronglyMeasurable_segment`), and Bochner
   integrand non-measurability on open Vitali neighborhoods of $0 \in D_1$
   (`exists_open_nhds_zero_bochner_resolvent_eq_zero`).
5. `nonvacuity_proposition31`: explicit non-zero symmetric pure-jump Poisson witness confirming
   simultaneous satisfiability of all hypotheses of Proposition 3.1.
-/

public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### Proposition 3.1: Weak irreducibility under weak dissipativity -/

section Proposition31

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {r : ℝ}

private lemma forcedDelaySol_segment_eval_zero (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) :
    (fun s : ℝ≥0 ↦ segment ξ (forcedDelaySol r f ξ w) s ⟨0, le_rfl⟩) =
      forcedDelaySol r f ξ w := by
  have hy := forcedDelaySol_spec hr hf hf_meas hd hstab ξ hw hw0
  have hy0 : forcedDelaySol r f ξ w 0 = ξ ⟨0, le_rfl⟩ := hy.at_zero hw0
  funext s
  rw [segment_apply hy.1 hy0 s ⟨0, le_rfl⟩]
  have hadd : (s : ℝ) + ((⟨0, le_rfl⟩ : NonposReal) : ℝ) = (s : ℝ) := add_zero _
  rw [hadd, splicePath_of_nonneg ξ hy0 (NNReal.coe_nonneg s)]
  rfl

/-- Under `(H1)`, `(H2)`, `hd.IsStable`, symmetry `(A0)` of $\nu$, and $f(0) = 0$, the global
solutions `fullSolution`, `smallJumpSolution`, and `detSolution` satisfy `AssumptionA`. -/
theorem assumptionA_of_weakDissipative {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hf0 : f 0 = 0) (hd : WeakDissipativeData r f) (hstab : hd.IsStable) :
    AssumptionA P N ν f (fullSolution r f N ν) (fun ε ↦ smallJumpSolution r f N ν ε)
      (detSolution r f) := by
  refine
    { symmetric_nu := hsym
      full_isForcedDelaySol := fun ξ ω ↦ ?_
      smallJump_isForcedDelaySol := fun {_} _ ξ ω ↦ ?_
      det_isForcedDelaySol := fun ξ ↦ ?_
      unique_on_Iic := fun _ {_ _ _ _} {_} hw₁0 hw₂0 hw_eq hy₁ hy₂ ↦
        hy₁.eq_on_Iic hr hf hf_meas hw₁0 hw₂0 hw_eq hy₂
      measurable_full := fun ξ t _ hs ↦
        (measurable_const.prodMk measurable_id)
          (measurable_fullSolution hprm.measurable ν hr hf hf_meas hd hstab ξ hs)
      adapted_smallJump := fun {_} hε ξ ↦
        adapted_smallJumpSolution ν hr hf hf_meas hd hstab hε ξ
      det_tendsto_zero := detSolution_tendsto_zero hr hf hf_meas hf0 hd hstab
      smallJump_tendstoInMeasure := fun t _ ξ ↦ ?_ }
  · simp_rw [fullSolution_apply]
    rw [forcedDelaySol_segment_eval_zero hr hf hf_meas hd hstab ξ
      (isCadlag_levyProcess N ν ω) (levyProcess_zero N ν ω)]
    exact ⟨forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_levyProcess N ν ω) (levyProcess_zero N ν ω), fun _ ↦ rfl⟩
  · simp_rw [smallJumpSolution_apply]
    rw [forcedDelaySol_segment_eval_zero hr hf hf_meas hd hstab ξ
      (isCadlag_smallJumpLevy N ν _ ω) (smallJumpLevy_zero N ν _ ω)]
    exact ⟨forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_smallJumpLevy N ν _ ω) (smallJumpLevy_zero N ν _ ω), fun _ ↦ rfl⟩
  · simp_rw [detSolution_apply]
    have hcad0 : IsCadlag (0 : ℝ≥0 → Euc n) := IsCadlag.const (c := (0 : Euc n))
    rw [forcedDelaySol_segment_eval_zero hr hf hf_meas hd hstab ξ hcad0 rfl]
    exact ⟨forcedDelaySol_spec hr hf hf_meas hd hstab ξ hcad0 rfl, fun _ ↦ rfl⟩
  · rw [tendstoInMeasure_iff_norm]
    intro δ hδ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (smallJumpSolution_tendstoInMeasure hν hprm hr hf hf_meas hd hstab ξ t (half_pos hδ))
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun ε ↦ measure_mono fun ω (hω : δ ≤ _) ↦
        lt_of_lt_of_le (half_lt_self hδ) hω)

/-- **Proposition 3.1** (`arXiv:2509.01519`, Section 3):
assume `(H1)`, `(H2)`, symmetry of $\nu$, $\bar\lambda_2 - 2r - \bar\lambda_1\mu_2^{(2r)} \ge 0$,
$\bar K_2 - \bar K_1\mu_1^{(2r)} \ge 0$, and $f(0) = 0$. Then the global solution family
$\{x^\xi\}_{\xi \in D_r}$ is weakly irreducible to $0 \in D_r$
(`IsWeaklyIrreducibleTo P (fullSolution r f N ν) 0`). -/
theorem weakIrreducibility_to_zero_of_weakDissipative {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hf0 : f 0 = 0) (hd : WeakDissipativeData r f) (hstab : hd.IsStable) :
    IsWeaklyIrreducibleTo P (fullSolution r f N ν) 0 :=
  weakIrreducibility_to_zero hν hprm
    (assumptionA_of_weakDissipative hν hsym hprm hr hf hf_meas hf0 hd hstab)

/-- Corollary of Proposition 3.1 for open balls $B(0, \kappa) \subset D_r$ ($\kappa > 0$). -/
theorem weakIrreducibility_to_zero_ball_of_weakDissipative {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hf0 : f 0 = 0) (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    (ξ : ExpCadlagPath n r) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) :
    0 < resolvent P (fullSolution r f N ν) lam ξ (Metric.ball 0 κ) :=
  weakIrreducibility_to_zero_of_weakDissipative hν hsym hprm hr hf hf_meas hf0 hd hstab
    ξ (Metric.ball 0 κ) Metric.isOpen_ball (Metric.mem_ball_self hκ) lam hlam

end Proposition31

/-! ### Section 3 Example: Nonlinear distributed-delay cubic drift -/

section NonlinearExample

/-- Nonlinear distributed-delay drift (`arXiv:2509.01519`, Section 3, Eq. `(3.13)` with
general offset parameter $c \in \mathbb{R}$):
$$f_{c, \mu_1}(\varphi) = c - 2\varphi(0) - 2\varphi(0)^3 +
  \int_{(-\infty, 0]} \varphi(\theta)^2 \, d\mu_1(\theta) \in \mathbb{R}^1.$$
Equation `(3.13)` sets $c = 1$; setting $c = 0$ yields $f_{0, \mu_1}(0) = 0$. -/
noncomputable def exampleDrift {r : ℝ} (c : ℝ) (μ1 : Measure NonposReal)
    (φ : ExpCadlagPath 1 r) : Euc 1 :=
  EuclideanSpace.single 0
    (c - 2 * φ ⟨0, le_rfl⟩ 0 - 2 * (φ ⟨0, le_rfl⟩ 0) ^ 3 +
      ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1)

@[simp] theorem exampleDrift_apply {r : ℝ} (c : ℝ) (μ1 : Measure NonposReal)
    (φ : ExpCadlagPath 1 r) :
    exampleDrift c μ1 φ 0 =
      c - 2 * φ ⟨0, le_rfl⟩ 0 - 2 * (φ ⟨0, le_rfl⟩ 0) ^ 3 +
        ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 := by
  simp [exampleDrift]

@[simp] theorem exampleDrift_zero_eq_single {r : ℝ} (c : ℝ) (μ1 : Measure NonposReal) :
    exampleDrift (r := r) c μ1 0 = EuclideanSpace.single 0 c := by
  simp [exampleDrift]

private lemma euc1_norm_eq_abs (x : Euc 1) : ‖x‖ = |x 0| := by
  have hx : x = EuclideanSpace.single 0 (x 0) := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hx]
  simp [Real.norm_eq_abs]

private lemma euc1_norm_sq_eq (x : Euc 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [euc1_norm_eq_abs, sq_abs]

private lemma euc1_inner_eq (x y : Euc 1) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_single_euc1 (a : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) a‖ = |a| := by
  simp [Real.norm_eq_abs]

private lemma continuous_single_euc1 :
    Continuous (fun a : ℝ ↦ EuclideanSpace.single (0 : Fin 1) a) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb ↦ ?_⟩
  have hsub : EuclideanSpace.single (0 : Fin 1) b - EuclideanSpace.single 0 a =
      EuclideanSpace.single 0 (b - a) := by ext i; fin_cases i; simp
  rw [dist_eq_norm, hsub, norm_single_euc1]
  simpa [Real.dist_eq] using hb

private lemma norm_apply_le_exp_neg_mul {r : ℝ} (φ : ExpCadlagPath 1 r) (θ : NonposReal) :
    ‖φ θ‖ ≤ Real.exp (-r * (θ : ℝ)) * ‖φ‖ := by
  calc ‖φ θ‖ = Real.exp (-r * (θ : ℝ)) * (Real.exp (r * (θ : ℝ)) * ‖φ θ‖) := by
        rw [← mul_assoc, ← Real.exp_add]
        have h0 : -r * (θ : ℝ) + r * (θ : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-r * (θ : ℝ)) * ‖φ‖ :=
        mul_le_mul_of_nonneg_left (ExpCadlagPath.exp_mul_norm_le_norm φ θ) (Real.exp_pos _).le

private lemma expMoment_nonneg (μ : Measure NonposReal) (κ : ℝ) :
    0 ≤ expMoment μ κ :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma hasExpMoment_dirac_zero (κ : ℝ) :
    HasExpMoment (Measure.dirac (⟨0, le_rfl⟩ : NonposReal)) κ :=
  integrable_dirac (by simp)

private lemma expMoment_dirac_zero (κ : ℝ) :
    expMoment (Measure.dirac (⟨0, le_rfl⟩ : NonposReal)) κ = 1 := by
  rw [expMoment_def]; simp

private lemma measurable_expCadlagPath {r : ℝ} (φ : ExpCadlagPath 1 r) :
    Measurable (φ : NonposReal → Euc 1) := by
  let approx : ℕ → NonposReal → NonposReal := fun m θ ↦
    ⟨min 0 (((⌊(θ : ℝ) * (2 : ℝ) ^ m⌋ : ℝ) + 1) / (2 : ℝ) ^ m), min_le_left _ _⟩
  refine measurable_of_tendsto_metrizable (f := fun m θ ↦ φ (approx m θ)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  · have h_disc : Measurable (fun k : ℤ ↦
        φ ⟨min 0 (((k : ℝ) + 1) / (2 : ℝ) ^ m), min_le_left _ _⟩) := Measurable.of_discrete
    exact h_disc.comp (Int.measurable_floor.comp (continuous_subtype_val.measurable.mul_const _))
  · have h_tend : Tendsto (fun m : ℕ ↦ approx m θ) atTop (𝓝[≥] θ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_subtype_rng.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_))
        (Eventually.of_forall fun m ↦ ?_)
      · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
        have hlo : (θ : ℝ) ≤ (approx m θ : ℝ) := by
          refine le_min θ.2 ?_
          rw [le_div_iff₀ (by positivity)]
          exact (Int.lt_floor_add_one _).le
        have hhi : (approx m θ : ℝ) ≤ (θ : ℝ) + (1 / 2 : ℝ) ^ m := by
          refine (min_le_right _ _).trans ?_
          have hfl : (⌊(θ : ℝ) * (2 : ℝ) ^ m⌋ : ℝ) ≤ (θ : ℝ) * (2 : ℝ) ^ m := Int.floor_le _
          rw [div_le_iff₀ (by positivity), one_div_pow,
            add_mul, div_mul_cancel₀ 1 (by positivity)]
          linarith
        have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
      · refine le_min θ.2 ?_
        rw [le_div_iff₀ (by positivity)]
        exact (Int.lt_floor_add_one _).le
    exact (continuousWithinAt_Ioi_iff_Ici.mp (φ.isCadlag.isRightContinuous θ)).tendsto.comp h_tend

private noncomputable def dyadicRightNonpos (m : ℕ) (k : ℤ) : NonposReal :=
  ⟨min 0 (((k : ℝ) + 1) / (2 : ℝ) ^ m), min_le_left _ _⟩

private def dyadicCellNonpos (m : ℕ) (k : ℤ) : Set NonposReal :=
  {θ : NonposReal | ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋ = k}

private lemma measurableSet_dyadicCellNonpos (m : ℕ) (k : ℤ) :
    MeasurableSet (dyadicCellNonpos m k) :=
  (measurableSet_singleton k).preimage
    (Int.measurable_floor.comp (continuous_subtype_val.measurable.mul_const _))

private lemma pairwise_disjoint_dyadicCellNonpos (m : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicCellNonpos m)) := by
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro θ h1 h2
  exact hne (h1.symm.trans h2)

private lemma iUnion_dyadicCellNonpos (m : ℕ) :
    (⋃ k : ℤ, dyadicCellNonpos m k) = Set.univ := by
  ext θ
  simp only [Set.mem_iUnion, dyadicCellNonpos, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨_, rfl⟩

private lemma le_dyadicRightNonpos {m : ℕ} {k : ℤ} {θ : NonposReal}
    (hθ : θ ∈ dyadicCellNonpos m k) :
    (θ : ℝ) ≤ (dyadicRightNonpos m k : ℝ) := by
  dsimp only [dyadicRightNonpos]
  refine le_min θ.2 ?_
  rw [le_div_iff₀ (by positivity)]
  have hlt : (θ : ℝ) * (2 : ℝ) ^ m < (k : ℝ) + 1 := by
    rw [← hθ]; exact Int.lt_floor_add_one _
  exact hlt.le

private lemma dyadicRightNonpos_le_add {m : ℕ} {k : ℤ} {θ : NonposReal}
    (hθ : θ ∈ dyadicCellNonpos m k) :
    (dyadicRightNonpos m k : ℝ) ≤ (θ : ℝ) + (1 / 2 : ℝ) ^ m := by
  refine (min_le_right _ _).trans ?_
  have hfl : (k : ℝ) ≤ (θ : ℝ) * (2 : ℝ) ^ m := by
    rw [← hθ]; exact Int.floor_le _
  rw [div_le_iff₀ (by positivity), one_div_pow,
    add_mul, div_mul_cancel₀ 1 (by positivity)]
  linarith

/-- Cylindrical Borel measurability of `exampleDrift c μ1` whenever `0 < r` and
$\mu_1 \in M_{2r}$. -/
theorem measurable_exampleDrift {r : ℝ} (hr : 0 < r) (c : ℝ)
    {μ1 : Measure NonposReal} [IsProbabilityMeasure μ1] (hμ1 : HasExpMoment μ1 (2 * r)) :
    Measurable[cylindricalMeasurableSpace 1 r] (exampleDrift (r := r) c μ1) := by
  have heval_meas : ∀ q : NonposReal,
      Measurable[cylindricalMeasurableSpace 1 r] (fun φ : ExpCadlagPath 1 r ↦ φ q 0) := by
    intro q
    have hq : Measurable[cylindricalMeasurableSpace 1 r] (fun φ : ExpCadlagPath 1 r ↦ φ q) :=
      measurable_iff_comap_le.mpr
        (le_iSup (fun θ : NonposReal ↦
          MeasurableSpace.comap (fun φ : ExpCadlagPath 1 r ↦ φ θ) inferInstance) q)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hq
  let approxInt : ℕ → ExpCadlagPath 1 r → ℝ := fun m φ ↦
    (∑' k : ℤ, μ1 (dyadicCellNonpos m k) *
      ENNReal.ofReal ((φ (dyadicRightNonpos m k) 0) ^ 2)).toReal
  have h_approx_meas : ∀ m : ℕ, Measurable[cylindricalMeasurableSpace 1 r] (approxInt m) := by
    intro m
    refine Measurable.ennreal_toReal ?_
    have heq : (fun φ : ExpCadlagPath 1 r ↦ ∑' k : ℤ, μ1 (dyadicCellNonpos m k) *
        ENNReal.ofReal ((φ (dyadicRightNonpos m k) 0) ^ 2)) =
        fun φ ↦ ⨆ s : Finset ℤ, ∑ k ∈ s, μ1 (dyadicCellNonpos m k) *
          ENNReal.ofReal ((φ (dyadicRightNonpos m k) 0) ^ 2) := by
      funext φ; exact tsum_eq_iSup_sum
    rw [heq]
    refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦ ?_
    exact (ENNReal.measurable_ofReal.comp
      ((heval_meas (dyadicRightNonpos m k)).pow_const 2)).const_mul _
  have h_approx_eq : ∀ (m : ℕ) (φ : ExpCadlagPath 1 r),
      approxInt m φ =
        ∫ θ : NonposReal, (φ (dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) 0) ^ 2 ∂μ1 := by
    intro m φ
    let g : NonposReal → ℝ := fun θ ↦ (φ (dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) 0) ^ 2
    have hg_nonneg : ∀ θ : NonposReal, 0 ≤ g θ := fun _ ↦ sq_nonneg _
    have hg_bdd : ∀ θ : NonposReal, ‖g θ‖ ≤ ‖φ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
      intro θ
      rw [Real.norm_of_nonneg (hg_nonneg θ)]
      set q := dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋
      have hθ_le : (θ : ℝ) ≤ (q : ℝ) := le_dyadicRightNonpos (k := ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) rfl
      have h1 : |φ q 0| ≤ Real.exp (-r * (q : ℝ)) * ‖φ‖ := by
        rw [← euc1_norm_eq_abs]; exact norm_apply_le_exp_neg_mul φ q
      have h2 : Real.exp (-r * (q : ℝ)) ≤ Real.exp (-r * (θ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (φ q 0) ^ 2 = |φ q 0| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.exp (-r * (θ : ℝ)) * ‖φ‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _)
              (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
        _ = ‖φ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            have hexp : Real.exp (↑(2 : ℕ) * (-r * (θ : ℝ))) =
                Real.exp (-(2 * r) * (θ : ℝ)) := by
              congr 1; push_cast; ring
            rw [hexp, mul_comm]
    have hg_meas : Measurable g := by
      refine Measurable.pow_const ?_ 2
      have h_disc : Measurable (fun k : ℤ ↦ φ (dyadicRightNonpos m k) 0) := Measurable.of_discrete
      exact h_disc.comp (Int.measurable_floor.comp (continuous_subtype_val.measurable.mul_const _))
    have hg_int : Integrable g μ1 :=
      (hμ1.const_mul (‖φ‖ ^ 2)).mono' hg_meas.aestronglyMeasurable
        (Eventually.of_forall hg_bdd)
    have h_sum_int : HasSum (fun k : ℤ ↦ ∫ θ in dyadicCellNonpos m k, g θ ∂μ1)
        (∫ θ : NonposReal, g θ ∂μ1) := by
      have hu := hasSum_integral_iUnion (measurableSet_dyadicCellNonpos m)
        (pairwise_disjoint_dyadicCellNonpos m) hg_int.integrableOn
      rwa [iUnion_dyadicCellNonpos, Measure.restrict_univ] at hu
    have h_term_eq : ∀ k : ℤ,
        (∫ θ in dyadicCellNonpos m k, g θ ∂μ1) =
          (μ1 (dyadicCellNonpos m k) *
            ENNReal.ofReal ((φ (dyadicRightNonpos m k) 0) ^ 2)).toReal := by
      intro k
      have hcongr : EqOn g (fun _ ↦ (φ (dyadicRightNonpos m k) 0) ^ 2) (dyadicCellNonpos m k) := by
        intro θ hθ
        dsimp only [g, dyadicCellNonpos] at hθ ⊢
        rw [hθ]
      rw [setIntegral_congr_fun (measurableSet_dyadicCellNonpos m k) hcongr,
        MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        mul_comm]
    simp_rw [h_term_eq] at h_sum_int
    dsimp only [approxInt]
    rw [ENNReal.tsum_toReal_eq (fun k ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)]
    exact h_sum_int.tsum_eq
  have h_tendsto : ∀ φ : ExpCadlagPath 1 r,
      Tendsto (fun m : ℕ ↦ approxInt m φ) atTop (𝓝 (∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1)) := by
    intro φ
    simp_rw [h_approx_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun θ : NonposReal ↦ ‖φ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ))) ?_
      (hμ1.const_mul (‖φ‖ ^ 2)) ?_ ?_
    · intro m
      refine (Measurable.pow_const ?_ 2).aestronglyMeasurable
      have h_disc : Measurable (fun k : ℤ ↦ φ (dyadicRightNonpos m k) 0) := Measurable.of_discrete
      exact h_disc.comp (Int.measurable_floor.comp (continuous_subtype_val.measurable.mul_const _))
    · intro m
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      set q := dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋
      have hθ_le : (θ : ℝ) ≤ (q : ℝ) := le_dyadicRightNonpos (k := ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) rfl
      have h1 : |φ q 0| ≤ Real.exp (-r * (q : ℝ)) * ‖φ‖ := by
        rw [← euc1_norm_eq_abs]; exact norm_apply_le_exp_neg_mul φ q
      have h2 : Real.exp (-r * (q : ℝ)) ≤ Real.exp (-r * (θ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (φ q 0) ^ 2 = |φ q 0| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.exp (-r * (θ : ℝ)) * ‖φ‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _)
              (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
        _ = ‖φ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            have hexp : Real.exp (↑(2 : ℕ) * (-r * (θ : ℝ))) =
                Real.exp (-(2 * r) * (θ : ℝ)) := by
              congr 1; push_cast; ring
            rw [hexp, mul_comm]
    · refine Eventually.of_forall fun θ ↦ ?_
      have h_grid_tend : Tendsto (fun m : ℕ ↦ dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋)
          atTop (𝓝[≥] θ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_subtype_rng.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_))
          (Eventually.of_forall fun m ↦ le_dyadicRightNonpos (k := ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) rfl)
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
        have hlo : (θ : ℝ) ≤ (dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋ : ℝ) :=
          le_dyadicRightNonpos (k := ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) rfl
        have hhi : (dyadicRightNonpos m ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋ : ℝ) ≤ (θ : ℝ) + (1 / 2 : ℝ) ^ m :=
          dyadicRightNonpos_le_add (k := ⌊(θ : ℝ) * (2 : ℝ) ^ m⌋) rfl
        have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
      have h_eval0 : Continuous (fun x : Euc 1 ↦ (x 0) ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2)
      exact h_eval0.continuousAt.tendsto.comp
        ((continuousWithinAt_Ioi_iff_Ici.mp (φ.isCadlag.isRightContinuous θ)).tendsto.comp
          h_grid_tend)
  let _ : MeasurableSpace (ExpCadlagPath 1 r) := cylindricalMeasurableSpace 1 r
  have h_int_meas : Measurable
      (fun φ : ExpCadlagPath 1 r ↦ ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1) :=
    measurable_of_tendsto_metrizable (f := approxInt) h_approx_meas (tendsto_pi_nhds.mpr h_tendsto)
  have h_scalar : Measurable[cylindricalMeasurableSpace 1 r]
      (fun φ : ExpCadlagPath 1 r ↦
        c - 2 * φ ⟨0, le_rfl⟩ 0 - 2 * (φ ⟨0, le_rfl⟩ 0) ^ 3 +
          ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1) :=
    (((measurable_const.sub (measurable_const.mul (heval_meas ⟨0, le_rfl⟩))).sub
      (measurable_const.mul ((heval_meas ⟨0, le_rfl⟩).pow_const 3))).add h_int_meas)
  exact continuous_single_euc1.measurable.comp h_scalar

/-- Local Lipschitz condition `(H1)` for `exampleDrift c μ1` whenever `0 < r` and
$\mu_1 \in M_{2r}$. -/
theorem isLocalLipschitz_exampleDrift {r : ℝ} (_hr : 0 < r) (c : ℝ)
    {μ1 : Measure NonposReal} (hμ1 : HasExpMoment μ1 (2 * r)) :
    IsLocalLipschitzDrift r (exampleDrift (r := r) c μ1) := by
  intro k hk
  let L : ℝ := 2 + 6 * k ^ 2 + 2 * k * expMoment μ1 (2 * r)
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; have := expMoment_nonneg μ1 (2 * r); positivity
  refine ⟨L ^ 2, sq_nonneg L, fun φ ψ hφ hψ ↦ ?_⟩
  have hφ0 : |φ ⟨0, le_rfl⟩ 0| ≤ k := by
    rw [← euc1_norm_eq_abs]; exact (ExpCadlagPath.norm_eval_zero_le_norm φ).trans hφ
  have hψ0 : |ψ ⟨0, le_rfl⟩ 0| ≤ k := by
    rw [← euc1_norm_eq_abs]; exact (ExpCadlagPath.norm_eval_zero_le_norm ψ).trans hψ
  have hd0 : |φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0| ≤ ‖φ - ψ‖ := by
    have h1 : |φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0| = ‖(φ - ψ) ⟨0, le_rfl⟩‖ := by
      rw [euc1_norm_eq_abs]; rfl
    rw [h1]; exact ExpCadlagPath.norm_eval_zero_le_norm (φ - ψ)
  have hcube : |(φ ⟨0, le_rfl⟩ 0) ^ 3 - (ψ ⟨0, le_rfl⟩ 0) ^ 3| ≤ 3 * k ^ 2 * ‖φ - ψ‖ := by
    set a := φ ⟨0, le_rfl⟩ 0
    set b := ψ ⟨0, le_rfl⟩ 0
    have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have hquad : |a ^ 2 + a * b + b ^ 2| ≤ 3 * k ^ 2 := by
      calc |a ^ 2 + a * b + b ^ 2|
          ≤ |a ^ 2| + |a * b| + |b ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg b),
              sq_abs, sq_abs, abs_mul]
        _ ≤ k ^ 2 + k * k + k ^ 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
        _ = 3 * k ^ 2 := by ring
    rw [hfac, abs_mul]
    calc |a - b| * |a ^ 2 + a * b + b ^ 2| ≤ ‖φ - ψ‖ * (3 * k ^ 2) :=
          mul_le_mul hd0 hquad (abs_nonneg _) (norm_nonneg _)
      _ = 3 * k ^ 2 * ‖φ - ψ‖ := by ring
  have hint_φ := integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 2) zero_lt_two
    (by simpa using hμ1) φ
  have hint_ψ := integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 2) zero_lt_two
    (by simpa using hμ1) ψ
  have hint_φ' : Integrable (fun θ : NonposReal ↦ (φ θ 0) ^ 2) μ1 := by
    simpa [euc1_norm_sq_eq] using hint_φ
  have hint_ψ' : Integrable (fun θ : NonposReal ↦ (ψ θ 0) ^ 2) μ1 := by
    simpa [euc1_norm_sq_eq] using hint_ψ
  have hint_diff : |∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 - ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1| ≤
      2 * k * expMoment μ1 (2 * r) * ‖φ - ψ‖ := by
    rw [← integral_sub hint_φ' hint_ψ']
    calc |∫ θ : NonposReal, ((φ θ 0) ^ 2 - (ψ θ 0) ^ 2) ∂μ1|
        ≤ ∫ θ : NonposReal, |(φ θ 0) ^ 2 - (ψ θ 0) ^ 2| ∂μ1 := abs_integral_le_integral_abs
      _ ≤ ∫ θ : NonposReal, (2 * k * ‖φ - ψ‖) * Real.exp (-(2 * r) * (θ : ℝ)) ∂μ1 := by
          refine integral_mono (hint_φ'.sub hint_ψ').abs (hμ1.const_mul _) fun θ ↦ ?_
          have hsub_θ : |φ θ 0 - ψ θ 0| ≤ Real.exp (-r * (θ : ℝ)) * ‖φ - ψ‖ := by
            have h1 : |φ θ 0 - ψ θ 0| = ‖(φ - ψ) θ‖ := by rw [euc1_norm_eq_abs]; rfl
            rw [h1]; exact norm_apply_le_exp_neg_mul (φ - ψ) θ
          have hφ_θ : |φ θ 0| ≤ Real.exp (-r * (θ : ℝ)) * k := by
            have h1 : |φ θ 0| = ‖φ θ‖ := (euc1_norm_eq_abs (φ θ)).symm
            rw [h1]
            exact (norm_apply_le_exp_neg_mul φ θ).trans
              (mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le)
          have hψ_θ : |ψ θ 0| ≤ Real.exp (-r * (θ : ℝ)) * k := by
            have h1 : |ψ θ 0| = ‖ψ θ‖ := (euc1_norm_eq_abs (ψ θ)).symm
            rw [h1]
            exact (norm_apply_le_exp_neg_mul ψ θ).trans
              (mul_le_mul_of_nonneg_left hψ (Real.exp_pos _).le)
          have hsum_θ : |φ θ 0 + ψ θ 0| ≤ Real.exp (-r * (θ : ℝ)) * (2 * k) := by
            linarith [abs_add_le (φ θ 0) (ψ θ 0)]
          have hfac : (φ θ 0) ^ 2 - (ψ θ 0) ^ 2 = (φ θ 0 - ψ θ 0) * (φ θ 0 + ψ θ 0) := by ring
          rw [hfac, abs_mul]
          calc |φ θ 0 - ψ θ 0| * |φ θ 0 + ψ θ 0|
              ≤ (Real.exp (-r * (θ : ℝ)) * ‖φ - ψ‖) * (Real.exp (-r * (θ : ℝ)) * (2 * k)) :=
                mul_le_mul hsub_θ hsum_θ (abs_nonneg _) (by positivity)
            _ = (2 * k * ‖φ - ψ‖) * Real.exp (-(2 * r) * (θ : ℝ)) := by
                have hexp : Real.exp (-r * (θ : ℝ)) * Real.exp (-r * (θ : ℝ)) =
                    Real.exp (-(2 * r) * (θ : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc (Real.exp (-r * (θ : ℝ)) * ‖φ - ψ‖) * (Real.exp (-r * (θ : ℝ)) * (2 * k))
                    = (2 * k * ‖φ - ψ‖) *
                        (Real.exp (-r * (θ : ℝ)) * Real.exp (-r * (θ : ℝ))) := by ring
                  _ = (2 * k * ‖φ - ψ‖) * Real.exp (-(2 * r) * (θ : ℝ)) := by rw [hexp]
      _ = 2 * k * expMoment μ1 (2 * r) * ‖φ - ψ‖ := by
          rw [integral_const_mul]; change (2 * k * ‖φ - ψ‖) * expMoment μ1 (2 * r) = _; ring
  have hdrift_norm : ‖exampleDrift c μ1 φ - exampleDrift c μ1 ψ‖ ≤ L * ‖φ - ψ‖ := by
    rw [euc1_norm_eq_abs, PiLp.sub_apply, exampleDrift_apply, exampleDrift_apply]
    have hdiff_eq :
        (c - 2 * φ ⟨0, le_rfl⟩ 0 - 2 * (φ ⟨0, le_rfl⟩ 0) ^ 3 +
          ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1) -
        (c - 2 * ψ ⟨0, le_rfl⟩ 0 - 2 * (ψ ⟨0, le_rfl⟩ 0) ^ 3 +
          ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1) =
        (-2 * (φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) +
          (-2 * ((φ ⟨0, le_rfl⟩ 0) ^ 3 - (ψ ⟨0, le_rfl⟩ 0) ^ 3))) +
          (∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 - ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1) := by ring
    rw [hdiff_eq]
    have htri := abs_add_le (-2 * (φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0))
      (-2 * ((φ ⟨0, le_rfl⟩ 0) ^ 3 - (ψ ⟨0, le_rfl⟩ 0) ^ 3))
    have htri2 := abs_add_le (-2 * (φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) +
      (-2 * ((φ ⟨0, le_rfl⟩ 0) ^ 3 - (ψ ⟨0, le_rfl⟩ 0) ^ 3)))
      (∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 - ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1)
    rw [abs_mul, abs_mul] at htri
    norm_num at htri htri2 ⊢
    dsimp only [L]
    linarith
  calc ‖exampleDrift c μ1 φ - exampleDrift c μ1 ψ‖ ^ 2
      ≤ (L * ‖φ - ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdrift_norm 2
    _ = L ^ 2 * ‖φ - ψ‖ ^ 2 := by ring

/-- Weak dissipativity data `(H2)` for `exampleDrift c μ1` (`arXiv:2509.01519`, Section 3,
Eq. `(3.13)`), with $\bar\lambda_1 = 0$, $\bar\lambda_2 = 3$, $\bar K_1 = 1$, $\bar K_2 = 2$,
$H(x, y) = (x - y)^2 (2x^2 + 2xy + 2y^2) \le 12(x^4 + y^4)$, and $q_1 = q_2 = 4$. -/
noncomputable def weakDissipativeData_exampleDrift {r : ℝ} (c : ℝ)
    {μ1 : Measure NonposReal} [IsProbabilityMeasure μ1]
    (hμ1 : HasExpMoment μ1 (max (2 * r) (4 * r))) :
    WeakDissipativeData r (exampleDrift (r := r) c μ1) where
  lam1 := 0
  lam2 := 3
  K1 := 1
  K2 := 2
  lam1_nonneg := le_rfl
  lam2_nonneg := by norm_num
  K1_nonneg := zero_le_one
  K2_nonneg := zero_le_two
  μ1 := μ1
  μ2 := Measure.dirac ⟨0, le_rfl⟩
  isProb_μ1 := inferInstance
  isProb_μ2 := Measure.dirac.isProbabilityMeasure
  H x y := (x 0 - y 0) ^ 2 * (2 * (x 0) ^ 2 + 2 * (x 0) * (y 0) + 2 * (y 0) ^ 2)
  K := 12
  q1 := 4
  q2 := 4
  K_nonneg := by norm_num
  q1_pos := by norm_num
  q2_pos := by norm_num
  expMoment_μ1 := hμ1
  expMoment_μ2 := hasExpMoment_dirac_zero (2 * r)
  continuous_H := by
    have hx : Continuous (fun p : Euc 1 × Euc 1 ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    have hy : Continuous (fun p : Euc 1 × Euc 1 ↦ p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    exact ((hx.sub hy).pow 2).mul
      (((continuous_const.mul (hx.pow 2)).add ((continuous_const.mul hx).mul hy)).add
        (continuous_const.mul (hy.pow 2)))
  H_nonneg x y := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith [sq_nonneg (x 0 + y 0), sq_nonneg (x 0), sq_nonneg (y 0)]
  H_self x := by simp
  H_growth x y := by
    have hpow4 : ∀ u : ℝ, u ^ (4 : ℕ) = (u ^ 2) ^ 2 := fun u ↦ by ring
    have h4x : ‖x‖ ^ (4 : ℝ) = (x 0) ^ 4 := by
      have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, euc1_norm_eq_abs, hpow4, sq_abs]; ring
    have h4y : ‖y‖ ^ (4 : ℝ) = (y 0) ^ 4 := by
      have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, euc1_norm_eq_abs, hpow4, sq_abs]; ring
    rw [h4x, h4y]
    set a := x 0
    set b := y 0
    have hsq1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have hsq2 : 2 * a ^ 2 + 2 * a * b + 2 * b ^ 2 ≤ 3 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (a - b)]
    have hprod : (a - b) ^ 2 * (2 * a ^ 2 + 2 * a * b + 2 * b ^ 2) ≤
        (2 * (a ^ 2 + b ^ 2)) * (3 * (a ^ 2 + b ^ 2)) :=
      mul_le_mul hsq1 hsq2
        (by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]) (by positivity)
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  dissipative φ ψ := by
    have hpow4 : ∀ u : ℝ, u ^ (4 : ℕ) = (u ^ 2) ^ 2 := fun u ↦ by ring
    have hμ1_2r : HasExpMoment μ1 (2 * r) := hasExpMoment_mono (le_max_left _ _) hμ1
    have hint_φ : Integrable (fun θ : NonposReal ↦ (φ θ 0) ^ 2) μ1 := by
      simpa [euc1_norm_sq_eq] using integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 2)
        zero_lt_two (by simpa using hμ1_2r) φ
    have hint_ψ : Integrable (fun θ : NonposReal ↦ (ψ θ 0) ^ 2) μ1 := by
      simpa [euc1_norm_sq_eq] using integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 2)
        zero_lt_two (by simpa using hμ1_2r) ψ
    have hint_φ4 : Integrable (fun θ : NonposReal ↦ (φ θ 0) ^ 4) μ1 := by
      have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      have h := integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 4) (by norm_num)
        (hasExpMoment_mono (le_max_right _ _) hμ1) φ
      have h4eq : (fun θ : NonposReal ↦ ‖φ θ‖ ^ (4 : ℝ)) =
          fun θ : NonposReal ↦ (φ θ 0) ^ 4 := by
        funext θ; rw [h4, Real.rpow_natCast, euc1_norm_eq_abs, hpow4, sq_abs]; ring
      rwa [h4eq] at h
    have hint_ψ4 : Integrable (fun θ : NonposReal ↦ (ψ θ 0) ^ 4) μ1 := by
      have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      have h := integrable_exp_mul_norm_rpow (n := 1) (r := r) (q := 4) (by norm_num)
        (hasExpMoment_mono (le_max_right _ _) hμ1) ψ
      have h4eq : (fun θ : NonposReal ↦ ‖ψ θ‖ ^ (4 : ℝ)) =
          fun θ : NonposReal ↦ (ψ θ 0) ^ 4 := by
        funext θ; rw [h4, Real.rpow_natCast, euc1_norm_eq_abs, hpow4, sq_abs]; ring
      rwa [h4eq] at h
    let Hφψ : NonposReal → ℝ := fun θ ↦
      (φ θ 0 - ψ θ 0) ^ 2 * (2 * (φ θ 0) ^ 2 + 2 * (φ θ 0) * (ψ θ 0) + 2 * (ψ θ 0) ^ 2)
    have hH_meas : Measurable Hφψ := by
      have hm1 : Measurable (fun θ : NonposReal ↦ φ θ 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          (measurable_expCadlagPath φ)
      have hm2 : Measurable (fun θ : NonposReal ↦ ψ θ 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          (measurable_expCadlagPath ψ)
      exact ((hm1.sub hm2).pow_const 2).mul
        (((measurable_const.mul (hm1.pow_const 2)).add ((measurable_const.mul hm1).mul hm2)).add
          (measurable_const.mul (hm2.pow_const 2)))
    have hint_H : Integrable Hφψ μ1 := by
      refine ((hint_φ4.add hint_ψ4).const_mul 12).mono' hH_meas.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ ?_)
      set u := φ θ 0
      set v := ψ θ 0
      have hnn : 0 ≤ (u - v) ^ 2 * (2 * u ^ 2 + 2 * u * v + 2 * v ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v])
      rw [Real.norm_of_nonneg hnn]
      have hsq1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
      have hsq2 : 2 * u ^ 2 + 2 * u * v + 2 * v ^ 2 ≤ 3 * (u ^ 2 + v ^ 2) := by
        nlinarith [sq_nonneg (u - v)]
      have hprod : (u - v) ^ 2 * (2 * u ^ 2 + 2 * u * v + 2 * v ^ 2) ≤
          (2 * (u ^ 2 + v ^ 2)) * (3 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul hsq1 hsq2
          (by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]) (by positivity)
      dsimp only [Hφψ, Pi.add_apply]; nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    set a := φ ⟨0, le_rfl⟩ 0
    set b := ψ ⟨0, le_rfl⟩ 0
    have hpt : ∀ θ : NonposReal,
        2 * (a - b) * ((φ θ 0) ^ 2 - (ψ θ 0) ^ 2) ≤ (a - b) ^ 2 + Hφψ θ := fun θ ↦ by
      set u := φ θ 0
      set v := ψ θ 0
      have h1 : 2 * (a - b) * (u ^ 2 - v ^ 2) ≤ (a - b) ^ 2 + (u - v) ^ 2 * (u + v) ^ 2 := by
        have hsq : 0 ≤ ((a - b) - (u - v) * (u + v)) ^ 2 := sq_nonneg _
        nlinarith
      have h2 : (u - v) ^ 2 * (u + v) ^ 2 ≤ Hφψ θ := by
        dsimp only [Hφψ]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u, sq_nonneg v]) (sq_nonneg _)
      linarith
    have hint_bnd :
        2 * (a - b) * (∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 - ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1) ≤
          (a - b) ^ 2 + ∫ θ : NonposReal, Hφψ θ ∂μ1 := by
      rw [← integral_sub hint_φ hint_ψ, ← integral_const_mul]
      calc ∫ θ : NonposReal, 2 * (a - b) * ((φ θ 0) ^ 2 - (ψ θ 0) ^ 2) ∂μ1
          ≤ ∫ θ : NonposReal, ((a - b) ^ 2 + Hφψ θ) ∂μ1 :=
            integral_mono ((hint_φ.sub hint_ψ).const_mul _)
              ((integrable_const _).add hint_H) hpt
        _ = (a - b) ^ 2 + ∫ θ : NonposReal, Hφψ θ ∂μ1 := by
            rw [integral_add (integrable_const _) hint_H, MeasureTheory.integral_const,
              Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [euc1_inner_eq, PiLp.sub_apply, PiLp.sub_apply, exampleDrift_apply, exampleDrift_apply,
      euc1_norm_sq_eq, PiLp.sub_apply]
    simp only [zero_mul, one_mul]
    dsimp only [a, b] at hint_bnd
    have hdiff_eq :
        2 * ((φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) *
          ((c - 2 * φ ⟨0, le_rfl⟩ 0 - 2 * (φ ⟨0, le_rfl⟩ 0) ^ 3 +
              ∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1) -
           (c - 2 * ψ ⟨0, le_rfl⟩ 0 - 2 * (ψ ⟨0, le_rfl⟩ 0) ^ 3 +
              ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1))) =
        -4 * (φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) ^ 2 -
          2 * ((φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) ^ 2 *
            (2 * (φ ⟨0, le_rfl⟩ 0) ^ 2 + 2 * (φ ⟨0, le_rfl⟩ 0) * (ψ ⟨0, le_rfl⟩ 0) +
              2 * (ψ ⟨0, le_rfl⟩ 0) ^ 2)) +
          2 * (φ ⟨0, le_rfl⟩ 0 - ψ ⟨0, le_rfl⟩ 0) *
            (∫ θ : NonposReal, (φ θ 0) ^ 2 ∂μ1 - ∫ θ : NonposReal, (ψ θ 0) ^ 2 ∂μ1) := by ring
    rw [hdiff_eq]
    dsimp only [a, b]
    linarith

/-- Stability condition `IsStable` for `weakDissipativeData_exampleDrift` reduces to
$2r \le 3$ and $\mu_1^{(2r)} \le 2$ (`arXiv:2509.01519`, Section 3, p. 16). -/
theorem isStable_weakDissipativeData_exampleDrift {r : ℝ} (c : ℝ)
    {μ1 : Measure NonposReal} [IsProbabilityMeasure μ1]
    (hμ1 : HasExpMoment μ1 (max (2 * r) (4 * r)))
    (hr3 : 2 * r ≤ 3) (hμ1_le2 : expMoment μ1 (2 * r) ≤ 2) :
    (weakDissipativeData_exampleDrift c hμ1).IsStable := by
  rw [WeakDissipativeData.IsStable_def]; dsimp only [weakDissipativeData_exampleDrift]
  constructor <;> linarith

/-- **Section 3 Example (zero-offset case $c = 0$)**: when $c = 0$, $0 < r \le 3/2$,
$\mu_1 \in M_{4r}$ with $\mu_1^{(2r)} \le 2$, and $\nu$ is a symmetric Lévy measure, the
solution family of the nonlinear distributed-delay SDDE is weakly irreducible to $0 \in D_r$
(`IsWeaklyIrreducibleTo P (fullSolution r (exampleDrift 0 μ1) N ν) 0`). -/
theorem example_weakIrreducibility_to_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc 1 × ℝ≥0)} {ν : Measure (Euc 1)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {r : ℝ} (hr : 0 < r) (hr3 : 2 * r ≤ 3)
    {μ1 : Measure NonposReal} [IsProbabilityMeasure μ1]
    (hμ1 : HasExpMoment μ1 (max (2 * r) (4 * r))) (hμ1_le2 : expMoment μ1 (2 * r) ≤ 2) :
    IsWeaklyIrreducibleTo P (fullSolution r (exampleDrift 0 μ1) N ν) 0 :=
  weakIrreducibility_to_zero_of_weakDissipative hν hsym hprm hr
    (isLocalLipschitz_exampleDrift hr 0 (hasExpMoment_mono (le_max_left _ _) hμ1))
    (measurable_exampleDrift hr 0 (hasExpMoment_mono (le_max_left _ _) hμ1))
    (by simp) (weakDissipativeData_exampleDrift 0 hμ1)
    (isStable_weakDissipativeData_exampleDrift 0 hμ1 hr3 hμ1_le2)

/-- Corollary of `example_weakIrreducibility_to_zero` on open balls $B(0, \kappa)$
($\kappa > 0$). -/
theorem example_weakIrreducibility_to_zero_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc 1 × ℝ≥0)} {ν : Measure (Euc 1)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {r : ℝ} (hr : 0 < r) (hr3 : 2 * r ≤ 3)
    {μ1 : Measure NonposReal} [IsProbabilityMeasure μ1]
    (hμ1 : HasExpMoment μ1 (max (2 * r) (4 * r))) (hμ1_le2 : expMoment μ1 (2 * r) ≤ 2)
    (ξ : ExpCadlagPath 1 r) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) :
    0 < resolvent P (fullSolution r (exampleDrift 0 μ1) N ν) lam ξ (Metric.ball 0 κ) :=
  example_weakIrreducibility_to_zero hν hsym hprm hr hr3 hμ1 hμ1_le2 ξ (Metric.ball 0 κ)
    Metric.isOpen_ball (Metric.mem_ball_self hκ) lam hlam

/-- **Nonzero equilibrium counterexample for Eq. `(3.13)` when $c = 1$** (`arXiv:2509.01519`,
Section 3, Eq. `(3.13)`): for $c = 1$, $r = 1$, and $\mu_1 = \delta_0$, all hypotheses `(H1)`,
`(H2)`, $3 - 2r \ge 0$, $2 - \mu_1^{(2r)} \ge 0$, and $\mu_1 \in M_{4r}$ hold, yet there exists
a constant path $\xi_{\mathrm{eq}} \in D_1$ with $\|\xi_{\mathrm{eq}}\|_1 > 0$ such that
$f_{1, \delta_0}(\xi_{\mathrm{eq}}) = 0$, so the deterministic solution remains constant
$X^{\xi_{\mathrm{eq}}}_t = \xi_{\mathrm{eq}}$ for all $t \ge 0$ and fails `(A1-1)`
($\lim_{t \to \infty} \|X^{\xi_{\mathrm{eq}}}_t\|_1 \ne 0$). -/
theorem example_nonzero_offset_stationary_point :
    ∃ (ξ_eq : ExpCadlagPath 1 1),
      0 < ‖ξ_eq‖ ∧
      exampleDrift (r := 1) 1 (Measure.dirac ⟨0, le_rfl⟩) ξ_eq = 0 ∧
      (∀ t : ℝ≥0,
        detSolution 1 (exampleDrift (r := 1) 1 (Measure.dirac ⟨0, le_rfl⟩)) ξ_eq t = ξ_eq) ∧
      ¬ Tendsto
        (fun t : ℝ≥0 ↦ ‖detSolution 1 (exampleDrift (r := 1) 1 (Measure.dirac ⟨0, le_rfl⟩)) ξ_eq t‖)
        atTop (𝓝 0) := by
  let p : ℝ → ℝ := fun x ↦ 1 - 2 * x - 2 * x ^ 3 + x ^ 2
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  have hp0 : p 0 = 1 := by dsimp only [p]; norm_num
  have hp1 : p 1 = -2 := by dsimp only [p]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p 1) (p 0) := by rw [hp1, hp0]; constructor <;> norm_num
  obtain ⟨x_eq, hx_mem, hpx⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hp_cont.continuousOn h0_mem
  have hx_pos : 0 < x_eq := by
    rcases eq_or_lt_of_le hx_mem.1 with h0 | hpos
    · rw [← h0, hp0] at hpx; norm_num at hpx
    · exact hpos
  let ξ_eq : ExpCadlagPath 1 1 :=
    { toFun := fun _ ↦ EuclideanSpace.single 0 x_eq
      isCadlag' := IsCadlag.const
      exists_tendsto_atBot' := ⟨0, by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_atBot_mono (fun θ : NonposReal ↦ le_rfl)
            (by
              rw [tendsto_atBot]; intro b; rw [eventually_atBot]
              exact ⟨⟨min 0 b, min_le_left _ _⟩, fun θ hθ ↦ by
                have h1 : (θ : ℝ) ≤ b := le_trans hθ (min_le_right _ _)
                linarith⟩))).smul_const (EuclideanSpace.single (0 : Fin 1) x_eq)⟩ }
  have hξ_norm : ‖ξ_eq‖ = x_eq := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      dsimp only [ξ_eq, ExpCadlagPath.coe_mk]
      rw [norm_single_euc1, abs_of_pos hx_pos]
      have hexp1 : Real.exp (1 * (θ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [show (θ : ℝ) ≤ 0 from θ.2])
      nlinarith
    · have h0 := ExpCadlagPath.norm_eval_zero_le_norm ξ_eq
      dsimp only [ξ_eq, ExpCadlagPath.coe_mk] at h0
      rw [norm_single_euc1, abs_of_pos hx_pos] at h0
      exact h0
  have hdrift0 : exampleDrift (r := 1) 1 (Measure.dirac ⟨0, le_rfl⟩) ξ_eq = 0 := by
    have hint : ∫ θ : NonposReal, (ξ_eq θ 0) ^ 2 ∂(Measure.dirac ⟨0, le_rfl⟩) = x_eq ^ 2 := by
      rw [integral_dirac]; simp [ξ_eq]
    dsimp only [exampleDrift]
    rw [hint]
    have hval : 1 - 2 * ξ_eq ⟨0, le_rfl⟩ 0 - 2 * (ξ_eq ⟨0, le_rfl⟩ 0) ^ 3 + x_eq ^ 2 = 0 := by
      simpa [ξ_eq, p] using hpx
    rw [hval]; simp
  let μ1 : Measure NonposReal := Measure.dirac ⟨0, le_rfl⟩
  have hμ1_4r : HasExpMoment μ1 (max (2 * (1 : ℝ)) (4 * (1 : ℝ))) :=
    hasExpMoment_dirac_zero _
  have hμ1_2r : HasExpMoment μ1 (2 * (1 : ℝ)) := hasExpMoment_dirac_zero _
  have hμ1_le2 : expMoment μ1 (2 * (1 : ℝ)) ≤ 2 := by
    rw [expMoment_dirac_zero]; norm_num
  have hsol_const : IsForcedDelaySol (exampleDrift (r := 1) 1 μ1) ξ_eq 0
      (fun _ : ℝ≥0 ↦ EuclideanSpace.single 0 x_eq) := by
    refine ⟨IsCadlag.const, fun t ↦ ?_⟩
    have hseg : ∀ s : ℝ≥0, segment ξ_eq (fun _ : ℝ≥0 ↦ EuclideanSpace.single 0 x_eq) s = ξ_eq := by
      intro s
      refine ExpCadlagPath.ext fun θ ↦ ?_
      rw [segment_apply IsCadlag.const (by simp [ξ_eq]) s θ]
      by_cases hle : (s : ℝ) + (θ : ℝ) ≤ 0
      · rw [splicePath_of_nonpos _ _ hle]; rfl
      · rw [splicePath_of_pos _ _ (not_le.mp hle)]; rfl
    dsimp only [μ1]
    simp_rw [hseg, hdrift0]
    simp [ξ_eq]
  have hdet_eq : ∀ t : ℝ≥0,
      detSolution 1 (exampleDrift (r := 1) 1 μ1) ξ_eq t = ξ_eq := by
    intro t
    have hy_eq : forcedDelaySol 1 (exampleDrift (r := 1) 1 μ1) ξ_eq 0 =
        fun _ : ℝ≥0 ↦ EuclideanSpace.single 0 x_eq :=
      (eq_forcedDelaySol zero_lt_one
        (isLocalLipschitz_exampleDrift zero_lt_one 1 hμ1_2r)
        (measurable_exampleDrift zero_lt_one 1 hμ1_2r)
        (weakDissipativeData_exampleDrift 1 hμ1_4r)
        (isStable_weakDissipativeData_exampleDrift 1 hμ1_4r (by norm_num) hμ1_le2)
        ξ_eq IsCadlag.const rfl hsol_const).symm
    rw [detSolution_apply, hy_eq]
    refine ExpCadlagPath.ext fun θ ↦ ?_
    rw [segment_apply IsCadlag.const (by simp [ξ_eq]) t θ]
    by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle]; rfl
    · rw [splicePath_of_pos _ _ (not_le.mp hle)]; rfl
  refine ⟨ξ_eq, by rw [hξ_norm]; exact hx_pos, hdrift0, hdet_eq, fun htend ↦ ?_⟩
  have heq_const : (fun t : ℝ≥0 ↦
      ‖detSolution 1 (exampleDrift (r := 1) 1 μ1) ξ_eq t‖) = fun _ : ℝ≥0 ↦ x_eq := by
    ext t; rw [hdet_eq t, hξ_norm]
  rw [heq_const] at htend
  have h0_eq : x_eq = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := x_eq)) htend
  linarith

end NonlinearExample

/-! ### Non-separability of $D_r$ and cylindrical vs. uniform Borel measurability -/

section NonSeparabilityAndMeasurability

private noncomputable def vitaliTransversal : Set ℝ :=
  Set.range fun c : Quotient TauCeti.vitaliRel ↦ Int.fract (Quotient.out c)

private lemma vitaliTransversal_subset_Ico : vitaliTransversal ⊆ Set.Ico 0 1 := by
  rintro _ ⟨c, rfl⟩; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma mk_fract_out_vitaliRel (c : Quotient TauCeti.vitaliRel) :
    Quotient.mk TauCeti.vitaliRel (Int.fract (Quotient.out c)) = c := by
  have hrel : TauCeti.vitaliRel (Int.fract (Quotient.out c)) (Quotient.out c) :=
    TauCeti.vitaliRel_iff.mpr ⟨⌊Quotient.out c⌋, by
      push_cast; linarith [Int.self_sub_fract (Quotient.out c)]⟩
  exact (Quotient.sound hrel).trans (Quotient.out_eq c)

private lemma not_countable_vitaliTransversal : ¬ vitaliTransversal.Countable := by
  intro hcnt
  have : Countable vitaliTransversal := hcnt.to_subtype
  have hf_inj : Function.Injective (fun c : Quotient TauCeti.vitaliRel ↦
      (⟨Int.fract (Quotient.out c), ⟨c, rfl⟩⟩ : vitaliTransversal)) := fun c₁ c₂ h ↦ by
    have hv : Int.fract (Quotient.out c₁) = Int.fract (Quotient.out c₂) := Subtype.ext_iff.mp h
    rw [← mk_fract_out_vitaliRel c₁, ← mk_fract_out_vitaliRel c₂, hv]
  have : Countable (Quotient TauCeti.vitaliRel) := hf_inj.countable
  have hle : Cardinal.mk (Quotient TauCeti.vitaliRel) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [TauCeti.mk_quotient_vitaliRel] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private lemma not_nullMeasurableSet_vitaliTransversal :
    ¬ NullMeasurableSet vitaliTransversal volume := by
  intro hVm
  have hV0 : volume vitaliTransversal = 0 := by
    by_contra hne
    let qSeq : ℕ → ℚ := fun k ↦ 1 / ((k : ℚ) + 1)
    have hq_inj : Function.Injective qSeq := fun k₁ k₂ hk ↦ by
      have hp₁ : ((k₁ : ℚ) + 1) ≠ 0 := by positivity
      have hp₂ : ((k₂ : ℚ) + 1) ≠ 0 := by positivity
      simpa [qSeq, div_eq_div_iff hp₁ hp₂] using hk
    let S : ℕ → Set ℝ := fun k ↦ (· + (qSeq k : ℝ)) '' vitaliTransversal
    have hS_disj : Pairwise (Function.onFun (AEDisjoint volume) S) := fun k₁ k₂ hne_k ↦ by
      refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
      rintro _ ⟨_, ⟨c₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, rfl⟩, h_eq⟩
      have hrel : TauCeti.vitaliRel (Int.fract (Quotient.out c₁)) (Int.fract (Quotient.out c₂)) :=
        TauCeti.vitaliRel_iff.mpr ⟨qSeq k₁ - qSeq k₂, by push_cast; linarith⟩
      have hc_eq : c₁ = c₂ := by
        rw [← mk_fract_out_vitaliRel c₁, ← mk_fract_out_vitaliRel c₂]; exact Quotient.sound hrel
      subst hc_eq
      exact hne_k (hq_inj (Rat.cast_injective (by linarith : (qSeq k₁ : ℝ) = (qSeq k₂ : ℝ))))
    have hS_meas : ∀ k : ℕ, NullMeasurableSet (S k) volume := fun k ↦ by
      dsimp only [S]; rw [Set.image_add_right]
      exact hVm.preimage (quasiMeasurePreserving_add_right volume (-(qSeq k : ℝ)))
    have hS_sub : (⋃ k : ℕ, S k) ⊆ Set.Icc 0 2 := by
      rintro _ ⟨_, ⟨k, rfl⟩, x, hx, rfl⟩
      obtain ⟨hx0, hx1⟩ := vitaliTransversal_subset_Ico hx
      have hk0 : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
      have hq0 : (0 : ℝ) ≤ (qSeq k : ℝ) :=
        (Rat.cast_nonneg (K := ℝ)).mpr (div_nonneg zero_le_one hk0)
      have hq1 : (qSeq k : ℝ) ≤ 1 := by
        simpa [qSeq] using (Rat.cast_le (K := ℝ)).mpr
          (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)) hk0)
      exact ⟨by linarith, by linarith⟩
    have htop : volume (⋃ k : ℕ, S k) = ⊤ := by
      rw [measure_iUnion₀ hS_disj hS_meas]
      simp_rw [S, Set.image_add_right, measure_preimage_add_right]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    exact ((measure_mono hS_sub).trans_lt (Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top)).ne htop
  have huniv_cov : (⋃ q : ℚ, (· + (q : ℝ)) '' vitaliTransversal) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    let c := Quotient.mk TauCeti.vitaliRel x
    obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp (Quotient.exact (mk_fract_out_vitaliRel c))
    exact ⟨q, Int.fract (Quotient.out c), ⟨c, rfl⟩, by linarith⟩
  have huniv0 : volume (Set.univ : Set ℝ) = 0 := by
    rw [← huniv_cov, measure_iUnion_null_iff]; intro q
    rw [Set.image_add_right, measure_preimage_add_right, hV0]
  have h1 : volume (Set.Icc (0 : ℝ) 1) ≤ volume (Set.univ : Set ℝ) :=
    measure_mono (Set.subset_univ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, huniv0] at h1
  exact one_ne_zero (le_bot_iff.mp h1)

private noncomputable def vitaliNNReal : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' vitaliTransversal

private lemma vitaliNNReal_subset_Ico : vitaliNNReal ⊆ Set.Ico 0 1 := fun _ ht ↦
  ⟨zero_le, NNReal.coe_lt_coe.mp (vitaliTransversal_subset_Ico ht).2⟩

private lemma image_coe_vitaliNNReal : ((↑) : ℝ≥0 → ℝ) '' vitaliNNReal = vitaliTransversal := by
  ext x; exact ⟨fun ⟨_, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦
    ⟨⟨x, (vitaliTransversal_subset_Ico hx).1⟩, hx, rfl⟩⟩

private lemma not_countable_vitaliNNReal : ¬ vitaliNNReal.Countable :=
  fun h ↦ not_countable_vitaliTransversal (image_coe_vitaliNNReal ▸ h.image _)

private lemma not_nullMeasurableSet_vitaliNNReal :
    ¬ NullMeasurableSet vitaliNNReal nnvolume := by
  rintro ⟨B, hB, hae⟩
  rw [ae_eq_set] at hae
  let B' : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' B
  have hB' : MeasurableSet B' :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hB
  have hd1 : volume (vitaliTransversal \ B') = 0 := by
    rw [← image_coe_vitaliNNReal]
    dsimp only [B']
    rw [← Set.image_sdiff NNReal.coe_injective, ← nnvolume_apply]
    exact hae.1
  have hd2 : volume (B' \ vitaliTransversal) = 0 := by
    rw [← image_coe_vitaliNNReal]
    dsimp only [B']
    rw [← Set.image_sdiff NNReal.coe_injective, ← nnvolume_apply]
    exact hae.2
  exact not_nullMeasurableSet_vitaliTransversal
    (hB'.nullMeasurableSet.congr (ae_eq_set.mpr ⟨hd1, hd2⟩).symm)

private lemma not_measurableSet_vitaliNNReal : ¬ MeasurableSet vitaliNNReal :=
  fun hm ↦ not_nullMeasurableSet_vitaliNNReal hm.nullMeasurableSet

private noncomputable def stepBoxFun {n : ℕ} (hn : 0 < n) (θ : NonposReal) : Euc n :=
  if (-1 : ℝ) ≤ (θ : ℝ) ∧ (θ : ℝ) < -1 / 2 then EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else 0

private lemma stepBoxFun_of_mem {n : ℕ} (hn : 0 < n) {θ : NonposReal}
    (h1 : (-1 : ℝ) ≤ (θ : ℝ)) (h2 : (θ : ℝ) < -1 / 2) :
    stepBoxFun hn θ = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  simp [stepBoxFun, h1, h2]

private lemma stepBoxFun_of_notMem {n : ℕ} (hn : 0 < n) {θ : NonposReal}
    (h : ¬ ((-1 : ℝ) ≤ (θ : ℝ) ∧ (θ : ℝ) < -1 / 2)) :
    stepBoxFun hn θ = 0 := by
  simp [stepBoxFun, h]

/-- Canonical càdlàg box indicator path $\mathbf{1}_{[-1, -1/2)}(\theta)\,e_0 \in D_r$, satisfying
$\xi(0) = 0$ and pairwise uniform-norm separation $\|\text{segment}\,\xi\,0\,t -
\text{segment}\,\xi\,0\,s\|_r \ge e^{-r(1+t)}$ for all $0 \le s < t$. -/
noncomputable def stepBoxPath {n : ℕ} (hn : 0 < n) (r : ℝ) : ExpCadlagPath n r where
  toFun := stepBoxFun hn
  isCadlag' := by
    refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
    · rcases lt_or_ge (θ : ℝ) (-1) with hlt1 | hge1
      · rw [ContinuousWithinAt, stepBoxFun_of_notMem hn fun h ↦ hlt1.not_ge h.1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (a := (⟨-1, by norm_num⟩ : NonposReal))
          hlt1)] with s (hs : (s : ℝ) < -1)
        exact (stepBoxFun_of_notMem hn fun h ↦ hs.not_ge h.1).symm
      · rcases lt_or_ge (θ : ℝ) (-1 / 2) with hlt2 | hge2
        · rw [ContinuousWithinAt, stepBoxFun_of_mem hn hge1 hlt2]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (a := (⟨-1 / 2, by norm_num⟩ : NonposReal)) hlt2)]
            with s (hs_gt : (θ : ℝ) < (s : ℝ)) (hs_lt : (s : ℝ) < -1 / 2)
          exact (stepBoxFun_of_mem hn (hge1.trans hs_gt.le) hs_lt).symm
        · rw [ContinuousWithinAt, stepBoxFun_of_notMem hn fun h ↦ h.2.not_ge hge2]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs_gt : (θ : ℝ) < (s : ℝ))
          exact (stepBoxFun_of_notMem hn fun h ↦ h.2.not_ge (hge2.trans hs_gt.le)).symm
    · rcases le_or_gt (θ : ℝ) (-1) with hle1 | hgt1
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs_lt : (s : ℝ) < (θ : ℝ))
        exact (stepBoxFun_of_notMem hn fun h ↦ (hs_lt.trans_le hle1).not_ge h.1).symm
      · rcases le_or_gt (θ : ℝ) (-1 / 2) with hle2 | hgt2
        · refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds (a := (⟨-1, by norm_num⟩ : NonposReal)) hgt1)]
            with s (hs_lt : (s : ℝ) < (θ : ℝ)) (hs_gt : -1 < (s : ℝ))
          exact (stepBoxFun_of_mem hn hs_gt.le (hs_lt.trans_le hle2)).symm
        · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
            (a := (⟨-1 / 2, by norm_num⟩ : NonposReal)) hgt2)] with s (hs_gt : -1 / 2 < (s : ℝ))
          exact (stepBoxFun_of_notMem hn fun h ↦ hs_gt.not_gt h.2).symm
  exists_tendsto_atBot' := by
    refine ⟨0, tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨⟨-2, by norm_num⟩,
      fun θ (hθ : (θ : ℝ) ≤ -2) ↦ ?_⟩)⟩
    change 0 = Real.exp (r * (θ : ℝ)) • stepBoxFun hn θ
    rw [stepBoxFun_of_notMem hn fun h ↦ by linarith [h.1], smul_zero]

@[simp]
theorem stepBoxPath_zero_eval {n : ℕ} (hn : 0 < n) (r : ℝ) :
    stepBoxPath hn r ⟨0, le_rfl⟩ = 0 :=
  stepBoxFun_of_notMem hn (by norm_num)

private lemma norm_single_unit {n : ℕ} (hn : 0 < n) :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by
  simp

private lemma isCadlag_zero_nnreal {n : ℕ} : IsCadlag (0 : ℝ≥0 → Euc n) :=
  IsCadlag.const (c := (0 : Euc n))

private lemma norm_segment_stepBoxPath_sub_ge_of_lt {n : ℕ} (hn : 0 < n) (r : ℝ)
    {s t : ℝ≥0} (hst : s < t) :
    Real.exp (-r * (1 + (t : ℝ))) ≤
      ‖segment (stepBoxPath hn r) 0 t - segment (stepBoxPath hn r) 0 s‖ := by
  have hy0 : (0 : ℝ≥0 → Euc n) 0 = stepBoxPath hn r ⟨0, le_rfl⟩ :=
    (stepBoxPath_zero_eval hn r).symm
  let θ_t : NonposReal := ⟨-1 - (t : ℝ), Set.mem_Iic.mpr (by linarith [NNReal.coe_nonneg t])⟩
  have hbound := ExpCadlagPath.exp_mul_norm_le_norm
    (segment (stepBoxPath hn r) 0 t - segment (stepBoxPath hn r) 0 s) θ_t
  have ht_val : segment (stepBoxPath hn r) 0 t θ_t =
      EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
    rw [segment_apply isCadlag_zero_nnreal hy0 t θ_t]
    have hle : (t : ℝ) + (θ_t : ℝ) ≤ 0 := by dsimp only [θ_t]; linarith
    rw [splicePath_of_nonpos _ _ hle]
    exact stepBoxFun_of_mem hn (by dsimp only [θ_t]; linarith) (by dsimp only [θ_t]; linarith)
  have hs_val : segment (stepBoxPath hn r) 0 s θ_t = 0 := by
    rw [segment_apply isCadlag_zero_nnreal hy0 s θ_t]
    have hst' : (s : ℝ) < (t : ℝ) := hst
    have hle : (s : ℝ) + (θ_t : ℝ) ≤ 0 := by dsimp only [θ_t]; linarith
    rw [splicePath_of_nonpos _ _ hle]
    exact stepBoxFun_of_notMem hn fun h ↦ by dsimp only [θ_t] at h; linarith [h.1]
  have hdiff_norm :
      ‖(segment (stepBoxPath hn r) 0 t - segment (stepBoxPath hn r) 0 s) θ_t‖ = 1 := by
    rw [ExpCadlagPath.coe_sub, Pi.sub_apply, ht_val, hs_val, sub_zero, norm_single_unit hn]
  have hexp_eq : Real.exp (r * (θ_t : ℝ)) = Real.exp (-r * (1 + (t : ℝ))) := by
    congr 1; dsimp only [θ_t]; ring
  rwa [hdiff_norm, mul_one, hexp_eq] at hbound

private lemma dist_segment_stepBoxPath_ge_of_mem_Icc {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) (hne : s ≠ t) :
    Real.exp (-2 * r) ≤
      dist (segment (stepBoxPath hn r) 0 s) (segment (stepBoxPath hn r) 0 t) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [dist_comm, dist_eq_norm]
    have ht1 : (t : ℝ) ≤ 1 := ht
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (norm_segment_stepBoxPath_sub_ge_of_lt hn r hlt)
  · rw [dist_eq_norm]
    have hs1 : (s : ℝ) ≤ 1 := hs
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (norm_segment_stepBoxPath_sub_ge_of_lt hn r hgt)

private lemma norm_segment_stepBoxPath_ge_of_le_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {t : ℝ≥0} (ht : t ≤ 1) :
    Real.exp (-2 * r) ≤ ‖segment (stepBoxPath hn r) 0 t‖ := by
  have hy0 : (0 : ℝ≥0 → Euc n) 0 = stepBoxPath hn r ⟨0, le_rfl⟩ :=
    (stepBoxPath_zero_eval hn r).symm
  let θ_t : NonposReal := ⟨-1 - (t : ℝ), Set.mem_Iic.mpr (by linarith [NNReal.coe_nonneg t])⟩
  have hbound := ExpCadlagPath.exp_mul_norm_le_norm (segment (stepBoxPath hn r) 0 t) θ_t
  have ht_val : segment (stepBoxPath hn r) 0 t θ_t =
      EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
    rw [segment_apply isCadlag_zero_nnreal hy0 t θ_t]
    have hle : (t : ℝ) + (θ_t : ℝ) ≤ 0 := by dsimp only [θ_t]; linarith
    rw [splicePath_of_nonpos _ _ hle]
    exact stepBoxFun_of_mem hn (by dsimp only [θ_t]; linarith) (by dsimp only [θ_t]; linarith)
  rw [ht_val, norm_single_unit hn, mul_one] at hbound
  have ht1 : (t : ℝ) ≤ 1 := ht
  exact (Real.exp_le_exp.mpr (by dsimp only [θ_t]; nlinarith)).trans hbound

/-- For $n \ge 1$ and $r > 0$, the càdlàg Banach phase space $D_r$ (`ExpCadlagPath n r`) equipped
with the uniform weighted norm $\|\cdot\|_r$ is **not separable**. -/
theorem not_separableSpace_expCadlagPath {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ¬ TopologicalSpace.SeparableSpace (ExpCadlagPath n r) := by
  intro hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
  let δ : ℝ := Real.exp (-2 * r) / 2
  have hδ : 0 < δ := by positivity
  have hne : ∀ t : vitaliNNReal,
      (Metric.ball (segment (stepBoxPath hn r) 0 t.1) δ ∩ D).Nonempty := fun t ↦
    hD_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨_, Metric.mem_ball_self hδ⟩
  choose pt hpt using hne
  let sel : vitaliNNReal → D := fun t ↦ ⟨pt t, (hpt t).2⟩
  have hsel_inj : Function.Injective sel := fun t₁ t₂ h ↦ by
    by_contra hne_t
    have hne_val : t₁.1 ≠ t₂.1 := fun hv ↦ hne_t (Subtype.ext hv)
    have hsep_d := dist_segment_stepBoxPath_ge_of_mem_Icc hn hr
      (vitaliNNReal_subset_Ico t₁.2).2.le (vitaliNNReal_subset_Ico t₂.2).2.le hne_val
    have hb₁ : dist (pt t₁) (segment (stepBoxPath hn r) 0 t₁.1) < δ := (hpt t₁).1
    have hb₂ : dist (pt t₁) (segment (stepBoxPath hn r) 0 t₂.1) < δ := by
      rw [show pt t₁ = pt t₂ from Subtype.ext_iff.mp h]; exact (hpt t₂).1
    have htri := dist_triangle_left
      (segment (stepBoxPath hn r) 0 t₁.1) (segment (stepBoxPath hn r) 0 t₂.1) (pt t₁)
    dsimp only [δ] at hb₁ hb₂
    linarith
  have : Countable D := hD_cnt.to_subtype
  have : Countable vitaliNNReal := hsel_inj.countable
  exact not_countable_vitaliNNReal (Set.countable_coe_iff.mp ‹_›)

private noncomputable def vitaliOpenUnion {n : ℕ} (hn : 0 < n) (r : ℝ) :
    Set (ExpCadlagPath n r) :=
  ⋃ s ∈ vitaliNNReal, Metric.ball (segment (stepBoxPath hn r) 0 s) (Real.exp (-2 * r) / 4)

private lemma isOpen_vitaliOpenUnion {n : ℕ} (hn : 0 < n) (r : ℝ) :
    IsOpen (vitaliOpenUnion hn r) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

private lemma zero_notMem_vitaliOpenUnion {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (0 : ExpCadlagPath n r) ∉ vitaliOpenUnion hn r := by
  simp only [vitaliOpenUnion, Set.mem_iUnion, Metric.mem_ball, dist_zero_left, not_exists]
  intro s hs hlt
  have hge := norm_segment_stepBoxPath_ge_of_le_one hn hr (vitaliNNReal_subset_Ico hs).2.le
  linarith [Real.exp_pos (-2 * r)]

private lemma segment_mem_vitaliOpenUnion_iff {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {t : ℝ≥0} (ht : t ≤ 1) :
    segment (stepBoxPath hn r) 0 t ∈ vitaliOpenUnion hn r ↔ t ∈ vitaliNNReal := by
  refine ⟨fun h ↦ ?_, fun htV ↦ Set.mem_biUnion htV (Metric.mem_ball_self (by positivity))⟩
  simp only [vitaliOpenUnion, Set.mem_iUnion, Metric.mem_ball] at h
  obtain ⟨s, hsV, hdist⟩ := h
  rcases eq_or_ne t s with rfl | hts
  · exact hsV
  · have hge := dist_segment_stepBoxPath_ge_of_mem_Icc hn hr ht
      (vitaliNNReal_subset_Ico hsV).2.le hts
    linarith [Real.exp_pos (-2 * r)]

/-- For $n \ge 1$ and $r > 0$, there exists an open subset $U \subseteq D_r$ (hence uniform-Borel
measurable) that is **not** measurable with respect to `cylindricalMeasurableSpace n r`. -/
theorem exists_open_not_measurableSet_cylindrical {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (ExpCadlagPath n r),
      IsOpen U ∧ ¬ MeasurableSet[cylindricalMeasurableSpace n r] U := by
  refine ⟨vitaliOpenUnion hn r, isOpen_vitaliOpenUnion hn r, fun hU_cyl ↦ ?_⟩
  have hy0 : (0 : ℝ≥0 → Euc n) 0 = stepBoxPath hn r ⟨0, le_rfl⟩ :=
    (stepBoxPath_zero_eval hn r).symm
  have hseg_meas := measurable_segment_nnreal (stepBoxPath hn r) isCadlag_zero_nnreal hy0
  have hpre : MeasurableSet
      ((segment (stepBoxPath hn r) 0 ⁻¹' vitaliOpenUnion hn r) ∩ Set.Ico 0 1) :=
    (hseg_meas hU_cyl).inter measurableSet_Ico
  have heq : (segment (stepBoxPath hn r) 0 ⁻¹' vitaliOpenUnion hn r) ∩ Set.Ico 0 1 =
      vitaliNNReal := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hm, ht⟩ ↦ (segment_mem_vitaliOpenUnion_iff hn hr ht.2.le).mp hm,
      fun htV ↦ ⟨(segment_mem_vitaliOpenUnion_iff hn hr
        (vitaliNNReal_subset_Ico htV).2.le).mpr htV, vitaliNNReal_subset_Ico htV⟩⟩
  rw [heq] at hpre
  exact not_measurableSet_vitaliNNReal hpre

/-- For $n \ge 1$ and $r > 0$, the cylindrical $\sigma$-algebra on $D_r$ is strictly coarser than
the Borel $\sigma$-algebra generated by the uniform norm $\|\cdot\|_r$. -/
theorem cylindricalMeasurableSpace_lt_borel {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    cylindricalMeasurableSpace n r < borel (ExpCadlagPath n r) := by
  have hid : @Measurable _ _ (borel (ExpCadlagPath n r)) (cylindricalMeasurableSpace n r) id := by
    let _ : MeasurableSpace (ExpCadlagPath n r) := borel (ExpCadlagPath n r)
    have : BorelSpace (ExpCadlagPath n r) := ⟨rfl⟩
    rw [measurable_cylindrical_iff]
    intro θ
    have hcont : Continuous (fun φ : ExpCadlagPath n r ↦ φ θ) := by
      rw [Metric.continuous_iff]
      intro φ ε hε
      refine ⟨ε * Real.exp (r * (θ : ℝ)), by positivity, fun ψ hψ ↦ ?_⟩
      rw [dist_eq_norm] at hψ ⊢
      have h1 := ExpCadlagPath.exp_mul_norm_le_norm (ψ - φ) θ
      rw [ExpCadlagPath.coe_sub, Pi.sub_apply] at h1
      exact lt_of_mul_lt_mul_left (by linarith :
        Real.exp (r * (θ : ℝ)) * ‖ψ θ - φ θ‖ < Real.exp (r * (θ : ℝ)) * ε) (Real.exp_pos _).le
    exact hcont.measurable
  refine lt_of_le_not_ge (fun s hs ↦ hid hs) fun hge ↦ ?_
  obtain ⟨U, hU_open, hU_not⟩ := exists_open_not_measurableSet_cylindrical hn hr
  exact hU_not (hge U (MeasurableSpace.measurableSet_generateFrom hU_open))

/-- For $n \ge 1$ and $r > 0$, there exists a bounded drift $f : D_r \to \mathbb{R}^n$ with
$f(0) = 0$ that is measurable with respect to the uniform Borel $\sigma$-algebra
`borel (ExpCadlagPath n r)`, yet for $\xi = \text{stepBoxPath}\,hn\,r \in D_r$ ($\xi(0) = 0$) the
history evaluation $s \mapsto f(\text{segment}\,\xi\,0\,s)$ is **not** `AEStronglyMeasurable` with
respect to Lebesgue measure (`arXiv:2509.01519`, Section 2, `8-31.tex:556, 571`). -/
theorem exists_borel_drift_not_aestronglyMeasurable_segment {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) :
    ∃ (f : ExpCadlagPath n r → Euc n) (ξ : ExpCadlagPath n r),
      Measurable[borel (ExpCadlagPath n r), inferInstance] f ∧
      (∀ φ : ExpCadlagPath n r, ‖f φ‖ ≤ 1) ∧
      f 0 = 0 ∧
      ξ ⟨0, le_rfl⟩ = 0 ∧
      ¬ AEStronglyMeasurable (fun s : ℝ≥0 ↦ f (segment ξ 0 s)) nnvolume := by
  classical
  let e₀ : Euc n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let U : Set (ExpCadlagPath n r) := vitaliOpenUnion hn r
  let f : ExpCadlagPath n r → Euc n := U.indicator fun _ ↦ e₀
  have hf_borel : Measurable[borel (ExpCadlagPath n r), inferInstance] f := by
    let _ : MeasurableSpace (ExpCadlagPath n r) := borel (ExpCadlagPath n r)
    exact measurable_const.indicator
      (MeasurableSpace.measurableSet_generateFrom (isOpen_vitaliOpenUnion hn r))
  refine ⟨f, stepBoxPath hn r, hf_borel, fun φ ↦ ?_,
    Set.indicator_of_notMem (zero_notMem_vitaliOpenUnion hn hr) _,
    stepBoxPath_zero_eval hn r, fun hasm ↦ ?_⟩
  · dsimp only [f]; by_cases hφ : φ ∈ U
    · rw [Set.indicator_of_mem hφ, norm_single_unit hn]
    · rw [Set.indicator_of_notMem hφ, norm_zero]; exact zero_le_one
  · have hnull : NullMeasurableSet
        (((fun s : ℝ≥0 ↦ ‖f (segment (stepBoxPath hn r) 0 s)‖) ⁻¹' Set.Ioi 0) ∩
          Set.Ico 0 1) nnvolume :=
      (hasm.norm.aemeasurable.nullMeasurable measurableSet_Ioi).inter
        measurableSet_Ico.nullMeasurableSet
    have heq :
        ((fun s : ℝ≥0 ↦ ‖f (segment (stepBoxPath hn r) 0 s)‖) ⁻¹' Set.Ioi 0) ∩
          Set.Ico 0 1 = vitaliNNReal := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      refine ⟨fun ⟨hpos, ht⟩ ↦ ?_, fun htV ↦ ⟨?_, vitaliNNReal_subset_Ico htV⟩⟩
      · by_contra htV
        have hnot : segment (stepBoxPath hn r) 0 t ∉ U :=
          fun hm ↦ htV ((segment_mem_vitaliOpenUnion_iff hn hr ht.2.le).mp hm)
        dsimp only [f] at hpos
        rw [Set.indicator_of_notMem hnot, norm_zero] at hpos
        exact lt_irrefl 0 hpos
      · have hmem : segment (stepBoxPath hn r) 0 t ∈ U :=
          (segment_mem_vitaliOpenUnion_iff hn hr (vitaliNNReal_subset_Ico htV).2.le).mpr htV
        dsimp only [f]
        rw [Set.indicator_of_mem hmem, norm_single_unit hn]
        exact zero_lt_one
    rw [heq] at hnull
    exact not_nullMeasurableSet_vitaliNNReal hnull

/-- On $D_1$ (`ExpCadlagPath 1 1`), for the Section 3 drift `exampleDrift 0 δ_0`, there exist an
open neighborhood $U_0$ of $0 \in D_1$ and an initial history $\xi \in D_1$ such that the genuine
Lebesgue `resolvent` satisfies $R_1(\xi, U_0) > 0$, whereas the naive Bochner integral
$\int_0^\infty e^{-t}\,\mathbb{P}(x^\xi_t \in U_0)\,dt$ evaluates to junk $0$ by
non-`AEStronglyMeasurable` failure on $[0, 1)$. -/
theorem exists_open_nhds_zero_bochner_resolvent_eq_zero :
    let P : Measure Unit := Measure.dirac ()
    let N : Unit → Measure (Euc 1 × ℝ≥0) := fun _ ↦ 0
    let ν : Measure (Euc 1) := 0
    let f : ExpCadlagPath 1 1 → Euc 1 := exampleDrift 0 (Measure.dirac ⟨0, le_rfl⟩)
    ∃ (U₀ : Set (ExpCadlagPath 1 1)) (ξ : ExpCadlagPath 1 1),
      IsOpen U₀ ∧
      (0 : ExpCadlagPath 1 1) ∈ U₀ ∧
      0 < resolvent P (fullSolution 1 f N ν) 1 ξ U₀ ∧
      (∫ t : ℝ≥0, Real.exp (-(t : ℝ)) *
        P.real {ω | fullSolution 1 f N ν ξ t ω ∈ U₀} ∂nnvolume) = 0 := by
  intro P N ν f
  let U₀ : Set (ExpCadlagPath 1 1) :=
    Metric.ball 0 (Real.exp (-2 * (1 : ℝ)) / 4) ∪ vitaliOpenUnion zero_lt_one 1
  let ξ : ExpCadlagPath 1 1 := stepBoxPath zero_lt_one 1
  have hU₀_open : IsOpen U₀ :=
    Metric.isOpen_ball.union (isOpen_vitaliOpenUnion zero_lt_one 1)
  have h0_mem : (0 : ExpCadlagPath 1 1) ∈ U₀ :=
    Or.inl (Metric.mem_ball_self (by positivity))
  have hν : IsLevyMeasure ν := ⟨by simp [ν], by simp [ν]⟩
  have hsym : IsSymmetricMeasure ν := fun _ _ ↦ rfl
  have hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume) := by
    have h0_prod : ν.prod nnvolume = 0 := by simp [ν]
    rw [h0_prod]
    exact isPoissonRandomMeasure_of_laplaceFunctional measurable_const fun _ _ ↦ by
      simp [P, N]
  have hμ1_4r : HasExpMoment (Measure.dirac (⟨0, le_rfl⟩ : NonposReal))
      (max (2 * (1 : ℝ)) (4 * (1 : ℝ))) := hasExpMoment_dirac_zero _
  have hμ1_2r : HasExpMoment (Measure.dirac (⟨0, le_rfl⟩ : NonposReal)) (2 * (1 : ℝ)) :=
    hasExpMoment_dirac_zero _
  have hμ1_le2 : expMoment (Measure.dirac (⟨0, le_rfl⟩ : NonposReal)) (2 * (1 : ℝ)) ≤ 2 := by
    rw [expMoment_dirac_zero]; norm_num
  have hpos_res : 0 < resolvent P (fullSolution 1 f N ν) 1 ξ U₀ :=
    example_weakIrreducibility_to_zero hν hsym hprm zero_lt_one (by norm_num) hμ1_4r hμ1_le2
      ξ U₀ hU₀_open h0_mem 1 zero_lt_one
  have hsol_zero : ∀ t : ℝ≥0, fullSolution 1 f N ν ξ t () = segment ξ 0 t := by
    have hy0 : (0 : ℝ≥0 → Euc 1) 0 = ξ ⟨0, le_rfl⟩ := (stepBoxPath_zero_eval zero_lt_one 1).symm
    let originNP : NonposReal := ⟨0, Set.mem_Iic.mpr le_rfl⟩
    have hsol0 : IsForcedDelaySol f ξ 0 0 := by
      refine ⟨isCadlag_zero_nnreal, fun t ↦ ?_⟩
      have hseg0 : ∀ s : ℝ, f (segment ξ 0 s.toNNReal) = 0 := fun s ↦ by
        have hs0 : segment ξ 0 s.toNNReal originNP = 0 := by
          rw [segment_apply isCadlag_zero_nnreal hy0 s.toNNReal originNP]
          have hadd : (s.toNNReal : ℝ) + (originNP : ℝ) = (s.toNNReal : ℝ) := add_zero _
          rw [hadd]
          exact (splicePath_of_nonneg ξ hy0 (NNReal.coe_nonneg s.toNNReal)).trans rfl
        ext i; fin_cases i
        have horig : (⟨0, le_rfl⟩ : NonposReal) = originNP := rfl
        simp [f, exampleDrift, horig, hs0]
      simp_rw [hseg0]
      simp [ξ]
    have hL0 : (fun s : ℝ≥0 ↦ levyProcess N ν s ()) = 0 := by
      have hsplit := levyProcess_ae_eq_split hν hsym hprm zero_lt_one
      rw [show P = Measure.dirac () from rfl, ae_dirac_eq, Filter.eventually_pure] at hsplit
      funext s
      rw [hsplit s]
      have hfin0 : finJumpSum N {z : Euc 1 | 1 < ‖z‖} s () = 0 :=
        finJumpSum_eq_zero_of_measure_eq_zero (by simp [N]) le_rfl
      have hsm0 : smallJumpLevy N ν 1 s () = 0 := by
        by_contra hne
        let η : ℝ≥0 := ⟨‖smallJumpLevy N ν 1 s ()‖ / 2, by positivity⟩
        have hη : 0 < η := Subtype.mk_lt_mk.mpr (half_pos (norm_pos_iff.mpr hne))
        have hdoob := measure_exists_smallJumpLevy_gt_le hν hprm zero_lt_one s hη
        have hint0 : (∫ z in {z : Euc 1 | 0 < ‖z‖ ∧ ‖z‖ ≤ 1}, ‖z‖ ^ 2 ∂ν) = 0 := by simp [ν]
        rw [hint0, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at hdoob
        have hmem : () ∈ {ω : Unit | ∃ u ≤ s, (η : ℝ) < ‖smallJumpLevy N ν 1 u ω‖} :=
          ⟨s, le_rfl, half_lt_self (norm_pos_iff.mpr hne)⟩
        have hp1 : P {ω : Unit | ∃ u ≤ s, (η : ℝ) < ‖smallJumpLevy N ν 1 u ω‖} = 1 := by
          have hu : {ω : Unit | ∃ u ≤ s, (η : ℝ) < ‖smallJumpLevy N ν 1 u ω‖} = Set.univ := by
            ext ⟨⟩; simpa using hmem
          simp [P, hu]
        rw [hp1, mul_one] at hdoob
        exact hη.ne' (ENNReal.coe_eq_zero.mp (le_bot_iff.mp hdoob))
      simp [hsm0, hfin0]
    have hforced0 : forcedDelaySol 1 f ξ 0 = 0 :=
      (eq_forcedDelaySol zero_lt_one (isLocalLipschitz_exampleDrift zero_lt_one 0 hμ1_2r)
        (measurable_exampleDrift zero_lt_one 0 hμ1_2r)
        (weakDissipativeData_exampleDrift 0 hμ1_4r)
        (isStable_weakDissipativeData_exampleDrift 0 hμ1_4r (by norm_num) hμ1_le2)
        ξ isCadlag_zero_nnreal rfl hsol0).symm
    intro t
    rw [fullSolution_apply, hL0, hforced0]
  refine ⟨U₀, ξ, hU₀_open, h0_mem, hpos_res, integral_undef fun hint ↦ ?_⟩
  have hnull : NullMeasurableSet
      (((fun t : ℝ≥0 ↦
          ‖Real.exp (-(t : ℝ)) * P.real {ω | fullSolution 1 f N ν ξ t ω ∈ U₀}‖) ⁻¹'
            Set.Ioi 0) ∩ Set.Ico 0 1) nnvolume :=
    (hint.1.norm.aemeasurable.nullMeasurable measurableSet_Ioi).inter
      measurableSet_Ico.nullMeasurableSet
  have heq :
      ((fun t : ℝ≥0 ↦
          ‖Real.exp (-(t : ℝ)) * P.real {ω | fullSolution 1 f N ν ξ t ω ∈ U₀}‖) ⁻¹'
            Set.Ioi 0) ∩ Set.Ico 0 1 = vitaliNNReal := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    have ht_mem_iff : ∀ (ht1 : t ≤ 1),
        segment ξ 0 t ∈ U₀ ↔ t ∈ vitaliNNReal := fun ht1 ↦ by
      dsimp only [U₀, ξ]
      rw [Set.mem_union, segment_mem_vitaliOpenUnion_iff zero_lt_one zero_lt_one ht1]
      refine ⟨fun h ↦ h.elim (fun hball ↦ ?_) id, Or.inr⟩
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hge := norm_segment_stepBoxPath_ge_of_le_one zero_lt_one zero_lt_one ht1
      have hlt_abs : Real.exp (-2 * (1 : ℝ)) < Real.exp (-2 * (1 : ℝ)) / 4 := hge.trans_lt hball
      linarith [Real.exp_pos (-2 * (1 : ℝ))]
    refine ⟨fun ⟨hpos, ht⟩ ↦ ?_, fun htV ↦ ⟨?_, vitaliNNReal_subset_Ico htV⟩⟩
    · by_contra htV
      have hnot : fullSolution 1 f N ν ξ t () ∉ U₀ := by
        rw [hsol_zero t]; exact fun hm ↦ htV ((ht_mem_iff ht.2.le).mp hm)
      have hempty : {ω : Unit | fullSolution 1 f N ν ξ t ω ∈ U₀} = ∅ := by
        ext ⟨⟩; simpa using hnot
      rw [hempty, measureReal_empty, mul_zero, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hmem : fullSolution 1 f N ν ξ t () ∈ U₀ := by
        rw [hsol_zero t]
        exact (ht_mem_iff (vitaliNNReal_subset_Ico htV).2.le).mpr htV
      have huniv : {ω : Unit | fullSolution 1 f N ν ξ t ω ∈ U₀} = Set.univ := by
        ext ⟨⟩; simpa using hmem
      have hp1 : P.real (Set.univ : Set Unit) = 1 := by simp [P, measureReal_def]
      rw [huniv, hp1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_pos _
  rw [heq] at hnull
  exact not_nullMeasurableSet_vitaliNNReal hnull

end NonSeparabilityAndMeasurability

/-! ### Joint non-vacuity witness for Proposition 3.1 -/

section NonVacuity

/-- Explicit non-zero pure-jump non-vacuity witness demonstrating that all hypotheses of
Proposition 3.1 (`weakIrreducibility_to_zero_of_weakDissipative`) are simultaneously satisfied on
the Banach phase space $D_1$ (`ExpCadlagPath 1 1`) with a nontrivial symmetric pure-jump Lévy
measure $\nu = \delta_{e_0} + \delta_{-e_0} \ne 0$ and its canonical Poisson random measure,
yielding both $\mathbb{P}(0 < \tau^1_{1/2} < \infty) = 1$ and
`IsWeaklyIrreducibleTo P (fullSolution 1 f N ν) 0`. -/
theorem nonvacuity_proposition31 :
    ∃ (P : Measure (Measure (Euc 1 × ℝ≥0)))
      (N : Measure (Euc 1 × ℝ≥0) → Measure (Euc 1 × ℝ≥0))
      (ν : Measure (Euc 1))
      (f : ExpCadlagPath 1 1 → Euc 1),
      ν ≠ 0 ∧
      IsLevyMeasure ν ∧
      IsSymmetricMeasure ν ∧
      IsPoissonRandomMeasure P N (ν.prod nnvolume) ∧
      P.real {ω | 0 < firstLargeJumpTime N (1 / 2) ω ∧ firstLargeJumpTime N (1 / 2) ω < ⊤} = 1 ∧
      IsLocalLipschitzDrift 1 f ∧
      Measurable[cylindricalMeasurableSpace 1 1] f ∧
      f 0 = 0 ∧
      ∃ (hd : WeakDissipativeData 1 f),
        hd.IsStable ∧
        IsWeaklyIrreducibleTo P (fullSolution 1 f N ν) 0 := by
  let e₁ : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  let ν : Measure (Euc 1) := Measure.dirac e₁ + Measure.dirac (-e₁)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁_norm
  have hne₁_ne : -e₁ ≠ 0 := neg_ne_zero.mpr he₁_ne
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have hu : ν Set.univ = 0 := by simp [h0]
    simp [ν] at hu
  have hν : IsLevyMeasure ν := by
    refine ⟨?_, ?_⟩
    · dsimp only [ν]
      rw [FunLike.coe_add, Pi.add_apply,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : Euc 1)),
        Measure.dirac_apply' _ (measurableSet_singleton (0 : Euc 1))]
      simp [he₁_ne, hne₁_ne]
    · refine (lintegral_mono fun z ↦
        ENNReal.ofReal_le_one.mpr (min_le_right _ _)).trans_lt ?_
      rw [lintegral_one]
      simp [ν]
  have hsym : IsSymmetricMeasure ν := by
    intro C hC
    have himg : Neg.neg '' C = Neg.neg ⁻¹' C := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
    have hd1 : Measure.dirac e₁ (Neg.neg ⁻¹' C) = Measure.dirac (-e₁) C := by
      rw [Measure.dirac_apply' _ (measurable_neg hC), Measure.dirac_apply' _ hC]; rfl
    have hd2 : Measure.dirac (-e₁) (Neg.neg ⁻¹' C) = Measure.dirac e₁ C := by
      have hpre : -e₁ ∈ Neg.neg ⁻¹' C ↔ e₁ ∈ C := by simp
      rw [Measure.dirac_apply' _ (measurable_neg hC), Measure.dirac_apply' _ hC]
      by_cases hm : e₁ ∈ C
      · rw [Set.indicator_of_mem (hpre.mpr hm), Set.indicator_of_mem hm]; rfl
      · rw [Set.indicator_of_notMem (mt hpre.mp hm), Set.indicator_of_notMem hm]
    rw [himg]
    dsimp only [ν]
    rw [FunLike.coe_add, Pi.add_apply, Pi.add_apply, hd1, hd2, add_comm]
  have : SigmaFinite ν := hν.sigmaFinite
  let P : Measure (Measure (Euc 1 × ℝ≥0)) := (ν.prod nnvolume).poissonLaw
  let N : Measure (Euc 1 × ℝ≥0) → Measure (Euc 1 × ℝ≥0) := id
  have hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume) :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
      Measure.laplaceFunctional_poissonLaw _ hf
  have htau1 :
      P.real {ω | 0 < firstLargeJumpTime N (1 / 2) ω ∧ firstLargeJumpTime N (1 / 2) ω < ⊤} = 1 := by
    rw [measureReal_firstLargeJumpTime_pos_lt_top_iff hν hprm (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm_gt : MeasurableSet {z : Euc 1 | (1 / 2 : ℝ) < ‖z‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hmem : e₁ ∈ {z : Euc 1 | (1 / 2 : ℝ) < ‖z‖} := by
      simp only [Set.mem_ofPred_eq, he₁_norm]; norm_num
    have hge1 : (1 : ℝ≥0∞) ≤ ν {z : Euc 1 | (1 / 2 : ℝ) < ‖z‖} := by
      dsimp only [ν]
      rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hm_gt, Set.indicator_of_mem hmem]
      exact le_self_add
    exact zero_lt_one.trans_le hge1
  let μ1 : Measure NonposReal := Measure.dirac ⟨0, le_rfl⟩
  let f : ExpCadlagPath 1 1 → Euc 1 := exampleDrift 0 μ1
  have hμ1_4r : HasExpMoment μ1 (max (2 * (1 : ℝ)) (4 * (1 : ℝ))) :=
    hasExpMoment_dirac_zero _
  have hμ1_2r : HasExpMoment μ1 (2 * (1 : ℝ)) := hasExpMoment_dirac_zero _
  have hμ1_le2 : expMoment μ1 (2 * (1 : ℝ)) ≤ 2 := by
    rw [expMoment_dirac_zero]; norm_num
  let hd := weakDissipativeData_exampleDrift (r := 1) 0 hμ1_4r
  have hstab : hd.IsStable :=
    isStable_weakDissipativeData_exampleDrift (r := 1) 0 hμ1_4r (by norm_num) hμ1_le2
  have hf0 : f 0 = 0 := by simp [f]
  refine ⟨P, N, ν, f, hν_ne, hν, hsym, hprm, htau1,
    isLocalLipschitz_exampleDrift zero_lt_one 0 hμ1_2r,
    measurable_exampleDrift zero_lt_one 0 hμ1_2r,
    hf0, hd, hstab, ?_⟩
  exact weakIrreducibility_to_zero_of_weakDissipative hν hsym hprm zero_lt_one
    (isLocalLipschitz_exampleDrift zero_lt_one 0 hμ1_2r)
    (measurable_exampleDrift zero_lt_one 0 hμ1_2r)
    hf0 hd hstab

end NonVacuity

end Papers.arxiv_2509_01519
