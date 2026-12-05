module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.StationaryLindley
public import Papers.arxiv_2505_03168.Interchange
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz

/-!
# Bounded-Lipschitz Strong Interchange Under Weak Convergence and the `GI/G/1` Lindley Queue

This module formalizes the metric-space weak-convergence strong interchange theory and the
single-server `GI/G/1` Lindley queue application from Section 2 of Peter W. Glynn and Zeyu Zheng,
*Approximation of Markov Chain Expectations and the Key Role of Stationary Distribution
Convergence* (`arXiv:2505.03168`, `main_in_template.tex`,
lines 299–375), under standard Lean axioms:

1. **Random iterated function systems and `Lip_b(1)` inclusion**:
   - Forward i.i.d. random IFS trajectory `randomIFSForward` and `m`-step marginal law
     identification `infinitePi_map_randomIFSForward_eq_pow`.
   - Mean Lipschitz contraction implies `kernelObsOp Q f ∈ lipBoundedSet r` and
     `HasFunctionInclusion Q (lipBoundedSet 1)`.
2. **Kantorovich–Rubinstein `W_1` duality for `ipmDist (lipSet 1)`**:
   - Exact identification of `ipmDist (lipSet 1) μ η` with `TauCeti.wassersteinEDist 1 μ η`
     both under finite first moments on standard Borel pseudometric spaces and unconditionally on
     compact pseudometric spaces.
3. **Weak convergence and bounded-Lipschitz strong interchange**:
   - Weak convergence `TendstoWeakly`, almost-sure pushforward criterion
     `tendstoWeakly_of_ae_tendsto_map`, coupling and truncated-transport bounds for
     `ipmDist (lipBoundedSet 1)`, convergence `ipmDist (lipBoundedSet 1) (η i) η_inf → 0` on any
     separable pseudometric space, uniform-in-time bounded-Lipschitz strong interchange, and
     diagonal convergence.
4. **Single-server `GI/G/1` Lindley delay sequence**:
   - Contraction `hasFunctionInclusion_lindleyKernel_lipBoundedSet_one`, existence and uniqueness
     of stationary delay laws along monotone negative-drift approximations `Z n ↗ Z_inf`,
     verification of all weak-convergence interchange hypotheses via the finite last-positive-time
     partial-sum supremum identity, uniform-in-time `lipBoundedSet 1` convergence, and a concrete
     non-degenerate stochastic witness.

Contractive random iterated function systems on complete separable metric spaces (and closed
subsets of `EuclideanSpace ℝ (Fin d)`) are formalized in
`Papers.arxiv_2505_03168.ContractiveIFS`.

## Source correspondence

* `main_in_template.tex` (`arXiv:2505.03168`):
  - Section 2, Eq. `(+13)` and random IFS `Lip_b(1)` inclusion (lines 299–320):
    `randomIFSForward`, `infinitePi_map_randomIFSForward_eq_pow`,
    `kernelObsOp_mem_lipBoundedSet_of_randomIFS`,
    `hasFunctionInclusion_lipBoundedSet_one_of_randomIFS`.
  - Section 2, Remark 2.4 `W_1` duality (lines 322–323):
    `ofReal_ipmDist_lipSet_one_eq_wassersteinEDist`,
    `ipmDist_lipSet_one_eq_wassersteinEDist_toReal`,
    `ofReal_ipmDist_lipSet_one_eq_wassersteinEDist_of_compactSpace`,
    `ipmDist_lipSet_one_eq_wassersteinEDist_toReal_of_compactSpace`.
  - Section 2, Proposition 2 and Eq. `(2.7)` (lines 324–345):
    `TendstoWeakly`, `tendstoWeakly_of_ae_tendsto_map`,
    `ipmDist_lipBoundedSet_one_le_integral_min_dist_two`,
    `ofReal_ipmDist_lipBoundedSet_one_le_transportCost_truncated_dist`,
    `tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly`,
    `tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange`,
    `tendsto_ipmDist_lipBoundedSet_pow_seq_of_weak_interchange`.
  - Section 2, Example 2.1 `GI/G/1` queue (lines 349–375):
    `abs_lindleyStep_sub_le`, `kernelObsOp_lindleyKernel_apply`,
    `hasFunctionInclusion_lindleyKernel_lipBoundedSet_one`,
    `tendstoWeakly_lindleyKernel_pow_stationary`, `lastPosTime`, `lastPosTime_mono`,
    `iSup_eq_sup'_of_lastPosTime_le`, `tendstoWeakly_lindleyStationaryMeasure_of_monotone`,
    `tendsto_iSup_ipmDist_lipBoundedSet_lindleyKernel_pow`,
    `exists_lindley_monotone_interchange_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 1. Random Iterated Function Systems and `Lip_b(1)` Inclusion -/

section RandomIFSInclusion

/-- Forward random iterated function system trajectory `X_0 = x`,
`X_{m+1}(ω) = φ m ω (X_m(ω))`. -/
def randomIFSForward {Ω S : Type*} (φ : ℕ → Ω → S → S) (x : S) : ℕ → Ω → S
  | 0, _ => x
  | m + 1, ω => φ m ω (randomIFSForward φ x m ω)

theorem randomIFSForward_def {Ω S : Type*} (φ : ℕ → Ω → S → S) (x : S) :
    randomIFSForward φ x = fun m ω ↦
      Nat.rec x (fun k rec ↦ φ k ω rec) m := by
  ext m ω
  induction m with
  | zero => rfl
  | succ m ih => simp [randomIFSForward, ih]

@[simp, grind =]
theorem randomIFSForward_zero {Ω S : Type*} (φ : ℕ → Ω → S → S) (x : S) (ω : Ω) :
    randomIFSForward φ x 0 ω = x := by rfl

@[simp, grind =]
theorem randomIFSForward_succ {Ω S : Type*} (φ : ℕ → Ω → S → S) (x : S) (m : ℕ) (ω : Ω) :
    randomIFSForward φ x (m + 1) ω = φ m ω (randomIFSForward φ x m ω) := by rfl

private def randomIFSForwardFin {Ω S : Type*} (ψ : Ω → S → S) (x : S) :
    (m : ℕ) → (Fin m → Ω) → S
  | 0, _ => x
  | m + 1, w => ψ (w (Fin.last m)) (randomIFSForwardFin ψ x m (Fin.init w))

private lemma randomIFSForward_eq_fin {Ω S : Type*} (ψ : Ω → S → S) (x : S) (m : ℕ)
    (ω : ℕ → Ω) :
    randomIFSForward (fun k u ↦ ψ (u k)) x m ω =
      randomIFSForwardFin ψ x m (fun i : Fin m ↦ ω i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [randomIFSForward_succ, randomIFSForwardFin, Fin.val_last, ih]
    rfl

private lemma measurable_randomIFSForwardFin {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) (x : S) (m : ℕ) :
    Measurable (randomIFSForwardFin ψ x m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hinit : Measurable (Fin.init : (Fin (m + 1) → Ω) → Fin m → Ω) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    exact hψ.comp ((measurable_pi_apply (Fin.last m)).prodMk (ih.comp hinit))

/-- Under the i.i.d. product measure `Measure.infinitePi (fun _ : ℕ ↦ P)`, the `m`-step forward
random IFS state `randomIFSForward (fun k ω ↦ ψ (ω k)) x m` has distribution `(Q ^ m) x`
whenever `Q y = P.map (fun u ↦ ψ u y)` for every `y : S`. -/
theorem infinitePi_map_randomIFSForward_eq_pow {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ : Measurable (Function.uncurry ψ)) {Q : Kernel S S} [IsMarkovKernel Q]
    (hQ : ∀ y : S, Q y = P.map (fun u ↦ ψ u y)) (x : S) (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map
        (randomIFSForward (fun k ω ↦ ψ (ω k)) x m) = (Q ^ m) x := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  let X : ℕ → (ℕ → Ω) → S := randomIFSForward (fun k ω ↦ ψ (ω k)) x
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ by
    have hproj : Measurable (fun (ω : ℕ → Ω) (i : Fin k) ↦ ω i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
    have heq : X k = randomIFSForwardFin ψ x k ∘ fun ω (i : Fin k) ↦ ω i :=
      funext (randomIFSForward_eq_fin ψ x k)
    rw [heq]
    exact (measurable_randomIFSForwardFin hψ x k).comp hproj
  induction m with
  | zero =>
    change P_iid.map (fun _ ↦ x) = (Q ^ 0) x
    rw [Measure.map_const, measure_univ, one_smul, pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ m ih =>
    have hindep_coord : iIndepFun (fun k (ω : ℕ → Ω) ↦ ω k) P_iid :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hindep_pref : IndepFun (fun (ω : ℕ → Ω) (i : Set.Iio m) ↦ ω i) (fun ω ↦ ω m) P_iid :=
      (ProbabilityTheory.iIndepFun.indepFun_set (Set.Iio m) {m}
        (Set.disjoint_singleton_right.2 (lt_irrefl m)) hindep_coord measurable_pi_apply).comp
        measurable_id
        (show Measurable (fun z : ∀ _ : ({m} : Set ℕ), Ω ↦ z ⟨m, rfl⟩) from
          measurable_pi_apply (⟨m, rfl⟩ : ({m} : Set ℕ)))
    have hindep : IndepFun (fun ω ↦ ω m) (X m) P_iid := by
      let res : (∀ _ : Set.Iio m, Ω) → Fin m → Ω := fun z i ↦ z ⟨i, i.isLt⟩
      have hres : Measurable res :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i, i.isLt⟩ : Set.Iio m)
      have heq : X m = (randomIFSForwardFin ψ x m ∘ res) ∘ fun ω (i : Set.Iio m) ↦ ω i :=
        funext (randomIFSForward_eq_fin ψ x m)
      rw [heq]
      exact (hindep_pref.comp ((measurable_randomIFSForwardFin hψ x m).comp hres)
        measurable_id).symm
    have hprod_map : P_iid.map (fun ω ↦ (ω m, X m ω)) = P.prod ((Q ^ m) x) := by
      have hp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
        (hX_meas m).aemeasurable).mp hindep
      rw [Measure.infinitePi_map_eval, ih] at hp
      exact hp
    have hstep_eq : X (m + 1) = Function.uncurry ψ ∘ fun ω ↦ (ω m, X m ω) := by
      ext ω; rfl
    change P_iid.map (X (m + 1)) = (Q ^ (m + 1)) x
    rw [hstep_eq, ← Measure.map_map hψ ((measurable_pi_apply m).prodMk (hX_meas m)), hprod_map]
    have hpow : (Q ^ (m + 1) : Kernel S S) = Q ∘ₖ (Q ^ m) := by
      rw [Nat.add_comm m 1, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply]
    ext s hs
    rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    refine lintegral_congr fun y ↦ ?_
    have hψy : Measurable (fun u ↦ ψ u y) :=
      hψ.comp (measurable_id.prodMk measurable_const)
    rw [hQ y, Measure.map_apply hψy hs]
    rfl

/-- Mean Lipschitz contraction of a random mapping `φ : Ω → S → S` with constant `r` implies that
`kernelObsOp Q` maps `lipBoundedSet 1` into `lipBoundedSet r`. -/
theorem kernelObsOp_mem_lipBoundedSet_of_randomIFS {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → S → S}
    (hφ_meas : ∀ x : S, Measurable (fun ω ↦ φ ω x))
    {Q : Kernel S S} (hQ : ∀ x : S, Q x = P.map (fun ω ↦ φ ω x)) {r : ℝ}
    (hint : ∀ x y : S, Integrable (fun ω ↦ dist (φ ω x) (φ ω y)) P)
    (hcontr : ∀ x y : S, ∫ ω, dist (φ ω x) (φ ω y) ∂P ≤ r * dist x y)
    {f : S → ℝ} (hf : f ∈ lipBoundedSet 1) :
    kernelObsOp Q f ∈ lipBoundedSet r := by
  have hf_meas : Measurable f := measurable_of_mem_lipBoundedSet hf
  have hf_bdd := (mem_lipBoundedSet_iff.mp hf).1
  have hf_lip := (mem_lipBoundedSet_iff.mp hf).2
  have hobs_eq : ∀ x : S, kernelObsOp Q f x = ∫ ω, f (φ ω x) ∂P := fun x ↦ by
    rw [kernelObsOp_apply, hQ x,
      integral_map (hφ_meas x).aemeasurable hf_meas.aestronglyMeasurable]
  have h_int_f : ∀ x : S, Integrable (fun ω ↦ f (φ ω x)) P := fun x ↦
    Integrable.of_bound (hf_meas.comp (hφ_meas x)).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (φ ω x))
  rw [mem_lipBoundedSet_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hobs_eq x]
    have hnorm : ∀ ω, ‖f (φ ω x)‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd (φ ω x)
    have hle := norm_integral_le_of_norm_le_const (ae_of_all P hnorm)
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
      mul_one] using hle
  · rw [hobs_eq x, hobs_eq y, ← integral_sub (h_int_f x) (h_int_f y)]
    calc |∫ ω, (f (φ ω x) - f (φ ω y)) ∂P|
        ≤ ∫ ω, |f (φ ω x) - f (φ ω y)| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ f (φ ω x) - f (φ ω y))
      _ ≤ ∫ ω, dist (φ ω x) (φ ω y) ∂P := by
          refine integral_mono ((h_int_f x).sub (h_int_f y)).abs (hint x y) fun ω ↦ ?_
          simpa only [one_mul] using hf_lip (φ ω x) (φ ω y)
      _ ≤ r * dist x y := hcontr x y

/-- If `Q x = P.map (fun ω ↦ φ ω x)` satisfies mean Lipschitz contraction with constant `r ≤ 1`,
then `Q` has the `lipBoundedSet 1` inclusion property. -/
theorem hasFunctionInclusion_lipBoundedSet_one_of_randomIFS {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → S → S}
    (hφ_meas : ∀ x : S, Measurable (fun ω ↦ φ ω x))
    {Q : Kernel S S} (hQ : ∀ x : S, Q x = P.map (fun ω ↦ φ ω x)) {r : ℝ} (hr1 : r ≤ 1)
    (hint : ∀ x y : S, Integrable (fun ω ↦ dist (φ ω x) (φ ω y)) P)
    (hcontr : ∀ x y : S, ∫ ω, dist (φ ω x) (φ ω y) ∂P ≤ r * dist x y) :
    HasFunctionInclusion Q (lipBoundedSet 1) := by
  rw [hasFunctionInclusion_iff]
  intro f hf
  exact lipBoundedSet_mono hr1
    (kernelObsOp_mem_lipBoundedSet_of_randomIFS hφ_meas hQ hint hcontr hf)

end RandomIFSInclusion

/-! ### 2. Kantorovich–Rubinstein `W_1` Duality for `ipmDist (lipSet 1)` -/

section WassersteinDuality

private lemma mem_lipSet_one_iff_lipschitzWith {S : Type*} [PseudoMetricSpace S] {f : S → ℝ} :
    f ∈ lipSet (S := S) 1 ↔ LipschitzWith 1 f := by
  refine ⟨lipschitzWith_of_mem_lipSet zero_le_one, fun hf ↦ ?_⟩
  rw [mem_lipSet_iff]
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y

private lemma ofReal_ipmDist_lipSet_one_eq_of_eq_iSup {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] {μ η : Measure S}
    (hW_ne_top : TauCeti.wassersteinEDist 1 μ η ≠ ⊤)
    (hint_μ : ∀ ⦃f : S → ℝ⦄, LipschitzWith 1 f → Integrable f μ)
    (hint_η : ∀ ⦃f : S → ℝ⦄, LipschitzWith 1 f → Integrable f η)
    (hKR : TauCeti.wassersteinEDist 1 μ η =
      ⨆ (f : S → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂η)) :
    ENNReal.ofReal (ipmDist (lipSet 1) μ η) = TauCeti.wassersteinEDist 1 μ η := by
  set W := TauCeti.wassersteinEDist 1 μ η
  have hbound : ∀ f ∈ lipSet (S := S) 1, |∫ x, f x ∂μ - ∫ x, f x ∂η| ≤ W.toReal := by
    intro f hf
    have hlip : LipschitzWith 1 f := mem_lipSet_one_iff_lipschitzWith.mp hf
    have hpos : ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂η) ≤ W :=
      TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip (hint_μ hlip) (hint_η hlip)
    have hneg_raw : ENNReal.ofReal (∫ x, (-f x) ∂μ - ∫ x, (-f x) ∂η) ≤ W :=
      TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip.neg
        (hint_μ hlip).neg (hint_η hlip).neg
    simp only [integral_neg] at hneg_raw
    have h_abs : ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂η| ≤ W := by
      rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂η) with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0]
        convert hneg_raw using 2
        ring
    exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp h_abs
  have hipm_le : ipmDist (lipSet 1) μ η ≤ W.toReal :=
    ipmDist_le_of_forall_le ENNReal.toReal_nonneg hbound
  have hbdd : BddAbove (insert (0 : ℝ) ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂η|) '' lipSet 1)) := by
    refine ⟨W.toReal, ?_⟩
    rintro r (rfl | ⟨f, hf, rfl⟩)
    · exact ENNReal.toReal_nonneg
    · exact hbound f hf
  refine le_antisymm ?_ ?_
  · calc ENNReal.ofReal (ipmDist (lipSet 1) μ η)
        ≤ ENNReal.ofReal W.toReal := ENNReal.ofReal_le_ofReal hipm_le
      _ = W := ENNReal.ofReal_toReal hW_ne_top
  · rw [hKR]
    refine iSup₂_le fun f hlip ↦ ENNReal.ofReal_le_ofReal ?_
    have hf_mem : f ∈ lipSet 1 := mem_lipSet_one_iff_lipschitzWith.mpr hlip
    have hmem_img : |∫ x, f x ∂μ - ∫ x, f x ∂η| ∈
        insert (0 : ℝ) ((fun g ↦ |∫ x, g x ∂μ - ∫ x, g x ∂η|) '' lipSet 1) :=
      mem_insert_of_mem 0 ⟨f, hf_mem, rfl⟩
    rw [ipmDist_def]
    exact (le_abs_self _).trans (le_csSup hbdd hmem_img)

/-- Kantorovich–Rubinstein `W_1` duality for `ipmDist (lipSet 1)` in `ℝ≥0∞`: for probability
measures with finite first moments on a second-countable standard Borel pseudometric space,
`ENNReal.ofReal (ipmDist (lipSet 1) μ η) = TauCeti.wassersteinEDist 1 μ η`. -/
theorem ofReal_ipmDist_lipSet_one_eq_wassersteinEDist {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [StandardBorelSpace S] {μ η : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hη : TauCeti.HasFiniteMoment 1 η) :
    ENNReal.ofReal (ipmDist (lipSet 1) μ η) = TauCeti.wassersteinEDist 1 μ η :=
  ofReal_ipmDist_lipSet_one_eq_of_eq_iSup
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hη)
    (fun _ hf ↦ hμ.integrable_of_lipschitzWith hf)
    (fun _ hf ↦ hη.integrable_of_lipschitzWith hf)
    (TauCeti.wassersteinEDist_one_eq_iSup hμ hη)

/-- Real-valued Kantorovich–Rubinstein `W_1` duality for `ipmDist (lipSet 1)` under finite first
moments: `ipmDist (lipSet 1) μ η = (TauCeti.wassersteinEDist 1 μ η).toReal`. -/
theorem ipmDist_lipSet_one_eq_wassersteinEDist_toReal {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [StandardBorelSpace S] {μ η : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hη : TauCeti.HasFiniteMoment 1 η) :
    ipmDist (lipSet 1) μ η = (TauCeti.wassersteinEDist 1 μ η).toReal := by
  rw [← ofReal_ipmDist_lipSet_one_eq_wassersteinEDist hμ hη,
    ENNReal.toReal_ofReal (ipmDist_nonneg _ _ _)]

/-- Unconditional Kantorovich–Rubinstein `W_1` duality in `ℝ≥0∞` on a compact pseudometric space:
`ENNReal.ofReal (ipmDist (lipSet 1) μ η) = TauCeti.wassersteinEDist 1 μ η`. -/
theorem ofReal_ipmDist_lipSet_one_eq_wassersteinEDist_of_compactSpace {S : Type*}
    [PseudoMetricSpace S] [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ η : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    ENNReal.ofReal (ipmDist (lipSet 1) μ η) = TauCeti.wassersteinEDist 1 μ η := by
  have hNE : Nonempty S := μ.nonempty_of_neZero
  obtain ⟨x₀⟩ := hNE
  obtain ⟨D, hD⟩ := (isCompact_range (continuous_id.dist continuous_const :
    Continuous fun x : S ↦ dist x x₀)).bddAbove
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ η ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * max D 0)) ?_
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    have hfμ : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfη : Integrable f η := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂η =
        ∫ x, (f x - f x₀) ∂μ - ∫ x, (f x - f x₀) ∂η := by
      rw [integral_sub hfμ (integrable_const _), integral_sub hfη (integrable_const _)]
      simp
    rw [hshift]
    have hnorm : ∀ x : S, ‖f x - f x₀‖ ≤ max D 0 := fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (f x) (f x₀)
          ≤ (1 : ℝ≥0) * dist x x₀ := hf.dist_le_mul x x₀
        _ = dist x x₀ := one_mul _
        _ ≤ D := hD ⟨x, rfl⟩
        _ ≤ max D 0 := le_max_left D 0
    have h1 := norm_integral_le_of_norm_le_const (ae_of_all μ hnorm)
    have h2 := norm_integral_le_of_norm_le_const (ae_of_all η hnorm)
    simp only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
      mul_one] at h1 h2
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  exact ofReal_ipmDist_lipSet_one_eq_of_eq_iSup hW_ne_top
    (fun _ hf ↦ hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ hf ↦ hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace

/-- Real-valued Kantorovich–Rubinstein `W_1` duality on a compact pseudometric space:
`ipmDist (lipSet 1) μ η = (TauCeti.wassersteinEDist 1 μ η).toReal`. -/
theorem ipmDist_lipSet_one_eq_wassersteinEDist_toReal_of_compactSpace {S : Type*}
    [PseudoMetricSpace S] [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ η : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    ipmDist (lipSet 1) μ η = (TauCeti.wassersteinEDist 1 μ η).toReal := by
  rw [← ofReal_ipmDist_lipSet_one_eq_wassersteinEDist_of_compactSpace μ η,
    ENNReal.toReal_ofReal (ipmDist_nonneg _ _ _)]

end WassersteinDuality

/-! ### 3. Weak Convergence and Bounded-Lipschitz Strong Interchange -/

section WeakInterchange

/-- Weak convergence `η i ⇒ η_inf` along a filter `l` in the space `ProbabilityMeasure S` of
probability measures. -/
def TendstoWeakly {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (η : ι → Measure S) [∀ i, IsProbabilityMeasure (η i)] (η_inf : Measure S)
    [IsProbabilityMeasure η_inf] (l : Filter ι) : Prop :=
  Tendsto (fun i ↦ (η i).toProbabilityMeasure) l (𝓝 η_inf.toProbabilityMeasure)

theorem tendstoWeakly_def {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (η : ι → Measure S) [∀ i, IsProbabilityMeasure (η i)]
    (η_inf : Measure S) [IsProbabilityMeasure η_inf] (l : Filter ι) :
    TendstoWeakly η η_inf l ↔
      Tendsto (fun i ↦ (η i).toProbabilityMeasure) l (𝓝 η_inf.toProbabilityMeasure) := by rfl

@[simp, grind =]
theorem tendstoWeakly_iff {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {η : ι → Measure S} [∀ i, IsProbabilityMeasure (η i)]
    {η_inf : Measure S} [IsProbabilityMeasure η_inf] {l : Filter ι} :
    TendstoWeakly η η_inf l ↔
      Tendsto (fun i ↦ (η i).toProbabilityMeasure) l (𝓝 η_inf.toProbabilityMeasure) := by rfl

/-- Coupling bound for `ipmDist (lipBoundedSet 1)`: if `Λ₁` has law `μ` and `Λ₂` has law `η` on a
common probability space `(Ω, P)`, then
`ipmDist (lipBoundedSet 1) μ η ≤ ∫ ω, min (dist (Λ₁ ω) (Λ₂ ω)) 2 ∂P`. -/
theorem ipmDist_lipBoundedSet_one_le_integral_min_dist_two {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ η : Measure S}
    {Λ₁ Λ₂ : Ω → S} (hΛ₁_meas : Measurable Λ₁) (hΛ₂_meas : Measurable Λ₂)
    (hΛ₁ : P.map Λ₁ = μ) (hΛ₂ : P.map Λ₂ = η) :
    ipmDist (lipBoundedSet 1) μ η ≤ ∫ ω, min (dist (Λ₁ ω) (Λ₂ ω)) 2 ∂P := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hmin_int : Integrable (fun ω ↦ min (dist (Λ₁ ω) (Λ₂ ω)) 2) P :=
    Integrable.of_bound ((hΛ₁_meas.dist hΛ₂_meas).min measurable_const).aestronglyMeasurable 2
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_two)]
        exact min_le_right _ _)
  refine ipmDist_le_of_forall_le
    (integral_nonneg fun _ ↦ le_min dist_nonneg zero_le_two) fun f hf ↦ ?_
  have hf_meas : Measurable f := measurable_of_mem_lipBoundedSet hf
  have hf_bdd := (mem_lipBoundedSet_iff.mp hf).1
  have hf_lip := (mem_lipBoundedSet_iff.mp hf).2
  have hf₁ : Integrable (fun ω ↦ f (Λ₁ ω)) P :=
    Integrable.of_bound (hf_meas.comp hΛ₁_meas).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (Λ₁ ω))
  have hf₂ : Integrable (fun ω ↦ f (Λ₂ ω)) P :=
    Integrable.of_bound (hf_meas.comp hΛ₂_meas).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (Λ₂ ω))
  rw [← hΛ₁, ← hΛ₂, integral_map hΛ₁_meas.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hΛ₂_meas.aemeasurable hf_meas.aestronglyMeasurable, ← integral_sub hf₁ hf₂]
  calc |∫ ω, (f (Λ₁ ω) - f (Λ₂ ω)) ∂P|
      ≤ ∫ ω, |f (Λ₁ ω) - f (Λ₂ ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ f (Λ₁ ω) - f (Λ₂ ω))
    _ ≤ ∫ ω, min (dist (Λ₁ ω) (Λ₂ ω)) 2 ∂P := by
        refine integral_mono (hf₁.sub hf₂).abs hmin_int fun ω ↦ le_min ?_ ?_
        · simpa only [one_mul] using hf_lip (Λ₁ ω) (Λ₂ ω)
        · calc |f (Λ₁ ω) - f (Λ₂ ω)|
              ≤ |f (Λ₁ ω)| + |f (Λ₂ ω)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hf_bdd (Λ₁ ω)) (hf_bdd (Λ₂ ω))
            _ = 2 := by norm_num

/-- Weak duality bound in `ℝ≥0∞` between `ipmDist (lipBoundedSet 1)` and optimal transport with
truncated ground distance `min (dist x y) 2`. -/
theorem ofReal_ipmDist_lipBoundedSet_one_le_transportCost_truncated_dist {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ η : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    ENNReal.ofReal (ipmDist (lipBoundedSet 1) μ η) ≤
      TauCeti.transportCost (fun z : S × S ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ η := by
  set T := TauCeti.transportCost (fun z : S × S ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ η
  by_cases hT : T = ⊤
  · rw [hT]; exact le_top
  refine (ENNReal.ofReal_le_iff_le_toReal hT).mpr ?_
  refine ipmDist_le_of_forall_le ENNReal.toReal_nonneg fun f hf ↦ ?_
  have hlip : LipschitzWith 1 f :=
    lipschitzWith_of_mem_lipSet zero_le_one (mem_lipSet_iff.mpr (mem_lipBoundedSet_iff.mp hf).2)
  have hfb : ∀ x : S, ‖f x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs]; exact (mem_lipBoundedSet_iff.mp hf).1 x
  have hpos := TauCeti.ofReal_integral_sub_integral_le_transportCost_truncated_dist
    (μ := μ) (ν := η) hlip hfb
  have hneg := TauCeti.ofReal_integral_sub_integral_le_transportCost_truncated_dist
    (μ := μ) (ν := η) hlip.neg (fun x ↦ by simpa using hfb x)
  simp only [mul_one, Pi.neg_apply, integral_neg] at hpos hneg
  refine (ENNReal.ofReal_le_iff_le_toReal hT).mp ?_
  rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂η) with h0 | h0
  · rwa [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0]
    convert hneg using 2
    ring

/-- On any separable pseudometric space, weak convergence `TendstoWeakly η η_inf l` implies
bounded-Lipschitz IPM convergence `ipmDist (lipBoundedSet 1) (η i) η_inf → 0`. -/
theorem tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly {ι S : Type*} [PseudoMetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {η : ι → Measure S} [∀ i, IsProbabilityMeasure (η i)]
    {η_inf : Measure S} [IsProbabilityMeasure η_inf] {l : Filter ι}
    (hweak : TendstoWeakly η η_inf l) :
    Tendsto (fun i ↦ ipmDist (lipBoundedSet 1) (η i) η_inf) l (𝓝 0) := by
  have htr : Tendsto (fun i ↦ TauCeti.transportCost
      (fun z : S × S ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * 1))) (η i) η_inf) l (𝓝 0) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      (TauCeti.tendsto_probabilityMeasure_iff_transportCost_truncated_dist
        (R := (1 : ℝ)) zero_lt_one).mp (tendstoWeakly_iff.mp hweak)
  simp only [mul_one] at htr
  have hofReal : Tendsto (fun i ↦ ENNReal.ofReal (ipmDist (lipBoundedSet 1) (η i) η_inf))
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htr (fun _ ↦ zero_le)
      fun i ↦ ofReal_ipmDist_lipBoundedSet_one_le_transportCost_truncated_dist (η i) η_inf
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hofReal
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (ipmDist_nonneg _ _ _),
    ENNReal.toReal_zero] using htoReal

/-- Bounded-Lipschitz strong interchange on a separable pseudometric space: if each Markov kernel
`P n` and `P_inf` preserves `lipBoundedSet 1` and admits an invariant probability distribution
`π n` / `π_inf`, one-step transitions satisfy `P n y ⇒ P_inf y`, `(P_inf ^ m) y ⇒ π_inf` as
`m → ∞`, and `π n ⇒ π_inf` as `n → ∞`, then
`⨆ m : ℕ, ipmDist (lipBoundedSet 1) ((P n ^ m) x) ((P_inf ^ m) x) → 0` for every `x : S`. -/
theorem tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange {S : Type*}
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (hinc : ∀ n, HasFunctionInclusion (P n) (lipBoundedSet 1))
    (hinc_inf : HasFunctionInclusion P_inf (lipBoundedSet 1))
    (h1 : ∀ y : S, TendstoWeakly (fun n ↦ P n y) (P_inf y) atTop)
    (h2 : ∀ y : S, TendstoWeakly (fun m ↦ (P_inf ^ m) y) π_inf atTop)
    (h3 : TendstoWeakly π π_inf atTop) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1) ((P n ^ m) x) ((P_inf ^ m) x))
      atTop (𝓝 0) :=
  tendsto_iSup_ipmDist_pow_of_interchange
    (fun _ ↦ measurable_of_mem_lipBoundedSet)
    (isUniversallyBounded_lipBoundedSet 1)
    P P_inf hπ hπ_inf hinc hinc_inf
    (fun y ↦ tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly (h1 y))
    (fun y ↦ tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly (h2 y))
    (tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly h3) x

/-- Diagonal convergence in `ipmDist (lipBoundedSet 1)` under weak-convergence strong interchange
hypotheses: along any sequence `m_seq : ℕ → ℕ` with `m_seq n → ∞`,
`ipmDist (lipBoundedSet 1) ((P n ^ (m_seq n)) x) π_inf → 0`. -/
theorem tendsto_ipmDist_lipBoundedSet_pow_seq_of_weak_interchange {S : Type*}
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (hinc : ∀ n, HasFunctionInclusion (P n) (lipBoundedSet 1))
    (hinc_inf : HasFunctionInclusion P_inf (lipBoundedSet 1))
    (h1 : ∀ y : S, TendstoWeakly (fun n ↦ P n y) (P_inf y) atTop)
    (h2 : ∀ y : S, TendstoWeakly (fun m ↦ (P_inf ^ m) y) π_inf atTop)
    (h3 : TendstoWeakly π π_inf atTop)
    {m_seq : ℕ → ℕ} (hm : Tendsto m_seq atTop atTop) (x : S) :
    Tendsto (fun n ↦ ipmDist (lipBoundedSet 1) ((P n ^ (m_seq n)) x) π_inf) atTop (𝓝 0) :=
  tendsto_ipmDist_pow_seq_of_interchange
    (isUniversallyBounded_lipBoundedSet 1) P P_inf
    (tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange
      P P_inf hπ hπ_inf hinc hinc_inf h1 h2 h3)
    (fun y ↦ tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly (h2 y))
    hm x

/-- Almost-sure convergence `Y i ω → Y_inf ω` along a countably generated filter `l` on a
probability space `(Ω, P)` implies weak convergence `TendstoWeakly η η_inf l` of pushforward laws
`η i = P.map (Y i)` to `η_inf = P.map Y_inf`. -/
theorem tendstoWeakly_of_ae_tendsto_map {ι Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {η : ι → Measure S} [∀ i, IsProbabilityMeasure (η i)]
    {η_inf : Measure S} [IsProbabilityMeasure η_inf]
    {Y : ι → Ω → S} {Y_inf : Ω → S}
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hY_inf_meas : AEMeasurable Y_inf P)
    (hη : ∀ i, η i = P.map (Y i)) (hη_inf : η_inf = P.map Y_inf)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun i ↦ Y i ω) l (𝓝 (Y_inf ω))) :
    TendstoWeakly η η_inf l := by
  have hprob : ∀ {f : Ω → S}, AEMeasurable f P → IsProbabilityMeasure (P.map f) :=
    fun hf ↦ ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩
  rw [tendstoWeakly_iff]
  have hd := tendstoInDistribution_of_ae_tendsto hY_meas hY_inf_meas hlim
  have heq_i : (fun i ↦ (η i).toProbabilityMeasure) =
      fun i ↦ ⟨P.map (Y i), hprob (hY_meas i)⟩ := by
    ext i : 1; apply Subtype.ext; exact hη i
  have heq_inf : η_inf.toProbabilityMeasure = ⟨P.map Y_inf, hprob hY_inf_meas⟩ := by
    apply Subtype.ext; exact hη_inf
  rw [heq_i, heq_inf]
  exact hd.tendsto

end WeakInterchange

/-! ### 4. Single-Server `GI/G/1` Lindley Delay Sequence -/

section LindleyQueue

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → S}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩

/-- Pointwise non-expansiveness `|lindleyStep x z - lindleyStep y z| ≤ |x - y|` of the one-step
Lindley reflection map. -/
theorem abs_lindleyStep_sub_le (x y z : ℝ) :
    |lindleyStep x z - lindleyStep y z| ≤ |x - y| := by
  simp only [lindleyStep_apply]
  rw [abs_le]
  have hxy := abs_le.mp (le_refl |x - y|)
  rcases le_total 0 (x + z) with hx | hx <;> rcases le_total 0 (y + z) with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]; constructor <;> linarith
  · simp [max_eq_right hx, max_eq_left hy]; constructor <;> linarith
  · simp [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
  · simp [max_eq_left hx, max_eq_left hy]

/-- Transition expectation formula `(kernelObsOp (lindleyKernel μZ) f) x = ∫ z, f (max 0 (x + z))`
for any bounded Lipschitz observable `f ∈ lipBoundedSet r`. -/
theorem kernelObsOp_lindleyKernel_apply (μZ : Measure ℝ) [SFinite μZ]
    {r : ℝ} {f : ℝ → ℝ} (hf : f ∈ lipBoundedSet r) (x : ℝ) :
    kernelObsOp (lindleyKernel μZ) f x = ∫ z, f (lindleyStep x z) ∂μZ := by
  rw [kernelObsOp_apply, lindleyKernel_apply,
    integral_map (measurable_lindleyStep_left x).aemeasurable
      (measurable_of_mem_lipBoundedSet hf).aestronglyMeasurable]

/-- For any increment probability distribution `μZ` on `ℝ`, the Lindley transition kernel
`lindleyKernel μZ` preserves `lipBoundedSet 1`. -/
theorem hasFunctionInclusion_lindleyKernel_lipBoundedSet_one (μZ : Measure ℝ)
    [IsProbabilityMeasure μZ] :
    HasFunctionInclusion (lindleyKernel μZ) (lipBoundedSet 1) := by
  refine hasFunctionInclusion_lipBoundedSet_one_of_randomIFS (P := μZ)
    (φ := fun z x ↦ lindleyStep x z)
    (fun x ↦ measurable_lindleyStep_left x)
    (fun x ↦ lindleyKernel_apply μZ x) (r := 1) le_rfl
    (fun x y ↦ ?_) (fun x y ↦ ?_)
  · exact Integrable.of_bound
      ((measurable_lindleyStep_left x).dist (measurable_lindleyStep_left y)).aestronglyMeasurable
      |x - y| (ae_of_all μZ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq]
        exact abs_lindleyStep_sub_le x y z)
  · calc ∫ z, dist (lindleyStep x z) (lindleyStep y z) ∂μZ
        ≤ ∫ _ : ℝ, |x - y| ∂μZ := by
          refine integral_mono ?_ (integrable_const _) fun z ↦ ?_
          · exact Integrable.of_bound
              ((measurable_lindleyStep_left x).dist
                (measurable_lindleyStep_left y)).aestronglyMeasurable
              |x - y| (ae_of_all μZ fun w ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq]
                exact abs_lindleyStep_sub_le x y w)
          · rw [Real.dist_eq]; exact abs_lindleyStep_sub_le x y z
      _ = 1 * dist x y := by simp [Real.dist_eq]

private lemma tendstoWeakly_lindleyKernel_pow_nonneg {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {y : ℝ} (hy : 0 ≤ y) :
    TendstoWeakly (fun m ↦ (lindleyKernel μZ ^ m) y) (lindleyStationaryMeasure μZ) atTop := by
  let Y : ℕ → WalkStepSpace → ℝ := fun m ω ↦
    max (y + walkPartialSum m ω)
      ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ walkPartialSum k ω))
  have hY_meas : ∀ m : ℕ, Measurable (Y m) := fun m ↦ by
    have hsup : Measurable (fun ω : WalkStepSpace ↦
        (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ walkPartialSum k ω)) := by
      have : ∀ s : Finset ℕ, ∀ hs : s.Nonempty,
          Measurable (fun ω : WalkStepSpace ↦ s.sup' hs (fun k ↦ walkPartialSum k ω)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          simp only [Finset.sup'_singleton]
          exact measurable_walkPartialSum a
        | cons a t hat hne ih =>
          simp_rw [Finset.sup'_cons hne]
          exact (measurable_walkPartialSum a).max ih
      exact this _ _
    exact (measurable_const.add (measurable_walkPartialSum m)).max hsup
  have hlaw : ∀ m : ℕ, (lindleyKernel μZ ^ m) y = (walkStepLaw μZ).map (Y m) := fun m ↦ by
    have hmc : HasLaw (fun (ω : WalkStepSpace) n ↦ lindleyWait y ω (fun _ ↦ 0) n)
        (markovChainLaw (Measure.dirac y) (lindleyKernel μZ)) (walkStepLaw μZ) :=
      hasLaw_lindleyWait_markovChainLaw (X₀ := fun _ : WalkStepSpace ↦ y)
        (Z := fun n (ω : WalkStepSpace) ↦ ω n) measurable_const ⟨aemeasurable_const, by simp⟩
        measurable_pi_apply
        (by rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
        (hasLaw_eval_walkStepLaw μZ) (indepFun_const_left y _)
    have hm_eval := congrArg (fun ρ ↦ ρ.map (fun u : ℕ → ℝ ↦ u m)) hmc.map_eq
    have hpath_meas : Measurable (fun (ω : WalkStepSpace) n ↦ lindleyWait y ω (fun _ ↦ 0) n) :=
      measurable_pi_iff.mpr fun n ↦ measurable_lindleyWait measurable_const
        (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const)
    rw [Measure.map_map (measurable_pi_apply m) hpath_meas,
      markovChainLaw_dirac_map_eval] at hm_eval
    have hm_eval' : (walkStepLaw μZ).map (fun ω ↦ lindleyWait y ω (fun _ ↦ 0) m) =
        (lindleyKernel μZ ^ m) y := hm_eval
    rw [← hm_eval']
    conv_lhs =>
      rw [← (measurePreserving_walkPrefixRev μZ m).map_eq,
        Measure.map_map (measurable_lindleyWait measurable_const
          (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const))
          (measurable_walkPrefixRev m)]
    congr 1; ext ω
    simp only [Function.comp_def, Y]
    rw [lindleyWait_eq_max_sup'_partialSum hy, lindleyWait_zero_walkPrefixRev,
      show lindleyPartialSum (walkPrefixRev m ω) (fun _ ↦ 0) 0 m =
        walkPartialSum m (walkPrefixRev m ω) by simp [lindleyPartialSum_def, walkPartialSum_def],
      walkPartialSum_self_walkPrefixRev]
  refine tendstoWeakly_of_ae_tendsto_map (fun m ↦ (hY_meas m).aemeasurable)
    measurable_lindleyAllTimeSup.aemeasurable hlaw (lindleyStationaryMeasure_def μZ) ?_
  filter_upwards [ae_tendsto_walkPartialSum_atBot hint hneg,
    ae_bddAbove_range_walkPartialSum hint hneg,
    ae_exists_eq_lindleyAllTimeSup hint hneg] with ω hbot hbdd ⟨N, hN⟩
  have hbot_y : Tendsto (fun m ↦ y + walkPartialSum m ω) atTop atBot :=
    tendsto_atBot_add_const_left atTop y hbot
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hbot_y.eventually (eventually_le_atBot 0))
  refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨max M N, fun m hm ↦ ?_⟩)
  have hsup_eq : (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ walkPartialSum k ω) = lindleyAllTimeSup ω := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [lindleyAllTimeSup_def]
      exact le_ciSup hbdd k
    · rw [← hN]
      exact Finset.le_sup' (fun k ↦ walkPartialSum k ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right M N).trans hm)))
  dsimp only [Y]
  rw [hsup_eq]
  exact max_eq_right ((hM m ((le_max_left M N).trans hm)).trans (lindleyAllTimeSup_nonneg ω))

/-- Under negative drift `∫ z, z ∂μZ < 0`, the `m`-step Lindley transition distribution
`(lindleyKernel μZ ^ m) x` converges weakly to `lindleyStationaryMeasure μZ` as `m → ∞` from every
initial state `x : ℝ`. -/
theorem tendstoWeakly_lindleyKernel_pow_stationary {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) (x : ℝ) :
    TendstoWeakly (fun m ↦ (lindleyKernel μZ ^ m) x) (lindleyStationaryMeasure μZ) atTop := by
  rw [tendstoWeakly_iff, ← tendsto_add_atTop_iff_nat 1,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Measure.coe_toProbabilityMeasure]
  have hstep : ∀ m : ℕ, ∫ z, f z ∂((lindleyKernel μZ ^ (m + 1)) x) =
      ∫ y, (∫ z, f z ∂((lindleyKernel μZ ^ m) y)) ∂(lindleyKernel μZ x) := fun m ↦ by
    have hpow : (lindleyKernel μZ ^ (m + 1) : Kernel ℝ ℝ) =
        (lindleyKernel μZ ^ m) ∘ₖ lindleyKernel μZ := by
      rw [Kernel.pow_add, pow_one]
    have hf_int : Integrable f (((lindleyKernel μZ ^ m) ∘ₖ lindleyKernel μZ) x) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (ae_of_all _ fun z ↦ f.norm_coe_le_norm z)
    rw [hpow, Kernel.integral_comp hf_int]
  simp_rw [hstep]
  have hae_nonneg : ∀ᵐ y ∂(lindleyKernel μZ x), 0 ≤ y := by
    rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]
    exact lindleyKernel_Iio_zero μZ x
  have hlim_int : ∀ᵐ y ∂(lindleyKernel μZ x),
      Tendsto (fun m ↦ ∫ z, f z ∂((lindleyKernel μZ ^ m) y)) atTop
        (𝓝 (∫ z, f z ∂(lindleyStationaryMeasure μZ))) := by
    filter_upwards [hae_nonneg] with y hy
    have hw := tendstoWeakly_iff.mp (tendstoWeakly_lindleyKernel_pow_nonneg hint hneg hy)
    simpa only [Measure.coe_toProbabilityMeasure] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) f
  have h_dom : Tendsto
      (fun m ↦ ∫ y, (∫ z, f z ∂((lindleyKernel μZ ^ m) y)) ∂(lindleyKernel μZ x)) atTop
      (𝓝 (∫ _ : ℝ, (∫ z, f z ∂(lindleyStationaryMeasure μZ)) ∂(lindleyKernel μZ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ f.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun y ↦ ?_) hlim_int
    have hle := norm_integral_le_of_norm_le_const
      (ae_of_all ((lindleyKernel μZ ^ m) y) fun z ↦ f.norm_coe_le_norm z)
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hle
  simpa using h_dom

/-- Finite last-positive-time index `L(s) = sSup {k : ℕ | 0 < s k}` of a partial-sum trajectory. -/
def lastPosTime (s : ℕ → ℝ) : ℕ :=
  sSup {k : ℕ | 0 < s k}

theorem lastPosTime_def (s : ℕ → ℝ) :
    lastPosTime s = sSup {k : ℕ | 0 < s k} := by rfl

/-- Monotonicity `lastPosTime s₁ ≤ lastPosTime s₂` when `s₁ ≤ s₂` and `{k | 0 < s₂ k}` is bounded
above. -/
theorem lastPosTime_mono {s₁ s₂ : ℕ → ℝ} (hle : ∀ k, s₁ k ≤ s₂ k)
    (hbdd₂ : BddAbove {k : ℕ | 0 < s₂ k}) :
    lastPosTime s₁ ≤ lastPosTime s₂ := by
  rw [lastPosTime_def, lastPosTime_def]
  have hsub : {k : ℕ | 0 < s₁ k} ⊆ {k : ℕ | 0 < s₂ k} :=
    fun k hk ↦ lt_of_lt_of_le hk (hle k)
  rcases Set.eq_empty_or_nonempty {k : ℕ | 0 < s₁ k} with hemp | hne
  · rw [hemp, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup hbdd₂ hne hsub

/-- When `s 0 = 0` and `{k : ℕ | 0 < s k}` is bounded above, the all-time supremum `⨆ k, s k`
coincides with the finite-horizon maximum `(Finset.range (L + 1)).sup' _ s` for every
`L ≥ lastPosTime s`. -/
theorem iSup_eq_sup'_of_lastPosTime_le {s : ℕ → ℝ} (hs0 : s 0 = 0)
    (hbdd_pos : BddAbove {k : ℕ | 0 < s k}) {L : ℕ} (hL : lastPosTime s ≤ L) :
    ⨆ k : ℕ, s k = (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one s := by
  let M := (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one s
  have hM0 : 0 ≤ M := by
    rw [← hs0]
    exact Finset.le_sup' s (Finset.mem_range.mpr (Nat.zero_lt_succ L))
  have hall_le : ∀ k : ℕ, s k ≤ M := fun k ↦ by
    by_cases hk : k ≤ L
    · exact Finset.le_sup' s (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · have hnot_pos : ¬ (0 < s k) := fun hpos ↦ by
        have hk_le : k ≤ lastPosTime s := le_csSup hbdd_pos hpos
        omega
      exact (not_lt.mp hnot_pos).trans hM0
  have hbdd_s : BddAbove (range s) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hall_le k⟩
  refine le_antisymm (ciSup_le hall_le) ?_
  exact Finset.sup'_le _ _ fun k _ ↦ le_ciSup hbdd_s k

private lemma integrable_and_drift_of_monotone_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {Z_inf : Ω → ℝ}
    (hZ_meas : ∀ n, Measurable (Z n))
    (hmono : ∀ n, ∀ᵐ ω ∂P, Z n ω ≤ Z (n + 1) ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z_inf ω)))
    (hint0 : Integrable (Z 0) P) (hint_inf : Integrable Z_inf P)
    (hneg : ∫ ω, Z_inf ω ∂P < 0) (n : ℕ) :
    Integrable (Z n) P ∧ Integrable id (P.map (Z n)) ∧ ∫ z, z ∂(P.map (Z n)) < 0 := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k, Z k ω ≤ Z (k + 1) ω := ae_all_iff.mpr hmono
  have hae_bounds : ∀ᵐ ω ∂P, Z 0 ω ≤ Z n ω ∧ Z n ω ≤ Z_inf ω := by
    filter_upwards [hae_all, hlim] with ω hstep hω_lim
    have hmon_ω : Monotone (fun k ↦ Z k ω) := monotone_nat_of_le_succ hstep
    exact ⟨hmon_ω (Nat.zero_le n), ge_of_tendsto hω_lim
      (eventually_atTop.mpr ⟨n, fun k hk ↦ hmon_ω hk⟩)⟩
  have hZn_int : Integrable (Z n) P := by
    refine Integrable.mono' (hint0.norm.add hint_inf.norm) (hZ_meas n).aestronglyMeasurable ?_
    filter_upwards [hae_bounds] with ω ⟨hlo, hhi⟩
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    have h0 := abs_le.mp (le_refl |Z 0 ω|)
    have hi := abs_le.mp (le_refl |Z_inf ω|)
    constructor <;> linarith
  have hid_int : Integrable id (P.map (Z n)) :=
    (integrable_map_measure aestronglyMeasurable_id (hZ_meas n).aemeasurable).mpr hZn_int
  refine ⟨hZn_int, hid_int, ?_⟩
  rw [integral_map (f := fun z : ℝ ↦ z) (hZ_meas n).aemeasurable aestronglyMeasurable_id]
  exact (integral_mono_ae hZn_int hint_inf (hae_bounds.mono fun _ h ↦ h.2)).trans_lt hneg

/-- Stationary delay weak convergence `lindleyStationaryMeasure (μZ n) ⇒
lindleyStationaryMeasure μZ_inf` along any monotone a.s. limit `Z n ↗ Z_inf` with
`∫ Z_inf ∂P < 0`, proved via the finite last-positive-time supremum identity on the i.i.d.
product space. -/
theorem tendstoWeakly_lindleyStationaryMeasure_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Z_inf : Ω → ℝ}
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_inf_meas : Measurable Z_inf)
    {μZ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μZ n)] (hμZ : ∀ n, μZ n = P.map (Z n))
    {μZ_inf : Measure ℝ} [IsProbabilityMeasure μZ_inf] (hμZ_inf : μZ_inf = P.map Z_inf)
    (hmono : ∀ n, ∀ᵐ ω ∂P, Z n ω ≤ Z (n + 1) ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z_inf ω)))
    (hint_inf : Integrable Z_inf P) (hneg : ∫ ω, Z_inf ω ∂P < 0) :
    TendstoWeakly (fun n ↦ lindleyStationaryMeasure (μZ n))
      (lindleyStationaryMeasure μZ_inf) atTop := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  let Φ : ℕ → (ℕ → Ω) → WalkStepSpace := fun n ω j ↦ Z n (ω j)
  let Φ_inf : (ℕ → Ω) → WalkStepSpace := fun ω j ↦ Z_inf (ω j)
  have hΦ_meas : ∀ n, Measurable (Φ n) :=
    fun n ↦ measurable_pi_iff.mpr fun j ↦ (hZ_meas n).comp (measurable_pi_apply j)
  have hΦ_inf_meas : Measurable Φ_inf :=
    measurable_pi_iff.mpr fun j ↦ hZ_inf_meas.comp (measurable_pi_apply j)
  have hΦ_map : ∀ n, P_iid.map (Φ n) = walkStepLaw (μZ n) := fun n ↦ by
    rw [walkStepLaw_def, hμZ n]
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ P) fun _ ↦ hZ_meas n
  have hΦ_inf_map : P_iid.map Φ_inf = walkStepLaw μZ_inf := by
    rw [walkStepLaw_def, hμZ_inf]
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ P) fun _ ↦ hZ_inf_meas
  have hstat_n : ∀ n, lindleyStationaryMeasure (μZ n) =
      P_iid.map (fun ω ↦ lindleyAllTimeSup (Φ n ω)) := fun n ↦ by
    rw [lindleyStationaryMeasure_def, ← hΦ_map n,
      Measure.map_map measurable_lindleyAllTimeSup (hΦ_meas n)]
    rfl
  have hstat_inf : lindleyStationaryMeasure μZ_inf =
      P_iid.map (fun ω ↦ lindleyAllTimeSup (Φ_inf ω)) := by
    rw [lindleyStationaryMeasure_def, ← hΦ_inf_map,
      Measure.map_map measurable_lindleyAllTimeSup hΦ_inf_meas]
    rfl
  have hid_inf : Integrable id μZ_inf := by
    rw [hμZ_inf]
    exact (integrable_map_measure aestronglyMeasurable_id hZ_inf_meas.aemeasurable).mpr hint_inf
  have hneg_map : ∫ z, z ∂μZ_inf < 0 := by
    rw [hμZ_inf, integral_map (f := fun z : ℝ ↦ z) hZ_inf_meas.aemeasurable aestronglyMeasurable_id]
    exact hneg
  have hmp_inf : MeasurePreserving Φ_inf P_iid (walkStepLaw μZ_inf) :=
    ⟨hΦ_inf_meas, hΦ_inf_map⟩
  have hae_bot : ∀ᵐ ω ∂P_iid, Tendsto (fun k ↦ walkPartialSum k (Φ_inf ω)) atTop atBot :=
    hmp_inf.quasiMeasurePreserving.ae (ae_tendsto_walkPartialSum_atBot hid_inf hneg_map)
  have hae_coord : ∀ᵐ ω ∂P_iid, ∀ j : ℕ, (∀ n : ℕ, Z n (ω j) ≤ Z (n + 1) (ω j)) ∧
      Tendsto (fun n ↦ Z n (ω j)) atTop (𝓝 (Z_inf (ω j))) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ P) j).quasiMeasurePreserving.ae
      ((ae_all_iff.mpr hmono).and hlim)
  refine tendstoWeakly_of_ae_tendsto_map
    (fun n ↦ (measurable_lindleyAllTimeSup.comp (hΦ_meas n)).aemeasurable)
    (measurable_lindleyAllTimeSup.comp hΦ_inf_meas).aemeasurable
    hstat_n hstat_inf ?_
  filter_upwards [hae_bot, hae_coord] with ω hbot hcoord
  let S_n : ℕ → ℕ → ℝ := fun n k ↦ walkPartialSum k (Φ n ω)
  let S_inf : ℕ → ℝ := fun k ↦ walkPartialSum k (Φ_inf ω)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hbot.eventually (eventually_le_atBot 0))
  have hbdd_pos_inf : BddAbove {k : ℕ | 0 < S_inf k} := ⟨K, fun k hk ↦ by
    by_contra hgt
    exact not_lt_of_ge (hK k (le_of_not_ge hgt)) hk⟩
  have hSn_le_Sinf : ∀ n k, S_n n k ≤ S_inf k := fun n k ↦ by
    simp only [S_n, S_inf, walkPartialSum_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmon_j : Monotone (fun m ↦ Z m (ω j)) := monotone_nat_of_le_succ (hcoord j).1
    exact ge_of_tendsto (hcoord j).2 (eventually_atTop.mpr ⟨n, fun m hm ↦ hmon_j hm⟩)
  let L_inf := lastPosTime S_inf
  have heq_n : ∀ n, lindleyAllTimeSup (Φ n ω) =
      (Finset.range (L_inf + 1)).sup' Finset.nonempty_range_add_one (S_n n) := fun n ↦ by
    rw [lindleyAllTimeSup_def]
    exact iSup_eq_sup'_of_lastPosTime_le (walkPartialSum_zero _)
      (hbdd_pos_inf.mono fun k hk ↦ lt_of_lt_of_le hk (hSn_le_Sinf n k))
      (lastPosTime_mono (hSn_le_Sinf n) hbdd_pos_inf)
  have heq_inf : lindleyAllTimeSup (Φ_inf ω) =
      (Finset.range (L_inf + 1)).sup' Finset.nonempty_range_add_one S_inf := by
    rw [lindleyAllTimeSup_def]
    exact iSup_eq_sup'_of_lastPosTime_le (walkPartialSum_zero _) hbdd_pos_inf le_rfl
  have hSn_lim : ∀ k : ℕ, Tendsto (fun n ↦ S_n n k) atTop (𝓝 (S_inf k)) := fun k ↦ by
    simp only [S_n, S_inf, walkPartialSum_def]
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hcoord k).2
  have hsup_lim : ∀ (s : Finset ℕ) (hs : s.Nonempty),
      Tendsto (fun n ↦ s.sup' hs (S_n n)) atTop (𝓝 (s.sup' hs S_inf)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa only [Finset.sup'_singleton] using hSn_lim a
    | cons a t hat hne ih =>
      simp_rw [Finset.sup'_cons hne]
      exact (hSn_lim a).max ih
  simpa only [Function.comp_def, heq_n, heq_inf] using hsup_lim (Finset.range (L_inf + 1))
    Finset.nonempty_range_add_one

/-- Complete bounded-Lipschitz strong interchange theorem for the single-server `GI/G/1` Lindley
delay sequence along `Z n ↗ Z_inf` with `∫ Z_inf ∂P < 0`: establishes unique stationarity of
`lindleyStationaryMeasure (P.map (Z n))` and `lindleyStationaryMeasure (P.map Z_inf)`,
uniform-in-`m` `lipBoundedSet 1` convergence, and diagonal convergence along any `m_seq → ∞`. -/
theorem tendsto_iSup_ipmDist_lipBoundedSet_lindleyKernel_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Z_inf : Ω → ℝ}
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_inf_meas : Measurable Z_inf)
    (hmono : ∀ n, ∀ᵐ ω ∂P, Z n ω ≤ Z (n + 1) ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z_inf ω)))
    (hint0 : Integrable (Z 0) P) (hint_inf : Integrable Z_inf P)
    (hneg : ∫ ω, Z_inf ω ∂P < 0) :
    (∀ n, (lindleyKernel (P.map (Z n))).Invariant (lindleyStationaryMeasure (P.map (Z n))) ∧
      ∀ π : Measure ℝ, IsProbabilityMeasure π →
        (lindleyKernel (P.map (Z n))).Invariant π →
          π = lindleyStationaryMeasure (P.map (Z n))) ∧
    ((lindleyKernel (P.map Z_inf)).Invariant (lindleyStationaryMeasure (P.map Z_inf)) ∧
      ∀ π : Measure ℝ, IsProbabilityMeasure π →
        (lindleyKernel (P.map Z_inf)).Invariant π →
          π = lindleyStationaryMeasure (P.map Z_inf)) ∧
    (∀ x : ℝ, Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1)
        ((lindleyKernel (P.map (Z n)) ^ m) x) ((lindleyKernel (P.map Z_inf) ^ m) x))
      atTop (𝓝 0)) ∧
    (∀ (x : ℝ) {m_seq : ℕ → ℕ}, Tendsto m_seq atTop atTop →
      Tendsto (fun n ↦ ipmDist (lipBoundedSet 1)
        ((lindleyKernel (P.map (Z n)) ^ (m_seq n)) x)
        (lindleyStationaryMeasure (P.map Z_inf))) atTop (𝓝 0)) := by
  have : ∀ n, IsProbabilityMeasure (P.map (Z n)) :=
    fun n ↦ isProbabilityMeasure_map_of_aemeasurable (hZ_meas n).aemeasurable
  have : IsProbabilityMeasure (P.map Z_inf) :=
    isProbabilityMeasure_map_of_aemeasurable hZ_inf_meas.aemeasurable
  have hn_props := integrable_and_drift_of_monotone_ae hZ_meas hmono hlim hint0 hint_inf hneg
  have hid_inf : Integrable id (P.map Z_inf) :=
    (integrable_map_measure aestronglyMeasurable_id hZ_inf_meas.aemeasurable).mpr hint_inf
  have hneg_inf : ∫ z, z ∂(P.map Z_inf) < 0 := by
    rwa [integral_map (f := fun z : ℝ ↦ z) hZ_inf_meas.aemeasurable aestronglyMeasurable_id]
  have hinv_n : ∀ n, (lindleyKernel (P.map (Z n))).Invariant
      (lindleyStationaryMeasure (P.map (Z n))) :=
    fun n ↦ invariant_lindleyStationaryMeasure (hn_props n).2.1 (hn_props n).2.2
  have hinv_inf : (lindleyKernel (P.map Z_inf)).Invariant
      (lindleyStationaryMeasure (P.map Z_inf)) :=
    invariant_lindleyStationaryMeasure hid_inf hneg_inf
  have h1 : ∀ y : ℝ, TendstoWeakly (fun n ↦ lindleyKernel (P.map (Z n)) y)
      (lindleyKernel (P.map Z_inf) y) atTop := fun y ↦ by
    refine tendstoWeakly_of_ae_tendsto_map
      (fun n ↦ ((measurable_lindleyStep_left y).comp (hZ_meas n)).aemeasurable)
      ((measurable_lindleyStep_left y).comp hZ_inf_meas).aemeasurable
      (fun n ↦ by
        rw [lindleyKernel_apply, Measure.map_map (measurable_lindleyStep_left y) (hZ_meas n)])
      (by
        rw [lindleyKernel_apply, Measure.map_map (measurable_lindleyStep_left y) hZ_inf_meas])
      ?_
    filter_upwards [hlim] with ω hω
    have hcont : Continuous (lindleyStep y) := by
      have : lindleyStep y = fun z ↦ max 0 (y + z) := funext (lindleyStep_apply y)
      rw [this]
      exact continuous_const.max (continuous_const.add continuous_id)
    exact (hcont.tendsto _).comp hω
  have h2 : ∀ y : ℝ, TendstoWeakly (fun m ↦ (lindleyKernel (P.map Z_inf) ^ m) y)
      (lindleyStationaryMeasure (P.map Z_inf)) atTop :=
    tendstoWeakly_lindleyKernel_pow_stationary hid_inf hneg_inf
  have h3 : TendstoWeakly (fun n ↦ lindleyStationaryMeasure (P.map (Z n)))
      (lindleyStationaryMeasure (P.map Z_inf)) atTop :=
    tendstoWeakly_lindleyStationaryMeasure_of_monotone hZ_meas hZ_inf_meas
      (fun _ ↦ rfl) rfl hmono hlim hint_inf hneg
  refine ⟨fun n ↦ ⟨hinv_n n, fun π hπ_prob hπ_inv ↦
      @eq_lindleyStationaryMeasure_of_invariant _ π _ hπ_prob
        (hn_props n).2.1 (hn_props n).2.2 hπ_inv⟩,
    ⟨hinv_inf, fun π hπ_prob hπ_inv ↦
      @eq_lindleyStationaryMeasure_of_invariant _ π _ hπ_prob hid_inf hneg_inf hπ_inv⟩,
    fun x ↦ tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange
      (fun n ↦ lindleyKernel (P.map (Z n))) (lindleyKernel (P.map Z_inf))
      hinv_n hinv_inf
      (fun n ↦ hasFunctionInclusion_lindleyKernel_lipBoundedSet_one _)
      (hasFunctionInclusion_lindleyKernel_lipBoundedSet_one _)
      h1 h2 h3 x,
    fun x m_seq hm ↦ tendsto_ipmDist_lipBoundedSet_pow_seq_of_weak_interchange
      (fun n ↦ lindleyKernel (P.map (Z n))) (lindleyKernel (P.map Z_inf))
      hinv_n hinv_inf
      (fun n ↦ hasFunctionInclusion_lindleyKernel_lipBoundedSet_one _)
      (hasFunctionInclusion_lindleyKernel_lipBoundedSet_one _)
      h1 h2 h3 hm x⟩

/-- Concrete non-degenerate stochastic witness for the `GI/G/1` Lindley queue: a two-point
probability space on `Bool` where `Z_inf` takes both positive (`+1`) and negative (`-3`) values
with equal probability (`∫ Z_inf = -1 < 0`), `Z n` strictly increases to `Z_inf`, the limiting
increment distribution assigns strictly positive mass to `(0, ∞)`, and uniform-in-time
`lipBoundedSet 1` convergence holds. -/
theorem exists_lindley_monotone_interchange_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Z : ℕ → Bool → ℝ) (Z_inf : Bool → ℝ),
      (∀ n, Measurable (Z n)) ∧ Measurable Z_inf ∧
      (∀ n b, Z n b < Z (n + 1) b) ∧
      (∀ b, Tendsto (fun n ↦ Z n b) atTop (𝓝 (Z_inf b))) ∧
      Integrable (Z 0) P ∧ Integrable Z_inf P ∧ ∫ b, Z_inf b ∂P < 0 ∧
      0 < P {b : Bool | 0 < Z_inf b} ∧
      (∀ x : ℝ, Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1)
          ((lindleyKernel (P.map (Z n)) ^ m) x) ((lindleyKernel (P.map Z_inf) ^ m) x))
        atTop (𝓝 0)) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0) • Measure.dirac true +
    (1 / 2 : ℝ≥0) • Measure.dirac false
  have hP_univ : P univ = 1 := by
    simpa [P, ← two_mul] using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  let hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Z_inf : Bool → ℝ := fun b ↦ if b then 1 else -3
  let Z : ℕ → Bool → ℝ := fun n b ↦ Z_inf b - 1 / ((n : ℝ) + 1)
  have hZ_meas : ∀ n, Measurable (Z n) := fun _ ↦ measurable_of_finite _
  have hZ_inf_meas : Measurable Z_inf := measurable_of_finite _
  have hstrict : ∀ n b, Z n b < Z (n + 1) b := fun n b ↦ by
    dsimp only [Z]
    have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt
      · positivity
      · push_cast; linarith
    linarith
  have hlim : ∀ b, Tendsto (fun n ↦ Z n b) atTop (𝓝 (Z_inf b)) := fun b ↦ by
    have hsub := (tendsto_const_nhds (x := Z_inf b)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using hsub
  have hint0 : Integrable (Z 0) P := Integrable.of_finite
  have hint_inf : Integrable Z_inf P := Integrable.of_finite
  have hneg : ∫ b, Z_inf b ∂P < 0 := by
    have hint_eq : ∫ b, Z_inf b ∂P = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-3) := by
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp [Z_inf, integral_smul_nnreal_measure, NNReal.smul_def]
    linarith
  have hpos_event : 0 < P {b : Bool | 0 < Z_inf b} := by
    have htrue : true ∈ {b : Bool | 0 < Z_inf b} := by simp [Z_inf]
    calc (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simp
      _ = ((1 / 2 : ℝ≥0) • Measure.dirac true) {b : Bool | 0 < Z_inf b} := by
          simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem htrue]
      _ ≤ P {b : Bool | 0 < Z_inf b} := le_self_add
  have hmain := (tendsto_iSup_ipmDist_lipBoundedSet_lindleyKernel_pow
    (P := P) hZ_meas hZ_inf_meas
    (fun n ↦ ae_of_all P fun b ↦ (hstrict n b).le)
    (ae_of_all P hlim) hint0 hint_inf hneg).2.2.1
  exact ⟨P, hP_prob, Z, Z_inf, hZ_meas, hZ_inf_meas, hstrict, hlim, hint0, hint_inf,
    hneg, hpos_event, hmain⟩

end LindleyQueue

end Papers.arxiv_2505_03168
