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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_03168.LipschitzWeak

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Contractive Random Iterated Function Systems

This module formalizes Example 2.2 on contractive random iterated function systems from Section 2
of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain Expectations and the Key Role of
Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 376–435), under standard Lean
axioms:

1. **Carathéodory joint measurability and Markov kernel**:
   - `measurable_uncurry_of_measurable_of_continuous`, `randomIFSKernel`, and
     `instIsMarkovKernelRandomIFSKernel`.
2. **Backward IFS iterates and geometric `L¹` limit**:
   - `betaIFS`, `infinitePi_map_betaIFS_eq_pow`, `betaIFSLimit`, `measurable_betaIFSLimit`,
     `ae_tendsto_betaIFS`, and `integral_dist_betaIFSLimit_le`.
3. **Unique stationarity, convergence in probability, and bounded-Lipschitz strong interchange**:
   - `tendstoWeakly_contractiveIFS_pow`, `invariant_map_betaIFSLimit`,
     `eq_map_betaIFSLimit_of_invariant`, `ae_tendsto_betaIFS_seq`,
     `measureReal_dist_betaIFSLimit_gt_le`, `tendstoInMeasure_betaIFSLimit`,
     `tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow`,
     `tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_euclideanClosed_pow`, and the concrete
     non-degenerate witness `exists_contractiveIFS_interchange_witness`.

## Source correspondence

* `main_in_template.tex` (`arXiv:2505.03168`):
  - Section 2, Example 2.2 contractive random IFS (lines 376–435):
    `measurable_uncurry_of_measurable_of_continuous`, `randomIFSKernel`, `betaIFS`,
    `infinitePi_map_betaIFS_eq_pow`, `betaIFSLimit`, `ae_tendsto_betaIFS`,
    `integral_dist_betaIFSLimit_le`, `tendstoWeakly_contractiveIFS_pow`,
    `invariant_map_betaIFSLimit`, `eq_map_betaIFSLimit_of_invariant`, `ae_tendsto_betaIFS_seq`,
    `measureReal_dist_betaIFSLimit_gt_le`, `tendstoInMeasure_betaIFSLimit`,
    `tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow`,
    `tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_euclideanClosed_pow`,
    `exists_contractiveIFS_interchange_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 5. Contractive Random Iterated Function Systems -/

section ContractiveIFS

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → S}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩

/-- Carathéodory joint measurability: on a separable Borel pseudometric space `S`, a random map
`ψ : Ω → S → S` measurable in `ω` for each `x` and continuous in `x` for each `ω` is jointly
measurable on `Ω × S`. -/
theorem measurable_uncurry_of_measurable_of_continuous {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {ψ : Ω → S → S} (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x)) :
    Measurable (Function.uncurry ψ) := by
  classical
  rcases isEmpty_or_nonempty S with hE | hNE
  · intro s _
    have hpre : Function.uncurry ψ ⁻¹' s = ∅ := eq_empty_of_isEmpty _
    rw [hpre]
    exact MeasurableSet.empty
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  have hex : ∀ (m : ℕ) (x : S), ∃ k : ℕ, dist x (d k) < 1 / ((m : ℝ) + 1) := fun m x ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp
      (by rw [hd.closure_eq]; exact Set.mem_univ x) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨k, hk⟩
  let idx : ℕ → S → ℕ := fun m x ↦ Nat.find (hex m x)
  have hidx_singleton : ∀ (m k : ℕ), MeasurableSet (idx m ⁻¹' {k}) := fun m k ↦ by
    have heq : idx m ⁻¹' {k} = {x : S | dist x (d k) < 1 / ((m : ℝ) + 1)} ∩
        ⋂ j ∈ Finset.range k, {x : S | ¬ dist x (d j) < 1 / ((m : ℝ) + 1)} := by
      ext x
      simp [idx, Nat.find_eq_iff, Finset.mem_range]
    rw [heq]
    refine (measurableSet_lt (measurable_id.dist measurable_const) measurable_const).inter ?_
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const).compl
  let g : ℕ → Ω × S → S := fun m p ↦ ψ p.1 (d (idx m p.2))
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m s hs ↦ by
    have hpre : g m ⁻¹' s = ⋃ k : ℕ, ((fun u ↦ ψ u (d k)) ⁻¹' s) ×ˢ (idx m ⁻¹' {k}) := by
      ext ⟨u, x⟩
      simp [g]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hψ_meas (d k) hs).prod (hidx_singleton m k)
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun ⟨u, x⟩ ↦ ?_)
  have hd_lim : Tendsto (fun m : ℕ ↦ d (idx m x)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (Nat.find_spec (hex m x)).le
  exact ((hψ_cont u).tendsto x).comp hd_lim

/-- Canonical Markov transition kernel `Q x = P.map (fun u ↦ ψ u x)` associated with a jointly
measurable random mapping `ψ : Ω → S → S`. -/
def randomIFSKernel {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) : Kernel S S :=
  (Kernel.deterministic (Function.uncurry ψ) hψ) ∘ₖ (Kernel.const S P ×ₖ Kernel.id)

theorem randomIFSKernel_def {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) :
    randomIFSKernel P hψ =
      (Kernel.deterministic (Function.uncurry ψ) hψ) ∘ₖ (Kernel.const S P ×ₖ Kernel.id) := by
  rfl

@[simp, grind =]
theorem randomIFSKernel_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [SFinite P] {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) (x : S) :
    randomIFSKernel P hψ x = P.map (fun u ↦ ψ u x) := by
  rw [randomIFSKernel_def, Kernel.comp_apply, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply, Measure.prod_dirac]
  have hψx : Measurable (fun u ↦ ψ u x) := hψ.comp (measurable_id.prodMk measurable_const)
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_right,
    Measure.map_apply hψx hs]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  change ∫⁻ u, ((fun v ↦ ψ v x) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂P =
    P ((fun v ↦ ψ v x) ⁻¹' s)
  rw [lintegral_indicator (hs.preimage hψx), lintegral_const, Measure.restrict_apply_univ, one_mul]

instance instIsMarkovKernelRandomIFSKernel {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ : Measurable (Function.uncurry ψ)) :
    IsMarkovKernel (randomIFSKernel P hψ) := by
  rw [randomIFSKernel_def]
  infer_instance

/-- Backward random iterated function system evaluation
`betaIFS ψ k x ω = (ψ (ω 0) ∘ ψ (ω 1) ∘ ⋯ ∘ ψ (ω (k - 1))) x`. -/
def betaIFS {Ω S : Type*} (ψ : Ω → S → S) : ℕ → S → (ℕ → Ω) → S
  | 0, x, _ => x
  | k + 1, x, ω => ψ (ω 0) (betaIFS ψ k x (shift Ω ω))

theorem betaIFS_def {Ω S : Type*} (ψ : Ω → S → S) :
    betaIFS ψ = fun k ↦ Nat.rec (fun x _ ↦ x)
      (fun _ rec x ω ↦ ψ (ω 0) (rec x (shift Ω ω))) k := by
  ext k x ω
  induction k generalizing x ω with
  | zero => rfl
  | succ k ih => simp [betaIFS, ih]

@[simp, grind =]
theorem betaIFS_zero {Ω S : Type*} (ψ : Ω → S → S) (x : S) (ω : ℕ → Ω) :
    betaIFS ψ 0 x ω = x := by rfl

@[simp, grind =]
theorem betaIFS_succ {Ω S : Type*} (ψ : Ω → S → S) (k : ℕ) (x : S) (ω : ℕ → Ω) :
    betaIFS ψ (k + 1) x ω = ψ (ω 0) (betaIFS ψ k x (shift Ω ω)) := by rfl

/-- Right-composition identity `betaIFS ψ (k + 1) x ω = betaIFS ψ k (ψ (ω k) x) ω`. -/
theorem betaIFS_succ_right {Ω S : Type*} (ψ : Ω → S → S) (k : ℕ) (x : S) (ω : ℕ → Ω) :
    betaIFS ψ (k + 1) x ω = betaIFS ψ k (ψ (ω k) x) ω := by
  induction k generalizing x ω with
  | zero => rfl
  | succ k ih =>
    change ψ (ω 0) (betaIFS ψ (k + 1) x (shift Ω ω)) =
      ψ (ω 0) (betaIFS ψ k (ψ (ω (k + 1)) x) (shift Ω ω))
    rw [ih (x := x) (ω := shift Ω ω)]
    rfl

/-- Measurability of `betaIFS ψ k x` when `ψ` is jointly measurable. -/
theorem measurable_betaIFS {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) (k : ℕ) (x : S) :
    Measurable (betaIFS ψ k x) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact hψ.comp ((measurable_pi_apply 0).prodMk (ih.comp measurable_shift))

/-- Continuity of `x ↦ betaIFS ψ k x ω` when `x ↦ ψ u x` is continuous for each `u`. -/
theorem continuous_betaIFS {Ω S : Type*} [TopologicalSpace S] {ψ : Ω → S → S}
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x)) (k : ℕ) (ω : ℕ → Ω) :
    Continuous (fun x ↦ betaIFS ψ k x ω) := by
  induction k generalizing ω with
  | zero => exact continuous_id
  | succ k ih => exact (hψ_cont (ω 0)).comp (ih (shift Ω ω))

private lemma indepFun_eval_zero_shift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IndepFun (fun ω : ℕ → Ω ↦ ω 0) (shift Ω) (Measure.infinitePi (fun _ : ℕ ↦ P)) := by
  have hindep_coord : iIndepFun (fun k (ω : ℕ → Ω) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  exact (ProbabilityTheory.iIndepFun.indepFun_set ({0} : Set ℕ) (Set.Ici 1)
    (Set.disjoint_singleton_left.2 (by simp)) hindep_coord measurable_pi_apply).comp
    (show Measurable (fun z : ∀ _ : ({0} : Set ℕ), Ω ↦ z ⟨0, rfl⟩) from
      measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
    (show Measurable (fun z : ∀ _ : Set.Ici (1 : ℕ), Ω ↦ fun n : ℕ ↦ z ⟨n + 1, by simp⟩) from
      measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (⟨n + 1, by simp⟩ : Set.Ici (1 : ℕ)))

private lemma infinitePi_map_eval_zero_prod_shift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map (fun ω : ℕ → Ω ↦ (ω 0, shift Ω ω)) =
      P.prod (Measure.infinitePi (fun _ : ℕ ↦ P)) := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_shift.aemeasurable).mp (indepFun_eval_zero_shift P)
  have hshift_eq : P_iid.map (shift Ω) = P_iid :=
    (Measure.ergodic_shift_infinitePi_const P).toMeasurePreserving.map_eq
  rw [Measure.infinitePi_map_eval, hshift_eq] at hp
  exact hp

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ P)`, the backward evaluation `betaIFS ψ k x` has the
same `k`-step distribution `(Q ^ k) x` as the forward Markov chain when
`Q y = P.map (fun u ↦ ψ u y)`. -/
theorem infinitePi_map_betaIFS_eq_pow {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ : Measurable (Function.uncurry ψ)) {Q : Kernel S S}
    (hQ : ∀ y : S, Q y = P.map (fun u ↦ ψ u y)) (k : ℕ) (x : S) :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFS ψ k x) = (Q ^ k) x := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  induction k with
  | zero =>
    change P_iid.map (fun _ ↦ x) = (Q ^ 0) x
    rw [Measure.map_const, measure_univ, one_smul, pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    let F : Ω × (ℕ → Ω) → S := fun p ↦ ψ p.1 (betaIFS ψ k x p.2)
    have hF_meas : Measurable F :=
      hψ.comp (measurable_fst.prodMk ((measurable_betaIFS hψ k x).comp measurable_snd))
    have hstep_eq : betaIFS ψ (k + 1) x = F ∘ fun ω : ℕ → Ω ↦ (ω 0, shift Ω ω) := by
      ext ω; rfl
    rw [hstep_eq, ← Measure.map_map hF_meas ((measurable_pi_apply 0).prodMk measurable_shift),
      infinitePi_map_eval_zero_prod_shift P]
    have hpow : (Q ^ (k + 1) : Kernel S S) = Q ∘ₖ (Q ^ k) := by
      rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply, ← ih]
    ext s hs
    rw [Measure.map_apply hF_meas hs, Measure.prod_apply_symm (hF_meas hs),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_betaIFS hψ k x)]
    refine lintegral_congr fun w ↦ ?_
    have hψw : Measurable (fun u ↦ ψ u (betaIFS ψ k x w)) :=
      hψ.comp (measurable_id.prodMk measurable_const)
    rw [hQ (betaIFS ψ k x w), Measure.map_apply hψw hs]
    rfl

private def betaIFSFin {Ω S : Type*} (ψ : Ω → S → S) : (k : ℕ) → S → (Fin k → Ω) → S
  | 0, x, _ => x
  | k + 1, x, w => ψ (w 0) (betaIFSFin ψ k x (Fin.tail w))

private lemma betaIFS_eq_fin {Ω S : Type*} (ψ : Ω → S → S) (k : ℕ) (x : S) (ω : ℕ → Ω) :
    betaIFS ψ k x ω = betaIFSFin ψ k x (fun i : Fin k ↦ ω i) := by
  induction k generalizing x ω with
  | zero => rfl
  | succ k ih =>
    simp only [betaIFS_succ, betaIFSFin, Fin.val_zero, ih (x := x) (ω := shift Ω ω)]
    congr 2

private lemma integrable_dist_of_integrable_self {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P) (x y : S) :
    Integrable (fun u ↦ dist (ψ u x) (ψ u y)) P := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  refine Integrable.mono' (((hb x).add (integrable_const (dist x y))).add (hb y))
    ((hψ_meas x).dist (hψ_meas y)).aestronglyMeasurable (ae_of_all P fun u ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  linarith [dist_triangle (ψ u x) x (ψ u y), dist_triangle x y (ψ u y), dist_comm y (ψ u y)]

private lemma lintegral_edist_betaIFS_le {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y)
    (k : ℕ) (x y : S) :
    ∫⁻ ω, edist (betaIFS ψ k x ω) (betaIFS ψ k y ω) ∂(Measure.infinitePi (fun _ : ℕ ↦ P)) ≤
      ENNReal.ofReal (r ^ k * dist x y) := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  have h1step : ∀ a b : S, ∫⁻ u, edist (ψ u a) (ψ u b) ∂P ≤ ENNReal.ofReal (r * dist a b) :=
    fun a b ↦ by
      have hint := integrable_dist_of_integrable_self hψ_meas hb a b
      have heq : (fun u ↦ edist (ψ u a) (ψ u b)) =
          fun u ↦ ENNReal.ofReal (dist (ψ u a) (ψ u b)) := funext fun _ ↦ edist_dist _ _
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ ↦ dist_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hcontr a b)
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let G : Ω × (ℕ → Ω) → ℝ≥0∞ :=
      fun p ↦ edist (ψ p.1 (betaIFS ψ k x p.2)) (ψ p.1 (betaIFS ψ k y p.2))
    have hG_meas : Measurable G :=
      (hψ.comp (measurable_fst.prodMk ((measurable_betaIFS hψ k x).comp measurable_snd))).edist
        (hψ.comp (measurable_fst.prodMk ((measurable_betaIFS hψ k y).comp measurable_snd)))
    have hpull : ∫⁻ ω, edist (betaIFS ψ (k + 1) x ω) (betaIFS ψ (k + 1) y ω) ∂P_iid =
        ∫⁻ p, G p ∂(P.prod P_iid) := by
      rw [← infinitePi_map_eval_zero_prod_shift P,
        lintegral_map hG_meas ((measurable_pi_apply 0).prodMk measurable_shift)]
      rfl
    rw [hpull, lintegral_prod_symm _ hG_meas.aemeasurable]
    calc ∫⁻ w, (∫⁻ u, G (u, w) ∂P) ∂P_iid
        ≤ ∫⁻ w, ENNReal.ofReal (r * dist (betaIFS ψ k x w) (betaIFS ψ k y w)) ∂P_iid :=
          lintegral_mono fun w ↦ h1step (betaIFS ψ k x w) (betaIFS ψ k y w)
      _ = ENNReal.ofReal r * ∫⁻ w, edist (betaIFS ψ k x w) (betaIFS ψ k y w) ∂P_iid := by
          have hmul : ∀ w, ENNReal.ofReal (r * dist (betaIFS ψ k x w) (betaIFS ψ k y w)) =
              ENNReal.ofReal r * edist (betaIFS ψ k x w) (betaIFS ψ k y w) := fun w ↦ by
            rw [ENNReal.ofReal_mul hr0, edist_dist]
          simp_rw [hmul]
          exact lintegral_const_mul _ ((measurable_betaIFS hψ k x).edist
            (measurable_betaIFS hψ k y))
      _ ≤ ENNReal.ofReal r * ENNReal.ofReal (r ^ k * dist x y) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal (r ^ (k + 1) * dist x y) := by
          rw [← ENNReal.ofReal_mul hr0, pow_succ', mul_assoc]

private lemma lintegral_edist_betaIFS_succ_self_le {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y)
    (k : ℕ) (x : S) :
    ∫⁻ ω, edist (betaIFS ψ (k + 1) x ω) (betaIFS ψ k x ω) ∂(Measure.infinitePi (fun _ : ℕ ↦ P)) ≤
      ENNReal.ofReal (r ^ k * ∫ u, dist (ψ u x) x ∂P) := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hFin_meas : Measurable (Function.uncurry fun (w : Fin k → Ω) (z : S) ↦
      betaIFSFin ψ k z w) := by
    refine measurable_uncurry_of_measurable_of_continuous (fun z ↦ ?_) (fun w ↦ ?_)
    · induction k generalizing z with
      | zero => exact measurable_const
      | succ j ih_j =>
        have htail : Measurable (Fin.tail : (Fin (j + 1) → Ω) → Fin j → Ω) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
        exact hψ.comp ((measurable_pi_apply 0).prodMk ((ih_j z).comp htail))
    · induction k with
      | zero => exact continuous_id
      | succ j ih_j => exact (hψ_cont (w 0)).comp (ih_j (Fin.tail w))
  let proj : (ℕ → Ω) → Fin k → Ω := fun ω i ↦ ω i
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hindep : IndepFun (fun ω : ℕ → Ω ↦ ω k) proj P_iid := by
    have hindep_coord : iIndepFun (fun j (ω : ℕ → Ω) ↦ ω j) P_iid :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    let res : (∀ _ : Set.Iio k, Ω) → Fin k → Ω := fun z i ↦ z ⟨i, i.isLt⟩
    have hres : Measurable res :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i, i.isLt⟩ : Set.Iio k)
    have hpref := (ProbabilityTheory.iIndepFun.indepFun_set (Set.Iio k) {k}
      (Set.disjoint_singleton_right.2 (lt_irrefl k)) hindep_coord measurable_pi_apply).comp
      hres
      (show Measurable (fun z : ∀ _ : ({k} : Set ℕ), Ω ↦ z ⟨k, rfl⟩) from
        measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set ℕ)))
    exact hpref.symm
  let H : Ω × (Fin k → Ω) → ℝ≥0∞ :=
    fun p ↦ edist (betaIFSFin ψ k (ψ p.1 x) p.2) (betaIFSFin ψ k x p.2)
  have hH_meas : Measurable H :=
    (hFin_meas.comp (measurable_snd.prodMk ((hψ_meas x).comp measurable_fst))).edist
      (hFin_meas.comp (measurable_snd.prodMk measurable_const))
  have hprod_eq : P_iid.map (fun ω ↦ (ω k, proj ω)) = P.prod (P_iid.map proj) := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
      hproj_meas.aemeasurable).mp hindep
    rw [Measure.infinitePi_map_eval] at hp
    exact hp
  have hlhs_eq : ∫⁻ ω, edist (betaIFS ψ (k + 1) x ω) (betaIFS ψ k x ω) ∂P_iid =
      ∫⁻ p, H p ∂(P.prod (P_iid.map proj)) := by
    rw [← hprod_eq, lintegral_map hH_meas ((measurable_pi_apply k).prodMk hproj_meas)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [H, proj, betaIFS_succ_right, betaIFS_eq_fin]
  rw [hlhs_eq, lintegral_prod _ hH_meas.aemeasurable]
  have hinner : ∀ u : Ω, ∫⁻ w, H (u, w) ∂(P_iid.map proj) ≤
      ENNReal.ofReal (r ^ k * dist (ψ u x) x) := fun u ↦ by
    have hw_meas : Measurable (fun w : Fin k → Ω ↦ H (u, w)) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hw_meas hproj_meas]
    simpa only [H, proj, ← betaIFS_eq_fin] using
      lintegral_edist_betaIFS_le hψ_meas hψ_cont hr0 hb hcontr k (ψ u x) x
  calc ∫⁻ u, (∫⁻ w, H (u, w) ∂(P_iid.map proj)) ∂P
      ≤ ∫⁻ u, ENNReal.ofReal (r ^ k * dist (ψ u x) x) ∂P := lintegral_mono hinner
    _ = ENNReal.ofReal (r ^ k * ∫ u, dist (ψ u x) x ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hb x).const_mul (r ^ k))
          (ae_of_all P fun _ ↦ mul_nonneg (pow_nonneg hr0 k) dist_nonneg),
          integral_const_mul]

/-- Almost-sure limit random variable `β(∞)` of the backward random IFS trajectory `betaIFS ψ k x₀`,
equal to `x₀` off the convergence event. -/
def betaIFSLimit {Ω S : Type*} [TopologicalSpace S] (ψ : Ω → S → S) (x₀ : S)
    (ω : ℕ → Ω) : S :=
  let _ := Classical.propDecidable
  if h : ∃ y : S, Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 y) then h.choose else x₀

theorem betaIFSLimit_def {Ω S : Type*} [TopologicalSpace S] (ψ : Ω → S → S) (x₀ : S) :
    betaIFSLimit ψ x₀ = fun ω ↦
      let _ := Classical.propDecidable
      if h : ∃ y : S, Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 y) then h.choose else x₀ := by
  rfl

/-- Measurability of `betaIFSLimit ψ x₀` on any complete Borel metric space when `ψ` is jointly
measurable. -/
theorem measurable_betaIFSLimit {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {ψ : Ω → S → S} (hψ : Measurable (Function.uncurry ψ)) (x₀ : S) :
    Measurable (betaIFSLimit ψ x₀) := by
  classical
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  let C : Set (ℕ → Ω) := {ω | CauchySeq (fun k ↦ betaIFS ψ k x₀ ω)}
  have hC_eq : C = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ (_ : N ≤ i), ⋂ j : ℕ, ⋂ (_ : N ≤ j),
      {ω : ℕ → Ω | dist (betaIFS ψ i x₀ ω) (betaIFS ψ j x₀ ω) < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [C, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun hc m ↦ hc (1 / ((m : ℝ) + 1)) (by positivity), fun hm ε hε ↦ ?_⟩
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hm m
    exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans hm_lt⟩
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt ((measurable_betaIFS hψ i x₀).dist (measurable_betaIFS hψ j x₀))
            measurable_const
  let g : ℕ → (ℕ → Ω) → S := fun k ω ↦ if ω ∈ C then betaIFS ψ k x₀ ω else x₀
  have hg_meas : ∀ k : ℕ, Measurable (g k) :=
    fun k ↦ Measurable.ite hC_meas (measurable_betaIFS hψ k x₀) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ C
  · have hex : ∃ y : S, Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 y) :=
      cauchySeq_tendsto_of_complete hω
    simpa only [g, hω, ↓reduceIte, betaIFSLimit, hex, ↓reduceDIte] using hex.choose_spec
  · have hnot : ¬ ∃ y : S, Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 y) :=
      fun ⟨_, hy⟩ ↦ hω hy.cauchySeq
    simpa only [g, hω, ↓reduceIte, betaIFSLimit, hnot, ↓reduceDIte] using tendsto_const_nhds

/-- Under mean contraction with `0 ≤ r < 1` and `∫ dist (ψ u x) x ∂P < ∞`, `betaIFS ψ k x ω`
converges almost surely as `k → ∞` to `betaIFSLimit ψ x₀ ω` for every initial state `x : S`
(independently of `x₀` almost surely). -/
theorem ae_tendsto_betaIFS {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [CompleteSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y)
    (x₀ x : S) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ P)),
      Tendsto (fun k ↦ betaIFS ψ k x ω) atTop (𝓝 (betaIFSLimit ψ x₀ ω)) := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  let c₀ : ℝ := ∫ u, dist (ψ u x₀) x₀ ∂P
  have hc₀_nn : 0 ≤ c₀ := integral_nonneg fun _ ↦ dist_nonneg
  have htsum_self : ∫⁻ ω, (∑' k : ℕ, edist (betaIFS ψ (k + 1) x₀ ω) (betaIFS ψ k x₀ ω)) ∂P_iid ≠
      ⊤ := by
    rw [lintegral_tsum fun k ↦
      ((measurable_betaIFS hψ (k + 1) x₀).edist (measurable_betaIFS hψ k x₀)).aemeasurable]
    have hgeom : Summable (fun k : ℕ ↦ r ^ k * c₀) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_right c₀
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k : ℕ, r ^ k * c₀)) ?_
    calc ∑' k : ℕ, ∫⁻ ω, edist (betaIFS ψ (k + 1) x₀ ω) (betaIFS ψ k x₀ ω) ∂P_iid
        ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ k * c₀) :=
          tsum_le_tsum fun k ↦
            lintegral_edist_betaIFS_succ_self_le hψ_meas hψ_cont hr0 hb hcontr k x₀
      _ = ENNReal.ofReal (∑' k : ℕ, r ^ k * c₀) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pow_nonneg hr0 k) hc₀_nn) hgeom).symm
  have htsum_diff : ∫⁻ ω, (∑' k : ℕ, edist (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω)) ∂P_iid ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦
      ((measurable_betaIFS hψ k x).edist (measurable_betaIFS hψ k x₀)).aemeasurable]
    have hgeom : Summable (fun k : ℕ ↦ r ^ k * dist x x₀) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_right (dist x x₀)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k : ℕ, r ^ k * dist x x₀)) ?_
    calc ∑' k : ℕ, ∫⁻ ω, edist (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω) ∂P_iid
        ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ k * dist x x₀) :=
          tsum_le_tsum fun k ↦
            lintegral_edist_betaIFS_le hψ_meas hψ_cont hr0 hb hcontr k x x₀
      _ = ENNReal.ofReal (∑' k : ℕ, r ^ k * dist x x₀) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (pow_nonneg hr0 k) dist_nonneg) hgeom).symm
  have hae_self := ae_lt_top
    (Measurable.tsum fun k ↦
      (measurable_betaIFS hψ (k + 1) x₀).edist (measurable_betaIFS hψ k x₀)) htsum_self
  have hae_diff := ae_lt_top
    (Measurable.tsum fun k ↦
      (measurable_betaIFS hψ k x).edist (measurable_betaIFS hψ k x₀)) htsum_diff
  filter_upwards [hae_self, hae_diff] with ω hω_self hω_diff
  have hsum_self : Summable (fun k : ℕ ↦ dist (betaIFS ψ k x₀ ω) (betaIFS ψ (k + 1) x₀ ω)) := by
    have hfin : (∑' k : ℕ, ENNReal.ofReal (dist (betaIFS ψ k x₀ ω) (betaIFS ψ (k + 1) x₀ ω))) ≠
        ⊤ := by
      have hcomm : (fun k : ℕ ↦ ENNReal.ofReal (dist (betaIFS ψ k x₀ ω) (betaIFS ψ (k + 1) x₀ ω))) =
          fun k : ℕ ↦ edist (betaIFS ψ (k + 1) x₀ ω) (betaIFS ψ k x₀ ω) := by
        ext k; rw [dist_comm, edist_dist]
      rw [hcomm]
      exact hω_self.ne
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.summable_toReal hfin
  have hcauchy : CauchySeq (fun k ↦ betaIFS ψ k x₀ ω) :=
    cauchySeq_of_dist_le_of_summable _ (fun _ ↦ le_rfl) hsum_self
  have hex : ∃ y : S, Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete hcauchy
  have hlim_x₀ : Tendsto (fun k ↦ betaIFS ψ k x₀ ω) atTop (𝓝 (betaIFSLimit ψ x₀ ω)) := by
    simpa only [betaIFSLimit, hex, ↓reduceDIte] using hex.choose_spec
  have hsum_diff : Summable (fun k : ℕ ↦ dist (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω)) := by
    have hfin : (∑' k : ℕ, ENNReal.ofReal (dist (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω))) ≠ ⊤ := by
      simpa only [edist_dist] using hω_diff.ne
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.summable_toReal hfin
  have hdist_zero : Tendsto (fun k ↦ dist (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω)) atTop (𝓝 0) :=
    hsum_diff.tendsto_atTop_zero
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ dist_triangle (betaIFS ψ k x ω) (betaIFS ψ k x₀ ω) (betaIFSLimit ψ x₀ ω)) ?_
  simpa using hdist_zero.add (tendsto_iff_dist_tendsto_zero.mp hlim_x₀)

/-- Geometric `L¹` approximation bound between the almost-sure limit `betaIFSLimit ψ x₀` and the
`k`-step backward iterate `betaIFS ψ k x`:
`∫ ω, dist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω) ∂P_iid ≤`
`(r ^ k / (1 - r)) * ∫ u, dist (ψ u x) x ∂P`. -/
theorem integral_dist_betaIFSLimit_le {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y)
    (x₀ x : S) (k : ℕ) :
    Integrable (fun ω ↦ dist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω))
      (Measure.infinitePi (fun _ : ℕ ↦ P)) ∧
    ∫ ω, dist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω) ∂(Measure.infinitePi (fun _ : ℕ ↦ P)) ≤
      (r ^ k / (1 - r)) * ∫ u, dist (ψ u x) x ∂P := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  let c : ℝ := ∫ u, dist (ψ u x) x ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ dist_nonneg
  have hgeom : Summable (fun j : ℕ ↦ r ^ (k + j) * c) := by
    have hs : (fun j : ℕ ↦ r ^ (k + j) * c) = fun j ↦ r ^ j * (r ^ k * c) := by
      ext j; rw [pow_add]; ring
    rw [hs]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have htsum_val : (∑' j : ℕ, r ^ (k + j) * c) = (r ^ k / (1 - r)) * c := by
    have hs : (fun j : ℕ ↦ r ^ (k + j) * c) = fun j ↦ r ^ j * (r ^ k * c) := by
      ext j; rw [pow_add]; ring
    rw [hs, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
    ring
  have hae_lim := ae_tendsto_betaIFS hψ_meas hψ_cont hr0 hr1 hb hcontr x₀ x
  have hae_le : ∀ᵐ ω ∂P_iid, edist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω) ≤
      ∑' j : ℕ, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) := by
    filter_upwards [hae_lim] with ω hω
    have hshift : Tendsto (fun M : ℕ ↦ betaIFS ψ (k + M) x ω) atTop (𝓝 (betaIFSLimit ψ x₀ ω)) :=
      hω.comp (tendsto_add_atTop_nat k |> fun h ↦ by simpa [Nat.add_comm] using h)
    have hed_lim : Tendsto (fun M : ℕ ↦ edist (betaIFS ψ (k + M) x ω) (betaIFS ψ k x ω))
        atTop (𝓝 (edist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hshift.dist tendsto_const_nhds)) |>
        fun h ↦ by simpa only [Function.comp_def, ← edist_dist] using h
    refine le_of_tendsto hed_lim (Eventually.of_forall fun M ↦ ?_)
    have hfin : edist (betaIFS ψ (k + M) x ω) (betaIFS ψ k x ω) ≤
        ∑ j ∈ Finset.range M, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Nat.add_assoc k M 1]
        have hstep : edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ k x ω) ≤
            ∑ j ∈ Finset.range M, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) +
              edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ (k + M) x ω) := by
          calc edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ k x ω)
              ≤ edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ (k + M) x ω) +
                  edist (betaIFS ψ (k + M) x ω) (betaIFS ψ k x ω) := edist_triangle _ _ _
            _ ≤ edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ (k + M) x ω) +
                  ∑ j ∈ Finset.range M, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) :=
                add_le_add_right ih _
            _ = ∑ j ∈ Finset.range M, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) +
                  edist (betaIFS ψ (k + (M + 1)) x ω) (betaIFS ψ (k + M) x ω) := add_comm _ _
        simpa only [Nat.add_comm k (M + 1)] using hstep
    exact hfin.trans (sum_le_tsum (Finset.range M))
  have hlint_le : ∫⁻ ω, edist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω) ∂P_iid ≤
      ENNReal.ofReal ((r ^ k / (1 - r)) * c) := by
    calc ∫⁻ ω, edist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω) ∂P_iid
        ≤ ∫⁻ ω, (∑' j : ℕ, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω)) ∂P_iid :=
          lintegral_mono_ae hae_le
      _ = ∑' j : ℕ, ∫⁻ ω, edist (betaIFS ψ (k + j + 1) x ω) (betaIFS ψ (k + j) x ω) ∂P_iid :=
          lintegral_tsum fun j ↦
            ((measurable_betaIFS hψ (k + j + 1) x).edist
              (measurable_betaIFS hψ (k + j) x)).aemeasurable
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (r ^ (k + j) * c) :=
          tsum_le_tsum fun j ↦
            lintegral_edist_betaIFS_succ_self_le hψ_meas hψ_cont hr0 hb hcontr (k + j) x
      _ = ENNReal.ofReal ((r ^ k / (1 - r)) * c) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (pow_nonneg hr0 (k + j)) hc_nn) hgeom, htsum_val]
  have hd_meas : Measurable (fun ω ↦ dist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω)) :=
    (measurable_betaIFSLimit hψ x₀).dist (measurable_betaIFS hψ k x)
  have hint : Integrable (fun ω ↦ dist (betaIFSLimit ψ x₀ ω) (betaIFS ψ k x ω)) P_iid := by
    refine ⟨hd_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)
    refine lintegral_mono fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal dist_nonneg, edist_dist]
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P_iid fun _ ↦ dist_nonneg)
  simp_rw [← edist_dist] at hofReal
  have hbound_nn : 0 ≤ (r ^ k / (1 - r)) * c :=
    mul_nonneg (div_nonneg (pow_nonneg hr0 k) (sub_nonneg.mpr hr1.le)) hc_nn
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hofReal.trans_le hlint_le)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ dist_nonneg),
    ENNReal.toReal_ofReal hbound_nn] at htoReal

/-- Under mean contraction with `0 ≤ r < 1`, the `k`-step transition law `(Q ^ k) x` converges
weakly as `k → ∞` to `(Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)` from every
initial state `x : S`. -/
theorem tendstoWeakly_contractiveIFS_pow {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {Q : Kernel S S} [IsMarkovKernel Q] (hQ : ∀ y : S, Q y = P.map (fun u ↦ ψ u y))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y)
    {π : Measure S} [IsProbabilityMeasure π]
    (x₀ : S) (hπ : π = (Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)) (x : S) :
    TendstoWeakly (fun k ↦ (Q ^ k) x) π atTop := by
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  exact tendstoWeakly_of_ae_tendsto_map
    (fun k ↦ (measurable_betaIFS hψ k x).aemeasurable)
    (measurable_betaIFSLimit hψ x₀).aemeasurable
    (fun k ↦ (infinitePi_map_betaIFS_eq_pow hψ hQ k x).symm)
    hπ
    (ae_tendsto_betaIFS hψ_meas hψ_cont hr0 hr1 hb hcontr x₀ x)

/-- Invariance of `π = (Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)` under a
contractive random IFS transition kernel `Q`. -/
theorem invariant_map_betaIFSLimit {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {Q : Kernel S S} (hQ : ∀ y : S, Q y = P.map (fun u ↦ ψ u y))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y) (x₀ : S) :
    Q.Invariant ((Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)) := by
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  set L := betaIFSLimit ψ x₀
  have hL_meas : Measurable L := measurable_betaIFSLimit hψ x₀
  have hshift_mp : MeasurePreserving (shift Ω) P_iid P_iid :=
    (Measure.ergodic_shift_infinitePi_const P).toMeasurePreserving
  have hae_lim := ae_tendsto_betaIFS hψ_meas hψ_cont hr0 hr1 hb hcontr x₀ x₀
  have hae_shift := hshift_mp.quasiMeasurePreserving.ae hae_lim
  have hae_fixed : ∀ᵐ ω ∂P_iid, ψ (ω 0) (L (shift Ω ω)) = L ω := by
    filter_upwards [hae_lim, hae_shift] with ω hω hω_sh
    have hlhs : Tendsto (fun k ↦ betaIFS ψ (k + 1) x₀ ω) atTop (𝓝 (ψ (ω 0) (L (shift Ω ω)))) := by
      simp_rw [betaIFS_succ]
      exact ((hψ_cont (ω 0)).tendsto _).comp hω_sh
    have hrhs : Tendsto (fun k ↦ betaIFS ψ (k + 1) x₀ ω) atTop (𝓝 (L ω)) :=
      hω.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlhs hrhs
  let G : Ω × (ℕ → Ω) → S := fun p ↦ ψ p.1 (L p.2)
  have hG_meas : Measurable G := hψ.comp (measurable_fst.prodMk (hL_meas.comp measurable_snd))
  have hbind_eq : Q ∘ₘ (P_iid.map L) = (P.prod P_iid).map G := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) hL_meas,
      Measure.map_apply hG_meas hs, Measure.prod_apply_symm (hG_meas hs)]
    refine lintegral_congr fun w ↦ ?_
    have hψw : Measurable (fun u ↦ ψ u (L w)) := hψ.comp (measurable_id.prodMk measurable_const)
    rw [hQ (L w), Measure.map_apply hψw hs]
    rfl
  rw [Kernel.Invariant, hbind_eq, ← infinitePi_map_eval_zero_prod_shift P,
    Measure.map_map hG_meas ((measurable_pi_apply 0).prodMk measurable_shift)]
  exact Measure.map_congr hae_fixed

/-- Uniqueness of the invariant probability distribution of a contractive random IFS kernel `Q`:
every `Q`-invariant probability measure equals
`(Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)`. -/
theorem eq_map_betaIFSLimit_of_invariant {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → S → S}
    (hψ_meas : ∀ x : S, Measurable (fun u ↦ ψ u x))
    (hψ_cont : ∀ u : Ω, Continuous (fun x ↦ ψ u x))
    {Q : Kernel S S} [IsMarkovKernel Q] (hQ : ∀ y : S, Q y = P.map (fun u ↦ ψ u y))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ x : S, Integrable (fun u ↦ dist (ψ u x) x) P)
    (hcontr : ∀ x y : S, ∫ u, dist (ψ u x) (ψ u y) ∂P ≤ r * dist x y) (x₀ : S)
    {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Q.Invariant μ) :
    μ = (Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀) := by
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_measurable_of_continuous hψ_meas hψ_cont
  set π := (Measure.infinitePi (fun _ : ℕ ↦ P)).map (betaIFSLimit ψ x₀)
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_map_of_aemeasurable (measurable_betaIFSLimit hψ x₀).aemeasurable
  have hpow_inv : ∀ k : ℕ, (Q ^ k) ∘ₘ μ = μ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]
    | succ k ih =>
      have hpow : (Q ^ (k + 1) : Kernel S S) = Q ∘ₖ (Q ^ k) := by
        rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
      rw [hpow, ← Measure.comp_assoc, ih, hμ.def]
  have htend : Tendsto (fun _ : ℕ ↦ μ.toProbabilityMeasure) atTop (𝓝 π.toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [Measure.coe_toProbabilityMeasure]
    have hconst_eq : ∀ k : ℕ, ∫ z, f z ∂μ = ∫ x, (∫ z, f z ∂((Q ^ k) x)) ∂μ := fun k ↦ by
      have hcomp : μ = ((Q ^ k) ∘ₖ Kernel.const Unit μ) () := by
        rw [← Measure.comp_eq_comp_const_apply]
        exact (hpow_inv k).symm
      have hf_int : Integrable f (((Q ^ k) ∘ₖ Kernel.const Unit μ) ()) := by
        rw [← hcomp]
        exact Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun z ↦ f.norm_coe_le_norm z)
      calc ∫ z, f z ∂μ
          = ∫ z, f z ∂(((Q ^ k) ∘ₖ Kernel.const Unit μ) ()) := by rw [← hcomp]
        _ = ∫ x, (∫ z, f z ∂((Q ^ k) x)) ∂(Kernel.const Unit μ ()) :=
            Kernel.integral_comp hf_int
        _ = ∫ x, (∫ z, f z ∂((Q ^ k) x)) ∂μ := by simp
    have hlim_pt : ∀ x : S, Tendsto (fun k ↦ ∫ z, f z ∂((Q ^ k) x)) atTop
        (𝓝 (∫ z, f z ∂π)) := fun x ↦ by
      have hw := tendstoWeakly_iff.mp
        (tendstoWeakly_contractiveIFS_pow hψ_meas hψ_cont hQ hr0 hr1 hb hcontr x₀ rfl x)
      simpa only [Measure.coe_toProbabilityMeasure] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) f
    have hdom : Tendsto (fun k ↦ ∫ x, (∫ z, f z ∂((Q ^ k) x)) ∂μ) atTop
        (𝓝 (∫ _ : S, (∫ z, f z ∂π) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ f.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ae_of_all μ fun x ↦ ?_) (ae_of_all μ hlim_pt)
      have hle := norm_integral_le_of_norm_le_const
        (ae_of_all ((Q ^ k) x) fun z ↦ f.norm_coe_le_norm z)
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hle
    simp_rw [← hconst_eq] at hdom
    simpa using hdom
  exact (Measure.toProbabilityMeasure_inj μ π).mp (tendsto_nhds_unique tendsto_const_nhds htend)

private lemma integral_dist_limit_contractiveIFS {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℕ → Ω → S → S} {φ_inf : Ω → S → S}
    (hφ_meas : ∀ n x, Measurable (fun u ↦ φ n u x))
    (hφ_inf_meas : ∀ x, Measurable (fun u ↦ φ_inf u x))
    {r : ℝ} (hb_n : ∀ n x, Integrable (fun u ↦ dist (φ n u x) x) P)
    (hb_inf : ∀ x, Integrable (fun u ↦ dist (φ_inf u x) x) P)
    (hcontr_n : ∀ n x y, ∫ u, dist (φ n u x) (φ n u y) ∂P ≤ r * dist x y)
    (hd : ∀ x : S, Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P) atTop (𝓝 0)) :
    (∀ x y : S, ∫ u, dist (φ_inf u x) (φ_inf u y) ∂P ≤ r * dist x y) ∧
    (∀ x : S, Tendsto (fun n ↦ ∫ u, dist (φ n u x) x ∂P) atTop
      (𝓝 (∫ u, dist (φ_inf u x) x ∂P))) := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hint_diff : ∀ n x, Integrable (fun u ↦ dist (φ n u x) (φ_inf u x)) P := fun n x ↦ by
    refine Integrable.mono' ((hb_n n x).add (hb_inf x))
      ((hφ_meas n x).dist (hφ_inf_meas x)).aestronglyMeasurable (ae_of_all P fun u ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    linarith [dist_triangle (φ n u x) x (φ_inf u x), dist_comm x (φ_inf u x)]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hlim : Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ n u y) ∂P) atTop
        (𝓝 (∫ u, dist (φ_inf u x) (φ_inf u y) ∂P)) := by
      rw [Metric.tendsto_nhds]
      have hsum_zero : Tendsto
          (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P + ∫ u, dist (φ n u y) (φ_inf u y) ∂P)
          atTop (𝓝 0) := by simpa using (hd x).add (hd y)
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hsum_zero) ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (add_nonneg (integral_nonneg fun _ ↦ dist_nonneg)
          (integral_nonneg fun _ ↦ dist_nonneg))] at hn
      rw [Real.dist_eq, ← integral_sub (integrable_dist_of_integrable_self (hφ_meas n) (hb_n n) x y)
        (integrable_dist_of_integrable_self hφ_inf_meas hb_inf x y)]
      refine lt_of_le_of_lt ?_ hn
      calc |∫ u, (dist (φ n u x) (φ n u y) - dist (φ_inf u x) (φ_inf u y)) ∂P|
          ≤ ∫ u, |dist (φ n u x) (φ n u y) - dist (φ_inf u x) (φ_inf u y)| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u ↦
                dist (φ n u x) (φ n u y) - dist (φ_inf u x) (φ_inf u y))
        _ ≤ ∫ u, (dist (φ n u x) (φ_inf u x) + dist (φ n u y) (φ_inf u y)) ∂P := by
            refine integral_mono
              ((integrable_dist_of_integrable_self (hφ_meas n) (hb_n n) x y).sub
                (integrable_dist_of_integrable_self hφ_inf_meas hb_inf x y)).abs
              ((hint_diff n x).add (hint_diff n y)) fun u ↦ ?_
            rw [abs_le]
            constructor
            · linarith [dist_triangle (φ_inf u x) (φ n u x) (φ_inf u y),
                dist_triangle (φ n u x) (φ n u y) (φ_inf u y), dist_comm (φ_inf u x) (φ n u x)]
            · linarith [dist_triangle (φ n u x) (φ_inf u x) (φ n u y),
                dist_triangle (φ_inf u x) (φ_inf u y) (φ n u y), dist_comm (φ_inf u y) (φ n u y)]
        _ = ∫ u, dist (φ n u x) (φ_inf u x) ∂P + ∫ u, dist (φ n u y) (φ_inf u y) ∂P :=
            integral_add (hint_diff n x) (hint_diff n y)
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hcontr_n n x y)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hd x)) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)] at hn
    rw [Real.dist_eq, ← integral_sub (hb_n n x) (hb_inf x)]
    refine lt_of_le_of_lt ?_ hn
    calc |∫ u, (dist (φ n u x) x - dist (φ_inf u x) x) ∂P|
        ≤ ∫ u, |dist (φ n u x) x - dist (φ_inf u x) x| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u ↦ dist (φ n u x) x - dist (φ_inf u x) x)
      _ ≤ ∫ u, dist (φ n u x) (φ_inf u x) ∂P := by
          refine integral_mono ((hb_n n x).sub (hb_inf x)).abs (hint_diff n x) fun u ↦ ?_
          exact abs_dist_sub_le (φ n u x) (φ_inf u x) x

/-- Almost-sure convergence `betaIFS (φ n) k x ω → betaIFS φ_inf k x ω` as `n → ∞` for every finite
step `k : ℕ`, deduced from almost-sure compact-set uniform convergence of `φ n` to `φ_inf`. -/
theorem ae_tendsto_betaIFS_seq {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℕ → Ω → S → S} {φ_inf : Ω → S → S}
    (hφ_inf_cont : ∀ u : Ω, Continuous (fun x ↦ φ_inf u x))
    (hc : ∀ᵐ u ∂P, ∀ K : Set S, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ φ n u x) (fun x ↦ φ_inf u x) atTop K)
    (k : ℕ) (x : S) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ P)),
      Tendsto (fun n ↦ betaIFS (φ n) k x ω) atTop (𝓝 (betaIFS φ_inf k x ω)) := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  induction k with
  | zero =>
    exact ae_of_all P_iid fun _ ↦ tendsto_const_nhds
  | succ k ih =>
    have hae_sh : ∀ᵐ ω ∂P_iid,
        Tendsto (fun n ↦ betaIFS (φ n) k x (shift Ω ω)) atTop
          (𝓝 (betaIFS φ_inf k x (shift Ω ω))) :=
      (Measure.ergodic_shift_infinitePi_const P).toMeasurePreserving.quasiMeasurePreserving.ae ih
    have hae_0 : ∀ᵐ ω ∂P_iid, ∀ K : Set S, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ φ n (ω 0) z) (fun z ↦ φ_inf (ω 0) z) atTop K :=
      (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ P) 0).quasiMeasurePreserving.ae hc
    filter_upwards [hae_sh, hae_0] with ω hy_lim h_unif
    let y : ℕ → S := fun n ↦ betaIFS (φ n) k x (shift Ω ω)
    let y_inf : S := betaIFS φ_inf k x (shift Ω ω)
    let K : Set S := insert y_inf (range y)
    have hK : IsCompact K := hy_lim.isCompact_insert_range
    have hunif_K := Metric.tendstoUniformlyOn_iff.mp (h_unif K hK)
    have hcont_lim : Tendsto (fun n ↦ φ_inf (ω 0) (y n)) atTop (𝓝 (φ_inf (ω 0) y_inf)) :=
      ((hφ_inf_cont (ω 0)).tendsto y_inf).comp hy_lim
    rw [tendsto_iff_dist_tendsto_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif_K (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hcont_lim) (ε / 2) (half_pos hε)] with n hn_u hn_c
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    simp only [betaIFS_succ]
    calc dist (φ n (ω 0) (y n)) (φ_inf (ω 0) y_inf)
        ≤ dist (φ n (ω 0) (y n)) (φ_inf (ω 0) (y n)) +
            dist (φ_inf (ω 0) (y n)) (φ_inf (ω 0) y_inf) := dist_triangle _ _ _
      _ = dist (φ_inf (ω 0) (y n)) (φ n (ω 0) (y n)) +
            dist (φ_inf (ω 0) (y n)) (φ_inf (ω 0) y_inf) := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add (hn_u (y n) (mem_insert_of_mem _ ⟨n, rfl⟩)) hn_c
      _ = ε := add_halves ε

/-- Two-term tail decomposition and Markov inequality upper bound for
`P_iid {ω | ε < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)}`. -/
theorem measureReal_dist_betaIFSLimit_gt_le {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℕ → Ω → S → S} {φ_inf : Ω → S → S}
    (hφ_meas : ∀ n x, Measurable (fun u ↦ φ n u x))
    (hφ_cont : ∀ n u, Continuous (fun x ↦ φ n u x))
    (hφ_inf_meas : ∀ x, Measurable (fun u ↦ φ_inf u x))
    (hφ_inf_cont : ∀ u : Ω, Continuous (fun x ↦ φ_inf u x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb_n : ∀ n x, Integrable (fun u ↦ dist (φ n u x) x) P)
    (hb_inf : ∀ x, Integrable (fun u ↦ dist (φ_inf u x) x) P)
    (hcontr_n : ∀ n x y, ∫ u, dist (φ n u x) (φ n u y) ∂P ≤ r * dist x y)
    (hd : ∀ x : S, Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P) atTop (𝓝 0))
    (x₀ x : S) (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
    P_iid.real {ω | ε < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)} ≤
      (2 / ε) * (r ^ k / (1 - r)) *
        (∫ u, dist (φ n u x) x ∂P + ∫ u, dist (φ_inf u x) x ∂P) +
      P_iid.real {ω | ε / 2 < dist (betaIFS (φ n) k x ω) (betaIFS φ_inf k x ω)} := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hφn : Measurable (Function.uncurry (φ n)) :=
    measurable_uncurry_of_measurable_of_continuous (hφ_meas n) (hφ_cont n)
  have hφi : Measurable (Function.uncurry φ_inf) :=
    measurable_uncurry_of_measurable_of_continuous hφ_inf_meas hφ_inf_cont
  have hcontr_inf := (integral_dist_limit_contractiveIFS hφ_meas hφ_inf_meas hb_n hb_inf
    hcontr_n hd).1
  let D₁ : (ℕ → Ω) → ℝ := fun ω ↦
    dist (betaIFSLimit (φ n) x₀ ω) (betaIFS (φ n) k x ω) +
      dist (betaIFSLimit φ_inf x₀ ω) (betaIFS φ_inf k x ω)
  let D₂ : (ℕ → Ω) → ℝ := fun ω ↦ dist (betaIFS (φ n) k x ω) (betaIFS φ_inf k x ω)
  have hsub_union : {ω : ℕ → Ω | ε < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)} ⊆
      {ω | ε / 2 ≤ D₁ ω} ∪ {ω | ε / 2 < D₂ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω) ≤ D₁ ω + D₂ ω := by
      dsimp only [D₁, D₂]
      linarith [dist_triangle (betaIFSLimit (φ n) x₀ ω) (betaIFS (φ n) k x ω)
        (betaIFSLimit φ_inf x₀ ω),
        dist_triangle (betaIFS (φ n) k x ω) (betaIFS φ_inf k x ω) (betaIFSLimit φ_inf x₀ ω),
        dist_comm (betaIFS φ_inf k x ω) (betaIFSLimit φ_inf x₀ ω)]
    linarith
  have hsplit_real :
      P_iid.real {ω | ε < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)} ≤
        P_iid.real {ω | ε / 2 ≤ D₁ ω} + P_iid.real {ω | ε / 2 < D₂ ω} := by
    have hle_enn : P_iid {ω | ε < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)} ≤
        P_iid {ω | ε / 2 ≤ D₁ ω} + P_iid {ω | ε / 2 < D₂ ω} :=
      (measure_mono hsub_union).trans (measure_union_le _ _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle_enn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
  have hb1 := integral_dist_betaIFSLimit_le (hφ_meas n) (hφ_cont n) hr0 hr1 (hb_n n)
    (hcontr_n n) x₀ x k
  have hb2 := integral_dist_betaIFSLimit_le hφ_inf_meas hφ_inf_cont hr0 hr1 hb_inf
    hcontr_inf x₀ x k
  have hD₁_int : Integrable D₁ P_iid := hb1.1.add hb2.1
  have hD₁_nn : ∀ ω, 0 ≤ D₁ ω := fun _ ↦ add_nonneg dist_nonneg dist_nonneg
  have hmarkov : P_iid.real {ω | ε / 2 ≤ D₁ ω} ≤
      (2 / ε) * (r ^ k / (1 - r)) *
        (∫ u, dist (φ n u x) x ∂P + ∫ u, dist (φ_inf u x) x ∂P) := by
    have henn := mul_meas_ge_le_lintegral₀ (μ := P_iid)
      ((((measurable_betaIFSLimit hφn x₀).dist (measurable_betaIFS hφn k x)).add
        ((measurable_betaIFSLimit hφi x₀).dist (measurable_betaIFS hφi k x))).ennreal_ofReal
        |>.aemeasurable)
      (ENNReal.ofReal (ε / 2))
    have hset_eq : (fun ω : ℕ → Ω ↦ ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (D₁ ω)) =
        fun ω ↦ ε / 2 ≤ D₁ ω := by
      ext ω
      simp [ENNReal.ofReal_le_ofReal_iff (hD₁_nn ω)]
    have hset_eq' : {ω : ℕ → Ω | ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (D₁ ω)} =
        {ω | ε / 2 ≤ D₁ ω} := by
      ext ω
      simp [ENNReal.ofReal_le_ofReal_iff (hD₁_nn ω)]
    change ENNReal.ofReal (ε / 2) * P_iid {ω | ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (D₁ ω)} ≤
      ∫⁻ ω, ENNReal.ofReal (D₁ ω) ∂P_iid at henn
    rw [hset_eq', ← ofReal_integral_eq_lintegral_ofReal hD₁_int (ae_of_all P_iid hD₁_nn)] at henn
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (half_pos hε).le,
      ENNReal.toReal_ofReal (integral_nonneg hD₁_nn)] at hto
    have hint_le : ∫ ω, D₁ ω ∂P_iid ≤
        (r ^ k / (1 - r)) * (∫ u, dist (φ n u x) x ∂P + ∫ u, dist (φ_inf u x) x ∂P) := by
      rw [integral_add hb1.1 hb2.1]
      linarith [hb1.2, hb2.2]
    have hdiv : P_iid.real {ω | ε / 2 ≤ D₁ ω} ≤ (2 / ε) * ∫ ω, D₁ ω ∂P_iid := by
      have hpos2 : 0 < ε / 2 := half_pos hε
      rw [show (2 / ε) * ∫ ω, D₁ ω ∂P_iid = (∫ ω, D₁ ω ∂P_iid) / (ε / 2) by field_simp]
      rwa [le_div_iff₀' hpos2]
    exact hdiv.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hint_le (by positivity))
  linarith

/-- Convergence in probability `betaIFSLimit (φ n) x₀ →ᵖ betaIFSLimit φ_inf x₀` on the i.i.d.
product space `Measure.infinitePi (fun _ : ℕ ↦ P)`. -/
theorem tendstoInMeasure_betaIFSLimit {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℕ → Ω → S → S} {φ_inf : Ω → S → S}
    (hφ_meas : ∀ n x, Measurable (fun u ↦ φ n u x))
    (hφ_cont : ∀ n u, Continuous (fun x ↦ φ n u x))
    (hφ_inf_meas : ∀ x, Measurable (fun u ↦ φ_inf u x))
    (hφ_inf_cont : ∀ u : Ω, Continuous (fun x ↦ φ_inf u x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb_n : ∀ n x, Integrable (fun u ↦ dist (φ n u x) x) P)
    (hb_inf : ∀ x, Integrable (fun u ↦ dist (φ_inf u x) x) P)
    (hcontr_n : ∀ n x y, ∫ u, dist (φ n u x) (φ n u y) ∂P ≤ r * dist x y)
    (hc : ∀ᵐ u ∂P, ∀ K : Set S, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ φ n u x) (fun x ↦ φ_inf u x) atTop K)
    (hd : ∀ x : S, Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P) atTop (𝓝 0))
    (x₀ : S) :
    TendstoInMeasure (Measure.infinitePi (fun _ : ℕ ↦ P))
      (fun n ↦ betaIFSLimit (φ n) x₀) atTop (betaIFSLimit φ_inf x₀) := by
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  intro ε_enn hε_enn
  let δ : ℝ := (min ε_enn 1).toReal / 2
  have hδ_pos : 0 < δ := by
    refine half_pos (ENNReal.toReal_pos ?_ ?_)
    · exact (lt_min hε_enn zero_lt_one).ne'
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ_lt_enn : ENNReal.ofReal δ < ε_enn := by
    have hmin_ne : min ε_enn 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hlt_min : ENNReal.ofReal δ < min ε_enn 1 := by
      rw [← ENNReal.ofReal_toReal hmin_ne]
      exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (lt_min hε_enn zero_lt_one).ne'
        hmin_ne) |>.mpr (half_lt_self (ENNReal.toReal_pos (lt_min hε_enn zero_lt_one).ne' hmin_ne))
    exact hlt_min.trans_le (min_le_left _ _)
  suffices hreal : Tendsto
      (fun n ↦ P_iid.real {ω | δ < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)})
      atTop (𝓝 0) by
    have henn : Tendsto
        (fun n ↦ P_iid {ω | δ < dist (betaIFSLimit (φ n) x₀ ω) (betaIFSLimit φ_inf x₀ ω)})
        atTop (𝓝 0) := by
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_zero] using hof
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, edist_dist] at hω ⊢
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ_pos.le).mp (hδ_lt_enn.trans_le hω)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hshift_lim := (integral_dist_limit_contractiveIFS hφ_meas hφ_inf_meas hb_n hb_inf
    hcontr_n hd).2 x₀
  let C_inf : ℝ := ∫ u, dist (φ_inf u x₀) x₀ ∂P
  have hgeom_lim : Tendsto
      (fun k : ℕ ↦ (2 / δ) * (r ^ k / (1 - r)) * (2 * C_inf + 1)) atTop (𝓝 0) := by
    have hr_tend : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa [mul_zero, zero_div] using
      (((hr_tend.div_const (1 - r)).const_mul (2 / δ)).mul_const (2 * C_inf + 1))
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hgeom_lim) (η / 2) (half_pos hη)
  have hk_lt : (2 / δ) * (r ^ k / (1 - r)) * (2 * C_inf + 1) < η / 2 := by
    have hnn : 0 ≤ (2 / δ) * (r ^ k / (1 - r)) * (2 * C_inf + 1) := by
      have hC : 0 ≤ C_inf := integral_nonneg fun _ ↦ dist_nonneg
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (pow_nonneg hr0 k) (sub_nonneg.mpr hr1.le))) (by linarith)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hk k le_rfl
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hshift_lim) 1 zero_lt_one
  have hk_prob : Tendsto
      (fun n ↦ P_iid.real {ω | δ / 2 < dist (betaIFS (φ n) k x₀ ω) (betaIFS φ_inf k x₀ ω)})
      atTop (𝓝 0) := by
    have hae_k := ae_tendsto_betaIFS_seq hφ_inf_cont hc k x₀
    have hmeas_set : ∀ n, MeasurableSet
        {ω : ℕ → Ω | δ / 2 < dist (betaIFS (φ n) k x₀ ω) (betaIFS φ_inf k x₀ ω)} := fun n ↦
      measurableSet_lt measurable_const
        ((measurable_betaIFS
          (measurable_uncurry_of_measurable_of_continuous (hφ_meas n) (hφ_cont n)) k x₀).dist
          (measurable_betaIFS
            (measurable_uncurry_of_measurable_of_continuous hφ_inf_meas hφ_inf_cont) k x₀))
    have hind_eq : ∀ n,
        P_iid.real {ω | δ / 2 < dist (betaIFS (φ n) k x₀ ω) (betaIFS φ_inf k x₀ ω)} =
          ∫ ω, ({ω' : ℕ → Ω | δ / 2 <
            dist (betaIFS (φ n) k x₀ ω') (betaIFS φ_inf k x₀ ω')}).indicator
            (fun _ ↦ (1 : ℝ)) ω ∂P_iid := fun n ↦ by
      rw [integral_indicator_const _ (hmeas_set n), smul_eq_mul, mul_one]
    simp_rw [hind_eq]
    have hdom := tendsto_integral_of_dominated_convergence (F := fun n ω ↦
        ({ω' : ℕ → Ω | δ / 2 < dist (betaIFS (φ n) k x₀ ω') (betaIFS φ_inf k x₀ ω')}).indicator
          (fun _ ↦ (1 : ℝ)) ω) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator (hmeas_set n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all P_iid fun ω ↦ by
        rw [Real.norm_eq_abs]
        by_cases h : ω ∈ {ω' | δ / 2 < dist (betaIFS (φ n) k x₀ ω') (betaIFS φ_inf k x₀ ω')}
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h])
      (by
        filter_upwards [hae_k] with ω hω
        obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hω) (δ / 2) (half_pos hδ_pos)
        refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
        have hnot : ω ∉ {ω' | δ / 2 < dist (betaIFS (φ n) k x₀ ω') (betaIFS φ_inf k x₀ ω')} :=
          not_lt_of_ge (hM n hn).le
        exact Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ)))
    simpa using hdom
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hk_prob) (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hbound := measureReal_dist_betaIFSLimit_gt_le hφ_meas hφ_cont hφ_inf_meas hφ_inf_cont
    hr0 hr1 hb_n hb_inf hcontr_n hd x₀ x₀ n k hδ_pos
  have h1 : ∫ u, dist (φ n u x₀) x₀ ∂P + C_inf ≤ 2 * C_inf + 1 := by
    have hn1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    rw [Real.dist_eq] at hn1
    linarith [(abs_lt.mp hn1).2]
  have hterm1 : (2 / δ) * (r ^ k / (1 - r)) *
      (∫ u, dist (φ n u x₀) x₀ ∂P + C_inf) < η / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hr0 k) (sub_nonneg.mpr hr1.le)))) hk_lt
  have hterm2 : P_iid.real {ω | δ / 2 < dist (betaIFS (φ n) k x₀ ω) (betaIFS φ_inf k x₀ ω)} <
      η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
      hN₂ n ((le_max_right N₁ N₂).trans hn)
  linarith

/-- Complete bounded-Lipschitz strong interchange theorem for contractive random iterated function
systems on any complete separable Borel metric space `S`: verifies unique stationarity of the
backward-limit laws `π_n` and `π_inf`, uniform-in-`m` `lipBoundedSet 1` convergence
`⨆ m, ipmDist (lipBoundedSet 1) ((Q n ^ m) x) ((Q_inf ^ m) x) → 0`, and diagonal convergence. -/
theorem tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [BorelSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → S → S} {φ_inf : Ω → S → S}
    (hφ_meas : ∀ n x, Measurable (fun u ↦ φ n u x))
    (hφ_cont : ∀ n u, Continuous (fun x ↦ φ n u x))
    (hφ_inf_meas : ∀ x, Measurable (fun u ↦ φ_inf u x))
    (hφ_inf_cont : ∀ u : Ω, Continuous (fun x ↦ φ_inf u x))
    {Q : ℕ → Kernel S S} [∀ n, IsMarkovKernel (Q n)]
    {Q_inf : Kernel S S} [IsMarkovKernel Q_inf]
    (hQ : ∀ n y, Q n y = P.map (fun u ↦ φ n u y))
    (hQ_inf : ∀ y, Q_inf y = P.map (fun u ↦ φ_inf u y))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb_n : ∀ n x, Integrable (fun u ↦ dist (φ n u x) x) P)
    (hb_inf : ∀ x, Integrable (fun u ↦ dist (φ_inf u x) x) P)
    (hcontr_n : ∀ n x y, ∫ u, dist (φ n u x) (φ n u y) ∂P ≤ r * dist x y)
    (hc : ∀ᵐ u ∂P, ∀ K : Set S, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ φ n u x) (fun x ↦ φ_inf u x) atTop K)
    (hd : ∀ x : S, Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P) atTop (𝓝 0))
    (x₀ : S) :
    let P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
    let π_n := fun n ↦ P_iid.map (betaIFSLimit (φ n) x₀)
    let π_inf := P_iid.map (betaIFSLimit φ_inf x₀)
    (∀ n, (Q n).Invariant (π_n n) ∧
      ∀ μ : Measure S, IsProbabilityMeasure μ → (Q n).Invariant μ → μ = π_n n) ∧
    (Q_inf.Invariant π_inf ∧
      ∀ μ : Measure S, IsProbabilityMeasure μ → Q_inf.Invariant μ → μ = π_inf) ∧
    (∀ x : S, Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1)
        ((Q n ^ m) x) ((Q_inf ^ m) x)) atTop (𝓝 0)) ∧
    (∀ (x : S) {m_seq : ℕ → ℕ}, Tendsto m_seq atTop atTop →
      Tendsto (fun n ↦ ipmDist (lipBoundedSet 1) ((Q n ^ (m_seq n)) x) π_inf) atTop (𝓝 0)) := by
  set P_iid := Measure.infinitePi (fun _ : ℕ ↦ P)
  set π_n : ℕ → Measure S := fun n ↦ P_iid.map (betaIFSLimit (φ n) x₀)
  set π_inf : Measure S := P_iid.map (betaIFSLimit φ_inf x₀)
  have hφn_u : ∀ n, Measurable (Function.uncurry (φ n)) :=
    fun n ↦ measurable_uncurry_of_measurable_of_continuous (hφ_meas n) (hφ_cont n)
  have hφi_u : Measurable (Function.uncurry φ_inf) :=
    measurable_uncurry_of_measurable_of_continuous hφ_inf_meas hφ_inf_cont
  have : ∀ n, IsProbabilityMeasure (π_n n) :=
    fun n ↦ isProbabilityMeasure_map_of_aemeasurable
      (measurable_betaIFSLimit (hφn_u n) x₀).aemeasurable
  have : IsProbabilityMeasure π_inf :=
    isProbabilityMeasure_map_of_aemeasurable (measurable_betaIFSLimit hφi_u x₀).aemeasurable
  have hcontr_inf := (integral_dist_limit_contractiveIFS hφ_meas hφ_inf_meas hb_n hb_inf
    hcontr_n hd).1
  have hinv_n : ∀ n, (Q n).Invariant (π_n n) :=
    fun n ↦ invariant_map_betaIFSLimit (hφ_meas n) (hφ_cont n) (hQ n) hr0 hr1 (hb_n n)
      (hcontr_n n) x₀
  have hinv_inf : Q_inf.Invariant π_inf :=
    invariant_map_betaIFSLimit hφ_inf_meas hφ_inf_cont hQ_inf hr0 hr1 hb_inf hcontr_inf x₀
  have hinc_n : ∀ n, HasFunctionInclusion (Q n) (lipBoundedSet 1) :=
    fun n ↦ hasFunctionInclusion_lipBoundedSet_one_of_randomIFS (hφ_meas n) (hQ n) hr1.le
      (integrable_dist_of_integrable_self (hφ_meas n) (hb_n n)) (hcontr_n n)
  have hinc_inf : HasFunctionInclusion Q_inf (lipBoundedSet 1) :=
    hasFunctionInclusion_lipBoundedSet_one_of_randomIFS hφ_inf_meas hQ_inf hr1.le
      (integrable_dist_of_integrable_self hφ_inf_meas hb_inf) hcontr_inf
  have h1 : ∀ y : S, TendstoWeakly (fun n ↦ Q n y) (Q_inf y) atTop := fun y ↦ by
    refine tendstoWeakly_of_ae_tendsto_map
      (fun n ↦ (hφ_meas n y).aemeasurable) (hφ_inf_meas y).aemeasurable
      (fun n ↦ hQ n y) (hQ_inf y) ?_
    filter_upwards [hc] with u hu
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hu {y} isCompact_singleton)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif ε hε] with n hn
    rw [dist_comm]
    exact hn y (mem_singleton y)
  have h2 : ∀ y : S, TendstoWeakly (fun m ↦ (Q_inf ^ m) y) π_inf atTop :=
    fun y ↦ tendstoWeakly_contractiveIFS_pow hφ_inf_meas hφ_inf_cont hQ_inf hr0 hr1
      hb_inf hcontr_inf x₀ rfl y
  have h3 : TendstoWeakly π_n π_inf atTop := by
    rw [tendstoWeakly_iff]
    have hprob := tendstoInMeasure_betaIFSLimit hφ_meas hφ_cont hφ_inf_meas hφ_inf_cont
      hr0 hr1 hb_n hb_inf hcontr_n hc hd x₀
    have hd_dist := hprob.tendstoInDistribution
      (fun n ↦ (measurable_betaIFSLimit (hφn_u n) x₀).aemeasurable)
    have heq_n : (fun i ↦ (π_n i).toProbabilityMeasure) =
        fun i ↦ ⟨P_iid.map (betaIFSLimit (φ i) x₀), inferInstance⟩ := by
      ext i : 1; exact Subtype.ext rfl
    have heq_inf : π_inf.toProbabilityMeasure =
        ⟨P_iid.map (betaIFSLimit φ_inf x₀), inferInstance⟩ :=
      Subtype.ext rfl
    rw [heq_n, heq_inf]
    exact hd_dist.tendsto
  refine ⟨fun n ↦ ⟨hinv_n n, fun μ hμ_prob hμ_inv ↦
      @eq_map_betaIFSLimit_of_invariant _ _ _ _ _ _ _ _ _ _ _
        (hφ_meas n) (hφ_cont n) (Q n) _ (hQ n) r hr0 hr1 (hb_n n) (hcontr_n n) x₀ μ hμ_prob
        hμ_inv⟩,
    ⟨hinv_inf, fun μ hμ_prob hμ_inv ↦
      @eq_map_betaIFSLimit_of_invariant _ _ _ _ _ _ _ _ _ _ _
        hφ_inf_meas hφ_inf_cont Q_inf _ hQ_inf r hr0 hr1 hb_inf hcontr_inf x₀ μ hμ_prob
        hμ_inv⟩,
    fun x ↦ tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange Q Q_inf hinv_n hinv_inf
      hinc_n hinc_inf h1 h2 h3 x,
    fun x m_seq hm ↦ tendsto_ipmDist_lipBoundedSet_pow_seq_of_weak_interchange Q Q_inf
      hinv_n hinv_inf hinc_n hinc_inf h1 h2 h3 hm x⟩

/-- Specialization of contractive random IFS strong interchange to any closed subset
`C : Set (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_euclideanClosed_pow
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosed C) {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → C → C} {φ_inf : Ω → C → C}
    (hφ_meas : ∀ n x, Measurable (fun u ↦ φ n u x))
    (hφ_cont : ∀ n u, Continuous (fun x ↦ φ n u x))
    (hφ_inf_meas : ∀ x, Measurable (fun u ↦ φ_inf u x))
    (hφ_inf_cont : ∀ u : Ω, Continuous (fun x ↦ φ_inf u x))
    {Q : ℕ → Kernel C C} [∀ n, IsMarkovKernel (Q n)]
    {Q_inf : Kernel C C} [IsMarkovKernel Q_inf]
    (hQ : ∀ n y, Q n y = P.map (fun u ↦ φ n u y))
    (hQ_inf : ∀ y, Q_inf y = P.map (fun u ↦ φ_inf u y))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb_n : ∀ n x, Integrable (fun u ↦ dist (φ n u x) x) P)
    (hb_inf : ∀ x, Integrable (fun u ↦ dist (φ_inf u x) x) P)
    (hcontr_n : ∀ n x y, ∫ u, dist (φ n u x) (φ n u y) ∂P ≤ r * dist x y)
    (hc : ∀ᵐ u ∂P, ∀ K : Set C, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ φ n u x) (fun x ↦ φ_inf u x) atTop K)
    (hd : ∀ x : C, Tendsto (fun n ↦ ∫ u, dist (φ n u x) (φ_inf u x) ∂P) atTop (𝓝 0))
    (x : C) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1) ((Q n ^ m) x) ((Q_inf ^ m) x))
      atTop (𝓝 0) := by
  have : CompleteSpace C := completeSpace_coe_iff_isComplete.mpr hC.isComplete
  exact (tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow hφ_meas hφ_cont hφ_inf_meas
    hφ_inf_cont hQ hQ_inf hr0 hr1 hb_n hb_inf hcontr_n hc hd x).2.2.1 x

/-- Concrete non-degenerate stochastic witness for a contractive random IFS on `ℝ`: the random
affine contraction `φ_inf b x = (1 / 2) * x + (if b then 1 else -1)` perturbed by
`1 / ((n : ℝ) + 1)` under the uniform Bernoulli law on `Bool`. -/
theorem exists_contractiveIFS_interchange_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (φ : ℕ → Bool → ℝ → ℝ) (φ_inf : Bool → ℝ → ℝ)
      (Q : ℕ → Kernel ℝ ℝ) (_ : ∀ n, IsMarkovKernel (Q n))
      (Q_inf : Kernel ℝ ℝ) (_ : IsMarkovKernel Q_inf),
      (∀ n y, Q n y = P.map (fun b ↦ φ n b y)) ∧
      (∀ y, Q_inf y = P.map (fun b ↦ φ_inf b y)) ∧
      (∀ n x y, ∫ b, dist (φ n b x) (φ n b y) ∂P ≤ (1 / 2 : ℝ) * dist x y) ∧
      φ_inf true 0 ≠ φ_inf false 0 ∧
      (∀ x : ℝ, Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1)
          ((Q n ^ m) x) ((Q_inf ^ m) x)) atTop (𝓝 0)) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0) • Measure.dirac true +
    (1 / 2 : ℝ≥0) • Measure.dirac false
  have hP_univ : P univ = 1 := by
    simpa [P, ← two_mul] using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  let hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let φ_inf : Bool → ℝ → ℝ := fun b x ↦ (1 / 2 : ℝ) * x + if b then 1 else -1
  let φ : ℕ → Bool → ℝ → ℝ := fun n b x ↦ φ_inf b x + 1 / ((n : ℝ) + 1)
  have hφ_meas : ∀ n x, Measurable (fun b ↦ φ n b x) := fun _ _ ↦ measurable_of_finite _
  have hφ_cont : ∀ n b, Continuous (fun x ↦ φ n b x) :=
    fun _ _ ↦ ((continuous_const.mul continuous_id).add continuous_const).add continuous_const
  have hφ_inf_meas : ∀ x, Measurable (fun b ↦ φ_inf b x) := fun _ ↦ measurable_of_finite _
  have hφ_inf_cont : ∀ b, Continuous (fun x ↦ φ_inf b x) :=
    fun _ ↦ (continuous_const.mul continuous_id).add continuous_const
  have hφ_u : ∀ n, Measurable (Function.uncurry (φ n)) :=
    fun n ↦ measurable_uncurry_of_measurable_of_continuous (hφ_meas n) (hφ_cont n)
  have hφ_inf_u : Measurable (Function.uncurry φ_inf) :=
    measurable_uncurry_of_measurable_of_continuous hφ_inf_meas hφ_inf_cont
  let Q : ℕ → Kernel ℝ ℝ := fun n ↦ randomIFSKernel P (hφ_u n)
  let Q_inf : Kernel ℝ ℝ := randomIFSKernel P hφ_inf_u
  have hcontr : ∀ n x y, ∫ b, dist (φ n b x) (φ n b y) ∂P ≤ (1 / 2 : ℝ) * dist x y :=
    fun n x y ↦ by
      have hpt : ∀ b, dist (φ n b x) (φ n b y) = (1 / 2 : ℝ) * dist x y := fun b ↦ by
        simp only [φ, φ_inf, Real.dist_eq]
        have hring : (1 / 2 : ℝ) * x + (if b = true then 1 else -1) + 1 / ((n : ℝ) + 1) -
            ((1 / 2 : ℝ) * y + (if b = true then 1 else -1) + 1 / ((n : ℝ) + 1)) =
            (1 / 2 : ℝ) * (x - y) := by ring
        rw [hring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      simp_rw [hpt, integral_const, probReal_univ, one_smul]
      exact le_rfl
  have hc : ∀ᵐ b ∂P, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n x ↦ φ n b x) (fun x ↦ φ_inf b x) atTop K := by
    refine ae_of_all P fun b K _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
        ε hε] with n hn x _
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos_n] at hn
    have hdiff : dist (φ_inf b x) (φ n b x) = 1 / ((n : ℝ) + 1) := by
      simp only [φ, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hpos_n]
    rwa [hdiff]
  have hd : ∀ x : ℝ, Tendsto (fun n ↦ ∫ b, dist (φ n b x) (φ_inf b x) ∂P) atTop (𝓝 0) :=
    fun x ↦ by
      have hpt : ∀ n b, dist (φ n b x) (φ_inf b x) = 1 / ((n : ℝ) + 1) := fun n b ↦ by
        simp only [φ, Real.dist_eq, add_sub_cancel_left]
        exact abs_of_pos (by positivity)
      simp_rw [hpt, integral_const, probReal_univ, one_smul]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hmain := (tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow
    (P := P) hφ_meas hφ_cont hφ_inf_meas hφ_inf_cont
    (Q := Q) (Q_inf := Q_inf)
    (fun n y ↦ randomIFSKernel_apply P (hφ_u n) y)
    (fun y ↦ randomIFSKernel_apply P hφ_inf_u y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    hcontr hc hd 0).2.2.1
  exact ⟨P, hP_prob, φ, φ_inf, Q, inferInstance, Q_inf, inferInstance,
    fun n y ↦ randomIFSKernel_apply P (hφ_u n) y,
    fun y ↦ randomIFSKernel_apply P hφ_inf_u y,
    hcontr, by simp [φ_inf]; norm_num, hmain⟩

end ContractiveIFS

end Papers.arxiv_2505_03168
