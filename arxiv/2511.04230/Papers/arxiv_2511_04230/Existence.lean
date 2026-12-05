module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Fiedler, Alessandro Scagliotti,
   "Towards optimal control of ensembles of discrete-time systems", arXiv:2511.04230,
   https://arxiv.org/abs/2511.04230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04230.Continuity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Existence of Minimisers for Discrete-Time Ensemble Optimal Control

This module formalizes Section 3 (together with the measurability remark from Section 4.1) of
Fiedler and Scagliotti, *Towards optimal control of ensembles of discrete-time systems*
(`arXiv:2511.04230`), establishing existence of optimal control sequences for the average
finite-horizon cost functional via the direct method of the calculus of variations:

1. **Borel measurability from continuity** (Remarks at `main.tex:347-349` and `main.tex:474-476`):
   joint continuity in `(x, θ)` (and in particular `AdditionalContinuityAssump`) implies
   `MeasurabilityAssump` under standard Borel product conditions (`SecondCountableTopologyEither`
   or $\sigma$-compact pseudo-metrizability).
2. **Lower semicontinuity of the ensemble average cost**
   (`\label{lem:dteoc:lscOfCostFunctional}`, `main.tex:351-355`): under Assumptions 1–3,
   $\underline{u} \mapsto \bar{J}_N(\bar{x}_0, \underline{u}, \mu)$ is lower semicontinuous with
   respect to the product topology on $U^N$.
3. **Concrete stage-cost coercivity criteria** (`main.tex:412-418`): coercive control penalties
   $\ell_u$ (in particular $\lambda \, d_U(v, v_0)^q$ on a proper metric space and
   $\lambda \|v\|_p^q$ on $\mathbb{R}^d$) satisfy `StageCostCoercivityAssump`.
4. **Coercivity of the ensemble average cost**
   (`\label{lem:dteoc:coercivityOfCostFunctional}`, `main.tex:420-423`): under Assumption 4,
   $\underline{u} \mapsto \bar{J}_N(\bar{x}_0, \underline{u}, \mu)$ is coercive on $U^N$.
5. **Existence of minimisers** (`\label{thm:dteoc:existenceOfMinimisers}`, `main.tex:438-444`):
   under Assumptions 1–4 and nonemptiness of $U$, the ensemble optimal control problem admits a
   minimising control sequence $\underline{u}^* \in U^N$ attaining $\bar{V}_N(\bar{x}_0, \mu)$.

## Main declarations

* `Papers.arxiv_2511_04230.measurabilityAssump_of_continuous`,
  `Papers.arxiv_2511_04230.measurabilityAssump_of_additionalContinuityAssump`,
  `Papers.arxiv_2511_04230.measurabilityAssump_of_additionalContinuityAssump_sigmaCompact`:
  continuity implies `MeasurabilityAssump`.
* `Papers.arxiv_2511_04230.lowerSemicontinuous_avgCost`: lower semicontinuity of `avgCost`.
* `Papers.arxiv_2511_04230.stageCostCoercivityAssump_of_isCoerciveFunctional`,
  `Papers.arxiv_2511_04230.stageCostCoercivityAssump_of_dist_rpow`,
  `Papers.arxiv_2511_04230.stageCostCoercivityAssump_of_piLp_norm_rpow`: concrete examples
  for Assumption 4 (`main.tex:412-418`).
* `Papers.arxiv_2511_04230.isCoerciveFunctional_sum_of_isCoerciveFunctional`,
  `Papers.arxiv_2511_04230.sum_le_avgCost`, `Papers.arxiv_2511_04230.coercive_avgCost`:
  coercivity of `avgCost`.
* `Papers.arxiv_2511_04230.exists_minimizer_avgCost`: existence of a minimizing control
  sequence attaining `valueFunc`.

## Source correspondence

* `main.tex` (`arXiv:2511.04230`):
  - Remark (`main.tex:347-349`): `measurabilityAssump_of_continuous`
  - Remark (`main.tex:474-476`): `measurabilityAssump_of_additionalContinuityAssump`,
    `measurabilityAssump_of_additionalContinuityAssump_sigmaCompact`
  - `\label{lem:dteoc:lscOfCostFunctional}` (`main.tex:351-355`): `lowerSemicontinuous_avgCost`
  - Example (`main.tex:412-418`): `stageCostCoercivityAssump_of_isCoerciveFunctional`,
    `stageCostCoercivityAssump_of_dist_rpow`, `stageCostCoercivityAssump_of_piLp_norm_rpow`,
    `stageCostCoercivityAssump_of_lpSum_rpow`
  - `\label{lem:dteoc:coercivityOfCostFunctional}` (`main.tex:420-423`):
    `isCoerciveFunctional_sum_of_isCoerciveFunctional`, `sum_le_avgCost`, `coercive_avgCost`
  - `\label{thm:dteoc:existenceOfMinimisers}` (`main.tex:438-444`): `exists_minimizer_avgCost`
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04230

/-! ### Borel Measurability from Continuity -/

section BorelMeasurability

/-- **Remark (`main.tex:347-349`)**: under Borel $\sigma$-algebras on $X$ and $\Theta$ with
`SecondCountableTopologyEither X Θ`, joint continuity of `f(·, u, ·)`, `ℓ₀(·, u, ·)`, and `F_N`
implies `MeasurabilityAssump f ℓ₀ F_N`. -/
theorem measurabilityAssump_of_continuous {X U Θ : Type*}
    [TopologicalSpace X] [TopologicalSpace Θ]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ]
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ}
    (hf : ∀ u : U, Continuous (fun p : X × Θ ↦ f p.1 u p.2))
    (hℓ₀ : ∀ u : U, Continuous (fun p : X × Θ ↦ ℓ₀ p.1 u p.2))
    (hF : Continuous (fun p : X × Θ ↦ F_N p.1 p.2)) :
    MeasurabilityAssump f ℓ₀ F_N :=
  ⟨fun u ↦ (hf u).measurable, fun u ↦ (hℓ₀ u).measurable, hF.measurable⟩

/-- **Remark (`main.tex:474-476`)**: under Borel $\sigma$-algebras on $X$ and $\Theta$ with
`SecondCountableTopologyEither X Θ`, `AdditionalContinuityAssump` implies `MeasurabilityAssump`. -/
theorem measurabilityAssump_of_additionalContinuityAssump {X U Θ : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Θ]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ]
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (h : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) :
    MeasurabilityAssump f ℓ₀ F_N := by
  obtain ⟨-, hf, hℓ₀, hF⟩ := h
  refine measurabilityAssump_of_continuous ?_ ?_ hF
  · intro u
    exact hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · intro u
    exact hℓ₀.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- **Remark (`main.tex:474-476`, $\sigma$-compact metric variant)**: when $X$ is a
$\sigma$-compact pseudo-metric space (in particular, any $\sigma$-compact metric space),
`AdditionalContinuityAssump` implies `MeasurabilityAssump` for any Borel space $\Theta$. -/
theorem measurabilityAssump_of_additionalContinuityAssump_sigmaCompact {X U Θ : Type*}
    [PseudoMetricSpace X] [SigmaCompactSpace X]
    [TopologicalSpace U] [TopologicalSpace Θ]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (h : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) :
    MeasurabilityAssump f ℓ₀ F_N :=
  measurabilityAssump_of_additionalContinuityAssump h

end BorelMeasurability

/-! ### Lower Semicontinuity of the Ensemble Average Cost Functional -/

section LowerSemicontinuity

private lemma lowerSemicontinuous_ennreal_ofReal_comp {U : Type*} [TopologicalSpace U]
    {g : U → ℝ} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun v : U ↦ ENNReal.ofReal (g v)) := by
  intro v y hy
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < g v := by
    have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (g v) := by
      simpa only [ENNReal.ofReal_toReal hy_ne_top] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp h1
  filter_upwards [hg v y.toReal hy_lt] with w hw
  have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (g w) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hw
  simpa only [ENNReal.ofReal_toReal hy_ne_top] using h1

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [zero_add] using ha0.add hs0

private lemma lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le {Θ : Type*}
    [MeasurableSpace Θ] (μ : ProbabilityMeasure Θ) {g₁ g₂ : Θ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg₂ : ∀ θ, 0 ≤ g₂ θ) (hdiff : ∀ θ, |g₁ θ - g₂ θ| ≤ ε) :
    (∫⁻ θ, ENNReal.ofReal (g₁ θ) ∂(μ : Measure Θ)) ≤
      (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) + ENNReal.ofReal ε := by
  have hpoint : ∀ θ : Θ, ENNReal.ofReal (g₁ θ) ≤ ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε := by
    intro θ
    have hsub : g₁ θ - g₂ θ ≤ ε := (le_abs_self (g₁ θ - g₂ θ)).trans (hdiff θ)
    have h1 : g₁ θ ≤ g₂ θ + ε := by linarith
    calc
      ENNReal.ofReal (g₁ θ) ≤ ENNReal.ofReal (g₂ θ + ε) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε := ENNReal.ofReal_add (hg₂ θ) hε
  calc
    (∫⁻ θ, ENNReal.ofReal (g₁ θ) ∂(μ : Measure Θ))
        ≤ ∫⁻ θ, (ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε) ∂(μ : Measure Θ) :=
          lintegral_mono hpoint
    _ = (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) +
          ∫⁻ _ : Θ, ENNReal.ofReal ε ∂(μ : Measure Θ) :=
          lintegral_add_right _ measurable_const
    _ = (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) + ENNReal.ofReal ε := by
          rw [lintegral_const, measure_univ, mul_one]

private lemma tendsto_isClassK_of_tendsto_zero {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k ↦ α (d k)) atTop (𝓝 0) := by
  have hwithin : Tendsto d atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd (Eventually.of_forall hd0)
  have hcont : Tendsto (fun k ↦ α (d k)) atTop (𝓝 (α 0)) :=
    (hα.1 0 le_rfl).tendsto.comp hwithin
  simpa only [hα.map_zero] using hcont

private lemma le_liminf_of_le_add_tendsto_zero {a : ℝ≥0∞} {b c : ℕ → ℝ≥0∞}
    (hbc : ∀ k, a ≤ b k + c k) (hc : Tendsto c atTop (𝓝 0)) :
    a ≤ liminf b atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hev_c : ∀ᶠ k in atTop, c k ≤ (ε : ℝ≥0∞) :=
    hc.eventually (Iic_mem_nhds (ENNReal.coe_pos.mpr hε))
  have hev_le : ∀ᶠ k in atTop, a ≤ b k + (ε : ℝ≥0∞) := by
    filter_upwards [hev_c] with k hk
    exact (hbc k).trans (add_le_add_right hk (b k))
  have hlim : a ≤ liminf (fun k ↦ b k + (ε : ℝ≥0∞)) atTop :=
    le_liminf_of_le (by isBoundedDefault) hev_le
  have hmono : Monotone (fun x : ℝ≥0∞ ↦ x + (ε : ℝ≥0∞)) :=
    fun _ _ h ↦ add_le_add_left h _
  have hadd : liminf (fun k ↦ b k + (ε : ℝ≥0∞)) atTop = liminf b atTop + (ε : ℝ≥0∞) :=
    (hmono.map_liminf_of_continuousAt b (continuous_id.add continuous_const).continuousAt).symm
  rwa [hadd] at hlim

private lemma sum_liminf_ennreal_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, liminf (f i) atTop) ≤ liminf (fun k ↦ ∑ i ∈ s, f i k) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (ENNReal.le_liminf_add (f a) fun k ↦ ∑ i ∈ s, f i k)

/-- **Lemma 3 (`\label{lem:dteoc:lscOfCostFunctional}`, `main.tex:351-355`)**: under Assumptions 1–3
and measurability of $\bar{x}_0$, the ensemble average cost functional
`u ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ` is lower semicontinuous with respect to the product
topology on `Fin N → U`. -/
theorem lowerSemicontinuous_avgCost {X U Θ : Type*} [MetricSpace X] [MetricSpace U]
    [MeasurableSpace X] [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ) (μ : ProbabilityMeasure Θ) :
    LowerSemicontinuous (fun u : Fin N → U ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ) := by
  rw [lowerSemicontinuous_iff_seq]
  intro u_seq uStar hu
  have hu_coord : ∀ m : Fin N, Tendsto (fun k ↦ u_seq k m) atTop (𝓝 (uStar m)) :=
    fun m ↦ ((continuous_apply m).tendsto uStar).comp hu
  have hdist_zero : ∀ m : Fin N, Tendsto (fun k ↦ dist (uStar m) (u_seq k m)) atTop (𝓝 0) := by
    intro m
    have h1 := tendsto_iff_dist_tendsto_zero.mp (hu_coord m)
    simpa only [dist_comm] using h1
  -- 1. Terminal cost integral term
  obtain ⟨γ_F, hγF, hbound_F⟩ := terminalCost_dist_le_sum hN hf hℓ
  let ε_F : ℕ → ℝ := fun k ↦ ∑ m : Fin N, γ_F m (dist (uStar m) (u_seq k m))
  have hεF_nonneg : ∀ k, 0 ≤ ε_F k :=
    fun k ↦ Finset.sum_nonneg fun m _ ↦ (hγF m).isClassK.nonneg dist_nonneg
  have hεF_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (ε_F k)) atTop (𝓝 0) := by
    have h0 : Tendsto ε_F atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun m _ ↦
        tendsto_isClassK_of_tendsto_zero (hγF m).isClassK (fun _ ↦ dist_nonneg) (hdist_zero m)
    have hcomp : Tendsto (fun k ↦ ENNReal.ofReal (ε_F k)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa only [ENNReal.ofReal_zero] using hcomp
  have hF_liminf :
      (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) ≤
        liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) atTop :=
    le_liminf_of_le_add_tendsto_zero
      (fun k ↦ lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le μ
        (hεF_nonneg k) (fun θ ↦ hF_nonneg _ θ) (fun θ ↦ hbound_F (xBar₀ θ) θ uStar (u_seq k)))
      hεF_tendsto
  -- 2. Pure-control penalty sum
  have hℓu_lsc : LowerSemicontinuous (fun v : U ↦ ENNReal.ofReal (ℓu v)) :=
    lowerSemicontinuous_ennreal_ofReal_comp hℓ.2.1
  have hℓu_liminf :
      (∑ n : Fin N, ENNReal.ofReal (ℓu (uStar n))) ≤
        liminf (fun k ↦ ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_liminf_ennreal_le Finset.univ _)
    exact (lowerSemicontinuous_iff_seq.mp hℓu_lsc) (fun k ↦ u_seq k n) (uStar n) (hu_coord n)
  -- 3. Stage-cost integral sum
  have hℓ₀_liminf :
      (∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
        (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(μ : Measure Θ)) ≤
        liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
            ∂(μ : Measure Θ)) atTop := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_liminf_ennreal_le Finset.univ _)
    obtain ⟨α_n, hαn, hbound_n⟩ := stageCost_dist_le_sum_of_lt hN hf hℓ n
    let ε_n : ℕ → ℝ := fun k ↦
      ∑ m : Fin (n.1 + 1), α_n m
        (dist (uStar ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩) (u_seq k ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩))
    have hεn_nonneg : ∀ k, 0 ≤ ε_n k :=
      fun k ↦ Finset.sum_nonneg fun m _ ↦ (hαn m).isClassK.nonneg dist_nonneg
    have hεn_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (ε_n k)) atTop (𝓝 0) := by
      have h0 : Tendsto ε_n atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun m _ ↦
          tendsto_isClassK_of_tendsto_zero (hαn m).isClassK (fun _ ↦ dist_nonneg)
            (hdist_zero ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩)
      have hcomp : Tendsto (fun k ↦ ENNReal.ofReal (ε_n k)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa only [ENNReal.ofReal_zero] using hcomp
    exact le_liminf_of_le_add_tendsto_zero
      (fun k ↦ lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le μ
        (hεn_nonneg k) (fun θ ↦ hℓ₀_nonneg _ _ θ) (fun θ ↦ hbound_n (xBar₀ θ) θ uStar (u_seq k)))
      hεn_tendsto
  -- Combine all three terms via superadditivity of `liminf` on `ℝ≥0∞`
  have hdecomp :
      ∀ u : Fin N → U,
        avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ =
          (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
            (∑ n : Fin N, ENNReal.ofReal (ℓu (u n))) +
            ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ) :=
    fun u ↦ avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump
      hN hm hx₀ hℓ₀_nonneg hℓu_nonneg hF_nonneg u μ
  simp only [Function.comp_def, hdecomp]
  calc
    (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
        (∑ n : Fin N, ENNReal.ofReal (ℓu (uStar n))) +
        ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(μ : Measure Θ)
      ≤ (liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) atTop +
          liminf (fun k ↦ ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop) +
          liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ : Measure Θ)) atTop :=
        add_le_add (add_le_add hF_liminf hℓu_liminf) hℓ₀_liminf
    _ ≤ liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
            ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop +
          liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ : Measure Θ)) atTop :=
        add_le_add_left (ENNReal.le_liminf_add _ _) _
    _ ≤ liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
            (∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) +
            ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
                ∂(μ : Measure Θ)) atTop :=
        ENNReal.le_liminf_add _ _

end LowerSemicontinuity

/-! ### Coercivity Criteria and Coercivity of the Average Cost Functional -/

section Coercivity

/-- **Example (`main.tex:412-414`)**: when `ℓ₀` and `ℓu` are nonnegative and `ℓu` is coercive,
`StageCostCoercivityAssump ℓ₀ ℓu` holds with lower bound `r = ℓu`. -/
theorem stageCostCoercivityAssump_of_isCoerciveFunctional {X U Θ : Type*} [TopologicalSpace U]
    {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ}
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hcoerc : TauCeti.IsCoerciveFunctional (fun u ↦ ENNReal.ofReal (ℓu u))) :
    StageCostCoercivityAssump ℓ₀ ℓu :=
  ⟨ℓu, hℓu_nonneg, hcoerc, fun x u θ ↦ le_add_of_nonneg_right (hℓ₀_nonneg x u θ)⟩

/-- **Example (`main.tex:415-416`)**: on a proper metric space `(U, d_U)`, a control cost
`ℓu u = lam * dist u v₀ ^ q` (`0 < lam`, `0 < q`) together with nonnegative `ℓ₀` satisfies
`StageCostCoercivityAssump ℓ₀ ℓu`. -/
theorem stageCostCoercivityAssump_of_dist_rpow {X U Θ : Type*} [PseudoMetricSpace U]
    [ProperSpace U] (v₀ : U) {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q)
    {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ}
    (hℓu : ∀ u, ℓu u = lam * dist u v₀ ^ q) (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) :
    StageCostCoercivityAssump ℓ₀ ℓu := by
  refine stageCostCoercivityAssump_of_isCoerciveFunctional hℓ₀_nonneg ?_ ?_
  · intro u
    rw [hℓu]
    exact mul_nonneg hlam.le (Real.rpow_nonneg dist_nonneg q)
  · have h := isCoerciveFunctional_ofReal_mul_dist_rpow v₀ hlam hq
    simpa only [← hℓu] using h

/-- **Example (`main.tex:417-418`, `PiLp` / `ℝ^d` specialization)**: on
`U = PiLp p (fun _ : Fin d ↦ ℝ)` (`[Fact (1 ≤ p)]`), `ℓu v = lam * ‖v‖ ^ q` (`0 < lam`, `0 < q`)
together with nonnegative `ℓ₀` satisfies `StageCostCoercivityAssump ℓ₀ ℓu`. -/
theorem stageCostCoercivityAssump_of_piLp_norm_rpow {X Θ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (d : ℕ) {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q)
    {ℓ₀ : X → PiLp p (fun _ : Fin d ↦ ℝ) → Θ → ℝ}
    {ℓu : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ}
    (hℓu : ∀ v, ℓu v = lam * ‖v‖ ^ q) (hℓ₀_nonneg : ∀ x v θ, 0 ≤ ℓ₀ x v θ) :
    StageCostCoercivityAssump ℓ₀ ℓu := by
  simpa only [dist_zero_right] using
    stageCostCoercivityAssump_of_dist_rpow (0 : PiLp p (fun _ : Fin d ↦ ℝ)) hlam hq
      (by simpa only [dist_zero_right] using hℓu) hℓ₀_nonneg

/-- **Example (`main.tex:417-418`, coordinate `p`-power formula for all `0 < p`)**: on
`U = Fin d → ℝ`, `ℓu v = lam * ((∑ i : Fin d, |v i| ^ p) ^ (1 / p)) ^ q`
(`0 < lam`, `0 < q`, `0 < p`) together with nonnegative `ℓ₀` satisfies
`StageCostCoercivityAssump ℓ₀ ℓu`. -/
theorem stageCostCoercivityAssump_of_lpSum_rpow {X Θ : Type*} (d : ℕ) {lam q p : ℝ}
    (hlam : 0 < lam) (hq : 0 < q) (hp : 0 < p)
    {ℓ₀ : X → (Fin d → ℝ) → Θ → ℝ} {ℓu : (Fin d → ℝ) → ℝ}
    (hℓu : ∀ v, ℓu v = lam * ((∑ i : Fin d, |v i| ^ p) ^ (1 / p)) ^ q)
    (hℓ₀_nonneg : ∀ x v θ, 0 ≤ ℓ₀ x v θ) :
    StageCostCoercivityAssump ℓ₀ ℓu := by
  refine stageCostCoercivityAssump_of_isCoerciveFunctional hℓ₀_nonneg ?_ ?_
  · intro v
    rw [hℓu]
    refine mul_nonneg hlam.le (Real.rpow_nonneg (Real.rpow_nonneg ?_ _) _)
    exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  · have h := isCoerciveFunctional_ofReal_mul_lpSum_rpow d hlam hq hp
    simpa only [← hℓu] using h

/-- Finite-horizon sum coercivity (`main.tex:426`): if `g : U → ℝ≥0∞` is coercive, then
`u ↦ ∑ n : Fin N, g (u n)` is coercive with respect to the product topology on `Fin N → U`. -/
theorem isCoerciveFunctional_sum_of_isCoerciveFunctional {U : Type*} [TopologicalSpace U]
    {N : ℕ} {g : U → ℝ≥0∞} (hg : TauCeti.IsCoerciveFunctional g) :
    TauCeti.IsCoerciveFunctional (fun u : Fin N → U ↦ ∑ n : Fin N, g (u n)) := by
  rw [TauCeti.isCoerciveFunctional_iff] at hg ⊢
  intro t ht
  let K : Set (Fin N → U) := Set.pi univ fun _ : Fin N ↦ closure {v : U | g v ≤ t}
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ hg t ht
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_closure
  have hsub : {u : Fin N → U | ∑ n : Fin N, g (u n) ≤ t} ⊆ K := by
    intro u hu n _
    refine subset_closure ?_
    have hle : g (u n) ≤ ∑ m : Fin N, g (u m) :=
      Finset.single_le_sum (f := fun m : Fin N ↦ g (u m)) (fun _ _ ↦ zero_le) (Finset.mem_univ n)
    exact hle.trans hu
  exact hK_compact.of_isClosed_subset isClosed_closure (hK_closed.closure_subset_iff.mpr hsub)

/-- Lower bound of `avgCost` by the sum of stage lower bounds
`∑ n : Fin N, ENNReal.ofReal (r (u n))` (`main.tex:428-433`). -/
theorem sum_le_avgCost {X U Θ : Type*} [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {r : U → ℝ} (hr_nonneg : ∀ u, 0 ≤ r u) (hr_le : ∀ x u θ, r u ≤ ℓu u + ℓ₀ x u θ)
    (xBar₀ : Θ → X) (u : Fin N → U) (μ : ProbabilityMeasure Θ) :
    (∑ n : Fin N, ENNReal.ofReal (r (u n))) ≤ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ := by
  have hpoint :
      ∀ θ : Θ,
        (∑ n : Fin N, ENNReal.ofReal (r (u n))) ≤
          ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) := by
    intro θ
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hr_nonneg (u n)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [totalCost_def]
    calc
      ∑ n : Fin N, r (u n)
          ≤ ∑ n : Fin N, (ℓu (u n) + ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) :=
            Finset.sum_le_sum fun n _ ↦ hr_le _ _ _
      _ ≤ (∑ n : Fin N, (ℓu (u n) + ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)) +
            F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ :=
            le_add_of_nonneg_right (hF_nonneg _ _)
  calc
    (∑ n : Fin N, ENNReal.ofReal (r (u n)))
        = ∫⁻ _ : Θ, (∑ n : Fin N, ENNReal.ofReal (r (u n))) ∂(μ : Measure Θ) := by
          simp [lintegral_const, measure_univ]
    _ ≤ ∫⁻ θ, ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) ∂(μ : Measure Θ) :=
          lintegral_mono hpoint
    _ = avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ := rfl

/-- **Lemma 4 (`\label{lem:dteoc:coercivityOfCostFunctional}`, `main.tex:420-423`)**: under
Assumption 4 (`StageCostCoercivityAssump ℓ₀ ℓu`) and nonnegativity of `F_N`, the ensemble average
cost functional `u ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ` is coercive on `Fin N → U`. -/
theorem coercive_avgCost {X U Θ : Type*} [TopologicalSpace U] [MeasurableSpace Θ]
    {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hcoerc : StageCostCoercivityAssump ℓ₀ ℓu) (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    (xBar₀ : Θ → X) (μ : ProbabilityMeasure Θ) :
    TauCeti.IsCoerciveFunctional (fun u : Fin N → U ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ) := by
  obtain ⟨r, hr_nonneg, hr_coerc, hr_le⟩ := hcoerc
  exact isCoerciveFunctional_of_le
    (isCoerciveFunctional_sum_of_isCoerciveFunctional (N := N) hr_coerc)
    (fun u ↦ sum_le_avgCost hN hF_nonneg hr_nonneg hr_le xBar₀ u μ)

end Coercivity

/-! ### Existence of Minimisers for the Ensemble Optimal Control Problem -/

section Existence

private lemma lowerSemicontinuous_coe_ennreal_comp {Z : Type*} [TopologicalSpace Z]
    {g : Z → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun z : Z ↦ (g z : EReal)) := by
  intro z y hy
  rcases lt_or_ge y 0 with hy_neg | hy_nonneg
  · exact Eventually.of_forall fun w ↦ hy_neg.trans_le (EReal.coe_ennreal_nonneg _)
  · have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy
    have hy_lt : y.toENNReal < g z := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hy_nonneg]
      exact hy
    filter_upwards [hg z y.toENNReal hy_lt] with w hw
    calc
      y = (y.toENNReal : EReal) := (EReal.coe_toENNReal hy_nonneg).symm
      _ < (g w : EReal) := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hw

/-- **Theorem 1 (`\label{thm:dteoc:existenceOfMinimisers}`, `main.tex:438-444`)**: under
Assumptions 1–4, nonemptiness of `U`, measurable `xBar₀`, and nonnegativity of `ℓ₀`, `ℓu`, `F_N`,
there exists an optimal control sequence `uStar : Fin N → U` attaining `valueFunc`. -/
theorem exists_minimizer_avgCost {X U Θ : Type*} [MetricSpace X] [MetricSpace U] [Nonempty U]
    [MeasurableSpace X] [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hm : MeasurabilityAssump f ℓ₀ F_N) (hcoerc : StageCostCoercivityAssump ℓ₀ ℓu)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ) (μ : ProbabilityMeasure Θ) :
    ∃ uStar : Fin N → U,
      avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ = valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ∧
        ∀ u : Fin N → U,
          avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ ≤ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ := by
  let J : (Fin N → U) → ℝ≥0∞ := fun u ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ
  have hJ_lsc : LowerSemicontinuous J :=
    lowerSemicontinuous_avgCost hN hf hℓ hm hx₀ hℓ₀_nonneg hℓu_nonneg hF_nonneg μ
  have hJ_coerc : TauCeti.IsCoerciveFunctional J :=
    coercive_avgCost hN hcoerc hF_nonneg xBar₀ μ
  have hGamma :
      TauCeti.TendstoGamma (fun _ : ℕ ↦ fun u ↦ (J u : EReal)) (fun u ↦ (J u : EReal)) :=
    (lowerSemicontinuous_coe_ennreal_comp hJ_lsc).tendstoGamma_const
  have hEqui : TauCeti.Equicoercive (fun _ : ℕ ↦ fun u ↦ (J u : EReal)) := by
    rw [TauCeti.equicoercive_coe_ennreal_iff_nnreal]
    intro t
    exact ⟨closure {u | J u ≤ (t : ℝ≥0∞)},
      TauCeti.isCoerciveFunctional_iff_nnreal.mp hJ_coerc t,
      fun _ _ hu ↦ subset_closure hu⟩
  obtain ⟨uStar, huStar⟩ := hGamma.exists_isMinOn hEqui
  have hmin : ∀ u : Fin N → U, J uStar ≤ J u := fun u ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mp (huStar (mem_univ u))
  refine ⟨uStar, ?_, hmin⟩
  rw [valueFunc_def]
  exact le_antisymm (le_iInf hmin) (iInf_le J uStar)

end Existence

end Papers.arxiv_2511_04230
