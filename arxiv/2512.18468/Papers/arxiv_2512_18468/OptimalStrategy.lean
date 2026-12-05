module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_18468.Defs

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.ConstantSpeed

/-!
# Existence and Maximal-Speed Structure of Optimal Cop Strategies on Metric Graphs

This module formalizes the existence and structural properties of time-optimal cop strategies in
the continuous-time zero-visibility cop–robber pursuit–evasion game on metric graphs introduced by
Daniel Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 5):

1. **Positive winning times, infimal winning time, and optimal strategies**:
   `posWinningTimes` ($\mathcal{T} = \{T > 0 \mid \text{winning}\}$),
   `optimalTime` ($T_0 = \inf \mathcal{T}$), `IsOptimalTime`, and
   `IsOptimalStrategy`, together with order characterizations and agreement between
   `winningTimes` and `posWinningTimes` on nontrivial graphs.
2. **Existence of optimal cop strategies on compact metric graphs**: via the Arzelà–Ascoli
   compactness theorem on bounded continuous functions $[0, T_0] \to G.\mathrm{Point}$, every
   winning speed $s$ on a connected compact metric graph attains its infimal winning time $T_0$,
   so `winningTimes G s = Set.Ici (optimalTime G s)` (and `posWinningTimes G s = Set.Ici T_0`
   with $T_0 > 0$ when `G.Point` is nontrivial).
3. **Strict pre-horizon capture on the unit circle**: on `cycleGraph 1 zero_lt_one` at speed
   $s = 2$, the optimal winning time is $T_0 = 1$, yet the constant-velocity wrap-around strategy
   captures every admissible robber trajectory at some time $t \in [0, 1)$ strictly before $T_0$.
4. **Total variation and maximal-speed theorem**: `totalVariation`, its upper bound
   $V_f \le s T$ along cop strategies, its exact expression as the supremum over strictly
   increasing endpoint-pinned partitions $0 = t_0 < t_1 < \dots < t_n = T$, and the theorem that
   every optimal cop strategy on a metric graph with positive infimal edge length moves at constant
   maximal speed throughout $[0, T_0]$ ($V_f = s T_0$ and `HasConstantSpeedOnWith`).
5. **Zero total time at each point**: along any optimal strategy with positive speed (in
   particular, along every optimal strategy on a nontrivial graph with positive infimal edge
   length), the set of times spent at any fixed point $x \in G.\mathrm{Point}$ has Lebesgue
   measure zero.

## Main declarations

- `posWinningTimes`, `optimalTime`, `IsOptimalTime`, `IsOptimalStrategy`: optimal winning time
  and optimal cop strategy predicates.
- `isWinningTime_optimalTime`, `isOptimalTime_optimalTime`, `exists_isOptimalStrategy`,
  `winningTimes_eq_Ici`, `optimalTime_pos_of_nontrivial`, `posWinningTimes_eq_Ici`: attainment of
  the optimal winning time and closedness of the ray $[T_0, \infty)$ of winning times.
- `optimalTime_two_cycleGraph_one`, `exists_isOptimalStrategy_strict_capture_cycleGraph`:
  unit-circle optimal strategy at speed $2$ with optimal horizon $1$ and strict pre-horizon
  capture $t < 1$.
- `totalVariation`, `totalVariation_le_mul_of_isCopStrategy`,
  `totalVariation_eq_sSup_strictMono_partitions`, `totalVariation_eq_mul_of_isOptimalStrategy`,
  `hasConstantSpeedOnWith_of_isOptimalStrategy`: total variation and constant maximal speed along
  optimal cop strategies.
- `volume_preimage_singleton_eq_zero_of_totalVariation_eq_mul`,
  `volume_preimage_singleton_eq_zero_of_isOptimalStrategy`,
  `volume_preimage_singleton_eq_zero_of_isOptimalStrategy_nontrivial`: zero Lebesgue time spent at
  each point of the metric graph.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2 and Section 5 (proof):
  `posWinningTimes`, `optimalTime`, `IsOptimalTime`, `IsOptimalStrategy`,
  `isWinningTime_optimalTime`, `isOptimalTime_optimalTime`, `exists_isOptimalStrategy`,
  `winningTimes_eq_Ici`, `optimalTime_pos_of_nontrivial`, `posWinningTimes_eq_Ici`.
- `arXiv:2512.18468v1`, Section 2 (remark following `\label{optimal-strategy-exists}`):
  `optimalTime_two_cycleGraph_one`, `exists_isOptimalStrategy_strict_capture_cycleGraph`.
- `arXiv:2512.18468v1`, Section 2 and Section 5 (proof):
  `totalVariation`, `totalVariation_le_mul_of_isCopStrategy`,
  `totalVariation_eq_sSup_strictMono_partitions`, `totalVariation_eq_mul_of_isOptimalStrategy`,
  `hasConstantSpeedOnWith_of_isOptimalStrategy`.
- `arXiv:2512.18468v1`, Section 2 (remark following `\label{max-speed}`):
  `volume_preimage_singleton_eq_zero_of_totalVariation_eq_mul`,
  `volume_preimage_singleton_eq_zero_of_isOptimalStrategy`,
  `volume_preimage_singleton_eq_zero_of_isOptimalStrategy_nontrivial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468 BoundedContinuousFunction

/-! ### 1. Positive Winning Times, Infimal Winning Time, and Optimal Strategies -/

section OptimalDefs
variable {V BEdge Ray : Type*}

/-- Set $\mathcal{T}$ of strictly positive winning time horizons $T > 0$ for cop speed `s` on `G`.
-/
def posWinningTimes (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) : Set ℝ :=
  {T : ℝ | 0 < T ∧ IsWinningTime G s T}

lemma posWinningTimes_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) :
    posWinningTimes G s = {T : ℝ | 0 < T ∧ IsWinningTime G s T} := rfl

@[simp, grind =] lemma mem_posWinningTimes_iff {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {s T : ℝ} :
    T ∈ posWinningTimes G s ↔ 0 < T ∧ IsWinningTime G s T := Iff.rfl

/-- Every positive winning time belongs to `winningTimes G s`. -/
theorem posWinningTimes_subset_winningTimes (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s : ℝ) : posWinningTimes G s ⊆ winningTimes G s :=
  fun _ hT ↦ hT.2

/-- On a metric graph with at least two distinct points, every winning time is strictly positive, so
`posWinningTimes G s` coincides with `winningTimes G s`. -/
theorem posWinningTimes_eq_winningTimes (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    [Nontrivial G.Point] (s : ℝ) : posWinningTimes G s = winningTimes G s :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.time_pos_of_nontrivial, h⟩⟩

/-- Infimal winning time horizon $T_0 = \inf \mathcal{T}$ for cop speed `s` on `G` (taking the
default value `0` when `winningTimes G s` is empty). -/
noncomputable def optimalTime (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) : ℝ :=
  sInf (winningTimes G s)

lemma optimalTime_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) :
    optimalTime G s = sInf (winningTimes G s) := rfl

/-- The infimal winning time `optimalTime G s` is always nonnegative. -/
theorem optimalTime_nonneg (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) :
    0 ≤ optimalTime G s := by
  rw [optimalTime_def]
  exact Real.sInf_nonneg fun _ hT ↦ hT.time_nonneg

/-- On any nontrivial metric graph, `optimalTime G s` equals `sInf (posWinningTimes G s)`. -/
theorem optimalTime_eq_sInf_posWinningTimes (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    [Nontrivial G.Point] (s : ℝ) : optimalTime G s = sInf (posWinningTimes G s) := by
  rw [optimalTime_def, posWinningTimes_eq_winningTimes]

section OptimalTimeAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

private lemma bddBelow_winningTimes (s : ℝ) : BddBelow (winningTimes G s) :=
  ⟨0, fun _ hT ↦ hT.time_nonneg⟩

/-- `optimalTime G s` is a lower bound for every winning time horizon `T` at speed `s`. -/
theorem optimalTime_le_of_isWinningTime {s T : ℝ} (hT : IsWinningTime G s T) :
    optimalTime G s ≤ T :=
  csInf_le (bddBelow_winningTimes s) hT

/-- Galois characterization of lower bounds on `optimalTime G s` when `s` is a winning speed. -/
theorem le_optimalTime_iff {s t : ℝ} (hs : HasWinningSpeed G s) :
    t ≤ optimalTime G s ↔ ∀ T, IsWinningTime G s T → t ≤ T := by
  obtain ⟨T_w, hT_w⟩ := hasWinningSpeed_iff.mp hs
  exact le_csInf_iff (bddBelow_winningTimes s) ⟨T_w, hT_w⟩

end OptimalTimeAPI

/-- Time `T₀` is the optimal winning time at speed `s` on `G` if `T₀` is the least element of
`winningTimes G s`. -/
def IsOptimalTime (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s T₀ : ℝ) : Prop :=
  IsLeast (winningTimes G s) T₀

lemma isOptimalTime_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s T₀ : ℝ) :
    IsOptimalTime G s T₀ = IsLeast (winningTimes G s) T₀ := rfl

@[grind =] lemma isOptimalTime_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T₀ : ℝ} :
    IsOptimalTime G s T₀ ↔ IsWinningTime G s T₀ ∧ ∀ T, IsWinningTime G s T → T₀ ≤ T :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hT ↦ h₂ hT⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hT ↦ h₂ _ hT⟩⟩

/-- A cop trajectory `f` is an optimal strategy of speed `s` and horizon `T₀` on `G` if `f` is a
winning strategy on `[0, T₀]` and no smaller horizon `T < T₀` is winning at speed `s`. -/
def IsOptimalStrategy (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T₀ : ℝ) (f : ℝ → G.Point) : Prop :=
  IsWinningStrategy G s T₀ f ∧ ∀ T, IsWinningTime G s T → T₀ ≤ T

lemma isOptimalStrategy_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T₀ : ℝ) (f : ℝ → G.Point) :
    IsOptimalStrategy G s T₀ f =
      (IsWinningStrategy G s T₀ f ∧ ∀ T, IsWinningTime G s T → T₀ ≤ T) := rfl

@[grind =] lemma isOptimalStrategy_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T₀ : ℝ} {f : ℝ → G.Point} :
    IsOptimalStrategy G s T₀ f ↔
      IsWinningStrategy G s T₀ f ∧ ∀ T, IsWinningTime G s T → T₀ ≤ T := Iff.rfl

section OptimalStrategyAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {s T₀ : ℝ} {f : ℝ → G.Point}

/-- Every optimal time is a winning time. -/
theorem IsOptimalTime.isWinningTime (h : IsOptimalTime G s T₀) : IsWinningTime G s T₀ := h.1

/-- An optimal time is less than or equal to every winning time at the same speed. -/
theorem IsOptimalTime.le_of_isWinningTime (h : IsOptimalTime G s T₀) {T : ℝ}
    (hT : IsWinningTime G s T) : T₀ ≤ T := h.2 hT

/-- Every optimal time equals `optimalTime G s`. -/
theorem IsOptimalTime.eq_optimalTime (h : IsOptimalTime G s T₀) : T₀ = optimalTime G s :=
  le_antisymm (le_csInf ⟨T₀, h.1⟩ fun _ hT ↦ h.2 hT) (optimalTime_le_of_isWinningTime h.1)

/-- Characterization of `IsOptimalTime G s T₀` as winning at `T₀ = optimalTime G s`. -/
theorem isOptimalTime_iff_eq_optimalTime :
    IsOptimalTime G s T₀ ↔ IsWinningTime G s T₀ ∧ T₀ = optimalTime G s :=
  ⟨fun h ↦ ⟨h.isWinningTime, h.eq_optimalTime⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hT ↦ h₂ ▸ optimalTime_le_of_isWinningTime hT⟩⟩

/-- Underlying winning strategy of an optimal cop strategy. -/
theorem IsOptimalStrategy.isWinningStrategy (hf : IsOptimalStrategy G s T₀ f) :
    IsWinningStrategy G s T₀ f := hf.1

/-- Underlying cop strategy of an optimal cop strategy. -/
theorem IsOptimalStrategy.isCopStrategy (hf : IsOptimalStrategy G s T₀ f) :
    IsCopStrategy G s T₀ f := hf.1.isCopStrategy

/-- Minimality bound of an optimal cop strategy against any winning time horizon. -/
theorem IsOptimalStrategy.le_of_isWinningTime (hf : IsOptimalStrategy G s T₀ f) {T : ℝ}
    (hT : IsWinningTime G s T) : T₀ ≤ T := hf.2 T hT

/-- The time horizon of an optimal cop strategy is an optimal winning time. -/
theorem IsOptimalStrategy.isOptimalTime (hf : IsOptimalStrategy G s T₀ f) :
    IsOptimalTime G s T₀ :=
  isOptimalTime_iff.mpr ⟨isWinningTime_iff.mpr ⟨f, hf.1⟩, hf.2⟩

/-- The time horizon of an optimal cop strategy equals `optimalTime G s`. -/
theorem IsOptimalStrategy.eq_optimalTime (hf : IsOptimalStrategy G s T₀ f) :
    T₀ = optimalTime G s :=
  hf.isOptimalTime.eq_optimalTime

/-- Characterization of `IsOptimalStrategy G s T₀ f` as a winning strategy at horizon
`T₀ = optimalTime G s`. -/
theorem isOptimalStrategy_iff_eq_optimalTime :
    IsOptimalStrategy G s T₀ f ↔ IsWinningStrategy G s T₀ f ∧ T₀ = optimalTime G s :=
  ⟨fun hf ↦ ⟨hf.1, hf.eq_optimalTime⟩,
   fun ⟨hf₁, hf₂⟩ ↦ ⟨hf₁, fun _ hT ↦ hf₂ ▸ optimalTime_le_of_isWinningTime hT⟩⟩

end OptimalStrategyAPI
end OptimalDefs

/-! ### 2. Existence of Optimal Cop Strategies on Compact Metric Graphs -/

section Existence
variable {V BEdge Ray : Type*}

/-- On a connected, combinatorially compact metric graph, for every winning speed `s`, the infimal
winning time `optimalTime G s` is itself a winning time. -/
theorem isWinningTime_optimalTime (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] {s : ℝ} (hs : HasWinningSpeed G s) :
    IsWinningTime G s (optimalTime G s) := by
  obtain ⟨T₀, hT₀_eq⟩ : ∃ T₀ : ℝ, T₀ = optimalTime G s := ⟨optimalTime G s, rfl⟩
  rw [← hT₀_eq]
  have hs_nonneg : 0 ≤ s := hs.nonneg
  have hT₀ : 0 ≤ T₀ := hT₀_eq ▸ optimalTime_nonneg G s
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℕ → ℝ, ∀ n : ℕ, ε n = 1 / ((n : ℝ) + 1) := ⟨_, fun _ ↦ rfl⟩
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by rw [hε_def]; positivity
  have hε_le_one : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
    rw [hε_def]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨T_w, hT_w⟩ := hasWinningSpeed_iff.mp hs
  have hne : (winningTimes G s).Nonempty := ⟨T_w, hT_w⟩
  have hwin_seq : ∀ n : ℕ, IsWinningTime G s (T₀ + ε n) := fun n ↦ by
    have hlt₀ : optimalTime G s < T₀ + ε n := hT₀_eq ▸ lt_add_of_pos_right T₀ (hε_pos n)
    obtain ⟨T', hT', hlt⟩ := exists_lt_of_csInf_lt hne hlt₀
    exact hT'.mono_time hlt.le
  choose f_seq hf_seq using fun n ↦ isWinningTime_iff.mp (hwin_seq n)
  let I := Set.Icc (0 : ℝ) T₀
  let A : Set (I →ᵇ G.Point) :=
    {h : I →ᵇ G.Point | ∀ x y : I, dist (h x) (h y) ≤ s * dist x y}
  have hA_closed : IsClosed A := by
    have hA_eq : A = ⋂ (x : I) (y : I), {h : I →ᵇ G.Point | dist (h x) (h y) ≤ s * dist x y} := by
      ext h
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
    have heval : ∀ x : I, Continuous (fun h : I →ᵇ G.Point ↦ h x) := fun x ↦
      Metric.continuous_iff.mpr fun _ ε hε ↦
        ⟨ε, hε, fun _ hh' ↦ (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hh'⟩
    rw [hA_eq]
    exact isClosed_iInter fun x ↦
      isClosed_iInter fun y ↦ isClosed_le ((heval x).dist (heval y)) continuous_const
  have hA_equi : Equicontinuous ((↑) : A → I → G.Point) :=
    Metric.equicontinuous_of_continuity_modulus (fun d ↦ s * d)
      (by
        have hc : Continuous (fun d : ℝ ↦ s * d) := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto) _
      (fun x y f ↦ f.2 x y)
  have hA_comp : IsCompact A := BoundedContinuousFunction.arzela_ascoli₁ A hA_closed hA_equi
  obtain ⟨F, hF_apply⟩ : ∃ F : ℕ → I →ᵇ G.Point, ∀ (n : ℕ) (x : I), F n x = f_seq n x.1 :=
    ⟨fun n ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun x : I ↦ f_seq n x.1,
       (hf_seq n).isCopStrategy.continuousOn.comp_continuous continuous_subtype_val fun x ↦
         ⟨x.2.1, x.2.2.trans (lt_add_of_pos_right T₀ (hε_pos n)).le⟩⟩,
     fun _ _ ↦ rfl⟩
  have hF_mem : ∀ n : ℕ, F n ∈ A := fun n x y ↦ by
    rw [hF_apply, hF_apply]
    have hx : x.1 ∈ Set.Icc 0 (T₀ + ε n) :=
      ⟨x.2.1, x.2.2.trans (lt_add_of_pos_right T₀ (hε_pos n)).le⟩
    have hy : y.1 ∈ Set.Icc 0 (T₀ + ε n) :=
      ⟨y.2.1, y.2.2.trans (lt_add_of_pos_right T₀ (hε_pos n)).le⟩
    simpa only [Subtype.dist_eq, Real.dist_eq] using (hf_seq n).isCopStrategy.dist_le hx hy
  obtain ⟨f₀, hf₀_mem, φ, hφ_mono, hφ_lim⟩ := hA_comp.isSeqCompact hF_mem
  rw [isWinningTime_iff_subtype]
  refine ⟨hs_nonneg, hT₀, f₀, ?_, fun g₀ hg₀ ↦ ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.coe_toNNReal s hs_nonneg] using hf₀_mem x y
  · obtain ⟨g, hg_def⟩ : ∃ g : ℝ → G.Point, ∀ t, g t = g₀ (Set.projIcc 0 T₀ hT₀ t) :=
      ⟨g₀ ∘ Set.projIcc 0 T₀ hT₀, fun _ ↦ rfl⟩
    have hg_lip : LipschitzWith 1 g := by
      have hg_eq : g = g₀ ∘ Set.projIcc 0 T₀ hT₀ := funext hg_def
      rw [hg_eq]
      simpa using hg₀.comp (LipschitzWith.projIcc hT₀)
    have hcap_n : ∀ n : ℕ, ∃ t ∈ Set.Icc 0 (T₀ + ε (φ n)), f_seq (φ n) t = g t := fun n ↦
      captures_iff.mp ((hf_seq (φ n)).captures
        (isRobberStrategy_iff.mpr ⟨by linarith [hε_pos (φ n)], hg_lip.lipschitzOnWith⟩))
    choose t_seq ht_seq hft_eq using hcap_n
    have ht_bdd : ∀ n : ℕ, t_seq n ∈ Set.Icc (0 : ℝ) (T₀ + 1) := fun n ↦
      ⟨(ht_seq n).1, (ht_seq n).2.trans (add_le_add_right (hε_le_one (φ n)) T₀)⟩
    obtain ⟨t_star, ht_star_bdd, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (T₀ + 1))).isSeqCompact ht_bdd
    have hε_tendsto : Filter.Tendsto (fun k ↦ ε (φ (ψ k))) Filter.atTop (nhds 0) := by
      have hfun : (fun k ↦ ε (φ (ψ k))) = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (φ ∘ ψ) :=
        funext fun k ↦ hε_def (φ (ψ k))
      rw [hfun]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have ht_star_le : t_star ≤ T₀ := by
      have h_upper : Filter.Tendsto (fun k ↦ T₀ + ε (φ (ψ k))) Filter.atTop (nhds (T₀ + 0)) :=
        tendsto_const_nhds.add hε_tendsto
      rw [add_zero] at h_upper
      exact le_of_tendsto_of_tendsto hψ_lim h_upper
        (Filter.Eventually.of_forall fun k ↦ (ht_seq (ψ k)).2)
    have ht_star : t_star ∈ Set.Icc 0 T₀ := ⟨ht_star_bdd.1, ht_star_le⟩
    let τ : I := ⟨t_star, ht_star⟩
    obtain ⟨τ_seq, hτ_seq⟩ :
        ∃ τ_seq : ℕ → I, ∀ k, τ_seq k = Set.projIcc 0 T₀ hT₀ (t_seq (ψ k)) :=
      ⟨fun k ↦ Set.projIcc 0 T₀ hT₀ (t_seq (ψ k)), fun _ ↦ rfl⟩
    have hτ_lim : Filter.Tendsto τ_seq Filter.atTop (nhds τ) := by
      have hproj_eq : Set.projIcc 0 T₀ hT₀ t_star = τ := Set.projIcc_of_mem hT₀ ht_star
      rw [show τ_seq = Set.projIcc 0 T₀ hT₀ ∘ (t_seq ∘ ψ) from funext hτ_seq, ← hproj_eq]
      exact continuous_projIcc.continuousAt.tendsto.comp hψ_lim
    have h_diff_le : ∀ k : ℕ, |(τ_seq k).1 - t_seq (ψ k)| ≤ ε (φ (ψ k)) := fun k ↦ by
      have htk0 : 0 ≤ t_seq (ψ k) := (ht_seq (ψ k)).1
      have htk1 : t_seq (ψ k) ≤ T₀ + ε (φ (ψ k)) := (ht_seq (ψ k)).2
      have hval : (τ_seq k).1 = min T₀ (t_seq (ψ k)) := by
        rw [hτ_seq]
        exact max_eq_right (le_min hT₀ htk0)
      rw [hval]
      rcases le_total T₀ (t_seq (ψ k)) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · rw [min_eq_right hle, sub_self, abs_zero]
        exact (hε_pos _).le
    have h_dist_le : ∀ k : ℕ, dist (f₀ τ) (g₀ τ) ≤
        (s + 1) * dist τ (τ_seq k) + dist f₀ (F (φ (ψ k))) + s * ε (φ (ψ k)) := fun k ↦ by
      have htau_mem : (τ_seq k).1 ∈ Set.Icc 0 (T₀ + ε (φ (ψ k))) :=
        ⟨(τ_seq k).2.1, (τ_seq k).2.2.trans (lt_add_of_pos_right T₀ (hε_pos _)).le⟩
      have hcap_k : f_seq (φ (ψ k)) (t_seq (ψ k)) = g₀ (τ_seq k) := by
        rw [hft_eq (ψ k), hg_def, ← hτ_seq]
      have hd1 : dist (f₀ τ) (f₀ (τ_seq k)) ≤ s * dist τ (τ_seq k) := hf₀_mem τ (τ_seq k)
      have hd2 : dist (f₀ (τ_seq k)) (F (φ (ψ k)) (τ_seq k)) ≤ dist f₀ (F (φ (ψ k))) :=
        BoundedContinuousFunction.dist_coe_le_dist (τ_seq k)
      have hd3 : dist (f_seq (φ (ψ k)) (τ_seq k).1) (f_seq (φ (ψ k)) (t_seq (ψ k))) ≤
          s * ε (φ (ψ k)) :=
        ((hf_seq (φ (ψ k))).isCopStrategy.dist_le htau_mem (ht_seq (ψ k))).trans
          (mul_le_mul_of_nonneg_left (h_diff_le k) hs_nonneg)
      have hd4 : dist (g₀ (τ_seq k)) (g₀ τ) ≤ dist τ (τ_seq k) := by
        simpa only [NNReal.coe_one, one_mul, dist_comm] using hg₀.dist_le_mul (τ_seq k) τ
      have htri1 := dist_triangle (f₀ τ) (f₀ (τ_seq k)) (g₀ τ)
      have htri2 := dist_triangle (f₀ (τ_seq k)) (F (φ (ψ k)) (τ_seq k)) (g₀ τ)
      have htri3 : dist (F (φ (ψ k)) (τ_seq k)) (g₀ τ) ≤
          dist (f_seq (φ (ψ k)) (τ_seq k).1) (f_seq (φ (ψ k)) (t_seq (ψ k))) +
            dist (g₀ (τ_seq k)) (g₀ τ) := by
        rw [hF_apply, ← hcap_k]
        exact dist_triangle _ _ _
      linarith
    have h_rhs_tendsto : Filter.Tendsto
        (fun k ↦ (s + 1) * dist τ (τ_seq k) + dist f₀ (F (φ (ψ k))) + s * ε (φ (ψ k)))
        Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun k ↦ dist τ (τ_seq k)) Filter.atTop (nhds 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := τ)).dist hτ_lim
      have ht2 : Filter.Tendsto (fun k ↦ dist f₀ (F (φ (ψ k)))) Filter.atTop (nhds 0) := by
        simpa only [dist_self, Function.comp_apply] using
          (tendsto_const_nhds (x := f₀)).dist (hφ_lim.comp hψ_mono.tendsto_atTop)
      simpa using ((ht1.const_mul (s + 1)).add ht2).add (hε_tendsto.const_mul s)
    exact ⟨τ, dist_le_zero.mp
      (le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs_tendsto h_dist_le)⟩

/-- On a connected, combinatorially compact metric graph, `optimalTime G s` is the least element
of `winningTimes G s` for every winning speed `s`. -/
theorem isOptimalTime_optimalTime (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] {s : ℝ} (hs : HasWinningSpeed G s) :
    IsOptimalTime G s (optimalTime G s) :=
  isOptimalTime_iff_eq_optimalTime.mpr ⟨isWinningTime_optimalTime G hs, rfl⟩

/-- Every connected, combinatorially compact metric graph admits an optimal cop strategy at every
winning speed `s`. -/
theorem exists_isOptimalStrategy (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] {s : ℝ} (hs : HasWinningSpeed G s) :
    ∃ T₀ f, IsOptimalStrategy G s T₀ f := by
  obtain ⟨f, hf⟩ := isWinningTime_iff.mp (isWinningTime_optimalTime G hs)
  exact ⟨optimalTime G s, f, isOptimalStrategy_iff_eq_optimalTime.mpr ⟨hf, rfl⟩⟩

/-- On a connected, combinatorially compact metric graph, the set of winning time horizons for any
winning speed `s` is the closed ray `Set.Ici (optimalTime G s)`. -/
theorem winningTimes_eq_Ici (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] {s : ℝ} (hs : HasWinningSpeed G s) :
    winningTimes G s = Set.Ici (optimalTime G s) :=
  Set.ext fun _ ↦
    ⟨fun hT ↦ optimalTime_le_of_isWinningTime hT,
     fun hT ↦ (isWinningTime_optimalTime G hs).mono_time hT⟩

/-- On a nontrivial, connected, combinatorially compact metric graph, the optimal winning time for
any winning speed `s` is strictly positive. -/
theorem optimalTime_pos_of_nontrivial (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] [Nontrivial G.Point] {s : ℝ} (hs : HasWinningSpeed G s) :
    0 < optimalTime G s :=
  (isWinningTime_optimalTime G hs).time_pos_of_nontrivial

/-- On a nontrivial, connected, combinatorially compact metric graph, the set $\mathcal{T}$ of
strictly positive winning time horizons for any winning speed `s` equals the closed ray
`Set.Ici (optimalTime G s)`. -/
theorem posWinningTimes_eq_Ici (G : MetricGraph V BEdge Ray) [Fact G.IsConnected]
    [Fact G.IsCompactGraph] [Nontrivial G.Point] {s : ℝ} (hs : HasWinningSpeed G s) :
    posWinningTimes G s = Set.Ici (optimalTime G s) :=
  (posWinningTimes_eq_winningTimes G s).trans (winningTimes_eq_Ici G hs)

end Existence

/-! ### 3. Strict Pre-Horizon Capture on the Unit Circle -/

section UnitCircleRemark

/-- Periodic covering map $\mathbb{R} \to \mathcal{C}_1.\mathrm{Point}$ wrapping `x` to coordinate
`Int.fract x` along the unique loop of `cycleGraph 1 zero_lt_one`. -/
private noncomputable def wrapUnitCircle (x : ℝ) : (cycleGraph 1 zero_lt_one).Point :=
  (cycleGraph 1 zero_lt_one).edgeMap 0 (Int.fract x)

private lemma wrapUnitCircle_sub_int (x : ℝ) (k : ℤ) :
    wrapUnitCircle (x - k) = wrapUnitCircle x := by
  simp only [wrapUnitCircle, Int.fract_sub_intCast]

private lemma edgeMap_unitCircle_injOn_Ico :
    Set.InjOn ((cycleGraph 1 zero_lt_one).edgeMap 0) (Set.Ico 0 1) := by
  have hlen : (cycleGraph 1 zero_lt_one).edgeLen 0 = 1 := cycleGraph_edgeLen 1 zero_lt_one 0
  intro a ha b hb heq
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [(cycleGraph 1 zero_lt_one).edgeMap_zero 0] at heq
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · rfl
    · rw [(cycleGraph 1 zero_lt_one).edgeMap_of_mem_Ioo 0 ⟨hb0, hb.2.trans_eq hlen.symm⟩] at heq
      cases heq
  · rw [(cycleGraph 1 zero_lt_one).edgeMap_of_mem_Ioo 0 ⟨ha0, ha.2.trans_eq hlen.symm⟩] at heq
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · rw [(cycleGraph 1 zero_lt_one).edgeMap_zero 0] at heq
      cases heq
    · rw [(cycleGraph 1 zero_lt_one).edgeMap_of_mem_Ioo 0 ⟨hb0, hb.2.trans_eq hlen.symm⟩] at heq
      injection heq with _ hs
      exact congrArg Subtype.val hs

private lemma wrapUnitCircle_eq_iff {x y : ℝ} :
    wrapUnitCircle x = wrapUnitCircle y ↔ ∃ k : ℤ, x - y = k := by
  refine ⟨fun h ↦ Int.fract_eq_fract.mp
    (edgeMap_unitCircle_injOn_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ h), fun ⟨k, hk⟩ ↦ ?_⟩
  rw [eq_add_of_sub_eq hk]
  simp only [wrapUnitCircle, Int.fract_intCast_add]

private lemma dist_wrapUnitCircle_eq (x y : ℝ) :
    dist (wrapUnitCircle x) (wrapUnitCircle y) =
      min |Int.fract y - Int.fract x| (1 - |Int.fract y - Int.fract x|) :=
  dist_cycleGraph_edgeMap 1 zero_lt_one
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

private lemma dist_wrapUnitCircle_le_abs (x y : ℝ) :
    dist (wrapUnitCircle x) (wrapUnitCircle y) ≤ |x - y| := by
  rw [dist_wrapUnitCircle_eq, abs_sub_comm x y]
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = ⌊y⌋ - ⌊x⌋ := ⟨⌊y⌋ - ⌊x⌋, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = Int.fract y - Int.fract x := ⟨_, rfl⟩
  rw [← hd_def]
  have hxy : y - x = d + m := by
    rw [hd_def, hm_def, Int.fract, Int.fract]
    push_cast
    ring
  have hd_gt : -1 < d := by rw [hd_def]; linarith [Int.fract_nonneg y, Int.fract_lt_one x]
  have hd_lt : d < 1 := by rw [hd_def]; linarith [Int.fract_lt_one y, Int.fract_nonneg x]
  rw [hxy]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = -1 ∨ 2 ≤ m ∨ m ≤ -2) with hm | hm | hm | hm | hm
  · simp [hm]
  · simp only [hm, Int.cast_one]
    rw [abs_of_pos (a := d + 1) (by linarith)]
    exact (min_le_right _ _).trans (by linarith [neg_le_abs d])
  · simp only [hm, Int.cast_neg, Int.cast_one]
    rw [abs_of_neg (a := d + -1) (by linarith)]
    exact (min_le_right _ _).trans (by linarith [le_abs_self d])
  · have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_pos (a := d + m) (by linarith)]
    have hle : min |d| (1 - |d|) ≤ 1 := (min_le_right _ _).trans (by linarith [abs_nonneg d])
    linarith
  · have hm_real : (m : ℝ) ≤ -2 := by exact_mod_cast hm
    rw [abs_of_neg (a := d + m) (by linarith)]
    have hle : min |d| (1 - |d|) ≤ 1 := (min_le_right _ _).trans (by linarith [abs_nonneg d])
    linarith

private lemma exists_wrapUnitCircle_Ico (q : (cycleGraph 1 zero_lt_one).Point) :
    ∃ y₀ ∈ Set.Ico (0 : ℝ) 1, wrapUnitCircle y₀ = q := by
  have hlen : (cycleGraph 1 zero_lt_one).edgeLen 0 = 1 := cycleGraph_edgeLen 1 zero_lt_one 0
  cases q with
  | vertex u =>
    cases u
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    simp only [wrapUnitCircle, Int.fract_zero]
    exact (cycleGraph 1 zero_lt_one).edgeMap_zero 0
  | edge i s =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hs1 : s.1 < 1 := s.2.2.trans_eq hlen
    refine ⟨s.1, ⟨s.2.1.le, hs1⟩, ?_⟩
    simp only [wrapUnitCircle, Int.fract_eq_self.mpr ⟨s.2.1.le, hs1⟩]
    exact (cycleGraph 1 zero_lt_one).edgeMap_coe_Ioo 0 s
  | ray r _ => exact r.elim

private lemma exists_wrapUnitCircle_eq_and_abs_sub_eq_dist (x : ℝ)
    (q : (cycleGraph 1 zero_lt_one).Point) :
    ∃ y : ℝ, wrapUnitCircle y = q ∧ |y - x| = dist (wrapUnitCircle x) q := by
  obtain ⟨y₀, -, rfl⟩ := exists_wrapUnitCircle_Ico q
  rw [dist_wrapUnitCircle_eq]
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = ⌊y₀⌋ - ⌊x⌋ := ⟨⌊y₀⌋ - ⌊x⌋, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = Int.fract y₀ - Int.fract x := ⟨_, rfl⟩
  rw [← hd_def]
  have hd_sub : (y₀ - m) - x = d := by
    rw [hd_def, hm_def, Int.fract, Int.fract]
    push_cast
    ring
  have hd_gt : -1 < d := by rw [hd_def]; linarith [Int.fract_nonneg y₀, Int.fract_lt_one x]
  have hd_lt : d < 1 := by rw [hd_def]; linarith [Int.fract_lt_one y₀, Int.fract_nonneg x]
  rcases le_total |d| (1 - |d|) with hmin | hmin
  · refine ⟨y₀ - m, wrapUnitCircle_sub_int y₀ m, ?_⟩
    rw [hd_sub, min_eq_left hmin]
  · rcases le_or_gt 0 d with hd0 | hd0
    · refine ⟨y₀ - (m + 1 : ℤ), wrapUnitCircle_sub_int y₀ (m + 1), ?_⟩
      have hsub : y₀ - ↑(m + 1 : ℤ) - x = d - 1 := by push_cast; linarith [hd_sub]
      rw [hsub, min_eq_right hmin, abs_of_nonneg hd0, abs_of_neg (by linarith)]
      ring
    · refine ⟨y₀ - (m - 1 : ℤ), wrapUnitCircle_sub_int y₀ (m - 1), ?_⟩
      have hsub : y₀ - ↑(m - 1 : ℤ) - x = d + 1 := by push_cast; linarith [hd_sub]
      rw [hsub, min_eq_right hmin, abs_of_neg hd0, abs_of_pos (by linarith)]
      ring

private lemma abs_sub_eq_dist_wrapUnitCircle_of_sum_lt_one {x y : ℝ}
    (hsum : |y - x| + dist (wrapUnitCircle x) (wrapUnitCircle y) < 1) :
    |y - x| = dist (wrapUnitCircle x) (wrapUnitCircle y) := by
  obtain ⟨z, hz_wrap, hz_dist⟩ :=
    exists_wrapUnitCircle_eq_and_abs_sub_eq_dist x (wrapUnitCircle y)
  obtain ⟨k, hk⟩ := wrapUnitCircle_eq_iff.mp hz_wrap.symm
  have htri : |y - z| ≤ |y - x| + |z - x| := by
    rw [show y - z = (y - x) - (z - x) by ring]
    exact abs_sub _ _
  have hk_abs : |(k : ℝ)| < 1 := by rw [← hk]; linarith
  have hk_lt : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_abs
  have hk1 : -1 < k := by exact_mod_cast hk_lt.1
  have hk2 : k < 1 := by exact_mod_cast hk_lt.2
  have hk0 : k = 0 := by omega
  have hyz : y = z := by rw [hk0, Int.cast_zero] at hk; linarith
  calc |y - x| = |z - x| := by rw [hyz]
    _ = dist (wrapUnitCircle x) (wrapUnitCircle y) := hz_dist

private lemma lipschitz_on_Icc_of_monotone_grid {K : ℝ} {τ : ℕ → ℝ} {H : ℝ → ℝ}
    (hτ0 : τ 0 = 0) (hτ_mono : Monotone τ) {N : ℕ}
    (hsub : ∀ m < N, ∀ u ∈ Set.Icc (τ m) (τ (m + 1)), ∀ v ∈ Set.Icc (τ m) (τ (m + 1)),
      |H u - H v| ≤ K * |u - v|) :
    ∀ m ≤ N, ∀ u ∈ Set.Icc 0 (τ m), ∀ v ∈ Set.Icc 0 (τ m), |H u - H v| ≤ K * |u - v| := by
  intro m hm
  induction m with
  | zero =>
    intro u hu v hv
    rw [hτ0] at hu hv
    rw [le_antisymm hu.2 hu.1, le_antisymm hv.2 hv.1]
    simp
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have ih' := ih hm_lt.le
    have h_ord : ∀ u ∈ Set.Icc 0 (τ (m + 1)), ∀ v ∈ Set.Icc 0 (τ (m + 1)), u ≤ v →
        |H u - H v| ≤ K * (v - u) := by
      intro u hu v hv huv
      rcases le_or_gt v (τ m) with hvm | hvm
      · simpa only [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] using
          ih' u ⟨hu.1, huv.trans hvm⟩ v ⟨hv.1, hvm⟩
      · rcases le_or_gt (τ m) u with hum | hum
        · simpa only [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] using
            hsub m hm_lt u ⟨hum, hu.2⟩ v ⟨hvm.le, hv.2⟩
        · have hm_left : τ m ∈ Set.Icc 0 (τ m) := ⟨hτ0 ▸ hτ_mono (Nat.zero_le m), le_rfl⟩
          have hm_right : τ m ∈ Set.Icc (τ m) (τ (m + 1)) := ⟨le_rfl, hτ_mono (Nat.le_succ m)⟩
          have h1 : |H u - H (τ m)| ≤ K * (τ m - u) := by
            simpa only [abs_sub_comm u (τ m), abs_of_pos (sub_pos.mpr hum)] using
              ih' u ⟨hu.1, hum.le⟩ (τ m) hm_left
          have h2 : |H (τ m) - H v| ≤ K * (v - τ m) := by
            simpa only [abs_sub_comm (τ m) v, abs_of_pos (sub_pos.mpr hvm)] using
              hsub m hm_lt (τ m) hm_right v ⟨hvm.le, hv.2⟩
          calc |H u - H v|
              ≤ |H u - H (τ m)| + |H (τ m) - H v| := by
                rw [show H u - H v = (H u - H (τ m)) + (H (τ m) - H v) by ring]
                exact abs_add_le _ _
            _ ≤ K * (τ m - u) + K * (v - τ m) := add_le_add h1 h2
            _ = K * (v - u) := by ring
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · simpa only [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] using h_ord u hu v hv huv
    · rw [abs_sub_comm (H u) (H v), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h_ord v hv u hu hvu

/-- Global Lipschitz lifting of any `K`-Lipschitz path `[0, T] → (cycleGraph 1 zero_lt_one).Point`
along `wrapUnitCircle` with basepoint in `[0, 1)`. -/
private lemma exists_lipschitz_lift_unitCircle {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    {h : ℝ → (cycleGraph 1 zero_lt_one).Point}
    (hh : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, dist (h t₁) (h t₂) ≤ K * |t₁ - t₂|) :
    ∃ H : ℝ → ℝ, H 0 ∈ Set.Ico 0 1 ∧ (∀ t ∈ Set.Icc 0 T, wrapUnitCircle (H t) = h t) ∧
      ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |H t₁ - H t₂| ≤ K * |t₁ - t₂| := by
  obtain ⟨y₀, hy₀_mem, hy₀_wrap⟩ := exists_wrapUnitCircle_Ico (h 0)
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun _ ↦ y₀, hy₀_mem, fun t ht ↦ ?_, fun t₁ _ t₂ _ ↦ ?_⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      exact ht0 ▸ hy₀_wrap
    · rw [sub_self, abs_zero]
      exact mul_nonneg hK (abs_nonneg _)
  · obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = ⌈4 * K * T⌉₊ + 1 := ⟨⌈4 * K * T⌉₊ + 1, rfl⟩
    have hN_pos : 0 < N := hN_def ▸ Nat.succ_pos _
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = T / N := ⟨T / N, rfl⟩
    have hδ_pos : 0 < δ := hδ_def ▸ div_pos hT_pos hN_real_pos
    have hKδ : K * δ ≤ 1 / 4 := by
      have hceil : 4 * K * T ≤ N := by
        have h1 : 4 * K * T ≤ (⌈4 * K * T⌉₊ : ℝ) := Nat.le_ceil _
        rw [hN_def]; push_cast; linarith
      rw [hδ_def, show K * (T / N) = (K * T) / N by ring, div_le_iff₀ hN_real_pos]
      linarith
    obtain ⟨τ, hτ_def⟩ : ∃ τ : ℕ → ℝ, ∀ k : ℕ, τ k = (k : ℝ) * δ := ⟨_, fun _ ↦ rfl⟩
    have hτ_zero : τ 0 = 0 := by simp [hτ_def]
    have hτ_N : τ N = T := by rw [hτ_def, hδ_def]; exact mul_div_cancel₀ T hN_real_pos.ne'
    have hτ_succ : ∀ k : ℕ, τ (k + 1) = τ k + δ := fun k ↦ by
      rw [hτ_def, hτ_def]; push_cast; ring
    have hτ_mem : ∀ k ≤ N, τ k ∈ Set.Icc 0 T := fun k hk ↦ by
      rw [hτ_def]
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hδ_pos.le, ?_⟩
      calc (k : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ_pos.le
        _ = T := hτ_def N ▸ hτ_N
    choose stepChoice hstep_wrap hstep_dist using exists_wrapUnitCircle_eq_and_abs_sub_eq_dist
    obtain ⟨a, ha_zero, ha_succ⟩ :
        ∃ a : ℕ → ℝ, a 0 = y₀ ∧ ∀ k : ℕ, a (k + 1) = stepChoice (a k) (h (τ (k + 1))) :=
      ⟨Nat.rec y₀ (fun k ak ↦ stepChoice ak (h (τ (k + 1)))), rfl, fun _ ↦ rfl⟩
    have ha_wrap : ∀ k : ℕ, wrapUnitCircle (a k) = h (τ k) := by
      intro k
      induction k with
      | zero => rw [ha_zero, hτ_zero]; exact hy₀_wrap
      | succ k _ => rw [ha_succ]; exact hstep_wrap (a k) (h (τ (k + 1)))
    obtain ⟨locLift, hloc_def⟩ :
        ∃ locLift : ℕ → ℝ → ℝ, ∀ k t, locLift k t = stepChoice (a k) (h t) :=
      ⟨fun k t ↦ stepChoice (a k) (h t), fun _ _ ↦ rfl⟩
    have hloc_wrap : ∀ k t, wrapUnitCircle (locLift k t) = h t := fun k t ↦ by
      rw [hloc_def]; exact hstep_wrap (a k) (h t)
    have hloc_dist : ∀ k < N, ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
        |locLift k t - a k| ≤ 1 / 4 := fun k hk t ht ↦ by
      have ht_Icc : t ∈ Set.Icc 0 T :=
        ⟨(hτ_mem k hk.le).1.trans ht.1, ht.2.trans (hτ_mem (k + 1) hk).2⟩
      rw [hloc_def, hstep_dist, ha_wrap k]
      calc dist (h (τ k)) (h t) ≤ K * |τ k - t| := hh (τ k) (hτ_mem k hk.le) t ht_Icc
        _ ≤ K * δ := mul_le_mul_of_nonneg_left
            (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hτ_succ k])
            hK
        _ ≤ 1 / 4 := hKδ
    have hloc_left : ∀ k : ℕ, locLift k (τ k) = a k := fun k ↦ by
      have hd : |locLift k (τ k) - a k| = 0 := by
        rw [hloc_def, hstep_dist, ha_wrap k, dist_self]
      exact sub_eq_zero.mp (abs_eq_zero.mp hd)
    have hloc_right : ∀ k < N, locLift k (τ (k + 1)) = a (k + 1) := fun k _ ↦ by
      rw [hloc_def, ha_succ]
    have hloc_lip : ∀ k < N, ∀ u ∈ Set.Icc (τ k) (τ (k + 1)), ∀ v ∈ Set.Icc (τ k) (τ (k + 1)),
        |locLift k u - locLift k v| ≤ K * |u - v| := fun k hk u hu v hv ↦ by
      have hu_Icc : u ∈ Set.Icc 0 T :=
        ⟨(hτ_mem k hk.le).1.trans hu.1, hu.2.trans (hτ_mem (k + 1) hk).2⟩
      have hv_Icc : v ∈ Set.Icc 0 T :=
        ⟨(hτ_mem k hk.le).1.trans hv.1, hv.2.trans (hτ_mem (k + 1) hk).2⟩
      have hdu := hloc_dist k hk u hu
      have hdv := hloc_dist k hk v hv
      have hdiff : |locLift k u - locLift k v| ≤ 1 / 2 := by
        rw [show locLift k u - locLift k v = (locLift k u - a k) - (locLift k v - a k) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hdist_uv : dist (h v) (h u) ≤ K * |v - u| := hh v hv_Icc u hu_Icc
      have huv_le : |v - u| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hτ_succ k]
      have hdist_quarter : dist (h v) (h u) ≤ 1 / 4 :=
        hdist_uv.trans ((mul_le_mul_of_nonneg_left huv_le hK).trans hKδ)
      have heq_abs : |locLift k u - locLift k v| = dist (h v) (h u) := by
        have hw := abs_sub_eq_dist_wrapUnitCircle_of_sum_lt_one
          (x := locLift k v) (y := locLift k u)
          (by rw [hloc_wrap, hloc_wrap]; linarith)
        rwa [hloc_wrap, hloc_wrap] at hw
      rw [heq_abs]
      exact hdist_uv.trans_eq (by rw [abs_sub_comm])
    obtain ⟨idx, hidx_def⟩ : ∃ idx : ℝ → ℕ, ∀ t, idx t = min (N - 1) ⌊t / δ⌋₊ :=
      ⟨fun t ↦ min (N - 1) ⌊t / δ⌋₊, fun _ ↦ rfl⟩
    obtain ⟨H, hH_def⟩ : ∃ H : ℝ → ℝ, ∀ t, H t = locLift (idx t) t :=
      ⟨fun t ↦ locLift (idx t) t, fun _ ↦ rfl⟩
    have hH_on_sub : ∀ k < N, ∀ t ∈ Set.Icc (τ k) (τ (k + 1)), H t = locLift k t := by
      intro k hk t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · have hdiv : τ k / δ = k := by rw [hτ_def]; exact mul_div_cancel_right₀ (k : ℝ) hδ_pos.ne'
        rw [hH_def, hidx_def, hdiv, Nat.floor_natCast, min_eq_right (by omega)]
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hdiv : τ (k + 1) / δ = (k + 1 : ℕ) := by
            rw [hτ_def]; exact mul_div_cancel_right₀ ((k + 1 : ℕ) : ℝ) hδ_pos.ne'
          by_cases hk1 : k + 1 < N
          · rw [hH_def, hidx_def, hdiv, Nat.floor_natCast, min_eq_right (by omega),
              hloc_left (k + 1), hloc_right k hk]
          · have hk_eq : k = N - 1 := by omega
            rw [hH_def, hidx_def, hdiv, Nat.floor_natCast, min_eq_left (by omega), hk_eq]
        · have hfl : ⌊t / δ⌋₊ = k := by
            rw [Nat.floor_eq_iff (div_nonneg (by linarith [(hτ_mem k hk.le).1]) hδ_pos.le),
              le_div_iff₀ hδ_pos, div_lt_iff₀ hδ_pos]
            exact ⟨by linarith [hgt, hτ_def k], by linarith [hlt, hτ_succ k, hτ_def k]⟩
          rw [hH_def, hidx_def, hfl, min_eq_right (by omega)]
    have hH0 : H 0 = y₀ := by
      have h0 := hH_on_sub 0 hN_pos (τ 0)
        ⟨le_rfl, (hτ_succ 0).symm ▸ (lt_add_of_pos_right _ hδ_pos).le⟩
      rw [hτ_zero] at h0
      rw [h0, ← hτ_zero, hloc_left 0, ha_zero]
    have hτ_mono : Monotone τ := fun i j hij ↦ by
      rw [hτ_def, hτ_def]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ_pos.le
    refine ⟨H, hH0 ▸ hy₀_mem, fun t _ ↦ by rw [hH_def]; exact hloc_wrap (idx t) t, ?_⟩
    have hgrid := lipschitz_on_Icc_of_monotone_grid (K := K) (H := H) hτ_zero hτ_mono (N := N)
      (fun m hm u hu v hv ↦ by
        rw [hH_on_sub m hm u hu, hH_on_sub m hm v hv]
        exact hloc_lip m hm u hu v hv) N le_rfl
    simpa only [hτ_N] using hgrid

/-- On the unit-circumference cycle `cycleGraph 1 zero_lt_one` at speed `s = 2`, there exists an
optimal strategy `f` on `[0, 1]` that captures every admissible robber strategy strictly before
time `1` (`t ∈ Set.Ico 0 1`), while no smaller horizon `T < 1` is winning. -/
theorem exists_isOptimalStrategy_strict_capture_cycleGraph :
    optimalTime (cycleGraph 1 zero_lt_one) 2 = 1 ∧
      ∃ f : ℝ → (cycleGraph 1 zero_lt_one).Point,
        IsOptimalStrategy (cycleGraph 1 zero_lt_one) 2 1 f ∧
        ∀ g : ℝ → (cycleGraph 1 zero_lt_one).Point,
          IsRobberStrategy (cycleGraph 1 zero_lt_one) 1 g →
          ∃ t ∈ Set.Ico (0 : ℝ) 1, f t = g t := by
  let C := cycleGraph 1 zero_lt_one
  let f : ℝ → C.Point := fun t ↦ wrapUnitCircle (2 * t)
  have hf_cop : IsCopStrategy C 2 1 f := by
    refine isCopStrategy_iff_dist.mpr ⟨by norm_num, zero_le_one, fun t₁ _ t₂ _ ↦ ?_⟩
    calc dist (wrapUnitCircle (2 * t₁)) (wrapUnitCircle (2 * t₂))
        ≤ |2 * t₁ - 2 * t₂| := dist_wrapUnitCircle_le_abs (2 * t₁) (2 * t₂)
      _ = 2 * |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  have hf_strict : ∀ g : ℝ → C.Point, IsRobberStrategy C 1 g →
      ∃ t ∈ Set.Ico (0 : ℝ) 1, f t = g t := by
    intro g hg
    obtain ⟨G_lift, hG0, hG_wrap, hG_lip⟩ :=
      exists_lipschitz_lift_unitCircle zero_le_one zero_le_one
        (fun t₁ ht₁ t₂ ht₂ ↦ by simpa only [one_mul] using hg.dist_le ht₁ ht₂)
    rcases eq_or_lt_of_le hG0.1 with h0_eq | h0_pos
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      calc f 0 = wrapUnitCircle (G_lift 0) := congrArg wrapUnitCircle ((mul_zero 2).trans h0_eq)
        _ = g 0 := hG_wrap 0 ⟨le_rfl, zero_le_one⟩
    · have hG_cont : ContinuousOn G_lift (Set.Icc 0 1) := by
        refine (LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
        simpa only [Real.dist_eq, one_mul] using hG_lip t₁ ht₁ t₂ ht₂
      let φ : ℝ → ℝ := fun t ↦ 2 * t - G_lift t
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
        ((continuous_const.mul continuous_id).continuousOn).sub hG_cont
      have hφ0 : φ 0 < 0 := by dsimp only [φ]; linarith
      have hG1_le : G_lift 1 - G_lift 0 ≤ 1 := by
        have h := hG_lip 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
        have h' : |G_lift 1 - G_lift 0| ≤ 1 := by simpa using h
        exact (le_abs_self _).trans h'
      have hφ1 : 0 < φ 1 := by dsimp only [φ]; linarith [hG0.2]
      obtain ⟨t, ht_Icc, hφt⟩ :=
        intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0.le, hφ1.le⟩
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht_Icc.2 fun ht1 ↦ by
        rw [ht1] at hφt; exact hφ1.ne' hφt
      exact ⟨t, ⟨ht_Icc.1, ht_lt1⟩, by
        change wrapUnitCircle (2 * t) = g t
        rw [sub_eq_zero.mp hφt, hG_wrap t ht_Icc]⟩
  have hf_win : IsWinningStrategy C 2 1 f :=
    isWinningStrategy_iff.mpr ⟨hf_cop, fun g hg ↦ by
      obtain ⟨t, ht, hcap⟩ := hf_strict g hg
      exact captures_iff.mpr ⟨t, ⟨ht.1, ht.2.le⟩, hcap⟩⟩
  have hmin : ∀ T : ℝ, IsWinningTime C 2 T → 1 ≤ T := by
    intro T hT_win
    by_contra! hT_lt
    have hT0 : 0 ≤ T := hT_win.time_nonneg
    obtain ⟨f', hf'⟩ := isWinningTime_iff.mp hT_win
    obtain ⟨F_lift, -, hF_wrap, hF_lip⟩ :=
      exists_lipschitz_lift_unitCircle hT0 (by norm_num : (0 : ℝ) ≤ 2)
        (fun t₁ ht₁ t₂ ht₂ ↦ hf'.isCopStrategy.dist_le ht₁ ht₂)
    obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = (1 - T) / 2 := ⟨(1 - T) / 2, rfl⟩
    have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
    obtain ⟨S, hS_def⟩ :
        ∃ S : ℝ → Set ℝ, ∀ t, S t = (fun u ↦ F_lift u - δ + |t - u|) '' Set.Icc 0 T :=
      ⟨fun t ↦ (fun u ↦ F_lift u - δ + |t - u|) '' Set.Icc 0 T, fun _ ↦ rfl⟩
    have hS_ne : ∀ t : ℝ, (S t).Nonempty := fun t ↦ by
      rw [hS_def]; exact ⟨F_lift 0 - δ + |t - 0|, 0, ⟨le_rfl, hT0⟩, rfl⟩
    have hS_lb : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ S t, F_lift t - (1 - δ) ≤ y := by
      intro t ht y hy
      rw [hS_def] at hy
      rcases hy with ⟨u, hu, rfl⟩
      have hFl : F_lift t - F_lift u ≤ 2 * |t - u| :=
        (le_abs_self _).trans (hF_lip t ht u hu)
      have htu : |t - u| ≤ T := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
      linarith [hδ_def]
    have hS_bdd : ∀ t ∈ Set.Icc 0 T, BddBelow (S t) :=
      fun t ht ↦ ⟨F_lift t - (1 - δ), hS_lb t ht⟩
    obtain ⟨G_lift, hG_def⟩ : ∃ G_lift : ℝ → ℝ, ∀ t, G_lift t = sInf (S t) :=
      ⟨fun t ↦ sInf (S t), fun _ ↦ rfl⟩
    have hG_ge : ∀ t ∈ Set.Icc 0 T, F_lift t - (1 - δ) ≤ G_lift t := fun t ht ↦ by
      rw [hG_def]; exact le_csInf (hS_ne t) (hS_lb t ht)
    have hG_le : ∀ t ∈ Set.Icc 0 T, G_lift t ≤ F_lift t - δ := fun t ht ↦ by
      have hmem : F_lift t - δ + |t - t| ∈ S t := by rw [hS_def]; exact ⟨t, ht, rfl⟩
      rw [hG_def]
      simpa using csInf_le (hS_bdd t ht) hmem
    have hG_lip_sub : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        G_lift t₁ - G_lift t₂ ≤ |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      have hle_y : ∀ y ∈ S t₂, G_lift t₁ - |t₁ - t₂| ≤ y := by
        intro y hy
        rw [hS_def] at hy
        rcases hy with ⟨u, hu, rfl⟩
        have hmem₁ : F_lift u - δ + |t₁ - u| ∈ S t₁ := by rw [hS_def]; exact ⟨u, hu, rfl⟩
        have h1 : G_lift t₁ ≤ F_lift u - δ + |t₁ - u| := by
          rw [hG_def]; exact csInf_le (hS_bdd t₁ ht₁) hmem₁
        have htri : |t₁ - u| ≤ |t₁ - t₂| + |t₂ - u| := by
          rw [show t₁ - u = (t₁ - t₂) + (t₂ - u) by ring]
          exact abs_add_le _ _
        linarith
      have hbound : G_lift t₁ - |t₁ - t₂| ≤ G_lift t₂ := by
        rw [hG_def t₂]; exact le_csInf (hS_ne t₂) hle_y
      linarith
    have hG_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        |G_lift t₁ - G_lift t₂| ≤ |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [abs_le]
      refine ⟨?_, hG_lip_sub t₁ ht₁ t₂ ht₂⟩
      have h2 := hG_lip_sub t₂ ht₂ t₁ ht₁
      rw [abs_sub_comm] at h2
      linarith
    let g : ℝ → C.Point := fun t ↦ wrapUnitCircle (G_lift t)
    have hg_rob : IsRobberStrategy C T g :=
      isRobberStrategy_iff_dist.mpr ⟨hT0, fun t₁ ht₁ t₂ ht₂ ↦
        (dist_wrapUnitCircle_le_abs (G_lift t₁) (G_lift t₂)).trans (hG_lip t₁ ht₁ t₂ ht₂)⟩
    obtain ⟨t, ht, hcap⟩ := captures_iff.mp (hf'.captures hg_rob)
    rw [← hF_wrap t ht] at hcap
    obtain ⟨k, hk⟩ := wrapUnitCircle_eq_iff.mp hcap
    have hgap1 : δ ≤ F_lift t - G_lift t := by linarith [hG_le t ht]
    have hgap2 : F_lift t - G_lift t ≤ 1 - δ := by linarith [hG_ge t ht]
    have hk_gt0 : (0 : ℝ) < k := by rw [← hk]; linarith
    have hk_lt1 : (k : ℝ) < 1 := by rw [← hk]; linarith [hδ_def]
    have hk1 : 0 < k := by exact_mod_cast hk_gt0
    have hk2 : k < 1 := by exact_mod_cast hk_lt1
    omega
  have hf_opt : IsOptimalStrategy C 2 1 f := isOptimalStrategy_iff.mpr ⟨hf_win, hmin⟩
  exact ⟨hf_opt.eq_optimalTime.symm, f, hf_opt, hf_strict⟩

/-- On the unit-circumference cycle `cycleGraph 1 zero_lt_one`, the optimal winning time at speed
`s = 2` equals `1`. -/
@[simp] theorem optimalTime_two_cycleGraph_one :
    optimalTime (cycleGraph 1 zero_lt_one) 2 = 1 :=
  exists_isOptimalStrategy_strict_capture_cycleGraph.1

end UnitCircleRemark

/-! ### 4. Total Variation and Maximal-Speed Theorem -/

section TotalVariation
variable {V BEdge Ray : Type*}

/-- Total variation $V_f$ of a trajectory `f : ℝ → G.Point` on `Set.Icc 0 T`, defined as
`(eVariationOn f (Set.Icc 0 T)).toReal`. -/
noncomputable def totalVariation (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (T : ℝ) (f : ℝ → G.Point) : ℝ :=
  (eVariationOn f (Set.Icc 0 T)).toReal

lemma totalVariation_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (T : ℝ) (f : ℝ → G.Point) :
    totalVariation G T f = (eVariationOn f (Set.Icc 0 T)).toReal := rfl

/-- Total variation is always nonnegative. -/
theorem totalVariation_nonneg (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (T : ℝ) (f : ℝ → G.Point) : 0 ≤ totalVariation G T f :=
  ENNReal.toReal_nonneg

private lemma strictMonoPartitionSums_nonempty {X : Type*} [PseudoMetricSpace X]
    {T : ℝ} (hT : 0 < T) (f : ℝ → X) :
    {S : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Fin (n + 1) → ℝ,
      t 0 = 0 ∧ t (Fin.last n) = T ∧ StrictMono t ∧
      S = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))}.Nonempty := by
  let t₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else T
  refine ⟨∑ i : Fin 1, dist (f (t₁ i.castSucc)) (f (t₁ i.succ)), 1, le_rfl, t₁, rfl, rfl, ?_, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · change 0 < T; exact hT
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

section TotalVariationBasic
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

private lemma eVariationOn_Icc_le_of_lipschitzOnWith {s a b : ℝ} {f : ℝ → G.Point}
    (hs : 0 ≤ s) (hf : LipschitzOnWith s.toNNReal f (Set.Icc a b)) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (s * (b - a)) := by
  have hcomp := hf.comp_eVariationOn_le (Set.mapsTo_id (Set.Icc a b))
  rw [Function.comp_id, eVariationOn_id_Icc a b] at hcomp
  have hmul : (s.toNNReal : ENNReal) * ENNReal.ofReal (b - a) = ENNReal.ofReal (s * (b - a)) := by
    rw [ENNReal.ofReal_mul hs]
    rfl
  exact hcomp.trans_eq hmul

/-- Every admissible cop strategy on `[0, T]` has finite bounded variation on `Set.Icc 0 T`. -/
theorem IsCopStrategy.boundedVariationOn {s T : ℝ} {f : ℝ → G.Point}
    (hf : IsCopStrategy G s T f) : BoundedVariationOn f (Set.Icc 0 T) :=
  hf.lipschitzOnWith.comp_boundedVariationOn (Set.mapsTo_id _) (BoundedVariationOn.id_Icc 0 T)

/-- Along any admissible cop strategy of speed `s` on `[0, T]`, the total variation satisfies
`totalVariation G T f ≤ s * T`. -/
theorem totalVariation_le_mul_of_isCopStrategy {s T : ℝ} {f : ℝ → G.Point}
    (hf : IsCopStrategy G s T f) : totalVariation G T f ≤ s * T := by
  rw [totalVariation_def]
  have hle : eVariationOn f (Set.Icc 0 T) ≤ ENNReal.ofReal (s * T) := by
    simpa only [sub_zero] using
      eVariationOn_Icc_le_of_lipschitzOnWith hf.speed_nonneg hf.lipschitzOnWith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hf.speed_nonneg hf.time_nonneg))

/-- For `0 < T` and any trajectory `f` of bounded variation on `Set.Icc 0 T`,
`totalVariation G T f` equals the supremum of
`∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))` over all strictly increasing endpoint-pinned
partitions `0 = t 0 < t 1 < ⋯ < t n = T` (`1 ≤ n`). -/
theorem totalVariation_eq_sSup_strictMono_partitions {T : ℝ} {f : ℝ → G.Point} (hT : 0 < T)
    (hf : BoundedVariationOn f (Set.Icc 0 T)) :
    totalVariation G T f =
      sSup {S : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Fin (n + 1) → ℝ,
        t 0 = 0 ∧ t (Fin.last n) = T ∧ StrictMono t ∧
        S = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))} := by
  have hP_ne := strictMonoPartitionSums_nonempty hT f
  have hP_ub : ∀ S ∈ {S : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Fin (n + 1) → ℝ,
      t 0 = 0 ∧ t (Fin.last n) = T ∧ StrictMono t ∧
      S = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))}, S ≤ totalVariation G T f := by
    rintro _ ⟨n, -, t, ht0, htT, hmono, rfl⟩
    let u : ℕ → ℝ := fun k ↦ if hk : k ≤ n then t ⟨k, Nat.lt_succ_of_le hk⟩ else T
    have hu_mono : MonotoneOn u (Set.Iic n) := fun i hi j hj hij ↦ by
      have hi' : i ≤ n := hi
      have hj' : j ≤ n := hj
      simp only [u, hi', hj', ↓reduceDIte]
      exact hmono.monotone hij
    have hu_mem : ∀ k ≤ n, u k ∈ Set.Icc 0 T := fun k hk ↦ by
      simp only [u, hk, ↓reduceDIte]
      exact ⟨ht0 ▸ hmono.monotone (Fin.zero_le _), htT ▸ hmono.monotone (Fin.le_last _)⟩
    have hsum_edist : (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤
        eVariationOn f (Set.Icc 0 T) :=
      eVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem
    have hsum_eq : ENNReal.ofReal (∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))) =
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
        ← Fin.sum_univ_eq_sum_range (fun k ↦ edist (f (u (k + 1))) (f (u k))) n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.1 + 1 ≤ n := i.2
      have hi0 : i.1 ≤ n := i.2.le
      simp only [u, hi1, hi0, ↓reduceDIte, edist_comm, edist_dist]
      rfl
    rw [← hsum_eq] at hsum_edist
    rw [totalVariation_def]
    exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).symm.trans_le
      (ENNReal.toReal_mono hf hsum_edist)
  have hP_bdd : BddAbove {S : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Fin (n + 1) → ℝ,
      t 0 = 0 ∧ t (Fin.last n) = T ∧ StrictMono t ∧
      S = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))} :=
    ⟨totalVariation G T f, hP_ub⟩
  have hsSup_nonneg : 0 ≤ sSup {S : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Fin (n + 1) → ℝ,
      t 0 = 0 ∧ t (Fin.last n) = T ∧ StrictMono t ∧
      S = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))} := by
    obtain ⟨S₀, hS₀⟩ := hP_ne
    have hS₀' := hS₀
    rcases hS₀' with ⟨n, -, t, -, -, -, rfl⟩
    exact (Finset.sum_nonneg fun _ _ ↦ dist_nonneg).trans (le_csSup hP_bdd hS₀)
  refine le_antisymm ?_ (csSup_le hP_ne hP_ub)
  rw [totalVariation_def]
  refine ENNReal.toReal_le_of_le_ofReal hsSup_nonneg ?_
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le ?_
  rintro ⟨m, u, hu_strict, hu_mem⟩
  have hstep1 : ∃ (m₁ : ℕ) (u₁ : ℕ → ℝ),
      u₁ 0 = 0 ∧ u₁ m₁ ≤ T ∧ StrictMonoOn u₁ (Set.Iic m₁) ∧
      (∑ i ∈ Finset.range m, dist (f (u i)) (f (u (i + 1)))) ≤
        ∑ i ∈ Finset.range m₁, dist (f (u₁ i)) (f (u₁ (i + 1))) := by
    have hu0 : 0 ≤ u 0 := (hu_mem 0 (Set.mem_Iic.mpr (Nat.zero_le m))).1
    have hum : u m ≤ T := (hu_mem m (Set.mem_Iic.mpr le_rfl)).2
    rcases eq_or_lt_of_le hu0 with hu0_eq | hu0_pos
    · exact ⟨m, u, hu0_eq.symm, hum, hu_strict, le_rfl⟩
    · let u₁ : ℕ → ℝ := fun | 0 => 0 | k + 1 => u k
      have hu₁_strict : StrictMonoOn u₁ (Set.Iic (m + 1)) := by
        intro i hi j hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j =>
            exact hu0_pos.trans_le
              (hu_strict.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m))
                (Set.mem_Iic.mpr (Nat.le_of_succ_le_succ hj)) (Nat.zero_le j))
        | succ i =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j =>
            exact hu_strict (Set.mem_Iic.mpr (Nat.le_of_succ_le_succ hi))
              (Set.mem_Iic.mpr (Nat.le_of_succ_le_succ hj))
              (Nat.lt_of_succ_lt_succ hij)
      have hsum₁ : ∑ i ∈ Finset.range (m + 1), dist (f (u₁ i)) (f (u₁ (i + 1))) =
          (∑ i ∈ Finset.range m, dist (f (u i)) (f (u (i + 1)))) + dist (f 0) (f (u 0)) :=
        Finset.sum_range_succ' (fun i ↦ dist (f (u₁ i)) (f (u₁ (i + 1)))) m
      exact ⟨m + 1, u₁, rfl, hum, hu₁_strict, by linarith [dist_nonneg (x := f 0) (y := f (u 0))]⟩
  obtain ⟨m₁, u₁, hu₁0, hu₁m, hu₁_strict, hsum₁⟩ := hstep1
  have hstep2 : ∃ (n : ℕ) (u₂ : ℕ → ℝ),
      1 ≤ n ∧ u₂ 0 = 0 ∧ u₂ n = T ∧ StrictMonoOn u₂ (Set.Iic n) ∧
      (∑ i ∈ Finset.range m₁, dist (f (u₁ i)) (f (u₁ (i + 1)))) ≤
        ∑ i ∈ Finset.range n, dist (f (u₂ i)) (f (u₂ (i + 1))) := by
    rcases eq_or_lt_of_le hu₁m with hu₁m_eq | hu₁m_lt
    · have hm₁_pos : 1 ≤ m₁ := by
        by_contra! hm0
        have hm_eq : m₁ = 0 := by omega
        rw [hm_eq, hu₁0] at hu₁m_eq
        exact hT.ne hu₁m_eq
      exact ⟨m₁, u₁, hm₁_pos, hu₁0, hu₁m_eq, hu₁_strict, le_rfl⟩
    · let u₂ : ℕ → ℝ := fun k ↦ if k ≤ m₁ then u₁ k else T
      have hu₂_strict : StrictMonoOn u₂ (Set.Iic (m₁ + 1)) := by
        intro i _ j hj hij
        dsimp only [u₂]
        by_cases hj_le : j ≤ m₁
        · have hi_le : i ≤ m₁ := hij.le.trans hj_le
          rw [ite_eq_left hi_le, ite_eq_left hj_le]
          exact hu₁_strict (Set.mem_Iic.mpr hi_le) (Set.mem_Iic.mpr hj_le) hij
        · have hi_le : i ≤ m₁ := by simp only [Set.mem_Iic] at hj; omega
          rw [ite_eq_left hi_le, ite_eq_right hj_le]
          exact (hu₁_strict.monotoneOn (Set.mem_Iic.mpr hi_le) (Set.mem_Iic.mpr le_rfl)
            hi_le).trans_lt hu₁m_lt
      have hsum₂ : ∑ i ∈ Finset.range (m₁ + 1), dist (f (u₂ i)) (f (u₂ (i + 1))) =
          (∑ i ∈ Finset.range m₁, dist (f (u₁ i)) (f (u₁ (i + 1)))) + dist (f (u₁ m₁)) (f T) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi1 : i + 1 ≤ m₁ := hi
          dsimp only [u₂]; rw [ite_eq_left hi.le, ite_eq_left hi1]
        · dsimp only [u₂]; rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
      exact ⟨m₁ + 1, u₂, Nat.le_add_left 1 m₁, by simp [u₂, hu₁0], by simp [u₂], hu₂_strict,
        by linarith [dist_nonneg (x := f (u₁ m₁)) (y := f T)]⟩
  obtain ⟨n, u₂, hn1, hu₂0, hu₂n, hu₂_strict, hsum₂⟩ := hstep2
  let t : Fin (n + 1) → ℝ := fun k ↦ u₂ k.1
  have ht_strict : StrictMono t := fun i j hij ↦
    hu₂_strict (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) hij
  have hsum_fin : ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ)) =
      ∑ i ∈ Finset.range n, dist (f (u₂ i)) (f (u₂ (i + 1))) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ dist (f (u₂ i)) (f (u₂ (i + 1)))) n
  have hsum_edist_eq : (∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i))) =
      ENNReal.ofReal (∑ i ∈ Finset.range m, dist (f (u i)) (f (u (i + 1)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_comm, edist_dist]
  rw [hsum_edist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i ∈ Finset.range m, dist (f (u i)) (f (u (i + 1)))
      ≤ ∑ i ∈ Finset.range n, dist (f (u₂ i)) (f (u₂ (i + 1))) := hsum₁.trans hsum₂
    _ = ∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ)) := hsum_fin.symm
    _ ≤ _ := le_csSup hP_bdd ⟨n, hn1, t, hu₂0, hu₂n, ht_strict, rfl⟩

end TotalVariationBasic

section MaximalSpeedTheorem
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]

/-- Every optimal cop strategy `f` of speed `s` and horizon `T₀` on a metric graph with positive
infimal edge length satisfies `totalVariation G T₀ f = s * T₀`. -/
theorem totalVariation_eq_mul_of_isOptimalStrategy {s T₀ : ℝ} {f : ℝ → G.Point}
    (hf : IsOptimalStrategy G s T₀ f) : totalVariation G T₀ f = s * T₀ := by
  have hs : 0 ≤ s := hf.isCopStrategy.speed_nonneg
  have hT₀ : 0 ≤ T₀ := hf.isCopStrategy.time_nonneg
  refine le_antisymm (totalVariation_le_mul_of_isCopStrategy hf.isCopStrategy) ?_
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [totalVariation_nonneg]
  rcases eq_or_lt_of_le hT₀ with rfl | hT₀_pos
  · simp [totalVariation_nonneg]
  let S : Set ℝ := Set.Icc 0 T₀
  obtain ⟨V, hV_def⟩ : ∃ V : ℝ, V = totalVariation G T₀ f := ⟨totalVariation G T₀ f, rfl⟩
  rw [← hV_def]
  have hV_nonneg : 0 ≤ V := hV_def ▸ totalVariation_nonneg G T₀ f
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, hT₀⟩
  have hTS : T₀ ∈ S := ⟨hT₀, le_rfl⟩
  have hBV : BoundedVariationOn f S := hf.isCopStrategy.boundedVariationOn
  have hLBV : LocallyBoundedVariationOn f S := hBV.locallyBoundedVariationOn
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ → ℝ, v = variationOnFromTo f S 0 :=
    ⟨variationOnFromTo f S 0, rfl⟩
  obtain ⟨φ, hφ_def⟩ : ∃ φ : ℝ → G.Point, φ = naturalParameterization f S 0 :=
    ⟨naturalParameterization f S 0, rfl⟩
  have hv0 : v 0 = 0 := by rw [hv_def]; exact variationOnFromTo.self f S 0
  have hvT : v T₀ = V := by
    rw [hv_def, hV_def, variationOnFromTo.eq_of_le f S hT₀, Set.inter_self, totalVariation_def]
  have hv_mono : MonotoneOn v S := hv_def ▸ variationOnFromTo.monotoneOn hLBV h0S
  have hv_sub_le : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → v t₂ - v t₁ ≤ s * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsub := variationOnFromTo.sub_right hLBV h0S ht₂ ht₁
    rw [hv_def, hsub, variationOnFromTo.eq_of_le f S h12,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc ht₁.1 ht₂.2)]
    have hev := eVariationOn_Icc_le_of_lipschitzOnWith hs
      (hf.isCopStrategy.lipschitzOnWith.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hev).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hs (sub_nonneg.mpr h12)))
  have hv_lip : ∀ t₁ ∈ S, ∀ t₂ ∈ S, |v t₁ - v t₂| ≤ s * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv_mono ht₁ ht₂ h12)),
        abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hv_sub_le t₁ ht₁ t₂ ht₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr (hv_mono ht₂ ht₁ h21)),
        abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hv_sub_le t₂ ht₂ t₁ ht₁ h21
  have hv_cont : ContinuousOn v S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := s.toNNReal) fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
    simpa only [Real.coe_toNNReal s hs, Real.dist_eq] using hv_lip t₁ ht₁ t₂ ht₂
  have hv_img : v '' S = Set.Icc 0 V := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hv0 ▸ hv_mono h0S ht ht.1, hvT ▸ hv_mono ht hTS ht.2⟩
    · have hivt := intermediate_value_Icc hT₀ hv_cont
      rwa [hv0, hvT] at hivt
  have hφ_unit : HasUnitSpeedOn φ (Set.Icc 0 V) := by
    rw [← hv_img, hv_def, hφ_def]
    exact has_unit_speed_naturalParameterization f hLBV h0S
  have hφ_lip : LipschitzOnWith 1 φ (Set.Icc 0 V) :=
    HasConstantSpeedOnWith.lipschitzOnWith hφ_unit
  have hφ_eq : ∀ t ∈ S, φ (v t) = f t := fun t ht ↦ by
    rw [hφ_def, hv_def]
    exact edist_eq_zero.mp (edist_naturalParameterization_eq_zero hLBV h0S ht)
  let T₁ : ℝ := V / s
  have hT₁_nonneg : 0 ≤ T₁ := div_nonneg hV_nonneg hs_pos.le
  let f_tilde : ℝ → G.Point := fun u ↦ φ (s * u)
  have hsu_mem : ∀ u ∈ Set.Icc 0 T₁, s * u ∈ Set.Icc 0 V := fun u hu ↦
    ⟨mul_nonneg hs hu.1,
     (mul_le_mul_of_nonneg_left hu.2 hs).trans_eq (mul_div_cancel₀ V hs_pos.ne')⟩
  have hf_tilde_cop : IsCopStrategy G s T₁ f_tilde := by
    refine isCopStrategy_iff_dist.mpr ⟨hs, hT₁_nonneg, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hd := hφ_lip.dist_le_mul (s * u₁) (hsu_mem u₁ hu₁) (s * u₂) (hsu_mem u₂ hu₂)
    calc dist (f_tilde u₁) (f_tilde u₂)
        ≤ 1 * dist (s * u₁) (s * u₂) := by simpa only [NNReal.coe_one] using hd
      _ = s * |u₁ - u₂| := by
          rw [one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs_pos]
  have hf_tilde_win : IsWinningStrategy G s T₁ f_tilde := by
    refine isWinningStrategy_iff.mpr ⟨hf_tilde_cop, fun g_tilde hg_tilde ↦ ?_⟩
    let g : ℝ → G.Point := fun t ↦ g_tilde (v t / s)
    have hvt_mem : ∀ t ∈ S, v t / s ∈ Set.Icc 0 T₁ := fun t ht ↦ by
      have hvt : v t ∈ Set.Icc 0 V := hv_img ▸ ⟨t, ht, rfl⟩
      exact ⟨div_nonneg hvt.1 hs_pos.le, div_le_div_of_nonneg_right hvt.2 hs_pos.le⟩
    have hg_rob : IsRobberStrategy G T₀ g := by
      refine isRobberStrategy_iff_dist.mpr ⟨hT₀, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      calc dist (g_tilde (v t₁ / s)) (g_tilde (v t₂ / s))
          ≤ |v t₁ / s - v t₂ / s| := hg_tilde.dist_le (hvt_mem t₁ ht₁) (hvt_mem t₂ ht₂)
        _ = |v t₁ - v t₂| / s := by rw [← sub_div, abs_div, abs_of_pos hs_pos]
        _ ≤ (s * |t₁ - t₂|) / s := div_le_div_of_nonneg_right (hv_lip t₁ ht₁ t₂ ht₂) hs_pos.le
        _ = |t₁ - t₂| := mul_div_cancel_left₀ _ hs_pos.ne'
    obtain ⟨t₀, ht₀, hcap⟩ := captures_iff.mp (hf.isWinningStrategy.captures hg_rob)
    refine captures_iff.mpr ⟨v t₀ / s, hvt_mem t₀ ht₀, ?_⟩
    dsimp only [f_tilde]
    rw [mul_div_cancel₀ (v t₀) hs_pos.ne', hφ_eq t₀ ht₀, hcap]
  exact (le_div_iff₀' hs_pos).mp
    (hf.le_of_isWinningTime (isWinningTime_iff.mpr ⟨f_tilde, hf_tilde_win⟩))

/-- Every optimal cop strategy `f` of speed `s` and horizon `T₀` on a metric graph with positive
infimal edge length has constant speed `s` (`HasConstantSpeedOnWith f (Set.Icc 0 T₀) s.toNNReal`)
on every subinterval of `[0, T₀]`. -/
theorem hasConstantSpeedOnWith_of_isOptimalStrategy {s T₀ : ℝ} {f : ℝ → G.Point}
    (hf : IsOptimalStrategy G s T₀ f) :
    HasConstantSpeedOnWith f (Set.Icc 0 T₀) s.toNNReal := by
  have hs : 0 ≤ s := hf.isCopStrategy.speed_nonneg
  have hvar : totalVariation G T₀ f = s * T₀ := totalVariation_eq_mul_of_isOptimalStrategy hf
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx.1 hy.2), Real.coe_toNNReal s hs]
  have hsub_le : ∀ {a b : ℝ}, 0 ≤ a → b ≤ T₀ →
      eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (s * (b - a)) := fun {a b} ha hb ↦
    eVariationOn_Icc_le_of_lipschitzOnWith hs
      (hf.isCopStrategy.lipschitzOnWith.mono (Set.Icc_subset_Icc ha hb))
  have hA_le := hsub_le le_rfl hx.2
  have hB_le := hsub_le hx.1 hy.2
  have hC_le := hsub_le hy.1 le_rfl
  have hA_fin : eVariationOn f (Set.Icc 0 x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA_le
  have hB_fin : eVariationOn f (Set.Icc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_le
  have hC_fin : eVariationOn f (Set.Icc y T₀) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC_le
  have hadd1 : eVariationOn f (Set.Icc 0 x) + eVariationOn f (Set.Icc x y) =
      eVariationOn f (Set.Icc 0 y) := by
    simpa only [Set.univ_inter] using
      eVariationOn.Icc_add_Icc f (s := Set.univ) hx.1 hxy (Set.mem_univ x)
  have hadd2 : eVariationOn f (Set.Icc 0 y) + eVariationOn f (Set.Icc y T₀) =
      eVariationOn f (Set.Icc 0 T₀) := by
    simpa only [Set.univ_inter] using
      eVariationOn.Icc_add_Icc f (s := Set.univ) hy.1 hy.2 (Set.mem_univ y)
  have hsum_real :
      (eVariationOn f (Set.Icc 0 x)).toReal + (eVariationOn f (Set.Icc x y)).toReal +
        (eVariationOn f (Set.Icc y T₀)).toReal = s * T₀ := by
    have hAB_fin : eVariationOn f (Set.Icc 0 y) ≠ ⊤ := by
      rw [← hadd1]; exact ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩
    rw [← ENNReal.toReal_add hA_fin hB_fin, hadd1, ← ENNReal.toReal_add hAB_fin hC_fin, hadd2,
      ← totalVariation_def, hvar]
  have hAr : (eVariationOn f (Set.Icc 0 x)).toReal ≤ s * (x - 0) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hs (sub_nonneg.mpr hx.1)))
  have hBr : (eVariationOn f (Set.Icc x y)).toReal ≤ s * (y - x) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hs (sub_nonneg.mpr hxy)))
  have hCr : (eVariationOn f (Set.Icc y T₀)).toReal ≤ s * (T₀ - y) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hC_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hs (sub_nonneg.mpr hy.2)))
  have hBr_eq : (eVariationOn f (Set.Icc x y)).toReal = s * (y - x) := by linarith
  rw [← hBr_eq, ENNReal.ofReal_toReal hB_fin]

end MaximalSpeedTheorem
end TotalVariation

/-! ### 5. Zero Total Time Spent at Each Point -/

section ZeroTimeAtPoint
variable {V BEdge Ray : Type*}

private lemma subset_iUnion_Icc_of_monotone :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (t : Fin (n + 1) → ℝ), Monotone t →
      Set.Icc (t 0) (t (Fin.last n)) ⊆ ⋃ i : Fin n, Set.Icc (t i.castSucc) (t i.succ)
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, _, _ => fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
  | n + 2, _, t, hmono => by
      intro x hx
      let m := n + 1
      have hunion : Set.Icc (t 0) (t (Fin.last (m + 1))) =
          Set.Icc (t 0) (t (Fin.last m).castSucc) ∪
            Set.Icc (t (Fin.last m).castSucc) (t (Fin.last (m + 1))) :=
        (Set.Icc_union_Icc_eq_Icc (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))).symm
      rw [hunion] at hx
      rcases hx with hx_left | hx_right
      · let t' : Fin (m + 1) → ℝ := fun k ↦ t k.castSucc
        have ht'_mono : Monotone t' := fun _ _ hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
          (subset_iUnion_Icc_of_monotone (Nat.succ_pos n) t' ht'_mono hx_left)
        exact Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩
      · exact Set.mem_iUnion.mpr ⟨Fin.last m, by simpa only [Fin.succ_last] using hx_right⟩

private lemma sum_fin_sub_telescope :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
      (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0
  | 0, _ => by simp
  | n + 1, t => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_sub_telescope n (fun k ↦ t k.castSucc)
      have hcongr : (∑ i : Fin n, (t i.castSucc.succ - t i.castSucc.castSucc)) =
          ∑ i : Fin n, (t i.succ.castSucc - t i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr, ih, Fin.succ_last]
      simp

/-- Along any cop strategy `f` of positive speed `s > 0` on `[0, T]` achieving maximal total
variation `totalVariation G T f = s * T` on a metric graph with positive infimal edge length,
the set of times in `[0, T]` at which `f` occupies any fixed point `x` has Lebesgue measure
zero. -/
theorem volume_preimage_singleton_eq_zero_of_totalVariation_eq_mul
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {s T : ℝ} {f : ℝ → G.Point} (hf : IsCopStrategy G s T f)
    (hvar : totalVariation G T f = s * T) (hs : 0 < s) (x : G.Point) :
    MeasureTheory.volume {t ∈ Set.Icc 0 T | f t = x} = 0 := by
  let A : Set ℝ := {t ∈ Set.Icc 0 T | f t = x}
  rcases eq_or_lt_of_le hf.time_nonneg with rfl | hT_pos
  · refine MeasureTheory.measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := (0 : ℝ)))
    exact Set.mem_singleton_iff.mpr (le_antisymm ht.1.2 ht.1.1)
  · have hA_closed : IsClosed A :=
      hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hA_fin : MeasureTheory.volume A ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono (fun _ ht ↦ ht.1))
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hsub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ T →
        dist (f u) (f v) + s * MeasureTheory.volume.real (Set.Icc u v ∩ A) ≤ s * (v - u) := by
      intro u v hu huv hv
      rcases (Set.Icc u v ∩ A).eq_empty_or_nonempty with hB_empty | hB_ne
      · rw [hB_empty, MeasureTheory.measureReal_empty, mul_zero, add_zero]
        simpa only [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] using
          hf.dist_le ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
      · have hB_comp : IsCompact (Set.Icc u v ∩ A) :=
          isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hA_closed) Set.inter_subset_left
        obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = sInf (Set.Icc u v ∩ A) := ⟨_, rfl⟩
        obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = sSup (Set.Icc u v ∩ A) := ⟨_, rfl⟩
        have ha : a ∈ Set.Icc u v ∩ A := ha_def ▸ hB_comp.sInf_mem hB_ne
        have hb : b ∈ Set.Icc u v ∩ A := hb_def ▸ hB_comp.sSup_mem hB_ne
        have hab : a ≤ b := ha_def ▸ csInf_le hB_comp.bddBelow hb
        have hB_sub : Set.Icc u v ∩ A ⊆ Set.Icc a b := fun t ht ↦
          ⟨ha_def ▸ csInf_le hB_comp.bddBelow ht, hb_def ▸ le_csSup hB_comp.bddAbove ht⟩
        have hvol_B : MeasureTheory.volume.real (Set.Icc u v ∩ A) ≤ b - a := by
          have hab_fin : MeasureTheory.volume (Set.Icc a b) ≠ ⊤ := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
          have hm := MeasureTheory.measureReal_mono hB_sub hab_fin
          have hIcc_real : MeasureTheory.volume.real (Set.Icc a b) = b - a := by
            rw [MeasureTheory.measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
          exact hm.trans_eq hIcc_real
        have hdu_a : dist (f u) (f a) ≤ s * (a - u) := by
          simpa only [abs_sub_comm u a, abs_of_nonneg (sub_nonneg.mpr ha.1.1)] using
            hf.dist_le ⟨hu, huv.trans hv⟩ ha.2.1
        have hdb_v : dist (f b) (f v) ≤ s * (v - b) := by
          simpa only [abs_sub_comm b v, abs_of_nonneg (sub_nonneg.mpr hb.1.2)] using
            hf.dist_le hb.2.1 ⟨hu.trans huv, hv⟩
        have htri : dist (f u) (f v) ≤ dist (f u) (f a) + dist (f b) (f v) :=
          calc dist (f u) (f v)
              ≤ dist (f u) (f a) + dist (f a) (f v) := dist_triangle _ _ _
            _ = dist (f u) (f a) + dist (f b) (f v) := by rw [ha.2.2, hb.2.2]
        have hs_vol := mul_le_mul_of_nonneg_left hvol_B hs.le
        linarith
    have hpart_le : totalVariation G T f ≤ s * T - s * MeasureTheory.volume.real A := by
      rw [totalVariation_eq_sSup_strictMono_partitions hT_pos hf.boundedVariationOn]
      refine csSup_le (strictMonoPartitionSums_nonempty hT_pos f) ?_
      rintro _ ⟨n, hn1, t, ht0, htT, hmono, rfl⟩
      have hA_cov : A ⊆ ⋃ i : Fin n, (Set.Icc (t i.castSucc) (t i.succ) ∩ A) := by
        intro y hy
        have hy_Icc : y ∈ Set.Icc (t 0) (t (Fin.last n)) := by rw [ht0, htT]; exact hy.1
        obtain ⟨i, hi⟩ :=
          Set.mem_iUnion.mp (subset_iUnion_Icc_of_monotone hn1 t hmono.monotone hy_Icc)
        exact Set.mem_iUnion.mpr ⟨i, hi, hy⟩
      have hvol_sum_enn : MeasureTheory.volume A ≤
          ∑ i : Fin n, MeasureTheory.volume (Set.Icc (t i.castSucc) (t i.succ) ∩ A) :=
        (MeasureTheory.measure_mono hA_cov).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
      have hfin_i : ∀ i : Fin n,
          MeasureTheory.volume (Set.Icc (t i.castSucc) (t i.succ) ∩ A) ≠ ⊤ := fun _ ↦
        ne_top_of_le_ne_top hA_fin (MeasureTheory.measure_mono Set.inter_subset_right)
      have hvol_sum_real : MeasureTheory.volume.real A ≤
          ∑ i : Fin n, MeasureTheory.volume.real (Set.Icc (t i.castSucc) (t i.succ) ∩ A) := by
        have hm := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_i i) hvol_sum_enn
        rwa [ENNReal.toReal_sum fun i _ ↦ hfin_i i] at hm
      have hsum_bound :
          (∑ i : Fin n, dist (f (t i.castSucc)) (f (t i.succ))) +
            s * ∑ i : Fin n, MeasureTheory.volume.real (Set.Icc (t i.castSucc) (t i.succ) ∩ A) ≤
          s * T := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ i : Fin n, (dist (f (t i.castSucc)) (f (t i.succ)) +
              s * MeasureTheory.volume.real (Set.Icc (t i.castSucc) (t i.succ) ∩ A))
            ≤ ∑ i : Fin n, s * (t i.succ - t i.castSucc) :=
              Finset.sum_le_sum fun i _ ↦ hsub
                (ht0 ▸ hmono.monotone (Fin.zero_le _))
                (hmono.monotone (Fin.castSucc_le_succ i))
                (htT ▸ hmono.monotone (Fin.le_last _))
          _ = s * ∑ i : Fin n, (t i.succ - t i.castSucc) := (Finset.mul_sum _ _ _).symm
          _ = s * T := by rw [sum_fin_sub_telescope n t, htT, ht0, sub_zero]
      have hs_vol_sum := mul_le_mul_of_nonneg_left hvol_sum_real hs.le
      linarith
    rw [hvar] at hpart_le
    have hs_vol_le : s * MeasureTheory.volume.real A ≤ 0 := by linarith
    have hvol_real_zero : MeasureTheory.volume.real A = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hs_vol_le hs) MeasureTheory.measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (MeasureTheory.volume A)).mp hvol_real_zero).resolve_right
      hA_fin

/-- In any optimal cop strategy of positive speed `s > 0` on a metric graph with positive infimal
edge length, the cop spends zero total Lebesgue time at each point `x : G.Point`. -/
theorem volume_preimage_singleton_eq_zero_of_isOptimalStrategy
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {s T₀ : ℝ} {f : ℝ → G.Point} (hf : IsOptimalStrategy G s T₀ f) (hs : 0 < s) (x : G.Point) :
    MeasureTheory.volume {t ∈ Set.Icc 0 T₀ | f t = x} = 0 :=
  volume_preimage_singleton_eq_zero_of_totalVariation_eq_mul hf.isCopStrategy
    (totalVariation_eq_mul_of_isOptimalStrategy hf) hs x

/-- On any nontrivial metric graph with positive infimal edge length, every optimal cop strategy
spends zero total Lebesgue time at each point `x : G.Point`. -/
theorem volume_preimage_singleton_eq_zero_of_isOptimalStrategy_nontrivial
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Nontrivial G.Point] {s T₀ : ℝ} {f : ℝ → G.Point} (hf : IsOptimalStrategy G s T₀ f)
    (x : G.Point) :
    MeasureTheory.volume {t ∈ Set.Icc 0 T₀ | f t = x} = 0 :=
  volume_preimage_singleton_eq_zero_of_isOptimalStrategy hf
    (isWinningTime_iff.mpr ⟨f, hf.isWinningStrategy⟩).speed_pos_of_nontrivial x

end ZeroTimeAtPoint

end Papers.arxiv_2512_18468
