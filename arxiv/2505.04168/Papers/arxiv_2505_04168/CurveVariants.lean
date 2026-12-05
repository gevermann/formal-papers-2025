module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04168.NonlocalExtensions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-! # Principal Curve Variants: Loops and Multiple Curves
Section 5.1 (`arXiv:2505.04168`, `main.tex:1864-1927`): closed-loop principal curves
(`IsLoopCurve`, `IsPPCMinimizerLoop`, `exists_isPPCMinimizer_loop`), discrete loop objective,
Hamiltonian-cycle ordering, discrete-to-continuum convergence for loops
(`discrete_to_continuum_loop`), and multiple penalized principal curves (`ppcMultiple`,
`IsPPCMultipleMinimizer`, `exists_ppcMultiple_minimizer`) under standard Lean axioms. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped NNReal ENNReal unitInterval Topology

private lemma isBoundedUnder_ge_zero {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr (Eventually.of_forall hf)⟩
private lemma isBoundedUnder_le_const {f : ℕ → ℝ} {B : ℝ} (h : ∀ k, f k ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop f := ⟨B, eventually_map.mpr (Eventually.of_forall h)⟩
private lemma one_div_add_one_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by positivity)
private lemma tendsto_add_one_div (M : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ M + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 M) := by
  simpa using (tendsto_const_nhds (x := M)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
private lemma exists_minimizing_seq {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (P : α → Prop)
    (hex : ∃ a, P a) : ∃ (m : ℝ) (a : ℕ → α), (∀ x, P x → m ≤ f x) ∧
      ∀ n : ℕ, P (a n) ∧ f (a n) < m + 1 / ((n : ℝ) + 1) := by
  let S : Set ℝ := {r | ∃ x, P x ∧ f x = r}; obtain ⟨x₀, hx₀⟩ := hex
  have hS : S.Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  choose x hx hlt using fun n : ℕ ↦
    let ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt hS
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    (⟨x, hx, h⟩ : ∃ x, P x ∧ f x < sInf S + 1 / ((n : ℝ) + 1))
  exact ⟨sInf S, x, fun z hz ↦ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ hf _⟩ ⟨z, hz, rfl⟩,
    fun n ↦ ⟨hx n, hlt n⟩⟩

section Loops

/-- A curve `γ : C(I, X)` is a closed loop if `γ 0 = γ 1` (`main.tex:1869`). -/
def IsLoopCurve {X : Type*} [TopologicalSpace X] (γ : C(I, X)) : Prop := γ 0 = γ 1

/-- Definitional unfolding of `IsLoopCurve`. -/
theorem isLoopCurve_def {X : Type*} [TopologicalSpace X] (γ : C(I, X)) :
    IsLoopCurve γ = (γ 0 = γ 1) := by rfl

/-- Characterization of `IsLoopCurve`. -/
theorem isLoopCurve_iff {X : Type*} [TopologicalSpace X] (γ : C(I, X)) :
    IsLoopCurve γ ↔ γ 0 = γ 1 := by rfl

/-- Principal loop curve minimizer (`main.tex:1882-1884`). -/
def IsPPCMinimizerLoop {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (γ : C(I, X)) : Prop :=
  IsACCurve γ ∧ IsLoopCurve γ ∧ ∀ η : C(I, X), IsACCurve η → IsLoopCurve η → ppc Λ β γ ≤ ppc Λ β η

/-- Definitional unfolding of `IsPPCMinimizerLoop`. -/
theorem isPPCMinimizerLoop_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (γ : C(I, X)) : IsPPCMinimizerLoop Λ β γ = (IsACCurve γ
      ∧ IsLoopCurve γ ∧ ∀ η, IsACCurve η → IsLoopCurve η → ppc Λ β γ ≤ ppc Λ β η) := by rfl

/-- Characterization of `IsPPCMinimizerLoop`. -/
theorem isPPCMinimizerLoop_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (γ : C(I, X)) : IsPPCMinimizerLoop Λ β γ ↔ IsACCurve γ ∧
      IsLoopCurve γ ∧ ∀ η, IsACCurve η → IsLoopCurve η → ppc Λ β γ ≤ ppc Λ β η := by rfl

/-- Existence of constant-speed loop principal curve minimizers (`main.tex:1877-1885`). -/
theorem exists_isPPCMinimizer_loop {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 < β) :
    ∃ γ : C(I, X), HasConstSpeed γ ∧ IsPPCMinimizerLoop Λ β γ :=
  let ⟨x₀⟩ := Λ.nonempty
  let ⟨γ, hcs, hac, hloop, hmin⟩ := exists_constSpeed_minimizer_of_closed Λ hβ (P := IsLoopCurve)
    (fun hη h ↦ (constSpeedReparam_zero hη).trans (h.trans (constSpeedReparam_one hη).symm))
    (fun hP hlim ↦ tendsto_nhds_unique ((continuous_eval_const 0).tendsto _ |>.comp hlim)
      (((continuous_eval_const 1).tendsto _ |>.comp hlim).congr fun _ ↦ (hP _).symm))
    ⟨.const I x₀, isACCurve_const x₀, rfl⟩
  ⟨γ, hcs, hac, hloop, hmin⟩

/-- Closed polygonal arc length `discreteLen knots + dist (knots K) (knots 0)`
(`main.tex:1888-1889`). -/
noncomputable def discreteLoopLen {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : ℝ := discreteLen knots + dist (knots (Fin.last K)) (knots 0)

/-- Definitional unfolding of `discreteLoopLen`. -/
theorem discreteLoopLen_def {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    (discreteLoopLen (X := X) (K := K)) =
      fun knots ↦ discreteLen knots + dist (knots (Fin.last K)) (knots 0) := by rfl

/-- Characterization of `discreteLoopLen` applied to `knots`. -/
@[simp] theorem discreteLoopLen_apply {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) :
    discreteLoopLen knots = discreteLen knots + dist (knots (Fin.last K)) (knots 0) := by rfl

/-- Nonnegativity of `discreteLoopLen`. -/
theorem discreteLoopLen_nonneg {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : 0 ≤ discreteLoopLen knots :=
  add_nonneg (discreteLen_nonneg knots) dist_nonneg

/-- Closed polygonal length of a constant knot tuple is `0`. -/
theorem discreteLoopLen_const {X : Type*} [PseudoMetricSpace X] {K : ℕ} (x : X) :
    discreteLoopLen (fun _ : Fin (K + 1) ↦ x) = 0 := by simp [discreteLoopLen_apply]

/-- Continuity of `discreteLoopLen`. -/
@[fun_prop] theorem continuous_discreteLoopLen {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    Continuous (discreteLoopLen (X := X) (K := K)) := discreteLoopLen_def (X := X) (K := K) ▸
  continuous_discreteLen.add ((continuous_apply (Fin.last K)).dist (continuous_apply 0))

/-- Discrete penalized principal loop objective (`main.tex:1886-1890`). -/
noncomputable def ppcLoopDiscrete {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) : ℝ :=
  ppcFitSet Λ (Set.range knots) + β * discreteLoopLen knots

/-- Definitional unfolding of `ppcLoopDiscrete`. -/
theorem ppcLoopDiscrete_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} : (ppcLoopDiscrete Λ β (K := K)) =
      fun knots ↦ ppcFitSet Λ (Set.range knots) + β * discreteLoopLen knots := by rfl

/-- Characterization of `ppcLoopDiscrete` applied to `knots`. -/
@[simp] theorem ppcLoopDiscrete_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) : ppcLoopDiscrete Λ β
      knots = ppcFitSet Λ (Set.range knots) + β * discreteLoopLen knots := by rfl

/-- Nonnegativity of `ppcLoopDiscrete` for `0 ≤ β`. -/
theorem ppcLoopDiscrete_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} (knots : Fin (K + 1) → X) :
    0 ≤ ppcLoopDiscrete Λ β knots :=
  add_nonneg (ppcFitSet_nonneg Λ _) (mul_nonneg hβ (discreteLoopLen_nonneg knots))

/-- Continuity of `ppcLoopDiscrete`. -/
@[fun_prop] theorem continuous_ppcLoopDiscrete {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} :
    Continuous (ppcLoopDiscrete Λ β (K := K)) := ppcLoopDiscrete_def Λ β ▸
  (continuous_ppcFitSet_range Λ).add (continuous_const.mul continuous_discreteLoopLen)

/-- Existence of a minimizer for the discrete penalized principal loop objective. -/
theorem exists_ppcLoopDiscrete_minimizer {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (K : ℕ) :
    ∃ knots_star : Fin (K + 1) → X, IsMinOn (ppcLoopDiscrete Λ β) Set.univ knots_star :=
  let ⟨x₀⟩ := Λ.nonempty
  let ⟨k, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨fun _ ↦ x₀, trivial⟩
    (continuous_ppcLoopDiscrete Λ β).continuousOn
  ⟨k, hm⟩

private lemma hamiltonianCycleOrder_ex {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : ∃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (K + 1)))),
      ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (K + 1)))),
        discreteLoopLen (knots ∘ π) ≤ discreteLoopLen (knots ∘ τ) :=
  Finset.univ.exists_min_image (fun π : Equiv.Perm (Fin (K + 1)) ↦ discreteLoopLen (knots ∘ π))
    Finset.univ_nonempty

/-- Minimum-length Hamiltonian cycle permutation on `K + 1` knots (`main.tex:1890-1892`). -/
noncomputable def hamiltonianCycleOrder {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : Equiv.Perm (Fin (K + 1)) :=
  Classical.choose (hamiltonianCycleOrder_ex knots)

/-- Minimality of `hamiltonianCycleOrder` over all knot permutations. -/
theorem hamiltonianCycleOrder_isMin {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (π : Equiv.Perm (Fin (K + 1))) :
    discreteLoopLen (knots ∘ hamiltonianCycleOrder knots) ≤ discreteLoopLen (knots ∘ π) :=
  (Classical.choose_spec (hamiltonianCycleOrder_ex knots)).2 π (Finset.mem_univ π)

/-- Reordering knots by `hamiltonianCycleOrder` does not increase `discreteLoopLen`. -/
theorem discreteLoopLen_hamiltonianCycleOrder_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) :
    discreteLoopLen (knots ∘ hamiltonianCycleOrder knots) ≤ discreteLoopLen knots :=
  hamiltonianCycleOrder_isMin knots 1

/-- Closed knot tuple obtained by closing `knots` back to `knots 0`. -/
def loopKnots {X : Type*} {K : ℕ} (knots : Fin (K + 1) → X) : Fin (K + 2) → X :=
  Fin.snoc knots (knots 0)

/-- Definitional unfolding of `loopKnots`. -/
theorem loopKnots_def {X : Type*} {K : ℕ} (knots : Fin (K + 1) → X) :
    loopKnots knots = Fin.snoc knots (knots 0) := by rfl

private lemma discreteLen_loopKnots {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : discreteLen (loopKnots knots) = discreteLoopLen knots := by
  rw [discreteLen_apply, discreteLoopLen_apply, discreteLen_apply, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by simp [loopKnots, ← Fin.castSucc_succ])
    (by simp [loopKnots])

/-- Constant-speed closed piecewise-geodesic interpolation of `knots`. -/
noncomputable def loopInterp {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : C(I, X) :=
  constSpeedReparam (piecewiseGeodesic (loopKnots knots))

/-- Definitional unfolding of `loopInterp`. -/
theorem loopInterp_def {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) :
    loopInterp knots = constSpeedReparam (piecewiseGeodesic (loopKnots knots)) := by rfl

private lemma loopInterp_isLoopCurve {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : IsLoopCurve (loopInterp knots) := by
  dsimp only [loopInterp]; rw [IsLoopCurve, constSpeedReparam_piecewiseGeodesic_zero
    (Nat.succ_pos K), constSpeedReparam_piecewiseGeodesic_last (Nat.succ_pos K)]; simp [loopKnots]

private lemma loopInterp_curveLen {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : curveLen (loopInterp knots) = discreteLoopLen knots := by
  dsimp only [loopInterp]; rw [constSpeedReparam_curveLen (piecewiseGeodesic_isACCurve _),
    piecewiseGeodesic_curveLen, ← discreteLen_apply, discreteLen_loopKnots]

private lemma ppc_loopInterp_le {X : Type*} [MetricSpace X] [CompactSpace X] [IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ}
    (knots : Fin (K + 1) → X) : ppc Λ β (loopInterp knots) ≤ ppcLoopDiscrete Λ β knots := by
  rw [ppcLoopDiscrete_apply]; refine ppc_le_of_range_curveLen Λ β knots (fun _ ⟨k, hk⟩ ↦ ?_)
    (loopInterp_curveLen knots); dsimp only [loopInterp]
  rw [constSpeedReparam_range (piecewiseGeodesic_isACCurve _)]
  exact ⟨knotTime k.castSucc, by simp [← hk, piecewiseGeodesic_knot, loopKnots]⟩

/-- Discrete-to-continuum convergence for principal loop minimizers (`main.tex:1886-1892`). -/
theorem discrete_to_continuum_loop {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {β : ℝ} (hβ : 0 < β) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {knots_star : ∀ n, Fin (M n + 1) → X}
    (hmin : ∀ n, IsMinOn (ppcLoopDiscrete (Λ n) β) Set.univ (knots_star n)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧ IsLoopCurve γ₀ ∧
      Tendsto ((fun n ↦ loopInterp (knots_star n)) ∘ φ) atTop (𝓝 γ₀) ∧
      IsPPCMinimizerLoop Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (loopInterp (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ →
      Tendsto ((fun n ↦ loopInterp (knots_star n)) ∘ φ) atTop (𝓝 γ₀) → IsACCurve γ₀ →
      IsPPCMinimizerLoop Λ₀ β γ₀ ∧ HasConstSpeed γ₀ ∧
        Tendsto (fun k ↦ curveLen (loopInterp (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) := by
  let D := Metric.diam (Set.univ : Set X); obtain ⟨x₀⟩ := Λ₀.nonempty
  have hmain := discrete_to_continuum_constSpeed_main hΛ hβ (P := IsLoopCurve)
    (fun n ↦ constSpeedReparam_hasConstSpeed (piecewiseGeodesic_isACCurve _))
    (fun n ↦ ppcLoopDiscrete_nonneg (Λ n) hβ.le _)
    (fun n ↦ (hmin n (mem_univ (fun _ : Fin (M n + 1) ↦ x₀))).trans <| by
      rw [ppcLoopDiscrete_apply, discreteLoopLen_const, mul_zero, add_zero, Set.range_const]
      exact ppcFitSet_le_diam_sq _ _)
    (fun n ↦ ppc_loopInterp_le (Λ n) β _)
    (fun n ↦ (loopInterp_curveLen (knots_star n)).symm ▸ ppcLoopDiscrete_apply (Λ n) β _ ▸
      le_add_of_nonneg_left (ppcFitSet_nonneg _ _))
    (fun {_ _} _ hlim ↦ tendsto_nhds_unique ((continuous_eval_const 0).tendsto _ |>.comp hlim)
      (((continuous_eval_const 1).tendsto _ |>.comp hlim).congr fun _ ↦
        (loopInterp_isLoopCurve (knots_star _)).symm))
    (fun φ _ hφ _ _ η hη hη_loop ↦ by
      have hMφ := hM.comp hφ.tendsto_atTop; let η_hat := constSpeedReparam η
      have hη_hat := constSpeedReparam_hasConstSpeed hη
      have hev_eq : (fun k ↦ ppcLoopDiscrete (Λ (φ k)) β (sampleKnots η_hat (M (φ k)))) =ᶠ[atTop]
          (fun k ↦ ppcDiscrete (Λ (φ k)) β (sampleKnots η_hat (M (φ k)))) := by
        filter_upwards [hMφ.eventually_ge_atTop 1] with k (hk : 0 < M (φ k))
        rw [ppcLoopDiscrete_apply, ppcDiscrete_apply, discreteLoopLen_apply, sampleKnots_apply,
          sampleKnots_apply, knotTime_last hk, knotTime_zero hk,
          ← (constSpeedReparam_zero hη).trans (hη_loop.trans (constSpeedReparam_one hη).symm),
          dist_self, add_zero]
      have hbdd_samp : IsBoundedUnder (· ≤ ·) atTop
          (fun k ↦ ppcLoopDiscrete (Λ (φ k)) β (sampleKnots η_hat (M (φ k)))) :=
        isBoundedUnder_le_const (B := D ^ 2 + β * (curveLen η_hat + D)) fun k ↦ by
          rw [ppcLoopDiscrete_apply, discreteLoopLen_apply]
          have hd : dist (sampleKnots η_hat (M (φ k)) (Fin.last (M (φ k))))
              (sampleKnots η_hat (M (φ k)) 0) ≤ D :=
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
          linarith [ppcFitSet_le_diam_sq (Λ (φ k)) (Set.range (sampleKnots η_hat (M (φ k)))),
            mul_le_mul_of_nonneg_left (add_le_add (discreteLen_sampleKnots_le hη_hat (M (φ k)))
              hd) hβ.le]
      exact (((limsup_le_limsup (Eventually.of_forall fun k ↦ hmin (φ k) (mem_univ _))
        (isBoundedUnder_ge_zero fun k ↦
          ppcLoopDiscrete_nonneg (Λ (φ k)) hβ.le _).isCoboundedUnder_le hbdd_samp).trans_eq
        (limsup_congr hev_eq)).trans (discrete_to_continuum_step2 (hΛ.comp hφ.tendsto_atTop)
          hβ.le hMφ hη_hat)).trans_eq (ppc_constSpeedReparam Λ₀ β hη))
  exact ⟨let ⟨φ, γ₀, hφ, hcs₀, hloop₀, hlim, hmin₀, hlen₀⟩ := hmain.1
      ⟨φ, γ₀, hφ, hcs₀, hloop₀, hlim, ⟨hcs₀.isACCurve, hloop₀, hmin₀⟩, hlen₀⟩,
    fun φ γ₀ hφ hlim hac₀ ↦ let ⟨hloop₀, hmin₀, hcs₀, hlen₀⟩ := hmain.2 φ γ₀ hφ hlim hac₀
      ⟨⟨hac₀, hloop₀, hmin₀⟩, hcs₀, hlen₀⟩⟩

end Loops

section MultipleCurves

/-- Multiple penalized principal curves objective (`main.tex:1900-1904`). -/
noncomputable def ppcMultiple {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} (γs : Fin (M + 1) → C(I, X)) : ℝ :=
  ppcFitSet Λ (⋃ i, Set.range (γs i)) + β * ∑ i, curveLen (γs i) + β' * (M + 1 : ℝ)

/-- Definitional unfolding of `ppcMultiple`. -/
theorem ppcMultiple_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} : (ppcMultiple Λ β β' (M := M)) = fun γs ↦
      ppcFitSet Λ (⋃ i, Set.range (γs i)) + β * ∑ i, curveLen (γs i) + β' * (M + 1 : ℝ) := by rfl

/-- Characterization of `ppcMultiple` applied to `γs`. -/
@[simp] theorem ppcMultiple_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} (γs : Fin (M + 1) → C(I, X)) : ppcMultiple Λ β
      β' γs = ppcFitSet Λ (⋃ i, Set.range (γs i)) + β * ∑ i, curveLen (γs i) +
      β' * (M + 1 : ℝ) := by rfl

/-- Nonnegativity of `ppcMultiple` for `0 ≤ β` and `0 ≤ β'`. -/
theorem ppcMultiple_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') {M : ℕ}
    (γs : Fin (M + 1) → C(I, X)) : 0 ≤ ppcMultiple Λ β β' γs := ppcMultiple_apply Λ β β' γs ▸
  add_nonneg (add_nonneg (ppcFitSet_nonneg Λ _) (mul_nonneg hβ (Finset.sum_nonneg
    fun _ _ ↦ curveLen_nonneg _))) (mul_nonneg hβ' (by positivity))

/-- Minimizer of the multiple penalized principal curves objective (`main.tex:1900-1904`). -/
def IsPPCMultipleMinimizer {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} (γs : Fin (M + 1) → C(I, X)) : Prop :=
  (∀ i, IsACCurve (γs i)) ∧ ∀ (N : ℕ) (ηs : Fin (N + 1) → C(I, X)), (∀ j, IsACCurve (ηs j)) →
    ppcMultiple Λ β β' γs ≤ ppcMultiple Λ β β' ηs

/-- Definitional unfolding of `IsPPCMultipleMinimizer`. -/
theorem isPPCMultipleMinimizer_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} (γs : Fin (M + 1) → C(I, X)) :
    IsPPCMultipleMinimizer Λ β β' γs = ((∀ i, IsACCurve (γs i)) ∧ ∀ (N : ℕ)
      (ηs : Fin (N + 1) → C(I, X)), (∀ j, IsACCurve (ηs j)) →
        ppcMultiple Λ β β' γs ≤ ppcMultiple Λ β β' ηs) := by rfl

/-- Characterization of `IsPPCMultipleMinimizer`. -/
theorem isPPCMultipleMinimizer_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} (γs : Fin (M + 1) → C(I, X)) :
    IsPPCMultipleMinimizer Λ β β' γs ↔ (∀ i, IsACCurve (γs i)) ∧ ∀ (N : ℕ)
      (ηs : Fin (N + 1) → C(I, X)), (∀ j, IsACCurve (ηs j)) →
        ppcMultiple Λ β β' γs ≤ ppcMultiple Λ β β' ηs := by rfl

private lemma ppcMultiple_constSpeed {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β β' : ℝ) {M : ℕ} {f : Fin (M + 1) → C(I, X)}
    (hf : ∀ i, IsACCurve (f i)) :
    ppcMultiple Λ β β' (fun i ↦ constSpeedReparam (f i)) = ppcMultiple Λ β β' f := by
  rw [ppcMultiple_apply, ppcMultiple_apply]; simp_rw [constSpeedReparam_range (hf _)]
  congr 3; exact Finset.sum_congr rfl fun i _ ↦ constSpeedReparam_curveLen (hf i)

private lemma exists_subseq_forall_fin {X : Type*} [MetricSpace X] [CompactSpace X] (m : ℕ)
    (seq : ℕ → Fin m → C(I, X)) (hcs : ∀ k i, HasConstSpeed (seq k i)) {B : ℝ}
    (hbdd : ∀ k i, curveLen (seq k i) ≤ B) : ∃ (φ : ℕ → ℕ) (g : Fin m → C(I, X)),
      StrictMono φ ∧ (∀ i, IsACCurve (g i)) ∧
        ∀ i, Tendsto (fun k ↦ seq (φ k) i) atTop (𝓝 (g i)) := by
  induction m with
  | zero => exact ⟨id, Fin.elim0, strictMono_id, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨φ₁, g₁, hφ₁, hac₁, hlim₁⟩ := ih (fun k i ↦ seq k i.castSucc)
      (fun k i ↦ hcs k i.castSucc) (fun k i ↦ hbdd k i.castSucc)
    obtain ⟨φ₂, glast, hφ₂, hac_last, hlim_last, _⟩ := curveLen_compact_of_constSpeed_bdd
      (fun k ↦ seq (φ₁ k) (Fin.last m)) (fun k ↦ hcs (φ₁ k) (Fin.last m))
      ⟨B, by rintro _ ⟨k, rfl⟩; exact hbdd (φ₁ k) (Fin.last m)⟩
    exact ⟨φ₁ ∘ φ₂, Fin.snoc g₁ glast, hφ₁.comp hφ₂,
      Fin.lastCases (by simpa using hac_last) fun j ↦ by simpa using hac₁ j,
      Fin.lastCases (by simpa [Function.comp_def] using hlim_last) fun j ↦ by
        simpa [Function.comp_def] using (hlim₁ j).comp hφ₂.tendsto_atTop⟩

private lemma ppcFitSet_tendsto_iUnion {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {m : ℕ} (hm : 0 < m)
    {seq : ℕ → Fin m → C(I, X)} {g : Fin m → C(I, X)}
    (hlim : ∀ i, Tendsto (fun k ↦ seq k i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ppcFitSet Λ (⋃ i, Set.range (seq k i))) atTop
      (𝓝 (ppcFitSet Λ (⋃ i, Set.range (g i)))) := by
  let j (t : I) : Fin m := ⟨min ⌊(m : ℝ) * t⌋₊ (m - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm one_pos)⟩
  let s (t : I) : I := projIcc 0 1 zero_le_one (2 * ((m : ℝ) * t - (j t : ℝ)) - 1 / 2)
  let pack (f : Fin m → C(I, X)) (t : I) : X := f (j t) (s t)
  have hrg (f : Fin m → C(I, X)) : Set.range (pack f) = ⋃ i, Set.range (f i) :=
    Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact mem_iUnion.mpr ⟨j t, Set.mem_range_self _⟩)
      (by simp only [Set.subset_def, mem_iUnion, Set.mem_range]; rintro _ ⟨i, u, rfl⟩
          have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have him : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast i.2
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
          let t : I := ⟨((i : ℝ) + (1 / 4 + (u : ℝ) / 2)) / m, ⟨div_nonneg
            (by linarith [u.2.1]) hm0.le, (div_le_one hm0).mpr (by linarith [u.2.1, u.2.2])⟩⟩
          have hmul : (m : ℝ) * t = (i : ℝ) + (1 / 4 + (u : ℝ) / 2) := mul_div_cancel₀ _ hm0.ne'
          have hf : ⌊(m : ℝ) * t⌋₊ = i.1 := by
            rw [hmul, Nat.floor_eq_iff (by linarith [u.2.1])]
            exact ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
          have hj : j t = i :=
            Fin.ext (by dsimp [j]; rw [hf]; exact min_eq_left (Nat.le_pred_of_lt i.2))
          have hs : s t = u := by
            dsimp [s]; rw [hj, hmul, show 2 * ((i : ℝ) + (1 / 4 + (u : ℝ) / 2) - (i : ℝ)) -
              1 / 2 = (u : ℝ) by ring]; exact Set.projIcc_of_mem zero_le_one u.2
          exact ⟨t, by simp [pack, hj, hs]⟩)
  simpa only [ppcFitFun_eq_ppcFitSet, hrg] using ppcFitFun_tendsto_of_tendsto (Λ := fun _ ↦ Λ)
    tendsto_const_nhds (γ := fun k ↦ pack (seq k)) (γ₀ := pack g) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i ↦
        Metric.tendsto_nhds.mp (hlim i) ε hε)
      exact ⟨N, fun n hn t ↦ (ContinuousMap.dist_lt_iff hε).mp (hN n hn (j t)) (s t)⟩

/-- Existence of constant-speed minimizers for the multiple penalized principal curves problem
(`main.tex:1914-1926`). -/
theorem exists_ppcMultiple_minimizer {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β β' : ℝ}
    (hβ : 0 < β) (hβ' : 0 < β') : ∃ (M : ℕ) (γs : Fin (M + 1) → C(I, X)),
      (∀ i, HasConstSpeed (γs i)) ∧ IsPPCMultipleMinimizer Λ β β' γs := by
  let D := Metric.diam (Set.univ : Set X); obtain ⟨x₀⟩ := Λ.nonempty
  obtain ⟨m, p_seq, hm_le, hp_spec⟩ := exists_minimizing_seq
    (fun p : Σ M : ℕ, Fin (M + 1) → C(I, X) ↦ ppcMultiple Λ β β' p.2)
    (fun p ↦ ppcMultiple_nonneg Λ hβ.le hβ'.le p.2) (fun p ↦ ∀ i, IsACCurve (p.2 i))
    ⟨⟨0, fun _ ↦ .const I x₀⟩, fun _ ↦ isACCurve_const x₀⟩
  have hm_bdd : m ≤ D ^ 2 + β' := (hm_le ⟨0, fun _ ↦ .const I x₀⟩
    (fun _ ↦ isACCurve_const x₀)).trans (by
      rw [ppcMultiple_apply]; simp only [Nat.cast_zero, zero_add, mul_one, curveLen_const,
        Finset.sum_const_zero, mul_zero, add_zero]
      exact add_le_add (ppcFitSet_le_diam_sq _ _) le_rfl)
  let γ_seq : ∀ n, Fin ((p_seq n).1 + 1) → C(I, X) :=
    fun n i ↦ constSpeedReparam ((p_seq n).2 i)
  have hγ_cs : ∀ n i, HasConstSpeed (γ_seq n i) :=
    fun n i ↦ constSpeedReparam_hasConstSpeed ((hp_spec n).1 i)
  have hγ_lt : ∀ n, ppcMultiple Λ β β' (γ_seq n) < m + 1 / ((n : ℝ) + 1) :=
    fun n ↦ (ppcMultiple_constSpeed Λ β β' (hp_spec n).1).symm ▸ (hp_spec n).2
  let K_max : ℕ := Nat.ceil ((D ^ 2 + β' + 1) / β') + 1
  obtain ⟨k₀, hinf⟩ := Finite.exists_infinite_fiber fun n ↦
    (⟨(p_seq n).1, show (p_seq n).1 < K_max from by
      have h2 : β' * ((p_seq n).1 + 1 : ℝ) ≤ ppcMultiple Λ β β' (γ_seq n) :=
        ppcMultiple_apply Λ β β' _ ▸ le_add_of_nonneg_left (add_nonneg (ppcFitSet_nonneg Λ _)
          (mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ curveLen_nonneg _)))
      have hlt : ((p_seq n).1 + 1 : ℝ) < (D ^ 2 + β' + 1) / β' :=
        (lt_div_iff₀' hβ').mpr (by linarith [h2, hγ_lt n, one_div_add_one_le_one n, hm_bdd])
      exact_mod_cast (show ((p_seq n).1 : ℝ) < (K_max : ℝ) by
        dsimp [K_max]; push_cast; linarith [Nat.le_ceil ((D ^ 2 + β' + 1) / β')])⟩ : Fin K_max)
  let M₀ : ℕ := k₀.1
  have hinf_M₀ : {n : ℕ | (p_seq n).1 = M₀}.Infinite :=
    (Set.infinite_coe_iff.mp hinf).mono fun _ hn ↦ by simpa [M₀, Fin.ext_iff] using hn
  let ψ := Nat.nth (fun n ↦ (p_seq n).1 = M₀)
  have hψ_eq : ∀ k, (p_seq (ψ k)).1 = M₀ := fun k ↦ Nat.nth_mem_of_infinite hinf_M₀ k
  let seq : ℕ → Fin (M₀ + 1) → C(I, X) :=
    fun k i ↦ γ_seq (ψ k) (Fin.cast (congrArg (· + 1) (hψ_eq k).symm) i)
  have hseq_eq : ∀ k, ppcMultiple Λ β β' (seq k) = ppcMultiple Λ β β' (γ_seq (ψ k)) := fun k ↦ by
    let e : Fin (M₀ + 1) ≃ Fin ((p_seq (ψ k)).1 + 1) :=
      finCongr (congrArg (· + 1) (hψ_eq k).symm)
    rw [ppcMultiple_apply, ppcMultiple_apply, show (⋃ i, Set.range (seq k i)) =
        ⋃ j, Set.range (γ_seq (ψ k) j) by ext x; simp only [mem_iUnion, seq]; exact
        ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, (Fin.ext rfl : Fin.cast (congrArg
          (· + 1) (hψ_eq k).symm) (e.symm j) = j) ▸ hj⟩⟩,
      Fintype.sum_equiv e (fun i ↦ curveLen (seq k i)) (fun j ↦ curveLen (γ_seq (ψ k) j))
        fun _ ↦ rfl, (hψ_eq k).symm]
  have hseq_len_bdd : ∀ k i, curveLen (seq k i) ≤ (m + 1) / β :=
    fun k i ↦ (le_div_iff₀' hβ).mpr <| by
      have hs := Finset.single_le_sum (fun j _ ↦ curveLen_nonneg (seq k j)) (Finset.mem_univ i)
      have h2 : β * curveLen (seq k i) ≤ ppcMultiple Λ β β' (seq k) := by
        rw [ppcMultiple_apply]
        linarith [mul_le_mul_of_nonneg_left hs hβ.le,
          ppcFitSet_nonneg Λ (⋃ j, Set.range (seq k j)),
          mul_nonneg hβ'.le (show (0 : ℝ) ≤ M₀ + 1 by positivity)]
      linarith [h2, hseq_eq k, hγ_lt (ψ k), one_div_add_one_le_one (ψ k)]
  obtain ⟨φ, g, hφ, hg_ac, hg_lim⟩ :=
    exists_subseq_forall_fin (M₀ + 1) seq (fun k i ↦ hγ_cs (ψ k) _) hseq_len_bdd
  have hfit_lim := ppcFitSet_tendsto_iUnion Λ (Nat.succ_pos M₀) hg_lim
  have hg_le_m : ppcMultiple Λ β β' g ≤ m := le_of_forall_pos_le_add fun ε hε ↦ by
    let ε' := ε / 3; have hε' : 0 < ε' := by positivity
    let δ := ε' / (β * (M₀ + 1 : ℝ))
    have hev1 : ∀ᶠ k in atTop, ppcFitSet Λ (⋃ i, Set.range (g i)) <
        ppcFitSet Λ (⋃ i, Set.range (seq (φ k) i)) + ε' := by
      filter_upwards [Metric.tendsto_nhds.mp hfit_lim ε' hε'] with k hk
      rw [Real.dist_eq, abs_sub_lt_iff] at hk; linarith [hk.2]
    have hev2 : ∀ᶠ k in atTop, ∀ i, curveLen (g i) - δ < curveLen (seq (φ k) i) :=
      eventually_all.mpr fun i ↦ eventually_lt_of_lt_liminf ((sub_lt_self _ (div_pos hε'
        (mul_pos hβ (by positivity)))).trans_le (curveLen_lsc (fun k ↦ seq (φ k) i) (g i)
        (fun k ↦ (hγ_cs (ψ (φ k)) _).isACCurve) (hg_ac i) (hg_lim i)
        (isBoundedUnder_le_const (f := fun k ↦ curveLen (seq (φ k) i))
          fun _ ↦ hseq_len_bdd _ _).isCoboundedUnder_ge))
        (isBoundedUnder_ge_zero fun _ ↦ curveLen_nonneg _)
    have hev3 : ∀ᶠ k in atTop, ppcMultiple Λ β β' (seq (φ k)) < m + ε' :=
      (tendsto_add_one_div m ((Nat.nth_strictMono hinf_M₀).comp hφ)).eventually
        (Iio_mem_nhds (lt_add_of_pos_right m hε')) |>.mono fun k hk ↦
        ((hseq_eq (φ k)).symm ▸ hγ_lt (ψ (φ k))).trans hk
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hsum : ∑ i : Fin (M₀ + 1), curveLen (g i) ≤
        (∑ i : Fin (M₀ + 1), curveLen (seq (φ k) i)) + ε' / β := by
      refine (Finset.sum_le_sum fun i _ ↦ (sub_lt_iff_lt_add.mp (hk2 i)).le).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; congr 1; dsimp [δ]; push_cast
      field_simp [show (M₀ : ℝ) + 1 ≠ 0 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hsum hβ.le; rw [mul_add, mul_div_cancel₀ _ hβ.ne']
      at hmul; rw [ppcMultiple_apply]; rw [ppcMultiple_apply] at hk3; dsimp [ε'] at hk1 hk3 hmul ⊢
    linarith
  exact ⟨M₀, fun i ↦ constSpeedReparam (g i), fun i ↦ constSpeedReparam_hasConstSpeed (hg_ac i),
    fun i ↦ (constSpeedReparam_hasConstSpeed (hg_ac i)).isACCurve, fun N ηs hηs ↦
      (ppcMultiple_constSpeed Λ β β' hg_ac).symm ▸ hg_le_m.trans (hm_le ⟨N, ηs⟩ hηs)⟩

end MultipleCurves

end Papers.arxiv_2505_04168
