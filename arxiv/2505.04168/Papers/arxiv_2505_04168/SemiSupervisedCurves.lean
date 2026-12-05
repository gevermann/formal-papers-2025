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
import Mathlib.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-! # Fixed-Endpoint and Semi-Supervised Principal Curves
Appendix D.2 (`arXiv:2505.04168`, `main.tex:3452-3563`): fixed-endpoint principal curve existence
(`IsPPCMinimizerFixed`, `exists_isPPCMinimizer_fixedEndpoints`), endpoint-preserving TSP and
Fixed-Endpoint Nonlocal Coupled Lloyd (`alg:coupled-lloyd-nonlocal-fixed`), discrete-to-
continuum convergence (`discrete_to_continuum_fixedEndpoints`), and semi-supervised pinned curves
(`MatchesPins`, `IsPPCMinimizerSemiSupervised`, `exists_isPPCMinimizer_semiSupervised`,
`discrete_to_continuum_semiSupervised`) under standard Lean axioms. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped NNReal ENNReal unitInterval Topology

private lemma isBoundedUnder_ge_zero {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr (Eventually.of_forall hf)⟩
private lemma eval_eq_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℕ → C(I, X)}
    {φ : ℕ → ℕ} {γ₀ : C(I, X)} (hlim : Tendsto (γ ∘ φ) atTop (𝓝 γ₀)) {t : I} {c : X}
    (hc : ∀ n, γ n t = c) : γ₀ t = c := tendsto_nhds_unique
  ((continuous_eval_const t).tendsto γ₀ |>.comp hlim)
  (tendsto_const_nhds.congr fun _ ↦ (hc _).symm)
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

section FixedEndpoints

/-- Fixed-endpoint principal curve minimizer (`main.tex:3458-3460`). -/
def IsPPCMinimizerFixed {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (a b : X) (γ : C(I, X)) : Prop :=
  IsACCurve γ ∧ γ 0 = a ∧ γ 1 = b ∧
    ∀ η : C(I, X), IsACCurve η → η 0 = a → η 1 = b → ppc Λ β γ ≤ ppc Λ β η

/-- Definitional unfolding of `IsPPCMinimizerFixed`. -/
theorem isPPCMinimizerFixed_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (a b : X) (γ : C(I, X)) : IsPPCMinimizerFixed Λ β a b γ =
      (IsACCurve γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ η, IsACCurve η → η 0 = a → η 1 = b →
        ppc Λ β γ ≤ ppc Λ β η) := by rfl

/-- Characterization of `IsPPCMinimizerFixed`. -/
theorem isPPCMinimizerFixed_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (a b : X) (γ : C(I, X)) : IsPPCMinimizerFixed Λ β a b γ ↔
      IsACCurve γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ η, IsACCurve η → η 0 = a → η 1 = b →
        ppc Λ β γ ≤ ppc Λ β η := by rfl

/-- Existence of constant-speed fixed-endpoint minimizers whenever a feasible AC curve exists
(`main.tex:3461-3465`). -/
theorem exists_isPPCMinimizer_fixedEndpoints_of_exists {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 < β) {a b : X} (hex : ∃ η : C(I, X), IsACCurve η ∧ η 0 = a ∧ η 1 = b) :
    ∃ γ : C(I, X), HasConstSpeed γ ∧ IsPPCMinimizerFixed Λ β a b γ :=
  let ⟨γ, hcs, hac, ⟨h0, h1⟩, hmin⟩ := exists_constSpeed_minimizer_of_closed Λ hβ
    (P := fun η ↦ η 0 = a ∧ η 1 = b) (fun hη ⟨h0, h1⟩ ↦
      ⟨(constSpeedReparam_zero hη).trans h0, (constSpeedReparam_one hη).trans h1⟩)
    (fun hP hlim ↦ ⟨eval_eq_of_tendsto hlim fun k ↦ (hP k).1,
      eval_eq_of_tendsto hlim fun k ↦ (hP k).2⟩) (let ⟨η, hη, h0, h1⟩ := hex; ⟨η, hη, h0, h1⟩)
  ⟨γ, hcs, hac, h0, h1, fun η hη hη0 hη1 ↦ hmin η hη ⟨hη0, hη1⟩⟩

private lemma exists_acCurve_endpoints {X : Type*} [MetricSpace X] [IsGeodesicSpace X] (a b : X) :
    ∃ η : C(I, X), HasConstSpeed η ∧ η 0 = a ∧ η 1 = b :=
  let knots : Fin 2 → X := fun i ↦ if i = 0 then a else b
  ⟨constSpeedReparam (piecewiseGeodesic knots), constSpeedReparam_hasConstSpeed
    (piecewiseGeodesic_isACCurve knots), constSpeedReparam_piecewiseGeodesic_zero one_pos knots,
    constSpeedReparam_piecewiseGeodesic_last one_pos knots⟩

/-- Existence of constant-speed fixed-endpoint minimizers on a compact geodesic space. -/
theorem exists_isPPCMinimizer_fixedEndpoints {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 < β) (a b : X) : ∃ γ : C(I, X), HasConstSpeed γ ∧ IsPPCMinimizerFixed Λ β a b γ :=
  let ⟨η, hη, h0, h1⟩ := exists_acCurve_endpoints a b
  exists_isPPCMinimizer_fixedEndpoints_of_exists Λ hβ ⟨η, hη.isACCurve, h0, h1⟩

private def fixedPermSet (K : ℕ) : Finset (Equiv.Perm (Fin (K + 1))) :=
  Finset.univ.filter fun π ↦ π 0 = 0 ∧ π (Fin.last K) = Fin.last K

/-- Endpoint-preserving TSP ordering (`alg:coupled-lloyd-nonlocal-fixed` Line 3). -/
noncomputable def tspOrderFixed {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : Equiv.Perm (Fin (K + 1)) := Classical.choose <|
  (fixedPermSet K).exists_min_image (fun π ↦ discreteLen (knots ∘ π))
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl, rfl⟩⟩

private lemma tspOrderFixed_spec {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : tspOrderFixed knots ∈ fixedPermSet K ∧
      ∀ π ∈ fixedPermSet K, discreteLen (knots ∘ tspOrderFixed knots) ≤ discreteLen (knots ∘ π) :=
  Classical.choose_spec <| (fixedPermSet K).exists_min_image (fun π ↦ discreteLen (knots ∘ π))
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl, rfl⟩⟩

/-- `tspOrderFixed` fixes index `0`. -/
theorem tspOrderFixed_zero {X : Type*} [PseudoMetricSpace X] {K : ℕ} (knots : Fin (K + 1) → X) :
    tspOrderFixed knots 0 = 0 := (Finset.mem_filter.mp (tspOrderFixed_spec knots).1).2.1

/-- `tspOrderFixed` fixes index `Fin.last K`. -/
theorem tspOrderFixed_last {X : Type*} [PseudoMetricSpace X] {K : ℕ} (knots : Fin (K + 1) → X) :
    tspOrderFixed knots (Fin.last K) = Fin.last K :=
  (Finset.mem_filter.mp (tspOrderFixed_spec knots).1).2.2

/-- Optimality of `tspOrderFixed` among endpoint-fixing permutations. -/
theorem tspOrderFixed_isMin {X : Type*} [PseudoMetricSpace X] {K : ℕ} (knots : Fin (K + 1) → X)
    {π : Equiv.Perm (Fin (K + 1))} (h0 : π 0 = 0) (h1 : π (Fin.last K) = Fin.last K) :
    discreteLen (knots ∘ tspOrderFixed knots) ≤ discreteLen (knots ∘ π) :=
  (tspOrderFixed_spec knots).2 π (Finset.mem_filter.mpr ⟨Finset.mem_univ π, h0, h1⟩)

/-- `tspOrderFixed` does not increase discrete polygonal arc length. -/
theorem discreteLen_tspOrderFixed_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : discreteLen (knots ∘ tspOrderFixed knots) ≤ discreteLen knots :=
  tspOrderFixed_isMin knots (π := 1) rfl rfl

/-- One step of Fixed-Endpoint Nonlocal Coupled Lloyd (`alg:coupled-lloyd-nonlocal-fixed`). -/
noncomputable def coupledLloydNonlocalFixedStep {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) : Fin (K + 1) → X :=
  let ordered := knots ∘ tspOrderFixed knots; let part := voronoiIndex ordered
  let S : Set (Fin (K + 1) → X) :=
    {knots' | knots' 0 = knots 0 ∧ knots' (Fin.last K) = knots (Fin.last K)}
  let _ : Decidable (∃ knots' ∈ S, IsMinOn (nonlocalAssignedObj Λ β w h part) S knots') :=
    Classical.propDecidable _
  if hmin : ∃ knots' ∈ S, IsMinOn (nonlocalAssignedObj Λ β w h part) S knots' then
    Classical.choose hmin
  else ordered

/-- Definitional unfolding of `coupledLloydNonlocalFixedStep`. -/
theorem coupledLloydNonlocalFixedStep_def {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) :
    coupledLloydNonlocalFixedStep Λ β w h knots =
      let ordered := knots ∘ tspOrderFixed knots; let part := voronoiIndex ordered
      let S : Set (Fin (K + 1) → X) :=
        {knots' | knots' 0 = knots 0 ∧ knots' (Fin.last K) = knots (Fin.last K)}
      let _ : Decidable (∃ knots' ∈ S, IsMinOn (nonlocalAssignedObj Λ β w h part) S knots') :=
        Classical.propDecidable _
      if hmin : ∃ knots' ∈ S, IsMinOn (nonlocalAssignedObj Λ β w h part) S knots' then
        Classical.choose hmin
      else ordered := by rfl

/-- `coupledLloydNonlocalFixedStep` preserves the initial knot `knots 0`. -/
theorem coupledLloydNonlocalFixedStep_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : coupledLloydNonlocalFixedStep Λ β w h knots 0 = knots 0 := by
  classical
  rw [coupledLloydNonlocalFixedStep_def]; dsimp only
  split_ifs with hmin <;> [exact (Classical.choose_spec hmin).1.1; simp [tspOrderFixed_zero]]

/-- `coupledLloydNonlocalFixedStep` preserves the final knot `knots (Fin.last K)`. -/
theorem coupledLloydNonlocalFixedStep_last {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) :
    coupledLloydNonlocalFixedStep Λ β w h knots (Fin.last K) = knots (Fin.last K) := by
  classical
  rw [coupledLloydNonlocalFixedStep_def]; dsimp only
  split_ifs with hmin <;> [exact (Classical.choose_spec hmin).1.2; simp [tspOrderFixed_last]]

/-- `coupledLloydNonlocalFixedStep` weakly decreases the assigned nonlocal objective. -/
theorem coupledLloydNonlocalFixedStep_nonlocalAssignedObj_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) :
    nonlocalAssignedObj Λ β w h (voronoiIndex (knots ∘ tspOrderFixed knots))
      (coupledLloydNonlocalFixedStep Λ β w h knots) ≤
      ppcNonlocal Λ β w h (knots ∘ tspOrderFixed knots) := by
  classical
  rw [ppcNonlocal_eq_nonlocalAssignedObj, coupledLloydNonlocalFixedStep_def]; dsimp only
  split_ifs with hmin <;> [exact (Classical.choose_spec hmin).2
    ⟨by simp [tspOrderFixed_zero], by simp [tspOrderFixed_last]⟩; exact le_rfl]

/-- Discrete-to-continuum convergence with fixed endpoints (`main.tex:3474-3476`). -/
theorem discrete_to_continuum_fixedEndpoints {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {β : ℝ} (hβ : 0 < β) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (hM_pos : ∀ n, 0 < M n)
    (a b : X) {knots_star : ∀ n, Fin (M n + 1) → X} (h0 : ∀ n, knots_star n 0 = a)
    (h1 : ∀ n, knots_star n (Fin.last (M n)) = b) (hmin : ∀ n, IsMinOn (ppcDiscrete (Λ n) β)
      {knots : Fin (M n + 1) → X | knots 0 = a ∧ knots (Fin.last (M n)) = b} (knots_star n)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧
      Tendsto ((fun n ↦ constSpeedReparam (piecewiseGeodesic (knots_star n))) ∘ φ) atTop
        (𝓝 γ₀) ∧ IsPPCMinimizerFixed Λ₀ β a b γ₀ ∧ Tendsto (fun k ↦ curveLen
        (constSpeedReparam (piecewiseGeodesic (knots_star (φ k))))) atTop (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ →
      Tendsto ((fun n ↦ constSpeedReparam (piecewiseGeodesic (knots_star n))) ∘ φ) atTop
        (𝓝 γ₀) → IsACCurve γ₀ → IsPPCMinimizerFixed Λ₀ β a b γ₀ ∧ HasConstSpeed γ₀ ∧ Tendsto
        (fun k ↦ curveLen (constSpeedReparam (piecewiseGeodesic (knots_star (φ k))))) atTop
        (𝓝 (curveLen γ₀))) := by
  let D := Metric.diam (Set.univ : Set X)
  let γ_star : ℕ → C(I, X) := fun n ↦ constSpeedReparam (piecewiseGeodesic (knots_star n))
  obtain ⟨η_ref, hη_ref_cs, hη_ref_0, hη_ref_1⟩ := exists_acCurve_endpoints a b
  have hdisc_bdd : ∀ n, ppcDiscrete (Λ n) β (knots_star n) ≤ D ^ 2 + β * curveLen η_ref := fun n ↦
    (hmin n (a := sampleKnots η_ref (M n)) ⟨by rw [sampleKnots_apply, knotTime_zero (hM_pos n),
      hη_ref_0], by rw [sampleKnots_apply, knotTime_last (hM_pos n), hη_ref_1]⟩).trans
      (ppcDiscrete_sampleKnots_le (Λ n) hβ.le hη_ref_cs.isACCurve (M n))
  have hγ_len : ∀ n, curveLen (γ_star n) = discreteLen (knots_star n) := fun n ↦ by
    rw [constSpeedReparam_curveLen (piecewiseGeodesic_isACCurve _), piecewiseGeodesic_curveLen,
      ← discreteLen_apply]
  have hγ_le_ppc : ∀ n, ppc (Λ n) β (γ_star n) ≤ ppcDiscrete (Λ n) β (knots_star n) := fun n ↦
    ppcDiscrete_apply (Λ n) β _ ▸ ppc_le_of_range_curveLen (Λ n) β (knots_star n) (by
      rintro _ ⟨k, rfl⟩; rw [constSpeedReparam_range (piecewiseGeodesic_isACCurve _),
        ← piecewiseGeodesic_knot (knots_star n) k]; exact Set.mem_range_self _) (hγ_len n)
  have hmain := discrete_to_continuum_constSpeed_main hΛ hβ (P := fun η ↦ η 0 = a ∧ η 1 = b)
    (fun n ↦ constSpeedReparam_hasConstSpeed (piecewiseGeodesic_isACCurve _))
    (fun n ↦ ppcDiscrete_nonneg (Λ n) hβ.le _) hdisc_bdd hγ_le_ppc
    (fun n ↦ hγ_len n ▸ mul_discreteLen_le_ppcDiscrete (Λ n) β _) (fun _ hlim ↦
      ⟨eval_eq_of_tendsto hlim fun k ↦ (constSpeedReparam_piecewiseGeodesic_zero
        (hM_pos k) (knots_star k)).trans (h0 k), eval_eq_of_tendsto hlim fun k ↦
        (constSpeedReparam_piecewiseGeodesic_last (hM_pos k) (knots_star k)).trans (h1 k)⟩)
    (fun φ _ hφ _ _ η hη ⟨hη0, hη1⟩ ↦ by
      let η_hat := constSpeedReparam η; have hη_hat := constSpeedReparam_hasConstSpeed hη
      exact (limsup_ppcDiscrete_le_of_sampleKnots (hΛ.comp hφ.tendsto_atTop) hβ.le
        (hM.comp hφ.tendsto_atTop) (fun k ↦ ppcDiscrete_nonneg (Λ (φ k)) hβ.le _)
        hη_hat.isACCurve hη_hat.lipschitzWith fun k ↦ hmin (φ k)
        (a := sampleKnots η_hat (M (φ k))) ⟨by rw [sampleKnots_apply,
          knotTime_zero (hM_pos (φ k)), constSpeedReparam_zero hη, hη0], by rw [sampleKnots_apply,
          knotTime_last (hM_pos (φ k)), constSpeedReparam_one hη, hη1]⟩).trans_eq
        (ppc_constSpeedReparam Λ₀ β hη))
  exact ⟨let ⟨φ, γ₀, hφ, hcs₀, ⟨h0₀, h1₀⟩, hlim, hmin₀, hlen₀⟩ := hmain.1; ⟨φ, γ₀, hφ, hcs₀, hlim,
      ⟨hcs₀.isACCurve, h0₀, h1₀, fun η hη hη0 hη1 ↦ hmin₀ η hη ⟨hη0, hη1⟩⟩, hlen₀⟩,
    fun φ γ₀ hφ hlim hac₀ ↦ let ⟨⟨h0₀, h1₀⟩, hmin₀, hcs₀, hlen₀⟩ := hmain.2 φ γ₀ hφ hlim hac₀
      ⟨⟨hac₀, h0₀, h1₀, fun η hη hη0 hη1 ↦ hmin₀ η hη ⟨hη0, hη1⟩⟩, hcs₀, hlen₀⟩⟩

end FixedEndpoints

section SemiSupervision

/-- Pointwise pinning predicate for semi-supervised principal curves (`main.tex:3530`). -/
def MatchesPins {X : Type*} [TopologicalSpace X] (pinned : Finset I) (pin : I → X)
    (γ : C(I, X)) : Prop := ∀ t ∈ pinned, γ t = pin t

/-- Definitional unfolding of `MatchesPins`. -/
theorem matchesPins_def {X : Type*} [TopologicalSpace X] (pinned : Finset I) (pin : I → X)
    (γ : C(I, X)) : MatchesPins pinned pin γ = (∀ t ∈ pinned, γ t = pin t) := by rfl

/-- Characterization of `MatchesPins`. -/
theorem matchesPins_iff {X : Type*} [TopologicalSpace X] (pinned : Finset I) (pin : I → X)
    (γ : C(I, X)) : MatchesPins pinned pin γ ↔ ∀ t ∈ pinned, γ t = pin t := by rfl

/-- Semi-supervised principal curve minimizer (`main.tex:3538`). -/
def IsPPCMinimizerSemiSupervised {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (pinned : Finset I) (pin : I → X) (γ : C(I, X)) : Prop :=
  IsACCurve γ ∧ MatchesPins pinned pin γ ∧
    ∀ η : C(I, X), IsACCurve η → MatchesPins pinned pin η → ppc Λ β γ ≤ ppc Λ β η

/-- Definitional unfolding of `IsPPCMinimizerSemiSupervised`. -/
theorem isPPCMinimizerSemiSupervised_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (pinned : Finset I) (pin : I → X) (γ : C(I, X)) :
    IsPPCMinimizerSemiSupervised Λ β pinned pin γ = (IsACCurve γ ∧ MatchesPins pinned pin γ ∧
      ∀ η, IsACCurve η → MatchesPins pinned pin η → ppc Λ β γ ≤ ppc Λ β η) := by rfl

/-- Characterization of `IsPPCMinimizerSemiSupervised`. -/
theorem isPPCMinimizerSemiSupervised_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (pinned : Finset I) (pin : I → X) (γ : C(I, X)) :
    IsPPCMinimizerSemiSupervised Λ β pinned pin γ ↔ IsACCurve γ ∧ MatchesPins pinned pin γ ∧
      ∀ η, IsACCurve η → MatchesPins pinned pin η → ppc Λ β γ ≤ ppc Λ β η := by rfl

/-- Discrete pinning predicate at grid times `knotTime k = t` (`main.tex:3548-3553`). -/
def MatchesDiscretePins {X : Type*} (pinned : Finset I) (pin : I → X) {K : ℕ}
    (knots : Fin (K + 1) → X) : Prop :=
  ∀ t ∈ pinned, ∀ k : Fin (K + 1), knotTime k = t → knots k = pin t

/-- Definitional unfolding of `MatchesDiscretePins`. -/
theorem matchesDiscretePins_def {X : Type*} (pinned : Finset I) (pin : I → X) {K : ℕ}
    (knots : Fin (K + 1) → X) : MatchesDiscretePins pinned pin knots =
      (∀ t ∈ pinned, ∀ k : Fin (K + 1), knotTime k = t → knots k = pin t) := by rfl

/-- Characterization of `MatchesDiscretePins`. -/
theorem matchesDiscretePins_iff {X : Type*} (pinned : Finset I) (pin : I → X) {K : ℕ}
    (knots : Fin (K + 1) → X) : MatchesDiscretePins pinned pin knots ↔
      ∀ t ∈ pinned, ∀ k : Fin (K + 1), knotTime k = t → knots k = pin t := by rfl

private noncomputable def pinSet [DecidableEq I] (pinned : Finset I) : Finset I :=
  insert 0 (insert 1 pinned)
private lemma pinSet_card [DecidableEq I] (pinned : Finset I) :
    (pinSet pinned).card = (pinSet pinned).card - 2 + 2 := by
  have := Finset.card_pair (zero_ne_one (α := I)) ▸ Finset.card_le_card
    (by simp [Finset.insert_subset_iff, pinSet] : ({0, 1} : Finset I) ⊆ pinSet pinned)
  omega
private noncomputable def pinPartition [DecidableEq I] (pinned : Finset I) :
    Fin ((pinSet pinned).card - 2 + 2) → I := (pinSet pinned).orderEmbOfFin (pinSet_card pinned)
private lemma pinPartition_strictMono [DecidableEq I] (pinned : Finset I) :
    StrictMono (pinPartition pinned) :=
  ((pinSet pinned).orderEmbOfFin _).strictMono
private lemma pinPartition_zero [DecidableEq I] (pinned : Finset I) :
    pinPartition pinned 0 = 0 :=
  (Finset.orderEmbOfFin_zero (pinSet_card pinned) (by omega)).trans <| Subtype.ext (le_antisymm
    (Subtype.coe_le_coe.mpr (Finset.min'_le _ 0 (by simp [pinSet]))) ((pinSet pinned).min' _).2.1)
private lemma pinPartition_last [DecidableEq I] (pinned : Finset I) :
    pinPartition pinned (Fin.last ((pinSet pinned).card - 2 + 1)) = 1 :=
  (Finset.orderEmbOfFin_last (s := pinSet pinned) (pinSet_card pinned) (by omega)).trans <|
    Subtype.ext (le_antisymm ((pinSet pinned).max' _).2.2
      (Subtype.coe_le_coe.mpr (Finset.le_max' _ 1 (by simp [pinSet]))))
private lemma mem_range_pinPartition [DecidableEq I] (pinned : Finset I) {t : I}
    (ht : t ∈ pinned) : ∃ j, pinPartition pinned j = t := by
  have ht' : t ∈ (pinSet pinned : Set I) := by simp [pinSet, ht]
  rwa [← Finset.range_orderEmbOfFin (pinSet pinned) (pinSet_card pinned)] at ht'

private noncomputable def minPartGap {N : ℕ} (s : Fin (N + 2) → I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N + 1) ↦ (s i.succ : ℝ) - (s i.castSucc : ℝ)
private lemma minPartGap_pos {N : ℕ} {s : Fin (N + 2) → I} (hs : StrictMono s) :
    0 < minPartGap s := (Finset.lt_inf'_iff _).mpr fun i _ ↦
  sub_pos.mpr (Subtype.coe_lt_coe.mpr (hs i.castSucc_lt_succ))
private lemma minPartGap_le {N : ℕ} (s : Fin (N + 2) → I) (i : Fin (N + 1)) :
    minPartGap s ≤ (s i.succ : ℝ) - (s i.castSucc : ℝ) := Finset.inf'_le _ (Finset.mem_univ i)

private noncomputable def plFun : ∀ {N : ℕ}, (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ → ℝ
  | 0, s, w, t => w 0 + ((w 1 - w 0) / (s 1 - s 0)) * (t - s 0)
  | N + 1, s, w, t => let k : Fin (N + 2) := Fin.last (N + 1); let c := s k.castSucc
    let _ : Decidable (t ≤ c) := Classical.propDecidable _
    if t ≤ c then plFun (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) t
    else w k.castSucc + ((w k.succ - w k.castSucc) / (s k.succ - c)) * (t - c)
private lemma affine_mono_lip {a m t₀ : ℝ} {K : ℝ≥0} (hm0 : 0 ≤ m) (hmK : m ≤ K) :
    Monotone (fun t ↦ a + m * (t - t₀)) ∧ LipschitzWith K (fun t ↦ a + m * (t - t₀)) :=
  ⟨fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hm0) a,
   fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, show (a + m * (x - t₀)) -
      (a + m * (y - t₀)) = m * (x - y) by ring, abs_mul, abs_of_nonneg hm0,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmK (abs_nonneg _))⟩
private lemma plFun_spec : ∀ {N : ℕ} {s w : Fin (N + 2) → ℝ}, StrictMono s → Monotone w →
    ∀ {K : ℝ≥0}, (∀ i : Fin (N + 1), (w i.succ - w i.castSucc) / (s i.succ - s i.castSucc) ≤ K) →
    (∀ j : Fin (N + 2), plFun s w (s j) = w j) ∧ Monotone (plFun s w) ∧
      LipschitzWith K (plFun s w)
  | 0, s, w, hs, hw, K, hK =>
    have hml := affine_mono_lip (a := w 0) (t₀ := s 0)
      (div_nonneg (sub_nonneg.mpr (hw zero_le_one)) (sub_pos.mpr (hs zero_lt_one)).le) (hK 0)
    ⟨fun j ↦ by fin_cases j <;> dsimp only [plFun] <;> [simp; (rw [show (⟨1, by omega⟩ : Fin 2)
      = 1 from rfl, div_mul_cancel₀ _ (sub_pos.mpr (hs zero_lt_one)).ne']; ring)], hml.1, hml.2⟩
  | N + 1, s, w, hs, hw, K, hK => by
    classical
    let k : Fin (N + 2) := Fin.last (N + 1); let c := s k.castSucc
    obtain ⟨hf_node, hf_mono, hf_lip⟩ := plFun_spec
      (hs.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
      (hw.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
      (K := K) fun i ↦ by simpa [Fin.castSucc_succ] using hK i.castSucc
    have hm0 : 0 ≤ (w k.succ - w k.castSucc) / (s k.succ - c) :=
      div_nonneg (sub_nonneg.mpr (hw k.castSucc_le_succ)) (sub_pos.mpr (hs k.castSucc_lt_succ)).le
    obtain ⟨hg_mono, hg_lip⟩ := affine_mono_lip (a := w k.castSucc) (t₀ := c) hm0 (hK k)
    have hfc : plFun (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) c = w k.castSucc := hf_node k
    refine ⟨?_, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · have hlt : c < s (Fin.last (N + 2)) :=
          hs (by rw [← Fin.succ_last (N + 1)]; exact k.castSucc_lt_succ)
        dsimp only [plFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt h.not_gt, Fin.succ_last,
          div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']; ring
      · dsimp only [plFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.monotone
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) h]; exact hf_node i
    · dsimp only [plFun]; split_ifs with hx hy hy'
      · exact hf_mono hxy
      · linarith [hf_mono hx, hfc, le_add_of_nonneg_right (a := w k.castSucc)
          (mul_nonneg hm0 (sub_nonneg.mpr (le_of_not_ge hy)))]
      · exact absurd (hxy.trans hy') hx
      · exact hg_mono hxy
    · dsimp only [plFun]; wlog hxy : x ≤ y generalizing x y
      · rw [edist_comm, edist_comm x y]; exact this y x (le_of_not_ge hxy)
      split_ifs with hx hy hy'
      · exact hf_lip x y
      · have hcy : c ≤ y := le_of_not_ge hy
        have he : edist x c + edist c y = edist x y := by
          rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_sub_comm x c, abs_of_nonneg (sub_nonneg.mpr hx), abs_sub_comm c y,
            abs_of_nonneg (sub_nonneg.mpr hcy), abs_sub_comm x y, abs_of_nonneg
            (sub_nonneg.mpr hxy), ← ENNReal.ofReal_add (sub_nonneg.mpr hx) (sub_nonneg.mpr hcy)]
          dsimp only [c, k]; ring_nf
        have h2 := hg_lip c y; dsimp only at h2
        rw [show w k.castSucc + (w k.succ - w k.castSucc) / (s k.succ - c) * (c - c) =
          plFun (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) c by simp [hfc]] at h2
        exact (edist_triangle _ (plFun (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) c) _).trans
          ((add_le_add (hf_lip x c) h2).trans_eq (by rw [← mul_add, he]))
      · exact absurd (hxy.trans hy') hx
      · exact hg_lip x y

private noncomputable def piecewiseLinear {N : ℕ} {s : Fin (N + 2) → I} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (N + 1)) = 1) (w : Fin (N + 2) → I) (hw : Monotone w)
    (hw0 : w 0 = 0) (hw1 : w (Fin.last (N + 1)) = 1) : { f : C(I, I) //
      (∀ j, f (s j) = w j) ∧ Monotone f ∧ LipschitzWith (1 / minPartGap s).toNNReal f } :=
  let h := plFun_spec (fun _ _ h' ↦ Subtype.coe_lt_coe.mpr (hs h'))
    (fun _ _ h' ↦ Subtype.coe_le_coe.mpr (hw h')) fun i ↦ (div_le_div₀ zero_le_one
      (by linarith [(w i.succ).2.2, (w i.castSucc).2.1]) (minPartGap_pos hs)
      (minPartGap_le s i)).trans (Real.le_coe_toNNReal _)
  ⟨⟨fun t ↦ ⟨plFun (fun i ↦ (s i : ℝ)) (fun i ↦ (w i : ℝ)) (t : ℝ),
      ⟨(by simpa [hs0, hw0] using h.1 0) ▸ h.2.1 t.2.1,
       (by simpa [hs1, hw1] using h.1 (Fin.last (N + 1))) ▸ h.2.1 t.2.2⟩⟩,
    Continuous.subtype_mk (h.2.2.continuous.comp continuous_subtype_val) _⟩,
   fun j ↦ Subtype.ext (h.1 j), fun _ _ hle ↦ Subtype.coe_le_coe.mp (h.2.1 hle),
   fun x y ↦ h.2.2 x y⟩

private noncomputable def semiSupervisedTimeMap [DecidableEq I] (pinned : Finset I)
    {X : Type*} [MetricSpace X] {η : C(I, X)} (hη : IsACCurve η) : { f : C(I, I) //
      (∀ j, f (pinPartition pinned j) =
        (Classical.choose (const_speed_reparam hη)) (pinPartition pinned j)) ∧
      Monotone f ∧ LipschitzWith (1 / minPartGap (pinPartition pinned)).toNNReal f } :=
  let s := pinPartition pinned; let φ := Classical.choose (const_speed_reparam hη)
  have hφ := (Classical.choose_spec (const_speed_reparam hη)).choose_spec
  piecewiseLinear (pinPartition_strictMono pinned) (pinPartition_zero pinned)
    (pinPartition_last pinned) (fun j ↦ φ (s j)) (hφ.1.comp (pinPartition_strictMono _).monotone)
    (by dsimp only [s]; rw [pinPartition_zero, hφ.2.2.1])
    (by dsimp only [s]; rw [pinPartition_last, hφ.2.2.2.1])
private noncomputable def semiSupervisedReparam [DecidableEq I] (pinned : Finset I)
    {X : Type*} [MetricSpace X] {η : C(I, X)} (hη : IsACCurve η) : C(I, X) :=
  (constSpeedReparam η).comp (semiSupervisedTimeMap pinned hη).1
private lemma semiSupervisedReparam_node [DecidableEq I] (pinned : Finset I)
    {X : Type*} [MetricSpace X] {η : C(I, X)} (hη : IsACCurve η) (j) :
    semiSupervisedReparam pinned hη (pinPartition pinned j) = η (pinPartition pinned j) := by
  obtain ⟨_, _, _, _, _, _, _, hcomp, rfl⟩ := Classical.choose_spec (const_speed_reparam hη)
  exact (congrArg _ ((semiSupervisedTimeMap pinned hη).2.1 j)).trans (hcomp _).symm
private lemma semiSupervisedReparam_lipschitzWith_of_le [DecidableEq I] (pinned : Finset I)
    {X : Type*} [MetricSpace X] {η : C(I, X)} (hη : IsACCurve η) {B : ℝ} (hB : curveLen η ≤ B) :
    LipschitzWith (B / minPartGap (pinPartition pinned)).toNNReal
      (semiSupervisedReparam pinned hη) := by
  refine ((constSpeedReparam_curveLen hη ▸
    (constSpeedReparam_hasConstSpeed hη).lipschitzWith).comp
    (semiSupervisedTimeMap pinned hη).2.2.2).weaken ?_
  rw [← Real.toNNReal_mul (curveLen_nonneg η), ← div_eq_mul_one_div]
  exact Real.toNNReal_le_toNNReal
    (div_le_div_of_nonneg_right hB (minPartGap_pos (pinPartition_strictMono pinned)).le)
private lemma semiSupervisedReparam_range_and_curveLen [DecidableEq I] (pinned : Finset I)
    {X : Type*} [MetricSpace X] {η : C(I, X)} (hη : IsACCurve η) :
    Set.range (semiSupervisedReparam pinned hη) = Set.range η ∧
      curveLen (semiSupervisedReparam pinned hη) = curveLen η := by
  let ψ := semiSupervisedTimeMap pinned hη
  obtain ⟨_, _, _, hφ0, hφ1, _, _, _, _⟩ := Classical.choose_spec (const_speed_reparam hη)
  have hψ0 : ψ.1 0 = 0 := (congrArg ψ.1 (pinPartition_zero pinned).symm).trans
    ((ψ.2.1 0).trans (by rw [pinPartition_zero, hφ0]))
  have hψ1 : ψ.1 1 = 1 := (congrArg ψ.1 (pinPartition_last pinned).symm).trans
    ((ψ.2.1 _).trans (by rw [pinPartition_last, hφ1]))
  have hsurj : Surjective ψ.1 := fun y ↦ (intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
    ψ.1.continuous.continuousOn (by rw [hψ0, hψ1]; exact y.2)).imp fun _ h ↦ h.2
  let χ : ℝ → ℝ := IccExtend zero_le_one (fun t : I ↦ (ψ.1 t : ℝ))
  have hχm : MonotoneOn χ (Icc 0 1) := fun _ hs' _ ht' h ↦ by
    simpa [χ, IccExtend_of_mem zero_le_one, hs', ht'] using ψ.2.2.1 h
  have himg : χ '' Icc 0 1 = Icc 0 1 := (ContinuousOn.image_Icc_of_monotoneOn zero_le_one
    (by dsimp [χ]; fun_prop) hχm).trans (by simp [χ, hψ0, hψ1])
  have hf_eq : EqOn (IccExtend zero_le_one (semiSupervisedReparam pinned hη))
      (IccExtend zero_le_one (constSpeedReparam η) ∘ χ) (Icc 0 1) :=
    fun t ht ↦ by simp [χ, semiSupervisedReparam, ψ, IccExtend_of_mem zero_le_one, ht]
  refine ⟨?_, ?_⟩
  · change Set.range ((constSpeedReparam η).comp ψ.1) = Set.range η
    rw [ContinuousMap.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ,
      constSpeedReparam_range hη]
  · rw [curveLen_def, ← eVariationOn_IccExtend, eVariationOn.congr hf_eq,
      eVariationOn.comp_eq_of_monotoneOn _ _ hχm, himg, eVariationOn_IccExtend, ← curveLen_def,
      constSpeedReparam_curveLen hη]
private lemma semiSupervisedReparam_matchesPins [DecidableEq I] {X : Type*} [MetricSpace X]
    {pinned : Finset I} {pin : I → X} {η : C(I, X)} (hη : IsACCurve η)
    (hp : MatchesPins pinned pin η) :
    MatchesPins pinned pin (semiSupervisedReparam pinned hη) := fun _ ht ↦
  let ⟨j, hj⟩ := mem_range_pinPartition pinned ht
  hj ▸ (semiSupervisedReparam_node pinned hη j).trans (hp _ (hj ▸ ht))
private lemma ppc_semiSupervisedReparam [DecidableEq I] {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (pinned : Finset I)
    {η : C(I, X)} (hη : IsACCurve η) :
    ppc Λ β (semiSupervisedReparam pinned hη) = ppc Λ β η := by
  obtain ⟨hr, hl⟩ := semiSupervisedReparam_range_and_curveLen pinned hη
  simp only [ppc_def, ppcFit_eq_ppcFitFun, ppcFitFun_apply, hr, hl]
private lemma semiSupervised_arzelaAscoli {X : Type*} [MetricSpace X] [CompactSpace X]
    (γ : ℕ → C(I, X)) (L : ℝ≥0) (hLip : ∀ n, LipschitzWith L (γ n)) :
    ∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ Tendsto (γ ∘ φ) atTop (𝓝 γ₀) ∧ IsACCurve γ₀ := by
  obtain ⟨φ, γ₀, hφ, hlim, _⟩ := arzela_ascoli_modulus γ (fun ε ↦ ε / ((L : ℝ) + 1))
    (fun _ hε ↦ div_pos hε (by positivity)) fun ε _ n x x' hxx' ↦
      ((hLip n).dist_le_mul x x').trans_lt <| by
        rw [lt_div_iff₀ (by positivity)] at hxx'; nlinarith [dist_nonneg (x := x) (y := x')]
  exact ⟨φ, γ₀, hφ, hlim, isACCurve_of_lipschitzWith fun s' t' ↦ le_of_tendsto
    (((continuous_eval_const s').tendsto γ₀ |>.comp hlim).edist
      ((continuous_eval_const t').tendsto γ₀ |>.comp hlim))
    (Eventually.of_forall fun k ↦ hLip (φ k) s' t')⟩

/-- Existence of semi-supervised principal curve minimizers whenever a feasible AC curve exists
(`main.tex:3528-3540`). -/
theorem exists_isPPCMinimizer_semiSupervised_of_exists {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 < β) (pinned : Finset I) (pin : I → X)
    (hex : ∃ η : C(I, X), IsACCurve η ∧ MatchesPins pinned pin η) :
    ∃ γ : C(I, X), IsPPCMinimizerSemiSupervised Λ β pinned pin γ := by
  let _ := Classical.typeDecidableEq I
  obtain ⟨M, η, hM_le, hη⟩ := exists_minimizing_seq (ppc Λ β) (ppc_nonneg Λ hβ.le)
    (fun η ↦ IsACCurve η ∧ MatchesPins pinned pin η) hex
  let γ : ℕ → C(I, X) := fun n ↦ semiSupervisedReparam pinned (hη n).1.1
  have hγ_ac : ∀ n, IsACCurve (γ n) :=
    fun n ↦ isACCurve_of_lipschitzWith (semiSupervisedReparam_lipschitzWith_of_le pinned _ le_rfl)
  have hγ_pins : ∀ n, MatchesPins pinned pin (γ n) :=
    fun n ↦ semiSupervisedReparam_matchesPins (hη n).1.1 (hη n).1.2
  obtain ⟨φ, γ_star, hφ, hlim, hac_star⟩ := semiSupervised_arzelaAscoli γ _ fun n ↦
    semiSupervisedReparam_lipschitzWith_of_le pinned (hη n).1.1 (B := (M + 1) / β)
      ((le_div_iff₀' hβ).mpr <| by
        linarith [mul_curveLen_le_ppc Λ β (η n), (hη n).2, one_div_add_one_le_one n])
  have hp_lim : Tendsto (fun k ↦ ppc Λ β (γ (φ k))) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_add_one_div M hφ)
      (fun k ↦ hM_le (γ (φ k)) ⟨hγ_ac (φ k), hγ_pins (φ k)⟩)
      fun k ↦ ((ppc_semiSupervisedReparam Λ β pinned (hη (φ k)).1.1).symm ▸ (hη (φ k)).2).le
  have hlsc := ppc_liminf_le tendsto_const_nhds hβ (fun k ↦ hγ_ac (φ k)) hac_star hlim
    hp_lim.isCoboundedUnder_ge
  rw [hp_lim.liminf_eq] at hlsc
  exact ⟨γ_star, hac_star, fun t ht ↦ eval_eq_of_tendsto hlim fun k ↦ hγ_pins k t ht,
    fun η' hη' hη'p ↦ hlsc.trans (hM_le η' ⟨hη', hη'p⟩)⟩

private lemma exists_acCurve_matchesPins {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] (pinned : Finset I) (pin : I → X) (x₀ : X) :
    ∃ η : C(I, X), IsACCurve η ∧ MatchesPins pinned pin η := by
  let _ := Classical.typeDecidableEq I
  let s := pinPartition pinned; let N := (pinSet pinned).card - 2
  let v : Fin (N + 2) → X := fun j ↦ if s j ∈ pinned then pin (s j) else x₀
  obtain ⟨φ, γ_hat, hφ, _, hφ0, hφ1, hcs, _, hcomp, _⟩ :=
    const_speed_reparam (piecewiseGeodesic_isACCurve v)
  let ψ := piecewiseLinear (pinPartition_strictMono pinned) (pinPartition_zero pinned)
    (pinPartition_last pinned) (fun j ↦ φ (knotTime j))
    (hφ.comp fun i j hij ↦ by
      change (knotTime i : ℝ) ≤ (knotTime j : ℝ)
      rw [knotTime_coe (Nat.succ_pos N), knotTime_coe (Nat.succ_pos N)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _))
    ((congrArg φ (knotTime_zero (Nat.succ_pos N))).trans hφ0)
    ((congrArg φ (knotTime_last (Nat.succ_pos N))).trans hφ1)
  refine ⟨γ_hat.comp ψ.1, isACCurve_of_lipschitzWith (hcs.lipschitzWith.comp ψ.2.2.2),
    fun t ht ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_range_pinPartition pinned ht
  have h := (congrArg γ_hat (ψ.2.1 j)).trans
    ((hcomp (knotTime j)).symm.trans (piecewiseGeodesic_knot v j))
  dsimp only [v, s] at h; rw [ite_eq_left_iff.mpr fun hna ↦ absurd ht hna] at h; exact h

/-- Existence of semi-supervised principal curve minimizers on a compact geodesic space. -/
theorem exists_isPPCMinimizer_semiSupervised {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 < β) (pinned : Finset I) (pin : I → X) :
    ∃ γ : C(I, X), IsPPCMinimizerSemiSupervised Λ β pinned pin γ :=
  let _ := Classical.typeDecidableEq I
  exists_isPPCMinimizer_semiSupervised_of_exists Λ hβ pinned pin
    (exists_acCurve_matchesPins pinned pin Λ.nonempty.some)

/-- Piecewise constant-speed reparametrization of the piecewise geodesic through `knots`
preserving all pinned partition times (`main.tex:3554-3557`). -/
noncomputable def semiSupervisedInterp {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    (pinned : Finset I) {K : ℕ} (knots : Fin (K + 1) → X) : C(I, X) :=
  let _ := Classical.typeDecidableEq I
  semiSupervisedReparam pinned (piecewiseGeodesic_isACCurve knots)

/-- Discrete-to-continuum convergence for semi-supervised principal curves
(`main.tex:3547-3557`). -/
theorem discrete_to_continuum_semiSupervised {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {β : ℝ} (hβ : 0 < β) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (pinned : Finset I)
    (pin : I → X) (hpins_grid : ∀ n, ∀ t ∈ pinned, ∃ k : Fin (M n + 1), knotTime k = t)
    {knots_star : ∀ n, Fin (M n + 1) → X}
    (hknots_pins : ∀ n, MatchesDiscretePins pinned pin (knots_star n))
    (hmin : ∀ n, IsMinOn (ppcDiscrete (Λ n) β)
      {knots : Fin (M n + 1) → X | MatchesDiscretePins pinned pin knots} (knots_star n)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ IsACCurve γ₀ ∧ MatchesPins pinned pin γ₀ ∧
      Tendsto ((fun n ↦ semiSupervisedInterp pinned (knots_star n)) ∘ φ) atTop (𝓝 γ₀) ∧
      IsPPCMinimizerSemiSupervised Λ₀ β pinned pin γ₀ ∧ Tendsto (fun k ↦ curveLen
        (semiSupervisedInterp pinned (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto ((fun n ↦ semiSupervisedInterp
      pinned (knots_star n)) ∘ φ) atTop (𝓝 γ₀) → IsACCurve γ₀ → IsPPCMinimizerSemiSupervised
      Λ₀ β pinned pin γ₀ ∧ Tendsto (fun k ↦ curveLen (semiSupervisedInterp pinned
        (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) := by
  let _ := Classical.typeDecidableEq I
  let D := Metric.diam (Set.univ : Set X)
  let γ_star : ℕ → C(I, X) := fun n ↦ semiSupervisedInterp pinned (knots_star n)
  have hγ_ac : ∀ n, IsACCurve (γ_star n) :=
    fun n ↦ isACCurve_of_lipschitzWith (semiSupervisedReparam_lipschitzWith_of_le pinned _ le_rfl)
  have hγ_le_ppc : ∀ n, ppc (Λ n) β (γ_star n) ≤ ppcDiscrete (Λ n) β (knots_star n) := fun n ↦ by
    obtain ⟨hrg, hln⟩ := semiSupervisedReparam_range_and_curveLen pinned
      (piecewiseGeodesic_isACCurve (knots_star n))
    exact ppcDiscrete_apply (Λ n) β _ ▸ ppc_le_of_range_curveLen (Λ n) β (knots_star n)
      (by rintro _ ⟨k, rfl⟩; dsimp only [γ_star, semiSupervisedInterp]
          rw [hrg, ← piecewiseGeodesic_knot (knots_star n) k]; exact Set.mem_range_self _)
      (hln.trans (by rw [piecewiseGeodesic_curveLen, ← discreteLen_apply]))
  have hγ_pins : ∀ n, MatchesPins pinned pin (γ_star n) := fun n t ht ↦ by
    obtain ⟨j, rfl⟩ := mem_range_pinPartition pinned ht; obtain ⟨k, hk⟩ := hpins_grid n _ ht
    exact (semiSupervisedReparam_node pinned (piecewiseGeodesic_isACCurve _) j).trans
      (by rw [← hk, piecewiseGeodesic_knot, hknots_pins n _ ht k hk, hk])
  obtain ⟨η_ref, hη_ref_ac, hη_ref_mp⟩ := exists_acCurve_matchesPins pinned pin Λ₀.nonempty.some
  have hdisc_bdd : ∀ n, ppcDiscrete (Λ n) β (knots_star n) ≤ D ^ 2 + β * curveLen η_ref := fun n ↦
    (hmin n (a := sampleKnots η_ref (M n)) ((matchesDiscretePins_iff _ _ _).mpr fun t ht k hk ↦ by
      rw [sampleKnots_apply, hk]; exact hη_ref_mp t ht)).trans
      (ppcDiscrete_sampleKnots_le (Λ n) hβ.le hη_ref_ac (M n))
  have hpart2 : ∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) →
      IsACCurve γ₀ → IsPPCMinimizerSemiSupervised Λ₀ β pinned pin γ₀ ∧
        Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) :=
    fun φ γ₀ hφ hlim hac₀ ↦
      have hpins₀ : MatchesPins pinned pin γ₀ :=
        fun t ht ↦ eval_eq_of_tendsto hlim fun k ↦ hγ_pins k t ht
      let ⟨hmin₀, hlen⟩ := discrete_to_continuum_core hΛ hβ hγ_ac
        (fun n ↦ ppcDiscrete_nonneg (Λ n) hβ.le _) hdisc_bdd hγ_le_ppc hφ hlim hac₀ hpins₀
        fun η hη hη_pins ↦
          have hη_hat_lip := semiSupervisedReparam_lipschitzWith_of_le pinned hη le_rfl
          (limsup_ppcDiscrete_le_of_sampleKnots (hΛ.comp hφ.tendsto_atTop) hβ.le
            (hM.comp hφ.tendsto_atTop) (fun k ↦ ppcDiscrete_nonneg (Λ (φ k)) hβ.le _)
            (isACCurve_of_lipschitzWith hη_hat_lip) hη_hat_lip fun k ↦ hmin (φ k)
            (a := sampleKnots (semiSupervisedReparam pinned hη) (M (φ k)))
            ((matchesDiscretePins_iff _ _ _).mpr fun t ht _ hj ↦ by
              rw [sampleKnots_apply, hj]
              exact semiSupervisedReparam_matchesPins hη hη_pins t ht)).trans_eq
            (ppc_semiSupervisedReparam Λ₀ β pinned hη)
      ⟨⟨hac₀, hpins₀, hmin₀⟩, hlen⟩
  obtain ⟨φ, γ₀, hφ, hlim, hac₀⟩ := semiSupervised_arzelaAscoli γ_star _ fun n ↦
    semiSupervisedReparam_lipschitzWith_of_le pinned (piecewiseGeodesic_isACCurve _) <| by
      rw [piecewiseGeodesic_curveLen, ← discreteLen_apply]
      exact (le_div_iff₀' hβ).mpr ((mul_discreteLen_le_ppcDiscrete (Λ n) β _).trans (hdisc_bdd n))
  obtain ⟨hmin₀, hlen₀⟩ := hpart2 φ γ₀ hφ hlim hac₀
  exact ⟨⟨φ, γ₀, hφ, hac₀, hmin₀.2.1, hlim, hmin₀, hlen₀⟩, hpart2⟩

end SemiSupervision

end Papers.arxiv_2505_04168
