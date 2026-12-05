module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05716.BackwardContraction
public import Papers.arxiv_2510_05716.Basic
public import Papers.arxiv_2510_05716.Lemmata
public import Papers.arxiv_2510_05716.LipschitzIterates

/-!
# Existence, Uniqueness, and Exponential Stability of Stationary SRE Solutions

This module formalizes Propositions 1 and 2 from Section `\ref{sec:results}` (and Section
`\ref{sec:proofs}`) of Frederik Krabbe's note (`arXiv:2510.05716`,
`note_3.tex`, specializing Theorem 3.1 of Bougerol 1993 and
Theorem 2.8 of Straumann & Mikosch 2006 to complete subsets `Y` of a separable Banach space `B`):

1. **Proposition 1 (`sreLimit`, `exists_stationary_ergodic_sre_solution`,
   `unique_stationary_sre_solution`, `proposition_1`)**:
   If `∃ y ∈ Y, 𝔼[log⁺ ‖Φ_0(y) - y‖] < ∞`, `𝔼[log⁺ Λ(Φ_0)] < ∞`, and
   `-∞ ≤ 𝔼[log Λ(Φ_0^{(r)})] < 0` (`r ≥ 1`), then `Y_t = lim_{n → ∞} Φ_t^{(n)}(y)` (`t ∈ ℤ`)
   exists almost surely in `Y` and is the unique stationary and ergodic solution in `Y` to
   `Y_t = Φ_t(Y_{t-1})` almost surely.
2. **Proposition 2 (`proposition_2`)**:
   Under the same hypotheses, any forward solution `Ybar_{t+1} = Φ_{t+1}(Ybar_t)` a.s. in `Y`
   satisfies `‖Ybar_t - Y_t‖ → 0` e.a.s. as `t → ∞`.

## Main declarations

- `Papers.«arxiv-2510.05716».sreLimit`
- `Papers.«arxiv-2510.05716».sreLimit_mem`
- `Papers.«arxiv-2510.05716».sreLimit_shift`
- `Papers.«arxiv-2510.05716».measurable_sreLimit`
- `Papers.«arxiv-2510.05716».exists_stationary_ergodic_sre_solution`
- `Papers.«arxiv-2510.05716».unique_stationary_sre_solution`
- `Papers.«arxiv-2510.05716».proposition_1`
- `Papers.«arxiv-2510.05716».proposition_2`

## Source correspondence

- `note_3.tex`, Section `\ref{sec:results}`,
  Proposition `\ref{prop:1}` (lines 129–147) and Section `\ref{sec:proofs}`
  (lines 173–175): `sreLimit`, `exists_stationary_ergodic_sre_solution`,
  `unique_stationary_sre_solution`, `proposition_1`.
- `note_3.tex`, Section `\ref{sec:results}`,
  Proposition `\ref{prop:2}` (lines 150–155) and Section `\ref{sec:proofs}`
  (lines 183–185): `proposition_2`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

section Propositions1And2

/-- Canonical backward-limit process `Y_t(ω) = lim_{n → ∞} Φ_t^{(n)}(ω)(y)` (`t : ℤ`) in `Y`,
defaulting to `y ∈ Y` on the null set where the backward orbit fails to converge in `Y`. -/
noncomputable def sreLimit {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    (Φ₀ : Ω → B → B) (θ : Ω ≃ᵐ Ω) (Y : Set B) (y : B) (t : ℤ) (ω : Ω) : B := by
  classical
  exact if h : ∃ z ∈ Y,
      Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n t y) atTop (𝓝 z) then
    Classical.choose h
  else y

/-- `sreLimit` takes values in `Y` everywhere. -/
theorem sreLimit_mem {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    {Φ₀ : Ω → B → B} {θ : Ω ≃ᵐ Ω} {Y : Set B} {y : B} (hy : y ∈ Y) (t : ℤ) (ω : Ω) :
    sreLimit Φ₀ θ Y y t ω ∈ Y := by
  classical
  unfold sreLimit
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hy

/-- If `n ↦ Φ_t^{(n)}(ω)(y)` converges to `z ∈ Y`, then `sreLimit Φ₀ θ Y y t ω = z`. -/
theorem sreLimit_eq_of_tendsto {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B] [T2Space B]
    {Φ₀ : Ω → B → B} {θ : Ω ≃ᵐ Ω} {Y : Set B} {y z : B} (hz : z ∈ Y) (t : ℤ) (ω : Ω)
    (htend : Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n t y) atTop (𝓝 z)) :
    sreLimit Φ₀ θ Y y t ω = z := by
  classical
  have hex : ∃ w ∈ Y,
      Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n t y) atTop (𝓝 w) :=
    ⟨z, hz, htend⟩
  unfold sreLimit
  simp only [hex, ↓reduceDIte]
  exact tendsto_nhds_unique (Classical.choose_spec hex).2 htend

/-- Strict shift equivariance of `sreLimit`: `sreLimit ... t (θ^s ω) = sreLimit ... (s + t) ω`
for all `s, t : ℤ` and `ω : Ω`. -/
theorem sreLimit_shift {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    (Φ₀ : Ω → B → B) (θ : Ω ≃ᵐ Ω) (Y : Set B) (y : B) (s t : ℤ) (ω : Ω) :
    sreLimit Φ₀ θ Y y t (zpowEquiv θ s ω) = sreLimit Φ₀ θ Y y (s + t) ω := by
  classical
  have hseq : (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u (zpowEquiv θ s ω)) n t y) =
      (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (s + t) y) := by
    funext n
    rw [iterBackward_shift, iterBackward_shift Φ₀ θ n (s + t) ω, zpowEquiv_apply_add]
  unfold sreLimit
  simp only [hseq]

/-- Strict stationarity relation `sreLimit ... t ω = sreLimit ... 0 (θ^t ω)` for all `t : ℤ`. -/
theorem sreLimit_eq_zero_shift {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    (Φ₀ : Ω → B → B) (θ : Ω ≃ᵐ Ω) (Y : Set B) (y : B) (t : ℤ) (ω : Ω) :
    sreLimit Φ₀ θ Y y t ω = sreLimit Φ₀ θ Y y 0 (zpowEquiv θ t ω) := by
  have h := sreLimit_shift Φ₀ θ Y y t 0 ω
  simpa using h.symm

/-- Measurability of `sreLimit Φ₀ θ Y y t` on a complete subset `Y` of a separable Banach space. -/
theorem measurable_sreLimit {Ω B : Type*} [MeasurableSpace Ω]
    {θ : Ω ≃ᵐ Ω}
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y) (t : ℤ) :
    Measurable (sreLimit Φ₀ θ Y y t) := by
  classical
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  have hΦ_maps : ∀ u ω, MapsTo (Φ u ω) Y Y := fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω)
  have hΦ_meas : ∀ u : ℤ, ∀ x ∈ Y, Measurable (fun ω ↦ Φ u ω x) := fun u x hx ↦
    (hΦ₀_meas x hx).comp (zpowEquiv θ u).measurable
  have hΦ_lip : ∀ u ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ u ω) Y := fun u ω ↦
    hΦ₀_lip (zpowEquiv θ u ω)
  let seq : ℕ → Ω → B := fun n ω ↦ iterBackward (fun u ↦ Φ u ω) n t y
  have hseq_meas : ∀ n : ℕ, Measurable (seq n) := fun n ↦
    measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n t hy
  let C : Set Ω := {ω : Ω | CauchySeq (fun n ↦ seq n ω)}
  have hC_eq : C = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
      {ω : Ω | dist (seq m ω) (seq n ω) < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [C, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hc k
      exact hc (1 / ((k : ℝ) + 1)) (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun m hm n hn ↦ lt_trans (hN m hm n hn) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((hseq_meas m).dist (hseq_meas n)) measurable_const
  let seq' : ℕ → Ω → B := fun n ↦ C.piecewise (seq n) (fun _ ↦ y)
  have hseq'_meas : ∀ n : ℕ, Measurable (seq' n) := fun n ↦
    Measurable.piecewise hC_meas (hseq_meas n) measurable_const
  have hseq'_tendsto : ∀ ω : Ω, Tendsto (fun n ↦ seq' n ω) atTop
      (𝓝 (sreLimit Φ₀ θ Y y t ω)) := by
    intro ω
    by_cases hω : ω ∈ C
    · obtain ⟨z, hzY, hztend⟩ := cauchySeq_tendsto_of_isComplete hY_complete
        (fun n ↦ iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n t hy) hω
      rw [sreLimit_eq_of_tendsto hzY t ω hztend]
      exact hztend.congr fun n ↦ (Set.piecewise_eq_of_mem C (seq n) (fun _ ↦ y) hω).symm
    · have hval : sreLimit Φ₀ θ Y y t ω = y := by
        unfold sreLimit
        split_ifs with hex
        · exfalso
          rcases hex with ⟨z, _, hztend⟩
          exact hω hztend.cauchySeq
        · rfl
      rw [hval]
      exact tendsto_const_nhds.congr fun n ↦
        (Set.piecewise_eq_of_notMem C (seq n) (fun _ ↦ y) hω).symm
  exact measurable_of_tendsto_metrizable hseq'_meas (tendsto_pi_nhds.mpr hseq'_tendsto)

/-- **Proposition 1 (Existence & Ergodicity, Krabbe 2025 / Bougerol 1993 Theorem 3.1)**:
Under `(i) ∃ y ∈ Y, 𝔼[log⁺ ‖Φ_0(y) - y‖] < ∞` and `(ii) 𝔼[log⁺ Λ(Φ_0)] < ∞` with
`-∞ ≤ 𝔼[log Λ(Φ_0^{(r)})] < 0` (`r ≥ 1`), the backward limit `Y_t = lim_{n → ∞} Φ_t^{(n)}(y)`
exists almost surely in `Y` for every `t : ℤ`, is strictly stationary and ergodic, and solves
`Y_t = Φ_t(Y_{t-1})` almost surely. -/
theorem exists_stationary_ergodic_sre_solution
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0))) :
    (∀ t : ℤ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n t y)
      atTop (𝓝 (sreLimit Φ₀ θ Y y t ω))) ∧
    (∀ t : ℤ, ∀ᵐ ω ∂μ, sreLimit Φ₀ θ Y y t ω = shiftMap Φ₀ θ t ω (sreLimit Φ₀ θ Y y (t - 1) ω)) ∧
    (∀ S : Set (ℤ → B), MeasurableSet S →
      (∀ s : ℤ, (fun x : ℤ → B ↦ fun t ↦ x (t + s)) ⁻¹' S = S) →
      μ {ω : Ω | (fun t ↦ sreLimit Φ₀ θ Y y t ω) ∈ S} = 0 ∨
        μ {ω : Ω | (fun t ↦ sreLimit Φ₀ θ Y y t ω) ∈ S} = 1) := by
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  have hΦ_maps : ∀ u ω, MapsTo (Φ u ω) Y Y := fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω)
  have hΦ_lip : ∀ u ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ u ω) Y := fun u ω ↦
    hΦ₀_lip (zpowEquiv θ u ω)
  have hL_eas : TendstoExpAE μ
      (fun (n : ℕ) (ω : Ω) ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n 0)) :=
    tendstoExpAE_lipConstOn_iterBackward herg hΦ₀_maps hΦ₀_meas hΦ₀_lip hlog_lip₀ hr hneg
  have hae_lim : ∀ t : ℤ, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ Φ u ω) n t y) atTop
        (𝓝 (sreLimit Φ₀ θ Y y t ω)) := by
    intro t
    have hL_t : TendstoExpAE μ
        (fun (n : ℕ) (ω : Ω) ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n t)) := by
      obtain ⟨γ, hγ, hae⟩ := hL_eas
      have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving t
      refine ⟨γ, hγ, ?_⟩
      filter_upwards [hmp.quasiMeasurePreserving.ae hae] with ω hω
      refine hω.congr fun n ↦ ?_
      congr 2
      exact (funext fun x ↦ congr_fun (iterBackward_shift Φ₀ θ n t ω) x).symm
    let Z : ℕ → Ω → ℝ := fun n ω ↦ ‖Φ (t - (n : ℤ)) ω y - y‖
    have hZ_nn : ∀ n ω, 0 ≤ Z n ω := fun _ _ ↦ norm_nonneg _
    have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦
      ((hΦ₀_meas y hy).comp (zpowEquiv θ (t - (n : ℤ))).measurable |>.sub measurable_const).norm
    have hZ_law : ∀ n : ℕ, Measure.map (Z n) μ = Measure.map (Z 0) μ := by
      intro n
      have hmp_n := zpowEquiv_measurePreserving herg.toMeasurePreserving (t - (n : ℤ))
      have hmp_0 := zpowEquiv_measurePreserving herg.toMeasurePreserving t
      have heq_n : Z n = (fun ω ↦ ‖Φ₀ ω y - y‖) ∘ zpowEquiv θ (t - (n : ℤ)) := rfl
      have heq_0 : Z 0 = (fun ω ↦ ‖Φ₀ ω y - y‖) ∘ zpowEquiv θ t := by
        ext ω
        simp [Z, Φ, shiftMap_def]
      have hm_base : Measurable (fun ω ↦ ‖Φ₀ ω y - y‖) :=
        ((hΦ₀_meas y hy).sub measurable_const).norm
      rw [heq_n, heq_0, ← Measure.map_map hm_base hmp_n.measurable, hmp_n.map_eq,
        ← Measure.map_map hm_base hmp_0.measurable, hmp_0.map_eq]
    have hZ_int : Integrable (fun ω ↦ log⁺ (Z 0 ω)) μ := by
      have hmp_0 := zpowEquiv_measurePreserving herg.toMeasurePreserving t
      have heq_0 : (fun ω ↦ log⁺ (Z 0 ω)) =
          (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) ∘ zpowEquiv θ t := by
        ext ω
        simp [Z, Φ, shiftMap_def]
      rw [heq_0]
      exact (hmp_0.integrable_comp_emb (zpowEquiv θ t).measurableEmbedding).mpr hlog_diff
    have hLZ : TendstoExpAE μ
        (fun n ω ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n t) * Z n ω) :=
      tendstoExpAE_mul_of_identDistrib
        (fun n ω ↦ lipConstOn_nonneg Y _) hZ_nn hZ_meas hZ_law hZ_int hL_t
    obtain ⟨ρ, hρ_pos, hρ_lt, hae_geom⟩ := hLZ.exists_geometric_bound
    filter_upwards [hae_geom] with ω ⟨C, hC_nn, hC_bound⟩
    have hcauchy : CauchySeq (fun n : ℕ ↦ iterBackward (fun u ↦ Φ u ω) n t y) := by
      refine cauchySeq_of_le_geometric ρ C hρ_lt fun n ↦ ?_
      rw [dist_eq_norm, iterBackward_succ_right, Function.comp_apply, norm_sub_rev]
      calc ‖iterBackward (fun u ↦ Φ u ω) n t (Φ (t - (n : ℤ)) ω y) -
              iterBackward (fun u ↦ Φ u ω) n t y‖
          ≤ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n t) *
              ‖Φ (t - (n : ℤ)) ω y - y‖ :=
            norm_sub_le_lipConstOn_mul
              (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
                (fun u ↦ hΦ_lip u ω) n t)
              (hΦ_maps (t - (n : ℤ)) ω hy) hy
        _ ≤ C * ρ ^ n := hC_bound n
    obtain ⟨z, hzY, hztend⟩ := cauchySeq_tendsto_of_isComplete hY_complete
      (fun n ↦ iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n t hy) hcauchy
    rwa [sreLimit_eq_of_tendsto hzY t ω hztend]
  refine ⟨hae_lim, ?_, ?_⟩
  · intro t
    filter_upwards [hae_lim t, hae_lim (t - 1)] with ω ht ht1
    have hcont : ContinuousOn (Φ t ω) Y := (hΦ_lip t ω).choose_spec.continuousOn
    have hcomp_tend : Tendsto (fun n : ℕ ↦ Φ t ω (iterBackward (fun u ↦ Φ u ω) n (t - 1) y))
        atTop (𝓝 (Φ t ω (sreLimit Φ₀ θ Y y (t - 1) ω))) :=
      (hcont.continuousWithinAt (sreLimit_mem hy (t - 1) ω)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
          (Eventually.of_forall fun n ↦ iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n (t - 1) hy))
    have hshift_tend : Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ Φ u ω) (n + 1) t y)
        atTop (𝓝 (sreLimit Φ₀ θ Y y t ω)) :=
      ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift_tend hcomp_tend
  · intro S hS hS_inv
    let Ψ : Ω → ℤ → B := fun ω t ↦ sreLimit Φ₀ θ Y y t ω
    have hΨ_meas : Measurable Ψ :=
      Measurable.of_eval fun t ↦ measurable_sreLimit hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy t
    have hpre_inv : θ ⁻¹' (Ψ ⁻¹' S) = Ψ ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage]
      have hshift_eq : Ψ (θ ω) = fun t ↦ Ψ ω (t + 1) := by
        funext t
        have h1 : θ ω = zpowEquiv θ 1 ω := rfl
        dsimp [Ψ]
        rw [h1, sreLimit_shift, add_comm]
      rw [hshift_eq]
      have hmem : (fun t ↦ Ψ ω (t + 1)) ∈ S ↔ Ψ ω ∈ (fun x : ℤ → B ↦ fun t ↦ x (t + 1)) ⁻¹' S :=
        Iff.rfl
      rw [hmem, hS_inv 1]
    have hae := herg.aeconst_set (hΨ_meas hS).nullMeasurableSet
      (by rw [hpre_inv])
    rw [eventuallyEmptyOrUniv_iff] at hae
    rcases hae with hemp | huniv
    · right
      rw [ae_iff] at hemp
      change μ (Ψ ⁻¹' S)ᶜ = 0 at hemp
      exact (prob_compl_eq_zero_iff (hΨ_meas hS)).mp hemp
    · left
      rw [ae_iff] at huniv
      dsimp [Ψ] at huniv
      simpa only [Set.mem_preimage, not_not] using huniv

/-- **Proposition 1 (Uniqueness among stationary solutions in `Y`, Krabbe 2025 / Bougerol 1993
Theorem 3.1 / Straumann & Mikosch 2006 Theorem 2.8)**:
Under the hypotheses of `exists_stationary_ergodic_sre_solution`, any stationary process
`(Z_t)_{t ∈ ℤ}` in `Y` solving `Z_t = Φ_t(Z_{t-1})` almost surely coincides almost surely with
`sreLimit Φ₀ θ Y y t` for every `t : ℤ`. -/
theorem unique_stationary_sre_solution
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0)))
    {Z : ℤ → Ω → B}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hZ_mem : ∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω ∈ Y)
    (hZ_sre : ∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω = shiftMap Φ₀ θ t ω (Z (t - 1) ω))
    (hZ_stat : ∀ t : ℤ, Measure.map (Z t) μ = Measure.map (Z 0) μ) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω = sreLimit Φ₀ θ Y y t ω := by
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  have hΦ_maps : ∀ u ω, MapsTo (Φ u ω) Y Y := fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω)
  have hΦ_meas : ∀ u : ℤ, ∀ x ∈ Y, Measurable (fun ω ↦ Φ u ω x) := fun u x hx ↦
    (hΦ₀_meas x hx).comp (zpowEquiv θ u).measurable
  have hΦ_lip : ∀ u ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ u ω) Y := fun u ω ↦
    hΦ₀_lip (zpowEquiv θ u ω)
  obtain ⟨hae_lim, _, _⟩ := exists_stationary_ergodic_sre_solution herg hY_complete
    hΦ₀_maps hΦ₀_meas hΦ₀_lip hy hlog_diff hlog_lip₀ hr hneg
  have hL_eas : TendstoExpAE μ
      (fun (n : ℕ) (ω : Ω) ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n 0)) :=
    tendstoExpAE_lipConstOn_iterBackward herg hΦ₀_maps hΦ₀_meas hΦ₀_lip hlog_lip₀ hr hneg
  intro t
  have hL_t : TendstoExpAE μ
      (fun (n : ℕ) (ω : Ω) ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n t)) := by
    obtain ⟨γ, hγ, hae⟩ := hL_eas
    have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving t
    refine ⟨γ, hγ, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with ω hω
    refine hω.congr fun n ↦ ?_
    congr 2
    exact (funext fun x ↦ congr_fun (iterBackward_shift Φ₀ θ n t ω) x).symm
  have hZ_iter : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      Z t ω = iterBackward (fun u ↦ Φ u ω) n t (Z (t - (n : ℤ)) ω) := by
    intro n
    induction n with
    | zero =>
      exact Eventually.of_forall fun ω ↦ by simp
    | succ n ih =>
      filter_upwards [ih, hZ_sre (t - (n : ℤ))] with ω h1 h2
      have hz : t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [iterBackward_succ_right, Function.comp_apply]
      rw [← hz]
      change Z t ω =
        iterBackward (fun u ↦ Φ u ω) n t (shiftMap Φ₀ θ (t - (n : ℤ)) ω (Z (t - (n : ℤ) - 1) ω))
      rw [← h2]
      exact h1
  let L_t : ℕ → Ω → ℝ := fun n ω ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n t)
  let W : ℕ → Ω → ℝ := fun n ω ↦ ‖Z (t - (n : ℤ)) ω - y‖
  have hW_law : ∀ n : ℕ, Measure.map (W n) μ = Measure.map (W 0) μ := by
    intro n
    have hm : Measurable (fun x : B ↦ ‖x - y‖) := (measurable_id.sub measurable_const).norm
    have heq_n : W n = (fun x : B ↦ ‖x - y‖) ∘ Z (t - (n : ℤ)) := rfl
    have heq_0 : W 0 = (fun x : B ↦ ‖x - y‖) ∘ Z (t - (0 : ℤ)) := rfl
    rw [heq_n, heq_0, ← Measure.map_map hm (hZ_meas _), ← Measure.map_map hm (hZ_meas _),
      hZ_stat (t - (n : ℤ)), hZ_stat (t - (0 : ℤ))]
  have hdiff_zero : ∀ ε : ℝ, 0 < ε →
      μ {ω : Ω | ε ≤ ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖} = 0 := by
    intro ε hε
    let S_err : Set Ω := {ω : Ω | ε ≤ ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖}
    have hlim_prob : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦
          μ {ω : Ω | δ ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖})
          atTop (𝓝 0) := by
      intro δ hδ
      let E : ℕ → Set Ω := fun n ↦
        {ω : Ω | δ ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖}
      have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := by
        intro n
        exact measurableSet_le measurable_const
          ((measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n t hy).sub
            (measurable_sreLimit hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy t)).norm
      have hlim_zero : ∀ᵐ ω ∂μ,
          Tendsto (fun n : ℕ ↦ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖)
            atTop (𝓝 0) := by
        filter_upwards [hae_lim t] with ω hω
        exact tendsto_iff_norm_sub_tendsto_zero.mp hω
      have hE_inter : μ (⋂ N : ℕ, ⋃ n ≥ N, E n) = 0 := by
        have hae_nmem : ∀ᵐ ω ∂μ, ω ∉ ⋂ N : ℕ, ⋃ n ≥ N, E n := by
          filter_upwards [hlim_zero] with ω hω hmem
          rw [Set.mem_iInter] at hmem
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω δ hδ
          obtain ⟨n, hnN, hnE⟩ := Set.mem_iUnion₂.mp (hmem N)
          have hlt := hN n hnN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
          exact not_le_of_gt hlt hnE
        have h1 := ae_iff.mp hae_nmem
        simpa only [not_not, Set.ofPred_mem_eq] using h1
      have htend_sup :
          Tendsto (fun N : ℕ ↦ μ (⋃ n ≥ N, E n)) atTop (𝓝 (μ (⋂ N : ℕ, ⋃ n ≥ N, E n))) :=
        tendsto_measure_iInter_atTop (fun N ↦ (MeasurableSet.iUnion fun n ↦
          MeasurableSet.iUnion fun _ ↦ hE_meas n).nullMeasurableSet)
          (fun a b hab ω hω ↦ by
            simp only [Set.mem_iUnion] at hω ⊢
            rcases hω with ⟨n, hn, hE⟩
            exact ⟨n, le_trans hab hn, hE⟩)
          ⟨0, measure_ne_top μ _⟩
      rw [hE_inter] at htend_sup
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sup
        (fun _ ↦ bot_le) (fun N ↦ measure_mono fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨N, le_rfl, hω⟩)
    have hL_prob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ μ {ω : Ω | δ ≤ L_t n ω}) atTop (𝓝 0) := by
      intro δ hδ
      let E : ℕ → Set Ω := fun n ↦ {ω : Ω | δ ≤ L_t n ω}
      have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
        measurableSet_le measurable_const
          (measurable_lipConstOn
            (fun x hx ↦ measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n t hx)
            (fun ω ↦ iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
              (fun u ↦ hΦ_lip u ω) n t))
      have hE_inter : μ (⋂ N : ℕ, ⋃ n ≥ N, E n) = 0 := by
        have hae_nmem : ∀ᵐ ω ∂μ, ω ∉ ⋂ N : ℕ, ⋃ n ≥ N, E n := by
          filter_upwards [hL_t.ae_tendsto_zero] with ω hω hmem
          rw [Set.mem_iInter] at hmem
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω δ hδ
          obtain ⟨n, hnN, hnE⟩ := Set.mem_iUnion₂.mp (hmem N)
          have hlt := hN n hnN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (lipConstOn_nonneg Y _)] at hlt
          exact not_le_of_gt hlt hnE
        have h1 := ae_iff.mp hae_nmem
        simpa only [not_not, Set.ofPred_mem_eq] using h1
      have htend_sup :
          Tendsto (fun N : ℕ ↦ μ (⋃ n ≥ N, E n)) atTop (𝓝 (μ (⋂ N : ℕ, ⋃ n ≥ N, E n))) :=
        tendsto_measure_iInter_atTop (fun N ↦ (MeasurableSet.iUnion fun n ↦
          MeasurableSet.iUnion fun _ ↦ hE_meas n).nullMeasurableSet)
          (fun a b hab ω hω ↦ by
            simp only [Set.mem_iUnion] at hω ⊢
            rcases hω with ⟨n, hn, hE⟩
            exact ⟨n, le_trans hab hn, hE⟩)
          ⟨0, measure_ne_top μ _⟩
      rw [hE_inter] at htend_sup
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sup
        (fun _ ↦ bot_le) (fun N ↦ measure_mono fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨N, le_rfl, hω⟩)
    have hbound_k : ∀ k : ℕ, μ S_err ≤ μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep_n : ∀ n : ℕ, μ S_err ≤
          μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} +
          μ {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} +
          μ {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖} := by
        intro n
        have hW_eq : μ {ω : Ω | ((k : ℝ) + 1) < W n ω} = μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} := by
          have hm_W : ∀ m : ℕ, Measurable (W m) := fun m ↦
            ((hZ_meas (t - (m : ℤ))).sub measurable_const).norm
          have hpre : ∀ m : ℕ, {ω : Ω | ((k : ℝ) + 1) < W m ω} = (W m) ⁻¹' Set.Ioi ((k : ℝ) + 1) :=
            fun _ ↦ rfl
          rw [hpre n, hpre 0, ← Measure.map_apply (hm_W n) measurableSet_Ioi,
            ← Measure.map_apply (hm_W 0) measurableSet_Ioi, hW_law n]
        have hae_sub : ∀ᵐ ω ∂μ, ω ∈ S_err →
            ω ∈ {ω : Ω | ((k : ℝ) + 1) < W n ω} ∪
              {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} ∪
              {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖} := by
          filter_upwards [hZ_iter n, hZ_mem (t - (n : ℤ))] with ω hiter hmem hS
          simp only [S_err, Set.mem_ofPred_eq, Set.mem_union] at hS ⊢
          have htri : ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖ ≤
              L_t n ω * W n ω +
                ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖ := by
            calc ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖
                ≤ ‖Z t ω - iterBackward (fun u ↦ Φ u ω) n t y‖ +
                    ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ L_t n ω * W n ω +
                    ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖ := by
                  gcongr
                  rw [hiter]
                  exact norm_sub_le_lipConstOn_mul
                    (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
                      (fun u ↦ hΦ_lip u ω) n t) hmem hy
          by_cases hY : ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖
          · right; exact hY
          · left
            push Not at hY
            have hLW : ε / 2 ≤ L_t n ω * W n ω := by linarith
            by_cases hW : ((k : ℝ) + 1) < W n ω
            · left; exact hW
            · right
              push Not at hW
              rw [div_le_iff₀ hk_pos]
              exact hLW.trans (mul_le_mul_of_nonneg_left hW (lipConstOn_nonneg Y _))
        calc μ S_err
            ≤ μ ({ω : Ω | ((k : ℝ) + 1) < W n ω} ∪
                {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} ∪
                {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖}) :=
              measure_mono_ae hae_sub
          _ ≤ μ ({ω : Ω | ((k : ℝ) + 1) < W n ω} ∪
                {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω}) +
              μ {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖} :=
              measure_union_le _ _
          _ ≤ μ {ω : Ω | ((k : ℝ) + 1) < W n ω} +
              μ {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} +
              μ {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖} := by
              gcongr
              exact measure_union_le _ _
          _ = μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} +
              μ {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} +
              μ {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖} := by
              rw [hW_eq]
      have htend_rhs : Tendsto (fun n : ℕ ↦
          μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} +
          μ {ω : Ω | (ε / 2) / ((k : ℝ) + 1) ≤ L_t n ω} +
          μ {ω : Ω | ε / 2 ≤ ‖iterBackward (fun u ↦ Φ u ω) n t y - sreLimit Φ₀ θ Y y t ω‖})
          atTop (𝓝 (μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω} + 0 + 0)) :=
        (tendsto_const_nhds.add (hL_prob _ (div_pos (half_pos hε) hk_pos))).add
          (hlim_prob _ (half_pos hε))
      rw [add_zero, add_zero] at htend_rhs
      exact ge_of_tendsto' htend_rhs hstep_n
    have hinter_empty : (⋂ k : ℕ, {ω : Ω | ((k : ℝ) + 1) < W 0 ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨k, hk⟩ := exists_nat_gt (W 0 ω)
      exact ⟨k, hk.le.trans (le_add_of_nonneg_right zero_le_one)⟩
    have htend_tail : Tendsto (fun k : ℕ ↦ μ {ω : Ω | ((k : ℝ) + 1) < W 0 ω}) atTop (𝓝 0) := by
      have h0 : μ (⋂ k : ℕ, {ω : Ω | ((k : ℝ) + 1) < W 0 ω}) = 0 := by simp [hinter_empty]
      rw [← h0]
      refine tendsto_measure_iInter_atTop (fun k ↦ ?_) (fun a b hab ω hω ↦ ?_)
        ⟨0, measure_ne_top μ _⟩
      · have hm0 : Measurable (W 0) :=
          ((hZ_meas (t - (0 : ℤ))).sub measurable_const).norm
        exact (measurableSet_lt measurable_const hm0).nullMeasurableSet
      · simp only [Set.mem_ofPred_eq] at hω ⊢
        have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
        exact hab'.trans_lt hω
    exact le_antisymm (ge_of_tendsto' htend_tail hbound_k) bot_le
  have hunion_zero :
      μ (⋃ m : ℕ, {ω : Ω | 1 / ((m : ℝ) + 1) ≤ ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖}) = 0 :=
    measure_iUnion_null fun m ↦ hdiff_zero _ (by positivity)
  have hae_nmem :
      ∀ᵐ ω ∂μ, ω ∉ ⋃ m : ℕ, {ω : Ω | 1 / ((m : ℝ) + 1) ≤ ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖} := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hunion_zero
  filter_upwards [hae_nmem] with ω hω
  rw [Set.mem_iUnion, not_exists] at hω
  rw [← sub_eq_zero]
  by_contra hne
  have hpos : 0 < ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖ := norm_pos_iff.mpr hne
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖)
  have hle : 1 / ((m : ℝ) + 1) ≤ ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * ‖Z t ω - sreLimit Φ₀ θ Y y t ω‖ := (div_lt_iff₀ hpos).mp hm
    linarith
  exact hω m hle

/-- **Proposition 1 (Combined statement, Krabbe 2025, Section `\\ref{sec:results}`)**:
Combines `exists_stationary_ergodic_sre_solution` and `unique_stationary_sre_solution`. -/
theorem proposition_1
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0))) :
    (∀ t : ℤ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n t y)
      atTop (𝓝 (sreLimit Φ₀ θ Y y t ω))) ∧
    (∀ t : ℤ, ∀ᵐ ω ∂μ, sreLimit Φ₀ θ Y y t ω = shiftMap Φ₀ θ t ω (sreLimit Φ₀ θ Y y (t - 1) ω)) ∧
    (∀ S : Set (ℤ → B), MeasurableSet S →
      (∀ s : ℤ, (fun x : ℤ → B ↦ fun t ↦ x (t + s)) ⁻¹' S = S) →
      μ {ω : Ω | (fun t ↦ sreLimit Φ₀ θ Y y t ω) ∈ S} = 0 ∨
        μ {ω : Ω | (fun t ↦ sreLimit Φ₀ θ Y y t ω) ∈ S} = 1) ∧
    (∀ Z : ℤ → Ω → B,
      (∀ t : ℤ, Measurable (Z t)) →
      (∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω ∈ Y) →
      (∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω = shiftMap Φ₀ θ t ω (Z (t - 1) ω)) →
      (∀ t : ℤ, Measure.map (Z t) μ = Measure.map (Z 0) μ) →
      ∀ t : ℤ, ∀ᵐ ω ∂μ, Z t ω = sreLimit Φ₀ θ Y y t ω) := by
  obtain ⟨h1, h2, h3⟩ := exists_stationary_ergodic_sre_solution herg hY_complete
    hΦ₀_maps hΦ₀_meas hΦ₀_lip hy hlog_diff hlog_lip₀ hr hneg
  exact ⟨h1, h2, h3, fun Z hZm hZmem hZsre hZstat ↦
    unique_stationary_sre_solution herg hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy
      hlog_diff hlog_lip₀ hr hneg hZm hZmem hZsre hZstat⟩

/-- **Proposition 2 (Exponentially fast almost sure stability, Krabbe 2025 / Bougerol 1993
Theorem 3.1)**:
Under the hypotheses of Proposition 1, any forward process `(Ybar_t)_{t ∈ ℕ}` in `Y` satisfying
`Ybar_{t+1} = Φ_{t+1}(Ybar_t)` almost surely satisfies `‖Ybar_t - Y_t‖ → 0` e.a.s. as `t → ∞`. -/
theorem proposition_2
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0)))
    {Ybar : ℕ → Ω → B}
    (hYbar_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, Ybar t ω ∈ Y)
    (hYbar_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ, Ybar (t + 1) ω = shiftMap Φ₀ θ (t + 1) ω (Ybar t ω)) :
    TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ ‖Ybar t ω - sreLimit Φ₀ θ Y y t ω‖) := by
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  have hΦ_maps : ∀ u ω, MapsTo (Φ u ω) Y Y := fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω)
  have hΦ_lip : ∀ u ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ u ω) Y := fun u ω ↦
    hΦ₀_lip (zpowEquiv θ u ω)
  obtain ⟨_, hsol, _⟩ := exists_stationary_ergodic_sre_solution herg hY_complete
    hΦ₀_maps hΦ₀_meas hΦ₀_lip hy hlog_diff hlog_lip₀ hr hneg
  have hae_iter : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      Ybar t ω = iterBackward (fun u ↦ Φ u ω) t (t : ℤ) (Ybar 0 ω) ∧
      sreLimit Φ₀ θ Y y t ω = iterBackward (fun u ↦ Φ u ω) t (t : ℤ) (sreLimit Φ₀ θ Y y 0 ω) := by
    rw [ae_all_iff]
    intro t
    induction t with
    | zero =>
      exact Eventually.of_forall fun _ ↦ ⟨rfl, rfl⟩
    | succ t ih =>
      have hsol_t := hsol ((t + 1 : ℕ) : ℤ)
      filter_upwards [ih, hYbar_sre t, hsol_t] with ω ⟨ih1, ih2⟩ hstep1 hstep2
      have hsub : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by
        push_cast
        ring
      refine ⟨?_, ?_⟩
      · rw [iterBackward_succ, Function.comp_apply, hsub, ← ih1]
        exact hstep1
      · rw [iterBackward_succ, Function.comp_apply, hsub, ← ih2]
        simpa [hsub] using hstep2
  have hL_diag : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) t (t : ℤ))) :=
    tendstoExpAE_lipConstOn_iterBackward_diag herg hΦ₀_maps hΦ₀_meas hΦ₀_lip
      hlog_lip₀ hr hneg
  have hprod := hL_diag.mul_ae_const (fun ω ↦ ‖Ybar 0 ω - sreLimit Φ₀ θ Y y 0 ω‖)
  refine hprod.mono ?_
  filter_upwards [hae_iter, hYbar_mem 0] with ω hiter hmem0
  refine Eventually.of_forall fun t ↦ ?_
  refine ⟨norm_nonneg _, ?_⟩
  rcases hiter t with ⟨h1, h2⟩
  rw [h1, h2, mul_comm]
  exact norm_sub_le_lipConstOn_mul
    (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω) (fun u ↦ hΦ_lip u ω) t (t : ℤ))
    hmem0 (sreLimit_mem hy 0 ω)

end Propositions1And2

end Papers.arxiv_2510_05716
