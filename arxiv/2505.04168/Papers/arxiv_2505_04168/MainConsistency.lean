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


public import Papers.arxiv_2505_04168.SeriationCorollaries
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Main Wasserstein Principal Curve Consistency Theorems

Section 1 (`thm:main-intro`, `main.tex:172-194`) and Section 4.1 (`main.tex:1005-1023`):
Main consistency theorems in `WassersteinSpace 2 V` for compact convex Euclidean domains under
doubly empirical sampling (Parts 1 & 2 of `thm:iterated-glivenko-cantelli`) and on the canonical
Euclidean `L²` standard simplex under finite-reads multinomial noise (Parts 1 & 2 of
`prop:finite-reads`), together with anchored non-vacuous product-space witness realizations, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_04168

open Filter Function MeasureTheory ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability (empiricalMeasureOfFintype)
open scoped ENNReal NNReal Topology unitInterval

section MainIntro

/-- Discrete-to-continuum seriation consistency along a sequence of empirical probability measures
`Λs : ℕ → ProbabilityMeasure X` approximating `curvePushforward ρ`: weak-* convergence to
`curvePushforward ρ`, double-subsequence uniform convergence of constant-speed piecewise-geodesic
interpolations of `ppcDiscrete` minimizers to an order-preserving or order-reversing
reparametrization of `ρ`, and subsequence-free Hausdorff range convergence (`thm:main-intro`,
`main.tex:172-180, 1005-1023`). -/
abbrev DiscretePrincipalCurveConsistent {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : C(I, X)) (Λs : ℕ → ProbabilityMeasure X) : Prop :=
  Tendsto Λs atTop (𝓝 (curvePushforward ρ)) ∧
  (∀ {β : ℕ → ℝ}, (∀ j, 0 < β j) → Tendsto β atTop (𝓝 0) →
    ∀ {N M_disc : ℕ → ℕ → ℕ}, (∀ j, Tendsto (N j) atTop atTop) →
    (∀ j, Tendsto (M_disc j) atTop atTop) →
    ∀ {knots_star : ∀ j m, Fin (M_disc j m + 1) → X},
    (∀ j m, IsMinOn (ppcDiscrete (Λs (N j m)) (β j)) Set.univ (knots_star j m)) →
    ∃ (φ_disc : ℕ → ℕ → ℕ) (γ_beta : ℕ → C(I, X))
      (ψ_beta : ℕ → ℕ) (γ_star : C(I, X)),
      (∀ j, StrictMono (φ_disc j)) ∧
      (∀ j, HasConstSpeed (γ_beta j) ∧
        IsPPCMinimizer (curvePushforward ρ) (β j) (γ_beta j) ∧
        Tendsto ((fun m ↦ piecewiseGeodesicConstSpeed (knots_star j m)) ∘ φ_disc j) atTop
          (𝓝 (γ_beta j)) ∧
        Tendsto (fun r ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star j (φ_disc j r))))
          atTop (𝓝 (curveLen (γ_beta j)))) ∧
      StrictMono ψ_beta ∧ Tendsto (γ_beta ∘ ψ_beta) atTop (𝓝 γ_star) ∧ HasConstSpeed γ_star ∧
      (γ_star = constSpeedReparam ρ ∨ γ_star = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ_star = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ_star.comp χ)) ∧
  (∀ {ε : ℝ}, 0 < ε → ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ → ∃ N₀ K₀ : ℕ,
    ∀ k ≥ N₀, ∀ K ≥ K₀, ∀ knots : Fin (K + 1) → X,
    IsMinOn (ppcDiscrete (Λs k) β) Set.univ knots →
    Metric.hausdorffDist (Set.range (piecewiseGeodesicConstSpeed knots)) (Set.range ρ) < ε)

/-- Core almost-sure `W₂` principal curve consistency along any deterministic sequence of
`ProbabilityMeasure (ProbabilityMeasure V)` measures converging weakly to `(curveDistribution ρ).map
hW` almost surely (`thm:main-intro`, `main.tex:172-180, 1005-1023`). -/
theorem main_intro_of_ae_tendsto {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [IsGeodesicSpace V] [MeasurableSpace V] [BorelSpace V]
    (ρ : C(I, WassersteinSpace 2 V)) (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    [MeasurableSpace Ω] (P : Measure Ω)
    (Λhat : ℕ → Ω → ProbabilityMeasure (ProbabilityMeasure V))
    (h_ae :
      let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ Λhat k ω) atTop (𝓝 ((curveDistribution ρ).map hW))) :
    let _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ∀ᵐ ω ∂P, DiscretePrincipalCurveConsistent ρ (fun k ↦ (Λhat k ω).map hW.symm) := by
  intro _ hW
  have _ : CompactSpace (WassersteinSpace 2 V) :=
    WassersteinCompact.compactSpace_wassersteinSpace ENNReal.ofNat_ne_top
  filter_upwards [h_ae] with ω hω
  have hconv : Tendsto (fun k ↦ (Λhat k ω).map hW.symm) atTop (𝓝 (curvePushforward ρ)) := by
    have h1 := (ProbabilityMeasure.continuous_map hW.symm.continuous).tendsto _ |>.comp hω
    have h2 : ((curveDistribution ρ).map
        (WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top)).map
        hW.symm = curvePushforward ρ := by
      dsimp only [hW]
      rw [map_homeomorphProbabilityMeasure_symm_map, curveDistribution_eq_curvePushforward]
    simpa only [Function.comp_def, h2] using h1
  exact ⟨hconv,
    fun {β} hβ_pos hβ_lim {N M} hN hM {knots_star} hmin ↦
      discrete_to_continuum_seriation hρ hρ_inj hconv hβ_pos hβ_lim hN hM hmin,
    fun {ε} hε ↦ hausdorffDist_discrete_to_continuum_seriation hρ hρ_inj hconv hε⟩

/-- `DiscretePrincipalCurveConsistent` specialized to `WassersteinSpace 2 V` for a compact
convex subset `V ⊆ ℝ^d` and a sequence of laws `Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure V)`
pulled back along `homeomorphProbabilityMeasureOfCompact 2 V`. -/
abbrev ConvexW2CurveConsistent {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace V] (hVv : Convex ℝ V)
    (ρ : C(I, WassersteinSpace 2 V))
    (Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure V)) : Prop :=
  let _ : IsGeodesicSpace V := WassersteinCompact.isGeodesicSpace_subtype_of_convex hVv
  let _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
  DiscretePrincipalCurveConsistent ρ (fun k ↦ (Λs k).map hW.symm)

/-- **Main Consistency Theorem (`thm:main-intro`, `main.tex:172-180, 1005-1023`) — Part 1
(arbitrary `M N → ∞` along a deterministic subsequence)**: on any compact convex subset
`V ⊆ ℝ^d` and any AC injective curve `ρ : C(I, WassersteinSpace 2 V)`, with probability `1`
along a deterministic subsequence `φ_N`, minimizers of the discretized `W₂` principal curve
objective on doubly empirical batches `doublyEmp` converge both subsequentially uniformly (to an
order-preserving or order-reversing reparametrization of `ρ`) and subsequence-free in Hausdorff
distance on ranges. -/
theorem main_intro_doublyEmpirical_part1 {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hVc : IsCompact V) (hVv : Convex ℝ V) :
    let _ : CompactSpace V := isCompact_iff_compactSpace.1 hVc
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ∀ (ρ : C(I, WassersteinSpace 2 V)), IsACCurve ρ → Injective ρ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {M : ℕ → ℕ} (hM : ∀ N, 0 < M N), Tendsto M atTop atTop →
      ∀ (μ : ℕ → Ω → ProbabilityMeasure V), (∀ i, Measurable (μ i)) → iIndepFun μ P →
      (∀ i, P.map (μ i) = (((curveDistribution ρ).map hW :
        ProbabilityMeasure (ProbabilityMeasure V)) : Measure (ProbabilityMeasure V))) →
      ∀ (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V), (∀ N n m, Measurable (X N n m)) →
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (((curveDistribution ρ).map hW : ProbabilityMeasure (ProbabilityMeasure V)) :
            Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) →
      ∃ φ_N : ℕ → ℕ, StrictMono φ_N ∧ ∀ᵐ ω ∂P,
        ConvexW2CurveConsistent hVv ρ (fun k ↦ doublyEmp hM X (φ_N k) ω) := by
  intro _ hW ρ hρ hρ_inj Ω _ P _ M hM hM_top μ hμ_meas hμ_indep hμ_law X hX_meas hX_joint
  have _ : IsGeodesicSpace V := WassersteinCompact.isGeodesicSpace_subtype_of_convex hVv
  obtain ⟨_, _, φ_N, hφ, h_ae⟩ := iterated_glivenko_cantelli_part1 ((curveDistribution ρ).map hW)
    P hM hM_top μ hμ_meas hμ_indep hμ_law X hX_meas hX_joint
  exact ⟨φ_N, hφ, main_intro_of_ae_tendsto ρ hρ hρ_inj P (fun k ω ↦ doublyEmp hM X (φ_N k) ω) h_ae⟩

/-- **Main Consistency Theorem (`thm:main-intro`, `main.tex:172-180, 1005-1023`) — Part 2
(full almost-sure consistency under `M N ≥ C * (log N)^q`)**: specialization for Lipschitz `ρ`
(`main.tex:174` footnote) with no outer subsequence extraction on `N`. -/
theorem main_intro_doublyEmpirical_part2 {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hVc : IsCompact V) (hVv : Convex ℝ V) :
    let _ : CompactSpace V := isCompact_iff_compactSpace.1 hVc
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ∀ (ρ : C(I, WassersteinSpace 2 V)) {L : ℝ≥0}, LipschitzWith L ρ → Injective ρ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {M : ℕ → ℕ} (hM : ∀ N, 0 < M N),
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) →
      ∀ (μ : ℕ → Ω → ProbabilityMeasure V), (∀ i, Measurable (μ i)) → iIndepFun μ P →
      (∀ i, P.map (μ i) = (((curveDistribution ρ).map hW :
        ProbabilityMeasure (ProbabilityMeasure V)) : Measure (ProbabilityMeasure V))) →
      ∀ (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V), (∀ N n m, Measurable (X N n m)) →
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (((curveDistribution ρ).map hW : ProbabilityMeasure (ProbabilityMeasure V)) :
            Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) →
      ∀ᵐ ω ∂P,
        ConvexW2CurveConsistent hVv ρ (fun N ↦ doublyEmp hM X N ω) := by
  intro _ hW ρ L hρ_lip hρ_inj Ω _ P _ M hM hM_rate μ hμ_meas hμ_indep hμ_law X
    hX_meas hX_joint
  have _ : IsGeodesicSpace V := WassersteinCompact.isGeodesicSpace_subtype_of_convex hVv
  exact main_intro_of_ae_tendsto ρ (isACCurve_of_lipschitzWith hρ_lip) hρ_inj P
    (fun N ω ↦ doublyEmp hM X N ω)
    (iterated_glivenko_cantelli_part2 ((curveDistribution ρ).map hW) P hM hM_rate μ hμ_meas
      hμ_indep hμ_law X hX_meas hX_joint)

/-- **Non-vacuity realization of `thm:main-intro`**: explicit product probability space
`(Ω, P, μ, X)` on any compact convex domain `V ⊆ ℝ^d` carrying the full doubly-empirical i.i.d.
sampling law and satisfying full a.s. consistency under `M N ≥ C * (log N)^q`. -/
theorem main_intro_doublyEmpirical_witness {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hVc : IsCompact V) (hVv : Convex ℝ V) :
    let _ : CompactSpace V := isCompact_iff_compactSpace.1 hVc
    let _ : IsGeodesicSpace V :=
      (WassersteinCompact.compactSpace_and_isGeodesicSpace_of_isCompact_convex hVc hVv).2
    let _ : CompactSpace (WassersteinSpace 2 V) :=
      WassersteinCompact.compactSpace_wassersteinSpace ENNReal.ofNat_ne_top
    let _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ∀ (ρ : C(I, WassersteinSpace 2 V)) {L : ℝ≥0}, LipschitzWith L ρ → Injective ρ →
      ∀ {M : ℕ → ℕ} (hM : ∀ N, 0 < M N),
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : ℕ → Ω → ProbabilityMeasure V)
        (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V),
        (∀ i, Measurable (μ i)) ∧
        iIndepFun μ P ∧
        (∀ i, P.map (μ i) = (((curveDistribution ρ).map hW :
          ProbabilityMeasure (ProbabilityMeasure V)) : Measure (ProbabilityMeasure V))) ∧
        (∀ N n m, Measurable (X N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
            (((curveDistribution ρ).map hW : ProbabilityMeasure (ProbabilityMeasure V)) :
              Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
        ∀ᵐ ω ∂P,
          ConvexW2CurveConsistent hVv ρ (fun N ↦ doublyEmp hM X N ω) := by
  intro _ _ _ _ hW ρ L hρ_lip hρ_inj M hM hM_rate
  obtain ⟨Ω, _, P, _, μ, X, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint⟩ :=
    exists_doublyEmpirical_space_uniform ((curveDistribution ρ).map hW) M
  refine ⟨Ω, inferInstance, P, inferInstance, μ, X, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint,
    ?_⟩
  exact main_intro_doublyEmpirical_part2 hVc hVv ρ hρ_lip hρ_inj P hM hM_rate μ
    hμ_meas hμ_indep hμ_law X hX_meas hX_joint

/-- Scoped `CompactSpace` instance on the Euclidean `L²` standard simplex
`Optimization.stdSimplex (Fin d)`. -/
scoped instance instCompactSpaceStdSimplex (d : ℕ) :
    CompactSpace (Optimization.stdSimplex (Fin d)) :=
  isCompact_iff_compactSpace.1 Optimization.isCompact_stdSimplex

/-- Canonical homeomorphism `W₂(Δ^{d-1}) ≃ₜ 𝒫(Δ^{d-1})` on the compact Euclidean `L²` standard
simplex `Optimization.stdSimplex (Fin d)`. -/
noncomputable abbrev stdSimplexW2Homeo (d : ℕ) :
    WassersteinSpace 2 (Optimization.stdSimplex (Fin d)) ≃ₜ
      ProbabilityMeasure (Optimization.stdSimplex (Fin d)) :=
  WassersteinCompact.homeomorphProbabilityMeasureOfCompact
    2 (Optimization.stdSimplex (Fin d)) ENNReal.ofNat_ne_top

/-- `DiscretePrincipalCurveConsistent` specialized to `WassersteinSpace 2 Δ^{d-1}` on the
Euclidean `L²` standard simplex `Optimization.stdSimplex (Fin d)`. -/
abbrev StdSimplexW2CurveConsistent {d : ℕ}
    (ρ : C(I, WassersteinSpace 2 (Optimization.stdSimplex (Fin d))))
    (Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Prop :=
  ConvexW2CurveConsistent Optimization.convex_stdSimplex ρ Λs

/-- **Finite-reads version of `thm:main-intro` (`main.tex:184-194, 913-933`) — Part 1
(arbitrary `M N → ∞` along a deterministic subsequence)**: on the canonical Euclidean `L²` standard
simplex `Optimization.stdSimplex (Fin d)`, under noisy multinomial reads `Y` with `M N → ∞`,
`M N / RTotal N → 0`, and uniform low-read concentration, there exists a deterministic subsequence
`φ_N` along which discrete `W₂` principal curve minimizers on `noisyEmp` converge a.s. both
subsequentially uniformly and subsequence-free in Hausdorff distance on ranges. -/
theorem main_intro_finiteReads {d : ℕ} [NeZero d]
    (ρ : C(I, WassersteinSpace 2 (Optimization.stdSimplex (Fin d)))) {L : ℝ≥0}
    (hρ_lip : LipschitzWith L ρ) (hρ_inj : Injective ρ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hM_top : Tendsto M atTop atTop)
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
      ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
          ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)
            ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    {c : ℝ} (hc : 0 < c)
    (hR_unif : Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
      P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0))
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (hY_joint : ∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
      P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) :
    ∃ φ_N : ℕ → ℕ, StrictMono φ_N ∧ ∀ᵐ ω ∂P,
      StdSimplexW2CurveConsistent ρ (fun k ↦ noisyEmp hM Y (φ_N k) ω) := by
  have _ : IsGeodesicSpace (Optimization.stdSimplex (Fin d)) :=
    WassersteinCompact.isGeodesicSpace_subtype_of_convex Optimization.convex_stdSimplex
  obtain ⟨_, _, φ_N, hφ, h_ae⟩ := finite_reads_converges_in_probability
    ((curveDistribution ρ).map (stdSimplexW2Homeo d)) P hM hM_top hRTotal hMR_lim μ hμ_meas
    hμ_indep hμ_law X hX_meas hX_joint R hR_meas hc hR_unif Y hY_meas hY_joint
  exact ⟨φ_N, hφ, main_intro_of_ae_tendsto ρ (isACCurve_of_lipschitzWith hρ_lip) hρ_inj P
    (fun k ω ↦ noisyEmp hM Y (φ_N k) ω) h_ae⟩

/-- **Non-vacuity realization of finite-reads `thm:main-intro`**: explicit joint product space
`(Ω, P, μ, X, R, Y)` on the canonical Euclidean `L²` standard simplex
`Optimization.stdSimplex (Fin d)` carrying the full three-level sampling law (`μ`, `X`, `R`, `Y`,
`multinomialReadKernel`, `multinomialReadBlockKernel`) and satisfying finite-reads `W₂` consistency
along a subsequence. -/
theorem main_intro_finiteReads_witness {d : ℕ} [NeZero d]
    (ρ : C(I, WassersteinSpace 2 (Optimization.stdSimplex (Fin d)))) {L : ℝ≥0}
    (hρ_lip : LipschitzWith L ρ) (hρ_inj : Injective ρ)
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N) (hM_top : Tendsto M atTop atTop)
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
      (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
      (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
      (c : ℝ)
      (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
      (φ_N : ℕ → ℕ),
      (∀ i, Measurable (μ i)) ∧
      iIndepFun μ P ∧
      (∀ i, P.map (μ i) = (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
        ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)) ∧
      (∀ N n m, Measurable (X N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
            ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)
              ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
      (∀ N n m, Measurable (fun ω ↦ R N n ω m)) ∧
      0 < c ∧
      Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0) ∧
      (∀ N n m, Measurable (Y N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
        P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) ∧
      (∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
            multinomialReadBlockKernel (M N)) ∧
      StrictMono φ_N ∧ ∀ᵐ ω ∂P,
        StdSimplexW2CurveConsistent ρ (fun k ↦ noisyEmp hM Y (φ_N k) ω) := by
  obtain ⟨Ω, _, P, _, μ, X, R, c, Y, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hR_meas, hc,
      hR_unif, hY_meas, hY_joint, hR_indep, hY_block⟩ :=
    exists_finiteReads_space ((curveDistribution ρ).map (stdSimplexW2Homeo d)) hM hRTotal hMR_lim
  obtain ⟨φ_N, hφ, hae⟩ := main_intro_finiteReads ρ hρ_lip hρ_inj P hM hM_top hRTotal hMR_lim μ
    hμ_meas hμ_indep hμ_law X hX_meas hX_joint R hR_meas hc hR_unif Y hY_meas hY_joint
  exact ⟨Ω, inferInstance, P, inferInstance, μ, X, R, c, Y, φ_N, hμ_meas, hμ_indep, hμ_law,
    hX_meas, hX_joint, hR_meas, hc, hR_unif, hY_meas, hY_joint, hR_indep, hY_block, hφ, hae⟩

/-- **Finite-reads version of `thm:main-intro` (`main.tex:184-194, 913-933`) — Part 2
(full almost-sure consistency without subsequence extraction under `M N ≥ C * (log N)^q`)**:
on the canonical Euclidean `L²` standard simplex `Optimization.stdSimplex (Fin d)`, under
noisy multinomial block reads `Y` with independent cell read counts `R`, `M N ≥ C * (log N)^q`,
`M N / RTotal N → 0`, and uniform low-read concentration, discrete `W₂` principal curve minimizers
on `noisyEmp` converge a.s. both subsequentially uniformly and subsequence-free in Hausdorff
distance on ranges, with no outer subsequence extraction on `N`. -/
theorem main_intro_finiteReads_part2 {d : ℕ} [NeZero d]
    (ρ : C(I, WassersteinSpace 2 (Optimization.stdSimplex (Fin d)))) {L : ℝ≥0}
    (hρ_lip : LipschitzWith L ρ) (hρ_inj : Injective ρ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ))
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0))
    (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
    (hμ_meas : ∀ i, Measurable (μ i)) (hμ_indep : iIndepFun μ P)
    (hμ_law : ∀ i, P.map (μ i) = (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
      ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _))
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hX_meas : ∀ N n m, Measurable (X N n m))
    (hX_joint : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
        (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
          ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)
            ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N))
    (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
    (hR_meas : ∀ N n m, Measurable (fun ω ↦ R N n ω m))
    {c : ℝ} (hc : 0 < c)
    (hR_unif : Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
      P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0))
    (hR_indep : ∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
    (hY_meas : ∀ N n m, Measurable (Y N n m))
    (hY_block : ∀ N, 0 < N → ∀ n : Fin N,
      P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
        (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
          multinomialReadBlockKernel (M N)) :
    ∀ᵐ ω ∂P, StdSimplexW2CurveConsistent ρ (fun N ↦ noisyEmp hM Y N ω) := by
  have _ : IsGeodesicSpace (Optimization.stdSimplex (Fin d)) :=
    WassersteinCompact.isGeodesicSpace_subtype_of_convex Optimization.convex_stdSimplex
  exact main_intro_of_ae_tendsto ρ (isACCurve_of_lipschitzWith hρ_lip) hρ_inj P
    (fun N ω ↦ noisyEmp hM Y N ω)
    (finite_reads_converges_ae ((curveDistribution ρ).map (stdSimplexW2Homeo d)) P hM hM_rate
      hRTotal hMR_lim μ hμ_meas hμ_indep hμ_law X hX_meas hX_joint R hR_meas hc hR_unif hR_indep
      Y hY_meas hY_block)

/-- **Non-vacuity realization of finite-reads `thm:main-intro` (Part 2, full a.s. consistency)**:
explicit joint product space `(Ω, P, μ, X, R, Y)` on `Optimization.stdSimplex (Fin d)` carrying
the full three-level sampling law and satisfying full almost-sure `W₂` consistency without outer
subsequence extraction under `M N ≥ C * (log N)^q` and `M N / RTotal N → 0`. -/
theorem main_intro_finiteReads_part2_witness {d : ℕ} [NeZero d]
    (ρ : C(I, WassersteinSpace 2 (Optimization.stdSimplex (Fin d)))) {L : ℝ≥0}
    (hρ_lip : LipschitzWith L ρ) (hρ_inj : Injective ρ)
    {M RTotal : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ))
    (hRTotal : ∀ N, 0 < RTotal N)
    (hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Ω → ProbabilityMeasure (Optimization.stdSimplex (Fin d)))
      (X : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d))
      (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
      (c : ℝ)
      (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → Optimization.stdSimplex (Fin d)),
      (∀ i, Measurable (μ i)) ∧
      iIndepFun μ P ∧
      (∀ i, P.map (μ i) = (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
        ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)) ∧
      (∀ N n m, Measurable (X N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
          (((curveDistribution ρ).map (stdSimplexW2Homeo d) :
            ProbabilityMeasure (ProbabilityMeasure (Optimization.stdSimplex (Fin d)))) : Measure _)
              ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
      (∀ N n m, Measurable (fun ω ↦ R N n ω m)) ∧
      0 < c ∧
      Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
        P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0) ∧
      (∀ N n m, Measurable (Y N n m)) ∧
      (∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
        P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) ∧
      (∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P) ∧
      (∀ N, 0 < N → ∀ n : Fin N,
        P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
          (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
            multinomialReadBlockKernel (M N)) ∧
      ∀ᵐ ω ∂P, StdSimplexW2CurveConsistent ρ (fun N ↦ noisyEmp hM Y N ω) := by
  obtain ⟨Ω, _, P, _, μ, X, R, c, Y, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hR_meas, hc,
      hR_unif, hY_meas, hY_joint, hR_indep, hY_block⟩ :=
    exists_finiteReads_space ((curveDistribution ρ).map (stdSimplexW2Homeo d)) hM hRTotal hMR_lim
  refine ⟨Ω, inferInstance, P, inferInstance, μ, X, R, c, Y, hμ_meas, hμ_indep, hμ_law,
    hX_meas, hX_joint, hR_meas, hc, hR_unif, hY_meas, hY_joint, hR_indep, hY_block, ?_⟩
  exact main_intro_finiteReads_part2 ρ hρ_lip hρ_inj P hM hM_rate hRTotal hMR_lim μ hμ_meas
    hμ_indep hμ_law X hX_meas hX_joint R hR_meas hc hR_unif hR_indep Y hY_meas hY_block

end MainIntro

section NonVacuityRealizations

private lemma dist_dirac_wasserstein2 {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (x y : X) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    dist (WassersteinSpace.mk (diracProba x)
        (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _))
      (WassersteinSpace.mk (diracProba y)
        (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _)) =
      dist x y := by
  intro _
  rw [WassersteinSpace.dist_def, WassersteinSpace.coe_mk, WassersteinSpace.coe_mk]
  change (wassersteinEDist 2 (Measure.dirac x) (Measure.dirac y)).toReal = dist x y
  rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero x y, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

private lemma isometry_dirac_wasserstein2 {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    Isometry fun x : X ↦
      WassersteinSpace.mk (diracProba x)
        (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _) := by
  intro _ x y
  rw [edist_dist, edist_dist, dist_dirac_wasserstein2]

private lemma inv_four_mul_log_sq_le_succ (N : ℕ) (hN : 1 ≤ N) :
    (1 / 4 : ℝ) * (Real.log N) ^ (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have hspos : 0 < Real.sqrt N := lt_of_lt_of_le zero_lt_one hs1
  have hlog_nn : 0 ≤ Real.log (Real.sqrt N) := Real.log_nonneg hs1
  have hlog_le : Real.log (Real.sqrt N) ≤ Real.sqrt N :=
    (Real.log_le_sub_one_of_pos hspos).trans (sub_le_self _ zero_le_one)
  have hlog_N : Real.log N = 2 * Real.log (Real.sqrt N) := by
    rw [← Real.sq_sqrt hNpos.le, Real.log_pow]; norm_num
  have hsq : (Real.log N) ^ (2 : ℝ) ≤ 4 * (N : ℝ) := by
    rw [Real.rpow_two, hlog_N, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc 4 * (Real.log (Real.sqrt N)) ^ 2
        ≤ 4 * (Real.sqrt N) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by norm_num)
      _ = 4 * (N : ℝ) := by rw [Real.sq_sqrt hNpos.le]
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
  linarith

/-- Concrete non-vacuity realization of `main_intro_doublyEmpirical_witness` on the closed unit
disk in `ℝ²` with `ρ₀ t = δ_{(t, 0)}`, `M N = N + 1` (satisfying `M N → ∞` and the polylog rate),
and the full doubly-empirical sampling law. -/
theorem exists_main_intro_doublyEmpirical_realization :
    let V : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let _ : CompactSpace V := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    let _ : IsGeodesicSpace V :=
      (WassersteinCompact.compactSpace_and_isGeodesicSpace_of_isCompact_convex
        (isCompact_closedBall 0 1) (convex_closedBall 0 1)).2
    let _ : CompactSpace (WassersteinSpace 2 V) :=
      WassersteinCompact.compactSpace_wassersteinSpace ENNReal.ofNat_ne_top
    let _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ∃ (ρ₀ : C(I, WassersteinSpace 2 V)) (M : ℕ → ℕ) (hM : ∀ N, 0 < M N),
      LipschitzWith 1 ρ₀ ∧ Injective ρ₀ ∧ Tendsto M atTop atTop ∧
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : ℕ → Ω → ProbabilityMeasure V)
        (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V),
        (∀ i, Measurable (μ i)) ∧
        iIndepFun μ P ∧
        (∀ i, P.map (μ i) = (((curveDistribution ρ₀).map hW :
          ProbabilityMeasure (ProbabilityMeasure V)) : Measure (ProbabilityMeasure V))) ∧
        (∀ N n m, Measurable (X N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
            (((curveDistribution ρ₀).map hW : ProbabilityMeasure (ProbabilityMeasure V)) :
              Measure (ProbabilityMeasure V)) ⊗ₘ TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
        ∀ᵐ ω ∂P,
          ConvexW2CurveConsistent (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ρ₀
            (fun N ↦ doublyEmp hM X N ω) := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hVc : IsCompact V := isCompact_closedBall 0 1
  have hVv : Convex ℝ V := convex_closedBall 0 1
  have _ : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have _ : IsGeodesicSpace V := WassersteinCompact.isGeodesicSpace_subtype_of_convex hVv
  have _ : CompactSpace (WassersteinSpace 2 V) :=
    WassersteinCompact.compactSpace_wassersteinSpace ENNReal.ofNat_ne_top
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have h0V : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := Metric.mem_closedBall_self zero_le_one
  have heV : e ∈ V := by simp [V, Metric.mem_closedBall, dist_zero_right, he_norm]
  let x (t : I) : V :=
    ⟨AffineMap.lineMap 0 e (t : ℝ), hVv.lineMap_mem h0V heV t.2⟩
  have hx_isom : Isometry x := fun s t ↦ by
    rw [edist_dist, edist_dist, Subtype.dist_eq, dist_lineMap_lineMap, dist_zero_left, he_norm,
      mul_one, Subtype.dist_eq]
  have hρ_isom : Isometry fun t : I ↦
      WassersteinSpace.mk (diracProba (x t))
        (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _) :=
    (isometry_dirac_wasserstein2 (X := V)).comp hx_isom
  let ρ₀ : C(I, WassersteinSpace 2 V) := ⟨_, hρ_isom.continuous⟩
  have hρ_lip : LipschitzWith 1 ρ₀ := hρ_isom.lipschitzWith
  have hρ_inj : Injective ρ₀ := hρ_isom.injective
  let M : ℕ → ℕ := fun N ↦ N + 1
  have hM : ∀ N, 0 < M N := fun N ↦ Nat.succ_pos N
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_mono Nat.le_succ tendsto_id
  have hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ) :=
    ⟨1 / 4, by norm_num, 2, by norm_num, 1, fun N hN ↦ inv_four_mul_log_sq_le_succ N hN⟩
  obtain ⟨Ω, mΩ, P, hP, μ, X, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hae⟩ :=
    main_intro_doublyEmpirical_witness hVc hVv ρ₀ hρ_lip hρ_inj hM hM_rate
  exact ⟨ρ₀, M, hM, hρ_lip, hρ_inj, hM_top, hM_rate, Ω, mΩ, P, hP, μ, X, hμ_meas, hμ_indep,
    hμ_law, hX_meas, hX_joint, hae⟩

private lemma exists_stdSimplex2_curve_and_rates :
    let V := Optimization.stdSimplex (Fin 2)
    ∃ (ρ₀ : C(I, WassersteinSpace 2 V)) (M RTotal : ℕ → ℕ),
      (∀ N, 0 < M N) ∧
      LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ ρ₀ ∧ Injective ρ₀ ∧
      Tendsto M atTop atTop ∧
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) ∧
      (∀ N, 0 < RTotal N) ∧
      Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0) := by
  let V := Optimization.stdSimplex (Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ ∈ Optimization.stdSimplex (Fin 2) := single_mem_stdSimplex 0
  have he₁ : e₁ ∈ Optimization.stdSimplex (Fin 2) := single_mem_stdSimplex 1
  have hdist_e : dist e₀ e₁ = Real.sqrt 2 := by
    have hsq : dist e₀ e₁ ^ 2 = 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [e₀, e₁, EuclideanSpace.single, Real.dist_eq]
      norm_num
    rw [← Real.sqrt_sq dist_nonneg, hsq]
  let x (t : I) : V :=
    ⟨AffineMap.lineMap e₀ e₁ (t : ℝ), Optimization.convex_stdSimplex.lineMap_mem he₀ he₁ t.2⟩
  have hx_dist (s t : I) : dist (x s) (x t) = Real.sqrt 2 * dist s t := by
    rw [Subtype.dist_eq, dist_lineMap_lineMap, hdist_e, mul_comm, Subtype.dist_eq]
  have hx_lip : LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ x :=
    LipschitzWith.of_dist_le_mul fun s t ↦ (hx_dist s t).le
  have hx_inj : Injective x := fun s t hst ↦ by
    have h0 : dist (x s) (x t) = 0 := by rw [hst, dist_self]
    rw [hx_dist] at h0
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    exact dist_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hsqrt_ne)
  let ρFun : I → WassersteinSpace 2 V := fun t ↦
    WassersteinSpace.mk (diracProba (x t))
      (WassersteinCompact.hasFiniteMoment_of_compactSpace 2 _)
  have hρ_lip : LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ ρFun :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_dirac_wasserstein2, hx_dist]; exact le_rfl
  have hρ_inj : Injective ρFun := (isometry_dirac_wasserstein2 (X := V)).injective.comp hx_inj
  let ρ₀ : C(I, WassersteinSpace 2 V) := ⟨ρFun, hρ_lip.continuous⟩
  let M : ℕ → ℕ := fun N ↦ N + 1
  let RTotal : ℕ → ℕ := fun N ↦ (N + 1) ^ 2
  have hM : ∀ N, 0 < M N := fun N ↦ Nat.succ_pos N
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_mono Nat.le_succ tendsto_id
  have hM_rate : ∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ) :=
    ⟨1 / 4, by norm_num, 2, by norm_num, 1, fun N hN ↦ inv_four_mul_log_sq_le_succ N hN⟩
  have hRTotal : ∀ N, 0 < RTotal N := fun N ↦ pow_pos (Nat.succ_pos N) 2
  have hMR_lim : Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0) := by
    have hfun : (fun N : ℕ ↦ (M N : ℝ) / (RTotal N : ℝ)) = fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ := by
      ext N
      have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [M, RTotal]
      push_cast
      rw [sq, div_mul_eq_div_div, div_self hpos, one_div]
    rw [hfun]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨ρ₀, M, RTotal, hM, hρ_lip, hρ_inj, hM_top, hM_rate, hRTotal, hMR_lim⟩

/-- Concrete non-vacuity realization of `main_intro_finiteReads_witness` on the Euclidean `L²`
`2`-simplex `Optimization.stdSimplex (Fin 2)` with `ρ₀ t = δ_{(1 - t, t)}`, `M N = N + 1`,
`RTotal N = (N + 1) ^ 2`, and the full three-level finite-reads sampling law. -/
theorem exists_main_intro_finiteReads_realization :
    let V := Optimization.stdSimplex (Fin 2)
    ∃ (ρ₀ : C(I, WassersteinSpace 2 V)) (M RTotal : ℕ → ℕ) (hM : ∀ N, 0 < M N),
      LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ ρ₀ ∧ Injective ρ₀ ∧
      Tendsto M atTop atTop ∧ (∀ N, 0 < RTotal N) ∧
      Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : ℕ → Ω → ProbabilityMeasure V)
        (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
        (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
        (c : ℝ)
        (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V) (φ_N : ℕ → ℕ),
        (∀ i, Measurable (μ i)) ∧
        iIndepFun μ P ∧
        (∀ i, P.map (μ i) = (((curveDistribution ρ₀).map (stdSimplexW2Homeo 2) :
          ProbabilityMeasure (ProbabilityMeasure V)) : Measure _)) ∧
        (∀ N n m, Measurable (X N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
            (((curveDistribution ρ₀).map (stdSimplexW2Homeo 2) :
              ProbabilityMeasure (ProbabilityMeasure V)) : Measure _) ⊗ₘ
                TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
        (∀ N n m, Measurable (fun ω ↦ R N n ω m)) ∧
        0 < c ∧
        Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
          P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0) ∧
        (∀ N n m, Measurable (Y N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
          P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
            (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) ∧
        (∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
            (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
              multinomialReadBlockKernel (M N)) ∧
        StrictMono φ_N ∧ ∀ᵐ ω ∂P,
          StdSimplexW2CurveConsistent ρ₀ (fun k ↦ noisyEmp hM Y (φ_N k) ω) := by
  obtain ⟨ρ₀, M, RTotal, hM, hρ_lip, hρ_inj, hM_top, _, hRTotal, hMR_lim⟩ :=
    exists_stdSimplex2_curve_and_rates
  obtain ⟨Ω, mΩ, P, hP, μ, X, R, c, Y, φ_N, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint,
      hR_meas, hc, hR_unif, hY_meas, hY_joint, hR_indep, hY_block, hφ, hae⟩ :=
    main_intro_finiteReads_witness (d := 2) ρ₀ hρ_lip hρ_inj hM hM_top hRTotal hMR_lim
  exact ⟨ρ₀, M, RTotal, hM, hρ_lip, hρ_inj, hM_top, hRTotal, hMR_lim, Ω, mΩ, P, hP, μ, X, R, c,
    Y, φ_N, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hR_meas, hc, hR_unif, hY_meas, hY_joint,
    hR_indep, hY_block, hφ, hae⟩

/-- Concrete non-vacuity realization of `main_intro_finiteReads_part2_witness` on the Euclidean
`L²` `2`-simplex `Optimization.stdSimplex (Fin 2)` with `ρ₀ t = δ_{(1 - t, t)}`, `M N = N + 1`
(satisfying `M N ≥ (1/4) * (log N)²`), `RTotal N = (N + 1) ^ 2`, and the full three-level
finite-reads sampling law with full almost-sure `W₂` consistency without subsequence extraction. -/
theorem exists_main_intro_finiteReads_part2_realization :
    let V := Optimization.stdSimplex (Fin 2)
    ∃ (ρ₀ : C(I, WassersteinSpace 2 V)) (M RTotal : ℕ → ℕ) (hM : ∀ N, 0 < M N),
      LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ ρ₀ ∧ Injective ρ₀ ∧
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℝ, 1 < q ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * (Real.log N) ^ q ≤ (M N : ℝ)) ∧
      (∀ N, 0 < RTotal N) ∧
      Tendsto (fun N ↦ (M N : ℝ) / (RTotal N : ℝ)) atTop (𝓝 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : ℕ → Ω → ProbabilityMeasure V)
        (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V)
        (R : (N : ℕ) → Fin N → Ω → Fin (M N) → ℕ)
        (c : ℝ)
        (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V),
        (∀ i, Measurable (μ i)) ∧
        iIndepFun μ P ∧
        (∀ i, P.map (μ i) = (((curveDistribution ρ₀).map (stdSimplexW2Homeo 2) :
          ProbabilityMeasure (ProbabilityMeasure V)) : Measure _)) ∧
        (∀ N n m, Measurable (X N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ (μ n ω, fun m ↦ X N n m ω)) =
            (((curveDistribution ρ₀).map (stdSimplexW2Homeo 2) :
              ProbabilityMeasure (ProbabilityMeasure V)) : Measure _) ⊗ₘ
                TauCeti.MeasureTheory.iidBlockKernel (M N)) ∧
        (∀ N n m, Measurable (fun ω ↦ R N n ω m)) ∧
        0 < c ∧
        Tendsto (fun N ↦ ⨆ n : Fin N, ⨆ m : Fin (M N),
          P.real {ω | (R N n ω m : ℝ) ≤ c * ((RTotal N : ℝ) / (M N : ℝ))}) atTop (𝓝 0) ∧
        (∀ N n m, Measurable (Y N n m)) ∧
        (∀ N, 0 < N → ∀ n : Fin N, ∀ m : Fin (M N),
          P.map (fun ω ↦ ((R N n ω m, X N n m ω), Y N n m ω)) =
            (P.map (fun ω ↦ (R N n ω m, X N n m ω))) ⊗ₘ multinomialReadKernel) ∧
        (∀ N, 0 < N → ∀ n : Fin N, iIndepFun (fun m ω ↦ R N n ω m) P) ∧
        (∀ N, 0 < N → ∀ n : Fin N,
          P.map (fun ω ↦ ((R N n ω, fun m ↦ X N n m ω), fun m ↦ Y N n m ω)) =
            (P.map (fun ω ↦ (R N n ω, fun m ↦ X N n m ω))) ⊗ₘ
              multinomialReadBlockKernel (M N)) ∧
        ∀ᵐ ω ∂P,
          StdSimplexW2CurveConsistent ρ₀ (fun N ↦ noisyEmp hM Y N ω) := by
  obtain ⟨ρ₀, M, RTotal, hM, hρ_lip, hρ_inj, _, hM_rate, hRTotal, hMR_lim⟩ :=
    exists_stdSimplex2_curve_and_rates
  obtain ⟨Ω, mΩ, P, hP, μ, X, R, c, Y, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint,
      hR_meas, hc, hR_unif, hY_meas, hY_joint, hR_indep, hY_block, hae⟩ :=
    main_intro_finiteReads_part2_witness (d := 2) ρ₀ hρ_lip hρ_inj hM hM_rate hRTotal hMR_lim
  exact ⟨ρ₀, M, RTotal, hM, hρ_lip, hρ_inj, hM_rate, hRTotal, hMR_lim, Ω, mΩ, P, hP, μ, X, R, c,
    Y, hμ_meas, hμ_indep, hμ_law, hX_meas, hX_joint, hR_meas, hc, hR_unif, hY_meas, hY_joint,
    hR_indep, hY_block, hae⟩

end NonVacuityRealizations

end Papers.arxiv_2505_04168
