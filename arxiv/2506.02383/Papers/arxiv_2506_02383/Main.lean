module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.CircleRotation
public import Papers.arxiv_2506_02383.EntropyBoundsAndConjugacy
public import Papers.arxiv_2506_02383.Genericity
public import Papers.arxiv_2506_02383.SphereExample

/-!
# Main Theorem, Corollaries, and Joint Non-Vacuity Witnesses (`arXiv:2506.02383`)

Assembles the main theorem (nonnegativity and Items (1)–(6)), Corollaries 1 and 2, and Example
`\label{eno}` of E. Rego, C. Rojas, and X. Wen, *Rescaled topological entropy*
(`arXiv:2506.02383v1`), strictly under standard Lean axioms, together with concrete joint
non-vacuity witnesses on `RiemannianCircle1` and `RiemannianTorus2`.

## Main declarations

- `Papers.arxiv_2506_02383.main_theorem_nonneg`,
  `Papers.arxiv_2506_02383.main_theorem_item1`..`main_theorem_item6`,
  `Papers.arxiv_2506_02383.main_theorem`: the Main Theorem (Items (1)–(6)).
- `Papers.arxiv_2506_02383.corollary_1`, `Papers.arxiv_2506_02383.corollary_2`,
  `Papers.arxiv_2506_02383.corollary_2_kstar`: Corollaries 1 and 2.
- `Papers.arxiv_2506_02383.example_eno`, `Papers.arxiv_2506_02383.example_eno_seq`: Example
  `eno` on `RiemannianSphere2`.
- `Papers.arxiv_2506_02383.circleRot_joint_witness`,
  `Papers.arxiv_2506_02383.torusPositiveEntropy_joint_witness`: concrete joint witnesses.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Main Theorem (lines 220–240), Corollary 1 (lines 255–259), Corollary 2
(lines 268–270), and Example `\label{eno}` (lines 1153–1274).
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

section MainTheoremAndCorollaries

universe u₁ u₂ u₃ u₄ u₅ u₆

section GeneralClosedManifold

variable {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u₃} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- Nonnegativity of `rescaledTopEntropy`. -/
theorem main_theorem_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    0 ≤ rescaledTopEntropy X hv :=
  rescaledTopEntropy_nonneg X hv

/-- **Main Theorem, Item (1)**: for every Borel probability measure `μ` with `μ (singSet X) = 0`,
`rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv`. -/
theorem main_theorem_item1 [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv :=
  rescaledMetricEntropy_le_rescaledTopEntropy X hv μ hμ_sing

omit [IsRiemannianManifold I M] in
/-- **Main Theorem, Item (1) (`EReal` form)**. -/
theorem main_theorem_item1_ereal [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropyEReal X (flowOfVecField X hv) μ ≤
      rescaledTopEntropyEReal X (flowOfVecField X hv) :=
  rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal X hv μ hμ_sing

/-- **Main Theorem, Item (1) (supremum form)**. -/
theorem main_theorem_item1_iSup [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    (⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0),
      rescaledMetricEntropy X hv μ) ≤ rescaledTopEntropy X hv :=
  iSup_rescaledMetricEntropy_le_rescaledTopEntropy X hv

/-- **Main Theorem, Item (2)**: `topologicalEntropy X hv ≤ rescaledTopEntropy X hv`. -/
theorem main_theorem_item2 (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    topologicalEntropy X hv ≤ rescaledTopEntropy X hv :=
  topologicalEntropy_le_rescaledTopEntropy X hv

omit [IsRiemannianManifold I M] in
/-- **Main Theorem, Item (2) (`EReal` form)**. -/
theorem main_theorem_item2_ereal (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ ≤
      rescaledTopEntropyEReal X (flowOfVecField X hv) :=
  coverEntropy_time_one_le_rescaledTopEntropyEReal X hv

/-- **Main Theorem, Item (3)**: if `X` is nonsingular (`singSet X = ∅`), then
`topologicalEntropy X hv = rescaledTopEntropy X hv`. -/
theorem main_theorem_item3 (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hsing : singSet X = ∅) :
    topologicalEntropy X hv = rescaledTopEntropy X hv :=
  topologicalEntropy_eq_rescaledTopEntropy_of_singSet_eq_empty X hv hsing

/-- **Main Theorem, Item (6)**: if `X` is rescaling expansive and `Sing(X)` is dynamically
isolated, then `limsup_{t → ∞} t⁻¹ log v(t) < ⊤` and
`(limsup_{t → ∞} t⁻¹ log v(t)).toReal ≤ e^*(X)`. -/
theorem main_theorem_item6 (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop < ⊤ ∧
      (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop).toReal ≤ rescaledTopEntropy X hv :=
  periodicOrbitCount_toReal_limsup_le_rescaledTopEntropy X hv hexp hiso

/-- **Main Theorem, Item (6) (`EReal` form)**. -/
theorem main_theorem_item6_ereal (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
      atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  periodicOrbitCount_limsup_le_rescaledTopEntropy X hv hexp hiso

/-- **Corollary 1 (`\eqref{precatorinho}` for $k^*$-expansive vector fields)**. -/
theorem corollary_1 (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop < ⊤ ∧
      (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop).toReal ≤ rescaledTopEntropy X hv :=
  periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive X hv hexp hiso

/-- **Corollary 1 (`EReal` form)**. -/
theorem corollary_1_ereal (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
      atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  periodicOrbitCount_limsup_le_rescaledTopEntropy_of_isKStarExpansive X hv hexp hiso

/-- **Corollary 2 (rescaling-expansive $C^r$-generic periodic orbit bound)**. -/
theorem corollary_2 {r : ℕ∞} [IsManifold I r M]
    [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I] (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsRescalingExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop < ⊤ ∧
          (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop).toReal ≤ rescaledTopEntropy X hv :=
  eventually_residual_periodicOrbitCount_toReal_limsup_le hr

/-- **Corollary 2 (rescaling-expansive, `EReal` form)**. -/
theorem corollary_2_ereal {r : ℕ∞} [IsManifold I r M]
    [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I] (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsRescalingExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  eventually_residual_periodicOrbitCount_limsup_le hr

/-- **Corollary 2 ($k^*$-expansive $C^r$-generic periodic orbit bound)**. -/
theorem corollary_2_kstar {r : ℕ∞} [IsManifold I r M]
    [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I] (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsKStarExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop < ⊤ ∧
          (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop).toReal ≤ rescaledTopEntropy X hv :=
  eventually_residual_periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive hr

/-- **Corollary 2 ($k^*$-expansive, `EReal` form)**. -/
theorem corollary_2_kstar_ereal {r : ℕ∞} [IsManifold I r M]
    [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I] (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsKStarExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  eventually_residual_periodicOrbitCount_limsup_le_of_isKStarExpansive hr

end GeneralClosedManifold

/-- **Main Theorem, Item (4)**: there exists a $C^\infty$ vector field on the two-torus
`RiemannianTorus2` with strictly positive rescaled topological entropy and zero classical
topological entropy. -/
theorem main_theorem_item4 :
    ∃ X : Cₛ^∞⟮torusModel; EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        fun p : RiemannianTorus2 ↦ TangentSpace torusModel p⟯,
      0 < rescaledTopEntropy X (X.contMDiff.of_le (by simp)) ∧
        topologicalEntropy X (X.contMDiff.of_le (by simp)) = 0 ∧
        topologicalEntropy X (X.contMDiff.of_le (by simp)) ≠
          rescaledTopEntropy X (X.contMDiff.of_le (by simp)) :=
  exists_smooth_vecField_torus_rescaledTopEntropy_pos

/-- **Main Theorem, Item (5)**: rescaled topologically conjugate $C^1$ vector fields on closed
manifolds have equal rescaled topological entropy. -/
theorem main_theorem_item5
    {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    {H₁ : Type u₂} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N : Type u₃} [MetricSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    [BoundarylessManifold I₁ N] [RiemannianBundle (fun y : N ↦ TangentSpace I₁ y)]
    [IsContinuousRiemannianBundle E₁ (fun y : N ↦ TangentSpace I₁ y)] [CompactSpace N]
    {E₂ : Type u₄} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {H₂ : Type u₅} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M : Type u₆} [MetricSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
    [BoundarylessManifold I₂ M] [RiemannianBundle (fun x : M ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E₂ (fun x : M ↦ TangentSpace I₂ x)] [CompactSpace M]
    {Y : (y : N) → TangentSpace I₁ y}
    {hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N))}
    {X : (x : M) → TangentSpace I₂ x}
    {hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M))}
    {h : N ≃ M} (hconj : IsRescaledConj Y hY X hX h) :
    rescaledTopEntropy X hX = rescaledTopEntropy Y hY :=
  hconj.rescaledTopEntropy_eq

/-- **Main Theorem, Item (5) (`EReal` form)**. -/
theorem main_theorem_item5_ereal
    {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    {H₁ : Type u₂} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N : Type u₃} [MetricSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    [BoundarylessManifold I₁ N] [RiemannianBundle (fun y : N ↦ TangentSpace I₁ y)]
    [IsContinuousRiemannianBundle E₁ (fun y : N ↦ TangentSpace I₁ y)] [CompactSpace N]
    {E₂ : Type u₄} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {H₂ : Type u₅} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M : Type u₆} [MetricSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
    [BoundarylessManifold I₂ M] [RiemannianBundle (fun x : M ↦ TangentSpace I₂ x)]
    [IsContinuousRiemannianBundle E₂ (fun x : M ↦ TangentSpace I₂ x)] [CompactSpace M]
    {Y : (y : N) → TangentSpace I₁ y}
    {hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N))}
    {X : (x : M) → TangentSpace I₂ x}
    {hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M))}
    {h : N ≃ M} (hconj : IsRescaledConj Y hY X hX h) :
    rescaledTopEntropyEReal X (flowOfVecField X hX) =
      rescaledTopEntropyEReal Y (flowOfVecField Y hY) :=
  hconj.rescaledTopEntropyEReal_eq

/-- **Main Theorem (`arXiv:2506.02383`, Section 1)**: assigns `rescaledTopEntropy X hv ≥ 0` to
every $C^1$ vector field on a closed Riemannian manifold and establishes all six properties (1)–(6).
-/
theorem main_theorem
    {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u₃} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    0 ≤ rescaledTopEntropy X hv ∧
    (∀ μ : Measure M, IsProbabilityMeasure μ → μ (singSet X) = 0 →
      rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv) ∧
    topologicalEntropy X hv ≤ rescaledTopEntropy X hv ∧
    (singSet X = ∅ → topologicalEntropy X hv = rescaledTopEntropy X hv) ∧
    (∃ X_T2 : Cₛ^∞⟮torusModel; EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        fun p : RiemannianTorus2 ↦ TangentSpace torusModel p⟯,
      0 < rescaledTopEntropy X_T2 (X_T2.contMDiff.of_le (by simp)) ∧
        topologicalEntropy X_T2 (X_T2.contMDiff.of_le (by simp)) = 0 ∧
        topologicalEntropy X_T2 (X_T2.contMDiff.of_le (by simp)) ≠
          rescaledTopEntropy X_T2 (X_T2.contMDiff.of_le (by simp))) ∧
    (∀ {E₁ : Type u₄} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
        {H₁ : Type u₅} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
        {N : Type u₆} [MetricSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
        [BoundarylessManifold I₁ N] [RiemannianBundle (fun y : N ↦ TangentSpace I₁ y)]
        [IsContinuousRiemannianBundle E₁ (fun y : N ↦ TangentSpace I₁ y)] [CompactSpace N]
        (Y : (y : N) → TangentSpace I₁ y)
        (hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N)))
        (h : N ≃ M), IsRescaledConj Y hY X hv h →
          rescaledTopEntropy X hv = rescaledTopEntropy Y hY) ∧
    (IsRescalingExpansive X hv → IsDynamicallyIsolatedSing X hv →
      Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop < ⊤ ∧
        (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop).toReal ≤ rescaledTopEntropy X hv) :=
  ⟨main_theorem_nonneg X hv,
   fun μ _ hμ_sing ↦ main_theorem_item1 X hv μ hμ_sing,
   main_theorem_item2 X hv,
   main_theorem_item3 X hv,
   main_theorem_item4,
   fun _ _ _ hconj ↦ main_theorem_item5 hconj,
   main_theorem_item6 X hv⟩

/-- **Example `eno` (closure form)**: `sphereBaseSection` (`X^0`) lies in the
`crSectionTopology ∞` closure of smooth vector fields on `RiemannianSphere2` with positive
rescaled topological entropy. -/
theorem example_eno :
    sphereBaseSection ∈ closure {X : Sphere2SmoothSection |
      0 < rescaledTopEntropy X (X.contMDiff.of_le (by simp))} :=
  sphereBaseSection_mem_closure_pos_rescaledTopEntropy

/-- **Example `eno` (sequential form)**: explicit smooth approximating sequence `X_n → X^0` on
`RiemannianSphere2` with `0 < e^*(X_n)` for every `n`. -/
theorem example_eno_seq :
    ∃ seq : ℕ → Sphere2SmoothSection, Tendsto seq atTop (𝓝 sphereBaseSection) ∧
      ∀ n : ℕ, 0 < rescaledTopEntropy (seq n) ((seq n).contMDiff.of_le (by simp)) :=
  exists_seq_tendsto_sphereBaseSection_rescaledTopEntropy_pos

end MainTheoremAndCorollaries

/-! ### Joint Non-Vacuity Witnesses -/

section JointNonVacuity

private lemma circleRot_id_conj (vel : ℝ) :
    IsRescaledConj (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
      (circleRotVecField vel) (contMDiff_one_circleRotVecField vel)
      (Equiv.refl RiemannianCircle1) := by
  rw [isRescaledConj_iff, isRescaledHomeomorph_iff, isRescaledContinuous_iff,
    isRescaledContinuous_iff]
  refine ⟨⟨fun ε hε ↦ ⟨ε, hε, fun y y' h ↦ h⟩, fun ε hε ↦ ⟨ε, hε, fun y y' h ↦ h⟩⟩,
    fun t y ↦ rfl⟩

/-- **Joint Non-Vacuity Witness on `RiemannianCircle1`**: the unit-speed smooth rotation
`circleRotVecField 1` on the connected closed 1-manifold `RiemannianCircle1` jointly inhabits the
hypotheses of Items (1), (2), (3), (5), (6), Corollary 1, and Corollary 2, with a genuine primitive
periodic orbit of period `2π`. -/
theorem circleRot_joint_witness :
    let X := circleRotVecField 1
    let hv := contMDiff_one_circleRotVecField 1
    let p₀ : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric 1
    let μ : Measure RiemannianCircle1 := Measure.dirac p₀
    ConnectedSpace RiemannianCircle1 ∧ CompactSpace RiemannianCircle1 ∧
      X ≠ 0 ∧ singSet X = ∅ ∧ IsProbabilityMeasure μ ∧ μ (singSet X) = 0 ∧
      IsRescalingExpansive X hv ∧ IsKStarExpansive X hv ∧ IsDynamicallyIsolatedSing X hv ∧
      (∀ x ∈ singSet X, IsHyperbolicSingularityAt X x) ∧
      IsRescaledConj X hv X hv (Equiv.refl RiemannianCircle1) ∧
      periodicOrbitCount (flowOfVecField X hv) (2 * Real.pi) = 1 ∧
      rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv ∧
      topologicalEntropy X hv = rescaledTopEntropy X hv ∧
      Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop < ⊤ ∧
      (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop).toReal ≤ rescaledTopEntropy X hv := by
  intro X hv p₀ μ
  have hsing : singSet X = ∅ := singSet_circleRotVecField one_ne_zero
  have hne : X ≠ 0 := fun h ↦ by
    have hp : p₀ ∈ singSet X := mem_singSet_iff.mpr (congrFun h p₀)
    rw [hsing] at hp
    exact hp
  have hiso : IsDynamicallyIsolatedSing X hv :=
    isDynamicallyIsolatedSing_circleRotVecField one_ne_zero
  have hexp : IsRescalingExpansive X hv := isRescalingExpansive_circleRotVecField zero_lt_one
  refine ⟨instConnectedSpaceRiemannianCircle1, inferInstance, hne, hsing, inferInstance, ?_, hexp,
    isKStarExpansive_circleRotVecField zero_lt_one, hiso, ?_, circleRot_id_conj 1, ?_,
    main_theorem_item1 X hv μ ?_, main_theorem_item3 X hv hsing,
    (main_theorem_item6 X hv hexp hiso).1, (main_theorem_item6 X hv hexp hiso).2⟩
  · rw [hsing, measure_empty]
  · intro x hx; rw [hsing] at hx; exact False.elim hx
  · dsimp only [X, hv]
    rw [periodicOrbitCount_circleRotVecField zero_lt_one (2 * Real.pi)]
    simp
  · rw [hsing, measure_empty]

/-- **Joint Non-Vacuity Witness on `RiemannianTorus2`**: `torusPositiveEntropyVecField` with a Dirac
measure at a regular point jointly inhabits Item (1), Item (2), and Item (4) with nonempty
singular locus and `0 = e(X) < e^*(X)`. -/
theorem torusPositiveEntropy_joint_witness :
    let X := torusPositiveEntropyVecField
    let hv := contMDiff_one_torusPositiveEntropyVecField
    let p_reg : RiemannianTorus2 := TauCeti.WithMetric.toWithMetric torusProductMetric
      (⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩, 1)
    let μ : Measure RiemannianTorus2 := Measure.dirac p_reg
    ConnectedSpace RiemannianTorus2 ∧ CompactSpace RiemannianTorus2 ∧
      X ≠ 0 ∧ (singSet X).Nonempty ∧ IsProbabilityMeasure μ ∧ μ (singSet X) = 0 ∧
      topologicalEntropy X hv = 0 ∧ 0 < rescaledTopEntropy X hv ∧
      rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv := by
  intro X hv p_reg μ
  have hp_not_sing : p_reg ∉ singSet X := by
    rw [show singSet X = singSet torusPositiveEntropyVecField from rfl,
      singSet_torusPositiveEntropyVecField]
    simp only [mem_ofPred_eq, p_reg, not_or]
    constructor
    · intro h; have := congrArg (fun z : Circle ↦ (z : ℂ).im) h; norm_num at this
    · intro h; have := congrArg (fun z : Circle ↦ (z : ℂ).im) h; norm_num at this
  have hsing_ne : (singSet X).Nonempty := by
    refine ⟨TauCeti.WithMetric.toWithMetric torusProductMetric (1, 1), ?_⟩
    rw [show singSet X = singSet torusPositiveEntropyVecField from rfl,
      singSet_torusPositiveEntropyVecField]
    simp
  have hne : X ≠ 0 := fun h ↦ hp_not_sing (mem_singSet_iff.mpr (congrFun h p_reg))
  have hμ0 : μ (singSet X) = 0 := by
    rw [Measure.dirac_apply' _ (isClosed_singSet hv.continuous).measurableSet,
      Set.indicator_of_notMem hp_not_sing]
  refine ⟨instConnectedSpaceRiemannianTorus2, inferInstance, hne, hsing_ne, inferInstance, hμ0,
    topologicalEntropy_torusPositiveEntropyVecField_eq_zero,
    rescaledTopEntropy_torusPositiveEntropyVecField_pos, main_theorem_item1 X hv μ hμ0⟩

end JointNonVacuity

end

end Papers.arxiv_2506_02383
