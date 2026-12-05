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

public import Papers.arxiv_2506_02383.Main

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Explicit Counterexamples for Source Discrepancies 1–3 (`arXiv:2506.02383v1`)

Constructs self-contained counterexamples on canonical manifolds (`RiemannianTorus2`,
`RiemannianCircle1`, and `ℝ`) refuting the literal unguarded formulations of source
discrepancies 1–3
recorded in `README.md#formalization-notes`:

1. Lines 249–250 (`IsKStarExpansive`): omitting the positivity guard `0 < δ` makes every vector
   field satisfy the unguarded condition via `δ = -1`, whereas `IsKStarExpansive` fails on
   `torusPositiveEntropyVecField`.
2. Lines 587 & 670 (`IsRescaledSepOn`, Lemma `rasca`): defining rescaled separating sets using
   the unrescaled ball `B(x, t, ε)` forces the entropy to equal `0 < e^*(X)` on
   `torusPositiveEntropyVecField`, and `B^*(y, t, ε/4) ⊆ B(x, t, ε)` fails on `circleRotVecField`.
3. Line 1055 (torus example): every smooth `ρ` satisfying lines 1037–1041 satisfies
   `‖X(φ_1(p))‖ = 1 ≠ e^{-1}` on `{-2} × [0, 4]` due to positive transit time across `[-2, -1]`.

## Main declarations

- `Papers.arxiv_2506_02383.IsKStarExpansiveUnguarded`,
  `Papers.arxiv_2506_02383.isKStarExpansiveUnguarded_all`,
  `Papers.arxiv_2506_02383.not_isKStarExpansive_torusPositiveEntropyVecField`: Erratum 1.
- `Papers.arxiv_2506_02383.IsUnrescaledSepOn`,
  `Papers.arxiv_2506_02383.unrescaledSepMaxcardOn`,
  `Papers.arxiv_2506_02383.unrescaledSepMaxcardOn_le_flowSpanMincard`,
  `Papers.arxiv_2506_02383.iSup_unrescaledSepEntropy_torusPositiveEntropyVecField_lt`,
  `Papers.arxiv_2506_02383.not_rescaledBowenBall_quarter_subset_flowBowenBall`: Erratum 2.
- `Papers.arxiv_2506_02383.torusSourceProfile`,
  `Papers.arxiv_2506_02383.torusSourceProfile_ode_time_one_ne_exp`: Erratum 3.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

/-! ### 1. Erratum 1 (Lines 249–250): Missing `0 < δ` Guard in `k*`-Expansivity -/

section Erratum1

/-- Literal line 249–250 predicate for $k^*$-expansivity without the `0 < δ` positivity guard. -/
def IsKStarExpansiveUnguarded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [CompactSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Prop :=
  let φ := flowOfVecField X hv
  ∀ ε > 0, ∃ δ : ℝ, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h → h 0 = 0 →
    (∀ s : ℝ, dist (φ s x) (φ (h s) y) ≤ δ) →
    ∃ s₀ : ℝ, ∃ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), φ (h s₀) y = φ t x

/-- Without `0 < δ`, every $C^1$ vector field vacuously satisfies `IsKStarExpansiveUnguarded` via
`δ = -1`. -/
theorem isKStarExpansiveUnguarded_all
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [CompactSpace M]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    IsKStarExpansiveUnguarded X hv := fun _ _ ↦
  ⟨-1, fun x y h _ _ hdist ↦ absurd (dist_nonneg.trans (hdist 0)) (by norm_num)⟩

/-- In particular, `torusPositiveEntropyVecField` satisfies `IsKStarExpansiveUnguarded`. -/
theorem isKStarExpansiveUnguarded_torusPositiveEntropyVecField :
    IsKStarExpansiveUnguarded torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField :=
  isKStarExpansiveUnguarded_all _ _

private lemma exists_angle_dist_torus_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧
      dist (TauCeti.WithMetric.toWithMetric torusProductMetric ((1 : Circle), (1 : Circle)))
        (TauCeti.WithMetric.toWithMetric torusProductMetric ((1 : Circle), Circle.exp θ)) < δ := by
  let f : ℝ → RiemannianTorus2 := fun θ ↦
    TauCeti.WithMetric.toWithMetric torusProductMetric ((1 : Circle), Circle.exp θ)
  have hf : Continuous f :=
    (TauCeti.WithMetric.continuous_toWithMetric (g := torusProductMetric)).comp
      (continuous_const.prodMk Circle.exp.continuous)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf.continuousAt δ hδ
  let θ : ℝ := min (r / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hr_pos) zero_lt_one
  have hθ_lt_2pi : θ < 2 * Real.pi :=
    (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hθ_r : dist θ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hdist : dist (f θ) (f 0) < δ := hr hθ_r
  rw [dist_comm] at hdist
  exact ⟨θ, hθ_pos, hθ_lt_2pi, by simpa [f, Circle.exp_zero] using hdist⟩

/-- With the positivity guard `0 < δ`, `torusPositiveEntropyVecField` is not $k^*$-expansive
because its singular locus `{1, -1} × Circle` contains continuous arcs of fixed points. -/
theorem not_isKStarExpansive_torusPositiveEntropyVecField :
    ¬ IsKStarExpansive torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField := by
  rw [isKStarExpansive_iff]
  push Not
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
  obtain ⟨θ, hθ_pos, hθ_lt_2pi, hdist_lt⟩ := exists_angle_dist_torus_lt hδ
  let x : RiemannianTorus2 := TauCeti.WithMetric.toWithMetric torusProductMetric (1, 1)
  let y : RiemannianTorus2 :=
    TauCeti.WithMetric.toWithMetric torusProductMetric (1, Circle.exp θ)
  have hx_sing : x ∈ singSet torusPositiveEntropyVecField := by
    rw [singSet_torusPositiveEntropyVecField]; simp [x]
  have hy_sing : y ∈ singSet torusPositiveEntropyVecField := by
    rw [singSet_torusPositiveEntropyVecField]; simp [y]
  have hx_fix : ∀ s : ℝ, flowOfVecField torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField s x = x :=
    (flowOfVecField_eq_self_iff torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField x).mpr (mem_singSet_iff.mp hx_sing)
  have hy_fix : ∀ s : ℝ, flowOfVecField torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField s y = y :=
    (flowOfVecField_eq_self_iff torusPositiveEntropyVecField
      contMDiff_one_torusPositiveEntropyVecField y).mpr (mem_singSet_iff.mp hy_sing)
  have hxy_ne : y ≠ x := fun h ↦ by
    have h2 : Circle.exp θ = 1 := by
      have h' := congrArg (fun p : RiemannianTorus2 ↦ p.ofWithMetric.2) h
      simpa [x, y] using h'
    have hc : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      have h' := congrArg Subtype.val h2
      simpa only [Circle.coe_exp, Circle.coe_one] using h'
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hc
    have hre : (k : ℝ) * (2 * Real.pi) = θ := by
      have h' := congrArg Complex.im hk
      simpa [Complex.mul_im] using h'.symm
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
  refine ⟨x, y, Homeomorph.refl ℝ, strictMono_id, rfl, fun s ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [hx_fix s, hy_fix]
    exact hdist_lt.le
  · rw [Homeomorph.refl_apply, hy_fix, hx_fix]
    exact hxy_ne

end Erratum1

/-! ### 2. Erratum 2 (Lines 587 & 670): Unrescaled Balls in `IsRescaledSepOn` and Lemma `rasca` -/

section Erratum2

/-- Literal line-587 unrescaled separating set predicate using `Dynamics.flowBowenBall`. -/
def IsUnrescaledSepOn {M : Type*} [PseudoMetricSpace M] (φ : Flow ℝ M) (t ε : ℝ)
    (K E : Set M) : Prop :=
  E ⊆ K ∧ ∀ x ∈ E, Dynamics.flowBowenBall φ t x ε ∩ E = {x}

/-- Maximal cardinality of an unrescaled `(t, ε, K)`-separating finite set (line 590). -/
def unrescaledSepMaxcardOn {M : Type*} [PseudoMetricSpace M] (φ : Flow ℝ M) (t ε : ℝ)
    (K : Set M) : ℕ∞ :=
  ⨆ (E : Finset M) (_ : IsUnrescaledSepOn φ t ε K E), (E.card : ℕ∞)

/-- The literal line-590 cardinality is bounded above by the unrescaled spanning number
`flowSpanMincard φ t (ε / 2)`. -/
theorem unrescaledSepMaxcardOn_le_flowSpanMincard {M : Type*} [PseudoMetricSpace M]
    (φ : Flow ℝ M) (t ε : ℝ) (K : Set M) :
    unrescaledSepMaxcardOn φ t ε K ≤ flowSpanMincard φ t (ε / 2) := by
  classical
  rw [unrescaledSepMaxcardOn, flowSpanMincard_def]
  refine iSup₂_le fun E hE ↦ le_iInf₂ fun F hF ↦ ?_
  rw [Dynamics.isFlowSpanning_iff] at hF
  have hcov : ∀ x ∈ (E : Set M), ∃ z ∈ (F : Set M), x ∈ Dynamics.flowBowenBall φ t z (ε / 2) :=
    fun x _ ↦ by
      obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      exact ⟨z, hzF, hxz⟩
  choose g hgF hgball using fun x (hx : x ∈ (E : Set M)) ↦ hcov x hx
  have hinj : ∀ x₁ (hx₁ : x₁ ∈ (E : Set M)) x₂ (hx₂ : x₂ ∈ (E : Set M)),
      g x₁ hx₁ = g x₂ hx₂ → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hb1 : Dynamics.flowBowenDist φ t (g x₁ hx₁) x₁ < ε / 2 :=
      Dynamics.mem_flowBowenBall_iff.mp (hgball x₁ hx₁)
    have hb2 : Dynamics.flowBowenDist φ t (g x₂ hx₂) x₂ < ε / 2 :=
      Dynamics.mem_flowBowenBall_iff.mp (hgball x₂ hx₂)
    rw [heq, Dynamics.flowBowenDist_comm] at hb1
    have htri : Dynamics.flowBowenDist φ t x₁ x₂ < ε := by
      linarith [Dynamics.flowBowenDist_triangle φ t x₁ (g x₂ hx₂) x₂]
    have hmem : x₂ ∈ Dynamics.flowBowenBall φ t x₁ ε ∩ E :=
      ⟨Dynamics.mem_flowBowenBall_iff.mpr htri, hx₂⟩
    rw [hE.2 x₁ hx₁, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  let f : E → F := fun x ↦ ⟨g x.1 x.2, hgF x.1 x.2⟩
  have hf_inj : Function.Injective f := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h ↦
    Subtype.ext (hinj x₁ hx₁ x₂ hx₂ (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe] at hcard
  exact_mod_cast hcard

/-- Under the literal line-587 definition, Lemma `rasca` fails on `torusPositiveEntropyVecField`:
its supremum entropy is at most `e(X) = 0 < e^*(X)`. -/
theorem iSup_unrescaledSepEntropy_torusPositiveEntropyVecField_lt :
    let X := torusPositiveEntropyVecField
    let hv := contMDiff_one_torusPositiveEntropyVecField
    let φ := flowOfVecField X hv
    (⨆ (K : Set RiemannianTorus2) (_ : IsCompact K ∧ K ⊆ regSet X),
        ⨆ ε ∈ Set.Ioi (0 : ℝ),
          Filter.limsup (fun t : ℝ ↦ enatLogRate (unrescaledSepMaxcardOn φ t ε K) t) atTop) <
      (rescaledTopEntropy X hv : EReal) := by
  intro X hv φ
  have htop_lt : flowTopEntropyEReal φ < ⊤ := by
    rw [← coverEntropy_time_one_eq_flowBowenSpan X hv]
    exact coverEntropy_time_one_lt_top X hv
  have htoReal : (flowTopEntropyEReal φ).toReal = 0 := by
    rw [← topologicalEntropy_eq_flowBowenSpan X hv]
    exact topologicalEntropy_torusPositiveEntropyVecField_eq_zero
  have h0 : flowTopEntropyEReal φ = 0 := by
    cases heq : flowTopEntropyEReal φ with
    | bot =>
      have hnn := flowTopEntropyEReal_nonneg φ
      rw [heq] at hnn
      exact absurd hnn (not_le_of_gt EReal.bot_lt_zero)
    | top =>
      rw [heq] at htop_lt
      exact absurd htop_lt (lt_irrefl _)
    | coe r =>
      rw [heq, EReal.toReal_coe] at htoReal
      rw [htoReal, EReal.coe_zero]
  have hle : (⨆ (K : Set RiemannianTorus2) (_ : IsCompact K ∧ K ⊆ regSet X),
      ⨆ ε ∈ Set.Ioi (0 : ℝ),
        Filter.limsup (fun t : ℝ ↦ enatLogRate (unrescaledSepMaxcardOn φ t ε K) t) atTop) ≤ 0 := by
    refine iSup₂_le fun K _ ↦ iSup₂_le fun ε hε ↦ ?_
    have hε' : 0 < ε / 2 := half_pos hε
    calc Filter.limsup (fun t : ℝ ↦ enatLogRate (unrescaledSepMaxcardOn φ t ε K) t) atTop
        ≤ flowTopEntropyScale φ (ε / 2) := by
          rw [flowTopEntropyScale_def]
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact enatLogRate_mono_left ht (unrescaledSepMaxcardOn_le_flowSpanMincard φ t ε K)
      _ ≤ flowTopEntropyEReal φ := by
          rw [flowTopEntropyEReal_def]
          exact le_iSup₂_of_le (ε / 2) (mem_Ioi.mpr hε') le_rfl
      _ = 0 := h0
  exact hle.trans_lt (EReal.coe_pos.mpr rescaledTopEntropy_torusPositiveEntropyVecField_pos)

/-- Line-670 erratum counterexample: `B^*(y, 0, ε/4) ⊆ B(x, 0, ε)` fails on
`circleRotVecField 16` at `ε = 1`. -/
theorem not_rescaledBowenBall_quarter_subset_flowBowenBall :
    let X := circleRotVecField 16
    let hv := contMDiff_one_circleRotVecField 16
    let φ := flowOfVecField X hv
    let p₀ : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric 1
    let w : RiemannianCircle1 := TauCeti.WithMetric.toWithMetric circleRoundMetric (-1)
    w ∈ rescaledBowenBall X φ 0 p₀ (1 / 4) ∧ w ∉ Dynamics.flowBowenBall φ 0 p₀ 1 := by
  intro X hv φ p₀ w
  have hp₀_reg : p₀ ∈ regSet X := by
    rw [regSet_eq_compl_singSet, singSet_circleRotVecField (by norm_num)]; simp
  refine ⟨(mem_rescaledBowenBall_iff_forall hv hp₀_reg).mpr fun s hs ↦ ?_, fun hw ↦ ?_⟩
  · have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    subst hs0
    rw [Flow.map_zero_apply, Flow.map_zero_apply, norm_circleRotVecField]
    have hnorm16 : |(16 : ℝ)| = 16 := by norm_num
    rw [hnorm16]
    calc dist p₀ w ≤ Real.pi := dist_riemannianCircle1_le_pi p₀ w
      _ < (1 / 4 : ℝ) * 16 := by linarith [Real.pi_lt_four]
  · rw [Dynamics.mem_flowBowenBall_iff, Dynamics.flowBowenDist_zero, Flow.map_zero_apply,
      Flow.map_zero_apply] at hw
    have h2 : (2 : ℝ) ≤ ‖(p₀.ofWithMetric : ℂ) - (w.ofWithMetric : ℂ)‖ := by
      simp only [p₀, w, Circle.coe_one, Circle.coe_neg, sub_neg_eq_add]
      norm_num
    linarith [h2.trans (norm_sub_le_dist_riemannianCircle1 p₀ w)]

end Erratum2

/-! ### 3. Erratum 3 (Line 1055): Transit Time in the Smooth Torus Profile -/

section Erratum3

/-- Explicit $C^\infty$ piecewise-matched profile on `[-2, 2]` satisfying the three conditions at
lines 1037–1041 of `arXiv:2506.02383v1`. -/
def torusSourceProfile (x : ℝ) : ℝ :=
  let b₁ := Real.smoothTransition ((-4 * x - 1) / 3)
  let b₂ := Real.smoothTransition (7 / 4 - 3 * x)
  let b₃ := Real.smoothTransition (4 * x - 3)
  b₁ + (1 - b₁) * b₂ * (-x) + (1 - b₂) * (1 - b₃) * (x - 2 / 3) + b₃

/-- Smoothness of `torusSourceProfile`. -/
lemma contDiff_torusSourceProfile : ContDiff ℝ ∞ torusSourceProfile := by
  have hb₁ : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.smoothTransition ((-4 * x - 1) / 3)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)
  have hb₂ : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.smoothTransition (7 / 4 - 3 * x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hb₃ : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.smoothTransition (4 * x - 3)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((hb₁.add (((contDiff_const.sub hb₁).mul hb₂).mul contDiff_id.neg)).add
    (((contDiff_const.sub hb₂).mul (contDiff_const.sub hb₃)).mul
      (contDiff_id.sub contDiff_const))).add hb₃

/-- On `(-∞, -1]` (in particular `[-2, -1]`), `torusSourceProfile x = 1`. -/
lemma torusSourceProfile_eq_one_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    torusSourceProfile x = 1 := by
  dsimp only [torusSourceProfile]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- On `[1, 2]`, `torusSourceProfile x = 1`. -/
lemma torusSourceProfile_eq_one_of_mem_right {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    torusSourceProfile x = 1 := by
  dsimp only [torusSourceProfile]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.1])]
  ring

/-- On `[-1/4, 1/4]`, `torusSourceProfile x = -x`. -/
lemma torusSourceProfile_eq_neg_of_mem_center {x : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    torusSourceProfile x = -x := by
  dsimp only [torusSourceProfile]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])]
  ring

/-- On `[7/12, 9/12]`, `torusSourceProfile x = x - 2/3`. -/
lemma torusSourceProfile_eq_sub_of_mem_third {x : ℝ} (hx : x ∈ Set.Icc (7 / 12 : ℝ) (9 / 12)) :
    torusSourceProfile x = x - 2 / 3 := by
  dsimp only [torusSourceProfile]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])]
  ring

/-- Refutes line 1055 (`‖X(φ_n(p))‖ = e^{-n}` for all `n` and `p ∈ {-2} × [0, 4]`): any ODE
trajectory starting at `x(0) = -2` has `x(1) = -1` and `|ρ(x(1))| = 1 ≠ e^{-1}`. -/
theorem torusSourceProfile_ode_time_one_ne_exp (x : ℝ → ℝ) (hx0 : x 0 = -2)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (torusSourceProfile (x t)) t) :
    x 1 = -1 ∧ |torusSourceProfile (x 1)| ≠ Real.exp (-1) := by
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) t, x u = -2 + u}
  have hE0 : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0; linarith [hx0]⟩
  have hE_bdd : BddAbove E := ⟨1, fun _ ht ↦ ht.1.2⟩
  set T : ℝ := sSup E
  have hT_Icc : T ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hE_bdd hE0, csSup_le ⟨0, hE0⟩ fun _ ht ↦ ht.1.2⟩
  have hcont : ContinuousOn x (Set.Icc 0 1) :=
    fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt
  have hT_mem : T ∈ E := by
    refine ⟨hT_Icc, fun u hu ↦ ?_⟩
    rcases hu.2.lt_or_eq with hu_lt | rfl
    · obtain ⟨t, htE, hut⟩ := (lt_csSup_iff hE_bdd ⟨0, hE0⟩).mp hu_lt
      exact htE.2 u ⟨hu.1, hut.le⟩
    · by_cases hT0 : T = 0
      · rw [hT0]; linarith [hx0]
      · have hT_pos : 0 < T := lt_of_le_of_ne hT_Icc.1 (Ne.symm hT0)
        have hIcc_mem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] T :=
          mem_nhdsLT_iff_exists_Ioo_subset.mpr
            ⟨0, hT_pos, fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hT_Icc.2⟩⟩
        have hlim : Tendsto (fun t : ℝ ↦ x t) (𝓝[<] T) (𝓝 (x T)) :=
          (hcont T hT_Icc).tendsto.mono_left
            (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcc_mem))
        have h_ev : (fun t : ℝ ↦ x t) =ᶠ[𝓝[<] T] fun t : ℝ ↦ -2 + t := by
          filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
          obtain ⟨t₁, ht₁E, ht₁⟩ := (lt_csSup_iff hE_bdd ⟨0, hE0⟩).mp ht.2
          exact ht₁E.2 t ⟨ht.1.le, ht₁.le⟩
        have hlim2 : Tendsto (fun t : ℝ ↦ -2 + t) (𝓝[<] T) (𝓝 (-2 + T)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hlim.congr' h_ev) hlim2
  have hT_eq1 : T = 1 := by
    by_contra hT1
    have hT_lt1 : T < 1 := lt_of_le_of_ne hT_Icc.2 hT1
    have hxT : x T < -1 := by rw [hT_mem.2 T ⟨hT_Icc.1, le_rfl⟩]; linarith
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hode T hT_Icc).continuousAt
      ((-1 - x T) / 2) (by linarith)
    set δ : ℝ := min (r / 2) (1 - T)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (sub_pos.mpr hT_lt1)
    have hTδ_le1 : T + δ ≤ 1 := by linarith [min_le_right (r / 2) (1 - T)]
    have hdiff_zero : ∀ u ∈ Set.Icc (0 : ℝ) (T + δ),
        HasDerivAt (fun s : ℝ ↦ x s - (-2 + s)) 0 u := fun u hu ↦ by
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hTδ_le1⟩
      have hx_le : x u ≤ -1 := by
        rcases le_or_gt u T with huT | huT
        · rw [hT_mem.2 u ⟨hu.1, huT⟩]; linarith [hT_lt1]
        · have hdu : dist u T < r := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huT)]
            linarith [hu.2, min_le_left (r / 2) (1 - T)]
          have hb := (abs_lt.mp (Real.dist_eq _ _ ▸ hr hdu)).2
          linarith
      have hd := (hode u hu_Icc).sub ((hasDerivAt_id u).const_add (-2 : ℝ))
      rw [torusSourceProfile_eq_one_of_le_neg_one hx_le, sub_self] at hd
      exact hd
    have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (T + δ)) :=
      uniqueDiffOn_Icc (by linarith [hT_Icc.1])
    have hconst : ∀ u ∈ Set.Icc (0 : ℝ) (T + δ), x u - (-2 + u) = x 0 - (-2 + 0) :=
      fun u hu ↦ (convex_Icc (0 : ℝ) (T + δ)).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hdiff_zero s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hf := (hdiff_zero s hs).hasFDerivAt.hasFDerivWithinAt
            (s := Set.Icc (0 : ℝ) (T + δ))
          rw [hf.fderivWithin (huniq s hs), ContinuousLinearMap.toSpanSingleton_zero])
        hu ⟨le_rfl, by linarith [hT_Icc.1]⟩
    have hTδ_mem : T + δ ∈ E := ⟨⟨by linarith [hT_Icc.1], hTδ_le1⟩, fun u hu ↦ by
      have := hconst u hu; linarith [hx0]⟩
    linarith [le_csSup hE_bdd hTδ_mem]
  have hx1 : x 1 = -1 := by
    have := hT_mem.2 1 ⟨zero_le_one, hT_eq1.symm.le⟩
    linarith
  refine ⟨hx1, ?_⟩
  rw [hx1, torusSourceProfile_eq_one_of_le_neg_one le_rfl, abs_one]
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne'

end Erratum3

end

end Papers.arxiv_2506_02383
