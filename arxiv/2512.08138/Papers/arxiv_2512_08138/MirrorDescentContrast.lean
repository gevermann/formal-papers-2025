module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2512_08138.Impossibility

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Mirror Descent vs. FTRL Coincidence and SGA Bernoulli Contrast (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of the eager Mirror Descent (`MD`) iteration, its exact
trajectory coincidence with Follow-the-Regularized-Leader (`FTRL`) for steep regularizers via
perpendicular-subspace invariance and parallel subgradient uniqueness (`PIUNIQ`), its reduction to
projected Stochastic Gradient Ascent (`SGA`) for the Euclidean regularizer on `[0, 1]`, and the
Bernoulli-noise contrast from Section 4.1 (`Body/Dynamic.tex:107-127`) of Kyriakos Lotidis,
Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous
games: From strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **Eager Mirror Descent & steep `MD = FTRL` coincidence** (`\eqref{eq:MD}`,
  `Body/Dynamic.tex:107-127`): `mirrorDescentSeq`, `Regularizer.mirrorMap_add_mem_perpSpace`,
  `Regularizer.mirrorMap_eq_of_sub_mem_perpSpace`, `Regularizer.mirrorMap_parProj`,
  `mirrorDescentSeq_eq_ftrlPrimal_of_isSteep`.
- **Projected SGA on `[0, 1]` and Euclidean reduction** (`\eqref{eq:SGA}`): `sgaUnitInterval`,
  `sgaUnitInterval_mem_Icc`, `unitIntervalEuclideanRegularizer`,
  `mirrorMap_unitIntervalEuclideanRegularizer`,
  `mirrorDescentSeq_unitIntervalEuclidean_eq_sgaUnitInterval`, `unitIntervalLinearGame`,
  `isStrategicallyRobust_one_unitIntervalLinearGame`.
- **Bernoulli-noise SGA contrast**: `sgaUnitInterval_unit_rademacher_eq_one_of_init_one`,
  `measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one`, `sgaUnitInterval_step_eq_one_sub`,
  `measure_tendsto_sgaUnitInterval_bernoulli_eq_zero`,
  `measureReal_tendsto_sgaUnitInterval_bernoulli_eq_zero`,
  `exists_bernoulli_sgaUnitInterval_contrast`.

## Source correspondence

- `\eqref{eq:MD}` and steep `MD = FTRL` equivalence (`Body/Dynamic.tex:107-113, 125`):
  `mirrorDescentSeq`, `Regularizer.mirrorMap_add_mem_perpSpace`,
  `mirrorDescentSeq_eq_ftrlPrimal_of_isSteep`.
- `\eqref{eq:SGA}` and unit-interval Bernoulli example (`Body/Dynamic.tex:115-126`):
  `sgaUnitInterval`, `unitIntervalEuclideanRegularizer`,
  `mirrorMap_unitIntervalEuclideanRegularizer`,
  `mirrorDescentSeq_unitIntervalEuclidean_eq_sgaUnitInterval`, `unitIntervalLinearGame`,
  `isStrategicallyRobust_one_unitIntervalLinearGame`,
  `measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one`, `sgaUnitInterval_step_eq_one_sub`,
  `measure_tendsto_sgaUnitInterval_bernoulli_eq_zero`, `exists_bernoulli_sgaUnitInterval_contrast`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### Section 1: Eager Mirror Descent and Steep MD = FTRL Coincidence -/

section MirrorDescentAndCoincidence

/-- Eager Mirror Descent (`\eqref{eq:MD}`) primal sequence
`x_{n+1} = R.mirrorMap (gradR x_n + γ • vhat n)` for a subgradient selection `gradR`. -/
noncomputable def mirrorDescentSeq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (R : Regularizer F X) (gradR : F → F) (γ : ℝ) (x₀ : F) (vhat : ℕ → F) : ℕ → F
  | 0 => x₀
  | n + 1 => R.mirrorMap (gradR (mirrorDescentSeq R gradR γ x₀ vhat n) + γ • vhat n)

/-- Unfolding characterization of `mirrorDescentSeq`. -/
theorem mirrorDescentSeq_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}
    (R : Regularizer F X) (gradR : F → F) (γ : ℝ) (x₀ : F) (vhat : ℕ → F) :
    mirrorDescentSeq R gradR γ x₀ vhat 0 = x₀ ∧
      ∀ n, mirrorDescentSeq R gradR γ x₀ vhat (n + 1) =
        R.mirrorMap (gradR (mirrorDescentSeq R gradR γ x₀ vhat n) + γ • vhat n) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem mirrorDescentSeq_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (R : Regularizer F X) (gradR : F → F) (γ : ℝ) (x₀ : F) (vhat : ℕ → F) :
    mirrorDescentSeq R gradR γ x₀ vhat 0 = x₀ := by
  rfl

@[simp]
theorem mirrorDescentSeq_succ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (R : Regularizer F X) (gradR : F → F) (γ : ℝ) (x₀ : F) (vhat : ℕ → F) (n : ℕ) :
    mirrorDescentSeq R gradR γ x₀ vhat (n + 1) =
      R.mirrorMap (gradR (mirrorDescentSeq R gradR γ x₀ vhat n) + γ • vhat n) := by
  rfl

/-- Adding an element of `perpSpace X` to a dual vector does not change `R.mirrorMap`. -/
theorem Regularizer.mirrorMap_add_mem_perpSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {X : Set F} (R : Regularizer F X) (z : F) {p : F}
    (hp : p ∈ perpSpace X) : R.mirrorMap (z + p) = R.mirrorMap z := by
  symm
  rw [R.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
  refine ⟨R.mirrorMap_mem z, fun x' hx' ↦ ?_⟩
  rw [inner_add_left, mem_perpSpace_iff.mp hp (R.mirrorMap z) (R.mirrorMap_mem z) x' hx',
    add_zero]
  exact add_inner_le_of_mem_regSubdiff (R.mirrorMap_mem_regSubdiff z) hx'

/-- Dual vectors differing by an element of `perpSpace X` have the same `R.mirrorMap` image. -/
theorem Regularizer.mirrorMap_eq_of_sub_mem_perpSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {X : Set F} (R : Regularizer F X) {z₁ z₂ : F}
    (hsub : z₁ - z₂ ∈ perpSpace X) : R.mirrorMap z₁ = R.mirrorMap z₂ := by
  rw [show z₁ = z₂ + (z₁ - z₂) by abel]
  exact R.mirrorMap_add_mem_perpSpace z₂ hsub

/-- `R.mirrorMap` depends only on the parallel projection `parProj X z`. -/
@[simp]
theorem Regularizer.mirrorMap_parProj {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Set F} (R : Regularizer F X)
    (z : F) : R.mirrorMap (parProj X z) = R.mirrorMap z := by
  symm
  exact R.mirrorMap_eq_of_sub_mem_perpSpace (sub_parProj_mem_perpSpace X z)

/-- Steep Mirror Descent equals FTRL (`Body/Dynamic.tex:125`): if `R` is steep (`IsSteep X R`)
and differentiable within `affineSpan ℝ X` on `intrinsicInterior ℝ X`, and `gradR` selects a
constrained subgradient at every relative-interior point, then for any `γ`, dual initialization
`y₀`, and feedback sequence `vhat`, `mirrorDescentSeq R gradR γ (R.mirrorMap y₀) vhat` agrees
with `ftrlPrimal R γ y₀ vhat` at every iterate `n : ℕ`. -/
theorem mirrorDescentSeq_eq_ftrlPrimal_of_isSteep {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Set F} (R : Regularizer F X)
    (hsteep : IsSteep X R)
    (hdiff : ∀ x ∈ intrinsicInterior ℝ X, DifferentiableWithinAt ℝ R (affineSpan ℝ X) x)
    {gradR : F → F} (hgrad : ∀ x ∈ intrinsicInterior ℝ X, gradR x ∈ regSubdiff X R x)
    (γ : ℝ) (y₀ : F) (vhat : ℕ → F) :
    mirrorDescentSeq R gradR γ (R.mirrorMap y₀) vhat = ftrlPrimal R γ y₀ vhat := by
  ext n : 1
  induction n with
  | zero => simp [ftrlPrimal_apply]
  | succ n ih =>
    rw [mirrorDescentSeq_succ, ftrlPrimal_apply, ftrlDual_succ, ih]
    set yn := ftrlDual γ y₀ vhat n
    set xn := ftrlPrimal R γ y₀ vhat n
    have hxn_prox : xn ∈ proxDom X R := ftrlPrimal_mem_proxDom R γ y₀ vhat n
    have hxn_int : xn ∈ intrinsicInterior ℝ X := by
      rw [← isSteep_iff.mp hsteep]
      exact hxn_prox
    have hpar : parProj X (gradR xn) = parProj X yn :=
      parProj_eq_of_mem_regSubdiff hxn_int (hdiff xn hxn_int) (hgrad xn hxn_int)
        (ftrlDual_mem_regSubdiff_ftrlPrimal R γ y₀ vhat n)
    have hperp : gradR xn - yn ∈ perpSpace X := by
      rw [← parProj_eq_zero_iff, map_sub, hpar, sub_self]
    refine R.mirrorMap_eq_of_sub_mem_perpSpace ?_
    simpa only [ftrlPrimal_apply, add_sub_add_right_eq_sub] using hperp

end MirrorDescentAndCoincidence

/-! ### Section 2: Unit-Interval SGA Reduction and Bernoulli Contrast -/

section SgaBernoulliContrast

private lemma ae_frequently_mem_of_iIndepFun_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → α}
    (h_indep : iIndepFun Z μ) (h_ident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ)
    {B : Set α} (hB : MeasurableSet B) (hpos : 0 < μ (Z 0 ⁻¹' B)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, Z n ω ∈ B := by
  let Z' : ℕ → Ω → α := fun n ↦ (h_ident n).aemeasurable_fst.mk (Z n)
  have hZ'_meas : ∀ n, Measurable (Z' n) := fun n ↦ (h_ident n).aemeasurable_fst.measurable_mk
  have hZ'_ae : ∀ n, Z n =ᵐ[μ] Z' n := fun n ↦ (h_ident n).aemeasurable_fst.ae_eq_mk
  have h_all_eq : ∀ᵐ ω ∂μ, ∀ n, Z n ω = Z' n ω := ae_all_iff.mpr hZ'_ae
  have h_indep' : iIndepFun Z' μ := (iIndepFun_congr hZ'_ae).mp h_indep
  let E : ℕ → Set Ω := fun n ↦ Z' n ⁻¹' B
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ hB.preimage (hZ'_meas n)
  have hE_indep : iIndepSet E μ :=
    (iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦
      h_indep'.measure_inter_preimage_eq_mul s fun _ _ ↦ hB
  have hE_prob : ∀ n, μ (E n) = μ (Z 0 ⁻¹' B) := fun n ↦ by
    have hid' : IdentDistrib (Z' n) (Z 0) μ μ :=
      ((h_ident n).aemeasurable_fst.identDistrib_mk.symm).trans (h_ident n)
    exact hid'.measure_mem_eq hB
  have h_div : (∑' n, μ (E n)) = ∞ := by
    simp_rw [hE_prob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have h_ls : μ (limsup E atTop) = 1 := measure_limsup_eq_one hE_meas hE_indep h_div
  have h_ae_ls : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := by
    have hls_eq : limsup E atTop = ⋂ n : ℕ, ⋃ m ≥ n, E m := by
      ext ω
      simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    have hls_m : MeasurableSet (limsup E atTop) := by
      rw [hls_eq]
      exact MeasurableSet.iInter fun n ↦
        MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hE_meas m
    rw [ae_iff]
    change μ (limsup E atTop)ᶜ = 0
    rw [measure_compl hls_m (measure_ne_top μ _), measure_univ, h_ls, tsub_self]
  filter_upwards [h_all_eq, h_ae_ls] with ω hω_eq hω_ls
  have hfreq' : ∃ᶠ n in atTop, Z' n ω ∈ B := Filter.mem_limsup_iff_frequently_mem.mp hω_ls
  exact hfreq'.mono fun n hn ↦ by rwa [hω_eq n]

/-- Projected Stochastic Gradient Ascent (`\eqref{eq:SGA}`) on `[0, 1]`:
`x_{n+1} = max 0 (min 1 (x_n + γ * vhat n))`. -/
def sgaUnitInterval (γ : ℝ) (x₀ : ℝ) (vhat : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => max 0 (min 1 (sgaUnitInterval γ x₀ vhat n + γ * vhat n))

/-- Unfolding characterization of `sgaUnitInterval`. -/
theorem sgaUnitInterval_def (γ : ℝ) (x₀ : ℝ) (vhat : ℕ → ℝ) :
    sgaUnitInterval γ x₀ vhat 0 = x₀ ∧
      ∀ n, sgaUnitInterval γ x₀ vhat (n + 1) =
        max 0 (min 1 (sgaUnitInterval γ x₀ vhat n + γ * vhat n)) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem sgaUnitInterval_zero (γ : ℝ) (x₀ : ℝ) (vhat : ℕ → ℝ) :
    sgaUnitInterval γ x₀ vhat 0 = x₀ := by
  rfl

@[simp]
theorem sgaUnitInterval_succ (γ : ℝ) (x₀ : ℝ) (vhat : ℕ → ℝ) (n : ℕ) :
    sgaUnitInterval γ x₀ vhat (n + 1) =
      max 0 (min 1 (sgaUnitInterval γ x₀ vhat n + γ * vhat n)) := by
  rfl

/-- Feasibility invariance `sgaUnitInterval γ x₀ vhat n ∈ [0, 1]` whenever `x₀ ∈ [0, 1]`. -/
theorem sgaUnitInterval_mem_Icc {γ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (vhat : ℕ → ℝ)
    (n : ℕ) : sgaUnitInterval γ x₀ vhat n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx₀
  | succ n _ =>
    rw [sgaUnitInterval_succ]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Bundled Euclidean regularizer `x ↦ x^2 / 2` on `[0, 1]`. -/
noncomputable def unitIntervalEuclideanRegularizer : Regularizer ℝ (Set.Icc (0 : ℝ) 1) :=
  euclideanRegularizer ⟨0, by norm_num⟩ isCompact_Icc (convex_Icc 0 1)

/-- Evaluation of `unitIntervalEuclideanRegularizer`. -/
@[simp]
theorem unitIntervalEuclideanRegularizer_apply (x : ℝ) :
    unitIntervalEuclideanRegularizer x = ‖x‖ ^ 2 / 2 :=
  euclideanRegularizer_apply ⟨0, by norm_num⟩ isCompact_Icc (convex_Icc 0 1) x

/-- Closed-form Euclidean projection `Q(y) = max 0 (min 1 y)` on `[0, 1]`. -/
theorem mirrorMap_unitIntervalEuclideanRegularizer (y : ℝ) :
    unitIntervalEuclideanRegularizer.mirrorMap y = max 0 (min 1 y) := by
  symm
  rw [unitIntervalEuclideanRegularizer.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
  set p := max 0 (min 1 y)
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨hp_mem, fun x hx ↦ ?_⟩
  have hvi : (y - p) * (x - p) ≤ 0 := by
    rcases lt_trichotomy y 0 with hy0 | rfl | hy_pos
    · have hp0 : p = 0 := max_eq_left ((min_le_right 1 y).trans hy0.le)
      rw [hp0]
      nlinarith [hx.1]
    · have hp0 : p = 0 := by simp [p]
      simp [hp0]
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hpy : p = y := by simp [p, min_eq_right hy1, max_eq_right hy_pos.le]
        simp [hpy]
      · have hp1 : p = 1 := by simp [p, min_eq_left hy1.le]
        rw [hp1]
        nlinarith [hx.2]
  have hsq : 0 ≤ (x - p) ^ 2 := sq_nonneg _
  simp only [unitIntervalEuclideanRegularizer_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  nlinarith

/-- Reduction of eager Mirror Descent (`\eqref{eq:MD}`) with Euclidean regularizer and `gradR = id`
on `[0, 1]` to projected Stochastic Gradient Ascent (`\eqref{eq:SGA}`). -/
theorem mirrorDescentSeq_unitIntervalEuclidean_eq_sgaUnitInterval (γ x₀ : ℝ) (vhat : ℕ → ℝ) :
    mirrorDescentSeq unitIntervalEuclideanRegularizer id γ x₀ vhat = sgaUnitInterval γ x₀ vhat := by
  ext n : 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mirrorDescentSeq_succ, sgaUnitInterval_succ, mirrorMap_unitIntervalEuclideanRegularizer, ih]
    simp [smul_eq_mul]

/-- Single-agent linear game `u(x) = x` on `[0, 1]` (`Body/Dynamic.tex:115`). -/
noncomputable def unitIntervalLinearGame : ContinuousGame 1 (fun _ ↦ ℝ) where
  X _ := Set.Icc (0 : ℝ) 1
  nonempty_X _ := ⟨0, by norm_num⟩
  isCompact_X _ := isCompact_Icc
  convex_X _ := convex_Icc 0 1
  u _ x := x 0
  contDiff_u _ := contDiff_coord_proj (0 : Fin 1)

/-- The boundary profile `xStar = 1` is a strategically robust equilibrium of
`unitIntervalLinearGame`. -/
theorem isStrategicallyRobust_one_unitIntervalLinearGame :
    unitIntervalLinearGame.IsStrategicallyRobust (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  let xStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
  have hxStar : xStar ∈ unitIntervalLinearGame.feasibleSet := by
    rw [ContinuousGame.mem_feasibleSet_iff]
    intro _
    exact ⟨zero_le_one, le_rfl⟩
  have hpf : unitIntervalLinearGame.payFieldCoord 0 xStar = 1 := by
    rw [ContinuousGame.payFieldCoord_def]
    have hfun : (fun z : ℝ ↦ unitIntervalLinearGame.u 0 (updateProfile xStar 0 z)) = id := by
      ext z
      simp [unitIntervalLinearGame]
    rw [hfun]
    have hgrad : HasGradientAt (id : ℝ → ℝ) 1 (xStar 0) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hasFDerivAt_id (xStar 0) using 1
      exact ContinuousLinearMap.ext fun _ ↦ by simp [InnerProductSpace.toDual_apply_apply]
    exact hgrad.gradient
  rw [unitIntervalLinearGame.isStrategicallyRobust_iff_bouligandTangentCone hxStar,
    ← tangentCone_eq_bouligandTangentCone unitIntervalLinearGame.convex_feasibleSet hxStar]
  refine ⟨1, zero_lt_one, fun d hd ↦ ?_⟩
  have hd0 : d 0 ∈ tangentCone (Set.Icc (0 : ℝ) 1) 1 :=
    unitIntervalLinearGame.tangentCone_feasibleSet_coord hd 0
  have hd_nonpos : d 0 ≤ 0 := by
    rw [mem_tangentCone_iff] at hd0
    have hsub : {w : ℝ | ∃ t : ℝ, 0 < t ∧ 1 + t • w ∈ Set.Icc (0 : ℝ) 1} ⊆ Set.Iic 0 := by
      rintro w ⟨t, ht, _, hle1⟩
      simp only [smul_eq_mul, Set.mem_Iic] at hle1 ⊢
      nlinarith
    exact (closure_minimal hsub isClosed_Iic) hd0
  have hnorm : ‖d‖ = -d 0 := by
    have hsq : ‖d‖ ^ 2 = (d 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have habs : ‖d‖ = |d 0| := by
      rw [← Real.sqrt_sq (norm_nonneg d), hsq, Real.sqrt_sq_eq_abs]
    rw [habs, abs_of_nonpos hd_nonpos]
  have hinner : ⟪unitIntervalLinearGame.payField xStar, d⟫_ℝ = d 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change ⟪unitIntervalLinearGame.payField xStar 0, d 0⟫_ℝ = d 0
    rw [unitIntervalLinearGame.payField_apply, hpf]
    simp
  rw [hinner, hnorm]
  linarith

/-- Literal unit-amplitude check (`Body/Dynamic.tex:122`): for any `u_n ∈ {-1, 1}` and `0 ≤ γ`,
initialized at `x₀ = 1`, `sgaUnitInterval γ 1 (fun n ↦ 1 + u n) n = 1` for all `n` (never
`1 - γ`). -/
theorem sgaUnitInterval_unit_rademacher_eq_one_of_init_one {γ : ℝ} (hγ : 0 ≤ γ) {u : ℕ → ℝ}
    (hu : ∀ n, u n = -1 ∨ u n = 1) (n : ℕ) :
    sgaUnitInterval γ 1 (fun k ↦ 1 + u k) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sgaUnitInterval_succ, ih]
    rcases hu n with hneg | hpos
    · simp [hneg]
    · have hge : 1 ≤ 1 + γ * 2 := by linarith
      simp [hpos, one_add_one_eq_two, min_eq_left hge]

/-- Under literal i.i.d. symmetric unit Rademacher noise `U_n ∈ {-1, 1}` (`P(U_n = 1) = 1 / 2`),
for EVERY initial `x₀ ∈ [0, 1]` and `γ > 0`, `sgaUnitInterval` converges to `1` with probability `1`
(rather than `0`). -/
theorem measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ x₀ : ℝ} (hγ : 0 < γ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) {U : ℕ → Ω → ℝ}
    (h_indep : iIndepFun U μ)
    (h_law : ∀ n, HasLaw (U n) (bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) μ) :
    μ {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω) n) atTop (𝓝 1)} = 1 := by
  have h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ := fun n ↦ (h_law n).identDistrib (h_law 0)
  have hpos1 : 0 < μ (U 0 ⁻¹' {(1 : ℝ)}) := by
    rw [← Measure.map_apply_of_aemeasurable (h_law 0).aemeasurable (measurableSet_singleton 1),
      (h_law 0).map_eq, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
        (by norm_num), ENNReal.coe_pos, ← NNReal.coe_pos, unitInterval.coe_toNNReal]
    norm_num
  have hae_freq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, U n ω ∈ ({(1 : ℝ)} : Set ℝ) :=
    ae_frequently_mem_of_iIndepFun_identDistrib h_indep h_ident (measurableSet_singleton 1) hpos1
  have hae_supp : ∀ᵐ ω ∂μ, ∀ n, U n ω = -1 ∨ U n ω = 1 := by
    rw [ae_all_iff]
    intro n
    have hmem_meas : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
      (measurableSet_singleton (-1)).union (measurableSet_singleton 1)
    have hprob0 : μ (U n ⁻¹' ({(-1 : ℝ), 1} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (h_law n).aemeasurable hmem_meas.compl,
        (h_law n).map_eq, measure_compl hmem_meas (measure_ne_top _ _), measure_univ,
        bernoulliMeasure_apply_of_mem_of_mem _ hmem_meas (by simp) (by simp), tsub_self]
    have hcc : {a | ¬(U n a = -1 ∨ U n a = 1)} = U n ⁻¹' ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
      ext a
      simp
    rw [ae_iff, hcc]
    exact hprob0
  have hae_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω) n) atTop (𝓝 1) := by
    filter_upwards [hae_supp, hae_freq] with ω hsupp hfreq
    set x := sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω)
    have hx_mem : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := sgaUnitInterval_mem_Icc hx₀ _
    have hx_mono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
      have hu_ge : -1 ≤ U n ω := by rcases hsupp n with h | h <;> linarith
      have hstep_ge : x n ≤ x n + γ * (1 + U n ω) := by nlinarith
      have hmin_ge : x n ≤ min 1 (x n + γ * (1 + U n ω)) := le_min (hx_mem n).2 hstep_ge
      exact hmin_ge.trans (le_max_right 0 _)
    have hreach : ∀ m : ℕ, ∃ N : ℕ, min 1 ((m : ℝ) * (2 * γ)) ≤ x N := by
      intro m
      induction m with
      | zero =>
          exact ⟨0, by simp only [Nat.cast_zero, zero_mul]; exact (min_le_right 1 0).trans hx₀.1⟩
      | succ m ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨n, hnN, hun⟩ := Filter.frequently_atTop.mp hfreq N
        have hxn : min 1 ((m : ℝ) * (2 * γ)) ≤ x n := hN.trans (hx_mono hnN)
        have hstep1 : x (n + 1) = min 1 (x n + 2 * γ) := by
          have hun' : U n ω = 1 := hun
          have hnn : 0 ≤ min 1 (x n + 2 * γ) := le_min zero_le_one (by linarith [(hx_mem n).1])
          rw [show x (n + 1) = max 0 (min 1 (x n + γ * (1 + U n ω))) from rfl, hun',
            one_add_one_eq_two, mul_comm γ 2, max_eq_right hnn]
        refine ⟨n + 1, ?_⟩
        rw [hstep1]
        rcases le_or_gt 1 (((m + 1 : ℕ) : ℝ) * (2 * γ)) with h1 | hlt1
        · rcases le_or_gt 1 ((m : ℝ) * (2 * γ)) with hm1 | hmlt1
          · have hx1 : 1 ≤ x n := by rwa [min_eq_left hm1] at hxn
            exact (min_le_left 1 _).trans (le_min le_rfl (by linarith))
          · have hxm : (m : ℝ) * (2 * γ) ≤ x n := by rwa [min_eq_right hmlt1.le] at hxn
            have hx1 : 1 ≤ x n + 2 * γ := by push_cast at h1; linarith
            exact (min_le_left 1 _).trans (le_min le_rfl hx1)
        · have hmlt1 : (m : ℝ) * (2 * γ) ≤ 1 := by
            push_cast at hlt1
            nlinarith
          have hxm : (m : ℝ) * (2 * γ) ≤ x n := by rwa [min_eq_right hmlt1] at hxn
          have hle_rhs : ((m + 1 : ℕ) : ℝ) * (2 * γ) ≤ x n + 2 * γ := by
            push_cast
            linarith
          exact min_le_min le_rfl hle_rhs
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * γ))
    obtain ⟨N, hN⟩ := hreach m
    have hm1 : 1 ≤ (m : ℝ) * (2 * γ) := by
      have hm' := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp hm
      linarith
    have hxN1 : x N = 1 := le_antisymm (hx_mem N).2 (by rwa [min_eq_left hm1] at hN)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_antisymm (hx_mem n).2 (hxN1 ▸ hx_mono hn)).symm
  set S : Set Ω :=
    {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω) n) atTop (𝓝 1)}
  have hS_compl : μ Sᶜ = 0 := ae_iff.mp hae_tend
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
    _ = μ S := by rw [hS_compl, add_zero]

/-- Repaired amplitude step (`c = 2`, `vhat_n = 1 + (-2) = -1`): for `0 ≤ γ ≤ 1`, from `x_n = 1`
under `U_n = -2`, `sgaUnitInterval` steps to `1 - γ` (`Body/Dynamic.tex:122`). -/
theorem sgaUnitInterval_step_eq_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    max 0 (min 1 (1 + γ * (1 + (-2 : ℝ)))) = 1 - γ := by
  have hmin : min 1 (1 + γ * (1 + (-2 : ℝ))) = 1 - γ := by
    rw [show 1 + γ * (1 + (-2 : ℝ)) = 1 - γ by ring]
    exact min_eq_right (by linarith)
  rw [hmin]
  exact max_eq_right (by linarith)

/-- Repaired SGA Bernoulli non-convergence (`\eqref{eq:SGA}`, `Body/Dynamic.tex:116-123`): for any
noise amplitude `c > 1` (in particular `c = 2`), any `γ > 0`, and any `x₀ ∈ [0, 1]`, under i.i.d.
symmetric Bernoulli noise `U_n ∈ {c, -c}` (`P(U_n = ±c) = 1 / 2`), `sgaUnitInterval` converges to
`xStar = 1` with probability `0`. -/
theorem measure_tendsto_sgaUnitInterval_bernoulli_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ x₀ c : ℝ} (hγ : 0 < γ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hc : 1 < c) {U : ℕ → Ω → ℝ}
    (h_indep : iIndepFun U μ)
    (h_law : ∀ n, HasLaw (U n) (bernoulliMeasure c (-c) ⟨1 / 2, by norm_num⟩) μ) :
    μ {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω) n) atTop (𝓝 1)} = 0 := by
  have h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ := fun n ↦ (h_law n).identDistrib (h_law 0)
  have hpos_neg : 0 < μ (U 0 ⁻¹' {(-c : ℝ)}) := by
    rw [← Measure.map_apply_of_aemeasurable (h_law 0).aemeasurable (measurableSet_singleton (-c)),
      (h_law 0).map_eq, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton (-c))
        (by simp; linarith) rfl, ENNReal.coe_pos, ← NNReal.coe_pos, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    norm_num
  have hae_freq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, U n ω ∈ ({(-c : ℝ)} : Set ℝ) :=
    ae_frequently_mem_of_iIndepFun_identDistrib h_indep h_ident
      (measurableSet_singleton (-c)) hpos_neg
  rw [← nonpos_iff_eq_zero]
  have hnull : μ {ω | ¬ ∃ᶠ n in atTop, U n ω ∈ ({(-c : ℝ)} : Set ℝ)} = 0 := ae_iff.mp hae_freq
  rw [← hnull]
  refine measure_mono fun ω hω hfreq ↦ ?_
  set x := sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω)
  have hx_mem : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := sgaUnitInterval_mem_Icc hx₀ _
  set r : ℝ := max 0 (1 - γ * (c - 1))
  have hr_lt : r < 1 := max_lt zero_lt_one (by nlinarith)
  have hev_gt : ∀ᶠ n in atTop, r < x n := (tendsto_order.mp hω).1 r hr_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_gt
  obtain ⟨n, hnN, hun⟩ := Filter.frequently_atTop.mp hfreq N
  have hun_eq : U n ω = -c := hun
  have hnext_le : x (n + 1) ≤ r := by
    rw [show x (n + 1) = max 0 (min 1 (x n + γ * (1 + U n ω))) from rfl, hun_eq]
    refine max_le_max le_rfl ?_
    exact (min_le_right 1 _).trans (by nlinarith [(hx_mem n).2])
  have hnext_gt : r < x (n + 1) := hN (n + 1) (Nat.le_succ_of_le hnN)
  exact lt_irrefl _ (hnext_le.trans_lt hnext_gt)

/-- Real-valued probability version of `measure_tendsto_sgaUnitInterval_bernoulli_eq_zero`. -/
theorem measureReal_tendsto_sgaUnitInterval_bernoulli_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ x₀ c : ℝ} (hγ : 0 < γ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hc : 1 < c) {U : ℕ → Ω → ℝ}
    (h_indep : iIndepFun U μ)
    (h_law : ∀ n, HasLaw (U n) (bernoulliMeasure c (-c) ⟨1 / 2, by norm_num⟩) μ) :
    μ.real {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + U k ω) n) atTop (𝓝 1)} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    (measure_tendsto_sgaUnitInterval_bernoulli_eq_zero hγ hx₀ hc h_indep h_law)

/-- Concrete product-measure witness realizing both sides of the SGA Bernoulli contrast on `ℕ → ℝ`:
for every `γ > 0` and `x₀ ∈ [0, 1]`, unit Rademacher noise `U_n = ±1` converges to `1` with
probability `1`, whereas amplitude-`2` symmetric Bernoulli noise `U_n = ±2` converges to `1` with
probability `0`. -/
theorem exists_bernoulli_sgaUnitInterval_contrast :
    ∃ (μ₁ μ₂ : Measure (ℕ → ℝ)), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      (∀ γ > 0, ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        μ₁ {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + ω k) n) atTop (𝓝 1)} = 1 ∧
        μ₂ {ω | Tendsto (fun n ↦ sgaUnitInterval γ x₀ (fun k ↦ 1 + ω k) n) atTop (𝓝 1)} = 0) := by
  let ν₁ : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
  let ν₂ : Measure ℝ := bernoulliMeasure (2 : ℝ) (-2) ⟨1 / 2, by norm_num⟩
  let μ₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₁)
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₂)
  have h_indep₁ : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) μ₁ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h_indep₂ : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) μ₂ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₂) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h_law₁ : ∀ n : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω n) ν₁ μ₁ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ ν₁) n⟩
  have h_law₂ : ∀ n : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω n) ν₂ μ₂ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ ν₂) n⟩
  exact ⟨μ₁, μ₂, inferInstance, inferInstance, fun γ hγ x₀ hx₀ ↦
    ⟨measure_tendsto_sgaUnitInterval_unit_bernoulli_eq_one hγ hx₀ h_indep₁ h_law₁,
     measure_tendsto_sgaUnitInterval_bernoulli_eq_zero hγ hx₀ one_lt_two h_indep₂ h_law₂⟩⟩

end SgaBernoulliContrast

end Papers.arxiv_2512_08138
