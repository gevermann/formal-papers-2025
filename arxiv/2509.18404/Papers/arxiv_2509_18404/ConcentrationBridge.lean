module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.Concentration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib

/-!
# Hilbert-Space `L²` & Minimizer Bridges, State–Time i.i.d. Wrapper, and Sharpness
(`arXiv:2509.18404`, `\Cref{thm:LS_Error}`, L297-309)

This module bridges the finite-sample matrix/vector concentration bounds in
`Papers/arxiv_2509_18404/Concentration.lean` to the variational Hilbert-space and empirical
least-squares formulations in `Papers/arxiv_2509_18404/FunctionEncoder.lean` and
`Papers/arxiv_2509_18404/Pipeline.lean`:

1. **`L²(ν)` Hilbert-space & empirical minimizer bridges (`\eqref{eq:ls_problem}`,
   `\eqref{eq:c_min}`, L297-309)**:
   - `FunctionEncoder.popGram_eq_gramMatrix_lp`, `FunctionEncoder.popRHS_eq_rhsVector_lp`, and
     `FunctionEncoder.popCoeffs_eq_gramCoeffs_lp` prove that under the pushforward law
     `ν = Measure.map X μ`, `popGram μ φ X`, `popRHS μ φ X u`, and `popCoeffs μ φ X u` coincide
     with `gramMatrix Φ_{L²}`, `rhsVector Φ_{L²} u_{L²}`, and `gramCoeffs Φ_{L²} u_{L²}` in
     `ℋ = Lp (EuclideanSpace ℝ (Fin m)) 2 ν`.
   - `FunctionEncoder.isMinOn_hilbertLSLoss_popCoeffs` and
     `FunctionEncoder.existsUnique_isMinOn_hilbertLSLoss_lp` prove that when `popGram μ φ X` is
     positive definite, `popCoeffs μ φ X u` is the unique global minimizer `c⋆` of
     `\eqref{eq:ls_problem}`.
   - `FunctionEncoder.isMinOn_empiricalLSLoss_empiricalCoeffs_of_close` and
     `FunctionEncoder.isMinOn_empiricalControlLSLoss_empiricalCoeffs_of_close` prove that on the
     event `‖B_M - B_*‖ ≤ (1 / 2) * λ_min(B_*)`, `empiricalCoeffs` (which coincides definitionally
     with `zeroShotLSCoeffs`) is the unique global minimizer `c` of `\eqref{eq:c_min}`
     (`empiricalLSLoss` / `empiricalControlLSLoss`).
2. **Exact `√(ln(p/δ) / M)` bound for `p ≥ 2` and `p = 1` sharpness counterexample**:
   - `FunctionEncoder.one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_log_p_le` derives the
     literal `√(ln(p/δ) / M)` bound of `\Cref{thm:LS_Error}` (L305) for `p ≥ 2` via
     `ln(4p/δ) ≤ 3 ln(p/δ)`.
   - `FunctionEncoder.not_lsError_log_p_div_delta_when_p_eq_one` constructs an explicit
     1-dimensional Rademacher witness (`p = 1`, `M = 1`) showing that for every fixed `σ₁, σ₂`,
     the literal `√(ln(p/δ) / M)` inequality fails for `δ ∈ (0, 1)` sufficiently close to `1`
     (since `ln(1/δ) → 0` while `|c₁ - c⋆| = 1` almost surely).
3. **State–time `IdentDistrib` end-to-end `\Cref{thm:LS_Error}` theorem & non-vacuity witness**:
   - `FunctionEncoder.one_sub_le_probReal_stateTime_lsError` and
     `FunctionEncoder.one_sub_le_probReal_stateTime_lsError_log_p` take i.i.d. state–time samples
     `(x_i, t_i)_{i=1}^M` (`IdentDistrib`) and uniform pointwise bounds on `φ_j` and `u`,
     simultaneously establishing unique minimality of `c_M(ω)` for `\eqref{eq:c_min}` and the
     high-probability `ℓ²` deviation bound against the `L²(ν)` minimizer `c⋆` of
     `\eqref{eq:ls_problem}`.
   - `FunctionEncoder.exists_nontrivial_stateTime_lsError_witness` inhabits all hypotheses on a
     concrete state–time system.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_18404

namespace FunctionEncoder

/-! ### `L²(ν)` Hilbert-Space & Empirical Minimizer Bridges (`\eqref{eq:ls_problem}`,
`\eqref{eq:c_min}`) -/

section L2AndMinimizerBridge

private lemma integrable_inner_of_memLp {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {m : ℕ}
    {f g : Z → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun z ↦ ⟪f z, g z⟫_ℝ) ν := by
  have hae : AEStronglyMeasurable (fun z ↦ ⟪f z, g z⟫_ℝ) ν :=
    hf.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hdom : Integrable (fun z ↦ (1 / 2 : ℝ) * (‖f z‖ ^ 2 + ‖g z‖ ^ 2)) ν :=
    (hf.norm.integrable_sq.add hg.norm.integrable_sq).const_mul (1 / 2)
  refine hdom.mono' hae (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪f z, g z⟫_ℝ|
      ≤ ‖f z‖ * ‖g z‖ := abs_real_inner_le_norm (f z) (g z)
    _ ≤ (1 / 2 : ℝ) * (‖f z‖ ^ 2 + ‖g z‖ ^ 2) := by
        linarith [sq_nonneg (‖f z‖ - ‖g z‖)]

private lemma inner_toLp_eq_integral {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {m : ℕ}
    {f g : Z → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ z, ⟪f z, g z⟫_ℝ ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz1 hz2
  rw [hz1, hz2]

private lemma integrable_transpose_mul_featureMatrix_of_memLp {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {p m : ℕ} (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) :
    Integrable (fun z ↦ (featureMatrix φ z)ᵀ * featureMatrix φ z) ν := by
  let E : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun j k ↦ Matrix.of fun r c ↦ if r = j ∧ c = k then (1 : ℝ) else 0
  have hsum_eq :
      (fun z ↦ (featureMatrix φ z)ᵀ * featureMatrix φ z) =
        fun z ↦ ∑ j : Fin p, ∑ k : Fin p, ⟪φ j z, φ k z⟫_ℝ • E j k := by
    funext z
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, featureMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_eq_single r
      (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hj.symm]) (by simp)]
    rw [Finset.sum_eq_single c (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm ((φ r z).ofLp s) ((φ c z).ofLp s)
  rw [hsum_eq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ ?_
  exact (integrable_inner_of_memLp (hφ_mem j) (hφ_mem k)).smul_const (E j k)

private lemma integrable_transpose_mulVec_of_memLp {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {p m : ℕ} (φ : Fin p → Z → EuclideanSpace ℝ (Fin m))
    (u : Z → EuclideanSpace ℝ (Fin m))
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) (hu_mem : MemLp u 2 ν) :
    Integrable (fun z ↦ (featureMatrix φ z)ᵀ *ᵥ (u z).ofLp) ν := by
  have hsum_eq :
      (fun z ↦ (featureMatrix φ z)ᵀ *ᵥ (u z).ofLp) =
        fun z ↦ ∑ j : Fin p, ⟪u z, φ j z⟫_ℝ • Pi.single (M := fun _ : Fin p ↦ ℝ) j (1 : ℝ) := by
    funext z
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, featureMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp
  rw [hsum_eq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact (integrable_inner_of_memLp hu_mem (hφ_mem j)).smul_const
    (Pi.single (M := fun _ : Fin p ↦ ℝ) j (1 : ℝ))

/-- **Population Gram matrix equals `L²(ν)` Gram matrix**: when `Measure.map X μ = ν` and each
basis function `φ j` belongs to `L²(ν)`, `popGram μ φ X` equals `gramMatrix` of the `L²(ν)`
basis functions `j ↦ (hφ_mem j).toLp (φ j)`. -/
theorem popGram_eq_gramMatrix_lp {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (hX : AEMeasurable X μ) (hmap : Measure.map X μ = ν)
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) :
    popGram μ φ X = gramMatrix (fun j : Fin p ↦ (hφ_mem j).toLp (φ j)) := by
  have hint := integrable_transpose_mul_featureMatrix_of_memLp φ hφ_mem
  have hmap_int :
      ∫ z, (featureMatrix φ z)ᵀ * featureMatrix φ z ∂ν =
        ∫ ω, (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω) ∂μ := by
    rw [← hmap]
    exact MeasureTheory.integral_map hX (hmap ▸ hint.aestronglyMeasurable)
  rw [popGram_def, ← hmap_int]
  ext j k
  let entryCLM : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A j k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  change entryCLM (∫ z, (featureMatrix φ z)ᵀ * featureMatrix φ z ∂ν) = _
  rw [← entryCLM.integral_comp_comm hint, gramMatrix_apply,
    inner_toLp_eq_integral (hφ_mem j) (hφ_mem k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change ((featureMatrix φ z)ᵀ * featureMatrix φ z) j k = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, featureMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- **Population RHS correlation vector equals `L²(ν)` RHS vector**: when `Measure.map X μ = ν`
and `φ j, u ∈ L²(ν)`, `popRHS μ φ X u` equals `rhsVector` in `L²(ν)`. -/
theorem popRHS_eq_rhsVector_lp {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (u : Z → EuclideanSpace ℝ (Fin m))
    (hX : AEMeasurable X μ) (hmap : Measure.map X μ = ν)
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) (hu_mem : MemLp u 2 ν) :
    popRHS μ φ X u =
      rhsVector (fun j : Fin p ↦ (hφ_mem j).toLp (φ j)) (hu_mem.toLp u) := by
  have hint := integrable_transpose_mulVec_of_memLp φ u hφ_mem hu_mem
  have hmap_int :
      ∫ z, (featureMatrix φ z)ᵀ *ᵥ (u z).ofLp ∂ν =
        ∫ ω, (featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp ∂μ := by
    rw [← hmap]
    exact MeasureTheory.integral_map hX (hmap ▸ hint.aestronglyMeasurable)
  rw [popRHS_def, ← hmap_int]
  ext j
  let coordCLM : (Fin p → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j
  change coordCLM (∫ z, (featureMatrix φ z)ᵀ *ᵥ (u z).ofLp ∂ν) = _
  rw [← coordCLM.integral_comp_comm hint, rhsVector_apply,
    inner_toLp_eq_integral hu_mem (hφ_mem j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [coordCLM, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- **Population least-squares coefficients equal `L²(ν)` Gram coefficients**: under
`Measure.map X μ = ν` and `φ j, u ∈ L²(ν)`, `popCoeffs μ φ X u` coincides with `gramCoeffs`
in `L²(ν)`. -/
theorem popCoeffs_eq_gramCoeffs_lp {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (u : Z → EuclideanSpace ℝ (Fin m))
    (hX : AEMeasurable X μ) (hmap : Measure.map X μ = ν)
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) (hu_mem : MemLp u 2 ν) :
    popCoeffs μ φ X u =
      gramCoeffs (fun j : Fin p ↦ (hφ_mem j).toLp (φ j)) (hu_mem.toLp u) := by
  rw [popCoeffs_def, gramCoeffs_def, popGram_eq_gramMatrix_lp φ X hX hmap hφ_mem,
    popRHS_eq_rhsVector_lp φ X u hX hmap hφ_mem hu_mem]

/-- **Variational characterization of `popCoeffs` in `L²(ν)` (`\eqref{eq:ls_problem}`)**:
when `popGram μ φ X` is positive definite, `c` minimizes the `L²(ν)` least-squares objective
`hilbertLSLoss Φ_{L²} u_{L²}` iff `c = popCoeffs μ φ X u`. -/
theorem isMinOn_hilbertLSLoss_popCoeffs {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (u : Z → EuclideanSpace ℝ (Fin m))
    (hX : AEMeasurable X μ) (hmap : Measure.map X μ = ν)
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) (hu_mem : MemLp u 2 ν)
    (hB_star : (popGram μ φ X).PosDef) (c : Fin p → ℝ) :
    IsMinOn (hilbertLSLoss (fun j : Fin p ↦ (hφ_mem j).toLp (φ j)) (hu_mem.toLp u))
        Set.univ c ↔
      c = popCoeffs μ φ X u := by
  let Φ : Fin p → Lp (EuclideanSpace ℝ (Fin m)) 2 ν := fun j ↦ (hφ_mem j).toLp (φ j)
  have hG : (gramMatrix Φ).PosDef := by
    simpa [Φ, ← popGram_eq_gramMatrix_lp φ X hX hmap hφ_mem] using hB_star
  have hli : LinearIndependent ℝ Φ := (posDef_gramMatrix_iff_linearIndependent Φ).mp hG
  rw [isMinOn_hilbertLSLoss_iff_eq_gramCoeffs Φ hli (hu_mem.toLp u) c,
    popCoeffs_eq_gramCoeffs_lp φ X u hX hmap hφ_mem hu_mem]

/-- **Existence and uniqueness of the `L²(ν)` minimizer `c⋆ = popCoeffs μ φ X u`
(`\eqref{eq:ls_problem}`)**: when `popGram μ φ X` is positive definite, `popCoeffs μ φ X u` is
the unique global minimizer of `hilbertLSLoss Φ_{L²} u_{L²}`. -/
theorem existsUnique_isMinOn_hilbertLSLoss_lp {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {ν : Measure Z} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (u : Z → EuclideanSpace ℝ (Fin m))
    (hX : AEMeasurable X μ) (hmap : Measure.map X μ = ν)
    (hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 ν) (hu_mem : MemLp u 2 ν)
    (hB_star : (popGram μ φ X).PosDef) :
    ∃! c : Fin p → ℝ,
      IsMinOn (hilbertLSLoss (fun j : Fin p ↦ (hφ_mem j).toLp (φ j)) (hu_mem.toLp u))
        Set.univ c :=
  ⟨popCoeffs μ φ X u,
    (isMinOn_hilbertLSLoss_popCoeffs φ X u hX hmap hφ_mem hu_mem hB_star _).mpr rfl,
    fun c hc ↦ (isMinOn_hilbertLSLoss_popCoeffs φ X u hX hmap hφ_mem hu_mem hB_star c).mp hc⟩

/-- **Variational characterization of `empiricalCoeffs` (`\eqref{eq:c_min}`) under Gram
closeness**: when `0 < M`, `popGram μ φ X` is positive definite, and
`‖empiricalGram φ z - popGram μ φ X‖ ≤ (1 / 2) * λ_min(popGram μ φ X)`, `c` minimizes
`empiricalLSLoss φ z uSamp` iff `c = empiricalCoeffs φ z uSamp`. -/
theorem isMinOn_empiricalLSLoss_empiricalCoeffs_of_close {Ω Z : Type*} [MeasurableSpace Ω]
    {p m M : ℕ} [NeZero p] (hM : 0 < M) (μ : Measure Ω)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (z : Fin M → Z) (uSamp : Fin M → EuclideanSpace ℝ (Fin m))
    (hB_star : (popGram μ φ X).PosDef)
    (hB_close :
      ‖empiricalGram φ z - popGram μ φ X‖ ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X))
    (c : Fin p → ℝ) :
    IsMinOn (empiricalLSLoss φ z uSamp) Set.univ c ↔ c = empiricalCoeffs φ z uSamp := by
  have hPD : (empiricalGram φ z).PosDef :=
    (norm_empiricalCoeffs_sub_popCoeffs_le μ φ X (fun _ ↦ 0) z uSamp hB_star
      le_rfl hB_close).1
  exact isMinOn_empiricalLSLoss_iff_eq_inv_mulVec hM φ z hPD uSamp c

/-- **Existence and uniqueness of the empirical least-squares minimizer (`\eqref{eq:c_min}`) under
Gram closeness**. -/
theorem existsUnique_isMinOn_empiricalLSLoss_of_close {Ω Z : Type*} [MeasurableSpace Ω]
    {p m M : ℕ} [NeZero p] (hM : 0 < M) (μ : Measure Ω)
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (X : Ω → Z)
    (z : Fin M → Z) (uSamp : Fin M → EuclideanSpace ℝ (Fin m))
    (hB_star : (popGram μ φ X).PosDef)
    (hB_close :
      ‖empiricalGram φ z - popGram μ φ X‖ ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X)) :
    ∃! c : Fin p → ℝ, IsMinOn (empiricalLSLoss φ z uSamp) Set.univ c :=
  ⟨empiricalCoeffs φ z uSamp,
    (isMinOn_empiricalLSLoss_empiricalCoeffs_of_close hM μ φ X z uSamp hB_star hB_close _).mpr rfl,
    fun c hc ↦
      (isMinOn_empiricalLSLoss_empiricalCoeffs_of_close hM μ φ X z uSamp hB_star hB_close c).mp hc⟩

/-- **State–time control empirical minimizer bridge (`\eqref{eq:c_min}`)**: when `0 < M` and the
packed sample Gram matrix is within `(1 / 2) * λ_min(B_*)` of `popGram μ φ X`, `empiricalCoeffs`
on the packed state–time samples is the unique global minimizer of `empiricalControlLSLoss`. -/
theorem isMinOn_empiricalControlLSLoss_empiricalCoeffs_of_close {Ω : Type*} [MeasurableSpace Ω]
    {p n m M : ℕ} [NeZero p] (hM : 0 < M) (μ : Measure Ω)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (X : Ω → EuclideanSpace ℝ (Fin (n + 1)))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (uSamp : Fin M → EuclideanSpace ℝ (Fin m))
    (hB_star : (popGram μ φ X).PosDef)
    (hB_close :
      ‖empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) - popGram μ φ X‖ ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ X)) :
    let cHat := empiricalCoeffs φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) uSamp
    (∃! c : Fin p → ℝ, IsMinOn (empiricalControlLSLoss φ x t uSamp) Set.univ c) ∧
      IsMinOn (empiricalControlLSLoss φ x t uSamp) Set.univ cHat := by
  let z : Fin M → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ OptimalControl.packStateTime (x i) (t i)
  have hPD : (empiricalGram φ z).PosDef :=
    (norm_empiricalCoeffs_sub_popCoeffs_le μ φ X (fun _ ↦ 0) z uSamp hB_star
      le_rfl hB_close).1
  refine ⟨existsUnique_isMinOn_empiricalLSLoss hM φ z hPD uSamp,
    (isMinOn_empiricalControlLSLoss_iff_eq_inv_mulVec hM φ x t hPD uSamp _).mpr rfl⟩

end L2AndMinimizerBridge

/-! ### Exact `√(ln(p/δ) / M)` Bound (`p ≥ 2`) and `p = 1` Sharpness Counterexample -/

section LogPDivDeltaAndSharpness

private lemma bernsteinRadius_mono_log {C L₁ L₂ : ℝ} (hC : 0 ≤ C)
    (hL : L₁ ≤ L₂) (M : ℕ) :
    bernsteinRadius C L₁ M ≤ bernsteinRadius C L₂ M := by
  rw [bernsteinRadius_def, bernsteinRadius_def]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine add_le_add (Real.sqrt_le_sqrt ?_) ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hM
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)

/-- **Exact `√(ln(p/δ) / M)` form of `\Cref{thm:LS_Error}` for `p ≥ 2` (L301-309)**:
for `2 ≤ p`, `[NeZero M]`, `δ ∈ (0, 1)`, `3 * Real.log ((p : ℝ) / δ) ≤ M`, and
`bernsteinRadius C₁ (3 * Real.log ((p : ℝ) / δ)) M ≤ (1 / 2) * λ_min(B_*)`, with probability at
least `1 - δ`,
`‖c_M - c_*‖₂ ≤ ((λ_min(B_*) * σ₁ + σ₂) / λ_min(B_*) ^ 2) * √(ln(p/δ) / M)`
with `σ₁ = (20 * √3 / 3) * C₂` and `σ₂ = (20 * √3 / 3) * C₁ * C₂`. -/
theorem one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_log_p_le
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p m M : ℕ} (hp2 : 2 ≤ p) [NeZero M]
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → Z} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident_gram : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (X i ω))ᵀ * featureMatrix φ (X i ω) ∂μ = popGram μ φ (X 0))
    (hX_ident_rhs : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (X 0) u))
    (hB_star : (popGram μ φ (X 0)).PosDef)
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hC₁ : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ C₁)
    (hC₂ : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ C₂)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hM_log : 3 * Real.log ((p : ℝ) / δ) ≤ (M : ℝ))
    (hM_large :
      have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
      bernsteinRadius C₁ (3 * Real.log ((p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))) :
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
    let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0))
    let sigma1 := (20 * Real.sqrt 3 / 3 : ℝ) * C₂
    let sigma2 := (20 * Real.sqrt 3 / 3 : ℝ) * C₁ * C₂
    1 - δ ≤
      μ.real {ω |
        ‖WithLp.toLp 2
            (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popCoeffs μ φ (X 0) u)‖ ≤
          ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))} := by
  intro _ lam sigma1 sigma2
  have : NeZero p := ⟨by omega⟩
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h2_le_div : (2 : ℝ) ≤ (p : ℝ) / δ := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  have hlog2_le : Real.log 2 ≤ Real.log ((p : ℝ) / δ) :=
    Real.log_le_log (by norm_num) h2_le_div
  have h4_eq : 4 * (p : ℝ) / δ = (2 * 2) * ((p : ℝ) / δ) := by ring
  have hlog4 : Real.log (4 * (p : ℝ) / δ) = 2 * Real.log 2 + Real.log ((p : ℝ) / δ) := by
    rw [h4_eq, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog_le : Real.log (4 * (p : ℝ) / δ) ≤ 3 * Real.log ((p : ℝ) / δ) := by linarith
  have hM_large' :
      bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) :=
    (bernsteinRadius_mono_log hC₁_pos.le hlog_le M).trans hM_large
  have hmain := one_sub_le_probReal_norm_empiricalCoeffs_sub_sqrt_le φ hφ_meas u hu_meas
    hX_ind hX_meas hX_ident_gram hX_ident_rhs hB_star hC₁_pos hC₂_pos hC₁ hC₂ hδ_pos hδ_lt
    (hlog_le.trans hM_log) hM_large'
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsqrt_le :
      Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) ≤
        Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) := by
    calc Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))
        ≤ Real.sqrt (3 * (Real.log ((p : ℝ) / δ) / (M : ℝ))) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hlog_le hM_pos.le
      _ = Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    exact hB_star.minEigenvalue_pos
  have hcoef_nonneg : 0 ≤ (lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2 := by
    positivity
  have hrhs :
      ((lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2) *
          Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) ≤
        ((lam * sigma1 + sigma2) / lam ^ 2) *
          Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) := by
    calc ((lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2) *
            Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))
        ≤ ((lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2) *
            (Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hcoef_nonneg
      _ = ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) := by
          simp only [sigma1, sigma2]
          ring
  dsimp only [lam] at hrhs ⊢
  exact hω.trans hrhs

/-- **Sharpness counterexample at `p = 1` as `δ → 1⁻` (`\Cref{thm:LS_Error}`, L305)**:
for every pair of constants `σ₁, σ₂ : ℝ` independent of `δ`, on the 1-dimensional Rademacher
system (`p = 1`, `m = 1`, `M = 1`, `φ_0(z) = 1`, `u(0) = 1`, `u(1) = -1` under uniform measure on
`Fin 2`), `B_* = 1` (`λ_min(B_*) = 1`), `‖Φ(z)‖ ^ 2 = 1 ≤ 1`, `‖Φ(z)ᵀ u(z)‖₂ = 1 ≤ 1`, and for
`δ = exp(-1 / (16 (|σ₁| + |σ₂| + 2)²)) ∈ (0, 1)`, both `ln(p/δ) ≤ M` and
`bernsteinRadius 1 (ln(p/δ)) M ≤ 1 / 2` hold, yet `|c_1(ω) - c_*| = 1` everywhere while the
literal `√(ln(p/δ) / M)` right-hand side is strictly less than `1`, so the event has probability
`0 < 1 - δ`. -/
theorem not_lsError_log_p_div_delta_when_p_eq_one (σ₁ σ₂ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Fin 1 → Ω → Fin 2) (δ : ℝ),
      IsProbabilityMeasure μ ∧
      0 < δ ∧ δ < 1 ∧
      iIndepFun X μ ∧
      (∀ i : Fin 1, Measurable (X i)) ∧
      (∀ i : Fin 1, IdentDistrib (X i) (X 0) μ μ) ∧
      let p : ℕ := 1
      let m : ℕ := 1
      let M : ℕ := 1
      let φ : Fin p → Fin 2 → EuclideanSpace ℝ (Fin m) :=
        fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      let u : Fin 2 → EuclideanSpace ℝ (Fin m) :=
        fun z ↦ if z = 0 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
          else EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
      (popGram μ φ (X 0)).PosDef ∧
      Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) = 1 ∧
      (∀ (i : Fin 1) (ω : Ω), ‖featureMatrix φ (X i ω)‖ ^ 2 ≤ 1) ∧
      (∀ (i : Fin 1) (ω : Ω),
        ‖WithLp.toLp 2 ((featureMatrix φ (X i ω))ᵀ *ᵥ (u (X i ω)).ofLp)‖ ≤ 1) ∧
      Real.log ((p : ℝ) / δ) ≤ (M : ℝ) ∧
      bernsteinRadius 1 (Real.log ((p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) ∧
      μ.real {ω |
        ‖WithLp.toLp 2
            (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popCoeffs μ φ (X 0) u)‖ ≤
          ((1 * σ₁ + σ₂) / 1 ^ 2) * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))} < 1 - δ := by
  let μ₀ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀, Measure.count_apply_finite _ (Set.toFinite _), ENNReal.inv_mul_cancel]
  let Ω := Fin 1 → Fin 2
  let μ : Measure Ω := Measure.pi (fun _ : Fin 1 ↦ μ₀)
  let p : ℕ := 1
  let m : ℕ := 1
  let M : ℕ := 1
  let φ : Fin p → Fin 2 → EuclideanSpace ℝ (Fin m) :=
    fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let u : Fin 2 → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ if z = 0 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      else EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let X : Fin 1 → Ω → Fin 2 := fun i ω ↦ ω i
  let S : ℝ := |σ₁| + |σ₂| + 2
  have hS_ge2 : 2 ≤ S := by
    have h1 : 0 ≤ |σ₁| := abs_nonneg σ₁
    have h2 : 0 ≤ |σ₂| := abs_nonneg σ₂
    linarith
  have hS_pos : 0 < S := by linarith
  let δ : ℝ := Real.exp (-(1 / (16 * S ^ 2)))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt : δ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hX_meas : ∀ i : Fin 1, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_ind : iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX_ident : ∀ i : Fin 1, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    fin_cases i
    exact IdentDistrib.refl (hX_meas 0).aemeasurable
  have hfmat (z : Fin 2) : featureMatrix φ z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r c
    fin_cases r; fin_cases c
    simp [featureMatrix_apply, φ]
  have hgram_pt (z : Fin 2) :
      (featureMatrix φ z)ᵀ * featureMatrix φ z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hfmat z, Matrix.transpose_one, one_mul]
  have hpopGram_eq : popGram μ φ (X 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [popGram_def]
    simp_rw [hgram_pt]
    rw [integral_const, probReal_univ, one_smul]
  have hB_star : (popGram μ φ (X 0)).PosDef := by
    rw [hpopGram_eq]
    exact Matrix.PosDef.one
  have hlam_eq : Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) = 1 :=
    (Matrix.IsHermitian.minEigenvalue_congr hpopGram_eq
      (isHermitian_popGram μ φ (X 0)) Matrix.isHermitian_one).trans
      Matrix.IsHermitian.minEigenvalue_one
  have hlog_eq : Real.log ((p : ℝ) / δ) = 1 / (16 * S ^ 2) := by
    have hp1 : (p : ℝ) = 1 := by simp [p]
    rw [hp1, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_le : Real.log ((p : ℝ) / δ) ≤ (M : ℝ) := by
    rw [hlog_eq]
    have hM1 : (M : ℝ) = 1 := by simp [M]
    rw [hM1]
    have h16 : 1 ≤ 16 * S ^ 2 := by nlinarith
    exact div_le_one_of_le₀ h16 (by positivity)
  have hM_large :
      bernsteinRadius 1 (Real.log ((p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (X 0)) := by
    rw [hlam_eq, bernsteinRadius_def, hlog_eq]
    have hM1 : (M : ℝ) = 1 := by simp [M]
    rw [hM1]
    have hsqrt : Real.sqrt (4 * 1 ^ 2 * (1 / (16 * S ^ 2)) / 1) = 1 / (2 * S) := by
      have heq : 4 * 1 ^ 2 * (1 / (16 * S ^ 2)) / 1 = (1 / (2 * S)) ^ 2 := by
        field_simp [hS_pos.ne']
        ring
      rw [heq, Real.sqrt_sq (by positivity)]
    have h1 : 1 / (2 * S) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 4 * 1 * (1 / (16 * S ^ 2)) / (3 * 1) ≤ 1 / 48 := by
      have heq : 4 * 1 * (1 / (16 * S ^ 2)) / (3 * 1) = 1 / (12 * S ^ 2) := by
        field_simp [hS_pos.ne']
        ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hpopRHS_zero : popRHS μ φ (X 0) u = 0 := by
    rw [popRHS_def]
    have h0 : MeasurePreserving (X 0) μ μ₀ :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ₀) 0
    let f : Fin 2 → (Fin p → ℝ) := fun z ↦ (featureMatrix φ z)ᵀ *ᵥ (u z).ofLp
    have hmap_eq : ∫ ω, f (X 0 ω) ∂μ = ∫ z, f z ∂μ₀ := by
      rw [← h0.map_eq, MeasureTheory.integral_map (hX_meas 0).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    change ∫ ω, f (X 0 ω) ∂μ = 0
    rw [hmap_eq, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count,
      Fin.sum_univ_two]
    ext j
    fin_cases j
    simp [f, hfmat, u]
  have hpopCoeffs_zero : popCoeffs μ φ (X 0) u = 0 := by
    rw [popCoeffs_def, hpopRHS_zero, Matrix.mulVec_zero]
  have hempGram_one (ω : Ω) :
      empiricalGram φ (fun i ↦ X i ω) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [empiricalGram_eq_average_transpose_mul]
    simp_rw [hgram_pt]
    simp
  have hnorm_emp (ω : Ω) :
      ‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
            popCoeffs μ φ (X 0) u)‖ = 1 := by
    rw [hpopCoeffs_zero, sub_zero, empiricalCoeffs_def, hempGram_one, inv_one, Matrix.one_mulVec,
      empiricalRHS_eq_average_transpose_mulVec]
    simp_rw [hfmat, Matrix.transpose_one, Matrix.one_mulVec]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    obtain ⟨v, hv⟩ : ∃ v, X 0 ω = v := ⟨_, rfl⟩
    rw [hv]
    fin_cases v <;> simp [u]
  have hrhs_lt_one :
      ((1 * σ₁ + σ₂) / 1 ^ 2) * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) < 1 := by
    rw [hlog_eq]
    have hM1 : (M : ℝ) = 1 := by simp [M]
    rw [hM1, div_one]
    have hsqrt : Real.sqrt (1 / (16 * S ^ 2)) = 1 / (4 * S) := by
      have heq : 1 / (16 * S ^ 2) = (1 / (4 * S)) ^ 2 := by
        field_simp [hS_pos.ne']
        ring
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hnum : (1 * σ₁ + σ₂) / 1 ^ 2 ≤ S := by
      have h1 : σ₁ ≤ |σ₁| := le_abs_self σ₁
      have h2 : σ₂ ≤ |σ₂| := le_abs_self σ₂
      linarith
    calc ((1 * σ₁ + σ₂) / 1 ^ 2) * (1 / (4 * S))
        ≤ S * (1 / (4 * S)) := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 1 / 4 := by field_simp [hS_pos.ne']
      _ < 1 := by norm_num
  have hempty :
      {ω : Ω |
        ‖WithLp.toLp 2
            (empiricalCoeffs φ (fun i ↦ X i ω) (fun i ↦ u (X i ω)) -
              popCoeffs μ φ (X 0) u)‖ ≤
          ((1 * σ₁ + σ₂) / 1 ^ 2) * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hnorm_emp ω]
    exact hrhs_lt_one
  refine ⟨Ω, inferInstance, μ, X, δ, inferInstance, hδ_pos, hδ_lt, hX_ind, hX_meas, hX_ident,
    hB_star, hlam_eq, ?_, ?_, hlog_le, hM_large, ?_⟩
  · intro i ω
    rw [hfmat]
    exact (pow_le_pow_left₀ (norm_nonneg _) Matrix.l2_opNorm_one_le 2).trans_eq (by norm_num)
  · intro i ω
    rw [hfmat, Matrix.transpose_one, Matrix.one_mulVec]
    obtain ⟨v, hv⟩ : ∃ v, X i ω = v := ⟨_, rfl⟩
    rw [hv]
    fin_cases v <;> simp
  · rw [hempty, measureReal_empty]
    linarith

end LogPDivDeltaAndSharpness

/-! ### State–Time `IdentDistrib` End-to-End `\Cref{thm:LS_Error}` Theorems & Witness -/

section StateTimeIdentDistrib

private lemma integral_transpose_mul_featureMatrix_eq_of_identDistrib
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    {X Y : Ω → Z} (hXY : IdentDistrib X Y μ μ) :
    ∫ ω, (featureMatrix φ (X ω))ᵀ * featureMatrix φ (X ω) ∂μ =
      ∫ ω, (featureMatrix φ (Y ω))ᵀ * featureMatrix φ (Y ω) ∂μ := by
  have hg : Measurable (fun z : Z ↦ (featureMatrix φ z)ᵀ * featureMatrix φ z) := by
    have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
    change Measurable (fun (z : Z) (i : Fin p) (j : Fin p) ↦
      ∑ k : Fin m, (φ i z).ofLp k * (φ j z).ofLp k)
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
    exact ((measurable_pi_iff.mp (hofLp.measurable.comp (hφ_meas i))) k).mul
      ((measurable_pi_iff.mp (hofLp.measurable.comp (hφ_meas j))) k)
  exact (hXY.comp hg).integral_eq

private lemma integral_transpose_mulVec_eq_of_identDistrib
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : Z → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X Y : Ω → Z} (hXY : IdentDistrib X Y μ μ) :
    ∫ ω, WithLp.toLp 2 ((featureMatrix φ (X ω))ᵀ *ᵥ (u (X ω)).ofLp) ∂μ =
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (Y ω))ᵀ *ᵥ (u (Y ω)).ofLp) ∂μ := by
  have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
  have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
  have hg : Measurable (fun z : Z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)) := by
    refine htoLp.measurable.comp ?_
    rw [measurable_pi_iff]
    intro i
    refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
    exact ((measurable_pi_iff.mp (hofLp.measurable.comp (hφ_meas i))) k).mul
      ((measurable_pi_iff.mp (hofLp.measurable.comp hu_meas)) k)
  exact (hXY.comp hg).integral_eq

/-- Uniform pointwise bound on `‖φ j z‖ ≤ Mφ` implies `‖Φ(z)‖ ^ 2 ≤ p * Mφ ^ 2`. -/
theorem norm_featureMatrix_sq_le_of_pointwise_le {Z : Type*} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) {Mφ : ℝ}
    (hφ : ∀ (j : Fin p) (z : Z), ‖φ j z‖ ≤ Mφ) (z : Z) :
    ‖featureMatrix φ z‖ ^ 2 ≤ (p : ℝ) * Mφ ^ 2 := by
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (featureMatrix φ z)
  have hT_op : ‖T‖ ≤ Real.sqrt ((p : ℝ) * Mφ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun v ↦ ?_
    have hTv : T v = ∑ j : Fin p, v.ofLp j • φ j z := by
      refine PiLp.ext fun r ↦ ?_
      change (featureMatrix φ z *ᵥ v.ofLp) r = (∑ j : Fin p, v.ofLp j • φ j z).ofLp r
      have hmap : (∑ j : Fin p, v.ofLp j • φ j z).ofLp r =
          ∑ j : Fin p, v.ofLp j * (φ j z).ofLp r := by
        change (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) (∑ j : Fin p, v.ofLp j • φ j z)) r = _
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        rfl
      rw [hmap, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [featureMatrix_apply, mul_comm]
    rw [hTv]
    have htri : ‖∑ j : Fin p, v.ofLp j • φ j z‖ ≤ ∑ j : Fin p, |v.ofLp j| * ‖φ j z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p))
      (fun j ↦ |v.ofLp j|) (fun j ↦ ‖φ j z‖)
    have hv_sq : Real.sqrt (∑ j : Fin p, |v.ofLp j| ^ 2) = ‖v‖ := by
      have h1 : ∑ j : Fin p, |v.ofLp j| ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [h1, Real.sqrt_sq (norm_nonneg v)]
    have hφ_sq : Real.sqrt (∑ j : Fin p, ‖φ j z‖ ^ 2) ≤ Real.sqrt ((p : ℝ) * Mφ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin p, ‖φ j z‖ ^ 2
          ≤ ∑ _j : Fin p, Mφ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hφ j z) 2
        _ = (p : ℝ) * Mφ ^ 2 := by simp
    rw [hv_sq] at hcs
    calc ‖∑ j : Fin p, v.ofLp j • φ j z‖
        ≤ ‖v‖ * Real.sqrt (∑ j : Fin p, ‖φ j z‖ ^ 2) := htri.trans hcs
      _ ≤ ‖v‖ * Real.sqrt ((p : ℝ) * Mφ ^ 2) :=
          mul_le_mul_of_nonneg_left hφ_sq (norm_nonneg v)
      _ = Real.sqrt ((p : ℝ) * Mφ ^ 2) * ‖v‖ := mul_comm _ _
  rw [Matrix.l2_opNorm_def]
  have hsq : ‖T‖ ^ 2 ≤ (Real.sqrt ((p : ℝ) * Mφ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg T) hT_op 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- Uniform pointwise bounds `‖φ j z‖ ≤ Mφ` and `‖u z‖ ≤ Mu` imply
`‖Φ(z)ᵀ *ᵥ u(z)‖₂ ≤ Real.sqrt p * Mφ * Mu`. -/
theorem norm_transpose_mulVec_le_of_pointwise_le {Z : Type*} {p m : ℕ}
    (φ : Fin p → Z → EuclideanSpace ℝ (Fin m)) (u : Z → EuclideanSpace ℝ (Fin m))
    {Mφ Mu : ℝ} (hMφ : 0 ≤ Mφ) (hMu : 0 ≤ Mu)
    (hφ : ∀ (j : Fin p) (z : Z), ‖φ j z‖ ≤ Mφ) (hu : ∀ z : Z, ‖u z‖ ≤ Mu) (z : Z) :
    ‖WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)‖ ≤ Real.sqrt p * Mφ * Mu := by
  have hsq :
      ‖WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)‖ ^ 2 ≤
        (Real.sqrt p * Mφ * Mu) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin p,
        ‖((WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)).ofLp j)‖ ^ 2 ≤ (Mφ * Mu) ^ 2 := by
      intro j
      have hin :
          (WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)).ofLp j = ⟪φ j z, u z⟫_ℝ := by
        simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          mul_comm]
      rw [hin, Real.norm_eq_abs, sq_abs]
      have hcs : |⟪φ j z, u z⟫_ℝ| ≤ Mφ * Mu :=
        (abs_real_inner_le_norm (φ j z) (u z)).trans
          (mul_le_mul (hφ j z) (hu z) (norm_nonneg _) hMφ)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc ∑ j : Fin p,
            ‖((WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)).ofLp j)‖ ^ 2
        ≤ ∑ _j : Fin p, (Mφ * Mu) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (p : ℝ) * (Mφ * Mu) ^ 2 := by simp
      _ = (Real.sqrt p * Mφ * Mu) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle

/-- **End-to-end state–time `L²(ν)` & empirical minimizer version of `\Cref{thm:LS_Error}`
(Section 3, L297-309)**: given i.i.d. state–time samples
`X : Fin M → Ω → EuclideanSpace ℝ (Fin n) × ℝ` (`[NeZero p]`, `[NeZero M]`, `IdentDistrib`),
pushforward law `ν = Measure.map (fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2) μ`,
measurable basis functions `φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)`
with `‖φ j z‖ ≤ Mφ` (`0 < Mφ`), and measurable target `u` with `‖u z‖ ≤ Mu` (`0 < Mu`), if the
`L²(ν)` Gram matrix `B_* = gramMatrix Φ_{L²}` is positive definite, then for any `δ ∈ (0, 1)` and
`M` above the Bernstein threshold (with `C₁ = p * Mφ ^ 2` and `C₂ = √p * Mφ * Mu`), with
probability at least `1 - δ`, BOTH:
1. `c_M(ω) = empiricalCoeffs φ ...` is the unique global minimizer of `empiricalControlLSLoss`
   (`\eqref{eq:c_min}`), AND
2. `‖c_M(ω) - c⋆‖₂ ≤ ((λ_min(B_*) * σ₁ + σ₂) / λ_min(B_*) ^ 2) * √(ln(4p/δ) / M)`, where
   `c⋆ = gramCoeffs Φ_{L²} u_{L²}` is the unique global minimizer of `hilbertLSLoss Φ_{L²} u_{L²}`
   (`\eqref{eq:ls_problem}`). -/
theorem one_sub_le_probReal_stateTime_lsError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p n m M : ℕ} [NeZero p] [NeZero M]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → EuclideanSpace ℝ (Fin n) × ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M, IdentDistrib (X i) (X 0) μ μ)
    {Mφ Mu : ℝ} (hMφ : 0 < Mφ) (hMu : 0 < Mu)
    (hφ_bdd : ∀ (j : Fin p) (z : EuclideanSpace ℝ (Fin (n + 1))), ‖φ j z‖ ≤ Mφ)
    (hu_bdd : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖u z‖ ≤ Mu)
    (hφ_mem : ∀ j : Fin p,
      MemLp (φ j) 2 (Measure.map (fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2) μ))
    (hu_mem :
      MemLp u 2 (Measure.map (fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2) μ))
    (hG_pos :
      (gramMatrix (fun j : Fin p ↦ (hφ_mem j).toLp (φ j))).PosDef)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hM_log : Real.log (4 * (p : ℝ) / δ) ≤ (M : ℝ))
    (hM_large :
      let Xpack : Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2
      bernsteinRadius ((p : ℝ) * Mφ ^ 2) (Real.log (4 * (p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ Xpack)) :
    let Xpack : Fin M → Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun i ω ↦ OptimalControl.packStateTime (X i ω).1 (X i ω).2
    let Φ : Fin p → Lp (EuclideanSpace ℝ (Fin m)) 2 (Measure.map (Xpack 0) μ) :=
      fun j ↦ (hφ_mem j).toLp (φ j)
    let cStar : Fin p → ℝ := gramCoeffs Φ (hu_mem.toLp u)
    let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0))
    let C₁ : ℝ := (p : ℝ) * Mφ ^ 2
    let C₂ : ℝ := Real.sqrt p * Mφ * Mu
    let sigma1 : ℝ := (20 / 3 : ℝ) * C₂
    let sigma2 : ℝ := (20 / 3 : ℝ) * C₁ * C₂
    IsMinOn (hilbertLSLoss Φ (hu_mem.toLp u)) Set.univ cStar ∧
    1 - δ ≤
      μ.real {ω |
        let xSamp : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ (X i ω).1
        let tSamp : Fin M → ℝ := fun i ↦ (X i ω).2
        let uSamp : Fin M → EuclideanSpace ℝ (Fin m) := fun i ↦ u (Xpack i ω)
        let cHat : Fin p → ℝ := empiricalCoeffs φ (fun i ↦ Xpack i ω) uSamp
        IsMinOn (empiricalControlLSLoss φ xSamp tSamp uSamp) Set.univ cHat ∧
        ‖WithLp.toLp 2 (cHat - cStar)‖ ≤
          ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))} := by
  intro Xpack Φ cStar lam C₁ C₂ sigma1 sigma2
  have hpack_cont :
      Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ OptimalControl.packStateTime q.1 q.2) :=
    OptimalControl.continuous_packStateTime
  have hXpack_meas : ∀ i : Fin M, Measurable (Xpack i) :=
    fun i ↦ hpack_cont.measurable.comp (hX_meas i)
  have hXpack_ind : iIndepFun Xpack μ :=
    hX_ind.comp (fun _ q ↦ OptimalControl.packStateTime q.1 q.2) (fun _ ↦ hpack_cont.measurable)
  have hXpack_ident : ∀ i : Fin M, IdentDistrib (Xpack i) (Xpack 0) μ μ :=
    fun i ↦ (hX_ident i).comp hpack_cont.measurable
  have hB_star : (popGram μ φ (Xpack 0)).PosDef := by
    rw [popGram_eq_gramMatrix_lp φ (Xpack 0) (hXpack_meas 0).aemeasurable rfl hφ_mem]
    exact hG_pos
  have hcStar_eq : popCoeffs μ φ (Xpack 0) u = cStar :=
    popCoeffs_eq_gramCoeffs_lp φ (Xpack 0) u (hXpack_meas 0).aemeasurable rfl hφ_mem hu_mem
  have hcStar_min : IsMinOn (hilbertLSLoss Φ (hu_mem.toLp u)) Set.univ cStar := by
    rw [← hcStar_eq]
    exact (isMinOn_hilbertLSLoss_popCoeffs φ (Xpack 0) u (hXpack_meas 0).aemeasurable rfl
      hφ_mem hu_mem hB_star _).mpr rfl
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₁_ae : ∀ i : Fin M, ∀ᵐ ω ∂μ, ‖featureMatrix φ (Xpack i ω)‖ ^ 2 ≤ C₁ := fun i ↦
    Filter.Eventually.of_forall fun ω ↦
      norm_featureMatrix_sq_le_of_pointwise_le φ hφ_bdd (Xpack i ω)
  have hC₂_ae : ∀ i : Fin M, ∀ᵐ ω ∂μ,
      ‖WithLp.toLp 2 ((featureMatrix φ (Xpack i ω))ᵀ *ᵥ (u (Xpack i ω)).ofLp)‖ ≤ C₂ := fun i ↦
    Filter.Eventually.of_forall fun ω ↦
      norm_transpose_mulVec_le_of_pointwise_le φ u hMφ.le hMu.le hφ_bdd hu_bdd (Xpack i ω)
  have hident_gram : ∀ i : Fin M,
      ∫ ω, (featureMatrix φ (Xpack i ω))ᵀ * featureMatrix φ (Xpack i ω) ∂μ =
        popGram μ φ (Xpack 0) :=
    fun i ↦ integral_transpose_mul_featureMatrix_eq_of_identDistrib φ hφ_meas (hXpack_ident i)
  have hident_rhs : ∀ i : Fin M,
      ∫ ω, WithLp.toLp 2 ((featureMatrix φ (Xpack i ω))ᵀ *ᵥ (u (Xpack i ω)).ofLp) ∂μ =
        WithLp.toLp 2 (popRHS μ φ (Xpack 0) u) := by
    intro i
    let e : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap
    have hcomm : WithLp.toLp 2 (popRHS μ φ (Xpack 0) u) =
        ∫ ω, WithLp.toLp 2 ((featureMatrix φ (Xpack 0 ω))ᵀ *ᵥ (u (Xpack 0 ω)).ofLp) ∂μ := by
      have hint : Integrable (fun ω ↦
          (featureMatrix φ (Xpack 0 ω))ᵀ *ᵥ (u (Xpack 0 ω)).ofLp) μ := by
        have hint_euclid : Integrable (fun ω ↦
            WithLp.toLp 2 ((featureMatrix φ (Xpack 0 ω))ᵀ *ᵥ (u (Xpack 0 ω)).ofLp)) μ := by
          refine Integrable.of_bound ?_ C₂ (hC₂_ae 0)
          have hmeas_g : Measurable
              (fun z ↦ WithLp.toLp 2 ((featureMatrix φ z)ᵀ *ᵥ (u z).ofLp)) := by
            have hofLp :
                Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
              (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
            refine e.continuous.measurable.comp ?_
            rw [measurable_pi_iff]
            intro j
            refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
            exact ((measurable_pi_iff.mp (hofLp.measurable.comp (hφ_meas j))) k).mul
              ((measurable_pi_iff.mp (hofLp.measurable.comp hu_meas)) k)
          exact (hmeas_g.comp (hXpack_meas 0)).aestronglyMeasurable
        exact ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap).integrable_comp
          hint_euclid
      exact (e.integral_comp_comm hint).symm
    rw [hcomm]
    exact integral_transpose_mulVec_eq_of_identDistrib φ hφ_meas u hu_meas (hXpack_ident i)
  refine ⟨hcStar_min, ?_⟩
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have hlogB_pos : 0 < Real.log (4 * (p : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by nlinarith))
  have hlogR_pos : 0 < Real.log (2 * ((p : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by nlinarith))
  set epsB : ℝ := bernsteinRadius C₁ (Real.log (4 * (p : ℝ) / δ)) M
  set epsR : ℝ := bernsteinRadius C₂ (Real.log (2 * ((p : ℝ) + 1) / δ)) M
  let A : Set Ω := {ω | ‖empiricalGram φ (fun i ↦ Xpack i ω) - popGram μ φ (Xpack 0)‖ ≤ epsB}
  let B : Set Ω :=
    {ω |
      ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) -
        popRHS μ φ (Xpack 0) u)‖ ≤ epsR}
  have hA_prob : 1 - δ / 2 ≤ μ.real A := by
    have hraw := one_sub_le_probReal_opNorm_empiricalGram_sub_le φ hφ_meas hXpack_ind hXpack_meas
      hident_gram hC₁_pos hC₁_ae (δ := δ / 2) (by positivity) (by linarith)
    have hdiv : 2 * (p : ℝ) / (δ / 2) = 4 * (p : ℝ) / δ := by ring
    simpa only [A, epsB, hdiv] using hraw
  have hB_prob : 1 - δ / 2 ≤ μ.real B := by
    have hraw := one_sub_le_probReal_norm_empiricalRHS_sub_le φ hφ_meas u hu_meas hXpack_ind
      hXpack_meas hident_rhs hC₂_pos hC₂_ae (δ := δ / 2) (by positivity) (by linarith)
    have hdiv : ((p : ℝ) + 1) / (δ / 2) = 2 * ((p : ℝ) + 1) / δ := by ring
    simpa only [B, epsR, hdiv] using hraw
  have hA_meas : MeasurableSet A := by
    have hB_meas : Measurable (fun ω : Ω ↦ empiricalGram φ (fun k ↦ Xpack k ω)) := by
      change Measurable (fun (ω : Ω) (r : Fin p) (c : Fin p) ↦
        (empiricalGram φ (fun k ↦ Xpack k ω)) r c)
      rw [measurable_pi_iff]
      intro r
      rw [measurable_pi_iff]
      intro c
      simp only [empiricalGram_eq_average_transpose_mul, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
      have hkr : Measurable (fun ω : Ω ↦ (φ r (Xpack k ω)).ofLp) :=
        hofLp.measurable.comp ((hφ_meas r).comp (hXpack_meas k))
      have hkc : Measurable (fun ω : Ω ↦ (φ c (Xpack k ω)).ofLp) :=
        hofLp.measurable.comp ((hφ_meas c).comp (hXpack_meas k))
      simp only [Matrix.mul_apply, Matrix.transpose_apply, featureMatrix_apply]
      refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
      exact ((measurable_pi_iff.mp hkr) s).mul ((measurable_pi_iff.mp hkc) s)
    exact measurableSet_le (hB_meas.sub measurable_const).norm measurable_const
  have hB_meas : MeasurableSet B := by
    have hr_meas :
        Measurable (fun ω : Ω ↦
          empiricalRHS φ (fun k ↦ Xpack k ω) (fun k ↦ u (Xpack k ω))) := by
      rw [measurable_pi_iff]
      intro r
      simp only [empiricalRHS_eq_average_transpose_mulVec, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
      have hkr : Measurable (fun ω : Ω ↦ (φ r (Xpack k ω)).ofLp) :=
        hofLp.measurable.comp ((hφ_meas r).comp (hXpack_meas k))
      have hku : Measurable (fun ω : Ω ↦ (u (Xpack k ω)).ofLp) :=
        hofLp.measurable.comp (hu_meas.comp (hXpack_meas k))
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, featureMatrix_apply]
      refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
      exact ((measurable_pi_iff.mp hkr) s).mul ((measurable_pi_iff.mp hku) s)
    have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
    exact measurableSet_le
      (htoLp.measurable.comp (hr_meas.sub measurable_const)).norm measurable_const
  have hAB_prob : 1 - δ ≤ μ.real (A ∩ B) := by
    have hcompl : μ.real (A ∩ B)ᶜ ≤ δ := by
      rw [Set.compl_inter]
      refine (measureReal_union_le Aᶜ Bᶜ).trans ?_
      rw [measureReal_compl hA_meas, measureReal_compl hB_meas, probReal_univ]
      linarith
    rw [measureReal_compl (hA_meas.inter hB_meas), probReal_univ] at hcompl
    linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlogR_le : Real.log (2 * ((p : ℝ) + 1) / δ) ≤ Real.log (4 * (p : ℝ) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
  have hrad_le : ∀ {C L : ℝ}, 0 ≤ C → 0 ≤ L → L ≤ (M : ℝ) →
      bernsteinRadius C L M ≤ ((10 / 3 : ℝ) * C) * Real.sqrt (L / (M : ℝ)) := by
    intro C L hC hL hLM
    set q : ℝ := L / (M : ℝ)
    have hq_nn : 0 ≤ q := div_nonneg hL hM_pos.le
    have hq_le_sqrt : q ≤ Real.sqrt q := by
      calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq_nn).symm
        _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by nlinarith [(div_le_one hM_pos).mpr hLM])
    have hsqrt1 : Real.sqrt (4 * C ^ 2 * q) = 2 * C * Real.sqrt q := by
      rw [show 4 * C ^ 2 * q = (2 * C) ^ 2 * q by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [bernsteinRadius_def, show 4 * C ^ 2 * L / (M : ℝ) = 4 * C ^ 2 * q by simp only [q]; ring,
      show 4 * C * L / (3 * (M : ℝ)) = (4 / 3 : ℝ) * C * q by simp only [q]; ring, hsqrt1]
    linarith [mul_le_mul_of_nonneg_left hq_le_sqrt (by positivity : 0 ≤ (4 / 3 : ℝ) * C)]
  have hepsB_sqrt : epsB ≤ ((10 / 3 : ℝ) * C₁) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) :=
    hrad_le hC₁_pos.le hlogB_pos.le hM_log
  have hepsR_sqrt : epsR ≤ ((10 / 3 : ℝ) * C₂) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) :=
    (hrad_le hC₂_pos.le hlogR_pos.le (hlogR_le.trans hM_log)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlogR_le hM_pos.le))
        (by positivity))
  have hr_star : ‖WithLp.toLp 2 (popRHS μ φ (Xpack 0) u)‖ ≤ C₂ :=
    norm_popRHS_le φ (Xpack 0) u
      (by
        have hofLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap :=
          (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap.continuous
        have htoLp :
            Continuous (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap :=
          (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearMap.continuous
        refine (htoLp.measurable.comp ?_).aemeasurable
        rw [measurable_pi_iff]
        intro j
        refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ ↦ ?_
        have hφk : Measurable (fun ω ↦ (φ j (Xpack 0 ω)).ofLp k) :=
          (measurable_pi_iff.mp (hofLp.measurable.comp ((hφ_meas j).comp (hXpack_meas 0)))) k
        have huk : Measurable (fun ω ↦ (u (Xpack 0 ω)).ofLp k) :=
          (measurable_pi_iff.mp (hofLp.measurable.comp (hu_meas.comp (hXpack_meas 0)))) k
        exact hφk.mul huk)
      (hC₂_ae 0)
  have hlam_pos : 0 < lam := hB_star.minEigenvalue_pos
  refine hAB_prob.trans (measureReal_mono fun ω ⟨hωA, hωB⟩ ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hωA hωB ⊢
  have hclose : ‖empiricalGram φ (fun i ↦ Xpack i ω) - popGram μ φ (Xpack 0)‖ ≤
      (1 / 2 : ℝ) * lam := hωA.trans hM_large
  have hmin := (isMinOn_empiricalControlLSLoss_empiricalCoeffs_of_close (NeZero.pos M) μ φ
    (Xpack 0) (fun i ↦ (X i ω).1) (fun i ↦ (X i ω).2) (fun i ↦ u (Xpack i ω)) hB_star
    hclose).2
  have hdet := (norm_empiricalCoeffs_sub_popCoeffs_le μ φ (Xpack 0) u
    (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) hB_star hr_star hclose).2.2.2
  have hc_eq :
      empiricalCoeffs φ (fun i ↦ OptimalControl.packStateTime (X i ω).1 (X i ω).2)
          (fun i ↦ u (Xpack i ω)) - cStar =
        empiricalCoeffs φ (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) -
          popCoeffs μ φ (Xpack 0) u := by
    rw [hcStar_eq]
  refine ⟨hmin, ?_⟩
  rw [hc_eq]
  calc ‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) -
            popCoeffs μ φ (Xpack 0) u)‖
      ≤ (2 / lam) *
          ‖WithLp.toLp 2 (empiricalRHS φ (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) -
            popRHS μ φ (Xpack 0) u)‖ +
          (2 * C₂ / lam ^ 2) *
            ‖empiricalGram φ (fun i ↦ Xpack i ω) - popGram μ φ (Xpack 0)‖ := hdet
    _ ≤ (2 / lam) * epsR + (2 * C₂ / lam ^ 2) * epsB :=
        add_le_add (mul_le_mul_of_nonneg_left hωB (by positivity))
          (mul_le_mul_of_nonneg_left hωA (by positivity))
    _ ≤ (2 / lam) * (((10 / 3 : ℝ) * C₂) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))) +
          (2 * C₂ / lam ^ 2) *
            (((10 / 3 : ℝ) * C₁) * Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hepsR_sqrt (by positivity))
          (mul_le_mul_of_nonneg_left hepsB_sqrt (by positivity))
    _ = ((lam * sigma1 + sigma2) / lam ^ 2) *
          Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) := by
        simp only [sigma1, sigma2]
        field_simp [hlam_pos.ne']
        ring

/-- **Exact `√(ln(p/δ) / M)` state–time `L²(ν)` & empirical minimizer version of
`\Cref{thm:LS_Error}` for `p ≥ 2` (Section 3, L297-309)**. -/
theorem one_sub_le_probReal_stateTime_lsError_log_p {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p n m M : ℕ} (hp2 : 2 ≤ p) [NeZero M]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (hφ_meas : ∀ j : Fin p, Measurable (φ j))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)) (hu_meas : Measurable u)
    {X : Fin M → Ω → EuclideanSpace ℝ (Fin n) × ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i : Fin M, Measurable (X i))
    (hX_ident : ∀ i : Fin M, IdentDistrib (X i) (X 0) μ μ)
    {Mφ Mu : ℝ} (hMφ : 0 < Mφ) (hMu : 0 < Mu)
    (hφ_bdd : ∀ (j : Fin p) (z : EuclideanSpace ℝ (Fin (n + 1))), ‖φ j z‖ ≤ Mφ)
    (hu_bdd : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖u z‖ ≤ Mu)
    (hφ_mem : ∀ j : Fin p,
      MemLp (φ j) 2 (Measure.map (fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2) μ))
    (hu_mem :
      MemLp u 2 (Measure.map (fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2) μ))
    (hG_pos :
      (gramMatrix (fun j : Fin p ↦ (hφ_mem j).toLp (φ j))).PosDef)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hM_log : 3 * Real.log ((p : ℝ) / δ) ≤ (M : ℝ))
    (hM_large :
      let Xpack : Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun ω ↦ OptimalControl.packStateTime (X 0 ω).1 (X 0 ω).2
      have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
      bernsteinRadius ((p : ℝ) * Mφ ^ 2) (3 * Real.log ((p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ Xpack)) :
    let Xpack : Fin M → Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun i ω ↦ OptimalControl.packStateTime (X i ω).1 (X i ω).2
    let Φ : Fin p → Lp (EuclideanSpace ℝ (Fin m)) 2 (Measure.map (Xpack 0) μ) :=
      fun j ↦ (hφ_mem j).toLp (φ j)
    let cStar : Fin p → ℝ := gramCoeffs Φ (hu_mem.toLp u)
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
    let lam := Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0))
    let C₁ : ℝ := (p : ℝ) * Mφ ^ 2
    let C₂ : ℝ := Real.sqrt p * Mφ * Mu
    let sigma1 : ℝ := (20 * Real.sqrt 3 / 3 : ℝ) * C₂
    let sigma2 : ℝ := (20 * Real.sqrt 3 / 3 : ℝ) * C₁ * C₂
    IsMinOn (hilbertLSLoss Φ (hu_mem.toLp u)) Set.univ cStar ∧
    1 - δ ≤
      μ.real {ω |
        let xSamp : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ (X i ω).1
        let tSamp : Fin M → ℝ := fun i ↦ (X i ω).2
        let uSamp : Fin M → EuclideanSpace ℝ (Fin m) := fun i ↦ u (Xpack i ω)
        let cHat : Fin p → ℝ := empiricalCoeffs φ (fun i ↦ Xpack i ω) uSamp
        IsMinOn (empiricalControlLSLoss φ xSamp tSamp uSamp) Set.univ cHat ∧
        ‖WithLp.toLp 2 (cHat - cStar)‖ ≤
          ((lam * sigma1 + sigma2) / lam ^ 2) *
            Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))} := by
  intro Xpack Φ cStar _ lam C₁ C₂ sigma1 sigma2
  have : NeZero p := ⟨by omega⟩
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h2_le_div : (2 : ℝ) ≤ (p : ℝ) / δ := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  have hlog2_le : Real.log 2 ≤ Real.log ((p : ℝ) / δ) :=
    Real.log_le_log (by norm_num) h2_le_div
  have hlog4 : Real.log (4 * (p : ℝ) / δ) = 2 * Real.log 2 + Real.log ((p : ℝ) / δ) := by
    rw [show 4 * (p : ℝ) / δ = (2 * 2) * ((p : ℝ) / δ) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog_le : Real.log (4 * (p : ℝ) / δ) ≤ 3 * Real.log ((p : ℝ) / δ) := by linarith
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    positivity
  have hM_large' :
      bernsteinRadius ((p : ℝ) * Mφ ^ 2) (Real.log (4 * (p : ℝ) / δ)) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0)) :=
    (bernsteinRadius_mono_log (by positivity) hlog_le M).trans hM_large
  obtain ⟨hcStar_min, hprob⟩ := one_sub_le_probReal_stateTime_lsError φ hφ_meas u hu_meas
    hX_ind hX_meas hX_ident hMφ hMu hφ_bdd hu_bdd hφ_mem hu_mem hG_pos hδ_pos hδ_lt
    (hlog_le.trans hM_log) hM_large'
  refine ⟨hcStar_min, hprob.trans (measureReal_mono fun ω ⟨hmin, hnorm⟩ ↦ ⟨hmin, ?_⟩)⟩
  have hsqrt_le :
      Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) ≤
        Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) := by
    calc Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ))
        ≤ Real.sqrt (3 * (Real.log ((p : ℝ) / δ) / (M : ℝ))) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hlog_le hM_pos.le
      _ = Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
  have hXpack_meas : Measurable (Xpack 0) :=
    OptimalControl.continuous_packStateTime.measurable.comp (hX_meas 0)
  have hB_star : (popGram μ φ (Xpack 0)).PosDef := by
    rw [popGram_eq_gramMatrix_lp φ (Xpack 0) hXpack_meas.aemeasurable rfl hφ_mem]
    exact hG_pos
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    exact hB_star.minEigenvalue_pos
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    positivity
  have hcoef_nonneg : 0 ≤ (lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2 := by
    positivity
  dsimp only [lam]
  calc ‖WithLp.toLp 2
          (empiricalCoeffs φ (fun i ↦ Xpack i ω) (fun i ↦ u (Xpack i ω)) - cStar)‖
      ≤ ((lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2) *
          Real.sqrt (Real.log (4 * (p : ℝ) / δ) / (M : ℝ)) := hnorm
    _ ≤ ((lam * ((20 / 3 : ℝ) * C₂) + (20 / 3 : ℝ) * C₁ * C₂) / lam ^ 2) *
          (Real.sqrt 3 * Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hcoef_nonneg
    _ = ((lam * sigma1 + sigma2) / lam ^ 2) *
          Real.sqrt (Real.log ((p : ℝ) / δ) / (M : ℝ)) := by
        simp only [sigma1, sigma2]
        ring

/-- **Non-vacuity witness for the state–time `L²(ν)` & empirical minimizer theorem**:
on `n = 1`, `p = 2`, `m = 2`, `M = 400`, with i.i.d. state–time samples on
`EuclideanSpace ℝ (Fin 1) × ℝ`, orthonormal basis `φ_j(z) = e_j`, target `u(z) = e_0`,
`Mφ = Mu = 1`, and `δ = 1 / 2`, every hypothesis of `one_sub_le_probReal_stateTime_lsError` and
`one_sub_le_probReal_stateTime_lsError_log_p` holds jointly. -/
theorem exists_nontrivial_stateTime_lsError_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : Fin 400 → Ω → EuclideanSpace ℝ (Fin 1) × ℝ),
      IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ i : Fin 400, Measurable (X i)) ∧
      (∀ i : Fin 400, IdentDistrib (X i) (X 0) μ μ) ∧
      let p : ℕ := 2
      let m : ℕ := 2
      let M : ℕ := 400
      let φ : Fin p → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
        fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
      let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
        fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      let Xpack : Fin M → Ω → EuclideanSpace ℝ (Fin 2) :=
        fun i ω ↦ OptimalControl.packStateTime (X i ω).1 (X i ω).2
      ∃ hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 (Measure.map (Xpack 0) μ),
        MemLp u 2 (Measure.map (Xpack 0) μ) ∧
        (gramMatrix (fun j : Fin p ↦ (hφ_mem j).toLp (φ j))).PosDef ∧
        3 * Real.log ((p : ℝ) / (1 / 2 : ℝ)) ≤ (M : ℝ) ∧
        bernsteinRadius ((p : ℝ) * (1 : ℝ) ^ 2) (3 * Real.log ((p : ℝ) / (1 / 2 : ℝ))) M ≤
          (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0)) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun b ↦ (EuclideanSpace.single (0 : Fin 1) (if b = 0 then (0 : ℝ) else 1), (0 : ℝ))
  have hf_meas : Measurable f := measurable_of_finite f
  let μb : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμb : IsProbabilityMeasure μb := by
    refine ⟨?_⟩
    simp [μb, Measure.count_apply_finite _ (Set.toFinite _), ENNReal.inv_mul_cancel]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.map f μb
  have hμ₀ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr hμb
  let Ω := Fin 400 → EuclideanSpace ℝ (Fin 1) × ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 400 ↦ μ₀)
  let X : Fin 400 → Ω → EuclideanSpace ℝ (Fin 1) × ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i : Fin 400, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_ind : iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX_ident : ∀ i : Fin 400, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 400 ↦ μ₀) i).map_eq.trans
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 400 ↦ μ₀) 0).map_eq.symm⟩
  let p : ℕ := 2
  let m : ℕ := 2
  let M : ℕ := 400
  let φ : Fin p → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
    fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let Xpack : Fin M → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ OptimalControl.packStateTime (X i ω).1 (X i ω).2
  have hXpack0_meas : Measurable (Xpack 0) :=
    OptimalControl.continuous_packStateTime.measurable.comp (hX_meas 0)
  have hν_prob : IsProbabilityMeasure (Measure.map (Xpack 0) μ) :=
    (Measure.isProbabilityMeasure_map_iff hXpack0_meas.aemeasurable).mpr inferInstance
  have hφ_mem : ∀ j : Fin p, MemLp (φ j) 2 (Measure.map (Xpack 0) μ) := fun j ↦
    MemLp.of_bound measurable_const.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by simp [φ])
  have hu_mem : MemLp u 2 (Measure.map (Xpack 0) μ) :=
    MemLp.of_bound measurable_const.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by simp [u])
  have hfmat (z : EuclideanSpace ℝ (Fin 2)) :
      featureMatrix φ z = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c
    simp only [featureMatrix_apply, φ, Matrix.one_apply]
    fin_cases r <;> fin_cases c <;> simp
  have hgram_pt (z : EuclideanSpace ℝ (Fin 2)) :
      (featureMatrix φ z)ᵀ * featureMatrix φ z = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hfmat z, Matrix.transpose_one, one_mul]
  have hpopGram_eq : popGram μ φ (Xpack 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [popGram_def]
    simp_rw [hgram_pt]
    rw [integral_const, probReal_univ, one_smul]
  have hG_pos : (gramMatrix (fun j : Fin p ↦ (hφ_mem j).toLp (φ j))).PosDef := by
    rw [← popGram_eq_gramMatrix_lp φ (Xpack 0) hXpack0_meas.aemeasurable rfl hφ_mem,
      hpopGram_eq]
    exact Matrix.PosDef.one
  have hlam_eq : Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0)) = 1 :=
    (Matrix.IsHermitian.minEigenvalue_congr hpopGram_eq
      (isHermitian_popGram μ φ (Xpack 0)) Matrix.isHermitian_one).trans
      Matrix.IsHermitian.minEigenvalue_one
  have hlog_lt : 3 * Real.log ((p : ℝ) / (1 / 2 : ℝ)) < 5 := by
    have h4 : (p : ℝ) / (1 / 2 : ℝ) = 4 := by simp [p]; norm_num
    rw [h4, ← Real.log_rpow (by norm_num)]
    have hpow : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
    rw [hpow, Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      exact hsum
    have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he_sq : (64 / 9 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    have he_fourth : (4096 / 81 : ℝ) ≤ (Real.exp 1) ^ 4 := by
      have hsq2 : ((Real.exp 1) ^ 2) ^ 2 = (Real.exp 1) ^ 4 := by ring
      nlinarith
    have he_fifth : (32768 / 243 : ℝ) ≤ (Real.exp 1) ^ 5 := by
      have h5 : (Real.exp 1) ^ 4 * Real.exp 1 = (Real.exp 1) ^ 5 := by ring
      nlinarith
    linarith
  have hlog_pos : 0 < 3 * Real.log ((p : ℝ) / (1 / 2 : ℝ)) := by
    have : 0 < Real.log ((p : ℝ) / (1 / 2 : ℝ)) := Real.log_pos (by simp [p]; norm_num)
    linarith
  have hM_log : 3 * Real.log ((p : ℝ) / (1 / 2 : ℝ)) ≤ (M : ℝ) := by
    simp only [M, Nat.cast_ofNat]
    linarith
  have hM_large :
      bernsteinRadius ((p : ℝ) * (1 : ℝ) ^ 2) (3 * Real.log ((p : ℝ) / (1 / 2 : ℝ))) M ≤
        (1 / 2 : ℝ) * Matrix.IsHermitian.minEigenvalue (isHermitian_popGram μ φ (Xpack 0)) := by
    rw [hlam_eq, bernsteinRadius_def]
    have hp2 : ((p : ℝ) * (1 : ℝ) ^ 2) = 2 := by simp [p]
    rw [hp2]
    have hsqrt_lt :
        Real.sqrt (4 * 2 ^ 2 * (3 * Real.log ((p : ℝ) / (1 / 2 : ℝ))) / (M : ℝ)) <
          (9 / 20 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      simp only [M, Nat.cast_ofNat]
      linarith
    have hlin_lt :
        4 * 2 * (3 * Real.log ((p : ℝ) / (1 / 2 : ℝ))) / (3 * (M : ℝ)) < (1 / 20 : ℝ) := by
      simp only [M, Nat.cast_ofNat]
      linarith
    linarith
  exact ⟨Ω, inferInstance, μ, X, inferInstance, hX_ind, hX_meas, hX_ident,
    hφ_mem, hu_mem, hG_pos, hM_log, hM_large⟩

end StateTimeIdentDistrib

end FunctionEncoder

end Papers.arxiv_2509_18404
