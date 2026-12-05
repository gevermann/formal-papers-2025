module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.CoarseLeverageScores
public import Papers.arxiv_2501_01801.Strassen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries for Algorithm 2 (`alg:approx-quadratic`) and Algorithm 3 (`alg:john-ellipsoid`)

This module provides reusable matrix, topological-measurability, product-measure, and operation-
counting preliminaries for `ApproxQuadratic.lean` and `LazyJohnEllipsoid.lean`:

1. `approx_quadratic_unweighted_init_counterexample`: Case-1 counterexample showing that omitting
   the initial weight factor `w̃^(0)_i` in `alg:approx-quadratic` (`main.tex:462,464,551`) fails for
   every `ε ∈ (0, 1)`.
2. `posDef_weightedGram_of_nonzero` and `leverageScore_weighted_le_sq_mul_nonneg`: full-column-rank
   weighted Gram positive definiteness and leverage-score distortion bounds permitting zero rows.
3. `restrictPrefix`, `map_restrictPrefix_pi`, and `prob_pi_coord_ge`: prefix marginalization and
   single-coordinate Tonelli lower bounds on i.i.d. product probability spaces.
4. `measurableSet_isApproxLoewner_joint`, `measurableSet_posDef`, and
   `measurable_sampled_weightedGram`: Borel measurability of spectral approximation, positive
   definiteness, and row-sampled weighted Gram matrices.
5. `approxQuad_step_ops_combine` and `approx_quadratic_d3_le_omega_succ`: arithmetic operation
   combination bounds for Algorithm 2.
-/

open scoped Matrix MatrixOrder Topology
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_01801

public section

/-! ### Section 1: Case-1 counterexample for unweighted initial weights in Algorithm 2 -/

/-- Case-1 counterexample to omitting the initial weight factor `w̃^(0)_i` in `alg:approx-quadratic`
(`main.tex:462,464,551`): on `A = ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ` with uniform initial
weights `w0 = fun _ ↦ 1 / 2 = d / n`, `Q̃^(0) = Aᵀ W̃^(0) A = !![1]`, so
`a_iᵀ (Q̃^(0))⁻¹ a_i = 1`, whereas the true leverage score of `√W̃^(0) A` is `1 / 2`. Hence the
unweighted product `∏_{t'=1}^1 a_iᵀ (Q̃^(t'-1))⁻¹ a_i = 1` violates
`IsApproxScalar ε · (τ_i(√W̃^(0) A))` for every `ε ∈ (0, 1)`. -/
theorem approx_quadratic_unweighted_init_counterexample {ε : ℝ} (hε1 : ε < 1) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 1
    let w0 : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    let Q0 : Matrix (Fin 1) (Fin 1) ℝ := weightedGram A w0
    Q0.PosDef ∧
    (∀ i : Fin 2, A i ⬝ᵥ (Q0⁻¹ *ᵥ A i) = 1) ∧
    (∀ i : Fin 2, leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w0 j)) * A) i = 1 / 2) ∧
    (∀ i : Fin 2, ¬ IsApproxScalar ε (A i ⬝ᵥ (Q0⁻¹ *ᵥ A i))
      (leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w0 j)) * A) i)) := by
  intro A w0 Q0
  have hQ0_eq : Q0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r c
    fin_cases r; fin_cases c
    have hq := quadForm_weightedGram A w0 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hq1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (Q0 *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) = Q0 0 0 := by
      simp [dotProduct, Matrix.mulVec]
    have hsum : ∑ i : Fin 2, w0 i * (A i ⬝ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) ^ 2 = 1 := by
      simp only [Fin.sum_univ_two, w0, A, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, mul_one, one_pow]
      norm_num
    change Q0 0 0 = 1
    linarith [hq, hq1, hsum]
  have hQ0_pd : Q0.PosDef := by rw [hQ0_eq]; exact Matrix.PosDef.one
  have hquad : ∀ i : Fin 2, A i ⬝ᵥ (Q0⁻¹ *ᵥ A i) = 1 := fun i ↦ by
    rw [hQ0_eq, inv_one]
    simp [A, dotProduct, Matrix.mulVec]
  have htau : ∀ i : Fin 2,
      leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w0 j)) * A) i = 1 / 2 := fun i ↦ by
    rw [leverageScore_weighted A (fun _ ↦ by norm_num : ∀ j, 0 ≤ w0 j) i,
      Matrix.covariancePseudoInverse_of_posDef hQ0_pd, hquad i]
    norm_num [w0]
  refine ⟨hQ0_pd, hquad, htau, fun i h ↦ ?_⟩
  rw [hquad i, htau i, isApproxScalar_iff] at h
  linarith

/-! ### Section 2: Matrix and weighted leverage-score helpers -/

/-- `weightedGram A w` is positive definite whenever `(Aᵀ * A).PosDef`, `w ≥ 0`, and `w i > 0`
on every nonzero row `A i ≠ 0`. -/
theorem posDef_weightedGram_of_nonzero {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {w : Fin n → ℝ} (hnn : ∀ i, 0 ≤ w i)
    (hpos : ∀ i, A i ≠ 0 → 0 < w i) :
    (weightedGram A w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [weightedGram_eq_sqrt_transpose_mul A hnn]
    exact (posSemidef_transpose_mul_self _).isHermitian
  · rw [show star x = x from rfl, quadForm_weightedGram]
    have hAx_pos : 0 < x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
    have hAx_sum : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : Fin n, (A i ⬝ᵥ x) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, Matrix.mulVec, sq]
    rw [hAx_sum] at hAx_pos
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < (A i ⬝ᵥ x) ^ 2 := by
      by_contra h
      push Not at h
      have hle : ∑ i : Fin n, (A i ⬝ᵥ x) ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ h i hi
      linarith
    have hAi₀ : A i₀ ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct, zero_pow (by norm_num : 2 ≠ 0)] at hi₀
      exact lt_irrefl 0 hi₀
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hnn i) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos i₀ hAi₀) hi₀⟩

/-- Nonnegative-weight generalization of `leverageScore_weighted_le_sq_mul` permitting zero rows
of `A`. -/
theorem leverageScore_weighted_le_sq_mul_nonneg {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {u v : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i)
    (hupos : ∀ i, A i ≠ 0 → 0 < u i) (hvpos : ∀ i, A i ≠ 0 → 0 < v i)
    {c : ℝ} (hc : 1 ≤ c) (hlo : ∀ i, c⁻¹ * v i ≤ u i) (hhi : ∀ i, u i ≤ c * v i)
    (i : Fin n) :
    leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * A) i ≤
      c ^ 2 * leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (u j)) * A) i := by
  have hcpos : 0 < c := by linarith
  have hQv : (weightedGram A v).PosDef := posDef_weightedGram_of_nonzero hA hv0 hvpos
  have hQu : (weightedGram A u).PosDef := posDef_weightedGram_of_nonzero hA hu0 hupos
  rw [leverageScore_weighted A hv0 i, leverageScore_weighted A hu0 i,
    Matrix.covariancePseudoInverse_of_posDef hQv, Matrix.covariancePseudoInverse_of_posDef hQu]
  have hgram_le : weightedGram A u ≤ c • weightedGram A v := by
    rw [← weightedGram_smul]
    exact weightedGram_mono A hhi
  have hinv_le : c⁻¹ • (weightedGram A v)⁻¹ ≤ (weightedGram A u)⁻¹ := by
    have h1 := inv_le_inv_of_posDef_le hQu (hQv.smul hcpos) hgram_le
    rwa [inv_smul_of_posDef hcpos.ne' hQv] at h1
  have hquad_le : c⁻¹ * (A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i)) ≤
      A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i) := by
    have hq := (matrix_le_iff_quadForm (hQv.inv.smul (inv_pos.mpr hcpos)).isHermitian
      hQu.inv.isHermitian).mp hinv_le (A i)
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hq
  have hquad_v_le : A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i) ≤
      c * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i)) := by
    have := mul_le_mul_of_nonneg_left hquad_le hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
  have hvi_le : v i ≤ c * u i := by
    have := mul_le_mul_of_nonneg_left (hlo i) hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
  have hquad_nn : 0 ≤ A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i) := by
    simpa using hQv.inv.posSemidef.dotProduct_mulVec_nonneg (A i)
  calc v i * (A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i))
      ≤ (c * u i) * (c * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i))) :=
        mul_le_mul hvi_le hquad_v_le hquad_nn (mul_nonneg hcpos.le (hu0 i))
    _ = c ^ 2 * (u i * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i))) := by ring

/-! ### Section 3: Product-measure prefix marginalization and single-coordinate Tonelli -/

/-- Prefix restriction map from `Fin T → Ω` to `Fin s → Ω` for `s ≤ T`. -/
def restrictPrefix {Ω : Type*} {T : ℕ} (s : ℕ) (hs : s ≤ T) (ω : Fin T → Ω) : Fin s → Ω :=
  fun j ↦ ω ⟨j.val, by omega⟩

theorem restrictPrefix_apply {Ω : Type*} {T : ℕ} (s : ℕ) (hs : s ≤ T) (ω : Fin T → Ω)
    (j : Fin s) : restrictPrefix s hs ω j = ω ⟨j.val, by omega⟩ := by rfl

theorem measurable_restrictPrefix {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (s : ℕ) (hs : s ≤ T) :
    Measurable (restrictPrefix (Ω := Ω) s hs) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.val, by omega⟩ : Fin T)

/-- Pushing forward an i.i.d. product measure on `Fin T → Ω` along `restrictPrefix s hs` yields the
i.i.d. product measure on `Fin s → Ω`. -/
theorem map_restrictPrefix_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} (s : ℕ) (hs : s ≤ T) :
    (Measure.pi fun _ : Fin T ↦ P).map (restrictPrefix s hs) = Measure.pi fun _ : Fin s ↦ P := by
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply (measurable_restrictPrefix s hs) (MeasurableSet.univ_pi hS)]
  by_cases hs0 : s = 0
  · subst hs0
    have hpre : restrictPrefix 0 hs ⁻¹' (Set.univ.pi S) = Set.univ := by
      ext ω; simp
    rw [hpre, measure_univ]
    simp
  let S' : Fin T → Set Ω := fun j ↦ if h : j.val < s then S ⟨j.val, h⟩ else Set.univ
  have hpre : restrictPrefix s hs ⁻¹' (Set.univ.pi S) = Set.univ.pi S' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, restrictPrefix, S']
    constructor
    · intro h j
      split_ifs with hj
      · exact h ⟨j.val, hj⟩
      · trivial
    · intro h j
      have hj := h ⟨j.val, by omega⟩
      simp only [j.isLt, ↓reduceDIte] at hj
      exact hj
  rw [hpre, Measure.pi_pi]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T ↦ j.val < s)
    (fun j ↦ P (S' j))).symm
  rw [hsplit]
  have hge1 : ∏ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬ j.val < s), P (S' j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : ¬ j.val < s := (Finset.mem_filter.mp hj).2
    simp [S', hnot]
  rw [hge1, mul_one]
  refine Finset.prod_nbij' (fun j : Fin T ↦ (⟨min j.val (s - 1), by omega⟩ : Fin s))
    (fun j : Fin s ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j hj
    have hlt : j.val < s := (Finset.mem_filter.mp hj).2
    ext; dsimp only; omega
  · intro j _
    ext; dsimp only; omega
  · intro j hj
    have hlt : j.val < s := (Finset.mem_filter.mp hj).2
    simp only [S', hlt, ↓reduceDIte]
    congr 2; ext; dsimp only; omega

/-- Single-coordinate Tonelli lower bound on an i.i.d. product probability space: if for every
ambient `ω : Fin T → Ω` the coordinate-`t` fiber `{x | Function.update ω t x ∈ E}` has measure at
least `1 - q`, then `E` has measure at least `1 - q`. -/
theorem prob_pi_coord_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (t : Fin T) {E : Set (Fin T → Ω)} (hEm : MeasurableSet E) {q : ℝ} (hq : 0 ≤ q)
    (hslice : ∀ ω : Fin T → Ω, 1 - q ≤ P.real {x : Ω | Function.update ω t x ∈ E}) :
    1 - q ≤ (Measure.pi fun _ : Fin T ↦ P).real E := by
  classical
  let Rest := {j : Fin T // j ≠ t} → Ω
  let μ_rest : Measure Rest := Measure.pi fun _ : {j : Fin T // j ≠ t} ↦ P
  have : IsProbabilityMeasure μ_rest := Measure.pi.instIsProbabilityMeasure _
  let e_eq : (Fin T → Ω) ≃ Rest × Ω :=
    { toFun := fun ω ↦ (fun j ↦ ω j.1, ω t)
      invFun := fun p j ↦ if h : j = t then p.2 else p.1 ⟨j, h⟩
      left_inv := fun ω ↦ by
        ext j; by_cases h : j = t
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨r, x⟩ ↦ by
        ext
        · rename_i j; simp [j.2]
        · simp }
  let e : (Fin T → Ω) ≃ᵐ Rest × Ω :=
    { toEquiv := e_eq
      measurable_toFun :=
        (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply t)
      measurable_invFun := Measurable.of_eval fun j ↦ by
        by_cases h : j = t
        · have heq : (fun p : Rest × Ω ↦ e_eq.symm p j) = Prod.snd := by
            funext p; simp [e_eq, h]
          rw [heq]; exact measurable_snd
        · have heq : (fun p : Rest × Ω ↦ e_eq.symm p j) = fun p ↦ p.1 ⟨j, h⟩ := by
            funext p; simp [e_eq, h]
          rw [heq]
          exact (measurable_pi_apply (⟨j, h⟩ : {k : Fin T // k ≠ t})).comp measurable_fst }
  have hmap : (μ_rest.prod P).map e.symm = Measure.pi fun _ : Fin T ↦ P := by
    symm
    refine Measure.pi_eq fun S hS ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hS)]
    have hpre : e.symm ⁻¹' (Set.univ.pi S) =
        (Set.univ.pi fun j : {j : Fin T // j ≠ t} ↦ S j.1) ×ˢ S t := by
      ext ⟨r, x⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, by simpa [e, e_eq] using h t⟩
        have hj := h j.1
        change (if h' : j.1 = t then x else r ⟨j.1, h'⟩) ∈ S j.1 at hj
        simp only [j.2, ↓reduceDIte] at hj
        exact hj
      · rintro ⟨hr, hx⟩ j
        change (if h' : j = t then x else r ⟨j, h'⟩) ∈ S j
        by_cases h : j = t
        · subst h; simpa using hx
        · simp only [h, ↓reduceDIte]; exact hr ⟨j, h⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hmul := (Finset.mul_prod_erase Finset.univ (fun j : Fin T ↦ P (S j))
      (Finset.mem_univ t)).symm
    rw [hmul, mul_comm]
    congr 1
    refine Finset.prod_nbij (fun j : {j : Fin T // j ≠ t} ↦ j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := measure_univ (μ := P)
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, _⟩ := hne
  have hmeas_pre : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hEm
  have hprod_ge : 1 - (0 + q) ≤ (μ_rest.prod P).real (e.symm ⁻¹' E) := by
    refine prod_event_measure_sub_ge MeasurableSet.univ hmeas_pre (le_refl 0) hq ?_ ?_
    · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
    · intro r _
      let ω₀ : Fin T → Ω := e.symm (r, x₀)
      have hset : {x : Ω | (r, x) ∈ e.symm ⁻¹' E} = {x : Ω | Function.update ω₀ t x ∈ E} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        have hupd : e.symm (r, x) = Function.update ω₀ t x := by
          ext j
          by_cases h : j = t
          · subst h; simp [e, e_eq]
          · simp [e, e_eq, ω₀, h]
        rw [hupd]
      rw [hset]
      exact hslice ω₀
  have heq : (Measure.pi fun _ : Fin T ↦ P).real E = (μ_rest.prod P).real (e.symm ⁻¹' E) := by
    rw [Measure.real, Measure.real, ← hmap, Measure.map_apply e.symm.measurable hEm]
  linarith

/-! ### Section 4: Borel measurability of Loewner approximation, `PosDef`, and row sampling -/

/-- Helper: every `x : Fin d → ℝ` is in the closure of rational vectors `(fun i ↦ (q i : ℝ))`. -/
private theorem dense_ratVec (d : ℕ) :
    DenseRange (fun (q : Fin d → ℚ) (i : Fin d) ↦ (q i : ℝ)) := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcoord : ∀ i : Fin d, ∃ r : ℚ, |(r : ℝ) - x i| < ε := fun i ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x i - ε < x i + ε by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hcoord
  refine ⟨fun i ↦ (q i : ℝ), ⟨q, rfl⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_sub_comm]
  exact hq i

/-- Helper: continuity of the quadratic form `x ↦ x ⬝ᵥ (M *ᵥ x)` on `Fin d → ℝ`. -/
private theorem continuous_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- Helper: measurability of `M ↦ v ⬝ᵥ (M *ᵥ v)` on `Matrix (Fin d) (Fin d) ℝ`. -/
private theorem measurable_quadForm_matrix {d : ℕ} (v : Fin d → ℝ) :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ v ⬝ᵥ (M *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
    (Finset.measurable_sum _ fun c _ ↦ (measurable_matrix_entry r c).mul measurable_const)

/-- Helper: measurability of `{M : Matrix (Fin d) (Fin d) ℝ | Mᵀ = M}`. -/
private theorem measurableSet_symmetric (d : ℕ) :
    MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | Mᵀ = M} := by
  have hrew : {M : Matrix (Fin d) (Fin d) ℝ | Mᵀ = M} =
      ⋂ r : Fin d, ⋂ c : Fin d, {M | M c r = M r c} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h r c ↦ by simpa [Matrix.transpose_apply] using congrFun (congrFun h r) c,
      fun h ↦ Matrix.ext fun r c ↦ h r c⟩
  rw [hrew]
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun c ↦
    measurableSet_eq_fun (measurable_matrix_entry c r) (measurable_matrix_entry r c)

/-- The set `{(Q, R) | IsApproxLoewner ε Q R}` is Borel measurable for `ε > 0`. -/
theorem measurableSet_isApproxLoewner_joint {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      IsApproxLoewner ε p.1 p.2} := by
  let rv : (Fin d → ℚ) → Fin d → ℝ := fun q i ↦ (q i : ℝ)
  have hrew : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      IsApproxLoewner ε p.1 p.2} =
      (⋂ q : Fin d → ℚ,
        {p | (1 - ε) * (rv q ⬝ᵥ (p.2 *ᵥ rv q)) ≤ rv q ⬝ᵥ (p.1 *ᵥ rv q)} ∩
        {p | rv q ⬝ᵥ (p.1 *ᵥ rv q) ≤ (1 + ε) * (rv q ⬝ᵥ (p.2 *ᵥ rv q))}) ∩
      (Prod.fst ⁻¹' {Q | Qᵀ = Q}) ∩ (Prod.snd ⁻¹' {R | Rᵀ = R}) := by
    ext ⟨Q, R⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      isApproxLoewner_iff]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1sub : (Q - (1 - ε) • R).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hlo)
      have h2sub : ((1 + ε) • R - Q).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hhi)
      have h2εR : ((2 * ε) • R).IsHermitian := by
        have hsum : (2 * ε) • R = (Q - (1 - ε) • R) + ((1 + ε) • R - Q) := by
          ext r c; simp; ring
        rw [hsum]; exact h1sub.isHermitian.add h2sub.isHermitian
      have hR_herm : R.IsHermitian := by
        have hsc : R = (2 * ε)⁻¹ • ((2 * ε) • R) := by
          rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        rw [hsc]
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
          congrArg ((2 * ε)⁻¹ • ·) h2εR
      have hsmul_herm : ∀ c : ℝ, (c • R).IsHermitian := fun c ↦ by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using congrArg (c • ·) hR_herm
      have hQ_herm : Q.IsHermitian := by
        have hadd : Q = (Q - (1 - ε) • R) + (1 - ε) • R := by abel
        rw [hadd]; exact h1sub.isHermitian.add (hsmul_herm (1 - ε))
      refine ⟨⟨fun q ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have := (matrix_le_iff_quadForm (hsmul_herm (1 - ε)) hQ_herm).mp hlo (rv q)
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using this
      · have := (matrix_le_iff_quadForm hQ_herm (hsmul_herm (1 + ε))).mp hhi (rv q)
        simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using this
      · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_herm
      · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm
    · rintro ⟨⟨hq, hQs⟩, hRs⟩
      have hQ_herm : Q.IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQs
      have hR_herm : R.IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hRs
      have hsmul_herm : ∀ c : ℝ, (c • R).IsHermitian := fun c ↦ by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using congrArg (c • ·) hR_herm
      have hdense := dense_ratVec d
      have hlo_all : ∀ x : Fin d → ℝ, (1 - ε) * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) := by
        have hclosed : IsClosed {x : Fin d → ℝ | (1 - ε) * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x)} :=
          isClosed_le (continuous_const.mul (continuous_quadForm R)) (continuous_quadForm Q)
        intro x
        exact closure_minimal (by rintro _ ⟨q, rfl⟩; exact (hq q).1) hclosed (hdense x)
      have hhi_all : ∀ x : Fin d → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ (1 + ε) * (x ⬝ᵥ (R *ᵥ x)) := by
        have hclosed : IsClosed {x : Fin d → ℝ | x ⬝ᵥ (Q *ᵥ x) ≤ (1 + ε) * (x ⬝ᵥ (R *ᵥ x))} :=
          isClosed_le (continuous_quadForm Q) (continuous_const.mul (continuous_quadForm R))
        intro x
        exact closure_minimal (by rintro _ ⟨q, rfl⟩; exact (hq q).2) hclosed (hdense x)
      refine ⟨(matrix_le_iff_quadForm (hsmul_herm (1 - ε)) hQ_herm).mpr fun x ↦ ?_,
        (matrix_le_iff_quadForm hQ_herm (hsmul_herm (1 + ε))).mpr fun x ↦ ?_⟩
      · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo_all x
      · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hhi_all x
  rw [hrew]
  refine ((MeasurableSet.iInter fun q ↦ ?_).inter
    ((measurableSet_symmetric d).preimage measurable_fst)).inter
    ((measurableSet_symmetric d).preimage measurable_snd)
  have hm1 : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      rv q ⬝ᵥ (p.1 *ᵥ rv q)) := (measurable_quadForm_matrix (rv q)).comp measurable_fst
  have hm2 : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      rv q ⬝ᵥ (p.2 *ᵥ rv q)) := (measurable_quadForm_matrix (rv q)).comp measurable_snd
  exact (measurableSet_le (measurable_const.mul hm2) hm1).inter
    (measurableSet_le hm1 (measurable_const.mul hm2))

/-- The set of positive definite `d × d` real matrices is Borel measurable. -/
theorem measurableSet_posDef (d : ℕ) :
    MeasurableSet {Q : Matrix (Fin d) (Fin d) ℝ | Q.PosDef} := by
  let rv : (Fin d → ℚ) → Fin d → ℝ := fun q i ↦ (q i : ℝ)
  have hrew : {Q : Matrix (Fin d) (Fin d) ℝ | Q.PosDef} =
      {Q | Qᵀ = Q} ∩ ⋃ m : ℕ, ⋂ q : Fin d → ℚ,
        {Q | (1 / ((m : ℝ) + 1)) * (rv q ⬝ᵥ rv q) ≤ rv q ⬝ᵥ (Q *ᵥ rv q)} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hh, hpos⟩
      refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh,
        ?_⟩
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨0, fun q ↦ ?_⟩
        have hq0 : rv q = 0 := Subsingleton.elim _ _
        simp [hq0]
      let S : Set (Fin d → ℝ) := {x | x ⬝ᵥ x = 1}
      have hS_comp : IsCompact S := by
        have hnorm : S = (WithLp.ofLp (p := 2)) ''
            Metric.sphere (0 : PiLp 2 fun _ : Fin d ↦ ℝ) 1 := by
          ext x
          simp only [S, Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
          constructor
          · intro hx
            refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
            have hsq : ‖(WithLp.toLp 2 x : PiLp 2 fun _ : Fin d ↦ ℝ)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hx
            nlinarith [norm_nonneg (WithLp.toLp 2 x : PiLp 2 fun _ : Fin d ↦ ℝ)]
          · rintro ⟨y, hy, rfl⟩
            have hsq : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        rw [hnorm]
        exact (isCompact_sphere (0 : PiLp 2 fun _ : Fin d ↦ ℝ) 1).image (PiLp.continuous_ofLp 2 _)
      have hS_ne : S.Nonempty :=
        ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1, by simp [S, dotProduct, Pi.single_apply]⟩
      obtain ⟨x0, hx0S, hmin⟩ := hS_comp.exists_isMinOn hS_ne (continuous_quadForm Q).continuousOn
      have hx0_ne : x0 ≠ 0 := by
        intro h0
        simp [S, h0] at hx0S
      have hmin_pos : 0 < x0 ⬝ᵥ (Q *ᵥ x0) := by simpa using hpos hx0_ne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmin_pos
      refine ⟨m, fun q ↦ ?_⟩
      by_cases hq0 : rv q = 0
      · simp [hq0]
      have hqn_pos : 0 < rv q ⬝ᵥ rv q := by
        obtain ⟨r, hr⟩ : ∃ r, rv q r ≠ 0 := by
          by_contra h; push Not at h; exact hq0 (funext h)
        exact Finset.sum_pos' (fun c _ ↦ mul_self_nonneg _)
          ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
      set y : Fin d → ℝ := (Real.sqrt (rv q ⬝ᵥ rv q))⁻¹ • rv q
      have hyS : y ∈ S := by
        simp only [S, Set.mem_ofPred_eq, y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt (rv q ⬝ᵥ rv q) ^ 2 = rv q ⬝ᵥ rv q := Real.sq_sqrt hqn_pos.le
        have hne : Real.sqrt (rv q ⬝ᵥ rv q) ≠ 0 := (Real.sqrt_pos.mpr hqn_pos).ne'
        field_simp [hne]; exact hsq.symm
      have hy_ge : 1 / ((m : ℝ) + 1) ≤ y ⬝ᵥ (Q *ᵥ y) := le_trans hm.le (hmin hyS)
      have hscale : y ⬝ᵥ (Q *ᵥ y) = (rv q ⬝ᵥ rv q)⁻¹ * (rv q ⬝ᵥ (Q *ᵥ rv q)) := by
        simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt (rv q ⬝ᵥ rv q) ^ 2 = rv q ⬝ᵥ rv q := Real.sq_sqrt hqn_pos.le
        have hne : Real.sqrt (rv q ⬝ᵥ rv q) ≠ 0 := (Real.sqrt_pos.mpr hqn_pos).ne'
        field_simp [hne, hqn_pos.ne']; rw [hsq]; ring
      rw [hscale] at hy_ge
      have hmul := mul_le_mul_of_nonneg_left hy_ge hqn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hqn_pos.ne', one_mul] at hmul
      linarith
    · rintro ⟨hsym, m, hm⟩
      refine ⟨by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym,
        fun x hx ↦ ?_⟩
      have hcont_norm : Continuous (fun y : Fin d → ℝ ↦ y ⬝ᵥ y) := by
        simp only [dotProduct]
        fun_prop
      have hclosed : IsClosed {y : Fin d → ℝ | (1 / ((m : ℝ) + 1)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)} :=
        isClosed_le (continuous_const.mul hcont_norm) (continuous_quadForm Q)
      have hall := closure_minimal (by rintro _ ⟨q, rfl⟩; exact hm q) hclosed (dense_ratVec d x)
      have hxn_pos : 0 < x ⬝ᵥ x := by
        obtain ⟨r, hr⟩ : ∃ r, x r ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        exact Finset.sum_pos' (fun c _ ↦ mul_self_nonneg _)
          ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
      have hpos1 : 0 < (1 / ((m : ℝ) + 1)) * (x ⬝ᵥ x) := by positivity
      simpa using lt_of_lt_of_le hpos1 hall
  rw [hrew]
  exact (measurableSet_symmetric d).inter
    (MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun q ↦
      measurableSet_le measurable_const (measurable_quadForm_matrix (rv q)))

/-- Joint measurability of `(S * (√W * A))ᵀ * (S * (√W * A))` in `(p_samp, u_samp, w)`. -/
theorem measurable_sampled_weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      let S := leverageSampleDiag x.1 (bernoulliOfUniform x.1 x.2.1)
      let M := Matrix.diagonal (fun i ↦ Real.sqrt (x.2.2 i)) * A
      (S * M)ᵀ * (S * M)) := by
  classical
  let Dom := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  have hm_bits : Measurable (fun x : Dom ↦ bernoulliOfUniform x.1 x.2.1) :=
    measurable_bernoulliOfUniform_pair.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_diag : ∀ i : Fin n, Measurable (fun x : Dom ↦
      (if bernoulliOfUniform x.1 x.2.1 i = true then (Real.sqrt (x.1 i))⁻¹ else 0) *
        Real.sqrt (x.2.2 i)) := fun i ↦ by
    have h1 : Measurable (fun x : Dom ↦
        if bernoulliOfUniform x.1 x.2.1 i = true then (Real.sqrt (x.1 i))⁻¹ else 0) :=
      Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp hm_bits) measurable_const)
        ((((measurable_pi_apply i).comp measurable_fst).sqrt).inv) measurable_const
    have h2 : Measurable (fun x : Dom ↦ Real.sqrt (x.2.2 i)) :=
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).sqrt
    exact h1.mul h2
  refine Measurable.of_eval fun r₁ ↦ Measurable.of_eval fun c₁ ↦ ?_
  have hrew : ∀ x : Dom,
      (let S := leverageSampleDiag x.1 (bernoulliOfUniform x.1 x.2.1)
       let M := Matrix.diagonal (fun i ↦ Real.sqrt (x.2.2 i)) * A
       ((S * M)ᵀ * (S * M)) r₁ c₁) =
      ∑ i : Fin n,
        (((if bernoulliOfUniform x.1 x.2.1 i = true then (Real.sqrt (x.1 i))⁻¹ else 0) *
          Real.sqrt (x.2.2 i)) * A i r₁) *
        (((if bernoulliOfUniform x.1 x.2.1 i = true then (Real.sqrt (x.1 i))⁻¹ else 0) *
          Real.sqrt (x.2.2 i)) * A i c₁) := fun x ↦ by
    dsimp only
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, leverageSampleDiag_eq, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hb : bernoulliOfUniform x.1 x.2.1 i = true
    · by_cases hp : x.1 i = 0
      · simp [hb, hp]
      · simp [hb, hp, mul_assoc]
    · simp [hb]
  simp_rw [hrew]
  exact Finset.measurable_sum _ fun i _ ↦
    ((hm_diag i).mul measurable_const).mul ((hm_diag i).mul measurable_const)

/-! ### Section 5: Arithmetic operation combination lemmas for Algorithm 2 -/

/-- Per-step arithmetic operation combination bound for Algorithm 2. -/
theorem approxQuad_step_ops_combine {n d T k : ℕ} {θ θ₀ θ₁ p ε C_c ac_S cops : ℝ}
    (hn2 : (2 : ℝ) ≤ (n : ℝ)) (hd1 : (1 : ℝ) ≤ (d : ℝ)) (hdn : (d : ℝ) ≤ (n : ℝ))
    (hT1 : (1 : ℝ) ≤ (T : ℝ)) (hθ : 0 < θ) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hp : 1 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCc : 0 < C_c)
    (hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ))
    (hcops : cops ≤ C_c * ((n : ℝ) * (d : ℝ) +
      (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)))
    (hac : ac_S ≤ 2 * (8 * (n : ℝ) ^ (2 * θ + θ₀ + 3 * θ₁) * (d : ℝ)) /
        leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2) +
      Real.log (2 / (n : ℝ) ^ (-(p + 4)))) :
    let e_exp : ℝ := 2 * θ + θ₀ + 3 * θ₁
    let C_step : ℝ :=
      C_c + (4 * (k : ℝ) + 12) + (24 + 4 * (k : ℝ)) + 5 * (48 * (p + 7) + (p + 6))
    2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ) + 2 * (n : ℝ) * (d : ℝ) * (k : ℝ) +
      2 * (n : ℝ) * (k : ℝ) + (n : ℝ) + (n : ℝ) * (d : ℝ) + (n : ℝ) + cops + 2 * (n : ℝ) +
      ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ)) + 2 * ac_S * (d : ℝ) ^ 2 ≤
    C_step * ((n : ℝ) * (d : ℝ) +
      (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
  intro e_exp C_step
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ e_exp := Real.one_le_rpow hn1 (by dsimp only [e_exp]; linarith)
  have hpow_le : (n : ℝ) ^ (θ₀ + 3 * θ₁) ≤ (n : ℝ) ^ e_exp :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [e_exp]; linarith)
  have hεinv2 : (1 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    have hsq : ε ^ 2 ≤ 1 := by nlinarith
    exact (one_le_inv₀ (sq_pos_of_pos hε0)).mpr hsq
  set B : ℝ := (n : ℝ) * (d : ℝ) +
    (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)
  have hnd_B : (n : ℝ) * (d : ℝ) ≤ B := by
    dsimp only [B]
    have : 0 ≤ (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ) := by
      positivity
    linarith
  have hn_B : (n : ℝ) ≤ B := by
    have : (n : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 hn_pos.le
    linarith
  have hsec_B : (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ) ≤ B := by
    dsimp only [B]
    have : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    linarith
  have hd3_B : (d : ℝ) ^ 3 ≤ 2 * B := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ e_exp * (T : ℝ) := one_le_mul_of_one_le_of_one_le hpow1 hT1
    have h2 : (1 : ℝ) ≤ ((n : ℝ) ^ e_exp * (T : ℝ)) * ε ^ (-2 : ℤ) :=
      one_le_mul_of_one_le_of_one_le h1 hεinv2
    have h3 : (1 : ℝ) ≤ (((n : ℝ) ^ e_exp * (T : ℝ)) * ε ^ (-2 : ℤ)) * (2 * Real.log (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (d : ℝ) ^ 3 by positivity)
    linarith
  have hd2_B : (d : ℝ) ^ 2 ≤ 2 * B := by
    have h1 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
      calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
        _ = (d : ℝ) ^ 3 := by ring
    linarith
  have hcops_B : cops ≤ C_c * B := by
    have h1 : (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) ≤
        (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ) := by
      have hTε : (1 : ℝ) ≤ (T : ℝ) * ε ^ (-2 : ℤ) := one_le_mul_of_one_le_of_one_le hT1 hεinv2
      have hbase : (n : ℝ) ^ (θ₀ + 3 * θ₁) ≤ (n : ℝ) ^ e_exp * ((T : ℝ) * ε ^ (-2 : ℤ)) := by
        calc (n : ℝ) ^ (θ₀ + 3 * θ₁) ≤ (n : ℝ) ^ e_exp := hpow_le
          _ = (n : ℝ) ^ e_exp * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ e_exp * ((T : ℝ) * ε ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_left hTε (by positivity)
      have := mul_le_mul_of_nonneg_right hbase
        (show 0 ≤ (d : ℝ) ^ 3 * Real.log (n : ℝ) by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) * (d : ℝ) +
        (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) ≤ B by linarith) hCc.le
    linarith
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hn_pos _
  have hδs_lt1 : δs < 1 := by
    dsimp only [δs]
    calc (n : ℝ) ^ (-(p + 4)) < (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
  have h4_n2 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    have : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hn2 (by norm_num)
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hlog_4d : Real.log (4 * (d : ℝ) / δs) ≤ (p + 7) * Real.log (n : ℝ) := by
    have h4d_le : 4 * (d : ℝ) / δs ≤ (n : ℝ) ^ (p + 7) := by
      dsimp only [δs]; rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
      calc 4 * (d : ℝ) * (n : ℝ) ^ (p + 4)
          ≤ ((n : ℝ) ^ (2 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (p + 4) := by gcongr
        _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (p + 4) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((2 : ℝ) + 1 + (p + 4)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (p + 7) := by congr 1; ring
    calc Real.log (4 * (d : ℝ) / δs) ≤ Real.log ((n : ℝ) ^ (p + 7)) :=
          Real.log_le_log (by positivity) h4d_le
      _ = (p + 7) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hlog_2 : Real.log (2 / δs) ≤ (p + 6) * Real.log (n : ℝ) := by
    have h2_le : 2 / δs ≤ (n : ℝ) ^ (p + 6) := by
      dsimp only [δs]; rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
      calc 2 * (n : ℝ) ^ (p + 4) ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (p + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (n : ℝ) ^ ((2 : ℝ) + (p + 4)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (p + 6) := by congr 1; ring
    calc Real.log (2 / δs) ≤ Real.log ((n : ℝ) ^ (p + 6)) := Real.log_le_log (by positivity) h2_le
      _ = (p + 6) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hac_le : ac_S ≤ (48 * (p + 7) + (p + 6)) *
      ((n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (n : ℝ)) := by
    rw [leverageSampleAlpha_eq] at hac
    have harg : 2 * (d : ℝ) / (δs / 2) = 4 * (d : ℝ) / δs := by ring
    rw [harg] at hac
    have hlog4_pos : 0 < Real.log (4 * (d : ℝ) / δs) :=
      Real.log_pos ((one_lt_div hδs_pos).mpr (by linarith))
    have hdiv_eq : 2 * (8 * (n : ℝ) ^ e_exp * (d : ℝ)) /
        (ε ^ 2 / (3 * Real.log (4 * (d : ℝ) / δs))) =
        48 * (n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (4 * (d : ℝ) / δs) := by
      rw [_root_.zpow_neg, zpow_ofNat]
      field_simp [hε0.ne', hlog4_pos.ne']; ring
    rw [hdiv_eq] at hac
    have h1 := mul_le_mul_of_nonneg_left hlog_4d
      (show 0 ≤ 48 * (n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) by positivity)
    have h2 : (p + 6) * Real.log (n : ℝ) ≤
        (p + 6) * ((n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (n : ℝ)) := by
      have ha : (1 : ℝ) ≤ (n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow1 hεinv2) hd1
      have := mul_le_mul_of_nonneg_left ha (show 0 ≤ (p + 6) * Real.log (n : ℝ) by positivity)
      linarith
    linarith
  have hac_ops : ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ)) + 2 * ac_S * (d : ℝ) ^ 2 ≤
      5 * (48 * (p + 7) + (p + 6)) * B := by
    have hcoeff : (2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ) + 2 * (d : ℝ) ^ 2 ≤
        5 * (T : ℝ) * (d : ℝ) ^ 2 := by
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hd2_T : (d : ℝ) ^ 2 ≤ (T : ℝ) * (d : ℝ) ^ 2 := by
        calc (d : ℝ) ^ 2 = 1 * (d : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (T : ℝ) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hT1 (by positivity)
      have hdt : (d : ℝ) * (T : ℝ) ≤ (d : ℝ) ^ 2 * (T : ℝ) :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
      nlinarith
    have hac_nn : 0 ≤ (48 * (p + 7) + (p + 6)) *
        ((n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (n : ℝ)) := by positivity
    have hfactor : ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ)) + 2 * ac_S * (d : ℝ) ^ 2 =
        ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ) + 2 * (d : ℝ) ^ 2) := by ring
    rw [hfactor]
    have hmul : ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ) + 2 * (d : ℝ) ^ 2) ≤
        ((48 * (p + 7) + (p + 6)) *
          ((n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (n : ℝ))) *
        (5 * (T : ℝ) * (d : ℝ) ^ 2) := by
      by_cases ha0 : 0 ≤ ac_S
      · exact mul_le_mul hac_le hcoeff (by positivity) hac_nn
      · push Not at ha0
        have hlhs : ac_S * ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ) + 2 * (d : ℝ) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ha0.le (by positivity)
        exact le_trans hlhs (by positivity)
    have hsimp : ((48 * (p + 7) + (p + 6)) *
          ((n : ℝ) ^ e_exp * ε ^ (-2 : ℤ) * (d : ℝ) * Real.log (n : ℝ))) *
        (5 * (T : ℝ) * (d : ℝ) ^ 2) =
        5 * (48 * (p + 7) + (p + 6)) *
          ((n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by ring
    have hBmul := mul_le_mul_of_nonneg_left hsec_B
      (show 0 ≤ 5 * (48 * (p + 7) + (p + 6)) by positivity)
    linarith
  have hk_nd : 2 * (n : ℝ) * (d : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left hnd_B (show 0 ≤ 2 * (k : ℝ) by positivity); linarith
  have hk_n : 2 * (n : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left hn_B (show 0 ≤ 2 * (k : ℝ) by positivity); linarith
  have hk_d2 : 2 * (d : ℝ) ^ 2 * (k : ℝ) ≤ 4 * (k : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left hd2_B (show 0 ≤ 2 * (k : ℝ) by positivity); linarith
  have hB_nn : 0 ≤ B := by positivity
  dsimp only [C_step]
  linarith [hcops_B, hac_ops, hd3_B, hk_d2, hk_nd, hk_n, hn_B, hnd_B]

/-- Corollary comparing `d^3` to `d^{ω + 1}` (`2 < matMulExponent` from `Strassen.lean`). -/
theorem approx_quadratic_d3_le_omega_succ {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ 3 ≤ (d : ℝ) ^ (matMulExponent + 1) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc (d : ℝ) ^ 3 = (d : ℝ) ^ (3 : ℝ) := by norm_cast
    _ ≤ (d : ℝ) ^ (matMulExponent + 1) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by linarith [two_lt_matMulExponent])

end

end Papers.arxiv_2501_01801
