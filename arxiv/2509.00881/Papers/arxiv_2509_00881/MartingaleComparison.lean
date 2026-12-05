module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "An Elementary Proof of the
   Hanson-Wright Inequality", arXiv:2509.00881, https://arxiv.org/abs/2509.00881. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Hollow Martingale-Tower Gaussian Comparison

Coordinate-by-coordinate Gaussian comparison for exponential moments of symmetric hollow
quadratic forms in mutually independent sub-Gaussian random variables, proved in Lean with
standard axioms via Tonelli's theorem and finite induction without convex decoupling:

1. **Single-coordinate bilinear replacement**: for any `σ ^ 2`-sub-Gaussian random variable `U`
   on `(Ω₁, P₁)`, any `σ`-finite measure `Q` on `Ω₂`, and any measurable functions
   `α, β : Ω₂ → ℝ`, replacing `U` by a centered Gaussian `N(0, σ ^ 2)` dominates the
   product-measure `ENNReal` Lebesgue integral of `exp (2 * lam * U * α + β)`
   (`single_coord_bilinear_lintegral_le`, `block_hollow_mgf_le`).
2. **Coordinate-by-coordinate hybrid interpolation**: for any symmetric hollow `n × n` matrix `B`,
   the hybrid product measure `hybridMeasure` replacing the last `k` coordinates of `X` by
   independent `N(0, σ ^ 2)` Gaussians satisfies the monotone step inequality
   `hollow_hybrid_step_lintegral_le` because hollowness eliminates the quadratic self-interaction
   of the active coordinate.
3. **Full off-diagonal Gaussian comparison**: finite induction across all coordinates yields the
   unconditional `ENNReal` comparison `lintegral_exp_quadForm_offDiag_le_gaussian`, the Bochner
   integrability and moment-generating function comparison `mgf_quadForm_offDiag_le_gaussian`
   (along with general hollow-matrix and operator-norm-bounded variants), and the `Fin n`
   upper-triangular formulation `mgf_two_mul_sum_lt_le_gaussian`.

## Main declarations

* `Papers.arxiv_2509_00881.single_coord_bilinear_lintegral_le`,
  `Papers.arxiv_2509_00881.block_hollow_mgf_le`.
* `Papers.arxiv_2509_00881.hybridMeasure`, `Papers.arxiv_2509_00881.hybridMeasure_def`,
  `Papers.arxiv_2509_00881.hybridMeasure_zero`, `Papers.arxiv_2509_00881.hybridMeasure_self`,
  `Papers.arxiv_2509_00881.hybridMeasure_of_le`,
  `Papers.arxiv_2509_00881.hollow_hybrid_step_lintegral_le`.
* `Papers.arxiv_2509_00881.lintegral_exp_quadForm_hollow_le_gaussian`,
  `Papers.arxiv_2509_00881.lintegral_exp_quadForm_offDiag_le_gaussian`.
* `Papers.arxiv_2509_00881.mgf_quadForm_hollow_le_gaussian`,
  `Papers.arxiv_2509_00881.mgf_quadForm_offDiag_le_gaussian`,
  `Papers.arxiv_2509_00881.integrable_exp_quadForm_gaussian_of_opNorm`,
  `Papers.arxiv_2509_00881.mgf_quadForm_offDiag_le_gaussian_of_opNorm`.
* `Papers.arxiv_2509_00881.mgf_two_mul_sum_lt_le_gaussian`,
  `Papers.arxiv_2509_00881.mgf_two_mul_sum_lt_le_gaussian_of_opNorm`.

## Source correspondence

* `sections/paper.tex`:
  * Section 2, equation (2.3) (lines 63–85):
    `single_coord_bilinear_lintegral_le`, `block_hollow_mgf_le`.
  * Section 2, equations (2.1)–(2.2), `(†)` to `(‡)` (lines 36–61):
    `hybridMeasure`, `hollow_hybrid_step_lintegral_le`,
    `lintegral_exp_quadForm_hollow_le_gaussian`,
    `lintegral_exp_quadForm_offDiag_le_gaussian`,
    `mgf_quadForm_hollow_le_gaussian`,
    `mgf_quadForm_offDiag_le_gaussian`,
    `mgf_two_mul_sum_lt_le_gaussian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_00881

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Measure-theoretic and matrix helpers -/

private lemma ofReal_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_le_of_lintegral_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → ℝ} {g : Ω' → ℝ} (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (Real.exp (g ω')) ∂P')
    (hg : Integrable (fun ω' ↦ Real.exp (g ω')) P') :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧
      ∫ ω, Real.exp (f ω) ∂P ≤ ∫ ω', Real.exp (g ω') ∂P' := by
  rw [← ofReal_integral_exp hg] at hle
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff ?_).mp (ofReal_integral_exp hint ▸ hle)⟩
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma isSymm_offDiagPart {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : A.offDiagPart.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.offDiagPart_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    simpa [Matrix.transpose_apply] using congr_fun₂ hA i j

/-! ### 2. Single-coordinate bilinear Gaussian replacement -/

/-- **Single-coordinate bilinear Lebesgue-integral Gaussian replacement**: for any
`σ ^ 2`-sub-Gaussian random variable `U` on `(Ω₁, P₁)`, any `σ`-finite measure `Q` on `Ω₂`, and
any measurable functions `α, β : Ω₂ → ℝ`, replacing `U` by `gaussianReal 0 ⟨σ ^ 2, _⟩` dominates
the joint `ENNReal` integral of `exp (2 * lam * U * α + β)`. -/
theorem single_coord_bilinear_lintegral_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P₁] [SFinite Q] {U : Ω₁ → ℝ} {σ : ℝ}
    (hU : HasSubgaussianMGF U ⟨σ ^ 2, sq_nonneg σ⟩ P₁)
    {α β : Ω₂ → ℝ} (hα : Measurable α) (hβ : Measurable β) (lam : ℝ) :
    ∫⁻ p : Ω₁ × Ω₂, ENNReal.ofReal (Real.exp (2 * lam * U p.1 * α p.2 + β p.2)) ∂(P₁.prod Q) ≤
      ∫⁻ p : ℝ × Ω₂, ENNReal.ofReal (Real.exp (2 * lam * p.1 * α p.2 + β p.2))
        ∂((gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod Q) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set γ : Measure ℝ := gaussianReal 0 v
  have hmL : AEMeasurable
      (fun p : Ω₁ × Ω₂ ↦ ENNReal.ofReal (Real.exp (2 * lam * U p.1 * α p.2 + β p.2)))
      (P₁.prod Q) := by
    refine (((((hU.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).const_mul (2 * lam)).mul
      (hα.comp measurable_snd).aemeasurable).add
      (hβ.comp measurable_snd).aemeasurable).exp).ennreal_ofReal
  have hmR : Measurable
      (fun p : ℝ × Ω₂ ↦ ENNReal.ofReal (Real.exp (2 * lam * p.1 * α p.2 + β p.2))) := by
    fun_prop
  rw [lintegral_prod_symm _ hmL, lintegral_prod_symm' _ hmR]
  refine lintegral_mono fun ω₂ ↦ ?_
  set t : ℝ := 2 * lam * α ω₂
  have hexpL (ω₁ : Ω₁) : Real.exp (2 * lam * U ω₁ * α ω₂ + β ω₂) =
      Real.exp (β ω₂) * Real.exp (t * U ω₁) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hexpR (g : ℝ) : Real.exp (2 * lam * g * α ω₂ + β ω₂) =
      Real.exp (β ω₂) * Real.exp (t * g) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  simp_rw [hexpL, hexpR]
  have hintU : Integrable (fun ω₁ ↦ Real.exp (β ω₂) * Real.exp (t * U ω₁)) P₁ :=
    (hU.integrable_exp_mul t).const_mul (Real.exp (β ω₂))
  have hintG : Integrable (fun g : ℝ ↦ Real.exp (β ω₂) * Real.exp (t * g)) γ :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t).const_mul (Real.exp (β ω₂))
  rw [← ofReal_integral_eq_lintegral_ofReal hintU (.of_forall fun _ ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hintG (.of_forall fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub := hU.mgf_le t
  have hgauss := congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  simp only [mgf, id_eq, zero_mul, zero_add] at hsub hgauss
  exact hsub.trans_eq hgauss.symm

/-- **Single-coordinate bilinear MGF Gaussian replacement**: Bochner-integral form of
`single_coord_bilinear_lintegral_le` whenever the Gaussian reference exponential moment is
integrable. -/
theorem block_hollow_mgf_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P₁] [SFinite Q] {U : Ω₁ → ℝ} {σ : ℝ}
    (hU : HasSubgaussianMGF U ⟨σ ^ 2, sq_nonneg σ⟩ P₁)
    {α β : Ω₂ → ℝ} (hα : Measurable α) (hβ : Measurable β) (lam : ℝ)
    (hint : Integrable (fun p : ℝ × Ω₂ ↦ Real.exp (2 * lam * p.1 * α p.2 + β p.2))
      ((gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod Q)) :
    Integrable (fun p : Ω₁ × Ω₂ ↦ Real.exp (2 * lam * U p.1 * α p.2 + β p.2)) (P₁.prod Q) ∧
      ∫ p : Ω₁ × Ω₂, Real.exp (2 * lam * U p.1 * α p.2 + β p.2) ∂(P₁.prod Q) ≤
        ∫ p : ℝ × Ω₂, Real.exp (2 * lam * p.1 * α p.2 + β p.2)
          ∂((gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod Q) := by
  have hmL : AEMeasurable
      (fun p : Ω₁ × Ω₂ ↦ Real.exp (2 * lam * U p.1 * α p.2 + β p.2)) (P₁.prod Q) :=
    ((((hU.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).const_mul (2 * lam)).mul
      (hα.comp measurable_snd).aemeasurable).add
      (hβ.comp measurable_snd).aemeasurable).exp
  exact integrable_and_integral_exp_le_of_lintegral_le hmL
    (single_coord_bilinear_lintegral_le hU hα hβ lam) hint

/-! ### 3. Hollow quadratic-form decomposition and hybrid product interpolation -/

private lemma hollow_symm_quad_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hSymm : B.IsSymm) (hDiag : ∀ i, B i i = 0)
    (lam : ℝ) (m : ι) (z : ι → ℝ) :
    lam * (∑ i : ι, ∑ j : ι, B i j * z i * z j) =
      2 * lam * z m * (∑ i : {j : ι // j ≠ m}, B i.1 m * z i.1) +
        lam * ∑ i : {k : ι // k ≠ m}, ∑ j : {k : ι // k ≠ m}, B i.1 j.1 * z i.1 * z j.1 := by
  have h1 : (∑ i : ι, ∑ j : ι, B i j * z i * z j) =
      (∑ j : ι, B m j * z m * z j) +
        ∑ i : {k : ι // k ≠ m}, ∑ j : ι, B i.1 j * z i.1 * z j := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : ι, B i j * z i * z j)
      (Finset.mem_univ m)]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun i ↦ by simp [Finset.mem_erase]) _ _ fun _ ↦ rfl
  have h2 : (∑ j : ι, B m j * z m * z j) =
      ∑ j : {k : ι // k ≠ m}, B j.1 m * z m * z j.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B m j * z m * z j) (Finset.mem_univ m),
      hDiag m, zero_mul, zero_mul, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase m)]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]) _ _ fun j ↦ ?_
    have hbm : B m j.1 = B j.1 m := by simpa [Matrix.transpose_apply] using congr_fun₂ hSymm j.1 m
    rw [hbm]
    rfl
  have h3 (i : {k : ι // k ≠ m}) : (∑ j : ι, B i.1 j * z i.1 * z j) =
      B i.1 m * z i.1 * z m +
        ∑ j : {k : ι // k ≠ m}, B i.1 j.1 * z i.1 * z j.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B i.1 j * z i.1 * z j) (Finset.mem_univ m)]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]) _ _ fun _ ↦ rfl
  rw [h1, h2]
  simp_rw [h3, Finset.sum_add_distrib]
  have h4 : (∑ j : {k : ι // k ≠ m}, B j.1 m * z m * z j.1) =
      z m * ∑ j : {k : ι // k ≠ m}, B j.1 m * z j.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h5 : (∑ i : {k : ι // k ≠ m}, B i.1 m * z i.1 * z m) =
      z m * ∑ i : {k : ι // k ≠ m}, B i.1 m * z i.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h4, h5]
  ring

/-- Hybrid product measure on `Fin n → ℝ` whose first `n - k` coordinates follow the marginal laws
`P.map (X i)` and whose last `k` coordinates follow `gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
noncomputable def hybridMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (σ : ℝ) (k : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦
    if (i : ℕ) < n - k then P.map (X i) else gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional unfolding of `hybridMeasure`. -/
lemma hybridMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (σ : ℝ) (k : ℕ) :
    hybridMeasure P X σ k = Measure.pi fun i : Fin n ↦
      if (i : ℕ) < n - k then P.map (X i) else gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- At `k = 0`, `hybridMeasure` is the product of all marginal laws `P.map (X i)`. -/
@[simp, grind =] lemma hybridMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (σ : ℝ) :
    hybridMeasure P X σ 0 = Measure.pi fun i : Fin n ↦ P.map (X i) := by
  simp [hybridMeasure_def]

/-- At `k = n`, `hybridMeasure` is the `n`-fold product of `gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
@[simp, grind =] lemma hybridMeasure_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (σ : ℝ) :
    hybridMeasure P X σ n =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  simp [hybridMeasure_def]

/-- When `n ≤ k`, `hybridMeasure` coincides with the `n`-fold Gaussian product measure. -/
lemma hybridMeasure_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k : ℕ} (X : Fin n → Ω → ℝ) (σ : ℝ) (hnk : n ≤ k) :
    hybridMeasure P X σ k =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  simp [hybridMeasure_def, Nat.sub_eq_zero_of_le hnk]

/-- **Single-step hybrid Gaussian replacement on `Fin n`**: for any symmetric hollow `n × n`
matrix `B` and `k < n`, replacing coordinate `n - 1 - k` of `hybridMeasure P X σ k` by an
independent `N(0, σ ^ 2)` coordinate increases or preserves the exponential Lebesgue integral. -/
theorem hollow_hybrid_step_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {σ : ℝ}
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hSymm : B.IsSymm) (hDiag : ∀ i, B i i = 0)
    (lam : ℝ) {k : ℕ} (hk : k < n) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B i j * z i * z j))
        ∂(hybridMeasure P X σ k) ≤
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B i j * z i * z j))
        ∂(hybridMeasure P X σ (k + 1)) := by
  let m : Fin n := ⟨n - 1 - k, by omega⟩
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set γ : Measure ℝ := gaussianReal 0 v
  let ν₁ : Fin n → Measure ℝ := fun i ↦ if (i : ℕ) < n - k then P.map (X i) else γ
  let ν₂ : Fin n → Measure ℝ := fun i ↦ if (i : ℕ) < n - (k + 1) then P.map (X i) else γ
  have hm₁ : ν₁ m = P.map (X m) := by dsimp [ν₁, m]; split_ifs <;> first | rfl | omega
  have hm₂ : ν₂ m = γ := by dsimp [ν₂, m]; split_ifs <;> first | rfl | omega
  have hrest (j : {i : Fin n // i ≠ m}) : ν₁ j.1 = ν₂ j.1 := by
    have hjne : (j.1 : ℕ) ≠ n - 1 - k := fun h ↦ j.2 (Fin.ext h)
    dsimp [ν₁, ν₂]; split_ifs <;> first | rfl | omega
  let α : ({i : Fin n // i ≠ m} → ℝ) → ℝ := fun w ↦ ∑ i : {j : Fin n // j ≠ m}, B i.1 m * w i
  let β : ({i : Fin n // i ≠ m} → ℝ) → ℝ :=
    fun w ↦ lam * ∑ i : {j : Fin n // j ≠ m}, ∑ j : {j : Fin n // j ≠ m}, B i.1 j.1 * w i * w j
  have hα : Measurable α := by fun_prop
  have hβ : Measurable β := by fun_prop
  let φ : ℝ × ({i : Fin n // i ≠ m} → ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (2 * lam * p.1 * α p.2 + β p.2))
  have hφ : Measurable φ := by fun_prop
  have hsplit_eq (z : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B i j * z i * z j)) =
        φ (Equiv.piSplitAt m (fun _ : Fin n ↦ ℝ) z) := by
    dsimp [φ, α, β]
    rw [hollow_symm_quad_split hSymm hDiag lam m z]
    rfl
  simp_rw [hybridMeasure_def, hsplit_eq]
  change ∫⁻ z, φ (Equiv.piSplitAt m (fun _ : Fin n ↦ ℝ) z) ∂(Measure.pi ν₁) ≤
    ∫⁻ z, φ (Equiv.piSplitAt m (fun _ : Fin n ↦ ℝ) z) ∂(Measure.pi ν₂)
  rw [(TauCeti.measurePreserving_piSplitAt ν₁ m).lintegral_comp hφ,
    (TauCeti.measurePreserving_piSplitAt ν₂ m).lintegral_comp hφ]
  let Q : Measure ({i : Fin n // i ≠ m} → ℝ) := Measure.pi fun j : {i : Fin n // i ≠ m} ↦ ν₂ j.1
  have hQ_eq : (Measure.pi fun j : {i : Fin n // i ≠ m} ↦ ν₁ j.1) = Q := by
    dsimp [Q]; congr 1; funext j; exact hrest j
  rw [hm₁, hm₂, hQ_eq]
  have hsub_id : HasSubgaussianMGF id v (P.map (X m)) :=
    (HasSubgaussianMGF.id_map_iff (hX m).aemeasurable).mpr (hX m)
  exact single_coord_bilinear_lintegral_le hsub_id hα hβ lam

private lemma hollow_hybrid_lintegral_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {σ : ℝ}
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hSymm : B.IsSymm) (hDiag : ∀ i, B i i = 0)
    (lam : ℝ) {k : ℕ} (hk : k ≤ n) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B i j * z i * z j))
        ∂(hybridMeasure P X σ 0) ≤
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B i j * z i * z j))
        ∂(hybridMeasure P X σ k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih (Nat.le_of_succ_le hk)).trans
      (hollow_hybrid_step_lintegral_le hX hSymm hDiag lam hk)

/-! ### 4. Full off-diagonal and hollow Gaussian MGF comparison -/

/-- **Unconditional Lebesgue-integral comparison for symmetric hollow quadratic forms**: for any
finite index type `ι`, symmetric hollow matrix `B`, mutually independent `σ ^ 2`-sub-Gaussian
random variables `X` on `(Ω, P)`, mutually independent `N(0, σ ^ 2)` Gaussian variables `G` on
`(Ω', P')`, and `lam : ℝ`, the `ENNReal` exponential moment of `quadForm B X` is bounded by that
of `quadForm B G`. -/
theorem lintegral_exp_quadForm_hollow_le_gaussian {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {B : Matrix ι ι ℝ} (hSymm : B.IsSymm) (hDiag : ∀ i, B i i = 0)
    {X : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadForm B X ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (Real.exp (lam * quadForm B G ω')) ∂P' := by
  classical
  have : IsProbabilityMeasure P := hindepX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hindepG.isProbabilityMeasure
  let n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let X' : Fin n → Ω → ℝ := fun k ↦ X (e k)
  let G' : Fin n → Ω' → ℝ := fun k ↦ G (e k)
  let B' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ B (e k) (e l)
  have hindepX' : iIndepFun X' P := hindepX.precomp e.injective
  have hX' : ∀ k, HasSubgaussianMGF (X' k) ⟨σ ^ 2, sq_nonneg σ⟩ P := fun k ↦ hX (e k)
  have hindepG' : iIndepFun G' P' := hindepG.precomp e.injective
  have hG' : ∀ k, HasLaw (G' k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P' := fun k ↦ hG (e k)
  have hSymm' : B'.IsSymm := by
    ext k l; simpa [B', Matrix.transpose_apply] using congr_fun₂ hSymm (e k) (e l)
  have hDiag' : ∀ k, B' k k = 0 := fun k ↦ hDiag (e k)
  have hqX (ω : Ω) : quadForm B X ω = quadForm B' X' ω := by
    simp only [quadForm_def, B', X', Matrix.of_apply]
    rw [← e.sum_comp (fun i ↦ ∑ j : ι, B i j * X i ω * X j ω)]
    exact Finset.sum_congr rfl fun k _ ↦
      (e.sum_comp (fun j ↦ B (e k) j * X (e k) ω * X j ω)).symm
  have hqG (ω' : Ω') : quadForm B G ω' = quadForm B' G' ω' := by
    simp only [quadForm_def, B', G', Matrix.of_apply]
    rw [← e.sum_comp (fun i ↦ ∑ j : ι, B i j * G i ω' * G j ω')]
    exact Finset.sum_congr rfl fun k _ ↦
      (e.sum_comp (fun j ↦ B (e k) j * G (e k) ω' * G j ω')).symm
  let ψ : (Fin n → ℝ) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp (lam * ∑ i, ∑ j, B' i j * z i * z j))
  have hψ : Measurable ψ := by fun_prop
  have hmX' : AEMeasurable (fun ω (k : Fin n) ↦ X' k ω) P :=
    AEMeasurable.of_eval fun k ↦ (hX' k).aemeasurable
  have hmG' : AEMeasurable (fun ω' (k : Fin n) ↦ G' k ω') P' :=
    AEMeasurable.of_eval fun k ↦ (hG' k).aemeasurable
  have hLHS : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadForm B X ω)) ∂P =
      ∫⁻ z, ψ z ∂(hybridMeasure P X' σ 0) := by
    simp_rw [hqX, quadForm_def, hybridMeasure_zero,
      ← hindepX'.map_fun_eq_pi_map (fun k ↦ (hX' k).aemeasurable)]
    exact (lintegral_map' hψ.aemeasurable hmX').symm
  have hRHS : ∫⁻ ω', ENNReal.ofReal (Real.exp (lam * quadForm B G ω')) ∂P' =
      ∫⁻ z, ψ z ∂(hybridMeasure P X' σ n) := by
    have hmapG : P'.map (fun ω' (k : Fin n) ↦ G' k ω') =
        Measure.pi (fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
      rw [hindepG'.map_fun_eq_pi_map (fun k ↦ (hG' k).aemeasurable)]
      congr 1; funext k; exact (hG' k).map_eq
    simp_rw [hqG, quadForm_def, hybridMeasure_self, ← hmapG]
    exact (lintegral_map' hψ.aemeasurable hmG').symm
  rw [hLHS, hRHS]
  exact hollow_hybrid_lintegral_le_of_le hX' hSymm' hDiag' lam le_rfl

/-- **Unconditional Lebesgue-integral comparison for off-diagonal quadratic forms**: for any
symmetric matrix `A`, mutually independent `σ ^ 2`-sub-Gaussian variables `X`, mutually
independent `N(0, σ ^ 2)` Gaussian variables `G`, and `lam : ℝ`, the `ENNReal` exponential moment
of `quadForm A.offDiagPart X` is bounded by that of `quadForm A.offDiagPart G`. -/
theorem lintegral_exp_quadForm_offDiag_le_gaussian {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {X : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadForm A.offDiagPart X ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (Real.exp (lam * quadForm A.offDiagPart G ω')) ∂P' :=
  lintegral_exp_quadForm_hollow_le_gaussian (isSymm_offDiagPart hA)
    (Matrix.offDiagPart_apply_diag A) hindepX hX hindepG hG lam

/-- **Bochner MGF comparison for symmetric hollow quadratic forms**: whenever the Gaussian
reference exponential moment `exp (lam * quadForm B G)` is `P'`-integrable, the sub-Gaussian
hollow quadratic form `exp (lam * quadForm B X)` is `P`-integrable and satisfies the expectation
bound `∫ exp (lam * quadForm B X) ∂P ≤ ∫ exp (lam * quadForm B G) ∂P'`. -/
theorem mgf_quadForm_hollow_le_gaussian {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {B : Matrix ι ι ℝ} (hSymm : B.IsSymm) (hDiag : ∀ i, B i i = 0)
    {X : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (lam : ℝ) (hint : Integrable (fun ω' ↦ Real.exp (lam * quadForm B G ω')) P') :
    Integrable (fun ω ↦ Real.exp (lam * quadForm B X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm B X ω) ∂P ≤ ∫ ω', Real.exp (lam * quadForm B G ω') ∂P' := by
  have hm : AEMeasurable (fun ω ↦ Real.exp (lam * quadForm B X ω)) P := by
    simp_rw [quadForm_def]
    exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (((hX i).aemeasurable.const_mul (B i j)).mul (hX j).aemeasurable)).const_mul lam).exp
  exact integrable_and_integral_exp_le_of_lintegral_le hm
    (lintegral_exp_quadForm_hollow_le_gaussian hSymm hDiag hindepX hX hindepG hG lam) hint

/-- **Bochner MGF comparison for off-diagonal quadratic forms**: whenever the Gaussian reference
exponential moment `exp (lam * quadForm A.offDiagPart G)` is `P'`-integrable, the sub-Gaussian
off-diagonal quadratic form `exp (lam * quadForm A.offDiagPart X)` is `P`-integrable and bounded
in expectation by `∫ exp (lam * quadForm A.offDiagPart G) ∂P'`. -/
theorem mgf_quadForm_offDiag_le_gaussian {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {X : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (lam : ℝ) (hint : Integrable (fun ω' ↦ Real.exp (lam * quadForm A.offDiagPart G ω')) P') :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart X ω) ∂P ≤
        ∫ ω', Real.exp (lam * quadForm A.offDiagPart G ω') ∂P' :=
  mgf_quadForm_hollow_le_gaussian (isSymm_offDiagPart hA) (Matrix.offDiagPart_apply_diag A)
    hindepX hX hindepG hG lam hint

/-- **Operator-norm exponential integrability for Gaussian quadratic forms**: for any symmetric
matrix `B` and mutually independent `N(0, σ ^ 2)` Gaussian variables `G`, whenever
`2 * σ ^ 2 * ‖B‖ * |lam| < 1`, the exponential moment `exp (lam * quadForm B G)` is integrable. -/
theorem integrable_exp_quadForm_gaussian_of_opNorm {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'} {B : Matrix ι ι ℝ} (hSymm : B.IsSymm)
    {G : ι → Ω' → ℝ} {σ : ℝ} (hindepG : iIndepFun G P')
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    {lam : ℝ} (hlam : 2 * σ ^ 2 * ‖B‖ * |lam| < 1) :
    Integrable (fun ω' ↦ Real.exp (lam * quadForm B G ω')) P' := by
  have : IsProbabilityMeasure P' := hindepG.isProbabilityMeasure
  have hHerm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  have heig_lt (k : ι) : 2 * (lam * σ ^ 2) * hHerm.eigenvalues k < 1 := by
    have hnorm : |hHerm.eigenvalues k| ≤ ‖B‖ := by
      have h1 := norm_le_pi_norm hHerm.eigenvalues k
      rwa [← hHerm.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
    have hprod : (lam * σ ^ 2) * hHerm.eigenvalues k ≤ σ ^ 2 * ‖B‖ * |lam| := by
      calc (lam * σ ^ 2) * hHerm.eigenvalues k
          ≤ |(lam * σ ^ 2) * hHerm.eigenvalues k| := le_abs_self _
        _ = σ ^ 2 * |hHerm.eigenvalues k| * |lam| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ)]; ring
        _ ≤ σ ^ 2 * ‖B‖ * |lam| := by gcongr
    linarith
  set γ₁ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = γ₁.map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
    congr 1; funext z; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hint_std : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp ((lam * σ ^ 2) * inner ℝ x (B.toEuclideanLin x))) (γ₁.map (WithLp.toLp 2)) :=
    hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
      hHerm (lam * σ ^ 2)).mpr heig_lt
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hint_γ₁ : Integrable (fun z : ι → ℝ ↦
      Real.exp ((lam * σ ^ 2) * inner ℝ (WithLp.toLp 2 z)
        (B.toEuclideanLin (WithLp.toLp 2 z)))) γ₁ :=
    (integrable_map_measure hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp hint_std
  have hquad_scale (z : ι → ℝ) :
      lam * (∑ i : ι, ∑ j : ι, B i j * (σ * z i) * (σ * z j)) =
        (lam * σ ^ 2) * inner ℝ (WithLp.toLp 2 z) (B.toEuclideanLin (WithLp.toLp 2 z)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let scaleMap : (ι → ℝ) → (ι → ℝ) := fun z i ↦ σ * z i
  have hmeas_scale : Measurable scaleMap := by fun_prop
  have hmap_scale : γ₁.map scaleMap =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    have h1 : γ₁.map scaleMap = Measure.pi (fun _ : ι ↦ (gaussianReal 0 1).map (σ * ·)) :=
      Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ).aemeasurable
    rw [h1]; congr 1; funext _
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  let fquad : (ι → ℝ) → ℝ := fun w ↦ Real.exp (lam * ∑ i : ι, ∑ j : ι, B i j * w i * w j)
  have hfquad : Measurable fquad := by fun_prop
  have hint_pi : Integrable fquad
      (Measure.pi fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    rw [← hmap_scale, integrable_map_measure hfquad.aestronglyMeasurable hmeas_scale.aemeasurable]
    simpa [Function.comp_def, fquad, scaleMap, hquad_scale] using hint_γ₁
  have hmG : AEMeasurable (fun ω' (i : ι) ↦ G i ω') P' :=
    AEMeasurable.of_eval fun i ↦ (hG i).aemeasurable
  have hmapG : P'.map (fun ω' (i : ι) ↦ G i ω') =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    rw [hindepG.map_fun_eq_pi_map (fun i ↦ (hG i).aemeasurable)]
    congr 1; funext i; exact (hG i).map_eq
  rw [← hmapG, integrable_map_measure hfquad.aestronglyMeasurable hmG] at hint_pi
  simpa [Function.comp_def, fquad, quadForm_def] using hint_pi

/-- **Off-diagonal quadratic-form MGF Gaussian comparison on the operator-norm domain**: whenever
`2 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| < 1`, both `exp (lam * quadForm A.offDiagPart X)` and
`exp (lam * quadForm A.offDiagPart G)` are integrable and the sub-Gaussian MGF is bounded by the
Gaussian MGF. -/
theorem mgf_quadForm_offDiag_le_gaussian_of_opNorm {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {X : ι → Ω → ℝ} {G : ι → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    {lam : ℝ} (hlam : 2 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| < 1) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart X ω) ∂P ≤
        ∫ ω', Real.exp (lam * quadForm A.offDiagPart G ω') ∂P' :=
  mgf_quadForm_offDiag_le_gaussian hA hindepX hX hindepG hG lam
    (integrable_exp_quadForm_gaussian_of_opNorm (isSymm_offDiagPart hA) hindepG hG hlam)

/-! ### 5. Upper-triangular `Fin n` formulation -/

private lemma quadForm_offDiagPart_eq_two_mul_sum_Iio {Ω : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (X : Fin n → Ω → ℝ) (ω : Ω) :
    quadForm A.offDiagPart X ω =
      2 * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω := by
  let f : Fin n → Fin n → ℝ := fun i j ↦ A i j * X i ω * X j ω
  have hfsymm (i j : Fin n) : f j i = f i j := by
    dsimp [f]
    have hij : A j i = A i j := by simpa [Matrix.transpose_apply] using congr_fun₂ hA i j
    rw [hij]; ring
  have hsplit (i j : Fin n) : A.offDiagPart i j * X i ω * X j ω =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [Matrix.offDiagPart_apply_of_ne A hij.ne, hij, hij.asymm, f]
    · simp
    · simp [Matrix.offDiagPart_apply_of_ne A hji.ne', hji, hji.asymm, f]
  rw [quadForm_def]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap1 : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ j : Fin n, ∑ i : Fin n, if i < j then f i j else 0 := Finset.sum_comm
  have hswap2 : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ j : Fin n, ∑ i : Fin n, if i < j then f i j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      by_cases hij : i < j <;> simp [hij, hfsymm j i]
  rw [hswap1, hswap2, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIio : (∑ i : Fin n, if i < j then f i j else 0) = ∑ i ∈ Finset.Iio j, f i j := by
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  rw [hIio, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; ring

/-- **Upper-triangular hollow quadratic-form Gaussian comparison**: on `Fin n`, for any symmetric
matrix `A`, mutually independent `σ ^ 2`-sub-Gaussian variables `X`, and mutually independent
`N(0, σ ^ 2)` Gaussian variables `G`, whenever `exp (lam * quadForm A.offDiagPart G)` is
`P'`-integrable, `exp (2 * lam * ∑ j, X j * ∑ i ∈ Finset.Iio j, A i j * X i)` is `P`-integrable
and bounded in expectation by `∫ ω', exp (lam * quadForm A.offDiagPart G ω') ∂P'`. -/
theorem mgf_two_mul_sum_lt_le_gaussian {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {X : Fin n → Ω → ℝ} {G : Fin n → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (lam : ℝ) (hint : Integrable (fun ω' ↦ Real.exp (lam * quadForm A.offDiagPart G ω')) P') :
    Integrable (fun ω ↦
        Real.exp (2 * lam * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω)) P ∧
      ∫ ω, Real.exp (2 * lam * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω) ∂P ≤
        ∫ ω', Real.exp (lam * quadForm A.offDiagPart G ω') ∂P' := by
  have heq (ω : Ω) :
      2 * lam * (∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω) =
        lam * quadForm A.offDiagPart X ω := by
    rw [quadForm_offDiagPart_eq_two_mul_sum_Iio hA X ω]; ring
  simp_rw [heq]
  exact mgf_quadForm_offDiag_le_gaussian hA hindepX hX hindepG hG lam hint

/-- **Upper-triangular hollow quadratic-form Gaussian comparison on the operator-norm domain**:
whenever `2 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| < 1`, the upper-triangular exponential moment on
`Fin n` is integrable and bounded by the corresponding Gaussian off-diagonal MGF. -/
theorem mgf_two_mul_sum_lt_le_gaussian_of_opNorm {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {X : Fin n → Ω → ℝ} {G : Fin n → Ω' → ℝ} {σ : ℝ}
    (hindepX : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (hindepG : iIndepFun G P') (hG : ∀ i, HasLaw (G i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    {lam : ℝ} (hlam : 2 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| < 1) :
    Integrable (fun ω ↦
        Real.exp (2 * lam * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω)) P ∧
      ∫ ω, Real.exp (2 * lam * ∑ j : Fin n, X j ω * ∑ i ∈ Finset.Iio j, A i j * X i ω) ∂P ≤
        ∫ ω', Real.exp (lam * quadForm A.offDiagPart G ω') ∂P' :=
  mgf_two_mul_sum_lt_le_gaussian hA hindepX hX hindepG hG lam
    (integrable_exp_quadForm_gaussian_of_opNorm (isSymm_offDiagPart hA) hindepG hG hlam)

end Papers.arxiv_2509_00881
