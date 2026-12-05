module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16032.Defs
public import TauCeti.Topology.PL.Map
import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Interval

/-!
# Surrogate Functional Decoupling and Piecewise-Linear Minimizer Lemmas

This module proves the exact row-decoupling identities and unique rowwise proximal minimizer
characterization for the CUR surrogate functional, together with the three piecewise-linear
convexity and strong-optimality lemmas from Section 4.2 of Linehan and Balan (`arXiv:2505.16032v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_16032.surrogateObjective_eq_trace_form`,
  `Papers.arxiv_2505_16032.surrogateObjective_eq_row_sum`,
  `Papers.arxiv_2505_16032.surrogateObjective_eq_sum_linftyProxObjective`: trace, rowwise inner
  product, and completed-square proximal sum decompositions of `surrogateObjective`.
* `Papers.arxiv_2505_16032.isMinOn_surrogateObjective_iff_eq_surrogateStep`: characterization of
  the unique global minimizer of `W ↦ surrogateObjective X lamC μ W Z` as
  `surrogateStep X μ lamC Z`.
* `Papers.arxiv_2505_16032.convexOn_and_strictConvexOn_of_add_sq_of_isPiecewiseAffineOn`:
  convexity of a piecewise-affine summand `f₁` and strict convexity of `f(x) = f₁(x) + α x^2` when
  `f` is convex on `(a, b)` and `0 < α`.
* `Papers.arxiv_2505_16032.nonneg_of_add_half_sq_nonneg_of_isPiecewiseAffineOn`: nonnegativity of
  a continuous, piecewise-affine, convex function `F` on `(a, b)` with `0 ∈ (a, b)`, `F(0) = 0`,
  and `F(t) + (1/2) t^2 ≥ 0`.
* `Papers.arxiv_2505_16032.isPiecewiseAffineOn_norm_add_smul`: piecewise affineness of the line
  restriction `t ↦ ‖w + t • u‖_∞` on `ℝ`.
* `Papers.arxiv_2505_16032.surrogateObjective_add_eq`,
  `Papers.arxiv_2505_16032.linftyProxObjective_directional_nonneg`,
  `Papers.arxiv_2505_16032.surrogateObjective_add_ge`,
  `Papers.arxiv_2505_16032.surrogateObjective_surrogateStep_add_ge`,
  `Papers.arxiv_2505_16032.rowSurrogateObjective_rowSurrogateStep_add_ge`: quadratic growth bound
  at the surrogate minimizer for both column-selection and row-selection surrogate functionals.

## Source correspondence

* Section 3.2 (`main.tex:246-268`): trace and row-sum decoupling of `\widehat{J}(W, Z)` and
  rowwise proximal minimization.
* Section 4.2 (`main.tex:503-534`): Lemma 4.8.
* Section 4.2 (`main.tex:536-547`): Lemma 4.9.
* Section 4.2 (`main.tex:549-615`): Lemma 4.10 and its
  row-selection counterpart (`main.tex:294, 345`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix Filter Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Bilinear Surrogate Decoupling and Unique Column Surrogate Minimizer -/

section SurrogateDecoupling

private theorem frobenius_inner_eq_trace_mul_transpose {r s : Type*} [Fintype r] [Fintype s]
    (W Z : Matrix r s ℝ) : ⟪W, Z⟫_ℝ = (W * Zᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.trace_transpose, transpose_mul, transpose_transpose, Matrix.trace_mul_comm]

private theorem frobenius_inner_mul_three {p q r s : Type*}
    [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (B : Matrix p q ℝ) (P : Matrix p r ℝ) (W : Matrix r s ℝ) (Q : Matrix s q ℝ) :
    ⟪B, P * W * Q⟫_ℝ = (W * (Q * Bᵀ * P)).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  have h1 : Bᵀ * (P * W * Q) = (Bᵀ * P) * (W * Q) := by simp [Matrix.mul_assoc]
  have h2 : (W * Q) * (Bᵀ * P) = W * (Q * Bᵀ * P) := by simp [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

private theorem general_surrogate_trace_eq {p q r s : Type*}
    [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (B : Matrix p q ℝ) (P : Matrix p r ℝ) (Q : Matrix s q ℝ) (lam μ : ℝ) (W Z : Matrix r s ℝ) :
    ‖B - P * W * Q‖ ^ 2 + lam * rowLinftyPenalty W +
        μ * ‖W - Z‖ ^ 2 - ‖P * W * Q - P * Z * Q‖ ^ 2 =
      μ * ‖W‖ ^ 2 - 2 * (W * (μ • Zᵀ + Q * Bᵀ * P - Q * Qᵀ * Zᵀ * Pᵀ * P)).trace +
        lam * rowLinftyPenalty W + ‖B‖ ^ 2 + μ * ‖Z‖ ^ 2 - ‖P * Z * Q‖ ^ 2 := by
  rw [norm_sub_sq_real B (P * W * Q), norm_sub_sq_real W Z,
    norm_sub_sq_real (P * W * Q) (P * Z * Q), real_inner_comm (P * Z * Q) (P * W * Q),
    frobenius_inner_eq_trace_mul_transpose W Z, frobenius_inner_mul_three B P W Q,
    frobenius_inner_mul_three (P * Z * Q) P W Q]
  have htr : (P * Z * Q)ᵀ = Qᵀ * Zᵀ * Pᵀ := by simp [transpose_mul, Matrix.mul_assoc]
  have hmul : Q * (Qᵀ * Zᵀ * Pᵀ) * P = Q * Qᵀ * Zᵀ * Pᵀ * P := by simp [Matrix.mul_assoc]
  rw [htr, hmul]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

private theorem frobenius_norm_sq_eq_sum_row_toLp_sq {r s : Type*} [Fintype r] [Fintype s]
    (W : Matrix r s ℝ) : ‖W‖ ^ 2 = ∑ i : r, ‖WithLp.toLp 2 (W i)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem trace_mul_eq_sum_row_inner {r s : Type*} [Fintype r] [Fintype s]
    (W : Matrix r s ℝ) (L : Matrix s r ℝ) :
    (W * L).trace = ∑ i : r, ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 (Lᵀ i)⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem general_surrogate_row_sum_eq {p q r s : Type*}
    [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (B : Matrix p q ℝ) (P : Matrix p r ℝ) (Q : Matrix s q ℝ) (lam μ : ℝ) (W Z : Matrix r s ℝ) :
    let L := μ • Zᵀ + Q * Bᵀ * P - Q * Qᵀ * Zᵀ * Pᵀ * P
    ‖B - P * W * Q‖ ^ 2 + lam * rowLinftyPenalty W +
        μ * ‖W - Z‖ ^ 2 - ‖P * W * Q - P * Z * Q‖ ^ 2 =
      (∑ i : r, (μ * ‖WithLp.toLp 2 (W i)‖ ^ 2 -
        2 * ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 (Lᵀ i)⟫_ℝ + lam * ‖W i‖)) +
        ‖B‖ ^ 2 + μ * ‖Z‖ ^ 2 - ‖P * Z * Q‖ ^ 2 := by
  intro L
  rw [general_surrogate_trace_eq B P Q lam μ W Z, frobenius_norm_sq_eq_sum_row_toLp_sq W,
    trace_mul_eq_sum_row_inner W L, rowLinftyPenalty_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private theorem row_quad_eq_two_mul_linftyProxObjective {s : Type*} [Fintype s]
    (lam : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (w ℓ : s → ℝ) :
    μ * ‖WithLp.toLp 2 w‖ ^ 2 - 2 * ⟪WithLp.toLp 2 w, WithLp.toLp 2 ℓ⟫_ℝ + lam * ‖w‖ =
      2 * μ * linftyProxObjective (lam / (2 * μ)) (μ⁻¹ • ℓ) w -
        μ⁻¹ * ‖WithLp.toLp 2 ℓ‖ ^ 2 := by
  rw [linftyProxObjective_def]
  have hsub : WithLp.toLp 2 (w - μ⁻¹ • ℓ) = WithLp.toLp 2 w - μ⁻¹ • WithLp.toLp 2 ℓ := by
    ext j; simp
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hμ]
  ring

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Trace-form expansion of the surrogate functional `surrogateObjective X lamC μ W Z`, canceling
`‖X * W * X‖_F^2` identically via the auxiliary matrix `surrogateAuxMatrix X μ Z`. -/
theorem surrogateObjective_eq_trace_form (X : Matrix m n ℝ) (lamC μ : ℝ)
    (W Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z =
      μ * ‖W‖ ^ 2 - 2 * (W * surrogateAuxMatrix X μ Z).trace + lamC * rowLinftyPenalty W +
        ‖X‖ ^ 2 + μ * ‖Z‖ ^ 2 - ‖X * Z * X‖ ^ 2 := by
  rw [surrogateObjective_def, surrogateAuxMatrix_def]
  exact general_surrogate_trace_eq X X X lamC μ W Z

/-- Row-decoupled Euclidean inner-product decomposition of `surrogateObjective X lamC μ W Z`. -/
theorem surrogateObjective_eq_row_sum (X : Matrix m n ℝ) (lamC μ : ℝ)
    (W Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z =
      (∑ i : n, (μ * ‖WithLp.toLp 2 (W i)‖ ^ 2 -
        2 * ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 ((surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ +
        lamC * ‖W i‖)) +
        ‖X‖ ^ 2 + μ * ‖Z‖ ^ 2 - ‖X * Z * X‖ ^ 2 := by
  rw [surrogateObjective_def, surrogateAuxMatrix_def]
  exact general_surrogate_row_sum_eq X X X lamC μ W Z

/-- Completed-square decomposition expressing `surrogateObjective X lamC μ W Z` as a positive
multiple of the sum of rowwise `ℓ_∞` proximal objectives plus terms independent of `W`. -/
theorem surrogateObjective_eq_sum_linftyProxObjective (X : Matrix m n ℝ) (lamC : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (W Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z =
      2 * μ * (∑ i : n, linftyProxObjective (lamC / (2 * μ))
        (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) (W i)) -
        μ⁻¹ * ‖surrogateAuxMatrix X μ Z‖ ^ 2 +
        ‖X‖ ^ 2 + μ * ‖Z‖ ^ 2 - ‖X * Z * X‖ ^ 2 := by
  rw [surrogateObjective_eq_row_sum]
  have hsum :
      (∑ i : n, (μ * ‖WithLp.toLp 2 (W i)‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 ((surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ +
          lamC * ‖W i‖)) =
        2 * μ * (∑ i : n, linftyProxObjective (lamC / (2 * μ))
          (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) (W i)) -
          μ⁻¹ * ‖surrogateAuxMatrix X μ Z‖ ^ 2 := by
    trans ∑ i : n,
        (2 * μ * linftyProxObjective (lamC / (2 * μ))
          (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) (W i) -
          μ⁻¹ * ‖WithLp.toLp 2 ((surrogateAuxMatrix X μ Z)ᵀ i)‖ ^ 2)
    · exact Finset.sum_congr rfl fun i _ ↦
        row_quad_eq_two_mul_linftyProxObjective lamC hμ (W i) ((surrogateAuxMatrix X μ Z)ᵀ i)
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← frobenius_norm_sq_eq_sum_row_toLp_sq, Matrix.frobenius_norm_transpose]
  rw [hsum]

/-- For `0 < μ` and `0 ≤ lamC`, `surrogateStep X μ lamC Z` is the unique global minimizer of
`Y ↦ surrogateObjective X lamC μ Y Z` on `Matrix n m ℝ`. -/
theorem isMinOn_surrogateObjective_iff_eq_surrogateStep (X : Matrix m n ℝ)
    {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC) (W Z : Matrix n m ℝ) :
    IsMinOn (fun Y : Matrix n m ℝ ↦ surrogateObjective X lamC μ Y Z) Set.univ W ↔
      W = surrogateStep X μ lamC Z := by
  let α : ℝ := lamC / (2 * μ)
  have hα : 0 ≤ α := div_nonneg hlam (by positivity)
  let x : n → m → ℝ := fun i ↦ μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i
  have hS_row : ∀ i : n, ∀ y : m → ℝ,
      linftyProxObjective α (x i) (surrogateStep X μ lamC Z i) ≤
        linftyProxObjective α (x i) y :=
    fun i y ↦ isMinOn_surrogateStep_row X hμ hlam Z i (Set.mem_univ y)
  have hS_min : IsMinOn (fun Y : Matrix n m ℝ ↦ surrogateObjective X lamC μ Y Z) Set.univ
      (surrogateStep X μ lamC Z) := by
    intro Y _
    change surrogateObjective X lamC μ (surrogateStep X μ lamC Z) Z ≤
      surrogateObjective X lamC μ Y Z
    rw [surrogateObjective_eq_sum_linftyProxObjective X lamC hμ.ne',
      surrogateObjective_eq_sum_linftyProxObjective X lamC hμ.ne']
    have hmul : 2 * μ * (∑ i : n, linftyProxObjective α (x i) (surrogateStep X μ lamC Z i)) ≤
        2 * μ * ∑ i : n, linftyProxObjective α (x i) (Y i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hS_row i (Y i)) (by positivity)
    linarith
  refine ⟨fun hW ↦ ?_, fun hEq ↦ hEq ▸ hS_min⟩
  have hWS : surrogateObjective X lamC μ W Z ≤
      surrogateObjective X lamC μ (surrogateStep X μ lamC Z) Z := hW (Set.mem_univ _)
  rw [surrogateObjective_eq_sum_linftyProxObjective X lamC hμ.ne',
    surrogateObjective_eq_sum_linftyProxObjective X lamC hμ.ne'] at hWS
  have hsum_le : (∑ i : n, linftyProxObjective α (x i) (W i)) ≤
      ∑ i : n, linftyProxObjective α (x i) (surrogateStep X μ lamC Z i) :=
    le_of_mul_le_mul_left (a := 2 * μ) (by linarith) (by positivity)
  have hsum_eq : (∑ i : n, linftyProxObjective α (x i) (surrogateStep X μ lamC Z i)) =
      ∑ i : n, linftyProxObjective α (x i) (W i) :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hS_row i (W i)) hsum_le
  have hrow_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hS_row i (W i)).mp hsum_eq
  ext i j
  have hWi_min : IsMinOn (linftyProxObjective α (x i)) Set.univ (W i) := fun y _ ↦ by
    change linftyProxObjective α (x i) (W i) ≤ linftyProxObjective α (x i) y
    rw [← hrow_eq i (Finset.mem_univ i)]
    exact hS_row i y
  have hWi_eq : W i = surrogateStep X μ lamC Z i := by
    rw [surrogateStep_row]
    exact (eq_linftyProx_iff_isMinOn hα).mpr hWi_min
  exact congrFun hWi_eq j

end SurrogateDecoupling

/-! ### 2. Piecewise-Affine Convexity and Nonnegativity Lemmas on Open Intervals -/

section PiecewiseAffineLemmas

private theorem continuousAffineMap_sub_apply (A : ℝ →ᴬ[ℝ] ℝ) (t s : ℝ) :
    A t - A s = A.contLinear 1 * (t - s) := by
  have h := A.contLinear_apply_vsub t s
  simp only [vsub_eq_sub] at h
  have hlin : A.contLinear (t - s) = (t - s) • A.contLinear 1 := by
    simpa using A.contLinear.map_smul (t - s) (1 : ℝ)
  rw [← h, hlin, smul_eq_mul, mul_comm]

private theorem continuousAffineMap_convex_combo (A : ℝ →ᴬ[ℝ] ℝ) {u v : ℝ} (huv : u + v = 1)
    (x y : ℝ) : A (u * x + v * y) = u * A x + v * A y := by
  have h1 := continuousAffineMap_sub_apply A (u * x + v * y) y
  have h2 := continuousAffineMap_sub_apply A x y
  have hv : v = 1 - u := by linarith
  have hdiff : u * x + v * y - y = u * (x - y) := by rw [hv]; ring
  have hmul : A.contLinear 1 * (u * (x - y)) = u * (A.contLinear 1 * (x - y)) := by ring
  rw [hdiff, hmul, ← h2] at h1
  calc
    A (u * x + v * y) = A y + u * (A x - A y) := eq_add_of_sub_eq' h1
    _ = u * A x + v * A y := by rw [hv]; ring

private theorem affine_piece_le_of_monotone_slopes {N : ℕ} {s : Fin (N + 2) → ℝ}
    {A : Fin (N + 1) → (ℝ →ᴬ[ℝ] ℝ)} (hs_mono : Monotone s)
    (hnode : ∀ i : Fin N, A i.castSucc (s i.succ.castSucc) = A i.succ (s i.succ.castSucc))
    (hslope : ∀ i : Fin N, (A i.castSucc).contLinear 1 ≤ (A i.succ).contLinear 1)
    {k : Fin (N + 1)} {t : ℝ} (ht : t ∈ Set.Icc (s k.castSucc) (s k.succ))
    (j : Fin (N + 1)) : A j t ≤ A k t := by
  have hadj : ∀ i : Fin N,
      A i.succ t - A i.castSucc t =
        ((A i.succ).contLinear 1 - (A i.castSucc).contLinear 1) * (t - s i.succ.castSucc) := by
    intro i
    linarith [continuousAffineMap_sub_apply (A i.succ) t (s i.succ.castSucc),
      continuousAffineMap_sub_apply (A i.castSucc) t (s i.succ.castSucc), hnode i]
  rcases le_or_gt j k with hjk | hkj
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val - j.val = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have hjeq : j = k := Fin.ext (by omega)
      rw [hjeq]
    | succ d ih =>
      let i : Fin N := ⟨j.val, by omega⟩
      have hicast : i.castSucc = j := Fin.ext rfl
      have hisucc_le : i.succ ≤ k := Fin.le_iff_val_le_val.mpr (by change j.val + 1 ≤ k.val; omega)
      have hnode_le_t : s i.succ.castSucc ≤ t :=
        (hs_mono (Fin.castSucc_le_castSucc_iff.mpr hisucc_le)).trans ht.1
      have hstep : A i.castSucc t ≤ A i.succ t := by
        have hnonneg := mul_nonneg (sub_nonneg.mpr (hslope i)) (sub_nonneg.mpr hnode_le_t)
        linarith [hadj i]
      rw [← hicast]
      exact hstep.trans (ih i.succ hisucc_le (by change k.val - (j.val + 1) = d; omega))
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val - k.val = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero => omega
    | succ d ih =>
      let i : Fin N := ⟨j.val - 1, by omega⟩
      have hisucc : i.succ = j := Fin.ext (by change (j.val - 1) + 1 = j.val; omega)
      have hk_le_icast : k ≤ i.castSucc :=
        Fin.le_iff_val_le_val.mpr (by change k.val ≤ j.val - 1; omega)
      have ht_le_node : t ≤ s i.succ.castSucc :=
        ht.2.trans (hs_mono (Fin.le_iff_val_le_val.mpr
          (by change k.val + 1 ≤ (j.val - 1) + 1; omega)))
      have hstep : A i.succ t ≤ A i.castSucc t := by
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hslope i))
          (sub_nonpos.mpr ht_le_node)
        linarith [hadj i]
      rw [← hisucc]
      rcases eq_or_lt_of_le hk_le_icast with hkeq | hklt
      · rwa [← hkeq] at hstep
      · exact hstep.trans (ih i.castSucc hklt (by change (j.val - 1) - k.val = d; omega))

/-- If `f` is convex on `(a, b)` and `f(x) = f₁(x) + α x^2` on `(a, b)` with `0 < α` and `f₁`
piecewise affine on `(a, b)`, then `f₁` is convex on `(a, b)` and `f` is strictly convex on
`(a, b)`. -/
theorem convexOn_and_strictConvexOn_of_add_sq_of_isPiecewiseAffineOn
    {a b α : ℝ} (hα : 0 < α) {f f₁ : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f)
    (hf₁ : TauCeti.IsPiecewiseAffineOn f₁ (Set.Ioo a b))
    (heq : ∀ x ∈ Set.Ioo a b, f x = f₁ x + α * x ^ 2) :
    ConvexOn ℝ (Set.Ioo a b) f₁ ∧ StrictConvexOn ℝ (Set.Ioo a b) f := by
  have hconv_seg : ∀ {x y : ℝ}, x ∈ Set.Ioo a b → y ∈ Set.Ioo a b → x < y →
      ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 →
        f₁ (u * x + v * y) ≤ u * f₁ x + v * f₁ y := by
    intro x y hx hy hxy u v hu hv huv
    have hsub_ab : Set.Icc x y ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hx.1 hy.2
    obtain ⟨N, s, A, hs, hA⟩ := (hf₁.mono hsub_ab).exists_strictIntervalSubdivision_eqOn hxy
    have hs_sub := hs.isIntervalSubdivision
    have hnode : ∀ i : Fin N, A i.castSucc (s i.succ.castSucc) = A i.succ (s i.succ.castSucc) := by
      intro i
      have hleft : s i.succ.castSucc ∈ Set.Icc (s i.castSucc.castSucc) (s i.castSucc.succ) := by
        rw [Fin.succ_castSucc]
        exact ⟨(hs.apply_castSucc_lt_succ i.castSucc).le, le_rfl⟩
      have hright : s i.succ.castSucc ∈ Set.Icc (s i.succ.castSucc) (s i.succ.succ) :=
        ⟨le_rfl, (hs.apply_castSucc_lt_succ i.succ).le⟩
      rw [← hA i.castSucc hleft, ← hA i.succ hright]
    have hslope : ∀ i : Fin N, (A i.castSucc).contLinear 1 ≤ (A i.succ).contLinear 1 := by
      intro i
      let p : ℝ := s i.succ.castSucc
      have hp_lt_left : s i.castSucc.castSucc < p := by
        simpa only [p, Fin.succ_castSucc] using hs.apply_castSucc_lt_succ i.castSucc
      have hp_lt_right : p < s i.succ.succ := hs.apply_castSucc_lt_succ i.succ
      let δ : ℝ := min (p - s i.castSucc.castSucc) (s i.succ.succ - p)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hp_lt_left) (sub_pos.mpr hp_lt_right)
      have hquad : ∀ h : ℝ, 0 < h → h < δ →
          0 ≤ ((A i.succ).contLinear 1 - (A i.castSucc).contLinear 1) * h + 2 * α * h ^ 2 := by
        intro h hh_pos hh_lt
        have hh_left : h < p - s i.castSucc.castSucc := hh_lt.trans_le (min_le_left _ _)
        have hh_right : h < s i.succ.succ - p := hh_lt.trans_le (min_le_right _ _)
        have hpm_cell : p - h ∈ Set.Icc (s i.castSucc.castSucc) (s i.castSucc.succ) := by
          rw [Fin.succ_castSucc]; exact ⟨by linarith, by linarith⟩
        have hpp_cell : p + h ∈ Set.Icc (s i.succ.castSucc) (s i.succ.succ) :=
          ⟨by linarith, by linarith⟩
        have hp_cell : p ∈ Set.Icc (s i.succ.castSucc) (s i.succ.succ) := ⟨le_rfl, hp_lt_right.le⟩
        have hpm_ab : p - h ∈ Set.Ioo a b :=
          hsub_ab ⟨(hs_sub.mem_Icc _).1.trans hpm_cell.1, hpm_cell.2.trans (hs_sub.mem_Icc _).2⟩
        have hpp_ab : p + h ∈ Set.Ioo a b :=
          hsub_ab ⟨(hs_sub.mem_Icc _).1.trans hpp_cell.1, hpp_cell.2.trans (hs_sub.mem_Icc _).2⟩
        have hp_ab : p ∈ Set.Ioo a b :=
          hsub_ab ⟨(hs_sub.mem_Icc _).1.trans hp_cell.1, hp_cell.2.trans (hs_sub.mem_Icc _).2⟩
        have hmid := hf.2 hpm_ab hpp_ab (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hmid_pt : (1 / 2 : ℝ) • (p - h) + (1 / 2 : ℝ) • (p + h) = p := by
          simp only [smul_eq_mul]; ring
        rw [hmid_pt] at hmid
        simp only [smul_eq_mul] at hmid
        rw [heq p hp_ab, heq (p - h) hpm_ab, heq (p + h) hpp_ab,
          hA i.castSucc hpm_cell, hA i.succ hpp_cell, hA i.succ hp_cell] at hmid
        linarith [hnode i, continuousAffineMap_sub_apply (A i.castSucc) (p - h) p,
          continuousAffineMap_sub_apply (A i.succ) (p + h) p]
      by_contra! hlt
      let gap : ℝ := (A i.castSucc).contLinear 1 - (A i.succ).contLinear 1
      have hgap_pos : 0 < gap := sub_pos.mpr hlt
      let m₀ : ℝ := min δ (gap / (2 * α))
      have hm₀_pos : 0 < m₀ := lt_min hδ_pos (by positivity)
      set h₀ : ℝ := (1 / 2 : ℝ) * m₀ with hh₀_def
      have hh₀_pos : 0 < h₀ := by positivity
      have hh₀_lt_δ : h₀ < δ := by
        have hm₀_le : m₀ ≤ δ := min_le_left _ _
        linarith
      have hh₀_lt_root : 2 * α * h₀ < gap := by
        have hm₀_le : m₀ ≤ gap / (2 * α) := min_le_right _ _
        have hle : h₀ < gap / (2 * α) := by linarith
        have hmul_lt := (lt_div_iff₀ (by positivity : 0 < 2 * α)).mp hle
        linarith
      have hq := hquad h₀ hh₀_pos hh₀_lt_δ
      have hneg : ((A i.succ).contLinear 1 - (A i.castSucc).contLinear 1) * h₀ +
          2 * α * h₀ ^ 2 < 0 := by
        have hfactor : ((A i.succ).contLinear 1 - (A i.castSucc).contLinear 1) * h₀ +
            2 * α * h₀ ^ 2 = h₀ * (2 * α * h₀ - gap) := by dsimp only [gap]; ring
        rw [hfactor]
        exact mul_neg_of_pos_of_neg hh₀_pos (sub_neg.mpr hh₀_lt_root)
      linarith
    have hsup : ∀ t ∈ Set.Icc x y,
        f₁ t = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N + 1) ↦ A j t) := by
      intro t ht
      rw [← hs_sub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at ht
      obtain ⟨k, htk⟩ := ht
      rw [hA k htk]
      exact le_antisymm
        (Finset.le_sup' (fun j : Fin (N + 1) ↦ A j t) (Finset.mem_univ k))
        (Finset.sup'_le _ _ fun j _ ↦
          affine_piece_le_of_monotone_slopes hs_sub.monotone hnode hslope htk j)
    have hcomb_mem : u * x + v * y ∈ Set.Icc x y := by
      have hv' : v = 1 - u := by linarith
      rw [hv']; exact ⟨by nlinarith, by nlinarith⟩
    rw [hsup (u * x + v * y) hcomb_mem]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [continuousAffineMap_convex_combo (A j) huv x y]
    have hAjx : A j x ≤ f₁ x := by
      rw [hsup x ⟨le_rfl, hxy.le⟩]
      exact Finset.le_sup' (fun k : Fin (N + 1) ↦ A k x) (Finset.mem_univ j)
    have hAjy : A j y ≤ f₁ y := by
      rw [hsup y ⟨hxy.le, le_rfl⟩]
      exact Finset.le_sup' (fun k : Fin (N + 1) ↦ A k y) (Finset.mem_univ j)
    exact add_le_add (mul_le_mul_of_nonneg_left hAjx hu) (mul_le_mul_of_nonneg_left hAjy hv)
  have hconv_f₁ : ConvexOn ℝ (Set.Ioo a b) f₁ := by
    refine ⟨convex_Ioo a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hconv_seg hx hy hxy hu hv huv
    · have hcomb : u * x + v * x = x := by linear_combination x * huv
      have hval : f₁ x = u * f₁ x + v * f₁ x := by linear_combination -f₁ x * huv
      rw [hcomb]; exact hval.le
    · rw [show u * x + v * y = v * y + u * x by ring,
        show u * f₁ x + v * f₁ y = v * f₁ y + u * f₁ x by ring]
      exact hconv_seg hy hx hyx hv hu (by linarith)
  refine ⟨hconv_f₁, convex_Ioo a b, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hcomb_ab : u • x + v • y ∈ Set.Ioo a b := (convex_Ioo a b) hx hy hu.le hv.le huv
  have hf₁_le := hconv_f₁.2 hx hy hu.le hv.le huv
  simp only [smul_eq_mul] at hcomb_ab hf₁_le ⊢
  rw [heq (u * x + v * y) hcomb_ab, heq x hx, heq y hy]
  have hsq_pos : 0 < α * (u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2) := by
    have hv' : v = 1 - u := by linarith
    have hident : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 = u * (1 - u) * (x - y) ^ 2 := by
      rw [hv']; ring
    rw [hident, ← hv']
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  linarith

/-- If `F` is continuous, piecewise affine, and convex on `(a, b)` with `0 ∈ (a, b)`, `F(0) = 0`,
and `F(t) + (1/2) t^2 ≥ 0` on `(a, b)`, then `F(t) ≥ 0` for all `t ∈ (a, b)`. -/
theorem nonneg_of_add_half_sq_nonneg_of_isPiecewiseAffineOn
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioo a b))
    (hF_pl : TauCeti.IsPiecewiseAffineOn F (Set.Ioo a b))
    (hF_conv : ConvexOn ℝ (Set.Ioo a b) F)
    (hF0 : F 0 = 0)
    (hf_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ F t + (1 / 2 : ℝ) * t ^ 2) :
    ∀ t ∈ Set.Ioo a b, 0 ≤ F t := by
  have hnhds : Set.Ioo a b ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds h0.1 h0.2
  obtain ⟨ε₀, hε₀_pos, A_left, A_right, hleft_eq, hright_eq⟩ :=
    hF_pl.isPLOn.exists_eqOn_Icc hnhds
  let ε : ℝ := min ε₀ ((1 / 2 : ℝ) * min (-a) b)
  have hmin_ab_pos : 0 < min (-a) b := lt_min (neg_pos.mpr h0.1) h0.2
  have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hIcc_sub : Set.Icc (-ε) ε ⊆ Set.Ioo a b := by
    have h1 : ε ≤ (1 / 2 : ℝ) * min (-a) b := min_le_right _ _
    have h2 : min (-a) b ≤ -a := min_le_left _ _
    have h3 : min (-a) b ≤ b := min_le_right _ _
    exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF_at0 : ContinuousAt F 0 := hF_cont.continuousAt hnhds
  have hA_left0 : A_left 0 = 0 := by
    have hmem : Set.Ioo (-ε) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (neg_lt_zero.mpr hε_pos)
    have hev : A_left =ᶠ[𝓝[<] (0 : ℝ)] F :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ (hleft_eq ⟨by linarith [hs.1], hs.2.le⟩).symm
    have ht1 : Tendsto A_left (𝓝[<] (0 : ℝ)) (𝓝 (F 0)) :=
      (hF_at0.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have ht2 : Tendsto A_left (𝓝[<] (0 : ℝ)) (𝓝 (A_left 0)) :=
      A_left.continuous.continuousAt.mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique ht2 ht1, hF0]
  have hA_right0 : A_right 0 = 0 := by
    have hmem : Set.Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε_pos
    have hev : A_right =ᶠ[𝓝[>] (0 : ℝ)] F :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ (hright_eq ⟨hs.1.le, by linarith [hs.2]⟩).symm
    have ht1 : Tendsto A_right (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
      (hF_at0.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have ht2 : Tendsto A_right (𝓝[>] (0 : ℝ)) (𝓝 (A_right 0)) :=
      A_right.continuous.continuousAt.mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique ht2 ht1, hF0]
  let mL : ℝ := A_left.contLinear 1
  let mR : ℝ := A_right.contLinear 1
  have hA_left_lin : ∀ s : ℝ, A_left s = mL * s := fun s ↦ by
    have h := continuousAffineMap_sub_apply A_left s 0
    rw [hA_left0, sub_zero, sub_zero] at h
    exact h
  have hA_right_lin : ∀ s : ℝ, A_right s = mR * s := fun s ↦ by
    have h := continuousAffineMap_sub_apply A_right s 0
    rw [hA_right0, sub_zero, sub_zero] at h
    exact h
  have hmL_nonpos : mL ≤ 0 := by
    by_contra! hmL_pos
    let s₀ : ℝ := -min ε mL
    have hs₀_neg : s₀ < 0 := neg_lt_zero.mpr (lt_min hε_pos hmL_pos)
    have hs₀_ge_ne : -ε ≤ s₀ := neg_le_neg (min_le_left _ _)
    have hs₀_ge_nm : -mL ≤ s₀ := neg_le_neg (min_le_right _ _)
    have hs₀_ab : s₀ ∈ Set.Ioo a b := hIcc_sub ⟨hs₀_ge_ne, by linarith⟩
    have hFs₀ : F s₀ = mL * s₀ := by rw [hleft_eq ⟨by linarith, hs₀_neg.le⟩, hA_left_lin]
    have hneg : F s₀ + (1 / 2 : ℝ) * s₀ ^ 2 < 0 := by
      rw [hFs₀, show mL * s₀ + (1 / 2 : ℝ) * s₀ ^ 2 = s₀ * (mL + (1 / 2 : ℝ) * s₀) by ring]
      exact mul_neg_of_neg_of_pos hs₀_neg (by linarith)
    linarith [hf_nonneg s₀ hs₀_ab]
  have hmR_nonneg : 0 ≤ mR := by
    by_contra! hmR_neg
    let s₀ : ℝ := min ε (-mR)
    have hs₀_pos : 0 < s₀ := lt_min hε_pos (neg_pos.mpr hmR_neg)
    have hs₀_le_e : s₀ ≤ ε := min_le_left _ _
    have hs₀_le_nm : s₀ ≤ -mR := min_le_right _ _
    have hs₀_ab : s₀ ∈ Set.Ioo a b := hIcc_sub ⟨by linarith, hs₀_le_e⟩
    have hFs₀ : F s₀ = mR * s₀ := by rw [hright_eq ⟨hs₀_pos.le, by linarith⟩, hA_right_lin]
    have hneg : F s₀ + (1 / 2 : ℝ) * s₀ ^ 2 < 0 := by
      rw [hFs₀, show mR * s₀ + (1 / 2 : ℝ) * s₀ ^ 2 = s₀ * (mR + (1 / 2 : ℝ) * s₀) by ring]
      exact mul_neg_of_pos_of_neg hs₀_pos (by linarith)
    linarith [hf_nonneg s₀ hs₀_ab]
  have hlocal_nonneg : ∀ s ∈ Set.Icc (-ε) ε, 0 ≤ F s := by
    intro s hs
    rcases le_total s 0 with hs0 | hs0
    · rw [hleft_eq ⟨by linarith [hs.1], hs0⟩, hA_left_lin]
      exact mul_nonneg_of_nonpos_of_nonpos hmL_nonpos hs0
    · rw [hright_eq ⟨hs0, by linarith [hs.2]⟩, hA_right_lin]
      exact mul_nonneg hmR_nonneg hs0
  intro t ht
  by_cases ht0 : t = 0
  · rw [ht0, hF0]
  · have tabs_pos : 0 < |t| := abs_pos.mpr ht0
    let θ : ℝ := min 1 (ε / |t|)
    have hθ_pos : 0 < θ := lt_min one_pos (div_pos hε_pos tabs_pos)
    have hθ_le_one : θ ≤ 1 := min_le_left _ _
    have hθ_le_div : θ ≤ ε / |t| := min_le_right _ _
    have hθt_abs : |θ * t| ≤ ε := by
      rw [abs_mul, abs_of_pos hθ_pos]
      exact (mul_le_mul_of_nonneg_right hθ_le_div tabs_pos.le).trans_eq
        (div_mul_cancel₀ ε tabs_pos.ne')
    have hconv_step := hF_conv.2 h0 ht (sub_nonneg.mpr hθ_le_one) hθ_pos.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, hF0] at hconv_step
    exact nonneg_of_mul_nonneg_right
      ((hlocal_nonneg (θ * t) (abs_le.mp hθt_abs)).trans hconv_step) hθ_pos

end PiecewiseAffineLemmas

/-! ### 3. Piecewise Affineness of Line Restrictions of `ℓ_∞` and Surrogate Quadratic Growth -/

section SurrogateQuadraticGrowth

private theorem row_quad_add_eq {s : Type*} [Fintype s] (lam : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (w h ℓ : s → ℝ) :
    μ * ‖WithLp.toLp 2 (w + h)‖ ^ 2 - 2 * ⟪WithLp.toLp 2 (w + h), WithLp.toLp 2 ℓ⟫_ℝ +
        lam * ‖w + h‖ =
      (μ * ‖WithLp.toLp 2 w‖ ^ 2 - 2 * ⟪WithLp.toLp 2 w, WithLp.toLp 2 ℓ⟫_ℝ + lam * ‖w‖) +
        (lam * (‖w + h‖ - ‖w‖) + 2 * μ * ⟪WithLp.toLp 2 h, WithLp.toLp 2 (w - μ⁻¹ • ℓ)⟫_ℝ) +
        μ * ‖WithLp.toLp 2 h‖ ^ 2 := by
  have hadd : WithLp.toLp 2 (w + h) = WithLp.toLp 2 w + WithLp.toLp 2 h := by ext j; simp
  have hsub : WithLp.toLp 2 (w - μ⁻¹ • ℓ) = WithLp.toLp 2 w - μ⁻¹ • WithLp.toLp 2 ℓ := by
    ext j; simp
  rw [hadd, hsub, norm_add_sq_real, inner_add_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm (WithLp.toLp 2 h) (WithLp.toLp 2 w)]
  have hcancel : 2 * μ * (μ⁻¹ * ⟪WithLp.toLp 2 h, WithLp.toLp 2 ℓ⟫_ℝ) =
      2 * ⟪WithLp.toLp 2 h, WithLp.toLp 2 ℓ⟫_ℝ := by field_simp [hμ]
  linarith

/-- Along every affine line `t ↦ w + t • u` in `ℝ^m` (`[Fintype m]`), the `ℓ_∞` norm
`t ↦ ‖w + t • u‖` is piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_norm_add_smul {m : Type*} [Fintype m] (w u : m → ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun t : ℝ ↦ ‖w + t • u‖) Set.univ := by
  by_cases hempty : IsEmpty m
  · refine (TauCeti.isPiecewiseAffineOn_zero (E := ℝ) (F := ℝ) Set.univ).congr fun t _ ↦ ?_
    have hzero : w + t • u = 0 := funext fun j ↦ hempty.elim j
    simp [hzero]
  · have hne : Nonempty m := not_isEmpty_iff.mp hempty
    let base : m → (ℝ →ᴬ[ℝ] ℝ) := fun j ↦
      u j • ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (w j)
    let A : Bool × m → (ℝ →ᴬ[ℝ] ℝ) := fun p ↦ if p.1 then base p.2 else -base p.2
    have hA_apply : ∀ (p : Bool × m) (t : ℝ),
        A p t = if p.1 then w p.2 + t * u p.2 else -(w p.2 + t * u p.2) := by
      intro p t; cases h : p.1 <;> simp [A, base, h, add_comm, mul_comm]
    have hA_le_norm : ∀ (p : Bool × m) (t : ℝ), A p t ≤ ‖w + t • u‖ := by
      intro p t
      have hj : |(w + t • u) p.2| ≤ ‖w + t • u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (w + t • u) p.2
      rw [hA_apply]
      change (if p.1 then (w + t • u) p.2 else -(w + t • u) p.2) ≤ ‖w + t • u‖
      split_ifs
      · exact (le_abs_self _).trans hj
      · exact (neg_le_abs _).trans hj
    have hnorm_eq_of_max : ∀ (p : Bool × m) (t : ℝ),
        (∀ q : Bool × m, A q t ≤ A p t) → ‖w + t • u‖ = A p t := by
      intro p t hp
      refine le_antisymm ?_ (hA_le_norm p t)
      obtain ⟨j₀⟩ := hne
      have hApt_nonneg : 0 ≤ A p t := by
        have h1 := hp (true, j₀)
        have h2 := hp (false, j₀)
        rw [hA_apply (true, j₀) t] at h1
        rw [hA_apply (false, j₀) t] at h2
        simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
        linarith
      rw [pi_norm_le_iff_of_nonneg hApt_nonneg]
      intro j
      rw [Real.norm_eq_abs, abs_le]
      have hpos := hp (true, j)
      have hneg := hp (false, j)
      rw [hA_apply (true, j) t] at hpos
      rw [hA_apply (false, j) t] at hneg
      simp only [↓reduceIte, Bool.false_eq_true] at hpos hneg
      exact ⟨by change -(A p t) ≤ w j + t * u j; linarith, hpos⟩
    let C : Bool × m → Set ℝ := fun p ↦ {t : ℝ | ∀ q : Bool × m, (A q - A p) t ≤ 0}
    refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := A)
      (fun p ↦ TauCeti.isConvexPolyhedron_setOf_forall fun q : Bool × m ↦ A q - A p) ?_ ?_
    · intro t _
      obtain ⟨p, _, hp⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Bool × m)) (fun q ↦ A q t)
          Finset.univ_nonempty
      refine Set.mem_iUnion.mpr ⟨p, fun q ↦ ?_⟩
      change A q t - A p t ≤ 0
      linarith [hp q (Finset.mem_univ q)]
    · intro p t ⟨_, htC⟩
      exact hnorm_eq_of_max p t fun q ↦ sub_nonpos.mp (htC q)

/-- Perturbation expansion of `surrogateObjective X lamC μ (W + H) Z` around `W` for `μ ≠ 0`. -/
theorem surrogateObjective_add_eq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (lamC : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (W H Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ (W + H) Z =
      surrogateObjective X lamC μ W Z +
        (∑ i : n, (lamC * (‖(W + H) i‖ - ‖W i‖) +
          2 * μ * ⟪WithLp.toLp 2 (H i),
            WithLp.toLp 2 (W i - μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ)) +
        μ * ‖H‖ ^ 2 := by
  rw [surrogateObjective_eq_row_sum X lamC μ (W + H) Z,
    surrogateObjective_eq_row_sum X lamC μ W Z, frobenius_norm_sq_eq_sum_row_toLp_sq H,
    Finset.mul_sum]
  let L := surrogateAuxMatrix X μ Z
  have hsum :
      (∑ i : n, (μ * ‖WithLp.toLp 2 ((W + H) i)‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 ((W + H) i), WithLp.toLp 2 (Lᵀ i)⟫_ℝ + lamC * ‖(W + H) i‖)) =
        (∑ i : n, (μ * ‖WithLp.toLp 2 (W i)‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 (W i), WithLp.toLp 2 (Lᵀ i)⟫_ℝ + lamC * ‖W i‖)) +
          (∑ i : n, (lamC * (‖(W + H) i‖ - ‖W i‖) +
            2 * μ * ⟪WithLp.toLp 2 (H i), WithLp.toLp 2 (W i - μ⁻¹ • Lᵀ i)⟫_ℝ)) +
          ∑ i : n, μ * ‖WithLp.toLp 2 (H i)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ row_quad_add_eq lamC hμ (W i) (H i) (Lᵀ i)
  dsimp only [L] at hsum
  linarith

/-- Directional optimality inequality at the global minimizer `w` of
`linftyProxObjective (lamC / (2 * μ)) (μ⁻¹ • ℓ)`, proved via piecewise-affine convexity along
unit rays. -/
theorem linftyProxObjective_directional_nonneg {m : Type*} [Fintype m]
    {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC) {w ℓ : m → ℝ}
    (hw : IsMinOn (linftyProxObjective (lamC / (2 * μ)) (μ⁻¹ • ℓ)) Set.univ w)
    (h : m → ℝ) :
    0 ≤ (lamC / (2 * μ)) * (‖w + h‖ - ‖w‖) +
      ⟪WithLp.toLp 2 h, WithLp.toLp 2 (w - μ⁻¹ • ℓ)⟫_ℝ := by
  by_cases hh : h = 0
  · subst hh; simp
  · let α₀ : ℝ := ‖WithLp.toLp 2 h‖
    have hα₀_pos : 0 < α₀ := norm_pos_iff.mpr fun h0 ↦ hh ((WithLp.toLp_eq_zero 2).mp h0)
    let u : m → ℝ := α₀⁻¹ • h
    have hα₀_u : α₀ • u = h := smul_inv_smul₀ hα₀_pos.ne' h
    have hu_norm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      have hu_lp : WithLp.toLp 2 u = α₀⁻¹ • WithLp.toLp 2 h := by ext j; simp [u]
      rw [hu_lp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα₀_pos),
        inv_mul_cancel₀ hα₀_pos.ne', one_pow]
    let β : ℝ := lamC / (2 * μ)
    have hβ : 0 ≤ β := div_nonneg hlam (by positivity)
    let G : (m → ℝ) → ℝ := linftyProxObjective β (μ⁻¹ • ℓ)
    let c : ℝ := ⟪WithLp.toLp 2 u, WithLp.toLp 2 (w - μ⁻¹ • ℓ)⟫_ℝ
    let F : ℝ → ℝ := fun t ↦ β * (‖w + t • u‖ - ‖w‖) + t * c
    let f : ℝ → ℝ := fun t ↦ G (w + t • u) - G w
    let I : Set ℝ := Set.Ioo (-α₀ - 1) (α₀ + 1)
    have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hα₀_mem : α₀ ∈ I := ⟨by linarith, by linarith⟩
    have hf_eq : ∀ t : ℝ, f t = F t + (1 / 2 : ℝ) * t ^ 2 := by
      intro t
      dsimp only [f, F, G, c]
      rw [linftyProxObjective_def, linftyProxObjective_def]
      have hvec : WithLp.toLp 2 (w + t • u - μ⁻¹ • ℓ) =
          WithLp.toLp 2 (w - μ⁻¹ • ℓ) + t • WithLp.toLp 2 u := by ext j; simp; ring
      rw [hvec, norm_add_sq_real, real_inner_smul_right,
        real_inner_comm (WithLp.toLp 2 (w - μ⁻¹ • ℓ)) (WithLp.toLp 2 u),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm_sq]
      ring
    have hf_conv : ConvexOn ℝ I f := by
      have hG_conv : ConvexOn ℝ Set.univ G :=
        (strictConvexOn_linftyProxObjective hβ (μ⁻¹ • ℓ)).convexOn
      refine ⟨convex_Ioo _ _, fun s _ t _ a b ha hb hab ↦ ?_⟩
      have hlin : w + (a • s + b • t) • u = a • (w + s • u) + b • (w + t • u) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -w j * hab
      have hG_step := hG_conv.2 (Set.mem_univ (w + s • u)) (Set.mem_univ (w + t • u)) ha hb hab
      have hGw : (a + b) * G w = G w := by rw [hab, one_mul]
      dsimp only [f]
      rw [hlin]
      simp only [smul_eq_mul] at hG_step ⊢
      linarith
    have hF_pl : TauCeti.IsPiecewiseAffineOn F I := by
      let A_lin : ℝ →ᴬ[ℝ] ℝ :=
        c • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (β * ‖w‖)
      have hpl_univ : TauCeti.IsPiecewiseAffineOn
          ((β • fun t : ℝ ↦ ‖w + t • u‖) + ⇑A_lin) Set.univ :=
        ((isPiecewiseAffineOn_norm_add_smul w u).const_smul β).add
          (TauCeti.isPiecewiseAffineOn_continuousAffineMap A_lin Set.univ)
      refine (hpl_univ.mono (Set.subset_univ I)).congr fun t _ ↦ ?_
      change β * (‖w + t • u‖ - ‖w‖) + t * c = β * ‖w + t • u‖ + (c * t - β * ‖w‖)
      ring
    have hF_conv : ConvexOn ℝ I F :=
      (convexOn_and_strictConvexOn_of_add_sq_of_isPiecewiseAffineOn
        (by norm_num : (0 : ℝ) < 1 / 2) hf_conv hF_pl fun t _ ↦ hf_eq t).1
    have hF0 : F 0 = 0 := by simp [F]
    have hf_nonneg : ∀ t ∈ I, 0 ≤ F t + (1 / 2 : ℝ) * t ^ 2 := fun t _ ↦ by
      rw [← hf_eq t]
      exact sub_nonneg.mpr (hw (Set.mem_univ (w + t • u)))
    have hF_nonneg := nonneg_of_add_half_sq_nonneg_of_isPiecewiseAffineOn
      h0_mem hF_pl.continuousOn hF_pl hF_conv hF0 hf_nonneg α₀ hα₀_mem
    dsimp only [F, c, β] at hF_nonneg
    have hinner : α₀ * ⟪WithLp.toLp 2 u, WithLp.toLp 2 (w - μ⁻¹ • ℓ)⟫_ℝ =
        ⟪WithLp.toLp 2 h, WithLp.toLp 2 (w - μ⁻¹ • ℓ)⟫_ℝ := by
      have hlp : α₀ • WithLp.toLp 2 u = WithLp.toLp 2 h := by ext j; exact congrFun hα₀_u j
      rw [← real_inner_smul_left, hlp]
    rwa [hα₀_u, hinner] at hF_nonneg

/-- Quadratic growth inequality for `surrogateObjective` at any matrix `W` whose rows solve the
rowwise `ℓ_∞` proximal subproblems (`0 < μ`, `0 ≤ lamC`). -/
theorem surrogateObjective_add_ge {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC) {W Z : Matrix n m ℝ}
    (hW : ∀ i : n,
      W i = linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i))
    (H : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z + μ * ‖H‖ ^ 2 ≤
      surrogateObjective X lamC μ (W + H) Z := by
  have hα : 0 ≤ lamC / (2 * μ) := div_nonneg hlam (by positivity)
  rw [surrogateObjective_add_eq X lamC hμ.ne' W H Z]
  have hsum_nonneg : 0 ≤ ∑ i : n, (lamC * (‖(W + H) i‖ - ‖W i‖) +
      2 * μ * ⟪WithLp.toLp 2 (H i),
        WithLp.toLp 2 (W i - μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmin := (eq_linftyProx_iff_isMinOn hα).mp (hW i)
    have hdir := linftyProxObjective_directional_nonneg hμ hlam hmin (H i)
    have hscale : lamC * (‖(W + H) i‖ - ‖W i‖) +
        2 * μ * ⟪WithLp.toLp 2 (H i),
          WithLp.toLp 2 (W i - μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ =
        2 * μ * ((lamC / (2 * μ)) * (‖W i + H i‖ - ‖W i‖) +
          ⟪WithLp.toLp 2 (H i),
            WithLp.toLp 2 (W i - μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i)⟫_ℝ) := by
      change lamC * (‖W i + H i‖ - ‖W i‖) + _ = _
      field_simp [hμ.ne']
    rw [hscale]
    exact mul_nonneg (by positivity) hdir
  linarith

/-- Specialization of `surrogateObjective_add_ge` to `W = surrogateStep X μ lamC Z`. -/
theorem surrogateObjective_surrogateStep_add_ge {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC) (Z H : Matrix n m ℝ) :
    surrogateObjective X lamC μ (surrogateStep X μ lamC Z) Z + μ * ‖H‖ ^ 2 ≤
      surrogateObjective X lamC μ (surrogateStep X μ lamC Z + H) Z :=
  surrogateObjective_add_ge X hμ hlam (fun i ↦ surrogateStep_row X μ lamC Z i) H

/-! ### 4. Row-Selection Surrogate Quadratic Growth Counterpart -/

private theorem rowSurrogateObjective_eq_col_sum {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR μ_R : ℝ) (W Z : Matrix c m ℝ) :
    rowSurrogateObjective X C lamR μ_R W Z =
      (∑ j : m, (μ_R * ‖WithLp.toLp 2 (Wᵀ j)‖ ^ 2 -
        2 * ⟪WithLp.toLp 2 (Wᵀ j),
          WithLp.toLp 2 ((rowSurrogateAuxMatrix X C μ_R Z)ᵀ j)⟫_ℝ +
        lamR * ‖Wᵀ j‖)) +
        ‖Xᵀ‖ ^ 2 + μ_R * ‖Zᵀ‖ ^ 2 - ‖Xᵀ * Zᵀ * Cᵀ‖ ^ 2 := by
  rw [rowSurrogateObjective_def, colLinftyPenalty_eq_rowLinftyPenalty_transpose,
    rowSurrogateAuxMatrix_def]
  have h1 : (X - C * W * X)ᵀ = Xᵀ - Xᵀ * Wᵀ * Cᵀ := by
    simp [transpose_sub, transpose_mul, Matrix.mul_assoc]
  have h2 : (W - Z)ᵀ = Wᵀ - Zᵀ := transpose_sub W Z
  have h3 : (C * W * X - C * Z * X)ᵀ = Xᵀ * Wᵀ * Cᵀ - Xᵀ * Zᵀ * Cᵀ := by
    simp [transpose_sub, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.frobenius_norm_transpose (X - C * W * X), h1,
    ← Matrix.frobenius_norm_transpose (W - Z), h2,
    ← Matrix.frobenius_norm_transpose (C * W * X - C * Z * X), h3]
  have haux : μ_R • (Zᵀ)ᵀ + Cᵀ * (Xᵀ)ᵀ * Xᵀ - Cᵀ * (Cᵀ)ᵀ * (Zᵀ)ᵀ * (Xᵀ)ᵀ * Xᵀ =
      μ_R • Z + Cᵀ * X * Xᵀ - Cᵀ * C * Z * X * Xᵀ := by
    simp [transpose_transpose, Matrix.mul_assoc]
  simpa only [haux] using general_surrogate_row_sum_eq Xᵀ Xᵀ Cᵀ lamR μ_R Wᵀ Zᵀ

/-- Quadratic growth inequality for the row-selection surrogate functional `rowSurrogateObjective`
at `rowSurrogateStep X C μ_R lamR Z` (`0 < μ_R`, `0 ≤ lamR`). -/
theorem rowSurrogateObjective_rowSurrogateStep_add_ge {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR) (Z H : Matrix c m ℝ) :
    rowSurrogateObjective X C lamR μ_R (rowSurrogateStep X C μ_R lamR Z) Z +
        μ_R * ‖H‖ ^ 2 ≤
      rowSurrogateObjective X C lamR μ_R (rowSurrogateStep X C μ_R lamR Z + H) Z := by
  let S := rowSurrogateStep X C μ_R lamR Z
  let L := rowSurrogateAuxMatrix X C μ_R Z
  rw [rowSurrogateObjective_eq_col_sum X C lamR μ_R S Z,
    rowSurrogateObjective_eq_col_sum X C lamR μ_R (S + H) Z,
    ← Matrix.frobenius_norm_transpose H, frobenius_norm_sq_eq_sum_row_toLp_sq Hᵀ, Finset.mul_sum]
  have hα : 0 ≤ lamR / (2 * μ_R) := div_nonneg hlam (by positivity)
  have hcol : ∀ j : m,
      (μ_R * ‖WithLp.toLp 2 (Sᵀ j)‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 (Sᵀ j), WithLp.toLp 2 (Lᵀ j)⟫_ℝ + lamR * ‖Sᵀ j‖) +
        μ_R * ‖WithLp.toLp 2 (Hᵀ j)‖ ^ 2 ≤
      μ_R * ‖WithLp.toLp 2 ((S + H)ᵀ j)‖ ^ 2 -
        2 * ⟪WithLp.toLp 2 ((S + H)ᵀ j), WithLp.toLp 2 (Lᵀ j)⟫_ℝ + lamR * ‖(S + H)ᵀ j‖ := by
    intro j
    have hSH : (S + H)ᵀ j = Sᵀ j + Hᵀ j := rfl
    have heq := row_quad_add_eq lamR hμ.ne' (Sᵀ j) (Hᵀ j) (Lᵀ j)
    have hS_col : Sᵀ j = linftyProx (lamR / (2 * μ_R)) (μ_R⁻¹ • Lᵀ j) := by
      ext i; simp [S, L, rowSurrogateStep_def]
    have hmin := (eq_linftyProx_iff_isMinOn hα).mp hS_col
    have hdir := linftyProxObjective_directional_nonneg hμ hlam hmin (Hᵀ j)
    have hscale : lamR * (‖Sᵀ j + Hᵀ j‖ - ‖Sᵀ j‖) +
        2 * μ_R * ⟪WithLp.toLp 2 (Hᵀ j), WithLp.toLp 2 (Sᵀ j - μ_R⁻¹ • Lᵀ j)⟫_ℝ =
        2 * μ_R * ((lamR / (2 * μ_R)) * (‖Sᵀ j + Hᵀ j‖ - ‖Sᵀ j‖) +
          ⟪WithLp.toLp 2 (Hᵀ j), WithLp.toLp 2 (Sᵀ j - μ_R⁻¹ • Lᵀ j)⟫_ℝ) := by
      field_simp [hμ.ne']
    have hdir_scaled : 0 ≤ lamR * (‖Sᵀ j + Hᵀ j‖ - ‖Sᵀ j‖) +
        2 * μ_R * ⟪WithLp.toLp 2 (Hᵀ j), WithLp.toLp 2 (Sᵀ j - μ_R⁻¹ • Lᵀ j)⟫_ℝ := by
      rw [hscale]; exact mul_nonneg (by positivity) hdir
    change _ ≤ μ_R * ‖WithLp.toLp 2 (Sᵀ j + Hᵀ j)‖ ^ 2 -
      2 * ⟪WithLp.toLp 2 (Sᵀ j + Hᵀ j), WithLp.toLp 2 (Lᵀ j)⟫_ℝ + lamR * ‖Sᵀ j + Hᵀ j‖
    linarith
  have hsum_le :
      (∑ j : m, (μ_R * ‖WithLp.toLp 2 (Sᵀ j)‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 (Sᵀ j), WithLp.toLp 2 (Lᵀ j)⟫_ℝ + lamR * ‖Sᵀ j‖)) +
        ∑ j : m, μ_R * ‖WithLp.toLp 2 (Hᵀ j)‖ ^ 2 ≤
      ∑ j : m, (μ_R * ‖WithLp.toLp 2 ((S + H)ᵀ j)‖ ^ 2 -
        2 * ⟪WithLp.toLp 2 ((S + H)ᵀ j), WithLp.toLp 2 (Lᵀ j)⟫_ℝ + lamR * ‖(S + H)ᵀ j‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hcol j
  dsimp only [S, L] at hsum_le
  linarith

end SurrogateQuadraticGrowth

end Papers.arxiv_2505_16032
