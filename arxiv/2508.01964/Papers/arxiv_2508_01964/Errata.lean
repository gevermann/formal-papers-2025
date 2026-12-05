module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.DualPairs
public import Papers.arxiv_2508_01964.FixedFrameOpNorm

/-!
# Genuine-Carrier Counterexamples for Statement and Display Discrepancies

Self-contained genuine-carrier counterexamples on finite-dimensional real Euclidean spaces
accompanying `## Formalization Notes` in `Papers/arxiv_2508_01964/README.md` for Mondal, Han, and
Mohapatra (`arXiv:2508.01964v1`), proved under standard Lean axioms.

## Main declarations

* `errataRem44K`, `errataRem44Frame`, `errataRem44AltDual`, `errata_remark44_counterexample`:
  at `N = n = 3` on `EuclideanSpace ℝ (Fin 3)` with `0 ≤ K`, `K ≠ 0`, and a Parseval `K`-frame of
  nonzero vectors (`K = \mathrm{diag}(2, 0, 0)`), an explicit non-canonical `K`-dual achieves
  `opNormErrorOne = 9 / 10 < 1 = opNormErrorOne (K^\dag F)`.
* `errata_thm46_zero_operator_counterexample`: at `N = n = 2` on `EuclideanSpace ℝ (Fin 2)` with
  `K = 0` and `F = 0`, subspace disjointness, sub-maximal linear independence, and constancy of
  `‖F i‖ * ‖K^\dag (F i)‖` all hold while non-canonical `1`-erasure operator-norm optimal `0`-duals
  exist, motivating the `K ≠ 0` hypothesis in `unique_isOpNormOptimalDualOne_canonicalKDual_iff`
  and `unique_isOpNormOptimalDualOne_of_norm_mul_norm_const`.
* `errataThm415K`, `errataThm415Frame`, `errata_thm415_display_formula_counterexample`: on
  `EuclideanSpace ℝ (Fin 2)` with `N = 3 > n = 2` and positive-definite `K = 2 • 1`
  (`\mathrm{tr}(K) = 4`, `\mathrm{tr}(K^2) = 8`), the scaled Mercedes-Benz `2`-uniform `K`-dual
  pair satisfies `spectralError ℝ 2 F F = 2` (matching the `\mathrm{tr}(K^2)` formula) rather than
  the `\mathrm{tr}(K)` display value `√2`.
* `errataEx416K`, `errataEx416Frame`, `errataEx416LiteralDual`,
  `errata_ex416_literal_sign_not_isDual`: on `EuclideanSpace ℝ (Fin 3)` with `N = 4 > n = 3` and
  `K = \mathrm{diag}(2, 1, 1)`, the literal `+γ₁` family in `g_2` is a `K`-dual if and only if
  `γ₁ = 0`.

## Source correspondence

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`):
* Section 4.1 (ll. 507–509): Remark 4.3 on `N = n` when `K.range ≠ ⊤`.
* Section 4.1 & 4.2 (ll. 526–532, 576–578, 927–929): non-zero operator condition `K ≠ 0` in
  Theorem 4.5 and Corollaries 4.6 and 4.16.
* Section 4.2 (ll. 1068–1105): `\mathrm{tr}(K)` vs. `\mathrm{tr}(K^2)` in Equation (16)
  (`equation4point16`, l. 1070) and displays in the proof of Theorem 4.20 at ll. 1073–1076,
  1095–1098, 1101, and 1105.
* Section 4.2 (ll. 1118–1195): third-coordinate sign in `g_2` and `\tilde{G}` in Example 4.22 at
  ll. 1160 and 1189.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Private Diagonal-Operator and Norm Helpers on `EuclideanSpace ℝ (Fin 3)` -/

section FinThreeHelpers

private lemma euclidean_fin_three_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def diagFinThree (d₀ d₁ d₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1, d₂ * x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
private lemma diagFinThree_apply (d₀ d₁ d₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagFinThree d₀ d₁ d₂ x = WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1, d₂ * x 2] := rfl

private lemma isSelfAdjoint_diagFinThree (d₀ d₁ d₂ : ℝ) :
    IsSelfAdjoint (diagFinThree d₀ d₁ d₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, diagFinThree_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma adjoint_diagFinThree (d₀ d₁ d₂ : ℝ) :
    (diagFinThree d₀ d₁ d₂).adjoint = diagFinThree d₀ d₁ d₂ :=
  (isSelfAdjoint_diagFinThree d₀ d₁ d₂).adjoint_eq

private lemma diagFinThree_nonneg {d₀ d₁ d₂ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    0 ≤ diagFinThree d₀ d₁ d₂ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(isSelfAdjoint_diagFinThree d₀ d₁ d₂).isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [diagFinThree_apply, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hx0 : 0 ≤ d₀ * (x 0 * x 0) := mul_nonneg h₀ (mul_self_nonneg (x 0))
  have hx1 : 0 ≤ d₁ * (x 1 * x 1) := mul_nonneg h₁ (mul_self_nonneg (x 1))
  have hx2 : 0 ≤ d₂ * (x 2 * x 2) := mul_nonneg h₂ (mul_self_nonneg (x 2))
  linarith

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_firstCoord_finThree {a : ℝ} (ha : 0 ≤ a) :
    ‖(WithLp.toLp 2 ![a, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = a := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_finThree]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  exact Real.sqrt_sq ha

end FinThreeHelpers

/-! ### Discrepancy 1: Section 4.1 Remark at `N = n` when `K.range ≠ ⊤` (ll. 507–509) -/

section Remark44Counterexample

/-- Rank-one positive semidefinite diagonal operator `\mathrm{diag}(2, 0, 0)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def errataRem44K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diagFinThree 2 0 0

theorem errataRem44K_def :
    errataRem44K =
      LinearMap.toContinuousLinearMap
        { toFun := fun (x : EuclideanSpace ℝ (Fin 3)) ↦ WithLp.toLp 2 ![2 * x 0, 0 * x 1, 0 * x 2]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } := by rfl

@[simp, grind =]
theorem errataRem44K_apply (x : EuclideanSpace ℝ (Fin 3)) :
    errataRem44K x = WithLp.toLp 2 ![2 * x 0, 0, 0] := by
  refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [errataRem44K]

/-- Three-vector Parseval `errataRem44K`-frame `(e₀, e₀, √2 e₀)` of nonzero vectors on
`EuclideanSpace ℝ (Fin 3)` (`N = n = 3`). -/
def errataRem44Frame : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]

theorem errataRem44Frame_def (i : Fin 3) :
    errataRem44Frame i = match i with
      | 0 => WithLp.toLp 2 ![1, 0, 0]
      | 1 => WithLp.toLp 2 ![1, 0, 0]
      | 2 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0] := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem errataRem44Frame_zero : errataRem44Frame 0 = WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp, grind =]
theorem errataRem44Frame_one : errataRem44Frame 1 = WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp, grind =]
theorem errataRem44Frame_two : errataRem44Frame 2 = WithLp.toLp 2 ![Real.sqrt 2, 0, 0] := by rfl

/-- Non-canonical `errataRem44K`-dual `((11/20) e₀, (11/20) e₀, ((9/10)/√2) e₀)` of
`errataRem44Frame` achieving strictly smaller `1`-erasure operator-norm value than the canonical
`errataRem44K`-dual. -/
def errataRem44AltDual : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![11 / 20, 0, 0]
  | 1 => WithLp.toLp 2 ![11 / 20, 0, 0]
  | 2 => WithLp.toLp 2 ![(9 / 10) / Real.sqrt 2, 0, 0]

theorem errataRem44AltDual_def (i : Fin 3) :
    errataRem44AltDual i = match i with
      | 0 => WithLp.toLp 2 ![11 / 20, 0, 0]
      | 1 => WithLp.toLp 2 ![11 / 20, 0, 0]
      | 2 => WithLp.toLp 2 ![(9 / 10) / Real.sqrt 2, 0, 0] := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem errataRem44AltDual_zero : errataRem44AltDual 0 = WithLp.toLp 2 ![11 / 20, 0, 0] := by rfl

@[simp, grind =]
theorem errataRem44AltDual_one : errataRem44AltDual 1 = WithLp.toLp 2 ![11 / 20, 0, 0] := by rfl

@[simp, grind =]
theorem errataRem44AltDual_two :
    errataRem44AltDual 2 = WithLp.toLp 2 ![(9 / 10) / Real.sqrt 2, 0, 0] := by rfl

private lemma moorePenrose_errataRem44K
    (hcl : IsClosed (errataRem44K.range : Set (EuclideanSpace ℝ (Fin 3)))) :
    errataRem44K.moorePenrose hcl = diagFinThree (1 / 2) 0 0 := by
  symm
  refine (errataRem44K.eq_moorePenrose_iff_isMoorePenroseInverse hcl
    (diagFinThree (1 / 2) 0 0)).mp ?_
  let A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := errataRem44K.toLinearMap
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (diagFinThree (1 / 2) 0 0).toLinearMap
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (diagFinThree 1 0 0).toLinearMap
  have hAB : A ∘ₗ B = P := by
    apply LinearMap.ext; intro x
    refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [A, B, P]
  have hBA : B ∘ₗ A = P := by
    apply LinearMap.ext; intro x
    refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [A, B, P]
  have hPA : P ∘ₗ A = A := by
    apply LinearMap.ext; intro x
    refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [A, P]
  have hPB : P ∘ₗ B = B := by
    apply LinearMap.ext; intro x
    refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [B, P]
  have hsymP : P.IsSymmetric := (isSelfAdjoint_diagFinThree 1 0 0).isSymmetric
  exact ⟨by rw [← LinearMap.comp_assoc, hAB, hPA], by rw [← LinearMap.comp_assoc, hBA, hPB],
    by rw [hAB]; exact hsymP, by rw [hBA]; exact hsymP⟩

private lemma canonicalKDual_errataRem44_eq :
    canonicalKDual ℝ errataRem44K errataRem44Frame = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![1 / 2, 0, 0]
      | 1 => WithLp.toLp 2 ![1 / 2, 0, 0]
      | 2 => WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, 0] := by
  funext i
  fin_cases i
  · refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
      simp [canonicalKDual_apply, moorePenrose_errataRem44K]
  · refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
      simp [canonicalKDual_apply, moorePenrose_errataRem44K]
  · refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
      simp [canonicalKDual_apply, moorePenrose_errataRem44K]
    ring

private lemma opNormErrorOne_errataRem44AltDual :
    opNormErrorOne ℝ errataRem44Frame errataRem44AltDual = 9 / 10 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp0 : ‖errataRem44Frame 0‖ * ‖errataRem44AltDual 0‖ = 11 / 20 := by
    rw [errataRem44Frame_zero, errataRem44AltDual_zero,
      norm_firstCoord_finThree (by norm_num), norm_firstCoord_finThree (by norm_num)]
    norm_num
  have hp1 : ‖errataRem44Frame 1‖ * ‖errataRem44AltDual 1‖ = 11 / 20 := by
    rw [errataRem44Frame_one, errataRem44AltDual_one,
      norm_firstCoord_finThree (by norm_num), norm_firstCoord_finThree (by norm_num)]
    norm_num
  have hp2 : ‖errataRem44Frame 2‖ * ‖errataRem44AltDual 2‖ = 9 / 10 := by
    rw [errataRem44Frame_two, errataRem44AltDual_two,
      norm_firstCoord_finThree hs2_pos.le,
      norm_firstCoord_finThree (div_nonneg (by norm_num) hs2_pos.le)]
    exact mul_div_cancel₀ (9 / 10) hs2_pos.ne'
  apply le_antisymm
  · rw [opNormErrorOne_le_iff]
    exact forall_fin_three (by rw [hp0]; norm_num) (by rw [hp1]; norm_num) (by rw [hp2])
  · rw [← hp2]
    exact le_opNormErrorOne ℝ errataRem44Frame errataRem44AltDual 2

private lemma opNormErrorOne_errataRem44_canonicalKDual :
    opNormErrorOne ℝ errataRem44Frame (canonicalKDual ℝ errataRem44K errataRem44Frame) = 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp0 :
      ‖errataRem44Frame 0‖ * ‖canonicalKDual ℝ errataRem44K errataRem44Frame 0‖ = 1 / 2 := by
    rw [canonicalKDual_errataRem44_eq, errataRem44Frame_zero,
      norm_firstCoord_finThree (by norm_num), norm_firstCoord_finThree (by norm_num)]
    norm_num
  have hp1 :
      ‖errataRem44Frame 1‖ * ‖canonicalKDual ℝ errataRem44K errataRem44Frame 1‖ = 1 / 2 := by
    rw [canonicalKDual_errataRem44_eq, errataRem44Frame_one,
      norm_firstCoord_finThree (by norm_num), norm_firstCoord_finThree (by norm_num)]
    norm_num
  have hp2 :
      ‖errataRem44Frame 2‖ * ‖canonicalKDual ℝ errataRem44K errataRem44Frame 2‖ = 1 := by
    rw [canonicalKDual_errataRem44_eq, errataRem44Frame_two,
      norm_firstCoord_finThree hs2_pos.le,
      norm_firstCoord_finThree (div_nonneg hs2_pos.le (by norm_num))]
    nlinarith [hs2_sq]
  apply le_antisymm
  · rw [opNormErrorOne_le_iff]
    exact forall_fin_three (by rw [hp0]; norm_num) (by rw [hp1]; norm_num) (by rw [hp2])
  · rw [← hp2]
    exact le_opNormErrorOne ℝ errataRem44Frame
      (canonicalKDual ℝ errataRem44K errataRem44Frame) 2

/-- Counterexample at `N = n = 3` on `EuclideanSpace ℝ (Fin 3)` with `0 ≤ K`, `K ≠ 0`, and a
Parseval `K`-frame of nonzero vectors: `errataRem44AltDual` is a `K`-dual distinct from
`canonicalKDual` and has strictly smaller `1`-erasure operator-norm value (`9 / 10 < 1`). -/
theorem errata_remark44_counterexample :
    Fintype.card (Fin 3) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      0 ≤ errataRem44K ∧
      errataRem44K ≠ 0 ∧
      KFrame.IsParseval ℝ errataRem44K errataRem44Frame ∧
      (∀ i : Fin 3, errataRem44Frame i ≠ 0) ∧
      KFrame.IsDual ℝ errataRem44K errataRem44Frame errataRem44AltDual ∧
      errataRem44AltDual ≠ canonicalKDual ℝ errataRem44K errataRem44Frame ∧
      opNormErrorOne ℝ errataRem44Frame errataRem44AltDual <
        opNormErrorOne ℝ errataRem44Frame (canonicalKDual ℝ errataRem44K errataRem44Frame) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  · exact diagFinThree_nonneg (by norm_num) (by norm_num) (by norm_num)
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 ![1, 0, 0]))
    simp at h1
  · rw [KFrame.isParseval_iff]
    intro x
    have hadj : errataRem44K.adjoint = errataRem44K := adjoint_diagFinThree 2 0 0
    rw [Fin.sum_univ_three, hadj, norm_sq_finThree]
    simp only [errataRem44Frame_zero, errataRem44Frame_one, errataRem44Frame_two,
      errataRem44K_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hs2_sq]
  · refine forall_fin_three ?_ ?_ ?_
    · intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp at hc
    · intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp at hc
    · intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp only [errataRem44Frame_two, Matrix.cons_val_zero, PiLp.zero_apply] at hc
      exact hs2_pos.ne' hc
  · rw [KFrame.isDual_iff]
    intro x
    rw [Fin.sum_univ_three]
    refine euclidean_fin_three_ext ?_ ?_ ?_
    · simp only [errataRem44AltDual_zero, errataRem44AltDual_one, errataRem44AltDual_two,
        errataRem44Frame_zero, errataRem44Frame_one, errataRem44Frame_two, errataRem44K_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hmul : x 0 * ((9 / 10) / Real.sqrt 2) * Real.sqrt 2 = 9 / 10 * x 0 := by
        calc x 0 * ((9 / 10) / Real.sqrt 2) * Real.sqrt 2
            = ((9 / 10) / Real.sqrt 2 * Real.sqrt 2) * x 0 := by ring
          _ = 9 / 10 * x 0 := by rw [div_mul_cancel₀ _ hs2_pos.ne']
      linarith
    · simp
    · simp
  · intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (congrFun heq 0)
    rw [canonicalKDual_errataRem44_eq] at hc
    simp only [errataRem44AltDual_zero, Matrix.cons_val_zero] at hc
    norm_num at hc
  · rw [opNormErrorOne_errataRem44AltDual, opNormErrorOne_errataRem44_canonicalKDual]
    norm_num

end Remark44Counterexample

/-! ### Discrepancy 2: Non-Zero Operator Condition `K ≠ 0` (ll. 526–532, 576–578, 927–929) -/

section ZeroOperatorCounterexample

/-- Counterexample at `N = n = 2` on `EuclideanSpace ℝ (Fin 2)` for `K = 0` and `F = 0`:
`0 ≤ K`, `F` is a Parseval `0`-frame, the canonical subspaces `V_1` and `V_2` are disjoint,
the sub-maximal family `{F i : i ∈ I_2}` is linearly independent, and `‖F i‖ * ‖K^\dag (F i)‖ = 0`
is constant across `i`, yet there exists a `1`-erasure operator-norm optimal `0`-dual distinct
from `canonicalKDual ℝ 0 0`. -/
theorem errata_thm46_zero_operator_counterexample :
    0 ≤ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      KFrame.IsParseval ℝ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) ∧
      Disjoint
        (canonicalOpNormMaxSubspace ℝ
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)))
        (canonicalOpNormSubSubspace ℝ
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (0 : Fin 2 → EuclideanSpace ℝ (Fin 2))) ∧
      LinearIndependent ℝ
        (fun i : canonicalOpNormSubIndices ℝ
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
            (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
          (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) i.1) ∧
      (∀ i : Fin 2,
        ‖(0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) i‖ *
          ‖canonicalKDual ℝ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
            (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) i‖ = 0) ∧
      ∃ G : Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsOpNormOptimalDualOne ℝ
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) G ∧
          G ≠ canonicalKDual ℝ
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
            (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  let K0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let F0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  have hmax0 : canonicalOpNormMax ℝ K0 F0 = 0 := by
    rw [canonicalOpNormMax_def]
    refine le_antisymm ?_ (opNormErrorOne_nonneg F0 (canonicalKDual ℝ K0 F0))
    rw [opNormErrorOne_le_iff]
    intro i
    simp [F0]
  have hemp : canonicalOpNormSubIndices ℝ K0 F0 = ∅ := by
    ext i
    simp [mem_canonicalOpNormSubIndices_iff, hmax0, F0]
  have hsub_bot : canonicalOpNormSubSubspace ℝ K0 F0 = ⊥ := by
    rw [canonicalOpNormSubSubspace_def, hemp, Finset.coe_empty, Set.image_empty,
      Submodule.span_empty]
  have : IsEmpty (canonicalOpNormSubIndices ℝ K0 F0) := by
    rw [hemp]; infer_instance
  refine ⟨le_refl K0, ?_, ?_, linearIndependent_empty_type, fun i ↦ by simp, ?_⟩
  · rw [KFrame.isParseval_iff]
    intro x
    simp
  · rw [hsub_bot]
    exact disjoint_bot_right
  · let G : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    refine ⟨G, ?_, ?_⟩
    · rw [isOpNormOptimalDualOne_iff_le]
      refine ⟨KFrame.isDual_iff.mpr fun x ↦ by simp, fun G' _ ↦ ?_⟩
      have hG0 : opNormErrorOne ℝ F0 G = 0 := by
        refine le_antisymm ?_ (opNormErrorOne_nonneg F0 G)
        rw [opNormErrorOne_le_iff]
        intro i
        simp [F0]
      rw [hG0]
      exact opNormErrorOne_nonneg F0 G'
    · intro heq
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun heq 0)
      simp [G, canonicalKDual_apply] at hc

end ZeroOperatorCounterexample

/-! ### Discrepancy 3: `\mathrm{tr}(K)` vs. `\mathrm{tr}(K^2)` Display Formula (ll. 1068–1105) -/

section Theorem415DisplayCounterexample

/-- Positive-definite scalar operator `2 • 1` on `EuclideanSpace ℝ (Fin 2)`, with
`\mathrm{tr}(K) = 4` and `\mathrm{tr}(K^2) = 8`. -/
def errataThm415K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • 1

theorem errataThm415K_def :
    errataThm415K = (2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rfl

@[simp, grind =]
theorem errataThm415K_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errataThm415K x = (2 : ℝ) • x := by rfl

/-- Three-vector `2`-uniform `errataThm415K`-frame `√2 • mercedesBenzFinThree` on
`EuclideanSpace ℝ (Fin 2)` (`N = 3 > n = 2`). -/
def errataThm415Frame (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt 2 • mercedesBenzFinThree i

theorem errataThm415Frame_def :
    errataThm415Frame = fun i : Fin 3 ↦ Real.sqrt 2 • mercedesBenzFinThree i := by rfl

@[simp, grind =]
theorem errataThm415Frame_apply (i : Fin 3) :
    errataThm415Frame i = Real.sqrt 2 • mercedesBenzFinThree i := by rfl

private lemma trace_errataThm415K :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap = 4 := by
  have hlin : errataThm415K.toLinearMap = (2 : ℝ) • LinearMap.id := by
    ext x; simp [errataThm415K_def]
  rw [hlin, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
  norm_num

private lemma trace_sq_errataThm415K :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (errataThm415K ∘L errataThm415K).toLinearMap =
      8 := by
  have hlin : (errataThm415K ∘L errataThm415K).toLinearMap = (4 : ℝ) • LinearMap.id := by
    ext x; simp [errataThm415K_apply, smul_smul]; norm_num
  rw [hlin, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
  norm_num

private lemma isTwoUniformDual_errataThm415 :
    IsTwoUniformDual ℝ errataThm415K errataThm415Frame errataThm415Frame := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmb : IsTwoUniformDual ℝ
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      mercedesBenzFinThree mercedesBenzFinThree :=
    isTwoUniformDualPair_iff_isTwoUniformDual.mp isTwoUniformDualPair_mercedesBenzFinThree
  obtain ⟨hmb1, c', hc'⟩ := isTwoUniformDual_iff.mp hmb
  obtain ⟨hmb_dual, c, hc⟩ := isOneUniformDual_iff.mp hmb1
  rw [isTwoUniformDual_iff, isOneUniformDual_iff]
  refine ⟨⟨?_, 2 * c, fun i ↦ ?_⟩, 4 * c', fun i j hij ↦ ?_⟩
  · rw [KFrame.isDual_iff]
    intro x
    have hsum : (∑ i : Fin 3, ⟪errataThm415Frame i, x⟫_ℝ • errataThm415Frame i) =
        (2 : ℝ) • ∑ i : Fin 3, ⟪mercedesBenzFinThree i, x⟫_ℝ • mercedesBenzFinThree i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [errataThm415Frame_apply, real_inner_smul_left, smul_smul, smul_smul]
      congr 1
      linear_combination ⟪mercedesBenzFinThree i, x⟫_ℝ * hs2
    rw [hsum, KFrame.isDual_iff.mp hmb_dual x, one_apply_eq_self, errataThm415K_apply]
  · rw [errataThm415Frame_apply, real_inner_smul_left, real_inner_smul_right, hc i]
    linear_combination c * hs2
  · rw [errataThm415Frame_apply, errataThm415Frame_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have hij_eq := hc' i j hij
    linear_combination (2 * ⟪mercedesBenzFinThree j, mercedesBenzFinThree i⟫_ℝ *
      ⟪mercedesBenzFinThree i, mercedesBenzFinThree j⟫_ℝ + Real.sqrt 2 ^ 2 *
      ⟪mercedesBenzFinThree j, mercedesBenzFinThree i⟫_ℝ *
      ⟪mercedesBenzFinThree i, mercedesBenzFinThree j⟫_ℝ) * hs2 + 4 * hij_eq

private lemma spectralError_two_errataThm415 :
    spectralError ℝ 2 errataThm415Frame errataThm415Frame = 2 := by
  have h2u := isTwoUniformDual_errataThm415
  have h1u : IsOneUniformDual ℝ errataThm415K errataThm415Frame errataThm415Frame :=
    (isTwoUniformDual_iff.mp h2u).1
  have hdiag : ∀ i : Fin 3, ⟪errataThm415Frame i, errataThm415Frame i⟫_ℝ = 4 / 3 := fun i ↦ by
    rw [h1u.inner_eq_trace_div_card i, trace_errataThm415K, Fintype.card_fin]; norm_num
  have hoff : ∀ {i j : Fin 3}, i ≠ j →
      ⟪errataThm415Frame j, errataThm415Frame i⟫_ℝ *
        ⟪errataThm415Frame i, errataThm415Frame j⟫_ℝ = 4 / 9 := fun {i j} hij ↦ by
    rw [h2u.offDiag_inner_mul_inner_eq (by decide) hij, trace_sq_errataThm415K,
      trace_errataThm415K, Fintype.card_fin]
    norm_num
  have hpair : ∀ {i j : Fin 3}, i ≠ j →
      gelfandRadius
        (ContinuousLinearMap.erasureErrorOp ℝ errataThm415Frame errataThm415Frame {i, j}) = 2 :=
    fun {i j} hij ↦ by
      have hmap_diag : ∀ k : Fin 3,
          RCLike.map ℝ ℂ ⟪errataThm415Frame k, errataThm415Frame k⟫_ℝ = ((4 / 3 : ℝ) : ℂ) :=
        fun k ↦ by
          rw [hdiag k, RCLike.map_from_real, RCLike.ofRealCLM_apply]
          norm_num
      have hgr := ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair_of_diag_eq (𝕜 := ℝ)
        errataThm415Frame errataThm415Frame hij
        (by rw [hdiag i, hdiag j])
        (by rw [hmap_diag i, Complex.ofReal_re]; norm_num)
        (by rw [hmap_diag i, Complex.ofReal_im])
      have hmap_prod :
          RCLike.map ℝ ℂ ⟪errataThm415Frame i, errataThm415Frame j⟫_ℝ *
            RCLike.map ℝ ℂ ⟪errataThm415Frame j, errataThm415Frame i⟫_ℝ = ((4 / 9 : ℝ) : ℂ) := by
        have hre : ∀ r : ℝ, (RCLike.map ℝ ℂ r).re = r := fun r ↦ by
          rw [RCLike.map_from_real, RCLike.ofRealCLM_apply]; simp
        have him : ∀ r : ℝ, (RCLike.map ℝ ℂ r).im = 0 := fun r ↦ by
          rw [RCLike.map_from_real, RCLike.ofRealCLM_apply]; simp
        apply Complex.ext
        · rw [Complex.mul_re, hre, hre, him, him, mul_zero, sub_zero, Complex.ofReal_re, mul_comm,
            hoff hij]
        · rw [Complex.mul_im, hre, hre, him, him, mul_zero, zero_mul, add_zero, Complex.ofReal_im]
      have hsqrt49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hgr, hmap_diag i, hmap_prod,
        ContinuousLinearMap.principalSqrt_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9), hsqrt49,
        ← Complex.ofReal_add, Complex.norm_real]
      norm_num
  apply le_antisymm
  · rw [spectralError_two_le_iff (by decide)]
    exact fun i j hij ↦ (hpair hij).le
  · rw [← hpair (by decide : (0 : Fin 3) ≠ 1)]
    exact le_spectralError_two errataThm415Frame errataThm415Frame (by decide)

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`N = 3 > n = 2`) with positive-definite
`errataThm415K = 2 • 1` (`\mathrm{tr}(K) = 4 > 0`, `\mathrm{tr}(K^2) = 8`): `errataThm415Frame` is
a `K`-frame and self-dual `2`-uniform `K`-dual with `spectralError ℝ 2 F F = 2` matching the
`\mathrm{tr}(K^2)` formula, whereas the `\mathrm{tr}(K)` display expression evaluates to `√2 ≠ 2`
and its off-diagonal expression evaluates to `-2 / 9 ≠ 4 / 9`. -/
theorem errata_thm415_display_formula_counterexample :
    0 ≤ errataThm415K ∧
      0 < LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap ∧
      KFrame.IsFrame ℝ errataThm415K errataThm415Frame ∧
      IsTwoUniformDual ℝ errataThm415K errataThm415Frame errataThm415Frame ∧
      spectralError ℝ 2 errataThm415Frame errataThm415Frame = 2 ∧
      spectralError ℝ 2 errataThm415Frame errataThm415Frame =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap / 3 +
          Real.sqrt
            ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
                (errataThm415K ∘L errataThm415K).toLinearMap -
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap ^ 2 / 3) /
              6) ∧
      spectralError ℝ 2 errataThm415Frame errataThm415Frame ≠
        Real.sqrt
          ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap / 3) ^ 2 -
            (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap -
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap ^ 2 / 3) /
              6) ∧
      ⟪errataThm415Frame 1, errataThm415Frame 0⟫_ℝ *
          ⟪errataThm415Frame 0, errataThm415Frame 1⟫_ℝ ≠
        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) errataThm415K.toLinearMap ^ 2 / 3) / 6 := by
  have h1 : 0 ≤ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hK : 0 ≤ errataThm415K := by
    rw [errataThm415K_def]
    exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1
  have h2u := isTwoUniformDual_errataThm415
  have hdual : KFrame.IsDual ℝ errataThm415K errataThm415Frame errataThm415Frame :=
    (isOneUniformDual_iff.mp (isTwoUniformDual_iff.mp h2u).1).1
  have hsqrt49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hK, ?_, hdual.isFrame, h2u, spectralError_two_errataThm415, ?_, ?_, ?_⟩
  · rw [trace_errataThm415K]; norm_num
  · rw [spectralError_two_errataThm415, trace_errataThm415K, trace_sq_errataThm415K,
      show ((8 : ℝ) - 4 ^ 2 / 3) / 6 = 4 / 9 by norm_num, hsqrt49]
    norm_num
  · rw [spectralError_two_errataThm415, trace_errataThm415K,
      show ((4 : ℝ) / 3) ^ 2 - (4 - 4 ^ 2 / 3) / 6 = 2 by norm_num]
    intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [h2u.offDiag_inner_mul_inner_eq (by decide) (by decide : (0 : Fin 3) ≠ 1),
      trace_sq_errataThm415K, trace_errataThm415K, Fintype.card_fin]
    norm_num

end Theorem415DisplayCounterexample

/-! ### Discrepancy 4: Third-Coordinate Sign `+γ₁` vs. `-γ₁` in `g_2` and `\tilde{G}` -/

section Example416SignCounterexample

/-- Positive-definite diagonal operator `\mathrm{diag}(2, 1, 1)` on `EuclideanSpace ℝ (Fin 3)`. -/
def errataEx416K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diagFinThree 2 1 1

theorem errataEx416K_def :
    errataEx416K =
      LinearMap.toContinuousLinearMap
        { toFun := fun (x : EuclideanSpace ℝ (Fin 3)) ↦ WithLp.toLp 2 ![2 * x 0, 1 * x 1, 1 * x 2]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } := by rfl

@[simp, grind =]
theorem errataEx416K_apply (x : EuclideanSpace ℝ (Fin 3)) :
    errataEx416K x = WithLp.toLp 2 ![2 * x 0, x 1, x 2] := by
  refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [errataEx416K]

/-- Four-vector Parseval `errataEx416K`-frame on `EuclideanSpace ℝ (Fin 3)` (`N = 4 > n = 3`). -/
def errataEx416Frame : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
  | 1 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
  | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

theorem errataEx416Frame_def (i : Fin 4) :
    errataEx416Frame i = match i with
      | 0 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
      | 1 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
      | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
      | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem errataEx416Frame_zero : errataEx416Frame 0 = WithLp.toLp 2 ![Real.sqrt 2, 0, 0] := by rfl

@[simp, grind =]
theorem errataEx416Frame_one : errataEx416Frame 1 = WithLp.toLp 2 ![Real.sqrt 2, 0, 0] := by rfl

@[simp, grind =]
theorem errataEx416Frame_two :
    errataEx416Frame 2 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by rfl

@[simp, grind =]
theorem errataEx416Frame_three :
    errataEx416Frame 3 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by rfl

/-- Three-parameter vector family on `Fin 4 → EuclideanSpace ℝ (Fin 3)` carrying `+γ₁` in the
third coordinate of both index `0` and index `1`. -/
def errataEx416LiteralDual (α₁ β₁ γ₁ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ + α₁, β₁, γ₁]
  | 1 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ - α₁, -β₁, γ₁]
  | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

theorem errataEx416LiteralDual_def (α₁ β₁ γ₁ : ℝ) (i : Fin 4) :
    errataEx416LiteralDual α₁ β₁ γ₁ i = match i with
      | 0 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ + α₁, β₁, γ₁]
      | 1 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ - α₁, -β₁, γ₁]
      | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
      | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem errataEx416LiteralDual_zero (α₁ β₁ γ₁ : ℝ) :
    errataEx416LiteralDual α₁ β₁ γ₁ 0 = WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ + α₁, β₁, γ₁] := by rfl

@[simp, grind =]
theorem errataEx416LiteralDual_one (α₁ β₁ γ₁ : ℝ) :
    errataEx416LiteralDual α₁ β₁ γ₁ 1 = WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ - α₁, -β₁, γ₁] := by rfl

@[simp, grind =]
theorem errataEx416LiteralDual_two (α₁ β₁ γ₁ : ℝ) :
    errataEx416LiteralDual α₁ β₁ γ₁ 2 =
      WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by rfl

@[simp, grind =]
theorem errataEx416LiteralDual_three (α₁ β₁ γ₁ : ℝ) :
    errataEx416LiteralDual α₁ β₁ γ₁ 3 =
      WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by rfl

/-- On `EuclideanSpace ℝ (Fin 3)` (`N = 4 > n = 3`), `0 ≤ errataEx416K`, `errataEx416Frame` is a
Parseval `errataEx416K`-frame, and the `+γ₁` family `errataEx416LiteralDual α₁ β₁ γ₁` is an
`errataEx416K`-dual of `errataEx416Frame` if and only if `γ₁ = 0` (in particular, it is not a
`K`-dual at `(α₁, β₁, γ₁) = (0, 0, 1)`). -/
theorem errata_ex416_literal_sign_not_isDual :
    0 ≤ errataEx416K ∧
      KFrame.IsParseval ℝ errataEx416K errataEx416Frame ∧
      (∀ α₁ β₁ γ₁ : ℝ,
        KFrame.IsDual ℝ errataEx416K errataEx416Frame (errataEx416LiteralDual α₁ β₁ γ₁) ↔
          γ₁ = 0) ∧
      ¬ KFrame.IsDual ℝ errataEx416K errataEx416Frame (errataEx416LiteralDual 0 0 1) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, hs2_sq]
  have hinv_mul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hs2_ne
  have hinv_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← sq, hinv_sq]
  have hiff : ∀ α₁ β₁ γ₁ : ℝ,
      KFrame.IsDual ℝ errataEx416K errataEx416Frame (errataEx416LiteralDual α₁ β₁ γ₁) ↔
        γ₁ = 0 := by
    intro α₁ β₁ γ₁
    rw [KFrame.isDual_iff]
    refine ⟨fun h ↦ ?_, fun hγ x ↦ ?_⟩
    · have he2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (h (WithLp.toLp 2 ![0, 0, 1]))
      rw [Fin.sum_univ_four] at he2
      simp only [errataEx416LiteralDual_zero, errataEx416LiteralDual_one,
        errataEx416LiteralDual_two, errataEx416LiteralDual_three, errataEx416Frame_zero,
        errataEx416Frame_one, errataEx416Frame_two, errataEx416Frame_three, errataEx416K_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at he2
      have hprod : 2 * (γ₁ * Real.sqrt 2) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h2 | hγs
      · norm_num at h2
      · exact (mul_eq_zero.mp hγs).resolve_right hs2_ne
    · subst hγ
      rw [Fin.sum_univ_four]
      refine euclidean_fin_three_ext ?_ ?_ ?_
      · simp only [errataEx416LiteralDual_zero, errataEx416LiteralDual_one,
          errataEx416LiteralDual_two, errataEx416LiteralDual_three, errataEx416Frame_zero,
          errataEx416Frame_one, errataEx416Frame_two, errataEx416Frame_three, errataEx416K_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        linear_combination 2 * x 0 * hinv_mul
      · simp only [errataEx416LiteralDual_zero, errataEx416LiteralDual_one,
          errataEx416LiteralDual_two, errataEx416LiteralDual_three, errataEx416Frame_zero,
          errataEx416Frame_one, errataEx416Frame_two, errataEx416Frame_three, errataEx416K_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        linear_combination 2 * x 1 * hinv_self
      · simp only [errataEx416LiteralDual_zero, errataEx416LiteralDual_one,
          errataEx416LiteralDual_two, errataEx416LiteralDual_three, errataEx416Frame_zero,
          errataEx416Frame_one, errataEx416Frame_two, errataEx416Frame_three, errataEx416K_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        linear_combination 2 * x 2 * hinv_self
  refine ⟨diagFinThree_nonneg (by norm_num) (by norm_num) (by norm_num), ?_, hiff, ?_⟩
  · rw [KFrame.isParseval_iff]
    intro x
    have hadj : errataEx416K.adjoint = errataEx416K := adjoint_diagFinThree 2 1 1
    rw [Fin.sum_univ_four, hadj, norm_sq_finThree]
    simp only [errataEx416Frame_zero, errataEx416Frame_one, errataEx416Frame_two,
      errataEx416Frame_three, errataEx416K_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination 2 * x 0 ^ 2 * hs2_sq + (2 * x 1 ^ 2 + 2 * x 2 ^ 2) * hinv_sq
  · rw [hiff]
    norm_num

end Example416SignCounterexample

end Papers.arxiv_2508_01964

end
