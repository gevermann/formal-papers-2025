module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2506_12157.ScalingSkewness

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Incremental Scaling Ratios and Repair of `Cor:Skewness_as_scaling_update`

Formalizes the sharp repair and Case-1 erratum analysis for `Cor:Skewness_as_scaling_update`
(`OED-SVD-main.tex`, lines 1103–1109, `arXiv:2506.12157v1`):

* Helper formulas `localScalingEffect_eq_inv_sqrt_det` and `localScalingEffect_fin_one`, plus
  `qoiJacobian_comp_succAbove`.
* Sharp repaired identities `skewnessVec_eq_scaling_ratio`, `cor_skewness_as_scaling_update`
  (`inf'` denominator with `‖j_k‖⁻¹`), `cor_skewness_as_scaling_update_sup`,
  `cor_skewness_as_scaling_update_real`, and map-level `qoiLocalSkewness_eq_scaling_update`.
* Counterexamples `disproof_cor_skewness_as_scaling_update` (against the literal formula) and
  `disproof_cor_skewness_sup_inv` (showing replacing `‖j_k‖` by `‖j_k‖⁻¹` while keeping `sup`
  still fails).
-/

public section

namespace Papers.arxiv_2506_12157

open scoped Matrix RealInnerProductSpace ENNReal

/-! ### 1. Submatrix Scaling and Quotient/Infimum Helper Identities -/

/-- Every row of a full-row-rank matrix `J : Matrix (Fin m) (Fin n) ℝ` has positive Euclidean
norm. -/
theorem norm_rowVec_pos_of_fullRowRank {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) (k : Fin m) : 0 < ‖rowVec J k‖ :=
  lt_of_lt_of_le (norm_rowPerp_pos_of_fullRowRank hrank k) (norm_rowPerp_le_norm_rowVec J k)

/-- For full-row-rank `J : Matrix (Fin m) (Fin n) ℝ`, `localScalingEffect J` equals
`(ENNReal.ofReal √(J * Jᵀ).det)⁻¹`. -/
theorem localScalingEffect_eq_inv_sqrt_det {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    localScalingEffect J = (ENNReal.ofReal √(J * Jᵀ).det)⁻¹ := by
  have hprod : ∏ k : Fin m, J.singularValue k = √(J * Jᵀ).det := by
    rw [← lem_prod_singvals_real hrank, subspaceVolReal_def, subspaceVol_parallelepipedJ hrank,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [localScalingEffect_def,
    ← ENNReal.ofReal_prod_of_nonneg fun (k : Fin m) _ ↦ Matrix.singularValue_nonneg J k, hprod]

/-- For any `1 × n` matrix `A`, `localScalingEffect A = (ENNReal.ofReal ‖rowVec A 0‖)⁻¹`. -/
theorem localScalingEffect_fin_one {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) :
    localScalingEffect A = (ENNReal.ofReal ‖rowVec A 0‖)⁻¹ := by
  by_cases h0 : rowVec A 0 = 0
  · have hA0 : A = 0 := by
      ext i j; rw [Fin.eq_zero i]
      simpa [rowVec_apply] using congrFun (congrArg WithLp.ofLp h0) j
    have hr : A.rank < 1 := by rw [hA0, Matrix.rank_zero]; exact Nat.zero_lt_one
    rw [(localScalingEffect_eq_top_iff A).mpr hr, h0, norm_zero, ENNReal.ofReal_zero,
      ENNReal.inv_zero]
  · have hli : LinearIndependent ℝ (rowVec A) :=
      Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          smul_eq_zero] at hc
        exact hc.resolve_right h0
    have hrank : A.rank = 1 := (linearIndependent_rowVec_iff_rank_eq A).mp hli
    have hdet : (A * Aᵀ).det = ‖rowVec A 0‖ ^ 2 := by
      rw [Matrix.det_unique, Matrix.mul_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.default_eq_zero, Matrix.transpose_apply, Real.norm_eq_abs, rowVec_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sq, sq_abs, sq]
    rw [localScalingEffect_eq_inv_sqrt_det hrank, hdet, Real.sqrt_sq (norm_nonneg _)]

private lemma ennreal_mul_sup {ι : Type*} [Nonempty ι] [Fintype ι] (c : ℝ≥0∞)
    (f : ι → ℝ≥0∞) : Finset.univ.sup (fun i ↦ c * f i) = c * Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ ↦
    mul_le_mul' le_rfl (Finset.le_sup (Finset.mem_univ i))) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [Finset.sup'_eq_sup] at hi₀
  rw [hi₀]
  exact Finset.le_sup (f := fun i ↦ c * f i) (Finset.mem_univ i₀)

private lemma ennreal_sup_inv_eq_inv_inf' {ι : Type*} [Nonempty ι] [Fintype ι]
    (f : ι → ℝ≥0∞) :
    Finset.univ.sup (fun i ↦ (f i)⁻¹) = (Finset.univ.inf' Finset.univ_nonempty f)⁻¹ := by
  refine le_antisymm (Finset.sup_le fun i _ ↦
    ENNReal.inv_le_inv.mpr (Finset.inf'_le f (Finset.mem_univ i))) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [hi₀]
  exact Finset.le_sup (f := fun i ↦ (f i)⁻¹) (Finset.mem_univ i₀)

/-! ### 2. Sharp Repairs of `Cor:Skewness_as_scaling_update` -/

/-- Component-wise incremental scaling ratio formulas for `skewnessVec J k`. -/
theorem skewnessVec_eq_scaling_ratio {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    skewnessVec J k =
      localScalingEffect J /
        (ENNReal.ofReal ‖rowVec J k‖⁻¹ * localScalingEffect (J.submatrix k.succAbove id)) ∧
    skewnessVec J k =
      ENNReal.ofReal ‖rowVec J k‖ *
        (localScalingEffect J / localScalingEffect (J.submatrix k.succAbove id)) := by
  have hpos : 0 < ‖rowVec J k‖ := norm_rowVec_pos_of_fullRowRank hrank k
  refine ⟨?_, skewnessVec_eq_localScalingEffect_ratio hrank k⟩
  rw [skewnessVec_eq_localScalingEffect_div hrank k, ENNReal.ofReal_inv_of_pos hpos]

/-- Sharp repair of `Cor:Skewness_as_scaling_update` (`OED-SVD-main.tex:1106`): replacing both
`‖j_k‖` by `‖j_k‖⁻¹` and `‖·‖_∞` (`sup`) by `inf'` yields an exact identity in `ℝ≥0∞`. -/
theorem cor_skewness_as_scaling_update {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    localSkewness J =
      localScalingEffect J /
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (m + 1) ↦
          ENNReal.ofReal ‖rowVec J k‖⁻¹ * localScalingEffect (J.submatrix k.succAbove id)) := by
  let d : Fin (m + 1) → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ‖rowVec J k‖⁻¹ * localScalingEffect (J.submatrix k.succAbove id)
  calc localSkewness J
      = Finset.univ.sup (skewnessVec J) := localSkewness_def J
    _ = Finset.univ.sup (fun k ↦ localScalingEffect J * (d k)⁻¹) :=
        Finset.sup_congr rfl fun k _ ↦ by
          simpa only [div_eq_mul_inv] using (skewnessVec_eq_scaling_ratio hrank k).1
    _ = localScalingEffect J * Finset.univ.sup (fun k ↦ (d k)⁻¹) :=
        ennreal_mul_sup (localScalingEffect J) (fun k ↦ (d k)⁻¹)
    _ = localScalingEffect J / Finset.univ.inf' Finset.univ_nonempty d := by
        rw [div_eq_mul_inv, ennreal_sup_inv_eq_inv_inf']

/-- Equivalent supremum-product repair of `Cor:Skewness_as_scaling_update`. -/
theorem cor_skewness_as_scaling_update_sup {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    localSkewness J =
      localScalingEffect J *
        Finset.univ.sup (fun k : Fin (m + 1) ↦
          ENNReal.ofReal ‖rowVec J k‖ * (localScalingEffect (J.submatrix k.succAbove id))⁻¹) := by
  calc localSkewness J
      = Finset.univ.sup (skewnessVec J) := localSkewness_def J
    _ = Finset.univ.sup (fun k ↦ localScalingEffect J *
          (ENNReal.ofReal ‖rowVec J k‖ *
            (localScalingEffect (J.submatrix k.succAbove id))⁻¹)) :=
        Finset.sup_congr rfl fun k _ ↦ by
          rw [(skewnessVec_eq_scaling_ratio hrank k).2, div_eq_mul_inv, mul_left_comm]
    _ = localScalingEffect J * Finset.univ.sup (fun k ↦
          ENNReal.ofReal ‖rowVec J k‖ *
            (localScalingEffect (J.submatrix k.succAbove id))⁻¹) :=
        ennreal_mul_sup _ _

/-- Real-valued sharp repair of `Cor:Skewness_as_scaling_update`. -/
theorem cor_skewness_as_scaling_update_real {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    (localSkewness J).toReal =
      (localScalingEffect J).toReal /
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (m + 1) ↦
          ‖rowVec J k‖⁻¹ * (localScalingEffect (J.submatrix k.succAbove id)).toReal) := by
  let g : Fin (m + 1) → ℝ := fun k ↦
    ‖rowVec J k‖⁻¹ * (localScalingEffect (J.submatrix k.succAbove id)).toReal
  have hg_pos : ∀ k : Fin (m + 1), 0 < g k := fun k ↦ by
    have hrk : (J.submatrix k.succAbove id).rank = m := rank_submatrix_succAbove_eq hrank k
    have hse_ne_top : localScalingEffect (J.submatrix k.succAbove id) ≠ ⊤ :=
      (localScalingEffect_ne_top_iff _).mpr hrk
    exact mul_pos (inv_pos.mpr (norm_rowVec_pos_of_fullRowRank hrank k))
      (ENNReal.toReal_pos (localScalingEffect_ne_zero _) hse_ne_top)
  have hofReal : ∀ k : Fin (m + 1), ENNReal.ofReal (g k) =
      ENNReal.ofReal ‖rowVec J k‖⁻¹ * localScalingEffect (J.submatrix k.succAbove id) := fun k ↦ by
    have hrk : (J.submatrix k.succAbove id).rank = m := rank_submatrix_succAbove_eq hrank k
    have hse_ne_top : localScalingEffect (J.submatrix k.succAbove id) ≠ ⊤ :=
      (localScalingEffect_ne_top_iff _).mpr hrk
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), ENNReal.ofReal_toReal hse_ne_top]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ENNReal.ofReal (g k)) =
      ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty g) := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦
      ENNReal.ofReal_le_ofReal (Finset.inf'_le g (Finset.mem_univ k)))
    rw [hk₀]
    exact Finset.inf'_le (fun k ↦ ENNReal.ofReal (g k)) (Finset.mem_univ k₀)
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty g := by rw [hk₀]; exact hg_pos k₀
  have hSE_ne_top : localScalingEffect J ≠ ⊤ := (localScalingEffect_ne_top_iff J).mpr hrank
  calc (localSkewness J).toReal
      = (localScalingEffect J /
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ENNReal.ofReal (g k))).toReal := by
          rw [cor_skewness_as_scaling_update hrank]
          simp_rw [hofReal]
    _ = (localScalingEffect J *
          (ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty g))⁻¹).toReal := by
          rw [hinf_eq, div_eq_mul_inv]
    _ = (localScalingEffect J).toReal / Finset.univ.inf' Finset.univ_nonempty g := by
          rw [← ENNReal.ofReal_inv_of_pos hinf_pos, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (inv_nonneg.mpr hinf_pos.le), div_eq_mul_inv]

/-- Deleting output coordinate `k` deletes row `k` of `qoiJacobian Q x` where differentiable. -/
theorem qoiJacobian_comp_succAbove {m n : ℕ} {Q : (Fin n → ℝ) → (Fin (m + 1) → ℝ)}
    {x : Fin n → ℝ} (hQ : DifferentiableAt ℝ Q x) (k : Fin (m + 1)) :
    qoiJacobian (fun y i ↦ Q y (k.succAbove i)) x =
      (qoiJacobian Q x).submatrix k.succAbove id := by
  let P : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    { toFun := fun y i ↦ y (k.succAbove i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := continuous_pi fun i ↦ continuous_apply _ }
  have hf := (P.hasFDerivAt.comp x hQ.hasFDerivAt).fderiv
  ext i j
  rw [qoiJacobian_apply, show (fun y i ↦ Q y (k.succAbove i)) = P ∘ Q from rfl, hf,
    Matrix.submatrix_apply, id_eq, qoiJacobian_apply]
  rfl

/-- Deleting output coordinate `k` gives `qoiLocalScaling` of the `k`-deleted submatrix. -/
theorem qoiLocalScaling_comp_succAbove {m n : ℕ} {Q : (Fin n → ℝ) → (Fin (m + 1) → ℝ)}
    {x : Fin n → ℝ} (hQ : DifferentiableAt ℝ Q x) (k : Fin (m + 1)) :
    qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x =
      localScalingEffect ((qoiJacobian Q x).submatrix k.succAbove id) := by
  rw [qoiLocalScaling_def, qoiJacobian_comp_succAbove hQ k]

/-- Map-level pointwise sharp repair of `Cor:Skewness_as_scaling_update` at any parameter `x`
where `Q` is differentiable and `qoiJacobian Q x` has full row rank `m + 1`. -/
theorem qoiLocalSkewness_eq_scaling_update {m n : ℕ} {Q : (Fin n → ℝ) → (Fin (m + 1) → ℝ)}
    {x : Fin n → ℝ} (hQ : DifferentiableAt ℝ Q x)
    (hrank : (qoiJacobian Q x).rank = m + 1) :
    qoiLocalSkewness Q x =
      qoiLocalScaling Q x /
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (m + 1) ↦
          ENNReal.ofReal ‖rowVec (qoiJacobian Q x) k‖⁻¹ *
            qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x) := by
  rw [qoiLocalSkewness_def, qoiLocalScaling_def, cor_skewness_as_scaling_update hrank]
  simp_rw [qoiLocalScaling_comp_succAbove hQ]

/-! ### 3. Case-1 Disproofs of the Literal Formula in `Cor:Skewness_as_scaling_update` -/

private lemma diag23_det : (Matrix.diagonal ![(2 : ℝ), 3]).det = 6 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num

private lemma diag23_rank : (Matrix.diagonal ![(2 : ℝ), 3]).rank = 2 :=
  (isUnit_det_iff_rank_eq _).mp (diag23_det ▸ isUnit_iff_ne_zero.mpr (by norm_num))

private lemma diag23_se : localScalingEffect (Matrix.diagonal ![(2 : ℝ), 3]) = 6⁻¹ := by
  have hprod : ∏ k : Fin 2, (Matrix.diagonal ![(2 : ℝ), 3]).singularValue k = 6 := by
    rw [← abs_det_eq_prod_singularValue, diag23_det]; norm_num
  rw [localScalingEffect_of_rank_eq diag23_rank, hprod, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **Case-1 Disproof 1** against the literal formula in `Cor:Skewness_as_scaling_update`
(`OED-SVD-main.tex:1106`): on `J = diag(2, 3)`, `localSkewness J = 1` whereas the literal RHS
evaluates to `9⁻¹ ≠ 1`. Includes the corresponding linear QoI map statement. -/
theorem disproof_cor_skewness_as_scaling_update :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ J *ᵥ x
    let rhs := localScalingEffect J / Finset.univ.sup (fun k : Fin 2 ↦
      ENNReal.ofReal ‖rowVec J k‖ * localScalingEffect (J.submatrix k.succAbove id))
    J.rank = 2 ∧
    localScalingEffect J = 6⁻¹ ∧
    localSkewness J = 1 ∧
    rhs = 9⁻¹ ∧
    localSkewness J ≠ rhs ∧
    ∀ x : Fin 2 → ℝ,
      (qoiJacobian Q x).rank = 2 ∧
      qoiLocalSkewness Q x = 1 ∧
      qoiLocalSkewness Q x ≠
        qoiLocalScaling Q x / Finset.univ.sup (fun k : Fin 2 ↦
          ENNReal.ofReal ‖rowVec (qoiJacobian Q x) k‖ *
            qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x) := by
  intro J Q rhs
  have hrank : J.rank = 2 := diag23_rank
  have hSE : localScalingEffect J = 6⁻¹ := diag23_se
  have horth : ∀ i j : Fin 2, i ≠ j → ⟪rowVec J i, rowVec J j⟫ = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (simp [J, PiLp.inner_apply])
  have hSK : localSkewness J = 1 := (localSkewness_eq_one_iff (by norm_num) hrank).mpr horth
  have hn0 : ‖rowVec J 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [J, Fin.sum_univ_two]
  have hn1 : ‖rowVec J 1‖ = 3 := by
    rw [EuclideanSpace.norm_eq]; simp [J, Fin.sum_univ_two]
  have hsub0 : ‖rowVec (J.submatrix (0 : Fin 2).succAbove id) 0‖ = 3 := by
    rw [EuclideanSpace.norm_eq]; simp [J, Fin.sum_univ_two]
  have hsub1 : ‖rowVec (J.submatrix (1 : Fin 2).succAbove id) 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [J, Fin.sum_univ_two]
  have ht0 : ENNReal.ofReal ‖rowVec J 0‖ *
      localScalingEffect (J.submatrix (0 : Fin 2).succAbove id) = 2 / 3 := by
    rw [localScalingEffect_fin_one, hn0, hsub0, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
  have ht1 : ENNReal.ofReal ‖rowVec J 1‖ *
      localScalingEffect (J.submatrix (1 : Fin 2).succAbove id) = 3 / 2 := by
    rw [localScalingEffect_fin_one, hn1, hsub1, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
  have hsup : Finset.univ.sup (fun k : Fin 2 ↦
      ENNReal.ofReal ‖rowVec J k‖ * localScalingEffect (J.submatrix k.succAbove id)) = 3 / 2 := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
    · fin_cases k
      · change ENNReal.ofReal ‖rowVec J 0‖ *
          localScalingEffect (J.submatrix (0 : Fin 2).succAbove id) ≤ _
        rw [ht0]
        exact ENNReal.div_le_div (by norm_num) (by norm_num)
      · change ENNReal.ofReal ‖rowVec J 1‖ *
          localScalingEffect (J.submatrix (1 : Fin 2).succAbove id) ≤ _; rw [ht1]
    · simpa only [← ht1] using Finset.le_sup (f := fun k : Fin 2 ↦
        ENNReal.ofReal ‖rowVec J k‖ * localScalingEffect (J.submatrix k.succAbove id))
        (Finset.mem_univ 1)
  have hrhs : rhs = 9⁻¹ := by
    change localScalingEffect J / Finset.univ.sup _ = 9⁻¹
    rw [hSE, hsup, ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      show (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) from by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_div_of_pos (by norm_num), show (6 : ℝ)⁻¹ / (3 / 2) = 9⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hne : localSkewness J ≠ rhs := by
    rw [hSK, hrhs, ne_eq, eq_comm, ENNReal.inv_eq_one]; norm_num
  refine ⟨hrank, hSE, hSK, hrhs, hne, fun x ↦ ?_⟩
  have hQdiff : DifferentiableAt ℝ Q x :=
    (Matrix.mulVecLin J).toContinuousLinearMap.differentiableAt
  have hQsub : ∀ k : Fin 2, qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x =
      localScalingEffect (J.submatrix k.succAbove id) := fun k ↦ by
    rw [qoiLocalScaling_comp_succAbove hQdiff k]; dsimp only [Q]; rw [qoiJacobian_linear]
  refine ⟨by dsimp only [Q]; rwa [qoiJacobian_linear],
    by dsimp only [Q]; rwa [qoiLocalSkewness_def, qoiJacobian_linear], ?_⟩
  rw [qoiLocalSkewness_def, qoiLocalScaling_def]
  simp_rw [hQsub]
  dsimp only [Q]
  rwa [qoiJacobian_linear]

private noncomputable def cexMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]

private lemma cexMatrix_det : cexMatrix.det = 1 := by
  rw [Matrix.det_fin_three]; simp [cexMatrix]

private lemma cexMatrix_rank : cexMatrix.rank = 3 :=
  (isUnit_det_iff_rank_eq _).mp (cexMatrix_det ▸ isUnit_one)

private lemma cexMatrix_rowPerp_val (k : Fin 3) (u p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ otherRowSpace cexMatrix k) (hu : u = rowVec cexMatrix k - p)
    (hrow : ∀ i : Fin 3, i ≠ k → ⟪rowVec cexMatrix i, u⟫ = 0) :
    rowPerp cexMatrix k = u := by
  have horth : u ∈ (otherRowSpace cexMatrix k)ᗮ := by
    rw [otherRowSpace_def, Submodule.mem_orthogonal]; rintro v hv
    induction hv using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, hi, rfl⟩; exact hrow i hi
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [rowPerp_def, rowProj_def,
    Submodule.eq_starProjection_of_mem_orthogonal hp (hu ▸ horth), ← hu]

private lemma cexMatrix_sk : localSkewness cexMatrix = ENNReal.ofReal √2 := by
  have hperp0 : rowPerp cexMatrix 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2, 0] := by
    refine cexMatrix_rowPerp_val 0 (WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2, 0])
      (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2, 0]) ?_
      (by ext j; fin_cases j <;> simp [cexMatrix] <;> norm_num) fun i hi ↦ ?_
    · rw [otherRowSpace_def, show WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2, 0] =
        (1 / 2 : ℝ) • rowVec cexMatrix 1 from by ext j; fin_cases j <;> simp [cexMatrix]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩)
    · fin_cases i
      · exact absurd rfl hi
      · simp [PiLp.inner_apply, Fin.sum_univ_three, cexMatrix]; norm_num
      · simp [PiLp.inner_apply, Fin.sum_univ_three, cexMatrix]
  have hperp1 : rowPerp cexMatrix 1 = WithLp.toLp 2 ![0, 1, 0] := by
    refine cexMatrix_rowPerp_val 1 (WithLp.toLp 2 ![0, 1, 0])
      (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ?_
      (by ext j; fin_cases j <;> simp [cexMatrix]) fun i hi ↦ ?_
    · rw [otherRowSpace_def]
      exact Submodule.subset_span ⟨0, by decide, by ext j; fin_cases j <;> simp [cexMatrix]⟩
    · fin_cases i <;> first
        | exact absurd rfl hi
        | simp [PiLp.inner_apply, Fin.sum_univ_three, cexMatrix]
  have hperp2 : rowPerp cexMatrix 2 = WithLp.toLp 2 ![0, 0, 1] := by
    refine cexMatrix_rowPerp_val 2 (WithLp.toLp 2 ![0, 0, 1]) 0 (zero_mem _)
      (by ext j; fin_cases j <;> simp [cexMatrix]) fun i hi ↦ ?_
    fin_cases i <;> first
      | exact absurd rfl hi
      | simp [PiLp.inner_apply, Fin.sum_univ_three, cexMatrix]
  have hp0 : ‖rowPerp cexMatrix 0‖ = 1 / √2 := by
    rw [hperp0, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
  have hp1 : ‖rowPerp cexMatrix 1‖ = 1 := by
    rw [hperp1, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hp2 : ‖rowPerp cexMatrix 2‖ = 1 := by
    rw [hperp2, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hn0 : ‖rowVec cexMatrix 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]
  have hn1 : ‖rowVec cexMatrix 1‖ = √2 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]; norm_num
  have hn2 : ‖rowVec cexMatrix 2‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]
  have hsk0 : skewnessVec cexMatrix 0 = ENNReal.ofReal √2 := by
    have hne : (1 / √2 : ℝ) ≠ 0 := by positivity
    rw [skewnessVec_def, hp0, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hn0, one_div, one_div,
      inv_inv]
  have hsk1 : skewnessVec cexMatrix 1 = ENNReal.ofReal √2 := by
    rw [skewnessVec_def, hp1, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, hn1, div_one]
  have hsk2 : skewnessVec cexMatrix 2 = 1 := by
    rw [skewnessVec_def, hp2, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, hn2, div_one,
      ENNReal.ofReal_one]
  rw [localSkewness_def]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
  · fin_cases k
    · exact hsk0.le
    · exact hsk1.le
    · change skewnessVec cexMatrix 2 ≤ _
      rw [hsk2, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  · simpa only [← hsk0] using Finset.le_sup (f := skewnessVec cexMatrix) (Finset.mem_univ 0)

/-- **Case-1 Disproof 2** against fixing only the row-norm factor to `‖j_k‖⁻¹` while keeping `sup`
(`‖·‖_∞`): on `![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]`, `localSkewness = ENNReal.ofReal √2` while
the supremum-denominator formula gives `1 ≠ ENNReal.ofReal √2`. -/
theorem disproof_cor_skewness_sup_inv :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
    let Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ J *ᵥ x
    let rhs := localScalingEffect J / Finset.univ.sup (fun k : Fin 3 ↦
      ENNReal.ofReal ‖rowVec J k‖⁻¹ * localScalingEffect (J.submatrix k.succAbove id))
    J.rank = 3 ∧
    localScalingEffect J = 1 ∧
    localSkewness J = ENNReal.ofReal √2 ∧
    rhs = 1 ∧
    localSkewness J ≠ rhs ∧
    ∀ x : Fin 3 → ℝ,
      (qoiJacobian Q x).rank = 3 ∧
      qoiLocalSkewness Q x = ENNReal.ofReal √2 ∧
      qoiLocalSkewness Q x ≠
        qoiLocalScaling Q x / Finset.univ.sup (fun k : Fin 3 ↦
          ENNReal.ofReal ‖rowVec (qoiJacobian Q x) k‖⁻¹ *
            qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x) := by
  intro J Q rhs
  have hJ : J = cexMatrix := rfl
  have hrank : cexMatrix.rank = 3 := cexMatrix_rank
  have hSE : localScalingEffect cexMatrix = 1 := by
    have hprod : ∏ k : Fin 3, cexMatrix.singularValue k = 1 := by
      rw [← abs_det_eq_prod_singularValue, cexMatrix_det, abs_one]
    rw [localScalingEffect_of_rank_eq hrank, hprod, inv_one, ENNReal.ofReal_one]
  have hSK : localSkewness cexMatrix = ENNReal.ofReal √2 := cexMatrix_sk
  have hrk : ∀ k : Fin 3, (cexMatrix.submatrix k.succAbove id).rank = 2 :=
    fun k ↦ rank_submatrix_succAbove_eq hrank k
  have hsub0 : (cexMatrix.submatrix (0 : Fin 3).succAbove id *
      (cexMatrix.submatrix (0 : Fin 3).succAbove id)ᵀ).det = 2 := by
    rw [Matrix.det_fin_two]
    simp [cexMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hsub1 : (cexMatrix.submatrix (1 : Fin 3).succAbove id *
      (cexMatrix.submatrix (1 : Fin 3).succAbove id)ᵀ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [cexMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have hsub2 : (cexMatrix.submatrix (2 : Fin 3).succAbove id *
      (cexMatrix.submatrix (2 : Fin 3).succAbove id)ᵀ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [cexMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.succAbove]
  have hse0 : localScalingEffect (cexMatrix.submatrix (0 : Fin 3).succAbove id) =
      (ENNReal.ofReal √2)⁻¹ := by
    rw [localScalingEffect_eq_inv_sqrt_det (hrk 0), hsub0]
  have hse1 : localScalingEffect (cexMatrix.submatrix (1 : Fin 3).succAbove id) = 1 := by
    rw [localScalingEffect_eq_inv_sqrt_det (hrk 1), hsub1, Real.sqrt_one, ENNReal.ofReal_one,
      inv_one]
  have hse2 : localScalingEffect (cexMatrix.submatrix (2 : Fin 3).succAbove id) = 1 := by
    rw [localScalingEffect_eq_inv_sqrt_det (hrk 2), hsub2, Real.sqrt_one, ENNReal.ofReal_one,
      inv_one]
  have hn0 : ‖rowVec cexMatrix 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]
  have hn1 : ‖rowVec cexMatrix 1‖ = √2 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]; norm_num
  have hn2 : ‖rowVec cexMatrix 2‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [cexMatrix, Fin.sum_univ_three]
  have ht2 : ENNReal.ofReal ‖rowVec cexMatrix 2‖⁻¹ *
      localScalingEffect (cexMatrix.submatrix (2 : Fin 3).succAbove id) = 1 := by
    rw [hn2, hse2, inv_one, ENNReal.ofReal_one, mul_one]
  have hle1 : ENNReal.ofReal (√2)⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
  have hsup : Finset.univ.sup (fun k : Fin 3 ↦ ENNReal.ofReal ‖rowVec cexMatrix k‖⁻¹ *
      localScalingEffect (cexMatrix.submatrix k.succAbove id)) = 1 := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
    · fin_cases k
      · change ENNReal.ofReal ‖rowVec cexMatrix 0‖⁻¹ *
          localScalingEffect (cexMatrix.submatrix (0 : Fin 3).succAbove id) ≤ 1
        rw [hn0, hse0, inv_one, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
        exact hle1
      · change ENNReal.ofReal ‖rowVec cexMatrix 1‖⁻¹ *
          localScalingEffect (cexMatrix.submatrix (1 : Fin 3).succAbove id) ≤ 1
        rw [hn1, hse1, mul_one]; exact hle1
      · change ENNReal.ofReal ‖rowVec cexMatrix 2‖⁻¹ *
          localScalingEffect (cexMatrix.submatrix (2 : Fin 3).succAbove id) ≤ 1
        rw [ht2]
    · simpa only [← ht2] using Finset.le_sup (f := fun k : Fin 3 ↦
        ENNReal.ofReal ‖rowVec cexMatrix k‖⁻¹ *
          localScalingEffect (cexMatrix.submatrix k.succAbove id)) (Finset.mem_univ 2)
  have hrhs : rhs = 1 := by
    dsimp only [rhs]; rw [hJ, hSE, hsup, div_one]
  have hne : localSkewness cexMatrix ≠ rhs := by
    rw [hSK, hrhs, ← ENNReal.ofReal_one, ne_eq, ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _)
      zero_le_one]
    intro h; have := congrArg (· ^ 2) h; norm_num at this
  refine ⟨hJ ▸ hrank, hJ ▸ hSE, hJ ▸ hSK, hrhs, hJ ▸ hne, fun x ↦ ?_⟩
  have hQdiff : DifferentiableAt ℝ Q x :=
    (Matrix.mulVecLin J).toContinuousLinearMap.differentiableAt
  have hQsub : ∀ k : Fin 3, qoiLocalScaling (fun y i ↦ Q y (k.succAbove i)) x =
      localScalingEffect (J.submatrix k.succAbove id) := fun k ↦ by
    rw [qoiLocalScaling_comp_succAbove hQdiff k]; dsimp only [Q]; rw [qoiJacobian_linear]
  refine ⟨by dsimp only [Q]; rwa [qoiJacobian_linear, hJ],
    by dsimp only [Q]; rwa [qoiLocalSkewness_def, qoiJacobian_linear, hJ], ?_⟩
  rw [qoiLocalSkewness_def, qoiLocalScaling_def]
  simp_rw [hQsub]
  dsimp only [Q]
  rwa [qoiJacobian_linear, hJ]

end Papers.arxiv_2506_12157
