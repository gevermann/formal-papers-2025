module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Interior Ray Descent for the RLT-Strengthened QSMB SDP Relaxation

This module provides interior-ray and active-RLT tangent machinery (`activeRLTSet`,
`exists_rankOne_tangent`, `exists_ray_exit_step`) for the RLT-strengthened QSMB SDP relaxation
`Papers.arxiv_2504_03996.qsmbSDPFeasible` (`arXiv:2504.03996v3`). Given an interior SDP
solution `(x*, X*)` with `Y* = X* - x* (x*)ᵀ ≠ 0`, it analyzes active RLT tangent equations
and ray exits preserving active RLT inequalities.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section QSMBRay

/-- Active RLT constraints `{(a, b) : (x xᵀ + Y) a b = x a}` at `(x, Y)`. -/
noncomputable def activeRLTSet {n : ℕ} (x : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun ab : Fin n × Fin n ↦
    (Matrix.vecMulVec x x + Y) ab.1 ab.2 = x ab.1

theorem mem_activeRLTSet_iff {n : ℕ} {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    {a b : Fin n} :
    (a, b) ∈ activeRLTSet x Y ↔ x a * x b + Y a b = x a := by
  rw [activeRLTSet, Finset.mem_filter]
  simp [Matrix.vecMulVec_apply]

private lemma quadForm_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa using hM.dotProduct_mulVec_nonneg v

lemma mulVec_eq_zero_of_quadForm_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {v : Fin n → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  ext i
  by_contra hi
  have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
    have h := congrFun (congrFun hM.isHermitian b) a
    simpa using h
  let w : Fin n → ℝ := Pi.single i 1
  have hvw : v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) i := by
    simp only [dotProduct, Matrix.mulVec, w, Pi.single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : (∑ k : Fin n, M j k * (if k = i then (1 : ℝ) else 0)) = M j i := by
      have h1 : (∑ k : Fin n, M j k * (if k = i then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = i then M j i else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hki : k = i <;> simp [hki]
      rw [h1, Finset.sum_ite_eq']; simp
    rw [hk, hsym j i, mul_comm]
  have hwv : w ⬝ᵥ (M *ᵥ v) = (M *ᵥ v) i := by
    simp only [dotProduct, w, Pi.single_apply]
    have h1 : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * (M *ᵥ v) j) =
        ∑ j : Fin n, if j = i then (M *ᵥ v) i else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
    rw [h1, Finset.sum_ite_eq']; simp
  have hw_nn : 0 ≤ w ⬝ᵥ (M *ᵥ w) := quadForm_nonneg_of_posSemidef hM w
  let d : ℝ := w ⬝ᵥ (M *ᵥ w) + 1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let s : ℝ := -(M *ᵥ v) i / d
  have hquad := quadForm_nonneg_of_posSemidef hM (v + s • w)
  have hexp : (v + s • w) ⬝ᵥ (M *ᵥ (v + s • w)) =
      v ⬝ᵥ (M *ᵥ v) + s * (v ⬝ᵥ (M *ᵥ w) + w ⬝ᵥ (M *ᵥ v)) + s ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hexp, hv, hvw, hwv] at hquad
  have hvi_ne : (M *ᵥ v) i ≠ 0 := hi
  have hcalc : 0 + s * ((M *ᵥ v) i + (M *ᵥ v) i) + s ^ 2 * (w ⬝ᵥ (M *ᵥ w)) =
      -(((M *ᵥ v) i) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2)) / d ^ 2 := by
    dsimp [s, d]
    field_simp [hvi_ne, hd_pos.ne']
    ring
  rw [hcalc] at hquad
  have hnum_pos : 0 < ((M *ᵥ v) i) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2) :=
    mul_pos (sq_pos_of_ne_zero hi) (by linarith)
  have hneg : -(((M *ᵥ v) i) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2)) / d ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) (sq_pos_of_pos hd_pos)
  linarith

lemma mulVec_entry_sq_le_diag_mul_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → ℝ) (i : Fin n) :
    ((M *ᵥ v) i) ^ 2 ≤ M i i * (v ⬝ᵥ (M *ᵥ v)) := by
  have hdiag_nn : 0 ≤ M i i := hM.diag_nonneg
  have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
    have h := congrFun (congrFun hM.isHermitian b) a
    simpa using h
  let w : Fin n → ℝ := Pi.single i 1
  have hw_quad : w ⬝ᵥ (M *ᵥ w) = M i i := by
    simp only [dotProduct, Matrix.mulVec, w, Pi.single_apply]
    have h2 : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) *
        ∑ k : Fin n, M j k * (if k = i then (1 : ℝ) else 0)) =
        ∑ j : Fin n, if j = i then M i i else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hk : (∑ k : Fin n, M j k * (if k = j then (1 : ℝ) else 0)) = M j j := by
          have h3 : (∑ k : Fin n, M j k * (if k = j then (1 : ℝ) else 0)) =
              ∑ k : Fin n, if k = j then M j j else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
          rw [h3, Finset.sum_ite_eq']; simp
        rw [hk]; simp
      · simp [hji]
    rw [h2, Finset.sum_ite_eq']; simp
  have hvw : v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) i := by
    simp only [dotProduct, Matrix.mulVec, w, Pi.single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : (∑ k : Fin n, M j k * (if k = i then (1 : ℝ) else 0)) = M j i := by
      have h1 : (∑ k : Fin n, M j k * (if k = i then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = i then M j i else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hki : k = i <;> simp [hki]
      rw [h1, Finset.sum_ite_eq']; simp
    rw [hk, hsym j i, mul_comm]
  have hwv : w ⬝ᵥ (M *ᵥ v) = (M *ᵥ v) i := by
    simp only [dotProduct, w, Pi.single_apply]
    have h1 : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * (M *ᵥ v) j) =
        ∑ j : Fin n, if j = i then (M *ᵥ v) i else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
    rw [h1, Finset.sum_ite_eq']; simp
  rcases eq_or_lt_of_le hdiag_nn with h0 | hpos
  · rw [← h0, zero_mul]
    rw [← h0] at hw_quad
    have hMw : M *ᵥ w = 0 := mulVec_eq_zero_of_quadForm_eq_zero hM hw_quad
    have hvi : (M *ᵥ v) i = 0 := by
      have hdot : v ⬝ᵥ (M *ᵥ w) = 0 := by rw [hMw, dotProduct_zero]
      linarith
    rw [hvi]; norm_num
  · let s : ℝ := -(M *ᵥ v) i / M i i
    have hquad := quadForm_nonneg_of_posSemidef hM (v + s • w)
    have hexp : (v + s • w) ⬝ᵥ (M *ᵥ (v + s • w)) =
        v ⬝ᵥ (M *ᵥ v) + s * (v ⬝ᵥ (M *ᵥ w) + w ⬝ᵥ (M *ᵥ v)) + s ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexp, hvw, hwv, hw_quad] at hquad
    have hcalc : v ⬝ᵥ (M *ᵥ v) + s * ((M *ᵥ v) i + (M *ᵥ v) i) + s ^ 2 * M i i =
        v ⬝ᵥ (M *ᵥ v) - ((M *ᵥ v) i) ^ 2 / M i i := by
      dsimp [s]
      field_simp [hpos.ne']
      ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hpos] at hquad
    linarith

lemma exists_diag_pos_of_posSemidef_ne_zero {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) (hY0 : Y ≠ 0) :
    ∃ k₀ : Fin n, 0 < Y k₀ k₀ := by
  by_contra hall
  push Not at hall
  have hdiag0 : ∀ k : Fin n, Y k k = 0 := fun k ↦ le_antisymm (hall k) hY.diag_nonneg
  apply hY0
  ext i j
  have hquad := mulVec_entry_sq_le_diag_mul_quadForm hY (Pi.single j 1) i
  rw [hdiag0 i, zero_mul] at hquad
  have hcol : (Y *ᵥ Pi.single j 1) i = Y i j := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (∑ k : Fin n, Y i k * (if k = j then (1 : ℝ) else 0)) =
        ∑ k : Fin n, if k = j then Y i j else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
    rw [h1, Finset.sum_ite_eq']; simp
  rw [hcol] at hquad
  exact le_antisymm (le_of_not_gt fun hpos ↦ by nlinarith [sq_pos_of_pos hpos])
    (le_of_not_gt fun hneg ↦ by nlinarith [sq_pos_of_neg hneg])

lemma posSemidef_add_mul_symm_mul_of_small {n : ℕ} {Y S : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) (hS : S.IsSymm) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → (Y + t • (Y * S * Y)).PosSemidef := by
  have hY_symm : Y.IsSymm := hY.isHermitian
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |S i j| * (Y i i + Y j j + 1) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |S i j| * (Y i i + Y j j + 1) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (abs_nonneg _) (by linarith [hY.diag_nonneg (i := i), hY.diag_nonneg (i := j)])
    linarith
  refine ⟨1 / C, one_div_pos.mpr hC_pos, fun t ht ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    rw [hY_symm.apply i j]
    congr 2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hY_symm.apply i y, hS.apply y x, hY_symm.apply x j]
    ring
  · have hquad_v : 0 ≤ v ⬝ᵥ (Y *ᵥ v) := quadForm_nonneg_of_posSemidef hY v
    have hsplit : v ⬝ᵥ ((Y + t • (Y * S * Y)) *ᵥ v) =
        v ⬝ᵥ (Y *ᵥ v) + t * (v ⬝ᵥ ((Y * S * Y) *ᵥ v)) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [star_trivial, hsplit]
    have hpert_eq : v ⬝ᵥ ((Y * S * Y) *ᵥ v) =
        ∑ i : Fin n, ∑ j : Fin n, S i j * ((Y *ᵥ v) i * (Y *ᵥ v) j) := by
      have hvec : v ᵥ* Y = Y *ᵥ v := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hY_symm.apply, mul_comm]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvec]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hpert_bound : |v ⬝ᵥ ((Y * S * Y) *ᵥ v)| ≤ C * (v ⬝ᵥ (Y *ᵥ v)) := by
      rw [hpert_eq]
      calc |∑ i : Fin n, ∑ j : Fin n, S i j * ((Y *ᵥ v) i * (Y *ᵥ v) j)|
          ≤ ∑ i : Fin n, |∑ j : Fin n, S i j * ((Y *ᵥ v) i * (Y *ᵥ v) j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |S i j * ((Y *ᵥ v) i * (Y *ᵥ v) j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |S i j| * (Y i i + Y j j + 1) * (v ⬝ᵥ (Y *ᵥ v)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hi := mulVec_entry_sq_le_diag_mul_quadForm hY v i
            have hj := mulVec_entry_sq_le_diag_mul_quadForm hY v j
            have habs_ij : |(Y *ᵥ v) i * (Y *ᵥ v) j| ≤
                (1 / 2 : ℝ) * (((Y *ᵥ v) i) ^ 2 + ((Y *ᵥ v) j) ^ 2) := by
              rw [abs_mul]
              nlinarith [sq_nonneg (|(Y *ᵥ v) i| - |(Y *ᵥ v) j|),
                sq_abs ((Y *ᵥ v) i), sq_abs ((Y *ᵥ v) j)]
            nlinarith [hY.diag_nonneg (i := i), hY.diag_nonneg (i := j)]
        _ ≤ C * (v ⬝ᵥ (Y *ᵥ v)) := by
            simp_rw [← Finset.sum_mul]
            have : (∑ i : Fin n, ∑ j : Fin n, |S i j| * (Y i i + Y j j + 1)) ≤ C := by
              dsimp [C]; linarith
            exact mul_le_mul_of_nonneg_right this hquad_v
    have ht_bound : |t * (v ⬝ᵥ ((Y * S * Y) *ᵥ v))| ≤ v ⬝ᵥ (Y *ᵥ v) := by
      rw [abs_mul]
      calc |t| * |v ⬝ᵥ ((Y * S * Y) *ᵥ v)|
          ≤ (1 / C) * (C * (v ⬝ᵥ (Y *ᵥ v))) :=
            mul_le_mul ht hpert_bound (abs_nonneg _) (by positivity)
        _ = v ⬝ᵥ (Y *ᵥ v) := by field_simp [hC_pos.ne']
    linarith [(abs_le.mp ht_bound).1]

lemma exists_kernel_increase_of_not_posDef_on_range {n : ℕ}
    {Y Y_next B : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) (hY0 : Y ≠ 0) (hY_next : Y_next.PosSemidef) (hB : B.IsSymm)
    (hker_le : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker Y_next.mulVecLin)
    (hnot_psd : ¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ s ∈ Set.Icc (0 : ℝ) ε, (Y_next + s • (Y * B * Y)).PosSemidef) :
    Module.finrank ℝ (LinearMap.ker Y.mulVecLin) <
      Module.finrank ℝ (LinearMap.ker Y_next.mulVecLin) := by
  by_contra hnot_lt
  have hfin_eq : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker Y_next.mulVecLin) :=
    le_antisymm (Submodule.finrank_mono hker_le) (Nat.le_of_not_lt hnot_lt)
  have hker_eq : LinearMap.ker Y.mulVecLin = LinearMap.ker Y_next.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hker_le hfin_eq
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.ker Y.mulVecLin).map e.toLinearMap
  have hK_mem : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ K ↔ Y *ᵥ u.ofLp = 0 := by
    intro u
    simp only [K, Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hu; exact ⟨u.ofLp, hu, rfl⟩
  let Sphere : Set (EuclideanSpace ℝ (Fin n)) := {u | ‖u‖ = 1 ∧ u ∈ Kᗮ}
  have hSphere_ne : Sphere.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hK_all : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ K := by
      intro u
      obtain ⟨wK, hwK, hwO⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) u
      have horth0 : u - wK = 0 := by
        by_contra hne0
        have hnorm_pos : 0 < ‖u - wK‖ := norm_pos_iff.mpr hne0
        have hmem : (‖u - wK‖⁻¹ • (u - wK)) ∈ Sphere := by
          refine ⟨?_, Kᗮ.smul_mem _ hwO⟩
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
        rw [hemp] at hmem
        exact Set.notMem_empty _ hmem
      have heq_u : u = wK := sub_eq_zero.mp horth0
      rwa [heq_u]
    apply hY0
    ext i j
    have hj_zero : Y *ᵥ Pi.single j 1 = 0 := (hK_mem _).mp (hK_all (e (Pi.single j 1)))
    have hcol : (Y *ᵥ Pi.single j 1) i = Y i j := by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y i k * (if k = j then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = j then Y i j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [h1, Finset.sum_ite_eq']; simp
    rw [← hcol, hj_zero]; rfl
  have hSphere_comp : IsCompact Sphere := by
    have heq : Sphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (Kᗮ : Set _) := by
      ext u; simp [Sphere]
    rw [heq]
    exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right K.isClosed_orthogonal
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (Y_next *ᵥ u.ofLp)
  have hf_cont : Continuous f := by
    dsimp [f]
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hSphere_comp.exists_isMinOn hSphere_ne hf_cont.continuousOn
  have hm_pos : 0 < f u₀ := by
    have hnn : 0 ≤ f u₀ := quadForm_nonneg_of_posSemidef hY_next u₀.ofLp
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
    have hmul0 : Y_next *ᵥ u₀.ofLp = 0 := mulVec_eq_zero_of_quadForm_eq_zero hY_next h0
    have hu₀_kerY : Y *ᵥ u₀.ofLp = 0 := by
      have hmem : u₀.ofLp ∈ LinearMap.ker Y_next.mulVecLin := hmul0
      rw [← hker_eq] at hmem
      exact hmem
    have hu₀_K : u₀ ∈ K := (hK_mem u₀).mpr hu₀_kerY
    have hinner0 : inner ℝ u₀ u₀ = 0 := (K.mem_orthogonal' u₀).mp hu₀_mem.2 u₀ hu₀_K
    have hu₀_zero : u₀ = 0 := inner_self_eq_zero.mp hinner0
    have hnorm0 : ‖u₀‖ = 0 := by simp [hu₀_zero]
    linarith [hu₀_mem.1]
  have hY_symm : Y.IsSymm := hY.isHermitian
  have hY_next_symm : Y_next.IsSymm := hY_next.isHermitian
  have hΔY_symm : (Y * B * Y).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hY_symm.apply i y, hB.apply y x, hY_symm.apply x j]
    ring
  let CB : ℝ := (∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1)) *
    (∑ i : Fin n, Y i i) + 1
  have hCB_pos : 0 < CB := by
    dsimp [CB]
    have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (abs_nonneg _) (by linarith [hY.diag_nonneg (i := i), hY.diag_nonneg (i := j)])
    have h2 : 0 ≤ ∑ i : Fin n, Y i i := Finset.sum_nonneg fun i _ ↦ hY.diag_nonneg
    nlinarith
  apply hnot_psd
  refine ⟨f u₀ / CB, div_pos hm_pos hCB_pos, fun s hs ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [hY_next_symm.apply i j, hΔY_symm.apply i j]
  · rw [star_trivial]
    let ve : EuclideanSpace ℝ (Fin n) := e v
    obtain ⟨wK, hwK, hwO⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) ve
    let wOrth : EuclideanSpace ℝ (Fin n) := ve - wK
    have hv_split : v = wK.ofLp + wOrth.ofLp := by
      ext i; simp [wOrth, ve, e]
    have hYwK : Y *ᵥ wK.ofLp = 0 := (hK_mem wK).mp hwK
    have hYn_wK : Y_next *ᵥ wK.ofLp = 0 := by
      have hm : wK.ofLp ∈ LinearMap.ker Y.mulVecLin := hYwK
      rw [hker_eq] at hm
      exact hm
    have hΔYwK : (Y * B * Y) *ᵥ wK.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hYwK, Matrix.mulVec_zero]
    have hquad_Yn_eq : v ⬝ᵥ (Y_next *ᵥ v) = f wOrth := by
      rw [hv_split]
      have hleft : wK.ofLp ⬝ᵥ (Y_next *ᵥ wOrth.ofLp) = 0 := by
        have h1 : wK.ofLp ⬝ᵥ (Y_next *ᵥ wOrth.ofLp) = (Y_next *ᵥ wK.ofLp) ⬝ᵥ wOrth.ofLp := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hY_next_symm.apply i j]; ring
        rw [h1, hYn_wK, zero_dotProduct]
      simp only [Matrix.mulVec_add, add_dotProduct, hYn_wK, zero_add, hleft]
      rfl
    have hquad_ΔY_eq : v ⬝ᵥ ((Y * B * Y) *ᵥ v) = wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp) := by
      rw [hv_split]
      have hleft : wK.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp) = 0 := by
        have h1 : wK.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp) =
            ((Y * B * Y) *ᵥ wK.ofLp) ⬝ᵥ wOrth.ofLp := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hΔY_symm.apply i j]; ring
        rw [h1, hΔYwK, zero_dotProduct]
      simp only [Matrix.mulVec_add, add_dotProduct, hΔYwK, zero_add, hleft]
    have hYn_lb : f u₀ * ‖wOrth‖ ^ 2 ≤ f wOrth := by
      by_cases hw0 : wOrth = 0
      · simp [f, hw0]
      · have hnorm_pos : 0 < ‖wOrth‖ := norm_pos_iff.mpr hw0
        let u1 : EuclideanSpace ℝ (Fin n) := ‖wOrth‖⁻¹ • wOrth
        have hu1_mem : u1 ∈ Sphere := by
          refine ⟨?_, Kᗮ.smul_mem _ hwO⟩
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
        have hmin1 : f u₀ ≤ f u1 := hu₀_min hu1_mem
        have hf_scale : f u1 = (‖wOrth‖⁻¹) ^ 2 * f wOrth := by
          dsimp [f, u1]
          simp only [smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
          ring
        rw [hf_scale] at hmin1
        have hsq_pos : 0 < ‖wOrth‖ ^ 2 := sq_pos_of_pos hnorm_pos
        calc f u₀ * ‖wOrth‖ ^ 2
            ≤ ((‖wOrth‖⁻¹) ^ 2 * f wOrth) * ‖wOrth‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin1 hsq_pos.le
          _ = f wOrth := by field_simp [hnorm_pos.ne']
    have hY_quad_ub : wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp) ≤ (∑ i : Fin n, Y i i) * ‖wOrth‖ ^ 2 := by
      have hquad_sum : wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n, Y i j * wOrth.ofLp i * wOrth.ofLp j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hcs_entry : ∀ i j : Fin n, (Y i j) ^ 2 ≤ Y i i * Y j j := by
        intro i j
        have hq := mulVec_entry_sq_le_diag_mul_quadForm hY (Pi.single j 1) i
        have hcol : (Y *ᵥ Pi.single j 1) i = Y i j := by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
          have h1 : (∑ k : Fin n, Y i k * (if k = j then (1 : ℝ) else 0)) =
              ∑ k : Fin n, if k = j then Y i j else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
          rw [h1, Finset.sum_ite_eq']; simp
        have hquad_j : (Pi.single j (1 : ℝ)) ⬝ᵥ (Y *ᵥ Pi.single j 1) = Y j j := by
          simp only [dotProduct, Matrix.mulVec, Pi.single_apply]
          have h2 : (∑ a : Fin n, (if a = j then (1 : ℝ) else 0) *
              ∑ b : Fin n, Y a b * (if b = j then (1 : ℝ) else 0)) =
              ∑ a : Fin n, if a = j then Y j j else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases haj : a = j
            · subst haj
              have hb : (∑ b : Fin n, Y a b * (if b = a then (1 : ℝ) else 0)) = Y a a := by
                have h3 : (∑ b : Fin n, Y a b * (if b = a then (1 : ℝ) else 0)) =
                    ∑ b : Fin n, if b = a then Y a a else 0 :=
                  Finset.sum_congr rfl fun b _ ↦ by by_cases hba : b = a <;> simp [hba]
                rw [h3, Finset.sum_ite_eq']; simp
              rw [hb]; simp
            · simp [haj]
          rw [h2, Finset.sum_ite_eq']; simp
        rwa [hcol, hquad_j] at hq
      rw [hquad_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, Y i j * wOrth.ofLp i * wOrth.ofLp j
          ≤ ∑ i : Fin n, ∑ j : Fin n, |Y i j * wOrth.ofLp i * wOrth.ofLp j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) *
              (Y i i * (wOrth.ofLp j) ^ 2 + Y j j * (wOrth.ofLp i) ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hcs := hcs_entry i j
            have hprod_sq : (|Y i j| * |wOrth.ofLp i| * |wOrth.ofLp j|) ^ 2 ≤
                (Y i i * (wOrth.ofLp j) ^ 2) * (Y j j * (wOrth.ofLp i) ^ 2) := by
              have hlhs : (|Y i j| * |wOrth.ofLp i| * |wOrth.ofLp j|) ^ 2 =
                  (Y i j) ^ 2 * (wOrth.ofLp i * wOrth.ofLp j) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
              have hrhs : (Y i i * (wOrth.ofLp j) ^ 2) * (Y j j * (wOrth.ofLp i) ^ 2) =
                  (Y i i * Y j j) * (wOrth.ofLp i * wOrth.ofLp j) ^ 2 := by ring
              rw [hlhs, hrhs]
              exact mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
            have hnonneg_a : 0 ≤ Y i i * (wOrth.ofLp j) ^ 2 :=
              mul_nonneg hY.diag_nonneg (sq_nonneg _)
            have hnonneg_b : 0 ≤ Y j j * (wOrth.ofLp i) ^ 2 :=
              mul_nonneg hY.diag_nonneg (sq_nonneg _)
            have hnonneg_lhs : 0 ≤ |Y i j| * |wOrth.ofLp i| * |wOrth.ofLp j| := by positivity
            nlinarith [sq_nonneg (Y i i * (wOrth.ofLp j) ^ 2 - Y j j * (wOrth.ofLp i) ^ 2),
              sq_nonneg (|Y i j| * |wOrth.ofLp i| * |wOrth.ofLp j| -
                (1 / 2 : ℝ) * (Y i i * (wOrth.ofLp j) ^ 2 + Y j j * (wOrth.ofLp i) ^ 2))]
        _ = (∑ i : Fin n, Y i i) * ‖wOrth‖ ^ 2 := by
            have hnorm_sq : ‖wOrth‖ ^ 2 = ∑ j : Fin n, (wOrth.ofLp j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
            rw [hnorm_sq, Finset.sum_mul]
            simp only [mul_add, Finset.sum_add_distrib]
            have hswap : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Y j j * (wOrth.ofLp i) ^ 2)) =
                ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Y i i * (wOrth.ofLp j) ^ 2) := by
              rw [Finset.sum_comm]
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hΔY_ub : |wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp)| ≤ CB * ‖wOrth‖ ^ 2 := by
      have hpert_eq : wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp) =
          ∑ i : Fin n, ∑ j : Fin n, B i j * ((Y *ᵥ wOrth.ofLp) i * (Y *ᵥ wOrth.ofLp) j) := by
        have hvec : wOrth.ofLp ᵥ* Y = Y *ᵥ wOrth.ofLp := by
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hY_symm.apply, mul_comm]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvec]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hquad_wO_nn : 0 ≤ wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp) :=
        quadForm_nonneg_of_posSemidef hY wOrth.ofLp
      have h1 : |wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp)| ≤
          (∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1)) *
            (wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp)) := by
        rw [hpert_eq]
        calc |∑ i : Fin n, ∑ j : Fin n, B i j * ((Y *ᵥ wOrth.ofLp) i * (Y *ᵥ wOrth.ofLp) j)|
            ≤ ∑ i : Fin n, |∑ j : Fin n, B i j * ((Y *ᵥ wOrth.ofLp) i * (Y *ᵥ wOrth.ofLp) j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |B i j * ((Y *ᵥ wOrth.ofLp) i * (Y *ᵥ wOrth.ofLp) j)| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |B i j| * (Y i i + Y j j + 1) * (wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hi := mulVec_entry_sq_le_diag_mul_quadForm hY wOrth.ofLp i
              have hj := mulVec_entry_sq_le_diag_mul_quadForm hY wOrth.ofLp j
              have habs_ij : |(Y *ᵥ wOrth.ofLp) i * (Y *ᵥ wOrth.ofLp) j| ≤
                  (1 / 2 : ℝ) * (((Y *ᵥ wOrth.ofLp) i) ^ 2 + ((Y *ᵥ wOrth.ofLp) j) ^ 2) := by
                rw [abs_mul]
                nlinarith [sq_nonneg (|(Y *ᵥ wOrth.ofLp) i| - |(Y *ᵥ wOrth.ofLp) j|),
                  sq_abs ((Y *ᵥ wOrth.ofLp) i), sq_abs ((Y *ᵥ wOrth.ofLp) j)]
              nlinarith [hY.diag_nonneg (i := i), hY.diag_nonneg (i := j)]
          _ = (∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1)) *
                (wOrth.ofLp ⬝ᵥ (Y *ᵥ wOrth.ofLp)) := by
              simp_rw [← Finset.sum_mul]
      have hB_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1) :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (abs_nonneg _) (by linarith [hY.diag_nonneg (i := i), hY.diag_nonneg (i := j)])
      calc |wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp)|
          ≤ (∑ i : Fin n, ∑ j : Fin n, |B i j| * (Y i i + Y j j + 1)) *
              ((∑ i : Fin n, Y i i) * ‖wOrth‖ ^ 2) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hY_quad_ub hB_nn)
        _ ≤ CB * ‖wOrth‖ ^ 2 := by
            dsimp [CB]
            nlinarith [sq_nonneg ‖wOrth‖]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [hquad_Yn_eq, hquad_ΔY_eq]
    have hs_bound : |s * (wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp))| ≤ f u₀ * ‖wOrth‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |wOrth.ofLp ⬝ᵥ ((Y * B * Y) *ᵥ wOrth.ofLp)|
          ≤ (f u₀ / CB) * (CB * ‖wOrth‖ ^ 2) :=
            mul_le_mul hs.2 hΔY_ub (abs_nonneg _) (by positivity)
        _ = f u₀ * ‖wOrth‖ ^ 2 := by field_simp [hCB_pos.ne']
    linarith [(abs_le.mp hs_bound).1]

lemma exists_rankOne_tangent {n : ℕ} {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    (hY_nn : ∀ a b : Fin n, 0 ≤ Y a b)
    (hrlt : RLTUpperBound x (Matrix.vecMulVec x x + Y))
    (hrank1 : Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1) :
    ∃ (α : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
      S.IsSymm ∧ Y *ᵥ α ≠ 0 ∧
      ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
        x a * (Y *ᵥ α) b + (Y *ᵥ α) a * x b + (Y * S * Y) a b - (Y *ᵥ α) a = 0 := by
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot] at hrank1
    omega
  obtain ⟨k₀, hk₀⟩ := exists_diag_pos_of_posSemidef_ne_zero hY hY0
  let v : Fin n → ℝ := Y *ᵥ Pi.single k₀ 1
  have hv_entry : ∀ i : Fin n, v i = Y i k₀ := by
    intro i
    simp only [v, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (∑ k : Fin n, Y i k * (if k = k₀ then (1 : ℝ) else 0)) =
        ∑ k : Fin n, if k = k₀ then Y i k₀ else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hkk : k = k₀ <;> simp [hkk]
    rw [h1, Finset.sum_ite_eq']; simp
  have hvk₀ : v k₀ = Y k₀ k₀ := hv_entry k₀
  have hv0 : v ≠ 0 := fun h ↦ by
    have := congrFun h k₀
    rw [hvk₀, Pi.zero_apply] at this
    linarith
  have hv_mem : v ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single k₀ 1, rfl⟩
  have hspan_eq : Submodule.span ℝ {v} = LinearMap.range Y.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem) ?_
    rw [finrank_span_singleton hv0, hrank1]
  have hY_symm : Y.IsSymm := hY.isHermitian
  have hY_rank1 : ∀ i j : Fin n, Y i j = (1 / Y k₀ k₀) * v i * v j := by
    intro i j
    have hj_mem : Y *ᵥ Pi.single j 1 ∈ Submodule.span ℝ {v} := by
      rw [hspan_eq]; exact ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_span_singleton] at hj_mem
    obtain ⟨c, hc⟩ := hj_mem
    have hcol_j : ∀ a : Fin n, (Y *ᵥ Pi.single j 1) a = Y a j := by
      intro a
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y a k * (if k = j then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = j then Y a j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [h1, Finset.sum_ite_eq']; simp
    have hcj_eq : ∀ a : Fin n, c * v a = Y a j := fun a ↦ by
      have := congrFun hc a
      simpa [hcol_j a] using this
    have hk₀_eq : c * v k₀ = v j := by
      rw [hcj_eq k₀, hY_symm.apply j k₀, hv_entry j]
    have hc_val : c = v j / Y k₀ k₀ := by
      rw [hvk₀] at hk₀_eq
      field_simp [hk₀.ne']
      linarith
    rw [← hcj_eq i, hc_val]
    ring
  by_cases hemp : (activeRLTSet x Y).Nonempty
  · obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hemp
    rw [mem_activeRLTSet_iff] at hab₀
    have hva₀_b₀ : (1 / Y k₀ k₀) * v a₀ * v b₀ = x a₀ * (1 - x b₀) := by
      rw [hY_rank1 a₀ b₀] at hab₀
      linarith
    have hpos₀ : 0 < x a₀ * (1 - x b₀) := mul_pos (hx a₀).1 (by linarith [(hx b₀).2])
    have hva₀_ne : v a₀ ≠ 0 := fun h ↦ by rw [h, mul_zero, zero_mul] at hva₀_b₀; linarith
    have hvb₀_ne : v b₀ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hva₀_b₀; linarith
    have hratio_eq : ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
        (x a₀ * v a = x a * v a₀) ∧ ((1 / Y k₀ k₀) * v a₀ * v b = x a₀ * (1 - x b)) := by
      intro a b hab
      rw [mem_activeRLTSet_iff] at hab
      have hva_b : (1 / Y k₀ k₀) * v a * v b = x a * (1 - x b) := by
        rw [hY_rank1 a b] at hab; linarith
      have hle1 : (1 / Y k₀ k₀) * v a₀ * v b ≤ x a₀ * (1 - x b) := by
        have h := hrlt a₀ b
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_rank1 a₀ b] at h
        linarith
      have hle2 : (1 / Y k₀ k₀) * v a * v b₀ ≤ x a * (1 - x b₀) := by
        have h := hrlt a b₀
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_rank1 a b₀] at h
        linarith
      have hpos_b : 0 < x a₀ * (1 - x b) := mul_pos (hx a₀).1 (by linarith [(hx b).2])
      have hpos_ab : 0 < x a * (1 - x b) := mul_pos (hx a).1 (by linarith [(hx b).2])
      have hpos_ab₀ : 0 < x a * (1 - x b₀) := mul_pos (hx a).1 (by linarith [(hx b₀).2])
      have hvb_ne : v b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hva_b; linarith
      have hsign_a₀b : 0 < (1 / Y k₀ k₀) * v a₀ * v b := by
        have hnn : 0 ≤ (1 / Y k₀ k₀) * v a₀ * v b := by
          rw [← hY_rank1 a₀ b]; exact hY_nn a₀ b
        have hne : (1 / Y k₀ k₀) * v a₀ * v b ≠ 0 := by
          simp [hk₀.ne', hva₀_ne, hvb_ne]
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      have hprod_le : ((1 / Y k₀ k₀) * v a₀ * v b) * ((1 / Y k₀ k₀) * v a * v b₀) ≤
          (x a₀ * (1 - x b)) * (x a * (1 - x b₀)) :=
        mul_le_mul hle1 hle2 (by
          have hpos2 : 0 < (1 / Y k₀ k₀) * v a * v b₀ := by
            have hmul_pos : 0 < ((1 / Y k₀ k₀) * v a₀ * v b) * ((1 / Y k₀ k₀) * v a * v b₀) := by
              have hprod_eq : ((1 / Y k₀ k₀) * v a₀ * v b) * ((1 / Y k₀ k₀) * v a * v b₀) =
                  ((1 / Y k₀ k₀) * v a₀ * v b₀) * ((1 / Y k₀ k₀) * v a * v b) := by ring
              rw [hprod_eq, hva₀_b₀, hva_b]; exact mul_pos hpos₀ hpos_ab
            nlinarith
          exact hpos2.le) hpos_b.le
      have hprod_rhs : (x a₀ * (1 - x b)) * (x a * (1 - x b₀)) =
          ((1 / Y k₀ k₀) * v a₀ * v b) * ((1 / Y k₀ k₀) * v a * v b₀) := by
        calc (x a₀ * (1 - x b)) * (x a * (1 - x b₀))
            = (x a₀ * (1 - x b₀)) * (x a * (1 - x b)) := by ring
          _ = ((1 / Y k₀ k₀) * v a₀ * v b₀) * ((1 / Y k₀ k₀) * v a * v b) := by
              rw [hva₀_b₀, hva_b]
          _ = ((1 / Y k₀ k₀) * v a₀ * v b) * ((1 / Y k₀ k₀) * v a * v b₀) := by ring
      have heq1 : (1 / Y k₀ k₀) * v a₀ * v b = x a₀ * (1 - x b) := by
        nlinarith [hle1, hle2, hprod_le, hprod_rhs, hpos_b, hpos_ab₀]
      have hcross : ((1 / Y k₀ k₀) * v a₀ * v b) * (x a * (1 - x b)) =
          (x a₀ * (1 - x b)) * ((1 / Y k₀ k₀) * v a * v b) := by
        rw [heq1, hva_b]
      have hcancel : (1 / Y k₀ k₀) * v b * (1 - x b) ≠ 0 := by
        have : 0 < 1 - x b := by linarith [(hx b).2]
        simp [hk₀.ne', hvb_ne, this.ne']
      have hdiff : ((1 / Y k₀ k₀) * v b * (1 - x b)) * (x a₀ * v a - x a * v a₀) = 0 := by
        linarith
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcancel), heq1⟩
    let α : Fin n → ℝ := Pi.single a₀ 1
    have hYα : ∀ i : Fin n, (Y *ᵥ α) i = ((1 / Y k₀ k₀) * v a₀) * v i := by
      intro i
      simp only [α, Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y i k * (if k = a₀ then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = a₀ then Y i a₀ else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hka : k = a₀ <;> simp [hka]
      rw [h1, Finset.sum_ite_eq']
      simp [hY_rank1 i a₀]
      ring
    have hYα_ne : Y *ᵥ α ≠ 0 := by
      intro h0
      have := congrFun h0 k₀
      rw [hYα k₀, hvk₀, Pi.zero_apply] at this
      have hsimp : (1 / Y k₀ k₀) * v a₀ * Y k₀ k₀ = v a₀ := by field_simp [hk₀.ne']
      rw [hsimp] at this
      exact hva₀_ne this
    let μ : ℝ := (1 / Y k₀ k₀) * v a₀
    let c_scale : ℝ := -(x a₀ ^ 2 - (1 / Y k₀ k₀) * v a₀ ^ 2) /
      (x a₀ * ((1 / Y k₀ k₀) * v a₀ ^ 2))
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if i = a₀ ∧ j = a₀ then c_scale else 0
    refine ⟨α, S, ?_, hYα_ne, fun a b hab ↦ ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, S, Matrix.of_apply]
      by_cases h1 : i = a₀ ∧ j = a₀
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (j = a₀ ∧ i = a₀) := fun ⟨hja, hia⟩ ↦ h1 ⟨hia, hja⟩
        simp [h1, h2]
    · have hYSY : (Y * S * Y) a b = c_scale * (Y a a₀ * Y a₀ b) := by
        simp only [Matrix.mul_apply, S, Matrix.of_apply]
        have h1 : (∑ k : Fin n, (∑ l : Fin n, Y a l *
            (if l = a₀ ∧ k = a₀ then c_scale else 0)) * Y k b) =
            ∑ k : Fin n, if k = a₀ then (Y a a₀ * c_scale) * Y a₀ b else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hka : k = a₀
          · subst hka
            have hl : (∑ l : Fin n, Y a l * (if l = k ∧ k = k then c_scale else 0)) =
                ∑ l : Fin n, if l = k then Y a k * c_scale else 0 :=
              Finset.sum_congr rfl fun l _ ↦ by by_cases hla : l = k <;> simp [hla]
            rw [hl, Finset.sum_ite_eq']; simp
          · simp [hka]
        rw [h1, Finset.sum_ite_eq']; simp; ring
      obtain ⟨hrat, ha₀_b⟩ := hratio_eq a b hab
      rw [hYα a, hYα b, hYSY, hY_rank1 a a₀, hY_rank1 a₀ b]
      have hden1 : x a₀ * ((1 / Y k₀ k₀) * v a₀ ^ 2) ≠ 0 := by
        simp [(hx a₀).1.ne', hk₀.ne', hva₀_ne]
      have hmul_eq : v a₀ * (x a * (μ * v b) + μ * v a * x b +
          c_scale * ((1 / Y k₀ k₀) * v a * v a₀ * ((1 / Y k₀ k₀) * v a₀ * v b)) - μ * v a) = 0 := by
        rw [ha₀_b]
        dsimp [c_scale, μ]
        field_simp [hden1, hk₀.ne', (hx a₀).1.ne']
        linear_combination (1 - x b) * Y k₀ k₀ * x a₀ * hrat.symm
      exact (mul_eq_zero.mp hmul_eq).resolve_left hva₀_ne
  · refine ⟨Pi.single k₀ 1, 0, Matrix.isSymm_zero, ?_, fun a b hab ↦ ?_⟩
    · intro h0
      have := congrFun h0 k₀
      simp only [Pi.zero_apply] at this
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hab
      exact absurd hab (Finset.notMem_empty _)

lemma exists_ray_exit_step {n : ℕ}
    {x : Fin n → ℝ} {Y Sstar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, Matrix.vecMulVec x x + Y) ∈ qsmbSDPFeasible n)
    (hx_int : ∀ j : Fin n, 0 < x j ∧ x j < 1)
    (hY : Y.PosSemidef) (hSY : Sstar * Y = 0)
    (d : Fin n → ℝ) (ΔY B_quad : Matrix (Fin n) (Fin n) ℝ)
    (hSΔY : Sstar * ΔY = 0) (hSB : Sstar * B_quad = 0)
    (hquad_eq : Matrix.vecMulVec d d = B_quad)
    (hker_ΔY : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker ΔY.mulVecLin)
    (hker_B : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker B_quad.mulVecLin)
    (hneg_dir : d ≠ 0 ∨ ∃ i : Fin n, ΔY i i < 0)
    (hact_dir : ∀ a b : Fin n, (a, b) ∈ activeRLTSet x Y →
      x a * d b + d a * x b + ΔY a b - d a = 0)
    (hpsd_small : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) δ, (Y + t • ΔY - (t ^ 2) • B_quad).PosSemidef)
    (hpsd_open : ∀ tstar : ℝ, (Y + tstar • ΔY - (tstar ^ 2) • B_quad).PosSemidef →
      Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker (Y + tstar • ΔY - (tstar ^ 2) • B_quad).mulVecLin) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Icc (0 : ℝ) ε,
        (Y + (tstar + s) • ΔY - ((tstar + s) ^ 2) • B_quad).PosSemidef) :
    ∃ (x₁ : Fin n → ℝ) (Y₁ : Matrix (Fin n) (Fin n) ℝ),
      (x₁, Matrix.vecMulVec x₁ x₁ + Y₁) ∈ qsmbSDPFeasible n ∧
      (∀ a b : Fin n, (Matrix.vecMulVec x x + Y) a b = x a →
        (Matrix.vecMulVec x₁ x₁ + Y₁) a b = x₁ a) ∧
      Sstar * Y₁ = 0 ∧
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker Y₁.mulVecLin ∧
      (Y₁ = 0 ∨ (∃ j : Fin n, x₁ j = 0 ∨ x₁ j = 1) ∨
        (activeRLTSet x Y).card < (activeRLTSet x₁ Y₁).card ∨
        Module.finrank ℝ (LinearMap.ker Y.mulVecLin) <
          Module.finrank ℝ (LinearMap.ker Y₁.mulVecLin)) := by
  have : Nonempty (Fin n) := by
    rcases hneg_dir with hd0 | ⟨i₀, _⟩
    · obtain ⟨j₀, _⟩ := Function.ne_iff.mp hd0
      exact ⟨j₀⟩
    · exact ⟨i₀⟩
  let xRay : ℝ → (Fin n → ℝ) := fun t ↦ x + t • d
  let YRay : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Y + t • ΔY - (t ^ 2) • B_quad
  let XRay : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Matrix.vecMulVec (xRay t) (xRay t) + YRay t
  have hXRay_aff : ∀ (t : ℝ) (a b : Fin n),
      XRay t a b - xRay t a =
        ((Matrix.vecMulVec x x + Y) a b - x a) +
          t * (x a * d b + d a * x b + ΔY a b - d a) := by
    intro t a b
    have hBq : B_quad a b = d a * d b := by
      rw [← hquad_eq, Matrix.vecMulVec_apply]
    simp only [XRay, xRay, YRay, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBq]
    ring
  have hSY_ray : ∀ t : ℝ, Sstar * YRay t = 0 := by
    intro t
    simp only [YRay, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, hSY, hSΔY, hSB,
      smul_zero, add_zero, sub_zero]
  have hker_ray : ∀ t : ℝ, LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (YRay t).mulVecLin := by
    intro t v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, YRay, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec] at hv ⊢
    have hv1 : ΔY *ᵥ v = 0 := hker_ΔY hv
    have hv2 : B_quad *ᵥ v = 0 := hker_B hv
    rw [hv, hv1, hv2, smul_zero, smul_zero, add_zero, sub_zero]
  have hact_ray : ∀ (t : ℝ) (a b : Fin n), (a, b) ∈ activeRLTSet x Y →
      XRay t a b = xRay t a := by
    intro t a b hab
    have h1 := hXRay_aff t a b
    have h2 : (Matrix.vecMulVec x x + Y) a b - x a = 0 := by
      simp only [activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      linarith
    have h3 := hact_dir a b hab
    rw [h2, h3, mul_zero, add_zero] at h1
    linarith
  obtain ⟨tmax, htmax_pos, htmax_out⟩ :
      ∃ tmax : ℝ, 0 < tmax ∧ (xRay tmax, XRay tmax) ∉ qsmbSDPFeasible n := by
    rcases hneg_dir with hd0 | ⟨i₀, hi₀⟩
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd0
      refine ⟨2 / |d j₀| + 1, by positivity, fun hmem ↦ ?_⟩
      have hbox := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hmem) j₀
      simp only [xRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbox
      have hlen : 2 < (2 / |d j₀| + 1) * |d j₀| := by
        have hpos : 0 < |d j₀| := abs_pos.mpr hj₀
        have : (2 / |d j₀| + 1) * |d j₀| = 2 + |d j₀| := by field_simp [hpos.ne']
        linarith
      rcases lt_or_gt_of_ne hj₀ with hneg | hpos
      · rw [abs_of_neg hneg] at hlen hbox
        linarith [(hx_int j₀).2, hbox.1]
      · rw [abs_of_pos hpos] at hlen hbox
        linarith [(hx_int j₀).1, hbox.2]
    · let t_val : ℝ := (Y i₀ i₀ + 1) / (-ΔY i₀ i₀) + 1
      have hneg_pos : 0 < -ΔY i₀ i₀ := neg_pos.mpr hi₀
      have ht_val_pos : 0 < t_val :=
        add_pos_of_nonneg_of_pos (div_nonneg (by linarith [hY.diag_nonneg (i := i₀)])
          hneg_pos.le) zero_lt_one
      refine ⟨t_val, ht_val_pos, fun hmem ↦ ?_⟩
      have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hmem.2
      have hdiag := hschur.diag_nonneg (i := i₀)
      have heq_sub : XRay t_val - Matrix.vecMulVec (xRay t_val) (xRay t_val) = YRay t_val := by
        dsimp [XRay]; abel
      rw [heq_sub] at hdiag
      have hBq_nn : 0 ≤ B_quad i₀ i₀ := by
        rw [← hquad_eq, Matrix.vecMulVec_apply, ← sq]; exact sq_nonneg (d i₀)
      simp only [YRay, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] at hdiag
      have hsq_nn : 0 ≤ t_val ^ 2 * B_quad i₀ i₀ := mul_nonneg (sq_nonneg _) hBq_nn
      have hmul_lt : Y i₀ i₀ + 1 < t_val * (-ΔY i₀ i₀) := by
        have hmul_eq : t_val * (-ΔY i₀ i₀) = Y i₀ i₀ + 1 + (-ΔY i₀ i₀) := by
          dsimp [t_val]
          rw [add_mul, div_mul_cancel₀ _ hneg_pos.ne', one_mul]
        linarith
      linarith
  let TSet : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ tmax ∧ (xRay t, XRay t) ∈ qsmbSDPFeasible n}
  have hTSet_ne : TSet.Nonempty := ⟨0, le_rfl, htmax_pos.le, by
    have hx0 : xRay 0 = x := by simp [xRay]
    have hX0 : XRay 0 = Matrix.vecMulVec x x + Y := by
      simp [XRay, YRay, hx0]
    rwa [hx0, hX0]⟩
  have hTSet_comp : IsCompact TSet := by
    have heq : TSet = Set.Icc (0 : ℝ) tmax ∩
        (fun t : ℝ ↦ (xRay t, XRay t)) ⁻¹' qsmbSDPFeasible n := by
      ext t
      simp only [TSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
      tauto
    rw [heq]
    refine isCompact_Icc.inter_right ((isCompact_qsmbSDPFeasible n).isClosed.preimage ?_)
    have hx_cont : Continuous xRay := continuous_const.add (continuous_id.smul continuous_const)
    have hY_cont : Continuous YRay :=
      (continuous_const.add (continuous_id.smul continuous_const)).sub
        ((continuous_id.pow 2).smul continuous_const)
    refine hx_cont.prodMk (Continuous.add ?_ hY_cont)
    refine continuous_matrix fun a b ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    exact (continuous_apply a).comp hx_cont |>.mul ((continuous_apply b).comp hx_cont)
  let tstar : ℝ := sSup TSet
  have htstar_mem : tstar ∈ TSet := hTSet_comp.sSup_mem hTSet_ne
  have htstar_lt_tmax : tstar < tmax :=
    lt_of_le_of_ne htstar_mem.2.1 fun heq ↦ htmax_out (heq ▸ htstar_mem.2.2)
  have htstar_pos : 0 < tstar := by
    obtain ⟨δ, hδ_pos, hδ_psd⟩ := hpsd_small
    let inact := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab ∉ activeRLTSet x Y
    let M_inact : ℝ := ∑ ab ∈ inact,
      (|x ab.1 * d ab.2 + d ab.1 * x ab.2 + ΔY ab.1 ab.2 - d ab.1| + 1) + 1
    have hM_inact_pos : 0 < M_inact := by
      have hsum : 0 ≤ ∑ ab ∈ inact,
          (|x ab.1 * d ab.2 + d ab.1 * x ab.2 + ΔY ab.1 ab.2 - d ab.1| + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [M_inact]; linarith
    let g_inact : ℝ := if h : inact.Nonempty then
      inact.inf' h fun ab ↦ x ab.1 - (Matrix.vecMulVec x x + Y) ab.1 ab.2 else 1
    have hg_pos : 0 < g_inact := by
      dsimp [g_inact]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]
        intro ab hab
        simp only [inact, activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact sub_pos.mpr (lt_of_le_of_ne (hfeas.1 ab.1 ab.2) hab)
      · exact zero_lt_one
    let g_box : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ min (x j) (1 - x j)
    have hg_box_pos : 0 < g_box := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact lt_min (hx_int j).1 (by linarith [(hx_int j).2])
    let M_d : ℝ := ∑ j : Fin n, |d j| + 1
    have hM_d_pos : 0 < M_d := by
      have hsum : 0 ≤ ∑ j : Fin n, |d j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [M_d]; linarith
    let ε : ℝ := min (min δ (tmax / 2)) (min (g_inact / M_inact) (g_box / M_d))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact lt_min (lt_min hδ_pos (half_pos htmax_pos))
        (lt_min (div_pos hg_pos hM_inact_pos) (div_pos hg_box_pos hM_d_pos))
    have hε_mem : ε ∈ TSet := by
      refine ⟨hε_pos.le, le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
        (half_le_self htmax_pos.le), ⟨fun a b ↦ ?_, ?_⟩⟩
      · by_cases hab : (a, b) ∈ activeRLTSet x Y
        · exact (hact_ray ε a b hab).le
        · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
          have hne_in : inact.Nonempty := ⟨(a, b), hab_in⟩
          have hgap : g_inact ≤ x a - (Matrix.vecMulVec x x + Y) a b := by
            dsimp [g_inact]
            rw [dite_eq_left hne_in]
            exact Finset.inf'_le _ hab_in
          have hslope : |x a * d b + d a * x b + ΔY a b - d a| ≤ M_inact := by
            have h1 : |x a * d b + d a * x b + ΔY a b - d a| ≤
                |x a * d b + d a * x b + ΔY a b - d a| + 1 := by linarith
            have h2 := Finset.single_le_sum
              (f := fun p : Fin n × Fin n ↦
                |x p.1 * d p.2 + d p.1 * x p.2 + ΔY p.1 p.2 - d p.1| + 1)
              (fun p _ ↦ by positivity) hab_in
            dsimp [M_inact]; linarith
          have hε_le : ε ≤ g_inact / M_inact :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hmul : ε * |x a * d b + d a * x b + ΔY a b - d a| ≤ g_inact := by
            calc ε * |x a * d b + d a * x b + ΔY a b - d a|
                ≤ (g_inact / M_inact) * M_inact :=
                  mul_le_mul hε_le hslope (abs_nonneg _) (div_nonneg hg_pos.le hM_inact_pos.le)
              _ = g_inact := by field_simp [hM_inact_pos.ne']
          have haff := hXRay_aff ε a b
          have hle_g : ε * (x a * d b + d a * x b + ΔY a b - d a) ≤ g_inact :=
            le_trans (le_abs_self _) (by rw [abs_mul, abs_of_nonneg hε_pos.le]; exact hmul)
          linarith
      · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec]
        have heq_sub : XRay ε - Matrix.vecMulVec (xRay ε) (xRay ε) = YRay ε := by
          dsimp [XRay]; abel
        rw [heq_sub]
        exact hδ_psd ε ⟨hε_pos.le, le_trans (min_le_left _ _) (min_le_left _ _)⟩
    exact lt_of_lt_of_le hε_pos (le_csSup hTSet_comp.bddAbove hε_mem)
  refine ⟨xRay tstar, YRay tstar, ?_, ?_, hSY_ray tstar, hker_ray tstar, ?_⟩
  · have heq : (xRay tstar, Matrix.vecMulVec (xRay tstar) (xRay tstar) + YRay tstar) =
        (xRay tstar, XRay tstar) := rfl
    rw [heq]; exact htstar_mem.2.2
  · intro a b hab
    exact hact_ray tstar a b (by
      simp only [activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab)
  · by_cases hY1_zero : YRay tstar = 0
    · exact Or.inl hY1_zero
    · right
      by_cases hbd : ∃ j : Fin n, xRay tstar j = 0 ∨ xRay tstar j = 1
      · exact Or.inl hbd
      · right
        push Not at hbd
        have hx1_box := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox htstar_mem.2.2)
        have hx1_int : ∀ j : Fin n, 0 < xRay tstar j ∧ xRay tstar j < 1 := fun j ↦
          ⟨lt_of_le_of_ne (hx1_box j).1 (Ne.symm (hbd j).1),
           lt_of_le_of_ne (hx1_box j).2 (hbd j).2⟩
        by_cases hact_grow :
            (activeRLTSet x Y).card < (activeRLTSet (xRay tstar) (YRay tstar)).card
        · exact Or.inl hact_grow
        · right
          have hsub_act : activeRLTSet x Y ⊆ activeRLTSet (xRay tstar) (YRay tstar) := by
            intro ab hab
            simp only [activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
            exact hact_ray tstar ab.1 ab.2 (by
              simp only [activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab)
          have heq_act : activeRLTSet x Y = activeRLTSet (xRay tstar) (YRay tstar) :=
            Finset.eq_of_subset_of_card_le hsub_act (Nat.le_of_not_lt hact_grow)
          by_contra hnot_fin
          have hfin_eq : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
              Module.finrank ℝ (LinearMap.ker (YRay tstar).mulVecLin) :=
            le_antisymm (Submodule.finrank_mono (hker_ray tstar)) (Nat.le_of_not_lt hnot_fin)
          obtain ⟨ε_psd, hε_psd_pos, hε_psd⟩ := hpsd_open tstar
            (by
              have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp htstar_mem.2.2.2
              have heq_sub :
                  XRay tstar - Matrix.vecMulVec (xRay tstar) (xRay tstar) = YRay tstar := by
                dsimp [XRay]; abel
              rwa [heq_sub] at hschur)
            hfin_eq
          let inact := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab ∉ activeRLTSet x Y
          let M_inact : ℝ := ∑ ab ∈ inact,
            (|x ab.1 * d ab.2 + d ab.1 * x ab.2 + ΔY ab.1 ab.2 - d ab.1| + 1) + 1
          have hM_inact_pos : 0 < M_inact := by
            have hsum : 0 ≤ ∑ ab ∈ inact,
                (|x ab.1 * d ab.2 + d ab.1 * x ab.2 + ΔY ab.1 ab.2 - d ab.1| + 1) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            dsimp [M_inact]; linarith
          let g_inact : ℝ := if h : inact.Nonempty then
            inact.inf' h fun ab ↦ xRay tstar ab.1 - XRay tstar ab.1 ab.2 else 1
          have hg_pos : 0 < g_inact := by
            dsimp [g_inact]
            split_ifs with h
            · rw [Finset.lt_inf'_iff]
              intro ab hab
              simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and] at hab
              rw [heq_act] at hab
              simp only [activeRLTSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
              exact sub_pos.mpr (lt_of_le_of_ne (htstar_mem.2.2.1 ab.1 ab.2) hab)
            · exact zero_lt_one
          let g_box : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦
            min (xRay tstar j) (1 - xRay tstar j)
          have hg_box_pos : 0 < g_box := by
            rw [Finset.lt_inf'_iff]
            intro j _
            exact lt_min (hx1_int j).1 (by linarith [(hx1_int j).2])
          let M_d : ℝ := ∑ j : Fin n, |d j| + 1
          have hM_d_pos : 0 < M_d := by
            have hsum : 0 ≤ ∑ j : Fin n, |d j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            dsimp [M_d]; linarith
          let s : ℝ := min (min ε_psd ((tmax - tstar) / 2)) (min (g_inact / M_inact) (g_box / M_d))
          have hs_pos : 0 < s := by
            dsimp [s]
            exact lt_min (lt_min hε_psd_pos (half_pos (sub_pos.mpr htstar_lt_tmax)))
              (lt_min (div_pos hg_pos hM_inact_pos) (div_pos hg_box_pos hM_d_pos))
          have hs_mem : tstar + s ∈ TSet := by
            refine ⟨by linarith [htstar_mem.1], ?_, ⟨fun a b ↦ ?_, ?_⟩⟩
            · have hs_le : s ≤ (tmax - tstar) / 2 :=
                le_trans (min_le_left _ _) (min_le_right _ _)
              linarith
            · by_cases hab : (a, b) ∈ activeRLTSet x Y
              · exact (hact_ray (tstar + s) a b hab).le
              · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
                have hne_in : inact.Nonempty := ⟨(a, b), hab_in⟩
                have hgap : g_inact ≤ xRay tstar a - XRay tstar a b := by
                  dsimp [g_inact]; rw [dite_eq_left hne_in]; exact Finset.inf'_le _ hab_in
                have hslope : |x a * d b + d a * x b + ΔY a b - d a| ≤ M_inact := by
                  have h1 : |x a * d b + d a * x b + ΔY a b - d a| ≤
                      |x a * d b + d a * x b + ΔY a b - d a| + 1 := by linarith
                  have h2 := Finset.single_le_sum
                    (f := fun p : Fin n × Fin n ↦
                      |x p.1 * d p.2 + d p.1 * x p.2 + ΔY p.1 p.2 - d p.1| + 1)
                    (fun p _ ↦ by positivity) hab_in
                  dsimp [M_inact]; linarith
                have hs_le : s ≤ g_inact / M_inact :=
                  le_trans (min_le_right _ _) (min_le_left _ _)
                have hmul : s * |x a * d b + d a * x b + ΔY a b - d a| ≤ g_inact := by
                  calc s * |x a * d b + d a * x b + ΔY a b - d a|
                      ≤ (g_inact / M_inact) * M_inact :=
                        mul_le_mul hs_le hslope (abs_nonneg _)
                          (div_nonneg hg_pos.le hM_inact_pos.le)
                    _ = g_inact := by field_simp [hM_inact_pos.ne']
                have haff1 := hXRay_aff tstar a b
                have haff2 := hXRay_aff (tstar + s) a b
                have hdiff_aff : (XRay (tstar + s) a b - xRay (tstar + s) a) =
                    (XRay tstar a b - xRay tstar a) +
                      s * (x a * d b + d a * x b + ΔY a b - d a) := by
                  rw [haff1, haff2]; ring
                have hle_g : s * (x a * d b + d a * x b + ΔY a b - d a) ≤ g_inact :=
                  le_trans (le_abs_self _) (by rw [abs_mul, abs_of_nonneg hs_pos.le]; exact hmul)
                linarith
            · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec]
              have heq_sub : XRay (tstar + s) -
                  Matrix.vecMulVec (xRay (tstar + s)) (xRay (tstar + s)) = YRay (tstar + s) := by
                dsimp [XRay]; abel
              rw [heq_sub]
              exact hε_psd s ⟨hs_pos.le, le_trans (min_le_left _ _) (min_le_left _ _)⟩
          have hle_sup := le_csSup hTSet_comp.bddAbove hs_mem
          dsimp [tstar] at hle_sup
          linarith

end QSMBRay

end Papers.arxiv_2504_03996
