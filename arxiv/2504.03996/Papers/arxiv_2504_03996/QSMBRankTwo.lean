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

public import Papers.arxiv_2504_03996.QSMBRay

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rank-One Splitting and Higher-Rank Tangent Directions for QSMB SDP

This module supplies rank-one splitting, generalized ray-exit, and active-RLT cardinality lemmas
for interior QSMB SDP solutions `(x, x xᵀ + Y)` with `x ∈ (0, 1)^n` and `Y ⪰ 0`
(`arXiv:2504.03996v3`):

- `Papers.arxiv_2504_03996.exists_rankOne_pos_of_submodular`: when `rank(Y) = 1` and `Y` has a
  negative off-diagonal entry, splitting `v = v₊ - v₋` produces a feasible PSD matrix `Y₀` of
  rank `2` with non-increasing submodular objective value.
- `Papers.arxiv_2504_03996.exists_ray_exit_step'`: generalized ray-exit step allowing any
  symmetric perturbation `ΔY` satisfying `∃ v, v ⬝ᵥ (ΔY *ᵥ v) < 0` in addition to `d ≠ 0`.
- `Papers.arxiv_2504_03996.activeRLT_card_lt_of_ker_eq_bot`: when `ker(Y) = ⊥` (`n ≥ 1`), at
  most one of `(a, b)` and `(b, a)` lies in `activeRLTSet x Y` for `a ≠ b`, giving
  `(activeRLTSet x Y).card < n + n * (n + 1) / 2`.
- `Papers.arxiv_2504_03996.exists_rankOne_nonneg_tangent`: when `rank(Y) = 1` and `Y ≥ 0`
  entrywise, advances along the canonical rank-1 tangent direction `(u, -γ₀ Y, Y)` to a boundary,
  higher-RLT, or larger-kernel feasible state preserving `Sstar * Y₁ = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section QSMBRankTwo

private lemma quadForm_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma mem_activeRLTSet_iff' {n : ℕ} {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    {a b : Fin n} :
    (a, b) ∈ activeRLTSet x Y ↔ x a * x b + Y a b = x a := by
  rw [mem_activeRLTSet_iff]

/-- When `rank(Y) = 1` and `Y` has a negative entry, decomposing `v = v₊ - v₋` yields a rank-2
PSD matrix `Y₀` that remains RLT-feasible and does not increase a submodular objective. -/
lemma exists_rankOne_pos_of_submodular {n : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hsub : IsSubmodularMatrix Q₀) (c₀ : Fin n → ℝ) (κ₀ : ℝ)
    {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    (hrlt : RLTUpperBound x (Matrix.vecMulVec x x + Y))
    (hrank1 : Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1)
    (hneg : ∃ a b : Fin n, Y a b < 0) :
    ∃ Y₀ : Matrix (Fin n) (Fin n) ℝ,
      (x, Matrix.vecMulVec x x + Y₀) ∈ qsmbSDPFeasible n ∧
      sdpObj Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y₀) ≤
        sdpObj Q₀ c₀ κ₀ (x, Matrix.vecMulVec x x + Y) ∧
      Module.finrank ℝ (LinearMap.range Y₀.mulVecLin) = 2 := by
  have hY0 : Y ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hneg
    intro h0; rw [h0, Matrix.zero_apply] at hab; linarith
  obtain ⟨k₀, hk₀⟩ := exists_diag_pos_of_posSemidef_ne_zero hY hY0
  let v : Fin n → ℝ := Y *ᵥ Pi.single k₀ 1
  have hv_entry : ∀ i : Fin n, v i = Y i k₀ := fun i ↦ by
    simp only [v, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (∑ j : Fin n, Y i j * (if j = k₀ then (1 : ℝ) else 0)) =
        ∑ j : Fin n, if j = k₀ then Y i k₀ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hjk : j = k₀ <;> simp [hjk]
    rw [h1, Finset.sum_ite_eq']; simp
  have hvk₀ : v k₀ = Y k₀ k₀ := hv_entry k₀
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 k₀; rw [hvk₀, Pi.zero_apply] at this; linarith
  have hv_mem : v ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single k₀ 1, rfl⟩
  have hspan_eq : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) = LinearMap.range Y.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
    · rw [finrank_span_singleton hv0, hrank1]
  have hY_symm : Y.IsSymm := hY.isHermitian
  have hY_rank1 : ∀ i j : Fin n, Y i j = (1 / Y k₀ k₀) * v i * v j := by
    intro i j
    have hcol_j : Y *ᵥ Pi.single j 1 ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [← hspan_eq, Submodule.mem_span_singleton] at hcol_j
    obtain ⟨c, hc⟩ := hcol_j
    have hcol_entry : ∀ a : Fin n, (Y *ᵥ Pi.single j 1) a = Y a j := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y a k * (if k = j then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = j then Y a j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [h1, Finset.sum_ite_eq']; simp
    have hcj_eq : ∀ a : Fin n, c * v a = Y a j := fun a ↦ by
      have := congrFun hc a; simpa [hcol_entry a] using this
    have hk₀_eq : c * v k₀ = v j := by
      rw [hcj_eq k₀, hY_symm.apply j k₀, hv_entry j]
    have hc_val : c = v j / Y k₀ k₀ := by
      rw [hvk₀] at hk₀_eq; field_simp [hk₀.ne']; linarith
    rw [← hcj_eq i, hc_val]; ring
  have hv_neg_ex : ∃ a : Fin n, v a < 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨a, b, hab⟩ := hneg
    rw [hY_rank1 a b] at hab
    have hnn : 0 ≤ (1 / Y k₀ k₀) * v a * v b :=
      mul_nonneg (mul_nonneg (by positivity) (hno a)) (hno b)
    linarith
  obtain ⟨a_neg, ha_neg⟩ := hv_neg_ex
  let vPos : Fin n → ℝ := fun i ↦ max (v i) 0
  let vNeg : Fin n → ℝ := fun i ↦ max (-v i) 0
  have hvPos_ne : vPos ≠ 0 := by
    intro h0
    have := congrFun h0 k₀
    simp only [vPos, hvk₀, Pi.zero_apply, max_eq_right_iff] at this
    linarith
  have hvNeg_ne : vNeg ≠ 0 := by
    intro h0
    have := congrFun h0 a_neg
    simp only [vNeg, Pi.zero_apply, max_eq_right_iff] at this
    linarith
  have horth : vPos ⬝ᵥ vNeg = 0 := by
    simp only [dotProduct, vPos, vNeg]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_total (v i) 0 with hle | hge
    · simp [max_eq_right hle]
    · simp [max_eq_right (neg_nonpos.mpr hge)]
  have hvPos_sq : 0 < vPos ⬝ᵥ vPos := by
    have hk_pos : 0 < vPos k₀ := by simp [vPos, hvk₀, hk₀]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (vPos i))
      ⟨k₀, Finset.mem_univ k₀, mul_pos hk_pos hk_pos⟩
  have hvNeg_sq : 0 < vNeg ⬝ᵥ vNeg := by
    have ha_pos : 0 < vNeg a_neg := by simp [vNeg, ha_neg]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (vNeg i))
      ⟨a_neg, Finset.mem_univ a_neg, mul_pos ha_pos ha_pos⟩
  let Y₀ : Matrix (Fin n) (Fin n) ℝ :=
    (1 / Y k₀ k₀) • (Matrix.vecMulVec vPos vPos + Matrix.vecMulVec vNeg vNeg)
  have hpsd_vv : ∀ w : Fin n → ℝ, (Matrix.vecMulVec w w).PosSemidef := fun w ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
    have h : star z ⬝ᵥ ((Matrix.vecMulVec w w) *ᵥ z) = (z ⬝ᵥ w) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h]; exact sq_nonneg _
  have hY₀_psd : Y₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Y₀, Matrix.vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
    have hsplit : star z ⬝ᵥ (Y₀ *ᵥ z) =
        (1 / Y k₀ k₀) * (star z ⬝ᵥ ((Matrix.vecMulVec vPos vPos) *ᵥ z) +
          star z ⬝ᵥ ((Matrix.vecMulVec vNeg vNeg) *ᵥ z)) := by
      simp only [Y₀, star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> { refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
    rw [hsplit]
    exact mul_nonneg (by positivity)
      (add_nonneg ((hpsd_vv vPos).dotProduct_mulVec_nonneg z)
        ((hpsd_vv vNeg).dotProduct_mulVec_nonneg z))
  have hY₀_entry : ∀ a b : Fin n,
      Y₀ a b = (1 / Y k₀ k₀) * (vPos a * vPos b + vNeg a * vNeg b) := fun a b ↦ by
    simp only [Y₀, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hdiff_entry : ∀ a b : Fin n,
      (Y₀ - Y) a b = (1 / Y k₀ k₀) * (vPos a * vNeg b + vNeg a * vPos b) := by
    intro a b
    rw [Matrix.sub_apply, hY₀_entry a b, hY_rank1 a b]
    dsimp [vPos, vNeg]
    rcases le_total (v a) 0 with ha | ha <;> rcases le_total (v b) 0 with hb | hb
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
        max_eq_right hb, max_eq_left (neg_nonneg.mpr hb)]
      ring
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
        max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
      ring
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha),
        max_eq_right hb, max_eq_left (neg_nonneg.mpr hb)]
      ring
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha),
        max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
      ring
  refine ⟨Y₀, ⟨fun a b ↦ ?_, ?_⟩, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY₀_entry a b]
    have hrlt_ab := hrlt a b
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_rank1 a b] at hrlt_ab
    dsimp [vPos, vNeg]
    rcases le_total (v a) 0 with ha | ha <;> rcases le_total (v b) 0 with hb | hb
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
        max_eq_right hb, max_eq_left (neg_nonneg.mpr hb)]
      linarith [show (1 / Y k₀ k₀) * (0 * 0 + -v a * -v b) = (1 / Y k₀ k₀) * v a * v b by ring]
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
        max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
      nlinarith [(hx a).1, (hx b).2]
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha),
        max_eq_right hb, max_eq_left (neg_nonneg.mpr hb)]
      nlinarith [(hx a).1, (hx b).2]
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha),
        max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
      linarith [show (1 / Y k₀ k₀) * (v a * v b + 0 * 0) = (1 / Y k₀ k₀) * v a * v b by ring]
  · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, add_sub_cancel_left]
    exact hY₀_psd
  · simp only [sdpObj_def, frobInner_eq_sum]
    have hdiff_sum : (∑ a : Fin n, ∑ b : Fin n, Q₀ a b * (Matrix.vecMulVec x x + Y₀) a b) -
        (∑ a : Fin n, ∑ b : Fin n, Q₀ a b * (Matrix.vecMulVec x x + Y) a b) =
        ∑ a : Fin n, ∑ b : Fin n, Q₀ a b * (Y₀ - Y) a b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    have hnonpos : ∑ a : Fin n, ∑ b : Fin n, Q₀ a b * (Y₀ - Y) a b ≤ 0 := by
      refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        rw [hdiff_entry a a]
        have hzero : vPos a * vNeg a + vNeg a * vPos a = 0 := by
          dsimp [vPos, vNeg]
          rcases le_total (v a) 0 with ha | ha
          · rw [max_eq_right ha]; ring
          · rw [max_eq_right (neg_nonpos.mpr ha)]; ring
        rw [hzero, mul_zero, mul_zero]
      · refine mul_nonpos_of_nonpos_of_nonneg (hsub a b hab) ?_
        rw [hdiff_entry a b]
        have hvPos_nn : ∀ i, 0 ≤ vPos i := fun i ↦ le_max_right _ _
        have hvNeg_nn : ∀ i, 0 ≤ vNeg i := fun i ↦ le_max_right _ _
        exact mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (hvPos_nn a) (hvNeg_nn b)) (mul_nonneg (hvNeg_nn a) (hvPos_nn b)))
    linarith
  · have hrange_eq : LinearMap.range Y₀.mulVecLin =
        Submodule.span ℝ ({vPos, vNeg} : Set (Fin n → ℝ)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        have hmul_u : Y₀ *ᵥ u =
            ((1 / Y k₀ k₀) * (vPos ⬝ᵥ u)) • vPos + ((1 / Y k₀ k₀) * (vNeg ⬝ᵥ u)) • vNeg := by
          ext i
          simp only [Matrix.mulVec, dotProduct, hY₀_entry, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1 <;> { refine Finset.sum_congr rfl fun j _ ↦ by ring }
        rw [Matrix.mulVecLin_apply, hmul_u]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [Submodule.span_le]
        rintro w (rfl | rfl)
        · refine ⟨(1 / ((1 / Y k₀ k₀) * (vPos ⬝ᵥ vPos))) • vPos, ?_⟩
          ext i
          have hmul_vPos : (Y₀ *ᵥ vPos) i = ((1 / Y k₀ k₀) * (vPos ⬝ᵥ vPos)) * vPos i := by
            simp only [Matrix.mulVec, dotProduct, hY₀_entry, mul_add, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            have horth_i : (∑ j : Fin n, (1 / Y k₀ k₀) * (vNeg i * vNeg j) * vPos j) = 0 := by
              have hfact : (∑ j : Fin n, (1 / Y k₀ k₀) * (vNeg i * vNeg j) * vPos j) =
                  ((1 / Y k₀ k₀) * vNeg i) * (vPos ⬝ᵥ vNeg) := by
                simp only [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hfact, horth, mul_zero]
            rw [horth_i, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            hmul_vPos]
          have hden : (1 / Y k₀ k₀) * (vPos ⬝ᵥ vPos) ≠ 0 := by positivity
          field_simp [hden]
        · refine ⟨(1 / ((1 / Y k₀ k₀) * (vNeg ⬝ᵥ vNeg))) • vNeg, ?_⟩
          ext i
          have hmul_vNeg : (Y₀ *ᵥ vNeg) i = ((1 / Y k₀ k₀) * (vNeg ⬝ᵥ vNeg)) * vNeg i := by
            simp only [Matrix.mulVec, dotProduct, hY₀_entry, mul_add, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            have horth_i : (∑ j : Fin n, (1 / Y k₀ k₀) * (vPos i * vPos j) * vNeg j) = 0 := by
              have hfact : (∑ j : Fin n, (1 / Y k₀ k₀) * (vPos i * vPos j) * vNeg j) =
                  ((1 / Y k₀ k₀) * vPos i) * (vPos ⬝ᵥ vNeg) := by
                simp only [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hfact, horth, mul_zero]
            rw [horth_i, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            hmul_vNeg]
          have hden : (1 / Y k₀ k₀) * (vNeg ⬝ᵥ vNeg) ≠ 0 := by positivity
          field_simp [hden]
    rw [hrange_eq]
    have hlin : LinearIndependent ℝ ![vPos, vNeg] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • vPos + g 1 • vNeg = 0 := by simpa [Fin.sum_univ_two] using hg
      intro idx
      fin_cases idx
      · have hdot : vPos ⬝ᵥ (g 0 • vPos + g 1 • vNeg) = 0 := by rw [h0, dotProduct_zero]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, horth, mul_zero, add_zero] at hdot
        exact (mul_eq_zero.mp hdot).resolve_right hvPos_sq.ne'
      · have hdot : vNeg ⬝ᵥ (g 0 • vPos + g 1 • vNeg) = 0 := by rw [h0, dotProduct_zero]
        have horth' : vNeg ⬝ᵥ vPos = 0 := by rw [dotProduct_comm, horth]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, horth', mul_zero, zero_add] at hdot
        exact (mul_eq_zero.mp hdot).resolve_right hvNeg_sq.ne'
    have hrange_pair : Set.range ![vPos, vNeg] = ({vPos, vNeg} : Set (Fin n → ℝ)) := by
      ext w; simp [or_comm]
    rw [← hrange_pair, finrank_span_eq_card hlin, Fintype.card_fin]

/-- Every nonzero symmetric real matrix `M` has either `vᵀ M v < 0` or `vᵀ (-M) v < 0` for some
vector `v`. -/
lemma exists_neg_quadForm_of_isSymm_ne_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hM0 : M ≠ 0) :
    (∃ v : Fin n → ℝ, v ⬝ᵥ (M *ᵥ v) < 0) ∨
      (∃ v : Fin n → ℝ, v ⬝ᵥ ((-M) *ᵥ v) < 0) := by
  by_cases h1 : ∃ v : Fin n → ℝ, v ⬝ᵥ (M *ᵥ v) < 0
  · exact Or.inl h1
  · by_cases h2 : ∃ v : Fin n → ℝ, v ⬝ᵥ ((-M) *ᵥ v) < 0
    · exact Or.inr h2
    · exfalso
      push Not at h1 h2
      have hM_psd : M.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨hM, fun v ↦ by simpa using h1 v⟩
      have hnegM_psd : (-M).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; simp [hM.apply i j], fun v ↦ by simpa using h2 v⟩
      have hdiag0 : ∀ i : Fin n, M i i = 0 := fun i ↦ by
        have h1i := hM_psd.diag_nonneg (i := i)
        have h2i := hnegM_psd.diag_nonneg (i := i)
        simp only [Matrix.neg_apply] at h2i
        linarith
      apply hM0
      ext i j
      have hsq := mulVec_entry_sq_le_diag_mul_quadForm hM_psd (Pi.single j 1) i
      rw [hdiag0 i, zero_mul] at hsq
      have hcol : (M *ᵥ Pi.single j 1) i = M i j := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hsum : (∑ k : Fin n, M i k * (if k = j then (1 : ℝ) else 0)) =
            ∑ k : Fin n, if k = j then M i j else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
        rw [hsum, Finset.sum_ite_eq']; simp
      rw [hcol] at hsq
      have hzero : M i j ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp hzero

/-- Generalized ray-exit step allowing any nonzero symmetric perturbation `ΔY` via
`∃ v, v ⬝ᵥ (ΔY *ᵥ v) < 0` in addition to `d ≠ 0`. -/
lemma exists_ray_exit_step' {n : ℕ}
    {x : Fin n → ℝ} {Y Sstar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, Matrix.vecMulVec x x + Y) ∈ qsmbSDPFeasible n)
    (hx_int : ∀ j : Fin n, 0 < x j ∧ x j < 1)
    (hY : Y.PosSemidef) (hSY : Sstar * Y = 0)
    (d : Fin n → ℝ) (ΔY B_quad : Matrix (Fin n) (Fin n) ℝ)
    (hSΔY : Sstar * ΔY = 0) (hSB : Sstar * B_quad = 0)
    (hquad_eq : Matrix.vecMulVec d d = B_quad)
    (hker_ΔY : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker ΔY.mulVecLin)
    (hker_B : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker B_quad.mulVecLin)
    (hneg_dir : d ≠ 0 ∨ ∃ v : Fin n → ℝ, v ⬝ᵥ (ΔY *ᵥ v) < 0)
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
  rcases hneg_dir with hd0 | ⟨v, hv⟩
  · exact exists_ray_exit_step hfeas hx_int hY hSY d ΔY B_quad hSΔY hSB hquad_eq
      hker_ΔY hker_B (Or.inl hd0) hact_dir hpsd_small hpsd_open
  · by_cases hi : ∃ i : Fin n, ΔY i i < 0
    · exact exists_ray_exit_step hfeas hx_int hY hSY d ΔY B_quad hSΔY hSB hquad_eq
        hker_ΔY hker_B (Or.inr hi) hact_dir hpsd_small hpsd_open
    · push Not at hi
      let t_val : ℝ := (v ⬝ᵥ (Y *ᵥ v) + 1) / (-(v ⬝ᵥ (ΔY *ᵥ v))) + 1
      have hneg_pos : 0 < -(v ⬝ᵥ (ΔY *ᵥ v)) := neg_pos.mpr hv
      have ht_val_pos : 0 < t_val :=
        add_pos_of_nonneg_of_pos (div_nonneg (by linarith [quadForm_nonneg_of_posSemidef hY v])
          hneg_pos.le) zero_lt_one
      by_cases hd_eq0 : d = 0
      · subst hd_eq0
        have hBq0 : B_quad = 0 := by rw [← hquad_eq]; ext a b; simp [Matrix.vecMulVec_apply]
        have hexit : (x, Matrix.vecMulVec x x + (Y + t_val • ΔY)) ∉ qsmbSDPFeasible n := by
          intro hmem
          have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hmem.2
          rw [add_sub_cancel_left] at hschur
          have hnn : 0 ≤ v ⬝ᵥ ((Y + t_val • ΔY) *ᵥ v) :=
            quadForm_nonneg_of_posSemidef hschur v
          have hsplit : v ⬝ᵥ ((Y + t_val • ΔY) *ᵥ v) =
              v ⬝ᵥ (Y *ᵥ v) - t_val * (-(v ⬝ᵥ (ΔY *ᵥ v))) := by
            simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
              smul_eq_mul]
            ring
          have hmul_eq : t_val * (-(v ⬝ᵥ (ΔY *ᵥ v))) =
              v ⬝ᵥ (Y *ᵥ v) + 1 + (-(v ⬝ᵥ (ΔY *ᵥ v))) := by
            dsimp [t_val]
            rw [add_mul, div_mul_cancel₀ _ hneg_pos.ne', one_mul]
          linarith
        let YRay : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Y + t • ΔY
        let TSet : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ t_val ∧
          (x, Matrix.vecMulVec x x + YRay t) ∈ qsmbSDPFeasible n}
        have hTSet_ne : TSet.Nonempty := ⟨0, le_rfl, ht_val_pos.le, by simpa [YRay] using hfeas⟩
        have hTSet_comp : IsCompact TSet := by
          have heq : TSet = Set.Icc (0 : ℝ) t_val ∩
              (fun t : ℝ ↦ (x, Matrix.vecMulVec x x + YRay t)) ⁻¹' qsmbSDPFeasible n := by
            ext t
            simp only [TSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
            tauto
          rw [heq]
          refine isCompact_Icc.inter_right ((isCompact_qsmbSDPFeasible n).isClosed.preimage ?_)
          exact continuous_const.prodMk
            (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)))
        let tstar : ℝ := sSup TSet
        have htstar_mem : tstar ∈ TSet := hTSet_comp.sSup_mem hTSet_ne
        have htstar_lt : tstar < t_val :=
          lt_of_le_of_ne htstar_mem.2.1 fun heq ↦ hexit (heq ▸ htstar_mem.2.2)
        have hact_ray : ∀ (t : ℝ) (a b : Fin n), (a, b) ∈ activeRLTSet x Y →
            (Matrix.vecMulVec x x + YRay t) a b = x a := by
          intro t a b hab
          have h1 := hact_dir a b hab
          simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, sub_zero] at h1
          rw [mem_activeRLTSet_iff'] at hab
          simp only [YRay, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
            smul_eq_mul, h1, mul_zero, add_zero]
          exact hab
        have htstar_pos : 0 < tstar := by
          obtain ⟨δ, hδ_pos, hδ_psd⟩ := hpsd_small
          let inact := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab ∉ activeRLTSet x Y
          let M_inact : ℝ := ∑ ab ∈ inact, (|ΔY ab.1 ab.2| + 1) + 1
          have hM_pos : 0 < M_inact := by
            have : 0 ≤ ∑ ab ∈ inact, (|ΔY ab.1 ab.2| + 1) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            dsimp [M_inact]; linarith
          let g_inact : ℝ := if h : inact.Nonempty then
            inact.inf' h fun ab ↦ x ab.1 - (Matrix.vecMulVec x x + Y) ab.1 ab.2 else 1
          have hg_pos : 0 < g_inact := by
            dsimp [g_inact]
            split_ifs with h
            · rw [Finset.lt_inf'_iff]
              intro ab hab
              simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and] at hab
              rw [mem_activeRLTSet_iff] at hab
              exact sub_pos.mpr (lt_of_le_of_ne (hfeas.1 ab.1 ab.2) hab)
            · exact zero_lt_one
          let ε : ℝ := min (min δ (t_val / 2)) (g_inact / M_inact)
          have hε_pos : 0 < ε :=
            lt_min (lt_min hδ_pos (half_pos ht_val_pos)) (div_pos hg_pos hM_pos)
          have hε_mem : ε ∈ TSet := by
            refine ⟨hε_pos.le, le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
              (half_le_self ht_val_pos.le), ⟨fun a b ↦ ?_, ?_⟩⟩
            · by_cases hab : (a, b) ∈ activeRLTSet x Y
              · exact (hact_ray ε a b hab).le
              · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
                have hgap : g_inact ≤ x a - (Matrix.vecMulVec x x + Y) a b := by
                  dsimp [g_inact]; rw [dite_eq_left ⟨(a, b), hab_in⟩]
                  exact Finset.inf'_le _ hab_in
                have hslope : |ΔY a b| ≤ M_inact := by
                  have h2 := Finset.single_le_sum
                    (f := fun p : Fin n × Fin n ↦ |ΔY p.1 p.2| + 1)
                    (fun p _ ↦ by positivity) hab_in
                  dsimp [M_inact]; linarith
                have hmul : ε * |ΔY a b| ≤ g_inact := by
                  calc ε * |ΔY a b|
                      ≤ (g_inact / M_inact) * M_inact :=
                        mul_le_mul (min_le_right _ _) hslope (abs_nonneg _)
                          (div_nonneg hg_pos.le hM_pos.le)
                    _ = g_inact := by field_simp [hM_pos.ne']
                have hle_g : ε * ΔY a b ≤ g_inact :=
                  le_trans (le_abs_self _) (by rw [abs_mul, abs_of_nonneg hε_pos.le]; exact hmul)
                simp only [YRay, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
                  smul_eq_mul] at hgap ⊢
                linarith
            · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, add_sub_cancel_left]
              have h1 := hδ_psd ε ⟨hε_pos.le, le_trans (min_le_left _ _) (min_le_left _ _)⟩
              simpa [hBq0] using h1
          exact lt_of_lt_of_le hε_pos (le_csSup hTSet_comp.bddAbove hε_mem)
        refine ⟨x, YRay tstar, htstar_mem.2.2, fun a b hab ↦ ?_, ?_, fun u hu ↦ ?_, ?_⟩
        · exact hact_ray tstar a b (mem_activeRLTSet_iff.mpr hab)
        · simp only [YRay, Matrix.mul_add, Matrix.mul_smul, hSY, hSΔY, smul_zero, add_zero]
        · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, YRay, Matrix.add_mulVec,
            Matrix.smul_mulVec] at hu ⊢
          have hΔYu : ΔY *ᵥ u = 0 := hker_ΔY hu
          rw [hu, hΔYu, smul_zero, add_zero]
        · by_cases hY1_zero : YRay tstar = 0
          · exact Or.inl hY1_zero
          · right; right
            by_cases hact_grow :
                (activeRLTSet x Y).card < (activeRLTSet x (YRay tstar)).card
            · exact Or.inl hact_grow
            · right
              have hsub_act : activeRLTSet x Y ⊆ activeRLTSet x (YRay tstar) := by
                intro ab hab
                exact mem_activeRLTSet_iff.mpr (hact_ray tstar ab.1 ab.2 hab)
              have heq_act : activeRLTSet x Y = activeRLTSet x (YRay tstar) :=
                Finset.eq_of_subset_of_card_le hsub_act (Nat.le_of_not_lt hact_grow)
              by_contra hnot_fin
              have hfin_eq : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
                  Module.finrank ℝ (LinearMap.ker (YRay tstar).mulVecLin) :=
                le_antisymm (Submodule.finrank_mono fun u hu ↦ by
                  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, YRay, Matrix.add_mulVec,
                    Matrix.smul_mulVec] at hu ⊢
                  have hΔYu : ΔY *ᵥ u = 0 := hker_ΔY hu
                  rw [hu, hΔYu, smul_zero, add_zero]) (Nat.le_of_not_lt hnot_fin)
              have hpsd_tstar : (YRay tstar).PosSemidef := by
                have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp htstar_mem.2.2.2
                rwa [add_sub_cancel_left] at hschur
              have hfin_eq' : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) =
                  Module.finrank ℝ (LinearMap.ker
                    (Y + tstar • ΔY - (tstar ^ 2) • B_quad).mulVecLin) := by
                rw [hBq0, smul_zero, sub_zero]; exact hfin_eq
              obtain ⟨ε_psd, hε_psd_pos, hε_psd⟩ := hpsd_open tstar
                (by simpa [hBq0] using hpsd_tstar) hfin_eq'
              let inact := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab ∉ activeRLTSet x Y
              let M_inact : ℝ := ∑ ab ∈ inact, (|ΔY ab.1 ab.2| + 1) + 1
              have hM_pos : 0 < M_inact := by
                have : 0 ≤ ∑ ab ∈ inact, (|ΔY ab.1 ab.2| + 1) :=
                  Finset.sum_nonneg fun _ _ ↦ by positivity
                dsimp [M_inact]; linarith
              let g_inact : ℝ := if h : inact.Nonempty then
                inact.inf' h fun ab ↦ x ab.1 - (Matrix.vecMulVec x x + YRay tstar) ab.1 ab.2 else 1
              have hg_pos : 0 < g_inact := by
                dsimp [g_inact]
                split_ifs with h
                · rw [Finset.lt_inf'_iff]
                  intro ab hab
                  simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and] at hab
                  rw [heq_act, mem_activeRLTSet_iff] at hab
                  exact sub_pos.mpr (lt_of_le_of_ne (htstar_mem.2.2.1 ab.1 ab.2) hab)
                · exact zero_lt_one
              let s : ℝ := min (min ε_psd ((t_val - tstar) / 2)) (g_inact / M_inact)
              have hs_pos : 0 < s :=
                lt_min (lt_min hε_psd_pos (half_pos (sub_pos.mpr htstar_lt)))
                  (div_pos hg_pos hM_pos)
              have hs_mem : tstar + s ∈ TSet := by
                refine ⟨by linarith [htstar_mem.1], ?_, ⟨fun a b ↦ ?_, ?_⟩⟩
                · have : s ≤ (t_val - tstar) / 2 :=
                    le_trans (min_le_left _ _) (min_le_right _ _)
                  linarith
                · by_cases hab : (a, b) ∈ activeRLTSet x Y
                  · exact (hact_ray (tstar + s) a b hab).le
                  · have hab_in : (a, b) ∈ inact := by simp [inact, hab]
                    have hgap : g_inact ≤ x a - (Matrix.vecMulVec x x + YRay tstar) a b := by
                      dsimp [g_inact]; rw [dite_eq_left ⟨(a, b), hab_in⟩]
                      exact Finset.inf'_le _ hab_in
                    have hslope : |ΔY a b| ≤ M_inact := by
                      have h2 := Finset.single_le_sum
                        (f := fun p : Fin n × Fin n ↦ |ΔY p.1 p.2| + 1)
                        (fun p _ ↦ by positivity) hab_in
                      dsimp [M_inact]; linarith
                    have hmul : s * |ΔY a b| ≤ g_inact := by
                      calc s * |ΔY a b|
                          ≤ (g_inact / M_inact) * M_inact :=
                            mul_le_mul (min_le_right _ _) hslope (abs_nonneg _)
                              (div_nonneg hg_pos.le hM_pos.le)
                        _ = g_inact := by field_simp [hM_pos.ne']
                    have hle_g : s * ΔY a b ≤ g_inact :=
                      le_trans (le_abs_self _)
                        (by rw [abs_mul, abs_of_nonneg hs_pos.le]; exact hmul)
                    have hY_split : YRay (tstar + s) a b = YRay tstar a b + s * ΔY a b := by
                      simp only [YRay, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
                    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_split] at hgap ⊢
                    linarith
                · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, add_sub_cancel_left]
                  have h1 := hε_psd s ⟨hs_pos.le, le_trans (min_le_left _ _) (min_le_left _ _)⟩
                  simpa [hBq0] using h1
              have hle_sup := le_csSup hTSet_comp.bddAbove hs_mem
              dsimp [tstar] at hle_sup
              linarith
      · exact exists_ray_exit_step hfeas hx_int hY hSY d ΔY B_quad hSΔY hSB hquad_eq
          hker_ΔY hker_B (Or.inl hd_eq0) hact_dir hpsd_small hpsd_open

/-- If `(a, b) ∈ activeRLTSet x Y` and the `a`-th and `b`-th columns of `Y` are distinct, then
`x a < x b`. -/
lemma activeRLT_ordered_of_col_ne {n : ℕ} {x : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    (hrlt : RLTUpperBound x (Matrix.vecMulVec x x + Y))
    {a b : Fin n} (hab : (a, b) ∈ activeRLTSet x Y)
    (hcol_ne : Y *ᵥ Pi.single a 1 ≠ Y *ᵥ Pi.single b 1) :
    x a < x b := by
  have hab_ne : a ≠ b := fun h ↦ hcol_ne (by subst h; rfl)
  rw [mem_activeRLTSet_iff'] at hab
  have hYab : Y a b = x a * (1 - x b) := by linarith
  have hYaa : Y a a ≤ x a * (1 - x a) := by
    have h := hrlt a a
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at h
    linarith
  have hYbb : Y b b ≤ x b * (1 - x b) := by
    have h := hrlt b b
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at h
    linarith
  have hY_symm : Y.IsSymm := hY.isHermitian
  let u : Fin n → ℝ := x b • Pi.single a 1 - x a • Pi.single b 1
  have hu_quad : u ⬝ᵥ (Y *ᵥ u) =
      x b ^ 2 * Y a a - 2 * x a * x b * Y a b + x a ^ 2 * Y b b := by
    have hcol_eval : ∀ (i j : Fin n), (Y *ᵥ Pi.single j 1) i = Y i j := fun i j ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y i k * (if k = j then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = j then Y i j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [h1, Finset.sum_ite_eq']; simp
    have hYu : Y *ᵥ u = x b • (Y *ᵥ Pi.single a 1) - x a • (Y *ᵥ Pi.single b 1) := by
      dsimp [u]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [u, hYu, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    have h1 : Pi.single a (1 : ℝ) ⬝ᵥ (Y *ᵥ Pi.single a 1) = Y a a := by
      rw [single_dotProduct, one_mul, hcol_eval]
    have h2 : Pi.single a (1 : ℝ) ⬝ᵥ (Y *ᵥ Pi.single b 1) = Y a b := by
      rw [single_dotProduct, one_mul, hcol_eval]
    have h3 : Pi.single b (1 : ℝ) ⬝ᵥ (Y *ᵥ Pi.single a 1) = Y b a := by
      rw [single_dotProduct, one_mul, hcol_eval]
    have h4 : Pi.single b (1 : ℝ) ⬝ᵥ (Y *ᵥ Pi.single b 1) = Y b b := by
      rw [single_dotProduct, one_mul, hcol_eval]
    rw [h1, h2, h3, h4, hY_symm.apply a b]
    ring
  have hquad_nn : 0 ≤ u ⬝ᵥ (Y *ᵥ u) := quadForm_nonneg_of_posSemidef hY u
  have hxb_pos : 0 < x b := (hx b).1
  have hxa_pos : 0 < x a := (hx a).1
  have hub : u ⬝ᵥ (Y *ᵥ u) ≤ x a * x b * (x b - x a) := by
    rw [hu_quad, hYab]
    have hterm1 : x b ^ 2 * Y a a ≤ x b ^ 2 * (x a * (1 - x a)) :=
      mul_le_mul_of_nonneg_left hYaa (sq_nonneg _)
    have hterm2 : x a ^ 2 * Y b b ≤ x a ^ 2 * (x b * (1 - x b)) :=
      mul_le_mul_of_nonneg_left hYbb (sq_nonneg _)
    have hid : x b ^ 2 * (x a * (1 - x a)) -
        2 * x a * x b * (x a * (1 - x b)) + x a ^ 2 * (x b * (1 - x b)) =
        x a * x b * (x b - x a) := by ring
    linarith
  have hle : x a ≤ x b := by
    have hprod : 0 ≤ x a * x b * (x b - x a) := le_trans hquad_nn hub
    have hpos_pref : 0 < x a * x b := mul_pos hxa_pos hxb_pos
    nlinarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hquad0 : u ⬝ᵥ (Y *ᵥ u) = 0 := by
    rw [heq, sub_self, mul_zero] at hub
    exact le_antisymm hub hquad_nn
  have hYu0 : Y *ᵥ u = 0 := mulVec_eq_zero_of_quadForm_eq_zero hY hquad0
  have hlin0 : x a • (Y *ᵥ Pi.single a 1 - Y *ᵥ Pi.single b 1) = 0 := by
    have hsplit : Y *ᵥ u = x b • (Y *ᵥ Pi.single a 1) - x a • (Y *ᵥ Pi.single b 1) := by
      dsimp [u]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hsplit, ← heq] at hYu0
    ext i
    have hi := congrFun hYu0 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hdiff0 : Y *ᵥ Pi.single a 1 - Y *ᵥ Pi.single b 1 = 0 :=
    (smul_eq_zero.mp hlin0).resolve_left hxa_pos.ne'
  exact hcol_ne (sub_eq_zero.mp hdiff0)

/-- When `ker(Y) = ⊥`, at most one of `(a, b)` and `(b, a)` belongs to `activeRLTSet x Y` for
`a ≠ b`, so `(activeRLTSet x Y).card < n + n * (n + 1) / 2` for `n ≥ 1`. -/
lemma activeRLT_card_lt_of_ker_eq_bot {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    {Y : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1) (hY : Y.PosSemidef)
    (hrlt : RLTUpperBound x (Matrix.vecMulVec x x + Y))
    (hker : LinearMap.ker Y.mulVecLin = ⊥) :
    (activeRLTSet x Y).card < n + n * (n + 1) / 2 := by
  let upper := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1.1 ≤ ab.2.1
  let lower := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.2.1 ≤ ab.1.1
  have hswap : lower.card = upper.card := by
    refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1))
      (fun ab hab ↦ by
        simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        exact hab)
      (fun ab₁ _ ab₂ _ heq ↦ Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1)
      (fun ab hab ↦ ⟨(ab.2, ab.1), by
        simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        exact hab, rfl⟩)
  have hsum_cards : upper.card + lower.card = n * n + n := by
    rw [← Finset.card_union_add_card_inter upper lower]
    have hunion : upper ∪ lower = Finset.univ := by
      ext ⟨a, b⟩
      simp only [upper, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_total a.1 b.1)
    have hinter : upper ∩ lower = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, b⟩
      simp only [upper, lower, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨a, Prod.ext rfl (Fin.ext (le_antisymm h1 h2))⟩
      · rintro ⟨i, hi⟩; rcases Prod.ext_iff.mp hi with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_image_of_injective _ (fun i j h ↦ (Prod.ext_iff.mp h).1)]
    simp
  have hinj : Set.InjOn (fun ab : Fin n × Fin n ↦ if ab.1.1 ≤ ab.2.1 then ab else (ab.2, ab.1))
      (activeRLTSet x Y) := by
    rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
    rw [Finset.mem_coe] at hab₁ hab₂
    by_cases h1 : a₁.1 ≤ b₁.1 <;> by_cases h2 : a₂.1 ≤ b₂.1
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext heq.1 heq.2
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hab_ne : a₁ ≠ b₁ := fun h ↦ h2 (by subst h; exact le_rfl)
      exfalso
      have hcol_ne : Y *ᵥ Pi.single a₁ 1 ≠ Y *ᵥ Pi.single b₁ 1 := by
        intro hcol
        have hmem : Pi.single a₁ (1 : ℝ) - Pi.single b₁ 1 ∈ LinearMap.ker Y.mulVecLin := by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hcol, sub_self]
        rw [hker, Submodule.mem_bot] at hmem
        have hi := congrFun hmem a₁
        simp [hab_ne] at hi
      have hlt1 := activeRLT_ordered_of_col_ne hx hY hrlt hab₁ hcol_ne
      have hlt2 := activeRLT_ordered_of_col_ne hx hY hrlt hab₂ (Ne.symm hcol_ne)
      linarith
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hab_ne : a₁ ≠ b₁ := fun h ↦ h1 (by subst h; exact le_rfl)
      exfalso
      have hcol_ne : Y *ᵥ Pi.single a₁ 1 ≠ Y *ᵥ Pi.single b₁ 1 := by
        intro hcol
        have hmem : Pi.single a₁ (1 : ℝ) - Pi.single b₁ 1 ∈ LinearMap.ker Y.mulVecLin := by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hcol, sub_self]
        rw [hker, Submodule.mem_bot] at hmem
        have hi := congrFun hmem a₁
        simp [hab_ne] at hi
      have hlt1 := activeRLT_ordered_of_col_ne hx hY hrlt hab₂ (Ne.symm hcol_ne)
      have hlt2 := activeRLT_ordered_of_col_ne hx hY hrlt hab₁ hcol_ne
      linarith
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
  have hle_upper := Finset.card_le_card_of_injOn (t := upper)
    (f := fun ab : Fin n × Fin n ↦ if ab.1.1 ≤ ab.2.1 then ab else (ab.2, ab.1))
    (fun ab _ ↦ by
      rw [Finset.mem_coe]
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact le_of_not_ge h) hinj
  have hmul_eq : n * (n + 1) = n * n + n := by ring
  omega

/-- When `rank(Y) = 1` and all entries of `Y` are nonnegative, `Y = u uᵀ` with `u ≥ 0` admits a
canonical rank-1 tangent direction `(u, -γ₀ Y, Y)` along which `exists_ray_exit_step` applies. -/
lemma exists_rankOne_nonneg_tangent {n : ℕ}
    {x : Fin n → ℝ} {Y Sstar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, Matrix.vecMulVec x x + Y) ∈ qsmbSDPFeasible n)
    (hx : ∀ j : Fin n, 0 < x j ∧ x j < 1)
    (hY : Y.PosSemidef) (hSY : Sstar * Y = 0)
    (hrank1 : Module.finrank ℝ (LinearMap.range Y.mulVecLin) = 1)
    (hnonneg : ∀ a b : Fin n, 0 ≤ Y a b) :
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
  have hY0 : Y ≠ 0 := by
    intro h0
    have hmul0 : (0 : Matrix (Fin n) (Fin n) ℝ).mulVecLin = 0 := by ext; simp
    rw [h0, hmul0, LinearMap.range_zero, finrank_bot] at hrank1
    omega
  obtain ⟨k₀, hk₀⟩ := exists_diag_pos_of_posSemidef_ne_zero hY hY0
  let v : Fin n → ℝ := Y *ᵥ Pi.single k₀ 1
  have hv_entry : ∀ i : Fin n, v i = Y i k₀ := fun i ↦ by
    simp only [v, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (∑ j : Fin n, Y i j * (if j = k₀ then (1 : ℝ) else 0)) =
        ∑ j : Fin n, if j = k₀ then Y i k₀ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hjk : j = k₀ <;> simp [hjk]
    rw [h1, Finset.sum_ite_eq']; simp
  have hvk₀ : v k₀ = Y k₀ k₀ := hv_entry k₀
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 k₀; rw [hvk₀, Pi.zero_apply] at this; linarith
  have hv_mem : v ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single k₀ 1, rfl⟩
  have hspan_eq : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) = LinearMap.range Y.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
    · rw [finrank_span_singleton hv0, hrank1]
  have hY_symm : Y.IsSymm := hY.isHermitian
  have hY_rank1 : ∀ i j : Fin n, Y i j = (1 / Y k₀ k₀) * v i * v j := by
    intro i j
    have hcol_j : Y *ᵥ Pi.single j 1 ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [← hspan_eq, Submodule.mem_span_singleton] at hcol_j
    obtain ⟨c, hc⟩ := hcol_j
    have hcol_entry : ∀ a : Fin n, (Y *ᵥ Pi.single j 1) a = Y a j := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (∑ k : Fin n, Y a k * (if k = j then (1 : ℝ) else 0)) =
          ∑ k : Fin n, if k = j then Y a j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [h1, Finset.sum_ite_eq']; simp
    have hcj_eq : ∀ a : Fin n, c * v a = Y a j := fun a ↦ by
      have := congrFun hc a; simpa [hcol_entry a] using this
    have hk₀_eq : c * v k₀ = v j := by
      rw [hcj_eq k₀, hY_symm.apply j k₀, hv_entry j]
    have hc_val : c = v j / Y k₀ k₀ := by
      rw [hvk₀] at hk₀_eq; field_simp [hk₀.ne']; linarith
    rw [← hcj_eq i, hc_val]; ring
  let s : ℝ := Real.sqrt (Y k₀ k₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hk₀
  have hs_sq : s * s = Y k₀ k₀ := Real.mul_self_sqrt hk₀.le
  let u : Fin n → ℝ := fun i ↦ v i / s
  have hu_nonneg : ∀ i : Fin n, 0 ≤ u i := fun i ↦
    div_nonneg (by rw [hv_entry i]; exact hnonneg i k₀) hs_pos.le
  have huk₀ : 0 < u k₀ := div_pos (by linarith) hs_pos
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have := congrFun h0 k₀; rw [Pi.zero_apply] at this; linarith
  have hY_uu : Y = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.vecMulVec_apply, u]
    rw [hY_rank1 i j, ← hs_sq]
    field_simp [hs_pos.ne']
  have hact_eq : ∀ {a b : Fin n}, (a, b) ∈ activeRLTSet x Y → u a * u b = x a * (1 - x b) := by
    intro a b hab
    rw [mem_activeRLTSet_iff', hY_uu, Matrix.vecMulVec_apply] at hab
    linarith
  have hu_pos_of_act : ∀ {a b : Fin n}, (a, b) ∈ activeRLTSet x Y → 0 < u a ∧ 0 < u b := by
    intro a b hab
    have hprod : 0 < u a * u b := by
      rw [hact_eq hab]
      exact mul_pos (hx a).1 (sub_pos.mpr (hx b).2)
    refine ⟨lt_of_le_of_ne (hu_nonneg a) fun ha0 ↦ ?_,
      lt_of_le_of_ne (hu_nonneg b) fun hb0 ↦ ?_⟩
    · rw [← ha0, zero_mul] at hprod; linarith
    · rw [← hb0, mul_zero] at hprod; linarith
  have hgamma_const : ∀ {a b c d : Fin n},
      (a, b) ∈ activeRLTSet x Y → (c, d) ∈ activeRLTSet x Y →
      x a / u a - (1 - x b) / u b = x c / u c - (1 - x d) / u d := by
    intro a b c d hab hcd
    obtain ⟨hua, hub⟩ := hu_pos_of_act hab
    obtain ⟨huc, hud⟩ := hu_pos_of_act hcd
    have hab_eq := hact_eq hab
    have hcd_eq := hact_eq hcd
    have had_le : u a * u d ≤ x a * (1 - x d) := by
      have h := hfeas.1 a d
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_uu] at h
      linarith
    have hcb_le : u c * u b ≤ x c * (1 - x b) := by
      have h := hfeas.1 c b
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hY_uu] at h
      linarith
    have hprod_eq : (u a * u d) * (u c * u b) = (x a * (1 - x d)) * (x c * (1 - x b)) := by
      calc (u a * u d) * (u c * u b) = (u a * u b) * (u c * u d) := by ring
        _ = (x a * (1 - x b)) * (x c * (1 - x d)) := by rw [hab_eq, hcd_eq]
        _ = (x a * (1 - x d)) * (x c * (1 - x b)) := by ring
    have hucb_pos : 0 < u c * u b := mul_pos huc hub
    have hxad_pos : 0 < x a * (1 - x d) := mul_pos (hx a).1 (sub_pos.mpr (hx d).2)
    have had_eq : u a * u d = x a * (1 - x d) := by nlinarith
    have hcb_eq : u c * u b = x c * (1 - x b) := by nlinarith
    have h1 : x a / u a = x c / u c := by
      have hcross : x a * u c = x c * u a := by
        have h1d : 0 < 1 - x d := sub_pos.mpr (hx d).2
        nlinarith
      rw [div_eq_div_iff hua.ne' huc.ne']; exact hcross
    have h2 : (1 - x b) / u b = (1 - x d) / u d := by
      have hcross : (1 - x b) * u d = (1 - x d) * u b := by
        have hxa : 0 < x a := (hx a).1
        nlinarith
      rw [div_eq_div_iff hub.ne' hud.ne']; exact hcross
    linarith
  let γ₀ : ℝ := if h : (activeRLTSet x Y).Nonempty then
    x h.choose.1 / u h.choose.1 - (1 - x h.choose.2) / u h.choose.2 else 0
  let ΔY : Matrix (Fin n) (Fin n) ℝ := (-γ₀) • Y
  let B_quad : Matrix (Fin n) (Fin n) ℝ := Y
  have hpoly_eq : ∀ t : ℝ, Y + t • ΔY - (t ^ 2) • B_quad = (1 - γ₀ * t - t ^ 2) • Y := by
    intro t
    ext i j
    simp only [ΔY, B_quad, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hscale_psd : ∀ c : ℝ, 0 ≤ c → (c • Y).PosSemidef := by
    intro c hc
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul]
      rw [hY_symm.apply i j]
    · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (quadForm_nonneg_of_posSemidef hY w)
  refine exists_ray_exit_step hfeas hx hY hSY u ΔY B_quad ?_ ?_ hY_uu.symm ?_ ?_
    (Or.inl hu0) ?_ ?_ ?_
  · simp [ΔY, hSY]
  · exact hSY
  · intro w hw
    simp only [ΔY, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec] at hw ⊢
    rw [hw, smul_zero]
  · exact le_rfl
  · intro a b hab
    obtain ⟨hua, hub⟩ := hu_pos_of_act hab
    have hgam : x a / u a - (1 - x b) / u b = γ₀ := by
      dsimp [γ₀]
      rw [dite_eq_left ⟨(a, b), hab⟩]
      exact hgamma_const hab (Exists.choose_spec (⟨(a, b), hab⟩ : (activeRLTSet x Y).Nonempty))
    simp only [ΔY, Matrix.smul_apply, smul_eq_mul, hY_uu, Matrix.vecMulVec_apply]
    have hnum : x a * u b - (1 - x b) * u a = γ₀ * (u a * u b) := by
      rw [← hgam]
      field_simp [hua.ne', hub.ne']
    linarith
  · let δ : ℝ := 1 / (2 * (|γ₀| + 2))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    rw [hpoly_eq t]
    refine hscale_psd _ ?_
    have ht1 : |γ₀| * t ≤ 1 / 2 := by
      calc |γ₀| * t ≤ (|γ₀| + 2) * δ :=
            mul_le_mul (by linarith) ht.2 ht.1 (by positivity)
        _ = 1 / 2 := by
            dsimp [δ]
            have hne : |γ₀| + 2 ≠ 0 := by positivity
            field_simp
    have ht2 : t ^ 2 ≤ 1 / 4 := by
      have hle_half : t ≤ 1 / 2 := by
        calc t ≤ δ := ht.2
          _ ≤ 1 / 2 := by
            dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [abs_nonneg γ₀]
      nlinarith [ht.1]
    have habs_g : γ₀ * t ≤ |γ₀| * t :=
      mul_le_mul_of_nonneg_right (le_abs_self γ₀) ht.1
    linarith
  · intro tstar hpsd_t hfin_t
    rw [hpoly_eq tstar] at hpsd_t hfin_t
    have hc_pos : 0 < 1 - γ₀ * tstar - tstar ^ 2 := by
      have hc_nn : 0 ≤ 1 - γ₀ * tstar - tstar ^ 2 := by
        have hd := hpsd_t.diag_nonneg (i := k₀)
        simp only [Matrix.smul_apply, smul_eq_mul] at hd
        exact nonneg_of_mul_nonneg_left hd hk₀
      refine lt_of_le_of_ne hc_nn fun hc0 ↦ ?_
      have hmul0 : (0 : Matrix (Fin n) (Fin n) ℝ).mulVecLin = 0 := by ext; simp
      rw [← hc0, zero_smul, hmul0, LinearMap.ker_zero] at hfin_t
      have hker_lt : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) <
          Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by
        rw [finrank_top, Module.finrank_fin_fun]
        have hrk := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
        rw [hrank1, Module.finrank_fin_fun] at hrk
        omega
      omega
    let c₀ : ℝ := 1 - γ₀ * tstar - tstar ^ 2
    let L : ℝ := |γ₀| + 2 * |tstar| + c₀ + 2
    let ε : ℝ := c₀ / L
    have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
    refine ⟨ε, hε_pos, fun s hs ↦ ?_⟩
    rw [hpoly_eq (tstar + s)]
    refine hscale_psd _ ?_
    have hs_le1 : s ≤ 1 := by
      have hc0_le : c₀ ≤ L := by
        dsimp [L]
        linarith [abs_nonneg γ₀, abs_nonneg tstar]
      exact le_trans hs.2 ((div_le_one (by positivity)).mpr hc0_le)
    have hdiff : (1 - γ₀ * (tstar + s) - (tstar + s) ^ 2) =
        c₀ - s * (γ₀ + 2 * tstar + s) := by dsimp [c₀]; ring
    have hbound : s * (γ₀ + 2 * tstar + s) ≤ c₀ := by
      have habs_b : γ₀ + 2 * tstar + s ≤ L := by
        dsimp [L]
        linarith [le_abs_self γ₀, le_abs_self tstar, hs.1, hs_le1, hc_pos]
      calc s * (γ₀ + 2 * tstar + s) ≤ s * L := mul_le_mul_of_nonneg_left habs_b hs.1
        _ ≤ ε * L := mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ = c₀ := div_mul_cancel₀ c₀ (by positivity)
    linarith

end QSMBRankTwo

end Papers.arxiv_2504_03996
