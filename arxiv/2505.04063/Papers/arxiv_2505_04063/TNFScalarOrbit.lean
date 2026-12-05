module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.Subproblems
public import Papers.arxiv_2505_04063.TNFDescent

/-!
# Explicit `1 × 1 × 1` TNF-ADMM Scalar Orbit (`arXiv:2505.04063v1`)

This module constructs and analyzes the explicit `1 × 1 × 1` scalar TNF-ADMM trajectory used both
for the sharp Lemma 1 Case-1 counterexamples (`TNFCounterexamples`) and for the Theorem 2
non-vacuity witness (`TNFConvergence`).

* `scalarTensor`, `scalarVec`, `scalarVec_apply`, `scalarVec_eq`, `scalarVec_add`,
  `scalarVec_sub`, `scalarVec_smul`, `norm_scalarVec`, `inner_scalarVec`,
  `tensorNuclearNorm_scalar`, `tensorL1Norm_scalar`: `1 × 1 × 1` tensor arithmetic and norms.
* `ceStep`, `ceScalarSeq`, `ceStateSeq`, `ceStep_is_admm_step`, `ceStateSeq_isTNFADMMSeq`:
  explicit scalar ADMM step and verification that `ceStateSeq μ₁` satisfies `IsTNFADMMSeq`.
* `cardanoScale_inv_cube_bounds`, `ceStep_y_eq_neg_div`, `ceStep_y_bounds`, `ceStep_step0`,
  `ceStep_invariant`: asymptotic bounds and invariant region for `1000 ≤ μ₁`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-! ### Explicit `1 × 1 × 1` Tensor Helpers -/

/-- Constant `1 × 1 × 1` tensor with unique entry `c`. -/
def scalarTensor (c : ℝ) : Tensor3 1 1 1 :=
  fun _ ↦ Matrix.of fun _ _ ↦ c

lemma scalarTensor_apply (c : ℝ) (k i j : Fin 1) : scalarTensor c k i j = c := by rfl

/-- Constant `1 × 1 × 1` vectorized tensor with unique entry `c`. -/
noncomputable def scalarVec (c : ℝ) : Tensor3Vec 1 1 1 :=
  toVec (scalarTensor c)

lemma scalarVec_apply (c : ℝ) (p : Fin 1 × Fin 1 × Fin 1) :
    scalarVec c p = c := by rw [scalarVec, toVec_apply]; rfl

lemma scalarVec_eq (v : Tensor3Vec 1 1 1) : v = scalarVec (v (0, 0, 0)) := by
  ext ⟨k, i, j⟩; fin_cases k; fin_cases i; fin_cases j
  change v (0, 0, 0) = scalarVec (v (0, 0, 0)) (0, 0, 0)
  rw [scalarVec_apply]

lemma scalarVec_add (a b : ℝ) : scalarVec a + scalarVec b = scalarVec (a + b) := by
  rw [scalarVec, scalarVec, scalarVec, ← toVec_add]; congr 1

lemma scalarVec_sub (a b : ℝ) : scalarVec a - scalarVec b = scalarVec (a - b) := by
  rw [scalarVec, scalarVec, scalarVec, ← toVec_sub]; congr 1

lemma scalarVec_smul (c a : ℝ) : c • scalarVec a = scalarVec (c * a) := by
  rw [scalarVec, scalarVec, ← toVec_smul]; congr 1

lemma norm_scalarVec (c : ℝ) : ‖scalarVec c‖ = |c| := by
  rw [scalarVec, norm_toVec, tFrobNorm_def, tFrobNormSq_def, tFrobInner_def]
  simp [scalarTensor, Real.sqrt_mul_self_eq_abs]

lemma inner_scalarVec (a b : ℝ) : ⟪scalarVec a, scalarVec b⟫_ℝ = a * b := by
  rw [scalarVec, scalarVec, inner_toVec, tFrobInner_def]; simp [scalarTensor]

lemma tensorNuclearNorm_scalar (c : ℝ) :
    tensorNuclearNorm (ofVec (scalarVec c)) = |c| := by
  rw [scalarVec, ofVec_toVec]
  have h1 : tensorNuclearNorm (scalarTensor c) ≤ tFrobNorm (scalarTensor c) := by
    simpa using tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm (scalarTensor c)
  have h2 : tFrobNorm (scalarTensor c) ≤ tensorNuclearNorm (scalarTensor c) := by
    simpa using tFrobNorm_le_sqrt_mul_tensorNuclearNorm (scalarTensor c)
  have hfrob : tFrobNorm (scalarTensor c) = |c| := by rw [← norm_toVec]; exact norm_scalarVec c
  linarith

lemma tensorL1Norm_scalar (c : ℝ) : tensorL1Norm (ofVec (scalarVec c)) = |c| := by
  rw [scalarVec, ofVec_toVec, tensorL1Norm_def]; simp [scalarTensor]

lemma cdiv_le {a b μ : ℝ} (ha : 0 ≤ a) (hbp : 0 < b) (hb : b ≤ μ) :
    a / μ ≤ a / b :=
  div_le_div_of_nonneg_left ha hbp hb

lemma cdiv2_le {a b μ : ℝ} (ha : 0 ≤ a) (hbp : 0 < b) (hb : b ≤ μ) :
    a / μ ^ 2 ≤ a / b ^ 2 :=
  div_le_div_of_nonneg_left ha (sq_pos_of_pos hbp) (pow_le_pow_left₀ hbp.le hb 2)

lemma cdiv_pow2_le {a b μ : ℝ} (ha : 0 ≤ a) (hbp : 0 < b) (hb : b ≤ μ) :
    a / μ ^ 2 ≤ (a / b) / μ := by
  calc a / μ ^ 2 = (a / μ) / μ := by ring
    _ ≤ (a / b) / μ := div_le_div_of_nonneg_right (cdiv_le ha hbp hb) (hbp.trans_le hb).le

/-! ### Explicit `1 × 1 × 1` Scalar Orbit and ADMM Verification -/

/-- One TNF-ADMM iteration on the `1 × 1 × 1` scalar trajectory with `μ₂ = 3 * μ₁` and `lam = 10`.
-/
noncomputable def ceStep (μ₁ : ℝ) (s : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (_l, h, e, y, z) := s
  let μ₂ := 3 * μ₁
  let aL := (μ₁ * h + μ₂ * (1 - e) - y - z) / (μ₁ + μ₂)
  let τL := ((μ₁ + μ₂) * |h|)⁻¹
  let l' := Real.softThreshold τL aL
  let kH := l' + y / μ₁
  let h' := cardanoScale (|l'| / (μ₁ * |kH| ^ 3)) * kH
  let e' := Real.softThreshold (10 / μ₂) (1 - l' - z / μ₂)
  let y' := y + μ₁ * (l' - h')
  let z' := z + μ₂ * (l' + e' - 1)
  (l', h', e', y', z')

lemma ceStep_apply (μ₁ l h e y z : ℝ) :
    ceStep μ₁ (l, h, e, y, z) =
      let μ₂ := 3 * μ₁
      let aL := (μ₁ * h + μ₂ * (1 - e) - y - z) / (μ₁ + μ₂)
      let τL := ((μ₁ + μ₂) * |h|)⁻¹
      let l' := Real.softThreshold τL aL
      let kH := l' + y / μ₁
      let h' := cardanoScale (|l'| / (μ₁ * |kH| ^ 3)) * kH
      let e' := Real.softThreshold (10 / μ₂) (1 - l' - z / μ₂)
      let y' := y + μ₁ * (l' - h')
      let z' := z + μ₂ * (l' + e' - 1)
      (l', h', e', y', z') := by rfl

/-- Scalar `1 × 1 × 1` TNF-ADMM sequence initialized at `(1, 1, 0, 0, 0)`. -/
noncomputable def ceScalarSeq (μ₁ : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 1, 0, 0, 0)
  | k + 1 => ceStep μ₁ (ceScalarSeq μ₁ k)

lemma ceScalarSeq_zero (μ₁ : ℝ) : ceScalarSeq μ₁ 0 = (1, 1, 0, 0, 0) := by rfl

lemma ceScalarSeq_succ (μ₁ : ℝ) (k : ℕ) :
    ceScalarSeq μ₁ (k + 1) = ceStep μ₁ (ceScalarSeq μ₁ k) := by rfl

/-- Lift of `ceScalarSeq μ₁` to `TNFState 1 1 1`. -/
noncomputable def ceStateSeq (μ₁ : ℝ) (k : ℕ) : TNFState 1 1 1 :=
  let (l, h, e, y, z) := ceScalarSeq μ₁ k
  mkTNFStateVec (scalarVec l) (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z)

lemma ceStateSeq_def (μ₁ : ℝ) (k : ℕ) :
    ceStateSeq μ₁ k =
      let (l, h, e, y, z) := ceScalarSeq μ₁ k
      mkTNFStateVec (scalarVec l) (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z) := by rfl

lemma ceStep_is_admm_step {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {l h e y z : ℝ}
    (hh : h ≠ 0) (hkH : Real.softThreshold (((μ₁ + 3 * μ₁) * |h|)⁻¹)
      ((μ₁ * h + 3 * μ₁ * (1 - e) - y - z) / (μ₁ + 3 * μ₁)) + y / μ₁ ≠ 0) :
    let (l', h', e', y', z') := ceStep μ₁ (l, h, e, y, z)
    (∀ L' : Tensor3Vec 1 1 1,
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec (scalarVec l') (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z)) ≤
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec L' (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z))) ∧
    scalarVec h' ≠ 0 ∧
    (∀ H' : Tensor3Vec 1 1 1, H' ≠ 0 →
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec (scalarVec l') (scalarVec h') (scalarVec e) (scalarVec y) (scalarVec z)) ≤
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec (scalarVec l') H' (scalarVec e) (scalarVec y) (scalarVec z))) ∧
    (∀ E' : Tensor3Vec 1 1 1,
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec (scalarVec l') (scalarVec h') (scalarVec e') (scalarVec y) (scalarVec z)) ≤
      tnfLagrangian (scalarTensor 1) 10 μ₁ (3 * μ₁)
        (mkTNFStateVec (scalarVec l') (scalarVec h') E' (scalarVec y) (scalarVec z))) ∧
    scalarVec y' = scalarVec y + μ₁ • (scalarVec l' - scalarVec h') ∧
    scalarVec z' =
      scalarVec z + (3 * μ₁) • (scalarVec l' + scalarVec e' - toVec (scalarTensor 1)) := by
  dsimp only [ceStep]
  set μ₂ := 3 * μ₁; set aL := (μ₁ * h + μ₂ * (1 - e) - y - z) / (μ₁ + μ₂)
  set τL := ((μ₁ + μ₂) * |h|)⁻¹; set l' := Real.softThreshold τL aL
  set kH := l' + y / μ₁; set s := cardanoScale (|l'| / (μ₁ * |kH| ^ 3))
  set h' := s * kH; set e' := Real.softThreshold (10 / μ₂) (1 - l' - z / μ₂)
  have hμ₂ : 0 < μ₂ := by dsimp [μ₂]; linarith
  have hμ12 : 0 < μ₁ + μ₂ := add_pos hμ₁ hμ₂
  have hh_abs : 0 < |h| := abs_pos.mpr hh
  have hK_eq : scalarVec l' + μ₁⁻¹ • scalarVec y = scalarVec kH := by
    rw [scalarVec_smul, scalarVec_add]; congr 1; dsimp [kH]; ring
  have hK_ne : scalarVec l' + μ₁⁻¹ • scalarVec y ≠ 0 := by
    rw [hK_eq]; intro h0; apply hkH
    simpa [scalarVec_apply] using congrArg (fun v : Tensor3Vec 1 1 1 ↦ v (0, 0, 0)) h0
  have hopt := tnfLagrangian_H_subproblem_opt (scalarTensor 1) 10 hμ₁ μ₂
    (scalarVec l') (scalarVec e) (scalarVec y) (scalarVec z) hK_ne
  have hH_eq : cardanoScale (tensorNuclearNorm (ofVec (scalarVec l')) /
      (μ₁ * ‖scalarVec l' + μ₁⁻¹ • scalarVec y‖ ^ 3)) •
      (scalarVec l' + μ₁⁻¹ • scalarVec y) = scalarVec h' := by
    rw [tensorNuclearNorm_scalar, hK_eq, norm_scalarVec, scalarVec_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L'; rw [scalarVec_eq L']; set x := L' (0, 0, 0)
    have hmul := mul_le_mul_of_nonneg_left
      (Real.isMinOn_proximal_softThreshold (lam := τL) (by positivity) aL (Set.mem_univ x)) hμ12.le
    have hLag : ∀ u : ℝ,
        tnfLagrangian (scalarTensor 1) 10 μ₁ μ₂
          (mkTNFStateVec (scalarVec u) (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z)) =
          (μ₁ + μ₂) * ((1 / 2) * (aL - u) ^ 2 + τL * |u|) +
            (10 * |e| + (μ₁ / 2) * h ^ 2 - y * h + (μ₂ / 2) * (1 - e) ^ 2 - z * (1 - e) -
              ((μ₁ + μ₂) / 2) * aL ^ 2) := by
      intro u; rw [tnfLagrangian_def]
      simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3,
        mkTNFStateVec_4, tensorNuclearNorm_scalar, tensorL1Norm_scalar, norm_scalarVec]
      rw [scalarVec_sub u h, show scalarVec u + scalarVec e - toVec (scalarTensor 1) =
        scalarVec (u + e - 1) by rw [scalarVec_add]; exact scalarVec_sub (u + e) 1,
        norm_scalarVec, norm_scalarVec, inner_scalarVec, inner_scalarVec, sq_abs, sq_abs]
      have hτ_eq : (μ₁ + μ₂) * (τL * |u|) = |u| / |h| := by
        dsimp [τL]; field_simp [hμ12.ne', hh_abs.ne']
      have ha_eq : (μ₁ + μ₂) * aL = μ₁ * h + μ₂ * (1 - e) - y - z := by
        dsimp [aL]; field_simp [hμ12.ne']
      have hu_lin : ((μ₁ + μ₂) / 2) * (2 * aL * u) = (μ₁ * h + μ₂ * (1 - e) - y - z) * u := by
        calc ((μ₁ + μ₂) / 2) * (2 * aL * u) = ((μ₁ + μ₂) * aL) * u := by ring
          _ = (μ₁ * h + μ₂ * (1 - e) - y - z) * u := by rw [ha_eq]
      rw [show (μ₁ + μ₂) * ((1 / 2) * (aL - u) ^ 2 + τL * |u|) =
        ((μ₁ + μ₂) / 2) * (u ^ 2 - 2 * aL * u + aL ^ 2) + |u| / |h| by rw [mul_add, hτ_eq]; ring]
      linarith [hu_lin]
    have hmul' : (μ₁ + μ₂) * ((1 / 2) * (aL - l') ^ 2 + τL * |l'|) ≤
        (μ₁ + μ₂) * ((1 / 2) * (aL - x) ^ 2 + τL * |x|) := hmul
    rw [hLag l', hLag x]; linarith [hmul']
  · simpa only [hH_eq] using hopt.1
  · intro H' hH'; simpa only [hH_eq] using hopt.2 H' hH'
  · intro E'
    have hgap := tnfLagrangian_E_gap (scalarTensor 1) (by norm_num : (0 : ℝ) ≤ 10) μ₁ hμ₂
      (scalarVec l') (scalarVec h') (scalarVec y) (scalarVec z) E'
    have hE_eq : toVec (tensorShrink (10 / μ₂)
        (scalarTensor 1 - ofVec (scalarVec l') - μ₂⁻¹ • ofVec (scalarVec z))) = scalarVec e' := by
      have hsub : scalarTensor 1 - ofVec (scalarVec l') - μ₂⁻¹ • ofVec (scalarVec z) =
          scalarTensor (1 - l' - z / μ₂) := by
        ext k i j; simp only [scalarVec, ofVec_toVec, Pi.sub_apply, Pi.smul_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scalarTensor, Matrix.of_apply]
        ring
      rw [hsub]
      ext ⟨k, i, j⟩; fin_cases k; fin_cases i; fin_cases j
      rw [toVec_apply, tensorShrink_apply, scalarVec_apply]
      change Real.softThreshold (10 / μ₂) (scalarTensor (1 - l' - z / μ₂) 0 0 0) = e'
      simp [scalarTensor, e']
    have hnn : 0 ≤ (μ₂ / 2) * ‖E' - scalarVec e'‖ ^ 2 := by positivity
    dsimp only at hgap; rw [hE_eq] at hgap; linarith [hgap, hnn]
  · rw [scalarVec_sub, scalarVec_smul, scalarVec_add]
  · rw [scalarVec_add, ← scalarVec, scalarVec_sub, scalarVec_smul, scalarVec_add]

lemma cardanoScale_inv_cube_bounds {μ₁ l kH : ℝ} (hμ₁ : 1000 ≤ μ₁)
    (hl_low : 1 - 2 / μ₁ ≤ l) (hl_up : l ≤ 1 + 2 / μ₁)
    (hk_low : 1 - 2 / μ₁ ≤ kH) (hk_up : kH ≤ 1 + 2 / μ₁) :
    1 / μ₁ - 15 / μ₁ ^ 2 ≤ cardanoScale (|l| / (μ₁ * |kH| ^ 3)) - 1 ∧
      cardanoScale (|l| / (μ₁ * |kH| ^ 3)) - 1 ≤ 1 / μ₁ + 10 / μ₁ ^ 2 := by
  have hμ₁_pos : 0 < μ₁ := by linarith
  have h2m : 2 / μ₁ ≤ 2 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
  have hl_pos : 0 < l := by linarith
  have hk_pos : 0 < kH := by linarith
  set E := |l| / (μ₁ * |kH| ^ 3)
  have hE_eq : E = l / (μ₁ * kH ^ 3) := by dsimp [E]; rw [abs_of_pos hl_pos, abs_of_pos hk_pos]
  have hE_nn : 0 ≤ E := by rw [hE_eq]; positivity
  have hk3_low : 1 - 6 / μ₁ ≤ kH ^ 3 := by
    have h1 := pow_le_pow_left₀ (by linarith) hk_low 3
    have h3 : 8 / μ₁ ^ 3 ≤ 12 / μ₁ ^ 2 := by
      rw [show 8 / μ₁ ^ 3 = (8 / μ₁) / μ₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    have hid : (1 - 2 / μ₁) ^ 3 = 1 - 6 / μ₁ + 12 / μ₁ ^ 2 - 8 / μ₁ ^ 3 := by ring
    linarith
  have hk3_up : kH ^ 3 ≤ 1 + 7 / μ₁ := by
    have h1 := pow_le_pow_left₀ hk_pos.le hk_up 3
    have ha : 12 / μ₁ ^ 2 ≤ 1 / (2 * μ₁) := by
      rw [show 12 / μ₁ ^ 2 = (24 / μ₁) / (2 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    have hb : 8 / μ₁ ^ 3 ≤ 1 / (2 * μ₁) := by
      rw [show 8 / μ₁ ^ 3 = (16 / μ₁ ^ 2) / (2 * μ₁) by ring]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos hμ₁_pos)).mpr (by nlinarith)) (by positivity)
    have hid1 : (1 + 2 / μ₁) ^ 3 = 1 + 6 / μ₁ + 12 / μ₁ ^ 2 + 8 / μ₁ ^ 3 := by ring
    have hid2 : (1 / (2 * μ₁) + 1 / (2 * μ₁) : ℝ) = 1 / μ₁ := by ring
    have hid3 : (6 / μ₁ + 1 / μ₁ : ℝ) = 7 / μ₁ := by ring
    linarith
  have hE_up : E ≤ 1 / μ₁ + 10 / μ₁ ^ 2 := by
    rw [hE_eq, div_le_iff₀ (by positivity)]
    have h3 : 60 / μ₁ ^ 2 ≤ 2 / μ₁ := by
      rw [show 60 / μ₁ ^ 2 = (60 / μ₁) / μ₁ by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) hμ₁_pos.le
    have hm := mul_le_mul_of_nonneg_left hk3_low (by positivity : 0 ≤ 1 + 10 / μ₁)
    have hid : (1 + 10 / μ₁) * (1 - 6 / μ₁) = 1 + 4 / μ₁ - 60 / μ₁ ^ 2 := by ring
    have hid2 : (1 + 2 / μ₁ : ℝ) = 1 + 4 / μ₁ - 2 / μ₁ := by ring
    have h1 : l ≤ (1 + 10 / μ₁) * kH ^ 3 := by linarith
    rw [show (1 / μ₁ + 10 / μ₁ ^ 2) * (μ₁ * kH ^ 3) = (1 + 10 / μ₁) * kH ^ 3 by
      field_simp [hμ₁_pos.ne']]
    exact h1
  have hE_low : 1 / μ₁ - 10 / μ₁ ^ 2 ≤ E := by
    rw [hE_eq, le_div_iff₀ (by positivity)]
    have h10m : 10 / μ₁ ≤ 10 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
    have hm := mul_le_mul_of_nonneg_left hk3_up (by linarith : 0 ≤ 1 - 10 / μ₁)
    have hid : (1 - 10 / μ₁) * (1 + 7 / μ₁) = 1 - 3 / μ₁ - 70 / μ₁ ^ 2 := by ring
    have hpos : (0 : ℝ) ≤ 70 / μ₁ ^ 2 := by positivity
    have h23 : 2 / μ₁ ≤ 3 / μ₁ := div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
    have h1 : (1 - 10 / μ₁) * kH ^ 3 ≤ l := by linarith
    rw [show (1 / μ₁ - 10 / μ₁ ^ 2) * (μ₁ * kH ^ 3) = (1 - 10 / μ₁) * kH ^ 3 by
      field_simp [hμ₁_pos.ne']]
    exact h1
  set s := cardanoScale E
  have hs1 : 1 ≤ s := one_le_cardanoScale hE_nn
  have hfac : s ^ 2 * (s - 1) = E := by linarith [cardanoScale_cubed_sub_sq hE_nn]
  have hs_up : s - 1 ≤ E := by
    have h1 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hE_le2 : E ≤ 11 / (10 * μ₁) := by
    have h10 : 10 / μ₁ ^ 2 ≤ 1 / (10 * μ₁) := by
      rw [show 10 / μ₁ ^ 2 = (100 / μ₁) / (10 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    have hid : (1 / μ₁ + 1 / (10 * μ₁) : ℝ) = 11 / (10 * μ₁) := by ring
    linarith
  have hs_low : E - 3 * E ^ 2 ≤ s - 1 := by
    have hE_le : E ≤ 1 / 100 :=
      hE_le2.trans ((cdiv_le (by norm_num) (by norm_num) (by linarith : (10000 : ℝ) ≤
        10 * μ₁)).trans (by norm_num))
    have hsq_up : s ^ 2 ≤ (1 + E) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h1 : (E - 3 * E ^ 2) * (1 + E) ^ 2 ≤ E := by
      have : E - (E - 3 * E ^ 2) * (1 + E) ^ 2 = E ^ 2 * (1 + 5 * E + 3 * E ^ 2) := by ring
      nlinarith [sq_nonneg E]
    have h2 : (E - 3 * E ^ 2) * (1 + E) ^ 2 ≤ (s - 1) * (1 + E) ^ 2 := by
      have h3 : s ^ 2 * (s - 1) ≤ (1 + E) ^ 2 * (s - 1) :=
        mul_le_mul_of_nonneg_right hsq_up (by linarith)
      linarith [show (1 + E) ^ 2 * (s - 1) = (s - 1) * (1 + E) ^ 2 by ring]
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hE_sq : 3 * E ^ 2 ≤ 5 / μ₁ ^ 2 := by
    have hsq : E ^ 2 ≤ (11 / (10 * μ₁)) ^ 2 := pow_le_pow_left₀ hE_nn hE_le2 2
    have hnum : 3 * (11 / (10 * μ₁)) ^ 2 ≤ 5 / μ₁ ^ 2 := by
      rw [show 3 * (11 / (10 * μ₁)) ^ 2 = (363 / 100) / μ₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h15_id : (1 / μ₁ - 10 / μ₁ ^ 2) - 5 / μ₁ ^ 2 = 1 / μ₁ - 15 / μ₁ ^ 2 := by ring
  exact ⟨by linarith, le_trans hs_up hE_up⟩

lemma ceStep_y_eq_neg_div {μ₁ l' kH y : ℝ} (hμ₁ : 0 < μ₁) (hl' : 0 ≤ l')
    (hkH : kH = l' + y / μ₁) (hkH_pos : 0 < kH) :
    let s := cardanoScale (|l'| / (μ₁ * |kH| ^ 3))
    y + μ₁ * (l' - s * kH) = -l' / (s * kH) ^ 2 := by
  intro s
  have hs1 : 1 ≤ s := one_le_cardanoScale (by positivity)
  have hcub := cardanoScale_cubed_sub_sq (E := |l'| / (μ₁ * |kH| ^ 3)) (by positivity)
  rw [abs_of_nonneg hl', abs_of_pos hkH_pos] at hcub
  have hy_eq : y + μ₁ * (l' - s * kH) = -μ₁ * (s - 1) * kH := by
    have : y = μ₁ * (kH - l') := by rw [hkH]; field_simp [hμ₁.ne']; ring
    rw [this]; ring
  rw [hy_eq]
  have hh'_ne : s * kH ≠ 0 := mul_ne_zero (by linarith) hkH_pos.ne'
  have hs_eq : s = cardanoScale (l' / (μ₁ * kH ^ 3)) := by
    dsimp [s]; rw [abs_of_nonneg hl', abs_of_pos hkH_pos]
  have hcub' : s ^ 3 - s ^ 2 = l' / (μ₁ * kH ^ 3) := by rw [hs_eq]; exact hcub
  have hfac : s ^ 2 * (s - 1) = l' / (μ₁ * kH ^ 3) := by
    linarith [show s ^ 2 * (s - 1) = s ^ 3 - s ^ 2 by ring]
  exact eq_div_of_mul_eq (pow_ne_zero 2 hh'_ne) (by
    calc -μ₁ * (s - 1) * kH * (s * kH) ^ 2 = -μ₁ * kH ^ 3 * (s ^ 2 * (s - 1)) := by ring
      _ = -μ₁ * kH ^ 3 * (l' / (μ₁ * kH ^ 3)) := by rw [hfac]
      _ = -l' := by field_simp [hμ₁.ne', hkH_pos.ne'])

lemma ceStep_y_bounds {μ₁ l' h' y' aL bL aH bH : ℝ} (hμ₁ : 1000 ≤ μ₁)
    (hy_eq : y' = -l' / h' ^ 2)
    (hl_low : 1 + aL / μ₁ - bL / μ₁ ^ 2 ≤ l') (hl_up : l' ≤ 1 + aL / μ₁ + bL / μ₁ ^ 2)
    (hh_low : 1 + aH / μ₁ - bH / μ₁ ^ 2 ≤ h') (hh_up : h' ≤ 1 + aH / μ₁ + bH / μ₁ ^ 2)
    (haL_bd : |aL| ≤ 2) (hbL_bd : 0 ≤ bL ∧ bL ≤ 30)
    (haH_bd : |aH| ≤ 2) (hbH_bd : 0 ≤ bH ∧ bH ≤ 30) :
    (2 * aH - aL) / μ₁ - (bL + 2 * bH + 80) / μ₁ ^ 2 ≤ y' + 1 ∧
      y' + 1 ≤ (2 * aH - aL) / μ₁ + (bL + 2 * bH + 80) / μ₁ ^ 2 := by
  have hμ₁_pos : 0 < μ₁ := by linarith
  have h3_neg : (-2 / μ₁ - 1 / μ₁ : ℝ) = -(3 / μ₁) := by ring
  have h3_pos : (2 / μ₁ + 1 / μ₁ : ℝ) = 3 / μ₁ := by ring
  have hL_err : |l' - 1| ≤ 3 / μ₁ := by
    rw [abs_le]
    have ha := abs_le.mp haL_bd
    have hal : aL / μ₁ ≤ 2 / μ₁ := div_le_div_of_nonneg_right ha.2 hμ₁_pos.le
    have har : -2 / μ₁ ≤ aL / μ₁ := div_le_div_of_nonneg_right ha.1 hμ₁_pos.le
    have hbm' : bL / μ₁ ^ 2 ≤ 1 / μ₁ := by
      rw [div_le_div_iff₀ (by positivity) hμ₁_pos]; nlinarith [hbL_bd.2]
    constructor <;> linarith
  have hH_err : |h' - 1| ≤ 3 / μ₁ := by
    rw [abs_le]
    have ha := abs_le.mp haH_bd
    have hal : aH / μ₁ ≤ 2 / μ₁ := div_le_div_of_nonneg_right ha.2 hμ₁_pos.le
    have har : -2 / μ₁ ≤ aH / μ₁ := div_le_div_of_nonneg_right ha.1 hμ₁_pos.le
    have hbm : bH / μ₁ ^ 2 ≤ 1 / μ₁ := by
      rw [div_le_div_iff₀ (by positivity) hμ₁_pos]; nlinarith [hbH_bd.2]
    constructor <;> linarith
  have h3m : 3 / μ₁ ≤ 3 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
  have hh_pos : 99 / 100 ≤ h' := by linarith [(abs_le.mp hH_err).1]
  have hh_le2 : h' ≤ 101 / 100 := by linarith [(abs_le.mp hH_err).2]
  have hsq_abs : (h' - 1) ^ 2 ≤ 9 / μ₁ ^ 2 := by
    have : (h' - 1) ^ 2 ≤ (3 / μ₁) ^ 2 := by
      rw [← sq_abs (h' - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hH_err 2
    linarith [show (3 / μ₁) ^ 2 = 9 / μ₁ ^ 2 by ring]
  have hnum_low : (2 * aH - aL) / μ₁ - (bL + 2 * bH) / μ₁ ^ 2 ≤ h' ^ 2 - l' := by
    have : 0 ≤ (h' - 1) ^ 2 := sq_nonneg _
    rw [show h' ^ 2 - l' = 2 * (h' - 1) + (h' - 1) ^ 2 - (l' - 1) by ring]
    have hid : (2 * aH - aL) / μ₁ - (bL + 2 * bH) / μ₁ ^ 2 =
        2 * (aH / μ₁ - bH / μ₁ ^ 2) - (aL / μ₁ + bL / μ₁ ^ 2) := by ring
    linarith
  have hnum_up : h' ^ 2 - l' ≤ (2 * aH - aL) / μ₁ + (bL + 2 * bH + 9) / μ₁ ^ 2 := by
    rw [show h' ^ 2 - l' = 2 * (h' - 1) + (h' - 1) ^ 2 - (l' - 1) by ring]
    have hid : (2 * aH - aL) / μ₁ + (bL + 2 * bH + 9) / μ₁ ^ 2 =
        2 * (aH / μ₁ + bH / μ₁ ^ 2) + 9 / μ₁ ^ 2 - (aL / μ₁ - bL / μ₁ ^ 2) := by ring
    linarith
  have hy_rw : y' + 1 = (h' ^ 2 - l') / h' ^ 2 := by
    rw [hy_eq]; field_simp [show h' ≠ 0 by linarith]; ring
  have hsq_h_err : |h' ^ 2 - 1| ≤ (63 / 10) / μ₁ := by
    rw [show h' ^ 2 - 1 = (h' - 1) * (h' + 1) by ring, abs_mul]
    have h1 : |h' + 1| ≤ 21 / 10 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul hH_err h1 (abs_nonneg _) (by positivity)).trans
      (by rw [show 3 / μ₁ * (21 / 10) = (63 / 10) / μ₁ by ring])
  have hh2_pos : 0 < h' ^ 2 := by positivity
  have hh2_low : 98 / 100 ≤ h' ^ 2 := by nlinarith
  have hdiv_err : |(h' ^ 2 - l') / h' ^ 2 - (h' ^ 2 - l')| ≤ 71 / μ₁ ^ 2 := by
    have hid : (h' ^ 2 - l') / h' ^ 2 - (h' ^ 2 - l') = -(h' ^ 2 - l') * (h' ^ 2 - 1) / h' ^ 2 := by
      field_simp [hh2_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hh2_pos, abs_mul, abs_neg]
    have hnl : |h' ^ 2 - l'| ≤ (93 / 10) / μ₁ := by
      rw [show h' ^ 2 - l' = (h' ^ 2 - 1) - (l' - 1) by ring]
      have htri := abs_sub (h' ^ 2 - 1) (l' - 1)
      have hsum : (63 / 10) / μ₁ + 3 / μ₁ = (93 / 10) / μ₁ := by ring
      linarith [hsq_h_err, hL_err]
    have hnum_bd : |h' ^ 2 - l'| * |h' ^ 2 - 1| ≤ 60 / μ₁ ^ 2 := by
      calc |h' ^ 2 - l'| * |h' ^ 2 - 1|
          ≤ ((93 / 10) / μ₁) * ((63 / 10) / μ₁) :=
            mul_le_mul hnl hsq_h_err (abs_nonneg _) (by positivity)
        _ = (5859 / 100) / μ₁ ^ 2 := by ring
        _ ≤ 60 / μ₁ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [div_le_iff₀ hh2_pos]
    have h98 : (60 : ℝ) ≤ 71 * (98 / 100) := by norm_num
    have hmul : (60 / μ₁ ^ 2 : ℝ) ≤ (71 / μ₁ ^ 2) * h' ^ 2 := by
      calc (60 / μ₁ ^ 2 : ℝ)
          ≤ (71 * (98 / 100)) / μ₁ ^ 2 := div_le_div_of_nonneg_right h98 (by positivity)
        _ = (71 / μ₁ ^ 2) * (98 / 100) := by ring
        _ ≤ (71 / μ₁ ^ 2) * h' ^ 2 := mul_le_mul_of_nonneg_left hh2_low (by positivity)
    linarith
  rw [hy_rw]
  have hdiv_abs := abs_le.mp hdiv_err
  have h80_1 : (bL + 2 * bH + 71) / μ₁ ^ 2 ≤ (bL + 2 * bH + 80) / μ₁ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h80_2 : (bL + 2 * bH + 9 + 71) / μ₁ ^ 2 = (bL + 2 * bH + 80) / μ₁ ^ 2 := by ring
  rw [show (bL + 2 * bH + 80) / μ₁ ^ 2 = (bL + 2 * bH) / μ₁ ^ 2 + 80 / μ₁ ^ 2 by ring] at *
  have hid3 : (bL + 2 * bH + 9) / μ₁ ^ 2 = (bL + 2 * bH) / μ₁ ^ 2 + 9 / μ₁ ^ 2 := by ring
  exact ⟨by linarith [show (71 / μ₁ ^ 2 : ℝ) ≤
    80 / μ₁ ^ 2 from div_le_div_of_nonneg_right (by norm_num) (by positivity)],
    by linarith [show (9 / μ₁ ^ 2 + 71 / μ₁ ^ 2 : ℝ) = 80 / μ₁ ^ 2 by ring]⟩

lemma ceStep_step0 {μ₁ : ℝ} (hμ₁ : 1000 ≤ μ₁) :
    let (l₁, h₁, e₁, y₁, z₁) := ceScalarSeq μ₁ 1
    l₁ = 1 - 1 / (4 * μ₁) ∧
    3 / (4 * μ₁) - 16 / μ₁ ^ 2 ≤ h₁ - 1 ∧ h₁ - 1 ≤ 3 / (4 * μ₁) + 10 / μ₁ ^ 2 ∧
    e₁ = 0 ∧
    7 / (4 * μ₁) - 115 / μ₁ ^ 2 ≤ y₁ + 1 ∧ y₁ + 1 ≤ 7 / (4 * μ₁) + 115 / μ₁ ^ 2 ∧
    z₁ = -3 / 4 := by
  have hμ₁_pos : 0 < μ₁ := by linarith
  have h1m : 1 / μ₁ ≤ 1 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
  simp only [ceScalarSeq, ceStep]
  set μ₂ := 3 * μ₁
  set aL : ℝ := (μ₁ * 1 + μ₂ * (1 - 0) - 0 - 0) / (μ₁ + μ₂)
  set τL : ℝ := ((μ₁ + μ₂) * |(1 : ℝ)|)⁻¹
  have haL : aL = 1 := by dsimp [aL, μ₂]; field_simp [hμ₁_pos.ne']; ring
  have hτL : τL = 1 / (4 * μ₁) := by dsimp [τL, μ₂]; rw [abs_one, mul_one, one_div]; ring
  set l₁ := Real.softThreshold τL aL
  have hl₁_le : 1 / (4 * μ₁) ≤ 1 := by
    have h4 : 1 / (4 * μ₁) ≤ 1 / 4000 :=
      cdiv_le (by norm_num) (by norm_num) (by linarith : 4000 ≤ 4 * μ₁)
    linarith
  have hl₁_eq : l₁ = 1 - 1 / (4 * μ₁) := by
    dsimp [l₁]; rw [haL, hτL]; exact Real.softThreshold_of_ge (by positivity) hl₁_le
  set kH := l₁ + 0 / μ₁
  have hkH_eq : kH = l₁ := by simp [kH]
  set s := cardanoScale (|l₁| / (μ₁ * |kH| ^ 3))
  have h14_le : 1 / (4 * μ₁) ≤ 2 / μ₁ :=
    (div_le_div_iff₀ (by positivity) hμ₁_pos).mpr (by nlinarith)
  have hs := cardanoScale_inv_cube_bounds hμ₁ (l := l₁) (kH := kH)
    (by rw [hl₁_eq]; linarith)
    (by rw [hl₁_eq]; linarith [show (0 : ℝ) ≤ 1 / (4 * μ₁) by positivity,
      show (0 : ℝ) ≤ 2 / μ₁ by positivity])
    (by rw [hkH_eq, hl₁_eq]; linarith)
    (by rw [hkH_eq, hl₁_eq]; linarith [show (0 : ℝ) ≤ 1 / (4 * μ₁) by positivity,
      show (0 : ℝ) ≤ 2 / μ₁ by positivity])
  set h₁ := s * kH
  have hh₁_sub : h₁ - 1 = (s - 1) * l₁ + (l₁ - 1) := by dsimp [h₁]; rw [hkH_eq]; ring
  have hl₁_nn : 0 ≤ l₁ := by
    rw [hl₁_eq]; linarith [show 1 / (4 * μ₁) ≤
      1 / 4000 from cdiv_le (by norm_num) (by norm_num) (by linarith : 4000 ≤ 4 * μ₁)]
  have hh₁_low : 3 / (4 * μ₁) - 16 / μ₁ ^ 2 ≤ h₁ - 1 := by
    rw [hh₁_sub]
    have hs_low' : 1 / μ₁ - 15 / μ₁ ^ 2 ≤ s - 1 := hs.1
    have hprod : (1 / μ₁ - 15 / μ₁ ^ 2) * (1 - 1 / (4 * μ₁)) ≤ (s - 1) * l₁ := by
      rw [hl₁_eq]; exact mul_le_mul_of_nonneg_right hs_low' (by linarith [hl₁_eq])
    have hrem : 61 / (4 * μ₁ ^ 2) ≤ 16 / μ₁ ^ 2 := by
      rw [show (16 / μ₁ ^ 2 : ℝ) = 64 / (4 * μ₁ ^ 2) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hid : (1 / μ₁ - 15 / μ₁ ^ 2) * (1 - 1 / (4 * μ₁)) + (l₁ - 1) =
        3 / (4 * μ₁) - 61 / (4 * μ₁ ^ 2) + 15 / (4 * μ₁ ^ 3) := by rw [hl₁_eq]; ring
    have hpos : (0 : ℝ) ≤ 15 / (4 * μ₁ ^ 3) := by positivity
    linarith
  have hh₁_up : h₁ - 1 ≤ 3 / (4 * μ₁) + 10 / μ₁ ^ 2 := by
    rw [hh₁_sub]
    have hs_up' : s - 1 ≤ 1 / μ₁ + 10 / μ₁ ^ 2 := hs.2
    have h1 : l₁ ≤ 1 - 1 / (4 * μ₁) := by rw [hl₁_eq]
    have hprod := mul_le_mul hs_up' h1 hl₁_nn (by positivity)
    have hid : (1 / μ₁ + 10 / μ₁ ^ 2) * (1 - 1 / (4 * μ₁)) + (l₁ - 1) =
        3 / (4 * μ₁) + 10 / μ₁ ^ 2 - 1 / (4 * μ₁ ^ 2) - 10 / (4 * μ₁ ^ 3) := by
      rw [hl₁_eq]; ring
    have hpos1 : (0 : ℝ) ≤ 1 / (4 * μ₁ ^ 2) := by positivity
    have hpos2 : (0 : ℝ) ≤ 10 / (4 * μ₁ ^ 3) := by positivity
    linarith
  set e₁ := Real.softThreshold (10 / μ₂) (1 - l₁ - 0 / μ₂)
  have he₁_eq : e₁ = 0 := by
    dsimp [e₁]; rw [Real.softThreshold_of_abs_le]
    rw [zero_div, sub_zero, hl₁_eq,
      show 1 - (1 - 1 / (4 * μ₁)) = 1 / (4 * μ₁) by ring, abs_of_nonneg (by positivity)]
    dsimp [μ₂]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set y₁ := 0 + μ₁ * (l₁ - h₁)
  have hkH_pos : 0 < kH := by
    have h4 : 1 / (4 * μ₁) ≤ 1 / 4000 :=
      cdiv_le (by norm_num) (by norm_num) (by linarith : 4000 ≤ 4 * μ₁)
    rw [hkH_eq, hl₁_eq]; linarith
  have hy₁_eq : y₁ = -l₁ / h₁ ^ 2 :=
    ceStep_y_eq_neg_div hμ₁_pos hl₁_nn (by simp [kH]) hkH_pos
  have hh₁_low' : 1 + (3 / 4) / μ₁ - 16 / μ₁ ^ 2 ≤ h₁ := by
    linarith [hh₁_low, show (1 + (3 / 4) / μ₁ - 16 / μ₁ ^ 2 : ℝ) =
      1 + (3 / (4 * μ₁) - 16 / μ₁ ^ 2) by ring]
  have hh₁_up' : h₁ ≤ 1 + (3 / 4) / μ₁ + 16 / μ₁ ^ 2 := by
    have h10_16 : (10 / μ₁ ^ 2 : ℝ) ≤ 16 / μ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [hh₁_up, show (1 + (3 / 4) / μ₁ + 16 / μ₁ ^ 2 : ℝ) =
      1 + (3 / (4 * μ₁) + 16 / μ₁ ^ 2) by ring]
  have hy₁_bd := ceStep_y_bounds hμ₁ hy₁_eq (aL := -1 / 4) (bL := 0) (aH := 3 / 4) (bH := 16)
    (by rw [hl₁_eq]; ring_nf; linarith) (by rw [hl₁_eq]; ring_nf; linarith)
    hh₁_low' hh₁_up' (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) ⟨by norm_num, by norm_num⟩
  set z₁ := 0 + μ₂ * (l₁ + e₁ - 1)
  have hz₁_eq : z₁ = -3 / 4 := by
    dsimp [z₁, μ₂]; rw [he₁_eq, hl₁_eq]; field_simp [hμ₁_pos.ne']; ring
  refine ⟨hl₁_eq, hh₁_low, hh₁_up, he₁_eq, ?_, ?_, hz₁_eq⟩
  · have : (0 + 2 * 16 + 80 : ℝ) / μ₁ ^ 2 ≤ 115 / μ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [hy₁_bd.1, show (2 * (3 / 4 : ℝ) - -1 / 4) / μ₁ = 7 / (4 * μ₁) by ring]
  · have : (0 + 2 * 16 + 80 : ℝ) / μ₁ ^ 2 ≤ 115 / μ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [hy₁_bd.2, show (2 * (3 / 4 : ℝ) - -1 / 4) / μ₁ = 7 / (4 * μ₁) by ring]

private lemma ceStep_invariant_succ {μ₁ : ℝ} (hμ₁ : 1000 ≤ μ₁) {l h e y z : ℝ}
    (_hl : |l - 1| ≤ 1 / μ₁) (hh : |h - 1| ≤ 9 / (10 * μ₁)) (he : e = 0)
    (hy : |y + 1| ≤ 4 / μ₁) (hz : |z| ≤ 1) :
    let (l', h', e', y', z') := ceStep μ₁ (l, h, e, y, z)
    |l' - 1| ≤ 1 / μ₁ ∧ |h' - 1| ≤ 9 / (10 * μ₁) ∧ e' = 0 ∧ |y' + 1| ≤ 4 / μ₁ ∧ |z'| ≤ 1 := by
  dsimp only [ceStep]
  have hμ₁_pos : 0 < μ₁ := by linarith
  have h9m : 9 / (10 * μ₁) ≤ 9 / 10000 := cdiv_le (by norm_num) (by norm_num) (by linarith)
  have hh_abs := abs_le.mp hh; have hh_pos : 99 / 100 ≤ h := by linarith
  have hy_abs := abs_le.mp hy; have hz_abs := abs_le.mp hz
  set μ₂ := 3 * μ₁; set aL := (μ₁ * h + μ₂ * (1 - e) - y - z) / (μ₁ + μ₂)
  set τL := ((μ₁ + μ₂) * |h|)⁻¹; set l' := Real.softThreshold τL aL
  have hτL_eq : τL = 1 / (4 * μ₁ * h) := by
    dsimp [τL, μ₂]; rw [abs_of_pos (by linarith : 0 < h), one_div]; ring
  have haL_sub : aL - τL - 1 = (μ₁ * (h - 1) - (y + 1) - z + (1 - h⁻¹)) / (4 * μ₁) := by
    rw [hτL_eq]; dsimp [aL, μ₂]; rw [he]; field_simp [hμ₁_pos.ne', show h ≠ 0 by linarith]; ring
  have h_inv_bd : |1 - h⁻¹| ≤ 1 / μ₁ := by
    rw [show 1 - h⁻¹ = (h - 1) / h by field_simp [show h ≠ 0 by linarith], abs_div,
      abs_of_pos (by linarith : 0 < h), div_le_iff₀ (by linarith : 0 < h)]
    have h1 : 9 / (10 * μ₁) ≤ (99 / 100) * (1 / μ₁) := by
      rw [show (99 / 100 : ℝ) * (1 / μ₁) = (99 / 10) / (10 * μ₁) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (99 / 100) * (1 / μ₁) ≤ h * (1 / μ₁) :=
      mul_le_mul_of_nonneg_right hh_pos (by positivity)
    linarith
  have hnum_bd : |μ₁ * (h - 1) - (y + 1) - z + (1 - h⁻¹)| ≤ 5 / 2 := by
    have hm1 : |μ₁ * (h - 1)| ≤ 9 / 10 := by
      rw [abs_mul, abs_of_pos hμ₁_pos]
      exact (mul_le_mul_of_nonneg_left hh hμ₁_pos.le).trans
        (le_of_eq (by field_simp [hμ₁_pos.ne']))
    have hy_sm : |y + 1| ≤ 4 / 1000 := hy.trans (cdiv_le (by norm_num) (by norm_num) hμ₁)
    have hi_sm : |1 - h⁻¹| ≤ 1 / 1000 :=
      h_inv_bd.trans (cdiv_le (by norm_num) (by norm_num) hμ₁)
    have t1 := abs_add_le (μ₁ * (h - 1) - (y + 1) - z) (1 - h⁻¹)
    have t2 := abs_sub (μ₁ * (h - 1) - (y + 1)) z
    have t3 := abs_sub (μ₁ * (h - 1)) (y + 1)
    linarith
  have hl'_ge_tau : τL ≤ aL := by
    have hdiv := div_le_div_of_nonneg_right (abs_le.mp hnum_bd).1 (by positivity : 0 ≤ 4 * μ₁)
    have h5 : -(1 / 2 : ℝ) ≤ -(5 / 2) / (4 * μ₁) := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hl'_eq : l' = aL - τL := by
    dsimp [l']; exact Real.softThreshold_of_ge (by dsimp [τL]; positivity) hl'_ge_tau
  have hl'_sub : |l' - 1| ≤ 3 / (4 * μ₁) := by
    rw [hl'_eq, haL_sub, abs_div, abs_of_pos (by positivity : 0 < 4 * μ₁)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hl'_bd : |l' - 1| ≤ 1 / μ₁ :=
    hl'_sub.trans ((div_le_div_iff₀ (by positivity) hμ₁_pos).mpr (by linarith))
  have hl'_abs := abs_le.mp hl'_sub
  set kH := l' + y / μ₁
  have hkH_sub : kH - 1 = (l' - 1) - 1 / μ₁ + (y + 1) / μ₁ := by
    dsimp [kH]; field_simp [hμ₁_pos.ne']; ring
  have hkH_bd : |kH - 1| ≤ 2 / μ₁ := by
    rw [hkH_sub]
    have hy_div : |(y + 1) / μ₁| ≤ 1 / (4 * μ₁) := by
      have hy_sm : |y + 1| ≤ 4 / 1000 := hy.trans (cdiv_le (by norm_num) (by norm_num) hμ₁)
      calc |(y + 1) / μ₁| = |y + 1| / μ₁ := by rw [abs_div, abs_of_pos hμ₁_pos]
        _ ≤ (1 / 4) / μ₁ := div_le_div_of_nonneg_right (by linarith) hμ₁_pos.le
        _ = 1 / (4 * μ₁) := by ring
    have h2 := abs_sub (l' - 1) (1 / μ₁)
    have h1 := abs_add_le ((l' - 1) - 1 / μ₁) ((y + 1) / μ₁)
    rw [abs_of_pos (by positivity : 0 < 1 / μ₁)] at h2
    linarith [show 3 / (4 * μ₁) + 1 / μ₁ + 1 / (4 * μ₁) = 2 / μ₁ by ring]
  have hkH_abs := abs_le.mp hkH_bd
  set s := cardanoScale (|l'| / (μ₁ * |kH| ^ 3))
  have h34_le : 3 / (4 * μ₁) ≤ 2 / μ₁ := by
    rw [div_le_div_iff₀ (by positivity) hμ₁_pos]; linarith
  have hs := cardanoScale_inv_cube_bounds (l := l') (kH := kH) hμ₁
    (by linarith) (by linarith) (by linarith) (by linarith)
  set h' := s * kH
  have hh'_sub : h' - 1 = (l' - 1) + (y + 1) / μ₁ + ((s - 1) * kH - 1 / μ₁) := by
    calc s * kH - 1 = (kH - 1) + (s - 1) * kH := by ring
      _ = (l' - 1 - 1 / μ₁ + (y + 1) / μ₁) + (s - 1) * kH := by rw [hkH_sub]
      _ = (l' - 1) + (y + 1) / μ₁ + ((s - 1) * kH - 1 / μ₁) := by ring
  have h2m : 2 / μ₁ ≤ 2 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
  have hkH_nn : 0 ≤ kH := by linarith
  have h12m_nn : 0 ≤ 1 - 2 / μ₁ := by linarith
  have hsk_err : |(s - 1) * kH - 1 / μ₁| ≤ 20 / μ₁ ^ 2 := by
    have h15 : 15 / μ₁ ^ 2 ≤ 1 / μ₁ := by
      rw [show 15 / μ₁ ^ 2 = (15 / μ₁) / μ₁ by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) hμ₁_pos.le
    have hlow : 1 / μ₁ - 20 / μ₁ ^ 2 ≤ (s - 1) * kH := by
      have hk_low : 1 - 2 / μ₁ ≤ kH := by linarith [hkH_abs.1]
      have h1 := mul_le_mul hs.1 hk_low h12m_nn (by linarith)
      have h17 : 17 / μ₁ ^ 2 ≤ 20 / μ₁ ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith [show (1 / μ₁ - 15 / μ₁ ^ 2) * (1 - 2 / μ₁) =
        1 / μ₁ - 17 / μ₁ ^ 2 + 30 / μ₁ ^ 3 by ring,
        show (0 : ℝ) ≤ 30 / μ₁ ^ 3 by positivity]
    have hup : (s - 1) * kH ≤ 1 / μ₁ + 20 / μ₁ ^ 2 := by
      have hk_up : kH ≤ 1 + 2 / μ₁ := by linarith [hkH_abs.2]
      have h1 := mul_le_mul hs.2 hk_up hkH_nn (by positivity)
      have hrem : 20 / μ₁ ^ 3 ≤ 8 / μ₁ ^ 2 := by
        rw [show 20 / μ₁ ^ 3 = (20 / μ₁) / μ₁ ^ 2 by ring]
        exact div_le_div_of_nonneg_right
          ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
      have hid1 : (1 / μ₁ + 10 / μ₁ ^ 2) * (1 + 2 / μ₁) =
          1 / μ₁ + 12 / μ₁ ^ 2 + 20 / μ₁ ^ 3 := by ring
      have hid2 : (1 / μ₁ + 12 / μ₁ ^ 2 + 8 / μ₁ ^ 2 : ℝ) = 1 / μ₁ + 20 / μ₁ ^ 2 := by ring
      linarith
    rw [abs_le]; constructor <;> linarith
  have hh'_bd : |h' - 1| ≤ 9 / (10 * μ₁) := by
    rw [hh'_sub]
    have hy_div : |(y + 1) / μ₁| ≤ 4 / μ₁ ^ 2 := by
      calc |(y + 1) / μ₁| = |y + 1| / μ₁ := by rw [abs_div, abs_of_pos hμ₁_pos]
        _ ≤ (4 / μ₁) / μ₁ := div_le_div_of_nonneg_right hy hμ₁_pos.le
        _ = 4 / μ₁ ^ 2 := by ring
    have h24 : 24 / μ₁ ^ 2 ≤ 1 / (10 * μ₁) := by
      rw [show 24 / μ₁ ^ 2 = (240 / μ₁) / (10 * μ₁) by ring]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
    have htri : |(l' - 1) + (y + 1) / μ₁ + ((s - 1) * kH - 1 / μ₁)| ≤
        |l' - 1| + |(y + 1) / μ₁| + |(s - 1) * kH - 1 / μ₁| :=
      (abs_add_le ((l' - 1) + (y + 1) / μ₁) ((s - 1) * kH - 1 / μ₁)).trans
        (add_le_add_left (abs_add_le (l' - 1) ((y + 1) / μ₁)) |(s - 1) * kH - 1 / μ₁|)
    have h24_id : (4 / μ₁ ^ 2 + 20 / μ₁ ^ 2 : ℝ) = 24 / μ₁ ^ 2 := by ring
    have hsum : 3 / (4 * μ₁) + 1 / (10 * μ₁) ≤ 9 / (10 * μ₁) := by
      rw [show 3 / (4 * μ₁) + 1 / (10 * μ₁) = (17 / 2) / (10 * μ₁) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [abs_le.mp hsk_err]
  set e' := Real.softThreshold (10 / μ₂) (1 - l' - z / μ₂)
  have he'_eq : e' = 0 := by
    dsimp [e']; rw [Real.softThreshold_of_abs_le]
    have h1 : |1 - l' - z / μ₂| ≤ |l' - 1| + |z / μ₂| := by
      have := abs_sub (1 - l') (z / μ₂); rw [abs_sub_comm (1 : ℝ) l'] at this; linarith
    have hμ₂_pos : 0 < μ₂ := by dsimp [μ₂]; positivity
    have hz_div : |z / μ₂| ≤ 1 / (3 * μ₁) := by
      rw [abs_div, abs_of_pos hμ₂_pos]
      exact div_le_div_of_nonneg_right hz hμ₂_pos.le
    have hsum : 3 / (4 * μ₁) + 1 / (3 * μ₁) ≤ 10 / (3 * μ₁) := by
      rw [show 3 / (4 * μ₁) + 1 / (3 * μ₁) = (13 / 4) / (3 * μ₁) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    dsimp [μ₂]; linarith
  set y' := y + μ₁ * (l' - h')
  have h34_le_14 : 3 / (4 * μ₁) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hy'_eq : y' = -l' / h' ^ 2 :=
    ceStep_y_eq_neg_div hμ₁_pos (by linarith) rfl (by linarith)
  have hy'_bd : |y' + 1| ≤ 4 / μ₁ := by
    have hh'_abs := abs_le.mp hh'_bd
    have hh'_low : 999 / 1000 ≤ h' := by
      have h9d := cdiv_le (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) < 10000)
        (by linarith : (10000 : ℝ) ≤ 10 * μ₁)
      linarith [hh'_abs.1]
    have hh'2_low : 99 / 100 ≤ h' ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num) hh'_low 2
      linarith
    have hnum : |h' ^ 2 - l'| ≤ 3 / μ₁ := by
      have hp : |(h' - 1) * (h' + 1)| ≤ 2 * (9 / (10 * μ₁)) + 1 / (10 * μ₁) := by
        rw [abs_mul]
        have hp1 : |h' + 1| ≤ 21 / 10 := by rw [abs_le]; constructor <;> linarith
        have hmul := mul_le_mul hh'_bd hp1 (abs_nonneg _) (by positivity)
        have hbd : (9 / (10 * μ₁)) * (21 / 10) ≤ 2 * (9 / (10 * μ₁)) + 1 / (10 * μ₁) := by
          rw [show (9 / (10 * μ₁)) * (21 / 10) = (189 / 10) / (10 * μ₁) by ring,
            show 2 * (9 / (10 * μ₁)) + 1 / (10 * μ₁) = 19 / (10 * μ₁) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      rw [show h' ^ 2 - l' = (h' - 1) * (h' + 1) - (l' - 1) by ring]
      have := abs_sub ((h' - 1) * (h' + 1)) (l' - 1)
      have hsum : 2 * (9 / (10 * μ₁)) + 1 / (10 * μ₁) + 3 / (4 * μ₁) ≤ 3 / μ₁ := by
        rw [show 2 * (9 / (10 * μ₁)) + 1 / (10 * μ₁) + 3 / (4 * μ₁) = (53 / 20) / μ₁ by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hμ₁_pos.le
      linarith
    rw [show y' + 1 =
      (h' ^ 2 - l') / h' ^ 2 by rw [hy'_eq]; field_simp [show h' ≠ 0 by linarith]; ring,
      abs_div, abs_of_pos (by positivity : 0 < h' ^ 2), div_le_div_iff₀ (by positivity) hμ₁_pos]
    have hmul : |h' ^ 2 - l'| * μ₁ ≤ 3 := (le_div_iff₀ hμ₁_pos).mp hnum
    linarith
  set z' := z + μ₂ * (l' + e' - 1)
  have hz'_eq : z' = (1 / 4) * z + (3 / 4) * (μ₁ * (h - 1) - (y + 1) + (1 - h⁻¹)) := by
    dsimp [z', μ₂]; rw [he'_eq, hl'_eq, add_zero, haL_sub]; field_simp [hμ₁_pos.ne']; ring
  have hz'_bd : |z'| ≤ 1 := by
    rw [hz'_eq]
    have hm1 : |μ₁ * (h - 1)| ≤ 9 / 10 := by
      rw [abs_mul, abs_of_pos hμ₁_pos]
      exact (mul_le_mul_of_nonneg_left hh hμ₁_pos.le).trans
        (le_of_eq (by field_simp [hμ₁_pos.ne']))
    have t1 := abs_add_le ((1 / 4 : ℝ) * z) ((3 / 4) * (μ₁ * (h - 1) - (y + 1) + (1 - h⁻¹)))
    have t2 := abs_add_le (μ₁ * (h - 1) - (y + 1)) (1 - h⁻¹)
    have t3 := abs_sub (μ₁ * (h - 1)) (y + 1)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at t1
    have hy_sm : |y + 1| ≤ 4 / 1000 := hy.trans (cdiv_le (by norm_num) (by norm_num) hμ₁)
    have hi_sm : |1 - h⁻¹| ≤ 1 / 1000 :=
      h_inv_bd.trans (cdiv_le (by norm_num) (by norm_num) hμ₁)
    linarith
  exact ⟨hl'_bd, hh'_bd, he'_eq, hy'_bd, hz'_bd⟩

lemma ceStep_invariant {μ₁ : ℝ} (hμ₁ : 1000 ≤ μ₁) (k : ℕ) (hk : 1 ≤ k) :
    let (l, h, e, y, z) := ceScalarSeq μ₁ k
    |l - 1| ≤ 1 / μ₁ ∧ |h - 1| ≤ 9 / (10 * μ₁) ∧ e = 0 ∧ |y + 1| ≤ 4 / μ₁ ∧ |z| ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    have hs0 := ceStep_step0 hμ₁
    change let (l, h, e, y, z) := ceScalarSeq μ₁ 1;
      |l - 1| ≤ 1 / μ₁ ∧ |h - 1| ≤ 9 / (10 * μ₁) ∧ e = 0 ∧ |y + 1| ≤ 4 / μ₁ ∧ |z| ≤ 1
    rcases h_eq : ceScalarSeq μ₁ 1 with ⟨l₁, h₁, e₁, y₁, z₁⟩
    rw [h_eq] at hs0
    rcases hs0 with ⟨hl₁, hh₁_l, hh₁_u, he₁, hy₁_l, hy₁_u, hz₁⟩
    have hμ₁_pos : 0 < μ₁ := by linarith
    refine ⟨?_, ?_, he₁, ?_, ?_⟩
    · rw [hl₁, show 1 - 1 / (4 * μ₁) - 1 =
        -(1 / (4 * μ₁)) by ring, abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) hμ₁_pos (by linarith)
    · rw [abs_le]
      have h10_16 : (10 / μ₁ ^ 2 : ℝ) ≤ 16 / μ₁ ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h16 : 16 / μ₁ ^ 2 ≤ 1 / (10 * μ₁) := by
        rw [show 16 / μ₁ ^ 2 = (160 / μ₁) / (10 * μ₁) by ring]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) (by positivity)
      have h34 : 3 / (4 * μ₁) + 1 / (10 * μ₁) ≤ 9 / (10 * μ₁) := by
        rw [show 3 / (4 * μ₁) + 1 / (10 * μ₁) = (17 / 2) / (10 * μ₁) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hpos1 : (0 : ℝ) ≤ 3 / (4 * μ₁) := by positivity
      have hpos2 : (0 : ℝ) ≤ 1 / (10 * μ₁) := by positivity
      constructor <;> linarith
    · rw [abs_le]
      have h115 : 115 / μ₁ ^ 2 ≤ 2 / μ₁ := by
        rw [show 115 / μ₁ ^ 2 = (115 / μ₁) / μ₁ by ring]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hμ₁_pos).mpr (by linarith)) hμ₁_pos.le
      have h74 : 7 / (4 * μ₁) ≤ 2 / μ₁ :=
        (div_le_div_iff₀ (by positivity) hμ₁_pos).mpr (by linarith)
      have hpos74 : (0 : ℝ) ≤ 7 / (4 * μ₁) := by positivity
      have hpos3 : (0 : ℝ) ≤ 2 / μ₁ := by positivity
      have h4_id : (2 / μ₁ + 2 / μ₁ : ℝ) = 4 / μ₁ := by ring
      constructor <;> linarith
    · rw [hz₁, abs_le]; constructor <;> norm_num
  | succ m ih =>
    change let (l', h', e', y', z') := ceStep μ₁ (ceScalarSeq μ₁ (m + 1));
      |l' - 1| ≤ 1 / μ₁ ∧ |h' - 1| ≤ 9 / (10 * μ₁) ∧ e' = 0 ∧ |y' + 1| ≤ 4 / μ₁ ∧ |z'| ≤ 1
    rcases h_eq : ceScalarSeq μ₁ (m + 1) with ⟨l, h, e, y, z⟩
    rw [h_eq] at ih
    rcases ih with ⟨hl, hh, he, hy, hz⟩
    exact ceStep_invariant_succ hμ₁ hl hh he hy hz

lemma ceStateSeq_isTNFADMMSeq {μ₁ : ℝ} (hμ₁ : 1000 ≤ μ₁) :
    IsTNFADMMSeq (scalarTensor 1) 10 μ₁ (3 * μ₁) (ceStateSeq μ₁) := by
  rw [isTNFADMMSeq_def]; intro k
  have hinv_k : ∀ j : ℕ, let (l, h, e, y, z) := ceScalarSeq μ₁ j
      h ≠ 0 ∧ Real.softThreshold (((μ₁ + 3 * μ₁) * |h|)⁻¹)
        ((μ₁ * h + 3 * μ₁ * (1 - e) - y - z) / (μ₁ + 3 * μ₁)) + y / μ₁ ≠ 0 := by
    intro j; rcases j with _ | j
    · simp only [ceScalarSeq]; refine ⟨one_ne_zero, ?_⟩
      have hμ₁_pos : 0 < μ₁ := by linarith
      rw [abs_one, mul_one, sub_zero, sub_zero, sub_zero, zero_div, add_zero,
        show (μ₁ * 1 + 3 * μ₁ * 1) / (μ₁ + 3 * μ₁) = 1 by field_simp [hμ₁_pos.ne']]
      have h1le : (μ₁ + 3 * μ₁)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
      rw [Real.softThreshold_of_ge (by positivity) h1le]
      have : (μ₁ + 3 * μ₁)⁻¹ ≤ 1 / 4000 := by
        rw [one_div, inv_le_inv₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have hk_inv := ceStep_invariant hμ₁ (j + 1) (Nat.succ_pos j)
      rcases h_eq : ceScalarSeq μ₁ (j + 1) with ⟨l, h, e, y, z⟩
      rw [h_eq] at hk_inv
      rcases hk_inv with ⟨_, hh, he, hy, hz⟩
      have hμ₁_pos : 0 < μ₁ := by linarith
      have hh_abs := abs_le.mp hh; have hy_abs := abs_le.mp hy; have hz_abs := abs_le.mp hz
      have h9m : 9 / (10 * μ₁) ≤ 9 / 10000 := cdiv_le (by norm_num) (by norm_num) (by linarith)
      have h4m : 4 / μ₁ ≤ 4 / 1000 := cdiv_le (by norm_num) (by norm_num) hμ₁
      have hh_pos : 99 / 100 ≤ h := by linarith
      refine ⟨by linarith, ?_⟩
      have haL_ge : 1 / 2 ≤ (μ₁ * h + 3 * μ₁ * (1 - e) - y - z) / (μ₁ + 3 * μ₁) := by
        rw [he, le_div_iff₀ (by linarith)]; nlinarith
      have hτ_le : ((μ₁ + 3 * μ₁) * |h|)⁻¹ ≤ 1 / 4 := by
        rw [abs_of_pos (by linarith : 0 < h), one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        nlinarith
      have hτa : ((μ₁ + 3 * μ₁) * |h|)⁻¹ ≤
          (μ₁ * h + 3 * μ₁ * (1 - e) - y - z) / (μ₁ + 3 * μ₁) := by linarith
      rw [Real.softThreshold_of_ge (by positivity) hτa]
      have hy_div : -2 / μ₁ ≤ y / μ₁ := by
        rw [le_div_iff₀ hμ₁_pos, show (-2 / μ₁) * μ₁ = -2 by field_simp [hμ₁_pos.ne']]
        linarith
      have h2m : -(2 / 1000 : ℝ) ≤ -2 / μ₁ := by
        have h := cdiv_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hμ₁
        linarith [show -2 / μ₁ = -(2 / μ₁) by ring]
      linarith
  rcases h_eq : ceScalarSeq μ₁ k with ⟨l, h, e, y, z⟩
  have hk_step := hinv_k k
  rw [h_eq] at hk_step
  dsimp only at hk_step
  have hce := ceStep_is_admm_step (by linarith : 0 < μ₁) (l := l) hk_step.1 hk_step.2
  have hCk : ceStateSeq μ₁ k =
      mkTNFStateVec (scalarVec l) (scalarVec h) (scalarVec e) (scalarVec y) (scalarVec z) := by
    simp [ceStateSeq, h_eq]
  rcases h_eq2 : ceStep μ₁ (l, h, e, y, z) with ⟨l', h', e', y', z'⟩
  have hCk1 : ceStateSeq μ₁ (k + 1) =
      mkTNFStateVec (scalarVec l') (scalarVec h') (scalarVec e') (scalarVec y')
        (scalarVec z') := by
    simp [ceStateSeq, ceScalarSeq, h_eq, h_eq2]
  rw [hCk, hCk1]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
  rw [h_eq2] at hce
  exact hce

lemma ceStateSeq_A1_A2 {μ₁ : ℝ} (hμ₁ : 1000 ≤ μ₁) :
    (∀ k : ℕ, tensorNuclearNorm (ofVec (ceStateSeq μ₁ k 0)) ≤ 1 + 1 / μ₁) ∧
    (∀ k : ℕ, 1 - 1 / μ₁ ≤ ‖ceStateSeq μ₁ k 1‖) := by
  have hμ₁_pos : 0 < μ₁ := by linarith
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases k with _ | k
    · simp only [ceStateSeq, ceScalarSeq, mkTNFStateVec_0, tensorNuclearNorm_scalar, abs_one]
      linarith [show 0 ≤ 1 / μ₁ by positivity]
    · have hinv := ceStep_invariant hμ₁ (k + 1) (Nat.succ_pos k)
      rcases h_eq : ceScalarSeq μ₁ (k + 1) with ⟨l, h, e, y, z⟩
      rw [h_eq] at hinv; dsimp only [ceStateSeq]; rw [h_eq, mkTNFStateVec_0,
        tensorNuclearNorm_scalar]
      have h1 : |l| ≤ |l - 1| + 1 := by simpa using abs_add_le (l - 1) 1
      linarith [hinv.1]
  · rcases k with _ | k
    · simp only [ceStateSeq, ceScalarSeq, mkTNFStateVec_1, norm_scalarVec, abs_one]
      linarith [show 0 ≤ 1 / μ₁ by positivity]
    · have hinv := ceStep_invariant hμ₁ (k + 1) (Nat.succ_pos k)
      rcases h_eq : ceScalarSeq μ₁ (k + 1) with ⟨l, h, e, y, z⟩
      rw [h_eq] at hinv; dsimp only [ceStateSeq]; rw [h_eq, mkTNFStateVec_1, norm_scalarVec]
      have h9m : 9 / (10 * μ₁) ≤ 9 / 10000 := cdiv_le (by norm_num) (by norm_num) (by linarith)
      have hh_nn : 0 ≤ h := by linarith [(abs_le.mp hinv.2.1).1]
      rw [abs_of_nonneg hh_nn]
      have : 9 / (10 * μ₁) ≤ 1 / μ₁ := by rw [div_le_div_iff₀ (by positivity) hμ₁_pos]; nlinarith
      linarith [(abs_le.mp hinv.2.1).1]

end Papers.arxiv_2505_04063
