module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17308.IncompleteBetaBounds
public import Papers.arxiv_2503_17308.SphericalSector

/-!
# Section 3: Quantum Version Space Perceptron

Formalization of Lemma 1, the refutation of the margin-strip equivalence, Theorem 1, Monte Carlo
sampling complexity, and the Figure 1 hard-dataset margin bound from Section 3 (`main.tex:97-183`)
of *On Quantum Perceptron Learning via Quantum Search* (`arXiv:2503.17308`).

## Main results

* `Papers.arxiv_2503_17308.lemma_1`: sufficient angular-cone condition for version-space
  membership (`main.tex:105-117`).
* `Papers.arxiv_2503_17308.margin_point_inner_lt_two_mul_gamma` and
  `Papers.arxiv_2503_17308.exists_notMem_versionSpace_of_margin_strip`: refutation of the
  margin-strip equivalence claimed in Kapoor et al. [Theorem 2] (`main.tex:100-104`).
* `Papers.arxiv_2503_17308.theorem_1`, `Papers.arxiv_2503_17308.theorem_1_isBigO_fixed_dim`,
  and `Papers.arxiv_2503_17308.theorem_1_isBigO_joint_dim`: Theorem 1 (`main.tex:154-169`).
* `Papers.arxiv_2503_17308.monte_carlo_failure_le`: Monte Carlo sample complexity bound
  (`main.tex:171-175`).
* `Papers.arxiv_2503_17308.mohriHardDataset`,
  `Papers.arxiv_2503_17308.mohriHardDataset_separable`, and
  `Papers.arxiv_2503_17308.mohriHardDataset_margin_le`: Figure 1 hard dataset and exponential
  margin bound $\gamma \le \sqrt{1 / 2^{D-1}}$ (`main.tex:182`).
-/

public section

namespace Papers.arxiv_2503_17308

open scoped RealInnerProductSpace
open Asymptotics Filter MeasureTheory ProbabilityTheory Topology

/-! ### Lemma 1 (`main.tex:105-117`) -/

/-- **Lemma 1** (`main.tex:105-117`): if `u` separates dataset `ds` with
geometric margin `γ`, then every vector `w` with angular distance `∡(w, u) < arcsin γ` lies in
the version space `versionSpace ds`. -/
theorem lemma_1 {D N : ℕ} {ds : PerceptronDataset D N} {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hsep : IsMarginSeparator ds u γ) :
    angularCone u γ ⊆ versionSpace ds := by
  intro w hw
  rw [mem_versionSpace_iff]
  intro i
  have hN : 0 < N := Fin.pos i
  have hγ1 : γ ≤ 1 := hsep.le_one hN
  have hγ0 : 0 < γ := hsep.margin_pos
  have hw0 : w ≠ 0 := ne_zero_of_mem_angularCone hw
  have hu0 : u ≠ 0 := hsep.ne_zero
  have hw_lt : InnerProductGeometry.angle w u < Real.arcsin γ := mem_angularCone_iff.mp hw
  have hangle_ui :
      InnerProductGeometry.angle u (ds.y i • ds.x i) ≤ Real.pi / 2 - Real.arcsin γ := by
    have hmem1 : InnerProductGeometry.angle u (ds.y i • ds.x i) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hmem2 : Real.pi / 2 - Real.arcsin γ ∈ Set.Icc 0 Real.pi := by
      constructor
      · linarith [Real.arcsin_le_pi_div_two γ]
      · linarith [Real.arcsin_nonneg.mpr hγ0.le, Real.pi_pos]
    rw [← Real.strictAntiOn_cos.le_iff_ge hmem2 hmem1, Real.cos_pi_div_two_sub,
      Real.sin_arcsin (by linarith) hγ1, InnerProductGeometry.cos_angle, hsep.norm_eq_one,
      ds.norm_label_smul_x i, mul_one, div_one, real_inner_smul_right]
    exact hsep.margin_le i
  have htri : InnerProductGeometry.angle w (ds.y i • ds.x i) < Real.pi / 2 := by
    calc InnerProductGeometry.angle w (ds.y i • ds.x i)
        ≤ InnerProductGeometry.angle w u + InnerProductGeometry.angle u (ds.y i • ds.x i) :=
          angle_le_angle_add_angle w hu0 (ds.y i • ds.x i)
      _ < Real.arcsin γ + (Real.pi / 2 - Real.arcsin γ) := add_lt_add_of_lt_of_le hw_lt hangle_ui
      _ = Real.pi / 2 := by ring
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle w (ds.y i • ds.x i)) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [InnerProductGeometry.angle_nonneg w (ds.y i • ds.x i), Real.pi_pos], htri⟩
  have hprod : 0 < Real.cos (InnerProductGeometry.angle w (ds.y i • ds.x i)) *
      (‖w‖ * ‖ds.y i • ds.x i‖) := by
    rw [ds.norm_label_smul_x i, mul_one]
    exact mul_pos hcos_pos (norm_pos_iff.mpr hw0)
  rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, real_inner_smul_right] at hprod
  exact hprod

/-- Corollary of Lemma 1 inside the unit ball: `hypersphericalSector u γ ⊆ boundedVersionSpace ds`.
-/
theorem hypersphericalSector_subset_boundedVersionSpace {D N : ℕ} {ds : PerceptronDataset D N}
    {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ} (hsep : IsMarginSeparator ds u γ) :
    hypersphericalSector u γ ⊆ boundedVersionSpace ds := by
  rw [hypersphericalSector_eq, boundedVersionSpace_eq]
  exact Set.inter_subset_inter_left _ (lemma_1 hsep)

/-! ### Critique of the margin-strip equivalence (`main.tex:100-104`) -/

/-- Upper bound on the margin-point inner product (`main.tex:100`): for a unit vector `w` within
angle `< arcsin γ` of a unit separator `u` attaining `y_k * ⟪u, x_k⟫ = γ`, we have
`0 < y_k * ⟪w, x_k⟫ < 2 * γ` for all `0 < γ < 1`, and additionally
`y_k * ⟪w, x_k⟫ < cos(π / 2 - 2 * arcsin γ) ≤ 2 * γ` whenever `γ ≤ 1 / √2`
(i.e. `2 * arcsin γ ≤ π / 2`). -/
theorem margin_point_inner_lt_two_mul_gamma {D : ℕ} {u w xk : EuclideanSpace ℝ (Fin D)}
    {yk γ : ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hxk : ‖xk‖ = 1) (hyk : yk = 1 ∨ yk = -1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hmargin : yk * ⟪u, xk⟫ = γ) (hcone : w ∈ angularCone u γ) :
    0 < yk * ⟪w, xk⟫ ∧ yk * ⟪w, xk⟫ < 2 * γ ∧
      (γ ≤ (Real.sqrt 2)⁻¹ →
        yk * ⟪w, xk⟫ < Real.cos (Real.pi / 2 - 2 * Real.arcsin γ) ∧
          Real.cos (Real.pi / 2 - 2 * Real.arcsin γ) ≤ 2 * γ) := by
  have hyk_abs : |yk| = 1 := by rcases hyk with rfl | rfl <;> simp
  have hv_norm : ‖yk • xk‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hyk_abs, hxk, mul_one]
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hcone_lt : InnerProductGeometry.angle w u < Real.arcsin γ := mem_angularCone_iff.mp hcone
  have hcos_uv : Real.cos (InnerProductGeometry.angle u (yk • xk)) = γ := by
    rw [InnerProductGeometry.cos_angle, hu, hv_norm, mul_one, div_one, real_inner_smul_right]
    exact hmargin
  have hangle_uv : InnerProductGeometry.angle u (yk • xk) = Real.pi / 2 - Real.arcsin γ := by
    have hmem1 : InnerProductGeometry.angle u (yk • xk) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hmem2 : Real.pi / 2 - Real.arcsin γ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.arcsin_le_pi_div_two γ],
        by linarith [Real.arcsin_nonneg.mpr hγ0.le, Real.pi_pos]⟩
    refine Real.strictAntiOn_cos.injOn hmem1 hmem2 ?_
    rw [hcos_uv, Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) hγ1.le]
  have hangle_lt : InnerProductGeometry.angle w (yk • xk) < Real.pi / 2 := by
    calc InnerProductGeometry.angle w (yk • xk)
        ≤ InnerProductGeometry.angle w u + InnerProductGeometry.angle u (yk • xk) :=
          angle_le_angle_add_angle w hu0 (yk • xk)
      _ < Real.arcsin γ + (Real.pi / 2 - Real.arcsin γ) := by rw [hangle_uv]; linarith
      _ = Real.pi / 2 := by ring
  have hpos : 0 < yk * ⟪w, xk⟫ := by
    have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle w (yk • xk)) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [InnerProductGeometry.angle_nonneg w (yk • xk), Real.pi_pos], hangle_lt⟩
    rw [← real_inner_smul_right, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hw, hv_norm,
      mul_one, mul_one]
    exact hcos_pos
  have hangle_gt : Real.pi / 2 - 2 * Real.arcsin γ < InnerProductGeometry.angle w (yk • xk) := by
    have htri := angle_le_angle_add_angle u hw0 (yk • xk)
    rw [InnerProductGeometry.angle_comm u w, hangle_uv] at htri
    linarith
  have hle_two : Real.cos (Real.pi / 2 - 2 * Real.arcsin γ) ≤ 2 * γ := by
    rw [Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.sin_arcsin (by linarith) hγ1.le,
      Real.cos_arcsin]
    have hsqrt : Real.sqrt (1 - γ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    nlinarith
  have hsmall : γ ≤ (Real.sqrt 2)⁻¹ →
      yk * ⟪w, xk⟫ < Real.cos (Real.pi / 2 - 2 * Real.arcsin γ) ∧
        Real.cos (Real.pi / 2 - 2 * Real.arcsin γ) ≤ 2 * γ := by
    intro hγ_small
    have harcsin_le : Real.arcsin γ ≤ Real.pi / 4 := by
      have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
        rw [Real.sin_pi_div_four]
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← hsin] at hγ_small
      calc Real.arcsin γ ≤ Real.arcsin (Real.sin (Real.pi / 4)) := Real.arcsin_le_arcsin hγ_small
        _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨?_, hle_two⟩
    rw [← real_inner_smul_right, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hw, hv_norm,
      mul_one, mul_one]
    exact Real.strictAntiOn_cos
      ⟨by linarith, by linarith [Real.arcsin_nonneg.mpr hγ0.le, Real.pi_pos]⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      hangle_gt
  have hlt_two : yk * ⟪w, xk⟫ < 2 * γ := by
    by_cases hγ_small : γ ≤ (Real.sqrt 2)⁻¹
    · exact (hsmall hγ_small).1.trans_le hle_two
    · push Not at hγ_small
      have hle_one : yk * ⟪w, xk⟫ ≤ 1 := by
        calc yk * ⟪w, xk⟫ = ⟪w, yk • xk⟫ := (real_inner_smul_right _ _ _).symm
          _ ≤ |⟪w, yk • xk⟫| := le_abs_self _
          _ ≤ ‖w‖ * ‖yk • xk‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hw, hv_norm, mul_one]
      have hhalf_lt : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
          Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
  exact ⟨hpos, hlt_two, hsmall⟩

/-- Refutation of the margin-strip equivalence (`main.tex:100-104`): for every dimension `D ≥ 2`
and margin `0 < γ < 1`, there exists a normalized dataset `ds` with unit separator `u` attaining
margin `γ` on point `0` and a unit vector `w` satisfying `0 < y_0 * ⟪w, x_0⟫ < 2 * γ` that is
**not** in `versionSpace ds`. -/
theorem exists_notMem_versionSpace_of_margin_strip {D : ℕ} (hD : 2 ≤ D) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (ds : PerceptronDataset D 2) (u w : EuclideanSpace ℝ (Fin D)),
      IsMarginSeparator ds u γ ∧
      ds.y 0 * ⟪u, ds.x 0⟫ = γ ∧
      ‖w‖ = 1 ∧
      0 < ds.y 0 * ⟪w, ds.x 0⟫ ∧
      ds.y 0 * ⟪w, ds.x 0⟫ < 2 * γ ∧
      w ∉ versionSpace ds := by
  let i0 : Fin D := ⟨0, by omega⟩
  let i1 : Fin D := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
  let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he00 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
  have he11 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have he01 : ⟪e0, e1⟫ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left, hi01.symm]
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
  set s := Real.sqrt (1 - γ ^ 2) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt (by nlinarith)
  let x0 : EuclideanSpace ℝ (Fin D) := γ • e0 + s • e1
  let x1 : EuclideanSpace ℝ (Fin D) := γ • e0 - s • e1
  have hx0_norm : ‖x0‖ = 1 := by
    have hsq : ‖x0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x0, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he11, he01, he10]
      nlinarith [hs_sq]
    nlinarith [norm_nonneg x0]
  have hx1_norm : ‖x1‖ = 1 := by
    have hsq : ‖x1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x1, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        he00, he11, he01, he10]
      nlinarith [hs_sq]
    nlinarith [norm_nonneg x1]
  let ds : PerceptronDataset D 2 :=
    { x := fun k ↦ if k = 0 then x0 else x1
      y := fun _ ↦ 1
      norm_eq_one := fun k ↦ by fin_cases k <;> simp [hx0_norm, hx1_norm]
      label_mem := fun _ ↦ Or.inl rfl }
  let v : EuclideanSpace ℝ (Fin D) := (-s) • e0 + γ • e1
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he00, he11, he01, he10]
      nlinarith [hs_sq]
    nlinarith [norm_nonneg v]
  have hx00 : ⟪x0, x0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx0_norm, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hx0v : ⟪x0, v⟫ = 0 := by
    simp only [x0, v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he00, he11, he01, he10]
    ring
  have hvx0 : ⟪v, x0⟫ = 0 := by rw [real_inner_comm, hx0v]
  set t := min γ (γ * s)
  have ht_pos : 0 < t := lt_min hγ0 (mul_pos hγ0 hs_pos)
  have ht_le_γ : t ≤ γ := min_le_left _ _
  have ht_le_γs : t ≤ γ * s := min_le_right _ _
  let wRaw : EuclideanSpace ℝ (Fin D) := t • x0 + v
  have hwRaw_sq : ‖wRaw‖ ^ 2 = t ^ 2 + 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [wRaw, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx00, hvv, hx0v, hvx0]
    ring
  have hwRaw_pos : 0 < ‖wRaw‖ := by nlinarith [hwRaw_sq, norm_nonneg wRaw]
  have hwRaw_gt_one : 1 < ‖wRaw‖ := by nlinarith [hwRaw_sq, norm_nonneg wRaw]
  let w : EuclideanSpace ℝ (Fin D) := ‖wRaw‖⁻¹ • wRaw
  have hinner0 : ⟪wRaw, x0⟫ = t := by
    simp only [wRaw, inner_add_left, real_inner_smul_left, hx00, hvx0]
    ring
  refine ⟨ds, e0, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMarginSeparator_iff]
    refine ⟨he0, hγ0, fun k ↦ ?_⟩
    fin_cases k <;>
      simp [ds, x0, x1, inner_add_right, inner_sub_right, real_inner_smul_right, he0, he01]
  · simp [ds, x0, inner_add_right, real_inner_smul_right, he0, he01]
  · simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwRaw_pos),
      inv_mul_cancel₀ hwRaw_pos.ne']
  · simp only [ds, ↓reduceIte, one_mul, w, real_inner_smul_left, hinner0]
    exact mul_pos (inv_pos.mpr hwRaw_pos) ht_pos
  · simp only [ds, ↓reduceIte, one_mul, w, real_inner_smul_left, hinner0]
    have hinv_lt : ‖wRaw‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hwRaw_gt_one
    nlinarith only [hinv_lt, ht_pos, ht_le_γ]
  · intro hmem
    have h1 := mem_versionSpace_iff.mp hmem 1
    have hinner1 : ⟪wRaw, x1⟫ = t * (2 * γ ^ 2 - 1) - 2 * γ * s := by
      simp only [wRaw, x0, x1, v, inner_add_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, he00, he11, he01, he10]
      linear_combination -t * hs_sq
    have h1_neg : ⟪wRaw, x1⟫ < 0 := by
      have hsq_le : 2 * γ ^ 2 - 1 ≤ 1 := by
        have hγsq : γ ^ 2 ≤ 1 := by nlinarith only [hγ0, hγ1]
        linarith only [hγsq]
      have hmul : t * (2 * γ ^ 2 - 1) ≤ t := by
        calc t * (2 * γ ^ 2 - 1) ≤ t * 1 := mul_le_mul_of_nonneg_left hsq_le ht_pos.le
          _ = t := mul_one t
      have hγs_pos : 0 < γ * s := mul_pos hγ0 hs_pos
      linarith only [hinner1, hmul, ht_le_γs, hγs_pos]
    have hpos1 : 0 < ⟪w, x1⟫ := by simpa [ds] using h1
    rw [show ⟪w, x1⟫ = ‖wRaw‖⁻¹ * ⟪wRaw, x1⟫ by simp [w, real_inner_smul_left]] at hpos1
    have := mul_neg_of_pos_of_neg (inv_pos.mpr hwRaw_pos) h1_neg
    linarith

/-! ### Theorem 1 (`main.tex:154-169`) -/

/-- Exact volume-ratio identity in Theorem 1 (`main.tex:159, 167`):
`Pr_{w ~ 𝒩(0, I_D)}[w ∈ 𝒱𝒮] = vol(𝒱𝒮 ∩ B_1) / vol(B_1)`. -/
theorem theorem_1_volume_eq {D N : ℕ} (hD : 1 ≤ D) (ds : PerceptronDataset D N) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) =
      volume.real (boundedVersionSpace ds) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [boundedVersionSpace_eq]
  exact stdGaussian_cone_eq_volume_ratio hD (measurableSet_versionSpace ds)
    (isPositiveCone_versionSpace ds)

/-- Regularized incomplete beta lower bound in Theorem 1 (`main.tex:168`):
`Pr_{w ~ 𝒩(0, I_D)}[w ∈ 𝒱𝒮] ≥ (1 / 2) * I_{γ²}((D - 1)/2, 1/2)`. -/
theorem theorem_1_ge_incompleteBeta {D N : ℕ} (hD : 2 ≤ D) (hN : 0 < N)
    {ds : PerceptronDataset D N} {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hsep : IsMarginSeparator ds u γ) :
    (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((D : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) := by
  have hγ1 : γ ≤ 1 := hsep.le_one hN
  rw [← lemma_2 hD hsep.ne_zero hsep.margin_pos.le hγ1]
  exact measureReal_mono (lemma_1 hsep) (measure_ne_top _ _)

/-- **Theorem 1** (`main.tex:154-169`): for a normalized dataset `ds` in
`ℝ^D` (`D ≥ 2`, `N ≥ 1`) separated with geometric margin `γ > 0`:
1. `Pr_{w ~ 𝒩(0, I_D)}[w ∈ 𝒱𝒮] = vol(𝒱𝒮 ∩ B_1) / vol(B_1)`,
2. Fixed-dimension lower bound (`Eqn. (4)` / `Ω(γ^D)`):
   `γ^(D - 1) / (π * (D - 1)) ≤ Pr[w ∈ 𝒱𝒮]` and `γ^D / (π * (D - 1)) ≤ Pr[w ∈ 𝒱𝒮]`,
3. High-dimensional lower bound (`Eqn. (5)` / `Ω(γ^D / √D)`):
   `γ^(D - 1) / (2 * √π * √(D - 1)) ≤ Pr[w ∈ 𝒱𝒮]` and `γ^D / (2 * √π * √D) ≤ Pr[w ∈ 𝒱𝒮]`. -/
theorem theorem_1 {D N : ℕ} (hD : 2 ≤ D) (hN : 0 < N) {ds : PerceptronDataset D N}
    {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ} (hsep : IsMarginSeparator ds u γ) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) =
        volume.real (boundedVersionSpace ds) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ∧
      γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) ∧
      γ ^ D / (Real.pi * ((D : ℝ) - 1)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) ∧
      γ ^ (D - 1) / (2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) ∧
      γ ^ D / (2 * Real.sqrt Real.pi * Real.sqrt (D : ℝ)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) := by
  have hγ0 : 0 < γ := hsep.margin_pos
  have hγ1 : γ ≤ 1 := hsep.le_one hN
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hvol := theorem_1_volume_eq (by omega) ds
  have hbeta := theorem_1_ge_incompleteBeta hD hN hsep
  have hpi := (half_regularizedIncompleteBeta_ge_div_pi hD hγ0.le hγ1).trans hbeta
  have hhi := (half_regularizedIncompleteBeta_ge_div_two_sqrt_pi hD hγ0.le hγ1).trans hbeta
  have hpow_le : γ ^ D ≤ γ ^ (D - 1) := by
    have hD_eq : D = (D - 1) + 1 := by omega
    conv_lhs => rw [hD_eq, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hγ0.le _) hγ1
  have hpi_D : γ ^ D / (Real.pi * ((D : ℝ) - 1)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) :=
    (div_le_div_of_nonneg_right hpow_le (by positivity)).trans hpi
  have hhi_D : γ ^ D / (2 * Real.sqrt Real.pi * Real.sqrt (D : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) := by
    have hsqrt_le : Real.sqrt ((D : ℝ) - 1) ≤ Real.sqrt (D : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    calc γ ^ D / (2 * Real.sqrt Real.pi * Real.sqrt (D : ℝ))
        ≤ γ ^ (D - 1) / (2 * Real.sqrt Real.pi * Real.sqrt ((D : ℝ) - 1)) := by
          gcongr
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace ds) := hhi
  exact ⟨hvol, hpi, hpi_D, hhi, hhi_D⟩

/-- Asymptotic `Ω(γ^D)` formulation of Theorem 1 for fixed `D ≥ 2` as `γ → 0⁺`:
for any family of normalized datasets `ds γ` separated with margin `γ`,
`γ ↦ γ^D` is `O(Pr[w ∈ 𝒱𝒮(ds γ)])` along `𝓝[>] 0`. -/
theorem theorem_1_isBigO_fixed_dim {D : ℕ} (hD : 2 ≤ D)
    {N : ℝ → ℕ} (ds : ∀ γ, PerceptronDataset D (N γ))
    (u : ℝ → EuclideanSpace ℝ (Fin D))
    (hN : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < N γ)
    (hsep : ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsMarginSeparator (ds γ) (u γ) γ) :
    (fun γ : ℝ ↦ γ ^ D) =O[𝓝[>] (0 : ℝ)]
      (fun γ : ℝ ↦ (stdGaussian (EuclideanSpace ℝ (Fin D))).real (versionSpace (ds γ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi * ((D : ℝ) - 1), ?_⟩
  filter_upwards [hN, hsep, self_mem_nhdsWithin] with γ hNγ hsepγ hγ0
  have hDm1_pos : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hmain := (theorem_1 hD hNγ hsepγ).2.2.1
  rw [Real.norm_of_nonneg (pow_nonneg hγ0.le _), Real.norm_of_nonneg measureReal_nonneg]
  have hmul := (div_le_iff₀ (mul_pos Real.pi_pos hDm1_pos)).mp hmain
  linarith

/-- Asymptotic `Ω(γ^D / √D)` formulation of Theorem 1 as `D → ∞` and `γ → 0⁺`:
`p ↦ p.2 ^ p.1 / √p.1` is `O(Pr[w ∈ 𝒱𝒮(ds p.1 p.2)])` along `atTop ×ˢ 𝓝[>] 0`. -/
theorem theorem_1_isBigO_joint_dim {N : ℕ → ℝ → ℕ}
    (ds : ∀ D γ, PerceptronDataset D (N D γ))
    (u : ∀ D, ℝ → EuclideanSpace ℝ (Fin D))
    (hN : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ), 0 < N p.1 p.2)
    (hsep : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ),
      IsMarginSeparator (ds p.1 p.2) (u p.1 p.2) p.2) :
    (fun p : ℕ × ℝ ↦ p.2 ^ p.1 / Real.sqrt (p.1 : ℝ)) =O[atTop ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℕ × ℝ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin p.1))).real (versionSpace (ds p.1 p.2))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.sqrt Real.pi, ?_⟩
  filter_upwards [hN, hsep, Filter.prod_mem_prod (eventually_ge_atTop 2) self_mem_nhdsWithin]
    with ⟨D, γ⟩ hNγ hsepγ ⟨hD, hγ0⟩
  have hmain := (theorem_1 hD hNγ hsepγ).2.2.2.2
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hγ0.le _) (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg measureReal_nonneg]
  have hrew : γ ^ D / (2 * Real.sqrt Real.pi * Real.sqrt (D : ℝ)) =
      (γ ^ D / Real.sqrt (D : ℝ)) / (2 * Real.sqrt Real.pi) := by ring
  rw [hrew, div_le_iff₀ (by positivity)] at hmain
  linarith

/-! ### Monte Carlo sample complexity (`main.tex:171-175`) -/

/-- Elementary failure-probability inequality `(1 - p)^K ≤ exp(-p * K)` (`main.tex:173`). -/
theorem one_sub_pow_le_exp_neg_mul {p : ℝ} (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-p * (K : ℝ)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ K
      ≤ Real.exp (-p) ^ K := pow_le_pow_left₀ (by linarith) h1 K
    _ = Real.exp ((K : ℝ) * (-p)) := (Real.exp_nat_mul (-p) K).symm
    _ = Real.exp (-p * (K : ℝ)) := by ring_nf

/-- Monte Carlo sample complexity (`main.tex:173-175`): for success probability `p ∈ (0, 1]` and
failure tolerance `δ > 0`, taking `K ≥ ⌈(1 / p) * ln(1 / δ)⌉` independent trials guarantees
`(1 - p)^K ≤ exp(-p * K) ≤ δ`. -/
theorem monte_carlo_failure_le {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ)
    {K : ℕ} (hK : Nat.ceil ((1 / p) * Real.log (1 / δ)) ≤ K) :
    (1 - p) ^ K ≤ Real.exp (-p * (K : ℝ)) ∧ Real.exp (-p * (K : ℝ)) ≤ δ := by
  refine ⟨one_sub_pow_le_exp_neg_mul hp1 K, ?_⟩
  have hK_real : (1 / p) * Real.log (1 / δ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
  have hmul : Real.log (1 / δ) ≤ p * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hK_real hp0.le
    rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at this
  have hneg : -p * (K : ℝ) ≤ Real.log δ := by
    rw [one_div, Real.log_inv] at hmul
    linarith
  calc Real.exp (-p * (K : ℝ))
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
    _ = δ := Real.exp_log hδ0

/-! ### Figure 1 hard dataset (`main.tex:182`) -/

/-- Unnormalized feature vector `x'_i` of the Mohri et al. hard dataset (`main.tex:182`, Fig. 1):
for `i : Fin D`, component `j` is `(-1)^(i + 1)` for `j < i`, `(-1)^(i + 2)` for `j = i`, and
`0` for `j > i` (indexing `i` from `0`, corresponding to 1-based index `i + 1`). -/
noncomputable def mohriRawVec (D : ℕ) (i : Fin D) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j : Fin D ↦
    if (j : ℕ) < (i : ℕ) then (-1 : ℝ) ^ ((i : ℕ) + 1)
    else if j = i then (-1 : ℝ) ^ ((i : ℕ) + 2)
    else 0

private lemma norm_mohriRawVec (D : ℕ) (i : Fin D) :
    ‖mohriRawVec D i‖ = Real.sqrt ((i : ℕ) + 1 : ℝ) := by
  have hsq : ‖mohriRawVec D i‖ ^ 2 = ((i : ℕ) + 1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin D,
        ‖(mohriRawVec D i).ofLp j‖ ^ 2 = if (j : ℕ) ≤ (i : ℕ) then (1 : ℝ) else 0 := by
      intro j
      simp only [mohriRawVec, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      by_cases hlt : (j : ℕ) < (i : ℕ)
      · have hle : (j : ℕ) ≤ (i : ℕ) := hlt.le
        simp [hlt, hle, ← pow_mul]
      · by_cases heq : j = i
        · subst heq
          simp [← pow_mul]
        · have hnotle : ¬ (j : ℕ) ≤ (i : ℕ) := by
            intro hle
            exact heq (Fin.ext (le_antisymm hle (not_lt.mp hlt)))
          simp [hlt, heq, hnotle]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin D ↦ (j : ℕ) ≤ (i : ℕ)).card = (i : ℕ) + 1 := by
      have hbi : (Finset.univ.filter fun j : Fin D ↦ (j : ℕ) ≤ (i : ℕ)).card =
          (Finset.range ((i : ℕ) + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro j1 _ j2 _ h
          exact Fin.ext h
        · intro k hk
          have hk' : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine ⟨⟨k, lt_of_le_of_lt hk' i.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk'
      rw [hbi, Finset.card_range]
    rw [hcard, Nat.cast_add, Nat.cast_one]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- The Mohri et al. normalized hard dataset (`main.tex:182`, Fig. 1) of `D` unit vectors in
`ℝ^D` with exponentially small geometric margin. -/
noncomputable def mohriHardDataset (D : ℕ) : PerceptronDataset D D where
  x i := (‖mohriRawVec D i‖)⁻¹ • mohriRawVec D i
  y i := (-1 : ℝ) ^ ((i : ℕ) + 2)
  norm_eq_one i := by
    have hpos : 0 < ‖mohriRawVec D i‖ := by
      rw [norm_mohriRawVec]
      exact Real.sqrt_pos.mpr (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  label_mem i := by
    rcases Nat.even_or_odd ((i : ℕ) + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk, pow_add, ← mul_pow]; norm_num
    · right; rw [hk]; simp [pow_add, pow_mul]

/-- The Mohri hard dataset is linearly separable for every `D ≥ 1`, witnessed by the unit
normal vector `u ∝ (1, 2, 4, …, 2^(D - 1))`. -/
theorem mohriHardDataset_separable {D : ℕ} (hD : 1 ≤ D) :
    ∃ (u : EuclideanSpace ℝ (Fin D)) (γ : ℝ),
      IsMarginSeparator (mohriHardDataset D) u γ := by
  let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun j : Fin D ↦ (2 : ℝ) ^ (j : ℕ)
  have hv_pos : 0 < ‖v‖ := by
    have h0 : v.ofLp ⟨0, hD⟩ = 1 := by simp [v]
    have hne : v ≠ 0 := by intro h; rw [h] at h0; simp at h0
    exact norm_pos_iff.mpr hne
  let u : EuclideanSpace ℝ (Fin D) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let γ : ℝ := (‖v‖ * Real.sqrt (D : ℝ))⁻¹
  have hγ_pos : 0 < γ := by
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    exact inv_pos.mpr (mul_pos hv_pos (Real.sqrt_pos.mpr hD_pos))
  refine ⟨u, γ, isMarginSeparator_iff.mpr ⟨hu_norm, hγ_pos, fun i ↦ ?_⟩⟩
  have hinner_raw : (mohriHardDataset D).y i * ⟪v, mohriRawVec D i⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, v, mohriRawVec, mohriHardDataset, PiLp.toLp_apply]
    have hmul : ∀ j : Fin D,
        (-1 : ℝ) ^ ((i : ℕ) + 2) *
          ((if (j : ℕ) < (i : ℕ) then (-1 : ℝ) ^ ((i : ℕ) + 1)
            else if j = i then (-1 : ℝ) ^ ((i : ℕ) + 2) else 0) * (2 : ℝ) ^ (j : ℕ)) =
          if (j : ℕ) < (i : ℕ) then -((2 : ℝ) ^ (j : ℕ))
          else if j = i then (2 : ℝ) ^ (i : ℕ) else 0 := by
      intro j
      by_cases hlt : (j : ℕ) < (i : ℕ)
      · simp only [hlt, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ ((i : ℕ) + 2) * (-1 : ℝ) ^ ((i : ℕ) + 1) = -1 := by
          rw [← pow_add, show (i : ℕ) + 2 + ((i : ℕ) + 1) = 2 * ((i : ℕ) + 1) + 1 by omega,
            pow_succ, pow_mul]
          norm_num
        calc (-1 : ℝ) ^ ((i : ℕ) + 2) * ((-1 : ℝ) ^ ((i : ℕ) + 1) * (2 : ℝ) ^ (j : ℕ))
            = ((-1 : ℝ) ^ ((i : ℕ) + 2) * (-1 : ℝ) ^ ((i : ℕ) + 1)) * (2 : ℝ) ^ (j : ℕ) := by ring
          _ = -((2 : ℝ) ^ (j : ℕ)) := by rw [hpow]; ring
      · by_cases heq : j = i
        · subst heq
          simp only [hlt, ↓reduceIte]
          have hpow : (-1 : ℝ) ^ ((j : ℕ) + 2) * (-1 : ℝ) ^ ((j : ℕ) + 2) = 1 := by
            rw [← pow_add, show (j : ℕ) + 2 + ((j : ℕ) + 2) = 2 * ((j : ℕ) + 2) by omega,
              pow_mul]
            norm_num
          calc (-1 : ℝ) ^ ((j : ℕ) + 2) * ((-1 : ℝ) ^ ((j : ℕ) + 2) * (2 : ℝ) ^ (j : ℕ))
              = ((-1 : ℝ) ^ ((j : ℕ) + 2) * (-1 : ℝ) ^ ((j : ℕ) + 2)) * (2 : ℝ) ^ (j : ℕ) := by
                ring
            _ = (2 : ℝ) ^ (j : ℕ) := by rw [hpow, one_mul]
        · simp [hlt, heq]
    rw [Finset.mul_sum]
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (if (i : ℕ) < (i : ℕ) then -((2 : ℝ) ^ (i : ℕ))
        else if i = i then (2 : ℝ) ^ (i : ℕ) else 0) = (2 : ℝ) ^ (i : ℕ) := by simp
    rw [hdiag]
    have hrest :
        ∑ j ∈ Finset.univ.erase i,
          (if (j : ℕ) < (i : ℕ) then -((2 : ℝ) ^ (j : ℕ))
            else if j = i then (2 : ℝ) ^ (i : ℕ) else 0) =
        -(∑ k ∈ Finset.range (i : ℕ), (2 : ℝ) ^ k) := by
      rw [← Finset.sum_neg_distrib]
      have hfilt :
          ∑ j ∈ Finset.univ.erase i,
            (if (j : ℕ) < (i : ℕ) then -((2 : ℝ) ^ (j : ℕ))
              else if j = i then (2 : ℝ) ^ (i : ℕ) else 0) =
          ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin D ↦ (j : ℕ) < (i : ℕ)),
            -((2 : ℝ) ^ (j : ℕ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hlt : (j : ℕ) < (i : ℕ) <;> simp [hlt, hne]
      rw [hfilt]
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro k hk
        have hlt : k < (i : ℕ) := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_trans hlt i.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by have hval : k = (i : ℕ) := congrArg Fin.val h; omega, hlt⟩
      · intro _ _; rfl
    rw [hrest]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 : ℝ) ^ k = (2 : ℝ) ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hgeom (i : ℕ)]
    ring
  have hval : (mohriHardDataset D).y i * ⟪u, (mohriHardDataset D).x i⟫ =
      (‖v‖ * Real.sqrt ((i : ℕ) + 1 : ℝ))⁻¹ := by
    simp only [u, mohriHardDataset, real_inner_smul_left, real_inner_smul_right]
    rw [norm_mohriRawVec]
    calc (-1 : ℝ) ^ ((i : ℕ) + 2) *
            ((Real.sqrt ((i : ℕ) + 1 : ℝ))⁻¹ * (‖v‖⁻¹ * ⟪v, mohriRawVec D i⟫))
        = (‖v‖ * Real.sqrt ((i : ℕ) + 1 : ℝ))⁻¹ *
            ((mohriHardDataset D).y i * ⟪v, mohriRawVec D i⟫) := by
          simp only [mohriHardDataset, mul_inv]; ring
      _ = (‖v‖ * Real.sqrt ((i : ℕ) + 1 : ℝ))⁻¹ := by rw [hinner_raw, mul_one]
  rw [hval]
  have hle : ((i : ℕ) + 1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.2)
  have hpos1 : 0 < ‖v‖ * Real.sqrt ((i : ℕ) + 1 : ℝ) :=
    mul_pos hv_pos (Real.sqrt_pos.mpr (by positivity))
  exact inv_anti₀ hpos1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hv_pos.le)

/-- **Figure 1 hard-dataset margin upper bound** (`main.tex:182`): any geometric margin `γ` of
`mohriHardDataset D` (`D ≥ 1`) satisfies `γ ≤ 1 / 2^(D - 1)` and hence
`γ ≤ √(1 / 2^(D - 1))`. -/
theorem mohriHardDataset_margin_le {D : ℕ} (hD : 1 ≤ D) {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hsep : IsMarginSeparator (mohriHardDataset D) u γ) :
    γ ≤ 1 / (2 : ℝ) ^ (D - 1) ∧ γ ≤ Real.sqrt (1 / (2 : ℝ) ^ (D - 1)) := by
  have hcoord : ∀ k : ℕ, (hk : k < D) →
      (2 : ℝ) ^ k * γ ≤ u.ofLp ⟨k, hk⟩ ∧
      ((2 : ℝ) ^ (k + 1) - 1) * γ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) ≤ k),
        u.ofLp j := by
    intro k
    induction k with
    | zero =>
      intro hk
      let i0 : Fin D := ⟨0, hk⟩
      have hi0 := hsep.margin_le i0
      have hraw : (mohriHardDataset D).y i0 * ⟪u, (mohriHardDataset D).x i0⟫ = u.ofLp i0 := by
        simp only [mohriHardDataset, real_inner_smul_right, norm_mohriRawVec]
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, mohriRawVec, PiLp.toLp_apply, i0,
          Nat.cast_zero, zero_add, Real.sqrt_one, inv_one, one_mul]
        rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin D)]
        · norm_num
        · intro j _ hj
          have : ¬ (j : ℕ) < 0 := Nat.not_lt_zero _
          simp [this, hj]
        · simp
      rw [hraw] at hi0
      have hfilt : (Finset.univ.filter fun j : Fin D ↦ (j : ℕ) ≤ 0) = {i0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, i0]
        exact ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ by rw [h]⟩
      rw [hfilt, Finset.sum_singleton]
      exact ⟨by simpa using hi0, by norm_num; linarith⟩
    | succ k ih =>
      intro hk
      have hk' : k < D := Nat.lt_of_succ_lt hk
      obtain ⟨_, hsum_k⟩ := ih hk'
      let ik : Fin D := ⟨k + 1, hk⟩
      have hik := hsep.margin_le ik
      have hraw :
          (mohriHardDataset D).y ik * ⟪u, mohriRawVec D ik⟫ =
            u.ofLp ik - ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) ≤ k), u.ofLp j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, mohriRawVec, mohriHardDataset, PiLp.toLp_apply,
          Finset.mul_sum]
        have hterm : ∀ j : Fin D,
            (-1 : ℝ) ^ ((ik : ℕ) + 2) *
              ((if (j : ℕ) < (ik : ℕ) then (-1 : ℝ) ^ ((ik : ℕ) + 1)
                else if j = ik then (-1 : ℝ) ^ ((ik : ℕ) + 2) else 0) * u.ofLp j) =
              if (j : ℕ) ≤ k then -(u.ofLp j) else if j = ik then u.ofLp ik else 0 := by
          intro j
          have hlt_iff : (j : ℕ) < (ik : ℕ) ↔ (j : ℕ) ≤ k := by simp [ik]
          by_cases hle : (j : ℕ) ≤ k
          · have hlt : (j : ℕ) < (ik : ℕ) := hlt_iff.mpr hle
            simp only [hlt, hle, ↓reduceIte]
            have hpow : (-1 : ℝ) ^ ((ik : ℕ) + 2) * (-1 : ℝ) ^ ((ik : ℕ) + 1) = -1 := by
              rw [← pow_add, show (ik : ℕ) + 2 + ((ik : ℕ) + 1) = 2 * ((ik : ℕ) + 1) + 1 by omega,
                pow_succ, pow_mul]
              norm_num
            rw [← mul_assoc, hpow]; ring
          · have hlt : ¬ (j : ℕ) < (ik : ℕ) := by rwa [hlt_iff]
            by_cases heq : j = ik
            · subst heq
              simp only [hlt, hle, ↓reduceIte]
              have hpow : (-1 : ℝ) ^ ((ik : ℕ) + 2) * (-1 : ℝ) ^ ((ik : ℕ) + 2) = 1 := by
                rw [← pow_add, show (ik : ℕ) + 2 + ((ik : ℕ) + 2) = 2 * ((ik : ℕ) + 2) by omega,
                  pow_mul]
                norm_num
              rw [← mul_assoc, hpow]; ring
            · simp [hlt, hle, heq]
        simp_rw [hterm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
        have hdiag : (if (ik : ℕ) ≤ k then -(u.ofLp ik) else if ik = ik then u.ofLp ik else 0) =
            u.ofLp ik := by simp [ik]
        rw [hdiag]
        have hrest :
            ∑ j ∈ Finset.univ.erase ik,
              (if (j : ℕ) ≤ k then -(u.ofLp j) else if j = ik then u.ofLp ik else 0) =
            -(∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) ≤ k), u.ofLp j) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_filter]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
          have h0 : (if (ik : ℕ) ≤ k then -(u.ofLp ik) else 0) = 0 := by simp [ik]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ ik := (Finset.mem_erase.mp hj).1
          by_cases hle : (j : ℕ) ≤ k <;> simp [hle, hne]
        rw [hrest]
        ring
      have hge_sqrt : Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) * γ ≤
          u.ofLp ik - ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) ≤ k), u.ofLp j := by
        have hsqrt_pos : 0 < Real.sqrt ((ik : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h1 : (mohriHardDataset D).y ik * ⟪u, (mohriHardDataset D).x ik⟫ =
            (Real.sqrt ((ik : ℕ) + 1 : ℝ))⁻¹ *
              ((mohriHardDataset D).y ik * ⟪u, mohriRawVec D ik⟫) := by
          simp only [mohriHardDataset, real_inner_smul_right, norm_mohriRawVec]
          ring
        rw [h1, hraw] at hik
        have h2 := (le_inv_mul_iff₀ hsqrt_pos).mp hik
        simpa [ik] using h2
      have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
        linarith
      have hu_ik : (2 : ℝ) ^ (k + 1) * γ ≤ u.ofLp ik := by
        have hγ0 : 0 < γ := hsep.margin_pos
        nlinarith
      have hfilt_eq :
          (Finset.univ.filter fun j : Fin D ↦ (j : ℕ) ≤ k + 1) =
            insert ik (Finset.univ.filter fun j : Fin D ↦ (j : ℕ) ≤ k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ik]
        constructor
        · intro hle
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Nat.lt_succ_iff.mp hlt)
        · rintro (rfl | hle)
          · exact le_rfl
          · exact Nat.le_succ_of_le hle
      have hnotmem : ik ∉ Finset.univ.filter (fun j : Fin D ↦ (j : ℕ) ≤ k) := by
        simp [ik]
      rw [hfilt_eq, Finset.sum_insert hnotmem]
      refine ⟨hu_ik, ?_⟩
      rw [pow_succ]
      nlinarith
  let ilast : Fin D := ⟨D - 1, by omega⟩
  have hlast := (hcoord (D - 1) (by omega)).1
  have hle_norm : u.ofLp ilast ≤ 1 := by
    calc u.ofLp ilast
        ≤ |u.ofLp ilast| := le_abs_self _
      _ = ‖u.ofLp ilast‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := PiLp.norm_apply_le u ilast
      _ = 1 := hsep.norm_eq_one
  have h1 : γ ≤ 1 / (2 : ℝ) ^ (D - 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : γ ≤ Real.sqrt (1 / (2 : ℝ) ^ (D - 1)) := by
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (D - 1) := one_le_pow₀ (by norm_num)
    have hdiv_le : 1 / (2 : ℝ) ^ (D - 1) ≤ 1 := div_le_one_of_le₀ hpow_ge (by positivity)
    have hdiv_nn : 0 ≤ 1 / (2 : ℝ) ^ (D - 1) := by positivity
    calc γ ≤ 1 / (2 : ℝ) ^ (D - 1) := h1
      _ ≤ Real.sqrt (1 / (2 : ℝ) ^ (D - 1)) :=
        Real.le_sqrt_of_sq_le (by nlinarith only [hdiv_nn, hdiv_le])
  exact ⟨h1, h2⟩

end Papers.arxiv_2503_17308
