module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, R Mitchell Hughes, "Multiple
   Regression Analysis of Unmeasured Confounding", arXiv:2508.08412 (v1),
   https://arxiv.org/abs/2508.08412v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08412.ConfoundingIntervals

/-!
# Sensitivity, Point-Identification Collapse, and Sharpness of Confounding Intervals

Formalization of the Section 4 sensitivity properties, point-identification collapse, sharp
confounder attainability in `E`, and concrete non-degenerate Euclidean witness for Knaeble and
Hughes (`arXiv:2508.08412v1`, Section 4).

## Main declarations

- `Papers.arxiv_2508_08412.ciUpperBound_self_eq`,
  `Papers.arxiv_2508_08412.ciLowerBound_self_eq`,
  `Papers.arxiv_2508_08412.ciUpperBound_self_eq_olsPartialSlope`,
  `Papers.arxiv_2508_08412.ciLowerBound_self_eq_olsPartialSlope`: Section 4 point-identification
  collapse of the confounding interval to the baseline partial slope $\beta_{x.y \mid W}$ when
  $B_x = R^2_{W; x}$ and $B_y = R^2_{W; y}$.
- `Papers.arxiv_2508_08412.ciUpperBound_mono`, `Papers.arxiv_2508_08412.ciLowerBound_anti`:
  monotonicity of `ciUpperBound` and antitonicity of `ciLowerBound` in $(B_x, B_y)$.
- `Papers.arxiv_2508_08412.exists_confounder_eq_ciUpperBound`,
  `Papers.arxiv_2508_08412.exists_confounder_eq_ciLowerBound`: sharp attainability of
  `ciUpperBound` and `ciLowerBound` by explicit unmeasured confounder subspaces `U` in `E` whenever
  `Module.finrank ℝ W + 4 ≤ Module.finrank ℝ E` and `(Bx, By)` lies in the correlation-realizable
  regime.
- `Papers.arxiv_2508_08412.exists_intended_domain_confoundingInterval_witness`: concrete
  non-degenerate witness on `EuclideanSpace ℝ (Fin 5)` jointly satisfying all hypotheses of the
  sharpness and confounding-interval theorems with strictly separated lower and upper slopes.

## Source correspondence

From `main.tex` (`arXiv:2508.08412v1`, Section 4):

- Section 4, pp. 11–12 point-identification collapse: `ciUpperBound_self_eq`,
  `ciLowerBound_self_eq`, `ciUpperBound_self_eq_olsPartialSlope`,
  `ciLowerBound_self_eq_olsPartialSlope`.
- Section 4 sensitivity monotonicity and sharpness: `ciUpperBound_mono`, `ciLowerBound_anti`,
  `exists_confounder_eq_ciUpperBound`, `exists_confounder_eq_ciLowerBound`,
  `exists_intended_domain_confoundingInterval_witness`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_08412

section SensitivityAndSharpness

/-- Point-identification collapse of `ciUpperBound` when `Bx = r2Wx` and `By = r2Wy`
(Section 4, p. 11). -/
@[simp]
theorem ciUpperBound_self_eq (s ρ r2Wx r2Wy : ℝ) :
    ciUpperBound s ρ r2Wx r2Wy r2Wx r2Wy = s * ρ := by
  simp [ciUpperBound_def, ciUpperCore_def]

/-- Point-identification collapse of `ciLowerBound` when `Bx = r2Wx` and `By = r2Wy`
(Section 4, p. 11). -/
@[simp]
theorem ciLowerBound_self_eq (s ρ r2Wx r2Wy : ℝ) :
    ciLowerBound s ρ r2Wx r2Wy r2Wx r2Wy = s * ρ := by
  simp [ciLowerBound_def, ciLowerCore_def, ciUpperCore_def]

/-- Vector-level point-identification collapse of `ciUpperBound` to `olsPartialSlope W x y` when
`Bx = rSquared W x` and `By = rSquared W y` (Section 4, pp. 11–12). -/
theorem ciUpperBound_self_eq_olsPartialSlope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y : E} (hx : x ∉ W) (hy : y ∉ W) :
    ciUpperBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
        (rSquared W x) (rSquared W y) (rSquared W x) (rSquared W y) =
      olsPartialSlope W x y := by
  rw [ciUpperBound_self_eq, norm_div_norm_mul_vecCorr_lsResid hx hy]

/-- Vector-level point-identification collapse of `ciLowerBound` to `olsPartialSlope W x y` when
`Bx = rSquared W x` and `By = rSquared W y` (Section 4, pp. 11–12). -/
theorem ciLowerBound_self_eq_olsPartialSlope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y : E} (hx : x ∉ W) (hy : y ∉ W) :
    ciLowerBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
        (rSquared W x) (rSquared W y) (rSquared W x) (rSquared W y) =
      olsPartialSlope W x y := by
  rw [ciLowerBound_self_eq, norm_div_norm_mul_vecCorr_lsResid hx hy]

private lemma exists_attaining_rx {ρ rxBar ryBar : ℝ}
    (hrxBar0 : 0 ≤ rxBar) (hryBar0 : 0 ≤ ryBar) :
    ∃ rx ∈ Set.Icc 0 rxBar,
      ciUpperCore ρ rxBar ryBar = (ρ + rx * ryBar) / (1 - rx ^ 2) ∧
      (rx = rxBar ∨
        (ρ < -ryBar ∧ (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar < rxBar ∧
          rx = (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar)) := by
  rw [ciUpperCore_def]
  split_ifs with hcond
  · rcases hcond with ⟨hρ_lt, hstar_lt⟩
    by_cases hry0 : ryBar = 0
    · subst hry0
      have hρ0 : ρ < 0 := by linarith
      refine ⟨0, ⟨le_rfl, hrxBar0⟩, ?_, Or.inr ⟨hρ_lt, hstar_lt, by simp⟩⟩
      have habs : √(ρ ^ 2 - 0 ^ 2) = -ρ := by
        simpa [Real.sqrt_sq_eq_abs] using abs_of_neg hρ0
      rw [habs]; ring
    · have hry_pos : 0 < ryBar := lt_of_le_of_ne hryBar0 (Ne.symm hry0)
      obtain ⟨hr0, _, _, hval⟩ := rStar_quad_props hρ_lt hry_pos
      exact ⟨(-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar, ⟨hr0.le, hstar_lt.le⟩,
        hval, Or.inr ⟨hρ_lt, hstar_lt, rfl⟩⟩
  · exact ⟨rxBar, ⟨hrxBar0, le_rfl⟩, rfl, Or.inl rfl⟩

private lemma ciUpperCore_mono {ρ rxBar rxBar' ryBar ryBar' : ℝ}
    (hrx0 : 0 ≤ rxBar) (hrx : rxBar ≤ rxBar') (hrx1 : rxBar' < 1)
    (hry0 : 0 ≤ ryBar) (hry : ryBar ≤ ryBar') :
    ciUpperCore ρ rxBar ryBar ≤ ciUpperCore ρ rxBar' ryBar' := by
  obtain ⟨rx, hrx_mem, heq, _⟩ := exists_attaining_rx hrx0 hry0
  rw [heq, show (ρ + rx * ryBar) / (1 - rx ^ 2) = (ρ - rx * ryBar * (-1)) / (1 - rx ^ 2) by ring]
  exact frac_le_ciUpperCore hrx_mem.1 (le_trans hrx_mem.2 hrx) hrx1 hry0 hry le_rfl

/-- Monotonicity of `ciUpperBound` in `(Bx, By)` (Section 4): enlarging the upper bounds on
$R^2_{W, U; x}$ and $R^2_{W, U; y}$ widens the upper confounding bound. -/
theorem ciUpperBound_mono {s ρ r2Wx r2Wy Bx Bx' By By' : ℝ}
    (hs : 0 ≤ s)
    (hx0 : r2Wx ≤ Bx) (hx : Bx ≤ Bx') (hx1 : Bx' < 1)
    (hy : By ≤ By') (hy1 : r2Wy < 1) :
    ciUpperBound s ρ r2Wx r2Wy Bx By ≤ ciUpperBound s ρ r2Wx r2Wy Bx' By' := by
  rw [ciUpperBound_def, ciUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hs
  have hdx : 0 < 1 - r2Wx := by linarith
  have hdy : 0 < 1 - r2Wy := sub_pos.mpr hy1
  refine ciUpperCore_mono (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_right hx _) hdx.le)) ?_
    (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_right hy _) hdy.le))
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hdx]; linarith

/-- Antitonicity of `ciLowerBound` in `(Bx, By)` (Section 4): enlarging the upper bounds on
$R^2_{W, U; x}$ and $R^2_{W, U; y}$ lowers the lower confounding bound. -/
theorem ciLowerBound_anti {s ρ r2Wx r2Wy Bx Bx' By By' : ℝ}
    (hs : 0 ≤ s)
    (hx0 : r2Wx ≤ Bx) (hx : Bx ≤ Bx') (hx1 : Bx' < 1)
    (hy : By ≤ By') (hy1 : r2Wy < 1) :
    ciLowerBound s ρ r2Wx r2Wy Bx' By' ≤ ciLowerBound s ρ r2Wx r2Wy Bx By := by
  rw [ciLowerBound_def, ciLowerBound_def, ciLowerCore_def, ciLowerCore_def,
    mul_neg, mul_neg, neg_le_neg_iff]
  exact ciUpperBound_mono hs hx0 hx hx1 hy hy1

private lemma exists_unit_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Submodule ℝ E} (hK : 0 < Module.finrank ℝ K) :
    ∃ v ∈ K, ‖v‖ = 1 := by
  have : Nontrivial K := Module.finrank_pos_iff.mp hK
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  refine ⟨‖(v : E)‖⁻¹ • (v : E), K.smul_mem _ v.2, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hv))]

private lemma finrank_sup_span_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (v : E) :
    Module.finrank ℝ (K ⊔ ℝ ∙ v : Submodule ℝ E) ≤ Module.finrank ℝ K + 1 := by
  by_cases hv : v ∈ K
  · rw [sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]; omega
  · rw [Submodule.finrank_sup_span_singleton hv]

private lemma exists_ortho_frame_in_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} (hdim : Module.finrank ℝ W + 4 ≤ Module.finrank ℝ E)
    {v₁ yHat : E} (hv₁_W : v₁ ∈ Wᗮ) (hyHat_W : yHat ∈ Wᗮ)
    (hv₁_norm : ‖v₁‖ = 1) (hyHat_norm : ‖yHat‖ = 1) :
    ∃ v₂ v₃ : E,
      v₂ ∈ Wᗮ ∧ v₃ ∈ Wᗮ ∧ ‖v₂‖ = 1 ∧ ‖v₃‖ = 1 ∧
      ⟪v₁, v₂⟫ = 0 ∧ ⟪v₁, v₃⟫ = 0 ∧ ⟪v₂, v₃⟫ = 0 ∧
      yHat = ⟪v₁, yHat⟫ • v₁ + √(1 - ⟪v₁, yHat⟫ ^ 2) • v₂ := by
  set ρ := ⟪v₁, yHat⟫
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    have habs : |ρ| ≤ 1 := by
      simpa [ρ, hv₁_norm, hyHat_norm] using abs_real_inner_le_norm v₁ yHat
    nlinarith [abs_le.mp habs]
  set sρ := √(1 - ρ ^ 2)
  have hsρ0 : 0 ≤ sρ := Real.sqrt_nonneg _
  have hsρ2 : sρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ_sq)
  set z := yHat - ρ • v₁
  have hz_W : z ∈ Wᗮ := sub_mem hyHat_W (Wᗮ.smul_mem _ hv₁_W)
  have hv₁_z : ⟪v₁, z⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm]; dsimp [ρ]; ring
  have hz_norm_sq : ‖z‖ ^ 2 = sρ ^ 2 := by
    have hpyth : ‖yHat‖ ^ 2 = ‖z‖ ^ 2 + ‖ρ • v₁‖ ^ 2 := by
      conv_lhs => rw [show yHat = z + ρ • v₁ by dsimp [z]; abel]
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hv₁_z]; ring
    rw [hyHat_norm, norm_smul, Real.norm_eq_abs, hv₁_norm, mul_one, sq_abs] at hpyth; linarith
  have hK₂_dim0 : Module.finrank ℝ ((W ⊔ ℝ ∙ v₁) ⊔ ℝ ∙ yHat : Submodule ℝ E) ≤
      Module.finrank ℝ W + 2 :=
    (finrank_sup_span_le _ yHat).trans (Nat.add_le_add_right (finrank_sup_span_le W v₁) 1)
  set K₂ : Submodule ℝ E := (W ⊔ ℝ ∙ v₁) ⊔ ℝ ∙ yHat
  have hK₂_orth : 2 ≤ Module.finrank ℝ K₂ᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal K₂; omega
  obtain ⟨v₃, hv₃_K₂, hv₃_norm⟩ := exists_unit_mem (by omega : 0 < Module.finrank ℝ K₂ᗮ)
  have hv₃_W : v₃ ∈ Wᗮ := Submodule.orthogonal_le (le_trans le_sup_left le_sup_left) hv₃_K₂
  have hv₁_v₃ : ⟪v₁, v₃⟫ = 0 := (Submodule.mem_orthogonal K₂ _).mp hv₃_K₂ v₁
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁)))
  have hyHat_v₃ : ⟪yHat, v₃⟫ = 0 := (Submodule.mem_orthogonal K₂ _).mp hv₃_K₂ yHat
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self yHat))
  have hK₃_dim0 : Module.finrank ℝ (K₂ ⊔ ℝ ∙ v₃ : Submodule ℝ E) ≤ Module.finrank ℝ W + 3 :=
    (finrank_sup_span_le K₂ v₃).trans (Nat.add_le_add_right hK₂_dim0 1)
  set K₃ : Submodule ℝ E := K₂ ⊔ ℝ ∙ v₃
  have hK₃_orth : 1 ≤ Module.finrank ℝ K₃ᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal K₃; omega
  obtain ⟨w₂, hw₂_K₃, hw₂_norm⟩ := exists_unit_mem (by omega : 0 < Module.finrank ℝ K₃ᗮ)
  have hw₂_K₂ : w₂ ∈ K₂ᗮ := Submodule.orthogonal_le le_sup_left hw₂_K₃
  refine ⟨if sρ = 0 then w₂ else sρ⁻¹ • z, v₃, ?_, hv₃_W, ?_, hv₃_norm, ?_, hv₁_v₃, ?_, ?_⟩
  · split_ifs
    · exact Submodule.orthogonal_le (le_trans le_sup_left le_sup_left) hw₂_K₂
    · exact Wᗮ.smul_mem _ hz_W
  · split_ifs with hs0
    · exact hw₂_norm
    · have hzn' : ‖z‖ = sρ := by nlinarith [norm_nonneg z]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (lt_of_le_of_ne hsρ0 (Ne.symm hs0))), hzn', inv_mul_cancel₀ hs0]
  · split_ifs
    · exact (Submodule.mem_orthogonal K₂ _).mp hw₂_K₂ v₁
        (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁)))
    · rw [inner_smul_right, hv₁_z, mul_zero]
  · split_ifs
    · rw [real_inner_comm]; exact (Submodule.mem_orthogonal K₃ _).mp hw₂_K₃ v₃
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₃))
    · rw [inner_smul_left, inner_sub_left, inner_smul_left, hyHat_v₃, hv₁_v₃]; ring
  · split_ifs with hs0
    · have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
      rw [sub_eq_zero.mp hz0, hs0, zero_smul, add_zero]
    · rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]; dsimp [z]; abel

private lemma exists_unit_realizing_corrs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Submodule ℝ E} {v₁ v₂ v₃ : E}
    (hv₁_W : v₁ ∈ Wᗮ) (hv₂_W : v₂ ∈ Wᗮ) (hv₃_W : v₃ ∈ Wᗮ)
    (hv₁_norm : ‖v₁‖ = 1) (hv₂_norm : ‖v₂‖ = 1) (hv₃_norm : ‖v₃‖ = 1)
    (h12 : ⟪v₁, v₂⟫ = 0) (h13 : ⟪v₁, v₃⟫ = 0) (h23 : ⟪v₂, v₃⟫ = 0)
    {ρ rx ry c : ℝ} (hρ_sq : ρ ^ 2 ≤ 1) (hrx_sq : rx ^ 2 ≤ 1) (hc : c = 1 ∨ c = -1)
    (hreal : rx ^ 2 + ry ^ 2 + ρ ^ 2 - 2 * c * ρ * rx * ry ≤ 1) :
    ∃ u₁ : E, u₁ ∈ Wᗮ ∧ ‖u₁‖ = 1 ∧ ⟪u₁, v₁⟫ = rx ∧
      ⟪u₁, ρ • v₁ + √(1 - ρ ^ 2) • v₂⟫ = ry * c := by
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have h21 : ⟪v₂, v₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪v₃, v₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪v₃, v₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  set sρ := √(1 - ρ ^ 2)
  have hsρ2 : sρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ_sq)
  set a₂ : ℝ := if sρ = 0 then 0 else (ry * c - rx * ρ) / sρ
  have ha_sq : rx ^ 2 + a₂ ^ 2 ≤ 1 := by
    dsimp [a₂]; split_ifs with hs0
    · nlinarith
    · have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hs0]
      rw [div_pow, hsρ2, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hpos]
      have hquad : rx ^ 2 * (1 - ρ ^ 2) + (ry * c - rx * ρ) ^ 2 =
          rx ^ 2 + ry ^ 2 - 2 * c * ρ * rx * ry + ry ^ 2 * (c ^ 2 - 1) := by ring
      rw [hc2] at hquad; linarith
  set a₃ : ℝ := √(1 - (rx ^ 2 + a₂ ^ 2))
  have ha₃2 : a₃ ^ 2 = 1 - (rx ^ 2 + a₂ ^ 2) := Real.sq_sqrt (sub_nonneg.mpr ha_sq)
  have hi1 : ⟪rx • v₁ + a₂ • v₂ + a₃ • v₃, v₁⟫ = rx := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv₁_norm, h21, h31]; ring
  have hi2 : ⟪rx • v₁ + a₂ • v₂ + a₃ • v₃, v₂⟫ = a₂ := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, h12, real_inner_self_eq_norm_sq, hv₂_norm, h32]; ring
  refine ⟨rx • v₁ + a₂ • v₂ + a₃ • v₃,
    add_mem (add_mem (Wᗮ.smul_mem _ hv₁_W) (Wᗮ.smul_mem _ hv₂_W)) (Wᗮ.smul_mem _ hv₃_W),
    ?_, hi1, ?_⟩
  · have hi12 : ⟪rx • v₁, a₂ • v₂⟫ = 0 := by rw [inner_smul_left, inner_smul_right, h12]; ring
    have hi13 : ⟪rx • v₁ + a₂ • v₂, a₃ • v₃⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        h13, h23]; ring
    have hsq : ‖rx • v₁ + a₂ • v₂ + a₃ • v₃‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, hi13, norm_add_sq_real, hi12]
      simp only [norm_smul, Real.norm_eq_abs, hv₁_norm, hv₂_norm, hv₃_norm, mul_one, sq_abs]
      linarith
    nlinarith [norm_nonneg (rx • v₁ + a₂ • v₂ + a₃ • v₃)]
  · have ha₂_sρ : rx * ρ + a₂ * sρ = ry * c := by
      dsimp [a₂]; split_ifs with hs0
      · have hρ1 : ρ ^ 2 = 1 := by nlinarith
        have hcr1 : c ^ 2 * ρ ^ 2 = 1 := by rw [hc2, hρ1, mul_one]
        have hsq0 : (rx - c * ρ * ry) ^ 2 ≤ 0 := by
          have haux : (rx - c * ρ * ry) ^ 2 = rx ^ 2 + ry ^ 2 + ρ ^ 2 -
              2 * c * ρ * rx * ry - 1 + (1 - ρ ^ 2) + ry ^ 2 * (c ^ 2 * ρ ^ 2 - 1) := by ring
          rw [haux, hcr1, hρ1]; linarith
        have hlin : rx = c * ρ * ry :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
        calc rx * ρ + 0 * sρ = ry * c * ρ ^ 2 := by rw [hlin]; ring
          _ = ry * c := by rw [hρ1]; ring
      · have : (ry * c - rx * ρ) / sρ * sρ = ry * c - rx * ρ := div_mul_cancel₀ _ hs0
        linarith
    rw [inner_add_right, inner_smul_right, inner_smul_right, hi1, hi2]; linarith

private lemma span_singleton_realizes_slope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y u₁ : E} (hx : x ∉ W) (hy : y ∉ W)
    (hu₁_W : u₁ ∈ Wᗮ) (hu₁_norm : ‖u₁‖ = 1)
    {rx ry c : ℝ} (hrx0 : 0 ≤ rx) (hrx1 : rx < 1) (hc : c = 1 ∨ c = -1)
    (hix : ⟪u₁, lsResid W x⟫ = ‖lsResid W x‖ * rx)
    (hiy : ⟪u₁, lsResid W y⟫ = ‖lsResid W y‖ * (ry * c)) :
    x ∉ W ⊔ (ℝ ∙ u₁) ∧
    rSquared (residSubspace W (ℝ ∙ u₁)) (lsResid W x) = rx ^ 2 ∧
    rSquared (residSubspace W (ℝ ∙ u₁)) (lsResid W y) = ry ^ 2 ∧
    olsPartialSlope (W ⊔ (ℝ ∙ u₁)) x y =
      (‖lsResid W y‖ / ‖lsResid W x‖) *
        ((vecCorr (lsResid W x) (lsResid W y) - c * rx * ry) / (1 - rx ^ 2)) := by
  set x' := lsResid W x; set y' := lsResid W y
  have hxne : x' ≠ 0 := mt lsResid_eq_zero_iff.mp hx
  have hxn : ‖x'‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
  have hyn : ‖y'‖ ≠ 0 := norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hy)
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hres_eq : residSubspace W (ℝ ∙ u₁) = ℝ ∙ u₁ := by
    apply le_antisymm
    · rintro z hz; obtain ⟨w, hw, rfl⟩ := mem_residSubspace_iff.mp hz
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [lsResid_smul, lsResid_eq_orthogonal_starProjection,
        Submodule.starProjection_eq_self_iff.mpr hu₁_W]
      exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine mem_residSubspace_iff.mpr ⟨u₁, Submodule.mem_span_singleton_self u₁, ?_⟩
      rw [lsResid_eq_orthogonal_starProjection, Submodule.starProjection_eq_self_iff.mpr hu₁_W]
  have hx'_notMem : x' ∉ ℝ ∙ u₁ := by
    intro hmem; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hnorm_t : |t| = ‖x'‖ := by
      have := congrArg norm ht; rwa [norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one] at this
    have hinner_t : ⟪u₁, x'⟫ = t := by
      rw [← ht, inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm]; ring
    have ht_eq : t = |t| * rx := by nth_rw 1 [← hinner_t]; rw [hix, ← hnorm_t]
    have ht_pos : 0 < |t| := hnorm_t.symm ▸ norm_pos_iff.mpr hxne
    have ht_lt : |t| * rx < |t| := by nlinarith
    have habs_t : |t| = t := abs_of_nonneg (by nlinarith [abs_nonneg t])
    linarith
  have hproj_x' : lsProj (ℝ ∙ u₁) x' = (‖x'‖ * rx) • u₁ := by
    rw [lsProj_def, Submodule.starProjection_singleton]; simp [hix, hu₁_norm]
  have hproj_y' : lsProj (ℝ ∙ u₁) y' = (‖y'‖ * (ry * c)) • u₁ := by
    rw [lsProj_def, Submodule.starProjection_singleton]; simp [hiy, hu₁_norm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hxsup; apply hx'_notMem
    rw [← sup_residSubspace_eq_sup, hres_eq] at hxsup
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hxsup
    have h0 : lsResid W x = lsResid W (w + u) := congrArg (lsResid W) hwu.symm
    rw [lsResid_add, lsResid_of_mem hw, zero_add] at h0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [lsResid_smul, lsResid_eq_orthogonal_starProjection W u₁,
      Submodule.starProjection_eq_self_iff.mpr hu₁_W] at h0
    dsimp [x']; rw [h0]; exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
  · rw [hres_eq, rSquared_def, hproj_x', norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one,
      sq_abs, mul_pow]; field_simp [hxn]
  · rw [hres_eq, rSquared_def, hproj_y', norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one,
      sq_abs, mul_pow, mul_pow, hc2, mul_one]; field_simp [hyn]
  · rw [← olsPartialSlope_residSubspace_eq, hres_eq]
    change olsPartialSlope (ℝ ∙ u₁) x' y' = _
    rw [olsPartialSlope_def, lsResid_def, lsResid_def, hproj_x', hproj_y']
    have hxy : ⟪x', y'⟫ = ‖x'‖ * ‖y'‖ * vecCorr x' y' := by
      rw [vecCorr_def]; field_simp [hxn, hyn]
    have hix' : ⟪x', u₁⟫ = ‖x'‖ * rx := by rw [real_inner_comm]; exact hix
    have hinner_res : ⟪x' - (‖x'‖ * rx) • u₁, y' - (‖y'‖ * (ry * c)) • u₁⟫ =
        ‖x'‖ * ‖y'‖ * (vecCorr x' y' - c * rx * ry) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm, hxy, hix', hiy]
      ring
    have hnorm_res : ‖x' - (‖x'‖ * rx) • u₁‖ ^ 2 = ‖x'‖ ^ 2 * (1 - rx ^ 2) := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu₁_norm,
        mul_one, sq_abs, mul_pow, hix']; ring
    rw [hinner_res, hnorm_res]; field_simp [hxn, hyn]

private lemma interior_attaining_realizable {ρ ryBar rx : ℝ} (hρ_sq : ρ ^ 2 ≤ 1)
    (hρ_int : ρ ^ 2 + ryBar ^ 2 ≤ 1) (hρ : ρ < -ryBar) (hry0 : 0 ≤ ryBar)
    (hrx_eq : rx = (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar) :
    rx ^ 2 + ryBar ^ 2 + ρ ^ 2 + 2 * ρ * rx * ryBar ≤ 1 := by
  by_cases hry0' : ryBar = 0
  · subst hry0'
    have hrx0 : rx = 0 := by rw [hrx_eq, div_zero]
    rw [hrx0]
    linarith
  · have hry_pos : 0 < ryBar := lt_of_le_of_ne hry0 (Ne.symm hry0')
    obtain ⟨hr0, _, hquad, _⟩ := rStar_quad_props hρ hry_pos
    subst hrx_eq; set a := -ρ; have ha : ryBar < a := by linarith
    set d := √(a ^ 2 - ryBar ^ 2)
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 = a ^ 2 - ryBar ^ 2 := Real.sq_sqrt (by nlinarith)
    have hr_prod : ((-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar) * (a + d) = ryBar := by
      have h1 : (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar = (a - d) / ryBar := by
        rw [show ρ ^ 2 - ryBar ^ 2 = a ^ 2 - ryBar ^ 2 by dsimp [a]; ring]
      rw [h1, div_mul_eq_mul_div, div_eq_iff hry_pos.ne']; nlinarith
    generalize (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar = r at hr0 hquad hr_prod ⊢
    have hrel : r ^ 2 + ryBar ^ 2 + ρ ^ 2 + 2 * ρ * r * ryBar =
        r ^ 2 * (1 - ryBar ^ 2) + ρ ^ 2 := by linear_combination ryBar * hquad
    have ha_sq : a ^ 2 = ρ ^ 2 := by dsimp [a]; ring
    have had_pos : 0 < a + d := by linarith
    have hkey : ryBar ^ 2 * (1 - ryBar ^ 2) ≤ (1 - ρ ^ 2) * (a + d) ^ 2 := by
      have hid : a ^ 2 * (1 - a ^ 2) - ryBar ^ 2 * (1 - ryBar ^ 2) =
          (a ^ 2 - ryBar ^ 2) * (1 - (a ^ 2 + ryBar ^ 2)) := by ring
      have h1 : 0 ≤ (a ^ 2 - ryBar ^ 2) * (1 - (a ^ 2 + ryBar ^ 2)) :=
        mul_nonneg (by nlinarith) (by linarith only [hρ_int, ha_sq])
      have h2 : a ^ 2 * (1 - ρ ^ 2) ≤ (a + d) ^ 2 * (1 - ρ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hρ_sq)
      linarith only [hid, h1, h2, ha_sq]
    have hmul : r ^ 2 * (1 - ryBar ^ 2) * (a + d) ^ 2 ≤ (1 - ρ ^ 2) * (a + d) ^ 2 := by
      calc r ^ 2 * (1 - ryBar ^ 2) * (a + d) ^ 2 = (r * (a + d)) ^ 2 * (1 - ryBar ^ 2) := by ring
        _ = ryBar ^ 2 * (1 - ryBar ^ 2) := by rw [hr_prod]
        _ ≤ (1 - ρ ^ 2) * (a + d) ^ 2 := hkey
    have hr_bound : r ^ 2 * (1 - ryBar ^ 2) ≤ 1 - ρ ^ 2 :=
      le_of_mul_le_mul_right hmul (sq_pos_of_pos had_pos)
    linarith only [hrel, hr_bound]

/-- Sharp attainability of `ciUpperBound` in `E` (Section 4): whenever
`Module.finrank ℝ W + 4 ≤ Module.finrank ℝ E` and `(Bx, By)` lies in the correlation-realizable
regime, there exists a confounder subspace `U` achieving `olsPartialSlope (W ⊔ U) x y =
ciUpperBound ...` with `rSquared (W ⊔ U) x ≤ Bx` and `rSquared (W ⊔ U) y ≤ By`. -/
theorem exists_confounder_eq_ciUpperBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y : E} (hx : x ∉ W) (hy : y ∉ W)
    (hdim : Module.finrank ℝ W + 4 ≤ Module.finrank ℝ E)
    {Bx By : ℝ} (hBx0 : rSquared W x ≤ Bx) (hBx1 : Bx < 1)
    (hBy0 : rSquared W y ≤ By)
    (hreal : (Bx - rSquared W x) / (1 - rSquared W x) +
        (By - rSquared W y) / (1 - rSquared W y) +
        vecCorr (lsResid W x) (lsResid W y) ^ 2 +
        2 * vecCorr (lsResid W x) (lsResid W y) *
          √((Bx - rSquared W x) / (1 - rSquared W x)) *
          √((By - rSquared W y) / (1 - rSquared W y)) ≤ 1)
    (hreal_int : vecCorr (lsResid W x) (lsResid W y) <
          -√((By - rSquared W y) / (1 - rSquared W y)) ∧
        (-vecCorr (lsResid W x) (lsResid W y) -
            √(vecCorr (lsResid W x) (lsResid W y) ^ 2 -
              (By - rSquared W y) / (1 - rSquared W y))) /
          √((By - rSquared W y) / (1 - rSquared W y)) <
          √((Bx - rSquared W x) / (1 - rSquared W x)) →
        vecCorr (lsResid W x) (lsResid W y) ^ 2 +
          (By - rSquared W y) / (1 - rSquared W y) ≤ 1) :
    ∃ U : Submodule ℝ E,
      x ∉ W ⊔ U ∧ rSquared (W ⊔ U) x ≤ Bx ∧ rSquared (W ⊔ U) y ≤ By ∧
      olsPartialSlope (W ⊔ U) x y =
        ciUpperBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) Bx By := by
  set x' := lsResid W x; set y' := lsResid W y
  have hxne : x' ≠ 0 := mt lsResid_eq_zero_iff.mp hx
  have hyne : y' ≠ 0 := mt lsResid_eq_zero_iff.mp hy
  have hxn : ‖x'‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
  have hyn : ‖y'‖ ≠ 0 := norm_ne_zero_iff.mpr hyne
  set ρ := vecCorr x' y'
  have hρ_sq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_vecCorr_le_one x' y')]
  set rxBar := √((Bx - rSquared W x) / (1 - rSquared W x))
  set ryBar := √((By - rSquared W y) / (1 - rSquared W y))
  have hdx : 0 < 1 - rSquared W x := sub_pos.mpr (rSquared_lt_one_of_notMem hx)
  have hdy : 0 < 1 - rSquared W y := sub_pos.mpr (rSquared_lt_one_of_notMem hy)
  have hrxBar0 : 0 ≤ rxBar := Real.sqrt_nonneg _
  have hryBar0 : 0 ≤ ryBar := Real.sqrt_nonneg _
  have hrxBar2 : rxBar ^ 2 = (Bx - rSquared W x) / (1 - rSquared W x) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hBx0) hdx.le)
  have hryBar2 : ryBar ^ 2 = (By - rSquared W y) / (1 - rSquared W y) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hBy0) hdy.le)
  have hrxBar1 : rxBar < 1 := by rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hdx]; linarith
  obtain ⟨rx, hrx_mem, hcore, hbranch⟩ := exists_attaining_rx hrxBar0 hryBar0
  have hrx1 : rx < 1 := lt_of_le_of_lt hrx_mem.2 hrxBar1
  have hreal' : rx ^ 2 + ryBar ^ 2 + ρ ^ 2 - 2 * (-1) * ρ * rx * ryBar ≤ 1 := by
    have hquad : rx ^ 2 + ryBar ^ 2 + ρ ^ 2 + 2 * ρ * rx * ryBar ≤ 1 := by
      rcases hbranch with rfl | ⟨hρ_lt, hstar_lt, hrx_eq⟩
      · linarith [hreal, hrxBar2, hryBar2]
      · have hρ_int : ρ ^ 2 + ryBar ^ 2 ≤ 1 := by
          rw [hryBar2]; apply hreal_int; rw [← hryBar2]; exact ⟨hρ_lt, hstar_lt⟩
        exact interior_attaining_realizable hρ_sq hρ_int hρ_lt hryBar0 hrx_eq
    linarith
  set v₁ : E := ‖x'‖⁻¹ • x'; set yHat : E := ‖y'‖⁻¹ • y'
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hxne)),
      inv_mul_cancel₀ hxn]
  have hyHat_norm : ‖yHat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hyne)),
      inv_mul_cancel₀ hyn]
  have hv₁_yHat : ⟪v₁, yHat⟫ = ρ := by
    dsimp [v₁, yHat, ρ]; rw [real_inner_smul_left, real_inner_smul_right, vecCorr_def]
    field_simp [hxn, hyn]
  obtain ⟨v₂, v₃, hv₂_W, hv₃_W, hv₂_norm, hv₃_norm, h12, h13, h23, hyHat_decomp⟩ :=
    exists_ortho_frame_in_orth hdim (Wᗮ.smul_mem _ (lsResid_mem_orthogonal W x))
      (Wᗮ.smul_mem _ (lsResid_mem_orthogonal W y)) hv₁_norm hyHat_norm
  rw [hv₁_yHat] at hyHat_decomp
  obtain ⟨u₁, hu₁_W, hu₁_norm, hu₁_v₁, hu₁_yHat⟩ :=
    exists_unit_realizing_corrs (Wᗮ.smul_mem _ (lsResid_mem_orthogonal W x)) hv₂_W hv₃_W
      hv₁_norm hv₂_norm hv₃_norm h12 h13 h23 hρ_sq (by nlinarith [hrx_mem.1]) (Or.inr rfl) hreal'
  have hix : ⟪u₁, x'⟫ = ‖x'‖ * rx := by
    have hx_eq : x' = ‖x'‖ • v₁ := by dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ hxn, one_smul]
    conv_lhs => rw [hx_eq]; rw [inner_smul_right, hu₁_v₁]
  have hiy : ⟪u₁, y'⟫ = ‖y'‖ * (ryBar * (-1)) := by
    have hy_eq : y' = ‖y'‖ • yHat := by dsimp [yHat]; rw [smul_smul, mul_inv_cancel₀ hyn, one_smul]
    conv_lhs => rw [hy_eq]
    rw [inner_smul_right, show yHat = ρ • v₁ + √(1 - ρ ^ 2) • v₂ from hyHat_decomp, hu₁_yHat]
  obtain ⟨hxU, hUx, hUy, hslope⟩ :=
    span_singleton_realizes_slope hx hy hu₁_W hu₁_norm hrx_mem.1 hrx1 (Or.inr rfl) hix hiy
  refine ⟨ℝ ∙ u₁, hxU, ?_, ?_, ?_⟩
  · rw [rSquared_residSubspace_lsResid _ hx] at hUx
    have hle : rx ^ 2 ≤ rxBar ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hrx_mem.1, abs_of_nonneg hrxBar0]; exact hrx_mem.2)
    rw [hrxBar2] at hle
    have := (div_le_div_iff_of_pos_right hdx).mp (by linarith :
      (rSquared (W ⊔ ℝ ∙ u₁) x - rSquared W x) / (1 - rSquared W x) ≤
        (Bx - rSquared W x) / (1 - rSquared W x))
    linarith
  · rw [rSquared_residSubspace_lsResid _ hy, hryBar2] at hUy
    have := (div_left_inj₀ hdy.ne').mp hUy; linarith
  · rw [ciUpperBound_def, hslope, hcore]; ring

/-- Sharp attainability of `ciLowerBound` in `E` (Section 4): symmetric counterpart to
`exists_confounder_eq_ciUpperBound`. -/
theorem exists_confounder_eq_ciLowerBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y : E} (hx : x ∉ W) (hy : y ∉ W)
    (hdim : Module.finrank ℝ W + 4 ≤ Module.finrank ℝ E)
    {Bx By : ℝ} (hBx0 : rSquared W x ≤ Bx) (hBx1 : Bx < 1)
    (hBy0 : rSquared W y ≤ By)
    (hreal : (Bx - rSquared W x) / (1 - rSquared W x) +
        (By - rSquared W y) / (1 - rSquared W y) +
        vecCorr (lsResid W x) (lsResid W y) ^ 2 -
        2 * vecCorr (lsResid W x) (lsResid W y) *
          √((Bx - rSquared W x) / (1 - rSquared W x)) *
          √((By - rSquared W y) / (1 - rSquared W y)) ≤ 1)
    (hreal_int : -vecCorr (lsResid W x) (lsResid W y) <
          -√((By - rSquared W y) / (1 - rSquared W y)) ∧
        (vecCorr (lsResid W x) (lsResid W y) -
            √(vecCorr (lsResid W x) (lsResid W y) ^ 2 -
              (By - rSquared W y) / (1 - rSquared W y))) /
          √((By - rSquared W y) / (1 - rSquared W y)) <
          √((Bx - rSquared W x) / (1 - rSquared W x)) →
        vecCorr (lsResid W x) (lsResid W y) ^ 2 +
          (By - rSquared W y) / (1 - rSquared W y) ≤ 1) :
    ∃ U : Submodule ℝ E,
      x ∉ W ⊔ U ∧ rSquared (W ⊔ U) x ≤ Bx ∧ rSquared (W ⊔ U) y ≤ By ∧
      olsPartialSlope (W ⊔ U) x y =
        ciLowerBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) Bx By := by
  have hy_neg : -y ∉ W := fun h ↦ hy (by simpa using W.neg_mem h)
  have hresid_neg : lsResid W (-y) = -lsResid W y := by
    rw [lsResid_eq_orthogonal_starProjection, map_neg, ← lsResid_eq_orthogonal_starProjection]
  have hnorm_neg : ‖lsResid W (-y)‖ = ‖lsResid W y‖ := by rw [hresid_neg, norm_neg]
  have hcorr_neg : vecCorr (lsResid W x) (lsResid W (-y)) =
      -vecCorr (lsResid W x) (lsResid W y) := by
    rw [hresid_neg, vecCorr_def, vecCorr_def, inner_neg_right, norm_neg]; ring
  have hr2W_neg : rSquared W (-y) = rSquared W y := by
    rw [rSquared_def, rSquared_def, lsProj_def, lsProj_def, map_neg, norm_neg, norm_neg]
  have hreal_neg : (Bx - rSquared W x) / (1 - rSquared W x) +
      (By - rSquared W (-y)) / (1 - rSquared W (-y)) +
      vecCorr (lsResid W x) (lsResid W (-y)) ^ 2 +
      2 * vecCorr (lsResid W x) (lsResid W (-y)) *
        √((Bx - rSquared W x) / (1 - rSquared W x)) *
        √((By - rSquared W (-y)) / (1 - rSquared W (-y))) ≤ 1 := by
    rw [hr2W_neg, hcorr_neg]; linarith
  have hreal_int_neg : vecCorr (lsResid W x) (lsResid W (-y)) <
        -√((By - rSquared W (-y)) / (1 - rSquared W (-y))) ∧
      (-vecCorr (lsResid W x) (lsResid W (-y)) -
          √(vecCorr (lsResid W x) (lsResid W (-y)) ^ 2 -
            (By - rSquared W (-y)) / (1 - rSquared W (-y)))) /
        √((By - rSquared W (-y)) / (1 - rSquared W (-y))) <
        √((Bx - rSquared W x) / (1 - rSquared W x)) →
      vecCorr (lsResid W x) (lsResid W (-y)) ^ 2 +
        (By - rSquared W (-y)) / (1 - rSquared W (-y)) ≤ 1 := by
    rw [hr2W_neg, hcorr_neg, neg_sq, neg_neg]; exact hreal_int
  obtain ⟨U, hxU, hUx, hUy, hslope⟩ :=
    exists_confounder_eq_ciUpperBound hx hy_neg hdim hBx0 hBx1
      (by rwa [hr2W_neg]) hreal_neg hreal_int_neg
  have hr2WU_neg : rSquared (W ⊔ U) (-y) = rSquared (W ⊔ U) y := by
    rw [rSquared_def, rSquared_def, lsProj_def, lsProj_def, map_neg, norm_neg, norm_neg]
  have hslope_neg : olsPartialSlope (W ⊔ U) x (-y) = -olsPartialSlope (W ⊔ U) x y := by
    rw [olsPartialSlope_def, olsPartialSlope_def,
      lsResid_eq_orthogonal_starProjection (W ⊔ U) (-y), map_neg,
      ← lsResid_eq_orthogonal_starProjection, inner_neg_right]; ring
  refine ⟨U, hxU, hUx, by rwa [hr2WU_neg] at hUy, ?_⟩
  rw [hslope_neg, hnorm_neg, hcorr_neg, hr2W_neg, ciUpperBound_def] at hslope
  rw [ciLowerBound_def, ciLowerCore_def]; linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 5)`: exhibits a nontrivial baseline subspace `W`
(`Module.finrank ℝ W = 1`), treatment and response vectors `x, y ∉ W`, and upper bounds
`Bx = By = 3 / 5 < 1` jointly satisfying every hypothesis of `exists_confounder_eq_ciUpperBound`
and `exists_confounder_eq_ciLowerBound`, with two explicit unmeasured confounder subspaces `U_lo`
and `U_hi` attaining strictly separated lower and upper confounding bounds. -/
theorem exists_intended_domain_confoundingInterval_witness :
    ∃ (W U_lo U_hi : Submodule ℝ (EuclideanSpace ℝ (Fin 5)))
      (x y : EuclideanSpace ℝ (Fin 5)),
      Module.finrank ℝ W = 1 ∧
      Module.finrank ℝ W + 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) ∧
      x ∉ W ⊔ U_lo ∧ x ∉ W ⊔ U_hi ∧ y ∉ W ∧
      0 < rSquared W x ∧ rSquared (W ⊔ U_lo) x ≤ 3 / 5 ∧ rSquared (W ⊔ U_hi) x ≤ 3 / 5 ∧
      0 < rSquared W y ∧ rSquared (W ⊔ U_lo) y ≤ 3 / 5 ∧ rSquared (W ⊔ U_hi) y ≤ 3 / 5 ∧
      olsPartialSlope (W ⊔ U_lo) x y =
        ciLowerBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) (3 / 5) (3 / 5) ∧
      olsPartialSlope (W ⊔ U_hi) x y =
        ciUpperBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) (3 / 5) (3 / 5) ∧
      olsPartialSlope (W ⊔ U_lo) x y < olsPartialSlope (W ⊔ U_hi) x y := by
  let e : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun i ↦ EuclideanSpace.single i 1
  have he_norm (i : Fin 5) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have he_inner {i j : Fin 5} (hij : i ≠ j) : ⟪e i, e j⟫ = 0 := by
    simp [e, EuclideanSpace.inner_single_left, hij]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 5)) := ℝ ∙ e 0
  let x : EuclideanSpace ℝ (Fin 5) := e 0 + e 1
  let y : EuclideanSpace ℝ (Fin 5) := e 0 + e 2
  have he0_ne : e 0 ≠ 0 := by
    intro h; have := congrArg norm h; rw [he_norm 0, norm_zero] at this; norm_num at this
  have hfinW : Module.finrank ℝ W = 1 := finrank_span_singleton he0_ne
  have hdim : Module.finrank ℝ W + 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    rw [hfinW, finrank_euclideanSpace_fin]
  have hprojW (v : EuclideanSpace ℝ (Fin 5)) : lsProj W v = ⟪e 0, v⟫ • e 0 := by
    rw [lsProj_def, Submodule.starProjection_singleton]; simp [he_norm 0]
  have hproj_x : lsProj W x = e 0 := by
    rw [hprojW, inner_add_right, real_inner_self_eq_norm_sq, he_norm 0,
      he_inner (by decide : (0 : Fin 5) ≠ 1)]
    simp
  have hproj_y : lsProj W y = e 0 := by
    rw [hprojW, inner_add_right, real_inner_self_eq_norm_sq, he_norm 0,
      he_inner (by decide : (0 : Fin 5) ≠ 2)]
    simp
  have hres_x : lsResid W x = e 1 := by rw [lsResid_def, hproj_x]; dsimp [x]; abel
  have hres_y : lsResid W y = e 2 := by rw [lsResid_def, hproj_y]; dsimp [y]; abel
  have hxW : x ∉ W := by
    rw [← lsResid_eq_zero_iff, hres_x]
    intro h; have := congrArg norm h; rw [he_norm 1, norm_zero] at this; norm_num at this
  have hyW : y ∉ W := by
    rw [← lsResid_eq_zero_iff, hres_y]
    intro h; have := congrArg norm h; rw [he_norm 2, norm_zero] at this; norm_num at this
  have hnorm_x_sq : ‖x‖ ^ 2 = 2 := by
    dsimp [x]; rw [norm_add_sq_real, he_norm 0, he_norm 1, he_inner (by decide)]; norm_num
  have hnorm_y_sq : ‖y‖ ^ 2 = 2 := by
    dsimp [y]; rw [norm_add_sq_real, he_norm 0, he_norm 2, he_inner (by decide)]; norm_num
  have hr2Wx : rSquared W x = 1 / 2 := by
    rw [rSquared_def, hproj_x, he_norm 0, hnorm_x_sq]; norm_num
  have hr2Wy : rSquared W y = 1 / 2 := by
    rw [rSquared_def, hproj_y, he_norm 0, hnorm_y_sq]; norm_num
  have hcorr : vecCorr (lsResid W x) (lsResid W y) = 0 := by
    rw [hres_x, hres_y, vecCorr_def, he_inner (by decide)]; simp
  have hBx0 : rSquared W x ≤ 3 / 5 := by rw [hr2Wx]; norm_num
  have hBy0 : rSquared W y ≤ 3 / 5 := by rw [hr2Wy]; norm_num
  have hreal_hi : (3 / 5 - rSquared W x) / (1 - rSquared W x) +
      (3 / 5 - rSquared W y) / (1 - rSquared W y) +
      vecCorr (lsResid W x) (lsResid W y) ^ 2 +
      2 * vecCorr (lsResid W x) (lsResid W y) *
        √((3 / 5 - rSquared W x) / (1 - rSquared W x)) *
        √((3 / 5 - rSquared W y) / (1 - rSquared W y)) ≤ 1 := by
    rw [hr2Wx, hr2Wy, hcorr]; norm_num
  have hreal_lo : (3 / 5 - rSquared W x) / (1 - rSquared W x) +
      (3 / 5 - rSquared W y) / (1 - rSquared W y) +
      vecCorr (lsResid W x) (lsResid W y) ^ 2 -
      2 * vecCorr (lsResid W x) (lsResid W y) *
        √((3 / 5 - rSquared W x) / (1 - rSquared W x)) *
        √((3 / 5 - rSquared W y) / (1 - rSquared W y)) ≤ 1 := by
    rw [hr2Wx, hr2Wy, hcorr]; norm_num
  have hint_hi : vecCorr (lsResid W x) (lsResid W y) <
        -√((3 / 5 - rSquared W y) / (1 - rSquared W y)) ∧
      (-vecCorr (lsResid W x) (lsResid W y) -
          √(vecCorr (lsResid W x) (lsResid W y) ^ 2 -
            (3 / 5 - rSquared W y) / (1 - rSquared W y))) /
        √((3 / 5 - rSquared W y) / (1 - rSquared W y)) <
        √((3 / 5 - rSquared W x) / (1 - rSquared W x)) →
      vecCorr (lsResid W x) (lsResid W y) ^ 2 +
        (3 / 5 - rSquared W y) / (1 - rSquared W y) ≤ 1 := by
    intro _; rw [hr2Wy, hcorr]; norm_num
  have hint_lo : -vecCorr (lsResid W x) (lsResid W y) <
        -√((3 / 5 - rSquared W y) / (1 - rSquared W y)) ∧
      (vecCorr (lsResid W x) (lsResid W y) -
          √(vecCorr (lsResid W x) (lsResid W y) ^ 2 -
            (3 / 5 - rSquared W y) / (1 - rSquared W y))) /
        √((3 / 5 - rSquared W y) / (1 - rSquared W y)) <
        √((3 / 5 - rSquared W x) / (1 - rSquared W x)) →
      vecCorr (lsResid W x) (lsResid W y) ^ 2 +
        (3 / 5 - rSquared W y) / (1 - rSquared W y) ≤ 1 := by
    intro _; rw [hr2Wy, hcorr]; norm_num
  obtain ⟨U_hi, hxU_hi, hUx_hi, hUy_hi, hslope_hi⟩ :=
    exists_confounder_eq_ciUpperBound hxW hyW hdim hBx0 (by norm_num) hBy0 hreal_hi hint_hi
  obtain ⟨U_lo, hxU_lo, hUx_lo, hUy_lo, hslope_lo⟩ :=
    exists_confounder_eq_ciLowerBound hxW hyW hdim hBx0 (by norm_num) hBy0 hreal_lo hint_lo
  refine ⟨W, U_lo, U_hi, x, y, hfinW, hdim, hxU_lo, hxU_hi, hyW,
    by rw [hr2Wx]; norm_num, hUx_lo, hUx_hi,
    by rw [hr2Wy]; norm_num, hUy_lo, hUy_hi, hslope_lo, hslope_hi, ?_⟩
  rw [hslope_lo, hslope_hi, hcorr, hres_x, hres_y, he_norm 1, he_norm 2, hr2Wx, hr2Wy,
    ciLowerBound_def, ciUpperBound_def, ciLowerCore_def]
  have hfrac : (3 / 5 - (1 / 2 : ℝ)) / (1 - 1 / 2) = 1 / 5 := by norm_num
  have hcore : ciUpperCore 0 (√(1 / 5)) (√(1 / 5)) = 1 / 4 := by
    rw [ciUpperCore_def]
    have hnot : ¬ ((0 : ℝ) < -√(1 / 5) ∧
        (-0 - √(0 ^ 2 - (√(1 / 5)) ^ 2)) / √(1 / 5) < √(1 / 5)) := by
      intro h
      have hpos : 0 < √(1 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      linarith [h.1]
    simp only [hnot, ↓reduceIte]
    rw [Real.mul_self_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hfrac, neg_zero, hcore]
  norm_num

end SensitivityAndSharpness

end Papers.arxiv_2508_08412
