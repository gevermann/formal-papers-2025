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

public import Papers.arxiv_2508_08412.PartialDetermination

/-!
# Confounding Intervals, Omitted-Variable Bias Formulas, and Soundness Bounds

Formalization of the confounding interval (CI) algorithm, exact omitted-variable bias (OVB)
decompositions, and partial-identification soundness theorems from Knaeble and Hughes
(`arXiv:2508.08412v1`, Sections 2.4, 2.6, 3, and 4).

## Main declarations

- `Papers.arxiv_2508_08412.olsPartialSlope_eq_formula`,
  `Papers.arxiv_2508_08412.olsPartialSlope_eq_frank_formula`,
  `Papers.arxiv_2508_08412.olsPartialSlope_bot_sub_span_singleton`,
  `Papers.arxiv_2508_08412.olsPartialSlope_sub_sq_eq_cinelli_hazlett`: exact multivariate OVB
  formula, Frank's zero-baseline special case,
  single-confounder OVB decomposition, and Cinelli–Hazlett squared-bias
  identity.
- `Papers.arxiv_2508_08412.rCoeff_residSubspace_lsResid_le`: partial correlation upper bound
  derived from Corollary 2.4.
- `Papers.arxiv_2508_08412.ciUpperCore`, `Papers.arxiv_2508_08412.ciLowerCore`,
  `Papers.arxiv_2508_08412.ciUpperBound`, `Papers.arxiv_2508_08412.ciLowerBound`,
  `Papers.arxiv_2508_08412.confoundingInterval`,
  `Papers.arxiv_2508_08412.practicalSignificanceRegion`: Knaeble–Osting–Abramson confounding
  interval algorithm and practical-significance region.
- `Papers.arxiv_2508_08412.ciLowerBound_le_olsPartialSlope_residSubspace_le_ciUpperBound`,
  `Papers.arxiv_2508_08412.ciLowerBound_le_olsPartialSlope_le_ciUpperBound`,
  `Papers.arxiv_2508_08412.mem_confoundingInterval`: main partial-identification soundness
  theorems.

## Source correspondence

From `main.tex` (`arXiv:2508.08412v1`, Sections 2.4, 2.6, 3, 4):

- Section 2.4 (`\label{CI}`, Eq. `(\ref{LU})`), Section 2.6 (`\label{summary}`,
  Eq. `(\ref{partialinterval})`): `ciUpperCore`, `ciLowerCore`, `ciUpperBound`, `ciLowerBound`,
  `confoundingInterval`, `practicalSignificanceRegion`,
  `ciLowerBound_le_olsPartialSlope_residSubspace_le_ciUpperBound`,
  `ciLowerBound_le_olsPartialSlope_le_ciUpperBound`, `mem_confoundingInterval`.
- Section 3, Eqs. `(\ref{contoura})`–`(\ref{contourb})`: `practicalSignificanceRegion`.
- Section 4, Eq. `(\ref{simple})`: `olsPartialSlope_bot_sub_span_singleton`.
- Section 4, Eq. `(\ref{Cin})`: `olsPartialSlope_sub_sq_eq_cinelli_hazlett`.
- Section 4, Eq. `(\ref{Franki})`: `olsPartialSlope_eq_frank_formula`,
  `olsPartialSlope_eq_frank_vecCorr`.
- Section 4, Eq. `(\ref{form})`: `olsPartialSlope_eq_formula`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_08412

/-! ### Exact Omitted-Variable Slope Decompositions -/

section OVBFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rCoeff_mul_vecCorr_lsProj (V : Submodule ℝ E) (x y : E) :
    rCoeff V x * rCoeff V y * vecCorr (lsProj V x) (lsProj V y) =
      ⟪lsProj V x, lsProj V y⟫ / (‖x‖ * ‖y‖) := by
  rw [rCoeff_eq_norm_div_norm, rCoeff_eq_norm_div_norm, vecCorr_def]
  by_cases hx : ‖lsProj V x‖ = 0
  · simp [norm_eq_zero.mp hx]
  · by_cases hy : ‖lsProj V y‖ = 0
    · simp [norm_eq_zero.mp hy]
    · field_simp [hx, hy]

/-- Frank (2000) / Knaeble–Dutter (2017) zero-baseline slope formula (Eq. `(\ref{Franki})` in
`R`-correlation form): for `x ∉ U` and `y ≠ 0`,
$\beta_{x.y \mid U} = (\|y\| / \|x\|) \cdot (\rho(x, y) - R_{U; x} R_{U; y}
\rho(\hat{x}_U, \hat{y}_U)) / (1 - R^2_{U; x})$. -/
theorem olsPartialSlope_eq_frank_formula {U : Submodule ℝ E} {x y : E}
    (hx : x ∉ U) (hy : y ≠ 0) :
    olsPartialSlope U x y =
      (‖y‖ / ‖x‖) *
        ((vecCorr x y - rCoeff U x * rCoeff U y * vecCorr (lsProj U x) (lsProj U y)) /
          (1 - rSquared U x)) := by
  have hxne : x ≠ 0 := fun h ↦ hx (h ▸ U.zero_mem)
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hrn : ‖lsResid U x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hx)
  have hinner : ⟪lsResid U x, lsResid U y⟫ = ⟪x, y⟫ - ⟪lsProj U x, lsProj U y⟫ := by
    have hxy : ⟪x, y⟫ = ⟪lsResid U x, lsResid U y⟫ + ⟪lsProj U x, lsProj U y⟫ := by
      conv_lhs => rw [← lsResid_add_lsProj U x, ← lsResid_add_lsProj U y]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_lsResid_lsProj,
        inner_lsProj_lsResid]
      ring
    linarith
  have h1r2 : 1 - rSquared U x = ‖lsResid U x‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [rSquared_def, show ‖lsProj U x‖ ^ 2 = ‖x‖ ^ 2 - ‖lsResid U x‖ ^ 2 by
      linarith [norm_sq_eq_norm_sq_lsResid_add_lsProj U x]]
    field_simp [hxn]; ring
  rw [olsPartialSlope_def, hinner, rCoeff_mul_vecCorr_lsProj, vecCorr_def, h1r2]
  field_simp [hxn, hyn, hrn]

/-- Frank (2000) slope formula (Eq. `(\ref{Franki})`) expressed directly in terms of
$\rho(\hat{x}_U, x)$ and $\rho(\hat{x}_U, y)$ when $\hat{x}_U \ne 0$. -/
theorem olsPartialSlope_eq_frank_vecCorr {U : Submodule ℝ E} {x y : E}
    (hx : x ∉ U) (hy : y ≠ 0) (hproj : lsProj U x ≠ 0) :
    olsPartialSlope U x y =
      (‖y‖ / ‖x‖) *
        ((vecCorr x y - vecCorr (lsProj U x) x * vecCorr (lsProj U x) y) /
          (1 - vecCorr (lsProj U x) x ^ 2)) := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h ↦ hx (h ▸ U.zero_mem))
  have hpn : ‖lsProj U x‖ ≠ 0 := norm_ne_zero_iff.mpr hproj
  have hcx : vecCorr (lsProj U x) x = rCoeff U x := by
    rw [vecCorr_def, rCoeff_eq_norm_div_norm]
    have hix : ⟪lsProj U x, x⟫ = ‖lsProj U x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← sub_eq_zero, ← inner_sub_right, ← lsResid_def,
        inner_lsProj_lsResid]
    rw [hix]; field_simp [hxn, hpn]
  have hcy : vecCorr (lsProj U x) y = rCoeff U y * vecCorr (lsProj U x) (lsProj U y) := by
    rw [vecCorr_def, rCoeff_eq_norm_div_norm, vecCorr_def]
    have hiy : ⟪lsProj U x, y⟫ = ⟪lsProj U x, lsProj U y⟫ := by
      rw [← sub_eq_zero, ← inner_sub_right, ← lsResid_def, inner_lsProj_lsResid]
    rw [hiy]
    by_cases hpy : ‖lsProj U y‖ = 0
    · simp [norm_eq_zero.mp hpy]
    · field_simp [hpn, hpy]
  rw [olsPartialSlope_eq_frank_formula hx hy, hcx, hcy, rCoeff_sq]
  ring_nf

/-- Exact omitted-variable slope formula (Section 4, Eq. `(\ref{form})`): for `x ∉ W ⊔ U`
and `y ∉ W`,
$\beta_{x.y \mid W, U} = (\|r(y; W)\| / \|r(x; W)\|) \cdot
(\rho(r(x; W), r(y; W)) - R_{r(U; W); r(x; W)} R_{r(U; W); r(y; W)}
\rho(\hat{r(x; W)}_{r(U; W)}, \hat{r(y; W)}_{r(U; W)})) / (1 - R^2_{r(U; W); r(x; W)})$. -/
theorem olsPartialSlope_eq_formula {W U : Submodule ℝ E} {x y : E}
    (hx : x ∉ W ⊔ U) (hy : y ∉ W) :
    olsPartialSlope (W ⊔ U) x y =
      (‖lsResid W y‖ / ‖lsResid W x‖) *
        ((vecCorr (lsResid W x) (lsResid W y) -
            rCoeff (residSubspace W U) (lsResid W x) *
              rCoeff (residSubspace W U) (lsResid W y) *
              vecCorr (lsProj (residSubspace W U) (lsResid W x))
                (lsProj (residSubspace W U) (lsResid W y))) /
          (1 - rSquared (residSubspace W U) (lsResid W x))) := by
  have hx' : lsResid W x ∉ residSubspace W U := by
    intro hmem; apply hx
    rw [← sup_residSubspace_eq_sup, ← lsResid_add_lsProj W x]
    exact add_mem (Submodule.mem_sup_right hmem) (Submodule.mem_sup_left (lsProj_mem W x))
  rw [← olsPartialSlope_residSubspace_eq,
    olsPartialSlope_eq_frank_formula hx' (mt lsResid_eq_zero_iff.mp hy)]

/-- Single-confounder omitted-variable bias decomposition (Section 4, Eq. `(\ref{simple})`):
$\beta_{x.y} - \beta_{x.y \mid u_1} = \beta_{u_1.y \mid x} \beta_{x.u_1}$ whenever
`x ∉ ℝ ∙ u₁` and `u₁ ≠ 0`. -/
theorem olsPartialSlope_bot_sub_span_singleton {x y u₁ : E}
    (hx : x ∉ ℝ ∙ u₁) (hu : u₁ ≠ 0) :
    olsPartialSlope ⊥ x y - olsPartialSlope (ℝ ∙ u₁) x y =
      olsPartialSlope (ℝ ∙ x) u₁ y * olsPartialSlope ⊥ x u₁ := by
  have hxne : x ≠ 0 := fun h ↦ hx (h ▸ Submodule.zero_mem _)
  have hu_notMem : u₁ ∉ ℝ ∙ x := by
    intro hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have hc : c ≠ 0 := fun hc0 ↦ hu (by simp [hc0])
    exact hx (Submodule.mem_span_singleton.mpr ⟨c⁻¹, inv_smul_smul₀ hc x⟩)
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
  have hun : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hrxn : ‖lsResid (ℝ ∙ x) u₁‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hu_notMem)
  have hrun : ‖lsResid (ℝ ∙ u₁) x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hx)
  have hproj_span (a b : E) : lsProj (ℝ ∙ a) b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by
    rw [lsProj_def, Submodule.starProjection_singleton]; simp [div_eq_inv_mul]
  have hnorm_res (a b : E) (ha : ‖a‖ ≠ 0) :
      ‖lsResid (ℝ ∙ a) b‖ ^ 2 = (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / ‖a‖ ^ 2 := by
    have hpyth := norm_sq_eq_norm_sq_lsResid_add_lsProj (ℝ ∙ a) b
    rw [hproj_span, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hpyth
    have h1 : ‖lsResid (ℝ ∙ a) b‖ ^ 2 = ‖b‖ ^ 2 - (⟪a, b⟫ / ‖a‖ ^ 2) ^ 2 * ‖a‖ ^ 2 := by linarith
    rw [h1]; field_simp [ha]
  have hu₁x : ⟪u₁, x⟫ = ⟪x, u₁⟫ := real_inner_comm x u₁
  have hslope_u : olsPartialSlope (ℝ ∙ u₁) x y =
      (‖u₁‖ ^ 2 * ⟪x, y⟫ - ⟪x, u₁⟫ * ⟪u₁, y⟫) / (‖u₁‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u₁⟫ ^ 2) := by
    rw [olsPartialSlope_eq_inner_right_div, hnorm_res u₁ x hun, lsResid_def, hproj_span,
      inner_sub_left, real_inner_smul_left, hu₁x]
    field_simp [hun, hrun]
  have hslope_x : olsPartialSlope (ℝ ∙ x) u₁ y =
      (‖x‖ ^ 2 * ⟪u₁, y⟫ - ⟪x, u₁⟫ * ⟪x, y⟫) / (‖x‖ ^ 2 * ‖u₁‖ ^ 2 - ⟪x, u₁⟫ ^ 2) := by
    rw [olsPartialSlope_eq_inner_right_div, hnorm_res x u₁ hxn, lsResid_def, hproj_span,
      inner_sub_left, real_inner_smul_left]
    field_simp [hxn, hrxn]
  have hden : ‖x‖ ^ 2 * ‖u₁‖ ^ 2 - ⟪x, u₁⟫ ^ 2 ≠ 0 := by
    have hpos : 0 < ‖lsResid (ℝ ∙ x) u₁‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (mt lsResid_eq_zero_iff.mp hu_notMem))
    rw [hnorm_res x u₁ hxn] at hpos
    exact ((div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hxne))).mp hpos).ne'
  have hbot (b : E) : olsPartialSlope ⊥ x b = ⟪x, b⟫ / ‖x‖ ^ 2 := by
    simp [olsPartialSlope_def, lsResid_def, lsProj_def, Submodule.starProjection_bot]
  rw [hbot y, hbot u₁, hslope_u, hslope_x,
    show ‖u₁‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u₁⟫ ^ 2 = ‖x‖ ^ 2 * ‖u₁‖ ^ 2 - ⟪x, u₁⟫ ^ 2 by ring]
  field_simp [hxn, hden]
  ring

/-- Cinelli–Hazlett single-confounder squared omitted-variable bias identity
(Section 4, Eq. `(\ref{Cin})`): since $\mathrm{SE}(\hat{\beta}_{x.y \mid W})^2 \cdot \mathrm{df}
= \|r(y; x, W)\|^2 / \|r(x; W)\|^2$, for `x ∉ W ⊔ ℝ ∙ u₁` and `u₁ ∉ ℝ ∙ x ⊔ W`,
$(\beta_{x.y \mid W} - \beta_{x.y \mid W, u_1})^2 =
\frac{\rho(r(y; x, W), r(u_1; x, W))^2 \rho(r(x; W), r(u_1; W))^2}
{1 - \rho(r(x; W), r(u_1; W))^2} \cdot \frac{\|r(y; x, W)\|^2}{\|r(x; W)\|^2}$. -/
theorem olsPartialSlope_sub_sq_eq_cinelli_hazlett {W : Submodule ℝ E} {x y u₁ : E}
    (hx : x ∉ W ⊔ ℝ ∙ u₁) (hu : u₁ ∉ ℝ ∙ x ⊔ W) :
    (olsPartialSlope W x y - olsPartialSlope (W ⊔ ℝ ∙ u₁) x y) ^ 2 =
      vecCorr (lsResid (ℝ ∙ x ⊔ W) y) (lsResid (ℝ ∙ x ⊔ W) u₁) ^ 2 *
        vecCorr (lsResid W x) (lsResid W u₁) ^ 2 /
        (1 - vecCorr (lsResid W x) (lsResid W u₁) ^ 2) *
        (‖lsResid (ℝ ∙ x ⊔ W) y‖ ^ 2 / ‖lsResid W x‖ ^ 2) := by
  set x' := lsResid W x
  set y' := lsResid W y
  set u' := lsResid W u₁
  have hres_u : residSubspace W (ℝ ∙ u₁) = ℝ ∙ u' := by
    apply le_antisymm
    · rintro z hz; obtain ⟨w, hw, rfl⟩ := mem_residSubspace_iff.mp hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [lsResid_smul]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_residSubspace_iff.mpr ⟨u₁, Submodule.mem_span_singleton_self u₁, rfl⟩
  have hres_x : residSubspace W (ℝ ∙ x) = ℝ ∙ x' := by
    apply le_antisymm
    · rintro z hz; obtain ⟨w, hw, rfl⟩ := mem_residSubspace_iff.mp hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [lsResid_smul]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_residSubspace_iff.mpr ⟨x, Submodule.mem_span_singleton_self x, rfl⟩
  have hx' : x' ∉ ℝ ∙ u' := by
    intro hmem; apply hx
    rw [← sup_residSubspace_eq_sup, hres_u, ← lsResid_add_lsProj W x]
    exact add_mem (Submodule.mem_sup_right hmem) (Submodule.mem_sup_left (lsProj_mem W x))
  have hu'_ne : u' ≠ 0 := by
    intro h0; apply hu
    exact Submodule.mem_sup_right (lsResid_eq_zero_iff.mp h0)
  have hbot_w (b : E) : olsPartialSlope ⊥ x' (lsResid W b) = olsPartialSlope W x b := by
    simp [x', olsPartialSlope_def, lsResid_def, lsProj_def, Submodule.starProjection_bot]
  have hspan_u : olsPartialSlope (ℝ ∙ u') x' y' = olsPartialSlope (W ⊔ ℝ ∙ u₁) x y := by
    rw [← hres_u]; exact olsPartialSlope_residSubspace_eq W (ℝ ∙ u₁) x y
  have hdiff : olsPartialSlope W x y - olsPartialSlope (W ⊔ ℝ ∙ u₁) x y =
      olsPartialSlope (ℝ ∙ x') u' y' * olsPartialSlope ⊥ x' u' := by
    rw [← hbot_w y, ← hspan_u]
    exact olsPartialSlope_bot_sub_span_singleton hx' hu'_ne
  have hres_xw (z : E) : lsResid (ℝ ∙ x' : Submodule ℝ E) (lsResid W z) =
      lsResid (ℝ ∙ x ⊔ W) z := by
    rw [← hres_x, lsResid_lsResid_residSubspace, sup_comm]
  have hx'n : ‖x'‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h ↦ hx' (h ▸ Submodule.zero_mem _))
  have hu'n : ‖u'‖ ≠ 0 := norm_ne_zero_iff.mpr hu'_ne
  have hru_xw_ne : lsResid (ℝ ∙ x ⊔ W) u₁ ≠ 0 := mt lsResid_eq_zero_iff.mp hu
  have hru_n : ‖lsResid (ℝ ∙ x ⊔ W) u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hru_xw_ne
  have hnorm_ru_sq : ‖lsResid (ℝ ∙ x ⊔ W) u₁‖ ^ 2 =
      ‖u'‖ ^ 2 * (1 - vecCorr x' u' ^ 2) := by
    rw [← hres_xw u₁]
    have hpyth := norm_sq_eq_norm_sq_lsResid_add_lsProj (ℝ ∙ x') u'
    have hproj : lsProj (ℝ ∙ x') u' = (⟪x', u'⟫ / ‖x'‖ ^ 2) • x' := by
      rw [lsProj_def, Submodule.starProjection_singleton]; simp only [RCLike.ofReal_real_eq_id,
        id_eq, div_eq_inv_mul]
    rw [hproj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hpyth
    have h1 : ‖lsResid (ℝ ∙ x') u'‖ ^ 2 = ‖u'‖ ^ 2 - (⟪x', u'⟫ / ‖x'‖ ^ 2) ^ 2 * ‖x'‖ ^ 2 := by
      linarith
    rw [h1, vecCorr_def]
    field_simp [hx'n, hu'n]
  have h1_ne : 1 - vecCorr x' u' ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnorm_ru_sq
    exact hru_n (sq_eq_zero_iff.mp hnorm_ru_sq)
  by_cases hry0 : ‖lsResid (ℝ ∙ x ⊔ W) y‖ = 0
  · have hy_zero : lsResid (ℝ ∙ x ⊔ W) y = 0 := norm_eq_zero.mp hry0
    have hslope_zero : olsPartialSlope (ℝ ∙ x') u' y' = 0 := by
      rw [olsPartialSlope_def, hres_xw y, hy_zero, inner_zero_right, zero_div]
    rw [hdiff, hslope_zero, zero_mul, hry0]
    norm_num
  · rw [hdiff, mul_pow, olsPartialSlope_def, hres_xw u₁, hres_xw y,
      show olsPartialSlope ⊥ x' u' = ⟪x', u'⟫ / ‖x'‖ ^ 2 by
        simp [olsPartialSlope_def, lsResid_def, lsProj_def, Submodule.starProjection_bot],
      real_inner_comm (lsResid (ℝ ∙ x ⊔ W) y) (lsResid (ℝ ∙ x ⊔ W) u₁),
      vecCorr_def (lsResid (ℝ ∙ x ⊔ W) y) (lsResid (ℝ ∙ x ⊔ W) u₁)]
    conv_rhs =>
      arg 1; arg 1; arg 2
      rw [vecCorr_def x' u']
    field_simp [hx'n, hu'n, hru_n, hry0, h1_ne]
    rw [hnorm_ru_sq]
    ring

end OVBFormulas

/-! ### Partial Determination Bounds -/

section PartialDetermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Corollary 2.4: upper bound on $R_{r(U; W); r(z; W)}$ from
$R^2_{W, U; z} \le B$. -/
theorem rCoeff_residSubspace_lsResid_le {W U : Submodule ℝ E} {z : E} {B : ℝ}
    (hz : z ∉ W) (hB : rSquared (W ⊔ U) z ≤ B) :
    rCoeff (residSubspace W U) (lsResid W z) ≤ √((B - rSquared W z) / (1 - rSquared W z)) := by
  rw [rCoeff_def, rSquared_residSubspace_lsResid U hz]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 < 1 - rSquared W z := sub_pos.mpr (rSquared_lt_one_of_notMem hz)
  exact div_le_div_of_nonneg_right (sub_le_sub_right hB _) h1.le

end PartialDetermination

/-! ### Confounding Interval (CI) Algorithm and Soundness -/

section CIAlgorithm

/-- Core upper optimization bound of the Knaeble–Osting–Abramson CI algorithm maximizing
$(\rho - r_x r_y c) / (1 - r_x^2)$ over $r_x \in [0, \bar{r}_x]$, $r_y \in [0, \bar{r}_y]$, and
$c \in [-1, 1]$. -/
noncomputable def ciUpperCore (ρ rxBar ryBar : ℝ) : ℝ :=
  if ρ < -ryBar ∧ (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar < rxBar then
    (ρ - √(ρ ^ 2 - ryBar ^ 2)) / 2
  else
    (ρ + rxBar * ryBar) / (1 - rxBar ^ 2)

/-- Core lower optimization bound `ciLowerCore ρ rxBar ryBar = -ciUpperCore (-ρ) rxBar ryBar`. -/
noncomputable def ciLowerCore (ρ rxBar ryBar : ℝ) : ℝ :=
  -ciUpperCore (-ρ) rxBar ryBar

/-- Upper confounding interval bound $U(B_x, B_y)$ (Section 2.4, Eq. `(\ref{LU})`). -/
noncomputable def ciUpperBound (s ρ r2Wx r2Wy Bx By : ℝ) : ℝ :=
  s * ciUpperCore ρ (√((Bx - r2Wx) / (1 - r2Wx))) (√((By - r2Wy) / (1 - r2Wy)))

/-- Lower confounding interval bound $L(B_x, B_y)$ (Section 2.4, Eq. `(\ref{LU})`). -/
noncomputable def ciLowerBound (s ρ r2Wx r2Wy Bx By : ℝ) : ℝ :=
  s * ciLowerCore ρ (√((Bx - r2Wx) / (1 - r2Wx))) (√((By - r2Wy) / (1 - r2Wy)))

/-- Confounding interval $[L(B_x, B_y), U(B_x, B_y)]$
(Section 2.6, Eq. `(\ref{partialinterval})`). -/
noncomputable def confoundingInterval (s ρ r2Wx r2Wy Bx By : ℝ) : Set ℝ :=
  Set.Icc (ciLowerBound s ρ r2Wx r2Wy Bx By) (ciUpperBound s ρ r2Wx r2Wy Bx By)

/-- Practical significance sensitivity region of pairs `(Bx, By)` guaranteeing either
`ciUpperBound ≤ βStar` or `βStar ≤ ciLowerBound` (Section 3,
Eqs. `(\ref{contoura})`–`(\ref{contourb})`). -/
noncomputable def practicalSignificanceRegion (s ρ r2Wx r2Wy βStar : ℝ) : Set (ℝ × ℝ) :=
  {p | r2Wx ≤ p.1 ∧ p.1 < 1 ∧ r2Wy ≤ p.2 ∧ p.2 < 1 ∧
    (ciUpperBound s ρ r2Wx r2Wy p.1 p.2 ≤ βStar ∨ βStar ≤ ciLowerBound s ρ r2Wx r2Wy p.1 p.2)}

lemma ciUpperCore_def (ρ rxBar ryBar : ℝ) :
    ciUpperCore ρ rxBar ryBar =
      if ρ < -ryBar ∧ (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar < rxBar then
        (ρ - √(ρ ^ 2 - ryBar ^ 2)) / 2
      else
        (ρ + rxBar * ryBar) / (1 - rxBar ^ 2) := rfl

lemma ciLowerCore_def (ρ rxBar ryBar : ℝ) :
    ciLowerCore ρ rxBar ryBar = -ciUpperCore (-ρ) rxBar ryBar := rfl

lemma ciUpperBound_def (s ρ r2Wx r2Wy Bx By : ℝ) :
    ciUpperBound s ρ r2Wx r2Wy Bx By =
      s * ciUpperCore ρ (√((Bx - r2Wx) / (1 - r2Wx))) (√((By - r2Wy) / (1 - r2Wy))) := rfl

lemma ciLowerBound_def (s ρ r2Wx r2Wy Bx By : ℝ) :
    ciLowerBound s ρ r2Wx r2Wy Bx By =
      s * ciLowerCore ρ (√((Bx - r2Wx) / (1 - r2Wx))) (√((By - r2Wy) / (1 - r2Wy))) := rfl

lemma confoundingInterval_def (s ρ r2Wx r2Wy Bx By : ℝ) :
    confoundingInterval s ρ r2Wx r2Wy Bx By =
      Set.Icc (ciLowerBound s ρ r2Wx r2Wy Bx By) (ciUpperBound s ρ r2Wx r2Wy Bx By) := rfl

@[simp, grind =]
lemma mem_confoundingInterval_iff {β s ρ r2Wx r2Wy Bx By : ℝ} :
    β ∈ confoundingInterval s ρ r2Wx r2Wy Bx By ↔
      ciLowerBound s ρ r2Wx r2Wy Bx By ≤ β ∧ β ≤ ciUpperBound s ρ r2Wx r2Wy Bx By :=
  Iff.rfl

lemma practicalSignificanceRegion_def (s ρ r2Wx r2Wy βStar : ℝ) :
    practicalSignificanceRegion s ρ r2Wx r2Wy βStar =
      {p | r2Wx ≤ p.1 ∧ p.1 < 1 ∧ r2Wy ≤ p.2 ∧ p.2 < 1 ∧
        (ciUpperBound s ρ r2Wx r2Wy p.1 p.2 ≤ βStar ∨
          βStar ≤ ciLowerBound s ρ r2Wx r2Wy p.1 p.2)} := rfl

@[simp, grind =]
lemma mem_practicalSignificanceRegion_iff {p : ℝ × ℝ} {s ρ r2Wx r2Wy βStar : ℝ} :
    p ∈ practicalSignificanceRegion s ρ r2Wx r2Wy βStar ↔
      r2Wx ≤ p.1 ∧ p.1 < 1 ∧ r2Wy ≤ p.2 ∧ p.2 < 1 ∧
        (ciUpperBound s ρ r2Wx r2Wy p.1 p.2 ≤ βStar ∨
          βStar ≤ ciLowerBound s ρ r2Wx r2Wy p.1 p.2) :=
  Iff.rfl

private lemma one_sub_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < 1 - r ^ 2 := by
  nlinarith

lemma rStar_quad_props {ρ ryBar : ℝ} (hρ : ρ < -ryBar) (hry : 0 < ryBar) :
    let r := (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar
    0 < r ∧ r < 1 ∧ ryBar * r ^ 2 + 2 * ρ * r + ryBar = 0 ∧
      (ρ - √(ρ ^ 2 - ryBar ^ 2)) / 2 = (ρ + r * ryBar) / (1 - r ^ 2) := by
  intro r
  set a := -ρ
  have ha : ryBar < a := by linarith
  set d := √(a ^ 2 - ryBar ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = a ^ 2 - ryBar ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr_eq : r = (a - d) / ryBar := by
    have : ρ ^ 2 - ryBar ^ 2 = a ^ 2 - ryBar ^ 2 := by dsimp [a]; ring
    dsimp [r]; rw [this]
  have h1 : ryBar * r = a - d := by rw [hr_eq]; exact mul_div_cancel₀ _ hry.ne'
  have hr0 : 0 < r := by rw [hr_eq]; exact div_pos (sub_pos.mpr (by nlinarith)) hry
  have hr1 : r < 1 := by
    have hprod : (a + d) * (a - d) = ryBar ^ 2 := by nlinarith
    rw [hr_eq, div_lt_one hry]; nlinarith
  have hquad : ryBar * r ^ 2 + 2 * ρ * r + ryBar = 0 := by
    have h2 : (ryBar * r - a) ^ 2 = d ^ 2 := by rw [h1]; ring
    have h3 : ryBar * (ryBar * r ^ 2 + 2 * ρ * r + ryBar) = 0 := by
      have : ρ = -a := by dsimp [a]; ring
      rw [this]; nlinarith
    exact (mul_eq_zero.mp h3).resolve_left hry.ne'
  have hden : 0 < 1 - r ^ 2 := one_sub_sq_pos hr0.le hr1
  have hval : (ρ - √(ρ ^ 2 - ryBar ^ 2)) / 2 = (ρ + r * ryBar) / (1 - r ^ 2) := by
    have hsq : √(ρ ^ 2 - ryBar ^ 2) = d := by
      have : ρ ^ 2 - ryBar ^ 2 = a ^ 2 - ryBar ^ 2 := by dsimp [a]; ring
      rw [this]
    rw [hsq, eq_div_iff hden.ne']
    have h2 : ryBar ^ 2 * (1 - r ^ 2) = 2 * d * (a - d) := by
      have : ryBar ^ 2 * r ^ 2 = (a - d) ^ 2 := by linear_combination (ryBar * r + a - d) * h1
      nlinarith
    have h3 : ryBar ^ 2 * ((ρ - d) / 2 * (1 - r ^ 2)) = ryBar ^ 2 * (ρ + r * ryBar) := by
      have hprod : (-a - d) * (a - d) = -ryBar ^ 2 := by nlinarith
      have hr : ρ = -a := by dsimp [a]; ring
      calc
        ryBar ^ 2 * ((ρ - d) / 2 * (1 - r ^ 2))
            = ((-a - d) / 2) * (ryBar ^ 2 * (1 - r ^ 2)) := by rw [hr]; ring
        _ = ((-a - d) * (a - d)) * d := by rw [h2]; ring
        _ = (-ryBar ^ 2) * d := by rw [hprod]
        _ = ryBar ^ 2 * (-a + (a - d)) := by ring
        _ = ryBar ^ 2 * (ρ + r * ryBar) := by rw [← h1, hr]; ring
    exact mul_left_cancel₀ (sq_pos_of_pos hry).ne' h3
  exact ⟨hr0, hr1, hquad, hval⟩

private lemma line_le_interior_max {ρ ryBar rx : ℝ} (hρ : ρ < -ryBar) (hry : 0 ≤ ryBar)
    (hrx0 : 0 ≤ rx) (hrx1 : rx < 1) :
    (ρ + rx * ryBar) / (1 - rx ^ 2) ≤ (ρ - √(ρ ^ 2 - ryBar ^ 2)) / 2 := by
  set a := -ρ
  have ha : ryBar < a := by linarith
  set d := √(a ^ 2 - ryBar ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = a ^ 2 - ryBar ^ 2 := Real.sq_sqrt (by nlinarith)
  set M := (a + d) / 2
  have hM : 0 < M := by dsimp [M]; linarith
  have hM_prod : 4 * M * (a - M) = ryBar ^ 2 := by
    have : 4 * M * (a - M) = a ^ 2 - d ^ 2 := by dsimp [M]; ring
    linarith
  have hquad : 0 ≤ M * rx ^ 2 - ryBar * rx + (a - M) := by
    have hsq : 0 ≤ (2 * M * rx - ryBar) ^ 2 := sq_nonneg _
    nlinarith
  rw [show ρ ^ 2 - ryBar ^ 2 = a ^ 2 - ryBar ^ 2 by dsimp [a]; ring,
    div_le_div_iff₀ (one_sub_sq_pos hrx0 hrx1) two_pos]
  have hM2 : a + d = 2 * M := by dsimp [M]; ring
  have hr : ρ = -a := by dsimp [a]; ring
  rw [hr]; nlinarith

private lemma line_le_endpoint {ρ rxBar ryBar rx : ℝ}
    (hnot : ¬ (ρ < -ryBar ∧ (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar < rxBar))
    (hry : 0 ≤ ryBar) (hrx0 : 0 ≤ rx) (hrx : rx ≤ rxBar) (hrxBar1 : rxBar < 1) :
    (ρ + rx * ryBar) / (1 - rx ^ 2) ≤ (ρ + rxBar * ryBar) / (1 - rxBar ^ 2) := by
  rw [div_le_div_iff₀ (one_sub_sq_pos hrx0 (lt_of_le_of_lt hrx hrxBar1))
    (one_sub_sq_pos (le_trans hrx0 hrx) hrxBar1)]
  have hid : (ρ + rxBar * ryBar) * (1 - rx ^ 2) - (ρ + rx * ryBar) * (1 - rxBar ^ 2) =
      (rxBar - rx) * (ryBar * (1 + rx * rxBar) + ρ * (rxBar + rx)) := by ring
  suffices hfac2 : 0 ≤ ryBar * (1 + rx * rxBar) + ρ * (rxBar + rx) by
    nlinarith [sub_nonneg.mpr hrx]
  by_cases hge : -ryBar ≤ ρ
  · have h1 : -ryBar * (rxBar + rx) ≤ ρ * (rxBar + rx) :=
      mul_le_mul_of_nonneg_right hge (by linarith)
    have h2 : 0 ≤ ryBar * (1 - rx) * (1 - rxBar) :=
      mul_nonneg (mul_nonneg hry (by linarith)) (by linarith)
    linarith [show ryBar * (1 + rx * rxBar) - ryBar * (rxBar + rx) =
      ryBar * (1 - rx) * (1 - rxBar) by ring]
  · push Not at hge hnot
    have hstar := hnot hge
    by_cases hry0 : ryBar = 0
    · subst hry0; simp at hstar; have : rx = 0 := by linarith
      have : rxBar = 0 := by linarith
      simp [*]
    · have hry_pos : 0 < ryBar := lt_of_le_of_ne hry (Ne.symm hry0)
      obtain ⟨hr0, hr1, hquad, _⟩ := rStar_quad_props hge hry_pos
      generalize (-ρ - √(ρ ^ 2 - ryBar ^ 2)) / ryBar = r at hstar hr0 hr1 hquad
      have hpoly : 2 * r * (ryBar * (1 + rx * rxBar) + ρ * (rxBar + rx)) =
          ryBar * (((r - rx) + (r - rxBar)) * (1 - r ^ 2) + 2 * r * (r - rx) * (r - rxBar)) := by
        linear_combination (rx + rxBar) * hquad
      have hrhs : 0 ≤ ryBar *
          (((r - rx) + (r - rxBar)) * (1 - r ^ 2) + 2 * r * (r - rx) * (r - rxBar)) := by
        have : 0 < 1 - r ^ 2 := one_sub_sq_pos hr0.le hr1
        have : 0 ≤ r - rx := by linarith
        have : 0 ≤ r - rxBar := by linarith
        positivity
      nlinarith

lemma frac_le_ciUpperCore {ρ rxBar ryBar rx ry c : ℝ}
    (hrx0 : 0 ≤ rx) (hrx : rx ≤ rxBar) (hrxBar1 : rxBar < 1)
    (hry0 : 0 ≤ ry) (hry : ry ≤ ryBar) (hc : -1 ≤ c) :
    (ρ - rx * ry * c) / (1 - rx ^ 2) ≤ ciUpperCore ρ rxBar ryBar := by
  have hden : 0 < 1 - rx ^ 2 := one_sub_sq_pos hrx0 (lt_of_le_of_lt hrx hrxBar1)
  have hstep1 : (ρ - rx * ry * c) / (1 - rx ^ 2) ≤ (ρ + rx * ryBar) / (1 - rx ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ hden.le
    have h1 : rx * ry * (-1) ≤ rx * ry * c :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hrx0 hry0)
    have h2 : rx * ry ≤ rx * ryBar := mul_le_mul_of_nonneg_left hry hrx0
    linarith
  refine hstep1.trans ?_
  rw [ciUpperCore_def]
  split_ifs with hcond
  · exact line_le_interior_max hcond.1 (le_trans hry0 hry) hrx0 (lt_of_le_of_lt hrx hrxBar1)
  · exact line_le_endpoint hcond (le_trans hry0 hry) hrx0 hrx hrxBar1

private lemma ciLowerCore_le_frac {ρ rxBar ryBar rx ry c : ℝ}
    (hrx0 : 0 ≤ rx) (hrx : rx ≤ rxBar) (hrxBar1 : rxBar < 1)
    (hry0 : 0 ≤ ry) (hry : ry ≤ ryBar) (hc : c ≤ 1) :
    ciLowerCore ρ rxBar ryBar ≤ (ρ - rx * ry * c) / (1 - rx ^ 2) := by
  rw [ciLowerCore_def, neg_le,
    show -((ρ - rx * ry * c) / (1 - rx ^ 2)) = (-ρ - rx * ry * (-c)) / (1 - rx ^ 2) by ring]
  exact frac_le_ciUpperCore hrx0 hrx hrxBar1 hry0 hry (by linarith)

/-- Residual-slope Confounding Interval Soundness Theorem (Section 2.4, Eq. `(\ref{LU})`):
for `x ∉ W ⊔ U`, `y ∉ W`, `rSquared (W ⊔ U) x ≤ Bx < 1`, and `rSquared (W ⊔ U) y ≤ By`, the
partialled-out slope `olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y)` lies
between `ciLowerBound` and `ciUpperBound`. -/
theorem ciLowerBound_le_olsPartialSlope_residSubspace_le_ciUpperBound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W U : Submodule ℝ E} {x y : E} {Bx By : ℝ}
    (hx : x ∉ W ⊔ U) (hy : y ∉ W)
    (hBx : rSquared (W ⊔ U) x ≤ Bx) (hBx1 : Bx < 1)
    (hBy : rSquared (W ⊔ U) y ≤ By) :
    ciLowerBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
        (rSquared W x) (rSquared W y) Bx By ≤
        olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y) ∧
      olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y) ≤
        ciUpperBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) Bx By := by
  have hxW : x ∉ W := fun h ↦ hx (Submodule.mem_sup_left h)
  have hrxBar1 : √((Bx - rSquared W x) / (1 - rSquared W x)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (sub_pos.mpr (rSquared_lt_one_of_notMem hxW))]
    linarith
  have hc_bounds := vecCorr_mem_Icc (lsProj (residSubspace W U) (lsResid W x))
    (lsProj (residSubspace W U) (lsResid W y))
  have hs_nonneg : 0 ≤ ‖lsResid W y‖ / ‖lsResid W x‖ := by positivity
  rw [olsPartialSlope_residSubspace_eq, olsPartialSlope_eq_formula hx hy,
    ciLowerBound_def, ciUpperBound_def, ← rCoeff_sq (residSubspace W U) (lsResid W x)]
  exact ⟨mul_le_mul_of_nonneg_left
    (ciLowerCore_le_frac (rCoeff_nonneg _ _) (rCoeff_residSubspace_lsResid_le hxW hBx) hrxBar1
      (rCoeff_nonneg _ _) (rCoeff_residSubspace_lsResid_le hy hBy) hc_bounds.2) hs_nonneg,
    mul_le_mul_of_nonneg_left
      (frac_le_ciUpperCore (rCoeff_nonneg _ _) (rCoeff_residSubspace_lsResid_le hxW hBx) hrxBar1
        (rCoeff_nonneg _ _) (rCoeff_residSubspace_lsResid_le hy hBy) hc_bounds.1) hs_nonneg⟩

/-- Main Confounding Interval Soundness Theorem (Section 2.6, Eq. `(\ref{partialinterval})`):
for `x ∉ W ⊔ U`, `y ∉ W`, `rSquared (W ⊔ U) x ≤ Bx < 1`, and `rSquared (W ⊔ U) y ≤ By`, the true
partial slope `olsPartialSlope (W ⊔ U) x y` lies between `ciLowerBound` and `ciUpperBound`. -/
theorem ciLowerBound_le_olsPartialSlope_le_ciUpperBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W U : Submodule ℝ E} {x y : E} {Bx By : ℝ}
    (hx : x ∉ W ⊔ U) (hy : y ∉ W)
    (hBx : rSquared (W ⊔ U) x ≤ Bx) (hBx1 : Bx < 1)
    (hBy : rSquared (W ⊔ U) y ≤ By) :
    ciLowerBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
        (rSquared W x) (rSquared W y) Bx By ≤ olsPartialSlope (W ⊔ U) x y ∧
      olsPartialSlope (W ⊔ U) x y ≤
        ciUpperBound (‖lsResid W y‖ / ‖lsResid W x‖) (vecCorr (lsResid W x) (lsResid W y))
          (rSquared W x) (rSquared W y) Bx By := by
  rw [← olsPartialSlope_residSubspace_eq]
  exact ciLowerBound_le_olsPartialSlope_residSubspace_le_ciUpperBound hx hy hBx hBx1 hBy

/-- Membership formulation of the main partial-identification theorem (Section 2.6,
Eq. `(\ref{partialinterval})`). -/
theorem mem_confoundingInterval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W U : Submodule ℝ E} {x y : E} {Bx By : ℝ}
    (hx : x ∉ W ⊔ U) (hy : y ∉ W)
    (hBx : rSquared (W ⊔ U) x ≤ Bx) (hBx1 : Bx < 1)
    (hBy : rSquared (W ⊔ U) y ≤ By) :
    olsPartialSlope (W ⊔ U) x y ∈
      confoundingInterval (‖lsResid W y‖ / ‖lsResid W x‖)
        (vecCorr (lsResid W x) (lsResid W y)) (rSquared W x) (rSquared W y) Bx By :=
  mem_confoundingInterval_iff.mpr
    (ciLowerBound_le_olsPartialSlope_le_ciUpperBound hx hy hBx hBx1 hBy)

end CIAlgorithm

end Papers.arxiv_2508_08412
