module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Bongiornoa, Alireza Khalili
   Golmankhanehb, "Exact Solutions for Classes of Nonlinear Differential Equations on Fractal
   Supports", arXiv:2511.00036 (v1), https://arxiv.org/abs/2511.00036. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2511_00036.Defs

/-!
# Operational Calculus Rules and Primitives in $F^\alpha$-Calculus

Formalization of the operational rules for $F^\alpha$-differentiation (linearity, Leibniz
product rule, quotient rule, chain rules with ordinary derivatives and staircase compositions)
and the results on fractal-primitives, sets of change, and indefinite $F^\alpha$-integrals
from Section 2 of `arXiv:2511.00036v1`.

## Main declarations

- `Papers.arxiv_2511_00036.HasFractalDerivAt.isFContinuousAtOn`,
  `Papers.arxiv_2511_00036.IsFractalDerivableOn.isFContinuousOnIcc`: automatic
  $F$-continuity of $F^\alpha$-differentiable functions on an $\alpha$-perfect support.
- `Papers.arxiv_2511_00036.HasFractalDerivAt.add`, `fractalDeriv_add`,
  `IsFractalDerivableOn.fractalDeriv_add`, `HasFractalDerivAt.sub`, `fractalDeriv_sub`,
  `HasFractalDerivAt.const_smul`, `fractalDeriv_const_smul`, `HasFractalDerivAt.neg`,
  `fractalDeriv_neg`, `HasFractalDerivAt.mul`, `fractalDeriv_mul`,
  `IsFractalDerivableOn.fractalDeriv_mul`, `HasFractalDerivAt.div`, `fractalDeriv_div`,
  `IsFractalDerivableOn.fractalDeriv_div`: Proposition 2.1, algebraic
  differentiation rules for $D_F^\alpha$.
- `Papers.arxiv_2511_00036.HasDerivAt.comp_hasFractalDerivAt`,
  `Papers.arxiv_2511_00036.hasFractalDerivAt_comp_staircase`,
  `Papers.arxiv_2511_00036.fractalDeriv_comp_staircase`: chain rules for compositions with
  differentiable functions and the staircase function $S_F^\alpha$.
- `Papers.arxiv_2511_00036.isFractalPrimitive_staircase`,
  `Papers.arxiv_2511_00036.IsFractalPrimitive.add_const`,
  `Papers.arxiv_2511_00036.setOfChange_const`, `Papers.arxiv_2511_00036.setOfChange_id`,
  `Papers.arxiv_2511_00036.IsFractalPrimitive.sub_eq_const_on_fractal`,
  `Papers.arxiv_2511_00036.staircase_add_const_mem_indefiniteFractalIntegral`: Examples 2.1–2.3
  and Propositions 2.2–2.3.

## Source correspondence

Corresponds to Section 2 of `arXiv:2511.00036v1`:
- Automatic $F$-continuity of $F^\alpha$-derivable functions:
  `HasFractalDerivAt.isFContinuousAtOn`, `IsFractalDerivableOn.isFContinuousOnIcc`.
- Proposition 2.1: `HasFractalDerivAt.add`, `HasFractalDerivAt.mul`,
  `HasFractalDerivAt.div`, their `fractalDeriv` counterparts, and
  `IsFractalDerivableOn.fractalDeriv_add`, `IsFractalDerivableOn.fractalDeriv_mul`,
  `IsFractalDerivableOn.fractalDeriv_div`.
- Example 2.1: `isFractalPrimitive_staircase`.
- Proposition 2.2: `IsFractalPrimitive.add_const`.
- Example 2.2: `setOfChange_const`, `setOfChange_id`.
- Proposition 2.3: `IsFractalPrimitive.sub_eq_const_on_fractal`.
- Example 2.3: `staircase_add_const_mem_indefiniteFractalIntegral`.

## Formalization notes

See `Papers/arxiv_2511_00036/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_00036

/-! ### Auxiliary filter and continuity bridges -/

/-- Characterization of `IsFContinuousAtOn` as a filter limit along `F ∩ Icc a b`. -/
theorem isFContinuousAtOn_iff_tendsto {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    IsFContinuousAtOn F a b f t ↔ Tendsto f (𝓝[F ∩ Icc a b] t) (𝓝 (f t)) := by
  rw [isFContinuousAtOn_def, FractalCurveCalculus.isFContinuousAt_iff,
    FractalCurveCalculus.hasFLimitAt_iff, Metric.tendsto_nhdsWithin_nhds]
  simp only [dist_eq_norm]

theorem IsFContinuousAtOn.of_continuousAt {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousAt f t) : IsFContinuousAtOn F a b f t :=
  isFContinuousAtOn_iff_tendsto.mpr (hf.tendsto.mono_left nhdsWithin_le_nhds)

theorem IsFContinuousAtOn.add {F : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (hg : IsFContinuousAtOn F a b g t) :
    IsFContinuousAtOn F a b (fun y ↦ f y + g y) t :=
  isFContinuousAtOn_iff_tendsto.mpr
    ((isFContinuousAtOn_iff_tendsto.mp hf).add (isFContinuousAtOn_iff_tendsto.mp hg))

theorem IsFContinuousAtOn.sub {F : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (hg : IsFContinuousAtOn F a b g t) :
    IsFContinuousAtOn F a b (fun y ↦ f y - g y) t :=
  isFContinuousAtOn_iff_tendsto.mpr
    ((isFContinuousAtOn_iff_tendsto.mp hf).sub (isFContinuousAtOn_iff_tendsto.mp hg))

theorem IsFContinuousAtOn.mul {F : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (hg : IsFContinuousAtOn F a b g t) :
    IsFContinuousAtOn F a b (fun y ↦ f y * g y) t :=
  isFContinuousAtOn_iff_tendsto.mpr
    ((isFContinuousAtOn_iff_tendsto.mp hf).mul (isFContinuousAtOn_iff_tendsto.mp hg))

theorem IsFContinuousAtOn.const_mul {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (c : ℝ) :
    IsFContinuousAtOn F a b (fun y ↦ c * f y) t :=
  (IsFContinuousAtOn.of_continuousAt continuousAt_const).mul hf

theorem IsFContinuousAtOn.pow {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (n : ℕ) :
    IsFContinuousAtOn F a b (fun y ↦ (f y) ^ n) t :=
  isFContinuousAtOn_iff_tendsto.mpr ((isFContinuousAtOn_iff_tendsto.mp hf).pow n)

theorem IsFContinuousAtOn.inv {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (hft : f t ≠ 0) :
    IsFContinuousAtOn F a b (fun y ↦ (f y)⁻¹) t :=
  isFContinuousAtOn_iff_tendsto.mpr ((isFContinuousAtOn_iff_tendsto.mp hf).inv₀ hft)

theorem IsFContinuousAtOn.div {F : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : IsFContinuousAtOn F a b f t) (hg : IsFContinuousAtOn F a b g t) (hgt : g t ≠ 0) :
    IsFContinuousAtOn F a b (fun y ↦ f y / g y) t :=
  isFContinuousAtOn_iff_tendsto.mpr
    ((isFContinuousAtOn_iff_tendsto.mp hf).div (isFContinuousAtOn_iff_tendsto.mp hg) hgt)

private lemma IsFContinuousAtOn.tendsto_punctured_staircase {F : Set ℝ} {α p a b : ℝ}
    {f : ℝ → ℝ} {t : ℝ} (hf : IsFContinuousAtOn F a b f t) :
    Tendsto f (𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t) (𝓝 (f t)) :=
  (isFContinuousAtOn_iff_tendsto.mp hf).mono_left (nhdsWithin_mono t (fun _ hy ↦ hy.1))

private lemma hasFractalDerivAt_iff_tendsto {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t d : ℝ}
    (ht : t ∈ F ∩ Icc a b) :
    HasFractalDerivAt F α p a b f t d ↔
      Tendsto (fun y ↦ (staircase F α p y - staircase F α p t)⁻¹ * (f y - f t))
        (𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t) (𝓝 d) := by
  rw [hasFractalDerivAt_of_mem ht, FractalCurveCalculus.hasFDerivCurveAt_iff_tendsto]
  simp only [smul_eq_mul]

private lemma staircase_eq_imp_Ioo_disjoint {F : Set ℝ} {α a b p x y : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) (hS : staircase F α p y = staircase F α p x)
    {w : ℝ} (hw : w ∈ F ∩ Icc a b) : ¬ (x < w ∧ w < y) := by
  rintro ⟨hxw, hwy⟩
  let r := min (w - x) (y - w)
  have hr : 0 < r := lt_min (sub_pos.mpr hxw) (sub_pos.mpr hwy)
  have hsub : Ioo (w - r) (w + r) ∩ (F ∩ Icc a b) ⊆ F ∩ Icc x y := by
    intro z ⟨hz_ioo, hzF, _⟩
    refine ⟨hzF, ⟨?_, ?_⟩⟩
    · linarith [hz_ioo.1, min_le_left (w - x) (y - w)]
    · linarith [hz_ioo.2, min_le_right (w - x) (y - w)]
  have hpos : 0 < μH[α] (F ∩ Icc x y) :=
    lt_of_lt_of_le (hF.measure_nhd_pos w hw r hr) (measure_mono hsub)
  have hdiff := staircase_sub_of_le hF hp hx hy hxy
  rw [hS, sub_self] at hdiff
  have htoReal : (μH[α] (F ∩ Icc x y)).toReal = 0 :=
    (mul_eq_zero.mp hdiff.symm).resolve_left hF.gamma_pos.ne'
  have hfin := hF.measure_inter_subset_ne_top (Icc_subset_Icc hx.1 hy.2)
  rcases (ENNReal.toReal_eq_zero_iff (μH[α] (F ∩ Icc x y))).mp htoReal with hzero | htop
  · exact hpos.ne' hzero
  · exact hfin htop

private lemma exists_pos_staircase_ne {F : Set ℝ} {α a b p t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b) :
    ∃ δ₀ > 0, ∀ y ∈ F ∩ Icc a b, y ≠ t → |y - t| < δ₀ →
      staircase F α p y ≠ staircase F α p t := by
  let E : Set ℝ := {y ∈ F ∩ Icc a b | y ≠ t ∧ staircase F α p y = staircase F α p t}
  have hE_eq : E = {y ∈ E | t < y} ∪ {y ∈ E | y < t} := by
    ext y
    simp only [mem_union, mem_sep_iff]
    constructor
    · intro hy
      rcases lt_or_gt_of_ne hy.2.1 with hlt | hgt
      · exact Or.inr ⟨hy, hlt⟩
      · exact Or.inl ⟨hy, hgt⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hR_sub : ({y ∈ E | t < y} : Set ℝ).Subsingleton := by
    intro y₁ ⟨hy₁, hty₁⟩ y₂ ⟨hy₂, hty₂⟩
    rcases lt_trichotomy y₁ y₂ with h12 | rfl | h21
    · exfalso
      exact staircase_eq_imp_Ioo_disjoint hF hp ht.2 hy₂.1.2 hty₂.le hy₂.2.2 hy₁.1 ⟨hty₁, h12⟩
    · rfl
    · exfalso
      exact staircase_eq_imp_Ioo_disjoint hF hp ht.2 hy₁.1.2 hty₁.le hy₁.2.2 hy₂.1 ⟨hty₂, h21⟩
  have hL_sub : ({y ∈ E | y < t} : Set ℝ).Subsingleton := by
    intro y₁ ⟨hy₁, hy₁t⟩ y₂ ⟨hy₂, hy₂t⟩
    rcases lt_trichotomy y₁ y₂ with h12 | rfl | h21
    · exfalso
      exact staircase_eq_imp_Ioo_disjoint hF hp hy₁.1.2 ht.2 hy₁t.le hy₁.2.2.symm hy₂.1 ⟨h12, hy₂t⟩
    · rfl
    · exfalso
      exact staircase_eq_imp_Ioo_disjoint hF hp hy₂.1.2 ht.2 hy₂t.le hy₂.2.2.symm hy₁.1 ⟨h21, hy₁t⟩
  have hE : E.Finite := by
    rw [hE_eq]
    exact hR_sub.finite.union hL_sub.finite
  by_cases hne : E.Nonempty
  · have hfin_ne : hE.toFinset.Nonempty := hE.toFinset_nonempty.mpr hne
    let δ₀ : ℝ := hE.toFinset.inf' hfin_ne (fun y ↦ |y - t|)
    have hδ₀ : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rw [hE.mem_toFinset] at hy
      exact abs_pos.mpr (sub_ne_zero.mpr hy.2.1)
    refine ⟨δ₀, hδ₀, fun y hy hyne hlt hSeq ↦ ?_⟩
    have hyE : y ∈ hE.toFinset := (hE.mem_toFinset).2 ⟨hy, hyne, hSeq⟩
    have hle : δ₀ ≤ |y - t| := Finset.inf'_le (fun y ↦ |y - t|) hyE
    linarith
  · refine ⟨1, zero_lt_one, fun y hy hyne _ hSeq ↦ ?_⟩
    exact hne ⟨y, hy, hyne, hSeq⟩

/-- Every function $F^\alpha$-differentiable at $t \in F \cap [a, b]$ on an $\alpha$-perfect support
is $F$-continuous at $t$. -/
theorem HasFractalDerivAt.isFContinuousAtOn {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (ht : t ∈ F ∩ Icc a b) :
    IsFContinuousAtOn F a b f t := by
  rw [isFContinuousAtOn_def, FractalCurveCalculus.isFContinuousAt_iff,
    FractalCurveCalculus.hasFLimitAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hSne⟩ := exists_pos_staircase_ne hF hp ht
  have hf_curve := (hasFractalDerivAt_of_mem ht).mp hf
  rw [FractalCurveCalculus.hasFDerivCurveAt_iff] at hf_curve
  obtain ⟨δ₁, hδ₁, hq⟩ := hf_curve 1 one_pos
  have hM : 0 < |df| + 1 := by positivity
  have hScont := Metric.continuousOn_iff.mp (continuousOn_staircase hF hp) t ht.2
    (ε / (|df| + 1)) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hSlt⟩ := hScont
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun y hy hdist ↦ ?_⟩
  rw [Real.norm_eq_abs] at hdist ⊢
  by_cases hyt : y = t
  · subst hyt
    simpa using hε
  · have hy_δ₀ : |y - t| < δ₀ := hdist.trans_le (min_le_left _ _)
    have hy_δ₁ : ‖y - t‖ < δ₁ := by
      rw [Real.norm_eq_abs]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy_δ₂ : dist y t < δ₂ := by
      rw [Real.dist_eq]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hSne_y : staircase F α p y ≠ staircase F α p t := hSne y hy hyt hy_δ₀
    have hq1 := hq y hy hSne_y hy_δ₁
    rw [smul_eq_mul, Real.norm_eq_abs] at hq1
    have hqnorm : |(staircase F α p y - staircase F α p t)⁻¹ * (f y - f t)| ≤ |df| + 1 := by
      have htri := abs_add_le ((staircase F α p y - staircase F α p t)⁻¹ * (f y - f t) - df) df
      rw [sub_add_cancel] at htri
      linarith
    have hSdiff : |staircase F α p y - staircase F α p t| < ε / (|df| + 1) := by
      simpa only [Real.dist_eq] using hSlt y hy.2 hy_δ₂
    have hfac : f y - f t =
        (staircase F α p y - staircase F α p t) *
          ((staircase F α p y - staircase F α p t)⁻¹ * (f y - f t)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hSne_y), one_mul]
    rw [hfac, abs_mul]
    calc
      |staircase F α p y - staircase F α p t| *
          |(staircase F α p y - staircase F α p t)⁻¹ * (f y - f t)|
        ≤ |staircase F α p y - staircase F α p t| * (|df| + 1) := by gcongr
      _ < (ε / (|df| + 1)) * (|df| + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Every $F^\alpha$-derivable function on $[a, b]$ over an $\alpha$-perfect support is
$F$-continuous on $F \cap [a, b]$. -/
theorem IsFractalDerivableOn.isFContinuousOnIcc {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ}
    (hf : IsFractalDerivableOn F α p a b f) :
    IsFContinuousOnIcc F a b f := by
  rw [isFContinuousOnIcc_iff]
  rw [isFractalDerivableOn_def] at hf
  intro t ht
  obtain ⟨df, hdf⟩ := hf t ht.2
  exact hdf.isFContinuousAtOn hF hp ht

/-! ### Proposition 2.1: Linearity, Product Rule, and Quotient Rule -/

/-- Proposition 2.1 (sum rule, predicate form): the $F^\alpha$-derivative of $f + g$ is
$D_F^\alpha f + D_F^\alpha g$. -/
theorem HasFractalDerivAt.add {F : Set ℝ} {α p a b : ℝ} {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    HasFractalDerivAt F α p a b (fun y ↦ f y + g y) t (df + dg) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · exact (hasFractalDerivAt_of_mem ht).mpr
      (((hasFractalDerivAt_of_mem ht).mp hf).add ((hasFractalDerivAt_of_mem ht).mp hg))
  · rw [hasFractalDerivAt_of_notMem ht] at hf hg ⊢
    simp [hf, hg]

/-- Proposition 2.1 (sum rule, value form). -/
theorem fractalDeriv_add {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    fractalDeriv F α p a b (fun y ↦ f y + g y) t =
      fractalDeriv F α p a b f t + fractalDeriv F α p a b g t := by
  rw [(hf.add hg).fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp, hg.fractalDeriv_eq hF hp]

/-- Proposition 2.1 (sum rule, `IsFractalDerivableOn` form). -/
theorem IsFractalDerivableOn.fractalDeriv_add {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ}
    (hf : IsFractalDerivableOn F α p a b f) (hg : IsFractalDerivableOn F α p a b g)
    {t : ℝ} (ht : t ∈ Icc a b) :
    fractalDeriv F α p a b (fun y ↦ f y + g y) t =
      fractalDeriv F α p a b f t + fractalDeriv F α p a b g t := by
  rw [isFractalDerivableOn_def] at hf hg
  obtain ⟨df, hdf⟩ := hf t ht
  obtain ⟨dg, hdg⟩ := hg t ht
  exact Papers.arxiv_2511_00036.fractalDeriv_add hF hp hdf hdg

/-- Constant scalar multiplication rule (predicate form). -/
theorem HasFractalDerivAt.const_smul {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (c : ℝ) :
    HasFractalDerivAt F α p a b (fun y ↦ c • f y) t (c • df) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · exact (hasFractalDerivAt_of_mem ht).mpr (((hasFractalDerivAt_of_mem ht).mp hf).const_smul c)
  · rw [hasFractalDerivAt_of_notMem ht] at hf ⊢
    simp [hf]

/-- Constant multiplication rule (predicate form). -/
theorem HasFractalDerivAt.const_mul {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (c : ℝ) :
    HasFractalDerivAt F α p a b (fun y ↦ c * f y) t (c * df) := by
  simpa only [smul_eq_mul] using hf.const_smul c

/-- Constant multiplication rule (value form). -/
theorem fractalDeriv_const_smul {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (c : ℝ) :
    fractalDeriv F α p a b (fun y ↦ c * f y) t = c * fractalDeriv F α p a b f t := by
  rw [(hf.const_mul c).fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp]

/-- Negation rule (predicate form). -/
theorem HasFractalDerivAt.neg {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) :
    HasFractalDerivAt F α p a b (fun y ↦ -f y) t (-df) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · exact (hasFractalDerivAt_of_mem ht).mpr ((hasFractalDerivAt_of_mem ht).mp hf).neg
  · rw [hasFractalDerivAt_of_notMem ht] at hf ⊢
    simp [hf]

/-- Negation rule (value form). -/
theorem fractalDeriv_neg {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) :
    fractalDeriv F α p a b (fun y ↦ -f y) t = -fractalDeriv F α p a b f t := by
  rw [hf.neg.fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp]

/-- Difference rule (predicate form). -/
theorem HasFractalDerivAt.sub {F : Set ℝ} {α p a b : ℝ} {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    HasFractalDerivAt F α p a b (fun y ↦ f y - g y) t (df - dg) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · exact (hasFractalDerivAt_of_mem ht).mpr
      (((hasFractalDerivAt_of_mem ht).mp hf).sub ((hasFractalDerivAt_of_mem ht).mp hg))
  · rw [hasFractalDerivAt_of_notMem ht] at hf hg ⊢
    simp [hf, hg]

/-- Difference rule (value form). -/
theorem fractalDeriv_sub {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    fractalDeriv F α p a b (fun y ↦ f y - g y) t =
      fractalDeriv F α p a b f t - fractalDeriv F α p a b g t := by
  rw [(hf.sub hg).fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp, hg.fractalDeriv_eq hF hp]

/-- Proposition 2.1 (Leibniz product rule, predicate form):
$D_F^\alpha (fg)(t) = f(t) D_F^\alpha g(t) + g(t) D_F^\alpha f(t)$. -/
theorem HasFractalDerivAt.mul {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    HasFractalDerivAt F α p a b (fun y ↦ f y * g y) t (f t * dg + g t * df) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · have hg_cont : IsFContinuousAtOn F a b g t := hg.isFContinuousAtOn hF hp ht
    rw [hasFractalDerivAt_iff_tendsto ht] at hf hg ⊢
    have hg_lim := hg_cont.tendsto_punctured_staircase (α := α) (p := p)
    have hcomb : Tendsto
        (fun y ↦ ((staircase F α p y - staircase F α p t)⁻¹ * (f y - f t)) * g y +
          f t * ((staircase F α p y - staircase F α p t)⁻¹ * (g y - g t)))
        (𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t)
        (𝓝 (df * g t + f t * dg)) :=
      (hf.mul hg_lim).add (tendsto_const_nhds.mul hg)
    have heq : (fun y ↦ ((staircase F α p y - staircase F α p t)⁻¹ * (f y - f t)) * g y +
          f t * ((staircase F α p y - staircase F α p t)⁻¹ * (g y - g t))) =
        (fun y ↦ (staircase F α p y - staircase F α p t)⁻¹ * (f y * g y - f t * g t)) := by
      ext y
      ring
    rw [heq, add_comm, mul_comm df (g t)] at hcomb
    exact hcomb
  · rw [hasFractalDerivAt_of_notMem ht] at hf hg ⊢
    simp [hf, hg]

/-- Proposition 2.1 (Leibniz product rule, value form). -/
theorem fractalDeriv_mul {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg) :
    fractalDeriv F α p a b (fun y ↦ f y * g y) t =
      f t * fractalDeriv F α p a b g t + g t * fractalDeriv F α p a b f t := by
  rw [(hf.mul hF hp hg).fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp,
    hg.fractalDeriv_eq hF hp]

/-- Proposition 2.1 (Leibniz product rule, `IsFractalDerivableOn` form). -/
theorem IsFractalDerivableOn.fractalDeriv_mul {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ}
    (hf : IsFractalDerivableOn F α p a b f) (hg : IsFractalDerivableOn F α p a b g)
    {t : ℝ} (ht : t ∈ Icc a b) :
    fractalDeriv F α p a b (fun y ↦ f y * g y) t =
      f t * fractalDeriv F α p a b g t + g t * fractalDeriv F α p a b f t := by
  rw [isFractalDerivableOn_def] at hf hg
  obtain ⟨df, hdf⟩ := hf t ht
  obtain ⟨dg, hdg⟩ := hg t ht
  exact Papers.arxiv_2511_00036.fractalDeriv_mul hF hp hdf hdg

/-- Reciprocal rule (predicate form): $D_F^\alpha (1/g)(t) = -D_F^\alpha g(t) / g(t)^2$. -/
theorem HasFractalDerivAt.inv {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g : ℝ → ℝ} {t dg : ℝ}
    (hg : HasFractalDerivAt F α p a b g t dg) (hgt : g t ≠ 0) :
    HasFractalDerivAt F α p a b (fun y ↦ (g y)⁻¹) t (-dg / g t ^ 2) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · have hg_cont : IsFContinuousAtOn F a b g t := hg.isFContinuousAtOn hF hp ht
    rw [hasFractalDerivAt_iff_tendsto ht] at hg ⊢
    let L := 𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t
    have hg_lim : Tendsto g L (𝓝 (g t)) := hg_cont.tendsto_punctured_staircase
    have hg_ne : ∀ᶠ y in L, g y ≠ 0 :=
      hg_lim.eventually (isOpen_ne.mem_nhds hgt)
    have hnum : Tendsto (fun y ↦ -((staircase F α p y - staircase F α p t)⁻¹ * (g y - g t)))
        L (𝓝 (-dg)) := hg.neg
    have hden : Tendsto (fun y ↦ g y * g t) L (𝓝 (g t ^ 2)) := by
      simpa [sq] using hg_lim.mul tendsto_const_nhds
    have hdiv : Tendsto
        (fun y ↦ -((staircase F α p y - staircase F α p t)⁻¹ * (g y - g t)) / (g y * g t))
        L (𝓝 (-dg / g t ^ 2)) :=
      hnum.div hden (pow_ne_zero 2 hgt)
    refine hdiv.congr' ?_
    filter_upwards [hg_ne] with y hy
    field_simp [hy, hgt]
    ring
  · rw [hasFractalDerivAt_of_notMem ht] at hg ⊢
    simp [hg]

/-- Proposition 2.1 (quotient rule, predicate form):
$D_F^\alpha (f/g)(t) = (g(t) D_F^\alpha f(t) - f(t) D_F^\alpha g(t)) / g(t)^2$. -/
theorem HasFractalDerivAt.div {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg)
    (hgt : g t ≠ 0) :
    HasFractalDerivAt F α p a b (fun y ↦ f y / g y) t ((g t * df - f t * dg) / g t ^ 2) := by
  have hmul := hf.mul hF hp (hg.inv hF hp hgt)
  have hval : f t * (-dg / g t ^ 2) + (g t)⁻¹ * df = (g t * df - f t * dg) / g t ^ 2 := by
    field_simp [hgt]
    ring
  convert hmul using 1
  · ext y
    exact div_eq_mul_inv (f y) (g y)
  · exact hval.symm

/-- Proposition 2.1 (quotient rule, value form). -/
theorem fractalDeriv_div {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hg : HasFractalDerivAt F α p a b g t dg)
    (hgt : g t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ f y / g y) t =
      (g t * fractalDeriv F α p a b f t - f t * fractalDeriv F α p a b g t) / g t ^ 2 := by
  rw [(hf.div hF hp hg hgt).fractalDeriv_eq hF hp, hf.fractalDeriv_eq hF hp,
    hg.fractalDeriv_eq hF hp]

/-- Proposition 2.1 (quotient rule, `IsFractalDerivableOn` form). -/
theorem IsFractalDerivableOn.fractalDeriv_div {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f g : ℝ → ℝ}
    (hf : IsFractalDerivableOn F α p a b f) (hg : IsFractalDerivableOn F α p a b g)
    {t : ℝ} (ht : t ∈ Icc a b) (hgt : g t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ f y / g y) t =
      (g t * fractalDeriv F α p a b f t - f t * fractalDeriv F α p a b g t) / g t ^ 2 := by
  rw [isFractalDerivableOn_def] at hf hg
  obtain ⟨df, hdf⟩ := hf t ht
  obtain ⟨dg, hdg⟩ := hg t ht
  exact Papers.arxiv_2511_00036.fractalDeriv_div hF hp hdf hdg hgt

/-! ### Chain Rules and Elementary Staircase Compositions -/

/-- General chain rule: if $g$ has classical derivative $dg$ at $f(t)$ and $f$ has
$F^\alpha$-derivative $df$ at $t$ on an $\alpha$-perfect support, then $g \circ f$ has
$F^\alpha$-derivative $dg \cdot df$ at $t$. -/
theorem HasDerivAt.comp_hasFractalDerivAt {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g f : ℝ → ℝ}
    {t dg df : ℝ} (hg : HasDerivAt g dg (f t))
    (hf : HasFractalDerivAt F α p a b f t df) :
    HasFractalDerivAt F α p a b (g ∘ f) t (dg * df) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · have hf_cont : IsFContinuousAtOn F a b f t := hf.isFContinuousAtOn hF hp ht
    rw [hasFractalDerivAt_iff_tendsto ht] at hf ⊢
    let L := 𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t
    let q : ℝ → ℝ := Function.update (slope g (f t)) (f t) dg
    have hq_at : q (f t) = dg := Function.update_self (f t) dg (slope g (f t))
    have hq_cont : ContinuousAt q (f t) := by
      refine continuousWithinAt_compl_self.mp ?_
      rw [ContinuousWithinAt, hq_at]
      have hslope := hasDerivAt_iff_tendsto_slope.mp hg
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ f t)
      simp [q, hz]
    have hf_lim : Tendsto f L (𝓝 (f t)) := hf_cont.tendsto_punctured_staircase
    have hq_lim : Tendsto (fun y ↦ q (f y)) L (𝓝 dg) := by
      rw [← hq_at]
      exact hq_cont.tendsto.comp hf_lim
    have hprod := hq_lim.mul hf
    have heq : (fun y ↦ q (f y) * ((staircase F α p y - staircase F α p t)⁻¹ * (f y - f t))) =
        (fun y ↦ (staircase F α p y - staircase F α p t)⁻¹ * ((g ∘ f) y - (g ∘ f) t)) := by
      ext y
      by_cases hfy : f y = f t
      · simp [Function.comp_apply, hfy]
      · have hqy : q (f y) = (f y - f t)⁻¹ * (g (f y) - g (f t)) := by
          simp [q, hfy, slope, smul_eq_mul]
        have hsub_ne : f y - f t ≠ 0 := sub_ne_zero.mpr hfy
        simp only [Function.comp_apply, hqy]
        field_simp [hsub_ne]
    rw [heq] at hprod
    exact hprod
  · rw [hasFractalDerivAt_of_notMem ht] at hf ⊢
    simp [hf]

/-- General chain rule (value form). -/
theorem fractalDeriv_comp_of_hasDerivAt {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g f : ℝ → ℝ} {t dg df : ℝ}
    (hg : HasDerivAt g dg (f t)) (hf : HasFractalDerivAt F α p a b f t df) :
    fractalDeriv F α p a b (g ∘ f) t = dg * fractalDeriv F α p a b f t := by
  rw [(HasDerivAt.comp_hasFractalDerivAt hF hp hg hf).fractalDeriv_eq hF hp,
    hf.fractalDeriv_eq hF hp]

/-- Chain rule for compositions $g \circ S_F^\alpha$ with the staircase function. -/
theorem hasFractalDerivAt_comp_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g : ℝ → ℝ} {t dg : ℝ}
    (hg : HasDerivAt g dg (staircase F α p t)) :
    HasFractalDerivAt F α p a b (g ∘ staircase F α p) t (dg * charFun F a b t) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · rw [charFun_of_mem ht, mul_one]
    have hcont : ContinuousWithinAt (staircase F α p) (F ∩ Icc a b) t :=
      (continuousOn_staircase hF hp t ht.2).mono inter_subset_right
    exact (hasFractalDerivAt_of_mem ht).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_comp_staircase hg hcont)
  · rw [charFun_of_notMem ht, mul_zero]
    exact (hasFractalDerivAt_of_notMem ht).mpr rfl

/-- Chain rule for $g \circ S_F^\alpha$ (value form). -/
theorem fractalDeriv_comp_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g : ℝ → ℝ} {t dg : ℝ}
    (hg : HasDerivAt g dg (staircase F α p t)) :
    fractalDeriv F α p a b (g ∘ staircase F α p) t = dg * charFun F a b t :=
  (hasFractalDerivAt_comp_staircase hF hp hg).fractalDeriv_eq hF hp

/-- Chain rule for $g(k S_F^\alpha(t) + c)$. -/
theorem fractalDeriv_comp_affine_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g : ℝ → ℝ} {k c t dg : ℝ}
    (hg : HasDerivAt g dg (k * staircase F α p t + c)) :
    fractalDeriv F α p a b (fun y ↦ g (k * staircase F α p y + c)) t =
      dg * k * charFun F a b t := by
  have haff : HasDerivAt (fun x ↦ k * x + c) k (staircase F α p t) := by
    simpa using ((hasDerivAt_id (staircase F α p t)).const_mul k).add_const c
  exact fractalDeriv_comp_staircase hF hp (hg.comp (staircase F α p t) haff)

/-- $F^\alpha$-derivative of $(S_F^\alpha(t))^n$. -/
theorem fractalDeriv_staircase_pow {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (n : ℕ) (t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ (staircase F α p y) ^ n) t =
      (n : ℝ) * (staircase F α p t) ^ (n - 1) * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (hasDerivAt_pow n (staircase F α p t))

/-- $F^\alpha$-derivative of $\exp(k S_F^\alpha(t) + c)$. -/
theorem fractalDeriv_exp_affine_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (k c t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ Real.exp (k * staircase F α p y + c)) t =
      Real.exp (k * staircase F α p t + c) * k * charFun F a b t :=
  fractalDeriv_comp_affine_staircase hF hp (Real.hasDerivAt_exp _)

/-- $F^\alpha$-derivative of $\exp(S_F^\alpha(t))$. -/
theorem fractalDeriv_exp_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ Real.exp (staircase F α p y)) t =
      Real.exp (staircase F α p t) * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (Real.hasDerivAt_exp _)

/-- $F^\alpha$-derivative of $\exp(k (S_F^\alpha(t))^2)$. -/
theorem fractalDeriv_exp_mul_sq_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (k t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ Real.exp (k * (staircase F α p y) ^ 2)) t =
      Real.exp (k * (staircase F α p t) ^ 2) * (k * (2 * (staircase F α p t) ^ 1)) *
        charFun F a b t := by
  have hsq : HasDerivAt (fun x ↦ k * x ^ 2) (k * (2 * (staircase F α p t) ^ 1))
      (staircase F α p t) := by
    simpa using (hasDerivAt_pow 2 (staircase F α p t)).const_mul k
  exact fractalDeriv_comp_staircase hF hp ((Real.hasDerivAt_exp _).comp _ hsq)

/-- $F^\alpha$-derivative of $\log(k S_F^\alpha(t))$ when $k S_F^\alpha(t) \neq 0$. -/
theorem fractalDeriv_log_mul_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {k t : ℝ}
    (hne : k * staircase F α p t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ Real.log (k * staircase F α p y)) t =
      (k * staircase F α p t)⁻¹ * k * charFun F a b t := by
  simpa using fractalDeriv_comp_affine_staircase (c := 0) hF hp
    (by simpa using Real.hasDerivAt_log hne)

/-- $F^\alpha$-derivative of $\log(S_F^\alpha(t))$ when $S_F^\alpha(t) \neq 0$. -/
theorem fractalDeriv_log_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {t : ℝ}
    (hne : staircase F α p t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ Real.log (staircase F α p y)) t =
      (staircase F α p t)⁻¹ * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (Real.hasDerivAt_log hne)

/-- $F^\alpha$-derivative of $\sin(S_F^\alpha(t))$. -/
theorem fractalDeriv_sin_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ Real.sin (staircase F α p y)) t =
      Real.cos (staircase F α p t) * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (Real.hasDerivAt_sin _)

/-- $F^\alpha$-derivative of $\cos(S_F^\alpha(t))$. -/
theorem fractalDeriv_cos_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (t : ℝ) :
    fractalDeriv F α p a b (fun y ↦ Real.cos (staircase F α p y)) t =
      -Real.sin (staircase F α p t) * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (Real.hasDerivAt_cos _)

/-- $F^\alpha$-derivative of $\tan(S_F^\alpha(t) + c)$ when $\cos(S_F^\alpha(t) + c) \neq 0$. -/
theorem fractalDeriv_tan_staircase_add_const {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {c t : ℝ}
    (hcos : Real.cos (staircase F α p t + c) ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ Real.tan (staircase F α p y + c)) t =
      (1 / Real.cos (staircase F α p t + c) ^ 2) * charFun F a b t := by
  simpa using fractalDeriv_comp_affine_staircase (k := 1) (c := c) hF hp
    (by simpa using Real.hasDerivAt_tan hcos)

/-- $F^\alpha$-derivative of $\arctan(f(t))$. -/
theorem fractalDeriv_arctan_comp {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) :
    fractalDeriv F α p a b (fun y ↦ Real.arctan (f y)) t =
      (1 / (1 + (f t) ^ 2)) * fractalDeriv F α p a b f t :=
  fractalDeriv_comp_of_hasDerivAt hF hp (Real.hasDerivAt_arctan (f t)) hf

/-- $F^\alpha$-derivative of $(S_F^\alpha(t) + c)^{-1}$ when $S_F^\alpha(t) + c \neq 0$. -/
theorem fractalDeriv_inv_staircase_add_const {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {c t : ℝ}
    (hne : staircase F α p t + c ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ (staircase F α p y + c)⁻¹) t =
      -((staircase F α p t + c) ^ 2)⁻¹ * charFun F a b t := by
  have hg : HasDerivAt (fun x ↦ (x + c)⁻¹) (-((staircase F α p t + c) ^ 2)⁻¹)
      (staircase F α p t) := by
    simpa [Function.comp_def] using (hasDerivAt_inv hne).comp (staircase F α p t)
      ((hasDerivAt_id (staircase F α p t)).add_const c)
  exact fractalDeriv_comp_staircase hF hp hg

/-- $F^\alpha$-derivative of $(S_F^\alpha(t))^{-1}$ when $S_F^\alpha(t) \neq 0$. -/
theorem fractalDeriv_inv_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {t : ℝ}
    (hne : staircase F α p t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ (staircase F α p y)⁻¹) t =
      -((staircase F α p t) ^ 2)⁻¹ * charFun F a b t :=
  fractalDeriv_comp_staircase hF hp (hasDerivAt_inv hne)

/-- The staircase function $S_F^\alpha$ is $F$-continuous at every point of $F \cap [a, b]$. -/
theorem isFContinuousAtOn_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {t : ℝ} (ht : t ∈ F ∩ Icc a b) :
    IsFContinuousAtOn F a b (staircase F α p) t :=
  isFContinuousOnIcc_iff.mp (continuousOn_imp_isFContinuousOnIcc F (continuousOn_staircase hF hp))
    t ht

/-- Power rule for general $F^\alpha$-differentiable functions (predicate form). -/
theorem HasFractalDerivAt.pow {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (n : ℕ) :
    HasFractalDerivAt F α p a b (fun y ↦ (f y) ^ n) t ((n : ℝ) * (f t) ^ (n - 1) * df) :=
  HasDerivAt.comp_hasFractalDerivAt hF hp (hasDerivAt_pow n (f t)) hf

/-- Power rule for general $F^\alpha$-differentiable functions (value form). -/
theorem fractalDeriv_pow {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (n : ℕ) :
    fractalDeriv F α p a b (fun y ↦ (f y) ^ n) t =
      (n : ℝ) * (f t) ^ (n - 1) * fractalDeriv F α p a b f t :=
  (hf.pow hF hp n).fractalDeriv_eq hF hp |>.trans (by rw [hf.fractalDeriv_eq hF hp])

/-- Exponential chain rule for general $F^\alpha$-differentiable functions (predicate form). -/
theorem HasFractalDerivAt.exp {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) :
    HasFractalDerivAt F α p a b (fun y ↦ Real.exp (f y)) t (Real.exp (f t) * df) :=
  HasDerivAt.comp_hasFractalDerivAt hF hp (Real.hasDerivAt_exp (f t)) hf

/-- Exponential chain rule for general $F^\alpha$-differentiable functions (value form). -/
theorem fractalDeriv_exp {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) :
    fractalDeriv F α p a b (fun y ↦ Real.exp (f y)) t =
      Real.exp (f t) * fractalDeriv F α p a b f t :=
  (hf.exp hF hp).fractalDeriv_eq hF hp |>.trans (by rw [hf.fractalDeriv_eq hF hp])

/-- Logarithmic derivative rule for general $F^\alpha$-differentiable functions (predicate form). -/
theorem HasFractalDerivAt.log {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hft : f t ≠ 0) :
    HasFractalDerivAt F α p a b (fun y ↦ Real.log (f y)) t ((f t)⁻¹ * df) :=
  HasDerivAt.comp_hasFractalDerivAt hF hp (Real.hasDerivAt_log hft) hf

/-- Logarithmic derivative rule for general $F^\alpha$-differentiable functions (value form). -/
theorem fractalDeriv_log {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFractalDerivAt F α p a b f t df) (hft : f t ≠ 0) :
    fractalDeriv F α p a b (fun y ↦ Real.log (f y)) t =
      (f t)⁻¹ * fractalDeriv F α p a b f t :=
  (hf.log hF hp hft).fractalDeriv_eq hF hp |>.trans (by rw [hf.fractalDeriv_eq hF hp])

/-! ### Fractal-Primitives, Set of Change, and Indefinite $F^\alpha$-Integral -/

/-- Example 2.1: the staircase function $S_F^\alpha$ is a fractal-primitive of $\chi_F$. -/
theorem isFractalPrimitive_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) :
    IsFractalPrimitive F α p a b (charFun F a b) (staircase F α p) := by
  rw [isFractalPrimitive_def, isFractalDerivableOn_def]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases ht : t ∈ F ∩ Icc a b
    · exact ⟨1, (hasFractalDerivAt_of_mem ht).mpr
        (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) t)⟩
    · exact ⟨0, (hasFractalDerivAt_of_notMem ht).mpr rfl⟩
  · rw [fractalDeriv_staircase_eq_charFun hF hp t]
    by_cases ht : t ∈ F ∩ Icc a b
    · rw [charFun_of_mem ht, indicator_of_mem ht, charFun_of_mem ht]
    · rw [charFun_of_notMem ht, indicator_of_notMem ht]

/-- Proposition 2.2: adding a real constant to a fractal-primitive of $f$ yields another
fractal-primitive of $f$. -/
theorem IsFractalPrimitive.add_const {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f Ψ : ℝ → ℝ}
    (hΨ : IsFractalPrimitive F α p a b f Ψ) (c : ℝ) :
    IsFractalPrimitive F α p a b f (fun t ↦ Ψ t + c) := by
  rw [isFractalPrimitive_def, isFractalDerivableOn_def] at hΨ ⊢
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hΨ.1 t ht
    exact ⟨d + 0, hd.add (hasFractalDerivAt_const F α p a b c t)⟩
  · obtain ⟨d, hd⟩ := hΨ.1 t ht
    rw [fractalDeriv_add hF hp hd (hasFractalDerivAt_const F α p a b c t),
      fractalDeriv_const hF hp c t, add_zero, hΨ.2 t ht]

/-- Example 2.2 (first part): the set of change of any constant function is empty. -/
@[simp]
theorem setOfChange_const (a b c : ℝ) : setOfChange a b (fun _ ↦ c) = ∅ := by
  ext t
  simp only [mem_setOfChange_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hall
  obtain ⟨y₁, _, y₂, _, hne⟩ := hall 1 zero_lt_one
  exact hne rfl

/-- Example 2.2 (second part): on any nondegenerate interval $[a, b]$ ($a < b$), the set of
change of the identity function is $[a, b]$. -/
theorem setOfChange_id {a b : ℝ} (hab : a < b) : setOfChange a b id = Icc a b := by
  ext t
  simp only [mem_setOfChange_iff, id_eq, and_iff_left_iff_imp]
  intro ht δ hδ
  by_cases htb : t < b
  · refine ⟨t, ⟨⟨by linarith, by linarith⟩, ht⟩, min b (t + δ / 2), ?_, ?_⟩
    · refine ⟨⟨lt_min (by linarith [ht.1]) (by linarith), ?_⟩, ⟨?_, min_le_left _ _⟩⟩
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact le_min hab.le (by linarith [ht.1])
    · exact ne_of_lt (lt_min htb (by linarith))
  · have hteq : t = b := le_antisymm ht.2 (not_lt.mp htb)
    subst hteq
    refine ⟨max a (t - δ / 2), ?_, t, ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨le_max_left _ _, max_le hab.le (by linarith)⟩⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact lt_of_le_of_lt (max_le hab.le (by linarith)) (by linarith)
    · exact ne_of_lt (max_lt hab (by linarith))

private lemma const_on_Icc_of_disjoint_setOfChange {a b u v : ℝ} {H : ℝ → ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v)
    (hcont : ContinuousOn H (Icc a b))
    (hdisj : ∀ z ∈ Ioo u v, z ∉ setOfChange a b H) :
    H v = H u := by
  let t₀ := (u + v) / 2
  have ht₀ : t₀ ∈ Ioo u v := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let U := {t : ℝ | H t = H t₀}
  let V := {t : ℝ | H t ≠ H t₀}
  have hlocal : ∀ t ∈ Ioo u v, ∃ δ > 0, ∀ z ∈ Ioo (t - δ) (t + δ) ∩ Ioo u v, H z = H t := by
    intro t ht
    have htab : t ∈ Icc a b := ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩
    have hnot := hdisj t ht
    rw [mem_setOfChange_iff] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hconst⟩ := hnot htab
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hzab : z ∈ Icc a b := ⟨hu.1.trans hz.2.1.le, hz.2.2.le.trans hv.2⟩
    exact hconst z ⟨hz.1, hzab⟩ t ⟨⟨by linarith, by linarith⟩, htab⟩
  have hU_open : IsOpen (Ioo u v ∩ U) := by
    rw [Metric.isOpen_iff]
    intro t ⟨htu, htU⟩
    obtain ⟨δ, hδ, hconst⟩ := hlocal t htu
    refine ⟨min δ (min (t - u) (v - t)),
      lt_min hδ (lt_min (sub_pos.mpr htu.1) (sub_pos.mpr htu.2)), fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hzr1 : t - δ < z := by linarith [min_le_left δ (min (t - u) (v - t))]
    have hzr2 : z < t + δ := by linarith [min_le_left δ (min (t - u) (v - t))]
    have hzu : u < z := by
      linarith [min_le_right δ (min (t - u) (v - t)), min_le_left (t - u) (v - t)]
    have hzv : z < v := by
      linarith [min_le_right δ (min (t - u) (v - t)), min_le_right (t - u) (v - t)]
    refine ⟨⟨hzu, hzv⟩, ?_⟩
    change H z = H t₀
    rw [hconst z ⟨⟨hzr1, hzr2⟩, ⟨hzu, hzv⟩⟩]
    exact htU
  have hV_open : IsOpen (Ioo u v ∩ V) := by
    rw [Metric.isOpen_iff]
    intro t ⟨htu, htV⟩
    obtain ⟨δ, hδ, hconst⟩ := hlocal t htu
    refine ⟨min δ (min (t - u) (v - t)),
      lt_min hδ (lt_min (sub_pos.mpr htu.1) (sub_pos.mpr htu.2)), fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hzr1 : t - δ < z := by linarith [min_le_left δ (min (t - u) (v - t))]
    have hzr2 : z < t + δ := by linarith [min_le_left δ (min (t - u) (v - t))]
    have hzu : u < z := by
      linarith [min_le_right δ (min (t - u) (v - t)), min_le_left (t - u) (v - t)]
    have hzv : z < v := by
      linarith [min_le_right δ (min (t - u) (v - t)), min_le_right (t - u) (v - t)]
    refine ⟨⟨hzu, hzv⟩, ?_⟩
    change H z ≠ H t₀
    rw [hconst z ⟨⟨hzr1, hzr2⟩, ⟨hzu, hzv⟩⟩]
    exact htV
  have hioo_eq : ∀ t ∈ Ioo u v, H t = H t₀ := by
    intro t ht
    by_contra hne
    have hsub : Ioo u v ⊆ (Ioo u v ∩ U) ∪ (Ioo u v ∩ V) := by
      intro z hz
      by_cases hz0 : H z = H t₀
      · exact Or.inl ⟨hz, hz0⟩
      · exact Or.inr ⟨hz, hz0⟩
    have hneU : (Ioo u v ∩ (Ioo u v ∩ U)).Nonempty := ⟨t₀, ht₀, ht₀, rfl⟩
    have hneV : (Ioo u v ∩ (Ioo u v ∩ V)).Nonempty := ⟨t, ht, ht, hne⟩
    obtain ⟨w, _, ⟨_, hwU⟩, ⟨_, hwV⟩⟩ :=
      isPreconnected_Ioo (Ioo u v ∩ U) (Ioo u v ∩ V) hU_open hV_open hsub hneU hneV
    exact hwV hwU
  have hcont_uv : ContinuousOn H (Icc u v) := hcont.mono (Icc_subset_Icc hu.1 hv.2)
  have hclosed_eq : IsClosed (Icc u v ∩ H ⁻¹' {H t₀}) :=
    hcont_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub_cl : closure (Ioo u v) ⊆ Icc u v ∩ H ⁻¹' {H t₀} :=
    hclosed_eq.closure_subset_iff.mpr fun z hz ↦ ⟨Ioo_subset_Icc_self hz, hioo_eq z hz⟩
  rw [closure_Ioo huv.ne] at hsub_cl
  have hv_eq : H v = H t₀ := (hsub_cl ⟨huv.le, le_rfl⟩).2
  have hu_eq : H u = H t₀ := (hsub_cl ⟨le_rfl, huv.le⟩).2
  rw [hv_eq, hu_eq]

private lemma const_on_Icc_of_staircase_eq {F : Set ℝ} {α a b p u v : ℝ} {H : ℝ → ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v)
    (hS_eq : staircase F α p v = staircase F α p u)
    (hcont : ContinuousOn H (Icc a b))
    (hsch : setOfChange a b H ⊆ F ∩ Icc a b) :
    H v = H u := by
  refine const_on_Icc_of_disjoint_setOfChange hu hv huv hcont fun w hw hw_sch ↦ ?_
  have hwF := hsch hw_sch
  let r := min (w - u) (v - w)
  have hr : 0 < r := lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2)
  have hpos : 0 < μH[α] (Ioo (w - r) (w + r) ∩ (F ∩ Icc a b)) := hF.measure_nhd_pos w hwF r hr
  have hsub : Ioo (w - r) (w + r) ∩ (F ∩ Icc a b) ⊆ F ∩ Icc u v := by
    intro z ⟨hz_ioo, hzF, _⟩
    refine ⟨hzF, ⟨?_, ?_⟩⟩
    · linarith [hz_ioo.1, min_le_left (w - u) (v - w)]
    · linarith [hz_ioo.2, min_le_right (w - u) (v - w)]
  have hdiff := staircase_sub_of_le hF hp hu hv huv.le
  rw [hS_eq, sub_self] at hdiff
  have htoReal : (μH[α] (F ∩ Icc u v)).toReal = 0 :=
    (mul_eq_zero.mp hdiff.symm).resolve_left hF.gamma_pos.ne'
  have hfin := hF.measure_inter_subset_ne_top (Icc_subset_Icc hu.1 hv.2)
  have hzero : μH[α] (F ∩ Icc u v) = 0 := by
    by_contra hne0
    have hpos_m : 0 < (μH[α] (F ∩ Icc u v)).toReal := ENNReal.toReal_pos hne0 hfin
    linarith
  exact hpos.ne' (measure_mono_null hsub hzero)

private lemma mvt_zero_bound_on_fractal {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {H : ℝ → ℝ}
    (hH_deriv : ∀ t ∈ F ∩ Icc a b, HasFractalDerivAt F α p a b H t 0)
    (hcont : ContinuousOn H (Icc a b))
    (hsch : setOfChange a b H ⊆ F ∩ Icc a b)
    {x y ε : ℝ} (hx : x ∈ F ∩ Icc a b) (hy : y ∈ F ∩ Icc a b) (hxy : x ≤ y) (hε : 0 < ε) :
    |H y - H x| ≤ ε * (staircase F α p y - staircase F α p x) := by
  let S := staircase F α p
  let A : Set ℝ := {z ∈ Icc x y | |H z - H x| ≤ ε * (S z - S x)}
  have hxA : x ∈ A := by
    refine ⟨⟨le_rfl, hxy⟩, ?_⟩
    simp
  have hbdd : BddAbove A := ⟨y, fun _ hz ↦ hz.1.2⟩
  have hA_closed : IsClosed A := by
    have hxy_sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.2.1 hy.2.2
    have hH_xy : ContinuousOn H (Icc x y) := hcont.mono hxy_sub
    have hS_xy : ContinuousOn S (Icc x y) := (continuousOn_staircase hF hp).mono hxy_sub
    have hφ : ContinuousOn (fun z ↦ |H z - H x| - ε * (S z - S x)) (Icc x y) :=
      (hH_xy.sub continuousOn_const).abs.sub
        (continuousOn_const.mul (hS_xy.sub continuousOn_const))
    have heq : A = Icc x y ∩ (fun z ↦ |H z - H x| - ε * (S z - S x)) ⁻¹' Iic 0 := by
      ext z
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
    rw [heq]
    exact hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let m := sSup A
  have hmA : m ∈ A := hA_closed.csSup_mem ⟨x, hxA⟩ hbdd
  have hmy : m ≤ y := hmA.1.2
  have hm_ab : m ∈ Icc a b := ⟨hx.2.1.trans hmA.1.1, hmA.1.2.trans hy.2.2⟩
  suffices hmy_eq : m = y by
    rw [← hmy_eq]
    exact hmA.2
  by_contra hne_y
  have hmy_lt : m < y := lt_of_le_of_ne hmy hne_y
  by_cases hmF : m ∈ F
  · have hmF_ab : m ∈ F ∩ Icc a b := ⟨hmF, hm_ab⟩
    have hderiv := (hasFractalDerivAt_of_mem hmF_ab).mp (hH_deriv m hmF_ab)
    rw [FractalCurveCalculus.hasFDerivCurveAt_iff] at hderiv
    obtain ⟨δ, hδ, hball⟩ := hderiv ε hε
    let r := min y (m + δ / 2)
    have hmr : m < r := lt_min hmy_lt (by linarith)
    have hry : r ≤ y := min_le_left _ _
    have hr_ab : r ∈ Icc a b := ⟨hm_ab.1.trans hmr.le, hry.trans hy.2.2⟩
    let K := (F ∩ Icc a b) ∩ Icc m r
    have hK_comp : IsCompact K := hF.isCompact_inter.inter_right isClosed_Icc
    have hmK : m ∈ K := ⟨hmF_ab, ⟨le_rfl, hmr.le⟩⟩
    let z := sSup K
    have hzK : z ∈ K := hK_comp.sSup_mem ⟨m, hmK⟩
    by_cases hzm : z = m
    · have hnoF : ∀ w ∈ Ioo m r, w ∉ setOfChange a b H := by
        intro w hw hw_sch
        have hwF := hsch hw_sch
        have hwK : w ∈ K := ⟨hwF, ⟨hw.1.le, hw.2.le⟩⟩
        have hw_le : w ≤ z := le_csSup ⟨r, fun _ hu ↦ hu.2.2⟩ hwK
        linarith [hw.1]
      have hHr : H r = H m := const_on_Icc_of_disjoint_setOfChange hm_ab hr_ab hmr hcont hnoF
      have hSr : S m ≤ S r := monotoneOn_staircase hF hp hm_ab hr_ab hmr.le
      have hrA : r ∈ A := by
        refine ⟨⟨hmA.1.1.trans hmr.le, hry⟩, ?_⟩
        rw [hHr]
        calc
          |H m - H x| ≤ ε * (S m - S x) := hmA.2
          _ ≤ ε * (S r - S x) := by gcongr
      have hr_le : r ≤ m := le_csSup hbdd hrA
      linarith
    · have hmz_lt : m < z := lt_of_le_of_ne hzK.2.1 (Ne.symm hzm)
      have hz_ab : z ∈ Icc a b := hzK.1.2
      by_cases hSz : S z = S m
      · have hHz : H z = H m :=
          const_on_Icc_of_staircase_eq hF hp hm_ab hz_ab hmz_lt hSz hcont hsch
        have hzA : z ∈ A := by
          refine ⟨⟨hmA.1.1.trans hmz_lt.le, hzK.2.2.trans hry⟩, ?_⟩
          rw [hHz, hSz]
          exact hmA.2
        have hz_le : z ≤ m := le_csSup hbdd hzA
        linarith
      · have hSm_le : S m ≤ S z := monotoneOn_staircase hF hp hm_ab hz_ab hmz_lt.le
        have hS_pos : 0 < S z - S m := sub_pos.mpr (lt_of_le_of_ne hSm_le (Ne.symm hSz))
        have hz_dist : ‖z - m‖ < δ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmz_lt.le)]
          have hzr : z ≤ m + δ / 2 := hzK.2.2.trans (min_le_right _ _)
          linarith
        have hquo := hball z hzK.1 hSz hz_dist
        rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_inv, abs_of_pos hS_pos] at hquo
        have hHz_step : |H z - H m| ≤ ε * (S z - S m) := by
          have hmul := mul_lt_mul_of_pos_left hquo hS_pos
          rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
          linarith
        have hzA : z ∈ A := by
          refine ⟨⟨hmA.1.1.trans hmz_lt.le, hzK.2.2.trans hry⟩, ?_⟩
          calc
            |H z - H x| = |(H z - H m) + (H m - H x)| := by ring_nf
            _ ≤ |H z - H m| + |H m - H x| := abs_add_le _ _
            _ ≤ ε * (S z - S m) + ε * (S m - S x) := add_le_add hHz_step hmA.2
            _ = ε * (S z - S x) := by ring
        have hz_le : z ≤ m := le_csSup hbdd hzA
        linarith
  · have hm_not_sch : m ∉ setOfChange a b H := fun hmem ↦ hmF (hsch hmem).1
    rw [mem_setOfChange_iff] at hm_not_sch
    push Not at hm_not_sch
    obtain ⟨δ, hδ, hconst⟩ := hm_not_sch hm_ab
    let z := min y (m + δ / 2)
    have hmz_lt : m < z := lt_min hmy_lt (by linarith)
    have hzy : z ≤ y := min_le_left _ _
    have hz_ab : z ∈ Icc a b := ⟨hm_ab.1.trans hmz_lt.le, hzy.trans hy.2.2⟩
    have hm_nbhd : m ∈ Ioo (m - δ) (m + δ) ∩ Icc a b := ⟨⟨by linarith, by linarith⟩, hm_ab⟩
    have hz_nbhd : z ∈ Ioo (m - δ) (m + δ) ∩ Icc a b := by
      refine ⟨⟨by linarith, ?_⟩, hz_ab⟩
      have : z ≤ m + δ / 2 := min_le_right _ _
      linarith
    have hHz : H z = H m := hconst z hz_nbhd m hm_nbhd
    have hSz : S m ≤ S z := monotoneOn_staircase hF hp hm_ab hz_ab hmz_lt.le
    have hzA : z ∈ A := by
      refine ⟨⟨hmA.1.1.trans hmz_lt.le, hzy⟩, ?_⟩
      rw [hHz]
      calc
        |H m - H x| ≤ ε * (S m - S x) := hmA.2
        _ ≤ ε * (S z - S x) := by gcongr
    have hz_le : z ≤ m := le_csSup hbdd hzA
    linarith

/-- Proposition 2.3: if $\Psi$ and $\Phi$ are two fractal-primitives of $f$ on $[a, b]$ whose
difference $H = \Psi - \Phi$ is continuous on $[a, b]$ with $\mathrm{Sch}(H) \subseteq F \cap
[a, b]$, then $\Psi(t) = \Phi(t) + c$ for a constant $c \in \mathbb{R}$ across all
$t \in F \cap [a, b]$. -/
theorem IsFractalPrimitive.sub_eq_const_on_fractal {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f Ψ Φ : ℝ → ℝ}
    (hΨ : IsFractalPrimitive F α p a b f Ψ) (hΦ : IsFractalPrimitive F α p a b f Φ)
    (hcont : ContinuousOn (fun t ↦ Ψ t - Φ t) (Icc a b))
    (hsch : setOfChange a b (fun t ↦ Ψ t - Φ t) ⊆ F ∩ Icc a b) :
    ∃ c : ℝ, ∀ t ∈ F ∩ Icc a b, Ψ t = Φ t + c := by
  let H : ℝ → ℝ := fun t ↦ Ψ t - Φ t
  rw [isFractalPrimitive_def, isFractalDerivableOn_def] at hΨ hΦ
  have hH_deriv : ∀ t ∈ F ∩ Icc a b, HasFractalDerivAt F α p a b H t 0 := by
    intro t ht
    obtain ⟨d₁, hd₁⟩ := hΨ.1 t ht.2
    obtain ⟨d₂, hd₂⟩ := hΦ.1 t ht.2
    have hd₁_eq : d₁ = f t := by
      rw [← hd₁.fractalDeriv_eq hF hp, hΨ.2 t ht.2, indicator_of_mem ht]
    have hd₂_eq : d₂ = f t := by
      rw [← hd₂.fractalDeriv_eq hF hp, hΦ.2 t ht.2, indicator_of_mem ht]
    rw [hd₁_eq] at hd₁
    rw [hd₂_eq] at hd₂
    simpa [H, sub_self] using hd₁.sub hd₂
  have hH_eq_of_le : ∀ x ∈ F ∩ Icc a b, ∀ y ∈ F ∩ Icc a b, x ≤ y → H y = H x := by
    intro x hx y hy hxy
    have hbound : ∀ ε > 0, |H y - H x| ≤ ε * (staircase F α p y - staircase F α p x) :=
      fun ε hε ↦ mvt_zero_bound_on_fractal hF hp hH_deriv hcont hsch hx hy hxy hε
    have habs : |H y - H x| = 0 := by
      by_contra hne
      have hpos : 0 < |H y - H x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hS_nonneg : 0 ≤ staircase F α p y - staircase F α p x :=
        sub_nonneg.mpr (monotoneOn_staircase hF hp hx.2 hy.2 hxy)
      let ε := |H y - H x| / (2 * (staircase F α p y - staircase F α p x + 1))
      have hden_pos : 0 < 2 * (staircase F α p y - staircase F α p x + 1) := by linarith
      have hε : 0 < ε := div_pos hpos hden_pos
      have h1 := hbound ε hε
      have h2 : ε * (staircase F α p y - staircase F α p x) < |H y - H x| := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  obtain ⟨t₀, ht₀⟩ := hF.nonempty_inter
  refine ⟨Ψ t₀ - Φ t₀, fun t ht ↦ ?_⟩
  have hHt : H t = H t₀ := by
    rcases le_total t₀ t with hle | hle
    · exact hH_eq_of_le t₀ ht₀ t ht hle
    · exact (hH_eq_of_le t ht t₀ ht₀ hle).symm
  dsimp [H] at hHt
  linarith

/-- Example 2.3: $S_F^\alpha(t) + c$ belongs to the indefinite $F^\alpha$-integral
$\int \chi_F(t)\,d_F^\alpha t$ for every constant $c \in \mathbb{R}$. -/
theorem staircase_add_const_mem_indefiniteFractalIntegral {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (c : ℝ) :
    (fun t ↦ staircase F α p t + c) ∈ indefiniteFractalIntegral F α p a b (charFun F a b) := by
  rw [mem_indefiniteFractalIntegral_iff]
  exact (isFractalPrimitive_staircase hF hp).add_const hF hp c

/-- Example 2.3 (uniqueness direction via Proposition 2.3): every primitive
$\Psi \in \int \chi_F(t)\,d_F^\alpha t$ such that $\Psi - S_F^\alpha$ is continuous on $[a, b]$
and $\mathrm{Sch}(\Psi - S_F^\alpha) \subseteq F \cap [a, b]$ satisfies
$\Psi(t) = S_F^\alpha(t) + c$ on $F \cap [a, b]$ for some constant $c \in \mathbb{R}$. -/
theorem eq_staircase_add_const_of_mem_indefiniteFractalIntegral {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {Ψ : ℝ → ℝ}
    (hΨ : Ψ ∈ indefiniteFractalIntegral F α p a b (charFun F a b))
    (hcont : ContinuousOn (fun t ↦ Ψ t - staircase F α p t) (Icc a b))
    (hsch : setOfChange a b (fun t ↦ Ψ t - staircase F α p t) ⊆ F ∩ Icc a b) :
    ∃ c : ℝ, ∀ t ∈ F ∩ Icc a b, Ψ t = staircase F α p t + c :=
  (mem_indefiniteFractalIntegral_iff.mp hΨ).sub_eq_const_on_fractal hF hp
    (isFractalPrimitive_staircase hF hp) hcont hsch

end Papers.arxiv_2511_00036
