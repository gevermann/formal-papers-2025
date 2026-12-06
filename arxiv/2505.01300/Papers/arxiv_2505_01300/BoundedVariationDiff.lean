module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JordanDecomposition
public import Papers.arxiv_2505_01300.LebesgueDifferentiation

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lebesgue Differentiation Theorem for BV Functions and Integral Increments

This module establishes the differentiation theory for Hardy-Krause bounded variation functions and
the joint-increment formula for indefinite rectangle Lebesgue integrals on `Icc a b ⊆ Fin n → ℝ`:

1. **Lebesgue differentiation theorem for BV functions and quadrant derivatives**: via the Jordan
   decomposition `f = totalVariation f a - (totalVariation f a - f)`, every function `f`
   satisfying `IsJointBVOn f a b` is jointly differentiable almost everywhere on `Icc a b`, its
   joint derivative is integrable on `Icc a b`, satisfies the pointwise bound
   `|jointDeriv f x| ≤ jointDeriv (totalVariation f a ·) x` almost everywhere and the total
   variation integral bound `∫ x in Icc a b, |jointDeriv f x| ≤ totalVariation f a b`, and
   possesses quadrant joint derivatives in every quadrant `ε : Fin n → Bool` that exist and
   coincide almost everywhere.
2. **Set-integral joint-increment bridge**: for integrable `g`, the joint increment of the
   indefinite rectangle integral `y ↦ ∫ z in Icc a y, g z` over `[u, v]` equals
   `∫ z in Icc u v, g z`, and nonnegativity of `g` yields joint monotonicity.

## Main declarations

* `Papers.arxiv_2505_01300.IsJointBVOn.ae_jointDifferentiableAt`,
  `Papers.arxiv_2505_01300.IsJointBVOn.aestronglyMeasurable_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointBVOn.integrableOn_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointBVOn.ae_abs_jointDeriv_le`,
  `Papers.arxiv_2505_01300.IsJointBVOn.integral_abs_jointDeriv_le_totalVariation`.
* `Papers.arxiv_2505_01300.IsJointBVOn.ae_quadrantJointDifferentiableAt`,
  `Papers.arxiv_2505_01300.IsJointBVOn.ae_quadrantJointDeriv_eq`.
* `Papers.arxiv_2505_01300.jointIncrement_setIntegral_Icc`,
  `Papers.arxiv_2505_01300.jointIncrement_setIntegral_Icc_of_integrableOn`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_setIntegral_Icc`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_setIntegral_Icc_of_integrableOn`.

## Source correspondence

Formalized from `main.tex` (Section 1, Theorem 1.5 and quadrant
derivative remark at lines 158–167; Section 2.5, Proof of Theorem 1.5 at lines 702–753; and the
set-integral bridge for Corollary 1.8 at lines 908–982).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section BVDerivatives

variable {n : ℕ}

/-! ### Differentiation and quadrant derivatives of bounded variation functions -/

private lemma eventually_Icc_add_subset_of_mem_interior {s : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ interior s) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ Icc x (x + fun _ ↦ h) ⊆ s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  refine ⟨hh.1, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (hh.1.trans hh.2)]
  intro i
  have h1 := hy.1 i
  have h2 := hy.2 i
  rw [Pi.add_apply] at h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩

private lemma exists_global_sub_of_isJointBVOn {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    ∃ g h : (Fin n → ℝ) → ℝ,
      IsJointMonotoneOn g (Icc a b) ∧ IsJointMonotoneOn h (Icc a b) ∧ f = g - h :=
  ⟨fun y ↦ totalVariation f a y, fun y ↦ totalVariation f a y - f y,
    isJointMonotoneOn_totalVariation_left hf, isJointMonotoneOn_totalVariation_sub hf,
    by ext y; dsimp only [Pi.sub_apply]; ring⟩

/-- Every function of Hardy-Krause bounded variation on `Icc a b` is jointly differentiable almost
everywhere on `Icc a b`. -/
theorem IsJointBVOn.ae_jointDifferentiableAt {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), JointDifferentiableAt f x := by
  by_cases hab : a ≤ b
  · obtain ⟨g, h, hg, hh, rfl⟩ := exists_global_sub_of_isJointBVOn hf
    filter_upwards [hg.ae_jointDifferentiableAt, hh.ae_jointDifferentiableAt] with x hxg hxh
    exact hxg.sub hxh
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- If `f` is of Hardy-Krause bounded variation on `Icc a b`, then `jointDeriv f` is integrable on
`Icc a b`. -/
theorem IsJointBVOn.integrableOn_jointDeriv {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    IntegrableOn (jointDeriv f) (Icc a b) volume := by
  by_cases hab : a ≤ b
  · obtain ⟨g, h, hg, hh, rfl⟩ := exists_global_sub_of_isJointBVOn hf
    refine (hg.integrableOn_jointDeriv.sub hh.integrableOn_jointDeriv).congr ?_
    filter_upwards [hg.ae_jointDifferentiableAt, hh.ae_jointDifferentiableAt] with x hxg hxh
    exact (jointDeriv_sub hxg hxh).symm
  · rw [Set.Icc_eq_empty hab]
    exact integrableOn_empty

/-- If `f` is of Hardy-Krause bounded variation on `Icc a b`, then `jointDeriv f` is
almost-everywhere strongly measurable on `Icc a b`. -/
theorem IsJointBVOn.aestronglyMeasurable_jointDeriv {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    AEStronglyMeasurable (jointDeriv f) (volume.restrict (Icc a b)) :=
  hf.integrableOn_jointDeriv.aestronglyMeasurable

/-- For any function `f` of bounded variation on `Icc a b`, `|jointDeriv f x|` is bounded almost
everywhere on `Icc a b` by the joint derivative of `y ↦ totalVariation f a y`. -/
theorem IsJointBVOn.ae_abs_jointDeriv_le {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      |jointDeriv f x| ≤ jointDeriv (fun y ↦ totalVariation f a y) x := by
  by_cases hab : a ≤ b
  · let g : (Fin n → ℝ) → ℝ := fun y ↦ totalVariation f a y
    have hg : IsJointMonotoneOn g (Icc a b) := isJointMonotoneOn_totalVariation_left hf
    filter_upwards [hf.ae_jointDifferentiableAt, hg.ae_jointDifferentiableAt,
      ae_restrict_interior_Icc a b] with x hfx hgx hx_int
    have hf_tend := ((hasJointDerivAt_iff f (jointDeriv f x) x).mp hfx.hasJointDerivAt).abs
    have hg_tend := (hasJointDerivAt_iff g (jointDeriv g x) x).mp hgx.hasJointDerivAt
    refine le_of_tendsto_of_tendsto hf_tend hg_tend ?_
    filter_upwards [eventually_Icc_add_subset_of_mem_interior hx_int] with h ⟨hh_pos, hsub⟩
    have hle : x ≤ x + fun _ ↦ h := fun i ↦ by rw [Pi.add_apply]; linarith [hh_pos.le]
    have hax : a ≤ x := (hsub (left_mem_Icc.mpr hle)).1
    have hxb : (x + fun _ ↦ h) ≤ b := (hsub (right_mem_Icc.mpr hle)).2
    have hbv : IsJointBVOn f x (x + fun _ ↦ h) := hf.mono_rect hax hxb
    have hinc_le : |jointIncrement f x (x + fun _ ↦ h)| ≤ jointIncrement g x (x + fun _ ↦ h) := by
      rw [jointIncrement_totalVariation_left hf hax hle hxb]
      exact jointIncrement_abs_le_totalVariation hbv hle
    have hpow : 0 < h ^ n := pow_pos hh_pos n
    rw [abs_div, abs_of_pos hpow]
    exact div_le_div_of_nonneg_right hinc_le hpow.le
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- **Lebesgue differentiation theorem for bounded variation functions**: if `f` is of
Hardy-Krause bounded variation on `Icc a b`, then the integral of `|jointDeriv f|` over `Icc a b`
is at most `totalVariation f a b`. -/
theorem IsJointBVOn.integral_abs_jointDeriv_le_totalVariation {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IsJointBVOn f a b) :
    ∫ x in Icc a b, |jointDeriv f x| ≤ totalVariation f a b := by
  by_cases hab : a ≤ b
  · let g : (Fin n → ℝ) → ℝ := fun y ↦ totalVariation f a y
    have hg : IsJointMonotoneOn g (Icc a b) := isJointMonotoneOn_totalVariation_left hf
    calc
      ∫ x in Icc a b, |jointDeriv f x|
          ≤ ∫ x in Icc a b, jointDeriv g x :=
        integral_mono_ae hf.integrableOn_jointDeriv.abs hg.integrableOn_jointDeriv
          hf.ae_abs_jointDeriv_le
      _ ≤ jointIncrement g a b := hg.integral_jointDeriv_le hab
      _ = totalVariation f a b := jointIncrement_totalVariation_left hf le_rfl hab le_rfl
  · rw [Set.Icc_eq_empty hab, setIntegral_empty]
    exact totalVariation_nonneg f a b

/-- If `f` is of Hardy-Krause bounded variation on `Icc a b`, then for every quadrant
`ε : Fin n → Bool`, `f` is quadrant jointly differentiable in quadrant `ε` almost everywhere on
`Icc a b`. -/
theorem IsJointBVOn.ae_quadrantJointDifferentiableAt {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (ε : Fin n → Bool) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), QuadrantJointDifferentiableAt f ε x := by
  by_cases hab : a ≤ b
  · obtain ⟨g, h, hg, hh, rfl⟩ := exists_global_sub_of_isJointBVOn hf
    filter_upwards [hg.ae_quadrantJointDifferentiableAt ε,
      hh.ae_quadrantJointDifferentiableAt ε] with x hxg hxh
    exact hxg.sub hxh
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- If `f` is of Hardy-Krause bounded variation on `Icc a b`, then for any two quadrants
`ε, ε' : Fin n → Bool`, `quadrantJointDeriv f ε x = quadrantJointDeriv f ε' x` for almost every
`x ∈ Icc a b`. -/
theorem IsJointBVOn.ae_quadrantJointDeriv_eq {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (ε ε' : Fin n → Bool) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      quadrantJointDeriv f ε x = quadrantJointDeriv f ε' x := by
  by_cases hab : a ≤ b
  · obtain ⟨g, h, hg, hh, rfl⟩ := exists_global_sub_of_isJointBVOn hf
    filter_upwards [hg.ae_quadrantJointDifferentiableAt ε, hh.ae_quadrantJointDifferentiableAt ε,
      hg.ae_quadrantJointDifferentiableAt ε', hh.ae_quadrantJointDifferentiableAt ε',
      hg.ae_quadrantJointDeriv_eq ε ε', hh.ae_quadrantJointDeriv_eq ε ε']
      with x hgε hhε hgε' hhε' hgeq hheq
    rw [quadrantJointDeriv_sub hgε hhε, quadrantJointDeriv_sub hgε' hhε', hgeq, hheq]
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

end BVDerivatives

section SetIntegralIncrement

/-! ### Joint increment and joint monotonicity of indefinite rectangle integrals -/

private lemma jointIncrement_prod_aux :
    ∀ (n : ℕ) (u v : Fin n → ℝ),
      jointIncrement (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i) u v = ∏ i : Fin n, (v i - u i)
  | 0, u, v => by
    rw [jointIncrement_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s; simp [Finset.eq_empty_of_isEmpty]
    rw [huniv, Finset.sum_singleton, Finset.card_empty]
    simp
  | n + 1, u, v => by
    rw [jointIncrement_succ]
    have hfn : ∀ c : ℝ, (fun x : Fin n → ℝ ↦ ∏ i, Fin.snoc x c i) =
        c • (fun x : Fin n → ℝ ↦ ∏ i, x i) := by
      intro c; ext x
      rw [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.snoc_castSucc]
    rw [hfn (v (Fin.last n)), hfn (u (Fin.last n)), jointIncrement_smul, jointIncrement_smul,
      jointIncrement_prod_aux n (Fin.init u) (Fin.init v), Fin.prod_univ_castSucc,
      mul_comm (∏ j, _)]
    have hinit : ∀ j : Fin n, Fin.init v j - Fin.init u j = v j.castSucc - u j.castSucc :=
      fun _ ↦ rfl
    simp_rw [hinit]
    ring

private lemma indicator_Ico_sub {a u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (t : ℝ) :
    (Ico a v).indicator (1 : ℝ → ℝ) t - (Ico a u).indicator (1 : ℝ → ℝ) t =
      (Ico u v).indicator (1 : ℝ → ℝ) t := by
  by_cases hta : t < a
  · have h1 : t ∉ Ico a v := fun h ↦ hta.not_ge h.1
    have h2 : t ∉ Ico a u := fun h ↦ hta.not_ge h.1
    have h3 : t ∉ Ico u v := fun h ↦ hta.not_ge (hau.trans h.1)
    simp [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3]
  · push Not at hta
    by_cases htu : t < u
    · have h1 : t ∈ Ico a v := ⟨hta, htu.trans_le huv⟩
      have h2 : t ∈ Ico a u := ⟨hta, htu⟩
      have h3 : t ∉ Ico u v := fun h ↦ htu.not_ge h.1
      simp [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3]
    · push Not at htu
      by_cases htv : t < v
      · have h1 : t ∈ Ico a v := ⟨hta, htv⟩
        have h2 : t ∉ Ico a u := fun h ↦ h.2.not_ge htu
        have h3 : t ∈ Ico u v := ⟨htu, htv⟩
        simp [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h3]
      · push Not at htv
        have h1 : t ∉ Ico a v := fun h ↦ h.2.not_ge htv
        have h2 : t ∉ Ico a u := fun h ↦ h.2.not_ge (huv.trans htv)
        have h3 : t ∉ Ico u v := fun h ↦ h.2.not_ge htv
        simp [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3]

/-- For a globally integrable function `g : (Fin n → ℝ) → ℝ` and endpoints `a ≤ u` and `u ≤ v`,
the joint increment of `y ↦ ∫ z in Icc a y, g z` over `[u, v]` equals `∫ z in Icc u v, g z`. -/
theorem jointIncrement_setIntegral_Icc {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g volume)
    {a u v : Fin n → ℝ} (hau : a ≤ u) (huv : u ≤ v) :
    jointIncrement (fun y ↦ ∫ z in Icc a y, g z) u v = ∫ z in Icc u v, g z := by
  let w : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then v i else u i
  let C : Finset (Fin n) → Set (Fin n → ℝ) := fun s ↦ Set.univ.pi fun i ↦ Ico (a i) (w s i)
  have hC_meas : ∀ s, MeasurableSet (C s) := fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hIcc_eq : ∀ s : Finset (Fin n), ∫ z in Icc a (w s), g z = ∫ z, (C s).indicator g z := by
    intro s
    have hae : Icc a (w s) =ᵐ[volume] C s := by
      rw [volume_pi]
      exact Measure.univ_pi_Ico_ae_eq_Icc.symm
    rw [Measure.restrict_congr_set hae, ← integral_indicator (hC_meas s)]
  have hcomb :
      (fun z : Fin n → ℝ ↦ ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * (C s).indicator g z) =
        (Set.univ.pi fun i ↦ Ico (u i) (v i)).indicator g := by
    ext z
    let p₀ : Fin n → ℝ := fun i ↦ (Ico (a i) (u i)).indicator (1 : ℝ → ℝ) (z i)
    let q₀ : Fin n → ℝ := fun i ↦ (Ico (a i) (v i)).indicator (1 : ℝ → ℝ) (z i)
    have hterm : ∀ s : Finset (Fin n),
        (-1 : ℝ) ^ (n + s.card) * (C s).indicator g z =
          ((-1 : ℝ) ^ (n + s.card) * ∏ i : Fin n, (if i ∈ s then q₀ i else p₀ i)) * g z := by
      intro s
      by_cases hz : z ∈ C s
      · have hprod : (∏ i : Fin n, (if i ∈ s then q₀ i else p₀ i)) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hzi := hz i trivial
          by_cases his : i ∈ s <;> simp only [his, ↓reduceIte, q₀, p₀] <;>
            simp only [w, his, ↓reduceIte] at hzi <;> rw [indicator_of_mem hzi, Pi.one_apply]
        rw [indicator_of_mem hz, hprod, mul_one]
      · have hprod : (∏ i : Fin n, (if i ∈ s then q₀ i else p₀ i)) = 0 := by
          simp only [C, mem_univ_pi, not_forall] at hz
          rcases hz with ⟨i, hzi⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          by_cases his : i ∈ s <;> simp only [his, ↓reduceIte, q₀, p₀] <;>
            simp only [w, his, ↓reduceIte] at hzi <;> rw [indicator_of_notMem hzi]
        rw [indicator_of_notMem hz, hprod, mul_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum :
        (∑ s : Finset (Fin n),
            (-1 : ℝ) ^ (n + s.card) * ∏ i : Fin n, (if i ∈ s then q₀ i else p₀ i)) =
          ∏ i : Fin n, (q₀ i - p₀ i) := by
      simpa only [jointIncrement_def] using jointIncrement_prod_aux n p₀ q₀
    rw [hsum]
    have hdiff : ∀ i : Fin n, q₀ i - p₀ i = (Ico (u i) (v i)).indicator (1 : ℝ → ℝ) (z i) :=
      fun i ↦ indicator_Ico_sub (hau i) (huv i) (z i)
    simp_rw [hdiff]
    by_cases hz : z ∈ Set.univ.pi fun i ↦ Ico (u i) (v i)
    · have hprod : (∏ i : Fin n, (Ico (u i) (v i)).indicator (1 : ℝ → ℝ) (z i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [indicator_of_mem (hz i trivial), Pi.one_apply]
      rw [indicator_of_mem hz, hprod, one_mul]
    · simp only [mem_univ_pi, not_forall] at hz
      rcases hz with ⟨i, hzi⟩
      have hprod : (∏ j : Fin n, (Ico (u j) (v j)).indicator (1 : ℝ → ℝ) (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hzi _)
      rw [indicator_of_notMem (by simp only [mem_univ_pi, not_forall]; exact ⟨i, hzi⟩),
        hprod, zero_mul]
  have hae_uv : (Set.univ.pi fun i ↦ Ico (u i) (v i)) =ᵐ[volume] Icc u v := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  calc
    jointIncrement (fun y ↦ ∫ z in Icc a y, g z) u v
        = ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * ∫ z in Icc a (w s), g z := by
      rw [jointIncrement_def]
    _ = ∑ s : Finset (Fin n), ∫ z, (-1 : ℝ) ^ (n + s.card) * (C s).indicator g z := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hIcc_eq s, ← integral_const_mul]
    _ = ∫ z, ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * (C s).indicator g z :=
      (integral_finsetSum _ fun s _ ↦ (hg.indicator (hC_meas s)).const_mul _).symm
    _ = ∫ z, (Set.univ.pi fun i ↦ Ico (u i) (v i)).indicator g z := by rw [hcomb]
    _ = ∫ z in Set.univ.pi fun i ↦ Ico (u i) (v i), g z :=
      integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    _ = ∫ z in Icc u v, g z := by rw [Measure.restrict_congr_set hae_uv]

/-- If `g` is integrable on `Icc a b` and `u, v ∈ Icc a b` satisfy `u ≤ v`, then the joint
increment of `y ↦ ∫ z in Icc a y, g z` over `[u, v]` equals `∫ z in Icc u v, g z`. -/
theorem jointIncrement_setIntegral_Icc_of_integrableOn {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {a b u v : Fin n → ℝ} (hg : IntegrableOn g (Icc a b) volume)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    jointIncrement (fun y ↦ ∫ z in Icc a y, g z) u v = ∫ z in Icc u v, g z := by
  let gInd := (Icc a b).indicator g
  have hgInd : Integrable gInd volume := hg.integrable_indicator measurableSet_Icc
  have heq : EqOn (fun y ↦ ∫ z in Icc a y, g z) (fun y ↦ ∫ z in Icc a y, gInd z) (Icc u v) := by
    intro y hy
    dsimp only [gInd]
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_right (hy.2.trans hv.2))]
  rw [jointIncrement_congr huv heq, jointIncrement_setIntegral_Icc hgInd hu.1 huv,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc hu.1 hv.2)]

/-- If `g` is integrable and nonnegative almost everywhere on `Icc a b`, then the indefinite
rectangle integral `y ↦ ∫ z in Icc a y, g z` is jointly monotone increasing on `Icc a b`. -/
theorem isJointMonotoneOn_setIntegral_Icc_of_integrableOn {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hg : IntegrableOn g (Icc a b) volume)
    (hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] g) :
    IsJointMonotoneOn (fun y ↦ ∫ z in Icc a y, g z) (Icc a b) := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  rw [jointIncrement_setIntegral_Icc_of_integrableOn hg hu hv huv]
  exact setIntegral_nonneg_of_ae_restrict
    (ae_mono (Measure.restrict_mono (Icc_subset_Icc hu.1 hv.2) le_rfl) hnn)

/-- If `g` is globally integrable and nonnegative almost everywhere with respect to Lebesgue
measure, then `y ↦ ∫ z in Icc a y, g z` is jointly monotone increasing on `Icc a b`. -/
theorem isJointMonotoneOn_setIntegral_Icc {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g volume) (hnn : 0 ≤ᵐ[volume] g) (a b : Fin n → ℝ) :
    IsJointMonotoneOn (fun y ↦ ∫ z in Icc a y, g z) (Icc a b) :=
  isJointMonotoneOn_setIntegral_Icc_of_integrableOn hg.integrableOn (ae_restrict_of_ae hnn)

end SetIntegralIncrement

end Papers.arxiv_2505_01300
