module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Asymptotics and General Characterization of Optimal Variance Proxies

Formalization of Proposition 2.1 (`AsymptInf`) and Theorem 2.2 (`GeneralCharac`) from Section 2
and Appendix A of `arXiv:2510.06132`, together with reflection symmetries under `X ↦ -X`.

## Main declarations

* `Papers.arxiv_2510_06132.centeredCGF_neg`, `Papers.arxiv_2510_06132.gFun_neg`,
  `Papers.arxiv_2510_06132.critProxySet_neg`: reflection identities for `-X`.
* `Papers.arxiv_2510_06132.asymptInf_subgaussian`,
  `Papers.arxiv_2510_06132.asymptInf_tendsto_gFun_atTop`,
  `Papers.arxiv_2510_06132.asymptInf_tendsto_gFun_atBot`,
  `Papers.arxiv_2510_06132.asymptInf_tendsto_deriv_gFun_atTop`,
  `Papers.arxiv_2510_06132.asymptInf_tendsto_deriv_gFun_atBot`: Proposition 2.1 under
  `M_Y(λ) = o(λ^2)` (see `BoundedSupport.lean` for the bounded-support `g_Y'' → σ^2` completion).
* `Papers.arxiv_2510_06132.exists_critProxy_gt_of_neg_pos`,
  `Papers.arxiv_2510_06132.generalCharac`: Theorem 2.2 characterizing
  `optimalVarianceProxy X P = max (variance X P) (sSup (critProxySet X P))`.

## Source correspondence

* `arxive.tex` (Section 2 & Appendix A: `AsymptInf`,
  `GeneralCharac`).

## Formalization Notes

* `AsymptInf`: the second-derivative limit `g_Y''(λ; σ^2) → σ^2` as `λ → ±∞` requires an
  additional assumption beyond `M_Y(λ) = o(λ^2)` (proved in `BoundedSupport.lean` under bounded
  support; counterexample in `Errata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace Papers.arxiv_2510_06132

section NegSymmetry

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Negating `X` reflects the argument of `centeredCGF`. -/
lemma centeredCGF_neg (P : Measure Ω) (X : Ω → ℝ) (lam : ℝ) :
    centeredCGF (fun ω ↦ -X ω) P lam = centeredCGF X P (-lam) := by
  have hmean : P[fun ω ↦ -X ω] = -P[X] := integral_neg X
  simp only [centeredCGF_def, cgf, mgf]
  congr 2
  ext ω
  rw [hmean]
  ring_nf

/-- Negating `X` reflects the argument of `gFun`. -/
lemma gFun_neg (P : Measure Ω) (X : Ω → ℝ) (s lam : ℝ) :
    gFun (fun ω ↦ -X ω) P s lam = gFun X P s (-lam) := by
  simp only [gFun_def, centeredCGF_neg, neg_sq]

/-- Negating `X` reflects and negates `deriv (gFun X P s)`. -/
lemma deriv_gFun_neg (P : Measure Ω) (X : Ω → ℝ) (s lam : ℝ) :
    deriv (gFun (fun ω ↦ -X ω) P s) lam = -deriv (gFun X P s) (-lam) := by
  have hfn : gFun (fun ω ↦ -X ω) P s = fun t ↦ gFun X P s (-t) := by
    ext t
    exact gFun_neg P X s t
  rw [hfn, deriv_comp_neg]

/-- Negating `X` reflects `iteratedDeriv 2 (gFun X P s)`. -/
lemma iteratedDeriv_two_gFun_neg (P : Measure Ω) (X : Ω → ℝ) (s lam : ℝ) :
    iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam =
      iteratedDeriv 2 (gFun X P s) (-lam) := by
  have hfn : gFun (fun ω ↦ -X ω) P s = fun t ↦ gFun X P s (-t) := by
    ext t
    exact gFun_neg P X s t
  have h1 : deriv (fun t ↦ gFun X P s (-t)) = fun t ↦ -deriv (gFun X P s) (-t) := by
    ext t
    exact deriv_comp_neg (gFun X P s) t
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn, h1]
  have h2 : (fun t ↦ -deriv (gFun X P s) (-t)) = -(fun t ↦ deriv (gFun X P s) (-t)) := rfl
  rw [h2, deriv.neg']
  dsimp only
  rw [deriv_comp_neg (deriv (gFun X P s)) lam, neg_neg, ← iteratedDeriv_one,
    ← iteratedDeriv_succ']

/-- Negating `X` preserves `IsVarianceProxy`. -/
lemma isVarianceProxy_neg_iff (P : Measure Ω) (X : Ω → ℝ) (v : ℝ) :
    IsVarianceProxy (fun ω ↦ -X ω) P v ↔ IsVarianceProxy X P v := by
  have hmean : P[fun ω ↦ -X ω] = -P[X] := integral_neg X
  have heq : (fun ω ↦ -X ω - P[fun ω ↦ -X ω]) = -(fun ω ↦ X ω - P[X]) := by
    ext ω
    rw [hmean, Pi.neg_apply]
    ring
  simp only [isVarianceProxy_def, heq]
  constructor <;> rintro ⟨hv, hmgf⟩
  · refine ⟨hv, ?_⟩
    simpa using hmgf.neg
  · exact ⟨hv, hmgf.neg⟩

/-- Negating `X` preserves `IsSubgaussian`. -/
lemma isSubgaussian_neg_iff (P : Measure Ω) (X : Ω → ℝ) :
    IsSubgaussian (fun ω ↦ -X ω) P ↔ IsSubgaussian X P := by
  simp only [isSubgaussian_def, isVarianceProxy_neg_iff]

/-- Negating `X` preserves `optimalVarianceProxy`. -/
lemma optimalVarianceProxy_neg (P : Measure Ω) (X : Ω → ℝ) :
    optimalVarianceProxy (fun ω ↦ -X ω) P = optimalVarianceProxy X P := by
  simp only [optimalVarianceProxy_def, isVarianceProxy_neg_iff]

/-- Negating `X` preserves `integrableExpSet (X - P[X]) P = Set.univ`. -/
lemma integrableExpSet_sub_mean_neg_iff (P : Measure Ω) (X : Ω → ℝ) :
    integrableExpSet (fun ω ↦ -X ω - P[fun ω ↦ -X ω]) P = Set.univ ↔
      integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ := by
  have hmean : P[fun ω ↦ -X ω] = -P[X] := integral_neg X
  have heq (t : ℝ) : (fun ω ↦ Real.exp (t * (-X ω - P[fun ω ↦ -X ω]))) =
      fun ω ↦ Real.exp ((-t) * (X ω - P[X])) := by
    ext ω
    rw [hmean]
    ring_nf
  simp only [Set.eq_univ_iff_forall, integrableExpSet, mem_ofPred_eq, heq]
  exact ⟨fun h t ↦ by simpa using h (-t), fun h t ↦ h (-t)⟩

/-- Negating `X` preserves the `o(λ^2)` growth condition on `centeredCGF`. -/
lemma tendsto_centeredCGF_div_sq_neg_iff (P : Measure Ω) (X : Ω → ℝ) :
    Tendsto (fun lam ↦ centeredCGF (fun ω ↦ -X ω) P lam / lam ^ 2)
        (atBot ⊔ atTop) (𝓝 0) ↔
      Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) := by
  have hfn : (fun lam ↦ centeredCGF (fun ω ↦ -X ω) P lam / lam ^ 2) =
      (fun lam ↦ centeredCGF X P lam / lam ^ 2) ∘ Neg.neg := by
    ext lam
    simp [centeredCGF_neg]
  have hneg : Tendsto (Neg.neg : ℝ → ℝ) (atBot ⊔ atTop) (atBot ⊔ atTop) :=
    tendsto_sup.mpr ⟨tendsto_neg_atBot_atTop.mono_right le_sup_right,
      tendsto_neg_atTop_atBot.mono_right le_sup_left⟩
  rw [hfn]
  constructor <;> intro h
  · convert h.comp hneg using 1
    ext lam
    simp
  · exact h.comp hneg

/-- Helper transferring `IsLocalMin` across reflection `t ↦ -t`. -/
lemma isLocalMin_neg_iff {f g : ℝ → ℝ} (hfg : ∀ t, f t = g (-t)) {t : ℝ} :
    IsLocalMin f t ↔ IsLocalMin g (-t) := by
  have h1 : Tendsto (Neg.neg : ℝ → ℝ) (𝓝 (-t)) (𝓝 t) := by
    simpa using (continuous_neg.continuousAt (x := -t)).tendsto
  have h2 : Tendsto (Neg.neg : ℝ → ℝ) (𝓝 t) (𝓝 (-t)) :=
    (continuous_neg.continuousAt (x := t)).tendsto
  constructor <;> intro h
  · refine (h1.eventually h).mono fun u hu ↦ ?_
    simpa [hfg] using hu
  · refine (h2.eventually h).mono fun u hu ↦ ?_
    simpa [hfg] using hu

/-- Negating `X` preserves `critProxySet`. -/
lemma critProxySet_neg (P : Measure Ω) (X : Ω → ℝ) :
    critProxySet (fun ω ↦ -X ω) P = critProxySet X P := by
  have hcgf : centeredCGF (fun ω ↦ -X ω) P = fun t ↦ centeredCGF X P (-t) := by
    ext t
    exact centeredCGF_neg P X t
  have hderiv (t : ℝ) :
      deriv (centeredCGF (fun ω ↦ -X ω) P) t = -deriv (centeredCGF X P) (-t) := by
    rw [hcgf, deriv_comp_neg]
  have hlam : critLambdaSet (fun ω ↦ -X ω) P = Neg.neg '' critLambdaSet X P := by
    ext t
    rw [critLambdaSet_def, critLambdaSet_def]
    simp only [mem_ofPred_eq, mem_image, hderiv, centeredCGF_neg]
    constructor
    · rintro ⟨ht0, heq, hmin⟩
      refine ⟨-t, ⟨neg_ne_zero.mpr ht0, ?_, ?_⟩, neg_neg t⟩
      · linear_combination heq
      · have hs : (-deriv (centeredCGF X P) (-t) / t) =
            deriv (centeredCGF X P) (-t) / (-t) := by
          field_simp
        rw [hs] at hmin
        exact (isLocalMin_neg_iff (gFun_neg P X _)).mp hmin
    · rintro ⟨u, ⟨hu0, heq, hmin⟩, rfl⟩
      refine ⟨neg_ne_zero.mpr hu0, ?_, ?_⟩
      · simp only [neg_neg]
        linear_combination heq
      · have hs : (-deriv (centeredCGF X P) (-(-u)) / -u) =
            deriv (centeredCGF X P) u / u := by
          simp only [neg_neg, neg_div_neg_eq]
        rw [hs]
        exact (isLocalMin_neg_iff (gFun_neg P X _)).mpr (by simpa using hmin)
  ext s
  rw [critProxySet_def, critProxySet_def]
  simp only [hlam, mem_image, hderiv]
  constructor
  · rintro ⟨t, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    simp only [neg_neg, neg_div_neg_eq]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨-u, ⟨u, hu, rfl⟩, ?_⟩
    simp only [neg_neg, neg_div_neg_eq]

end NegSymmetry

section AsymptInf

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- Under `M_Y(λ) = o(λ^2)` as `|λ| → ∞`, `g_Y(λ; s) → +∞` as `λ → +∞` for every `s > 0`. -/
lemma asymptInf_tendsto_gFun_atTop
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (gFun X P s) atTop atTop := by
  have hoTop : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) atTop (𝓝 0) :=
    ho.mono_left le_sup_right
  have hsub : ∀ᶠ lam in atTop, centeredCGF X P lam / lam ^ 2 ≤ s / 4 :=
    hoTop.eventually (ge_mem_nhds (by linarith))
  have hlower : ∀ᶠ lam in atTop, s / 4 * lam ^ 2 ≤ gFun X P s lam := by
    filter_upwards [hsub, eventually_gt_atTop (0 : ℝ)] with lam hle hpos
    have hmul : centeredCGF X P lam ≤ s / 4 * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg lam)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hpos).ne'] at this
    rw [gFun_def]
    linarith
  have htend : Tendsto (fun lam : ℝ ↦ s / 4 * lam ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' atTop hlower htend

/-- Under `M_Y(λ) = o(λ^2)` as `|λ| → ∞`, `g_Y(λ; s) → +∞` as `λ → -∞` for every `s > 0`. -/
lemma asymptInf_tendsto_gFun_atBot
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (gFun X P s) atBot atTop := by
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have ht := (asymptInf_tendsto_gFun_atTop ho' hs).comp tendsto_neg_atBot_atTop
  have hfn : gFun X P s = gFun (fun ω ↦ -X ω) P s ∘ Neg.neg := by
    ext lam
    simp [gFun_neg]
  rw [hfn]
  exact ht

/-- Under `M_Y(λ) = o(λ^2)` and smoothness, `M_Y'(λ) / λ → 0` as `λ → +∞`. -/
lemma tendsto_deriv_centeredCGF_div_atTop [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun lam ↦ deriv (centeredCGF X P) lam / lam) atTop (𝓝 0) := by
  have hc : ContDiff ℝ ⊤ (centeredCGF X P) := contDiff_centeredCGF hexp
  have hc1 : ContDiff ℝ 1 (deriv (centeredCGF X P)) := (hc.of_le (by simp)).deriv'
  have hmono : Monotone (deriv (centeredCGF X P)) := by
    apply monotone_of_deriv_nonneg (hc1.differentiable (by simp))
    intro t
    have heq : deriv (deriv (centeredCGF X P)) t = iteratedDeriv 2 (centeredCGF X P) t := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [heq]
    exact iteratedDeriv_two_centeredCGF_nonneg (by rw [hexp, interior_univ]; trivial)
  have h0 : deriv (centeredCGF X P) 0 = 0 :=
    deriv_centeredCGF_zero (by rw [hexp, interior_univ]; trivial)
  have hoTop : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) atTop (𝓝 0) :=
    ho.mono_left le_sup_right
  have hbound : ∀ᶠ lam in atTop,
      0 ≤ deriv (centeredCGF X P) lam / lam ∧
        deriv (centeredCGF X P) lam / lam ≤
          4 * (centeredCGF X P (2 * lam) / (2 * lam) ^ 2) - centeredCGF X P lam / lam ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hpos
    refine ⟨div_nonneg (h0 ▸ hmono hpos.le) hpos.le, ?_⟩
    have hdiff : ∀ x ∈ Ioo lam (2 * lam),
        HasDerivAt (centeredCGF X P) (deriv (centeredCGF X P) x) x := fun x _ ↦
      (hc.differentiable (by simp) x).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (centeredCGF X P)
      (deriv (centeredCGF X P)) (by linarith : lam < 2 * lam) hc.continuous.continuousOn hdiff
    have hle : deriv (centeredCGF X P) lam ≤ (centeredCGF X P (2 * lam) - centeredCGF X P lam) /
        (2 * lam - lam) := hc_eq ▸ hmono hc_mem.1.le
    rw [show 2 * lam - lam = lam by ring] at hle
    have hdiv := div_le_div_of_nonneg_right hle hpos.le
    refine hdiv.trans_eq ?_
    field_simp [hpos.ne']
    ring
  have hlim : Tendsto
      (fun lam ↦ 4 * (centeredCGF X P (2 * lam) / (2 * lam) ^ 2) -
        centeredCGF X P lam / lam ^ 2)
      atTop (𝓝 0) := by
    have ho2 : Tendsto (fun lam ↦ centeredCGF X P (2 * lam) / (2 * lam) ^ 2) atTop (𝓝 0) :=
      hoTop.comp (tendsto_id.const_mul_atTop (by norm_num))
    simpa using (ho2.const_mul 4).sub hoTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Under `M_Y(λ) = o(λ^2)` and smoothness, `g_Y'(λ; s) → +∞` as `λ → +∞` for every `s > 0`. -/
lemma asymptInf_tendsto_deriv_gFun_atTop [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (deriv (gFun X P s)) atTop atTop := by
  have hratio := tendsto_deriv_centeredCGF_div_atTop hexp ho
  have hlow : ∀ᶠ lam in atTop, s / 2 * lam ≤ deriv (gFun X P s) lam := by
    have hle : ∀ᶠ lam in atTop, deriv (centeredCGF X P) lam / lam ≤ s / 2 :=
      hratio.eventually (ge_mem_nhds (by linarith))
    filter_upwards [hle, eventually_gt_atTop (0 : ℝ)] with lam hlam hpos
    rw [deriv_gFun hexp s lam]
    have hmul : deriv (centeredCGF X P) lam ≤ s / 2 * lam := by
      have := mul_le_mul_of_nonneg_right hlam hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  exact tendsto_atTop_mono' atTop hlow (tendsto_id.const_mul_atTop (by positivity))

/-- Under `M_Y(λ) = o(λ^2)` and smoothness, `g_Y'(λ; s) → -∞` as `λ → -∞` for every `s > 0`. -/
lemma asymptInf_tendsto_deriv_gFun_atBot [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (deriv (gFun X P s)) atBot atBot := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have ht := (asymptInf_tendsto_deriv_gFun_atTop hexp' ho' hs).comp tendsto_neg_atBot_atTop
  have hbot : Tendsto (fun lam ↦ -deriv (gFun (fun ω ↦ -X ω) P s) (-lam)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp ht
  convert hbot using 1
  ext lam
  rw [deriv_gFun_neg, neg_neg, neg_neg]

/-- Auxiliary sign lemma: if `g_Y(0; s) = 0`, `g_Y'(0; s) = 0`, and `g_Y''(·; s) ≥ 0` on
`[-R, R]`, then `g_Y(lam; s) ≥ 0` on `[-R, R]`. -/
private lemma gFun_nonneg_on_Icc_of_secondDeriv_nonneg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    {s R : ℝ} (hR : 0 ≤ R)
    (h2 : ∀ t ∈ Icc (-R) R, 0 ≤ iteratedDeriv 2 (gFun X P s) t) :
    ∀ lam ∈ Icc (-R) R, 0 ≤ gFun X P s lam := by
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have hd_mono : MonotoneOn (deriv (gFun X P s)) (Icc (-R) R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-R) R)
    · exact hc1.continuous.continuousOn
    · exact (hc1.differentiable (by simp)).differentiableOn
    · intro t ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact h2 t (interior_subset ht)
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  have hderiv0 : deriv (gFun X P s) 0 = 0 := deriv_gFun_zero hexp s
  intro lam hlam
  rcases le_total 0 lam with hpos | hneg
  · have hg_mono : MonotoneOn (gFun X P s) (Icc 0 R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      · exact hc.continuous.continuousOn
      · exact (hc.differentiable (by simp)).differentiableOn
      · intro t ht
        have ht_icc := interior_subset ht
        have ht_mem : t ∈ Icc (-R) R := ⟨by linarith [ht_icc.1], ht_icc.2⟩
        exact hderiv0 ▸ hd_mono h0_mem ht_mem ht_icc.1
    simpa using hg_mono ⟨le_rfl, hR⟩ ⟨hpos, hlam.2⟩ hpos
  · have hg_anti : AntitoneOn (gFun X P s) (Icc (-R) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-R) 0)
      · exact hc.continuous.continuousOn
      · exact (hc.differentiable (by simp)).differentiableOn
      · intro t ht
        have ht_icc := interior_subset ht
        have ht_mem : t ∈ Icc (-R) R := ⟨ht_icc.1, by linarith [ht_icc.2]⟩
        exact hderiv0 ▸ hd_mono ht_mem h0_mem ht_icc.2
    simpa using hg_anti ⟨hlam.1, hneg⟩ ⟨neg_nonpos.mpr hR, le_rfl⟩ hneg

/-- Proposition 2.1 (sub-Gaussianity): if `M_Y` is smooth and `M_Y(λ) = o(λ^2)` as
`|λ| → ∞`, then `X` is sub-Gaussian under `P`. -/
theorem asymptInf_subgaussian [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0)) :
    IsSubgaussian X P := by
  have hfar : ∀ᶠ lam in atBot ⊔ atTop, centeredCGF X P lam / lam ^ 2 ≤ 1 / 2 :=
    ho.eventually (ge_mem_nhds (by norm_num))
  rw [eventually_sup, eventually_atBot, eventually_atTop] at hfar
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hfar
  set R : ℝ := max (max (-R₁) R₂) 1 with hR_def
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbdd : BddAbove (iteratedDeriv 2 (centeredCGF X P) '' Icc (-R) R) :=
    (isCompact_Icc.image ((contDiff_centeredCGF hexp).continuous_iteratedDeriv 2
      (by simp))).bddAbove
  obtain ⟨K, hK⟩ := hbdd
  set s : ℝ := max K 1 with hs_def
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨s, (isVarianceProxy_iff_gFun_nonneg hexp hs_pos).mpr fun lam ↦ ?_⟩
  by_cases hmem : lam ∈ Icc (-R) R
  · refine gFun_nonneg_on_Icc_of_secondDeriv_nonneg hexp hR_pos.le (fun t ht ↦ ?_) lam hmem
    rw [iteratedDeriv_two_gFun hexp s t]
    have hle : iteratedDeriv 2 (centeredCGF X P) t ≤ K := hK ⟨t, ht, rfl⟩
    linarith [le_max_left K 1]
  · have hratio : centeredCGF X P lam / lam ^ 2 ≤ 1 / 2 := by
      rcases not_and_or.mp hmem with hlt | hgt
      · have hle1 : lam ≤ R₁ := by
          linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) 1]
        exact hR₁ lam hle1
      · have hge2 : R₂ ≤ lam := by
          linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) 1]
        exact hR₂ lam hge2
    have hlam0 : lam ≠ 0 := by
      intro h0
      exact hmem ⟨by linarith, by linarith⟩
    have hcgf : centeredCGF X P lam ≤ 1 / 2 * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right hratio (sq_nonneg lam)
      rwa [div_mul_cancel₀ _ (sq_pos_of_ne_zero hlam0).ne'] at this
    rw [gFun_def]
    have hs1 : 1 ≤ s := le_max_right K 1
    nlinarith [sq_nonneg lam]

end AsymptInf

section GeneralCharac

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- If `s > Var[X]` and `g_Y(lam; s) < 0` for some `lam > 0`, then increasing the proxy
parameter produces a positive critical point `λ_c ∈ L_c^*` with critical value strictly greater
than `s`. -/
lemma exists_pos_critLambda_gt_of_neg_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s) (hneg : ∃ lam > 0, gFun X P s lam < 0) :
    ∃ lc > 0, lc ∈ critLambdaSet X P ∧ s < deriv (centeredCGF X P) lc / lc := by
  have hs_pos : 0 < s := lt_of_le_of_lt (variance_nonneg X P) hs
  obtain ⟨lam₀, hlam₀_pos, hlam₀_neg⟩ := hneg
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((asymptInf_tendsto_gFun_atTop ho hs_pos).eventually
    (eventually_ge_atTop (1 : ℝ)))
  set R : ℝ := max R₀ (lam₀ + 1) with hR_def
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hlam₀_lt_R : lam₀ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hgR : 1 ≤ gFun X P s R := hR₀ R hR_ge
  have h2_0 : iteratedDeriv 2 (gFun X P s) 0 = s - variance X P :=
    iteratedDeriv_two_gFun_zero hexp s
  set η : ℝ := (s - variance X P) / 2 with hη_def
  have hη_pos : 0 < η := by linarith
  have hcont2 : ContinuousAt (iteratedDeriv 2 (gFun X P s)) 0 :=
    ((contDiff_gFun hexp s).continuous_iteratedDeriv 2 (by simp)).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont2 η hη_pos
  set δ : ℝ := min (δ₀ / 2) (lam₀ / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_lam₀ : δ < lam₀ := (min_le_right _ _).trans_lt (by linarith)
  have hδ_lt_R : δ < R := hδ_lt_lam₀.trans hlam₀_lt_R
  have h2_ge : ∀ t ∈ Icc 0 δ, η ≤ iteratedDeriv 2 (gFun X P s) t := by
    intro t ht
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hlt := hδ₀ hdist
    rw [Real.dist_eq, h2_0] at hlt
    linarith [abs_lt.mp hlt]
  have h_pos_on_δ : ∀ t ∈ Ioc 0 δ, 0 < gFun X P s t := by
    have hc := contDiff_gFun hexp s
    have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
    have hd_pos : ∀ u ∈ Ioc 0 δ, 0 < deriv (gFun X P s) u := by
      intro u hu
      have hdiff : ∀ x ∈ Ioo 0 u, HasDerivAt (deriv (gFun X P s))
          (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
        have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [← heq]
        exact ((hc1.differentiable (by simp)) x).hasDerivAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
        (iteratedDeriv 2 (gFun X P s)) hu.1 hc1.continuous.continuousOn hdiff
      rw [deriv_gFun_zero hexp s, sub_zero, sub_zero] at hc_eq
      have h2c : η ≤ iteratedDeriv 2 (gFun X P s) c :=
        h2_ge c ⟨hc_mem.1.le, hc_mem.2.le.trans hu.2⟩
      have hdiv : 0 < deriv (gFun X P s) u / u := by linarith
      exact (div_pos_iff_of_pos_right hu.1).mp hdiv
    intro t ht
    have hdiff : ∀ x ∈ Ioo 0 t, HasDerivAt (gFun X P s) (deriv (gFun X P s) x) x := fun x _ ↦
      ((hc.differentiable (by simp)) x).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (gFun X P s)
      (deriv (gFun X P s)) ht.1 hc.continuous.continuousOn hdiff
    rw [gFun_zero, sub_zero, sub_zero] at hc_eq
    have hdc : 0 < deriv (gFun X P s) c := hd_pos c ⟨hc_mem.1, hc_mem.2.le.trans ht.2⟩
    have hdiv : 0 < gFun X P s t / t := hc_eq ▸ hdc
    exact (div_pos_iff_of_pos_right ht.1).mp hdiv
  have hgδ_pos : 0 < gFun X P s δ := h_pos_on_δ δ ⟨hδ_pos, le_rfl⟩
  set m : ℝ → ℝ := fun σ ↦ sInf (gFun X P σ '' Icc δ R)
  have hIcc_ne : (Icc δ R).Nonempty := ⟨δ, le_rfl, hδ_lt_R.le⟩
  have hm_bdd (σ : ℝ) : BddBelow (gFun X P σ '' Icc δ R) :=
    (isCompact_Icc.image (contDiff_gFun hexp σ).continuous).bddBelow
  have hm_cont : Continuous m := by
    rw [Metric.continuous_iff]
    intro σ ε hε
    set L : ℝ := 1 / 2 * R ^ 2 + 1 with hL_def
    have hL_pos : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun {τ} hdist ↦ ?_⟩
    have hdiff (a b : ℝ) : m a - m b ≤ 1 / 2 * R ^ 2 * |a - b| := by
      rw [sub_le_iff_le_add]
      have hsub_le : m a - 1 / 2 * R ^ 2 * |a - b| ≤ m b := by
        refine le_csInf (hIcc_ne.image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hm_le : m a ≤ gFun X P a t := csInf_le (hm_bdd a) ⟨t, ht, rfl⟩
        have hpt : gFun X P a t - gFun X P b t = 1 / 2 * t ^ 2 * (a - b) := by
          simp only [gFun_def]; ring
        have hbd_t : 1 / 2 * t ^ 2 * (a - b) ≤ 1 / 2 * R ^ 2 * |a - b| := by
          have ht2 : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2, hδ_pos]
          calc
            1 / 2 * t ^ 2 * (a - b) ≤ 1 / 2 * t ^ 2 * |a - b| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
            _ ≤ 1 / 2 * R ^ 2 * |a - b| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      linarith
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hdiff τ σ
    have h2 := hdiff σ τ
    rw [abs_sub_comm] at h2
    have habs : |m τ - m σ| ≤ 1 / 2 * R ^ 2 * |τ - σ| := abs_sub_le_iff.mpr ⟨h1, h2⟩
    calc
      |m τ - m σ| ≤ 1 / 2 * R ^ 2 * |τ - σ| := habs
      _ < L * (ε / L) := by
          have hlt : 1 / 2 * R ^ 2 * |τ - σ| ≤ (L - 1) * |τ - σ| := by
            simp only [hL_def]; nlinarith [abs_nonneg (τ - σ)]
          have hlt2 : (L - 1) * |τ - σ| < L * (ε / L) := by
            by_cases h0 : τ - σ = 0
            · rw [h0, abs_zero, mul_zero, mul_div_cancel₀ _ hL_pos.ne']
              exact hε
            · have hpos : 0 < |τ - σ| := abs_pos.mpr h0
              nlinarith
          exact hlt.trans_lt hlt2
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hm_s : m s < 0 :=
    (csInf_le (hm_bdd s) ⟨lam₀, ⟨hδ_lt_lam₀.le, hlam₀_lt_R.le⟩, rfl⟩).trans_lt hlam₀_neg
  set σ_hi : ℝ := s + 2 * (1 - m s) / δ ^ 2
  have hσ_hi_gt : s < σ_hi := by
    have hnum : 0 < 2 * (1 - m s) := by linarith
    have : 0 < 2 * (1 - m s) / δ ^ 2 := div_pos hnum (sq_pos_of_pos hδ_pos)
    linarith
  have hm_hi : 1 ≤ m σ_hi := by
    refine le_csInf (hIcc_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hms_le : m s ≤ gFun X P s t := csInf_le (hm_bdd s) ⟨t, ht, rfl⟩
    have hpt : gFun X P σ_hi t = gFun X P s t + 1 / 2 * t ^ 2 * (σ_hi - s) := by
      simp only [gFun_def]; ring
    have ht2 : δ ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hδ_pos]
    have hdiff_pos : 0 < σ_hi - s := sub_pos.mpr hσ_hi_gt
    have hmul : 1 / 2 * δ ^ 2 * (σ_hi - s) ≤ 1 / 2 * t ^ 2 * (σ_hi - s) := by
      nlinarith
    have hcalc : 1 / 2 * δ ^ 2 * (σ_hi - s) = 1 - m s := by
      simp only [σ_hi]
      field_simp [hδ_pos.ne']
      ring
    linarith
  obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := intermediate_value_Icc hσ_hi_gt.le hm_cont.continuousOn
    ⟨hm_s.le, by linarith⟩
  have hs_lt_σ₁ : s < σ₁ := by
    rcases eq_or_lt_of_le hσ₁_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  obtain ⟨lc, hlc_mem, hlc_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
    (contDiff_gFun hexp σ₁).continuous.continuousOn
  have hlc_val : gFun X P σ₁ lc = 0 := by
    have hle : gFun X P σ₁ lc ≤ m σ₁ :=
      le_csInf (hIcc_ne.image _) fun y ⟨t, ht, hy⟩ ↦ hy ▸ hlc_min ht
    have hge : m σ₁ ≤ gFun X P σ₁ lc := csInf_le (hm_bdd σ₁) ⟨lc, hlc_mem, rfl⟩
    linarith
  have hlc_ne_δ : lc ≠ δ := by
    intro heq
    have hpt : gFun X P σ₁ δ = gFun X P s δ + 1 / 2 * δ ^ 2 * (σ₁ - s) := by
      simp only [gFun_def]; ring
    have : 0 < gFun X P σ₁ δ := by
      rw [hpt]
      nlinarith [sq_pos_of_pos hδ_pos]
    rw [heq] at hlc_val
    linarith
  have hlc_ne_R : lc ≠ R := by
    intro heq
    have hpt : gFun X P σ₁ R = gFun X P s R + 1 / 2 * R ^ 2 * (σ₁ - s) := by
      simp only [gFun_def]; ring
    have : 0 < gFun X P σ₁ R := by
      rw [hpt]
      nlinarith [sq_nonneg R]
    rw [heq] at hlc_val
    linarith
  have hlc_Ioo : lc ∈ Ioo δ R :=
    ⟨lt_of_le_of_ne hlc_mem.1 (Ne.symm hlc_ne_δ), lt_of_le_of_ne hlc_mem.2 hlc_ne_R⟩
  have hlc_pos : 0 < lc := hδ_pos.trans hlc_Ioo.1
  have hlc_lmin : IsLocalMin (gFun X P σ₁) lc :=
    hlc_min.isLocalMin (mem_nhds_iff.mpr ⟨Ioo δ R, Ioo_subset_Icc_self, isOpen_Ioo, hlc_Ioo⟩)
  have hderiv0 : deriv (gFun X P σ₁) lc = 0 := hlc_lmin.deriv_eq_zero
  have hσ₁_eq_div : deriv (centeredCGF X P) lc / lc = σ₁ := by
    rw [deriv_gFun hexp σ₁ lc] at hderiv0
    have heq : deriv (centeredCGF X P) lc = lc * σ₁ := by linarith
    rw [heq, mul_div_cancel_left₀ _ hlc_pos.ne']
  have hsys : lc * deriv (centeredCGF X P) lc - 2 * centeredCGF X P lc = 0 := by
    have heq : deriv (centeredCGF X P) lc = lc * σ₁ := by
      rw [deriv_gFun hexp σ₁ lc] at hderiv0
      linarith
    rw [heq]
    have hg0 := hlc_val
    rw [gFun_def] at hg0
    linarith
  have hlc_crit : lc ∈ critLambdaSet X P := by
    rw [mem_critLambdaSet_iff]
    refine ⟨hlc_pos.ne', hsys, ?_⟩
    rwa [hσ₁_eq_div]
  exact ⟨lc, hlc_pos, hlc_crit, hσ₁_eq_div ▸ hs_lt_σ₁⟩

/-- If `s > Var[X]` and `g_Y(lam; s) < 0` for some `lam > 0`, then increasing the proxy
parameter produces a positive critical point `λ_c ∈ L_c^*` with critical value `σ_1^2 ∈ S_c^*`
strictly greater than `s`. -/
lemma exists_critProxy_gt_of_neg_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s) (hneg : ∃ lam > 0, gFun X P s lam < 0) :
    ∃ sc ∈ critProxySet X P, s < sc := by
  obtain ⟨lc, _, hlc, hlt⟩ := exists_pos_critLambda_gt_of_neg_pos hexp ho hs hneg
  exact ⟨_, ⟨lc, hlc, rfl⟩, hlt⟩

/-- Theorem 2.2: if `M_Y` is smooth and `M_Y(λ) = o(λ^2)` as `|λ| → ∞`, then
`σ_opt^2 = max { Var[Y], sup S_c^* }`. -/
theorem generalCharac [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0)) :
    optimalVarianceProxy X P = max (variance X P) (sSup (critProxySet X P)) := by
  have hsub : IsSubgaussian X P := asymptInf_subgaussian hexp ho
  have h_sc_le : ∀ sc ∈ critProxySet X P, sc ≤ optimalVarianceProxy X P := by
    rintro sc ⟨lc, ⟨hlc0, hsys, _⟩, rfl⟩
    have hlc_eq : centeredCGF X P lc = 1 / 2 * lc ^ 2 * (deriv (centeredCGF X P) lc / lc) := by
      have : lc * deriv (centeredCGF X P) lc = 2 * centeredCGF X P lc := by linarith
      field_simp [hlc0]
      linarith
    have hg0 : gFun X P (deriv (centeredCGF X P) lc / lc) lc = 0 := by
      rw [gFun_def, hlc_eq]
      ring
    refine le_csInf hsub fun v hv ↦ ?_
    have hv_nonneg : 0 ≤ gFun X P v lc :=
      (isVarianceProxy_iff_gFun_nonneg hexp hv.1).mp hv lc
    have hdiff : gFun X P v lc =
        gFun X P (deriv (centeredCGF X P) lc / lc) lc +
          1 / 2 * lc ^ 2 * (v - deriv (centeredCGF X P) lc / lc) := by
      simp only [gFun_def]; ring
    rw [hdiff, hg0, zero_add] at hv_nonneg
    have hlc2 : 0 < 1 / 2 * lc ^ 2 := by positivity
    nlinarith
  have hbdd : BddAbove (critProxySet X P) := ⟨optimalVarianceProxy X P, h_sc_le⟩
  have h_ge : max (variance X P) (sSup (critProxySet X P)) ≤ optimalVarianceProxy X P := by
    refine max_le (variance_le_optimalVarianceProxy hsub) ?_
    by_cases hne : (critProxySet X P).Nonempty
    · exact csSup_le hne h_sc_le
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty]
      exact optimalVarianceProxy_nonneg
  refine le_antisymm ?_ h_ge
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set s : ℝ := max (variance X P) (sSup (critProxySet X P)) + ε
  have hs_var : variance X P < s := by
    linarith [le_max_left (variance X P) (sSup (critProxySet X P))]
  have hs_pos : 0 < s := lt_of_le_of_lt (variance_nonneg X P) hs_var
  have h_all : ∀ lam : ℝ, 0 ≤ gFun X P s lam := by
    intro lam
    by_contra hlt
    push Not at hlt
    rcases lt_trichotomy lam 0 with hlam_neg | rfl | hlam_pos
    · have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
      have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
      have hvar' : variance (fun ω ↦ -X ω) P < s := by
        simpa using (variance_neg (X := X) (μ := P)).symm ▸ hs_var
      have hg' : gFun (fun ω ↦ -X ω) P s (-lam) < 0 := by
        simpa [gFun_neg] using hlt
      obtain ⟨sc, hsc, hlt_sc⟩ :=
        exists_critProxy_gt_of_neg_pos hexp' ho' hvar' ⟨-lam, neg_pos.mpr hlam_neg, hg'⟩
      rw [critProxySet_neg] at hsc
      linarith [le_csSup hbdd hsc, le_max_right (variance X P) (sSup (critProxySet X P))]
    · simp only [gFun_zero] at hlt
      exact lt_irrefl 0 hlt
    · obtain ⟨sc, hsc, hlt_sc⟩ :=
        exists_critProxy_gt_of_neg_pos hexp ho hs_var ⟨lam, hlam_pos, hlt⟩
      linarith [le_csSup hbdd hsc, le_max_right (variance X P) (sSup (critProxySet X P))]
  exact csInf_le bddBelow_isVarianceProxy ((isVarianceProxy_iff_gFun_nonneg hexp hs_pos).mpr h_all)

end GeneralCharac

end Papers.arxiv_2510_06132
