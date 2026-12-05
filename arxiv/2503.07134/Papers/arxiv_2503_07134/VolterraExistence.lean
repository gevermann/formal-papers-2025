module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_07134.NonlinearIntegralEquations
public import Papers.arxiv_2503_07134.Spaces

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Order.ProjIcc

/-!
# Local Existence, Uniqueness, and Right Continuation for Volterra Equations

This module formalizes the local fixed-point, local existence/uniqueness, and local right
continuation theorems for nonlinear Volterra integral equations in Appendix II.2
(`II-Differentialgleichung.tex:210-337`) of Nico Tauchnitz's monograph *Optimal control problems
with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms. Global continuation
and initial-value stability (`SatzEEglobal`) live in `VolterraGlobal`.

## Main declarations

* `exists_tube_around_compact_image`: compact tube neighborhood inside `interior R`.
* `volterra_contraction_on_subinterval`: reusable contraction fixed-point engine around a reference
  curve `x_ref` on `[c, d]` anchored at `τ ∈ [c, d]`.
* `existsUnique_volterra_local_fixedPoint`: local fixed-point existence, uniqueness, and
  forcing-perturbation Lipschitz bound (`SatzFixpunktlokal`,
  `II-Differentialgleichung.tex:210-257`).
* `existsUnique_volterra_local`: local existence, uniqueness, Lipschitz continuous dependence on
  initial value, and uniform sequential convergence (`SatzEElokal`,
  `II-Differentialgleichung.tex:259-284`).
* `lemmaDGLFortsetzung_counterexample`: explicit polynomial counterexample showing that the naive
  restart formula `x(t₁) + ∫_{t₁}^t φ(t, s, x(s)) ds` fails when `φ` depends explicitly on `t`
  (`II-Differentialgleichung.tex:289-294`).
* `lemmaDGLFortsetzung_interior_at_endpoint_counterexample`: counterexample showing that
  `(t₁, t₁, x(t₁)) ∈ interior R` alone does not prevent `(t, s, x(s))` from leaving `R` at some
  `s < t₁` unless `∀ s ∈ [t₀, t₁], (t₁, s, x s) ∈ interior R`.
* `existsUnique_volterra_extend_right`: unique right continuation via the shifted forcing
  `ξ(t) = x(t₀) + ∫_{t₀}^{t₁} φ(t, s, x(s)) ds` (`LemmaDGLFortsetzung`,
  `II-Differentialgleichung.tex:296-337`).
* `existsUnique_volterra_extend_right_stripS`: specialization of right continuation on a strip
  `volterraStripS x_ref a b γ`.

## Source correspondence

* `II-Differentialgleichung.tex` (`SatzFixpunktlokal`, lines 210–257):
  `existsUnique_volterra_local_fixedPoint`.
* `II-Differentialgleichung.tex` (`SatzEElokal`, lines 259–284):
  `existsUnique_volterra_local`.
* `II-Differentialgleichung.tex` (`LemmaDGLFortsetzung`, lines 289–337):
  `lemmaDGLFortsetzung_counterexample`, `existsUnique_volterra_extend_right`,
  `existsUnique_volterra_extend_right_stripS`.

## Formalization notes

* `LemmaDGLFortsetzung` (`II-Differentialgleichung.tex:296-306`) states `(t₁, t₁, x(t₁)) ∈ int R`
  as the sole interiority condition; when `R` is a `t`-dependent strip `volterraStripT`,
  `(t₁, s, x s)` may lie on `frontier R` for some `s < t₁` so `(t, s, x s) ∉ R` for `t > t₁`
  (witnessed by `lemmaDGLFortsetzung_interior_at_endpoint_counterexample`). The repaired statement
  `existsUnique_volterra_extend_right` requires `∀ s ∈ Icc t₀ t₁, (t₁, s, x s) ∈ interior R`
  (and `existsUnique_volterra_extend_right_stripS` recovers the endpoint condition on
  `volterraStripS`).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2503_07134

/-! ### Tube Neighborhood and Subinterval Contraction Engine -/

section SubintervalEngine

/-- Every compact image `(p.1, p.2, g p)` inside `interior R` admits a uniform coordinate radius
`ρ > 0` keeping `‖v - g p‖ < ρ` and `|t - p.1|, |s - p.2| < ρ` inside `R`. -/
theorem exists_tube_around_compact_image {E : Type*} [NormedAddCommGroup E]
    {R : Set (ℝ × ℝ × E)} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {g : ℝ × ℝ → E} (hg : ContinuousOn g K)
    (hsub : ∀ p ∈ K, (p.1, p.2, g p) ∈ interior R) :
    ∃ ρ > 0, ∀ p ∈ K, ∀ t s : ℝ, |t - p.1| < ρ → |s - p.2| < ρ →
      ∀ v : E, ‖v - g p‖ < ρ → (t, s, v) ∈ R := by
  classical
  let ψ : ℝ × ℝ → ℝ × ℝ × E := fun p ↦ (p.1, p.2, g p)
  have hψ : ContinuousOn ψ K :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hg)
  have hKc : IsCompact (ψ '' K) := hK.image_of_continuousOn hψ
  have hsub' : ψ '' K ⊆ interior R := by
    rintro _ ⟨p, hp, rfl⟩
    exact hsub p hp
  have hr : ∀ q : ψ '' K, ∃ r > 0, Metric.ball q.1 (2 * r) ⊆ interior R := by
    intro q
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior q.1 (hsub' q.2)
    exact ⟨r / 2, half_pos hr0, by simpa [two_mul, add_halves] using hr⟩
  choose r hr0 hrsub using hr
  have hcov : ψ '' K ⊆ ⋃ q : ψ '' K, Metric.ball q.1 (r q) := fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr0 ⟨q, hq⟩)⟩
  obtain ⟨F, hF_cov⟩ := hKc.elim_finite_subcover (fun q : ψ '' K ↦ Metric.ball q.1 (r q))
    (fun _ ↦ isOpen_ball) hcov
  by_cases hFe : F.Nonempty
  · let r₀ : ℝ := F.inf' hFe r
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hFe).mpr fun q _ ↦ hr0 q
    refine ⟨r₀, hr₀, fun p hp t s ht hs v hv ↦ ?_⟩
    obtain ⟨q, hq_sub⟩ := mem_iUnion.mp (hF_cov (mem_image_of_mem ψ hp))
    obtain ⟨hqF, hqball⟩ := mem_iUnion.mp hq_sub
    have hr₀_le : r₀ ≤ r q := Finset.inf'_le r hqF
    have hdist : dist (t, s, v) (ψ p) < r₀ := by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using ht,
        ⟨by simpa [Real.dist_eq] using hs, by simpa [dist_eq_norm] using hv⟩⟩
    have htri : dist (t, s, v) q.1 < 2 * r q := by
      have htri1 := dist_triangle (t, s, v) (ψ p) q.1
      rw [Metric.mem_ball] at hqball
      linarith
    exact interior_subset (hrsub q htri)
  · refine ⟨1, zero_lt_one, fun p hp _ _ _ _ _ _ ↦ ?_⟩
    exfalso
    obtain ⟨q, hq_sub⟩ := mem_iUnion.mp (hF_cov (mem_image_of_mem ψ hp))
    obtain ⟨hqF, _⟩ := mem_iUnion.mp hq_sub
    exact hFe ⟨q, hqF⟩

private noncomputable def extendProjIcc {E : Type*} [TopologicalSpace E] {c d : ℝ} (hcd : c ≤ d)
    (w : C(Icc c d, E)) (s : ℝ) : E :=
  w (Set.projIcc c d hcd s)

private lemma continuous_extendProjIcc {E : Type*} [TopologicalSpace E] {c d : ℝ} (hcd : c ≤ d)
    (w : C(Icc c d, E)) : Continuous (extendProjIcc hcd w) :=
  w.continuous.comp continuous_projIcc

private lemma extendProjIcc_eq {E : Type*} [TopologicalSpace E] {c d : ℝ} (hcd : c ≤ d)
    (w : C(Icc c d, E)) {s : ℝ} (hs : s ∈ Icc c d) :
    extendProjIcc hcd w s = w ⟨s, hs⟩ := by
  simp [extendProjIcc, Set.projIcc_of_mem hcd hs]

/-- Subinterval contraction theorem for a Volterra equation `x(t) = ξ(t) + ∫ τ..t, φ t s (x s)`
centered around `x_ref` on `[c, d]` with `τ ∈ [c, d]` and radius `rad = max (τ - c) (d - τ)`
satisfying `rad * L < 1`. -/
theorem volterra_contraction_on_subinterval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M c d τ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (hτ : τ ∈ Icc c d)
    {x_ref ξ : ℝ → E} (hx_ref : ContinuousOn x_ref (Icc c d))
    (hξ : ContinuousOn ξ (Icc c d))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ ≤ ρ → (t, s, v) ∈ R)
    (hq : max (τ - c) (d - τ) * L < 1)
    (hmap : ∀ t ∈ Icc c d, ‖ξ t - x_ref t‖ + max (τ - c) (d - τ) * M ≤ ρ) :
    ∃ x : ℝ → E,
      ContinuousOn x (Icc c d) ∧
      (∀ t ∈ Icc c d, ‖x t - x_ref t‖ ≤ ρ) ∧
      (∀ t ∈ Icc c d, x t = ξ t + ∫ s in τ..t, φ t s (x s)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc c d) →
        (∀ t ∈ Icc c d, ‖y t - x_ref t‖ ≤ ρ) →
        (∀ t ∈ Icc c d, y t = ξ t + ∫ s in τ..t, φ t s (y s)) →
        EqOn y x (Icc c d)) := by
  classical
  let rad : ℝ := max (τ - c) (d - τ)
  have hrad_nn : 0 ≤ rad := le_max_of_le_left (sub_nonneg.mpr hτ.1)
  have hlen_t : ∀ t ∈ Icc c d, |t - τ| ≤ rad := fun t ht ↦
    abs_sub_le_iff.mpr ⟨le_trans (by linarith [ht.2, hτ.1]) (le_max_right _ _),
      le_trans (by linarith [hτ.2, ht.1]) (le_max_left _ _)⟩
  let x_refC : C(Icc c d, E) :=
    ⟨fun t ↦ x_ref t.1, continuousOn_iff_continuous_domRestrict.mp hx_ref⟩
  let K : Set C(Icc c d, E) := { w : C(Icc c d, E) | ∀ t : Icc c d, ‖w t - x_ref t.1‖ ≤ ρ }
  have hK_ne : K.Nonempty := ⟨x_refC, fun t ↦ by change ‖x_ref t.1 - x_ref t.1‖ ≤ ρ; simp [hρ.le]⟩
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ t : Icc c d,
        { w : C(Icc c d, E) | w t ∈ Metric.closedBall (x_ref t.1) ρ } := by
      ext w
      simp [K, Metric.mem_closedBall, dist_eq_norm]
    rw [heq]
    exact isClosed_iInter fun t ↦
      Metric.isClosed_closedBall.preimage (continuous_eval_const t)
  have hw_R : ∀ w ∈ K, ∀ t ∈ Icc c d, ∀ s ∈ Icc c d,
      (t, s, extendProjIcc hcd w s) ∈ R := by
    intro w hw t ht s hs
    refine hR t ht s hs (extendProjIcc hcd w s) ?_
    rw [extendProjIcc_eq hcd w hs]
    exact hw ⟨s, hs⟩
  have hA_cont : ∀ w ∈ K, ContinuousOn
      (fun t ↦ ξ t + ∫ s in τ..t, φ t s (extendProjIcc hcd w s)) (Icc c d) := fun w hw ↦
    hξ.add (hφ.continuousOn_volterraIntegral hcd hsub (continuous_extendProjIcc hcd w).continuousOn
      (hw_R w hw) hτ)
  let A : C(Icc c d, E) → C(Icc c d, E) := fun w ↦
    if hw : w ∈ K then
      ⟨fun t ↦ ξ t.1 + ∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s),
        continuousOn_iff_continuous_domRestrict.mp (hA_cont w hw)⟩
    else w
  have hA_apply {w : C(Icc c d, E)} (hw : w ∈ K) (t : Icc c d) :
      A w t = ξ t.1 + ∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s) := by
    dsimp only [A]
    split_ifs
    rfl
  have hAM : MapsTo A K K := by
    intro w hw t
    rw [hA_apply hw t]
    have hnorm_int : ‖∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s)‖ ≤ M * |t.1 - τ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_cd : s ∈ Icc c d := uIcc_subset_Icc hτ t.2 (uIoc_subset_uIcc hs)
      exact hφ.norm_le (hw_R w hw t.1 t.2 s hs_cd)
    have hM_rad : M * |t.1 - τ| ≤ M * rad :=
      mul_le_mul_of_nonneg_left (hlen_t t.1 t.2) hφ.bound_pos.le
    calc ‖ξ t.1 + (∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s)) - x_ref t.1‖
        = ‖(ξ t.1 - x_ref t.1) + ∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s)‖ := by
            congr 1; abel
      _ ≤ ‖ξ t.1 - x_ref t.1‖ + ‖∫ s in τ..t.1, φ t.1 s (extendProjIcc hcd w s)‖ :=
          norm_add_le _ _
      _ ≤ ρ := by linarith [hmap t.1 t.2]
  have hLip : ∀ w₁ ∈ K, ∀ w₂ ∈ K, dist (A w₁) (A w₂) ≤ (rad * L) * dist w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have hq_nn : 0 ≤ rad * L := mul_nonneg hrad_nn hφ.lip_pos.le
    rw [ContinuousMap.dist_le (mul_nonneg hq_nn dist_nonneg)]
    intro t
    rw [hA_apply hw₁ t, hA_apply hw₂ t, dist_eq_norm, add_sub_add_left_eq_sub]
    have hsub_uIcc : uIcc τ t.1 ⊆ uIcc c d :=
      uIcc_subset_uIcc (by rwa [uIcc_of_le hcd]) (by rw [uIcc_of_le hcd]; exact t.2)
    have h1 := (hφ.intervalIntegrable_comp hcd hsub (continuous_extendProjIcc hcd w₁).continuousOn
      (hw_R w₁ hw₁) t.2).mono_set hsub_uIcc
    have h2 := (hφ.intervalIntegrable_comp hcd hsub (continuous_extendProjIcc hcd w₂).continuousOn
      (hw_R w₂ hw₂) t.2).mono_set hsub_uIcc
    rw [← intervalIntegral.integral_sub h1 h2]
    have hint_le : ‖∫ s in τ..t.1, (φ t.1 s (extendProjIcc hcd w₁ s) -
        φ t.1 s (extendProjIcc hcd w₂ s))‖ ≤ (L * dist w₁ w₂) * |t.1 - τ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_cd : s ∈ Icc c d := uIcc_subset_Icc hτ t.2 (uIoc_subset_uIcc hs)
      calc ‖φ t.1 s (extendProjIcc hcd w₁ s) - φ t.1 s (extendProjIcc hcd w₂ s)‖
          ≤ L * ‖extendProjIcc hcd w₁ s - extendProjIcc hcd w₂ s‖ :=
            hφ.lipschitz (hw_R w₁ hw₁ t.1 t.2 s hs_cd) (hw_R w₂ hw₂ t.1 t.2 s hs_cd)
        _ = L * dist (w₁ ⟨s, hs_cd⟩) (w₂ ⟨s, hs_cd⟩) := by
            rw [extendProjIcc_eq hcd w₁ hs_cd, extendProjIcc_eq hcd w₂ hs_cd, dist_eq_norm]
        _ ≤ L * dist w₁ w₂ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hφ.lip_pos.le
    calc ‖∫ s in τ..t.1, (φ t.1 s (extendProjIcc hcd w₁ s) -
          φ t.1 s (extendProjIcc hcd w₂ s))‖
        ≤ (L * dist w₁ w₂) * |t.1 - τ| := hint_le
      _ ≤ (L * dist w₁ w₂) * rad :=
          mul_le_mul_of_nonneg_left (hlen_t t.1 t.2) (mul_nonneg hφ.lip_pos.le dist_nonneg)
      _ = (rad * L) * dist w₁ w₂ := by ring
  obtain ⟨w_fix, hw_fixK, hAw, hw_uniq, _⟩ :=
    @banach_fixed_point_of_weissinger C(Icc c d, E) _ (completeSpace_continuousMap_Icc (E := E) c d)
      K hK_ne hK_closed (rad * L) ⟨mul_nonneg hrad_nn hφ.lip_pos.le, hq⟩ A hAM hLip
  refine ⟨extendProjIcc hcd w_fix, (continuous_extendProjIcc hcd w_fix).continuousOn,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun y hy_cont hy_bd hy_eq t ht ↦ ?_⟩
  · rw [extendProjIcc_eq hcd w_fix ht]
    exact hw_fixK ⟨t, ht⟩
  · have hfix := DFunLike.congr_fun hAw ⟨t, ht⟩
    rw [hA_apply hw_fixK ⟨t, ht⟩] at hfix
    rw [extendProjIcc_eq hcd w_fix ht, ← hfix]
  · let yC : C(Icc c d, E) := ⟨fun s ↦ y s.1, continuousOn_iff_continuous_domRestrict.mp hy_cont⟩
    have hyC_K : yC ∈ K := fun s ↦ hy_bd s.1 s.2
    have hAy : A yC = yC := by
      ext ⟨s, hs⟩
      rw [hA_apply hyC_K ⟨s, hs⟩]
      change ξ s + ∫ r in τ..s, φ s r (extendProjIcc hcd yC r) = y s
      have heq_int : ∫ r in τ..s, φ s r (extendProjIcc hcd yC r) = ∫ r in τ..s, φ s r (y r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr_cd : r ∈ Icc c d := uIcc_subset_Icc hτ hs hr
        rw [extendProjIcc_eq hcd yC hr_cd]
        rfl
      rw [heq_int, ← hy_eq s hs]
    have hval := DFunLike.congr_fun (hw_uniq yC hyC_K hAy) ⟨t, ht⟩
    change y t = w_fix ⟨t, ht⟩ at hval
    rwa [extendProjIcc_eq hcd w_fix ht]

end SubintervalEngine

/-! ### Local Fixed-Point and Existence Theorems (`SatzFixpunktlokal`, `SatzEElokal`) -/

section LocalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Local Volterra fixed-point theorem** (`SatzFixpunktlokal`,
`II-Differentialgleichung.tex:210-257`): around any interior point `(t₀, t₀, ξ) ∈ int R`, there
exist `ε > 0` and `δ > 0` with `[t₀ - ε, t₀ + ε] ⊆ (a, b)`, `ε L < 1`, `ε M < δ`, and
`volterraStripConst ξ (t₀ - ε) (t₀ + ε) (2 * δ) ⊆ R` such that for every continuous forcing `ζ` on
`[t₀ - ε, t₀ + ε]` within distance `δ` of `ξ`, the Volterra operator has a unique continuous fixed
point `x` in the closed `2δ`-ball around `ξ`, satisfying `‖x₁ t - x₂ t‖ ≤ η / (1 - ε * L)` when
`‖ζ₁ t - ζ₂ t‖ ≤ η` on `[t₀ - ε, t₀ + ε]`. -/
theorem existsUnique_volterra_local_fixedPoint
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M t₀ : ℝ} {ξ : E}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (ht₀ : t₀ ∈ Ioo a b)
    (hint : (t₀, t₀, ξ) ∈ interior R) :
    ∃ ε > 0, ∃ δ > 0,
      Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b ∧
      ε * L < 1 ∧ ε * M < δ ∧
      volterraStripConst ξ (t₀ - ε) (t₀ + ε) (2 * δ) ⊆ R ∧
      (∀ ζ : ℝ → E, ContinuousOn ζ (Icc (t₀ - ε) (t₀ + ε)) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖ζ t - ξ‖ ≤ δ) →
        ∃ x : ℝ → E,
          ContinuousOn x (Icc (t₀ - ε) (t₀ + ε)) ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖x t - ξ‖ < 2 * δ) ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), x t = ζ t + ∫ s in t₀..t, φ t s (x s)) ∧
          (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - ε) (t₀ + ε)) →
            (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖y t - ξ‖ ≤ 2 * δ) →
            (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), y t = ζ t + ∫ s in t₀..t, φ t s (y s)) →
            EqOn y x (Icc (t₀ - ε) (t₀ + ε)))) ∧
      (∀ (ζ₁ ζ₂ x₁ x₂ : ℝ → E) (η : ℝ),
        ContinuousOn x₁ (Icc (t₀ - ε) (t₀ + ε)) → ContinuousOn x₂ (Icc (t₀ - ε) (t₀ + ε)) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖x₁ t - ξ‖ ≤ 2 * δ) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖x₂ t - ξ‖ ≤ 2 * δ) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), x₁ t = ζ₁ t + ∫ s in t₀..t, φ t s (x₁ s)) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), x₂ t = ζ₂ t + ∫ s in t₀..t, φ t s (x₂ s)) →
        0 ≤ η → (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖ζ₁ t - ζ₂ t‖ ≤ η) →
        ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖x₁ t - x₂ t‖ ≤ η / (1 - ε * L)) := by
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (t₀, t₀, ξ) hint
  let η₁ : ℝ := min (t₀ - a) (b - t₀)
  have hη₁ : 0 < η₁ := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
  let δ : ℝ := min (r / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  let ε : ℝ := min (min (r / 2) (η₁ / 2)) (min (1 / (2 * L)) (δ / (2 * M)))
  have hL : 0 < L := hφ.lip_pos
  have hM : 0 < M := hφ.bound_pos
  have hε : 0 < ε := lt_min (lt_min (half_pos hr0) (half_pos hη₁))
    (lt_min (one_div_pos.mpr (by positivity)) (div_pos hδ (by positivity)))
  have hε_r : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_η : ε ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεL : ε * L ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
    calc ε * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  have hεL_lt : ε * L < 1 := hεL.trans_lt (by norm_num)
  have hεM : ε * M ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM.le
      _ = δ / 2 := by field_simp [hM.ne']
  have hεM_lt : ε * M < δ := hεM.trans_lt (half_lt_self hδ)
  have hI_sub_Ioo : Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b := fun t ht ↦ by
    have h1 : ε < t₀ - a := by linarith [hε_η, hη₁, min_le_left (t₀ - a) (b - t₀)]
    have h2 : ε < b - t₀ := by linarith [hε_η, hη₁, min_le_right (t₀ - a) (b - t₀)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI_sub_ab : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc a b := hI_sub_Ioo.trans Ioo_subset_Icc_self
  have hstrip_sub : volterraStripConst ξ (t₀ - ε) (t₀ + ε) (2 * δ) ⊆ R := by
    intro ⟨t, s, v⟩ hp
    rw [mem_volterraStripConst_iff] at hp
    have hdist_lt : dist (t, s, v) (t₀, t₀, ξ) < r := by
      have ht_d : dist t t₀ ≤ ε := by
        rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      have hs_d : dist s t₀ ≤ ε := by
        rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩
      have hv_d : dist v ξ ≤ r / 2 := by
        rw [dist_eq_norm]
        exact hp.2.2.trans (by linarith [min_le_left (r / 4) 1])
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨ht_d.trans_lt (hε_r.trans_lt (half_lt_self hr0)),
        hs_d.trans_lt (hε_r.trans_lt (half_lt_self hr0)),
        hv_d.trans_lt (half_lt_self hr0)⟩
    exact interior_subset (hr_sub hdist_lt)
  have hle_I : t₀ - ε ≤ t₀ + ε := by linarith
  have ht₀_I : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hrad_eq : max (t₀ - (t₀ - ε)) ((t₀ + ε) - t₀) = ε := by
    rw [sub_sub_cancel, add_sub_cancel_left, max_self]
  refine ⟨ε, hε, δ, hδ, hI_sub_Ioo, hεL_lt, hεM_lt, hstrip_sub, ?_, ?_⟩
  · intro ζ hζ hζ_bd
    have hR_I : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (t₀ - ε) (t₀ + ε),
        ∀ v : E, ‖v - ξ‖ ≤ 2 * δ → (t, s, v) ∈ R := fun t ht s hs v hv ↦
      hstrip_sub ⟨ht, hs, hv⟩
    obtain ⟨x, hx_cont, hx_bd, hx_eq, hx_uniq⟩ :=
      volterra_contraction_on_subinterval hφ hle_I hI_sub_ab ht₀_I continuousOn_const hζ
        (by positivity : 0 < 2 * δ) hR_I (by simpa [hrad_eq] using hεL_lt)
        (fun t ht ↦ by rw [hrad_eq]; linarith [hζ_bd t ht])
    refine ⟨x, hx_cont, fun t ht ↦ ?_, hx_eq, hx_uniq⟩
    have hxR : ∀ t' ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), (t', s, x s) ∈ R :=
      fun t' ht' s hs ↦ hstrip_sub ⟨ht', hs, hx_bd s hs⟩
    have hnorm_int : ‖∫ s in t₀..t, φ t s (x s)‖ ≤ M * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_I : s ∈ Icc (t₀ - ε) (t₀ + ε) := uIcc_subset_Icc ht₀_I ht (uIoc_subset_uIcc hs)
      exact hφ.norm_le (hxR t ht s hs_I)
    have hlen : |t - t₀| ≤ ε :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hM_eps : M * |t - t₀| ≤ M * ε := mul_le_mul_of_nonneg_left hlen hM.le
    calc ‖x t - ξ‖ = ‖(ζ t - ξ) + ∫ s in t₀..t, φ t s (x s)‖ := by
          rw [hx_eq t ht]; congr 1; abel
      _ ≤ ‖ζ t - ξ‖ + ‖∫ s in t₀..t, φ t s (x s)‖ := norm_add_le _ _
      _ ≤ δ + M * |t - t₀| := add_le_add (hζ_bd t ht) hnorm_int
      _ < 2 * δ := by linarith
  · intro ζ₁ ζ₂ x₁ x₂ η hx₁ hx₂ hx₁_bd hx₂_bd heq₁ heq₂ hη hζ_bd
    let x₁C : C(Icc (t₀ - ε) (t₀ + ε), E) :=
      ⟨fun s ↦ x₁ s.1, continuousOn_iff_continuous_domRestrict.mp hx₁⟩
    let x₂C : C(Icc (t₀ - ε) (t₀ + ε), E) :=
      ⟨fun s ↦ x₂ s.1, continuousOn_iff_continuous_domRestrict.mp hx₂⟩
    have hx₁R : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), (t, s, x₁ s) ∈ R :=
      fun t ht s hs ↦ hstrip_sub ⟨ht, hs, hx₁_bd s hs⟩
    have hx₂R : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), (t, s, x₂ s) ∈ R :=
      fun t ht s hs ↦ hstrip_sub ⟨ht, hs, hx₂_bd s hs⟩
    have hdist_le : dist x₁C x₂C ≤ η + (ε * L) * dist x₁C x₂C := by
      rw [ContinuousMap.dist_le (add_nonneg hη (mul_nonneg (mul_nonneg hε.le hL.le) dist_nonneg))]
      intro ⟨t, ht⟩
      rw [dist_eq_norm]
      change ‖x₁ t - x₂ t‖ ≤ η + (ε * L) * dist x₁C x₂C
      have hsub_uIcc : uIcc t₀ t ⊆ uIcc (t₀ - ε) (t₀ + ε) :=
        uIcc_subset_uIcc (by rwa [uIcc_of_le hle_I]) (by rwa [uIcc_of_le hle_I])
      have h1 := (hφ.intervalIntegrable_comp hle_I hI_sub_ab hx₁ hx₁R ht).mono_set hsub_uIcc
      have h2 := (hφ.intervalIntegrable_comp hle_I hI_sub_ab hx₂ hx₂R ht).mono_set hsub_uIcc
      have hsub_eq : x₁ t - x₂ t =
          (ζ₁ t - ζ₂ t) + ∫ s in t₀..t, (φ t s (x₁ s) - φ t s (x₂ s)) := by
        rw [heq₁ t ht, heq₂ t ht, add_sub_add_comm, ← intervalIntegral.integral_sub h1 h2]
      have hint_le : ‖∫ s in t₀..t, (φ t s (x₁ s) - φ t s (x₂ s))‖ ≤
          (L * dist x₁C x₂C) * |t - t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_I : s ∈ Icc (t₀ - ε) (t₀ + ε) := uIcc_subset_Icc ht₀_I ht (uIoc_subset_uIcc hs)
        calc ‖φ t s (x₁ s) - φ t s (x₂ s)‖ ≤ L * ‖x₁ s - x₂ s‖ :=
              hφ.lipschitz (hx₁R t ht s hs_I) (hx₂R t ht s hs_I)
          _ = L * dist (x₁C ⟨s, hs_I⟩) (x₂C ⟨s, hs_I⟩) := by rw [dist_eq_norm]; rfl
          _ ≤ L * dist x₁C x₂C :=
              mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hL.le
      have hlen : |t - t₀| ≤ ε :=
        abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hmul_eps : (L * dist x₁C x₂C) * |t - t₀| ≤ (L * dist x₁C x₂C) * ε :=
        mul_le_mul_of_nonneg_left hlen (mul_nonneg hL.le dist_nonneg)
      calc ‖x₁ t - x₂ t‖
          ≤ ‖ζ₁ t - ζ₂ t‖ + ‖∫ s in t₀..t, (φ t s (x₁ s) - φ t s (x₂ s))‖ := by
              rw [hsub_eq]; exact norm_add_le _ _
        _ ≤ η + (L * dist x₁C x₂C) * |t - t₀| := add_le_add (hζ_bd t ht) hint_le
        _ ≤ η + (ε * L) * dist x₁C x₂C := by linarith [hζ_bd t ht]
    have hdenom_pos : 0 < 1 - ε * L := sub_pos.mpr hεL_lt
    have hmul_le : dist x₁C x₂C * (1 - ε * L) ≤ η := by linarith
    have hdist_final : dist x₁C x₂C ≤ η / (1 - ε * L) := (le_div_iff₀ hdenom_pos).mpr hmul_le
    intro t ht
    calc ‖x₁ t - x₂ t‖ = dist (x₁C ⟨t, ht⟩) (x₂C ⟨t, ht⟩) := by rw [dist_eq_norm]; rfl
      _ ≤ dist x₁C x₂C := ContinuousMap.dist_apply_le_dist _
      _ ≤ η / (1 - ε * L) := hdist_final

/-- **Local existence, uniqueness, and continuity in initial value** (`SatzEElokal`,
`II-Differentialgleichung.tex:259-284`): around `(t₀, t₀, ξ) ∈ int R`, there exist `ε > 0`,
`δ > 0`, and a family of local solutions `sol z` for every `z ∈ closedBall ξ δ` over
`[t₀ - ε, t₀ + ε]`, unique in `closedBall ξ (2 * δ)`, Lipschitz continuous in `z` with constant
`(1 - ε * L)⁻¹`, and converging uniformly on `[t₀ - ε, t₀ + ε]` whenever `z_k → z`. -/
theorem existsUnique_volterra_local
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M t₀ : ℝ} {ξ : E}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (ht₀ : t₀ ∈ Ioo a b)
    (hint : (t₀, t₀, ξ) ∈ interior R) :
    ∃ ε > 0, ∃ δ > 0,
      Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b ∧
      ε * L < 1 ∧ ε * M < δ ∧
      volterraStripConst ξ (t₀ - ε) (t₀ + ε) (2 * δ) ⊆ R ∧
      ∃ sol : E → ℝ → E,
        (∀ z ∈ Metric.closedBall ξ δ,
          ContinuousOn (sol z) (Icc (t₀ - ε) (t₀ + ε)) ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖sol z t - ξ‖ < 2 * δ) ∧
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), sol z t = z + ∫ s in t₀..t, φ t s (sol z s)) ∧
          (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - ε) (t₀ + ε)) →
            (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖y t - ξ‖ ≤ 2 * δ) →
            (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), y t = z + ∫ s in t₀..t, φ t s (y s)) →
            EqOn y (sol z) (Icc (t₀ - ε) (t₀ + ε)))) ∧
        (∀ z₁ ∈ Metric.closedBall ξ δ, ∀ z₂ ∈ Metric.closedBall ξ δ,
          ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖sol z₁ t - sol z₂ t‖ ≤ ‖z₁ - z₂‖ / (1 - ε * L)) ∧
        (∀ (zk : ℕ → E) (z : E), (∀ k, zk k ∈ Metric.closedBall ξ δ) →
          z ∈ Metric.closedBall ξ δ → Tendsto zk atTop (𝓝 z) →
          TendstoUniformlyOn (fun k ↦ sol (zk k)) (sol z) atTop (Icc (t₀ - ε) (t₀ + ε))) := by
  classical
  obtain ⟨ε, hε, δ, hδ, hI_sub, hεL_lt, hεM_lt, hstrip_sub, hex, hstab⟩ :=
    existsUnique_volterra_local_fixedPoint hφ ht₀ hint
  have hconst : ∀ z ∈ Metric.closedBall ξ δ,
      ∃ x : ℝ → E,
        ContinuousOn x (Icc (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖x t - ξ‖ < 2 * δ) ∧
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), x t = z + ∫ s in t₀..t, φ t s (x s)) ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - ε) (t₀ + ε)) →
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖y t - ξ‖ ≤ 2 * δ) →
          (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), y t = z + ∫ s in t₀..t, φ t s (y s)) →
          EqOn y x (Icc (t₀ - ε) (t₀ + ε))) := fun z hz ↦
    hex (fun _ ↦ z) continuousOn_const fun _ _ ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let sol : E → ℝ → E := fun z ↦
    if hz : z ∈ Metric.closedBall ξ δ then Classical.choose (hconst z hz) else fun _ ↦ 0
  have hsol : ∀ z (hz : z ∈ Metric.closedBall ξ δ),
      ContinuousOn (sol z) (Icc (t₀ - ε) (t₀ + ε)) ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖sol z t - ξ‖ < 2 * δ) ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), sol z t = z + ∫ s in t₀..t, φ t s (sol z s)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - ε) (t₀ + ε)) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖y t - ξ‖ ≤ 2 * δ) →
        (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), y t = z + ∫ s in t₀..t, φ t s (y s)) →
        EqOn y (sol z) (Icc (t₀ - ε) (t₀ + ε))) := by
    intro z hz
    dsimp only [sol]
    split_ifs
    exact Classical.choose_spec (hconst z hz)
  have hlip : ∀ z₁ ∈ Metric.closedBall ξ δ, ∀ z₂ ∈ Metric.closedBall ξ δ,
      ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ‖sol z₁ t - sol z₂ t‖ ≤ ‖z₁ - z₂‖ / (1 - ε * L) := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨hc₁, hbd₁, heq₁, _⟩ := hsol z₁ hz₁
    obtain ⟨hc₂, hbd₂, heq₂, _⟩ := hsol z₂ hz₂
    exact hstab (fun _ ↦ z₁) (fun _ ↦ z₂) (sol z₁) (sol z₂) ‖z₁ - z₂‖ hc₁ hc₂
      (fun t ht ↦ (hbd₁ t ht).le) (fun t ht ↦ (hbd₂ t ht).le) heq₁ heq₂ (norm_nonneg _)
      (fun _ _ ↦ le_rfl)
  refine ⟨ε, hε, δ, hδ, hI_sub, hεL_lt, hεM_lt, hstrip_sub, sol, hsol, hlip, ?_⟩
  intro zk z hzk hz htend
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hdenom : 0 < 1 - ε * L := sub_pos.mpr hεL_lt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (η * (1 - ε * L)) (mul_pos hη hdenom)
  refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  calc ‖sol (zk k) t - sol z t‖ ≤ ‖zk k - z‖ / (1 - ε * L) := hlip (zk k) (hzk k) z hz t ht
    _ < (η * (1 - ε * L)) / (1 - ε * L) :=
        div_lt_div_of_pos_right (by simpa [dist_eq_norm] using hN k hk) hdenom
    _ = η := mul_div_cancel_right₀ η hdenom.ne'

end LocalExistence

/-! ### Local Right Continuation (`LemmaDGLFortsetzung` & Counterexamples) -/

section LocalContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Counterexample to naive Volterra restart** (`II-Differentialgleichung.tex:289-294`):
when `φ(t, s, x) = t` depends explicitly on `t`, `x(t) = t ^ 2` solves `x(t) = 0 + ∫_0^t φ ds`
on `[0, 1]`, yet the naive restart formula `y(t) = x(1) + ∫_1^t φ(t, s, x(s)) ds = 1 + t(t - 1)`
differs from `x(t) = t ^ 2` for `t > 1` (`y(2) = 3 ≠ 4 = x(2)`). -/
theorem lemmaDGLFortsetzung_counterexample :
    let φ : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ t
    let x : ℝ → ℝ := fun t ↦ t ^ 2
    let y : ℝ → ℝ := fun t ↦ x 1 + ∫ _ in (1 : ℝ)..t, φ t 0 0
    (∀ t : ℝ, x t = 0 + ∫ s in (0 : ℝ)..t, φ t s (x s)) ∧
    y 2 ≠ x 2 := by
  dsimp only
  refine ⟨fun t ↦ ?_, by norm_num [intervalIntegral.integral_const]⟩
  simp [sq]

/-- **Erratum witness for `LemmaDGLFortsetzung`** (`II-Differentialgleichung.tex:296-306`): on
`R = volterraStripT x_ref (-1) 3 1` with `x_ref(t) = max 0 (t - 1)` and `φ(t, s, x) = 1`, the curve
`x(s) = s - 1` solves `x(t) = -1 + ∫_0^t φ(t, s, x(s)) ds` on `[0, 1] ⊂ (-1, 3)`, lies in `R` on
`[0, 1]²`, and satisfies `(1, 1, x(1)) ∈ interior R`; yet for every `t ∈ (1, 3]`,
`(t, 0, x(0)) ∉ R`, showing that `∀ s ∈ Icc t₀ t₁, (t₁, s, x s) ∈ interior R` is required for
`ξ(t) = x(t₀) + ∫_{t₀}^{t₁} φ(t, s, x s) ds` to remain inside `R` for `t > t₁`. -/
theorem lemmaDGLFortsetzung_interior_at_endpoint_counterexample :
    let x_ref : ℝ → ℝ := fun t ↦ max 0 (t - 1)
    let R : Set (ℝ × ℝ × ℝ) := volterraStripT x_ref (-1) 3 1
    let x : ℝ → ℝ := fun s ↦ s - 1
    Icc (0 : ℝ) 1 ⊆ Ioo (-1) 3 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t = x 0 + ∫ _ in (0 : ℝ)..t, (1 : ℝ)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (t, s, x s) ∈ R) ∧
    (1, 1, x 1) ∈ interior R ∧
    (∀ t ∈ Ioc (1 : ℝ) 3, (t, 0, x 0) ∉ R) := by
  dsimp only
  refine ⟨fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t _ ↦ by simp [intervalIntegral.integral_const]; ring,
    fun t ht s hs ↦ ?_, ?_, fun t ht hmem ↦ ?_⟩
  · refine ⟨⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩,
      ⟨by linarith [hs.1], hs.2.trans (by norm_num)⟩, ?_⟩
    dsimp only
    have hx_ref : max (0 : ℝ) (t - 1) = 0 := max_eq_left (by linarith [ht.2])
    rw [hx_ref, sub_zero, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · refine volterraOpenStripT_subset_interior ?_ ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by simp⟩
    exact (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  · rw [mem_volterraStripT_iff] at hmem
    dsimp only at hmem
    have hx_ref : max (0 : ℝ) (t - 1) = t - 1 := max_eq_right (by linarith [ht.1])
    have hnorm := hmem.2.2
    rw [hx_ref, Real.norm_eq_abs] at hnorm
    linarith [abs_le.mp hnorm, ht.1]

/-- **Local right continuation for nonlinear Volterra equations** (`LemmaDGLFortsetzung`,
`II-Differentialgleichung.tex:296-337`): if `[t₀, t₁] ⊂ (a, b)` (`t₀ ≤ t₁`), `x` is a continuous
solution on `[t₀, t₁]` staying in `R` with `(t₁, s, x s) ∈ interior R` for all `s ∈ [t₀, t₁]`, then
there exists `ε > 0` with `t₁ + ε < b` such that `x` extends uniquely to a continuous solution `y`
of `y(t) = x(t₀) + ∫_{t₀}^t φ(t, s, y(s)) ds` on `[t₀, t₁ + ε]`. Moreover, on `[t₁, t₁ + ε]`,
`y` solves `y(t) = ξ(t) + ∫_{t₁}^t φ(t, s, y(s)) ds` with
`ξ(t) = x(t₀) + ∫_{t₀}^{t₁} φ(t, s, x(s)) ds`. -/
theorem existsUnique_volterra_extend_right
    {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)} {a b L M t₀ t₁ : ℝ}
    (hφ : IsVolterraLipschitzOn φ R a b L M) (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b)
    (ht : t₀ ≤ t₁) {x : ℝ → E} (hx : ContinuousOn x (Icc t₀ t₁))
    (hxR : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, x s) ∈ R)
    (hxR_end : ∀ s ∈ Icc t₀ t₁, (t₁, s, x s) ∈ interior R)
    (hx_eq : ∀ t ∈ Icc t₀ t₁, x t = x t₀ + ∫ s in t₀..t, φ t s (x s)) :
    ∃ ε > 0, Icc t₀ (t₁ + ε) ⊆ Ioo a b ∧
      ∃ y : ℝ → E,
        ContinuousOn y (Icc t₀ (t₁ + ε)) ∧
        EqOn y x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, y s) ∈ R) ∧
        (∀ t ∈ Icc t₁ (t₁ + ε), ∀ s ∈ Icc t₀ (t₁ + ε), (t, s, y s) ∈ R) ∧
        (∀ t ∈ Icc t₀ (t₁ + ε), y t = x t₀ + ∫ s in t₀..t, φ t s (y s)) ∧
        (∀ t ∈ Icc t₁ (t₁ + ε),
          y t = (x t₀ + ∫ s in t₀..t₁, φ t s (x s)) + ∫ s in t₁..t, φ t s (y s)) ∧
        (∀ ζ : ℝ → E, ContinuousOn ζ (Icc t₀ (t₁ + ε)) → EqOn ζ x (Icc t₀ t₁) →
          (∀ t ∈ Icc t₁ (t₁ + ε), ∀ s ∈ Icc t₁ (t₁ + ε), (t, s, ζ s) ∈ R) →
          (∀ t ∈ Icc t₀ (t₁ + ε), ζ t = x t₀ + ∫ s in t₀..t, φ t s (ζ s)) →
          EqOn ζ y (Icc t₀ (t₁ + ε))) := by
  let K : Set (ℝ × ℝ) := {t₁} ×ˢ Icc t₀ t₁
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2) K :=
    hx.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hsubK : ∀ p ∈ K, (p.1, p.2, x p.2) ∈ interior R := by
    rintro ⟨t', s⟩ ⟨rfl, hs⟩
    exact hxR_end s hs
  obtain ⟨r₀, hr₀, hr_tube⟩ := exists_tube_around_compact_image hK hg hsubK
  let r₁ : ℝ := min r₀ (b - t₁)
  have hr₁ : 0 < r₁ := lt_min hr₀ (sub_pos.mpr ht₁.2)
  let δ : ℝ := r₁ / 2
  have hδ : 0 < δ := half_pos hr₁
  let ξ : ℝ → E := fun t ↦ x t₀ + ∫ s in t₀..t₁, φ t s (x s)
  have hξ_t₁ : ξ t₁ = x t₁ := (hx_eq t₁ (right_mem_Icc.mpr ht)).symm
  let ε₀ : ℝ := min (min (r₁ / 2) (1 / (2 * L))) (δ / (2 * M))
  have hL : 0 < L := hφ.lip_pos
  have hM : 0 < M := hφ.bound_pos
  have hε₀ : 0 < ε₀ := lt_min (lt_min (half_pos hr₁) (one_div_pos.mpr (by positivity)))
    (div_pos hδ (by positivity))
  have hI₀_sub_Ioo : Icc t₀ (t₁ + ε₀) ⊆ Ioo a b := fun t ht_mem ↦
    ⟨ht₀.1.trans_le ht_mem.1, ht_mem.2.trans_lt (by
      have h1 : ε₀ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : r₁ ≤ b - t₁ := min_le_right _ _
      linarith)⟩
  have hI₀_sub_ab : Icc t₀ (t₁ + ε₀) ⊆ Icc a b := hI₀_sub_Ioo.trans Ioo_subset_Icc_self
  have hI₁_sub_ab : Icc t₁ (t₁ + ε₀) ⊆ Icc a b := fun _ ht_mem ↦
    hI₀_sub_ab ⟨ht.trans ht_mem.1, ht_mem.2⟩
  have hIt₀_sub_ab : Icc t₀ t₁ ⊆ Icc a b := fun _ ht_mem ↦
    hI₀_sub_ab ⟨ht_mem.1, ht_mem.2.trans (by linarith)⟩
  have hx_tube : ∀ t ∈ Icc t₁ (t₁ + ε₀), ∀ s ∈ Icc t₀ t₁, (t, s, x s) ∈ R := by
    intro t ht_mem s hs
    refine hr_tube (t₁, s) ⟨rfl, hs⟩ t s ?_ (by simp [hr₀]) (x s) (by simp [hr₀])
    have ht_d : |t - t₁| ≤ ε₀ := abs_sub_le_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
    have hε₀_r₀ : ε₀ < r₀ := by
      have h1 : ε₀ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : r₁ ≤ r₀ := min_le_left _ _
      linarith
    exact ht_d.trans_lt hε₀_r₀
  have hξ_cont : ContinuousOn ξ (Icc t₁ (t₁ + ε₀)) :=
    continuousOn_const.add (hφ.continuousOn_fixedIntegral ht hIt₀_sub_ab hx hx_tube)
  obtain ⟨η, hη0, hη_bound⟩ := Metric.continuousOn_iff.mp hξ_cont t₁
    (left_mem_Icc.mpr (by linarith)) (δ / 2) (half_pos hδ)
  let ε : ℝ := min ε₀ (η / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hη0)
  have hI_sub_Ioo : Icc t₀ (t₁ + ε) ⊆ Ioo a b := fun t ht_mem ↦
    hI₀_sub_Ioo ⟨ht_mem.1, ht_mem.2.trans (by linarith [min_le_left ε₀ (η / 2)])⟩
  have hI_sub_ab : Icc t₀ (t₁ + ε) ⊆ Icc a b := hI_sub_Ioo.trans Ioo_subset_Icc_self
  have hI_right_sub_ab : Icc t₁ (t₁ + ε) ⊆ Icc a b := fun _ ht_mem ↦
    hI_sub_ab ⟨ht.trans ht_mem.1, ht_mem.2⟩
  have hrad_right : max (t₁ - t₁) ((t₁ + ε) - t₁) = ε := by simp [hε.le]
  have hεL : max (t₁ - t₁) ((t₁ + ε) - t₁) * L < 1 := by
    rw [hrad_right]
    have h1 : ε ≤ 1 / (2 * L) := (min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _))
    calc ε * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
      _ < 1 := by norm_num
  have hεM : max (t₁ - t₁) ((t₁ + ε) - t₁) * M ≤ δ / 2 := by
    rw [hrad_right]
    have h1 : ε ≤ δ / (2 * M) := (min_le_left _ _).trans (min_le_right _ _)
    calc ε * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM.le
      _ = δ / 2 := by field_simp [hM.ne']
  have hR_right : ∀ t ∈ Icc t₁ (t₁ + ε), ∀ s ∈ Icc t₁ (t₁ + ε),
      ∀ v : E, ‖v - x t₁‖ ≤ δ → (t, s, v) ∈ R := by
    intro t ht_mem s hs v hv
    have hε_r₀ : ε ≤ r₀ / 2 := by
      have h1 : ε ≤ r₁ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : r₁ ≤ r₀ := min_le_left _ _
      linarith
    have hδ_r₀ : δ < r₀ := by
      have h2 : r₁ ≤ r₀ := min_le_left _ _
      dsimp [δ]; linarith
    exact hr_tube (t₁, t₁) ⟨rfl, right_mem_Icc.mpr ht⟩ t s
      ((abs_sub_le_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩).trans_lt
        (hε_r₀.trans_lt (half_lt_self hr₀)))
      ((abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans_lt
        (hε_r₀.trans_lt (half_lt_self hr₀)))
      v (hv.trans_lt hδ_r₀)
  have hξ_bd : ∀ t ∈ Icc t₁ (t₁ + ε),
      ‖ξ t - x t₁‖ + max (t₁ - t₁) ((t₁ + ε) - t₁) * M ≤ δ := by
    intro t ht_mem
    have ht_0 : t ∈ Icc t₁ (t₁ + ε₀) :=
      ⟨ht_mem.1, ht_mem.2.trans (by linarith [min_le_left ε₀ (η / 2)])⟩
    have hdist_t : dist t t₁ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_mem.1)]
      have h1 : ε ≤ η / 2 := min_le_right _ _
      linarith [ht_mem.2, half_lt_self hη0]
    have h1 : ‖ξ t - x t₁‖ < δ / 2 := by
      rw [← hξ_t₁, ← dist_eq_norm]
      exact hη_bound t ht_0 hdist_t
    linarith
  obtain ⟨w, hw_cont, hw_bd, hw_eq, _⟩ :=
    volterra_contraction_on_subinterval hφ (by linarith : t₁ ≤ t₁ + ε) hI_right_sub_ab
      (left_mem_Icc.mpr (by linarith)) continuousOn_const
      (hξ_cont.mono (Icc_subset_Icc_right (by linarith [min_le_left ε₀ (η / 2)])))
      hδ hR_right hεL hξ_bd
  let y : ℝ → E := fun t ↦ if t ≤ t₁ then x t else w t
  have hy_t₁ : w t₁ = x t₁ := by
    have h1 := hw_eq t₁ (left_mem_Icc.mpr (by linarith))
    simpa [ξ, hξ_t₁] using h1
  have hy_on_left : EqOn y x (Icc t₀ t₁) := fun t ht_mem ↦ by simp [y, ht_mem.2]
  have hy_on_right : EqOn y w (Icc t₁ (t₁ + ε)) := fun t ht_mem ↦ by
    rcases ht_mem.1.eq_or_lt with rfl | hlt
    · simp [y, hy_t₁]
    · simp [y, hlt.not_ge]
  have hy_cont : ContinuousOn y (Icc t₀ (t₁ + ε)) := by
    have hunion : Icc t₀ t₁ ∪ Icc t₁ (t₁ + ε) = Icc t₀ (t₁ + ε) :=
      Icc_union_Icc_eq_Icc ht (by linarith)
    rw [← hunion]
    exact (hx.congr hy_on_left).union_of_isClosed (hw_cont.congr hy_on_right)
      isClosed_Icc isClosed_Icc
  have hy_R_left : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, y s) ∈ R := fun t ht_m s hs ↦ by
    rw [hy_on_left hs]; exact hxR t ht_m s hs
  have hy_R_right : ∀ t ∈ Icc t₁ (t₁ + ε), ∀ s ∈ Icc t₀ (t₁ + ε), (t, s, y s) ∈ R := by
    intro t ht_m s hs
    rcases le_or_gt s t₁ with hst₁ | ht₁s
    · have hs_left : s ∈ Icc t₀ t₁ := ⟨hs.1, hst₁⟩
      rw [hy_on_left hs_left]
      exact hx_tube t ⟨ht_m.1, ht_m.2.trans (by linarith [min_le_left ε₀ (η / 2)])⟩ s hs_left
    · have hs_right : s ∈ Icc t₁ (t₁ + ε) := ⟨ht₁s.le, hs.2⟩
      rw [hy_on_right hs_right]
      exact hR_right t ht_m s hs_right (w s) (hw_bd s hs_right)
  have hy_eq_right : ∀ t ∈ Icc t₁ (t₁ + ε),
      y t = (x t₀ + ∫ s in t₀..t₁, φ t s (x s)) + ∫ s in t₁..t, φ t s (y s) := by
    intro t ht_m
    rw [hy_on_right ht_m, hw_eq t ht_m]
    refine congrArg (fun z ↦ ξ t + z) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs_right : s ∈ Icc t₁ (t₁ + ε) :=
      uIcc_subset_Icc (left_mem_Icc.mpr (by linarith)) ht_m hs
    rw [hy_on_right hs_right]
  have hy_eq_all : ∀ t ∈ Icc t₀ (t₁ + ε), y t = x t₀ + ∫ s in t₀..t, φ t s (y s) := by
    intro t ht_m
    rcases le_or_gt t t₁ with htt₁ | ht₁t
    · have ht_left : t ∈ Icc t₀ t₁ := ⟨ht_m.1, htt₁⟩
      rw [hy_on_left ht_left, hx_eq t ht_left]
      refine congrArg (fun z ↦ x t₀ + z) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      have hs_left : s ∈ Icc t₀ t₁ := uIcc_subset_Icc (left_mem_Icc.mpr ht) ht_left hs
      rw [hy_on_left hs_left]
    · have ht_right : t ∈ Icc t₁ (t₁ + ε) := ⟨ht₁t.le, ht_m.2⟩
      have h1 : IntervalIntegrable (fun s ↦ φ t s (y s)) volume t₀ t₁ :=
        hφ.intervalIntegrable_comp_of_prod ht hIt₀_sub_ab (hy_cont.mono (Icc_subset_Icc_right
          (by linarith))) (fun t' ht' s hs ↦ hy_R_right t' ht' s ⟨hs.1, hs.2.trans (by linarith)⟩)
          ht_right
      have hle_t₁ε : t₁ ≤ t₁ + ε := by linarith
      have hsub_uIcc : uIcc t₁ t ⊆ uIcc t₁ (t₁ + ε) :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hle_t₁ε]; exact left_mem_Icc.mpr hle_t₁ε)
          (by rwa [uIcc_of_le hle_t₁ε])
      have h2 : IntervalIntegrable (fun s ↦ φ t s (y s)) volume t₁ t :=
        (hφ.intervalIntegrable_comp hle_t₁ε hI_right_sub_ab
          (hy_cont.mono (Icc_subset_Icc_left ht)) (fun t' ht' s hs ↦
            hy_R_right t' ht' s ⟨ht.trans hs.1, hs.2⟩) ht_right).mono_set hsub_uIcc
      have hint_left : ∫ s in t₀..t₁, φ t s (y s) = ∫ s in t₀..t₁, φ t s (x s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs
          rw [hy_on_left hs]
      rw [hy_eq_right t ht_right, ← hint_left, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine ⟨ε, hε, hI_sub_Ioo, y, hy_cont, hy_on_left, hy_R_left, hy_R_right, hy_eq_all,
    hy_eq_right, ?_⟩
  intro ζ hζ_cont hζ_left hζ_R_right hζ_eq t ht_m
  rcases le_or_gt t t₁ with htt₁ | ht₁t
  · have ht_left : t ∈ Icc t₀ t₁ := ⟨ht_m.1, htt₁⟩
    rw [hζ_left ht_left, hy_on_left ht_left]
  · have ht_right : t ∈ Icc t₁ (t₁ + ε) := ⟨ht₁t.le, ht_m.2⟩
    have hζ_forcing : ∀ t' ∈ Icc t₁ (t₁ + ε), ζ t' = ξ t' + ∫ s in t₁..t', φ t' s (ζ s) := by
      intro t' ht'
      have h1 : IntervalIntegrable (fun s ↦ φ t' s (ζ s)) volume t₀ t₁ :=
        hφ.intervalIntegrable_comp_of_prod ht hIt₀_sub_ab (hζ_cont.mono (Icc_subset_Icc_right
          (by linarith))) (fun r hr s hs ↦ by
            rw [hζ_left hs]
            exact hx_tube r ⟨hr.1, hr.2.trans (by linarith [min_le_left ε₀ (η / 2)])⟩ s hs) ht'
      have hle_t₁ε : t₁ ≤ t₁ + ε := by linarith
      have hsub_uIcc : uIcc t₁ t' ⊆ uIcc t₁ (t₁ + ε) :=
        uIcc_subset_uIcc (by rw [uIcc_of_le hle_t₁ε]; exact left_mem_Icc.mpr hle_t₁ε)
          (by rwa [uIcc_of_le hle_t₁ε])
      have h2 : IntervalIntegrable (fun s ↦ φ t' s (ζ s)) volume t₁ t' :=
        (hφ.intervalIntegrable_comp hle_t₁ε hI_right_sub_ab
          (hζ_cont.mono (Icc_subset_Icc_left ht)) hζ_R_right ht').mono_set hsub_uIcc
      have hint_left : ∫ s in t₀..t₁, φ t' s (ζ s) = ∫ s in t₀..t₁, φ t' s (x s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs
          rw [hζ_left hs]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [hζ_eq t' ⟨ht.trans ht'.1, ht'.2⟩, ← hsplit, hint_left]
      dsimp only [ξ]; abel
    have hy_forcing : ∀ t' ∈ Icc t₁ (t₁ + ε), y t' = ξ t' + ∫ s in t₁..t', φ t' s (y s) :=
      hy_eq_right
    exact volterra_eqOn_of_eq_forcing hφ (by linarith) hI_right_sub_ab
      (left_mem_Icc.mpr (by linarith)) (hζ_cont.mono (Icc_subset_Icc_left ht))
      (hy_cont.mono (Icc_subset_Icc_left ht)) hζ_R_right
      (fun r hr s hs ↦ hy_R_right r hr s ⟨ht.trans hs.1, hs.2⟩) hζ_forcing hy_forcing
      (fun _ _ ↦ rfl) ht_right

/-- Specialization of `existsUnique_volterra_extend_right` on `volterraStripS x_ref a b γ`, where
`‖x s - x_ref s‖ < γ` on `[t₀, t₁]` guarantees interiority along `{t₁} × [t₀, t₁]` and keeps
the entire square `[t₀, t₁ + ε] × [t₀, t₁ + ε]` inside `volterraStripS x_ref a b γ`. -/
theorem existsUnique_volterra_extend_right_stripS
    {φ : ℝ → ℝ → E → E} {x_ref : ℝ → E} {a b L M γ t₀ t₁ : ℝ}
    (hx_ref : ContinuousOn x_ref (Ioo a b))
    (hφ : IsVolterraLipschitzOn φ (volterraStripS x_ref a b γ) a b L M)
    (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) (ht : t₀ ≤ t₁) {x : ℝ → E}
    (hx : ContinuousOn x (Icc t₀ t₁))
    (hx_bd : ∀ s ∈ Icc t₀ t₁, ‖x s - x_ref s‖ < γ)
    (hx_eq : ∀ t ∈ Icc t₀ t₁, x t = x t₀ + ∫ s in t₀..t, φ t s (x s)) :
    ∃ ε > 0, Icc t₀ (t₁ + ε) ⊆ Ioo a b ∧
      ∃ y : ℝ → E,
        ContinuousOn y (Icc t₀ (t₁ + ε)) ∧
        EqOn y x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ (t₁ + ε), ∀ s ∈ Icc t₀ (t₁ + ε),
          (t, s, y s) ∈ volterraStripS x_ref a b γ) ∧
        (∀ t ∈ Icc t₀ (t₁ + ε), y t = x t₀ + ∫ s in t₀..t, φ t s (y s)) := by
  have hxR : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, x s) ∈ volterraStripS x_ref a b γ :=
    fun t ht_m s hs ↦ ⟨⟨ht₀.1.le.trans ht_m.1, ht_m.2.trans ht₁.2.le⟩,
      ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁.2.le⟩, (hx_bd s hs).le⟩
  have hxR_end : ∀ s ∈ Icc t₀ t₁, (t₁, s, x s) ∈ interior (volterraStripS x_ref a b γ) := by
    intro s hs
    refine volterraOpenStripS_subset_interior hx_ref ?_
    exact ⟨ht₁, ⟨ht₀.1.trans_le hs.1, hs.2.trans_lt ht₁.2⟩, hx_bd s hs⟩
  obtain ⟨ε, hε, hI_sub, y, hy_cont, hy_left, hy_R_left, hy_R_right, hy_eq, _, _⟩ :=
    existsUnique_volterra_extend_right hφ ht₀ ht₁ ht hx hxR hxR_end hx_eq
  refine ⟨ε, hε, hI_sub, y, hy_cont, hy_left, fun t ht_m s hs ↦ ?_, hy_eq⟩
  rcases le_or_gt t t₁ with htt₁ | ht₁t
  · rcases le_or_gt s t₁ with hst₁ | ht₁s
    · exact hy_R_left t ⟨ht_m.1, htt₁⟩ s ⟨hs.1, hst₁⟩
    · have hs_r := hy_R_right t₁ ⟨le_rfl, by linarith⟩ s hs
      rw [mem_volterraStripS_iff] at hs_r ⊢
      exact ⟨Ioo_subset_Icc_self (hI_sub ht_m), hs_r.2.1, hs_r.2.2⟩
  · exact hy_R_right t ⟨ht₁t.le, ht_m.2⟩ s hs

end LocalContinuation

end Papers.arxiv_2503_07134
