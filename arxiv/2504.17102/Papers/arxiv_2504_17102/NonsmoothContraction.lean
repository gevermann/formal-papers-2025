module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17102.AdmissibleCurves
public import Papers.arxiv_2504_17102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Non-Smooth Riemannian Contraction Metrics (`arXiv:2504.17102`)

Formalizes Riemannian curve length $L_M(\gamma)$, the induced Riemannian distance
$d(x, y) = \inf_{\gamma \in \Gamma_{x,y}} L_M(\gamma)$ over piecewise-regular admissible curves on
open connected subsets $\mathcal{X} \subseteq \mathbb{R}^n$, Euclidean norm comparison bounds, the
metric-space axioms for $d$, and the main Jacobian-free contraction criterion for continuous
discrete-time dynamics from Haoyu Li, Xiangru Zhong, Bin Hu, and Huan Zhang,
*Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems*
(`arXiv:2504.17102v1`, `sections/main_theory.tex`).

## Main declarations

- **Riemannian curve length**: `Papers.arxiv_2504_17102.curveLength`,
  `Papers.arxiv_2504_17102.curveLength_def`, `Papers.arxiv_2504_17102.curveLength_refl`,
  `Papers.arxiv_2504_17102.curveLength_nonneg`, `Papers.arxiv_2504_17102.curveLength_congr_Ioo`,
  `Papers.arxiv_2504_17102.curveLength_eq_sum_pieces`,
  `Papers.arxiv_2504_17102.curveLength_reverseCurve`,
  `Papers.arxiv_2504_17102.curveLength_shiftCurve`,
  `Papers.arxiv_2504_17102.curveLength_concatCurve`,
  `Papers.arxiv_2504_17102.curveLength_lineSegment`.
- **Riemannian distance and metric axioms**: `Papers.arxiv_2504_17102.riemannianDist`,
  `Papers.arxiv_2504_17102.riemannianDist_def`,
  `Papers.arxiv_2504_17102.riemannianDist_le_curveLength`,
  `Papers.arxiv_2504_17102.riemannianDist_nonneg`,
  `Papers.arxiv_2504_17102.riemannianDist_self`,
  `Papers.arxiv_2504_17102.riemannianDist_symm`,
  `Papers.arxiv_2504_17102.riemannianDist_triangle`,
  `Papers.arxiv_2504_17102.sqrt_mul_norm_le_riemannianDist`,
  `Papers.arxiv_2504_17102.riemannianDist_le_sqrt_mul_norm_of_convex`,
  `Papers.arxiv_2504_17102.isMetric_riemannianDist`.
- **Non-smooth local-to-global contraction**:
  `Papers.arxiv_2504_17102.isContractionMetric_riemannianDist`,
  `Papers.arxiv_2504_17102.isContractingOn_of_localMetricContraction`.

## Source correspondence

In `sections/main_theory.tex` (`arXiv:2504.17102v1`):
- Lines 14--16 (Theorem 2, curve length $L(\gamma)$): `Papers.arxiv_2504_17102.curveLength`,
  `Papers.arxiv_2504_17102.curveLength_eq_sum_pieces`,
  `Papers.arxiv_2504_17102.curveLength_reverseCurve`,
  `Papers.arxiv_2504_17102.curveLength_shiftCurve`,
  `Papers.arxiv_2504_17102.curveLength_concatCurve`,
  `Papers.arxiv_2504_17102.curveLength_lineSegment`.
- Line 21 (Theorem 2, Riemannian distance $d(x, y) = \inf_{\gamma \in \Gamma_{x,y}} L(\gamma)$ and
  metric properties; Euclidean comparison in `sections/method.tex`, line 93):
  `Papers.arxiv_2504_17102.riemannianDist`,
  `Papers.arxiv_2504_17102.sqrt_mul_norm_le_riemannianDist`,
  `Papers.arxiv_2504_17102.riemannianDist_le_sqrt_mul_norm_of_convex`,
  `Papers.arxiv_2504_17102.isMetric_riemannianDist`.
- Lines 4--22 and 54--88 (Theorem 2, main non-smooth contraction guarantee):
  `Papers.arxiv_2504_17102.isContractionMetric_riemannianDist`,
  `Papers.arxiv_2504_17102.isContractingOn_of_localMetricContraction`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17102

/-! ### Riemannian curve length -/

section CurveLength

/-- Length `L_M(γ) = ∫ t in a..b, ‖γ'(t)‖_{M(γ(t))}` of a curve `γ` on `[a, b]` under a
matrix-valued Riemannian metric `M`. -/
noncomputable def curveLength {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in a..b, matrixNorm (M (γ t)) (deriv γ t)

/-- Definitional characterization of `Dynamics.curveLength`. -/
theorem curveLength_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveLength M a b γ = ∫ t in a..b, matrixNorm (M (γ t)) (deriv γ t) := rfl

/-- Curve length over a degenerate interval `[a, a]` is zero. -/
@[simp, grind =]
lemma curveLength_refl {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveLength M a a γ = 0 := by
  simp [curveLength_def]

/-- Nonnegativity of `Dynamics.curveLength` when `a ≤ b`. -/
theorem curveLength_nonneg {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hab : a ≤ b) :
    0 ≤ curveLength M a b γ :=
  intervalIntegral.integral_nonneg hab fun t _ ↦ matrixNorm_nonneg (M (γ t)) (deriv γ t)

/-- Two curves agreeing on the open interval `Set.Ioo a b` (`a ≤ b`) have the same
`Dynamics.curveLength` on `[a, b]`. -/
theorem curveLength_congr_Ioo {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hab : a ≤ b) (heq : Set.EqOn γ₁ γ₂ (Set.Ioo a b)) :
    curveLength M a b γ₁ = curveLength M a b γ₂ := by
  rw [curveLength_def, curveLength_def, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hev : γ₁ =ᶠ[nhds t] γ₂ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ heq hs
  rw [heq ht, hev.deriv_eq]

private lemma subinterval_subset_Icc_of_strict {N : ℕ} {a b : ℝ} {t : Fin (N + 1) → ℝ}
    (ht0 : t 0 = a) (htN : t (Fin.last N) = b) (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (i : Fin N) :
    Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
  exact Set.Icc_subset_Icc (ht0 ▸ hmono.monotone (Fin.zero_le _))
    (htN ▸ hmono.monotone (Fin.le_last _))

private lemma intervalIntegrable_fin_partition {N : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    {t : Fin (N + 1) → ℝ} (ht0 : t 0 = a) (htN : t (Fin.last N) = b)
    (hint : ∀ i : Fin N, IntervalIntegrable f MeasureTheory.volume (t i.castSucc) (t i.succ)) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := ht0.symm.trans htN
    subst hab
    exact IntervalIntegrable.refl
  | succ m ih =>
    have hprev := ih (b := t (Fin.last m).castSucc)
      (t := fun k ↦ t k.castSucc) ht0 rfl fun i ↦ by
        simpa only [Fin.castSucc_succ] using hint i.castSucc
    have hlast : IntervalIntegrable f MeasureTheory.volume (t (Fin.last m).castSucc) b := by
      have hl := hint (Fin.last m)
      rwa [Fin.succ_last, htN] at hl
    exact hprev.trans hlast

private lemma sum_integral_fin_partition {N : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    {t : Fin (N + 1) → ℝ} (ht0 : t 0 = a) (htN : t (Fin.last N) = b)
    (hint : ∀ i : Fin N, IntervalIntegrable f MeasureTheory.volume (t i.castSucc) (t i.succ)) :
    ∫ s in a..b, f s = ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, f s := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := ht0.symm.trans htN
    subst hab
    simp
  | succ m ih =>
    have hprev_int : IntervalIntegrable f MeasureTheory.volume a (t (Fin.last m).castSucc) :=
      intervalIntegrable_fin_partition (t := fun k ↦ t k.castSucc) ht0 rfl fun i ↦ by
        simpa only [Fin.castSucc_succ] using hint i.castSucc
    have hlast_int : IntervalIntegrable f MeasureTheory.volume (t (Fin.last m).castSucc) b := by
      have hl := hint (Fin.last m)
      rwa [Fin.succ_last, htN] at hl
    have ih' := ih (b := t (Fin.last m).castSucc)
      (t := fun k ↦ t k.castSucc) ht0 rfl fun i ↦ by
        simpa only [Fin.castSucc_succ] using hint i.castSucc
    simp only [Fin.castSucc_succ] at ih'
    rw [← intervalIntegral.integral_add_adjacent_intervals hprev_int hlast_int, ih',
      Fin.sum_univ_castSucc, Fin.succ_last, htN]

private lemma continuousOn_matrixNorm_derivWithin {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) {u v : ℝ} (huv : u < v)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hmaps : Set.MapsTo γ (Set.Icc u v) 𝒳)
    (hcd : ContDiffOn ℝ 1 γ (Set.Icc u v)) :
    ContinuousOn (fun s ↦ matrixNorm (M (γ s)) (derivWithin γ (Set.Icc u v) s)) (Set.Icc u v) :=
  (continuousOn_matrixNorm_prod hM).comp
    (hcd.continuousOn.prodMk (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl))
    fun _ hs ↦ ⟨hmaps hs, Set.mem_univ _⟩

private lemma intervalIntegrable_piece_of_contDiffOn {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) {u v : ℝ} (huv : u < v)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hmaps : Set.MapsTo γ (Set.Icc u v) 𝒳)
    (hcd : ContDiffOn ℝ 1 γ (Set.Icc u v)) :
    IntervalIntegrable (fun s ↦ matrixNorm (M (γ s)) (deriv γ s)) MeasureTheory.volume u v ∧
      ∫ s in u..v, matrixNorm (M (γ s)) (deriv γ s) =
        ∫ s in u..v, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc u v) s) := by
  have hint_w := (continuousOn_matrixNorm_derivWithin hM huv hmaps hcd).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) huv.le
  have hae : (fun s ↦ matrixNorm (M (γ s)) (derivWithin γ (Set.Icc u v) s)) =ᵐ[
      MeasureTheory.volume.restrict (Set.uIoc u v)]
      (fun s ↦ matrixNorm (M (γ s)) (deriv γ s)) := by
    rw [Set.uIoc_of_le huv.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact ⟨hint_w.congr_ae hae, (intervalIntegral.integral_congr_ae_restrict hae).symm⟩

/-- Decomposition of `Dynamics.curveLength` along any `C¹` partition of an admissible curve. -/
theorem curveLength_eq_sum_pieces {n N : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : Fin (N + 1) → ℝ}
    (hadm : IsAdmissibleCurveOn 𝒳 a b γ) (hM : ContinuousOn M 𝒳)
    (ht0 : t 0 = a) (htN : t (Fin.last N) = b) (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (hcd : ∀ i : Fin N, ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))) :
    curveLength M a b γ =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        matrixNorm (M (γ s)) (derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s) := by
  have hpieces := fun i : Fin N ↦ intervalIntegrable_piece_of_contDiffOn hM (ht i)
    (hadm.mapsTo.mono_left (subinterval_subset_Icc_of_strict ht0 htN ht i)) (hcd i)
  rw [curveLength_def, sum_integral_fin_partition ht0 htN (fun i ↦ (hpieces i).1)]
  exact Finset.sum_congr rfl fun i _ ↦ (hpieces i).2

private lemma intervalIntegrable_of_isAdmissibleCurveOn {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hadm : IsAdmissibleCurveOn 𝒳 a b γ) (hM : ContinuousOn M 𝒳) :
    IntervalIntegrable (fun s ↦ matrixNorm (M (γ s)) (deriv γ s)) MeasureTheory.volume a b := by
  obtain ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩ := isAdmissibleCurveOn_iff.mp hadm
  exact intervalIntegrable_fin_partition ht0 htN fun i ↦
    (intervalIntegrable_piece_of_contDiffOn hM (ht i)
      (hmaps.mono_left (subinterval_subset_Icc_of_strict ht0 htN ht i)) (hpiece i).1).1

/-- Reversing a curve on `[a, b]` preserves `Dynamics.curveLength`. -/
@[simp]
theorem curveLength_reverseCurve {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveLength M a b (reverseCurve a b γ) = curveLength M a b γ := by
  rw [curveLength_def, curveLength_def]
  have hfun : reverseCurve a b γ = fun x ↦ γ (a + b - x) := funext (reverseCurve_def a b γ)
  have hderiv : ∀ t : ℝ, deriv (reverseCurve a b γ) t = -deriv γ (a + b - t) := fun t ↦ by
    rw [hfun]
    exact deriv_comp_const_sub γ (a + b) t
  simp_rw [reverseCurve_apply, hderiv, matrixNorm_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ matrixNorm (M (γ t)) (deriv γ t)) (a + b),
    add_sub_cancel_right, add_sub_cancel_left]

/-- Time-shifting a curve by `c` preserves `Dynamics.curveLength` on `[a - c, b - c]`. -/
@[simp]
theorem curveLength_shiftCurve {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (a b c : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveLength M (a - c) (b - c) (shiftCurve c γ) = curveLength M a b γ := by
  rw [curveLength_def, curveLength_def]
  have hfun : shiftCurve c γ = fun x ↦ γ (x + c) := funext (shiftCurve_def c γ)
  have hderiv : ∀ t : ℝ, deriv (shiftCurve c γ) t = deriv γ (t + c) := fun t ↦ by
    rw [hfun]
    exact deriv_comp_add_const γ c t
  simp_rw [shiftCurve_apply, hderiv]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ matrixNorm (M (γ t)) (deriv γ t)) c,
    sub_add_cancel, sub_add_cancel]

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (heq : Set.EqOn f g (Set.Ioo a b))
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  refine hf.congr_ae ?_
  rw [Set.uIoc_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with s hs
  exact heq hs

/-- Additivity of `Dynamics.curveLength` under concatenation of admissible curves. -/
theorem curveLength_concatCurve {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a b c : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsAdmissibleCurveOn 𝒳 a b γ₁) (h₂ : IsAdmissibleCurveOn 𝒳 b c γ₂)
    (hM : ContinuousOn M 𝒳) :
    curveLength M a c (concatCurve b γ₁ γ₂) =
      curveLength M a b γ₁ + curveLength M b c γ₂ := by
  have heq₁ : Set.EqOn (concatCurve b γ₁ γ₂) γ₁ (Set.Ioo a b) := fun s hs ↦
    concatCurve_of_le γ₁ γ₂ hs.2.le
  have heq₂ : Set.EqOn (concatCurve b γ₁ γ₂) γ₂ (Set.Ioo b c) := fun s hs ↦
    concatCurve_of_lt γ₁ γ₂ hs.1
  have hint₁ : IntervalIntegrable
      (fun s ↦ matrixNorm (M (concatCurve b γ₁ γ₂ s)) (deriv (concatCurve b γ₁ γ₂) s))
      MeasureTheory.volume a b := by
    refine intervalIntegrable_congr_Ioo h₁.le (fun s hs ↦ ?_)
      (intervalIntegrable_of_isAdmissibleCurveOn h₁ hM)
    have hev : concatCurve b γ₁ γ₂ =ᶠ[nhds s] γ₁ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ heq₁ hu
    rw [heq₁ hs, hev.deriv_eq]
  have hint₂ : IntervalIntegrable
      (fun s ↦ matrixNorm (M (concatCurve b γ₁ γ₂ s)) (deriv (concatCurve b γ₁ γ₂) s))
      MeasureTheory.volume b c := by
    refine intervalIntegrable_congr_Ioo h₂.le (fun s hs ↦ ?_)
      (intervalIntegrable_of_isAdmissibleCurveOn h₂ hM)
    have hev : concatCurve b γ₁ γ₂ =ᶠ[nhds s] γ₂ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ heq₂ hu
    rw [heq₂ hs, hev.deriv_eq]
  calc
    curveLength M a c (concatCurve b γ₁ γ₂)
      = curveLength M a b (concatCurve b γ₁ γ₂) +
          curveLength M b c (concatCurve b γ₁ γ₂) := by
        simp only [curveLength_def]
        exact (intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm
    _ = curveLength M a b γ₁ + curveLength M b c γ₂ := by
        rw [curveLength_congr_Ioo h₁.le heq₁, curveLength_congr_Ioo h₂.le heq₂]

/-- Curve length of `Dynamics.lineSegment x y` on `[0, 1]`. -/
theorem curveLength_lineSegment {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    curveLength M 0 1 (lineSegment x y) =
      ∫ s in (0 : ℝ)..1, matrixNorm (M (lineSegment x y s)) (y - x) := by
  simp [curveLength_def, deriv_lineSegment]

end CurveLength

/-! ### Riemannian distance and metric properties -/

section RiemannianDist

/-- Riemannian distance `d(x, y) = inf_{γ ∈ Γ_{x,y}} L_M(γ)` on `𝒳` induced by `M`. -/
noncomputable def riemannianDist {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x y : 𝒳) : ℝ :=
  sInf ((fun c : AdmissibleCurveBetween 𝒳 x.1 y.1 ↦
    curveLength M c.startTime c.endTime c.curve) '' Set.univ)

/-- Definitional characterization of `Dynamics.riemannianDist`. -/
theorem riemannianDist_def {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x y : 𝒳) :
    riemannianDist 𝒳 M x y =
      sInf ((fun c : AdmissibleCurveBetween 𝒳 x.1 y.1 ↦
        curveLength M c.startTime c.endTime c.curve) '' Set.univ) := rfl

private lemma bddBelow_curveLength_image {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    BddBelow ((fun c : AdmissibleCurveBetween 𝒳 x y ↦
      curveLength M c.startTime c.endTime c.curve) '' Set.univ) :=
  ⟨0, by rintro _ ⟨c, _, rfl⟩; exact curveLength_nonneg c.is_admissible.le⟩

/-- `Dynamics.riemannianDist 𝒳 M x y` is bounded above by the length of any admissible curve
between `x` and `y`. -/
theorem riemannianDist_le_curveLength {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x y : 𝒳} (c : AdmissibleCurveBetween 𝒳 x.1 y.1) :
    riemannianDist 𝒳 M x y ≤ curveLength M c.startTime c.endTime c.curve :=
  csInf_le (bddBelow_curveLength_image 𝒳 M x.1 y.1) ⟨c, Set.mem_univ c, rfl⟩

/-- Nonnegativity of `Dynamics.riemannianDist` on an open preconnected set `𝒳`. -/
theorem riemannianDist_nonneg {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (x y : 𝒳) :
    0 ≤ riemannianDist 𝒳 M x y := by
  obtain ⟨c₀⟩ := nonempty_admissibleCurveBetween hopen hconn x.2 y.2
  refine le_csInf ⟨_, ⟨c₀, Set.mem_univ c₀, rfl⟩⟩ ?_
  rintro _ ⟨c, _, rfl⟩
  exact curveLength_nonneg c.is_admissible.le

/-- Zero self-distance `riemannianDist 𝒳 M x x = 0`. -/
@[simp, grind =]
theorem riemannianDist_self {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x : 𝒳) :
    riemannianDist 𝒳 M x x = 0 := by
  have hle : riemannianDist 𝒳 M x x ≤ 0 := by
    have h := riemannianDist_le_curveLength (M := M) (AdmissibleCurveBetween.refl x.2)
    have h0 : curveLength M (AdmissibleCurveBetween.refl x.2).startTime
        (AdmissibleCurveBetween.refl x.2).endTime (AdmissibleCurveBetween.refl x.2).curve = 0 :=
      curveLength_refl M 0 (fun _ ↦ x.1)
    linarith
  refine le_antisymm hle (le_csInf ⟨_, ⟨AdmissibleCurveBetween.refl x.2, Set.mem_univ _, rfl⟩⟩ ?_)
  rintro _ ⟨c, _, rfl⟩
  exact curveLength_nonneg c.is_admissible.le

/-- Symmetry of `Dynamics.riemannianDist`. -/
theorem riemannianDist_symm {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x y : 𝒳) :
    riemannianDist 𝒳 M x y = riemannianDist 𝒳 M y x := by
  rw [riemannianDist_def, riemannianDist_def]
  congr 1
  ext L
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c.reverse, Set.mem_univ _,
      (curveLength_reverseCurve M c.startTime c.endTime c.curve).trans h⟩,
    fun ⟨c, _, h⟩ ↦ ⟨c.reverse, Set.mem_univ _,
      (curveLength_reverseCurve M c.startTime c.endTime c.curve).trans h⟩⟩

private lemma curveLength_admissibleCurveBetween_concat {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) {x y z : EuclideanSpace ℝ (Fin n)}
    (c₁ : AdmissibleCurveBetween 𝒳 x y) (c₂ : AdmissibleCurveBetween 𝒳 y z) :
    curveLength M (c₁.concat c₂).startTime (c₁.concat c₂).endTime (c₁.concat c₂).curve =
      curveLength M c₁.startTime c₁.endTime c₁.curve +
        curveLength M c₂.startTime c₂.endTime c₂.curve := by
  have h0 : 0 ≤ c₂.startTime - (c₂.startTime - c₁.endTime) := by
    linarith [c₁.is_admissible.nonneg_left, c₁.is_admissible.le]
  have hshift : IsAdmissibleCurveOn 𝒳 c₁.endTime (c₁.endTime + (c₂.endTime - c₂.startTime))
      (shiftCurve (c₂.startTime - c₁.endTime) c₂.curve) := by
    simpa only [sub_sub_cancel, show c₂.endTime - (c₂.startTime - c₁.endTime) =
      c₁.endTime + (c₂.endTime - c₂.startTime) by ring] using
      c₂.is_admissible.shift (c := c₂.startTime - c₁.endTime) h0
  have hcat : curveLength M (c₁.concat c₂).startTime (c₁.concat c₂).endTime (c₁.concat c₂).curve =
      curveLength M c₁.startTime c₁.endTime c₁.curve +
        curveLength M c₁.endTime (c₁.endTime + (c₂.endTime - c₂.startTime))
          (shiftCurve (c₂.startTime - c₁.endTime) c₂.curve) :=
    curveLength_concatCurve c₁.is_admissible hshift hM
  have hsh_len : curveLength M c₁.endTime (c₁.endTime + (c₂.endTime - c₂.startTime))
      (shiftCurve (c₂.startTime - c₁.endTime) c₂.curve) =
        curveLength M c₂.startTime c₂.endTime c₂.curve := by
    simpa only [sub_sub_cancel, show c₂.endTime - (c₂.startTime - c₁.endTime) =
      c₁.endTime + (c₂.endTime - c₂.startTime) by ring] using
      curveLength_shiftCurve M c₂.startTime c₂.endTime (c₂.startTime - c₁.endTime) c₂.curve
  rw [hcat, hsh_len]

/-- Triangle inequality for `Dynamics.riemannianDist` on an open preconnected set `𝒳`. -/
theorem riemannianDist_triangle {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) (x y z : 𝒳) :
    riemannianDist 𝒳 M x z ≤ riemannianDist 𝒳 M x y + riemannianDist 𝒳 M y z := by
  obtain ⟨cxy₀⟩ := nonempty_admissibleCurveBetween hopen hconn x.2 y.2
  obtain ⟨cyz₀⟩ := nonempty_admissibleCurveBetween hopen hconn y.2 z.2
  have hstep₁ : ∀ c₁ : AdmissibleCurveBetween 𝒳 x.1 y.1,
      riemannianDist 𝒳 M x z - curveLength M c₁.startTime c₁.endTime c₁.curve ≤
        riemannianDist 𝒳 M y z := by
    intro c₁
    refine le_csInf ⟨_, ⟨cyz₀, Set.mem_univ cyz₀, rfl⟩⟩ ?_
    rintro _ ⟨c₂, _, rfl⟩
    have hle := riemannianDist_le_curveLength (M := M) (x := x) (y := z) (c₁.concat c₂)
    rw [curveLength_admissibleCurveBetween_concat hM c₁ c₂] at hle
    linarith
  have hstep₂ : riemannianDist 𝒳 M x z - riemannianDist 𝒳 M y z ≤ riemannianDist 𝒳 M x y := by
    refine le_csInf ⟨_, ⟨cxy₀, Set.mem_univ cxy₀, rfl⟩⟩ ?_
    rintro _ ⟨c₁, _, rfl⟩
    linarith [hstep₁ c₁]
  linarith

private lemma norm_sub_le_sum_fin {n N : ℕ}
    (v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ‖v (Fin.last N) - v 0‖ ≤ ∑ i : Fin N, ‖v i.succ - v i.castSucc‖ := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (v (Fin.last (m + 1))) (v (Fin.last m).castSucc) (v 0)
    have ih' := ih (fun k ↦ v k.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih'
    linarith

/-- Uniform Loewner lower bound `μ I ⪯ M z` (`0 ≤ μ`) implies the Euclidean lower bound
`√μ * ‖x - y‖ ≤ riemannianDist 𝒳 M x y` on any open preconnected set `𝒳`. -/
theorem sqrt_mul_norm_le_riemannianDist {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 ≤ μ) (hlb : ∀ z ∈ 𝒳, (M z - μ • 1).PosSemidef) (x y : 𝒳) :
    √μ * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ riemannianDist 𝒳 M x y := by
  obtain ⟨c₀⟩ := nonempty_admissibleCurveBetween hopen hconn x.2 y.2
  refine le_csInf ⟨_, ⟨c₀, Set.mem_univ c₀, rfl⟩⟩ ?_
  rintro _ ⟨c, _, rfl⟩
  dsimp only
  obtain ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩ := isAdmissibleCurveOn_iff.mp c.is_admissible
  rw [curveLength_eq_sum_pieces c.is_admissible hM ht0 htN ht (fun i ↦ (hpiece i).1)]
  have hpiece_lb : ∀ i : Fin N,
      √μ * ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖ ≤
        ∫ s in t i.castSucc..t i.succ,
          matrixNorm (M (c.curve s))
            (derivWithin c.curve (Set.Icc (t i.castSucc) (t i.succ)) s) := by
    intro i
    let Ii := Set.Icc (t i.castSucc) (t i.succ)
    have hsub : Ii ⊆ Set.Icc c.startTime c.endTime :=
      subinterval_subset_Icc_of_strict ht0 htN ht i
    have hd_cont : ContinuousOn (derivWithin c.curve Ii) Ii :=
      (hpiece i).1.continuousOn_derivWithin (uniqueDiffOn_Icc (ht i)) le_rfl
    have hftc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hpiece i).1 (ht i).le
    have hnorm_le : ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖ ≤
        ∫ s in t i.castSucc..t i.succ, ‖derivWithin c.curve Ii s‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm (ht i).le
    have hlhs_int : IntervalIntegrable (fun s ↦ √μ * ‖derivWithin c.curve Ii s‖)
        MeasureTheory.volume (t i.castSucc) (t i.succ) :=
      (continuousOn_const.mul hd_cont.norm).intervalIntegrable_of_Icc (ht i).le
    have hrhs_int : IntervalIntegrable
        (fun s ↦ matrixNorm (M (c.curve s)) (derivWithin c.curve Ii s))
        MeasureTheory.volume (t i.castSucc) (t i.succ) :=
      (continuousOn_matrixNorm_derivWithin hM (ht i) (hmaps.mono_left hsub)
        (hpiece i).1).intervalIntegrable_of_Icc (ht i).le
    calc
      √μ * ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖
        ≤ √μ * ∫ s in t i.castSucc..t i.succ, ‖derivWithin c.curve Ii s‖ :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg μ)
      _ = ∫ s in t i.castSucc..t i.succ, √μ * ‖derivWithin c.curve Ii s‖ :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in t i.castSucc..t i.succ,
            matrixNorm (M (c.curve s)) (derivWithin c.curve Ii s) :=
          intervalIntegral.integral_mono_on (ht i).le hlhs_int hrhs_int fun s hs ↦
            sqrt_mul_norm_le_matrixNorm hμ (hlb (c.curve s) (hmaps (hsub hs))) _
  have htel : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤
      ∑ i : Fin N, ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖ := by
    have h := norm_sub_le_sum_fin (fun k ↦ c.curve (t k))
    rw [ht0, htN, c.map_startTime, c.map_endTime, norm_sub_rev] at h
    exact h
  calc
    √μ * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖
      ≤ √μ * ∑ i : Fin N, ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖ :=
        mul_le_mul_of_nonneg_left htel (Real.sqrt_nonneg μ)
    _ = ∑ i : Fin N, √μ * ‖c.curve (t i.succ) - c.curve (t i.castSucc)‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          matrixNorm (M (c.curve s))
            (derivWithin c.curve (Set.Icc (t i.castSucc) (t i.succ)) s) :=
        Finset.sum_le_sum fun i _ ↦ hpiece_lb i

/-- Uniform Loewner upper bound `M z ⪯ η I` on a convex set `𝒳` implies the Euclidean upper bound
`riemannianDist 𝒳 M x y ≤ √η * ‖x - y‖`. -/
theorem riemannianDist_le_sqrt_mul_norm_of_convex {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {η : ℝ} (hub : ∀ z ∈ 𝒳, (η • 1 - M z).PosSemidef) (x y : 𝒳) :
    riemannianDist 𝒳 M x y ≤ √η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by
  by_cases hxy : (x : EuclideanSpace ℝ (Fin n)) = y
  · have hxy' : x = y := Subtype.ext hxy
    subst hxy'
    simp
  · have hmaps : Set.MapsTo (lineSegment x.1 y.1) (Set.Icc 0 1) 𝒳 := by
      intro s hs
      rw [lineSegment_def]
      exact hconv x.2 y.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hadm : IsAdmissibleCurveOn 𝒳 0 1 (lineSegment x.1 y.1) :=
      isAdmissibleCurveOn_lineSegment hxy hmaps
    let seg : AdmissibleCurveBetween 𝒳 x.1 y.1 :=
      ⟨0, 1, lineSegment x.1 y.1, hadm, lineSegment_zero x.1 y.1, lineSegment_one x.1 y.1⟩
    have hcont : ContinuousOn
        (fun s ↦ matrixNorm (M (lineSegment x.1 y.1 s)) (y.1 - x.1)) (Set.Icc 0 1) :=
      (continuousOn_matrixNorm_prod hM).comp (hadm.continuousOn.prodMk continuousOn_const)
        fun s hs ↦ ⟨hmaps hs, Set.mem_univ _⟩
    calc
      riemannianDist 𝒳 M x y
        ≤ curveLength M 0 1 (lineSegment x.1 y.1) := riemannianDist_le_curveLength seg
      _ = ∫ s in (0 : ℝ)..1, matrixNorm (M (lineSegment x.1 y.1 s)) (y.1 - x.1) :=
          curveLength_lineSegment M x.1 y.1
      _ ≤ ∫ _ in (0 : ℝ)..1, √η * ‖y.1 - x.1‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
            fun s hs ↦ matrixNorm_le_sqrt_mul_norm (hub _ (hmaps hs)) (y.1 - x.1)
      _ = √η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by
          simp [norm_sub_rev]

/-- Under openness, preconnectedness, continuity of `M`, and uniform positive definiteness
`μ I ⪯ M z` (`0 < μ`), `Dynamics.riemannianDist 𝒳 M` satisfies the metric axioms `IsMetric`. -/
theorem isMetric_riemannianDist {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ z ∈ 𝒳, (M z - μ • 1).PosSemidef) :
    IsMetric (riemannianDist 𝒳 M) := by
  refine isMetric_iff.mpr ⟨riemannianDist_self 𝒳 M, riemannianDist_symm 𝒳 M,
    riemannianDist_triangle hopen hconn hM, fun x y h0 ↦ ?_⟩
  have hle := sqrt_mul_norm_le_riemannianDist hopen hconn hM hμ.le hlb x y
  rw [h0] at hle
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hnorm_zero : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hsqrt) (norm_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero))

end RiemannianDist

/-! ### Main non-smooth contraction theorem -/

section NonsmoothContraction

private lemma riemannianDist_fin_triangle {n N : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) (p : Fin (N + 1) → 𝒳) :
    riemannianDist 𝒳 M (p 0) (p (Fin.last N)) ≤
      ∑ i : Fin N, riemannianDist 𝒳 M (p i.castSucc) (p i.succ) := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    have htri := riemannianDist_triangle hopen hconn hM
      (p 0) (p (Fin.last m).castSucc) (p (Fin.last (m + 1)))
    have ih' := ih (fun k ↦ p k.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih'
    linarith

private lemma norm_lineSegment_sub_left {n : ℕ}
    (p q : EuclideanSpace ℝ (Fin n)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖lineSegment p q θ - p‖ ≤ ‖q - p‖ := by
  have heq : lineSegment p q θ - p = θ • (q - p) := by
    rw [lineSegment_def]
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

private lemma exists_uniform_subdivision {n : ℕ}
    {a b : ℝ} (hab : a < b)
    {γ fγ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContinuousOn γ (Set.Icc a b)) (hfγ : ContinuousOn fγ (Set.Icc a b))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
      τ 0 = a ∧ τ (Fin.last m) = b ∧ (∀ r : Fin m, τ r.castSucc < τ r.succ) ∧
      (∀ r : Fin m, ∀ s ∈ Set.Icc (τ r.castSucc) (τ r.succ),
        ‖γ s - γ (τ r.castSucc)‖ ≤ r₁) ∧
      (∀ r : Fin m, ‖fγ (τ r.succ) - fγ (τ r.castSucc)‖ ≤ r₂) := by
  obtain ⟨η₁, hη₁, hγ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hγ) r₁ hr₁
  obtain ⟨η₂, hη₂, hfγ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hfγ) r₂ hr₂
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (div_pos (lt_min hη₁ hη₂) hba)
  let m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hstep_lt : (b - a) / m < min η₁ η₂ := by
    have hm_eq : (m : ℝ) = (m₀ : ℝ) + 1 := Nat.cast_add_one m₀
    rw [← hm_eq, div_lt_div_iff₀ hm_pos hba] at hm₀
    rw [div_lt_iff₀ hm_pos]
    linarith
  let τ : Fin (m + 1) → ℝ := fun k ↦ a + ((k : ℝ) / (m : ℝ)) * (b - a)
  have hτ0 : τ 0 = a := by simp [τ]
  have hτm : τ (Fin.last m) = b := by simp [τ, Fin.last]
  have hτ_diff : ∀ r : Fin m, τ r.succ - τ r.castSucc = (b - a) / m := fun r ↦ by
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hm_pos.ne']
    ring
  have hτ_lt : ∀ r : Fin m, τ r.castSucc < τ r.succ := fun r ↦ by
    linarith [hτ_diff r, div_pos hba hm_pos]
  refine ⟨m, τ, hτ0, hτm, hτ_lt, fun r s hs ↦ ?_, fun r ↦ ?_⟩
  · have hsub := subinterval_subset_Icc_of_strict hτ0 hτm hτ_lt r
    have hdist : dist s (τ r.castSucc) < η₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, hτ_diff r, hstep_lt.trans_le (min_le_left η₁ η₂)]
    rw [← dist_eq_norm]
    exact (hγ_uc s (hsub hs) (τ r.castSucc)
      (hsub (Set.left_mem_Icc.mpr (hτ_lt r).le)) hdist).le
  · have hsub := subinterval_subset_Icc_of_strict hτ0 hτm hτ_lt r
    have hdist : dist (τ r.succ) (τ r.castSucc) < η₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_lt r).le), hτ_diff r]
      exact hstep_lt.trans_le (min_le_right η₁ η₂)
    rw [← dist_eq_norm]
    exact (hfγ_uc (τ r.succ) (hsub (Set.right_mem_Icc.mpr (hτ_lt r).le))
      (τ r.castSucc) (hsub (Set.left_mem_Icc.mpr (hτ_lt r).le)) hdist).le

private lemma contDiffOn_and_derivWithin_shifted_segment {n : ℕ}
    (p q : EuclideanSpace ℝ (Fin n)) (j : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (heq : ∀ s ∈ Set.Icc j (j + 1), γ s = lineSegment p q (s - j)) :
    ContDiffOn ℝ 1 γ (Set.Icc j (j + 1)) ∧
      ∀ s ∈ Set.Icc j (j + 1), derivWithin γ (Set.Icc j (j + 1)) s = q - p := by
  have hlt : j < j + 1 := lt_add_one j
  have haff_eq : ∀ s : ℝ, lineSegment p q (s - j) = p + (s - j) • (q - p) := fun s ↦ by
    rw [lineSegment_def]
    module
  have hcd_aff : ContDiff ℝ 1 (fun s : ℝ ↦ lineSegment p q (s - j)) := by
    simp_rw [haff_eq]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  refine ⟨hcd_aff.contDiffOn.congr heq, fun s hs ↦ ?_⟩
  rw [derivWithin_congr heq (heq s hs)]
  have hda : HasDerivAt (fun u : ℝ ↦ p + (u - j) • (q - p)) ((1 : ℝ) • (q - p)) s :=
    (((hasDerivAt_id s).sub_const j).smul_const (q - p)).const_add p
  simp_rw [← haff_eq, one_smul] at hda
  exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt s hs)

private lemma sub_eq_integral_ambient_derivWithin {n : ℕ}
    {a b u v : ℝ} (huv : u < v)
    (hsub : Set.Icc u v ⊆ Set.Icc a b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcd : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    γ v - γ u = ∫ s in u..v, derivWithin γ (Set.Icc a b) s := by
  rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hcd.mono hsub) huv.le,
    intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_ab : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (hsub ⟨le_rfl, huv.le⟩).1 hs.1,
     lt_of_lt_of_le hs.2 (hsub ⟨huv.le, le_rfl⟩).2⟩
  have h1 := derivWithin_of_mem_nhds (f := γ) (Icc_mem_nhds hs.1 hs.2)
  have h2 := derivWithin_of_mem_nhds (f := γ) (Icc_mem_nhds hs_ab.1 hs_ab.2)
  exact h1.trans h2.symm

private lemma matrixNorm_step_le_mul_sub_integral {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hMc : ContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {κ δM : ℝ} (hδM_spec : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖x - y‖ ≤ δM →
      ∀ v : EuclideanSpace ℝ (Fin n), matrixNorm (M y) v ≤ κ * matrixNorm (M x) v)
    {a b u v : ℝ} (hab : a < b) (huv : u < v) (hsub : Set.Icc u v ⊆ Set.Icc a b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hmaps : Set.MapsTo γ (Set.Icc a b) 𝒳)
    (hcd : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hstep : ∀ s ∈ Set.Icc u v, ‖γ s - γ u‖ ≤ δM) :
    matrixNorm (M (γ u)) (γ u - γ v) ≤
      κ * ∫ s in u..v, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin γ (Set.Icc a b)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hMg_cont := continuousOn_matrixNorm_derivWithin hMc hab hmaps hcd
  have hu_mem : u ∈ Set.Icc a b := hsub (Set.left_mem_Icc.mpr huv.le)
  have hpsd_u := (posDef_of_pos_of_posSemidef_sub hμ (hlb _ (hmaps hu_mem))).posSemidef
  have hftc := sub_eq_integral_ambient_derivWithin huv hsub hcd
  have hmink := matrixNorm_intervalIntegral_le hpsd_u huv.le (hg_cont.mono hsub)
  have hMu_cont : ContinuousOn (fun s ↦ matrixNorm (M (γ u)) (g s)) (Set.Icc u v) :=
    (continuousOn_matrixNorm_prod hMc).comp (continuousOn_const.prodMk (hg_cont.mono hsub))
      fun _ _ ↦ ⟨hmaps hu_mem, Set.mem_univ _⟩
  have hκMg_cont : ContinuousOn (fun s ↦ κ * matrixNorm (M (γ s)) (g s)) (Set.Icc u v) :=
    continuousOn_const.mul (hMg_cont.mono hsub)
  calc
    matrixNorm (M (γ u)) (γ u - γ v)
      = matrixNorm (M (γ u)) (γ v - γ u) := by rw [← neg_sub (γ v), matrixNorm_neg]
    _ = matrixNorm (M (γ u)) (∫ s in u..v, g s) := by rw [hftc]
    _ ≤ ∫ s in u..v, matrixNorm (M (γ u)) (g s) := hmink
    _ ≤ ∫ s in u..v, κ * matrixNorm (M (γ s)) (g s) :=
        intervalIntegral.integral_mono_on huv.le (hMu_cont.intervalIntegrable_of_Icc huv.le)
          (hκMg_cont.intervalIntegrable_of_Icc huv.le) fun s hs ↦
            hδM_spec (γ s) (hmaps (hsub hs)) (γ u) (hmaps hu_mem) (hstep s hs) (g s)
    _ = κ * ∫ s in u..v, matrixNorm (M (γ s)) (g s) := intervalIntegral.integral_const_mul _ _

private lemma sum_comp_orderEmbedding_le_sum {K m : ℕ}
    (idx : Fin K ↪o Fin m) (term : Fin m → ℝ) (hnonneg : ∀ r : Fin m, 0 ≤ term r) :
    ∑ j : Fin K, term (idx j) ≤ ∑ r : Fin m, term r := by
  have heq : (Finset.univ.map idx.toEmbedding).sum term = ∑ j : Fin K, term (idx j) := by
    simp [Finset.sum_map]
  rw [← heq]
  exact Finset.sum_le_univ_sum_of_nonneg hnonneg

private lemma shifted_segment_integral_le {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hMc : ContinuousOn M 𝒳)
    {κ δM : ℝ} (hδM_spec : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖x - y‖ ≤ δM →
      ∀ v : EuclideanSpace ℝ (Fin n), matrixNorm (M y) v ≤ κ * matrixNorm (M x) v)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ 𝒳)
    (hseg_maps : Set.MapsTo (lineSegment p q) (Set.Icc 0 1) 𝒳) (hpq : ‖q - p‖ ≤ δM)
    {j : ℝ} {γout : ℝ → EuclideanSpace ℝ (Fin n)}
    (heq : ∀ s ∈ Set.Icc j (j + 1), γout s = lineSegment p q (s - j)) :
    ∫ s in j..(j + 1), matrixNorm (M (γout s)) (derivWithin γout (Set.Icc j (j + 1)) s) ≤
      κ * matrixNorm (M p) (p - q) := by
  have hlt : j < j + 1 := lt_add_one j
  have hcd := contDiffOn_and_derivWithin_shifted_segment p q j heq
  have hmaps_j : Set.MapsTo γout (Set.Icc j (j + 1)) 𝒳 := fun s hs ↦ by
    rw [heq s hs]; exact hseg_maps ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont := continuousOn_matrixNorm_derivWithin hMc hlt hmaps_j hcd.1
  have hpt : ∀ s ∈ Set.Icc j (j + 1),
      matrixNorm (M (γout s)) (derivWithin γout (Set.Icc j (j + 1)) s) ≤
        κ * matrixNorm (M p) (p - q) := by
    intro s hs
    have hθ : s - j ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [heq s hs, hcd.2 s hs]
    have hdist_M : ‖p - lineSegment p q (s - j)‖ ≤ δM := by
      rw [norm_sub_rev]; exact (norm_lineSegment_sub_left p q hθ).trans hpq
    have hcmp := hδM_spec p hp (lineSegment p q (s - j)) (hseg_maps hθ) hdist_M (q - p)
    have hsym : matrixNorm (M p) (q - p) = matrixNorm (M p) (p - q) := by
      rw [← neg_sub p q, matrixNorm_neg]
    rwa [hsym] at hcmp
  have hint_le := intervalIntegral.integral_mono_on hlt.le
    (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlt.le)
    intervalIntegrable_const hpt
  have hlen1 : j + 1 - j = 1 := by ring
  rwa [intervalIntegral.integral_const, hlen1, one_smul] at hint_le

private lemma sum_steps_le_mul_piece_integral {n m : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hMc : ContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {κ ρ δM : ℝ} (hκ₀ : 0 < κ) (hρ₀ : 0 < ρ)
    (hδM_spec : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖x - y‖ ≤ δM →
      ∀ v : EuclideanSpace ℝ (Fin n), matrixNorm (M y) v ≤ κ * matrixNorm (M x) v)
    {a b : ℝ} (hab : a < b) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmaps : Set.MapsTo γ (Set.Icc a b) 𝒳) (hcd : ContDiffOn ℝ 1 γ (Set.Icc a b))
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = a) (hτm : τ (Fin.last m) = b)
    (hτ_lt : ∀ r : Fin m, τ r.castSucc < τ r.succ)
    (hstep : ∀ r : Fin m, ∀ s ∈ Set.Icc (τ r.castSucc) (τ r.succ), ‖γ s - γ (τ r.castSucc)‖ ≤ δM) :
    ∑ r : Fin m, κ * ρ * matrixNorm (M (γ (τ r.castSucc))) (γ (τ r.castSucc) - γ (τ r.succ)) ≤
      κ ^ 2 * ρ * ∫ s in a..b, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := by
  have hMg_cont := continuousOn_matrixNorm_derivWithin hMc hab hmaps hcd
  have hstep_r : ∀ r : Fin m,
      matrixNorm (M (γ (τ r.castSucc))) (γ (τ r.castSucc) - γ (τ r.succ)) ≤
        κ * ∫ s in τ r.castSucc..τ r.succ,
          matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := fun r ↦
    matrixNorm_step_le_mul_sub_integral hMc hμ hlb hδM_spec hab (hτ_lt r)
      (subinterval_subset_Icc_of_strict hτ0 hτm hτ_lt r) hmaps hcd (hstep r)
  have hMg_part :
      ∑ r : Fin m, ∫ s in τ r.castSucc..τ r.succ,
          matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) =
        ∫ s in a..b, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) :=
    (sum_integral_fin_partition hτ0 hτm fun r ↦
      (hMg_cont.mono (subinterval_subset_Icc_of_strict hτ0 hτm hτ_lt r)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) (hτ_lt r).le).symm
  calc
    ∑ r : Fin m, κ * ρ * matrixNorm (M (γ (τ r.castSucc))) (γ (τ r.castSucc) - γ (τ r.succ))
      ≤ ∑ r : Fin m, κ * ρ * (κ * ∫ s in τ r.castSucc..τ r.succ,
          matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s)) :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hstep_r r) (mul_nonneg hκ₀.le hρ₀.le)
    _ = κ ^ 2 * ρ * ∑ r : Fin m, ∫ s in τ r.castSucc..τ r.succ,
          matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = κ ^ 2 * ρ * ∫ s in a..b, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := by
        rw [hMg_part]

private lemma riemannianDist_vertex_chain_le {n m : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hMc : ContinuousOn M 𝒳)
    {κ δM : ℝ} (hκ₀ : 0 ≤ κ)
    (hδM_spec : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖x - y‖ ≤ δM →
      ∀ v : EuclideanSpace ℝ (Fin n), matrixNorm (M y) v ≤ κ * matrixNorm (M x) v)
    (yv : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (hyv : ∀ k : Fin (m + 1), yv k ∈ 𝒳)
    (hseg_maps : ∀ r : Fin m, Set.MapsTo (lineSegment (yv r.castSucc) (yv r.succ)) (Set.Icc 0 1) 𝒳)
    (hseg_dist : ∀ r : Fin m, ‖yv r.succ - yv r.castSucc‖ ≤ δM) :
    riemannianDist 𝒳 M ⟨yv 0, hyv 0⟩ ⟨yv (Fin.last m), hyv (Fin.last m)⟩ ≤
      ∑ r : Fin m, κ * matrixNorm (M (yv r.castSucc)) (yv r.castSucc - yv r.succ) := by
  obtain ⟨K, idx, γout, hadm_out, hstart_out, hend_out, _, hseg_out⟩ :=
    exists_admissible_of_vertex_chain yv (hyv 0) hseg_maps
  let cout : AdmissibleCurveBetween 𝒳 (yv 0) (yv (Fin.last m)) :=
    ⟨0, K, γout, hadm_out, hstart_out, hend_out⟩
  let tout : Fin (K + 1) → ℝ := fun k ↦ (k.val : ℝ)
  have htout0 : tout 0 = 0 := by simp [tout]
  have htoutK : tout (Fin.last K) = K := by simp [tout]
  have htout_lt : ∀ j : Fin K, tout j.castSucc < tout j.succ := fun j ↦ by
    change (j.castSucc.val : ℝ) < (j.succ.val : ℝ); exact_mod_cast Nat.lt_succ_self j.val
  have hsucc_eq : ∀ j : Fin K, tout j.succ = (j.val : ℝ) + 1 := fun j ↦ by simp [tout, Fin.val_succ]
  have hcast_eq : ∀ j : Fin K, tout j.castSucc = (j.val : ℝ) := fun _ ↦ rfl
  have hout_cd : ∀ j : Fin K, ContDiffOn ℝ 1 γout (Set.Icc (tout j.castSucc) (tout j.succ)) :=
    fun j ↦ by
      rw [hcast_eq j, hsucc_eq j]
      exact (contDiffOn_and_derivWithin_shifted_segment
        (yv (idx j).castSucc) (yv (idx j).succ) (j.val : ℝ) (hseg_out j)).1
  have hpiece_out : ∀ j : Fin K,
      ∫ s in tout j.castSucc..tout j.succ,
          matrixNorm (M (γout s)) (derivWithin γout (Set.Icc (tout j.castSucc) (tout j.succ)) s) ≤
        κ * matrixNorm (M (yv (idx j).castSucc)) (yv (idx j).castSucc - yv (idx j).succ) := by
    intro j; rw [hcast_eq j, hsucc_eq j]
    exact shifted_segment_integral_le hMc hδM_spec (hyv (idx j).castSucc)
      (hseg_maps (idx j)) (hseg_dist (idx j)) (hseg_out j)
  have hle1 := riemannianDist_le_curveLength (M := M) (x := ⟨yv 0, hyv 0⟩)
    (y := ⟨yv (Fin.last m), hyv (Fin.last m)⟩) cout
  change riemannianDist 𝒳 M ⟨yv 0, hyv 0⟩ ⟨yv (Fin.last m), hyv (Fin.last m)⟩ ≤
    curveLength M 0 K γout at hle1
  rw [curveLength_eq_sum_pieces (t := tout) hadm_out hMc htout0 htoutK htout_lt hout_cd] at hle1
  exact hle1.trans ((Finset.sum_le_sum fun j _ ↦ hpiece_out j).trans
    (sum_comp_orderEmbedding_le_sum idx
      (fun r ↦ κ * matrixNorm (M (yv r.castSucc)) (yv r.castSucc - yv r.succ))
      fun r ↦ mul_nonneg hκ₀ (matrixNorm_nonneg _ _)))

private lemma riemannianDist_map_le_mul_piece_integral {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen 𝒳)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : Set.MapsTo f 𝒳 𝒳) (hf : ContinuousOn f 𝒳)
    {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : UniformContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hverif : ∀ x ∈ 𝒳, ∀ y ∈ infBall x ε ∩ 𝒳,
      matrixNorm (M (f x)) (f x - f y) ≤ ρ * matrixNorm (M x) (x - y))
    {a b : ℝ} (hab : a < b) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmaps : Set.MapsTo γ (Set.Icc a b) 𝒳) (hcd : ContDiffOn ℝ 1 γ (Set.Icc a b))
    {κ : ℝ} (hκ : 1 < κ) :
    riemannianDist 𝒳 M
        ⟨f (γ a), hinv (hmaps (Set.left_mem_Icc.mpr hab.le))⟩
        ⟨f (γ b), hinv (hmaps (Set.right_mem_Icc.mpr hab.le))⟩ ≤
      κ ^ 2 * ρ * ∫ s in a..b, matrixNorm (M (γ s)) (derivWithin γ (Set.Icc a b) s) := by
  have hMc : ContinuousOn M 𝒳 := hM.continuousOn
  have hκ₀ : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨δM, hδM, hδM_spec⟩ := exists_delta_matrixNorm_le_mul_of_uniformContinuousOn hM hμ hlb hκ
  have hfγ_cont : ContinuousOn (fun s ↦ f (γ s)) (Set.Icc a b) := hf.comp hcd.continuousOn hmaps
  obtain ⟨δtube, hδtube, hthick⟩ :=
    (isCompact_Icc.image_of_continuousOn hfγ_cont).exists_thickening_subset_open hopen
      (hinv.comp hmaps).image_subset
  obtain ⟨m, τ, hτ0, hτm, hτ_lt, hγ_step, hfγ_step⟩ :=
    exists_uniform_subdivision hab hcd.continuousOn hfγ_cont
      (lt_min hε hδM) (lt_min (half_pos hδtube) hδM)
  have hτ_mem : ∀ k : Fin (m + 1), τ k ∈ Set.Icc a b := fun k ↦ by
    have hmono : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr hτ_lt
    exact ⟨hτ0 ▸ hmono.monotone (Fin.zero_le k), hτm ▸ hmono.monotone (Fin.le_last k)⟩
  let yv : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun k ↦ f (γ (τ k))
  have hyv_mem : ∀ k : Fin (m + 1), yv k ∈ 𝒳 := fun k ↦ hinv (hmaps (hτ_mem k))
  have hseg_maps : ∀ r : Fin m,
      Set.MapsTo (lineSegment (yv r.castSucc) (yv r.succ)) (Set.Icc 0 1) 𝒳 := by
    intro r θ hθ
    have himg : f (γ (τ r.castSucc)) ∈ (fun s ↦ f (γ s)) '' Set.Icc a b :=
      Set.mem_image_of_mem _ (hτ_mem r.castSucc)
    refine (Metric.closedBall_subset_ball (half_lt_self hδtube)).trans
      ((Metric.ball_subset_thickening himg δtube).trans hthick) ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_lineSegment_sub_left _ _ hθ).trans
      ((hfγ_step r).trans (min_le_left (δtube / 2) δM))
  have hchain := riemannianDist_vertex_chain_le hMc hκ₀.le hδM_spec yv hyv_mem hseg_maps
    fun r ↦ (hfγ_step r).trans (min_le_right (δtube / 2) δM)
  have hend0 : (⟨yv 0, hyv_mem 0⟩ : 𝒳) =
      ⟨f (γ a), hinv (hmaps (Set.left_mem_Icc.mpr hab.le))⟩ := Subtype.ext (by simp [yv, hτ0])
  have hendm : (⟨yv (Fin.last m), hyv_mem (Fin.last m)⟩ : 𝒳) =
      ⟨f (γ b), hinv (hmaps (Set.right_mem_Icc.mpr hab.le))⟩ := Subtype.ext (by simp [yv, hτm])
  rw [hend0, hendm] at hchain
  have hstep_verif : ∀ r : Fin m,
      κ * matrixNorm (M (yv r.castSucc)) (yv r.castSucc - yv r.succ) ≤
        κ * ρ * matrixNorm (M (γ (τ r.castSucc))) (γ (τ r.castSucc) - γ (τ r.succ)) := by
    intro r
    have hv_inf : γ (τ r.succ) ∈ infBall (γ (τ r.castSucc)) ε ∩ 𝒳 := by
      refine ⟨closedBall_subset_infBall _ _ ?_, hmaps (hτ_mem r.succ)⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hγ_step r (τ r.succ) (Set.right_mem_Icc.mpr (hτ_lt r).le)).trans (min_le_left ε δM)
    have hv := hverif (γ (τ r.castSucc)) (hmaps (hτ_mem r.castSucc)) (γ (τ r.succ)) hv_inf
    linarith [mul_le_mul_of_nonneg_left hv hκ₀.le]
  exact hchain.trans ((Finset.sum_le_sum fun r _ ↦ hstep_verif r).trans
    (sum_steps_le_mul_piece_integral hMc hμ hlb hκ₀ hρ₀ hδM_spec hab hmaps hcd hτ0 hτm hτ_lt
      fun r s hs ↦ (hγ_step r s hs).trans (min_le_right ε δM)))

private lemma le_of_forall_one_lt_le_sq_mul {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ κ : ℝ, 1 < κ → a ≤ κ ^ 2 * b) :
    a ≤ b := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hb_pos
  · have h2 := h 2 one_lt_two
    linarith
  · let δ : ℝ := min 1 ((a - b) / (4 * b))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ (a - b) / (4 * b) := min_le_right _ _
    have hκ := h (1 + δ) (by linarith)
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
    have hmul1 : (1 + δ) ^ 2 * b ≤ (1 + 3 * δ) * b :=
      mul_le_mul_of_nonneg_right hsq hb_pos.le
    have hmul2 : δ * b ≤ (a - b) / 4 := by
      have h' := mul_le_mul_of_nonneg_right hδ_le2 hb_pos.le
      have heq : (a - b) / (4 * b) * b = (a - b) / 4 := by
        field_simp [hb_pos.ne']
      linarith
    linarith

/-- If `𝒳` is open, preconnected, and forward invariant under a continuous map `f`, and `M` is
uniformly continuous on `𝒳` with uniform positive definite lower bound `μ I ⪯ M x` (`0 < μ`) and
local contraction `‖f x - f y‖_{M(f x)} ≤ ρ ‖x - y‖_{M(x)}` (`0 < ρ < 1`) for all `x ∈ 𝒳` and
`y ∈ infBall x ε ∩ 𝒳` (`0 < ε`), then `riemannianDist 𝒳 M` is a global contraction metric for `f`
on `𝒳` with contraction rate `ρ`. -/
theorem isContractionMetric_riemannianDist {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : Set.MapsTo f 𝒳 𝒳) (hf : ContinuousOn f 𝒳)
    {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : UniformContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hverif : ∀ x ∈ 𝒳, ∀ y ∈ infBall x ε ∩ 𝒳,
      matrixNorm (M (f x)) (f x - f y) ≤ ρ * matrixNorm (M x) (x - y)) :
    IsContractionMetric f 𝒳 (riemannianDist 𝒳 M) ρ := by
  have hMc : ContinuousOn M 𝒳 := hM.continuousOn
  refine isContractionMetric_iff.mpr
    ⟨hinv, isMetric_riemannianDist hopen hconn hMc hμ hlb, hρ₀, hρ₁, fun x y ↦ ?_⟩
  let fx : 𝒳 := ⟨f x.1, hinv x.2⟩
  let fy : 𝒳 := ⟨f y.1, hinv y.2⟩
  have hcurve_bound : ∀ c : AdmissibleCurveBetween 𝒳 x.1 y.1,
      riemannianDist 𝒳 M fx fy ≤ ρ * curveLength M c.startTime c.endTime c.curve := by
    intro c
    refine le_of_forall_one_lt_le_sq_mul
      (mul_nonneg hρ₀.le (curveLength_nonneg c.is_admissible.le)) fun κ hκ ↦ ?_
    obtain ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩ :=
      isAdmissibleCurveOn_iff.mp c.is_admissible
    have ht_mem : ∀ k : Fin (N + 1), t k ∈ Set.Icc c.startTime c.endTime := fun k ↦ by
      have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
      exact ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htN ▸ hmono.monotone (Fin.le_last k)⟩
    let p : Fin (N + 1) → 𝒳 := fun k ↦ ⟨f (c.curve (t k)), hinv (hmaps (ht_mem k))⟩
    have hp0 : p 0 = fx := Subtype.ext (by simp [p, fx, ht0, c.map_startTime])
    have hpN : p (Fin.last N) = fy := Subtype.ext (by simp [p, fy, htN, c.map_endTime])
    calc
      riemannianDist 𝒳 M fx fy
        = riemannianDist 𝒳 M (p 0) (p (Fin.last N)) := by rw [hp0, hpN]
      _ ≤ ∑ i : Fin N, riemannianDist 𝒳 M (p i.castSucc) (p i.succ) :=
          riemannianDist_fin_triangle hopen hconn hMc p
      _ ≤ ∑ i : Fin N, κ ^ 2 * ρ *
            ∫ s in t i.castSucc..t i.succ,
              matrixNorm (M (c.curve s))
                (derivWithin c.curve (Set.Icc (t i.castSucc) (t i.succ)) s) :=
          Finset.sum_le_sum fun i _ ↦
            riemannianDist_map_le_mul_piece_integral hopen hinv hf hε hM hμ hlb hρ₀ hverif
              (ht i) (hmaps.mono_left (subinterval_subset_Icc_of_strict ht0 htN ht i))
              (hpiece i).1 hκ
      _ = κ ^ 2 * (ρ * curveLength M c.startTime c.endTime c.curve) := by
          rw [curveLength_eq_sum_pieces c.is_admissible hMc ht0 htN ht (fun i ↦ (hpiece i).1),
            ← Finset.mul_sum, mul_assoc]
  obtain ⟨c₀⟩ := nonempty_admissibleCurveBetween hopen hconn x.2 y.2
  rw [← div_le_iff₀' hρ₀]
  refine le_csInf ⟨_, ⟨c₀, Set.mem_univ c₀, rfl⟩⟩ ?_
  rintro _ ⟨c, _, rfl⟩
  exact (div_le_iff₀' hρ₀).mpr (hcurve_bound c)

/-- Under the local metric contraction condition on `infBall x ε ∩ 𝒳`, the continuous system `f`
is contracting on the open preconnected forward-invariant set `𝒳`. -/
theorem isContractingOn_of_localMetricContraction {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : Set.MapsTo f 𝒳 𝒳) (hf : ContinuousOn f 𝒳)
    {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : UniformContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hverif : ∀ x ∈ 𝒳, ∀ y ∈ infBall x ε ∩ 𝒳,
      matrixNorm (M (f x)) (f x - f y) ≤ ρ * matrixNorm (M x) (x - y)) :
    IsContractingOn f 𝒳 :=
  (isContractionMetric_riemannianDist hopen hconn hinv hf hε hM hμ hlb hρ₀ hρ₁
    hverif).isContractingOn

end NonsmoothContraction

end Papers.arxiv_2504_17102
