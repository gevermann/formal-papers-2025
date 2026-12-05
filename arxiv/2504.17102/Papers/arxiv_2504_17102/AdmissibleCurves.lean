module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Piecewise-Regular Admissible Curves and Uniform Approximation

Formalizes piecewise-regular admissible curves $\Gamma_{a,b}$, endpoint-constrained admissible
curves $\Gamma_{x,y}$, straight line segments, polygonal curves, vertex-chain compression, uniform
approximation of continuous curves in an open subset $\mathcal{X} \subseteq \mathbb{R}^n$ by
piecewise-regular admissible curves, and nonemptiness of $\Gamma_{x,y}$ on open connected subsets.

## Main declarations

- **Admissible curves on $[a, b]$**: `Papers.arxiv_2504_17102.IsAdmissibleCurveOn`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_def`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_iff`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.nonneg_left`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.le`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.continuousOn`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.mapsTo`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.congr`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_refl`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_of_contDiffOn`.
- **Operations on curves**: `Papers.arxiv_2504_17102.lineSegment`,
  `Papers.arxiv_2504_17102.lineSegment_def`, `Papers.arxiv_2504_17102.lineSegment_zero`,
  `Papers.arxiv_2504_17102.lineSegment_one`, `Papers.arxiv_2504_17102.derivWithin_lineSegment`,
  `Papers.arxiv_2504_17102.deriv_lineSegment`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_lineSegment`,
  `Papers.arxiv_2504_17102.reverseCurve`, `Papers.arxiv_2504_17102.reverseCurve_def`,
  `Papers.arxiv_2504_17102.reverseCurve_apply`, `Papers.arxiv_2504_17102.reverseCurve_left`,
  `Papers.arxiv_2504_17102.reverseCurve_right`, `Papers.arxiv_2504_17102.reverseCurve_involutive`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.reverse`, `Papers.arxiv_2504_17102.shiftCurve`,
  `Papers.arxiv_2504_17102.shiftCurve_def`, `Papers.arxiv_2504_17102.shiftCurve_apply`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.shift`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.shift_neg`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.shift_to_zero`,
  `Papers.arxiv_2504_17102.concatCurve`, `Papers.arxiv_2504_17102.concatCurve_def`,
  `Papers.arxiv_2504_17102.concatCurve_of_le`, `Papers.arxiv_2504_17102.concatCurve_of_lt`,
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn.concat`.
- **Polygonal curves and vertex chains**: `Papers.arxiv_2504_17102.polygonalCurve`,
  `Papers.arxiv_2504_17102.polygonalCurve_def`,
  `Papers.arxiv_2504_17102.polygonalCurve_eq_on_piece`,
  `Papers.arxiv_2504_17102.polygonalCurve_vertex`,
  `Papers.arxiv_2504_17102.derivWithin_polygonalCurve_on_piece`,
  `Papers.arxiv_2504_17102.deriv_polygonalCurve_on_Ioo`,
  `Papers.arxiv_2504_17102.isAdmissibleCurveOn_polygonalCurve`,
  `Papers.arxiv_2504_17102.exists_admissible_of_vertex_chain`.
- **Endpoint admissible curves $\Gamma_{x,y}$**: `Papers.arxiv_2504_17102.AdmissibleCurveBetween`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.refl`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.refl_startTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.refl_endTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.refl_curve`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.reverse`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.reverse_startTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.reverse_endTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.reverse_curve`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.concat`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.concat_startTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.concat_endTime`,
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween.concat_curve`.
- **Uniform approximation and nonemptiness**:
  `Papers.arxiv_2504_17102.exists_admissibleCurve_approx_of_continuousOn`,
  `Papers.arxiv_2504_17102.nonempty_admissibleCurveBetween`.

## Source correspondence

From `sections/main_theory.tex` (`arXiv:2504.17102v1`):
- Lines 9--13 (Theorem 2, space $\Gamma_{a,b}$ of admissible curves):
  `Papers.arxiv_2504_17102.IsAdmissibleCurveOn`.
- Line 17 (Theorem 2, endpoint curves $\Gamma_{x,y}$):
  `Papers.arxiv_2504_17102.AdmissibleCurveBetween`.
- Lines 25--50 (Lemma 1 and proof of uniform approximation of continuous curves by
  piecewise-regular curves in open $\mathcal{X} \subseteq \mathbb{R}^n$):
  `Papers.arxiv_2504_17102.polygonalCurve`,
  `Papers.arxiv_2504_17102.exists_admissibleCurve_approx_of_continuousOn`,
  `Papers.arxiv_2504_17102.nonempty_admissibleCurveBetween`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_17102

section AdmissibleCurve

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` is **admissible** on `[a, b]` inside `𝒳` if
`0 ≤ a ≤ b`, `γ` is continuous on `[a, b]`, maps `[a, b]` into `𝒳`, and `[a, b]` admits a
finite partition `a = t₀ < t₁ < ... < t_N = b` such that on each closed subinterval `[tᵢ, tᵢ₊₁]`
the curve `γ` is `C¹` with nonvanishing derivative `derivWithin γ (Set.Icc tᵢ tᵢ₊₁) s ≠ 0`. -/
def IsAdmissibleCurveOn {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) 𝒳 ∧
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
      t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc < t i.succ) ∧
      ∀ i : Fin N,
        ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ)) ∧
        ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
          derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s ≠ 0

lemma isAdmissibleCurveOn_def {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleCurveOn 𝒳 a b γ =
      (0 ≤ a ∧ a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) 𝒳 ∧
        ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
          t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc < t i.succ) ∧
          ∀ i : Fin N,
            ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ)) ∧
            ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
              derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s ≠ 0) :=
  rfl

@[simp, grind =]
theorem isAdmissibleCurveOn_iff {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleCurveOn 𝒳 a b γ ↔
      0 ≤ a ∧ a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) 𝒳 ∧
        ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
          t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc < t i.succ) ∧
          ∀ i : Fin N,
            ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ)) ∧
            ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
              derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s ≠ 0 :=
  Iff.rfl

/-- An admissible curve on `[a, b]` has nonnegative start time `0 ≤ a`. -/
theorem IsAdmissibleCurveOn.nonneg_left {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    0 ≤ a :=
  h.1

/-- An admissible curve on `[a, b]` satisfies `a ≤ b`. -/
theorem IsAdmissibleCurveOn.le {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    a ≤ b :=
  h.2.1

/-- An admissible curve on `[a, b]` is continuous on `Set.Icc a b`. -/
theorem IsAdmissibleCurveOn.continuousOn {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    ContinuousOn γ (Set.Icc a b) :=
  h.2.2.1

/-- An admissible curve on `[a, b]` inside `𝒳` maps `Set.Icc a b` into `𝒳`. -/
theorem IsAdmissibleCurveOn.mapsTo {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    Set.MapsTo γ (Set.Icc a b) 𝒳 :=
  h.2.2.2.1

private lemma subinterval_subset_Icc {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ) (i : Fin N) :
    Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc (t 0) (t (Fin.last N)) := by
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
  exact Set.Icc_subset_Icc (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.le_last _))

/-- Admissibility on `[a, b]` is preserved under replacing `γ₁` by a curve `γ₂` agreeing with
`γ₁` on `Set.Icc a b`. -/
theorem IsAdmissibleCurveOn.congr {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleCurveOn 𝒳 a b γ₁) (heq : Set.EqOn γ₁ γ₂ (Set.Icc a b)) :
    IsAdmissibleCurveOn 𝒳 a b γ₂ := by
  rcases h with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  refine ⟨ha, hab, hcont.congr heq.symm, (heq.mapsTo_iff.mp hmaps), N, t, ht0, htN, ht, ?_⟩
  intro i
  have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
    rw [← ht0, ← htN]
    exact subinterval_subset_Icc ht i
  refine ⟨(hpiece i).1.congr fun s hs ↦ (heq (hsub hs)).symm, fun s hs ↦ ?_⟩
  rw [derivWithin_congr (fun u hu ↦ (heq (hsub hu)).symm) (heq (hsub hs)).symm]
  exact (hpiece i).2 s hs

/-- Any curve evaluated at a single point `a ≥ 0` lying in `𝒳` is admissible on `[a, a]`. -/
theorem isAdmissibleCurveOn_refl {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (ha : 0 ≤ a) (hγ : γ a ∈ 𝒳) :
    IsAdmissibleCurveOn 𝒳 a a γ := by
  refine ⟨ha, le_rfl, ?_, ?_, 0, fun _ ↦ a, rfl, rfl, Fin.elim0, Fin.elim0⟩
  · rw [Set.Icc_self]
    exact continuousOn_singleton γ a
  · intro s hs
    rw [Set.Icc_self, Set.mem_singleton_iff] at hs
    simpa [hs] using hγ

/-- A `C¹` curve on `[a, b]` (`0 ≤ a < b`) taking values in `𝒳` with everywhere nonvanishing
derivative within `[a, b]` is admissible on `[a, b]`. -/
theorem isAdmissibleCurveOn_of_contDiffOn {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : 0 ≤ a) (hab : a < b) (hmaps : Set.MapsTo γ (Set.Icc a b) 𝒳)
    (hdiff : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) s ≠ 0) :
    IsAdmissibleCurveOn 𝒳 a b γ := by
  refine ⟨ha, hab.le, hdiff.continuousOn, hmaps, 1, Fin.cases a (fun _ ↦ b),
    rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    exact hab
  · intro i
    fin_cases i
    exact ⟨hdiff, hderiv⟩

end AdmissibleCurve

section CurveOps

/-- Straight line segment from `x` to `y` parameterized on `ℝ` by `t ↦ (1 - t) • x + t • y`. -/
def lineSegment {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - t) • x + t • y

lemma lineSegment_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lineSegment x y t = (1 - t) • x + t • y :=
  rfl

@[simp]
theorem lineSegment_zero {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    lineSegment x y 0 = x := by
  simp [lineSegment]

@[simp]
theorem lineSegment_one {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    lineSegment x y 1 = y := by
  simp [lineSegment]

private lemma lineSegment_eq_add_smul {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lineSegment x y t = x + t • (y - x) := by
  simp only [lineSegment]
  module

private lemma hasDerivAt_lineSegment {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (lineSegment x y) (y - x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) ((1 : ℝ) • (y - x)) t :=
    ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hfun : (fun s : ℝ ↦ x + s • (y - x)) = lineSegment x y :=
    funext fun s ↦ (lineSegment_eq_add_smul x y s).symm
  rw [hfun, one_smul] at h1
  exact h1

/-- The derivative of `lineSegment x y` within a set `s` of unique differentiability at `t`
is `y - x`. -/
theorem derivWithin_lineSegment {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) :
    derivWithin (lineSegment x y) s t = y - x :=
  (hasDerivAt_lineSegment x y t).hasDerivWithinAt.derivWithin hs

/-- The derivative of `lineSegment x y` at any `t : ℝ` is `y - x`. -/
@[simp]
theorem deriv_lineSegment {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (lineSegment x y) t = y - x :=
  (hasDerivAt_lineSegment x y t).deriv

/-- A non-degenerate line segment between distinct points `x ≠ y` whose image on `[0, 1]` lies
in `𝒳` is an admissible curve on `[0, 1]`. -/
theorem isAdmissibleCurveOn_lineSegment {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y)
    (hmaps : Set.MapsTo (lineSegment x y) (Set.Icc 0 1) 𝒳) :
    IsAdmissibleCurveOn 𝒳 0 1 (lineSegment x y) := by
  refine isAdmissibleCurveOn_of_contDiffOn le_rfl zero_lt_one hmaps ?_ ?_
  · have hc : ContDiff ℝ 1 (fun s : ℝ ↦ x + s • (y - x)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact hc.contDiffOn.congr fun s _ ↦ lineSegment_eq_add_smul x y s
  · intro s hs
    rw [derivWithin_lineSegment x y (uniqueDiffOn_Icc zero_lt_one s hs)]
    exact sub_ne_zero.mpr hxy.symm

/-- Time-reversal of a curve `γ` with respect to `[a, b]`: `t ↦ γ (a + b - t)`. -/
def reverseCurve {n : ℕ} (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  γ (a + b - t)

lemma reverseCurve_def {n : ℕ} (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    reverseCurve a b γ t = γ (a + b - t) :=
  rfl

@[simp, grind =]
theorem reverseCurve_apply {n : ℕ} (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    reverseCurve a b γ t = γ (a + b - t) :=
  rfl

/-- Evaluating `reverseCurve a b γ` at the left endpoint `a` gives `γ b`. -/
theorem reverseCurve_left {n : ℕ} (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    reverseCurve a b γ a = γ b := by
  simp

/-- Evaluating `reverseCurve a b γ` at the right endpoint `b` gives `γ a`. -/
theorem reverseCurve_right {n : ℕ} (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    reverseCurve a b γ b = γ a := by
  simp

/-- Reversing a curve on `[a, b]` twice returns the original curve. -/
theorem reverseCurve_involutive {n : ℕ} (a b : ℝ) :
    Function.Involutive (reverseCurve (n := n) a b) := by
  intro γ
  ext t
  simp

/-- Time-reversal preserves admissibility on `[a, b]`. -/
theorem IsAdmissibleCurveOn.reverse {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    IsAdmissibleCurveOn 𝒳 a b (reverseCurve a b γ) := by
  rcases h with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  let φ : ℝ → ℝ := fun s ↦ a + b - s
  have hφ_maps : Set.MapsTo φ (Set.Icc a b) (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hφ_cont : Continuous φ := continuous_const.sub continuous_id
  have hφ_diff : ContDiff ℝ 1 φ := contDiff_const.sub contDiff_id
  let t' : Fin (N + 1) → ℝ := fun k ↦ a + b - t k.rev
  refine ⟨ha, hab, hcont.comp hφ_cont.continuousOn hφ_maps, hmaps.comp hφ_maps, N, t',
    ?_, ?_, ?_, ?_⟩
  · simp [t', htN]
  · simp [t', ht0]
  · intro i
    dsimp [t']
    rw [Fin.rev_castSucc, Fin.rev_succ]
    linarith [ht i.rev]
  · intro i
    have hlt' : t' i.castSucc < t' i.succ := by
      dsimp [t']
      rw [Fin.rev_castSucc, Fin.rev_succ]
      linarith [ht i.rev]
    have hmaps_i : Set.MapsTo φ (Set.Icc (t' i.castSucc) (t' i.succ))
        (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) := by
      intro s hs
      dsimp [t', φ] at hs ⊢
      rw [Fin.rev_castSucc, Fin.rev_succ] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨(hpiece i.rev).1.comp hφ_diff.contDiffOn hmaps_i, fun s hs ↦ ?_⟩
    have hγ_diff : DifferentiableOn ℝ γ (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) :=
      (hpiece i.rev).1.differentiableOn one_ne_zero
    have hγ_deriv : HasDerivWithinAt γ
        (derivWithin γ (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) (φ s))
        (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) (φ s) :=
      (hγ_diff (φ s) (hmaps_i hs)).hasDerivWithinAt
    have hφ_deriv : HasDerivWithinAt φ (-1) (Set.Icc (t' i.castSucc) (t' i.succ)) s :=
      ((hasDerivAt_id s).const_sub (a + b)).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (reverseCurve a b γ)
        ((-1 : ℝ) • derivWithin γ (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) (φ s))
        (Set.Icc (t' i.castSucc) (t' i.succ)) s :=
      hγ_deriv.scomp s hφ_deriv hmaps_i
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hlt' s hs)]
    exact smul_ne_zero (by norm_num) ((hpiece i.rev).2 (φ s) (hmaps_i hs))

/-- Time-shift of a curve `γ` by `c`: `t ↦ γ (t + c)`. -/
def shiftCurve {n : ℕ} (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  γ (t + c)

lemma shiftCurve_def {n : ℕ} (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    shiftCurve c γ t = γ (t + c) :=
  rfl

@[simp, grind =]
theorem shiftCurve_apply {n : ℕ} (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    shiftCurve c γ t = γ (t + c) :=
  rfl

/-- Shifting an admissible curve on `[a, b]` by `c` preserves admissibility on `[a - c, b - c]`
provided the new start time `a - c` is nonnegative. -/
theorem IsAdmissibleCurveOn.shift {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleCurveOn 𝒳 a b γ) (hc : 0 ≤ a - c) :
    IsAdmissibleCurveOn 𝒳 (a - c) (b - c) (shiftCurve c γ) := by
  rcases h with ⟨_, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  let φ : ℝ → ℝ := fun s ↦ s + c
  have hφ_maps : Set.MapsTo φ (Set.Icc (a - c) (b - c)) (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφ_cont : Continuous φ := continuous_id.add continuous_const
  have hφ_diff : ContDiff ℝ 1 φ := contDiff_id.add contDiff_const
  let t' : Fin (N + 1) → ℝ := fun k ↦ t k - c
  refine ⟨hc, sub_le_sub_right hab c, hcont.comp hφ_cont.continuousOn hφ_maps,
    hmaps.comp hφ_maps, N, t', ?_, ?_, ?_, ?_⟩
  · simp [t', ht0]
  · simp [t', htN]
  · intro i
    exact sub_lt_sub_right (ht i) c
  · intro i
    have hlt' : t' i.castSucc < t' i.succ := sub_lt_sub_right (ht i) c
    have hmaps_i : Set.MapsTo φ (Set.Icc (t' i.castSucc) (t' i.succ))
        (Set.Icc (t i.castSucc) (t i.succ)) := fun s hs ↦
      ⟨by dsimp [t', φ] at hs ⊢; linarith [hs.1],
       by dsimp [t', φ] at hs ⊢; linarith [hs.2]⟩
    refine ⟨(hpiece i).1.comp hφ_diff.contDiffOn hmaps_i, fun s hs ↦ ?_⟩
    have hγ_diff : DifferentiableOn ℝ γ (Set.Icc (t i.castSucc) (t i.succ)) :=
      (hpiece i).1.differentiableOn one_ne_zero
    have hγ_deriv : HasDerivWithinAt γ
        (derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) (φ s))
        (Set.Icc (t i.castSucc) (t i.succ)) (φ s) :=
      (hγ_diff (φ s) (hmaps_i hs)).hasDerivWithinAt
    have hφ_deriv : HasDerivWithinAt φ 1 (Set.Icc (t' i.castSucc) (t' i.succ)) s := by
      simpa [φ] using ((hasDerivAt_id s).add_const c).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (shiftCurve c γ)
        ((1 : ℝ) • derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) (φ s))
        (Set.Icc (t' i.castSucc) (t' i.succ)) s :=
      hγ_deriv.scomp s hφ_deriv hmaps_i
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hlt' s hs), one_smul]
    exact (hpiece i).2 (φ s) (hmaps_i hs)

/-- Shifting an admissible curve on `[a, b]` forward in time by `c` (`shiftCurve (-c) γ`) gives
an admissible curve on `[a + c, b + c]` provided `0 ≤ a + c`. -/
theorem IsAdmissibleCurveOn.shift_neg {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsAdmissibleCurveOn 𝒳 a b γ) (hc : 0 ≤ a + c) :
    IsAdmissibleCurveOn 𝒳 (a + c) (b + c) (shiftCurve (-c) γ) := by
  simpa [sub_neg_eq_add] using h.shift (c := -c) (by simpa [sub_neg_eq_add] using hc)

/-- Shifting an admissible curve on `[a, b]` by `a` produces an admissible curve on
`[0, b - a]`. -/
theorem IsAdmissibleCurveOn.shift_to_zero {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    IsAdmissibleCurveOn 𝒳 0 (b - a) (shiftCurve a γ) := by
  simpa only [sub_self] using h.shift (c := a) (by simp)

/-- Concatenation of two curves `γ₁` and `γ₂` at switching time `b`. -/
def concatCurve {n : ℕ} (b : ℝ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if t ≤ b then γ₁ t else γ₂ t

lemma concatCurve_def {n : ℕ} (b : ℝ) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    concatCurve b γ₁ γ₂ t = if t ≤ b then γ₁ t else γ₂ t :=
  rfl

@[simp]
theorem concatCurve_of_le {n : ℕ} {b t : ℝ} (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (ht : t ≤ b) : concatCurve b γ₁ γ₂ t = γ₁ t :=
  ite_eq_left ht

@[simp]
theorem concatCurve_of_lt {n : ℕ} {b t : ℝ} (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (ht : b < t) : concatCurve b γ₁ γ₂ t = γ₂ t :=
  ite_eq_right ht.not_ge

private lemma concatCurve_eq_right {n : ℕ} {b t : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hjoin : γ₁ b = γ₂ b) (ht : b ≤ t) : concatCurve b γ₁ γ₂ t = γ₂ t := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [hjoin]
  · simp [hlt]

/-- Concatenation of an admissible curve on `[a, b]` and an admissible curve on `[b, c]` that
agree at `b` is admissible on `[a, c]`. -/
theorem IsAdmissibleCurveOn.concat {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b c : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsAdmissibleCurveOn 𝒳 a b γ₁) (h₂ : IsAdmissibleCurveOn 𝒳 b c γ₂)
    (hjoin : γ₁ b = γ₂ b) :
    IsAdmissibleCurveOn 𝒳 a c (concatCurve b γ₁ γ₂) := by
  rcases h₁ with ⟨ha, hab, hcont₁, hmaps₁, N₁, t₁, ht₁0, ht₁N, ht₁, hpiece₁⟩
  rcases h₂ with ⟨_, hbc, hcont₂, hmaps₂, N₂, t₂, ht₂0, ht₂N, ht₂, hpiece₂⟩
  by_cases hN₁ : N₁ = 0
  · subst hN₁
    obtain rfl : a = b := ht₁0.symm.trans ht₁N
    have heq : Set.EqOn γ₂ (concatCurve a γ₁ γ₂) (Set.Icc a c) := fun s hs ↦
      (concatCurve_eq_right hjoin hs.1).symm
    exact IsAdmissibleCurveOn.congr ⟨ha, hbc, hcont₂, hmaps₂, N₂, t₂, ht₂0, ht₂N, ht₂, hpiece₂⟩ heq
  by_cases hN₂ : N₂ = 0
  · subst hN₂
    obtain rfl : b = c := ht₂0.symm.trans ht₂N
    have heq : Set.EqOn γ₁ (concatCurve b γ₁ γ₂) (Set.Icc a b) := fun s hs ↦
      (concatCurve_of_le γ₁ γ₂ hs.2).symm
    exact IsAdmissibleCurveOn.congr ⟨ha, hab, hcont₁, hmaps₁, N₁, t₁, ht₁0, ht₁N, ht₁, hpiece₁⟩ heq
  have hN₁pos : 0 < N₁ := Nat.pos_of_ne_zero hN₁
  have hN₂pos : 0 < N₂ := Nat.pos_of_ne_zero hN₂
  have hac : a ≤ c := hab.trans hbc
  have hcont_left : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc a b) :=
    hcont₁.congr fun s hs ↦ concatCurve_of_le γ₁ γ₂ hs.2
  have hcont_right : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc b c) :=
    hcont₂.congr fun s hs ↦ concatCurve_eq_right hjoin hs.1
  have hcont : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc a c) := by
    rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have hmaps : Set.MapsTo (concatCurve b γ₁ γ₂) (Set.Icc a c) 𝒳 := by
    intro s hs
    by_cases hsb : s ≤ b
    · rw [concatCurve_of_le γ₁ γ₂ hsb]
      exact hmaps₁ ⟨hs.1, hsb⟩
    · have hbs : b < s := lt_of_not_ge hsb
      rw [concatCurve_of_lt γ₁ γ₂ hbs]
      exact hmaps₂ ⟨hbs.le, hs.2⟩
  let t : Fin (N₁ + N₂ + 1) → ℝ := fun k ↦
    if hk : k.val ≤ N₁ then t₁ ⟨k.val, Nat.lt_succ_of_le hk⟩
    else t₂ ⟨k.val - N₁, by omega⟩
  have ht0 : t 0 = a := by simp [t, ht₁0]
  have htN : t (Fin.last (N₁ + N₂)) = c := by
    have hnot : ¬ (N₁ + N₂ ≤ N₁) := by omega
    simp [t, Fin.last, hnot, ← ht₂N]
  have ht_strict : ∀ i : Fin (N₁ + N₂), t i.castSucc < t i.succ := by
    intro i
    by_cases hi : i.val < N₁
    · have h1 : i.castSucc.val ≤ N₁ := by simp [hi.le]
      have h2 : i.succ.val ≤ N₁ := by simp [hi]
      simp only [t, dite_eq_left h1, dite_eq_left h2]
      exact ht₁ ⟨i.val, hi⟩
    · have hi' : N₁ ≤ i.val := Nat.le_of_not_lt hi
      have h2 : ¬ (i.succ.val ≤ N₁) := by simp; omega
      by_cases heq : i.val = N₁
      · have h1 : i.castSucc.val ≤ N₁ := by simp [heq]
        simp only [t, dite_eq_left h1, dite_eq_right h2, Fin.val_castSucc, heq, Fin.val_succ,
          Nat.add_sub_cancel_left]
        have hlast : (⟨N₁, Nat.lt_succ_of_le le_rfl⟩ : Fin (N₁ + 1)) = Fin.last N₁ := rfl
        rw [hlast, ht₁N, ← ht₂0]
        exact ht₂ ⟨0, hN₂pos⟩
      · have hgt : N₁ < i.val := lt_of_le_of_ne hi' (Ne.symm heq)
        have h1 : ¬ (i.castSucc.val ≤ N₁) := by simp; omega
        simp only [t, dite_eq_right h1, dite_eq_right h2, Fin.val_castSucc, Fin.val_succ]
        have hsub : i.val + 1 - N₁ = (i.val - N₁) + 1 := by omega
        simp only [hsub]
        exact ht₂ ⟨i.val - N₁, by omega⟩
  refine ⟨ha, hac, hcont, hmaps, N₁ + N₂, t, ht0, htN, ht_strict, fun i ↦ ?_⟩
  by_cases hi : i.val < N₁
  · have h1 : i.castSucc.val ≤ N₁ := by simp [hi.le]
    have h2 : i.succ.val ≤ N₁ := by simp [hi]
    let i₁ : Fin N₁ := ⟨i.val, hi⟩
    have hsub : Set.Icc (t i.castSucc) (t i.succ) = Set.Icc (t₁ i₁.castSucc) (t₁ i₁.succ) := by
      simp [t, dite_eq_left h1, dite_eq_left h2, i₁]
    have hmono₁ : StrictMono t₁ := Fin.strictMono_iff_lt_succ.mpr ht₁
    have hle_b : t₁ i₁.succ ≤ b := ht₁N ▸ hmono₁.monotone (Fin.le_last _)
    have heq_on : Set.EqOn (concatCurve b γ₁ γ₂) γ₁ (Set.Icc (t₁ i₁.castSucc) (t₁ i₁.succ)) :=
      fun s hs ↦ concatCurve_of_le γ₁ γ₂ (hs.2.trans hle_b)
    rw [hsub]
    refine ⟨(hpiece₁ i₁).1.congr heq_on, fun s hs ↦ ?_⟩
    rw [derivWithin_congr heq_on (heq_on hs)]
    exact (hpiece₁ i₁).2 s hs
  · have hi' : N₁ ≤ i.val := Nat.le_of_not_lt hi
    let j : Fin N₂ := ⟨i.val - N₁, by omega⟩
    have h2 : ¬ (i.succ.val ≤ N₁) := by simp; omega
    have hleft_eq : t i.castSucc = t₂ j.castSucc := by
      by_cases heq : i.val = N₁
      · have h1 : i.castSucc.val ≤ N₁ := by simp [heq]
        simp only [t, dite_eq_left h1, Fin.val_castSucc, heq, j, Nat.sub_self]
        have hlast : (⟨N₁, Nat.lt_succ_of_le le_rfl⟩ : Fin (N₁ + 1)) = Fin.last N₁ := rfl
        rw [hlast, ht₁N, ← ht₂0]
        rfl
      · have hgt : N₁ < i.val := lt_of_le_of_ne hi' (Ne.symm heq)
        have h1 : ¬ (i.castSucc.val ≤ N₁) := by simp; omega
        simp [t, dite_eq_right h1, j]
    have hright_eq : t i.succ = t₂ j.succ := by
      simp only [t, dite_eq_right h2, Fin.val_succ, j]
      exact congrArg t₂ (Fin.ext (by simp; omega))
    have hmono₂ : StrictMono t₂ := Fin.strictMono_iff_lt_succ.mpr ht₂
    have hge_b : b ≤ t₂ j.castSucc := ht₂0 ▸ hmono₂.monotone (Fin.zero_le _)
    have heq_on : Set.EqOn (concatCurve b γ₁ γ₂) γ₂ (Set.Icc (t₂ j.castSucc) (t₂ j.succ)) :=
      fun s hs ↦ concatCurve_eq_right hjoin (hge_b.trans hs.1)
    rw [hleft_eq, hright_eq]
    refine ⟨(hpiece₂ j).1.congr heq_on, fun s hs ↦ ?_⟩
    rw [derivWithin_congr heq_on (heq_on hs)]
    exact (hpiece₂ j).2 s hs

end CurveOps

section PolygonalCurve

/-- Piecewise linear curve interpolating vertices `v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)`
at partition times `t : Fin (N + 1) → ℝ`, extended constantly by `v 0` below `t 0` and by
`v (Fin.last N)` above `t (Fin.last N)`. -/
def polygonalCurve {n N : ℕ} (t : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if h : ∃ i : Fin N, s ∈ Set.Icc (t i.castSucc) (t i.succ) then
    let i := h.choose
    v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
      (v i.succ - v i.castSucc)
  else if s ≤ t 0 then v 0
  else v (Fin.last N)

/-- Definitional unfolding of `Papers.arxiv_2504_17102.polygonalCurve`. -/
theorem polygonalCurve_def {n N : ℕ} (t : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    polygonalCurve t v = fun s ↦
      if h : ∃ i : Fin N, s ∈ Set.Icc (t i.castSucc) (t i.succ) then
        let i := h.choose
        v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
          (v i.succ - v i.castSucc)
      else if s ≤ t 0 then v 0
      else v (Fin.last N) :=
  rfl

private lemma polygonalCurve_piece_agree {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ) {i j : Fin N} {s : ℝ}
    (hi : s ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hj : s ∈ Set.Icc (t j.castSucc) (t j.succ)) :
    v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (v i.succ - v i.castSucc) =
      v j.castSucc + ((s - t j.castSucc) / (t j.succ - t j.castSucc)) •
        (v j.succ - v j.castSucc) := by
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    have htle : t i.succ ≤ t j.castSucc := hmono.monotone hle
    have hs1 : s = t i.succ := le_antisymm hi.2 (htle.trans hj.1)
    have hs2 : s = t j.castSucc := le_antisymm (hi.2.trans htle) hj.1
    have hind : i.succ = j.castSucc := hmono.injective (hs1.symm.trans hs2)
    have hne : t i.succ - t i.castSucc ≠ 0 := sub_ne_zero.mpr (ht i).ne'
    calc v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
          (v i.succ - v i.castSucc)
        = v i.castSucc + ((t i.succ - t i.castSucc) / (t i.succ - t i.castSucc)) •
            (v i.succ - v i.castSucc) := by rw [hs1]
      _ = v i.succ := by rw [div_self hne, one_smul, add_sub_cancel]
      _ = v j.castSucc := by rw [hind]
      _ = v j.castSucc + ((t j.castSucc - t j.castSucc) / (t j.succ - t j.castSucc)) •
            (v j.succ - v j.castSucc) := by rw [sub_self, zero_div, zero_smul, add_zero]
      _ = v j.castSucc + ((s - t j.castSucc) / (t j.succ - t j.castSucc)) •
            (v j.succ - v j.castSucc) := by rw [hs2]
  · rfl
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
    have htle : t j.succ ≤ t i.castSucc := hmono.monotone hle
    have hs1 : s = t j.succ := le_antisymm hj.2 (htle.trans hi.1)
    have hs2 : s = t i.castSucc := le_antisymm (hj.2.trans htle) hi.1
    have hind : j.succ = i.castSucc := hmono.injective (hs1.symm.trans hs2)
    have hne : t j.succ - t j.castSucc ≠ 0 := sub_ne_zero.mpr (ht j).ne'
    calc v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
          (v i.succ - v i.castSucc)
        = v i.castSucc + ((t i.castSucc - t i.castSucc) / (t i.succ - t i.castSucc)) •
            (v i.succ - v i.castSucc) := by rw [hs2]
      _ = v i.castSucc := by rw [sub_self, zero_div, zero_smul, add_zero]
      _ = v j.succ := by rw [hind]
      _ = v j.castSucc + ((t j.succ - t j.castSucc) / (t j.succ - t j.castSucc)) •
            (v j.succ - v j.castSucc) := by rw [div_self hne, one_smul, add_sub_cancel]
      _ = v j.castSucc + ((s - t j.castSucc) / (t j.succ - t j.castSucc)) •
            (v j.succ - v j.castSucc) := by rw [hs1]

/-- On each subinterval `[t i.castSucc, t i.succ]` of a strictly increasing partition,
`polygonalCurve t v` agrees with the affine interpolation between `v i.castSucc` and `v i.succ`. -/
theorem polygonalCurve_eq_on_piece {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (i : Fin N) {s : ℝ} (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    polygonalCurve t v s =
      v i.castSucc + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (v i.succ - v i.castSucc) := by
  have h : ∃ j : Fin N, s ∈ Set.Icc (t j.castSucc) (t j.succ) := ⟨i, hs⟩
  rw [polygonalCurve_def]
  dsimp only
  rw [dite_eq_left h]
  exact polygonalCurve_piece_agree ht h.choose_spec hs

private theorem polygonalCurve_eq_lineSegment_on_piece {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (i : Fin N) {s : ℝ} (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    polygonalCurve t v s =
      lineSegment (v i.castSucc) (v i.succ) ((s - t i.castSucc) / (t i.succ - t i.castSucc)) := by
  rw [polygonalCurve_eq_on_piece ht i hs, lineSegment_eq_add_smul]

/-- At every partition node `t k`, `polygonalCurve t v (t k) = v k`. -/
theorem polygonalCurve_vertex {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ) (k : Fin (N + 1)) :
    polygonalCurve t v (t k) = v k := by
  cases N with
  | zero =>
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    have hnot : ¬ ∃ i : Fin 0, t 0 ∈ Set.Icc (t i.castSucc) (t i.succ) := by
      rintro ⟨i, _⟩
      exact Fin.elim0 i
    rw [polygonalCurve_def]
    dsimp only
    rw [dite_eq_right hnot, ite_eq_left le_rfl]
  | succ M =>
    by_cases hk : k.val < M + 1
    · let i : Fin (M + 1) := ⟨k.val, hk⟩
      have hik : i.castSucc = k := Fin.ext rfl
      have hs : t k ∈ Set.Icc (t i.castSucc) (t i.succ) := by
        rw [hik]
        exact ⟨le_rfl, (hik ▸ (ht i).le)⟩
      rw [polygonalCurve_eq_on_piece ht i hs, hik]
      simp
    · have hk_eq : k = Fin.last (M + 1) := by
        ext
        simp only [Fin.val_last]
        have hlt : k.val < M + 2 := k.isLt
        omega
      let i : Fin (M + 1) := Fin.last M
      have hik : i.succ = k := by
        rw [hk_eq]
        ext
        simp [i]
      have hs : t k ∈ Set.Icc (t i.castSucc) (t i.succ) := by
        rw [hik]
        exact ⟨(hik ▸ (ht i).le), le_rfl⟩
      rw [polygonalCurve_eq_on_piece ht i hs, hik]
      have hne : t k - t i.castSucc ≠ 0 := by
        rw [← hik]
        exact sub_ne_zero.mpr (ht i).ne'
      simp [div_self hne]

private lemma hasDerivAt_affinePiece {n : ℕ} (a b : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ v₀ + ((x - a) / (b - a)) • (v₁ - v₀))
      ((b - a)⁻¹ • (v₁ - v₀)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) s :=
    ((hasDerivAt_id s).sub_const a).div_const (b - a)
  rw [one_div] at h1
  simpa using (h1.smul_const (v₁ - v₀)).const_add v₀

/-- On each closed subinterval `[t i.castSucc, t i.succ]` of a strictly increasing partition, the
derivative within that piece of `polygonalCurve t v` equals `(t i.succ - t i.castSucc)⁻¹ •
(v i.succ - v i.castSucc)`. -/
theorem derivWithin_polygonalCurve_on_piece {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (i : Fin N) {s : ℝ} (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    derivWithin (polygonalCurve t v) (Set.Icc (t i.castSucc) (t i.succ)) s =
      (t i.succ - t i.castSucc)⁻¹ • (v i.succ - v i.castSucc) := by
  have heq : Set.EqOn (polygonalCurve t v)
      (fun x : ℝ ↦ v i.castSucc + ((x - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (v i.succ - v i.castSucc))
      (Set.Icc (t i.castSucc) (t i.succ)) := fun x hx ↦
    polygonalCurve_eq_on_piece ht i hx
  rw [derivWithin_congr heq (heq hs)]
  have hda := hasDerivAt_affinePiece (t i.castSucc) (t i.succ) (v i.castSucc) (v i.succ) s
  exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (ht i) s hs)

/-- On each open subinterval `(t i.castSucc, t i.succ)` of a strictly increasing partition, the
derivative of `polygonalCurve t v` equals `(t i.succ - t i.castSucc)⁻¹ •
(v i.succ - v i.castSucc)`. -/
theorem deriv_polygonalCurve_on_Ioo {n N : ℕ} {t : Fin (N + 1) → ℝ}
    {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (i : Fin N) {s : ℝ} (hs : s ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    deriv (polygonalCurve t v) s =
      (t i.succ - t i.castSucc)⁻¹ • (v i.succ - v i.castSucc) := by
  have hev : polygonalCurve t v =ᶠ[nhds s]
      (fun x : ℝ ↦ v i.castSucc + ((x - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (v i.succ - v i.castSucc)) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦ ?_
    exact polygonalCurve_eq_on_piece ht i ⟨hx.1.le, hx.2.le⟩
  have hda := hasDerivAt_affinePiece (t i.castSucc) (t i.succ) (v i.castSucc) (v i.succ) s
  exact (hda.congr_of_eventuallyEq hev).deriv

private lemma Icc_eq_iUnion_pieces_aux (M : ℕ) : ∀ {t : Fin (M + 2) → ℝ},
    (∀ i : Fin (M + 1), t i.castSucc < t i.succ) →
    Set.Icc (t 0) (t (Fin.last (M + 1))) =
      ⋃ i : Fin (M + 1), Set.Icc (t i.castSucc) (t i.succ) := by
  induction M with
  | zero =>
    intro t ht
    ext s
    simp only [Set.mem_Icc, Set.mem_iUnion]
    exact ⟨fun hs ↦ ⟨0, hs⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi⟩
  | succ k ih =>
    intro t ht
    ext s
    simp only [Set.mem_Icc, Set.mem_iUnion]
    constructor
    · intro hs
      let t' : Fin (k + 2) → ℝ := fun j ↦ t j.castSucc
      have ht' : ∀ i : Fin (k + 1), t' i.castSucc < t' i.succ := fun i ↦ ht i.castSucc
      by_cases hmid : s ≤ t (Fin.last (k + 1)).castSucc
      · have hs' : s ∈ Set.Icc (t' 0) (t' (Fin.last (k + 1))) := ⟨hs.1, hmid⟩
        rw [ih ht', Set.mem_iUnion] at hs'
        obtain ⟨i, hi⟩ := hs'
        exact ⟨i.castSucc, hi⟩
      · have hgt : t (Fin.last (k + 1)).castSucc < s := lt_of_not_ge hmid
        refine ⟨Fin.last (k + 1), hgt.le, ?_⟩
        simpa [Fin.succ_last] using hs.2
    · rintro ⟨i, hi⟩
      exact subinterval_subset_Icc ht i hi

private lemma Icc_eq_iUnion_pieces {N : ℕ} (M : ℕ) (hN : N = M + 1) {t : Fin (N + 1) → ℝ}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ) :
    Set.Icc (t 0) (t (Fin.last N)) = ⋃ i : Fin N, Set.Icc (t i.castSucc) (t i.succ) := by
  subst hN
  exact Icc_eq_iUnion_pieces_aux M ht

/-- A polygonal curve on a strictly increasing nonnegative partition with distinct consecutive
vertices whose segments lie in `𝒳` is admissible on `[t 0, t (Fin.last N)]`. -/
theorem isAdmissibleCurveOn_polygonalCurve {n N : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {t : Fin (N + 1) → ℝ} {v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (ht0 : 0 ≤ t 0) (ht : ∀ i : Fin N, t i.castSucc < t i.succ)
    (hv0 : v 0 ∈ 𝒳) (hv : ∀ i : Fin N, v i.castSucc ≠ v i.succ)
    (hmaps : ∀ i : Fin N, Set.MapsTo (lineSegment (v i.castSucc) (v i.succ)) (Set.Icc 0 1) 𝒳) :
    IsAdmissibleCurveOn 𝒳 (t 0) (t (Fin.last N)) (polygonalCurve t v) := by
  cases N with
  | zero =>
    have h0 : polygonalCurve t v (t 0) = v 0 := polygonalCurve_vertex ht 0
    simpa [Fin.last] using isAdmissibleCurveOn_refl ht0 (h0 ▸ hv0)
  | succ M =>
    have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
    have hle : t 0 ≤ t (Fin.last (M + 1)) := hmono.monotone (Fin.zero_le _)
    have hcover := Icc_eq_iUnion_pieces M rfl ht
    have hpiece_cd : ∀ i : Fin (M + 1),
        ContDiffOn ℝ 1 (polygonalCurve t v) (Set.Icc (t i.castSucc) (t i.succ)) := by
      intro i
      have hcd : ContDiff ℝ 1
          (fun x : ℝ ↦ v i.castSucc + ((x - t i.castSucc) / (t i.succ - t i.castSucc)) •
            (v i.succ - v i.castSucc)) :=
        contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
      refine hcd.contDiffOn.congr fun x hx ↦ ?_
      exact polygonalCurve_eq_on_piece ht i hx
    have hcont : ContinuousOn (polygonalCurve t v) (Set.Icc (t 0) (t (Fin.last (M + 1)))) := by
      rw [hcover]
      exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun i ↦
        (hpiece_cd i).continuousOn
    have hmaps_all : Set.MapsTo (polygonalCurve t v) (Set.Icc (t 0) (t (Fin.last (M + 1)))) 𝒳 := by
      intro s hs
      rw [hcover, Set.mem_iUnion] at hs
      obtain ⟨i, hi⟩ := hs
      rw [polygonalCurve_eq_lineSegment_on_piece ht i hi]
      have hpos : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht i)
      refine hmaps i ⟨div_nonneg (sub_nonneg.mpr hi.1) hpos.le, ?_⟩
      exact (div_le_one hpos).mpr (sub_le_sub_right hi.2 _)
    refine ⟨ht0, hle, hcont, hmaps_all, M + 1, t, rfl, rfl, ht, fun i ↦ ⟨hpiece_cd i, ?_⟩⟩
    intro s hs
    rw [derivWithin_polygonalCurve_on_piece ht i hs]
    exact smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (ht i).ne'))
      (sub_ne_zero.mpr (hv i).symm)

/-- Compressing consecutive equal vertices in a finite vertex chain `y : Fin (M + 1) → ℝⁿ`
connected by line segments inside `𝒳` yields an admissible curve `γ` on `[0, K]` (`K ≤ M`)
together with an order embedding `idx : Fin K ↪o Fin M` selecting the non-degenerate edges. -/
theorem exists_admissible_of_vertex_chain {n M : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (y : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) (hy0 : y 0 ∈ 𝒳)
    (hmaps : ∀ i : Fin M, Set.MapsTo (lineSegment (y i.castSucc) (y i.succ)) (Set.Icc 0 1) 𝒳) :
    ∃ (K : ℕ) (idx : Fin K ↪o Fin M) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleCurveOn 𝒳 0 K γ ∧ γ 0 = y 0 ∧ γ K = y (Fin.last M) ∧
      (∀ j : Fin K, y (idx j).castSucc ≠ y (idx j).succ) ∧
      (∀ j : Fin K, ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
        γ s = lineSegment (y (idx j).castSucc) (y (idx j).succ) (s - j)) := by
  induction M with
  | zero =>
    refine ⟨0, (RelEmbedding.refl (· ≤ ·) : Fin 0 ↪o Fin 0), fun _ ↦ y 0,
      ?_, rfl, rfl, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using isAdmissibleCurveOn_refl le_rfl hy0
    · exact fun j ↦ Fin.elim0 j
    · exact fun j ↦ Fin.elim0 j
  | succ m ih =>
    let y' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ y i.castSucc
    have hy'0 : y' 0 ∈ 𝒳 := hy0
    have hmaps' : ∀ i : Fin m,
        Set.MapsTo (lineSegment (y' i.castSucc) (y' i.succ)) (Set.Icc 0 1) 𝒳 := by
      intro i
      simpa [y', Fin.castSucc_succ] using hmaps i.castSucc
    obtain ⟨K, idx, γ, hadm, hstart, hend, hne, hseg⟩ := ih y' hy'0 hmaps'
    have hend' : γ K = y (Fin.last m).castSucc := hend
    by_cases hlast : y (Fin.last m).castSucc = y (Fin.last m).succ
    · let idx' : Fin K ↪o Fin (m + 1) := idx.trans Fin.castSuccOrderEmb
      refine ⟨K, idx', γ, hadm, hstart, ?_, fun j ↦ ?_, fun j s hs ↦ ?_⟩
      · simpa [Fin.succ_last] using hend'.trans hlast
      · simpa [y', idx', Fin.castSucc_succ] using hne j
      · simpa [y', idx', Fin.castSucc_succ] using hseg j s hs
    · let lastSeg : ℝ → EuclideanSpace ℝ (Fin n) :=
        shiftCurve (-(K : ℝ)) (lineSegment (y (Fin.last m).castSucc) (y (Fin.last m).succ))
      let γ' : ℝ → EuclideanSpace ℝ (Fin n) := concatCurve K γ lastSeg
      have hadm_seg : IsAdmissibleCurveOn 𝒳 K ((K + 1 : ℕ) : ℝ) lastSeg := by
        have hseg01 : IsAdmissibleCurveOn 𝒳 0 1
            (lineSegment (y (Fin.last m).castSucc) (y (Fin.last m).succ)) :=
          isAdmissibleCurveOn_lineSegment hlast (hmaps (Fin.last m))
        have hsh := hseg01.shift_neg (c := (K : ℝ)) (by positivity)
        simpa [lastSeg, Nat.cast_add, Nat.cast_one, add_comm] using hsh
      have hjoin : γ K = lastSeg K := by
        rw [hend']
        simp [lastSeg]
      have hadm' : IsAdmissibleCurveOn 𝒳 0 ((K + 1 : ℕ) : ℝ) γ' :=
        hadm.concat hadm_seg hjoin
      let idxFun : Fin (K + 1) → Fin (m + 1) := fun j ↦
        if hj : j.val < K then (idx ⟨j.val, hj⟩).castSucc else Fin.last m
      have hidx_strict : StrictMono idxFun := by
        intro j₁ j₂ hj
        by_cases h₁ : j₁.val < K <;> by_cases h₂ : j₂.val < K
        · simp only [idxFun, dite_eq_left h₁, dite_eq_left h₂]
          exact Fin.castSucc_lt_castSucc_iff.mpr (idx.strictMono (Fin.mk_lt_mk.mpr hj))
        · simp only [idxFun, dite_eq_left h₁, dite_eq_right h₂]
          exact Fin.lt_def.mpr (by simp [(idx ⟨j₁.val, h₁⟩).isLt])
        · exfalso; exact h₁ (lt_of_lt_of_le hj (by omega))
        · exfalso; exact hj.ne (Fin.ext (by omega))
      let idx' : Fin (K + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono idxFun hidx_strict
      refine ⟨K + 1, idx', γ', hadm', ?_, ?_, fun j ↦ ?_, fun j s hs ↦ ?_⟩
      · simp [γ', concatCurve_of_le, hstart]; rfl
      · simp [γ', lastSeg, Fin.succ_last]
      · by_cases hj : j.val < K
        · simp only [idx', OrderEmbedding.coe_ofStrictMono, idxFun, dite_eq_left hj]
          exact hne ⟨j.val, hj⟩
        · simp only [idx', OrderEmbedding.coe_ofStrictMono, idxFun, dite_eq_right hj]
          exact hlast
      · by_cases hj : j.val < K
        · have hjle : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
          have hsK : s ≤ K := hs.2.trans hjle
          simp only [idx', OrderEmbedding.coe_ofStrictMono, idxFun, dite_eq_left hj, γ',
            concatCurve_of_le _ _ hsK]
          exact hseg ⟨j.val, hj⟩ s hs
        · have hj_eq : j.val = K := by omega
          have hKj : ((j : ℕ) : ℝ) = K := by exact_mod_cast hj_eq
          simp only [idx', OrderEmbedding.coe_ofStrictMono, idxFun, dite_eq_right hj, γ']
          rw [hKj] at hs ⊢
          rcases hs.1.eq_or_lt with rfl | hlt
          · simp [hend', Fin.succ_last]
          · rw [concatCurve_of_lt _ _ hlt]
            simp [lastSeg, sub_eq_add_neg, Fin.succ_last]

end PolygonalCurve

section EndpointCurves

/-- An admissible curve in `𝒳` starting at `x` and ending at `y`, with arbitrary nonnegative
time domain `[startTime, endTime]`. -/
@[ext]
structure AdmissibleCurveBetween {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) where
  /-- Initial parameter time `a ≥ 0`. -/
  startTime : ℝ
  /-- Terminal parameter time `b ≥ a`. -/
  endTime : ℝ
  /-- Underlying curve `ℝ → EuclideanSpace ℝ (Fin n)`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Proof that `curve` is admissible on `[startTime, endTime]` inside `𝒳`. -/
  is_admissible : IsAdmissibleCurveOn 𝒳 startTime endTime curve
  /-- Start-point constraint `curve startTime = x`. -/
  map_startTime : curve startTime = x
  /-- End-point constraint `curve endTime = y`. -/
  map_endTime : curve endTime = y

/-- Constant admissible curve at `x ∈ 𝒳` on `[0, 0]`. -/
def AdmissibleCurveBetween.refl {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    AdmissibleCurveBetween 𝒳 x x where
  startTime := 0
  endTime := 0
  curve := fun _ ↦ x
  is_admissible := isAdmissibleCurveOn_refl le_rfl hx
  map_startTime := rfl
  map_endTime := rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.refl_startTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    (AdmissibleCurveBetween.refl hx).startTime = 0 :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.refl_endTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    (AdmissibleCurveBetween.refl hx).endTime = 0 :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.refl_curve {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) :
    (AdmissibleCurveBetween.refl hx).curve = fun _ ↦ x :=
  rfl

/-- Time-reversal of an endpoint admissible curve from `x` to `y`, yielding one from `y` to `x`. -/
def AdmissibleCurveBetween.reverse {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (γ : AdmissibleCurveBetween 𝒳 x y) :
    AdmissibleCurveBetween 𝒳 y x where
  startTime := γ.startTime
  endTime := γ.endTime
  curve := reverseCurve γ.startTime γ.endTime γ.curve
  is_admissible := γ.is_admissible.reverse
  map_startTime := by simp [γ.map_endTime]
  map_endTime := by simp [γ.map_startTime]

@[simp, grind =]
theorem AdmissibleCurveBetween.reverse_startTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (γ : AdmissibleCurveBetween 𝒳 x y) :
    γ.reverse.startTime = γ.startTime :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.reverse_endTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (γ : AdmissibleCurveBetween 𝒳 x y) :
    γ.reverse.endTime = γ.endTime :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.reverse_curve {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (γ : AdmissibleCurveBetween 𝒳 x y) :
    γ.reverse.curve = reverseCurve γ.startTime γ.endTime γ.curve :=
  rfl

/-- Concatenation of an admissible curve from `x` to `y` with one from `y` to `z`. -/
def AdmissibleCurveBetween.concat {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y z : EuclideanSpace ℝ (Fin n)} (γ₁ : AdmissibleCurveBetween 𝒳 x y)
    (γ₂ : AdmissibleCurveBetween 𝒳 y z) : AdmissibleCurveBetween 𝒳 x z where
  startTime := γ₁.startTime
  endTime := γ₁.endTime + (γ₂.endTime - γ₂.startTime)
  curve := concatCurve γ₁.endTime γ₁.curve
    (shiftCurve (γ₂.startTime - γ₁.endTime) γ₂.curve)
  is_admissible := by
    have hshift : IsAdmissibleCurveOn 𝒳 γ₁.endTime
        (γ₁.endTime + (γ₂.endTime - γ₂.startTime))
        (shiftCurve (γ₂.startTime - γ₁.endTime) γ₂.curve) := by
      have h0 : 0 ≤ γ₂.startTime - (γ₂.startTime - γ₁.endTime) := by
        linarith [γ₁.is_admissible.nonneg_left, γ₁.is_admissible.le]
      have hsh := γ₂.is_admissible.shift (c := γ₂.startTime - γ₁.endTime) h0
      simpa only [sub_sub_cancel, show γ₂.endTime - (γ₂.startTime - γ₁.endTime) =
        γ₁.endTime + (γ₂.endTime - γ₂.startTime) by ring] using hsh
    refine γ₁.is_admissible.concat hshift ?_
    simp [γ₁.map_endTime, γ₂.map_startTime]
  map_startTime := by
    simp [concatCurve_of_le _ _ γ₁.is_admissible.le, γ₁.map_startTime]
  map_endTime := by
    rcases γ₂.is_admissible.le.eq_or_lt with h2eq | h2lt
    · calc concatCurve γ₁.endTime γ₁.curve
              (shiftCurve (γ₂.startTime - γ₁.endTime) γ₂.curve)
              (γ₁.endTime + (γ₂.endTime - γ₂.startTime))
            = concatCurve γ₁.endTime γ₁.curve
                (shiftCurve (γ₂.startTime - γ₁.endTime) γ₂.curve) γ₁.endTime := by
              rw [← h2eq, sub_self, add_zero]
          _ = γ₁.curve γ₁.endTime := concatCurve_of_le _ _ le_rfl
          _ = γ₂.curve γ₂.startTime := γ₁.map_endTime.trans γ₂.map_startTime.symm
          _ = z := by rw [h2eq, γ₂.map_endTime]
    · have hlt : γ₁.endTime < γ₁.endTime + (γ₂.endTime - γ₂.startTime) := by linarith
      rw [concatCurve_of_lt _ _ hlt, shiftCurve_apply]
      have harg : γ₁.endTime + (γ₂.endTime - γ₂.startTime) + (γ₂.startTime - γ₁.endTime) =
          γ₂.endTime := by ring
      rw [harg, γ₂.map_endTime]

@[simp, grind =]
theorem AdmissibleCurveBetween.concat_startTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y z : EuclideanSpace ℝ (Fin n)} (γ₁ : AdmissibleCurveBetween 𝒳 x y)
    (γ₂ : AdmissibleCurveBetween 𝒳 y z) :
    (γ₁.concat γ₂).startTime = γ₁.startTime :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.concat_endTime {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y z : EuclideanSpace ℝ (Fin n)} (γ₁ : AdmissibleCurveBetween 𝒳 x y)
    (γ₂ : AdmissibleCurveBetween 𝒳 y z) :
    (γ₁.concat γ₂).endTime = γ₁.endTime + (γ₂.endTime - γ₂.startTime) :=
  rfl

@[simp, grind =]
theorem AdmissibleCurveBetween.concat_curve {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {x y z : EuclideanSpace ℝ (Fin n)} (γ₁ : AdmissibleCurveBetween 𝒳 x y)
    (γ₂ : AdmissibleCurveBetween 𝒳 y z) :
    (γ₁.concat γ₂).curve =
      concatCurve γ₁.endTime γ₁.curve (shiftCurve (γ₂.startTime - γ₁.endTime) γ₂.curve) :=
  rfl

end EndpointCurves

section Approximation

private lemma exists_mem_ball_ne_two {n : ℕ} [NeZero n]
    (c p q : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z ∈ Metric.ball c ρ, z ≠ p ∧ z ≠ q := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hz : ∀ α : ℝ, |α| < ρ → c + α • e ∈ Metric.ball c ρ := fun α hα ↦ by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, he_norm] using hα
  have hinj : Function.Injective (fun α : ℝ ↦ c + α • e) := by
    intro α β h
    have h0 : (α - β) • e = 0 := by simpa [sub_smul] using sub_eq_zero.mpr h
    rcases smul_eq_zero.mp h0 with hsub | he0
    · exact sub_eq_zero.mp hsub
    · exfalso; simpa [he_norm] using congrArg norm he0
  by_cases h0 : c + (0 : ℝ) • e ≠ p ∧ c + (0 : ℝ) • e ≠ q
  · exact ⟨_, hz 0 (by simpa), h0⟩
  · by_cases h1 : c + (ρ / 3) • e ≠ p ∧ c + (ρ / 3) • e ≠ q
    · exact ⟨_, hz (ρ / 3) (by rw [abs_of_pos (by positivity)]; linarith), h1⟩
    · refine ⟨_, hz (2 * ρ / 3) (by rw [abs_of_pos (by positivity)]; linarith), ?_, ?_⟩
      · intro h2
        apply h0
        refine ⟨fun h0p ↦ ?_, fun h0q ↦ ?_⟩
        · exact absurd (hinj (h0p.trans h2.symm)) (by linarith)
        · apply h1
          refine ⟨fun h1p ↦ ?_, fun h1q ↦ ?_⟩
          · exact absurd (hinj (h1p.trans h2.symm)) (by linarith)
          · exact absurd (hinj (h0q.trans h1q.symm)) (by linarith)
      · intro h2
        apply h0
        refine ⟨fun h0p ↦ ?_, fun h0q ↦ ?_⟩
        · apply h1
          refine ⟨fun h1p ↦ ?_, fun h1q ↦ ?_⟩
          · exact absurd (hinj (h0p.trans h1p.symm)) (by linarith)
          · exact absurd (hinj (h1q.trans h2.symm)) (by linarith)
        · exact absurd (hinj (h0q.trans h2.symm)) (by linarith)

private noncomputable def approxVertAux {n : ℕ} [NeZero n]
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ)
    (r : ℝ) (hr : 0 < r) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => γ a
  | k + 1 =>
    if hk : k + 1 < N then
      Classical.choose (exists_mem_ball_ne_two (γ (t ⟨k + 1, by omega⟩))
        (approxVertAux γ a b N t r hr k) (γ b) (by positivity : 0 < r / 16))
    else γ b

private lemma approxVertAux_mem_ball {n : ℕ} [NeZero n]
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = a) (htN : t (Fin.last N) = b)
    (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k ≤ N) :
    approxVertAux γ a b N t r hr k ∈ Metric.ball (γ (t ⟨k, Nat.lt_succ_of_le hk⟩)) (r / 16) := by
  cases k with
  | zero =>
    change γ a ∈ Metric.ball (γ (t 0)) (r / 16)
    rw [ht0]
    simpa using (by positivity : 0 < r / 16)
  | succ j =>
    by_cases hlt : j + 1 < N
    · simp only [approxVertAux, dite_eq_left hlt]
      exact (Classical.choose_spec (exists_mem_ball_ne_two (γ (t ⟨j + 1, by omega⟩))
        (approxVertAux γ a b N t r hr j) (γ b) (by positivity : 0 < r / 16))).1
    · have hj : j + 1 = N := by omega
      simp only [approxVertAux, dite_eq_right hlt]
      have hlast : (⟨j + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = Fin.last N := Fin.ext hj
      rw [hlast, htN]
      simpa using (by positivity : 0 < r / 16)

private lemma approxVertAux_ne_succ {n : ℕ} [NeZero n]
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t : Fin (N + 1) → ℝ) (r : ℝ) (hr : 0 < r) (i : Fin N) :
    approxVertAux γ a b N t r hr i.val ≠ approxVertAux γ a b N t r hr (i.val + 1) := by
  by_cases hi : i.val + 1 < N
  · simp only [approxVertAux, dite_eq_left hi]
    exact (Classical.choose_spec (exists_mem_ball_ne_two (γ (t ⟨i.val + 1, by omega⟩))
      (approxVertAux γ a b N t r hr i.val) (γ b) (by positivity : 0 < r / 16))).2.1.symm
  · have hi_eq : i.val + 1 = N := by omega
    have hm1 : 0 < i.val := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
    have hm_lt : m + 1 < N := by omega
    have hleft : approxVertAux γ a b N t r hr i.val ≠ γ b := by
      rw [hm, Nat.succ_eq_add_one]
      simp only [approxVertAux, dite_eq_left hm_lt]
      exact (Classical.choose_spec (exists_mem_ball_ne_two (γ (t ⟨m + 1, by omega⟩))
        (approxVertAux γ a b N t r hr m) (γ b) (by positivity : 0 < r / 16))).2.2
    have hright : approxVertAux γ a b N t r hr (i.val + 1) = γ b := by
      simp [approxVertAux, hi]
    rw [hright]
    exact hleft

private lemma lineSegment_approxVertAux_sub_lt {n : ℕ} [NeZero n]
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b r δ : ℝ} {N : ℕ}
    {t : Fin (N + 1) → ℝ} (ht0 : t 0 = a) (htN : t (Fin.last N) = b)
    (ht_strict : ∀ i : Fin N, t i.castSucc < t i.succ)
    (hstep : ∀ i : Fin N, t i.succ - t i.castSucc < δ)
    (hr : 0 < r)
    (hδ_bound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, dist x y < δ → dist (γ x) (γ y) < r / 4)
    (i : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖lineSegment (approxVertAux γ a b N t r hr i.castSucc.val)
        (approxVertAux γ a b N t r hr i.succ.val) u -
      γ ((1 - u) * t i.castSucc + u * t i.succ)‖ < r := by
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht_strict
  have ht_mem : ∀ k : Fin (N + 1), t k ∈ Set.Icc a b := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htN ▸ hmono.monotone (Fin.le_last k)⟩
  let s : ℝ := (1 - u) * t i.castSucc + u * t i.succ
  have hs_mem_i : s ∈ Set.Icc (t i.castSucc) (t i.succ) := by
    have hle : t i.castSucc ≤ t i.succ := (ht_strict i).le
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hs_mem : s ∈ Set.Icc a b :=
    ⟨(ht_mem i.castSucc).1.trans hs_mem_i.1, hs_mem_i.2.trans (ht_mem i.succ).2⟩
  have hdist_left : dist (t i.castSucc) s < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_mem_i.1), neg_sub]
    linarith [hs_mem_i.2, hstep i]
  have hdist_right : dist (t i.succ) s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_mem_i.2)]
    linarith [hs_mem_i.1, hstep i]
  have hγ_left : ‖γ (t i.castSucc) - γ s‖ < r / 4 := by
    rw [← dist_eq_norm]
    exact hδ_bound (t i.castSucc) (ht_mem i.castSucc) s hs_mem hdist_left
  have hγ_right : ‖γ (t i.succ) - γ s‖ < r / 4 := by
    rw [← dist_eq_norm]
    exact hδ_bound (t i.succ) (ht_mem i.succ) s hs_mem hdist_right
  let v₀ := approxVertAux γ a b N t r hr i.castSucc.val
  let v₁ := approxVertAux γ a b N t r hr i.succ.val
  have hv_left : ‖v₀ - γ (t i.castSucc)‖ < r / 16 := by
    rw [← dist_eq_norm, ← Metric.mem_ball]
    exact approxVertAux_mem_ball γ a b N t ht0 htN r hr i.castSucc.val (Nat.le_of_lt i.isLt)
  have hv_right : ‖v₁ - γ (t i.succ)‖ < r / 16 := by
    rw [← dist_eq_norm, ← Metric.mem_ball]
    exact approxVertAux_mem_ball γ a b N t ht0 htN r hr i.succ.val i.succ.is_le
  have hleft_tot : ‖v₀ - γ s‖ < 5 * r / 16 := by
    calc ‖v₀ - γ s‖
        = ‖(v₀ - γ (t i.castSucc)) + (γ (t i.castSucc) - γ s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v₀ - γ (t i.castSucc)‖ + ‖γ (t i.castSucc) - γ s‖ := norm_add_le _ _
      _ < r / 16 + r / 4 := add_lt_add hv_left hγ_left
      _ = 5 * r / 16 := by ring
  have hright_tot : ‖v₁ - γ s‖ < 5 * r / 16 := by
    calc ‖v₁ - γ s‖
        = ‖(v₁ - γ (t i.succ)) + (γ (t i.succ) - γ s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v₁ - γ (t i.succ)‖ + ‖γ (t i.succ) - γ s‖ := norm_add_le _ _
      _ < r / 16 + r / 4 := add_lt_add hv_right hγ_right
      _ = 5 * r / 16 := by ring
  have hdecomp : lineSegment v₀ v₁ u - γ s = (1 - u) • (v₀ - γ s) + u • (v₁ - γ s) := by
    simp only [lineSegment]
    module
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  calc ‖lineSegment v₀ v₁ u - γ s‖
      = ‖(1 - u) • (v₀ - γ s) + u • (v₁ - γ s)‖ := by rw [hdecomp]
    _ ≤ ‖(1 - u) • (v₀ - γ s)‖ + ‖u • (v₁ - γ s)‖ := norm_add_le _ _
    _ = (1 - u) * ‖v₀ - γ s‖ + u * ‖v₁ - γ s‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu1, abs_of_nonneg hu.1]
    _ ≤ (1 - u) * (5 * r / 16) + u * (5 * r / 16) :=
        add_le_add (mul_le_mul_of_nonneg_left hleft_tot.le hu1)
          (mul_le_mul_of_nonneg_left hright_tot.le hu.1)
    _ = 5 * r / 16 := by ring
    _ < r := by linarith

/-- Any continuous curve `γ : [a, b] → 𝒳` (`0 ≤ a ≤ b`) in an open subset
`𝒳 ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) with endpoints `γ a = x` and `γ b = y` can be
uniformly approximated within any `ε > 0` by an admissible curve `γs` on `[a, b]` with the same
endpoints `γs a = x` and `γs b = y`. -/
theorem exists_admissibleCurve_approx_of_continuousOn {n : ℕ} [NeZero n]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen 𝒳)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {x y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc a b)) (hmaps : Set.MapsTo γ (Set.Icc a b) 𝒳)
    (hx : γ a = x) (hy : γ b = y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γs : ℝ → EuclideanSpace ℝ (Fin n),
      IsAdmissibleCurveOn 𝒳 a b γs ∧ γs a = x ∧ γs b = y ∧
      ∀ t ∈ Set.Icc a b, ‖γ t - γs t‖ ≤ ε := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨γ, isAdmissibleCurveOn_refl ha (hmaps (Set.left_mem_Icc.mpr le_rfl)), hx, hy, ?_⟩
    intro t _
    simpa using hε.le
  obtain ⟨δ₁, hδ₁, hthick⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont).exists_thickening_subset_open hopen
      hmaps.image_subset
  let r : ℝ := min δ₁ ε
  have hr : 0 < r := lt_min hδ₁ hε
  have hr_eps : r ≤ ε := min_le_right δ₁ ε
  have hr_ball : ∀ s ∈ Set.Icc a b, Metric.ball (γ s) r ⊆ 𝒳 := fun s hs ↦
    (Metric.ball_subset_ball (min_le_left δ₁ ε)).trans
      ((Metric.ball_subset_thickening (Set.mem_image_of_mem γ hs) δ₁).trans hthick)
  have hunif : UniformContinuousOn γ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (r / 4) (by positivity)
  have hba : 0 < b - a := sub_pos.mpr hlt
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / (b - a))
  let N : ℕ := M + 2
  have hN_ge : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : (b - a) / N < δ := by
    have h1 : (b - a) / N < (b - a) / ((M : ℝ) + 1) := by
      gcongr; norm_cast; omega
    have h2 : (b - a) / ((M : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity : 0 < (M : ℝ) + 1)]
      have hM' := hM
      rw [one_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hba] at hM'
      linarith
    exact h1.trans h2
  let t : Fin (N + 1) → ℝ := fun k ↦ a + ((k : ℝ) / (N : ℝ)) * (b - a)
  have ht0 : t 0 = a := by simp [t]
  have htN : t (Fin.last N) = b := by simp [t]
  have ht_diff : ∀ i : Fin N, t i.succ - t i.castSucc = (b - a) / N := fun i ↦ by
    simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hN_pos.ne']
    ring
  have ht_strict : ∀ i : Fin N, t i.castSucc < t i.succ := fun i ↦ by
    linarith [ht_diff i, div_pos hba hN_pos]
  have hstep : ∀ i : Fin N, t i.succ - t i.castSucc < δ := fun i ↦ by
    linarith [ht_diff i, hstep_lt]
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht_strict
  have ht_mem : ∀ k : Fin (N + 1), t k ∈ Set.Icc a b := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htN ▸ hmono.monotone (Fin.le_last k)⟩
  let v : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun k ↦
    approxVertAux γ a b N t r hr k.val
  have hv0 : v 0 = x := by simp [v, approxVertAux, hx]
  have hvN : v (Fin.last N) = y := by
    change approxVertAux γ a b N t r hr (M + 1 + 1) = y
    have hnot : ¬ (M + 1 + 1 < N) := by omega
    simp only [approxVertAux, dite_eq_right hnot, hy]
  have hv_ne : ∀ i : Fin N, v i.castSucc ≠ v i.succ := fun i ↦
    approxVertAux_ne_succ γ a b N hN_ge t r hr i
  have hpiece_bound : ∀ i : Fin N, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖lineSegment (v i.castSucc) (v i.succ) u -
        γ ((1 - u) * t i.castSucc + u * t i.succ)‖ < r := fun i _ hu ↦
    lineSegment_approxVertAux_sub_lt ht0 htN ht_strict hstep hr hδ_bound i hu
  have hmaps_seg : ∀ i : Fin N,
      Set.MapsTo (lineSegment (v i.castSucc) (v i.succ)) (Set.Icc 0 1) 𝒳 := by
    intro i u hu
    let s : ℝ := (1 - u) * t i.castSucc + u * t i.succ
    have hs_mem_i : s ∈ Set.Icc (t i.castSucc) (t i.succ) := by
      have hle : t i.castSucc ≤ t i.succ := (ht_strict i).le
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hs_mem : s ∈ Set.Icc a b :=
      ⟨(ht_mem i.castSucc).1.trans hs_mem_i.1, hs_mem_i.2.trans (ht_mem i.succ).2⟩
    refine hr_ball s hs_mem ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact hpiece_bound i u hu
  let γs := polygonalCurve t v
  have hadm : IsAdmissibleCurveOn 𝒳 a b γs := by
    simpa only [ht0, htN] using isAdmissibleCurveOn_polygonalCurve (ht0 ▸ ha) ht_strict
      (hv0 ▸ hx ▸ hmaps (Set.left_mem_Icc.mpr hab)) hv_ne hmaps_seg
  refine ⟨γs, hadm, ?_, ?_, ?_⟩
  · simpa [γs, ht0] using (polygonalCurve_vertex ht_strict 0).trans hv0
  · simpa [γs, htN] using (polygonalCurve_vertex ht_strict (Fin.last N)).trans hvN
  · intro s hs
    have hs' : s ∈ Set.Icc (t 0) (t (Fin.last N)) := by simpa [ht0, htN] using hs
    rw [Icc_eq_iUnion_pieces (M + 1) rfl ht_strict, Set.mem_iUnion] at hs'
    obtain ⟨i, hi⟩ := hs'
    let u : ℝ := (s - t i.castSucc) / (t i.succ - t i.castSucc)
    have hpos : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht_strict i)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hi.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hi.2 _)⟩
    have hs_eq : (1 - u) * t i.castSucc + u * t i.succ = s := by
      simp only [u]
      field_simp [hpos.ne']
      ring
    have hval : γs s = lineSegment (v i.castSucc) (v i.succ) u :=
      polygonalCurve_eq_lineSegment_on_piece ht_strict i hi
    rw [norm_sub_rev, hval]
    have hlt_r := hpiece_bound i u hu
    rw [hs_eq] at hlt_r
    exact hlt_r.le.trans hr_eps

/-- On any open preconnected subset `𝒳 ⊆ EuclideanSpace ℝ (Fin n)`, any two points `x, y ∈ 𝒳`
are connected by an admissible curve in `AdmissibleCurveBetween 𝒳 x y`. -/
theorem nonempty_admissibleCurveBetween {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    Nonempty (AdmissibleCurveBetween 𝒳 x y) := by
  cases n with
  | zero =>
    have hxy : x = y := by
      ext i
      exact Fin.elim0 i
    subst hxy
    exact ⟨AdmissibleCurveBetween.refl hx⟩
  | succ m =>
    have : LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) :=
      .of_bases (fun _ ↦ Metric.nhds_basis_ball) fun _ _ hr ↦ Metric.isPathConnected_ball hr
    have hpc : IsPathConnected 𝒳 := hopen.isConnected_iff_isPathConnected.mp ⟨⟨x, hx⟩, hconn⟩
    obtain ⟨p, hp⟩ := hpc.joinedIn x hx y hy
    have hcont : ContinuousOn p.extend (Set.Icc (0 : ℝ) 1) := p.continuous_extend.continuousOn
    have hmaps : Set.MapsTo p.extend (Set.Icc (0 : ℝ) 1) 𝒳 := by
      intro t ht
      simpa [Path.extend_apply p ht] using hp ⟨t, ht⟩
    obtain ⟨γs, hadm, hx', hy', _⟩ := exists_admissibleCurve_approx_of_continuousOn
      hopen le_rfl zero_le_one hcont hmaps p.extend_zero p.extend_one zero_lt_one
    exact ⟨⟨0, 1, γs, hadm, hx', hy'⟩⟩

end Approximation

end Papers.arxiv_2504_17102
