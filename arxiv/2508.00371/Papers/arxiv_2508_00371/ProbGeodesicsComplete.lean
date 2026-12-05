module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00371.ProbGeodesicsEquiv

import Papers.arxiv_2508_00371.ProbCurvatureBase
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Projected-Line Geodesics and Quadrature Existence (`arXiv:2508.00371`)

Continuation of Section 4.2 (`\label{sec:geometry_alpha}`, lines 920–941) of Bauer, Le Brigant,
and Maor (`arXiv:2508.00371v1`), formalized under standard Lean axioms (see
`Papers.arxiv_2508_00371.ProbGeodesicsBlowup` for Theorem 4.9 IVP/BVP uniqueness and BVP
existence, Corollary 4.10 for $\alpha \neq 1$, and Remark 4.11 on the alternative $\tau$-ODE,
Hölder lower bound, and finite-time blowup for $\alpha \in [-1, 1)$):

1. **Projected-line ODE and sufficiency (Theorem 4.9)**:
   `probSphereLineDomain`, `probSphereLineNormPow`, `probSphereLineCross`,
   `probSphereProjFactor`, `probSphereProj`, `probSphereProjCurve`, `IsTauODE`, and
   `isProbSphereGeodesic_of_isTauODE`.
2. **Quadrature existence (Theorem 4.9)**:
   `probSphereLineQuadFactor`, `probSphereLineTime`, `probSphereLineImage`, `probSphereLineTau`,
   `isTauODE_probSphereLineTau`, and `exists_isTauODE`.

## Main declarations

- `Papers.arxiv_2508_00371.probSphereLineDomain`,
  `Papers.arxiv_2508_00371.probSphereLineNormPow`,
  `Papers.arxiv_2508_00371.probSphereLineCross`,
  `Papers.arxiv_2508_00371.probSphereProjFactor`,
  `Papers.arxiv_2508_00371.probSphereProj`,
  `Papers.arxiv_2508_00371.probSphereProjCurve`,
  `Papers.arxiv_2508_00371.IsTauODE`,
  `Papers.arxiv_2508_00371.isProbSphereGeodesic_of_isTauODE`.
- `Papers.arxiv_2508_00371.probSphereLineQuadFactor`,
  `Papers.arxiv_2508_00371.probSphereLineTime`,
  `Papers.arxiv_2508_00371.probSphereLineImage`,
  `Papers.arxiv_2508_00371.probSphereLineTau`,
  `Papers.arxiv_2508_00371.isTauODE_probSphereLineTau`,
  `Papers.arxiv_2508_00371.exists_isTauODE`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, lines 920–941):
  - Theorem 4.9 (`\label{thm:sulotion_prob}`, lines 923–941): `probSphereProjCurve`,
    `IsTauODE`, `isProbSphereGeodesic_of_isTauODE`, `probSphereLineTime`, `probSphereLineTau`,
    `exists_isTauODE`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section Helpers

private lemma one_sub_ne' {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm

private lemma abs_one_sub_pos'' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| :=
  abs_pos.mpr (one_sub_ne' hα)

private lemma two_div_abs_pos'' {α : ℝ} (hα : α ≠ 1) : 0 < 2 / |1 - α| :=
  div_pos two_pos (abs_one_sub_pos'' hα)

private lemma abs_div_two_pos'' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| / 2 :=
  div_pos (abs_one_sub_pos'' hα) two_pos

private lemma isConst_of_hasDerivWithinAt_zero_convex {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hd : ∀ t ∈ S, HasDerivWithinAt f 0 S t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) : f t₁ = f t₀ := by
  rcases eq_or_ne t₁ t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc t₁ t₀ ⊆ S := hS.ordConnected.out ht₁ ht₀
      have hcont : ContinuousOn f (Icc t₁ t₀) :=
        fun t ht ↦ (hd t (hsub ht)).continuousWithinAt.mono hsub
      have hder : ∀ t ∈ Ioo t₁ t₀, HasDerivAt f 0 t := fun t ht ↦
        (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hder
      have h0 : (f t₀ - f t₁) / (t₀ - t₁) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact (sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · have hsub : Icc t₀ t₁ ⊆ S := hS.ordConnected.out ht₀ ht₁
      have hcont : ContinuousOn f (Icc t₀ t₁) :=
        fun t ht ↦ (hd t (hsub ht)).continuousWithinAt.mono hsub
      have hder : ∀ t ∈ Ioo t₀ t₁, HasDerivAt f 0 t := fun t ht ↦
        (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hcont hder
      have h0 : (f t₁ - f t₀) / (t₁ - t₀) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hgt.ne'))

private lemma contDiffAt_two_props {f : ℝ → ℝ} {t₀ : ℝ} (hf : ContDiffAt ℝ 2 f t₀) :
    HasDerivAt f (deriv f t₀) t₀ ∧
    HasDerivAt (deriv f) (deriv (deriv f) t₀) t₀ ∧
    ContinuousAt f t₀ ∧
    ContinuousAt (deriv f) t₀ ∧
    ContinuousAt (deriv (deriv f)) t₀ := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, ht₀V⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hV_cd : ContDiffOn ℝ 2 f V := hU_cd.mono hVU
  have hV_cd' : ContDiffOn ℝ (1 + 1 : ℕ∞ω) f V := by
    simpa [show (1 + 1 : ℕ∞ω) = 2 by norm_num] using hV_cd
  obtain ⟨hV_diff, _, hV_deriv_cd⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hV_open).mp hV_cd'
  have hd1 : HasDerivAt f (deriv f t₀) t₀ :=
    (hV_diff t₀ ht₀V).differentiableAt (hV_open.mem_nhds ht₀V) |>.hasDerivAt
  have hV_deriv_cd' : ContDiffOn ℝ (0 + 1 : ℕ∞ω) (deriv f) V := by
    simpa [show (0 + 1 : ℕ∞ω) = 1 by norm_num] using hV_deriv_cd
  obtain ⟨hV_diff2, _, hV_cont2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hV_open).mp hV_deriv_cd'
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) t₀) t₀ :=
    (hV_diff2 t₀ ht₀V).differentiableAt (hV_open.mem_nhds ht₀V) |>.hasDerivAt
  have hc0 : ContinuousAt f t₀ := hd1.continuousAt
  have hc1 : ContinuousAt (deriv f) t₀ := hd2.continuousAt
  have hc2 : ContinuousAt (deriv (deriv f)) t₀ :=
    hV_cont2.continuousOn.continuousAt (hV_open.mem_nhds ht₀V)
  exact ⟨hd1, hd2, hc0, hc1, hc2⟩

private lemma nonempty_of_probSphereAlpha' {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} (hα : α ≠ 1)
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) : Nonempty M := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hzero : (SmoothForm.funSMulₗ (smoothRpow f.toSmoothFun f.pos (2 / (1 - α)))
      lam.toSmoothForm).1 = 0 := by ext x; exact hemp.elim x
  have hint := f.integral_rpow
  rw [hzero, integralTopForm_zero] at hint
  exact (Real.rpow_pos_of_pos (two_div_abs_pos'' hα) (2 / (1 - α))).ne hint

end Helpers

section ProjectedLineSolutions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Open positivity domain $J = \{s \in \mathbb{R} \mid \forall x \in M,\; f(x) + s\xi(x) > 0\}$
for the affine line $s \mapsto f + s\xi$ starting at $f \in S_\alpha$. -/
def probSphereLineDomain [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ}
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) : Set ℝ :=
  {s : ℝ | ∀ x : M, 0 < f.toSmoothFun x + s * ξ x}

theorem probSphereLineDomain_def [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ}
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineDomain f ξ = {s : ℝ | ∀ x : M, 0 < f.toSmoothFun x + s * ξ x} := (rfl)

@[simp, grind =]
theorem mem_probSphereLineDomain [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ}
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) (s : ℝ) :
    s ∈ probSphereLineDomain f ξ ↔ ∀ x : M, 0 < f.toSmoothFun x + s * ξ x := Iff.rfl

theorem zero_mem_probSphereLineDomain [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {α : ℝ} {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    (0 : ℝ) ∈ probSphereLineDomain f ξ := fun x ↦ by
  simpa using f.pos x

theorem convex_probSphereLineDomain [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {α : ℝ} {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    Convex ℝ (probSphereLineDomain f ξ) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab x
  rw [mem_probSphereLineDomain] at hs₁ hs₂
  have hlin : f.toSmoothFun x + (a * s₁ + b * s₂) * ξ x =
      a * (f.toSmoothFun x + s₁ * ξ x) + b * (f.toSmoothFun x + s₂ * ξ x) := by
    calc f.toSmoothFun x + (a * s₁ + b * s₂) * ξ x
      _ = (a + b) * f.toSmoothFun x + (a * s₁ + b * s₂) * ξ x := by rw [hab, one_mul]
      _ = a * (f.toSmoothFun x + s₁ * ξ x) + b * (f.toSmoothFun x + s₂ * ξ x) := by ring
  rw [smul_eq_mul, smul_eq_mul, hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    rw [hab, zero_mul, one_mul, zero_add]
    exact hs₂ x
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hs₁ x)) (mul_nonneg hb (hs₂ x).le)

theorem isOpen_probSphereLineDomain [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} {lam : PositiveDensity o}
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsOpen (probSphereLineDomain f ξ) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hall : ∀ᶠ u in 𝓝 s, ∀ x ∈ (Set.univ : Set M), 0 < f.toSmoothFun x + u * ξ x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hcont : Continuous (fun p : ℝ × M ↦ f.toSmoothFun p.2 + p.1 * ξ p.2) :=
      (f.toSmoothFun.contMDiff.continuous.comp continuous_snd).add
        (continuous_fst.mul (ξ.contMDiff.continuous.comp continuous_snd))
    exact hcont.continuousAt.eventually (lt_mem_nhds (hs x))
  filter_upwards [hall] with u hu x
  exact hu x (Set.mem_univ x)

theorem Icc_zero_one_subset_probSphereLineDomain [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} {lam : PositiveDensity o}
    (f fbar : ProbSphereAlpha o α lam) :
    Set.Icc (0 : ℝ) 1 ⊆ probSphereLineDomain f (fbar.toSmoothFun - f.toSmoothFun) := by
  intro s hs x
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply]
  have hlin : f.toSmoothFun x + s * (fbar.toSmoothFun x - f.toSmoothFun x) =
      (1 - s) * f.toSmoothFun x + s * fbar.toSmoothFun x := by ring
  rw [hlin]
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [f.pos x]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (f.pos x).le)
      (mul_pos hs_pos (fbar.pos x))

/-- Unnormalized $L^{2/(1-\alpha)}$ mass integral
$N(s) = \int_M (f + s\xi)^{2/(1-\alpha)}\,\lambda$ for $s \in J$, defaulting to `1` outside
`probSphereLineDomain f ξ`. -/
def probSphereLineNormPow [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ℝ :=
  @dite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _)
    (fun hs ↦
      integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + s • ξ)
            (fun x ↦ by simpa using hs x) (2 / (1 - α)))
          lam.toSmoothForm).1)
    (fun _ ↦ 1)

theorem probSphereLineNormPow_of_mem [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) {s : ℝ}
    (hs : s ∈ probSphereLineDomain f ξ) :
    probSphereLineNormPow o α lam f ξ s =
      integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + s • ξ)
            (fun x ↦ by simpa using hs x) (2 / (1 - α)))
          lam.toSmoothForm).1 := by
  classical simp only [probSphereLineNormPow, hs, ↓reduceDIte]

theorem probSphereLineNormPow_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) (s : ℝ) :
    0 < probSphereLineNormPow o α lam f ξ s := by
  classical
  by_cases hs : s ∈ probSphereLineDomain f ξ
  · rw [probSphereLineNormPow_of_mem o α lam f ξ hs]
    have : Nonempty M := nonempty_of_probSphereAlpha' hα f
    obtain ⟨x₀⟩ := ‹Nonempty M›
    exact integralTopForm_funSMulₗ_pos lam.isPositive
      (fun x ↦ (smoothRpow_pos _ _ _ x).le) (x₀ := x₀) (smoothRpow_pos _ _ _ x₀)
  · simp only [probSphereLineNormPow, hs, ↓reduceDIte, zero_lt_one]

@[simp, grind =]
theorem probSphereLineNormPow_zero [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineNormPow o α lam f ξ 0 = (2 / |1 - α|) ^ (2 / (1 - α)) := by
  rw [probSphereLineNormPow_of_mem o α lam f ξ (zero_mem_probSphereLineDomain f ξ)]
  convert f.integral_rpow using 3
  ext x
  simp [smoothRpow_apply]

/-- Weighted cross integral
$C(s) = \int_M (f + s\xi)^{(1+\alpha)/(1-\alpha)}\xi\,\lambda$ for $s \in J$, defaulting to `0`
outside `probSphereLineDomain f ξ`. -/
def probSphereLineCross [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ℝ :=
  @dite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _)
    (fun hs ↦
      integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + s • ξ)
            (fun x ↦ by simpa using hs x) ((1 + α) / (1 - α)) * ξ)
          lam.toSmoothForm).1)
    (fun _ ↦ 0)

theorem probSphereLineCross_of_mem [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) {s : ℝ}
    (hs : s ∈ probSphereLineDomain f ξ) :
    probSphereLineCross o α lam f ξ s =
      integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + s • ξ)
            (fun x ↦ by simpa using hs x) ((1 + α) / (1 - α)) * ξ)
          lam.toSmoothForm).1 := by
  classical simp only [probSphereLineCross, hs, ↓reduceDIte]

/-- Spherical normalization factor
$c(s) = \frac{2}{|1-\alpha|} N(s)^{-(1-\alpha)/2}$ projecting $f + s\xi$ onto $S_\alpha$. -/
def probSphereProjFactor [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ℝ :=
  @ite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _)
    ((2 / |1 - α|) * (probSphereLineNormPow o α lam f ξ s) ^ (-(1 - α) / 2))
    1

theorem probSphereProjFactor_of_mem [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) {s : ℝ}
    (hs : s ∈ probSphereLineDomain f ξ) :
    probSphereProjFactor o α lam f ξ s =
      (2 / |1 - α|) * (probSphereLineNormPow o α lam f ξ s) ^ (-(1 - α) / 2) := by
  classical simp only [probSphereProjFactor, hs, ↓reduceIte]

theorem probSphereProjFactor_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) (s : ℝ) :
    0 < probSphereProjFactor o α lam f ξ s := by
  classical
  by_cases hs : s ∈ probSphereLineDomain f ξ
  · rw [probSphereProjFactor_of_mem o α lam f ξ hs]
    exact mul_pos (two_div_abs_pos'' hα)
      (Real.rpow_pos_of_pos (probSphereLineNormPow_pos o hα lam f ξ s) _)
  · simp only [probSphereProjFactor, hs, ↓reduceIte, zero_lt_one]

@[simp, grind =]
theorem probSphereProjFactor_zero [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereProjFactor o α lam f ξ 0 = 1 := by
  rw [probSphereProjFactor_of_mem o α lam f ξ (zero_mem_probSphereLineDomain f ξ),
    probSphereLineNormPow_zero, ← Real.rpow_mul (two_div_abs_pos'' hα).le]
  have hexp : 2 / (1 - α) * (-(1 - α) / 2) = -1 := by
    have hne := one_sub_ne' hα; field_simp
  rw [hexp, Real.rpow_neg_one]
  exact mul_inv_cancel₀ (two_div_abs_pos'' hα).ne'

/-- Radial projection of the affine point $f + s\xi$ onto $S_\alpha$, returning `f` outside the
open positivity domain `probSphereLineDomain f ξ`. -/
def probSphereProj [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ProbSphereAlpha o α lam :=
  @dite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _)
    (fun hs ↦
      { toSmoothFun := probSphereProjFactor o α lam f ξ s • (f.toSmoothFun + s • ξ)
        pos := fun x ↦ mul_pos (probSphereProjFactor_pos o hα lam f ξ s)
          (by simpa using hs x)
        integral_rpow := by
          have hc : 0 < probSphereProjFactor o α lam f ξ s :=
            probSphereProjFactor_pos o hα lam f ξ s
          have hg : ∀ x, 0 < (f.toSmoothFun + s • ξ) x := fun x ↦ by simpa using hs x
          have hfun : smoothRpow (probSphereProjFactor o α lam f ξ s • (f.toSmoothFun + s • ξ))
              (fun x ↦ mul_pos hc (hg x)) (2 / (1 - α)) =
              (probSphereProjFactor o α lam f ξ s) ^ (2 / (1 - α)) •
                smoothRpow (f.toSmoothFun + s • ξ) hg (2 / (1 - α)) := by
            ext x
            simp only [smoothRpow_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            exact Real.mul_rpow hc.le (hg x).le
          rw [hfun, integralTopForm_funSMulₗ_smul,
            ← probSphereLineNormPow_of_mem o α lam f ξ hs,
            probSphereProjFactor_of_mem o α lam f ξ hs]
          set N := probSphereLineNormPow o α lam f ξ s
          have hN : 0 < N := probSphereLineNormPow_pos o hα lam f ξ s
          rw [Real.mul_rpow (two_div_abs_pos'' hα).le (Real.rpow_pos_of_pos hN _).le,
            ← Real.rpow_mul hN.le]
          have hexp : -(1 - α) / 2 * (2 / (1 - α)) = -1 := by
            have hne := one_sub_ne' hα; field_simp
          rw [hexp, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hN.ne', mul_one] })
    (fun _ ↦ f)

@[simp, grind =]
theorem probSphereProj_toSmoothFun_of_mem [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    (probSphereProj o α hα lam f ξ s).toSmoothFun =
      probSphereProjFactor o α lam f ξ s • (f.toSmoothFun + s • ξ) := by
  classical simp only [probSphereProj, hs, ↓reduceDIte]

@[simp, grind =]
theorem probSphereProj_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereProj o α hα lam f ξ 0 = f := by
  apply ProbSphereAlpha.ext
  rw [probSphereProj_toSmoothFun_of_mem o hα lam f ξ (zero_mem_probSphereLineDomain f ξ),
    probSphereProjFactor_zero o hα, one_smul, zero_smul, add_zero]

/-- Projected straight-line curve $\gamma(t) = \Pi_{S_\alpha}(f + \tau(t)\xi)$ on $S_\alpha$. -/
def probSphereProjCurve [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (τ : ℝ → ℝ) (t : ℝ) : ProbSphereAlpha o α lam :=
  probSphereProj o α hα lam f ξ (τ t)

theorem probSphereProjCurve_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (τ : ℝ → ℝ) (t : ℝ) :
    probSphereProjCurve o α hα lam f ξ τ t = probSphereProj o α hα lam f ξ (τ t) := (rfl)

/-- The $\tau$-ODE predicate from Theorem 4.9 (`\label{thm:sulotion_prob}`, eqs. (928)–(933)):
$\tau$ is $C^2$ at every point of $I$, $0 \in I$, $\tau(0) = 0$, $\dot\tau(0) = 1$,
$f + \tau(t)\xi > 0$ everywhere on $M$ for $t \in I$, and $\ddot\tau(t) = 2 \frac{\int_M
(f + \tau(t)\xi)^{\frac{1+\alpha}{1-\alpha}}\xi\,\lambda}{\int_M
(f + \tau(t)\xi)^{\frac{2}{1-\alpha}}\,\lambda} \dot\tau(t)^2$. -/
def IsTauODE [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (τ : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, ContDiffAt ℝ 2 τ t) ∧
  (0 : ℝ) ∈ J ∧
  τ 0 = 0 ∧
  deriv τ 0 = 1 ∧
  (∀ t ∈ J, ∀ x : M, 0 < f.toSmoothFun x + τ t * ξ x) ∧
  ∀ (t : ℝ), t ∈ J → ∀ (hpos : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x),
    deriv (deriv τ) t =
      2 *
        (integralTopForm o
          (SmoothForm.funSMulₗ
            (smoothRpow (f.toSmoothFun + τ t • ξ) hpos ((1 + α) / (1 - α)) * ξ)
            lam.toSmoothForm).1 /
         integralTopForm o
          (SmoothForm.funSMulₗ
            (smoothRpow (f.toSmoothFun + τ t • ξ) hpos (2 / (1 - α)))
            lam.toSmoothForm).1) *
        (deriv τ t) ^ 2

theorem isTauODE_iff_probSphereLine [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (τ : ℝ → ℝ) (J : Set ℝ) :
    IsTauODE o α lam f ξ τ J ↔
      (∀ t ∈ J, ContDiffAt ℝ 2 τ t) ∧
      (0 : ℝ) ∈ J ∧
      τ 0 = 0 ∧
      deriv τ 0 = 1 ∧
      (∀ t ∈ J, τ t ∈ probSphereLineDomain f ξ) ∧
      ∀ t ∈ J, deriv (deriv τ) t =
        2 * (probSphereLineCross o α lam f ξ (τ t) /
          probSphereLineNormPow o α lam f ξ (τ t)) * (deriv τ t) ^ 2 := by
  constructor
  · rintro ⟨hcd, h0, hτ0, hτ'0, hpos, hode⟩
    refine ⟨hcd, h0, hτ0, hτ'0, hpos, fun t ht ↦ ?_⟩
    have ht' : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x := fun x ↦ by simpa using hpos t ht x
    rw [probSphereLineCross_of_mem o α lam f ξ (hpos t ht),
      probSphereLineNormPow_of_mem o α lam f ξ (hpos t ht)]
    exact hode t ht ht'
  · rintro ⟨hcd, h0, hτ0, hτ'0, hpos, hode⟩
    refine ⟨hcd, h0, hτ0, hτ'0, hpos, fun t ht ht' ↦ ?_⟩
    have h1 := hode t ht
    rwa [probSphereLineCross_of_mem o α lam f ξ (hpos t ht),
      probSphereLineNormPow_of_mem o α lam f ξ (hpos t ht)] at h1

end ProjectedLineSolutions

section LineSmoothnessAndTheorem49

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma contDiffOn_integral_rpow_line [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ η : C^∞⟮I, M; ℝ⟯) (r : ℝ)
    (G : ℝ → ℝ)
    (hG : ∀ s ∈ probSphereLineDomain f ξ,
      ∀ (hs : ∀ x, 0 < (f.toSmoothFun + s • ξ) x),
        G s = integralTopForm o
          (SmoothForm.funSMulₗ (smoothRpow (f.toSmoothFun + s • ξ) hs r * η)
            lam.toSmoothForm).1) :
    ContDiffOn ℝ ∞ G (probSphereLineDomain f ξ) := by
  have hopen := isOpen_probSphereLineDomain f ξ
  intro s₀ hs₀
  refine ContDiffAt.contDiffWithinAt ?_
  let F : ℝ → SmoothForm I M ℝ k := fun s ↦
    @dite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _)
      (fun hs ↦ SmoothForm.funSMulₗ
        (smoothRpow (f.toSmoothFun + s • ξ) (fun x ↦ by simpa using hs x) r * η)
        lam.toSmoothForm)
      (fun _ ↦ 0)
  have hfam : IsSmoothFormFamilyAt o F s₀ := by
    rw [isSmoothFormFamilyAt_def]
    intro n
    let Φ : ℝ × M → ℝ := fun qx ↦ (f.toSmoothFun qx.2 + qx.1 * ξ qx.2) ^ r * η qx.2
    have hΦ_cd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n Φ
        (probSphereLineDomain f ξ ×ˢ Set.univ) := by
      intro ⟨s, x⟩ ⟨hs, _⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hlin_cd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun qx : ℝ × M ↦ f.toSmoothFun qx.2 + qx.1 * ξ qx.2) (s, x) :=
        (f.toSmoothFun.contMDiff.comp contMDiff_snd).contMDiffAt.add
          (contMDiff_fst.contMDiffAt.mul (ξ.contMDiff.comp contMDiff_snd).contMDiffAt)
      have hpow_cd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun qx : ℝ × M ↦ (f.toSmoothFun qx.2 + qx.1 * ξ qx.2) ^ r) (s, x) :=
        (contDiffAt_rpow_const_infty (hs x) r).contMDiffAt.comp (s, x) hlin_cd
      have hprod_cd := hpow_cd.mul (η.contMDiff.comp contMDiff_snd).contMDiffAt
      exact hprod_cd.of_le (by simp)
    refine ⟨lam, probSphereLineDomain f ξ ×ˢ Set.univ, Φ, hopen.prod isOpen_univ,
      fun qx ⟨hq, _⟩ ↦ ⟨by rwa [Set.mem_singleton_iff.mp hq], trivial⟩, hΦ_cd,
      fun s x hsx ↦ ?_⟩
    classical
    simp only [F, hsx.1, ↓reduceDIte, smoothTopFormRatio_funSMulₗ, ContMDiffMap.coe_mul,
      Pi.mul_apply, smoothRpow_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Φ]
  have hcd := hfam.contDiffAt_integralTopForm
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs₀] with s hs
  have hs' : ∀ x, 0 < (f.toSmoothFun + s • ξ) x := fun x ↦ by simpa using hs x
  classical
  simp only [F, hs, ↓reduceDIte]
  exact hG s hs hs'

private lemma hasDerivAt_integral_rpow_line [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ η : C^∞⟮I, M; ℝ⟯) (r : ℝ)
    (G : ℝ → ℝ)
    (hG : ∀ s ∈ probSphereLineDomain f ξ,
      ∀ (hs : ∀ x, 0 < (f.toSmoothFun + s • ξ) x),
        G s = integralTopForm o
          (SmoothForm.funSMulₗ (smoothRpow (f.toSmoothFun + s • ξ) hs r * η)
            lam.toSmoothForm).1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ probSphereLineDomain f ξ) :
    HasDerivAt G
      (r * integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + s₀ • ξ) (fun x ↦ by simpa using hs₀ x) (r - 1) *
            (ξ * η))
          lam.toSmoothForm).1)
      s₀ := by
  have hopen := isOpen_probSphereLineDomain f ξ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s₀ hs₀
  let U := Metric.ball s₀ δ
  have hU : U ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hU_sub : U ⊆ probSphereLineDomain f ξ := hball
  let clamp : ℝ → ℝ := fun s ↦
    @ite _ (s ∈ probSphereLineDomain f ξ) (Classical.propDecidable _) s s₀
  have hclamp_eq (s : ℝ) (hs : s ∈ probSphereLineDomain f ξ) : clamp s = s := by
    dsimp only [clamp]; split_ifs; rfl
  have hclamp_pos (s : ℝ) (x : M) : 0 < (f.toSmoothFun + clamp s • ξ) x := by
    by_cases hs : s ∈ probSphereLineDomain f ξ
    · simpa [hclamp_eq s hs] using hs x
    · dsimp only [clamp]; split_ifs; simpa using hs₀ x
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦
    smoothRpow (f.toSmoothFun + clamp s • ξ) (hclamp_pos s) r * η
  let F' : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦
    r • (smoothRpow (f.toSmoothFun + clamp s • ξ) (hclamp_pos s) (r - 1) * (ξ * η))
  have hF_deriv : ∀ t ∈ U, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    intro t ht x
    have ht_mem : t ∈ probSphereLineDomain f ξ := hU_sub ht
    have hev : (fun s ↦ F s x) =ᶠ[𝓝 t]
        fun s ↦ (f.toSmoothFun x + s * ξ x) ^ r * η x := by
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      simp only [F, hclamp_eq s hs, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
        ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : HasDerivAt (fun s : ℝ ↦ f.toSmoothFun x + s * ξ x) (ξ x) t :=
      ((hasDerivAt_const t (f.toSmoothFun x)).add ((hasDerivAt_id t).mul_const (ξ x))).congr_deriv
        (by ring)
    have hpow := (HasDerivAt.rpow_const (p := r) hlin (Or.inl (ht_mem x).ne')).mul_const (η x)
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [F', hclamp_eq t ht_mem, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
      Pi.smul_apply, Pi.mul_apply, smoothRpow_apply, ContMDiffMap.coe_add, Pi.add_apply,
      smul_eq_mul]
    ring
  have hF'_cont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (U ×ˢ Set.univ) := by
    have hbase : ContinuousOn (fun p : ℝ × M ↦ f.toSmoothFun p.2 + p.1 * ξ p.2)
        (U ×ˢ Set.univ) :=
      ((f.toSmoothFun.contMDiff.continuous.comp continuous_snd).add
        (continuous_fst.mul (ξ.contMDiff.continuous.comp continuous_snd))).continuousOn
    have hrpow := hbase.rpow_const (p := r - 1) fun p hp ↦ Or.inl (hU_sub hp.1 p.2).ne'
    have hprod := (continuousOn_const (c := r)).mul
      (hrpow.mul ((ξ.contMDiff.continuous.comp continuous_snd).mul
        (η.contMDiff.continuous.comp continuous_snd)).continuousOn)
    refine hprod.congr fun p hp ↦ ?_
    have hp_mem : p.1 ∈ probSphereLineDomain f ξ := hU_sub hp.1
    simp only [F', hclamp_eq p.1 hp_mem, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
      Pi.smul_apply, Pi.mul_apply, smoothRpow_apply, ContMDiffMap.coe_add, Pi.add_apply,
      smul_eq_mul, Function.comp_apply]
  have hint := hasDerivAt_integralTopForm_funSMulₗ o lam hU hF_deriv hF'_cont
  have hev_G : (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1) =ᶠ[𝓝 s₀]
      G := by
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    have hs' : ∀ x, 0 < (f.toSmoothFun + s • ξ) x := fun x ↦ by simpa using hs x
    have hFs : F s = smoothRpow (f.toSmoothFun + s • ξ) hs' r * η := by
      ext x
      simp only [F, hclamp_eq s hs, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
    rw [hFs, ← hG s hs hs']
  have hint' := hint.congr_of_eventuallyEq hev_G.symm
  refine hint'.congr_deriv ?_
  rw [integralTopForm_funSMulₗ_smul]
  congr 1
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [hclamp_eq s₀ hs₀]

theorem contDiffOn_probSphereLineNormPow [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (probSphereLineNormPow o α lam f ξ) (probSphereLineDomain f ξ) :=
  contDiffOn_integral_rpow_line o lam f ξ 1 (2 / (1 - α)) _ fun s hs hs' ↦ by
    rw [probSphereLineNormPow_of_mem o α lam f ξ hs]
    congr 3
    ext x
    simp [smoothRpow_apply]

theorem contDiffOn_probSphereLineCross [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (probSphereLineCross o α lam f ξ) (probSphereLineDomain f ξ) :=
  contDiffOn_integral_rpow_line o lam f ξ ξ ((1 + α) / (1 - α)) _ fun s hs hs' ↦ by
    rw [probSphereLineCross_of_mem o α lam f ξ hs]

theorem hasDerivAt_probSphereLineNormPow [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    HasDerivAt (probSphereLineNormPow o α lam f ξ)
      ((2 / (1 - α)) * probSphereLineCross o α lam f ξ s) s := by
  have hd := hasDerivAt_integral_rpow_line o lam f ξ 1 (2 / (1 - α))
    (probSphereLineNormPow o α lam f ξ)
    (fun u hu hu' ↦ by
      rw [probSphereLineNormPow_of_mem o α lam f ξ hu]
      congr 3; ext x; simp [smoothRpow_apply])
    hs
  refine hd.congr_deriv ?_
  rw [probSphereLineCross_of_mem o α lam f ξ hs]
  have hexp : 2 / (1 - α) - 1 = (1 + α) / (1 - α) := by
    have hne := one_sub_ne' hα; field_simp; ring
  congr 1
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp [smoothRpow_apply, hexp]

theorem contDiffOn_probSphereProjFactor [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (probSphereProjFactor o α lam f ξ) (probSphereLineDomain f ξ) := by
  have hopen := isOpen_probSphereLineDomain f ξ
  have hN := contDiffOn_probSphereLineNormPow o lam f ξ
  intro s hs
  have hpow : ContDiffAt ℝ ∞
      (fun u ↦ (2 / |1 - α|) * (probSphereLineNormPow o α lam f ξ u) ^ (-(1 - α) / 2)) s :=
    contDiffAt_const.mul ((contDiffAt_rpow_const_infty
      (probSphereLineNormPow_pos o hα lam f ξ s) (-(1 - α) / 2)).comp s
      (hN.contDiffAt (hopen.mem_nhds hs)))
  refine (hpow.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hs] with u hu
  exact probSphereProjFactor_of_mem o α lam f ξ hu

theorem hasDerivAt_probSphereProjFactor [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    HasDerivAt (probSphereProjFactor o α lam f ξ)
      (-(probSphereLineCross o α lam f ξ s / probSphereLineNormPow o α lam f ξ s) *
        probSphereProjFactor o α lam f ξ s) s := by
  have hopen := isOpen_probSphereLineDomain f ξ
  have hN_pos := probSphereLineNormPow_pos o hα lam f ξ s
  have hN := hasDerivAt_probSphereLineNormPow o hα lam f ξ hs
  have hrpow := ((hN.rpow_const (p := -(1 - α) / 2) (Or.inl hN_pos.ne'))).const_mul (2 / |1 - α|)
  have hev : (fun u ↦ (2 / |1 - α|) * (probSphereLineNormPow o α lam f ξ u) ^ (-(1 - α) / 2))
      =ᶠ[𝓝 s] probSphereProjFactor o α lam f ξ := by
    filter_upwards [hopen.mem_nhds hs] with u hu
    exact (probSphereProjFactor_of_mem o α lam f ξ hu).symm
  refine (hrpow.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [probSphereProjFactor_of_mem o α lam f ξ hs]
  have hexp : -(1 - α) / 2 - 1 = -(1 - α) / 2 + -1 := by ring
  rw [hexp, Real.rpow_add hN_pos, Real.rpow_neg_one]
  have hne := one_sub_ne' hα
  have hNne := hN_pos.ne'
  field_simp

/-- **Theorem 4.9 (Sufficiency of the $\tau$-ODE).** If $\tau$ solves `IsTauODE` on $I$, then
$\gamma(t) = \Pi_{S_\alpha}(f + \tau(t)\xi)$ is a $\tilde{\nabla}^\alpha$-geodesic on $S_\alpha$
over $I$ with $\gamma(0) = f$ and $\dot{\gamma}(0) = \pi^\alpha_f(\xi)$ (in particular
$\dot{\gamma}(0) = \xi$ when $\xi \in T_f S_\alpha$). -/
theorem isProbSphereGeodesic_of_isTauODE [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {τ : ℝ → ℝ} {J : Set ℝ} (hτ : IsTauODE o α lam f ξ τ J) :
    IsProbSphereGeodesic o α lam (probSphereProjCurve o α hα lam f ξ τ) J ∧
      probSphereProjCurve o α hα lam f ξ τ 0 = f ∧
      HasProbSphereCurveDerivAt
        (fun t ↦ (probSphereProjCurve o α hα lam f ξ τ t).toSmoothFun)
        (probRadialProj o α lam f ξ) 0 := by
  obtain ⟨hcd, h0, hτ0, hτ'0, hpos, hode⟩ := (isTauODE_iff_probSphereLine o α lam f ξ τ J).mp hτ
  let c := probSphereProjFactor o α lam f ξ
  let N := probSphereLineNormPow o α lam f ξ
  let C := probSphereLineCross o α lam f ξ
  let c' : ℝ → ℝ := fun s ↦ -(C s / N s) * c s
  have hc_deriv : ∀ s ∈ probSphereLineDomain f ξ, HasDerivAt c (c' s) s :=
    fun s hs ↦ hasDerivAt_probSphereProjFactor o hα lam f ξ hs
  have hc'_cd : ContDiffOn ℝ ∞ c' (probSphereLineDomain f ξ) :=
    ((contDiffOn_probSphereLineCross o lam f ξ).div
      (contDiffOn_probSphereLineNormPow o lam f ξ)
      (fun s _ ↦ (probSphereLineNormPow_pos o hα lam f ξ s).ne')).neg.mul
      (contDiffOn_probSphereProjFactor o hα lam f ξ)
  have hopen := isOpen_probSphereLineDomain f ξ
  have hc'_deriv : ∀ s ∈ probSphereLineDomain f ξ, HasDerivAt c' (deriv c' s) s := fun s hs ↦
    ((hc'_cd.differentiableOn (by simp)) s hs).differentiableAt (hopen.mem_nhds hs) |>.hasDerivAt
  let d₁ : ℝ → ℝ := fun t ↦ c' (τ t) * deriv τ t
  let d₀ : ℝ → ℝ := fun t ↦ c (τ t) * deriv τ t
  let d₂ : ℝ → ℝ := fun t ↦ deriv c' (τ t) * (deriv τ t) ^ 2 + c' (τ t) * deriv (deriv τ) t
  let γ := probSphereProjCurve o α hα lam f ξ τ
  let γ' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ d₁ t • (f.toSmoothFun + τ t • ξ) + d₀ t • ξ
  let γ'' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ d₂ t • (f.toSmoothFun + τ t • ξ)
  have hγ0 : γ 0 = f := by
    simp only [γ, probSphereProjCurve_def, hτ0, probSphereProj_zero]
  have hγ'0 : γ' 0 = probRadialProj o α lam f ξ := by
    have hc0 : c 0 = 1 := probSphereProjFactor_zero o hα lam f ξ
    have hN0 : N 0 = (2 / |1 - α|) ^ (2 / (1 - α)) := probSphereLineNormPow_zero o α lam f ξ
    have hd1 : d₁ 0 = -((|1 - α| / 2) ^ (2 / (1 - α)) * C 0) := by
      simp only [d₁, c', hτ0, hτ'0, hc0, hN0, mul_one]
      have hdiv : ((2 / |1 - α|) ^ (2 / (1 - α)))⁻¹ = (|1 - α| / 2) ^ (2 / (1 - α)) := by
        rw [← Real.inv_rpow (two_div_abs_pos'' hα).le, inv_div]
      rw [div_eq_mul_inv, hdiv]
      ring
    have hd0 : d₀ 0 = 1 := by
      simp only [d₀, hτ0, hc0, hτ'0, mul_one]
    simp only [γ', hd1, hd0, hτ0, zero_smul, add_zero, one_smul]
    dsimp only [C]
    rw [probRadialProj_def, probSphereLineCross_of_mem o α lam f ξ
      (zero_mem_probSphereLineDomain f ξ)]
    change (-( (|1 - α| / 2) ^ (2 / (1 - α)) *
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (f.toSmoothFun + (0 : ℝ) • ξ) _ ((1 + α) / (1 - α)) * ξ)
        lam.toSmoothForm).1)) • f.toSmoothFun + ξ = _
    have hcongr : integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (f.toSmoothFun + (0 : ℝ) • ξ)
          (fun x ↦ by simpa using zero_mem_probSphereLineDomain f ξ x) ((1 + α) / (1 - α)) * ξ)
        lam.toSmoothForm).1 =
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ) lam.toSmoothForm).1 := by
      refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
      simp [smoothRpow_apply]
    rw [hcongr, neg_smul, add_comm, ← sub_eq_add_neg]
  have hjet1 : ∀ t ∈ J, HasProbSphereCurveDerivAt (fun s ↦ (γ s).toSmoothFun) (γ' t) t := by
    intro t ht
    rw [hasProbSphereCurveDerivAt_def]
    intro x
    obtain ⟨hdτ, _, hcτ, _, _⟩ := contDiffAt_two_props (hcd t ht)
    have ht_dom : τ t ∈ probSphereLineDomain f ξ := hpos t ht
    have hnhds : ∀ᶠ u in 𝓝 t, τ u ∈ probSphereLineDomain f ξ :=
      hcτ.eventually (hopen.mem_nhds ht_dom)
    have hev : (c ∘ τ * ((fun _ ↦ f.toSmoothFun x) + fun y ↦ τ y * ξ x)) =ᶠ[𝓝 t]
        fun u ↦ (γ u).toSmoothFun x := by
      filter_upwards [hnhds] with u hu
      simp only [γ, probSphereProjCurve_def, probSphereProj_toSmoothFun_of_mem o hα lam f ξ hu,
        Pi.mul_apply, Pi.add_apply, Function.comp_apply, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_add, Pi.smul_apply, smul_eq_mul]
      rfl
    have hc_u := (hc_deriv (τ t) ht_dom).comp t hdτ
    have hlin_u := (hasDerivAt_const t (f.toSmoothFun x)).add (hdτ.mul_const (ξ x))
    refine ((hc_u.mul hlin_u).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp only [γ', d₁, d₀, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hjet2 : ∀ t ∈ J, HasProbSphereCurveDerivAt γ' (γ'' t) t := by
    intro t ht
    rw [hasProbSphereCurveDerivAt_def]
    intro x
    obtain ⟨hdτ, hdτ', hcτ, _, _⟩ := contDiffAt_two_props (hcd t ht)
    have ht_dom : τ t ∈ probSphereLineDomain f ξ := hpos t ht
    have hev : (c' ∘ τ * deriv τ * ((fun _ ↦ f.toSmoothFun x) + fun y ↦ τ y * ξ x) +
        fun y ↦ (c ∘ τ * deriv τ) y * ξ x) =ᶠ[𝓝 t] fun u ↦ γ' u x :=
      Filter.Eventually.of_forall fun u ↦ by
        simp only [γ', d₁, d₀, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
          ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hc_u := (hc_deriv (τ t) ht_dom).comp t hdτ
    have hc'_u := (hc'_deriv (τ t) ht_dom).comp t hdτ
    have hd1_u := hc'_u.mul hdτ'
    have hd0_u := hc_u.mul hdτ'
    have hlin_u := (hasDerivAt_const t (f.toSmoothFun x)).add (hdτ.mul_const (ξ x))
    have htot := (hd1_u.mul hlin_u).add (hd0_u.mul_const (ξ x))
    refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
    have hode_t := hode t ht
    have hNne : N (τ t) ≠ 0 := (probSphereLineNormPow_pos o hα lam f ξ (τ t)).ne'
    have hcancel : (c' (τ t) * deriv τ t * deriv τ t + c' (τ t) * deriv τ t * deriv τ t +
        c (τ t) * deriv (deriv τ) t) = 0 := by
      dsimp only [c', C, N] at *
      rw [hode_t]
      field_simp [hNne]
      ring
    simp only [γ'', d₂, ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
      Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul, zero_add]
    calc (deriv c' (τ t) * deriv τ t * deriv τ t + c' (τ t) * deriv (deriv τ) t) *
          (f.toSmoothFun x + τ t * ξ x) +
          c' (τ t) * deriv τ t * (deriv τ t * ξ x) +
          (c' (τ t) * deriv τ t * deriv τ t + c (τ t) * deriv (deriv τ) t) * ξ x
      _ = (deriv c' (τ t) * deriv τ t ^ 2 + c' (τ t) * deriv (deriv τ) t) *
            (f.toSmoothFun x + τ t * ξ x) +
          (c' (τ t) * deriv τ t * deriv τ t + c' (τ t) * deriv τ t * deriv τ t +
            c (τ t) * deriv (deriv τ) t) * ξ x := by ring
      _ = _ := by rw [hcancel, zero_mul, add_zero]
  have hcont₀ : ContinuousOn (fun p : ℝ × M ↦ (γ p.1).toSmoothFun p.2) (J ×ˢ Set.univ) := by
    have hc_on : ContinuousOn (fun t ↦ c (τ t)) J := fun t ht ↦
      ((hc_deriv (τ t) (hpos t ht)).continuousAt.comp
        (contDiffAt_two_props (hcd t ht)).2.2.1).continuousWithinAt
    have hτ_on : ContinuousOn τ J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.1.continuousWithinAt
    have hprod := (hc_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
      ((f.toSmoothFun.contMDiff.continuous.comp continuous_snd).continuousOn.add
        ((hτ_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
          (ξ.contMDiff.continuous.comp continuous_snd).continuousOn))
    refine hprod.congr fun p hp ↦ ?_
    simp [γ, probSphereProjCurve_def,
      probSphereProj_toSmoothFun_of_mem o hα lam f ξ (hpos p.1 hp.1)]
    ring
  have hcont₁ : ContinuousOn (fun p : ℝ × M ↦ γ' p.1 p.2) (J ×ˢ Set.univ) := by
    have hτ_on : ContinuousOn τ J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.1.continuousWithinAt
    have hτ'_on : ContinuousOn (deriv τ) J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.2.1.continuousWithinAt
    have hc_on : ContinuousOn (fun t ↦ c (τ t)) J := fun t ht ↦
      ((hc_deriv (τ t) (hpos t ht)).continuousAt.comp
        (contDiffAt_two_props (hcd t ht)).2.2.1).continuousWithinAt
    have hc'_on : ContinuousOn (fun t ↦ c' (τ t)) J := fun t ht ↦
      ((hc'_deriv (τ t) (hpos t ht)).continuousAt.comp
        (contDiffAt_two_props (hcd t ht)).2.2.1).continuousWithinAt
    have hd1_on : ContinuousOn d₁ J := hc'_on.mul hτ'_on
    have hd0_on : ContinuousOn d₀ J := hc_on.mul hτ'_on
    have hprod := ((hd1_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
      ((f.toSmoothFun.contMDiff.continuous.comp continuous_snd).continuousOn.add
        ((hτ_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
          (ξ.contMDiff.continuous.comp continuous_snd).continuousOn))).add
      ((hd0_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
        (ξ.contMDiff.continuous.comp continuous_snd).continuousOn)
    refine hprod.congr fun p _ ↦ ?_
    simp [γ', smul_eq_mul]
    ring
  have hcont₂ : ContinuousOn (fun p : ℝ × M ↦ γ'' p.1 p.2) (J ×ˢ Set.univ) := by
    have hτ_on : ContinuousOn τ J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.1.continuousWithinAt
    have hτ'_on : ContinuousOn (deriv τ) J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.2.1.continuousWithinAt
    have hτ''_on : ContinuousOn (deriv (deriv τ)) J := fun t ht ↦
      (contDiffAt_two_props (hcd t ht)).2.2.2.2.continuousWithinAt
    have hc'_on : ContinuousOn (fun t ↦ c' (τ t)) J := fun t ht ↦
      ((hc'_deriv (τ t) (hpos t ht)).continuousAt.comp
        (contDiffAt_two_props (hcd t ht)).2.2.1).continuousWithinAt
    have hc''_on : ContinuousOn (fun t ↦ deriv c' (τ t)) J := fun t ht ↦ by
      have hcd2 : ContDiffOn ℝ 1 (deriv c') (probSphereLineDomain f ξ) :=
        (contDiffOn_infty_iff_deriv_of_isOpen hopen).mp hc'_cd |>.2.of_le (by simp)
      exact (hcd2.continuousOn.continuousAt (hopen.mem_nhds (hpos t ht)) |>.comp
        (contDiffAt_two_props (hcd t ht)).2.2.1).continuousWithinAt
    have hd2_on : ContinuousOn d₂ J := (hc''_on.mul (hτ'_on.pow 2)).add (hc'_on.mul hτ''_on)
    have hprod := (hd2_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
      ((f.toSmoothFun.contMDiff.continuous.comp continuous_snd).continuousOn.add
        ((hτ_on.comp continuousOn_fst (fun p (hp : p ∈ J ×ˢ Set.univ) ↦ hp.1)).mul
          (ξ.contMDiff.continuous.comp continuous_snd).continuousOn))
    refine hprod.congr fun p _ ↦ ?_
    simp [γ'', smul_eq_mul]
    ring
  have htan : ∀ t ∈ J, IsProbSphereTangent o α lam (γ t) (γ' t) := by
    intro t ht
    rw [isProbSphereTangent_iff]
    have ht_dom : τ t ∈ probSphereLineDomain f ξ := hpos t ht
    have hc_pos : 0 < c (τ t) := probSphereProjFactor_pos o hα lam f ξ (τ t)
    have hg_pos : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x := fun x ↦ by simpa using ht_dom x
    have hγ_eq : (γ t).toSmoothFun = c (τ t) • (f.toSmoothFun + τ t • ξ) := by
      dsimp only [γ]
      rw [probSphereProjCurve_def, probSphereProj_toSmoothFun_of_mem o hα lam f ξ ht_dom]
    have hfun : smoothRpow (γ t).toSmoothFun (γ t).pos ((1 + α) / (1 - α)) * γ' t =
        (c (τ t) ^ ((1 + α) / (1 - α)) * deriv τ t) •
          (c' (τ t) • smoothRpow (f.toSmoothFun + τ t • ξ) hg_pos (2 / (1 - α)) +
           c (τ t) • (smoothRpow (f.toSmoothFun + τ t • ξ) hg_pos ((1 + α) / (1 - α)) * ξ)) := by
      ext x
      have hx : 0 < (f.toSmoothFun + τ t • ξ) x := hg_pos x
      have hrpow_mul : (c (τ t) * (f.toSmoothFun + τ t • ξ) x) ^ ((1 + α) / (1 - α)) =
          c (τ t) ^ ((1 + α) / (1 - α)) * ((f.toSmoothFun + τ t • ξ) x) ^ ((1 + α) / (1 - α)) :=
        Real.mul_rpow hc_pos.le hx.le
      have hexp : (f.toSmoothFun x + τ t * ξ x) ^ ((1 + α) / (1 - α)) *
          (f.toSmoothFun x + τ t * ξ x) =
          (f.toSmoothFun x + τ t * ξ x) ^ (2 / (1 - α)) := by
        have hx' : 0 < f.toSmoothFun x + τ t * ξ x := by simpa using hx
        nth_rw 2 [← Real.rpow_one (f.toSmoothFun x + τ t * ξ x)]
        rw [← Real.rpow_add hx']
        congr 1
        have hne := one_sub_ne' hα; field_simp; ring
      simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
        Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smoothRpow_apply, smul_eq_mul, hγ_eq]
      change (c (τ t) * (f.toSmoothFun + τ t • ξ) x) ^ ((1 + α) / (1 - α)) * (γ' t x) = _
      rw [hrpow_mul]
      simp only [γ', d₁, d₀, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc c (τ t) ^ ((1 + α) / (1 - α)) * (f.toSmoothFun x + τ t * ξ x) ^ ((1 + α) / (1 - α)) *
            (c' (τ t) * deriv τ t * (f.toSmoothFun x + τ t * ξ x) +
              c (τ t) * deriv τ t * ξ x)
        _ = (c (τ t) ^ ((1 + α) / (1 - α)) * deriv τ t) *
              (c' (τ t) * ((f.toSmoothFun x + τ t * ξ x) ^ ((1 + α) / (1 - α)) *
                (f.toSmoothFun x + τ t * ξ x)) +
               c (τ t) * ((f.toSmoothFun x + τ t * ξ x) ^ ((1 + α) / (1 - α)) * ξ x)) := by ring
        _ = _ := by rw [hexp]
    rw [hfun, integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_add,
      integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul,
      ← probSphereLineNormPow_of_mem o α lam f ξ ht_dom,
      ← probSphereLineCross_of_mem o α lam f ξ ht_dom]
    have hNne : N (τ t) ≠ 0 := (probSphereLineNormPow_pos o hα lam f ξ (τ t)).ne'
    have hzero : c' (τ t) * N (τ t) + c (τ t) * C (τ t) = 0 := by
      dsimp only [c']
      field_simp [hNne]
      ring
    rw [hzero, mul_zero]
  have hproj : ∀ t ∈ J, probRadialProj o α lam (γ t) (γ'' t) = 0 := by
    intro t ht
    rw [probRadialProj_eq_zero_iff_mem_span o hα lam]
    have ht_dom : τ t ∈ probSphereLineDomain f ξ := hpos t ht
    have hne : c (τ t) ≠ 0 := (probSphereProjFactor_pos o hα lam f ξ (τ t)).ne'
    refine ⟨d₂ t / c (τ t), ?_⟩
    change d₂ t • (f.toSmoothFun + τ t • ξ) = (d₂ t / c (τ t)) • (γ t).toSmoothFun
    rw [show γ = probSphereProjCurve o α hα lam f ξ τ from rfl,
      probSphereProjCurve_def, probSphereProj_toSmoothFun_of_mem o hα lam f ξ ht_dom,
      smul_smul, div_mul_cancel₀ _ hne]
  refine ⟨(isProbSphereGeodesic_def o α lam γ J).mpr
    ⟨γ', γ'', (isProbSphereGeodesicWith_def o α lam γ γ' γ'' J).mpr
      ⟨(hasProbSphereCurveJetsOn_def γ γ' γ'' J).mpr ⟨hjet1, hjet2, hcont₀, hcont₁, hcont₂⟩,
        htan, hproj⟩⟩, hγ0, ?_⟩
  rw [← hγ'0]
  exact hjet1 0 h0

end LineSmoothnessAndTheorem49

section QuadratureExistence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Quadrature integrand reciprocal
$F(s) = c(s)^{-2} = \left(\frac{|1-\alpha|}{2}\right)^2 N(s)^{1-\alpha}$ on
`probSphereLineDomain f ξ`, solving $\dot{\tau}(t) = F(\tau(t))$. -/
def probSphereLineQuadFactor [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ℝ :=
  ((probSphereProjFactor o α lam f ξ s) ^ 2)⁻¹

theorem probSphereLineQuadFactor_def [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) (s : ℝ) :
    probSphereLineQuadFactor o α lam f ξ s =
      ((probSphereProjFactor o α lam f ξ s) ^ 2)⁻¹ := (rfl)

theorem probSphereLineQuadFactor_of_mem [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    probSphereLineQuadFactor o α lam f ξ s =
      (|1 - α| / 2) ^ 2 * (probSphereLineNormPow o α lam f ξ s) ^ (1 - α) := by
  rw [probSphereLineQuadFactor_def, probSphereProjFactor_of_mem o α lam f ξ hs]
  have hN_pos : 0 < probSphereLineNormPow o α lam f ξ s :=
    probSphereLineNormPow_pos o hα lam f ξ s
  rw [mul_pow, mul_inv, ← inv_pow, inv_div]
  congr 1
  rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
  congr 1
  ring

theorem probSphereLineQuadFactor_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : 0 < probSphereLineQuadFactor o α lam f ξ s :=
  inv_pos.mpr (sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ s))

@[simp, grind =]
theorem probSphereLineQuadFactor_zero [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineQuadFactor o α lam f ξ 0 = 1 := by
  simp [probSphereLineQuadFactor_def, probSphereProjFactor_zero o hα]

/-- Quadrature time map $T(s) = \int_0^s c(u)^2\,du = \int_0^s F(u)^{-1}\,du$ along the affine
line $s \mapsto f + s\xi$. -/
def probSphereLineTime [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (probSphereProjFactor o α lam f ξ u) ^ 2

theorem probSphereLineTime_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (s : ℝ) :
    probSphereLineTime o α lam f ξ s =
      ∫ u in (0 : ℝ)..s, (probSphereProjFactor o α lam f ξ u) ^ 2 := (rfl)

@[simp, grind =]
theorem probSphereLineTime_zero [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineTime o α lam f ξ 0 = 0 :=
  intervalIntegral.integral_same

theorem hasDerivAt_probSphereLineTime [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    HasDerivAt (probSphereLineTime o α lam f ξ) ((probSphereProjFactor o α lam f ξ s) ^ 2) s := by
  have hopen := isOpen_probSphereLineDomain f ξ
  have hc_cont : ContinuousOn (fun u ↦ (probSphereProjFactor o α lam f ξ u) ^ 2)
      (probSphereLineDomain f ξ) :=
    ((contDiffOn_probSphereProjFactor o hα lam f ξ).pow 2).continuousOn
  have huIcc : Set.uIcc (0 : ℝ) s ⊆ probSphereLineDomain f ξ :=
    (convex_probSphereLineDomain f ξ).ordConnected.uIcc_subset
      (zero_mem_probSphereLineDomain f ξ) hs
  exact intervalIntegral.integral_hasDerivAt_right (hc_cont.mono huIcc).intervalIntegrable
    (hc_cont.stronglyMeasurableAtFilter hopen s hs) (hc_cont.continuousAt (hopen.mem_nhds hs))

theorem strictMonoOn_probSphereLineTime [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    StrictMonoOn (probSphereLineTime o α lam f ξ) (probSphereLineDomain f ξ) := by
  refine strictMonoOn_of_deriv_pos (convex_probSphereLineDomain f ξ)
    (fun s hs ↦ (hasDerivAt_probSphereLineTime o hα lam f ξ hs).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [(hasDerivAt_probSphereLineTime o hα lam f ξ (interior_subset hs)).deriv]
  exact sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ s)

/-- Maximal geodesic time-parameter interval $I = T(J)$ for the projected-line geodesic starting at
$(f, \xi)$. -/
def probSphereLineImage [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    Set ℝ :=
  probSphereLineTime o α lam f ξ '' probSphereLineDomain f ξ

theorem probSphereLineImage_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineImage o α lam f ξ =
      probSphereLineTime o α lam f ξ '' probSphereLineDomain f ξ := (rfl)

@[simp, grind =]
theorem mem_probSphereLineImage [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) :
    t ∈ probSphereLineImage o α lam f ξ ↔
      ∃ s ∈ probSphereLineDomain f ξ, probSphereLineTime o α lam f ξ s = t := Iff.rfl

theorem zero_mem_probSphereLineImage [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    (0 : ℝ) ∈ probSphereLineImage o α lam f ξ :=
  ⟨0, zero_mem_probSphereLineDomain f ξ, probSphereLineTime_zero o α lam f ξ⟩

theorem convex_probSphereLineImage [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    Convex ℝ (probSphereLineImage o α lam f ξ) := by
  rw [convex_iff_ordConnected]
  refine Set.ordConnected_iff.mpr ?_
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hle
  have hsle : s₁ ≤ s₂ := by
    by_contra hlt
    exact (strictMonoOn_probSphereLineTime o hα lam f ξ hs₂ hs₁ (not_le.mp hlt)).not_ge hle
  have hsub : Icc s₁ s₂ ⊆ probSphereLineDomain f ξ :=
    (convex_probSphereLineDomain f ξ).ordConnected.out hs₁ hs₂
  have hcont : ContinuousOn (probSphereLineTime o α lam f ξ) (Icc s₁ s₂) := fun s hs ↦
    (hasDerivAt_probSphereLineTime o hα lam f ξ (hsub hs)).continuousAt.continuousWithinAt
  exact (intermediate_value_Icc hsle hcont).trans (Set.image_mono hsub)

theorem isOpen_probSphereLineImage [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsOpen (probSphereLineImage o α lam f ξ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s₀, hs₀, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_probSphereLineDomain f ξ) s₀ hs₀
  have hIcc_dom : Icc (s₀ - δ / 2) (s₀ + δ / 2) ⊆ probSphereLineDomain f ξ := fun s hs ↦
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]))
  have ha : s₀ - δ / 2 ∈ probSphereLineDomain f ξ := hIcc_dom ⟨le_rfl, by linarith⟩
  have hb : s₀ + δ / 2 ∈ probSphereLineDomain f ξ := hIcc_dom ⟨by linarith, le_rfl⟩
  have hmono := strictMonoOn_probSphereLineTime o hα lam f ξ
  have hIoo : Ioo (probSphereLineTime o α lam f ξ (s₀ - δ / 2))
      (probSphereLineTime o α lam f ξ (s₀ + δ / 2)) ∈
      𝓝 (probSphereLineTime o α lam f ξ s₀) :=
    Ioo_mem_nhds (hmono ha hs₀ (by linarith)) (hmono hs₀ hb (by linarith))
  refine Filter.mem_of_superset hIoo (Ioo_subset_Icc_self.trans ?_)
  exact (convex_probSphereLineImage o hα lam f ξ).ordConnected.out
    ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩

/-- Inverse quadrature map $\tau = T^{-1} : I \to J$ solving `IsTauODE`, defaulting to `0`
outside `probSphereLineImage o α lam f ξ`. -/
def probSphereLineTau [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) : ℝ :=
  @dite _ (t ∈ probSphereLineImage o α lam f ξ) (Classical.propDecidable _)
    (fun ht ↦ Classical.choose ht) (fun _ ↦ 0)

theorem probSphereLineTau_mem [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t ∈ probSphereLineImage o α lam f ξ) :
    probSphereLineTau o α lam f ξ t ∈ probSphereLineDomain f ξ ∧
      probSphereLineTime o α lam f ξ (probSphereLineTau o α lam f ξ t) = t := by
  classical
  simp only [probSphereLineTau, ht, ↓reduceDIte]
  exact Classical.choose_spec ht

theorem probSphereLineTau_time [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    probSphereLineTau o α lam f ξ (probSphereLineTime o α lam f ξ s) = s := by
  have ht : probSphereLineTime o α lam f ξ s ∈ probSphereLineImage o α lam f ξ := ⟨s, hs, rfl⟩
  have hspec := probSphereLineTau_mem o α lam f ξ ht
  exact (strictMonoOn_probSphereLineTime o hα lam f ξ).injOn hspec.1 hs hspec.2

@[simp, grind =]
theorem probSphereLineTau_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    probSphereLineTau o α lam f ξ 0 = 0 := by
  nth_rw 1 [← probSphereLineTime_zero o α lam f ξ]
  exact probSphereLineTau_time o hα lam f ξ (zero_mem_probSphereLineDomain f ξ)

theorem continuousAt_probSphereLineTau [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {t₀ : ℝ} (ht₀ : t₀ ∈ probSphereLineImage o α lam f ξ) :
    ContinuousAt (probSphereLineTau o α lam f ξ) t₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hs₀, hTs₀⟩ := probSphereLineTau_mem o α lam f ξ ht₀
  set s₀ := probSphereLineTau o α lam f ξ t₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_probSphereLineDomain f ξ) s₀ hs₀
  set η := min (δ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  have ha : s₀ - η ∈ probSphereLineDomain f ξ :=
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, show s₀ - η - s₀ = -η by ring, abs_neg, abs_of_pos hη]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
  have hb : s₀ + η ∈ probSphereLineDomain f ξ :=
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, show s₀ + η - s₀ = η by ring, abs_of_pos hη]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
  have hmono := strictMonoOn_probSphereLineTime o hα lam f ξ
  set Ta := probSphereLineTime o α lam f ξ (s₀ - η)
  set Tb := probSphereLineTime o α lam f ξ (s₀ + η)
  have hTa : Ta < t₀ := hTs₀ ▸ hmono ha hs₀ (by linarith)
  have hTb : t₀ < Tb := hTs₀ ▸ hmono hs₀ hb (by linarith)
  refine ⟨min (t₀ - Ta) (Tb - t₀), lt_min (sub_pos.mpr hTa) (sub_pos.mpr hTb), fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hlt1 : Ta < t := by linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).1]
  have hlt2 : t < Tb := by linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).2]
  have ht_img : t ∈ probSphereLineImage o α lam f ξ :=
    (convex_probSphereLineImage o hα lam f ξ).ordConnected.out ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      ⟨hlt1.le, hlt2.le⟩
  obtain ⟨hs_t, hTs_t⟩ := probSphereLineTau_mem o α lam f ξ ht_img
  have h1 : s₀ - η < probSphereLineTau o α lam f ξ t :=
    (hmono.lt_iff_lt ha hs_t).mp (hTs_t.symm ▸ hlt1)
  have h2 : probSphereLineTau o α lam f ξ t < s₀ + η :=
    (hmono.lt_iff_lt hs_t hb).mp (hTs_t.symm ▸ hlt2)
  exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)).le

theorem hasDerivAt_probSphereLineTau [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t ∈ probSphereLineImage o α lam f ξ) :
    HasDerivAt (probSphereLineTau o α lam f ξ)
      (probSphereLineQuadFactor o α lam f ξ (probSphereLineTau o α lam f ξ t)) t := by
  obtain ⟨hs, _⟩ := probSphereLineTau_mem o α lam f ξ ht
  have hfg : ∀ᶠ y in 𝓝 t,
      probSphereLineTime o α lam f ξ (probSphereLineTau o α lam f ξ y) = y := by
    filter_upwards [(isOpen_probSphereLineImage o hα lam f ξ).mem_nhds ht] with y hy
    exact (probSphereLineTau_mem o α lam f ξ hy).2
  exact HasDerivAt.of_local_left_inverse
    (continuousAt_probSphereLineTau o hα lam f ξ ht)
    (hasDerivAt_probSphereLineTime o hα lam f ξ hs)
    (sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ _)).ne'
    hfg

theorem deriv_probSphereLineTau_of_mem [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t ∈ probSphereLineImage o α lam f ξ) :
    deriv (probSphereLineTau o α lam f ξ) t =
      probSphereLineQuadFactor o α lam f ξ (probSphereLineTau o α lam f ξ t) :=
  (hasDerivAt_probSphereLineTau o hα lam f ξ ht).deriv

theorem isTauODE_probSphereLineTau [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    IsTauODE o α lam f ξ (probSphereLineTau o α lam f ξ) (probSphereLineImage o α lam f ξ) ∧
      ∀ t ∈ probSphereLineImage o α lam f ξ,
        (probSphereProjFactor o α lam f ξ (probSphereLineTau o α lam f ξ t)) ^ 2 *
          deriv (probSphereLineTau o α lam f ξ) t = 1 := by
  let J := probSphereLineDomain f ξ
  let I := probSphereLineImage o α lam f ξ
  let τ := probSphereLineTau o α lam f ξ
  let c := probSphereProjFactor o α lam f ξ
  let N := probSphereLineNormPow o α lam f ξ
  let C := probSphereLineCross o α lam f ξ
  let F := probSphereLineQuadFactor o α lam f ξ
  have hI_open : IsOpen I := isOpen_probSphereLineImage o hα lam f ξ
  have hF_cd : ContDiffOn ℝ ∞ F J :=
    ((contDiffOn_probSphereProjFactor o hα lam f ξ).pow 2).inv
      fun s _ ↦ (sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ s)).ne'
  have hτ_diff : DifferentiableOn ℝ τ I := fun t ht ↦
    (hasDerivAt_probSphereLineTau o hα lam f ξ ht).differentiableAt.differentiableWithinAt
  have hτ_cont : ContDiffOn ℝ 0 τ I :=
    contDiffOn_zero.mpr (fun t ht ↦
      (continuousAt_probSphereLineTau o hα lam f ξ ht).continuousWithinAt)
  have hmaps : Set.MapsTo τ I J := fun t ht ↦ (probSphereLineTau_mem o α lam f ξ ht).1
  have hderiv_eq : ∀ t ∈ I, deriv τ t = F (τ t) :=
    fun t ht ↦ (hasDerivAt_probSphereLineTau o hα lam f ξ ht).deriv
  have hτ_c1 : ContDiffOn ℝ 1 τ I := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    refine ⟨hτ_diff, fun h ↦ absurd h (by simp), ?_⟩
    exact ((hF_cd.of_le (by simp)).comp hτ_cont hmaps).congr fun t ht ↦ hderiv_eq t ht
  have hτ_c2 : ContDiffOn ℝ 2 τ I := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    refine ⟨hτ_diff, fun h ↦ absurd h (by simp), ?_⟩
    exact ((hF_cd.of_le (by simp)).comp hτ_c1 hmaps).congr fun t ht ↦ hderiv_eq t ht
  have hF_deriv : ∀ s ∈ J, HasDerivAt F (2 * (C s / N s) * F s) s := by
    intro s hs
    have hc := hasDerivAt_probSphereProjFactor o hα lam f ξ hs
    have hcsq := hc.pow 2
    have hinv := hcsq.inv (sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ s)).ne'
    refine hinv.congr_deriv ?_
    have hc_ne : c s ≠ 0 := (probSphereProjFactor_pos o hα lam f ξ s).ne'
    simp only [F, probSphereLineQuadFactor_def, Pi.pow_apply, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, C, N]
    field_simp [hc_ne]
  have hode : ∀ t ∈ I, deriv (deriv τ) t = 2 * (C (τ t) / N (τ t)) * (deriv τ t) ^ 2 := by
    intro t ht
    have hs := (probSphereLineTau_mem o α lam f ξ ht).1
    have hdτ := hasDerivAt_probSphereLineTau o hα lam f ξ ht
    have hcomp := (hF_deriv (τ t) hs).comp t hdτ
    have hev : (fun u ↦ F (τ u)) =ᶠ[𝓝 t] deriv τ := by
      filter_upwards [hI_open.mem_nhds ht] with u hu
      exact (hderiv_eq u hu).symm
    have hd2 := hcomp.congr_of_eventuallyEq hev.symm
    rw [hd2.deriv, hderiv_eq t ht]
    ring
  refine ⟨(isTauODE_iff_probSphereLine o α lam f ξ τ I).mpr
    ⟨fun t ht ↦ hτ_c2.contDiffAt (hI_open.mem_nhds ht), zero_mem_probSphereLineImage o α lam f ξ,
      probSphereLineTau_zero o hα lam f ξ, ?_, fun t ht ↦ hmaps ht, hode⟩, fun t ht ↦ ?_⟩
  · rw [hderiv_eq 0 (zero_mem_probSphereLineImage o α lam f ξ)]
    dsimp only [τ, F]
    rw [probSphereLineTau_zero o hα lam f ξ, probSphereLineQuadFactor_zero o hα lam f ξ]
  · change c (τ t) ^ 2 * deriv τ t = 1
    rw [hderiv_eq t ht]
    change c (τ t) ^ 2 * ((c (τ t)) ^ 2)⁻¹ = 1
    exact mul_inv_cancel₀ (sq_pos_of_pos (probSphereProjFactor_pos o hα lam f ξ _)).ne'

/-- **Theorem 4.9 (Quadrature existence).** For any $\alpha \neq 1$, $f \in S_\alpha$, and
$\xi \in C^\infty(M)$, there exists an open convex interval $I$ containing $0$ and a solution
$\tau$ to `IsTauODE` on $I$ satisfying $c(\tau(t))^2 \dot{\tau}(t) = 1$. -/
theorem exists_isTauODE [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ), IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsTauODE o α lam f ξ τ J ∧
      ∀ t ∈ J, (probSphereProjFactor o α lam f ξ (τ t)) ^ 2 * deriv τ t = 1 :=
  ⟨probSphereLineImage o α lam f ξ, probSphereLineTau o α lam f ξ,
    isOpen_probSphereLineImage o hα lam f ξ, convex_probSphereLineImage o hα lam f ξ,
    zero_mem_probSphereLineImage o α lam f ξ, isTauODE_probSphereLineTau o hα lam f ξ⟩

end QuadratureExistence

end Papers.arxiv_2508_00371
