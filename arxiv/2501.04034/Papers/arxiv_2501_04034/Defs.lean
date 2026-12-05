module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Belal A. Alashqar,
   Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev, "Mirror Descent Methods with Weighting
   Scheme for Outputs for Constrained Variational Inequality Problems", arXiv:2501.04034,
   https://arxiv.org/abs/2501.04034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.EquilibriumProblem.Defs
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fundamentals for Weighted Mirror Descent on Variational Inequalities

Foundational definitions and analytic inequalities from Section 2 and the problem setup of
Section 3 of Alkousa, Alashqar, Stonyakin, Nabhani, and Ablaev (`arXiv:2501.04034`), formulated
on canonical `Mathlib` and `PaperLib` carriers (`StrongDual ℝ E`, `bregmanDivergence`,
`Optimization.variationalInequalitySet`, `Optimization.IsDualMonotoneOn`).

## Main declarations

- `Papers.arxiv_2501_04034.IsDeltaMonotoneOn`: `δ`-monotone dual-valued operators on `Q`,
  with specialization to monotone operators (`δ = 0`, equivalent to
  `Optimization.IsDualMonotoneOn`).
- `Papers.arxiv_2501_04034.IsBoundedOpOn`: dual-norm boundedness `‖F x‖ ≤ L_F` on `Q`.
- `Papers.arxiv_2501_04034.three_points_identity`,
  `Papers.arxiv_2501_04034.fenchel_young_dual_norm`,
  `Papers.arxiv_2501_04034.bregmanDivergence_ge_strongConvex`: Chen–Teboulle three-point
  identity, dual-norm Fenchel–Young inequality, and strong-convexity lower bound.
- `Papers.arxiv_2501_04034.IsMintyVISol`, `Papers.arxiv_2501_04034.IsStampacchiaVISol`,
  `Papers.arxiv_2501_04034.isMintyVISol_iff_isStampacchiaVISol`,
  `Papers.arxiv_2501_04034.IsEpsVISol`, `Papers.arxiv_2501_04034.restrictedGap`: Minty and
  Stampacchia variational inequalities, Minty equivalence, approximate `ε`-solutions, and the
  restricted gap function.
- Harmonic, square-root, and real-power partial sum bounds used for convergence rates.

## Source correspondence

Read against `main_old.tex` (`arXiv:2501.04034`):

- Section 2 (`\label{sect_basics}`, lines 92–141): `IsDeltaMonotoneOn`,
  `IsBoundedOpOn`, `three_points_identity`,
  `fenchel_young_dual_norm`,
  `bregmanDivergence_ge_strongConvex`.
- Section 3 (`\label{sectinMirror}`, lines 144–200): `IsMintyVISol`, `IsStampacchiaVISol`,
  `IsEpsVISol`, `restrictedGap`.
- Auxiliary sum estimates from lines 357–359, 364, 394, 421–426.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2501_04034

section OperatorsAndInequalities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator `F : E → StrongDual ℝ E` is `δ`-monotone on `Q : Set E` if
`-δ ≤ (F y - F x) (y - x)` for all `x, y ∈ Q`. -/
def IsDeltaMonotoneOn (Q : Set E) (δ : ℝ) (F : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, -δ ≤ (F y - F x) (y - x)

/-- Definitional unfolding of `IsDeltaMonotoneOn`. -/
theorem isDeltaMonotoneOn_def (Q : Set E) (δ : ℝ) (F : E → StrongDual ℝ E) :
    IsDeltaMonotoneOn Q δ F = (∀ x ∈ Q, ∀ y ∈ Q, -δ ≤ (F y - F x) (y - x)) :=
  (rfl)

/-- Logical equivalence unfolding `IsDeltaMonotoneOn`. -/
@[simp, grind =]
lemma isDeltaMonotoneOn_iff {Q : Set E} {δ : ℝ} {F : E → StrongDual ℝ E} :
    IsDeltaMonotoneOn Q δ F ↔ ∀ x ∈ Q, ∀ y ∈ Q, -δ ≤ (F y - F x) (y - x) :=
  Iff.rfl

/-- Evaluation inequality for a `δ`-monotone operator in the difference form used by mirror
descent: `F x (y - x) - δ ≤ F y (y - x)`. -/
theorem IsDeltaMonotoneOn.sub_le {Q : Set E} {δ : ℝ} {F : E → StrongDual ℝ E}
    (hF : IsDeltaMonotoneOn Q δ F) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    F x (y - x) - δ ≤ F y (y - x) := by
  have h := hF x hx y hy
  simp only [sub_apply] at h
  linarith

/-- At `δ = 0`, `IsDeltaMonotoneOn Q 0 F` coincides with `PaperLib.Optimization.IsDualMonotoneOn
Q F`. -/
theorem isDeltaMonotoneOn_zero_iff_isDualMonotoneOn {Q : Set E} {F : E → StrongDual ℝ E} :
    IsDeltaMonotoneOn Q 0 F ↔ PaperLib.Optimization.IsDualMonotoneOn Q F := by
  rw [isDeltaMonotoneOn_iff, PaperLib.Optimization.isDualMonotoneOn_iff]
  simp only [neg_zero]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- An operator `F : E → StrongDual ℝ E` is bounded by `L_F` on `Q` if `‖F x‖ ≤ L_F` for all
`x ∈ Q`. -/
def IsBoundedOpOn (Q : Set E) (L_F : ℝ) (F : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ Q, ‖F x‖ ≤ L_F

/-- Definitional unfolding of `IsBoundedOpOn`. -/
theorem isBoundedOpOn_def (Q : Set E) (L_F : ℝ) (F : E → StrongDual ℝ E) :
    IsBoundedOpOn Q L_F F = (∀ x ∈ Q, ‖F x‖ ≤ L_F) :=
  (rfl)

/-- Logical equivalence unfolding `IsBoundedOpOn`. -/
@[simp, grind =]
lemma isBoundedOpOn_iff {Q : Set E} {L_F : ℝ} {F : E → StrongDual ℝ E} :
    IsBoundedOpOn Q L_F F ↔ ∀ x ∈ Q, ‖F x‖ ≤ L_F :=
  Iff.rfl

/-- Norm bound extracted from `IsBoundedOpOn`. -/
theorem IsBoundedOpOn.norm_le {Q : Set E} {L_F : ℝ} {F : E → StrongDual ℝ E}
    (hF : IsBoundedOpOn Q L_F F) {x : E} (hx : x ∈ Q) : ‖F x‖ ≤ L_F :=
  hF x hx

/-- **Chen–Teboulle three-point identity**: for any potential `ψ : E → ℝ` and points `a, b, c : E`,
`(fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) = D_ψ(c, a) + D_ψ(a, b) - D_ψ(c, b)`. -/
theorem three_points_identity (ψ : E → ℝ) (a b c : E) :
    (fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) =
      bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b := by
  have h := bregmanDivergence_three_point ψ c a b
  simp only [sub_apply] at h ⊢
  linarith

/-- **Fenchel–Young dual-norm inequality**: for any continuous linear functional
`a : StrongDual ℝ E`, primal vector `b : E`, and scalar `0 < lam`,
`a b ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2`. -/
theorem fenchel_young_dual_norm (a : StrongDual ℝ E) (b : E) {lam : ℝ} (hlam : 0 < lam) :
    a b ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 := by
  have hop : a b ≤ ‖a‖ * ‖b‖ := by
    calc
      a b ≤ |a b| := le_abs_self _
      _ = ‖a b‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖a‖ * ‖b‖ := a.le_opNorm b
  have hsq : 0 ≤ (‖a‖ - lam * ‖b‖) ^ 2 := sq_nonneg _
  have hquad : ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 := by
    rw [← sub_nonneg]
    have hdiv :
        ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 - ‖a‖ * ‖b‖ =
          (‖a‖ - lam * ‖b‖) ^ 2 / (2 * lam) := by
      field_simp [hlam.ne']
      ring
    rw [hdiv]
    exact div_nonneg hsq (by positivity)
  exact hop.trans hquad

/-- Strong-convexity quadratic lower bound on the Bregman divergence `bregmanDivergence ψ x y`. -/
theorem bregmanDivergence_ge_strongConvex {Q : Set E} {ψ : E → ℝ} {σ : ℝ}
    (hψ : StrongConvexOn Q σ ψ) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hdiff : DifferentiableAt ℝ ψ y) :
    σ / 2 * ‖y - x‖ ^ 2 ≤ bregmanDivergence ψ x y := by
  rw [norm_sub_rev y x]
  exact Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hx hy hdiff

end OperatorsAndInequalities

section VariationalInequalityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minty (weak) variational inequality solution on `Q`: `xStar ∈ Q` satisfies
`F x (xStar - x) ≤ 0` for all `x ∈ Q`. -/
def IsMintyVISol (Q : Set E) (F : E → StrongDual ℝ E) (xStar : E) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, F x (xStar - x) ≤ 0

/-- Definitional unfolding of `IsMintyVISol`. -/
theorem isMintyVISol_def (Q : Set E) (F : E → StrongDual ℝ E) (xStar : E) :
    IsMintyVISol Q F xStar = (xStar ∈ Q ∧ ∀ x ∈ Q, F x (xStar - x) ≤ 0) :=
  (rfl)

/-- Logical equivalence unfolding `IsMintyVISol`. -/
@[simp, grind =]
lemma isMintyVISol_iff {Q : Set E} {F : E → StrongDual ℝ E} {xStar : E} :
    IsMintyVISol Q F xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, F x (xStar - x) ≤ 0 :=
  Iff.rfl

/-- Stampacchia (strong) variational inequality solution on `Q`: `xStar ∈ Q` satisfies
`F xStar (xStar - x) ≤ 0` for all `x ∈ Q`. -/
def IsStampacchiaVISol (Q : Set E) (F : E → StrongDual ℝ E) (xStar : E) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, F xStar (xStar - x) ≤ 0

/-- Definitional unfolding of `IsStampacchiaVISol`. -/
theorem isStampacchiaVISol_def (Q : Set E) (F : E → StrongDual ℝ E) (xStar : E) :
    IsStampacchiaVISol Q F xStar = (xStar ∈ Q ∧ ∀ x ∈ Q, F xStar (xStar - x) ≤ 0) :=
  (rfl)

/-- Logical equivalence unfolding `IsStampacchiaVISol`. -/
@[simp, grind =]
lemma isStampacchiaVISol_iff {Q : Set E} {F : E → StrongDual ℝ E} {xStar : E} :
    IsStampacchiaVISol Q F xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, F xStar (xStar - x) ≤ 0 :=
  Iff.rfl

/-- Identification of `IsStampacchiaVISol Q F xStar` with membership in
`PaperLib.Optimization.variationalInequalitySet Q F`. -/
theorem isStampacchiaVISol_iff_mem_variationalInequalitySet {Q : Set E}
    {F : E → StrongDual ℝ E} {xStar : E} :
    IsStampacchiaVISol Q F xStar ↔
      xStar ∈ PaperLib.Optimization.variationalInequalitySet Q F := by
  rw [isStampacchiaVISol_iff, PaperLib.Optimization.mem_variationalInequalitySet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hneg : x - xStar = -(xStar - x) := by abel
  rw [hneg, map_neg, neg_nonneg]

/-- Minty's equivalence: for a continuous monotone operator `F` on a convex set `Q`, Minty and
Stampacchia variational inequality solutions coincide. -/
theorem isMintyVISol_iff_isStampacchiaVISol {Q : Set E} (hQ : Convex ℝ Q)
    {F : E → StrongDual ℝ E} (hcont : ContinuousOn F Q) (hmono : IsDeltaMonotoneOn Q 0 F)
    {xStar : E} :
    IsMintyVISol Q F xStar ↔ IsStampacchiaVISol Q F xStar := by
  have hmono' : PaperLib.Optimization.IsDualMonotoneOn Q F :=
    isDeltaMonotoneOn_zero_iff_isDualMonotoneOn.mp hmono
  rw [isMintyVISol_iff, isStampacchiaVISol_iff]
  refine and_congr_right fun hxStar ↦ ?_
  have hm := PaperLib.Optimization.mem_variationalInequalitySet_iff_minty hQ hcont hmono' hxStar
  have hcongr :
      (∀ x ∈ Q, 0 ≤ F xStar (x - xStar)) ↔ (∀ x ∈ Q, F xStar (xStar - x) ≤ 0) := by
    refine forall₂_congr fun x _ ↦ ?_
    rw [show x - xStar = -(xStar - x) by abel, map_neg, neg_nonneg]
  have hcongr2 :
      (∀ x ∈ Q, 0 ≤ F x (x - xStar)) ↔ (∀ x ∈ Q, F x (xStar - x) ≤ 0) := by
    refine forall₂_congr fun x _ ↦ ?_
    rw [show x - xStar = -(xStar - x) by abel, map_neg, neg_nonneg]
  exact hcongr2.symm.trans (hm.symm.trans hcongr)

/-- An approximate `ε`-solution of the Minty variational inequality on `Q`: `xHat ∈ Q` satisfies
`F x (xHat - x) ≤ ε` for all `x ∈ Q`. -/
def IsEpsVISol (Q : Set E) (F : E → StrongDual ℝ E) (ε : ℝ) (xHat : E) : Prop :=
  xHat ∈ Q ∧ ∀ x ∈ Q, F x (xHat - x) ≤ ε

/-- Definitional unfolding of `IsEpsVISol`. -/
theorem isEpsVISol_def (Q : Set E) (F : E → StrongDual ℝ E) (ε : ℝ) (xHat : E) :
    IsEpsVISol Q F ε xHat = (xHat ∈ Q ∧ ∀ x ∈ Q, F x (xHat - x) ≤ ε) :=
  (rfl)

/-- Logical equivalence unfolding `IsEpsVISol`. -/
@[simp, grind =]
lemma isEpsVISol_iff {Q : Set E} {F : E → StrongDual ℝ E} {ε : ℝ} {xHat : E} :
    IsEpsVISol Q F ε xHat ↔ xHat ∈ Q ∧ ∀ x ∈ Q, F x (xHat - x) ≤ ε :=
  Iff.rfl

/-- The restricted gap (merit) function `Gap(xHat) = sup_{u ∈ Q} F u (xHat - u)`. Guarded by
compactness and continuity in downstream API lemmas so `sSup` attains its maximum. -/
noncomputable def restrictedGap (Q : Set E) (F : E → StrongDual ℝ E) (xHat : E) : ℝ :=
  sSup ((fun u : E ↦ F u (xHat - u)) '' Q)

/-- Definitional unfolding of `restrictedGap`. -/
theorem restrictedGap_def (Q : Set E) (F : E → StrongDual ℝ E) (xHat : E) :
    restrictedGap Q F xHat = sSup ((fun u : E ↦ F u (xHat - u)) '' Q) :=
  (rfl)

private lemma continuousOn_gapIntegrand {Q : Set E} {F : E → StrongDual ℝ E} (xHat : E)
    (hF : ContinuousOn F Q) :
    ContinuousOn (fun u : E ↦ F u (xHat - u)) Q :=
  hF.clm_apply (continuous_const.sub continuous_id).continuousOn

/-- On a compact set `Q`, a continuous dual operator `F` yields a bounded-above gap image. -/
theorem bddAbove_restrictedGap_image {Q : Set E} {F : E → StrongDual ℝ E} (xHat : E)
    (hQ : IsCompact Q) (hF : ContinuousOn F Q) :
    BddAbove ((fun u : E ↦ F u (xHat - u)) '' Q) :=
  (hQ.image_of_continuousOn (continuousOn_gapIntegrand xHat hF)).bddAbove

/-- Pointwise evaluation is bounded above by `restrictedGap` when `Q` is compact and `F` is
continuous on `Q`. -/
theorem le_restrictedGap {Q : Set E} {F : E → StrongDual ℝ E} (xHat : E)
    (hQ : IsCompact Q) (hF : ContinuousOn F Q) {u : E} (hu : u ∈ Q) :
    F u (xHat - u) ≤ restrictedGap Q F xHat := by
  rw [restrictedGap_def]
  exact le_csSup (bddAbove_restrictedGap_image xHat hQ hF) ⟨u, hu, rfl⟩

/-- On a nonempty compact set `Q` with continuous `F`, `restrictedGap` is attained at some point
`u₀ ∈ Q`. -/
theorem exists_mem_restrictedGap_eq {Q : Set E} {F : E → StrongDual ℝ E} (xHat : E)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hF : ContinuousOn F Q) :
    ∃ u₀ ∈ Q, F u₀ (xHat - u₀) = restrictedGap Q F xHat := by
  obtain ⟨u₀, hu₀, hmax⟩ :=
    hQ_comp.exists_isMaxOn hQ_ne (continuousOn_gapIntegrand xHat hF)
  refine ⟨u₀, hu₀, le_antisymm (le_restrictedGap xHat hQ_comp hF hu₀) ?_⟩
  rw [restrictedGap_def]
  refine csSup_le (hQ_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

/-- Characterization of `restrictedGap Q F xHat ≤ r` on a nonempty compact set `Q` with continuous
`F`. -/
theorem restrictedGap_le_iff {Q : Set E} {F : E → StrongDual ℝ E} {xHat : E} {r : ℝ}
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hF : ContinuousOn F Q) :
    restrictedGap Q F xHat ≤ r ↔ ∀ u ∈ Q, F u (xHat - u) ≤ r := by
  refine ⟨fun h u hu ↦ (le_restrictedGap xHat hQ_comp hF hu).trans h, fun h ↦ ?_⟩
  rw [restrictedGap_def]
  refine csSup_le (hQ_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Strict characterization of `restrictedGap Q F xHat < r` on a nonempty compact set `Q` with
continuous `F`. -/
theorem restrictedGap_lt_iff {Q : Set E} {F : E → StrongDual ℝ E} {xHat : E} {r : ℝ}
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hF : ContinuousOn F Q) :
    restrictedGap Q F xHat < r ↔ ∀ u ∈ Q, F u (xHat - u) < r := by
  constructor
  · intro h u hu
    exact (le_restrictedGap xHat hQ_comp hF hu).trans_lt h
  · intro h
    obtain ⟨u₀, hu₀, heq⟩ := exists_mem_restrictedGap_eq xHat hQ_comp hQ_ne hF
    rw [← heq]
    exact h u₀ hu₀

/-- On a compact set `Q` with continuous `F`, a point `xHat ∈ Q` is an `ε`-solution iff
`restrictedGap Q F xHat ≤ ε`. -/
theorem isEpsVISol_iff_restrictedGap_le {Q : Set E} {F : E → StrongDual ℝ E} {ε : ℝ}
    {xHat : E} (hxHat : xHat ∈ Q) (hQ_comp : IsCompact Q) (hF : ContinuousOn F Q) :
    IsEpsVISol Q F ε xHat ↔ restrictedGap Q F xHat ≤ ε := by
  rw [isEpsVISol_iff, restrictedGap_le_iff hQ_comp ⟨xHat, hxHat⟩ hF]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxHat, h⟩⟩

end VariationalInequalityDefs

section AnalyticSums

/-- Harmonic upper bound `∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N`. -/
theorem sum_Icc_inv_le_one_add_log (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have heq : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) = ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [heq]
  exact harmonic_le_one_add_log N

/-- Lower bound `2 * Real.sqrt (N + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹`. -/
theorem two_mul_sqrt_sub_le_sum_inv_sqrt (N : ℕ) :
    2 * Real.sqrt ((N : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn1 : (0 : ℝ) < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdiff :
        2 * (Real.sqrt (n + 2 : ℝ) - Real.sqrt (n + 1 : ℝ)) ≤ (Real.sqrt (n + 1 : ℝ))⁻¹ := by
      have hmul :
          (Real.sqrt (n + 2 : ℝ) - Real.sqrt (n + 1 : ℝ)) *
              (Real.sqrt (n + 2 : ℝ) + Real.sqrt (n + 1 : ℝ)) = 1 := by
        have hs1 : Real.sqrt (n + 1 : ℝ) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (n + 2 : ℝ) ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
        linarith [show (Real.sqrt (n + 2 : ℝ) - Real.sqrt (n + 1 : ℝ)) *
            (Real.sqrt (n + 2 : ℝ) + Real.sqrt (n + 1 : ℝ)) =
            Real.sqrt (n + 2 : ℝ) ^ 2 - Real.sqrt (n + 1 : ℝ) ^ 2 by ring]
      have hsum_pos : 2 * Real.sqrt (n + 1 : ℝ) ≤
          Real.sqrt (n + 2 : ℝ) + Real.sqrt (n + 1 : ℝ) := by
        have hle : Real.sqrt (n + 1 : ℝ) ≤ Real.sqrt (n + 2 : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hdiv :
          Real.sqrt (n + 2 : ℝ) - Real.sqrt (n + 1 : ℝ) =
            1 / (Real.sqrt (n + 2 : ℝ) + Real.sqrt (n + 1 : ℝ)) :=
        eq_one_div_of_mul_eq_one_left hmul
      rw [hdiv, one_div]
      calc
        2 * (Real.sqrt (n + 2 : ℝ) + Real.sqrt (n + 1 : ℝ))⁻¹
            ≤ 2 * (2 * Real.sqrt (n + 1 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) hsum_pos) (by positivity)
        _ = (Real.sqrt (n + 1 : ℝ))⁻¹ := by
          field_simp [hn1.ne']
    push_cast at ih ⊢
    have hadd : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [hadd]
    linarith

/-- Strict upper bound `∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ < 2 * Real.sqrt N` for `1 ≤ N`. -/
theorem sum_inv_sqrt_lt_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ < 2 * Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, inv_one,
      mul_one]
    norm_num
  | succ n _ ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn1 : (0 : ℝ) < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hstep :
        (Real.sqrt (n + 1 : ℝ))⁻¹ ≤ 2 * (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ)) := by
      have hmul :
          (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ)) *
              (Real.sqrt (n + 1 : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have hs0 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
        have hs1 : Real.sqrt (n + 1 : ℝ) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
        linarith [show (Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt (n + 1 : ℝ) + Real.sqrt (n : ℝ)) =
            Real.sqrt (n + 1 : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 by ring]
      have hsum_le : Real.sqrt (n + 1 : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt (n + 1 : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hdiv :
          Real.sqrt (n + 1 : ℝ) - Real.sqrt (n : ℝ) =
            1 / (Real.sqrt (n + 1 : ℝ) + Real.sqrt (n : ℝ)) :=
        eq_one_div_of_mul_eq_one_left hmul
      rw [hdiv, one_div]
      calc
        (Real.sqrt (n + 1 : ℝ))⁻¹ = 2 * (2 * Real.sqrt (n + 1 : ℝ))⁻¹ := by
          field_simp [hn1.ne']
        _ ≤ 2 * (Real.sqrt (n + 1 : ℝ) + Real.sqrt (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) hsum_le) (by positivity)
    push_cast
    linarith

/-- Non-strict upper bound `∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ ≤ 2 * Real.sqrt N`. -/
theorem sum_inv_sqrt_le_two_mul_sqrt (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ ≤ 2 * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (sum_inv_sqrt_lt_two_mul_sqrt hN).le

/-- Elementary comparison `Real.sqrt N ≤ 2 * Real.sqrt 2 * (Real.sqrt (N + 1) - 1)` for `1 ≤ N`. -/
theorem sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt N ≤ 2 * Real.sqrt 2 * (Real.sqrt (N + 1) - 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) ≤ 7 * (N : ℝ) + 16 := by positivity
  have h2 : (16 * Real.sqrt (N + 1)) ^ 2 ≤ (7 * (N : ℝ) + 16) ^ 2 := by
    have hsq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    nlinarith [hN1]
  have h16 : 16 * Real.sqrt (N + 1) ≤ 7 * (N : ℝ) + 16 :=
    le_of_sq_le_sq h2 h1
  have hmain_sq : (Real.sqrt N) ^ 2 ≤ (2 * Real.sqrt 2 * (Real.sqrt (N + 1) - 1)) ^ 2 := by
    have hsN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
    have hsN1 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsN, hsN1, hs2, h16]
  have hpos_rhs : 0 ≤ 2 * Real.sqrt 2 * (Real.sqrt (N + 1) - 1) := by
    have hge1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) :=
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    positivity
  exact le_of_sq_le_sq hmain_sq hpos_rhs

/-- Integral-comparison lower bound on `∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m` for `0 ≤ m`:
`2 * (Real.sqrt N) ^ (m + 2) / (m + 2) ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m`. -/
theorem two_div_add_two_mul_rpow_le_sum_sqrt_rpow {m : ℝ} (hm : 0 ≤ m) (N : ℕ) :
    2 * (Real.sqrt N) ^ (m + 2) / (m + 2) ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m := by
  let p : ℝ := (m + 2) / 2
  have hp_ge : 1 ≤ p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by positivity
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      ((k : ℝ) ^ p - ((k : ℝ) - 1) ^ p) / p ≤ (Real.sqrt k) ^ m := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    let g : ℝ → ℝ := fun t ↦ t ^ p
    have hcont : ContinuousOn g (Set.Icc ((k : ℝ) - 1) k) :=
      Real.continuous_rpow_const (by linarith) |>.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo ((k : ℝ) - 1) k,
        HasDerivAt g (p * x ^ (p - 1)) x := fun x hx ↦ by
      have hx_pos : x ≠ 0 := by linarith [hx.1]
      exact Real.hasDerivAt_rpow_const (Or.inl hx_pos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ p * x ^ (p - 1))
      (by linarith : (k : ℝ) - 1 < k) hcont hderiv
    have hdiff_k : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
    rw [hdiff_k, div_one] at hslope
    have hcp : (g k - g ((k : ℝ) - 1)) / p = c ^ (p - 1) := by
      rw [← hslope]
      field_simp [hp_pos.ne']
    have hc_le : c ^ (p - 1) ≤ (k : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith [hc.1]) hc.2.le (by linarith)
    have hpow_eq : (k : ℝ) ^ (p - 1) = (Real.sqrt k) ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      dsimp [p]
      ring
    simpa [g, hcp, hpow_eq] using hc_le
  have hsum := Finset.sum_le_sum hstep
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ p - ((k : ℝ) - 1) ^ p) / p = (n : ℝ) ^ p / p := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty]
      rw [Real.zero_rpow hp_pos.ne', zero_div]
    | succ j ih =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast
      have hsub : (j : ℝ) + 1 - 1 = j := by ring
      rw [hsub]
      ring
  rw [htel N] at hsum
  have hN_eq : (N : ℝ) ^ p / p = 2 * (Real.sqrt N) ^ (m + 2) / (m + 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have h1 : (1 / 2 : ℝ) * (m + 2) = p := by dsimp [p]; ring
    rw [h1]
    dsimp [p]
    field_simp
  rwa [← hN_eq]

/-- Upper bound `∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ (Real.sqrt N) ^ (m + 1)`
for `1 ≤ m` and `1 ≤ N`. -/
theorem sum_sqrt_rpow_sub_one_le {m : ℝ} (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ (Real.sqrt N) ^ (m + 1) := by
  have hle : ∀ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ (Real.sqrt N) ^ (m - 1) := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hkN) (by linarith)
  have hsum := (Finset.sum_le_sum hle).trans_eq (by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hN_eq : (N : ℝ) * (Real.sqrt N) ^ (m - 1) = (Real.sqrt N) ^ (m + 1) := by
    nth_rw 1 [← Real.sq_sqrt hN_nonneg]
    rw [← Real.rpow_natCast (Real.sqrt N) 2, ← Real.rpow_add hsqrt_pos]
    congr 1
    norm_num
    ring
  rwa [← hN_eq]

/-- Upper bound for `0 ≤ m` and `1 ≤ N`:
`∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ 2 * (Real.sqrt N) ^ (m + 1)`. -/
theorem sum_sqrt_rpow_sub_one_le_of_nonneg {m : ℝ} (hm0 : 0 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ 2 * (Real.sqrt N) ^ (m + 1) := by
  have hle : ∀ k ∈ Finset.Icc 1 N,
      (Real.sqrt k) ^ (m - 1) ≤ (Real.sqrt N) ^ m * (Real.sqrt k)⁻¹ := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
    have h1 : (Real.sqrt k) ^ (m - 1) = (Real.sqrt k) ^ m * (Real.sqrt k)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsk_pos]
      ring_nf
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hkN) hm0) (by positivity)
  have hsum := (Finset.sum_le_sum hle).trans_eq (Finset.mul_sum _ _ _).symm
  have hinv := sum_inv_sqrt_le_two_mul_sqrt N
  have hmul :
      (Real.sqrt N) ^ m * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ ≤
        (Real.sqrt N) ^ m * (2 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have heq : (Real.sqrt N) ^ m * (2 * Real.sqrt N) = 2 * (Real.sqrt N) ^ (m + 1) := by
    nth_rw 2 [← Real.rpow_one (Real.sqrt N)]
    rw [mul_left_comm (Real.sqrt N ^ m) 2 _, ← Real.rpow_add hsqrt_pos]
  exact hsum.trans (hmul.trans_eq heq)

end AnalyticSums

end Papers.arxiv_2501_04034
