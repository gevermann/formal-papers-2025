module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, Savin Treanta, "Global Descent Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2507.22390 (v1), https://arxiv.org/abs/2507.22390v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22390.GlobalDescent

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Standing-Assumption Multi-Basin Multi-Objective Benchmarks

This module formalizes the complete standing-assumption bundle of *Global Descent Method for
Non-convex Multi-objective Optimization Problems* (`arXiv:2507.22390v1`) and constructs a smooth
non-convex multi-basin multi-objective benchmark on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`)
jointly inhabiting `IsStandingMOGDMSetup`, `IsCoordGapTau`, `IsMOGDFStrict`, and `IsMOGDF` for the
concrete exponential shaping family `expShaping`, under standard Lean axioms.

## Main declarations

- Standing-assumption bundle: `IsStandingMOGDMSetup`, `isStandingMOGDMSetup_def`,
  `isStandingMOGDMSetup_iff`, and projection lemmas (`one_le_dim`, `two_le_obj`, `isCompact`,
  `isConnected`, `interior_nonempty`, `contDiff`, `lip_pos`, `lip_bound`,
  `finite_localWeakEffValues`, `paretoSet_nonempty`, `paretoSet_subset_interior`).
- Intended-domain non-convex multi-basin witness: `exists_nonconvex_two_basin_standing_mogdf`.

## Source correspondence

Anchored to `MOGDM.tex` (`arXiv:2507.22390v1`):
- Assumptions 1–4 (`\label{assumption1}`–`\label{assumption4}`, lines 239, 261–283):
  `IsStandingMOGDMSetup`.
- Multi-objective global descent (`\label{def_mogdf}`, lines 305–318) and
  exponential shaping (Section 4, Eq. (15), lines 1182–1187):
  `exists_nonconvex_two_basin_standing_mogdf`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and
`Papers.arxiv_2507_22390.ErrataCounterexamples` for the standing-assumption counterexamples
accompanying the Section 3 statement repairs.
-/

@[expose] public section

namespace Papers.arxiv_2507_22390

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Standing-assumption bundle for multi-objective global descent -/

section StandingSetup

/-- Complete standing-assumption bundle for a multi-objective optimization problem on
`EuclideanSpace ℝ (Fin n)` with objective map `θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`, initial
point `z0`, and uniform Lipschitz constant `ℓ`. -/
def IsStandingMOGDMSetup {n m : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) : Prop :=
  (1 ≤ n ∧ 2 ≤ m) ∧
    (IsCompact (sublevelSet θ z0) ∧ IsConnected (sublevelSet θ z0) ∧
      (interior (sublevelSet θ z0)).Nonempty) ∧
    ((∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) ∧ 0 < ℓ ∧
      ∀ j, ∀ z₁ ∈ sublevelSet θ z0, ∀ z₂ ∈ sublevelSet θ z0, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖) ∧
    (localWeakEffValues (sublevelSet θ z0) θ).Finite ∧
    (Multiobjective.paretoSet (sublevelSet θ z0) θ).Nonempty ∧
      Multiobjective.paretoSet (sublevelSet θ z0) θ ⊆ interior (sublevelSet θ z0)

/-- Definitional equality for `IsStandingMOGDMSetup`. -/
theorem isStandingMOGDMSetup_def {n m : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    IsStandingMOGDMSetup θ z0 ℓ =
      ((1 ≤ n ∧ 2 ≤ m) ∧ (IsCompact (sublevelSet θ z0) ∧ IsConnected (sublevelSet θ z0) ∧
        (interior (sublevelSet θ z0)).Nonempty) ∧ ((∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) ∧ 0 < ℓ ∧
        ∀ j, ∀ z₁ ∈ sublevelSet θ z0, ∀ z₂ ∈ sublevelSet θ z0, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖) ∧
        (localWeakEffValues (sublevelSet θ z0) θ).Finite ∧
        (Multiobjective.paretoSet (sublevelSet θ z0) θ).Nonempty ∧
          Multiobjective.paretoSet (sublevelSet θ z0) θ ⊆ interior (sublevelSet θ z0)) := rfl

variable {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
  {z0 : EuclideanSpace ℝ (Fin n)} {ℓ : ℝ}

/-- Logical characterization of `IsStandingMOGDMSetup`. -/
@[simp, grind =]
theorem isStandingMOGDMSetup_iff :
    IsStandingMOGDMSetup θ z0 ℓ ↔
      (1 ≤ n ∧ 2 ≤ m) ∧ (IsCompact (sublevelSet θ z0) ∧ IsConnected (sublevelSet θ z0) ∧
        (interior (sublevelSet θ z0)).Nonempty) ∧ ((∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) ∧ 0 < ℓ ∧
        ∀ j, ∀ z₁ ∈ sublevelSet θ z0, ∀ z₂ ∈ sublevelSet θ z0, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖) ∧
        (localWeakEffValues (sublevelSet θ z0) θ).Finite ∧
        (Multiobjective.paretoSet (sublevelSet θ z0) θ).Nonempty ∧
          Multiobjective.paretoSet (sublevelSet θ z0) θ ⊆ interior (sublevelSet θ z0) := Iff.rfl

/-- Decision-space dimension bound `1 ≤ n` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.one_le_dim (h : IsStandingMOGDMSetup θ z0 ℓ) : 1 ≤ n := h.1.1
/-- Objective count bound `2 ≤ m` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.two_le_obj (h : IsStandingMOGDMSetup θ z0 ℓ) : 2 ≤ m := h.1.2
/-- Compactness of `sublevelSet θ z0` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.isCompact (h : IsStandingMOGDMSetup θ z0 ℓ) :
    IsCompact (sublevelSet θ z0) := h.2.1.1
/-- Connectedness of `sublevelSet θ z0` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.isConnected (h : IsStandingMOGDMSetup θ z0 ℓ) :
    IsConnected (sublevelSet θ z0) := h.2.1.2.1
/-- Nonemptiness of `interior (sublevelSet θ z0)` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.interior_nonempty (h : IsStandingMOGDMSetup θ z0 ℓ) :
    (interior (sublevelSet θ z0)).Nonempty := h.2.1.2.2
/-- Continuous differentiability of each coordinate objective from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.contDiff (h : IsStandingMOGDMSetup θ z0 ℓ) (j : Fin m) :
    ContDiff ℝ 1 (fun z ↦ θ z j) := h.2.2.1.1 j
/-- Strict positivity `0 < ℓ` of the Lipschitz constant from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.lip_pos (h : IsStandingMOGDMSetup θ z0 ℓ) : 0 < ℓ := h.2.2.1.2.1
/-- Coordinatewise `ℓ`-Lipschitz bound on `sublevelSet θ z0` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.lip_bound (h : IsStandingMOGDMSetup θ z0 ℓ) (j : Fin m)
    (z₁ : EuclideanSpace ℝ (Fin n)) (hz₁ : z₁ ∈ sublevelSet θ z0)
    (z₂ : EuclideanSpace ℝ (Fin n)) (hz₂ : z₂ ∈ sublevelSet θ z0) :
    |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖ := h.2.2.1.2.2 j z₁ hz₁ z₂ hz₂
/-- Finiteness of `localWeakEffValues (sublevelSet θ z0) θ` from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.finite_localWeakEffValues (h : IsStandingMOGDMSetup θ z0 ℓ) :
    (localWeakEffValues (sublevelSet θ z0) θ).Finite := h.2.2.2.1
/-- Nonemptiness of the global Pareto set from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.paretoSet_nonempty (h : IsStandingMOGDMSetup θ z0 ℓ) :
    (Multiobjective.paretoSet (sublevelSet θ z0) θ).Nonempty := h.2.2.2.2.1
/-- Interior containment of the global Pareto set from `IsStandingMOGDMSetup`. -/
theorem IsStandingMOGDMSetup.paretoSet_subset_interior (h : IsStandingMOGDMSetup θ z0 ℓ) :
    Multiobjective.paretoSet (sublevelSet θ z0) θ ⊆ interior (sublevelSet θ z0) := h.2.2.2.2.2

end StandingSetup

/-! ### Private planar double-well infrastructure -/

section DoubleWellBenchmark

private noncomputable def mkVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
@[simp] private lemma mkVec_zero (x y : ℝ) : mkVec x y 0 = x := rfl
@[simp] private lemma mkVec_one (x y : ℝ) : mkVec x y 1 = y := rfl
private lemma mkVec_eta (z : EuclideanSpace ℝ (Fin 2)) : mkVec (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl
private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]
private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma sq_sub_lt_of_mem_ball {z c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hz : z ∈ Metric.ball c r) : (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 < r ^ 2 := by
  have hd : ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hn := norm_sq_fin2 (z - c); simp only [PiLp.sub_apply] at hn; nlinarith [norm_nonneg (z - c)]
private lemma mem_ball_of_norm_sq_eq {w c : EuclideanSpace ℝ (Fin 2)} {t r : ℝ}
    (ht : 0 ≤ t) (htr : t < r) (hsq : (w 0 - c 0) ^ 2 + (w 1 - c 1) ^ 2 = t ^ 2) :
    w ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hn := norm_sq_fin2 (w - c); simp only [PiLp.sub_apply] at hn
  have heq : ‖w - c‖ = t := by nlinarith [norm_nonneg (w - c)]
  rwa [heq]
private lemma contDiff_sq : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
private lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y) y :=
  ((hasDerivAt_id y).fun_pow 2).congr_deriv (by simp)

private lemma star_of_antitone_monotone {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) {a b B : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hanti_d : ∀ s < a, deriv P s ≤ 0)
    (hmid : ∀ u ∈ Set.Icc a b, P u ≤ B) (hmono_d : ∀ s > b, 0 ≤ deriv P s) (x : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, P (t * x) ≤ max B (P x) := by
  rintro t ⟨ht0, ht1⟩; let u := t * x
  rcases lt_or_ge u a with hu_lt | hu_ge
  · have hx_le : x ≤ u := by
      have : x < 0 := by by_contra hnn; linarith [mul_nonneg ht0 (not_lt.mp hnn)]
      nlinarith
    have hanti : AntitoneOn P (Set.Iic a) :=
      antitoneOn_of_deriv_nonpos (convex_Iic a) hP.continuous.continuousOn
        (hP.differentiable one_ne_zero).differentiableOn fun s hs ↦ by
          rw [interior_Iic] at hs; exact hanti_d s hs
    exact (hanti (hx_le.trans hu_lt.le) hu_lt.le hx_le).trans (le_max_right _ _)
  · rcases le_or_gt u b with hu_leb | hu_gtb
    · exact (hmid u ⟨hu_ge, hu_leb⟩).trans (le_max_left _ _)
    · have hu_le_x : u ≤ x := by
        have : 0 < x := by
          by_contra hnp; linarith [mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.mp hnp)]
        nlinarith
      have hmono : MonotoneOn P (Set.Ici b) :=
        monotoneOn_of_deriv_nonneg (convex_Ici b) hP.continuous.continuousOn
          (hP.differentiable one_ne_zero).differentiableOn fun s hs ↦ by
            rw [interior_Ici] at hs; exact hmono_d s hs
      exact (hmono hu_gtb.le (hu_gtb.le.trans hu_le_x) hu_le_x).trans (le_max_right _ _)

private lemma continuous_mkVec {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t ↦ mkVec (f t) (g t)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> assumption)
private lemma contDiff_sep {P Q : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ P (z 0) + Q (z 1)) :=
  (hP.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
    (hQ.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
private lemma hasGradientAt_sep {P Q : ℝ → ℝ} {p' q' : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hP : HasDerivAt P p' (z 0)) (hQ : HasDerivAt Q q' (z 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ P (w 0) + Q (w 1)) (mkVec p' q') z := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ P (w 0))
      (p' • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z :=
    (hP.comp_hasFDerivAt z
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
      |>.congr_fderiv (by ext v; simp)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q (w 1))
      (q' • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z :=
    (hQ.comp_hasFDerivAt z
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
      |>.congr_fderiv (by ext v; simp)
  rw [hasGradientAt_iff_hasFDerivAt]; refine (h0.add h1).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_fin2, mkVec_zero, mkVec_one]; rfl

private def scaledObj (a₀ a₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![a₀ * F z, a₁ * F z]
private lemma scaledObj_coeff_pos {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (j : Fin 2) :
    0 < (![a₀, a₁] : Fin 2 → ℝ) j := by fin_cases j <;> assumption
private lemma scaledObj_apply_eq (a₀ a₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    scaledObj a₀ a₁ F z j = (![a₀, a₁] : Fin 2 → ℝ) j * F z := by fin_cases j <;> rfl
private lemma scaledObj_le_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} :
    scaledObj a₀ a₁ F z₁ ≤ scaledObj a₀ a₁ F z₂ ↔ F z₁ ≤ F z₂ :=
  ⟨fun h ↦ le_of_mul_le_mul_left (h 0) ha₀, fun h j ↦ by
    rw [scaledObj_apply_eq, scaledObj_apply_eq]
    exact mul_le_mul_of_nonneg_left h (scaledObj_coeff_pos ha₀ ha₁ j).le⟩
private lemma stronglyDominates_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} :
    Multiobjective.StronglyDominates (scaledObj a₀ a₁ F z₁) (scaledObj a₀ a₁ F z₂) ↔
      F z₁ < F z₂ := by
  rw [Multiobjective.stronglyDominates_iff]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (h 0) ha₀.le, fun h j ↦ by
    rw [scaledObj_apply_eq, scaledObj_apply_eq]
    exact mul_lt_mul_of_pos_left h (scaledObj_coeff_pos ha₀ ha₁ j)⟩
private lemma mem_sublevelSet_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z0 z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sublevelSet (scaledObj a₀ a₁ F) z0 ↔ F z ≤ F z0 := by
  rw [mem_sublevelSet_iff, scaledObj_le_iff ha₀ ha₁]
private lemma isComonotoneOn_scaledObj {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) (j₀ : Fin 2) :
    Multiobjective.IsComonotoneOn S (scaledObj a₀ a₁ F) j₀ := by
  refine Multiobjective.isComonotoneOn_iff.mpr fun u _ v _ huv j ↦ ?_
  rw [scaledObj_apply_eq, scaledObj_apply_eq] at huv ⊢
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left huv (scaledObj_coeff_pos ha₀ ha₁ j₀))
    (scaledObj_coeff_pos ha₀ ha₁ j).le
private lemma contDiff_scaledObj {a₀ a₁ : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin 2) : ContDiff ℝ 1 (fun z ↦ scaledObj a₀ a₁ F z j) := by
  have hfun : (fun z ↦ scaledObj a₀ a₁ F z j) = fun z ↦ (![a₀, a₁] : Fin 2 → ℝ) j * F z :=
    funext fun z ↦ scaledObj_apply_eq a₀ a₁ F z j
  rw [hfun]; exact contDiff_const.mul hF
private lemma gradient_scaledObj {a₀ a₁ : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F z) (j : Fin 2) :
    gradient (fun w ↦ scaledObj a₀ a₁ F w j) z = ((![a₀, a₁] : Fin 2 → ℝ) j) • gradient F z := by
  have hfun : (fun w ↦ scaledObj a₀ a₁ F w j) = fun w ↦ (![a₀, a₁] : Fin 2 → ℝ) j * F w :=
    funext fun w ↦ scaledObj_apply_eq a₀ a₁ F w j
  rw [hfun]; refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hF.hasGradientAt.hasFDerivAt.const_mul ((![a₀, a₁] : Fin 2 → ℝ) j)
private lemma isFritzJohnCritical_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F z) :
    IsFritzJohnCritical (scaledObj a₀ a₁ F) z ↔ gradient F z = 0 := by
  rw [isFritzJohnCritical_iff]; constructor
  · rintro ⟨η, hη_nn, hη_ne, hsum⟩
    rw [Fin.sum_univ_two, gradient_scaledObj hF 0, gradient_scaledObj hF 1,
      smul_smul, smul_smul, ← add_smul] at hsum
    have hpos : 0 < η 0 * (![a₀, a₁] : Fin 2 → ℝ) 0 + η 1 * (![a₀, a₁] : Fin 2 → ℝ) 1 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hη_ne; fin_cases k
      · have : 0 < η 0 := lt_of_le_of_ne (hη_nn 0) (Ne.symm hk)
        change 0 < η 0 * a₀ + η 1 * a₁; nlinarith [hη_nn 1]
      · have : 0 < η 1 := lt_of_le_of_ne (hη_nn 1) (Ne.symm hk)
        change 0 < η 0 * a₀ + η 1 * a₁; nlinarith [hη_nn 0]
    exact (smul_eq_zero.mp hsum).resolve_left hpos.ne'
  · intro h0
    refine ⟨![1, 0], fun k ↦ by fin_cases k <;> norm_num,
      fun h ↦ by have hc := congrFun h 0; norm_num at hc, ?_⟩
    rw [Fin.sum_univ_two, gradient_scaledObj hF 0, gradient_scaledObj hF 1, h0]; simp
private lemma mem_interior_sublevelSet_scaledObj_of_lt {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous F)
    {z0 z : EuclideanSpace ℝ (Fin 2)} (hlt : F z < F z0) :
    z ∈ interior (sublevelSet (scaledObj a₀ a₁ F) z0) :=
  interior_maximal (fun _ hw ↦ (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr (le_of_lt hw))
    (isOpen_lt hcont continuous_const) hlt

private lemma not_isLocallyWeaklyEfficient_of_eq_level_of_grad_ne_zero
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z0 z : EuclideanSpace ℝ (Fin 2)} (heq : F z = F z0) (hdiff : DifferentiableAt ℝ F z)
    (hg_ne : gradient F z ≠ 0) :
    ¬ Multiobjective.IsLocallyWeaklyEfficient
      (sublevelSet (scaledObj a₀ a₁ F) z0) (scaledObj a₀ a₁ F) z := by
  intro hloc
  obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  let g : EuclideanSpace ℝ (Fin 2) := gradient F z; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hγ : HasDerivAt (fun t : ℝ ↦ z - t • g) (-g) 0 := by
    convert (hasDerivAt_const (0 : ℝ) z).sub ((hasDerivAt_id (0 : ℝ)).smul_const g) using 2
    · rfl
    · rw [one_smul, zero_sub]
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (z - t • g)) (-‖g‖ ^ 2) 0 :=
    (hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)).congr_deriv
      (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq])
  have hneg : -‖g‖ ^ 2 < 0 := neg_neg_of_pos (sq_pos_of_pos hg_pos)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (F (z - (0 + t) • g) - F (z - (0 : ℝ) • g)) < 0 ∧ 0 < t ∧ t < r / (2 * ‖g‖) := by
    filter_upwards [hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      Ioo_mem_nhdsGT (div_pos hr (mul_pos two_pos hg_pos))] with t hs hb; exact ⟨hs, hb.1, hb.2⟩
  obtain ⟨t, hslope, ht_pos, ht_lt⟩ := hev.exists
  simp only [zero_add, zero_smul, sub_zero, smul_eq_mul] at hslope
  have hF_lt : F (z - t • g) < F z := by
    by_contra hge
    linarith [mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (by linarith [not_lt.mp hge] : 0 ≤ F (z - t • g) - F z)]
  have hw_sub : z - t • g ∈ sublevelSet (scaledObj a₀ a₁ F) z0 :=
    (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr (by linarith)
  have hw_ball : z - t • g ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - t • g - z = -(t • g) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖g‖ < r / (2 * ‖g‖) * ‖g‖ := mul_lt_mul_of_pos_right ht_lt hg_pos
    have h2 : r / (2 * ‖g‖) * ‖g‖ = r / 2 := by field_simp
    linarith [half_lt_self hr]
  exact hW.not_stronglyDominates ⟨hw_sub, hw_ball⟩
    ((stronglyDominates_scaledObj_iff ha₀ ha₁).mpr hF_lt)

private lemma exists_lip_on_subset_closedBall {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hsub : Ω ⊆ Metric.closedBall 0 R)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) :
    ∃ ℓ > 0, ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖ := by
  obtain ⟨ℓ, hℓ_pos, hgrad⟩ :=
    exists_grad_bound_of_compact_contDiff
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) hC1
  refine ⟨ℓ, hℓ_pos, fun j z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun z ↦ θ z j) := (hC1 j).differentiable one_ne_zero
  have hfderiv : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖fderiv ℝ (fun w ↦ θ w j) z‖ ≤ ℓ := fun z hz ↦ by
    rw [← toDual_gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
    exact hgrad j z hz
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff z) hfderiv (hsub hz₂) (hsub hz₁)

private lemma sq_star (y : ℝ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * y) ^ 2 ≤ y ^ 2 := fun t ht ↦ by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  calc (t * y) ^ 2 = t ^ 2 * y ^ 2 := by ring
    _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg y)
    _ = y ^ 2 := one_mul _

private lemma isStrictLocallyWeaklyEfficient_scaledObj_of_local_min
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {zDag : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hzDag_int : zDag ∈ interior Ω) (hr : 0 < r)
    (hstrict : ∀ z ∈ Metric.ball zDag r, z ≠ zDag → F zDag < F z) :
    IsStrictLocallyWeaklyEfficient Ω (scaledObj a₀ a₁ F) zDag := by
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior zDag hzDag_int
  let ρ := min r r₂; have hρ : 0 < ρ := lt_min hr hr₂
  rw [isStrictLocallyWeaklyEfficient_interior_iff hzDag_int]
  refine ⟨ρ, hρ, (Metric.ball_subset_ball (min_le_right r r₂)).trans (hball₂.trans interior_subset),
    isStrictWeaklyEfficient_iff.mpr ⟨Metric.mem_ball_self hρ, fun z hz hne ↦ ⟨0, ?_⟩⟩⟩
  change a₀ * F zDag < a₀ * F z
  exact mul_lt_mul_of_pos_left (hstrict z (Metric.ball_subset_ball (min_le_left r r₂) hz) hne) ha₀

private lemma isEfficient_scaledObj_of_forall_le
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {zStar : EuclideanSpace ℝ (Fin 2)}
    (hzStar : zStar ∈ Ω) (hmin : ∀ z ∈ Ω, F zStar ≤ F z) :
    Multiobjective.IsEfficient Ω (scaledObj a₀ a₁ F) zStar := by
  refine (isIdealSolution_iff.mpr ⟨hzStar, fun j z hz ↦ ?_⟩).isEfficient
  change scaledObj a₀ a₁ F zStar j ≤ scaledObj a₀ a₁ F z j
  rw [scaledObj_apply_eq, scaledObj_apply_eq]
  exact mul_le_mul_of_nonneg_left (hmin z hz) (scaledObj_coeff_pos ha₀ ha₁ j).le

private noncomputable def dwPoly (x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 3 / 3 - x ^ 2
private noncomputable def dwPot (z : EuclideanSpace ℝ (Fin 2)) : ℝ := dwPoly (z 0) + z 1 ^ 2
private lemma contDiff_dwPoly : ContDiff ℝ 1 dwPoly :=
  (((contDiff_id.pow 4).div_const 4).sub ((contDiff_id.pow 3).div_const 3)).sub (contDiff_id.pow 2)
private lemma contDiff_dwPot : ContDiff ℝ 1 dwPot := contDiff_sep contDiff_dwPoly contDiff_sq
private lemma hasDerivAt_dwPoly (x : ℝ) : HasDerivAt dwPoly (x * (x + 1) * (x - 2)) x :=
  (((((hasDerivAt_id x).fun_pow 4).div_const 4).sub (((hasDerivAt_id x).fun_pow 3).div_const 3)).sub
    ((hasDerivAt_id x).fun_pow 2)).congr_deriv (by simp; ring)
private lemma deriv_dwPoly (x : ℝ) : deriv dwPoly x = x * (x + 1) * (x - 2) :=
  (hasDerivAt_dwPoly x).deriv
private lemma dwPoly_sub_at_two (x : ℝ) :
    dwPoly x - (-8 / 3 : ℝ) = (x - 2) ^ 2 * (3 * (x + 4 / 3) ^ 2 + 8 / 3) / 12 := by
  dsimp [dwPoly]; ring
private lemma dwPoly_ge_min (x : ℝ) : (-8 / 3 : ℝ) ≤ dwPoly x := by
  have h := dwPoly_sub_at_two x
  have hp : 0 ≤ (x - 2) ^ 2 * (3 * (x + 4 / 3) ^ 2 + 8 / 3) / 12 := by positivity
  linarith
private lemma dwPoly_sub_at_neg_one (x : ℝ) :
    dwPoly x - (-5 / 12 : ℝ) = (x + 1) ^ 2 * (3 * x ^ 2 - 10 * x + 5) / 12 := by
  dsimp [dwPoly]; ring
private lemma dwPot_strict_min_at_two (z : EuclideanSpace ℝ (Fin 2)) (hne : z ≠ mkVec 2 0) :
    dwPot (mkVec 2 0) < dwPot z := by
  have hval : dwPot (mkVec 2 0) = -8 / 3 := by dsimp [dwPot, dwPoly]; norm_num
  rw [hval]; have h := dwPoly_sub_at_two (z 0)
  have hnz : (z 0 - 2) ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1)])
  have hpos_sum : 0 < (z 0 - 2) ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hge : (2 / 9 : ℝ) * (z 0 - 2) ^ 2 ≤
      (z 0 - 2) ^ 2 * (3 * (z 0 + 4 / 3) ^ 2 + 8 / 3) / 12 := by
    nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 0 + 4 / 3)]
  dsimp [dwPot]; nlinarith [sq_nonneg (z 1)]
private lemma dwPot_local_min_at_neg_one (z : EuclideanSpace ℝ (Fin 2))
    (hball : z ∈ Metric.ball (mkVec (-1) 0) (1 / 2)) (hne : z ≠ mkVec (-1) 0) :
    dwPot (mkVec (-1) 0) < dwPot z := by
  have hval : dwPot (mkVec (-1) 0) = -5 / 12 := by dsimp [dwPot, dwPoly]; norm_num
  rw [hval]; have hsq := sq_sub_lt_of_mem_ball hball
  simp only [mkVec_zero, mkVec_one, sub_neg_eq_add, sub_zero] at hsq
  have hx_lt : z 0 < -1 / 2 := by nlinarith [sq_nonneg (z 1)]
  have hquad_pos : 10 < 3 * z 0 ^ 2 - 10 * z 0 + 5 := by nlinarith [sq_nonneg (z 0)]
  have hnz : (z 0 + 1) ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)])
  have hpos_sum : 0 < (z 0 + 1) ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hsub := dwPoly_sub_at_neg_one (z 0); dsimp [dwPot]
  nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)]
private lemma dwPoly_star (x : ℝ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, dwPoly (t * x) ≤ max 0 (dwPoly x) :=
  star_of_antitone_monotone contDiff_dwPoly (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)
    (fun s hs ↦ by
      rw [deriv_dwPoly]
      nlinarith [mul_pos_of_neg_of_neg (by linarith : s < 0) (by linarith : s + 1 < 0)])
    (fun u ⟨hu1, hu2⟩ ↦ by
      have hfac : dwPoly u = u ^ 2 * ((u + 1) * (3 * u - 7) - 5) / 12 := by dsimp [dwPoly]; ring
      rw [hfac]; exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by nlinarith)) (by norm_num))
    (fun s hs ↦ by
      rw [deriv_dwPoly]
      have : 0 < s := by linarith
      have : 0 < s + 1 := by linarith
      have : 0 < s - 2 := by linarith
      positivity) x
private lemma dwPoly_gt_of_abs_gt_five {x : ℝ} (hx : 5 < |x|) : 25 < dwPoly x := by
  have hx_sq : 25 < x ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 : |x| ^ 3 ≤ |x| * x ^ 2 := by rw [← sq_abs]; ring_nf; exact le_rfl
  have hcube : x ^ 3 ≤ |x| * x ^ 2 := (le_abs_self _).trans ((abs_pow x 3).le.trans h1)
  have hquad : 3 < |x| ^ 2 / 4 - |x| / 3 - 1 := by nlinarith
  rw [sq_abs] at hquad; dsimp [dwPoly]; nlinarith
private lemma dw_deriv_roots {x : ℝ} (h : x * (x + 1) * (x - 2) = 0) : x = 0 ∨ x = -1 ∨ x = 2 := by
  rcases mul_eq_zero.mp h with h12 | hx2
  · rcases mul_eq_zero.mp h12 with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma not_loc_weak_dw_at_zero_x {z : EuclideanSpace ℝ (Fin 2)} (hx0 : z 0 = 0)
    (hz : Multiobjective.IsLocallyWeaklyEfficient
      (sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2)) (scaledObj 1 2 dwPot) z) : False := by
  obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hz
  let t : ℝ := min 1 (r / 2); have ht_pos : 0 < t := lt_min one_pos (half_pos hr)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_lt_r : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let w : EuclideanSpace ℝ (Fin 2) := mkVec t (z 1)
  have hw_lt : dwPot w < dwPot z := by
    have ht_poly : dwPoly t < dwPoly 0 := by
      dsimp [dwPoly]; have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [sq_pos_of_pos ht_pos, pow_pos ht_pos 3]
    dsimp [dwPot, w]; rw [hx0]; linarith
  have hw_Ω : w ∈ sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2) :=
    (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr
      (hw_lt.le.trans ((mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mp hz.mem))
  exact hW.not_stronglyDominates
    ⟨hw_Ω, mem_ball_of_norm_sq_eq ht_pos.le ht_lt_r (by simp [w, hx0])⟩
    ((stronglyDominates_scaledObj_iff zero_lt_one two_pos).mpr hw_lt)

private lemma exists_standing_dw_one_two :
    ∃ ℓ > 0, IsStandingMOGDMSetup (scaledObj 1 2 dwPot) (mkVec 3 2) ℓ ∧
      ∀ z, Multiobjective.IsLocallyWeaklyEfficient
        (sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2)) (scaledObj 1 2 dwPot) z →
        z = mkVec (-1) 0 ∨ z = mkVec 2 0 := by
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 3 2
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj 1 2 dwPot
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  have hC : dwPot z0 = 25 / 4 := by dsimp [z0, dwPot, dwPoly]; norm_num
  have hθ_C1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j) := contDiff_scaledObj contDiff_dwPot
  have hgrad : ∀ z, gradient dwPot z = mkVec (z 0 * (z 0 + 1) * (z 0 - 2)) (2 * z 1) :=
    fun z ↦ (hasGradientAt_sep (hasDerivAt_dwPoly (z 0)) (hasDerivAt_sq (z 1))).gradient
  have hdiff : ∀ z, DifferentiableAt ℝ dwPot z :=
    fun z ↦ contDiff_dwPot.differentiable one_ne_zero z
  have hsub_ball : Ω ⊆ Metric.closedBall 0 10 := fun z hz ↦ by
    have hFz : dwPot z ≤ 25 / 4 := hC ▸ (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mp hz
    have hx_le : |z 0| ≤ 5 := by
      by_contra hgt
      have hgt' := dwPoly_gt_of_abs_gt_five (not_le.mp hgt)
      dsimp [dwPot] at hFz; linarith [sq_nonneg (z 1)]
    have hy_le : |z 1| ≤ 5 := by
      by_contra hgt
      have hy2 : 25 < z 1 ^ 2 := by rw [← sq_abs]; nlinarith [not_le.mp hgt]
      dsimp [dwPot] at hFz; linarith [dwPoly_ge_min (z 0)]
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 10 ^ 2 := by
      rw [norm_sq_fin2, ← sq_abs (z 0), ← sq_abs (z 1)]
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    nlinarith [norm_nonneg z]
  have hcomp : IsCompact Ω :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10).of_isClosed_subset
      (isClosed_sublevelSet (fun j ↦ (hθ_C1 j).continuous) z0) hsub_ball
  have h0_val : dwPot 0 = 0 := by
    change dwPoly 0 + (0 : ℝ) ^ 2 = 0; dsimp [dwPoly]; norm_num
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω :=
    (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr (by linarith)
  have hconn : IsConnected Ω := by
    refine ⟨⟨0, h0_mem⟩, ?_⟩
    let segs : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (fun t : ℝ ↦ mkVec (t * z 0) 0) '' Set.Icc 0 1 ∪
          (fun t : ℝ ↦ mkVec (z 0) (t * z 1)) '' Set.Icc 0 1) '' Ω
    have hunion : ⋃₀ segs = Ω := by
      ext w; simp only [segs, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]; constructor
      · rintro ⟨z, hz, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ <;>
          have hFz : dwPoly (z 0) + z 1 ^ 2 ≤ 25 / 4 :=
            hC ▸ (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mp hz <;>
          refine (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr (hC ▸ ?_)
        · change dwPoly (t * z 0) + 0 ^ 2 ≤ 25 / 4
          have hst : dwPoly (t * z 0) ≤ 25 / 4 := (dwPoly_star (z 0) t ht).trans
            (max_le (by norm_num) (by linarith [sq_nonneg (z 1)]))
          linarith
        · change dwPoly (z 0) + (t * z 1) ^ 2 ≤ 25 / 4; linarith [sq_star (z 1) t ht]
      · exact fun hw ↦ ⟨w, hw, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using mkVec_eta w⟩⟩
    rw [← hunion]; refine isPreconnected_sUnion 0 segs ?_ ?_
    · rintro _ ⟨z, -, rfl⟩
      exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> simp [mkVec]⟩
    · rintro _ ⟨z, -, rfl⟩
      have hc1 : IsPreconnected ((fun t : ℝ ↦ mkVec (t * z 0) 0) '' Set.Icc 0 1) :=
        isPreconnected_Icc.image _
          (continuous_mkVec (continuous_id.mul continuous_const) continuous_const).continuousOn
      have hc2 : IsPreconnected ((fun t : ℝ ↦ mkVec (z 0) (t * z 1)) '' Set.Icc 0 1) :=
        isPreconnected_Icc.image _
          (continuous_mkVec continuous_const (continuous_id.mul continuous_const)).continuousOn
      exact hc1.union (mkVec (z 0) 0) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hc2
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos contDiff_dwPot.continuous
      (by linarith)
  obtain ⟨ℓ, hℓ_pos, hℓ_bound⟩ := exists_lip_on_subset_closedBall hsub_ball hθ_C1
  have hclass : ∀ z, Multiobjective.IsLocallyWeaklyEfficient Ω θ z →
      z = mkVec (-1) 0 ∨ z = mkVec 2 0 := fun z hz_loc ↦ by
    have hFz_lt : dwPot z < dwPot z0 := by
      rcases ((mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mp hz_loc.mem).lt_or_eq with
        hlt | heq
      · exact hlt
      · exfalso
        have hg_ne : gradient dwPot z ≠ 0 := fun hg0 ↦ by
          rw [hgrad z] at hg0
          have hp0 : z 0 * (z 0 + 1) * (z 0 - 2) = 0 := by simpa using congrArg (fun v ↦ v 0) hg0
          have hq0 : 2 * z 1 = 0 := by simpa using congrArg (fun v ↦ v 1) hg0
          have hy0 : z 1 = 0 := by linarith
          rw [hC] at heq; dsimp [dwPot, dwPoly] at heq
          rcases dw_deriv_roots hp0 with hx0 | hx1 | hx2
          · rw [hx0, hy0] at heq; norm_num at heq
          · rw [hx1, hy0] at heq; norm_num at heq
          · rw [hx2, hy0] at heq; norm_num at heq
        exact not_isLocallyWeaklyEfficient_of_eq_level_of_grad_ne_zero
          zero_lt_one two_pos heq (hdiff z) hg_ne hz_loc
    have hz_int := mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos
      contDiff_dwPot.continuous hFz_lt
    have hg0 : gradient dwPot z = 0 := (isFritzJohnCritical_scaledObj_iff zero_lt_one two_pos
      (hdiff z)).mp (isFritzJohnCritical_of_isLocallyWeaklyEfficient hz_int hz_loc
        (fun k ↦ (hθ_C1 k).differentiable one_ne_zero z))
    rw [hgrad z] at hg0
    have hp0 : z 0 * (z 0 + 1) * (z 0 - 2) = 0 := by simpa using congrArg (fun v ↦ v 0) hg0
    have hq0 : 2 * z 1 = 0 := by simpa using congrArg (fun v ↦ v 1) hg0
    have hy0 : z 1 = 0 := by linarith
    rcases dw_deriv_roots hp0 with hx0 | hx1 | hx2
    · exact False.elim (not_loc_weak_dw_at_zero_x hx0 hz_loc)
    · left; ext i; fin_cases i <;> simp [hx1, hy0]
    · right; ext i; fin_cases i <;> simp [hx2, hy0]
  have hval_sub : localWeakEffValues Ω θ ⊆ {θ (mkVec (-1) 0), θ (mkVec 2 0)} := by
    rintro _ ⟨z, hz_loc, rfl⟩
    rcases hclass z hz_loc with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  obtain ⟨zMin, hzMin_Ω, hzMin⟩ :=
    hcomp.exists_isMinOn ⟨0, h0_mem⟩ contDiff_dwPot.continuous.continuousOn
  have hzMin_eff : zMin ∈ Multiobjective.paretoSet Ω θ :=
    Multiobjective.mem_paretoSet_iff.mpr
      (isEfficient_scaledObj_of_forall_le zero_lt_one two_pos hzMin_Ω hzMin)
  have hpareto_int : Multiobjective.paretoSet Ω θ ⊆ interior Ω := fun z hz ↦ by
    rw [Multiobjective.mem_paretoSet_iff] at hz
    have hFz_le : dwPot z ≤ dwPot 0 := by
      by_contra hgt; exact hz.not_lt h0_mem
        ((stronglyDominates_scaledObj_iff zero_lt_one two_pos).mpr (not_le.mp hgt)).lt
    exact mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos
      contDiff_dwPot.continuous (by linarith)
  exact ⟨ℓ, hℓ_pos, isStandingMOGDMSetup_iff.mpr
    ⟨⟨by omega, by omega⟩, ⟨hcomp, hconn, ⟨0, h0_int⟩⟩, ⟨hθ_C1, hℓ_pos, hℓ_bound⟩,
      ((Set.finite_singleton _).insert _).subset hval_sub, ⟨zMin, hzMin_eff⟩, hpareto_int⟩,
    hclass⟩

private lemma dw_basin_props :
    let θ := scaledObj 1 2 dwPot
    let Ω := sublevelSet θ (mkVec 3 2)
    mkVec (-1) 0 ∈ interior Ω ∧ IsStrictLocallyWeaklyEfficient Ω θ (mkVec (-1) 0) ∧
      mkVec 2 0 ∈ interior Ω ∧ Multiobjective.IsEfficient Ω θ (mkVec 2 0) ∧
      IsStrictLocallyWeaklyEfficient Ω θ (mkVec 2 0) ∧
      Multiobjective.StronglyDominates (θ (mkVec 2 0)) (θ (mkVec (-1) 0)) := by
  intro θ Ω
  have hC : dwPot (mkVec 3 2) = 25 / 4 := by dsimp [dwPot, dwPoly]; norm_num
  have hv1 : dwPot (mkVec (-1) 0) = -5 / 12 := by dsimp [dwPot, dwPoly]; norm_num
  have hv2 : dwPot (mkVec 2 0) = -8 / 3 := by dsimp [dwPot, dwPoly]; norm_num
  have hz1_int : mkVec (-1) 0 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos contDiff_dwPot.continuous
      (by linarith)
  have hz2_int : mkVec 2 0 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos contDiff_dwPot.continuous
      (by linarith)
  refine ⟨hz1_int, isStrictLocallyWeaklyEfficient_scaledObj_of_local_min zero_lt_one hz1_int
      (by norm_num) dwPot_local_min_at_neg_one, hz2_int,
    isEfficient_scaledObj_of_forall_le zero_lt_one two_pos (interior_subset hz2_int) fun z _ ↦
      if hne : z = mkVec 2 0 then hne ▸ le_rfl else (dwPot_strict_min_at_two z hne).le,
    isStrictLocallyWeaklyEfficient_scaledObj_of_local_min zero_lt_one hz2_int one_pos
      (fun z _ hne ↦ dwPot_strict_min_at_two z hne),
    (stronglyDominates_scaledObj_iff zero_lt_one two_pos).mpr (by linarith)⟩

private lemma isCoordGapTau_dw_one_two :
    IsCoordGapTau (sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2)) (scaledObj 1 2 dwPot) 1 := by
  obtain ⟨-, -, -, hclass⟩ := exists_standing_dw_one_two
  refine isCoordGapTau_iff.mpr ⟨one_pos, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ j hlt
  have hv1 : dwPot (mkVec (-1) 0) = -5 / 12 := by dsimp [dwPot, dwPoly]; norm_num
  have hv2 : dwPot (mkVec 2 0) = -8 / 3 := by dsimp [dwPot, dwPoly]; norm_num
  rw [scaledObj_apply_eq, scaledObj_apply_eq] at hlt ⊢
  rcases hclass u hu with rfl | rfl <;> rcases hclass v hv with rfl | rfl
  · exact False.elim (lt_irrefl _ hlt)
  · rw [hv1, hv2]; fin_cases j <;> norm_num
  · exfalso; rw [hv1, hv2] at hlt; fin_cases j <;> norm_num at hlt
  · exact False.elim (lt_irrefl _ hlt)

private lemma exists_dw_mogdf_escape_in_quarter_ball
    {V : ℝ → ℝ} {ς c c' K : ℝ} (hV : IsShapingFunction V ς 1 c c') (hK_pos : 0 < K)
    (hK : ∀ z₁ ∈ sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2),
      ∀ z₂ ∈ sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2), ‖z₁ - z₂‖ ≤ K) :
    let θ := scaledObj 1 2 dwPot
    let Ω := sublevelSet θ (mkVec 3 2)
    let zDag := mkVec (-1) 0
    let zDag2 := mkVec 2 0
    let ϑ := 1 / (144 * K)
    Metric.ball zDag2 (1 / 4) ⊆ Ω ∧
      (∀ z ∈ Metric.ball zDag2 (1 / 4), ∀ j, θ z j < θ zDag j - 1) ∧
      ∃ z' ∈ Metric.ball zDag2 (1 / 4),
        Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' ∧
        ∀ j, θ z' j < θ zDag j - 1 := by
  intro θ Ω zDag zDag2 ϑ
  have hϑ_pos : 0 < ϑ := div_pos one_pos (mul_pos (by norm_num) hK_pos)
  have hval_zDag : dwPot zDag = -5 / 12 := by dsimp [zDag, dwPot, dwPoly]; norm_num
  have hval_zDag2 : dwPot zDag2 = -8 / 3 := by dsimp [zDag2, dwPot, dwPoly]; norm_num
  have hzDag_Ω : zDag ∈ Ω := (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr
    (by have : dwPot (mkVec 3 2) = 25 / 4 := by dsimp [dwPot, dwPoly]; norm_num
        linarith)
  have hcball_bound : ∀ z ∈ Metric.closedBall zDag2 (1 / 4), dwPot z < -2 := fun z hz ↦ by
    have hd : ‖z - zDag2‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsq : (z 0 - 2) ^ 2 + z 1 ^ 2 ≤ 1 / 16 := by
      have hn := norm_sq_fin2 (z - zDag2)
      simp only [PiLp.sub_apply, zDag2, mkVec_zero, mkVec_one, sub_zero] at hn
      nlinarith [norm_nonneg (z - zDag2)]
    have hx_hi : z 0 ≤ 9 / 4 := by nlinarith [sq_nonneg (z 1)]
    have hx_lo : 7 / 4 ≤ z 0 := by nlinarith [sq_nonneg (z 1)]
    have hq_le : 3 * (z 0 + 4 / 3) ^ 2 + 8 / 3 ≤ 42 := by nlinarith
    have h := dwPoly_sub_at_two (z 0); dsimp [dwPot]; nlinarith [sq_nonneg (z 0 - 2)]
  have hcball_int : Metric.closedBall zDag2 (1 / 4) ⊆ interior Ω := fun z hz ↦
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos contDiff_dwPot.continuous
      (by have : dwPot (mkVec 3 2) = 25 / 4 := by dsimp [dwPot, dwPoly]; norm_num
          linarith [hcball_bound z hz])
  have hball_Ω : Metric.ball zDag2 (1 / 4) ⊆ Ω :=
    Metric.ball_subset_closedBall.trans (hcball_int.trans interior_subset)
  have hcball_tau : ∀ z ∈ Metric.closedBall zDag2 (1 / 4), ∀ j, θ z j < θ zDag j - 1 := by
    intro z hz j; have hdw := hcball_bound z hz
    dsimp only [θ]; rw [scaledObj_apply_eq, scaledObj_apply_eq, hval_zDag]
    fin_cases j <;> (change _ * dwPot z < _ * (-5 / 12) - 1; norm_num; linarith)
  have hcont0 : ContinuousOn (fun z ↦ θ z 0) Ω :=
    (contDiff_scaledObj contDiff_dwPot 0).continuous.continuousOn
  obtain ⟨z', hz'_cb, hz'_min⟩ :=
    (isCompact_closedBall zDag2 (1 / 4)).exists_isMinOn
      ⟨zDag2, Metric.mem_closedBall_self (by norm_num)⟩
      ((continuousOn_mogdf hV.continuous hcont0 zDag).mono (hcball_int.trans interior_subset))
  have hz'_ball : z' ∈ Metric.ball zDag2 (1 / 4) := by
    rw [Metric.mem_closedBall] at hz'_cb
    rcases hz'_cb.lt_or_eq with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exfalso
      have hsq : (z' 0 - 2) ^ 2 + z' 1 ^ 2 = 1 / 16 := by
        have hd : ‖z' - zDag2‖ = 1 / 4 := by rwa [dist_eq_norm] at heq
        have hn := norm_sq_fin2 (z' - zDag2)
        simp only [PiLp.sub_apply, zDag2, mkVec_zero, mkVec_one, sub_zero] at hn; nlinarith
      have hdiff_pot : 1 / 72 ≤ dwPot z' - dwPot zDag2 := by
        rw [hval_zDag2]; have h := dwPoly_sub_at_two (z' 0)
        have hge : (2 / 9 : ℝ) * (z' 0 - 2) ^ 2 ≤
            (z' 0 - 2) ^ 2 * (3 * (z' 0 + 4 / 3) ^ 2 + 8 / 3) / 12 := by
          nlinarith [sq_nonneg (z' 0 - 2), sq_nonneg (z' 0 + 4 / 3)]
        change 1 / 72 ≤ dwPoly (z' 0) + z' 1 ^ 2 - (-8 / 3); nlinarith [sq_nonneg (z' 1)]
      have hy12 : θ zDag2 0 - θ zDag 0 < θ z' 0 - θ zDag 0 := by
        change 1 * dwPot zDag2 - 1 * dwPot zDag < 1 * dwPot z' - 1 * dwPot zDag; linarith
      have hy2_tau : θ z' 0 - θ zDag 0 ≤ -1 := by
        linarith [hcball_tau z' (Metric.mem_closedBall.mpr heq.le) 0]
      have hA_gt := (hV.sub_lt_auxA_sub_of_le_neg_tau hy12 hy2_tau).2
      have hsub_eq : (θ z' 0 - θ zDag 0) - (θ zDag2 0 - θ zDag 0) = dwPot z' - dwPot zDag2 := by
        change (1 * dwPot z' - 1 * dwPot zDag) - (1 * dwPot zDag2 - 1 * dwPot zDag) = _; ring
      rw [hsub_eq] at hA_gt
      have hz'_Ω : z' ∈ Ω := hcball_int (Metric.mem_closedBall.mpr heq.le) |> interior_subset
      have hpen : ϑ * ‖z' - zDag‖ - ϑ * ‖zDag2 - zDag‖ ≤ 1 / 144 := by
        have h1 : ϑ * (‖z' - zDag‖ - ‖zDag2 - zDag‖) ≤ ϑ * K :=
          mul_le_mul_of_nonneg_left
            (by linarith [hK z' hz'_Ω zDag hzDag_Ω, norm_nonneg (zDag2 - zDag)]) hϑ_pos.le
        have h2 : ϑ * K = 1 / 144 := by dsimp [ϑ]; field_simp [hK_pos.ne']
        linarith
      have hG_gt : mogdf V ϑ θ zDag zDag2 0 < mogdf V ϑ θ zDag z' 0 := by
        rw [mogdf_apply, mogdf_apply]; linarith
      exact not_lt_of_ge (hz'_min (Metric.mem_closedBall_self (by norm_num))) hG_gt
  have hz'_eff : Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' :=
    ⟨hball_Ω hz'_ball, Metric.ball zDag2 (1 / 4), Metric.isOpen_ball.mem_nhds hz'_ball,
      Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0 ⟨hball_Ω hz'_ball, hz'_ball⟩
        fun w hw ↦ hz'_min (Metric.ball_subset_closedBall hw.2)⟩
  exact ⟨hball_Ω, fun z hz ↦ hcball_tau z (Metric.ball_subset_closedBall hz), z', hz'_ball,
    hz'_eff, hcball_tau z' (Metric.ball_subset_closedBall hz'_ball)⟩

/-- Smooth non-convex two-basin multi-objective benchmark on `EuclideanSpace ℝ (Fin 2)` (`n = 2`,
`m = 2`) satisfying `IsStandingMOGDMSetup` for which `mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag`
satisfies both `IsMOGDFStrict` and `IsMOGDF` and admits a locally weakly efficient escape solution
`z'` near `zDag2` satisfying `∀ j, θ z' j < θ zDag j - τ`. -/
theorem exists_nonconvex_two_basin_standing_mogdf :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (z0 zDag zDag2 : EuclideanSpace ℝ (Fin 2))
      (ℓ τ ϑ ς ε : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ ¬ ConvexOn ℝ (sublevelSet θ z0) (fun z ↦ θ z 0) ∧
      zDag ∈ interior (sublevelSet θ z0) ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      zDag2 ∈ interior (sublevelSet θ z0) ∧
      Multiobjective.IsEfficient (sublevelSet θ z0) θ zDag2 ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag2 ∧
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) ∧
      0 < τ ∧ IsCoordGapTau (sublevelSet θ z0) θ τ ∧ 0 < ϑ ∧ ς ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMOGDFStrict (sublevelSet θ z0) θ zDag (mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag) ∧
      IsMOGDF (sublevelSet θ z0) θ zDag (mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag) ∧
      0 < ε ∧ Metric.ball zDag2 ε ⊆ sublevelSet θ z0 ∧
      ∃ z' ∈ Metric.ball zDag2 ε,
        Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0)
          (mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag) z' ∧
        ∀ j, θ z' j < θ zDag j - τ := by
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj 1 2 dwPot
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 3 2
  let zDag : EuclideanSpace ℝ (Fin 2) := mkVec (-1) 0
  let zDag2 : EuclideanSpace ℝ (Fin 2) := mkVec 2 0
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  obtain ⟨ℓ, hℓ_pos, hstand, hclass⟩ := exists_standing_dw_one_two
  obtain ⟨hzDag_int, hzDag_strict, hzDag2_int, hzDag2_eff, hzDag2_strict, hdom⟩ := dw_basin_props
  have hval_zDag : dwPot zDag = -5 / 12 := by dsimp [zDag, dwPot, dwPoly]; norm_num
  have hval_zDag2 : dwPot zDag2 = -8 / 3 := by dsimp [zDag2, dwPot, dwPoly]; norm_num
  have hnonconv : ¬ ConvexOn ℝ Ω (fun z ↦ θ z 0) := fun hconv ↦ by
    have hcomb := hconv.2 (interior_subset hzDag_int) (interior_subset hzDag2_int)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have hmid : (2 / 3 : ℝ) • zDag + (1 / 3 : ℝ) • zDag2 = mkVec 0 0 := by
      ext i; fin_cases i
      · simp [zDag, zDag2, mkVec]; norm_num
      · simp [zDag, zDag2, mkVec]
    change θ ((2 / 3 : ℝ) • zDag + (1 / 3 : ℝ) • zDag2) 0 ≤
      (2 / 3 : ℝ) * θ zDag 0 + (1 / 3 : ℝ) * θ zDag2 0 at hcomb
    rw [hmid] at hcomb
    have h0_val : dwPot (mkVec 0 0) = 0 := by dsimp [dwPot, dwPoly]; norm_num
    dsimp only [θ, scaledObj] at hcomb
    simp only [Matrix.cons_val_zero, one_mul, h0_val, hval_zDag, hval_zDag2] at hcomb
    norm_num at hcomb
  obtain ⟨K, hK_pos, -, hK⟩ :=
    exists_diam_bound_of_compact_interior_nonempty hstand.isCompact hstand.interior_nonempty
  obtain ⟨M, hM_pos, hM⟩ := exists_grad_bound_of_compact_contDiff hstand.isCompact hstand.contDiff
  let ϑ : ℝ := 1 / (144 * K); have hϑ_pos : 0 < ϑ := div_pos one_pos (mul_pos (by norm_num) hK_pos)
  have hcap_pos : 0 < min 1 (min (ϑ / ℓ) (ϑ / M)) :=
    lt_min one_pos (lt_min (div_pos hϑ_pos hℓ_pos) (div_pos hϑ_pos hM_pos))
  have htol_pos : 0 < ϑ / (ℓ * K * M) := div_pos hϑ_pos (mul_pos (mul_pos hℓ_pos hK_pos) hM_pos)
  have hev_ς : ∀ᶠ ς : ℝ in 𝓝[>] 0, 0 < ς ∧ ς < min 1 (min (ϑ / ℓ) (ϑ / M)) ∧
      ς * expShapingCPrime (1 / 2) 1 ς < ϑ / (ℓ * K * M) := by
    filter_upwards [Ioo_mem_nhdsGT hcap_pos,
      (tendsto_mul_expShapingCPrime_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) one_pos).eventually (Iio_mem_nhds htol_pos)]
      with ς hς hprod; exact ⟨hς.1, hς.2, hprod⟩
  obtain ⟨ς, hς_pos, hς_lt_cap, hς_prod⟩ := hev_ς.exists
  have hς_lt1 : ς < 1 := hς_lt_cap.trans_le (min_le_left _ _)
  have hς_lt_ℓ : ς < ϑ / ℓ := hς_lt_cap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hς_lt_M : ς < ϑ / M := hς_lt_cap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let V : ℝ → ℝ := expShaping (1 / 2) 1 ς; let c' : ℝ := expShapingCPrime (1 / 2) 1 ς
  have hV : IsShapingFunction V ς 1 (1 / 2) c' :=
    isShapingFunction_expShaping (by norm_num) (by norm_num) one_pos hς_pos hς_lt1
  have hc'_pos : 0 < c' := expShapingCPrime_pos (by norm_num) (by norm_num) one_pos hς_pos hς_lt1
  have hς_lt_c : ς < ϑ / (c' * ℓ * K * M) := by
    rw [lt_div_iff₀ (mul_pos (mul_pos (mul_pos hc'_pos hℓ_pos) hK_pos) hM_pos)]
    linarith [(lt_div_iff₀ (mul_pos (mul_pos hℓ_pos hK_pos) hM_pos)).mp hς_prod]
  let G : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := mogdf V ϑ θ zDag
  have hC1_G : Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag :=
    isLocallyWeaklyEfficient_neg_mogdf hzDag_int hzDag_strict.isLocallyWeaklyEfficient hV
      hℓ_pos hstand.lip_bound (lt_min hς_lt1 hς_lt_ℓ)
  have hC2_G : ∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z := by
    refine not_isFritzJohnCritical_mogdf_on_basinHat hV (interior_subset hzDag_int)
      (fun z _ i ↦ (hstand.contDiff i).differentiable one_ne_zero z)
      hℓ_pos hstand.lip_bound hK_pos hK hM_pos hM hϑ_pos ?_
      (Or.inr ⟨hc'_pos, lt_min hς_lt1 (lt_min hς_lt_M hς_lt_c)⟩)
    intro z hz j hj3; obtain ⟨j₁, hj₁⟩ := (mem_basinHat_iff.mp hz).2.2
    exact False.elim (not_lt_of_ge
      ((Multiobjective.isComonotoneOn_iff.mp
        (isComonotoneOn_scaledObj zero_lt_one two_pos dwPot Ω j₁))
        zDag (interior_subset hzDag_int) z (basinHat_subset Ω θ zDag hz) hj₁ j)
      (mem_idxLt_iff.mp hj3))
  obtain ⟨hball_Ω, hball_tau, z', hz'_ball, hz'_eff, hz'_tau⟩ :=
    exists_dw_mogdf_escape_in_quarter_ball hV hK_pos hK
  have hmogdf : IsMOGDF Ω θ zDag G := by
    refine isMOGDF_iff.mpr ⟨hC1_G, hC2_G, fun w _ hw_loc hw_dom ↦ ?_⟩
    rcases hclass w hw_loc with rfl | rfl
    · exact False.elim hw_dom.irrefl
    · exact ⟨1 / 4, by norm_num, hball_Ω,
        fun z hz ↦ Multiobjective.stronglyDominates_iff.mpr fun j ↦ by
          linarith [hball_tau z hz j], z', hz'_ball, hz'_eff⟩
  exact ⟨θ, z0, zDag, zDag2, ℓ, 1, ϑ, ς, 1 / 4, hstand, hnonconv, hzDag_int, hzDag_strict,
    hzDag2_int, hzDag2_eff, hzDag2_strict, hdom, one_pos, isCoordGapTau_dw_one_two, hϑ_pos,
    ⟨hς_pos, hς_lt1⟩, hmogdf.isMOGDFStrict, hmogdf, by norm_num, hball_Ω, z', hz'_ball, hz'_eff,
    hz'_tau⟩

end DoubleWellBenchmark

end Papers.arxiv_2507_22390
