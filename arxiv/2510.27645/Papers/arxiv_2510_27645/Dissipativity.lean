module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron Karakai, Jaap Eising, Andrea
   Martinelli, Florian Dörfler, "Convergence Analysis of Distributed Optimization: A
   Dissipativity Framework", arXiv:2510.27645, https://arxiv.org/abs/2510.27645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Dynamics.DiscreteStability.LaSalle
import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Contraction, Sector Bounds, and Incremental Dissipativity LMIs

Formalization of Sections II.B, III.A, III.B, and the Nesterov sector of Section IV.A from
`main.tex` (`arXiv:2510.27645`).

## Main declarations

- **Section II.B (Def. 1)**: `exists_quadForm_bounds_of_posDef`,
  `isCompact_toQuadraticForm'_sublevel`, `IsNonexpansiveWith`, `IsNonexpansive`,
  `continuous_of_isNonexpansiveWith`, `continuous_of_isNonexpansive`, `IsContractiveWith`,
  `IsContractive`, `IsExpContractiveWith`, `IsExponentiallyContractive`, `eq_of_isContractive`,
  `isDiscreteLyapunovStable_of_isNonexpansiveWith`,
  `isDiscreteGloballyAsymptoticallyStable_of_isContractiveWith`,
  `norm_iterate_sub_le_of_isExpContractiveWith`, `continuous_of_isExpContractiveWith`,
  `tendsto_iterate_of_isExpContractiveWith`, `existsUnique_fixedPoint_of_isExpContractiveWith`,
  `tendsto_iterate_of_isContractiveWith`, `tendsto_iterate_of_isContractive`.
- **Section III.A & IV.A (Def. 2)**: `IsStronglyConvexOnUniv`,
  `isStronglyConvexOnUniv_iff_strongConvexOn`, `sectorSupply`, `HasSectorBound`,
  `HasStrictSectorBound`, `sectorMonotoneMatrix`, `sectorLipschitzMatrix`,
  `sectorNesterovMatrix`, `hasSectorBound_monotone_of_isStronglyMonotoneOperatorOn`,
  `hasSectorBound_lipschitz_of_lipschitzWith`, `hasSectorBound_conic_add`,
  `hasStrictSectorBound_conic_add`, `hasStrictSectorBound_monotone_of_lt`,
  `hasStrictSectorBound_lipschitz_of_lt`,
  `hasSectorBound_nesterov_of_strongConvexOn_of_hasLipschitzGrad`,
  `hasSectorBound_nesterov_fin_one_of_isStronglyMonotone_of_lipschitzWith`,
  `hasStrictSectorBound_nesterov_of_lt`.
- **Section III.A–B (Def. 3, Lemma 1 `lem:network-diss-LMI`)**: `IsIncDissipative`,
  `IsQuadIncDissipative`, `localSupplyRate`, `ltiStep`, `ltiOut`, `localDissipationLMI`,
  `isQuadIncDissipative_of_posSemidef_localDissipationLMI`,
  `isQuadIncDissipative_iff_posSemidef_localDissipationLMI`.
- **Witnesses**: `isExpContractiveWith_half_scale_witness`, `hasStrictSectorBound_nesterov_witness`,
  `localDissipationLMI_dgd_witness`, `not_posSemidef_localDissipationLMI_skew_witness`.

## Formalization notes

In Lemma 1 (`lem:network-diss-LMI`), `\gamma \in (0, 1]` (`Set.Ioc (0 : ℝ) 1`) is formalized per
Definition 3. Sufficiency of `(localDissipationLMI ...).PosSemidef` is unconditional, whereas
necessity in the `↔` characterization requires symmetry `Sφ.IsSymm`, `Q.IsSymm`, `R.IsSymm`
(`not_posSemidef_localDissipationLMI_skew_witness`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2510_27645

/-! ### Section 1: Quadratic Metrics and Contraction Notions -/

section QuadForm
variable {d : ℕ}

/-- Uniform positive lower and upper quadratic bounds for `P.PosDef` in Euclidean `L²` norm. -/
theorem exists_quadForm_bounds_of_posDef {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : Fin d → ℝ,
      c₁ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ P.toQuadraticForm' v ∧
        P.toQuadraticForm' v ≤ c₂ * ‖WithLp.toLp 2 v‖ ^ 2 :=
  let ⟨a, b, ha, hb, hbnd⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP)
  ⟨a, b, ha, hb, fun v ↦ hbnd () (WithLp.toLp 2 v)⟩
/-- Coercivity of `P.toQuadraticForm'` for positive definite `P`:
`c * ‖v‖₂^2 ≤ P.toQuadraticForm' v`. -/
theorem exists_pos_mul_norm_sq_le_quadForm_of_posDef {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) :
    ∃ c > 0, ∀ v : Fin d → ℝ, c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ P.toQuadraticForm' v :=
  let ⟨c₁, _, hc₁, _, hb⟩ := exists_quadForm_bounds_of_posDef hP; ⟨c₁, hc₁, fun v ↦ (hb v).1⟩
/-- Every sublevel set `{x | P.toQuadraticForm' (x - xStar) ≤ r}` of `P.PosDef` is compact. -/
theorem isCompact_toQuadraticForm'_sublevel {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (xStar : Fin d → ℝ) (r : ℝ) :
    IsCompact {x : Fin d → ℝ | P.toQuadraticForm' (x - xStar) ≤ r} := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadForm_of_posDef hP
  have hcl : IsClosed {x : Fin d → ℝ | P.toQuadraticForm' (x - xStar) ≤ r} := isClosed_le
    ((QuadraticForm.continuous P.toQuadraticForm').comp (continuous_id.sub continuous_const))
    continuous_const
  refine (isCompact_closedBall xStar (Real.sqrt (max r 0 / c))).of_isClosed_subset hcl fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hcoord : (x i - xStar i) ^ 2 ≤ ‖WithLp.toLp 2 (x - xStar)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (x j - xStar j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      hcoord.trans ((le_div_iff₀' hc).2 ((hcoerc (x - xStar)).trans (hx.trans (le_max_left r 0)))))
end QuadForm

private lemma norm_pi_le_norm_toLp {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i ↦ le_of_sq_le_sq (by
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (v j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
private lemma norm_toLp_le_sqrt_mul_norm_pi {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt d * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (v i) ^ 2 ≤ ∑ _ : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
private lemma sqrt_lt_one_of_lt_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : Real.sqrt γ < 1 := by
  simpa using Real.sqrt_lt_sqrt hγ0 hγ1

section Contraction
variable {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))

/-- `F` is nonexpansive with respect to the positive definite quadratic metric
`P.toQuadraticForm'`. -/
def IsNonexpansiveWith (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  P.PosDef ∧ ∀ x y : Fin d → ℝ, x ≠ y → P.toQuadraticForm' (F x - F y) ≤ P.toQuadraticForm' (x - y)
/-- Definitional equation for `IsNonexpansiveWith`. -/
theorem isNonexpansiveWith_def (P : Matrix (Fin d) (Fin d) ℝ) : IsNonexpansiveWith F P =
    (P.PosDef ∧ ∀ x y : Fin d → ℝ, x ≠ y →
      P.toQuadraticForm' (F x - F y) ≤ P.toQuadraticForm' (x - y)) := rfl
/-- Characterization of `IsNonexpansiveWith`. -/
@[simp, grind =] theorem isNonexpansiveWith_iff (P : Matrix (Fin d) (Fin d) ℝ) :
    IsNonexpansiveWith F P ↔ P.PosDef ∧
      ∀ x y : Fin d → ℝ, x ≠ y → P.toQuadraticForm' (F x - F y) ≤ P.toQuadraticForm' (x - y) :=
  Iff.rfl
/-- `IsNonexpansiveWith F P` is equivalent to checking the inequality for all pairs `(x, y)`. -/
theorem isNonexpansiveWith_iff_forall (P : Matrix (Fin d) (Fin d) ℝ) :
    IsNonexpansiveWith F P ↔
      P.PosDef ∧ ∀ x y : Fin d → ℝ, P.toQuadraticForm' (F x - F y) ≤ P.toQuadraticForm' (x - y) :=
  ⟨fun ⟨hP, hne⟩ ↦ ⟨hP, fun x y ↦ if hxy : x = y then by subst hxy; simp else hne x y hxy⟩,
   fun ⟨hP, hall⟩ ↦ ⟨hP, fun x y _ ↦ hall x y⟩⟩
/-- `F` is nonexpansive with respect to some positive definite quadratic metric. -/
def IsNonexpansive : Prop := ∃ P : Matrix (Fin d) (Fin d) ℝ, IsNonexpansiveWith F P
/-- Definitional equation for `IsNonexpansive`. -/
theorem isNonexpansive_def :
    IsNonexpansive F = ∃ P : Matrix (Fin d) (Fin d) ℝ, IsNonexpansiveWith F P := rfl
/-- Characterization of `IsNonexpansive`. -/
@[simp, grind =] theorem isNonexpansive_iff :
    IsNonexpansive F ↔ ∃ P : Matrix (Fin d) (Fin d) ℝ, IsNonexpansiveWith F P := Iff.rfl
/-- `F` is contractive with respect to the positive definite quadratic metric
`P.toQuadraticForm'`. -/
def IsContractiveWith (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  P.PosDef ∧ ∀ x y : Fin d → ℝ, x ≠ y → P.toQuadraticForm' (F x - F y) < P.toQuadraticForm' (x - y)
/-- Definitional equation for `IsContractiveWith`. -/
theorem isContractiveWith_def (P : Matrix (Fin d) (Fin d) ℝ) : IsContractiveWith F P =
    (P.PosDef ∧ ∀ x y : Fin d → ℝ, x ≠ y →
      P.toQuadraticForm' (F x - F y) < P.toQuadraticForm' (x - y)) := rfl
/-- Characterization of `IsContractiveWith`. -/
@[simp, grind =] theorem isContractiveWith_iff (P : Matrix (Fin d) (Fin d) ℝ) :
    IsContractiveWith F P ↔ P.PosDef ∧
      ∀ x y : Fin d → ℝ, x ≠ y → P.toQuadraticForm' (F x - F y) < P.toQuadraticForm' (x - y) :=
  Iff.rfl
/-- Every contractive map with respect to `P` is nonexpansive with respect to `P`. -/
theorem IsContractiveWith.isNonexpansiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} (hF : IsContractiveWith F P) : IsNonexpansiveWith F P :=
  ⟨hF.1, fun x y hxy ↦ (hF.2 x y hxy).le⟩
/-- `F` is contractive with respect to some positive definite quadratic metric. -/
def IsContractive : Prop := ∃ P : Matrix (Fin d) (Fin d) ℝ, IsContractiveWith F P
/-- Definitional equation for `IsContractive`. -/
theorem isContractive_def :
    IsContractive F = ∃ P : Matrix (Fin d) (Fin d) ℝ, IsContractiveWith F P := rfl
/-- Characterization of `IsContractive`. -/
@[simp, grind =] theorem isContractive_iff :
    IsContractive F ↔ ∃ P : Matrix (Fin d) (Fin d) ℝ, IsContractiveWith F P := Iff.rfl
/-- Every contractive map is nonexpansive. -/
theorem IsContractive.isNonexpansive {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : IsContractive F) : IsNonexpansive F :=
  let ⟨P, hP⟩ := hF; ⟨P, hP.isNonexpansiveWith⟩
/-- `F` is exponentially contractive with rate `γ ∈ (0, 1)` with respect to `P.toQuadraticForm'`. -/
def IsExpContractiveWith (P : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) : Prop :=
  γ ∈ Set.Ioo (0 : ℝ) 1 ∧ P.PosDef ∧
    ∀ x y : Fin d → ℝ, x ≠ y → P.toQuadraticForm' (F x - F y) ≤ γ * P.toQuadraticForm' (x - y)
/-- Definitional equation for `IsExpContractiveWith`. -/
theorem isExpContractiveWith_def (P : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    IsExpContractiveWith F P γ = (γ ∈ Set.Ioo (0 : ℝ) 1 ∧ P.PosDef ∧
      ∀ x y : Fin d → ℝ, x ≠ y →
        P.toQuadraticForm' (F x - F y) ≤ γ * P.toQuadraticForm' (x - y)) := rfl
/-- Characterization of `IsExpContractiveWith`. -/
@[simp, grind =] theorem isExpContractiveWith_iff (P : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    IsExpContractiveWith F P γ ↔ γ ∈ Set.Ioo (0 : ℝ) 1 ∧ P.PosDef ∧
      ∀ x y : Fin d → ℝ, x ≠ y →
        P.toQuadraticForm' (F x - F y) ≤ γ * P.toQuadraticForm' (x - y) := Iff.rfl
/-- `IsExpContractiveWith F P γ` is equivalent to checking the inequality on all `(x, y)`. -/
theorem isExpContractiveWith_iff_forall (P : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    IsExpContractiveWith F P γ ↔ γ ∈ Set.Ioo (0 : ℝ) 1 ∧ P.PosDef ∧
      ∀ x y : Fin d → ℝ, P.toQuadraticForm' (F x - F y) ≤ γ * P.toQuadraticForm' (x - y) :=
  ⟨fun ⟨hγ, hP, hne⟩ ↦ ⟨hγ, hP, fun x y ↦ if hxy : x = y then by subst hxy; simp else hne x y hxy⟩,
   fun ⟨hγ, hP, hall⟩ ↦ ⟨hγ, hP, fun x y _ ↦ hall x y⟩⟩
/-- Every exponentially contractive map with respect to `(P, γ)` is contractive for `P`. -/
theorem IsExpContractiveWith.isContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ) :
    IsContractiveWith F P := ⟨hF.2.1, fun x y hxy ↦ (hF.2.2 x y hxy).trans_lt
  (mul_lt_of_lt_one_left (by
    simpa only [Matrix.toQuadraticForm'_apply, star_trivial] using
      hF.2.1.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)) hF.1.2)⟩
/-- `F` is exponentially contractive with contraction rate `γ ∈ (0, 1)`. -/
def IsExponentiallyContractive (γ : ℝ) : Prop :=
  ∃ P : Matrix (Fin d) (Fin d) ℝ, IsExpContractiveWith F P γ
/-- Definitional equation for `IsExponentiallyContractive`. -/
theorem isExponentiallyContractive_def (γ : ℝ) :
    IsExponentiallyContractive F γ =
      ∃ P : Matrix (Fin d) (Fin d) ℝ, IsExpContractiveWith F P γ := rfl
/-- Characterization of `IsExponentiallyContractive`. -/
@[simp, grind =] theorem isExponentiallyContractive_iff (γ : ℝ) :
    IsExponentiallyContractive F γ ↔
      ∃ P : Matrix (Fin d) (Fin d) ℝ, IsExpContractiveWith F P γ := Iff.rfl
/-- Every exponentially contractive map is contractive. -/
theorem IsExponentiallyContractive.isContractive {F : (Fin d → ℝ) → (Fin d → ℝ)} {γ : ℝ}
    (hF : IsExponentiallyContractive F γ) : IsContractive F :=
  let ⟨P, hP⟩ := hF; ⟨P, hP.isContractiveWith⟩

end Contraction

section ContractionTheorems
variable {d : ℕ}

/-- Every map nonexpansive with respect to a positive definite quadratic metric is globally
Lipschitz and hence continuous. -/
theorem continuous_of_isNonexpansiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} (hF : IsNonexpansiveWith F P) : Continuous F := by
  obtain ⟨hP, hne⟩ := (isNonexpansiveWith_iff_forall F P).mp hF
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := exists_quadForm_bounds_of_posDef hP
  have hlip : ∀ x y : Fin d → ℝ,
      dist (F x) (F y) ≤ (Real.sqrt (c₂ / c₁) * Real.sqrt d) * dist x y := fun x y ↦ by
    have hsq : ‖WithLp.toLp 2 (F x - F y)‖ ^ 2 ≤ (c₂ / c₁) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]
      exact (hbound (F x - F y)).1.trans ((hne x y).trans (hbound (x - y)).2)
    have hl2 : ‖WithLp.toLp 2 (F x - F y)‖ ≤ Real.sqrt (c₂ / c₁) * ‖WithLp.toLp 2 (x - y)‖ :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]; exact hsq)
        (by positivity)
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖F x - F y‖ ≤ ‖WithLp.toLp 2 (F x - F y)‖ := norm_pi_le_norm_toLp _
      _ ≤ Real.sqrt (c₂ / c₁) * (Real.sqrt d * ‖x - y‖) :=
        hl2.trans (mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_mul_norm_pi _) (by positivity))
      _ = (Real.sqrt (c₂ / c₁) * Real.sqrt d) * ‖x - y‖ := by ring
  exact (LipschitzWith.of_dist_le_mul hlip :
    LipschitzWith ⟨Real.sqrt (c₂ / c₁) * Real.sqrt d, by positivity⟩ F).continuous
/-- Every quadratically nonexpansive map on `Fin d → ℝ` is continuous. -/
theorem continuous_of_isNonexpansive {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : IsNonexpansive F) : Continuous F :=
  let ⟨_, hP⟩ := (isNonexpansive_iff F).mp hF; continuous_of_isNonexpansiveWith hP
/-- Uniqueness of fixed points for contractive maps. -/
theorem eq_of_isContractive {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : IsContractive F)
    {x₁ x₂ : Fin d → ℝ} (hx₁ : F x₁ = x₁) (hx₂ : F x₂ = x₂) : x₁ = x₂ := by
  obtain ⟨P, -, hlt⟩ := hF; by_contra hne
  have hstrict := hlt x₁ x₂ hne; rw [hx₁, hx₂] at hstrict; exact hstrict.false
/-- Uniqueness of fixed points for exponentially contractive maps. -/
theorem eq_of_isExponentiallyContractive {F : (Fin d → ℝ) → (Fin d → ℝ)} {γ : ℝ}
    (hF : IsExponentiallyContractive F γ) {x₁ x₂ : Fin d → ℝ}
    (hx₁ : F x₁ = x₁) (hx₂ : F x₂ = x₂) : x₁ = x₂ :=
  eq_of_isContractive hF.isContractive hx₁ hx₂
/-- Any fixed point `xStar` of a map nonexpansive with respect to `P` is discrete-time Lyapunov
stable (`Dynamics.IsDiscreteLyapunovStable`). -/
theorem isDiscreteLyapunovStable_of_isNonexpansiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} (hF : IsNonexpansiveWith F P)
    {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) :
    Dynamics.IsDiscreteLyapunovStable F xStar := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  obtain ⟨hP, hne⟩ := (isNonexpansiveWith_iff_forall F P).mp hF
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := exists_quadForm_bounds_of_posDef hP
  have hiter : ∀ k : ℕ, ∀ x : Fin d → ℝ,
      P.toQuadraticForm' (F^[k] x - xStar) ≤ P.toQuadraticForm' (x - xStar) := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc P.toQuadraticForm' (F (F^[k] x) - xStar)
          = P.toQuadraticForm' (F (F^[k] x) - F xStar) := by rw [hxStar]
        _ ≤ P.toQuadraticForm' (F^[k] x - xStar) := hne _ _
        _ ≤ P.toQuadraticForm' (x - xStar) := ih
  intro ε hε
  by_cases hd : d = 0
  · subst hd
    refine ⟨ε, hε, fun x _ n ↦ ?_⟩
    rw [show F^[n] x - xStar = 0 from funext fun i ↦ Fin.elim0 i, norm_zero]
    exact hε
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let δ : ℝ := ε / (Real.sqrt (c₂ / c₁) * Real.sqrt d)
    have hdenom : 0 < Real.sqrt (c₂ / c₁) * Real.sqrt d :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hc₂ hc₁)) (Real.sqrt_pos.mpr hdpos)
    refine ⟨δ, div_pos hε hdenom, fun x hxδ n ↦ ?_⟩
    have hsq : ‖WithLp.toLp 2 (F^[n] x - xStar)‖ ^ 2 ≤
        (c₂ / c₁) * ‖WithLp.toLp 2 (x - xStar)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]
      exact (hbound _).1.trans ((hiter n x).trans (hbound _).2)
    have hl2 : ‖WithLp.toLp 2 (F^[n] x - xStar)‖ ≤
        Real.sqrt (c₂ / c₁) * ‖WithLp.toLp 2 (x - xStar)‖ :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]; exact hsq)
        (by positivity)
    calc ‖F^[n] x - xStar‖ ≤ ‖WithLp.toLp 2 (F^[n] x - xStar)‖ := norm_pi_le_norm_toLp _
      _ ≤ Real.sqrt (c₂ / c₁) * (Real.sqrt d * ‖x - xStar‖) :=
        hl2.trans (mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_mul_norm_pi _) (by positivity))
      _ = (Real.sqrt (c₂ / c₁) * Real.sqrt d) * ‖x - xStar‖ := by ring
      _ < (Real.sqrt (c₂ / c₁) * Real.sqrt d) * δ :=
        mul_lt_mul_of_pos_left hxδ hdenom
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
/-- Exact `γ ^ k` decay of the quadratic distance along iterates of `F`. -/
theorem quadForm_iterate_sub_le {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ)
    (k : ℕ) (x y : Fin d → ℝ) :
    P.toQuadraticForm' (F^[k] x - F^[k] y) ≤ γ ^ k * P.toQuadraticForm' (x - y) := by
  have hall := (isExpContractiveWith_iff_forall F P γ).mp hF |>.2.2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    calc P.toQuadraticForm' (F (F^[k] x) - F (F^[k] y)) ≤
          γ * P.toQuadraticForm' (F^[k] x - F^[k] y) := hall _ _
      _ ≤ γ * (γ ^ k * P.toQuadraticForm' (x - y)) := mul_le_mul_of_nonneg_left ih hF.1.1.le
      _ = γ ^ k * γ * P.toQuadraticForm' (x - y) := by ring
/-- Linear convergence rate `(Real.sqrt γ) ^ k` in Euclidean `L²` norm for iterates of `F`. -/
theorem norm_iterate_sub_le_of_isExpContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ) :
    ∃ C > 0, ∀ x y : Fin d → ℝ, ∀ k : ℕ,
      ‖WithLp.toLp 2 (F^[k] x - F^[k] y)‖ ≤ C * (Real.sqrt γ) ^ k * ‖WithLp.toLp 2 (x - y)‖ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := exists_quadForm_bounds_of_posDef hF.2.1
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁), fun x y k ↦
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h3 := (hbound _).1.trans ((quadForm_iterate_sub_le hF k x y).trans
    (mul_le_mul_of_nonneg_left (hbound _).2 (pow_nonneg hF.1.1.le k)))
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), ← pow_mul, mul_comm k 2,
    pow_mul, Real.sq_sqrt hF.1.1.le,
    show c₂ / c₁ * γ ^ k * ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
      (γ ^ k * (c₂ * ‖WithLp.toLp 2 (x - y)‖ ^ 2)) / c₁ by ring, le_div_iff₀' hc₁]
  exact h3
/-- Every exponentially contractive map on `Fin d → ℝ` is globally Lipschitz, hence continuous. -/
theorem continuous_of_isExpContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ) : Continuous F :=
  continuous_of_isNonexpansiveWith hF.isContractiveWith.isNonexpansiveWith
/-- Global exponential attraction to any fixed point `xStar` of `F`. -/
theorem tendsto_iterate_of_isExpContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ)
    {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) (x₀ : Fin d → ℝ) :
    Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 xStar) := by
  obtain ⟨C, -, hiter⟩ := norm_iterate_sub_le_of_isExpContractiveWith hF
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
    (sqrt_lt_one_of_lt_one hF.1.1.le hF.1.2)
  have hlim : Tendsto (fun k : ℕ ↦ C * (Real.sqrt γ) ^ k * ‖WithLp.toLp 2 (x₀ - xStar)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  calc ‖F^[k] x₀ - xStar‖ = ‖F^[k] x₀ - F^[k] xStar‖ := by rw [Function.iterate_fixed hxStar k]
    _ ≤ ‖WithLp.toLp 2 (F^[k] x₀ - F^[k] xStar)‖ := norm_pi_le_norm_toLp _
    _ ≤ C * (Real.sqrt γ) ^ k * ‖WithLp.toLp 2 (x₀ - xStar)‖ := hiter x₀ xStar k
/-- Existence and uniqueness of a fixed point for every exponentially contractive map. -/
theorem existsUnique_fixedPoint_of_isExpContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} (hF : IsExpContractiveWith F P γ) :
    ∃! xStar : Fin d → ℝ, F xStar = xStar := by
  obtain ⟨C, -, hiter⟩ := norm_iterate_sub_le_of_isExpContractiveWith hF
  have hcauchy : CauchySeq (fun k : ℕ ↦ F^[k] 0) := by
    refine cauchySeq_of_le_geometric (Real.sqrt γ) (C * ‖WithLp.toLp 2 (F 0 - 0)‖)
      (sqrt_lt_one_of_lt_one hF.1.1.le hF.1.2) fun k ↦ ?_
    rw [dist_eq_norm, Function.iterate_succ_apply F k 0, norm_sub_rev]
    calc ‖F^[k] (F 0) - F^[k] 0‖ ≤ ‖WithLp.toLp 2 (F^[k] (F 0) - F^[k] 0)‖ :=
        norm_pi_le_norm_toLp _
      _ ≤ C * (Real.sqrt γ) ^ k * ‖WithLp.toLp 2 (F 0 - 0)‖ := hiter (F 0) 0 k
      _ = C * ‖WithLp.toLp 2 (F 0 - 0)‖ * (Real.sqrt γ) ^ k := by ring
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hshift : Tendsto (fun k : ℕ ↦ F (F^[k] 0)) atTop (𝓝 xStar) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hxStar.comp (tendsto_add_atTop_nat 1)
  have hfix : F xStar = xStar := tendsto_nhds_unique
    (((continuous_of_isExpContractiveWith hF).tendsto xStar).comp hxStar) hshift
  exact ⟨xStar, hfix, fun y hy ↦ eq_of_isExponentiallyContractive ⟨P, hF⟩ hy hfix⟩
/-- Global attraction to a fixed point for any contractive map with respect to `P`, deriving
continuity from nonexpansiveness and invoking the discrete LaSalle invariance principle. -/
theorem tendsto_iterate_of_isContractiveWith {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} (hF : IsContractiveWith F P)
    {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) (x₀ : Fin d → ℝ) :
    Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 xStar) := by
  have hF_cont : Continuous F := continuous_of_isNonexpansiveWith hF.isNonexpansiveWith
  let V : (Fin d → ℝ) → ℝ := fun x ↦ P.toQuadraticForm' (x - xStar)
  have hV_dec : ∀ x ∈ {x : Fin d → ℝ | V x ≤ V x₀}, V (F x) ≤ V x := fun x _ ↦
    if hx : x = xStar then by subst hx; simp [V, hxStar]
    else by simpa only [V, hxStar] using (hF.2 x xStar hx).le
  exact Dynamics.discreteLaSalle_tendsto_of_invariantSet_subset_singleton
    (isCompact_toQuadraticForm'_sublevel hF.1 xStar (V x₀)) (fun x hx ↦ (hV_dec x hx).trans hx)
    hF_cont.continuousOn
    ((QuadraticForm.continuous P.toQuadraticForm').comp
      (continuous_id.sub continuous_const)).continuousOn
    hV_dec (le_rfl : V x₀ ≤ V x₀) fun y ⟨_, hy⟩ ↦ by
      rw [Set.mem_singleton_iff]; by_contra hne
      have h1 : P.toQuadraticForm' (F y - xStar) = P.toQuadraticForm' (y - xStar) := by
        simpa only [Function.comp_apply, Pi.sub_apply, id_eq, Function.iterate_one] using hy 1
      have hlt := hF.2 y xStar hne; rw [hxStar] at hlt; exact hlt.ne h1
/-- Global attraction to a fixed point for any contractive map. -/
theorem tendsto_iterate_of_isContractive {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : IsContractive F) {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) (x₀ : Fin d → ℝ) :
    Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 xStar) :=
  let ⟨_, hP⟩ := hF; tendsto_iterate_of_isContractiveWith hP hxStar x₀
/-- Global asymptotic stability (Lyapunov stability + global attractivity) of any fixed point
for a contractive map with respect to `P`. -/
theorem isDiscreteGloballyAsymptoticallyStable_of_isContractiveWith
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {P : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsContractiveWith F P) {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn F Set.univ xStar :=
  ⟨(isDiscreteLyapunovStable_of_isNonexpansiveWith hF.isNonexpansiveWith hxStar)
    |>.isDiscreteLyapunovStableIn Set.univ,
   fun x₀ _ ↦ tendsto_iterate_of_isContractiveWith hF hxStar x₀⟩
/-- Global asymptotic stability (Lyapunov stability + global attractivity) of any fixed point
for a contractive map. -/
theorem isDiscreteGloballyAsymptoticallyStable_of_isContractive
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : IsContractive F)
    {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn F Set.univ xStar :=
  let ⟨_, hP⟩ := hF
  isDiscreteGloballyAsymptoticallyStable_of_isContractiveWith hP hxStar
/-- Global asymptotic stability of the unique fixed point of an exponentially contractive map. -/
theorem isDiscreteGloballyAsymptoticallyStable_of_isExpContractiveWith
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {P : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hF : IsExpContractiveWith F P γ) {xStar : Fin d → ℝ} (hxStar : F xStar = xStar) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn F Set.univ xStar :=
  isDiscreteGloballyAsymptoticallyStable_of_isContractiveWith hF.isContractiveWith hxStar

end ContractionTheorems

/-! ### Section 2: Strong Convexity, Strong Monotonicity, Lipschitz Maps, and Sector Bounds -/

section IncrementalProperties
variable {d : ℕ}

/-- `μ`-strong convexity on `EuclideanSpace ℝ (Fin d)` with `0 < μ`. -/
def IsStronglyConvexOnUniv (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), x₁ ≠ x₂ → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    f (α • x₁ + (1 - α) • x₂) ≤
      α * f x₁ + (1 - α) * f x₂ - α * (1 - α) * (μ / 2) * ‖x₁ - x₂‖ ^ 2
/-- Definitional equation for `IsStronglyConvexOnUniv`. -/
theorem isStronglyConvexOnUniv_def (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexOnUniv μ f = (0 < μ ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), x₁ ≠ x₂ →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, f (α • x₁ + (1 - α) • x₂) ≤
        α * f x₁ + (1 - α) * f x₂ - α * (1 - α) * (μ / 2) * ‖x₁ - x₂‖ ^ 2) := rfl
/-- Characterization of `IsStronglyConvexOnUniv`. -/
@[simp, grind =] theorem isStronglyConvexOnUniv_iff (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexOnUniv μ f ↔ 0 < μ ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), x₁ ≠ x₂ →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, f (α • x₁ + (1 - α) • x₂) ≤
        α * f x₁ + (1 - α) * f x₂ - α * (1 - α) * (μ / 2) * ‖x₁ - x₂‖ ^ 2 := Iff.rfl
/-- Equivalence between `IsStronglyConvexOnUniv μ f` and `0 < μ ∧ StrongConvexOn Set.univ μ f`. -/
theorem isStronglyConvexOnUniv_iff_strongConvexOn (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexOnUniv μ f ↔ 0 < μ ∧ StrongConvexOn Set.univ μ f := by
  refine ⟨fun ⟨hμ, h⟩ ↦ ⟨hμ, convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩,
    fun ⟨hμ, _, hconv⟩ ↦ ⟨hμ, fun x₁ x₂ _ α hα ↦ by
      simpa only [smul_eq_mul, mul_assoc] using hconv (Set.mem_univ x₁) (Set.mem_univ x₂)
        hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩⟩
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · rw [← add_smul, hab, one_smul, sub_self, norm_zero]; dsimp only
    rw [zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero, smul_eq_mul, smul_eq_mul,
      ← add_mul, hab, one_mul]
  · rcases ha.eq_or_lt with rfl | ha_pos; · rw [zero_add] at hab; subst hab; simp
    rcases hb.eq_or_lt with rfl | hb_pos; · rw [add_zero] at hab; subst hab; simp
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    simpa only [smul_eq_mul, mul_assoc] using h x₁ x₂ hne a ⟨ha_pos, by linarith⟩

end IncrementalProperties

section SectorBounds

private lemma norm_sq_toLp_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

private lemma inner_toLp_eq_dotProduct {d : ℕ} (a b : Fin d → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

private lemma dotProduct_pos_of_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rw [← norm_sq_toLp_eq_dotProduct]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun heq ↦ hv (congrArg WithLp.ofLp heq))

/-- Quadratic sector supply rate `[Δzᵀ Δwᵀ] * Sφ * [Δzᵀ Δwᵀ]ᵀ`. -/
def sectorSupply {q r : ℕ} (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) : ℝ := (Sum.elim Δz Δw) ⬝ᵥ (Sφ *ᵥ (Sum.elim Δz Δw))

section SectorBasic
variable {q r : ℕ}
/-- Definitional equation for `sectorSupply`. -/
theorem sectorSupply_def (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) :
    sectorSupply Sφ Δz Δw = (Sum.elim Δz Δw) ⬝ᵥ (Sφ *ᵥ (Sum.elim Δz Δw)) := rfl
/-- Evaluation of `sectorSupply`. -/
@[simp, grind =] theorem sectorSupply_apply (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) :
    sectorSupply Sφ Δz Δw = (Sum.elim Δz Δw) ⬝ᵥ (Sφ *ᵥ (Sum.elim Δz Δw)) := rfl
/-- Additivity of `sectorSupply` in the matrix argument. -/
theorem sectorSupply_add_matrix (S₁ S₂ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) :
    sectorSupply (S₁ + S₂) Δz Δw = sectorSupply S₁ Δz Δw + sectorSupply S₂ Δz Δw := by
  simp [sectorSupply_apply, Matrix.add_mulVec, dotProduct_add]
/-- Scalar homogeneity of `sectorSupply` in the matrix argument. -/
theorem sectorSupply_smul_matrix (c : ℝ) (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) :
    sectorSupply (c • Sφ) Δz Δw = c * sectorSupply Sφ Δz Δw := by
  simp [sectorSupply_apply, Matrix.smul_mulVec, dotProduct_smul]
/-- `sectorSupply` vanishes at `(0, 0)`. -/
theorem sectorSupply_zero_vec (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) :
    sectorSupply Sφ 0 0 = 0 := by
  have hzero : Sum.elim (0 : Fin q → ℝ) (0 : Fin r → ℝ) = 0 := by ext i; cases i <;> rfl
  simp [sectorSupply_apply, hzero]

private lemma sectorSupply_fromBlocks (A : Matrix (Fin q) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (C : Matrix (Fin r) (Fin q) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) :
    sectorSupply (Matrix.fromBlocks A B C D) Δz Δw =
      Δz ⬝ᵥ (A *ᵥ Δz) + Δz ⬝ᵥ (B *ᵥ Δw) + Δw ⬝ᵥ (C *ᵥ Δz) + Δw ⬝ᵥ (D *ᵥ Δw) := by
  rw [sectorSupply_apply, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]; ring

section SectorPred
variable (φ : (Fin q → ℝ) → (Fin r → ℝ)) (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
/-- `φ` satisfies the incremental sector bound defined by `Sφ`. -/
def HasSectorBound : Prop := ∀ z₁ z₂ : Fin q → ℝ, sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) ≤ 0
/-- Definitional equation for `HasSectorBound`. -/
theorem hasSectorBound_def : HasSectorBound φ Sφ =
    ∀ z₁ z₂ : Fin q → ℝ, sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) ≤ 0 := rfl
/-- Characterization of `HasSectorBound`. -/
@[simp, grind =] theorem hasSectorBound_iff : HasSectorBound φ Sφ ↔
    ∀ z₁ z₂ : Fin q → ℝ, sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) ≤ 0 := Iff.rfl
/-- `φ` satisfies the strict incremental sector bound defined by `Sφ`. -/
def HasStrictSectorBound : Prop := ∀ z₁ z₂ : Fin q → ℝ,
  (z₁ - z₂, φ z₁ - φ z₂) ≠ (0, 0) → sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) < 0
/-- Definitional equation for `HasStrictSectorBound`. -/
theorem hasStrictSectorBound_def : HasStrictSectorBound φ Sφ = ∀ z₁ z₂ : Fin q → ℝ,
    (z₁ - z₂, φ z₁ - φ z₂) ≠ (0, 0) → sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) < 0 := rfl
/-- Characterization of `HasStrictSectorBound`. -/
@[simp, grind =] theorem hasStrictSectorBound_iff : HasStrictSectorBound φ Sφ ↔
    ∀ z₁ z₂ : Fin q → ℝ, (z₁ - z₂, φ z₁ - φ z₂) ≠ (0, 0) →
      sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) < 0 := Iff.rfl
/-- Since `φ` is single-valued, `(z₁ - z₂, φ z₁ - φ z₂) ≠ (0, 0)` reduces to `z₁ - z₂ ≠ 0`. -/
theorem hasStrictSectorBound_iff_of_sub_ne_zero : HasStrictSectorBound φ Sφ ↔
    ∀ z₁ z₂ : Fin q → ℝ, z₁ - z₂ ≠ 0 → sectorSupply Sφ (z₁ - z₂) (φ z₁ - φ z₂) < 0 :=
  ⟨fun h z₁ z₂ hz ↦ h z₁ z₂ fun hp ↦ hz (congrArg Prod.fst hp), fun h z₁ z₂ hp ↦
    h z₁ z₂ fun hz ↦ by obtain rfl : z₁ = z₂ := sub_eq_zero.mp hz; exact hp (by simp)⟩
end SectorPred
/-- Every strict sector bound implies the corresponding non-strict sector bound. -/
theorem HasStrictSectorBound.hasSectorBound {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} (hφ : HasStrictSectorBound φ Sφ) :
    HasSectorBound φ Sφ := fun z₁ z₂ ↦
  if hz : z₁ - z₂ = 0 then by obtain rfl : z₁ = z₂ := sub_eq_zero.mp hz; simp
  else ((hasStrictSectorBound_iff_of_sub_ne_zero φ Sφ).mp hφ z₁ z₂ hz).le
end SectorBasic

/-- Sector matrix for `μ`-strong monotonicity: `[[2 * μ * I, -I], [-I, 0]]`. -/
def sectorMonotoneMatrix (q : ℕ) (μ : ℝ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks ((2 * μ) • (1 : Matrix (Fin q) (Fin q) ℝ)) (-1) (-1) 0
/-- Definitional equation for `sectorMonotoneMatrix`. -/
theorem sectorMonotoneMatrix_def (q : ℕ) (μ : ℝ) : sectorMonotoneMatrix q μ =
    Matrix.fromBlocks ((2 * μ) • (1 : Matrix (Fin q) (Fin q) ℝ)) (-1) (-1) 0 := rfl
/-- `sectorMonotoneMatrix q μ` is symmetric. -/
theorem sectorMonotoneMatrix_isSymm (q : ℕ) (μ : ℝ) : (sectorMonotoneMatrix q μ).IsSymm := by
  rw [Matrix.IsSymm, sectorMonotoneMatrix_def, Matrix.fromBlocks_transpose]; simp
/-- Closed-form evaluation of `sectorSupply (sectorMonotoneMatrix q μ)`. -/
@[grind =] theorem sectorSupply_sectorMonotoneMatrix (q : ℕ) (μ : ℝ) (Δz Δw : Fin q → ℝ) :
    sectorSupply (sectorMonotoneMatrix q μ) Δz Δw = 2 * μ * (Δz ⬝ᵥ Δz) - 2 * (Δw ⬝ᵥ Δz) := by
  rw [sectorMonotoneMatrix_def, sectorSupply_fromBlocks]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec,
    dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul]
  rw [dotProduct_comm Δz Δw]; ring
/-- Sector matrix for `K`-Lipschitz maps: `[[-K^2 * I, 0], [0, I]]`. -/
def sectorLipschitzMatrix (q r : ℕ) (K : ℝ) : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ :=
  Matrix.fromBlocks ((-(K ^ 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 0 0 1
/-- Definitional equation for `sectorLipschitzMatrix`. -/
theorem sectorLipschitzMatrix_def (q r : ℕ) (K : ℝ) : sectorLipschitzMatrix q r K =
    Matrix.fromBlocks ((-(K ^ 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 0 0 1 := rfl
/-- `sectorLipschitzMatrix q r K` is symmetric. -/
theorem sectorLipschitzMatrix_isSymm (q r : ℕ) (K : ℝ) : (sectorLipschitzMatrix q r K).IsSymm := by
  rw [Matrix.IsSymm, sectorLipschitzMatrix_def, Matrix.fromBlocks_transpose]; simp
/-- Closed-form evaluation of `sectorSupply (sectorLipschitzMatrix q r K)`. -/
@[grind =] theorem sectorSupply_sectorLipschitzMatrix (q r : ℕ) (K : ℝ) (Δz : Fin q → ℝ)
    (Δw : Fin r → ℝ) :
    sectorSupply (sectorLipschitzMatrix q r K) Δz Δw = -(K ^ 2) * (Δz ⬝ᵥ Δz) + Δw ⬝ᵥ Δw := by
  rw [sectorLipschitzMatrix_def, sectorSupply_fromBlocks]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_smul,
    dotProduct_zero, smul_eq_mul, add_zero]
/-- Nesterov sector matrix: `[[2 * K * μ * I, -(K + μ) * I], [-(K + μ) * I, 2 * I]]`. -/
def sectorNesterovMatrix (q : ℕ) (μ K : ℝ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks ((2 * K * μ) • (1 : Matrix (Fin q) (Fin q) ℝ)) (-(K + μ) • 1)
    (-(K + μ) • 1) ((2 : ℝ) • 1)
/-- Definitional equation for `sectorNesterovMatrix`. -/
theorem sectorNesterovMatrix_def (q : ℕ) (μ K : ℝ) : sectorNesterovMatrix q μ K =
    Matrix.fromBlocks ((2 * K * μ) • (1 : Matrix (Fin q) (Fin q) ℝ)) (-(K + μ) • 1)
      (-(K + μ) • 1) ((2 : ℝ) • 1) := rfl
/-- `sectorNesterovMatrix q μ K` is symmetric. -/
theorem sectorNesterovMatrix_isSymm (q : ℕ) (μ K : ℝ) : (sectorNesterovMatrix q μ K).IsSymm := by
  rw [Matrix.IsSymm, sectorNesterovMatrix_def, Matrix.fromBlocks_transpose]; simp
/-- Closed-form evaluation of `sectorSupply (sectorNesterovMatrix q μ K)`. -/
@[grind =] theorem sectorSupply_sectorNesterovMatrix (q : ℕ) (μ K : ℝ)
    (Δz Δw : Fin q → ℝ) : sectorSupply (sectorNesterovMatrix q μ K) Δz Δw =
      2 * K * μ * (Δz ⬝ᵥ Δz) - 2 * (K + μ) * (Δw ⬝ᵥ Δz) + 2 * (Δw ⬝ᵥ Δw) := by
  rw [sectorNesterovMatrix_def, sectorSupply_fromBlocks]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm Δz Δw]; ring

private lemma sectorSupply_sectorNesterovMatrix_eq_disk {q : ℕ} (μ K : ℝ) (Δz Δw : Fin q → ℝ) :
    sectorSupply (sectorNesterovMatrix q μ K) Δz Δw =
      2 * (‖WithLp.toLp 2 Δw - ((μ + K) / 2) • WithLp.toLp 2 Δz‖ ^ 2 -
        ((K - μ) / 2) ^ 2 * ‖WithLp.toLp 2 Δz‖ ^ 2) := by
  rw [sectorSupply_sectorNesterovMatrix, ← norm_sq_toLp_eq_dotProduct Δz,
    ← norm_sq_toLp_eq_dotProduct Δw, ← inner_toLp_eq_dotProduct Δw Δz, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring

/-- Every `μ`-strongly monotone map satisfies `sectorMonotoneMatrix q μ`. -/
theorem hasSectorBound_monotone_of_isStronglyMonotoneOperatorOn {q : ℕ} {μ : ℝ}
    {φ : (Fin q → ℝ) → (Fin q → ℝ)} (hμ : 0 < μ)
    (hφ : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (fun x ↦ WithLp.toLp 2 (φ (WithLp.ofLp x)))) :
    HasSectorBound φ (sectorMonotoneMatrix q μ) := fun z₁ z₂ ↦ by
  have hμ_le : 0 ≤ μ := hμ.le
  have hm := hφ (WithLp.toLp 2 z₁) (Set.mem_univ _) (WithLp.toLp 2 z₂) (Set.mem_univ _)
  change μ * ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 ≤
    ⟪WithLp.toLp 2 (φ z₁ - φ z₂), WithLp.toLp 2 (z₁ - z₂)⟫_ℝ at hm
  rw [norm_sq_toLp_eq_dotProduct, inner_toLp_eq_dotProduct] at hm
  rw [sectorSupply_sectorMonotoneMatrix]
  linarith [hm, hμ_le]
/-- The gradient of a differentiable `μ`-strongly convex function (`0 < μ`) satisfies
`sectorMonotoneMatrix d μ`. -/
theorem hasSectorBound_monotone_of_strongConvexOn {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ z : EuclideanSpace ℝ (Fin d), HasFDerivAt f (innerSL ℝ (g z)) z) :
    HasSectorBound (fun z : Fin d → ℝ ↦ WithLp.ofLp (g (WithLp.toLp 2 z)))
      (sectorMonotoneMatrix d μ) :=
  hasSectorBound_monotone_of_isStronglyMonotoneOperatorOn hμ fun x _ y _ ↦
    TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x y
/-- Every `K`-Lipschitz map (`0 < K`) satisfies `sectorLipschitzMatrix q r K`. -/
theorem hasSectorBound_lipschitz_of_lipschitzWith {q r : ℕ} {K : NNReal}
    {φ : (Fin q → ℝ) → (Fin r → ℝ)} (hK : 0 < K)
    (hφ : LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin q) ↦ (WithLp.toLp 2 (φ (WithLp.ofLp x)) :
        EuclideanSpace ℝ (Fin r)))) :
    HasSectorBound φ (sectorLipschitzMatrix q r (K : ℝ)) := fun z₁ z₂ ↦ by
  have hK_pos : (0 : ℝ) < K := hK
  have hl := hφ.dist_le_mul (WithLp.toLp 2 z₁) (WithLp.toLp 2 z₂)
  rw [dist_eq_norm, dist_eq_norm] at hl
  change ‖WithLp.toLp 2 (φ z₁ - φ z₂)‖ ≤ (K : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ at hl
  have hsq : ‖WithLp.toLp 2 (φ z₁ - φ z₂)‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 := by
    rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hl
  rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct] at hsq
  rw [sectorSupply_sectorLipschitzMatrix]; linarith [hsq, hK_pos]
/-- The gradient of a `K`-Lipschitz-gradient function (`0 < K`) satisfies
`sectorLipschitzMatrix d d K`. -/
theorem hasSectorBound_lipschitz_of_hasLipschitzGrad {d : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : 0 < K) (hsmooth : TauCeti.HasLipschitzGrad K f g) :
    HasSectorBound (fun z : Fin d → ℝ ↦ WithLp.ofLp (g (WithLp.toLp 2 z)))
      (sectorLipschitzMatrix d d K) := by
  have hlip : LipschitzWith (Real.toNNReal K) g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK.le]; exact hsmooth.lipschitz x y
  have hbound := hasSectorBound_lipschitz_of_lipschitzWith (q := d) (r := d)
    (φ := fun z ↦ WithLp.ofLp (g (WithLp.toLp 2 z))) (Real.toNNReal_pos.mpr hK) hlip
  simpa only [Real.coe_toNNReal K hK.le] using hbound
/-- Scaling a sector bound by `c ≥ 0` preserves `HasSectorBound`. -/
theorem hasSectorBound_smul {q r : ℕ} {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hφ : HasSectorBound φ Sφ) : HasSectorBound φ (c • Sφ) := fun z₁ z₂ ↦ by
  rw [sectorSupply_smul_matrix]; exact mul_nonpos_of_nonneg_of_nonpos hc (hφ z₁ z₂)
/-- Nonnegative conic combinations of sector bounds are valid sector bounds. -/
theorem hasSectorBound_conic_add {q r : ℕ} {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {S₁ S₂ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h₁ : HasSectorBound φ S₁) (h₂ : HasSectorBound φ S₂) :
    HasSectorBound φ (α • S₁ + β • S₂) := fun z₁ z₂ ↦ by
  rw [sectorSupply_add_matrix, sectorSupply_smul_matrix, sectorSupply_smul_matrix]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (h₁ z₁ z₂))
    (mul_nonpos_of_nonneg_of_nonpos hβ (h₂ z₁ z₂))
/-- Scaling a strict sector bound by `c > 0` preserves `HasStrictSectorBound`. -/
theorem hasStrictSectorBound_smul {q r : ℕ} {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {c : ℝ}
    (hc : 0 < c) (hφ : HasStrictSectorBound φ Sφ) : HasStrictSectorBound φ (c • Sφ) :=
  fun z₁ z₂ hne ↦ by rw [sectorSupply_smul_matrix]; exact mul_neg_of_pos_of_neg hc (hφ z₁ z₂ hne)
/-- Conic combination of a strict (`α > 0`) and non-strict (`β ≥ 0`) sector bound is strict. -/
theorem hasStrictSectorBound_conic_add {q r : ℕ} {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {S₁ S₂ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (h₁ : HasStrictSectorBound φ S₁) (h₂ : HasSectorBound φ S₂) :
    HasStrictSectorBound φ (α • S₁ + β • S₂) := fun z₁ z₂ hne ↦ by
  rw [sectorSupply_add_matrix, sectorSupply_smul_matrix, sectorSupply_smul_matrix]
  linarith [mul_neg_of_pos_of_neg hα (h₁ z₁ z₂ hne), mul_nonpos_of_nonneg_of_nonpos hβ (h₂ z₁ z₂)]
/-- Relaxing `μ` to `μ' < μ` turns a monotone sector bound into a strict sector bound. -/
theorem hasStrictSectorBound_monotone_of_lt {q : ℕ} {φ : (Fin q → ℝ) → (Fin q → ℝ)}
    {μ μ' : ℝ} (hμ : μ' < μ) (hφ : HasSectorBound φ (sectorMonotoneMatrix q μ)) :
    HasStrictSectorBound φ (sectorMonotoneMatrix q μ') := by
  rw [hasStrictSectorBound_iff_of_sub_ne_zero]; intro z₁ z₂ hz
  have hle := hφ z₁ z₂; rw [sectorSupply_sectorMonotoneMatrix] at hle ⊢
  have hdot := dotProduct_pos_of_ne_zero hz; nlinarith
/-- Relaxing `K` (`0 ≤ K < K'`) turns a Lipschitz sector bound into a strict sector bound. -/
theorem hasStrictSectorBound_lipschitz_of_lt {q r : ℕ} {φ : (Fin q → ℝ) → (Fin r → ℝ)}
    {K K' : ℝ} (hK0 : 0 ≤ K) (hK : K < K') (hφ : HasSectorBound φ (sectorLipschitzMatrix q r K)) :
    HasStrictSectorBound φ (sectorLipschitzMatrix q r K') := by
  rw [hasStrictSectorBound_iff_of_sub_ne_zero]; intro z₁ z₂ hz
  have hle := hφ z₁ z₂; rw [sectorSupply_sectorLipschitzMatrix] at hle ⊢
  have hdot := dotProduct_pos_of_ne_zero hz; have hsq : K ^ 2 < K' ^ 2 := sq_lt_sq' (by linarith) hK
  nlinarith
/-- Nesterov's interpolation sector bound in arbitrary dimension `d` (`0 < μ`, `0 < K`). -/
theorem hasSectorBound_nesterov_of_strongConvexOn_of_hasLipschitzGrad {d : ℕ} {μ K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hK : 0 < K) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad K f g) :
    HasSectorBound (fun z : Fin d → ℝ ↦ WithLp.ofLp (g (WithLp.toLp 2 z)))
      (sectorNesterovMatrix d μ K) := by
  intro z₁ z₂; rw [sectorSupply_sectorNesterovMatrix]
  set dw := WithLp.ofLp (g (WithLp.toLp 2 z₁)) - WithLp.ofLp (g (WithLp.toLp 2 z₂))
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hμ hK hf hsmooth (WithLp.toLp 2 z₁) (WithLp.toLp 2 z₂)
  change μ * K / (μ + K) * ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 + 1 / (μ + K) * ‖WithLp.toLp 2 dw‖ ^ 2 ≤
    ⟪WithLp.toLp 2 dw, WithLp.toLp 2 (z₁ - z₂)⟫_ℝ at hnest
  rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct, inner_toLp_eq_dotProduct] at hnest
  have hsum : 0 < μ + K := add_pos hμ hK
  have hmul := mul_le_mul_of_nonneg_left hnest hsum.le
  rw [show (μ + K) * (μ * K / (μ + K) * ((z₁ - z₂) ⬝ᵥ (z₁ - z₂)) + 1 / (μ + K) * (dw ⬝ᵥ dw)) =
    μ * K * ((z₁ - z₂) ⬝ᵥ (z₁ - z₂)) + dw ⬝ᵥ dw from by
      have hne := hsum.ne'; field_simp] at hmul; linarith
/-- In dimension `1`, every `μ`-strongly monotone (`0 < μ`) and `K`-Lipschitz (`0 < K`) map
satisfies `sectorNesterovMatrix 1 μ K`. -/
theorem hasSectorBound_nesterov_fin_one_of_isStronglyMonotone_of_lipschitzWith
    {μ : ℝ} {K : NNReal} {φ : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (hμ : 0 < μ) (hK : 0 < K)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (fun x ↦ WithLp.toLp 2 (φ (WithLp.ofLp x))))
    (hlip : LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (WithLp.toLp 2 (φ (WithLp.ofLp x)) :
        EuclideanSpace ℝ (Fin 1)))) :
    HasSectorBound φ (sectorNesterovMatrix 1 μ (K : ℝ)) := by
  have hμ_le : 0 ≤ μ := hμ.le
  intro z₁ z₂; rw [sectorSupply_sectorNesterovMatrix]
  set Δz := (z₁ - z₂) 0; set Δw := (φ z₁ - φ z₂) 0
  have hzz : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) = Δz ^ 2 := by simp [dotProduct, Δz, sq]
  have hww : (φ z₁ - φ z₂) ⬝ᵥ (φ z₁ - φ z₂) = Δw ^ 2 := by simp [dotProduct, Δw, sq]
  have hwz : (φ z₁ - φ z₂) ⬝ᵥ (z₁ - z₂) = Δw * Δz := by simp [dotProduct, Δw, Δz]
  have hm := hmono (WithLp.toLp 2 z₁) (Set.mem_univ _) (WithLp.toLp 2 z₂) (Set.mem_univ _)
  have hl := hlip.dist_le_mul (WithLp.toLp 2 z₁) (WithLp.toLp 2 z₂)
  rw [dist_eq_norm, dist_eq_norm] at hl
  change μ * ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 ≤
    ⟪WithLp.toLp 2 (φ z₁ - φ z₂), WithLp.toLp 2 (z₁ - z₂)⟫_ℝ at hm
  change ‖WithLp.toLp 2 (φ z₁ - φ z₂)‖ ≤ (K : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ at hl
  have hlsq : ‖WithLp.toLp 2 (φ z₁ - φ z₂)‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ‖WithLp.toLp 2 (z₁ - z₂)‖ ^ 2 := by
    rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hl
  rw [norm_sq_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, hzz, hwz] at hm
  rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct, hzz, hww] at hlsq
  have habs : |Δw| ≤ (K : ℝ) * |Δz| := le_of_sq_le_sq
    (by simpa only [sq_abs, mul_pow] using hlsq) (mul_nonneg hK.le (abs_nonneg _))
  have hprod : 0 ≤ (Δw - μ * Δz) * ((K : ℝ) * Δz - Δw) := by
    rcases lt_trichotomy Δz 0 with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by nlinarith))
        (sub_nonpos.mpr (by linarith [neg_le_of_abs_le (by simpa [abs_of_neg hlt] using habs)]))
    · simp [heq, show Δw = 0 by simpa [heq] using habs]
    · exact mul_nonneg (sub_nonneg.mpr (by nlinarith))
        (sub_nonneg.mpr (by linarith [le_of_abs_le (by simpa [abs_of_pos hgt] using habs)]))
  rw [hzz, hww, hwz]; nlinarith
/-- Perturbing a Nesterov sector bound with `μ' < μ ≤ K < K'` yields a strict sector bound. -/
theorem hasStrictSectorBound_nesterov_of_lt {q : ℕ} {φ : (Fin q → ℝ) → (Fin q → ℝ)}
    {μ μ' K K' : ℝ} (hμK : μ ≤ K) (hμ' : μ' < μ) (hK' : K < K')
    (hφ : HasSectorBound φ (sectorNesterovMatrix q μ K)) :
    HasStrictSectorBound φ (sectorNesterovMatrix q μ' K') := by
  intro z₁ z₂ hne
  set x : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (z₁ - z₂)
  set y : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (φ z₁ - φ z₂)
  set c := (μ + K) / 2; set r := (K - μ) / 2; set c' := (μ' + K') / 2; set r' := (K' - μ') / 2
  have hle := hφ z₁ z₂; rw [sectorSupply_sectorNesterovMatrix_eq_disk] at hle
  change 2 * (‖y - c • x‖ ^ 2 - r ^ 2 * ‖x‖ ^ 2) ≤ 0 at hle
  have hdisk : ‖y - c • x‖ ≤ r * ‖x‖ := le_of_sq_le_sq
    (by rw [mul_pow]; linarith) (mul_nonneg (by dsimp only [r]; linarith) (norm_nonneg _))
  have hx_ne : x ≠ 0 := fun hx0 ↦ hne (Prod.ext
    (by ext i; exact congrFun (congrArg WithLp.ofLp hx0) i)
    (by have hy0 := norm_le_zero_iff.mp (by simpa [hx0] using hdisk)
        ext i; exact congrFun (congrArg WithLp.ofLp hy0) i))
  have htri : ‖y - c' • x‖ ≤ (r + |c - c'|) * ‖x‖ := by
    rw [show y - c' • x = (y - c • x) + (c - c') • x by rw [sub_smul]; abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; linarith)
  have hrad_lt : r + |c - c'| < r' := by
    dsimp only [r, c, c', r']; rcases le_total (c - c') 0 with hcc | hcc <;>
      [rw [abs_of_nonpos hcc]; rw [abs_of_nonneg hcc]] <;> dsimp only [c, c'] at * <;> linarith
  have hlt := htri.trans_lt (mul_lt_mul_of_pos_right hrad_lt (norm_pos_iff.mpr hx_ne))
  have hlt_sq := sq_lt_sq' (by linarith [norm_nonneg (y - c' • x), hlt]) hlt
  rw [sectorSupply_sectorNesterovMatrix_eq_disk]
  change 2 * (‖y - c' • x‖ ^ 2 - r' ^ 2 * ‖x‖ ^ 2) < 0; rw [mul_pow] at hlt_sq; linarith
end SectorBounds

/-! ### Section 3: Incremental Dissipativity and Local Dissipation LMI (Lemma 1) -/

section IncrementalDissipativity

section IncDiss
variable {X U Y : Type*} [Zero X] [Sub X] [Sub U] [Sub Y]
  (step : X → U → X) (out : X → U → Y) (s : Y → U → ℝ) (γ : ℝ) (V : X → ℝ)
/-- Incremental dissipativity of `(step, out)` with respect to supply `s`, rate `γ ∈ (0, 1]`,
and positive definite storage function `V`. -/
def IsIncDissipative : Prop :=
  γ ∈ Set.Ioc (0 : ℝ) 1 ∧ V 0 = 0 ∧ (∀ x : X, x ≠ 0 → 0 < V x) ∧ ∀ x₁ x₂ : X, ∀ u₁ u₂ : U,
    V (step x₁ u₁ - step x₂ u₂) - γ * V (x₁ - x₂) ≤ s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)
/-- Definitional equation for `IsIncDissipative`. -/
theorem isIncDissipative_def : IsIncDissipative step out s γ V =
    (γ ∈ Set.Ioc (0 : ℝ) 1 ∧ V 0 = 0 ∧ (∀ x : X, x ≠ 0 → 0 < V x) ∧ ∀ x₁ x₂ : X, ∀ u₁ u₂ : U,
      V (step x₁ u₁ - step x₂ u₂) - γ * V (x₁ - x₂) ≤ s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)) := rfl
/-- Characterization of `IsIncDissipative`. -/
@[simp, grind =] theorem isIncDissipative_iff : IsIncDissipative step out s γ V ↔
    (γ ∈ Set.Ioc (0 : ℝ) 1 ∧ V 0 = 0 ∧ (∀ x : X, x ≠ 0 → 0 < V x) ∧ ∀ x₁ x₂ : X, ∀ u₁ u₂ : U,
      V (step x₁ u₁ - step x₂ u₂) - γ * V (x₁ - x₂) ≤
        s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)) := Iff.rfl
end IncDiss

section QuadIncDiss
variable {n : ℕ} {U Y : Type*} [Sub U] [Sub Y]
  (step : (Fin n → ℝ) → U → (Fin n → ℝ)) (out : (Fin n → ℝ) → U → Y)
  (s : Y → U → ℝ) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
/-- Quadratic incremental dissipativity with storage `P.toQuadraticForm'` (`P.PosDef`) and
`γ ∈ (0, 1]`. -/
def IsQuadIncDissipative : Prop :=
  P.PosDef ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ x₁ x₂ : Fin n → ℝ, ∀ u₁ u₂ : U,
    P.toQuadraticForm' (step x₁ u₁ - step x₂ u₂) - γ * P.toQuadraticForm' (x₁ - x₂) ≤
      s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)
/-- Definitional equation for `IsQuadIncDissipative`. -/
theorem isQuadIncDissipative_def : IsQuadIncDissipative step out s γ P =
    (P.PosDef ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ x₁ x₂ : Fin n → ℝ, ∀ u₁ u₂ : U,
      P.toQuadraticForm' (step x₁ u₁ - step x₂ u₂) - γ * P.toQuadraticForm' (x₁ - x₂) ≤
        s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)) := rfl
/-- Characterization of `IsQuadIncDissipative`. -/
@[simp, grind =] theorem isQuadIncDissipative_iff : IsQuadIncDissipative step out s γ P ↔
    (P.PosDef ∧ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ x₁ x₂ : Fin n → ℝ, ∀ u₁ u₂ : U,
      P.toQuadraticForm' (step x₁ u₁ - step x₂ u₂) - γ * P.toQuadraticForm' (x₁ - x₂) ≤
        s (out x₁ u₁ - out x₂ u₂) (u₁ - u₂)) := Iff.rfl
end QuadIncDiss
/-- Quadratic incremental dissipativity implies `IsIncDissipative` with storage
`P.toQuadraticForm'`. -/
theorem IsQuadIncDissipative.isIncDissipative {n : ℕ} {U Y : Type*} [Sub U] [Sub Y]
    {step : (Fin n → ℝ) → U → (Fin n → ℝ)} {out : (Fin n → ℝ) → U → Y}
    {s : Y → U → ℝ} {γ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsQuadIncDissipative step out s γ P) :
    IsIncDissipative step out s γ P.toQuadraticForm' :=
  ⟨h.2.1, QuadraticMap.map_zero _, fun _ hx ↦ by
    simpa only [Matrix.toQuadraticForm'_apply, star_trivial] using h.1.dotProduct_mulVec_pos hx,
   h.2.2⟩

/-- Local quadratic supply rate combining `α * s_φ(Δz, Δw)` and `(Q, S, R)` on `(Δy, Δu)`. -/
def localSupplyRate {q r p m : ℕ} (α : ℝ)
    (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) (Δy : Fin p → ℝ) (Δu : Fin m → ℝ) : ℝ :=
  α * sectorSupply Sφ Δz Δw +
    (Sum.elim Δy Δu) ⬝ᵥ ((Matrix.fromBlocks Q S Sᵀ R) *ᵥ (Sum.elim Δy Δu))
section LocalSupply
variable {q r p m : ℕ} (α : ℝ) (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ)
  (Q : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
/-- Definitional equation for `localSupplyRate`. -/
theorem localSupplyRate_def (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) (Δy : Fin p → ℝ) (Δu : Fin m → ℝ) :
    localSupplyRate α Sφ Q S R Δz Δw Δy Δu = α * sectorSupply Sφ Δz Δw +
      (Sum.elim Δy Δu) ⬝ᵥ ((Matrix.fromBlocks Q S Sᵀ R) *ᵥ (Sum.elim Δy Δu)) := rfl
/-- Evaluation of `localSupplyRate`. -/
@[simp, grind =] theorem localSupplyRate_apply (Δz : Fin q → ℝ) (Δw : Fin r → ℝ)
    (Δy : Fin p → ℝ) (Δu : Fin m → ℝ) : localSupplyRate α Sφ Q S R Δz Δw Δy Δu =
      α * sectorSupply Sφ Δz Δw +
        (Sum.elim Δy Δu) ⬝ᵥ ((Matrix.fromBlocks Q S Sᵀ R) *ᵥ (Sum.elim Δy Δu)) := rfl
/-- Explicit expansion of `localSupplyRate` into quadratic and bilinear forms. -/
theorem localSupplyRate_eq (Δz : Fin q → ℝ) (Δw : Fin r → ℝ) (Δy : Fin p → ℝ) (Δu : Fin m → ℝ) :
    localSupplyRate α Sφ Q S R Δz Δw Δy Δu = α * sectorSupply Sφ Δz Δw +
      Δy ⬝ᵥ (Q *ᵥ Δy) + 2 * (Δy ⬝ᵥ (S *ᵥ Δu)) + Δu ⬝ᵥ (R *ᵥ Δu) := by
  rw [localSupplyRate_apply, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add,
    show Δu ⬝ᵥ (Sᵀ *ᵥ Δy) = Δy ⬝ᵥ (S *ᵥ Δu) by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]]
  ring
/-- `localSupplyRate` vanishes at zero signals. -/
theorem localSupplyRate_zero : localSupplyRate α Sφ Q S R 0 0 0 0 = 0 := by simp
end LocalSupply

/-- Local LTI state update `x⁺ = A x + B u + G w`. -/
def ltiStep {n m r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) :
    Fin n → ℝ := A *ᵥ x + B *ᵥ uw.1 + G *ᵥ uw.2
section LTIStep
variable {n m r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin r) ℝ)
/-- Definitional equation for `ltiStep`. -/
theorem ltiStep_def (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiStep A B G x uw = A *ᵥ x + B *ᵥ uw.1 + G *ᵥ uw.2 := rfl
/-- Evaluation of `ltiStep`. -/
@[simp, grind =] theorem ltiStep_apply (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiStep A B G x uw = A *ᵥ x + B *ᵥ uw.1 + G *ᵥ uw.2 := rfl
/-- `ltiStep` maps `(0, (0, 0))` to `0`. -/
theorem ltiStep_zero : ltiStep A B G 0 (0, 0) = 0 := by simp [ltiStep_apply]
/-- Linearity of `ltiStep` in state-input differences. -/
theorem ltiStep_sub (x₁ x₂ : Fin n → ℝ) (uw₁ uw₂ : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiStep A B G x₁ uw₁ - ltiStep A B G x₂ uw₂ = ltiStep A B G (x₁ - x₂) (uw₁ - uw₂) := by
  ext i; simp only [ltiStep_apply, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub,
    Pi.sub_apply, Pi.add_apply]; ring
end LTIStep

/-- Local LTI output map `(y, z) = (Ccon x + Dcon u + Hcon w, Copt x + Dopt u + Hopt w)`. -/
def ltiOut {n m r p q : ℕ} (Ccon : Matrix (Fin p) (Fin n) ℝ) (Dcon : Matrix (Fin p) (Fin m) ℝ)
    (Hcon : Matrix (Fin p) (Fin r) ℝ) (Copt : Matrix (Fin q) (Fin n) ℝ)
    (Dopt : Matrix (Fin q) (Fin m) ℝ) (Hopt : Matrix (Fin q) (Fin r) ℝ)
    (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (Ccon *ᵥ x + Dcon *ᵥ uw.1 + Hcon *ᵥ uw.2, Copt *ᵥ x + Dopt *ᵥ uw.1 + Hopt *ᵥ uw.2)
section LTIOut
variable {n m r p q : ℕ} (Ccon : Matrix (Fin p) (Fin n) ℝ) (Dcon : Matrix (Fin p) (Fin m) ℝ)
  (Hcon : Matrix (Fin p) (Fin r) ℝ) (Copt : Matrix (Fin q) (Fin n) ℝ)
  (Dopt : Matrix (Fin q) (Fin m) ℝ) (Hopt : Matrix (Fin q) (Fin r) ℝ)
/-- Definitional equation for `ltiOut`. -/
theorem ltiOut_def (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiOut Ccon Dcon Hcon Copt Dopt Hopt x uw = (Ccon *ᵥ x + Dcon *ᵥ uw.1 + Hcon *ᵥ uw.2,
      Copt *ᵥ x + Dopt *ᵥ uw.1 + Hopt *ᵥ uw.2) := rfl
/-- Evaluation of `ltiOut`. -/
@[simp, grind =] theorem ltiOut_apply (x : Fin n → ℝ) (uw : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiOut Ccon Dcon Hcon Copt Dopt Hopt x uw = (Ccon *ᵥ x + Dcon *ᵥ uw.1 + Hcon *ᵥ uw.2,
      Copt *ᵥ x + Dopt *ᵥ uw.1 + Hopt *ᵥ uw.2) := rfl
/-- `ltiOut` maps `(0, (0, 0))` to `(0, 0)`. -/
theorem ltiOut_zero : ltiOut Ccon Dcon Hcon Copt Dopt Hopt 0 (0, 0) = (0, 0) := by
  simp [ltiOut_apply]
/-- Linearity of `ltiOut` in state-input differences. -/
theorem ltiOut_sub (x₁ x₂ : Fin n → ℝ) (uw₁ uw₂ : (Fin m → ℝ) × (Fin r → ℝ)) :
    ltiOut Ccon Dcon Hcon Copt Dopt Hopt x₁ uw₁ - ltiOut Ccon Dcon Hcon Copt Dopt Hopt x₂ uw₂ =
      ltiOut Ccon Dcon Hcon Copt Dopt Hopt (x₁ - x₂) (uw₁ - uw₂) := by
  ext i <;> simp only [Prod.fst_sub, Prod.snd_sub, ltiOut_apply, Matrix.mulVec_sub,
    Pi.sub_apply, Pi.add_apply] <;> ring
end LTIOut

private lemma dotProduct_transpose_mul_mul_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (K : Matrix ι ι ℝ) (v : κ → ℝ) :
    v ⬝ᵥ ((Mᵀ * K * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (K *ᵥ (M *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
private lemma transpose_mul_mul_isSymm {ι κ : Type*} [Fintype ι]
    (M : Matrix ι κ ℝ) {K : Matrix ι ι ℝ} (hK : K.IsSymm) : (Mᵀ * K * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, hK.eq]
section LocalLMI
variable {n m r p q : ℕ}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin r) ℝ)
  (Ccon : Matrix (Fin p) (Fin n) ℝ) (Dcon : Matrix (Fin p) (Fin m) ℝ)
  (Hcon : Matrix (Fin p) (Fin r) ℝ) (Copt : Matrix (Fin q) (Fin n) ℝ)
  (Dopt : Matrix (Fin q) (Fin m) ℝ) (Hopt : Matrix (Fin q) (Fin r) ℝ)

/-- Local dissipation LMI matrix on `Fin n ⊕ Fin m ⊕ Fin r`. -/
def localDissipationLMI (P : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ)
    (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin r) (Fin n ⊕ Fin m ⊕ Fin r) ℝ :=
  let M₁ : Matrix (Fin n ⊕ Fin n) _ ℝ := Matrix.fromBlocks A (Matrix.fromCols B G) 1 0
  let M₂ : Matrix (Fin q ⊕ Fin r) _ ℝ :=
    Matrix.fromBlocks Copt (Matrix.fromCols Dopt Hopt) 0 (Matrix.fromCols 0 1)
  let M₃ : Matrix (Fin p ⊕ Fin m) _ ℝ :=
    Matrix.fromBlocks Ccon (Matrix.fromCols Dcon Hcon) 0 (Matrix.fromCols 1 0)
  M₁ᵀ * Matrix.fromBlocks (-P) 0 0 (γ • P) * M₁ + α • (M₂ᵀ * Sφ * M₂) +
    M₃ᵀ * Matrix.fromBlocks Q S Sᵀ R * M₃
/-- Definitional equation for `localDissipationLMI`. -/
theorem localDissipationLMI_def (P : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ)
    (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R =
      let M₁ : Matrix (Fin n ⊕ Fin n) _ ℝ := Matrix.fromBlocks A (Matrix.fromCols B G) 1 0
      let M₂ : Matrix (Fin q ⊕ Fin r) _ ℝ :=
        Matrix.fromBlocks Copt (Matrix.fromCols Dopt Hopt) 0 (Matrix.fromCols 0 1)
      let M₃ : Matrix (Fin p ⊕ Fin m) _ ℝ :=
        Matrix.fromBlocks Ccon (Matrix.fromCols Dcon Hcon) 0 (Matrix.fromCols 1 0)
      M₁ᵀ * Matrix.fromBlocks (-P) 0 0 (γ • P) * M₁ + α • (M₂ᵀ * Sφ * M₂) +
        M₃ᵀ * Matrix.fromBlocks Q S Sᵀ R * M₃ := rfl
/-- `localDissipationLMI` is symmetric whenever `P`, `Sφ`, `Q`, and `R` are symmetric. -/
theorem localDissipationLMI_isSymm {P : Matrix (Fin n) (Fin n) ℝ} (γ α : ℝ)
    {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (S : Matrix (Fin p) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsSymm) (hSφ : Sφ.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R).IsSymm := by
  rw [localDissipationLMI_def]
  have h1 : (Matrix.fromBlocks (-P) 0 0 (γ • P)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_zero, hP.eq]
  have h3 : (Matrix.fromBlocks Q S Sᵀ R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, hQ.eq, hR.eq]
  exact ((transpose_mul_mul_isSymm _ h1).add ((transpose_mul_mul_isSymm _ hSφ).smul α)).add
    (transpose_mul_mul_isSymm _ h3)
/-- Exact quadratic form identity for `localDissipationLMI` evaluated at `(Δx, Δu, Δw)`. -/
@[simp, grind =] theorem dotProduct_localDissipationLMI_mulVec
    (P : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ)
    (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Δx : Fin n → ℝ) (Δu : Fin m → ℝ) (Δw : Fin r → ℝ) :
    (Sum.elim Δx (Sum.elim Δu Δw)) ⬝ᵥ
        (localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R *ᵥ
          Sum.elim Δx (Sum.elim Δu Δw)) =
      -P.toQuadraticForm' (ltiStep A B G Δx (Δu, Δw)) + γ * P.toQuadraticForm' Δx +
        localSupplyRate α Sφ Q S R (ltiOut Ccon Dcon Hcon Copt Dopt Hopt Δx (Δu, Δw)).2 Δw
          (ltiOut Ccon Dcon Hcon Copt Dopt Hopt Δx (Δu, Δw)).1 Δu := by
  rw [localDissipationLMI_def]; dsimp only
  let v := Sum.elim Δx (Sum.elim Δu Δw)
  have hM₁ : (Matrix.fromBlocks A (Matrix.fromCols B G) 1 0 : Matrix (Fin n ⊕ Fin n) _ ℝ) *ᵥ v =
      Sum.elim (ltiStep A B G Δx (Δu, Δw)) Δx := by
    simp [v, Matrix.fromBlocks_mulVec, ltiStep_apply, add_assoc]
  have hM₂ : (Matrix.fromBlocks Copt (Matrix.fromCols Dopt Hopt) 0 (Matrix.fromCols 0 1) :
      Matrix (Fin q ⊕ Fin r) _ ℝ) *ᵥ v =
      Sum.elim (ltiOut Ccon Dcon Hcon Copt Dopt Hopt Δx (Δu, Δw)).2 Δw := by
    simp [v, Matrix.fromBlocks_mulVec, ltiOut_apply, add_assoc]
  have hM₃ : (Matrix.fromBlocks Ccon (Matrix.fromCols Dcon Hcon) 0 (Matrix.fromCols 1 0) :
      Matrix (Fin p ⊕ Fin m) _ ℝ) *ᵥ v =
      Sum.elim (ltiOut Ccon Dcon Hcon Copt Dopt Hopt Δx (Δu, Δw)).1 Δu := by
    simp [v, Matrix.fromBlocks_mulVec, ltiOut_apply, add_assoc]
  change v ⬝ᵥ (_ *ᵥ v) = _
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_mul_mulVec,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec, hM₁, hM₂, hM₃,
    show (Sum.elim (ltiStep A B G Δx (Δu, Δw)) Δx) ⬝ᵥ (Matrix.fromBlocks (-P) 0 0 (γ • P) *ᵥ
        Sum.elim (ltiStep A B G Δx (Δu, Δw)) Δx) =
      -P.toQuadraticForm' (ltiStep A B G Δx (Δu, Δw)) + γ * P.toQuadraticForm' Δx by
        rw [Matrix.fromBlocks_mulVec]
        simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
          zero_add, sumElim_dotProduct_sumElim, Matrix.neg_mulVec, Matrix.smul_mulVec,
          dotProduct_neg, dotProduct_smul, smul_eq_mul, Matrix.toQuadraticForm'_apply],
    localSupplyRate_apply, sectorSupply_apply]
  ring
/-- Quadratic-form equivalence for `IsQuadIncDissipative` of the local LTI plant (without
requiring symmetry of `Sφ, Q, R`). -/
theorem isQuadIncDissipative_iff_forall_dotProduct
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (α : ℝ) (Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    IsQuadIncDissipative (ltiStep A B G) (ltiOut Ccon Dcon Hcon Copt Dopt Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P ↔
      ∀ v : Fin n ⊕ Fin m ⊕ Fin r → ℝ, 0 ≤ v ⬝ᵥ
        (localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R *ᵥ v) := by
  refine ⟨fun hdis v ↦ ?_, fun hnonneg ↦ ⟨hP, hγ, fun x₁ x₂ ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ↦ ?_⟩⟩
  · have hv : v = Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr ∘ Sum.inl)
        (v ∘ Sum.inr ∘ Sum.inr)) := by ext i; rcases i with i | (i | i) <;> rfl
    rw [hv, dotProduct_localDissipationLMI_mulVec]
    have hineq := hdis.2.2 (v ∘ Sum.inl) 0 (v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr) (0, 0)
    simp only [ltiStep_zero, ltiOut_zero, sub_zero, Prod.fst_sub, Prod.snd_sub] at hineq; linarith
  · have hge := hnonneg (Sum.elim (x₁ - x₂) (Sum.elim (u₁ - u₂) (w₁ - w₂)))
    rw [dotProduct_localDissipationLMI_mulVec] at hge; rw [ltiStep_sub, ltiOut_sub]
    have hsub : ((u₁, w₁) - (u₂, w₂)) = (u₁ - u₂, w₁ - w₂) := rfl
    rw [hsub]; dsimp only; linarith
/-- Sufficiency of `(localDissipationLMI ...).PosSemidef` for quadratic incremental dissipativity
without separate symmetry hypotheses on `Sφ, Q, R`. -/
theorem isQuadIncDissipative_of_posSemidef_localDissipationLMI
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    {α : ℝ} {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {S : Matrix (Fin p) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : (localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R).PosSemidef) :
    IsQuadIncDissipative (ltiStep A B G) (ltiOut Ccon Dcon Hcon Copt Dopt Hopt)
      (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P :=
  (isQuadIncDissipative_iff_forall_dotProduct A B G Ccon Dcon Hcon Copt Dopt Hopt
      hP hγ α Sφ Q S R).mpr
    fun v ↦ by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
/-- Repaired local dissipation LMI equivalence: under `P.PosDef`, `γ ∈ (0, 1]`, and symmetric
matrices `Sφ`, `Q`, `R`, the local LTI plant is quadratically incrementally dissipative with storage
`P.toQuadraticForm'` and local supply rate `localSupplyRate` if and only if `localDissipationLMI`
is positive semidefinite. -/
theorem isQuadIncDissipative_iff_posSemidef_localDissipationLMI
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (α : ℝ) {Sφ : Matrix (Fin q ⊕ Fin r) (Fin q ⊕ Fin r) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (S : Matrix (Fin p) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hSφ : Sφ.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    IsQuadIncDissipative (ltiStep A B G) (ltiOut Ccon Dcon Hcon Copt Dopt Hopt)
        (fun (y, z) (u, w) ↦ localSupplyRate α Sφ Q S R z w y u) γ P ↔
      (localDissipationLMI A B G Ccon Dcon Hcon Copt Dopt Hopt P γ α Sφ Q S R).PosSemidef := by
  rw [isQuadIncDissipative_iff_forall_dotProduct A B G Ccon Dcon Hcon Copt Dopt Hopt
    hP hγ α Sφ Q S R, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hlmi_symm := Matrix.isHermitian_iff_isSymm.mpr
    (localDissipationLMI_isSymm A B G Ccon Dcon Hcon Copt Dopt Hopt γ α S
      (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) hSφ hQ hR)
  exact ⟨fun h ↦ ⟨hlmi_symm, fun v ↦ by simpa only [star_trivial] using h v⟩,
    fun ⟨_, h⟩ v ↦ by simpa only [star_trivial] using h v⟩
end LocalLMI
end IncrementalDissipativity

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for exponential contraction on `Fin 2 → ℝ`. -/
theorem isExpContractiveWith_half_scale_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (1 / 2 : ℝ) • x
    IsExpContractiveWith F (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 4) ∧
      (∃! xStar : Fin 2 → ℝ, F xStar = xStar) ∧ F 0 = 0 := by
  intro F
  have hexp : IsExpContractiveWith F (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 4) := by
    refine ⟨⟨by norm_num, by norm_num⟩, Matrix.PosDef.one, fun x y _ ↦ ?_⟩
    rw [show F x - F y = (1 / 2 : ℝ) • (x - y) by simp [F, smul_sub], QuadraticMap.map_smul,
      smul_eq_mul]
    have hnn : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' (x - y) :=
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).toQuadraticForm'.nonneg (x - y)
    linarith
  exact ⟨hexp, existsUnique_fixedPoint_of_isExpContractiveWith hexp, by simp [F]⟩
/-- Non-vacuity witness for Nesterov and strict Nesterov sector bounds on `Fin 1 → ℝ`. -/
theorem hasStrictSectorBound_nesterov_witness :
    HasSectorBound (id : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (sectorNesterovMatrix 1 1 1) ∧
      HasStrictSectorBound (id : (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (sectorNesterovMatrix 1 (1 / 2) 2) := by
  have hbound : HasSectorBound (id : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (sectorNesterovMatrix 1 1 1) := fun z₁ z₂ ↦ by
    rw [sectorSupply_sectorNesterovMatrix]; simp only [id_eq]; ring_nf; exact le_rfl
  exact ⟨hbound, hasStrictSectorBound_nesterov_of_lt le_rfl (by norm_num) (by norm_num) hbound⟩
/-- Non-vacuity witness for the local dissipation LMI on a scalar DGD-style plant
`x⁺ = x - (1 / 2) u - (1 / 4) w`, `y = x`, `z = x` with `P = 1`, `γ = 1`, `α = 1`,
`Sφ = sectorNesterovMatrix 1 (1 / 2) 1`, `Q = 1 / 2`, `S = -(1 / 2)`, `R = 2`. -/
theorem localDissipationLMI_dgd_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B := Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ))
    let G := Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 4 : ℝ))
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1; let Sφ := sectorNesterovMatrix 1 (1 / 2) 1
    let Q := Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ))
    let S := Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ))
    let R := Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ))
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    (localDissipationLMI A B G I₁ Z₁ Z₁ I₁ Z₁ Z₁ P 1 1 Sφ Q S R).PosSemidef ∧
      IsQuadIncDissipative (ltiStep A B G) (ltiOut I₁ Z₁ Z₁ I₁ Z₁ Z₁)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Q S R z w y u) 1 P := by
  intro A B G P Sφ Q S R I₁ Z₁
  have hQ : Q.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hR : R.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hdis := (isQuadIncDissipative_iff_forall_dotProduct A B G I₁ Z₁ Z₁ I₁ Z₁ Z₁
    Matrix.PosDef.one ⟨zero_lt_one, le_rfl⟩ 1 Sφ Q S R).mpr fun v ↦ by
    have hv : v = Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr ∘ Sum.inl)
        (v ∘ Sum.inr ∘ Sum.inr)) := by ext i; rcases i with i | (i | i) <;> rfl
    rw [hv, dotProduct_localDissipationLMI_mulVec]
    set dx := v (Sum.inl 0); set du := v (Sum.inr (Sum.inl 0)); set dw := v (Sum.inr (Sum.inr 0))
    rw [show -P.toQuadraticForm' (ltiStep A B G (v ∘ Sum.inl)
          (v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)) + 1 * P.toQuadraticForm' (v ∘ Sum.inl) +
        localSupplyRate 1 Sφ Q S R (ltiOut I₁ Z₁ Z₁ I₁ Z₁ Z₁ (v ∘ Sum.inl)
            (v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)).2 (v ∘ Sum.inr ∘ Sum.inr)
          (ltiOut I₁ Z₁ Z₁ I₁ Z₁ Z₁ (v ∘ Sum.inl)
            (v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)).1 (v ∘ Sum.inr ∘ Sum.inl) =
        (3 / 2 : ℝ) * (dx - (5 / 6 : ℝ) * dw) ^ 2 + (7 / 4 : ℝ) * (du - (1 / 14 : ℝ) * dw) ^ 2 +
          (149 / 168 : ℝ) * dw ^ 2 by
      rw [localSupplyRate_eq]; dsimp only [Sφ]; rw [sectorSupply_sectorNesterovMatrix]
      simp [Matrix.toQuadraticForm'_apply, ltiStep_apply, ltiOut_apply, dotProduct, mulVec, A, B,
        G, P, Q, S, R, I₁, Z₁, dx, du, dw]; ring]
    positivity
  exact ⟨(isQuadIncDissipative_iff_posSemidef_localDissipationLMI A B G I₁ Z₁ Z₁ I₁ Z₁ Z₁
    Matrix.PosDef.one ⟨zero_lt_one, le_rfl⟩ 1 S
    (sectorNesterovMatrix_isSymm 1 (1 / 2) 1) hQ hR).mp hdis, hdis⟩
/-- Sharpness witness for symmetry of `Sφ` in the local dissipation LMI equivalence: for
skew-symmetric `Sφ`, the zero plant is `IsQuadIncDissipative` yet `localDissipationLMI` is
asymmetric and fails `PosSemidef`. -/
theorem not_posSemidef_localDissipationLMI_skew_witness :
    let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sφ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks Z₁ I₁ (-I₁) Z₁
    IsQuadIncDissipative (ltiStep Z₁ Z₁ Z₁) (ltiOut Z₁ Z₁ Z₁ I₁ Z₁ Z₁)
        (fun (y, z) (u, w) ↦ localSupplyRate 1 Sφ Z₁ Z₁ Z₁ z w y u) 1 I₁ ∧
      ¬ (localDissipationLMI Z₁ Z₁ Z₁ Z₁ Z₁ Z₁ I₁ Z₁ Z₁ I₁ 1 1 Sφ Z₁ Z₁ Z₁).PosSemidef := by
  intro Z₁ I₁ Sφ
  refine ⟨⟨Matrix.PosDef.one, ⟨zero_lt_one, le_rfl⟩, fun x₁ x₂ uw₁ uw₂ ↦ ?_⟩, fun hpsd ↦ ?_⟩
  · simp only [ltiStep_apply, ltiOut_apply, Matrix.zero_mulVec, zero_add, add_zero,
      Matrix.one_mulVec, sub_self, QuadraticMap.map_zero, zero_sub, localSupplyRate_eq,
      sectorSupply_fromBlocks, dotProduct_zero, Matrix.neg_mulVec, dotProduct_neg,
      Prod.fst_sub, Prod.snd_sub, Sφ, Z₁, I₁]
    have hnn := (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).toQuadraticForm'.nonneg (x₁ - x₂)
    rw [dotProduct_comm (x₁ - x₂) (uw₁.2 - uw₂.2)]; linarith
  · have hent := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr (Sum.inr 0)))
      (Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian).eq
    simp [localDissipationLMI_def, Matrix.transpose_apply, Matrix.fromBlocks, Matrix.fromCols,
      Matrix.mul_apply, Function.swap, Sφ, Z₁, I₁] at hent; norm_num at hent

end Witnesses

end Papers.arxiv_2510_27645
