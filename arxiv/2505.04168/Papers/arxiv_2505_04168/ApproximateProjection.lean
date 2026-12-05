module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Linearized Optimal Transport Approximate Projection Scheme

Formalization of Appendix F (`appn:linearized-ot-projection-scheme`, Proposition F.1
`prop:approx_proj`) of `arXiv:2505.04168v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Entropic Brenier maps (`entropicBrenierMap`) and their convex potentials
   (`entropicPotential`), with the subgradient inequality (`entropicBrenierMap_subgradient`).
2. Converse Brenier / optimal pushforward `W₂²` identity for discrete empirical measures
   (`IsSubgradientOn`, `wasserstein2_sq_empirical_map_of_subgradient`).
3. Generalized geodesics (`generalizedGeodesic`), their exact `W₂²` formula
   (`wasserstein2_sq_generalizedGeodesic`), closed-form minimizer and uniqueness
   (`approx_proj_minimizer`, `approx_proj_entropic_brenier`), and a concrete counterexample
   showing that the swapped interpolation parametrization fails to be minimized at
   `approxProjRatio` (`approx_proj_param_swap_counterexample`).
-/

public section

namespace Papers.arxiv_2505_04168

open MeasureTheory Set TauCeti
open TauCeti.Probability (empiricalMeasureOfFintype exists_finset_ae_mem_empiricalMeasureOfFintype
  integral_empiricalMeasureOfFintype lintegral_empiricalMeasureOfFintype
  map_empiricalMeasureOfFintype)
open scoped ENNReal InnerProductSpace

/-! ### 1. Entropic Brenier Maps and Subgradient Inequality -/

/-- Log-sum-exp potential associated with an entropic Brenier map with regularization parameter
`ε`, positive weights `w`, and target atoms `z`. -/
noncomputable def entropicPotential {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε * Real.log (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε))

/-- Definitional unfolding of `entropicPotential`. -/
theorem entropicPotential_def {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) :
    entropicPotential ε w z =
      fun x ↦ ε * Real.log (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε)) := by
  rfl

/-- Pointwise evaluation of `entropicPotential`. -/
theorem entropicPotential_apply {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    entropicPotential ε w z x =
      ε * Real.log (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε)) := by
  rfl

/-- Entropic Brenier (barycentric projection) map induced by positive weights `w`, target atoms
`z`, and entropic regularization parameter `ε`. -/
noncomputable def entropicBrenierMap {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε))⁻¹ •
    ∑ j : Fin J, (w j * Real.exp (⟪x, z j⟫_ℝ / ε)) • z j

/-- Definitional unfolding of `entropicBrenierMap`. -/
theorem entropicBrenierMap_def {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) :
    entropicBrenierMap ε w z = fun x ↦
      (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε))⁻¹ •
        ∑ j : Fin J, (w j * Real.exp (⟪x, z j⟫_ℝ / ε)) • z j := by
  rfl

/-- Pointwise evaluation of `entropicBrenierMap`. -/
theorem entropicBrenierMap_apply {d J : ℕ} (ε : ℝ) (w : Fin J → ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    entropicBrenierMap ε w z x =
      (∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε))⁻¹ •
        ∑ j : Fin J, (w j * Real.exp (⟪x, z j⟫_ℝ / ε)) • z j := by
  rfl

private theorem sum_entropic_weight_pos {d J : ℕ} (ε : ℝ) {w : Fin J → ℝ}
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (hJ : 0 < J) (hw : ∀ j, 0 < w j)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε) := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (Real.exp_pos _)) Finset.univ_nonempty

/-- Continuity of the entropic Brenier map when there is at least one target atom with positive
weights. -/
theorem continuous_entropicBrenierMap {d J : ℕ} (ε : ℝ) {w : Fin J → ℝ}
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (hJ : 0 < J) (hw : ∀ j, 0 < w j) :
    Continuous (entropicBrenierMap ε w z) := by
  rw [entropicBrenierMap_def]
  have hterm : ∀ j : Fin J, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      w j * Real.exp (⟪x, z j⟫_ℝ / ε) := fun j ↦
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.inner continuous_const).div_const ε))
  have hden : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε) := by
    fun_prop
  have hnum : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin J, (w j * Real.exp (⟪x, z j⟫_ℝ / ε)) • z j := by
    fun_prop
  exact (hden.inv₀ fun x ↦ (sum_entropic_weight_pos ε z hJ hw x).ne').smul hnum

/-- Measurability of the entropic Brenier map when there is at least one target atom with positive
weights. -/
theorem measurable_entropicBrenierMap {d J : ℕ} (ε : ℝ) {w : Fin J → ℝ}
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (hJ : 0 < J) (hw : ∀ j, 0 < w j) :
    Measurable (entropicBrenierMap ε w z) :=
  (continuous_entropicBrenierMap ε z hJ hw).measurable

/-- The entropic Brenier map is a global subgradient of the convex log-sum-exp potential
`entropicPotential`. -/
theorem entropicBrenierMap_subgradient {d J : ℕ} {ε : ℝ} {w : Fin J → ℝ}
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (hε : 0 < ε) (hJ : 0 < J) (hw : ∀ j, 0 < w j)
    (x y : EuclideanSpace ℝ (Fin d)) :
    entropicPotential ε w z x + ⟪entropicBrenierMap ε w z x, y - x⟫_ℝ ≤
      entropicPotential ε w z y := by
  set Zx : ℝ := ∑ j : Fin J, w j * Real.exp (⟪x, z j⟫_ℝ / ε)
  set Zy : ℝ := ∑ j : Fin J, w j * Real.exp (⟪y, z j⟫_ℝ / ε)
  have hZx : 0 < Zx := sum_entropic_weight_pos ε z hJ hw x
  have hZy : 0 < Zy := sum_entropic_weight_pos ε z hJ hw y
  set p : Fin J → ℝ := fun j ↦ (w j * Real.exp (⟪x, z j⟫_ℝ / ε)) / Zx
  have hp_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin J)), 0 ≤ p j := fun j _ ↦
    div_nonneg (mul_pos (hw j) (Real.exp_pos _)).le hZx.le
  have hp_sum : ∑ j : Fin J, p j = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hZx.ne'
  have hjensen := convexOn_exp.map_sum_le hp_nonneg hp_sum
    (fun j _ ↦ Set.mem_univ (⟪z j, y - x⟫_ℝ / ε))
  have hlhs : ∑ j : Fin J, p j * (⟪z j, y - x⟫_ℝ / ε) =
      ⟪entropicBrenierMap ε w z x, y - x⟫_ℝ / ε := by
    rw [entropicBrenierMap_apply, real_inner_smul_left, sum_inner, div_eq_inv_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    simp only [p]
    ring
  have hrhs : ∑ j : Fin J, p j * Real.exp (⟪z j, y - x⟫_ℝ / ε) = Zy / Zx := by
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm (z j) y, real_inner_comm (z j) x]
    ring
  simp only [smul_eq_mul] at hjensen
  rw [hlhs, hrhs] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, Real.log_div hZy.ne' hZx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hε.le
  have hcancel : ε * (⟪entropicBrenierMap ε w z x, y - x⟫_ℝ / ε) =
      ⟪entropicBrenierMap ε w z x, y - x⟫_ℝ := mul_div_cancel₀ _ hε.ne'
  rw [hcancel] at hmul
  simp only [entropicPotential_apply]
  linarith

/-! ### 2. Converse Brenier Identity for Empirical Measures -/

/-- A map `T` is a subgradient of `φ` on the finite sample `x` if the subgradient inequality holds
for all pairs of sample points. -/
def IsSubgradientOn {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin M, φ (x i) + ⟪T (x i), x j - x i⟫_ℝ ≤ φ (x j)

/-- Definitional unfolding of `IsSubgradientOn`. -/
theorem isSubgradientOn_def {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSubgradientOn x φ T =
      (∀ i j : Fin M, φ (x i) + ⟪T (x i), x j - x i⟫_ℝ ≤ φ (x j)) := by
  rfl

/-- Pointwise characterization of `IsSubgradientOn`. -/
theorem isSubgradientOn_iff {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSubgradientOn x φ T ↔
      ∀ i j : Fin M, φ (x i) + ⟪T (x i), x j - x i⟫_ℝ ≤ φ (x j) := by
  rfl

/-- An entropic Brenier map satisfies `IsSubgradientOn` with respect to `entropicPotential` on any
finite sample. -/
theorem entropicBrenierMap_isSubgradientOn {d J M : ℕ} {ε : ℝ} {w : Fin J → ℝ}
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (hε : 0 < ε) (hJ : 0 < J) (hw : ∀ j, 0 < w j)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsSubgradientOn x (entropicPotential ε w z) (entropicBrenierMap ε w z) :=
  fun i j ↦ entropicBrenierMap_subgradient z hε hJ hw (x i) (x j)

private theorem ae_mem_image_empirical {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂(empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))),
      y ∈ (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ae_iff]
  have hset : {a : EuclideanSpace ℝ (Fin d) |
      a ∉ (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d)))} =
      (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d)))ᶜ := rfl
  rw [hset]
  have hs : MeasurableSet (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
    (Finset.measurableSet _).compl
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hs]
  simp

private theorem integrable_of_continuous_empirical {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    Integrable f (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) := by
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun m : Fin M ↦ ‖f (x m)‖)
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_image_empirical x] with y hy
  rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
  exact Finset.le_sup' (fun m : Fin M ↦ ‖f (x m)‖) (Finset.mem_univ m)

private theorem hasFiniteMoment_two_empirical {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    HasFiniteMoment 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨s, hs⟩ := exists_finset_ae_mem_empiricalMeasureOfFintype x
  exact hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hs

private theorem wasserstein2_empirical_map_upper {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT_meas : Measurable T) :
    wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        ((empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map T) ≤
      ENNReal.ofReal
        (Real.sqrt ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2)) := by
  let ρHat : Measure (EuclideanSpace ℝ (Fin d)) := empiricalMeasureOfFintype x
  let C : ℝ := (M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle : wassersteinEDist 2 ρHat (ρHat.map T) ≤
      eLpNorm (fun y ↦ edist y (T y)) 2 ρHat :=
    wassersteinEDist_map_le continuous_edist.measurable hT_meas.aemeasurable 2
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hed_meas : Measurable fun y ↦ edist y (T y) :=
    continuous_edist.measurable.comp (measurable_id.prodMk hT_meas)
  have hlp : eLpNorm (fun y ↦ edist y (T y)) 2 ρHat = ENNReal.ofReal (Real.sqrt C) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t
      hed_meas.aestronglyMeasurable]
    have hmeas : Measurable (fun y ↦ ‖edist y (T y)‖ₑ ^ (2 : ℝ≥0∞).toReal) :=
      hed_meas.eNorm.pow_const _
    have hint : ∫⁻ y, ‖edist y (T y)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ρHat = ENNReal.ofReal C := by
      rw [lintegral_empiricalMeasureOfFintype hmeas]
      simp only [Fintype.card_fin, ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      have hterm : ∀ m : Fin M, edist (x m) (T (x m)) ^ (2 : ℕ) =
          ENNReal.ofReal (‖T (x m) - x m‖ ^ 2) := fun m ↦ by
        rw [edist_dist, dist_eq_norm', ENNReal.ofReal_pow (norm_nonneg _)]
      have hsum : ∑ m : Fin M, edist (x m) (T (x m)) ^ (2 : ℕ) =
          ENNReal.ofReal (∑ m : Fin M, ‖T (x m) - x m‖ ^ 2) := by
        simp_rw [hterm]
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ sq_nonneg _]
      rw [hsum, ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le), ENNReal.ofReal_inv_of_pos hMpos,
        ENNReal.ofReal_natCast]
    rw [hint, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hC (by positivity)]
  exact hle.trans_eq hlp

private theorem wasserstein2_empirical_map_lower {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT_meas : Measurable T)
    (hsub : IsSubgradientOn x φ T) :
    ENNReal.ofReal (Real.sqrt ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2)) ≤
      wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        ((empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map T) := by
  let ρHat : Measure (EuclideanSpace ℝ (Fin d)) := empiricalMeasureOfFintype x
  let C : ℝ := (M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin M ↦ ⟪x j, y⟫_ℝ - φ (x j))
  have hψ_cont : Continuous ψ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      (continuous_const.inner continuous_id).sub continuous_const
  have hψ_eq : ∀ i : Fin M, ψ (T (x i)) = ⟪x i, T (x i)⟫_ℝ - φ (x i) := fun i ↦ by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hij := hsub i j
      rw [real_inner_comm (x j - x i) (T (x i)), inner_sub_left] at hij
      linarith
    · exact Finset.le_sup' (fun j : Fin M ↦ ⟪x j, T (x i)⟫_ℝ - φ (x j)) (Finset.mem_univ i)
  let φt : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ ⟪u, T (x i)⟫_ℝ - ψ (T (x i)))
  have hφt_cont : Continuous φt :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (continuous_id.inner continuous_const).sub continuous_const
  have hφt_eq : ∀ k : Fin M, φt (x k) = φ (x k) := fun k ↦ by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hψ_eq i]
      have hik := hsub i k
      rw [real_inner_comm (x k - x i) (T (x i)), inner_sub_left] at hik
      linarith
    · have hk := Finset.le_sup'
        (fun i : Fin M ↦ ⟪x k, T (x i)⟫_ℝ - ψ (T (x i))) (Finset.mem_univ k)
      rw [hψ_eq k] at hk
      linarith
  have hpair : ∀ (k : Fin M) (y : EuclideanSpace ℝ (Fin d)),
      ⟪x k, y⟫_ℝ ≤ φt (x k) + ψ y := fun k y ↦ by
    rw [hφt_eq k]
    have hle := Finset.le_sup' (fun j : Fin M ↦ ⟪x j, y⟫_ℝ - φ (x j)) (Finset.mem_univ k)
    linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ‖u‖ ^ 2 - 2 * φt u
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2 - 2 * ψ y
  have hf_cont : Continuous f := (continuous_norm.pow 2).sub (continuous_const.mul hφt_cont)
  have hg_cont : Continuous g := (continuous_norm.pow 2).sub (continuous_const.mul hψ_cont)
  have hmap_eq : ρHat.map T =
      (empiricalMeasureOfFintype (T ∘ x) : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := congrArg ProbabilityMeasure.toMeasure (map_empiricalMeasureOfFintype hT_meas x)
    simpa [ρHat, ProbabilityMeasure.toMeasure_map] using h
  have hf_int : Integrable f ρHat := integrable_of_continuous_empirical x hf_cont
  have hg_int : Integrable g (ρHat.map T) := by
    rw [hmap_eq]
    exact integrable_of_continuous_empirical (T ∘ x) hg_cont
  have hfm1 : HasFiniteMoment 2 ρHat := hasFiniteMoment_two_empirical x
  have hfm2 : HasFiniteMoment 2 (ρHat.map T) := by
    rw [hmap_eq]
    exact hasFiniteMoment_two_empirical (T ∘ x)
  refine le_wassersteinEDist fun π hπ ↦ ?_
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) π :=
    integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq.symm ▸ hfm1) (hπ.snd_eq.symm ▸ hfm2)
  have hfg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f z.1 + g z.2) π := hπ.integrable_add_split hf_int hg_int
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ (Finset.univ.image x : Set (EuclideanSpace ℝ (Fin d))) :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_image_empirical x)
  have hae_le : ∀ᵐ z ∂π, f z.1 + g z.2 ≤ ‖z.1 - z.2‖ ^ 2 := by
    filter_upwards [hae_fst] with z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, hk⟩
    have hbound := hpair k z.2
    rw [hk] at hbound
    have hexp : ‖z.1 - z.2‖ ^ 2 = ‖z.1‖ ^ 2 - 2 * ⟪z.1, z.2⟫_ℝ + ‖z.2‖ ^ 2 :=
      norm_sub_sq_real z.1 z.2
    simp only [f, g]
    linarith
  have hint_le : C ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
    have hmono : ∫ z, (f z.1 + g z.2) ∂π ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π :=
      integral_mono_ae hfg_int hnorm_int hae_le
    have hsplit : ∫ z, (f z.1 + g z.2) ∂π = (∫ u, f u ∂ρHat) + (∫ y, g y ∂(ρHat.map T)) := by
      rw [integral_add (hπ.integrable_comp_fst hf_int) (hπ.integrable_comp_snd hg_int),
        hπ.integral_comp_fst hf_cont.aestronglyMeasurable,
        hπ.integral_comp_snd hg_cont.aestronglyMeasurable]
    have heval : (∫ u, f u ∂ρHat) + (∫ y, g y ∂(ρHat.map T)) = C := by
      rw [hmap_eq, integral_empiricalMeasureOfFintype hf_cont.stronglyMeasurable,
        integral_empiricalMeasureOfFintype hg_cont.stronglyMeasurable]
      simp only [Fintype.card_fin, smul_eq_mul, Function.comp_apply, C]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [f, g, hφt_eq m, hψ_eq m]
      have hexp := norm_sub_sq_real (T (x m)) (x m)
      have hcomm : ⟪T (x m), x m⟫_ℝ = ⟪x m, T (x m)⟫_ℝ := real_inner_comm _ _
      linarith
    linarith
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t
    continuous_edist.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
  rw [lintegral_edist_sq_eq_ofReal_integral hnorm_int, Real.sqrt_eq_rpow]
  change ENNReal.ofReal (C ^ (1 / 2 : ℝ)) ≤ _
  rw [← ENNReal.ofReal_rpow_of_nonneg hC (by positivity)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)

/-- Converse Brenier `W₂²` identity for a discrete empirical measure pushed forward by a
measurable map `T` that is a subgradient of some function `φ` on the support `x`. -/
theorem wasserstein2_sq_empirical_map_of_subgradient {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT_meas : Measurable T)
    (hsub : IsSubgradientOn x φ T) :
    wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        ((empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map T) ≠ ⊤ ∧
      (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        ((empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map T)).toReal ^ 2 =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2 := by
  let C : ℝ := (M : ℝ)⁻¹ * ∑ m : Fin M, ‖T (x m) - x m‖ ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heq : wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
      ((empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map T) =
      ENNReal.ofReal (Real.sqrt C) :=
    le_antisymm (wasserstein2_empirical_map_upper x hT_meas)
      (wasserstein2_empirical_map_lower x hT_meas hsub)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact ENNReal.ofReal_ne_top
  · rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hC]

/-! ### 3. Generalized Geodesics and Closed-Form Approximate Projection -/

/-- Generalized Wasserstein geodesic with base empirical measure `empiricalMeasureOfFintype x`
connecting the pushforwards `T₀_# ρ̂` (at `t = 0`) and `T₁_# ρ̂` (at `t = 1`). -/
noncomputable def generalizedGeodesic {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map
    (fun y ↦ (1 - t) • T₀ y + t • T₁ y)

/-- Definitional unfolding of `generalizedGeodesic`. -/
theorem generalizedGeodesic_def {d M : ℕ} [NeZero M] (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    generalizedGeodesic x T₀ T₁ = fun t ↦
      (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun y ↦ (1 - t) • T₀ y + t • T₁ y) := by
  rfl

/-- Pointwise evaluation of `generalizedGeodesic`. -/
theorem generalizedGeodesic_apply {d M : ℕ} [NeZero M] (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    generalizedGeodesic x T₀ T₁ t =
      (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun y ↦ (1 - t) • T₀ y + t • T₁ y) := by
  rfl

/-- Convex combinations of subgradient maps on a finite sample remain subgradient maps. -/
theorem isSubgradientOn_convex_comb {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    {φ₀ φ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₀ : IsSubgradientOn x φ₀ T₀) (h₁ : IsSubgradientOn x φ₁ T₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSubgradientOn x (fun y ↦ (1 - t) * φ₀ y + t * φ₁ y)
      (fun y ↦ (1 - t) • T₀ y + t • T₁ y) := by
  intro i j
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht0 : 0 ≤ t := ht.1
  have hmul₀ := mul_le_mul_of_nonneg_left (h₀ i j) h1t
  have hmul₁ := mul_le_mul_of_nonneg_left (h₁ i j) ht0
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith

/-- Exact `W₂²` distance along the generalized geodesic between two empirical subgradient maps. -/
theorem wasserstein2_sq_generalizedGeodesic {d M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) {φ₀ φ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT₀_meas : Measurable T₀) (hT₁_meas : Measurable T₁)
    (h₀ : IsSubgradientOn x φ₀ T₀) (h₁ : IsSubgradientOn x φ₁ T₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (generalizedGeodesic x T₀ T₁ t) ≠ ⊤ ∧
      (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (generalizedGeodesic x T₀ T₁ t)).toReal ^ 2 =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖((1 - t) • T₀ (x m) + t • T₁ (x m)) - x m‖ ^ 2 := by
  rw [generalizedGeodesic_apply]
  have hmeas : Measurable fun y ↦ (1 - t) • T₀ y + t • T₁ y :=
    (hT₀_meas.const_smul (1 - t)).add (hT₁_meas.const_smul t)
  exact wasserstein2_sq_empirical_map_of_subgradient x hmeas
    (isSubgradientOn_convex_comb x h₀ h₁ ht)

/-- Unclamped closed-form critical ratio for approximate projection onto a generalized geodesic
segment. -/
noncomputable def approxProjRatio {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ m : Fin M, ⟪x m - T₀ (x m), T₁ (x m) - T₀ (x m)⟫_ℝ) /
    (∑ m : Fin M, ‖T₁ (x m) - T₀ (x m)‖ ^ 2)

/-- Definitional unfolding of `approxProjRatio`. -/
theorem approxProjRatio_def {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    approxProjRatio x T₀ T₁ =
      (∑ m : Fin M, ⟪x m - T₀ (x m), T₁ (x m) - T₀ (x m)⟫_ℝ) /
        (∑ m : Fin M, ‖T₁ (x m) - T₀ (x m)‖ ^ 2) := by
  rfl

/-- Clamped approximate projection time in `[0, 1]`. -/
noncomputable def approxProjTime {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (approxProjRatio x T₀ T₁))

/-- Definitional unfolding of `approxProjTime`. -/
theorem approxProjTime_def {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    approxProjTime x T₀ T₁ = max 0 (min 1 (approxProjRatio x T₀ T₁)) := by
  rfl

private theorem sum_norm_geodesic_sq_expand {d M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∑ m : Fin M, ‖((1 - t) • T₀ (x m) + t • T₁ (x m)) - x m‖ ^ 2 =
      t ^ 2 * (∑ m : Fin M, ‖T₁ (x m) - T₀ (x m)‖ ^ 2) -
        2 * t * (∑ m : Fin M, ⟪x m - T₀ (x m), T₁ (x m) - T₀ (x m)⟫_ℝ) +
        ∑ m : Fin M, ‖x m - T₀ (x m)‖ ^ 2 := by
  have hterm : ∀ m : Fin M,
      ‖((1 - t) • T₀ (x m) + t • T₁ (x m)) - x m‖ ^ 2 =
        t ^ 2 * ‖T₁ (x m) - T₀ (x m)‖ ^ 2 -
          2 * t * ⟪x m - T₀ (x m), T₁ (x m) - T₀ (x m)⟫_ℝ +
          ‖x m - T₀ (x m)‖ ^ 2 := fun m ↦ by
    have hvec : ((1 - t) • T₀ (x m) + t • T₁ (x m)) - x m =
        t • (T₁ (x m) - T₀ (x m)) - (x m - T₀ (x m)) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm (T₁ (x m) - T₀ (x m))]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem clamp01_eq_zero {r : ℝ} (h : r ≤ 0) : max (0 : ℝ) (min 1 r) = 0 := by
  rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

private theorem clamp01_eq_one {r : ℝ} (h : 1 ≤ r) : max (0 : ℝ) (min 1 r) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

private theorem clamp01_eq_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    max (0 : ℝ) (min 1 r) = r := by
  rw [min_eq_right h1, max_eq_right h0]

/-- Closed-form characterization and uniqueness of the minimizer of `t ↦ W₂²(ρ̂, γ̄_t)` on `[0, 1]`
along a generalized geodesic generated by two empirical subgradient maps. -/
theorem approx_proj_minimizer {d M : ℕ} [NeZero M] (x : Fin M → EuclideanSpace ℝ (Fin d))
    {φ₀ φ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT₀_meas : Measurable T₀) (hT₁_meas : Measurable T₁)
    (h₀ : IsSubgradientOn x φ₀ T₀) (h₁ : IsSubgradientOn x φ₁ T₁) :
    approxProjTime x T₀ T₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      (approxProjTime x T₀ T₁ = 0 ∨ approxProjTime x T₀ T₁ = 1 ∨
        approxProjTime x T₀ T₁ = approxProjRatio x T₀ T₁) ∧
      IsMinOn (fun t ↦ (wassersteinEDist 2
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (generalizedGeodesic x T₀ T₁ t)).toReal ^ 2) (Set.Icc (0 : ℝ) 1)
        (approxProjTime x T₀ T₁) ∧
      ((∃ m : Fin M, T₀ (x m) ≠ T₁ (x m)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsMinOn (fun s ↦ (wassersteinEDist 2
            (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (generalizedGeodesic x T₀ T₁ s)).toReal ^ 2) (Set.Icc (0 : ℝ) 1) t →
          t = approxProjTime x T₀ T₁) := by
  set r : ℝ := approxProjRatio x T₀ T₁
  set tStar : ℝ := approxProjTime x T₀ T₁
  set A : ℝ := ∑ m : Fin M, ‖T₁ (x m) - T₀ (x m)‖ ^ 2
  set B : ℝ := ∑ m : Fin M, ⟪x m - T₀ (x m), T₁ (x m) - T₀ (x m)⟫_ℝ
  set C₀ : ℝ := ∑ m : Fin M, ‖x m - T₀ (x m)‖ ^ 2
  have htStar_eq : tStar = max 0 (min 1 r) := approxProjTime_def x T₀ T₁
  have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) 1 := by
    rw [htStar_eq]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have htStar_cases : tStar = 0 ∨ tStar = 1 ∨ tStar = r := by
    rw [htStar_eq]
    by_cases hle0 : r ≤ 0
    · exact Or.inl (clamp01_eq_zero hle0)
    · by_cases hge1 : 1 ≤ r
      · exact Or.inr (Or.inl (clamp01_eq_one hge1))
      · push Not at hle0 hge1
        exact Or.inr (Or.inr (clamp01_eq_self hle0.le hge1.le))
  have hobj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (wassersteinEDist 2 (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (generalizedGeodesic x T₀ T₁ t)).toReal ^ 2 =
      (M : ℝ)⁻¹ * (A * t ^ 2 - 2 * B * t + C₀) := fun t ht ↦ by
    rw [(wasserstein2_sq_generalizedGeodesic x hT₀_meas hT₁_meas h₀ h₁ ht).2,
      sum_norm_geodesic_sq_expand]
    ring
  have hMpos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hquad_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      A * tStar ^ 2 - 2 * B * tStar + C₀ ≤ A * t ^ 2 - 2 * B * t + C₀ := by
    intro t ht
    by_cases hA0 : A = 0
    · have hall : ∀ m : Fin M, T₁ (x m) - T₀ (x m) = 0 := fun m ↦ by
        have hsq : ‖T₁ (x m) - T₀ (x m)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hA0 m (Finset.mem_univ m)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hB0 : B = 0 := Finset.sum_eq_zero fun m _ ↦ by rw [hall m, inner_zero_right]
      simp [hA0, hB0]
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hB : B = A * r := by
        simp only [r, approxProjRatio_def, A, B]
        exact (mul_div_cancel₀ _ hApos.ne').symm
      rw [hB]
      have hsq : (tStar - r) ^ 2 ≤ (t - r) ^ 2 := by
        rw [htStar_eq]
        by_cases hle0 : r ≤ 0
        · rw [clamp01_eq_zero hle0]
          nlinarith [ht.1]
        · by_cases hge1 : 1 ≤ r
          · rw [clamp01_eq_one hge1]
            nlinarith [ht.2]
          · push Not at hle0 hge1
            rw [clamp01_eq_self hle0.le hge1.le]
            nlinarith
      nlinarith
  have hmin : IsMinOn (fun t ↦ (wassersteinEDist 2
      (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
      (generalizedGeodesic x T₀ T₁ t)).toReal ^ 2) (Set.Icc (0 : ℝ) 1) tStar := by
    rw [isMinOn_iff]
    intro t ht
    rw [hobj tStar htStar_mem, hobj t ht]
    exact mul_le_mul_of_nonneg_left (hquad_le t ht) hMpos.le
  refine ⟨htStar_mem, htStar_cases, hmin, ?_⟩
  rintro ⟨m₀, hm₀⟩ t ht ht_min
  have hApos : 0 < A := by
    refine Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hm₀.symm))
  have hle_val := (isMinOn_iff.mp ht_min) tStar htStar_mem
  rw [hobj t ht, hobj tStar htStar_mem] at hle_val
  have hquad_rev : A * t ^ 2 - 2 * B * t + C₀ ≤ A * tStar ^ 2 - 2 * B * tStar + C₀ :=
    le_of_mul_le_mul_left hle_val hMpos
  have hB : B = A * r := by
    simp only [r, approxProjRatio_def, A, B]
    exact (mul_div_cancel₀ _ hApos.ne').symm
  rw [hB] at hquad_rev
  have hsq_rev : (t - r) ^ 2 ≤ (tStar - r) ^ 2 := by nlinarith
  rw [htStar_eq] at hsq_rev ⊢
  by_cases hle0 : r ≤ 0
  · rw [clamp01_eq_zero hle0] at hsq_rev ⊢
    nlinarith [ht.1]
  · by_cases hge1 : 1 ≤ r
    · rw [clamp01_eq_one hge1] at hsq_rev ⊢
      nlinarith [ht.2]
    · push Not at hle0 hge1
      rw [clamp01_eq_self hle0.le hge1.le] at hsq_rev ⊢
      nlinarith

/-- Instantiation of `approx_proj_minimizer` for two entropic Brenier maps. -/
theorem approx_proj_entropic_brenier {d J₀ J₁ M : ℕ} [NeZero M]
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    {ε₀ ε₁ : ℝ} {w₀ : Fin J₀ → ℝ} {w₁ : Fin J₁ → ℝ}
    (z₀ : Fin J₀ → EuclideanSpace ℝ (Fin d)) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin d))
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hJ₀ : 0 < J₀) (hJ₁ : 0 < J₁)
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ j, 0 < w₁ j) :
    let T₀ := entropicBrenierMap ε₀ w₀ z₀
    let T₁ := entropicBrenierMap ε₁ w₁ z₁
    approxProjTime x T₀ T₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      (approxProjTime x T₀ T₁ = 0 ∨ approxProjTime x T₀ T₁ = 1 ∨
        approxProjTime x T₀ T₁ = approxProjRatio x T₀ T₁) ∧
      IsMinOn (fun t ↦ (wassersteinEDist 2
        (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
        (generalizedGeodesic x T₀ T₁ t)).toReal ^ 2) (Set.Icc (0 : ℝ) 1)
        (approxProjTime x T₀ T₁) ∧
      ((∃ m : Fin M, T₀ (x m) ≠ T₁ (x m)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsMinOn (fun s ↦ (wassersteinEDist 2
            (empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
            (generalizedGeodesic x T₀ T₁ s)).toReal ^ 2) (Set.Icc (0 : ℝ) 1) t →
          t = approxProjTime x T₀ T₁) :=
  approx_proj_minimizer x
    (measurable_entropicBrenierMap ε₀ z₀ hJ₀ hw₀)
    (measurable_entropicBrenierMap ε₁ z₁ hJ₁ hw₁)
    (entropicBrenierMap_isSubgradientOn z₀ hε₀ hJ₀ hw₀ x)
    (entropicBrenierMap_isSubgradientOn z₁ hε₁ hJ₁ hw₁ x)

/-! ### 4. Counterexample for the Swapped Interpolation Parametrization -/

/-- Under the swapped generalized-geodesic parametrization `(t • T₀ + (1 - t) • T₁)_# ρ̂` written at
`main.tex:2912, 2936, 2973`, even for genuine entropic Brenier maps `T₀, T₁` (with `ε = 1`, `J = 1`,
`w = 1`), the literal disjunction of Proposition F.1 (`t* = 0 ∨ t* = 1 ∨ t* = approxProjRatio`)
fails: for a single atom `x₀ = (1 / 3) • e₀` in `ℝ¹` with `T₀ = entropicBrenierMap 1 1 0 ≡ 0` and
`T₁ = entropicBrenierMap 1 1 e₀ ≡ e₀`, we have `approxProjRatio x T₀ T₁ = approxProjTime x T₀ T₁ =
1 / 3`, while the unique minimizer of `W₂²(ρ̂, γSwap t)` on `[0, 1]` is `t* = 2 / 3 ∉ {0, 1, 1 / 3}`
(with `W₂²(ρ̂, γSwap (2 / 3)) = 0 < 1 / 9 = W₂²(ρ̂, γSwap (1 / 3))`), whereas `approxProjTime x T₀
T₁ = 1 / 3` is the unique minimizer under `generalizedGeodesic`. -/
theorem approx_proj_param_swap_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 3 : ℝ) • e₀
    let T₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      entropicBrenierMap (1 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ 0)
    let T₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      entropicBrenierMap (1 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ e₀)
    let ρHat : Measure (EuclideanSpace ℝ (Fin 1)) := empiricalMeasureOfFintype x
    let γSwap : ℝ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ ρHat.map (fun y ↦ t • T₀ y + (1 - t) • T₁ y)
    approxProjRatio x T₀ T₁ = 1 / 3 ∧
      approxProjTime x T₀ T₁ = 1 / 3 ∧
      (wassersteinEDist 2 ρHat (γSwap (2 / 3))).toReal ^ 2 <
        (wassersteinEDist 2 ρHat (γSwap (approxProjRatio x T₀ T₁))).toReal ^ 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun s ↦ (wassersteinEDist 2 ρHat (γSwap s)).toReal ^ 2)
          (Set.Icc (0 : ℝ) 1) t ↔ t = 2 / 3) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun s ↦ (wassersteinEDist 2 ρHat (γSwap s)).toReal ^ 2)
          (Set.Icc (0 : ℝ) 1) t →
        t ≠ 0 ∧ t ≠ 1 ∧ t ≠ approxProjRatio x T₀ T₁) ∧
      ¬ IsMinOn (fun t ↦ (wassersteinEDist 2 ρHat (γSwap t)).toReal ^ 2)
        (Set.Icc (0 : ℝ) 1) (approxProjRatio x T₀ T₁) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (fun s ↦ (wassersteinEDist 2 ρHat (generalizedGeodesic x T₀ T₁ s)).toReal ^ 2)
          (Set.Icc (0 : ℝ) 1) t ↔ t = approxProjTime x T₀ T₁) := by
  intro e₀ x T₀ T₁ ρHat γSwap
  have hT₀_eq : ∀ y, T₀ y = 0 := fun y ↦ by
    dsimp only [T₀]
    rw [entropicBrenierMap_apply]
    simp
  have hT₁_eq : ∀ y, T₁ y = e₀ := fun y ↦ by
    dsimp only [T₁]
    rw [entropicBrenierMap_apply]
    simp only [Fin.sum_univ_one, one_mul, div_one]
    rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  have hT₀_meas : Measurable T₀ :=
    measurable_entropicBrenierMap 1 (fun _ : Fin 1 ↦ 0) Nat.one_pos fun _ ↦ zero_lt_one
  have hT₁_meas : Measurable T₁ :=
    measurable_entropicBrenierMap 1 (fun _ : Fin 1 ↦ e₀) Nat.one_pos fun _ ↦ zero_lt_one
  have hsub₀ : IsSubgradientOn x (entropicPotential 1 (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)) T₀ :=
    entropicBrenierMap_isSubgradientOn (fun _ : Fin 1 ↦ 0) zero_lt_one Nat.one_pos
      (fun _ ↦ zero_lt_one) x
  have hsub₁ : IsSubgradientOn x (entropicPotential 1 (fun _ : Fin 1 ↦ 1) (fun _ ↦ e₀)) T₁ :=
    entropicBrenierMap_isSubgradientOn (fun _ : Fin 1 ↦ e₀) zero_lt_one Nat.one_pos
      (fun _ ↦ zero_lt_one) x
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hratio : approxProjRatio x T₀ T₁ = 1 / 3 := by
    rw [approxProjRatio_def]
    simp only [Fin.sum_univ_one, hT₀_eq, hT₁_eq, sub_zero, x, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have htime : approxProjTime x T₀ T₁ = 1 / 3 := by
    rw [approxProjTime_def, hratio]
    norm_num
  have hswap_eq : ∀ t : ℝ, γSwap t = generalizedGeodesic x T₀ T₁ (1 - t) := fun t ↦ by
    simp only [γSwap, generalizedGeodesic_apply, ρHat]
    congr 1
    ext y
    simp
  have hswap_val : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (wassersteinEDist 2 ρHat (γSwap t)).toReal ^ 2 = (2 / 3 - t) ^ 2 := fun t ht ↦ by
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    rw [hswap_eq t, (wasserstein2_sq_generalizedGeodesic x hT₀_meas hT₁_meas hsub₀ hsub₁ h1t).2]
    simp only [Fin.sum_univ_one, hT₀_eq, hT₁_eq, smul_zero, zero_add, x, Nat.cast_one, inv_one,
      one_mul, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
    ring
  have hmem23 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hmem13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hlt : (wassersteinEDist 2 ρHat (γSwap (2 / 3))).toReal ^ 2 <
      (wassersteinEDist 2 ρHat (γSwap (approxProjRatio x T₀ T₁))).toReal ^ 2 := by
    rw [hratio, hswap_val (2 / 3) hmem23, hswap_val (1 / 3) hmem13]
    norm_num
  have hswap_min_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun s ↦ (wassersteinEDist 2 ρHat (γSwap s)).toReal ^ 2)
        (Set.Icc (0 : ℝ) 1) t ↔ t = 2 / 3 := fun t ht ↦ by
    constructor
    · intro hmin
      have hle := (isMinOn_iff.mp hmin) (2 / 3) hmem23
      rw [hswap_val t ht, hswap_val (2 / 3) hmem23] at hle
      nlinarith
    · rintro rfl
      rw [isMinOn_iff]
      intro s hs
      rw [hswap_val (2 / 3) hmem23, hswap_val s hs]
      nlinarith
  have hnot_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun s ↦ (wassersteinEDist 2 ρHat (γSwap s)).toReal ^ 2)
        (Set.Icc (0 : ℝ) 1) t →
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ approxProjRatio x T₀ T₁ := fun t ht hmin ↦ by
    have ht23 : t = 2 / 3 := (hswap_min_iff t ht).mp hmin
    rw [ht23, hratio]
    norm_num
  have hnotmin : ¬ IsMinOn (fun t ↦ (wassersteinEDist 2 ρHat (γSwap t)).toReal ^ 2)
      (Set.Icc (0 : ℝ) 1) (approxProjRatio x T₀ T₁) := by
    rw [hratio]
    intro hmin
    have h23 := (hswap_min_iff (1 / 3) hmem13).mp hmin
    norm_num at h23
  have hproj := approx_proj_minimizer x hT₀_meas hT₁_meas hsub₀ hsub₁
  have hne : ∃ m : Fin 1, T₀ (x m) ≠ T₁ (x m) := by
    refine ⟨0, ?_⟩
    rw [hT₀_eq, hT₁_eq]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [e₀] at h0
  refine ⟨hratio, htime, hlt, hswap_min_iff, hnot_disj, hnotmin,
    fun t ht ↦ ⟨fun hmt ↦ hproj.2.2.2 hne t ht hmt, ?_⟩⟩
  rintro rfl
  exact hproj.2.2.1

end Papers.arxiv_2505_04168
