module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Functional Covariate Space $L^2([0, 1])$ and Local Ball Neighborhoods

This module constructs the concrete infinite-dimensional real separable Hilbert space
$L^2([0, 1])$ (`L2UnitInterval`) endowed with its Borel $\sigma$-algebra, proves that it is
infinite-dimensional, extracts a countable orthonormal `HilbertBasis` indexed by `ℕ`, and defines
the closed-ball neighborhood $\mathcal{N}(x, \delta)$ (`localBall x δ`) around an evaluation site
`x`.

## Main declarations

* `Papers.arxiv_2504_05819.L2UnitInterval`: $L^2([0, 1])$ as a real separable Hilbert space.
* `Papers.arxiv_2504_05819.not_finiteDimensional_l2UnitInterval`: $L^2([0, 1])$ is
  infinite-dimensional.
* `Papers.arxiv_2504_05819.l2UnitIntervalBasis`: countable orthonormal `HilbertBasis` of
  $L^2([0, 1])$ indexed by `ℕ`.
* `Papers.arxiv_2504_05819.localBall`: closed ball neighborhood
  $\mathcal{N}(x, \delta) = \{y \in H : \|y - x\| \le \delta\}$.

## Source correspondence

* Section 1 (`main.tex`, lines 95–98): `L2UnitInterval`, `not_finiteDimensional_l2UnitInterval`,
  `l2UnitIntervalBasis`.
* Section 2 (`main.tex`, lines 112–115): `localBall`, `mem_localBall_iff`, `self_mem_localBall`,
  `measurableSet_localBall`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal lp Function

namespace Papers.arxiv_2504_05819

/-! ### Section 1: Concrete $L^2([0, 1])$ Intended-Domain Carrier -/

/-- The real Hilbert space $L^2([0, 1])$ of square-integrable functions on the unit interval with
respect to restricted Lebesgue measure, serving as the canonical covariate space. -/
def L2UnitInterval : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

instance instNormedAddCommGroupL2UnitInterval : NormedAddCommGroup L2UnitInterval :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))

instance instInnerProductSpaceL2UnitInterval : InnerProductSpace ℝ L2UnitInterval :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))

instance instCompleteSpaceL2UnitInterval : CompleteSpace L2UnitInterval :=
  inferInstanceAs (CompleteSpace (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))

instance instSecondCountableTopologyL2UnitInterval : SecondCountableTopology L2UnitInterval := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact inferInstanceAs (SecondCountableTopology (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))

instance instMeasurableSpaceL2UnitInterval : MeasurableSpace L2UnitInterval :=
  borel L2UnitInterval

instance instBorelSpaceL2UnitInterval : BorelSpace L2UnitInterval :=
  ⟨rfl⟩

/-- The canonical linear isometric equivalence between `L2UnitInterval` and
`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc 0 1))`. -/
def l2UnitIntervalEquivLp :
    L2UnitInterval ≃ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  LinearIsometryEquiv.refl ℝ _

private def subintervalIoo (n : ℕ) : Set ℝ :=
  Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

private theorem measurableSet_subintervalIoo (n : ℕ) :
    MeasurableSet (subintervalIoo n) :=
  isOpen_Ioo.measurableSet

private theorem subintervalIoo_subset_Icc (n : ℕ) :
    subintervalIoo n ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine ⟨le_of_lt (lt_trans (div_pos one_pos hn2) ht.1), ?_⟩
  exact le_trans (le_of_lt ht.2) (div_le_one_of_le₀ hn1 (by positivity))

private theorem pairwise_disjoint_subintervalIoo :
    Pairwise (Disjoint on subintervalIoo) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro t htm htn
  change 1 / ((m : ℝ) + 2) < t ∧ t < 1 / ((m : ℝ) + 1) at htm
  change 1 / ((n : ℝ) + 2) < t ∧ t < 1 / ((n : ℝ) + 1) at htn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [htm.1, htn.2]
  · exact hmn rfl
  · have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [htn.1, htm.2]

private def subintervalIndicator (n : ℕ) : L2UnitInterval :=
  l2UnitIntervalEquivLp.symm <|
    indicatorConstLp 2 (measurableSet_subintervalIoo n) (by
      have hle : (volume.restrict (Icc (0 : ℝ) 1)) (subintervalIoo n) ≤
          volume (Icc (0 : ℝ) 1) := by
        rw [Measure.restrict_apply (measurableSet_subintervalIoo n)]
        exact measure_mono Set.inter_subset_right
      exact ne_of_lt (lt_of_le_of_lt hle (by simp [Real.volume_Icc])))
      ((Real.sqrt (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)))⁻¹ : ℝ)

private theorem orthonormal_subintervalIndicator :
    Orthonormal ℝ subintervalIndicator := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← l2UnitIntervalEquivLp.inner_map_map]
  simp only [subintervalIndicator, LinearIsometryEquiv.apply_symm_apply]
  rw [L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_subintervalIoo i)
    (measurableSet_subintervalIoo j)]
  split_ifs with hij
  · subst hij
    have hpos : 0 < 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
      rw [sub_pos]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hmeas : (volume.restrict (Icc (0 : ℝ) 1)).real (subintervalIoo i ∩ subintervalIoo i) =
        1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
      rw [Set.inter_self, Measure.real,
        Measure.restrict_apply (measurableSet_subintervalIoo i),
        Set.inter_eq_self_of_subset_left (subintervalIoo_subset_Icc i),
        subintervalIoo, Real.volume_Ioo, ENNReal.toReal_ofReal hpos.le]
    rw [hmeas]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  · have hdisj : subintervalIoo i ∩ subintervalIoo j = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_subintervalIoo hij)
    simp [hdisj]

/-- The covariate Hilbert space $L^2([0, 1])$ is infinite-dimensional. -/
theorem not_finiteDimensional_l2UnitInterval : ¬ FiniteDimensional ℝ L2UnitInterval := by
  intro _
  have hfin : Finite ℕ := orthonormal_subintervalIndicator.linearIndependent.finite
  exact not_infinite_iff_finite.mpr hfin inferInstance

private def lpCongrEquiv {α β : Type*} (e : α ≃ β) : ℓ²(β, ℝ) ≃ₗᵢ[ℝ] ℓ²(α, ℝ) where
  toFun f := ⟨fun a ↦ f (e a), by
    refine memℓp_gen ?_
    have hs : Summable fun b ↦ ‖f b‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp f).summable (by norm_num)
    exact e.summable_iff.mpr hs⟩
  invFun g := ⟨fun b ↦ g (e.symm b), by
    refine memℓp_gen ?_
    have hs : Summable fun a ↦ ‖g a‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp g).summable (by norm_num)
    exact e.symm.summable_iff.mpr hs⟩
  left_inv f := by ext b; simp
  right_inv g := by ext a; simp
  map_add' f g := by ext a; rfl
  map_smul' c f := by ext a; rfl
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact e.tsum_eq fun b ↦ ‖f b‖ ^ (2 : ℝ≥0∞).toReal

/-- A countable orthonormal Hilbert basis of $L^2([0, 1])$ indexed by `ℕ`. -/
def l2UnitIntervalBasis : HilbertBasis ℕ ℝ L2UnitInterval := by
  let w : Set L2UnitInterval := (exists_hilbertBasis ℝ L2UnitInterval).choose
  let b : HilbertBasis w ℝ L2UnitInterval :=
    (exists_hilbertBasis ℝ L2UnitInterval).choose_spec.choose
  have hcount : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : w ↦ Metric.ball (b i) (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij
    rw [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    have hdist : dist (b i) (b j) = Real.sqrt 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
        b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
      norm_num
    rw [hdist]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    linarith
  have hinf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype w := Fintype.ofFinite w
    exact not_finiteDimensional_l2UnitInterval
      b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let e : ℕ ≃ w := Classical.choice nonempty_equiv_of_countable
  exact HilbertBasis.ofRepr (b.repr.trans (lpCongrEquiv e))

/-! ### Section 2: Local Ball Neighborhoods -/

section LocalBall

variable {H : Type*} [NormedAddCommGroup H]

/-- Closed ball neighborhood $\mathcal{N}(x, \delta) = \{y \in H : \|y - x\| \le \delta\}$ around a
covariate evaluation site `x` with bandwidth radius `δ`. -/
def localBall (x : H) (δ : ℝ) : Set H :=
  Metric.closedBall x δ

/-- Definitional unfolding of `localBall`. -/
theorem localBall_def (x : H) (δ : ℝ) :
    localBall x δ = Metric.closedBall x δ := by
  rfl

/-- Membership in `localBall x δ` is equivalent to `‖y - x‖ ≤ δ`. -/
@[simp, grind =]
theorem mem_localBall_iff {x y : H} {δ : ℝ} :
    y ∈ localBall x δ ↔ ‖y - x‖ ≤ δ := by
  rw [localBall, Metric.mem_closedBall, dist_eq_norm]

/-- The center `x` belongs to `localBall x δ` whenever `0 ≤ δ`. -/
theorem self_mem_localBall {x : H} {δ : ℝ} (hδ : 0 ≤ δ) :
    x ∈ localBall x δ := by
  simp [hδ]

/-- The closed ball `localBall x δ` is measurable in any Borel measurable space. -/
theorem measurableSet_localBall [MeasurableSpace H] [OpensMeasurableSpace H] (x : H) (δ : ℝ) :
    MeasurableSet (localBall x δ) :=
  Metric.isClosed_closedBall.measurableSet

end LocalBall

end Papers.arxiv_2504_05819
