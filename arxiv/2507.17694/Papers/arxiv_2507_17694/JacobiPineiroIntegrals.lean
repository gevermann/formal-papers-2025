module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bivariate Jacobi–Piñeiro Weights and Simplex Beta/Gamma Integrals

This module establishes the analytical weight and moment-integral foundation for the bivariate
Jacobi–Piñeiro mixed-type multiple orthogonal polynomial system on the standard open simplex
triangle in `ℝ × ℝ`, proved under standard Lean axioms:

$$\Delta = \{(x, y) \in \mathbb{R}^2 : x > 0,\ y > 0,\ x + y < 1\}.$$

Given weight exponent parameters `α : ℝ`, `γq βq : Fin q → ℝ`, and `γp βp : Fin p → ℝ`, the
column weight `w_{(q)}(x, y)` of size `q × 1` and row weight `v_{(p)}(x, y)` of size `1 × p` form
the `q × p` Jacobi–Piñeiro density matrix

$$x^\alpha w_{(q)}(x, y) v_{(p)}(x, y),$$

whose `(b, a)` entry on `Δ` is `x ^ α * y ^ (γq b + γp a) * (1 - x - y) ^ (βq b + βp a)`. We
characterize the topological closure of `Δ` (including compactness and Lebesgue-null boundary),
prove the sharp integrability criterion and exact Euler Gamma evaluation for arbitrary real
exponents on `Δ`, deduce the bivariate Jacobi–Piñeiro moment formula, and formalize a concrete
counterexample showing that pairwise sum bounds rather than individual `> -1` bounds govern
integrability.

## Main declarations

* `Papers.arxiv_2507_17694.bivariateTriangle`: the open simplex triangle
  `{(x, y) ∈ ℝ × ℝ | 0 < x ∧ 0 < y ∧ x + y < 1}`, together with openness, measurability,
  nonemptiness, boundedness, compact closure, and Lebesgue-null boundary
  (`isOpen_bivariateTriangle`, `measurableSet_bivariateTriangle`, `nonempty_bivariateTriangle`,
  `isBounded_bivariateTriangle`, `closure_bivariateTriangle_eq`,
  `isCompact_closure_bivariateTriangle`, `volume_closure_diff_bivariateTriangle`,
  `ae_eq_closure_bivariateTriangle`).
* `Papers.arxiv_2507_17694.jacobiPineiroWeightQ`,
  `Papers.arxiv_2507_17694.jacobiPineiroWeightP`, and
  `Papers.arxiv_2507_17694.jacobiPineiroDensity`: the `q × 1` column weight, `1 × p` row weight,
  and `q × p` Jacobi–Piñeiro density matrix, with `jacobiPineiroDensity_apply_of_mem` and
  `jacobiPineiroDensity_pos`.
* `Papers.arxiv_2507_17694.integrableOn_bivariateTriangle_rpow_iff`,
  `Papers.arxiv_2507_17694.integrableOn_bivariateTriangle_rpow`, and
  `Papers.arxiv_2507_17694.integral_bivariateTriangle_rpow`: sharp integrability and the Euler
  Gamma formula on `bivariateTriangle` for general real exponents `u, v, w : ℝ`.
* `Papers.arxiv_2507_17694.integrableOn_jacobiPineiroDensity_iff`,
  `Papers.arxiv_2507_17694.integrableOn_monomial_mul_jacobiPineiroDensity`, and
  `Papers.arxiv_2507_17694.integral_monomial_mul_jacobiPineiroDensity`: sharp integrability and
  exact Gamma evaluation of all bivariate moments `m^{i, j}_{b, a}` under `-1 < α`,
  `-1 < γq b + γp a`, and `-1 < βq b + βp a`.
* `Papers.arxiv_2507_17694.jacobiPineiro_erratum_individual_gt_neg_one`: counterexample showing
  that individual bounds `α, β_a^p, β_b^q, γ_a^p, γ_b^q > -1` alone do not ensure integrability or
  positivity of the formal Gamma quotient.

## Source correspondence

* Section 6 (`A Study Case: Bivariate Jacobi–Piñeiro of the Mixed-Type on the Triangle`),
  arXiv:2507.17694v2: triangular support `Δ`, weight vectors `w_{(q)}` and `v_{(p)}`, density
  matrix `x^α w_{(q)}(x) v_{(p)}(x)`, and Euler Gamma moment evaluation for `m^{i, j}_{b, a}`.

## Formalization Notes

* Section 6 of arXiv:2507.17694v2 states the parameter hypothesis as individual inequalities
  `α, β_a^p, β_b^q, γ_a^p, γ_b^q > -1`. Because the `(b, a)` entry of `w_{(q)}(x) v_{(p)}(x)` has
  exponents `γ_b^q + γ_a^p` on `y` and `β_b^q + β_a^p` on `1 - x - y`, individual bounds `> -1`
  permit sums `≤ -1` (for instance `γ_1^q = γ_1^p = -3 / 4`, where `γ_1^q + γ_1^p = -3 / 2 ≤ -1`),
  for which the `(0, 0)` moment integral diverges on `Δ` while the formal Gamma quotient evaluates
  to `-4 < 0` despite a strictly positive integrand
  (`jacobiPineiro_erratum_individual_gt_neg_one`). The sharp integrability condition is `-1 < α`,
  `∀ b a, -1 < γq b + γp a`, and `∀ b a, -1 < βq b + βp a`
  (`integrableOn_jacobiPineiroDensity_iff`, `integral_monomial_mul_jacobiPineiroDensity`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. The Open Simplex Triangle and Its Compact Closure -/

/-- The open standard two-dimensional simplex triangle
`Δ = {(x, y) ∈ ℝ × ℝ | 0 < x ∧ 0 < y ∧ x + y < 1}`. -/
def bivariateTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Unfolded set-builder presentation of `bivariateTriangle`. -/
theorem bivariateTriangle_def :
    bivariateTriangle = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  rfl

/-- Membership criterion for a point in `bivariateTriangle`. -/
@[simp, grind =]
theorem mem_bivariateTriangle_iff {p : ℝ × ℝ} :
    p ∈ bivariateTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := by
  rfl

/-- Slice characterization of `bivariateTriangle` for iterated integration: `(x, y)` lies in the
open triangle if and only if `x ∈ (0, 1)` and `y ∈ (0, 1 - x)`. -/
theorem mem_bivariateTriangle_iff_Ioo {x y : ℝ} :
    (x, y) ∈ bivariateTriangle ↔ x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 (1 - x) := by
  simp only [mem_bivariateTriangle_iff, mem_Ioo]
  constructor
  · rintro ⟨hx, hy, hsum⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  · rintro ⟨⟨hx0, _⟩, ⟨hy0, hy1⟩⟩
    exact ⟨hx0, hy0, by linarith⟩

/-- On `bivariateTriangle`, the remaining barycentric coordinate `1 - x - y` is strictly
positive. -/
theorem one_sub_pos_of_mem_bivariateTriangle {p : ℝ × ℝ} (hp : p ∈ bivariateTriangle) :
    0 < 1 - p.1 - p.2 := by
  linarith [hp.2.2]

/-- Swapping coordinates preserves membership in `bivariateTriangle`. -/
theorem swap_mem_bivariateTriangle_iff {p : ℝ × ℝ} :
    p.swap ∈ bivariateTriangle ↔ p ∈ bivariateTriangle := by
  simp only [Prod.swap, mem_bivariateTriangle_iff]
  constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩)

/-- The open simplex triangle `bivariateTriangle` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_bivariateTriangle : IsOpen bivariateTriangle := by
  rw [bivariateTriangle_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

/-- The open simplex triangle `bivariateTriangle` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_bivariateTriangle : MeasurableSet bivariateTriangle :=
  isOpen_bivariateTriangle.measurableSet

/-- The interior point `(1 / 4, 1 / 4)` belongs to `bivariateTriangle`. -/
theorem quarter_mem_bivariateTriangle : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ bivariateTriangle := by
  norm_num [mem_bivariateTriangle_iff]

/-- The open simplex triangle `bivariateTriangle` is nonempty. -/
theorem nonempty_bivariateTriangle : bivariateTriangle.Nonempty :=
  ⟨(1 / 4, 1 / 4), quarter_mem_bivariateTriangle⟩

/-- The open simplex triangle `bivariateTriangle` is contained in its topological closure. -/
theorem bivariateTriangle_subset_closure : bivariateTriangle ⊆ closure bivariateTriangle :=
  subset_closure

/-- The topological closure of `bivariateTriangle` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_closure_bivariateTriangle : MeasurableSet (closure bivariateTriangle) :=
  isClosed_closure.measurableSet

/-- The topological closure of `bivariateTriangle` is the closed standard simplex triangle
`{(x, y) ∈ ℝ × ℝ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1}`. -/
theorem closure_bivariateTriangle_eq :
    closure bivariateTriangle = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
  apply Subset.antisymm
  · refine closure_minimal (fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro p ⟨hp1, hp2, hpsum⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • p +
      (1 / ((n : ℝ) + 2)) • ((1 / 4 : ℝ), (1 / 4 : ℝ)), fun n ↦ ?_, ?_⟩
    · set t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by linarith)
      simp only [mem_bivariateTriangle_iff, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Prod.snd_add, Prod.smul_snd]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      nlinarith
    · have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      have hcont : Continuous fun t : ℝ ↦
          (1 - t) • p + t • ((1 / 4 : ℝ), (1 / 4 : ℝ)) := by fun_prop
      have hcomp := (hcont.tendsto 0).comp htend
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hcomp
      exact hcomp.congr fun n ↦ rfl

private lemma volume_graph_eq_zero (g : ℝ → ℝ) (hg : Continuous g) :
    volume {p : ℝ × ℝ | p.2 = g p.1} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 = g p.1} :=
    (isClosed_eq continuous_snd (hg.comp continuous_fst)).measurableSet
  change (volume.prod volume) {p : ℝ × ℝ | p.2 = g p.1} = 0
  rw [Measure.prod_apply hs]
  simp

/-- The topological boundary `closure bivariateTriangle \ bivariateTriangle` has two-dimensional
Lebesgue measure zero. -/
theorem volume_closure_diff_bivariateTriangle :
    volume (closure bivariateTriangle \ bivariateTriangle) = 0 := by
  have hsub : closure bivariateTriangle \ bivariateTriangle ⊆
      (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ∪
        ({p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.2 = 1 - p.1}) := by
    rintro ⟨x, y⟩ ⟨hcl, hnopen⟩
    rw [closure_bivariateTriangle_eq, mem_ofPred_eq] at hcl
    rw [mem_bivariateTriangle_iff] at hnopen
    rcases eq_or_lt_of_le hcl.1 with rfl | hx
    · exact Or.inl ⟨rfl, trivial⟩
    rcases eq_or_lt_of_le hcl.2.1 with rfl | hy
    · exact Or.inr (Or.inl rfl)
    have hsum : x + y = 1 :=
      le_antisymm hcl.2.2 (not_lt.mp fun hlt ↦ hnopen ⟨hx, hy, hlt⟩)
    exact Or.inr (Or.inr (show y = 1 - x by linarith))
  have h1 : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    change (volume.prod volume) (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume {p : ℝ × ℝ | p.2 = 0} = 0 :=
    volume_graph_eq_zero (fun _ ↦ 0) continuous_const
  have h3 : volume {p : ℝ × ℝ | p.2 = 1 - p.1} = 0 :=
    volume_graph_eq_zero (fun x ↦ 1 - x) (continuous_const.sub continuous_id)
  exact measure_mono_null hsub (measure_union_null h1 (measure_union_null h2 h3))

/-- The open triangle `bivariateTriangle` and its compact closure `closure bivariateTriangle`
coincide almost everywhere with respect to two-dimensional Lebesgue measure. -/
theorem ae_eq_closure_bivariateTriangle :
    bivariateTriangle =ᵐ[volume] closure bivariateTriangle :=
  ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr subset_closure],
    volume_closure_diff_bivariateTriangle⟩

/-- The closure of `bivariateTriangle` is contained in the unit square `Icc (0, 0) (1, 1)`. -/
theorem closure_bivariateTriangle_subset_Icc :
    closure bivariateTriangle ⊆ Icc (0 : ℝ × ℝ) 1 := by
  intro p hp
  rw [closure_bivariateTriangle_eq, mem_ofPred_eq] at hp
  rcases hp with ⟨hp1, hp2, hpsum⟩
  refine ⟨⟨hp1, hp2⟩, ?_⟩
  change p.1 ≤ 1 ∧ p.2 ≤ 1
  exact ⟨by linarith, by linarith⟩

/-- The open triangle `bivariateTriangle` is contained in the unit square `Icc (0, 0) (1, 1)`. -/
theorem bivariateTriangle_subset_Icc :
    bivariateTriangle ⊆ Icc (0 : ℝ × ℝ) 1 :=
  subset_closure.trans closure_bivariateTriangle_subset_Icc

/-- The closure of `bivariateTriangle` is compact in `ℝ × ℝ`. -/
theorem isCompact_closure_bivariateTriangle : IsCompact (closure bivariateTriangle) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure closure_bivariateTriangle_subset_Icc

/-- The open simplex triangle `bivariateTriangle` is bounded in `ℝ × ℝ`. -/
theorem isBounded_bivariateTriangle : Bornology.IsBounded bivariateTriangle :=
  isCompact_closure_bivariateTriangle.isBounded.subset subset_closure

/-! ### 2. Bivariate Jacobi–Piñeiro Weight Vectors and Density Matrix -/

/-- The `q × 1` column weight vector `w_{(q)}(x)` of the bivariate Jacobi–Piñeiro system, with
`b`-th entry `x.2 ^ (γq b) * (1 - x.1 - x.2) ^ (βq b)`. -/
noncomputable def jacobiPineiroWeightQ {q : ℕ} (γq βq : Fin q → ℝ) (x : ℝ × ℝ) :
    Matrix (Fin q) (Fin 1) ℝ :=
  Matrix.of fun b _ ↦ x.2 ^ (γq b) * (1 - x.1 - x.2) ^ (βq b)

/-- Unfolded matrix definition of `jacobiPineiroWeightQ`. -/
theorem jacobiPineiroWeightQ_def {q : ℕ} (γq βq : Fin q → ℝ) (x : ℝ × ℝ) :
    jacobiPineiroWeightQ γq βq x =
      Matrix.of fun b _ ↦ x.2 ^ (γq b) * (1 - x.1 - x.2) ^ (βq b) := by
  rfl

/-- Matrix entry formula for `jacobiPineiroWeightQ`. -/
@[simp, grind =]
theorem jacobiPineiroWeightQ_apply {q : ℕ} (γq βq : Fin q → ℝ) (x : ℝ × ℝ)
    (b : Fin q) (i : Fin 1) :
    jacobiPineiroWeightQ γq βq x b i = x.2 ^ (γq b) * (1 - x.1 - x.2) ^ (βq b) := by
  rfl

/-- The `1 × p` row weight vector `v_{(p)}(x)` of the bivariate Jacobi–Piñeiro system, with
`a`-th entry `x.2 ^ (γp a) * (1 - x.1 - x.2) ^ (βp a)`. -/
noncomputable def jacobiPineiroWeightP {p : ℕ} (γp βp : Fin p → ℝ) (x : ℝ × ℝ) :
    Matrix (Fin 1) (Fin p) ℝ :=
  Matrix.of fun _ a ↦ x.2 ^ (γp a) * (1 - x.1 - x.2) ^ (βp a)

/-- Unfolded matrix definition of `jacobiPineiroWeightP`. -/
theorem jacobiPineiroWeightP_def {p : ℕ} (γp βp : Fin p → ℝ) (x : ℝ × ℝ) :
    jacobiPineiroWeightP γp βp x =
      Matrix.of fun _ a ↦ x.2 ^ (γp a) * (1 - x.1 - x.2) ^ (βp a) := by
  rfl

/-- Matrix entry formula for `jacobiPineiroWeightP`. -/
@[simp, grind =]
theorem jacobiPineiroWeightP_apply {p : ℕ} (γp βp : Fin p → ℝ) (x : ℝ × ℝ)
    (i : Fin 1) (a : Fin p) :
    jacobiPineiroWeightP γp βp x i a = x.2 ^ (γp a) * (1 - x.1 - x.2) ^ (βp a) := by
  rfl

/-- The `q × p` bivariate Jacobi–Piñeiro weight density matrix
`x.1 ^ α • (jacobiPineiroWeightQ γq βq x * jacobiPineiroWeightP γp βp x)`. -/
noncomputable def jacobiPineiroDensity {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (x : ℝ × ℝ) : Matrix (Fin q) (Fin p) ℝ :=
  x.1 ^ α • (jacobiPineiroWeightQ γq βq x * jacobiPineiroWeightP γp βp x)

/-- Unfolded definition of `jacobiPineiroDensity`. -/
theorem jacobiPineiroDensity_def {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (x : ℝ × ℝ) :
    jacobiPineiroDensity α γq βq γp βp x =
      x.1 ^ α • (jacobiPineiroWeightQ γq βq x * jacobiPineiroWeightP γp βp x) := by
  rfl

/-- Entrywise expansion of `jacobiPineiroDensity`. -/
@[simp, grind =]
theorem jacobiPineiroDensity_apply {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (x : ℝ × ℝ) (b : Fin q) (a : Fin p) :
    jacobiPineiroDensity α γq βq γp βp x b a =
      x.1 ^ α * (x.2 ^ γq b * (1 - x.1 - x.2) ^ βq b *
        (x.2 ^ γp a * (1 - x.1 - x.2) ^ βp a)) := by
  simp [jacobiPineiroDensity, Matrix.mul_apply]

/-- On the open triangle `bivariateTriangle`, the `(b, a)` entry of `jacobiPineiroDensity` combines
into the single three-factor power product
`x.1 ^ α * x.2 ^ (γq b + γp a) * (1 - x.1 - x.2) ^ (βq b + βp a)`. -/
theorem jacobiPineiroDensity_apply_of_mem {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) (b : Fin q) (a : Fin p) :
    jacobiPineiroDensity α γq βq γp βp x b a =
      x.1 ^ α * x.2 ^ (γq b + γp a) * (1 - x.1 - x.2) ^ (βq b + βp a) := by
  have hx2 : 0 < x.2 := hx.2.1
  have h1x : 0 < 1 - x.1 - x.2 := one_sub_pos_of_mem_bivariateTriangle hx
  rw [jacobiPineiroDensity_apply, Real.rpow_add hx2, Real.rpow_add h1x]
  ring

/-- Every entry of `jacobiPineiroDensity` is strictly positive on `bivariateTriangle`. -/
theorem jacobiPineiroDensity_pos {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) (b : Fin q) (a : Fin p) :
    0 < jacobiPineiroDensity α γq βq γp βp x b a := by
  rw [jacobiPineiroDensity_apply_of_mem α γq βq γp βp hx b a]
  have hx1 : 0 < x.1 := hx.1
  have hx2 : 0 < x.2 := hx.2.1
  have h1x : 0 < 1 - x.1 - x.2 := one_sub_pos_of_mem_bivariateTriangle hx
  positivity

/-- Every entry of `jacobiPineiroDensity` is nonnegative on `bivariateTriangle`. -/
theorem jacobiPineiroDensity_nonneg_of_mem {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) (b : Fin q) (a : Fin p) :
    0 ≤ jacobiPineiroDensity α γq βq γp βp x b a :=
  (jacobiPineiroDensity_pos α γq βq γp βp hx b a).le

/-- Each entry of `jacobiPineiroDensity` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_jacobiPineiroDensity_apply {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (b : Fin q) (a : Fin p) :
    Measurable fun x : ℝ × ℝ ↦ jacobiPineiroDensity α γq βq γp βp x b a := by
  simp only [jacobiPineiroDensity_apply]
  fun_prop

/-! ### 3. Sharp Integrability and Euler Gamma Integral on `bivariateTriangle` -/

private lemma scaled_beta_integrand_eq {L v w t : ℝ} (hL : 0 < L) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (L * t) ^ v * (L - L * t) ^ w = L ^ (v + w) * (t ^ v * (1 - t) ^ w) := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hsub : L - L * t = L * (1 - t) := by ring
  rw [hsub, Real.mul_rpow hL.le ht0.le, Real.mul_rpow hL.le h1t.le, Real.rpow_add hL]
  ring

private lemma integrableOn_Ioo_rpow_mul_sub_rpow_iff {L v w : ℝ} (hL : 0 < L) :
    IntegrableOn (fun y : ℝ ↦ y ^ v * (L - y) ^ w) (Ioo 0 L) volume ↔ -1 < v ∧ -1 < w := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
  have hscale := IntervalIntegrable.comp_mul_left_iff
    (f := fun y : ℝ ↦ y ^ v * (L - y) ^ w) (a := 0) (b := L) (c := L) hL.ne'
  rw [zero_div, div_self hL.ne'] at hscale
  rw [← hscale, intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hcongr : IntegrableOn (fun t : ℝ ↦ (L * t) ^ v * (L - L * t) ^ w) (Ioo 0 1) volume ↔
      IntegrableOn (fun t : ℝ ↦ L ^ (v + w) * (t ^ v * (1 - t) ^ w)) (Ioo 0 1) volume :=
    integrableOn_congr_fun (fun t ht ↦ scaled_beta_integrand_eq hL ht) measurableSet_Ioo
  have hunit : IsUnit (L ^ (v + w)) :=
    isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hL (v + w)).ne'
  rw [hcongr, IntegrableOn, integrable_const_mul_iff hunit, ← IntegrableOn]
  have hbeta := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := v + 1) (b := w + 1)
  simp only [add_sub_cancel_right] at hbeta
  rw [hbeta]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

private lemma setIntegral_Ioo_rpow_mul_sub_rpow {L v w : ℝ} (hL : 0 < L)
    (hv : -1 < v) (hw : -1 < w) :
    ∫ y in Ioo 0 L, y ^ v * (L - y) ^ w =
      L ^ (v + w + 1) * ProbabilityTheory.beta (v + 1) (w + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hmul := intervalIntegral.smul_integral_comp_mul_left
    (f := fun y : ℝ ↦ y ^ v * (L - y) ^ w) (a := 0) (b := 1) L
  rw [mul_zero, mul_one, smul_eq_mul] at hmul
  rw [← hmul, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ scaled_beta_integrand_eq hL ht),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := v + 1) (b := w + 1)
    (by linarith) (by linarith)
  simp only [add_sub_cancel_right] at hbeta
  rw [hbeta, ← mul_assoc, mul_comm L, ← Real.rpow_add_one hL.ne']

private lemma slice_indicator_eq {u v w x y : ℝ} :
    bivariateTriangle.indicator (fun p : ℝ × ℝ ↦ p.1 ^ u * p.2 ^ v * (1 - p.1 - p.2) ^ w) (x, y) =
      (Ioo (0 : ℝ) 1).indicator
        (fun t ↦ t ^ u * (Ioo (0 : ℝ) (1 - t)).indicator
          (fun s ↦ s ^ v * (1 - t - s) ^ w) y) x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · by_cases hy : y ∈ Ioo (0 : ℝ) (1 - x)
    · have hmem : (x, y) ∈ bivariateTriangle := mem_bivariateTriangle_iff_Ioo.mpr ⟨hx, hy⟩
      rw [indicator_of_mem hmem, indicator_of_mem hx, indicator_of_mem hy, mul_assoc]
    · have hnmem : (x, y) ∉ bivariateTriangle := fun h ↦
        hy (mem_bivariateTriangle_iff_Ioo.mp h).2
      rw [indicator_of_notMem hnmem, indicator_of_mem hx, indicator_of_notMem hy, mul_zero]
  · have hnmem : (x, y) ∉ bivariateTriangle := fun h ↦
      hx (mem_bivariateTriangle_iff_Ioo.mp h).1
    rw [indicator_of_notMem hnmem, indicator_of_notMem hx]

/-- Sufficiency of exponent bounds on `bivariateTriangle`: when `u`, `v`, and `w` all exceed `-1`,
`x ↦ x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w` is integrable on `bivariateTriangle` with respect to
two-dimensional Lebesgue measure. -/
theorem integrableOn_bivariateTriangle_rpow {u v w : ℝ}
    (hu : -1 < u) (hv : -1 < v) (hw : -1 < w) :
    IntegrableOn (fun x : ℝ × ℝ ↦ x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w)
      bivariateTriangle volume := by
  let g : ℝ × ℝ → ℝ :=
    bivariateTriangle.indicator fun p ↦ p.1 ^ u * p.2 ^ v * (1 - p.1 - p.2) ^ w
  rw [← integrable_indicator_iff measurableSet_bivariateTriangle]
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.1 ^ u * p.2 ^ v * (1 - p.1 - p.2) ^ w).indicator measurableSet_bivariateTriangle
  have hg_nonneg (p : ℝ × ℝ) : 0 ≤ g p := by
    by_cases hp : p ∈ bivariateTriangle
    · simp only [g, indicator_of_mem hp]
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2.1
      have hp3 : 0 < 1 - p.1 - p.2 := one_sub_pos_of_mem_bivariateTriangle hp
      positivity
    · simp [g, indicator_of_notMem hp]
  change Integrable g (volume.prod volume)
  rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · dsimp only [g]
    simp_rw [slice_indicator_eq]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp_rw [indicator_of_mem hx]
      have hsub : 0 < 1 - x := sub_pos.mpr hx.2
      have hslice : IntegrableOn (fun y : ℝ ↦ y ^ v * (1 - x - y) ^ w) (Ioo 0 (1 - x)) volume :=
        (integrableOn_Ioo_rpow_mul_sub_rpow_iff hsub).mpr ⟨hv, hw⟩
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr hslice).const_mul (x ^ u)
    · simp_rw [indicator_of_notMem hx]
      exact integrable_zero ℝ ℝ volume
  · have houter_eq : (fun x : ℝ ↦ ∫ y : ℝ, ‖g (x, y)‖) =
        (Ioo (0 : ℝ) 1).indicator fun x ↦
          ProbabilityTheory.beta (v + 1) (w + 1) * (x ^ u * (1 - x) ^ (v + w + 1)) := by
      ext x
      simp_rw [Real.norm_of_nonneg (hg_nonneg _)]
      dsimp only [g]
      simp_rw [slice_indicator_eq]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hsub : 0 < 1 - x := sub_pos.mpr hx.2
        simp_rw [indicator_of_mem hx]
        rw [integral_const_mul, integral_indicator measurableSet_Ioo,
          setIntegral_Ioo_rpow_mul_sub_rpow hsub hv hw]
        ring
      · simp_rw [indicator_of_notMem hx]
        simp
    rw [houter_eq, integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
    have h1d : IntegrableOn (fun x : ℝ ↦ x ^ ((u + 1) - 1) * (1 - x) ^ ((v + w + 2) - 1))
        (Ioo 0 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    have h1d' : IntegrableOn (fun x : ℝ ↦ x ^ u * (1 - x) ^ (v + w + 1)) (Ioo 0 1) volume := by
      refine h1d.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [add_sub_cancel_right, show v + w + 2 - 1 = v + w + 1 by ring]
    exact h1d'.integrable.const_mul (ProbabilityTheory.beta (v + 1) (w + 1))

private lemma exp_gt_neg_one_of_integrableOn_bivariateTriangle {u v w : ℝ}
    (h : IntegrableOn (fun x : ℝ × ℝ ↦ x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w)
      bivariateTriangle volume) :
    -1 < v ∧ -1 < w := by
  let g : ℝ × ℝ → ℝ :=
    bivariateTriangle.indicator fun p ↦ p.1 ^ u * p.2 ^ v * (1 - p.1 - p.2) ^ w
  have hg : Integrable g (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_bivariateTriangle).mpr h
  have hae : ∀ᵐ x : ℝ ∂volume, Integrable (fun y : ℝ ↦ g (x, y)) volume := hg.prod_right_ae
  have hpos : volume (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Real.volume_Ioo]
    norm_num
  have hae_Ioo : ∀ᵐ x : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      x ∈ Ioo (0 : ℝ) 1 ∧ Integrable (fun y : ℝ ↦ g (x, y)) volume :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae)
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr fun hzero ↦ hpos (Measure.restrict_eq_zero.mp hzero)
  obtain ⟨x, hxIoo, hxint⟩ := hae_Ioo.exists
  dsimp only [g] at hxint
  simp_rw [slice_indicator_eq, indicator_of_mem hxIoo] at hxint
  have hx0 : 0 < x := hxIoo.1
  have h1x : 0 < 1 - x := sub_pos.mpr hxIoo.2
  have hunit : IsUnit (x ^ u) := isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hx0 u).ne'
  rw [integrable_const_mul_iff hunit, integrable_indicator_iff measurableSet_Ioo] at hxint
  exact (integrableOn_Ioo_rpow_mul_sub_rpow_iff h1x).mp hxint

/-- Sharp integrability criterion for the three-factor Dirichlet/Beta power kernel on
`bivariateTriangle`: `x ↦ x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w` is integrable on
`bivariateTriangle` if and only if `-1 < u`, `-1 < v`, and `-1 < w`. -/
theorem integrableOn_bivariateTriangle_rpow_iff {u v w : ℝ} :
    IntegrableOn (fun x : ℝ × ℝ ↦ x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w)
      bivariateTriangle volume ↔ -1 < u ∧ -1 < v ∧ -1 < w := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv, hw⟩ ↦ integrableOn_bivariateTriangle_rpow hu hv hw⟩
  obtain ⟨hv, hw⟩ := exp_gt_neg_one_of_integrableOn_bivariateTriangle h
  have hswap_pres : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have hswap_emb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hpre : Prod.swap ⁻¹' bivariateTriangle = bivariateTriangle :=
    Set.ext fun _ ↦ swap_mem_bivariateTriangle_iff
  have hswap_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.2 ^ u * p.1 ^ v * (1 - p.2 - p.1) ^ w) bivariateTriangle volume := by
    rw [← hpre]
    exact (hswap_pres.integrableOn_comp_preimage hswap_emb).mpr h
  have hswap_congr : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 ^ v * p.2 ^ u * (1 - p.1 - p.2) ^ w) bivariateTriangle volume := by
    refine hswap_int.congr_fun (fun p _ ↦ ?_) measurableSet_bivariateTriangle
    dsimp only
    rw [show 1 - p.2 - p.1 = 1 - p.1 - p.2 by ring]
    ring
  obtain ⟨hu, _⟩ := exp_gt_neg_one_of_integrableOn_bivariateTriangle hswap_congr
  exact ⟨hu, hv, hw⟩

/-- Exact two-dimensional Euler Beta/Gamma integral over `bivariateTriangle`: for `-1 < u`,
`-1 < v`, and `-1 < w`,
`∫ x in bivariateTriangle, x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w` equals
`Γ(u + 1) * Γ(v + 1) * Γ(w + 1) / Γ(u + v + w + 3)`. -/
theorem integral_bivariateTriangle_rpow {u v w : ℝ}
    (hu : -1 < u) (hv : -1 < v) (hw : -1 < w) :
    (∫ x in bivariateTriangle, x.1 ^ u * x.2 ^ v * (1 - x.1 - x.2) ^ w) =
      Real.Gamma (u + 1) * Real.Gamma (v + 1) * Real.Gamma (w + 1) /
        Real.Gamma (u + v + w + 3) := by
  let g : ℝ × ℝ → ℝ :=
    bivariateTriangle.indicator fun p ↦ p.1 ^ u * p.2 ^ v * (1 - p.1 - p.2) ^ w
  have hg : Integrable g (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_bivariateTriangle).mpr
      (integrableOn_bivariateTriangle_rpow hu hv hw)
  rw [← integral_indicator measurableSet_bivariateTriangle]
  change (∫ p, g p ∂(volume.prod volume)) = _
  rw [integral_prod g hg]
  have hinner (x : ℝ) : (∫ y : ℝ, g (x, y)) =
      (Ioo (0 : ℝ) 1).indicator
        (fun t ↦ ProbabilityTheory.beta (v + 1) (w + 1) *
          (t ^ u * (1 - t) ^ (v + w + 1))) x := by
    dsimp only [g]
    simp_rw [slice_indicator_eq]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hsub : 0 < 1 - x := sub_pos.mpr hx.2
      simp_rw [indicator_of_mem hx]
      rw [integral_const_mul, integral_indicator measurableSet_Ioo,
        setIntegral_Ioo_rpow_mul_sub_rpow hsub hv hw]
      ring
    · simp_rw [indicator_of_notMem hx]
      simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (a := u + 1) (b := v + w + 2) (by linarith) (by linarith)
  simp only [add_sub_cancel_right, show v + w + 2 - 1 = v + w + 1 by ring] at hbeta
  rw [hbeta, ProbabilityTheory.beta, ProbabilityTheory.beta]
  have hvw_pos : 0 < v + 1 + (w + 1) := by linarith
  have hΓ_ne : Real.Gamma (v + 1 + (w + 1)) ≠ 0 := (Real.Gamma_pos_of_pos hvw_pos).ne'
  have hvw_eq : v + w + 2 = v + 1 + (w + 1) := by ring
  have hsum_eq : u + 1 + (v + 1 + (w + 1)) = u + v + w + 3 := by ring
  rw [hvw_eq, hsum_eq]
  field_simp [hΓ_ne]

/-! ### 4. Jacobi–Piñeiro Moment Theorem and Parameter-Domain Counterexample -/

/-- Sharp integrability criterion for a single entry `(b, a)` of `jacobiPineiroDensity` on
`bivariateTriangle`: it is integrable if and only if `-1 < α`, `-1 < γq b + γp a`, and
`-1 < βq b + βp a`. -/
theorem integrableOn_jacobiPineiroDensity_iff {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} {b : Fin q} {a : Fin p} :
    IntegrableOn (fun x : ℝ × ℝ ↦ jacobiPineiroDensity α γq βq γp βp x b a)
      bivariateTriangle volume ↔
      -1 < α ∧ -1 < γq b + γp a ∧ -1 < βq b + βp a := by
  rw [integrableOn_congr_fun
    (fun x hx ↦ jacobiPineiroDensity_apply_of_mem α γq βq γp βp hx b a)
    measurableSet_bivariateTriangle]
  exact integrableOn_bivariateTriangle_rpow_iff

/-- Under the pairwise sum bounds `-1 < α`, `-1 < γq b + γp a`, and `-1 < βq b + βp a`, every
entry of `jacobiPineiroDensity` is integrable on `bivariateTriangle`. -/
theorem integrableOn_jacobiPineiroDensity {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (b : Fin q) (a : Fin p) :
    IntegrableOn (fun x : ℝ × ℝ ↦ jacobiPineiroDensity α γq βq γp βp x b a)
      bivariateTriangle volume :=
  integrableOn_jacobiPineiroDensity_iff.mpr ⟨hα, hγ b a, hβ b a⟩

private lemma monomial_mul_jacobiPineiroDensity_eq_of_mem {q p : ℕ} (α : ℝ)
    (γq βq : Fin q → ℝ) (γp βp : Fin p → ℝ) (i j : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ bivariateTriangle) (b : Fin q) (a : Fin p) :
    x.1 ^ i * x.2 ^ j * jacobiPineiroDensity α γq βq γp βp x b a =
      x.1 ^ (α + (i : ℝ)) * x.2 ^ ((j : ℝ) + γq b + γp a) *
        (1 - x.1 - x.2) ^ (βq b + βp a) := by
  have hx1 : 0 < x.1 := hx.1
  have hx2 : 0 < x.2 := hx.2.1
  rw [jacobiPineiroDensity_apply_of_mem α γq βq γp βp hx b a,
    ← Real.rpow_natCast x.1 i, ← Real.rpow_natCast x.2 j]
  have h1 : x.1 ^ (i : ℝ) * x.1 ^ α = x.1 ^ (α + (i : ℝ)) := by
    rw [← Real.rpow_add hx1, add_comm]
  have h2 : x.2 ^ (j : ℝ) * x.2 ^ (γq b + γp a) = x.2 ^ ((j : ℝ) + γq b + γp a) := by
    rw [← Real.rpow_add hx2, add_assoc]
  calc
    x.1 ^ (i : ℝ) * x.2 ^ (j : ℝ) *
        (x.1 ^ α * x.2 ^ (γq b + γp a) * (1 - x.1 - x.2) ^ (βq b + βp a))
      = (x.1 ^ (i : ℝ) * x.1 ^ α) * (x.2 ^ (j : ℝ) * x.2 ^ (γq b + γp a)) *
          (1 - x.1 - x.2) ^ (βq b + βp a) := by ring
    _ = x.1 ^ (α + (i : ℝ)) * x.2 ^ ((j : ℝ) + γq b + γp a) *
          (1 - x.1 - x.2) ^ (βq b + βp a) := by rw [h1, h2]

/-- Every bivariate monomial `x.1 ^ i * x.2 ^ j` weighted by `jacobiPineiroDensity` is integrable
on `bivariateTriangle` whenever `-1 < α`, `∀ b a, -1 < γq b + γp a`, and
`∀ b a, -1 < βq b + βp a`. -/
theorem integrableOn_monomial_mul_jacobiPineiroDensity {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (i j : ℕ) (b : Fin q) (a : Fin p) :
    IntegrableOn (fun x : ℝ × ℝ ↦ x.1 ^ i * x.2 ^ j *
      jacobiPineiroDensity α γq βq γp βp x b a) bivariateTriangle volume := by
  rw [integrableOn_congr_fun
    (fun x hx ↦ monomial_mul_jacobiPineiroDensity_eq_of_mem α γq βq γp βp i j hx b a)
    measurableSet_bivariateTriangle]
  refine integrableOn_bivariateTriangle_rpow ?_ ?_ (hβ b a)
  · have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  · have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith [hγ b a]

/-- **Bivariate Jacobi–Piñeiro Euler Gamma moment formula**: under `-1 < α`,
`∀ b a, -1 < γq b + γp a`, and `∀ b a, -1 < βq b + βp a`, the `(i, j)` moment of the `(b, a)`
Jacobi–Piñeiro weight on `bivariateTriangle` equals
`Γ(α + i + 1) * Γ(j + γq b + γp a + 1) * Γ(βq b + βp a + 1) /`
`Γ(α + i + j + γq b + γp a + βq b + βp a + 3)`. -/
theorem integral_monomial_mul_jacobiPineiroDensity {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (i j : ℕ) (b : Fin q) (a : Fin p) :
    (∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j *
      jacobiPineiroDensity α γq βq γp βp x b a) =
      Real.Gamma (α + i + 1) * Real.Gamma (j + γq b + γp a + 1) *
        Real.Gamma (βq b + βp a + 1) /
        Real.Gamma (α + i + j + γq b + γp a + βq b + βp a + 3) := by
  rw [setIntegral_congr_fun measurableSet_bivariateTriangle
    (fun x hx ↦ monomial_mul_jacobiPineiroDensity_eq_of_mem α γq βq γp βp i j hx b a)]
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [integral_bivariateTriangle_rpow (by linarith) (by linarith [hγ b a]) (hβ b a)]
  congr 2
  ring

/-- **Counterexample to individual exponent bounds `> -1`**: for `q = 1`, `p = 1`, `α = 0`,
`γq = ![-3 / 4]`, `βq = ![0]`, `γp = ![-3 / 4]`, and `βp = ![0]`, every individual exponent
strictly exceeds `-1` and the Jacobi–Piñeiro density is strictly positive throughout
`bivariateTriangle`, yet the density fails to be integrable on `bivariateTriangle` (since
`γq 0 + γp 0 = -3 / 2 ≤ -1`) and the formal `(0, 0)` Gamma quotient evaluates to `-4 < 0`. -/
theorem jacobiPineiro_erratum_individual_gt_neg_one :
    (-1 : ℝ) < 0 ∧
      (∀ b : Fin 1, -1 < (![(-3 / 4 : ℝ)] b)) ∧
      (∀ b : Fin 1, -1 < (![(0 : ℝ)] b)) ∧
      (∀ a : Fin 1, -1 < (![(-3 / 4 : ℝ)] a)) ∧
      (∀ a : Fin 1, -1 < (![(0 : ℝ)] a)) ∧
      (∀ x ∈ bivariateTriangle,
        0 < jacobiPineiroDensity 0 ![-3 / 4] ![0] ![-3 / 4] ![0] x 0 0) ∧
      ¬ IntegrableOn
        (fun x : ℝ × ℝ ↦ jacobiPineiroDensity 0 ![-3 / 4] ![0] ![-3 / 4] ![0] x 0 0)
        bivariateTriangle volume ∧
      Real.Gamma (0 + 0 + 1) * Real.Gamma (0 + (-3 / 4) + (-3 / 4) + 1) *
        Real.Gamma (0 + 0 + 1) /
        Real.Gamma (0 + 0 + 0 + (-3 / 4) + (-3 / 4) + 0 + 0 + 3) = -4 ∧
      (-4 : ℝ) < 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro b
    fin_cases b
    norm_num
  · intro b
    fin_cases b
    norm_num
  · intro a
    fin_cases a
    norm_num
  · intro a
    fin_cases a
    norm_num
  · intro x hx
    exact jacobiPineiroDensity_pos 0 ![-3 / 4] ![0] ![-3 / 4] ![0] hx 0 0
  · rw [integrableOn_jacobiPineiroDensity_iff]
    norm_num
  · have h1 : (0 : ℝ) + 0 + 1 = 1 := by norm_num
    have h2 : (0 : ℝ) + (-3 / 4) + (-3 / 4) + 1 = -1 / 2 := by norm_num
    have h3 : (0 : ℝ) + 0 + 0 + (-3 / 4) + (-3 / 4) + 0 + 0 + 3 = 3 / 2 := by norm_num
    rw [h1, h2, h3, Real.Gamma_one, one_mul, mul_one]
    have hΓ_half_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ_neg_half : Real.Gamma (-1 / 2 + 1) = (-1 / 2) * Real.Gamma (-1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have hΓ_three_halves : Real.Gamma (1 / 2 + 1) = (1 / 2) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hΓ_neg_half
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hΓ_three_halves
    have hnum : Real.Gamma (-1 / 2) = -2 * Real.Gamma (1 / 2) := by linarith
    rw [hnum, hΓ_three_halves]
    field_simp [hΓ_half_pos.ne']
    norm_num

end Papers.arxiv_2507_17694
