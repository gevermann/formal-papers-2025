module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Gemaledin, Iusuf Gemaledin, "An
   Elementary Expository Study: From Metric Spaces to Hilbert Spaces", arXiv:2510.24997,
   https://arxiv.org/abs/2510.24997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Infinite-Dimensional Euclidean Space and Inner Product Spaces (Section 10)

Formalization of Section 10 (*An Infinite-Dimensional Euclidean Space*, `main.tex` lines
1735–2075) of Ismail Gemaledin and Iusuf Gemaledin, *An Elementary Expository Study: From Metric
Spaces to Hilbert Spaces* (`arXiv:2510.24997`), under standard Lean axioms.

## Main declarations

- Finite-dimensional Euclidean space `E^m`: `euclideanSpace_metricSpace`,
  `euclideanSpace_dist_eq_sqrt`, `euclideanSpaceFin1EquivReal`, `euclideanSpaceFin2_dist_eq`.
- Sequence Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2`: finite real Cauchy–Schwarz
  (`finset_sum_mul_le_sqrt_mul_sqrt`, `range_sum_mul_le_sqrt_mul_sqrt`,
  `fin_sum_mul_le_sqrt_mul_sqrt`), series Cauchy–Schwarz (`lp2_real_summable_abs_mul`,
  `lp2_real_summable_mul`, `lp2_real_tsum_abs_mul_le`), vector-space closure and triangle
  inequality (`lp2_real_mem_linear_comb`, `lp2_real_tsum_add_sq`,
  `lp2_real_sqrt_tsum_add_sq_le`), metric axioms and identification (`lp2RealDist`,
  `lp2RealMetricSpace`, `lp2_real_dist_eq`), finite-dimensional isometric embeddings
  (`finiteSupportSubspace`, `euclideanToLp2`, `euclideanToLp2Equiv`), and infinite-dimensional
  right-shift self-isometry (`tailSubspace`, `tailSubspace_ne_top`, `rightShiftLp2`,
  `rightShiftEquivTail`, `rightShiftIsometryEquivTail`).
- First-linear inner product spaces: `FirstLinearInnerProduct`, `ipNorm`, Cauchy–Schwarz with
  exact linear-dependence equality characterization (`ip_cauchy_schwarz`,
  `ip_cauchy_schwarz_eq_iff_not_linearIndependent`, `ip_cauchy_schwarz_eq_iff_collinear`),
  induced normed and Mathlib inner product structures (`toNormedAddCommGroup`, `toNormedSpace`,
  `toInnerProductSpace`, `ofInnerProductSpace`), Parallelogram Law (`ip_parallelogram_law`),
  and Pythagorean Theorem (`ip_pythagorean`, `euclideanSpaceFin2_pythagorean`).
- Concrete inner product examples: `EuclideanSpace ℂ (Fin N)` (`euclideanSpaceComplex_ip_eq`),
  `EuclideanSpace ℝ (Fin n)` (with vector Cauchy–Schwarz), `lp (fun _ : ℕ ↦ ℂ) 2`
  (`lp2Complex_ip_eq` and infinite-dimensionality), `C(Set.Icc a b, ℂ)` for `a < b`
  (`continuousMapIccInnerProduct`, `continuousMapIcc_ip_eq_projIcc`), and
  `MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc a b))` (`l2Icc_ip_eq`).

## Source correspondence

- `main.tex` (Section 10, lines 1735–2075):
  - Euclidean `E^m` metric space and `E^1`, `E^2` remarks (L1735–1753).
  - Sequence space `H = lp (fun _ : ℕ ↦ ℝ) 2`, finite-dimensional embedding, Cauchy–Schwarz,
    vector-space closure, triangle inequality, metric space theorem, and right-shift self-isometry
    onto `{u | u 0 = 0}` (L1755–1889).
  - First-linear inner product space definition, examples (`ℂ^N`, `ℓ^2`, `C([a, b])`, `ℝ^n`,
    `L^2[a, b]`), induced norm, Cauchy–Schwarz with equality characterization, induced normed
    space theorem, Parallelogram Law, and Pythagorean Theorem with `ℝ^2` example (L1891–2075).

## Formalization Notes

- In `arXiv:2510.24997` (`main.tex` L1992), the Cauchy–Schwarz proof expands
  `‖x - λ y‖^2` over `ℝ` or `ℂ` as `‖x‖^2 - 2 Re(λ ⟨x, y⟩) + |λ|^2 ‖y‖^2`. Under first-argument
  linearity, the cross term is `-2 Re(star λ * ⟨x, y⟩)`;
  `cauchy_schwarz_printed_expansion_counterexample` exhibits a counterexample in
  `EuclideanSpace ℂ (Fin 1)`, and `ipNorm_sub_smul_sq` gives the repaired identity.
-/

@[expose] public section

namespace Papers.arxiv_2510_24997

open Filter Metric MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ## Finite-Dimensional Euclidean Space `E^m` -/

section FiniteEuclidean

/-- Mathlib equips `EuclideanSpace ℝ (Fin m)` with its canonical Euclidean `MetricSpace`
structure. -/
@[instance_reducible]
noncomputable def euclideanSpace_metricSpace (m : ℕ) : MetricSpace (EuclideanSpace ℝ (Fin m)) :=
  inferInstance

/-- The Euclidean distance between `p, q : EuclideanSpace ℝ (Fin m)` equals
`√(∑ i : Fin m, (p i - q i) ^ 2)`. -/
theorem euclideanSpace_dist_eq_sqrt (m : ℕ) (p q : EuclideanSpace ℝ (Fin m)) :
    dist p q = √(∑ i : Fin m, (p i - q i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]

/-- For `m = 1`, `EuclideanSpace ℝ (Fin 1)` is isometrically equivalent to `ℝ`. -/
noncomputable def euclideanSpaceFin1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun p := p 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  left_inv p := by
    ext i
    fin_cases i
    rfl
  right_inv r := rfl
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    rw [euclideanSpace_dist_eq_sqrt, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq]

@[simp]
lemma euclideanSpaceFin1EquivReal_apply (p : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFin1EquivReal p = p 0 :=
  rfl

@[simp]
lemma euclideanSpaceFin1EquivReal_symm_apply (r : ℝ) (i : Fin 1) :
    euclideanSpaceFin1EquivReal.symm r i = r :=
  rfl

/-- For `m = 2`, the Euclidean distance on `EuclideanSpace ℝ (Fin 2)` matches the planar
Euclidean metric `√((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)`. -/
theorem euclideanSpaceFin2_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [euclideanSpace_dist_eq_sqrt, Fin.sum_univ_two]

end FiniteEuclidean

/-! ## Sequence Hilbert Space `H = lp (fun _ : ℕ ↦ ℝ) 2` -/

section SequenceHilbert

/-- Finite real Cauchy–Schwarz inequality over an arbitrary `Finset`, proved by minimizing the
nonnegative quadratic `t ↦ ∑ i ∈ s, (u i + t * v i) ^ 2`. -/
theorem finset_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    ∑ i ∈ s, u i * v i ≤ √(∑ i ∈ s, u i ^ 2) * √(∑ i ∈ s, v i ^ 2) := by
  have hu2 : 0 ≤ ∑ i ∈ s, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv2 : 0 ≤ ∑ i ∈ s, v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
    rcases eq_or_lt_of_le hv2 with hv0 | hvpos
    · have hvz : ∀ i ∈ s, v i = 0 := by
        intro i hi
        have hsq0 : v i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp hv0.symm i hi
        exact sq_eq_zero_iff.mp hsq0
      have huv0 : ∑ i ∈ s, u i * v i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hvz i hi]
      rw [huv0, ← hv0]
      norm_num
    · set A : ℝ := ∑ i ∈ s, u i ^ 2
      set B : ℝ := ∑ i ∈ s, u i * v i
      set C : ℝ := ∑ i ∈ s, v i ^ 2
      set lam : ℝ := -B / C
      have hquad : 0 ≤ ∑ i ∈ s, (u i + lam * v i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ s, (u i + lam * v i) ^ 2 = A + 2 * lam * B + lam ^ 2 * C := by
        calc
          ∑ i ∈ s, (u i + lam * v i) ^ 2
              = ∑ i ∈ s, (u i ^ 2 + 2 * lam * (u i * v i) + lam ^ 2 * v i ^ 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
          _ = A + 2 * lam * B + lam ^ 2 * C := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C]
      have hval : A + 2 * lam * B + lam ^ 2 * C = A - B ^ 2 / C := by
        have hCne : C ≠ 0 := hvpos.ne'
        dsimp [lam]
        field_simp
        ring
      have hdiv : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hvpos).mp hdiv
  calc
    ∑ i ∈ s, u i * v i ≤ |∑ i ∈ s, u i * v i| := le_abs_self _
    _ = √((∑ i ∈ s, u i * v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = √(∑ i ∈ s, u i ^ 2) * √(∑ i ∈ s, v i ^ 2) := Real.sqrt_mul hu2 _

/-- Finite real Cauchy–Schwarz inequality on `Finset.range n`. -/
theorem range_sum_mul_le_sqrt_mul_sqrt (n : ℕ) (u v : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, u i * v i ≤
      √(∑ i ∈ Finset.range n, u i ^ 2) * √(∑ i ∈ Finset.range n, v i ^ 2) :=
  finset_sum_mul_le_sqrt_mul_sqrt (Finset.range n) u v

/-- Finite real Cauchy–Schwarz inequality on `Fin n`. -/
theorem fin_sum_mul_le_sqrt_mul_sqrt (n : ℕ) (u v : Fin n → ℝ) :
    ∑ i : Fin n, u i * v i ≤ √(∑ i : Fin n, u i ^ 2) * √(∑ i : Fin n, v i ^ 2) :=
  finset_sum_mul_le_sqrt_mul_sqrt Finset.univ u v

/-- Finite real Cauchy–Schwarz inequality for absolute values of products. -/
theorem range_sum_abs_mul_le_sqrt_mul_sqrt (n : ℕ) (u v : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, |u i * v i| ≤
      √(∑ i ∈ Finset.range n, u i ^ 2) * √(∑ i ∈ Finset.range n, v i ^ 2) := by
  have h := range_sum_mul_le_sqrt_mul_sqrt n (fun i ↦ |u i|) (fun i ↦ |v i|)
  simpa only [abs_mul, sq_abs] using h

/-- A real sequence belongs to `lp (fun _ : ℕ ↦ ℝ) 2` if and only if the series of its squares
is summable. -/
theorem memℓp_two_real_iff (u : ℕ → ℝ) : Memℓp u 2 ↔ Summable (fun i : ℕ ↦ u i ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every element `u : lp (fun _ : ℕ ↦ ℝ) 2` has summable squares `∑' i, u i ^ 2`. -/
theorem lp2_real_summable_sq (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun i : ℕ ↦ u i ^ 2) :=
  (memℓp_two_real_iff u).mp u.2

private lemma lp2_real_sum_range_abs_mul_le (u v : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, |u i * v i| ≤
      √(∑' i : ℕ, u i ^ 2) * √(∑' i : ℕ, v i ^ 2) := by
  have hu : ∑ i ∈ Finset.range n, u i ^ 2 ≤ ∑' i : ℕ, u i ^ 2 :=
    (lp2_real_summable_sq u).sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
  have hv : ∑ i ∈ Finset.range n, v i ^ 2 ≤ ∑' i : ℕ, v i ^ 2 :=
    (lp2_real_summable_sq v).sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
  calc
    ∑ i ∈ Finset.range n, |u i * v i|
        ≤ √(∑ i ∈ Finset.range n, u i ^ 2) * √(∑ i ∈ Finset.range n, v i ^ 2) :=
          range_sum_abs_mul_le_sqrt_mul_sqrt n u v
    _ ≤ √(∑' i : ℕ, u i ^ 2) * √(∑' i : ℕ, v i ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For `u, v : lp (fun _ : ℕ ↦ ℝ) 2`, the series `∑' i, |u i * v i|` converges. -/
theorem lp2_real_summable_abs_mul (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun i : ℕ ↦ |u i * v i|) :=
  summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (lp2_real_sum_range_abs_mul_le u v)

/-- For `u, v : lp (fun _ : ℕ ↦ ℝ) 2`, the series `∑' i, u i * v i` converges. -/
theorem lp2_real_summable_mul (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun i : ℕ ↦ u i * v i) :=
  (lp2_real_summable_abs_mul u v).of_abs

/-- Infinite Cauchy–Schwarz inequality in `lp (fun _ : ℕ ↦ ℝ) 2`:
`∑' i, |u i * v i| ≤ √(∑' i, u i ^ 2) * √(∑' i, v i ^ 2)`. -/
theorem lp2_real_tsum_abs_mul_le (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∑' i : ℕ, |u i * v i| ≤ √(∑' i : ℕ, u i ^ 2) * √(∑' i : ℕ, v i ^ 2) :=
  (lp2_real_summable_abs_mul u v).tsum_le_of_sum_range_le (lp2_real_sum_range_abs_mul_le u v)

/-- Non-absolute infinite Cauchy–Schwarz inequality in `lp (fun _ : ℕ ↦ ℝ) 2`:
`∑' i, u i * v i ≤ √(∑' i, u i ^ 2) * √(∑' i, v i ^ 2)`. -/
theorem lp2_real_tsum_mul_le (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∑' i : ℕ, u i * v i ≤ √(∑' i : ℕ, u i ^ 2) * √(∑' i : ℕ, v i ^ 2) := by
  calc
    ∑' i : ℕ, u i * v i ≤ ∑' i : ℕ, |u i * v i| :=
      (lp2_real_summable_mul u v).tsum_le_tsum (fun i ↦ le_abs_self _)
        (lp2_real_summable_abs_mul u v)
    _ ≤ √(∑' i : ℕ, u i ^ 2) * √(∑' i : ℕ, v i ^ 2) := lp2_real_tsum_abs_mul_le u v

/-- Linear combinations of elements in `lp (fun _ : ℕ ↦ ℝ) 2` remain in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lp2_real_mem_linear_comb (u v : lp (fun _ : ℕ ↦ ℝ) 2) (α β : ℝ) :
    Memℓp (fun i : ℕ ↦ α * u i + β * v i) 2 := by
  rw [memℓp_two_real_iff]
  have h1 : Summable (fun i : ℕ ↦ α ^ 2 * u i ^ 2) := (lp2_real_summable_sq u).mul_left (α ^ 2)
  have h2 : Summable (fun i : ℕ ↦ 2 * α * β * (u i * v i)) :=
    (lp2_real_summable_mul u v).mul_left (2 * α * β)
  have h3 : Summable (fun i : ℕ ↦ β ^ 2 * v i ^ 2) := (lp2_real_summable_sq v).mul_left (β ^ 2)
  have hsum : Summable (fun i : ℕ ↦ α ^ 2 * u i ^ 2 + 2 * α * β * (u i * v i) + β ^ 2 * v i ^ 2) :=
    (h1.add h2).add h3
  refine hsum.congr fun i ↦ ?_
  ring

/-- Expansion of the squared `ℓ^2` sum of a linear combination `α • u + β • v`. -/
theorem lp2_real_tsum_linear_comb_sq (u v : lp (fun _ : ℕ ↦ ℝ) 2) (α β : ℝ) :
    ∑' i : ℕ, (α * u i + β * v i) ^ 2 =
      α ^ 2 * (∑' i : ℕ, u i ^ 2) + 2 * α * β * (∑' i : ℕ, u i * v i) +
        β ^ 2 * (∑' i : ℕ, v i ^ 2) := by
  have h1 : Summable (fun i : ℕ ↦ α ^ 2 * u i ^ 2) := (lp2_real_summable_sq u).mul_left (α ^ 2)
  have h2 : Summable (fun i : ℕ ↦ 2 * α * β * (u i * v i)) :=
    (lp2_real_summable_mul u v).mul_left (2 * α * β)
  have h3 : Summable (fun i : ℕ ↦ β ^ 2 * v i ^ 2) := (lp2_real_summable_sq v).mul_left (β ^ 2)
  have hcongr : (fun i : ℕ ↦ (α * u i + β * v i) ^ 2) =
      fun i : ℕ ↦ α ^ 2 * u i ^ 2 + 2 * α * β * (u i * v i) + β ^ 2 * v i ^ 2 := by
    ext i
    ring
  rw [hcongr, (h1.add h2).tsum_add h3, h1.tsum_add h2,
    (lp2_real_summable_sq u).tsum_mul_left, (lp2_real_summable_mul u v).tsum_mul_left,
    (lp2_real_summable_sq v).tsum_mul_left]

/-- Expansion of `∑' i, (u i + v i) ^ 2` for `u, v : lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lp2_real_tsum_add_sq (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∑' i : ℕ, (u i + v i) ^ 2 =
      (∑' i : ℕ, u i ^ 2) + 2 * (∑' i : ℕ, u i * v i) + (∑' i : ℕ, v i ^ 2) := by
  simpa using lp2_real_tsum_linear_comb_sq u v 1 1

/-- Triangle (Minkowski) inequality in `lp (fun _ : ℕ ↦ ℝ) 2`:
`√(∑' i, (u i + v i) ^ 2) ≤ √(∑' i, u i ^ 2) + √(∑' i, v i ^ 2)`. -/
theorem lp2_real_sqrt_tsum_add_sq_le (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    √(∑' i : ℕ, (u i + v i) ^ 2) ≤ √(∑' i : ℕ, u i ^ 2) + √(∑' i : ℕ, v i ^ 2) := by
  set U : ℝ := ∑' i : ℕ, u i ^ 2
  set V : ℝ := ∑' i : ℕ, v i ^ 2
  have hU : 0 ≤ U := tsum_nonneg fun _ ↦ sq_nonneg _
  have hV : 0 ≤ V := tsum_nonneg fun _ ↦ sq_nonneg _
  have hle : ∑' i : ℕ, (u i + v i) ^ 2 ≤ (√U + √V) ^ 2 := by
    calc
      ∑' i : ℕ, (u i + v i) ^ 2 = U + 2 * (∑' i : ℕ, u i * v i) + V := lp2_real_tsum_add_sq u v
      _ ≤ U + 2 * (√U * √V) + V := by linarith [lp2_real_tsum_mul_le u v]
      _ = √U ^ 2 + 2 * (√U * √V) + √V ^ 2 := by rw [Real.sq_sqrt hU, Real.sq_sqrt hV]
      _ = (√U + √V) ^ 2 := by ring
  calc
    √(∑' i : ℕ, (u i + v i) ^ 2) ≤ √((√U + √V) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √U + √V := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg V))

/-- Explicit Euclidean-style sequence distance on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def lp2RealDist (u v : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  √(∑' i : ℕ, (u i - v i) ^ 2)

/-- Unfolding lemma for `lp2RealDist`. -/
@[grind =]
lemma lp2RealDist_def (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp2RealDist u v = √(∑' i : ℕ, (u i - v i) ^ 2) :=
  rfl

/-- `lp2RealDist` is nonnegative. -/
theorem lp2RealDist_nonneg (u v : lp (fun _ : ℕ ↦ ℝ) 2) : 0 ≤ lp2RealDist u v :=
  Real.sqrt_nonneg _

/-- `lp2RealDist u v = 0 ↔ u = v`. -/
theorem lp2RealDist_eq_zero_iff (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp2RealDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [lp2RealDist]⟩
  have hsum_nonneg : 0 ≤ ∑' i : ℕ, (u i - v i) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hsum0 : ∑' i : ℕ, (u i - v i) ^ 2 = 0 :=
    (Real.sqrt_eq_zero hsum_nonneg).mp h
  have hs : Summable (fun i : ℕ ↦ (u i - v i) ^ 2) := by
    simpa [lp.coeFn_sub, Pi.sub_apply] using lp2_real_summable_sq (u - v)
  have hterm : ∀ i : ℕ, (u i - v i) ^ 2 = 0 := fun i ↦ by
    have hle : (u i - v i) ^ 2 ≤ ∑' j : ℕ, (u j - v j) ^ 2 :=
      hs.le_tsum i fun j _ ↦ sq_nonneg (u j - v j)
    have hnonneg : 0 ≤ (u i - v i) ^ 2 := sq_nonneg _
    linarith
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm i))

/-- `lp2RealDist` is symmetric. -/
theorem lp2RealDist_comm (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp2RealDist u v = lp2RealDist v u := by
  simp only [lp2RealDist_def, sub_sq_comm]

/-- `lp2RealDist` satisfies the triangle inequality, proved directly from
`lp2_real_sqrt_tsum_add_sq_le`. -/
theorem lp2RealDist_triangle (a b c : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp2RealDist a b ≤ lp2RealDist a c + lp2RealDist c b := by
  have h := lp2_real_sqrt_tsum_add_sq_le (a - c) (c - b)
  have hsum : (fun i : ℕ ↦ ((a - c) i + (c - b) i) ^ 2) = fun i : ℕ ↦ (a i - b i) ^ 2 := by
    ext i
    simp only [lp.coeFn_sub, Pi.sub_apply]
    ring_nf
  rw [hsum] at h
  simpa only [lp2RealDist_def, lp.coeFn_sub, Pi.sub_apply] using h

/-- Mathlib's `dist` on `lp (fun _ : ℕ ↦ ℝ) 2` equals `√(∑' i : ℕ, (u i - v i) ^ 2)`. -/
theorem lp2_real_dist_eq (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    dist u v = √(∑' i : ℕ, (u i - v i) ^ 2) := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.sqrt_eq_rpow]
  congr 1
  refine tsum_congr fun i ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
  rw [Real.rpow_two, sq_abs]

/-- Expansion of `∑' i, ((α • u + β • v) i) ^ 2` directly on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lp2_real_tsum_smul_add_sq (u v : lp (fun _ : ℕ ↦ ℝ) 2) (α β : ℝ) :
    ∑' i : ℕ, ((α • u + β • v) i) ^ 2 =
      α ^ 2 * (∑' i : ℕ, u i ^ 2) + 2 * α * β * (∑' i : ℕ, u i * v i) +
        β ^ 2 * (∑' i : ℕ, v i ^ 2) := by
  simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    lp2_real_tsum_linear_comb_sq u v α β

/-- `dist u v` on `lp (fun _ : ℕ ↦ ℝ) 2` coincides with `lp2RealDist u v`. -/
theorem lp2_real_dist_eq_lp2RealDist (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    dist u v = lp2RealDist u v :=
  lp2_real_dist_eq u v

/-- Explicit `MetricSpace` structure on `lp (fun _ : ℕ ↦ ℝ) 2` induced directly from the
`lp2RealDist` axioms and `lp2_real_sqrt_tsum_add_sq_le` (`main.tex` L1852). -/
@[instance_reducible]
noncomputable def lp2RealMetricSpace : MetricSpace (lp (fun _ : ℕ ↦ ℝ) 2) where
  dist := lp2RealDist
  dist_self x := (lp2RealDist_eq_zero_iff x x).mpr rfl
  dist_comm := lp2RealDist_comm
  dist_triangle x y z := lp2RealDist_triangle x z y
  eq_of_dist_eq_zero h := (lp2RealDist_eq_zero_iff _ _).mp h

lemma lp2RealMetricSpace_dist (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    @dist (lp (fun _ : ℕ ↦ ℝ) 2) lp2RealMetricSpace.toDist u v = √(∑' i : ℕ, (u i - v i) ^ 2) :=
  rfl

/-- The subspace of `lp (fun _ : ℕ ↦ ℝ) 2` consisting of sequences supported on indices `< m`. -/
def finiteSupportSubspace (m : ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {u : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ j ≥ m, u j = 0}
  add_mem' {u v} hu hv j hj := by
    simp only [lp.coeFn_add, Pi.add_apply]
    rw [hu j hj, hv j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' c {u} hu j hj := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu j hj, mul_zero]

/-- Membership characterization for `finiteSupportSubspace m`. -/
@[simp]
lemma mem_finiteSupportSubspace_iff (m : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    u ∈ finiteSupportSubspace m ↔ ∀ j ≥ m, u j = 0 :=
  Iff.rfl

/-- Appending zeros beyond index `m` to a vector in `EuclideanSpace ℝ (Fin m)` yields a
square-summable sequence in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem euclideanToSeq_memℓp (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) :
    Memℓp (fun j : ℕ ↦ if h : j < m then a ⟨j, h⟩ else 0) 2 := by
  rw [memℓp_two_real_iff]
  refine summable_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ ?_
  have hge : m ≤ j := by simpa [Finset.mem_range] using hj
  simp [hge.not_gt]

private lemma euclideanToSeq_tsum_sq (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) :
    ∑' j : ℕ, (if h : j < m then a ⟨j, h⟩ else 0) ^ 2 = ∑ i : Fin m, a i ^ 2 := by
  have hsupp : ∀ j ∉ Finset.range m,
      (if h : j < m then a ⟨j, h⟩ else 0) ^ 2 = 0 := fun j hj ↦ by
    have hge : m ≤ j := by simpa [Finset.mem_range] using hj
    simp [hge.not_gt]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.range m) ↦ ⟨j, Finset.mem_range.mp hj⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, by ext; rfl⟩) (fun j hj ↦ ?_)
  simp [Finset.mem_range.mp hj]

/-- Canonical linear isometric embedding of `EuclideanSpace ℝ (Fin m)` into
`lp (fun _ : ℕ ↦ ℝ) 2`, appending zeros beyond coordinate `m`. -/
noncomputable def euclideanToLp2 (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun a := ⟨fun j : ℕ ↦ if h : j < m then a ⟨j, h⟩ else 0, euclideanToSeq_memℓp m a⟩
  map_add' a b := by
    ext j
    change (if h : j < m then (a + b) ⟨j, h⟩ else 0) =
      (if h : j < m then a ⟨j, h⟩ else 0) + (if h : j < m then b ⟨j, h⟩ else 0)
    by_cases h : j < m <;> simp [h]
  map_smul' c a := by
    ext j
    change (if h : j < m then (c • a) ⟨j, h⟩ else 0) =
      c * (if h : j < m then a ⟨j, h⟩ else 0)
    by_cases h : j < m <;> simp [h]
  norm_map' a := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq]
    congr 1
    have htsum : ∑' j : ℕ, ‖(if h : j < m then a ⟨j, h⟩ else 0)‖ ^ (2 : ℝ) =
        ∑' j : ℕ, (if h : j < m then a ⟨j, h⟩ else 0) ^ 2 := by
      refine tsum_congr fun j ↦ ?_
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    change ∑' j : ℕ, ‖(if h : j < m then a ⟨j, h⟩ else 0)‖ ^ (2 : ℝ) = ∑ i : Fin m, ‖a i‖ ^ 2
    rw [htsum, euclideanToSeq_tsum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]

@[simp]
lemma euclideanToLp2_apply_lt (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) {j : ℕ} (hj : j < m) :
    euclideanToLp2 m a j = a ⟨j, hj⟩ := by
  change (if h : j < m then a ⟨j, h⟩ else 0) = a ⟨j, hj⟩
  simp [hj]

@[simp]
lemma euclideanToLp2_apply_ge (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) {j : ℕ} (hj : m ≤ j) :
    euclideanToLp2 m a j = 0 := by
  change (if h : j < m then a ⟨j, h⟩ else 0) = 0
  simp [hj.not_gt]

/-- `euclideanToLp2 m` is an `Isometry` from `EuclideanSpace ℝ (Fin m)` into
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isometry_euclideanToLp2 (m : ℕ) : Isometry (euclideanToLp2 m) :=
  (euclideanToLp2 m).isometry

/-- The range of `euclideanToLp2 m` equals `finiteSupportSubspace m`. -/
theorem euclideanToLp2_range (m : ℕ) :
    LinearMap.range (euclideanToLp2 m).toLinearMap = finiteSupportSubspace m := by
  ext u
  rw [LinearMap.mem_range, mem_finiteSupportSubspace_iff]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨a, rfl⟩ j hj
    exact euclideanToLp2_apply_ge m a hj
  · refine ⟨WithLp.toLp 2 (fun i : Fin m ↦ u i.1), ?_⟩
    ext j
    by_cases hj : j < m
    · exact euclideanToLp2_apply_lt m _ hj
    · have hge : m ≤ j := le_of_not_gt hj
      rw [LinearIsometry.coe_toLinearMap, euclideanToLp2_apply_ge m _ hge, hu j hge]

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin m)` and the subspace
`finiteSupportSubspace m` of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def euclideanToLp2Equiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] finiteSupportSubspace m where
  toLinearEquiv :=
    { toFun := fun a ↦ ⟨euclideanToLp2 m a, fun j hj ↦ euclideanToLp2_apply_ge m a hj⟩
      map_add' := fun a b ↦ Subtype.ext ((euclideanToLp2 m).map_add a b)
      map_smul' := fun c a ↦ Subtype.ext ((euclideanToLp2 m).map_smul c a)
      invFun := fun u ↦ WithLp.toLp 2 (fun i : Fin m ↦ u.1 i.1)
      left_inv := fun a ↦ by
        ext i
        exact euclideanToLp2_apply_lt m a i.2
      right_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        ext j
        by_cases hj : j < m
        · exact euclideanToLp2_apply_lt m _ hj
        · have hge : m ≤ j := le_of_not_gt hj
          rw [euclideanToLp2_apply_ge m _ hge, hu j hge] }
  norm_map' a := (euclideanToLp2 m).norm_map a

/-- `IsometryEquiv` between `EuclideanSpace ℝ (Fin m)` and `finiteSupportSubspace m`. -/
noncomputable def euclideanToLp2IsometryEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ᵢ finiteSupportSubspace m :=
  (euclideanToLp2Equiv m).toIsometryEquiv

@[simp, grind =]
lemma euclideanToLp2Equiv_apply (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) :
    ((euclideanToLp2Equiv m a : finiteSupportSubspace m) : lp (fun _ : ℕ ↦ ℝ) 2) =
      euclideanToLp2 m a :=
  rfl

/-- The proper subspace `H* = {u ∈ H | u 0 = 0}` of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def tailSubspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {u : lp (fun _ : ℕ ↦ ℝ) 2 | u 0 = 0}
  add_mem' {u v} hu hv := by
    change u 0 + v 0 = 0
    rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {u} hu := by
    change c * u 0 = 0
    rw [hu, mul_zero]

@[simp, grind =]
lemma mem_tailSubspace_iff (u : lp (fun _ : ℕ ↦ ℝ) 2) : u ∈ tailSubspace ↔ u 0 = 0 :=
  Iff.rfl

/-- `tailSubspace` is a proper subspace of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem tailSubspace_ne_top : tailSubspace ≠ ⊤ := by
  intro h
  have hmem : lp.single 2 0 (1 : ℝ) ∈ tailSubspace := by
    rw [h]
    trivial
  rw [mem_tailSubspace_iff, lp.single_apply_self] at hmem
  exact one_ne_zero hmem

/-- `tailSubspace` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem tailSubspace_isClosed : IsClosed (tailSubspace : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have hcont : Continuous (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u 0) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
  exact isClosed_singleton.preimage hcont

/-- Prepending `0` at coordinate `0` preserves square-summability in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem rightShiftSeq_memℓp (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun i : ℕ ↦ match i with | 0 => 0 | n + 1 => u n) 2 := by
  rw [memℓp_two_real_iff]
  have hs : Summable (fun n : ℕ ↦ u n ^ 2) := lp2_real_summable_sq u
  rw [← summable_nat_add_iff 1]
  exact hs.congr fun _ ↦ rfl

/-- The right-shift linear isometry `u ↦ (0, u 0, u 1, ...)` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def rightShiftLp2 :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun i : ℕ ↦ match i with | 0 => 0 | n + 1 => u n, rightShiftSeq_memℓp u⟩
  map_add' u v := by
    ext i
    cases i with
    | zero =>
      simp only [lp.coeFn_add, Pi.add_apply, add_zero]
    | succ n =>
      simp only [lp.coeFn_add, Pi.add_apply]
  map_smul' c u := by
    ext i
    cases i with
    | zero =>
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_zero]
    | succ n =>
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
  norm_map' u := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos, h2]
    congr 1
    have hts : Summable (fun i : ℕ ↦ ‖match i with | 0 => (0 : ℝ) | n + 1 => u n‖ ^ (2 : ℝ)) := by
      have hs := lp2_real_summable_sq ⟨fun i : ℕ ↦ match i with | 0 => 0 | n + 1 => u n,
        rightShiftSeq_memℓp u⟩
      refine hs.congr fun i ↦ ?_
      change _ = ‖match i with | 0 => (0 : ℝ) | n + 1 => u n‖ ^ (2 : ℝ)
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    change ∑' i : ℕ, ‖match i with | 0 => (0 : ℝ) | n + 1 => u n‖ ^ (2 : ℝ) =
      ∑' i : ℕ, ‖u i‖ ^ (2 : ℝ)
    rw [hts.tsum_eq_zero_add]
    simp

@[simp, grind =]
lemma rightShiftLp2_zero (u : lp (fun _ : ℕ ↦ ℝ) 2) : rightShiftLp2 u 0 = 0 :=
  rfl

@[simp, grind =]
lemma rightShiftLp2_succ (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    rightShiftLp2 u (n + 1) = u n :=
  rfl

/-- Dropping coordinate `0` preserves square-summability in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem leftShiftSeq_memℓp (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ v (n + 1)) 2 := by
  rw [memℓp_two_real_iff]
  exact ((summable_nat_add_iff 1).mpr (lp2_real_summable_sq v)).congr fun _ ↦ rfl

/-- Linear isometric equivalence between `lp (fun _ : ℕ ↦ ℝ) 2` and its proper subspace
`tailSubspace = {u | u 0 = 0}`, given by the right shift `u ↦ (0, u 0, u 1, ...)`. -/
noncomputable def rightShiftEquivTail :
    lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] tailSubspace where
  toLinearEquiv :=
    { toFun := fun u ↦ ⟨rightShiftLp2 u, rfl⟩
      map_add' := fun u v ↦ Subtype.ext (rightShiftLp2.map_add u v)
      map_smul' := fun c u ↦ Subtype.ext (rightShiftLp2.map_smul c u)
      invFun := fun v ↦ ⟨fun n : ℕ ↦ v.1 (n + 1), leftShiftSeq_memℓp v.1⟩
      left_inv := fun u ↦ by
        ext i
        rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        ext i
        cases i with
        | zero => exact hv.symm
        | succ n => rfl }
  norm_map' u := rightShiftLp2.norm_map u

@[simp, grind =]
lemma rightShiftEquivTail_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ((rightShiftEquivTail u : tailSubspace) : lp (fun _ : ℕ ↦ ℝ) 2) = rightShiftLp2 u :=
  rfl

/-- `IsometryEquiv` between `lp (fun _ : ℕ ↦ ℝ) 2` and its proper subspace `tailSubspace`. -/
noncomputable def rightShiftIsometryEquivTail :
    lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵢ tailSubspace :=
  rightShiftEquivTail.toIsometryEquiv

end SequenceHilbert

/-! ## First-Linear Inner Product Spaces -/

section FirstLinearInnerProduct

/-- An inner product space over `𝕜 = ℝ` or `𝕜 = ℂ` (`[RCLike 𝕜]`) following the textbook
first-argument-linear convention: `ip (α • x + β • y) z = α * ip x z + β * ip y z`,
conjugate symmetry `ip x y = starRingEnd 𝕜 (ip y x)`, positive semi-definiteness
`0 ≤ RCLike.re (ip x x)`, and definiteness `ip x x = 0 → x = 0`. -/
class FirstLinearInnerProduct (𝕜 : Type*) (E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] where
  /-- The first-linear inner product function. -/
  ip (𝕜) : E → E → 𝕜
  /-- Conjugate symmetry: `⟨x, y⟩ = star ⟨y, x⟩`. -/
  conj_symm : ∀ x y : E, ip x y = starRingEnd 𝕜 (ip y x)
  /-- Additivity in the first argument. -/
  add_left : ∀ x y z : E, ip (x + y) z = ip x z + ip y z
  /-- Homogeneity (linearity) in the first argument. -/
  smul_left : ∀ (α : 𝕜) (x y : E), ip (α • x) y = α * ip x y
  /-- Positive semi-definiteness of the real part on the diagonal. -/
  re_self_nonneg : ∀ x : E, 0 ≤ RCLike.re (ip x x)
  /-- Definiteness: `⟨x, x⟩ = 0 → x = 0`. -/
  eq_zero_of_ip_self_eq_zero : ∀ x : E, ip x x = 0 → x = 0

export FirstLinearInnerProduct (ip)

/-- The norm `‖x‖ = √(Re ⟨x, x⟩)` induced by a `FirstLinearInnerProduct 𝕜 E`. -/
noncomputable def ipNorm (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FirstLinearInnerProduct 𝕜 E] (x : E) : ℝ :=
  √(RCLike.re (ip 𝕜 x x))

/-- Unfolding lemma for `ipNorm`. -/
@[grind =]
lemma ipNorm_def (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FirstLinearInnerProduct 𝕜 E] (x : E) :
    ipNorm 𝕜 x = √(RCLike.re (ip 𝕜 x x)) :=
  rfl

section BasicProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable [FirstLinearInnerProduct 𝕜 E]

lemma ip_conj_symm (x y : E) : ip 𝕜 x y = starRingEnd 𝕜 (ip 𝕜 y x) :=
  FirstLinearInnerProduct.conj_symm x y

lemma ip_add_left (x y z : E) : ip 𝕜 (x + y) z = ip 𝕜 x z + ip 𝕜 y z :=
  FirstLinearInnerProduct.add_left x y z

lemma ip_smul_left (α : 𝕜) (x y : E) : ip 𝕜 (α • x) y = α * ip 𝕜 x y :=
  FirstLinearInnerProduct.smul_left α x y

lemma ip_linear_comb_left (α β : 𝕜) (x y z : E) :
    ip 𝕜 (α • x + β • y) z = α * ip 𝕜 x z + β * ip 𝕜 y z := by
  rw [ip_add_left, ip_smul_left, ip_smul_left]

lemma ip_add_right (x y z : E) : ip 𝕜 x (y + z) = ip 𝕜 x y + ip 𝕜 x z := by
  rw [ip_conj_symm, ip_add_left, map_add, ← ip_conj_symm, ← ip_conj_symm]

lemma ip_smul_right (α : 𝕜) (x y : E) : ip 𝕜 x (α • y) = starRingEnd 𝕜 α * ip 𝕜 x y := by
  rw [ip_conj_symm, ip_smul_left, map_mul, ← ip_conj_symm]

@[simp]
lemma ip_zero_left (x : E) : ip 𝕜 0 x = 0 := by
  simpa using ip_smul_left (𝕜 := 𝕜) 0 0 x

@[simp]
lemma ip_zero_right (x : E) : ip 𝕜 x 0 = 0 := by
  rw [ip_conj_symm, ip_zero_left, map_zero]

@[simp]
lemma ip_neg_left (x y : E) : ip 𝕜 (-x) y = -ip 𝕜 x y := by
  simpa using ip_smul_left (𝕜 := 𝕜) (-1) x y

@[simp]
lemma ip_neg_right (x y : E) : ip 𝕜 x (-y) = -ip 𝕜 x y := by
  rw [ip_conj_symm, ip_neg_left, map_neg, ← ip_conj_symm]

lemma ip_sub_left (x y z : E) : ip 𝕜 (x - y) z = ip 𝕜 x z - ip 𝕜 y z := by
  simp only [sub_eq_add_neg, ip_add_left, ip_neg_left]

lemma ip_sub_right (x y z : E) : ip 𝕜 x (y - z) = ip 𝕜 x y - ip 𝕜 x z := by
  simp only [sub_eq_add_neg, ip_add_right, ip_neg_right]

lemma ip_re_symm (x y : E) : RCLike.re (ip 𝕜 x y) = RCLike.re (ip 𝕜 y x) := by
  rw [ip_conj_symm x y, RCLike.conj_re]

lemma ip_im_symm (x y : E) : RCLike.im (ip 𝕜 x y) = -RCLike.im (ip 𝕜 y x) := by
  rw [ip_conj_symm x y, RCLike.conj_im]

/-- Conjugate symmetry forces `⟨x, x⟩` to be real (`RCLike.im (ip 𝕜 x x) = 0`). -/
lemma ip_im_self_eq_zero (x : E) : RCLike.im (ip 𝕜 x x) = 0 := by
  have h : RCLike.im (ip 𝕜 x x) = -RCLike.im (ip 𝕜 x x) := ip_im_symm x x
  linarith

lemma ip_re_self_nonneg (x : E) : 0 ≤ RCLike.re (ip 𝕜 x x) :=
  FirstLinearInnerProduct.re_self_nonneg x

lemma ip_ofReal_re_self (x : E) : (RCLike.re (ip 𝕜 x x) : 𝕜) = ip 𝕜 x x := by
  rw [RCLike.ext_iff]
  exact ⟨by simp, by simp [ip_im_self_eq_zero]⟩

@[simp]
lemma ip_self_eq_zero_iff (x : E) : ip 𝕜 x x = 0 ↔ x = 0 :=
  ⟨FirstLinearInnerProduct.eq_zero_of_ip_self_eq_zero x, fun h ↦ h ▸ ip_zero_left 0⟩

lemma ipNorm_nonneg (x : E) : 0 ≤ ipNorm 𝕜 x :=
  Real.sqrt_nonneg _

lemma ipNorm_sq (x : E) : ipNorm 𝕜 x ^ 2 = RCLike.re (ip 𝕜 x x) :=
  Real.sq_sqrt (ip_re_self_nonneg x)

lemma ip_self_eq_ipNorm_sq (x : E) : ip 𝕜 x x = (ipNorm 𝕜 x : 𝕜) ^ 2 := by
  rw [← ip_ofReal_re_self x, ← ipNorm_sq x, RCLike.ofReal_pow]

@[simp]
lemma ipNorm_eq_zero_iff (x : E) : ipNorm 𝕜 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [ipNorm]⟩
  have hsq : ipNorm 𝕜 x ^ 2 = 0 := by rw [h]; norm_num
  rw [ipNorm_sq] at hsq
  have hzero : ip 𝕜 x x = 0 := by
    rw [← ip_ofReal_re_self x, hsq, RCLike.ofReal_zero]
  exact (ip_self_eq_zero_iff x).mp hzero

lemma ipNorm_pos_iff (x : E) : 0 < ipNorm 𝕜 x ↔ x ≠ 0 := by
  refine ⟨fun h hx ↦ by subst hx; simp [ipNorm] at h, fun hx ↦ ?_⟩
  exact lt_of_le_of_ne (ipNorm_nonneg x) (Ne.symm (mt (ipNorm_eq_zero_iff x).mp hx))

@[simp]
lemma ipNorm_zero : ipNorm 𝕜 (0 : E) = 0 := by
  simp [ipNorm]

@[simp]
lemma ipNorm_neg (x : E) : ipNorm 𝕜 (-x) = ipNorm 𝕜 x := by
  simp [ipNorm]

lemma ipNorm_smul (α : 𝕜) (x : E) : ipNorm 𝕜 (α • x) = ‖α‖ * ipNorm 𝕜 x := by
  have hre : RCLike.re (ip 𝕜 (α • x) (α • x)) = ‖α‖ ^ 2 * ipNorm 𝕜 x ^ 2 := by
    rw [ip_smul_left, ip_smul_right, ← mul_assoc, RCLike.mul_conj,
      ip_self_eq_ipNorm_sq (𝕜 := 𝕜) x]
    norm_cast
  rw [ipNorm_def, hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (ipNorm_nonneg x)]

/-- Expansion of `ipNorm 𝕜 (x + y) ^ 2`. -/
theorem ipNorm_add_sq (x y : E) :
    ipNorm 𝕜 (x + y) ^ 2 = ipNorm 𝕜 x ^ 2 + 2 * RCLike.re (ip 𝕜 x y) + ipNorm 𝕜 y ^ 2 := by
  rw [ipNorm_sq, ipNorm_sq, ipNorm_sq, ip_add_left, ip_add_right, ip_add_right, map_add,
    map_add, map_add, ip_re_symm y x]
  ring

/-- Expansion of `ipNorm 𝕜 (x - y) ^ 2`. -/
theorem ipNorm_sub_sq (x y : E) :
    ipNorm 𝕜 (x - y) ^ 2 = ipNorm 𝕜 x ^ 2 - 2 * RCLike.re (ip 𝕜 x y) + ipNorm 𝕜 y ^ 2 := by
  rw [sub_eq_add_neg, ipNorm_add_sq, ipNorm_neg, ip_neg_right, map_neg]
  ring

/-- Repaired quadratic expansion for `‖x - α • y‖^2` under first-argument linearity (`main.tex`
L1992): `ipNorm 𝕜 (x - α • y) ^ 2 = ipNorm 𝕜 x ^ 2 - 2 Re(star α * ⟨x, y⟩) + ‖α‖^2 ‖y‖^2`. -/
theorem ipNorm_sub_smul_sq (α : 𝕜) (x y : E) :
    ipNorm 𝕜 (x - α • y) ^ 2 =
      ipNorm 𝕜 x ^ 2 - 2 * RCLike.re (starRingEnd 𝕜 α * ip 𝕜 x y) +
        ‖α‖ ^ 2 * ipNorm 𝕜 y ^ 2 := by
  rw [sub_eq_add_neg, ipNorm_add_sq, ipNorm_neg, ipNorm_smul, ip_neg_right, ip_smul_right,
    map_neg]
  ring

private lemma ip_conj_div_mul_self_re {x y : E} (r : ℝ) :
    RCLike.re (starRingEnd 𝕜 (ip 𝕜 x y / (r : 𝕜)) * ip 𝕜 x y) = ‖ip 𝕜 x y‖ ^ 2 / r := by
  have hmul : starRingEnd 𝕜 (ip 𝕜 x y / (r : 𝕜)) * ip 𝕜 x y =
      ((‖ip 𝕜 x y‖ ^ 2 / r : ℝ) : 𝕜) := by
    rw [map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul]
    push_cast
    rfl
  rw [hmul, RCLike.ofReal_re]

/-- **Cauchy–Schwarz inequality** for `FirstLinearInnerProduct`, proved directly from the paper's
minimization argument without assuming a preexisting `NormedAddCommGroup` structure. -/
theorem ip_cauchy_schwarz (x y : E) : ‖ip 𝕜 x y‖ ≤ ipNorm 𝕜 x * ipNorm 𝕜 y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hypos : 0 < ipNorm 𝕜 y := (ipNorm_pos_iff y).mpr hy
    set r : ℝ := ipNorm 𝕜 y ^ 2
    have hrpos : 0 < r := sq_pos_of_pos hypos
    set α : 𝕜 := ip 𝕜 x y / (r : 𝕜)
    have hnonneg : 0 ≤ ipNorm 𝕜 (x - α • y) ^ 2 := sq_nonneg _
    have hre : RCLike.re (starRingEnd 𝕜 α * ip 𝕜 x y) = ‖ip 𝕜 x y‖ ^ 2 / r :=
      ip_conj_div_mul_self_re r
    have hnorm : ‖α‖ ^ 2 * r = ‖ip 𝕜 x y‖ ^ 2 / r := by
      dsimp [α]
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos hrpos, div_pow]
      field_simp [hrpos.ne']
    have hexp := ipNorm_sub_smul_sq α x y
    rw [hre, hnorm] at hexp
    have hdiv : ‖ip 𝕜 x y‖ ^ 2 / r ≤ ipNorm 𝕜 x ^ 2 := by linarith
    have hsq : ‖ip 𝕜 x y‖ ^ 2 ≤ (ipNorm 𝕜 x * ipNorm 𝕜 y) ^ 2 := by
      have hmul := (div_le_iff₀ hrpos).mp hdiv
      simpa [r, mul_pow] using hmul
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (ipNorm_nonneg x) (ipNorm_nonneg y))] at hsqrt

/-- Equality in the Cauchy–Schwarz inequality holds if and only if `y = 0` or `x` is a scalar
multiple of `y`. -/
theorem ip_cauchy_schwarz_eq_iff_collinear_right (x y : E) :
    ‖ip 𝕜 x y‖ = ipNorm 𝕜 x * ipNorm 𝕜 y ↔ y = 0 ∨ ∃ α : 𝕜, x = α • y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hy : y = 0
    · exact Or.inl hy
    · refine Or.inr ?_
      have hypos : 0 < ipNorm 𝕜 y := (ipNorm_pos_iff y).mpr hy
      set r : ℝ := ipNorm 𝕜 y ^ 2
      have hrpos : 0 < r := sq_pos_of_pos hypos
      set α : 𝕜 := ip 𝕜 x y / (r : 𝕜)
      have hre : RCLike.re (starRingEnd 𝕜 α * ip 𝕜 x y) = ‖ip 𝕜 x y‖ ^ 2 / r :=
        ip_conj_div_mul_self_re r
      have hnorm : ‖α‖ ^ 2 * r = ‖ip 𝕜 x y‖ ^ 2 / r := by
        dsimp [α]
        rw [norm_div, RCLike.norm_ofReal, abs_of_pos hrpos, div_pow]
        field_simp [hrpos.ne']
      have hsq : ‖ip 𝕜 x y‖ ^ 2 / r = ipNorm 𝕜 x ^ 2 := by
        rw [h, mul_pow]
        change (ipNorm 𝕜 x ^ 2 * r) / r = ipNorm 𝕜 x ^ 2
        field_simp [hrpos.ne']
      have hdiff0 : ipNorm 𝕜 (x - α • y) ^ 2 = 0 := by
        rw [ipNorm_sub_smul_sq α x y, hre, hnorm, hsq]
        ring
      have hxmy : x - α • y = 0 :=
        (ipNorm_eq_zero_iff (x - α • y)).mp (sq_eq_zero_iff.mp hdiff0)
      exact ⟨α, sub_eq_zero.mp hxmy⟩
  · rintro (rfl | ⟨α, rfl⟩)
    · simp
    · rw [ip_smul_left, norm_mul, ipNorm_smul]
      have hself : ‖ip 𝕜 y y‖ = ipNorm 𝕜 y * ipNorm 𝕜 y := by
        rw [ip_self_eq_ipNorm_sq (𝕜 := 𝕜) y, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (ipNorm_nonneg y), sq]
      rw [hself, mul_assoc]

/-- Symmetric form of the Cauchy–Schwarz equality criterion: `‖ip 𝕜 x y‖ = ipNorm 𝕜 x * ipNorm 𝕜 y`
if and only if `x = 0 ∨ ∃ α : 𝕜, y = α • x`. -/
theorem ip_cauchy_schwarz_eq_iff_collinear (x y : E) :
    ‖ip 𝕜 x y‖ = ipNorm 𝕜 x * ipNorm 𝕜 y ↔ x = 0 ∨ ∃ α : 𝕜, y = α • x := by
  have h := ip_cauchy_schwarz_eq_iff_collinear_right (𝕜 := 𝕜) y x
  have hnorm : ‖ip 𝕜 y x‖ = ‖ip 𝕜 x y‖ := by
    rw [ip_conj_symm y x, RCLike.norm_conj]
  rw [hnorm, mul_comm (ipNorm 𝕜 y)] at h
  exact h

/-- Exact linear-dependence characterization of equality in Cauchy–Schwarz:
`‖ip 𝕜 x y‖ = ipNorm 𝕜 x * ipNorm 𝕜 y ↔ ¬ LinearIndependent 𝕜 ![x, y]`. -/
theorem ip_cauchy_schwarz_eq_iff_not_linearIndependent (x y : E) :
    ‖ip 𝕜 x y‖ = ipNorm 𝕜 x * ipNorm 𝕜 y ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  rw [ip_cauchy_schwarz_eq_iff_collinear_right]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨α, rfl⟩) hli
    · exact hli.ne_zero (1 : Fin 2) rfl
    · have hsum : ∑ i : Fin 2, (![(1 : 𝕜), -α] i) • ![α • y, y] i = 0 := by
        simp [Fin.sum_univ_two]
      have h0 : (![(1 : 𝕜), -α] 0) = 0 := (Fintype.linearIndependent_iff.mp hli) _ hsum 0
      exact one_ne_zero h0
  · intro hnot
    by_contra hcol
    push Not at hcol
    rcases hcol with ⟨hy0, hno⟩
    refine hnot (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
    have hsum : g 0 • x + g 1 • y = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      by_contra hg0_ne
      have hx : x = (-g 1 / g 0) • y := by
        have h1 : g 0 • x = -(g 1 • y) := eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg (fun v : E ↦ (g 0)⁻¹ • v) h1
        simp only [smul_smul, inv_mul_cancel₀ hg0_ne, one_smul, smul_neg] at h2
        rw [h2, div_eq_mul_inv, neg_mul, neg_smul, mul_comm]
      exact hno (-g 1 / g 0) hx
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hy0
    fin_cases i
    · exact hg0
    · exact hg1

/-- Triangle inequality for `ipNorm 𝕜`, deduced from Cauchy–Schwarz. -/
theorem ipNorm_add_le (x y : E) : ipNorm 𝕜 (x + y) ≤ ipNorm 𝕜 x + ipNorm 𝕜 y := by
  have hsq : ipNorm 𝕜 (x + y) ^ 2 ≤ (ipNorm 𝕜 x + ipNorm 𝕜 y) ^ 2 := by
    calc
      ipNorm 𝕜 (x + y) ^ 2
          = ipNorm 𝕜 x ^ 2 + 2 * RCLike.re (ip 𝕜 x y) + ipNorm 𝕜 y ^ 2 := ipNorm_add_sq x y
      _ ≤ ipNorm 𝕜 x ^ 2 + 2 * ‖ip 𝕜 x y‖ + ipNorm 𝕜 y ^ 2 := by
            linarith [RCLike.re_le_norm (ip 𝕜 x y)]
      _ ≤ ipNorm 𝕜 x ^ 2 + 2 * (ipNorm 𝕜 x * ipNorm 𝕜 y) + ipNorm 𝕜 y ^ 2 := by
            linarith [ip_cauchy_schwarz (𝕜 := 𝕜) x y]
      _ = (ipNorm 𝕜 x + ipNorm 𝕜 y) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (ipNorm_nonneg _),
    Real.sqrt_sq (add_nonneg (ipNorm_nonneg x) (ipNorm_nonneg y))] at hsqrt

/-- Parallelogram law in a `FirstLinearInnerProduct` space. -/
theorem ip_parallelogram_law (x y : E) :
    ipNorm 𝕜 (x + y) ^ 2 + ipNorm 𝕜 (x - y) ^ 2 = 2 * (ipNorm 𝕜 x ^ 2 + ipNorm 𝕜 y ^ 2) := by
  rw [ipNorm_add_sq, ipNorm_sub_sq]
  ring

/-- Pythagorean theorem in a `FirstLinearInnerProduct` space: if `ip 𝕜 x y = 0`, then
`ipNorm 𝕜 (x + y) ^ 2 = ipNorm 𝕜 x ^ 2 + ipNorm 𝕜 y ^ 2`. -/
theorem ip_pythagorean {x y : E} (h : ip 𝕜 x y = 0) :
    ipNorm 𝕜 (x + y) ^ 2 = ipNorm 𝕜 x ^ 2 + ipNorm 𝕜 y ^ 2 := by
  rw [ipNorm_add_sq, h, map_zero, mul_zero, add_zero]

end BasicProperties

/-- Real iff form of the Pythagorean theorem in a `FirstLinearInnerProduct ℝ E` space. -/
theorem ip_pythagorean_real_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FirstLinearInnerProduct ℝ E] (x y : E) :
    ip ℝ x y = 0 ↔ ipNorm ℝ (x + y) ^ 2 = ipNorm ℝ x ^ 2 + ipNorm ℝ y ^ 2 := by
  rw [ipNorm_add_sq, RCLike.re_to_real]
  constructor <;> intro h <;> linarith

section Bridges

/-- Induced `NormedAddCommGroup E` constructed directly from `FirstLinearInnerProduct 𝕜 E`
with `‖x‖ = ipNorm 𝕜 x`. -/
@[instance_reducible]
noncomputable def FirstLinearInnerProduct.toNormedAddCommGroup (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] : NormedAddCommGroup E :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := ipNorm 𝕜
      map_zero' := ipNorm_zero
      add_le' := ipNorm_add_le
      neg' := ipNorm_neg
      eq_zero_of_map_eq_zero' := fun x hx ↦ (ipNorm_eq_zero_iff x).mp hx }

lemma FirstLinearInnerProduct.toNormedAddCommGroup_norm (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] (x : E) :
    @norm E (FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E).toNorm x = ipNorm 𝕜 x :=
  rfl

/-- The distance induced by `FirstLinearInnerProduct.toNormedAddCommGroup` is
`d(x, y) = ipNorm 𝕜 (x - y)`. -/
lemma FirstLinearInnerProduct.toNormedAddCommGroup_dist (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] (x y : E) :
    @dist E (FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E).toDist x y =
      ipNorm 𝕜 (x - y) :=
  @dist_eq_norm E (FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E).toSeminormedAddCommGroup x y

/-- Induced `NormedSpace 𝕜 E` on `(E, toNormedAddCommGroup 𝕜 E)`. -/
@[instance_reducible]
noncomputable def FirstLinearInnerProduct.toNormedSpace (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] :
    @NormedSpace 𝕜 E _
      (FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E).toSeminormedAddCommGroup :=
  let inst : NormedAddCommGroup E := FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E
  { norm_smul_le := fun α x ↦ by
      change ipNorm 𝕜 (α • x) ≤ ‖α‖ * ipNorm 𝕜 x
      exact le_of_eq (ipNorm_smul α x) }

/-- Induced Mathlib `InnerProductSpace 𝕜 E` from `FirstLinearInnerProduct 𝕜 E`, setting
`⟪x, y⟫_𝕜 := ip 𝕜 y x`. -/
@[instance_reducible]
noncomputable def FirstLinearInnerProduct.toInnerProductSpace (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] :
    @InnerProductSpace 𝕜 E _
      (FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E).toSeminormedAddCommGroup :=
  let instN : NormedAddCommGroup E := FirstLinearInnerProduct.toNormedAddCommGroup 𝕜 E
  let instS : NormedSpace 𝕜 E := FirstLinearInnerProduct.toNormedSpace 𝕜 E
  { inner := fun x y ↦ ip 𝕜 y x
    norm_sq_eq_re_inner := fun x ↦ by
      change ipNorm 𝕜 x ^ 2 = RCLike.re (ip 𝕜 x x)
      exact ipNorm_sq x
    conj_inner_symm := fun x y ↦ (ip_conj_symm y x).symm
    add_left := fun x y z ↦ ip_add_right z x y
    smul_left := fun x y α ↦ ip_smul_right α y x }

lemma FirstLinearInnerProduct.toInnerProductSpace_inner (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FirstLinearInnerProduct 𝕜 E] (x y : E) :
    @inner 𝕜 E (FirstLinearInnerProduct.toInnerProductSpace 𝕜 E).toInner x y = ip 𝕜 y x :=
  rfl

/-- Canonical `FirstLinearInnerProduct 𝕜 E` instance induced by a Mathlib `InnerProductSpace 𝕜 E`,
flipping arguments (`ip 𝕜 x y := ⟪y, x⟫_𝕜`). -/
noncomputable instance FirstLinearInnerProduct.ofInnerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : FirstLinearInnerProduct 𝕜 E where
  ip x y := ⟪y, x⟫_𝕜
  conj_symm x y := (inner_conj_symm y x).symm
  add_left x y z := inner_add_right z x y
  smul_left α x y := inner_smul_right y x α
  re_self_nonneg _ := inner_self_nonneg
  eq_zero_of_ip_self_eq_zero _ h := inner_self_eq_zero.mp h

@[simp]
lemma FirstLinearInnerProduct.ofInnerProductSpace_ip (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y : E) :
    ip 𝕜 x y = ⟪y, x⟫_𝕜 :=
  rfl

@[simp]
lemma FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x : E) :
    ipNorm 𝕜 x = ‖x‖ := by
  rw [ipNorm_def, ofInnerProductSpace_ip, ← norm_sq_eq_re_inner (𝕜 := 𝕜) x,
    Real.sqrt_sq (norm_nonneg x)]

end Bridges

end FirstLinearInnerProduct

/-! ## Concrete Examples of Inner Product Spaces (Section 10) -/

section ExamplesSec10

/-- In `EuclideanSpace ℂ (Fin N)`, `ip ℂ x y = ∑ k, x k * star (y k)`. -/
theorem euclideanSpaceComplex_ip_eq (N : ℕ) (x y : EuclideanSpace ℂ (Fin N)) :
    ip ℂ x y = ∑ k : Fin N, x k * star (y k) :=
  rfl

/-- In `EuclideanSpace ℂ (Fin N)`, `ipNorm ℂ x = √(∑ k, ‖x k‖ ^ 2)`. -/
theorem euclideanSpaceComplex_ipNorm_eq (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    ipNorm ℂ x = √(∑ k : Fin N, ‖x k‖ ^ 2) := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm, EuclideanSpace.norm_eq]

/-- `EuclideanSpace ℂ (Fin N)` has complex dimension `N`. -/
theorem euclideanSpaceComplex_finrank (N : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N :=
  finrank_euclideanSpace_fin

/-- In `EuclideanSpace ℝ (Fin n)`, `ip ℝ x y = ∑ i, x i * y i`. -/
theorem euclideanSpaceReal_ip_eq (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ip ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ip, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, mul_comm]

/-- In `EuclideanSpace ℝ (Fin n)`, `ipNorm ℝ x = √(∑ i, x i ^ 2)`. -/
theorem euclideanSpaceReal_ipNorm_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ipNorm ℝ x = √(∑ i : Fin n, x i ^ 2) := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Vector Cauchy–Schwarz inequality in `ℝ^n` (`main.tex` L2005). -/
theorem euclideanSpaceReal_cauchy_schwarz (n : ℕ) (x y : Fin n → ℝ) :
    |∑ i : Fin n, x i * y i| ≤ √(∑ i : Fin n, x i ^ 2) * √(∑ i : Fin n, y i ^ 2) := by
  have h := ip_cauchy_schwarz (𝕜 := ℝ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [euclideanSpaceReal_ip_eq, euclideanSpaceReal_ipNorm_eq, Real.norm_eq_abs] using h

/-- Pythagorean example in `ℝ^2` (`main.tex` L2064): perpendicular vectors `x, y` satisfy
`‖x + y‖^2 = x₀^2 + x₁^2 + y₀^2 + y₁^2 = ‖x‖^2 + ‖y‖^2`. -/
theorem euclideanSpaceFin2_pythagorean (x y : EuclideanSpace ℝ (Fin 2))
    (hperp : x 0 * y 0 + x 1 * y 1 = 0) :
    ipNorm ℝ (x + y) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 ∧
      ipNorm ℝ (x + y) ^ 2 = ipNorm ℝ x ^ 2 + ipNorm ℝ y ^ 2 := by
  have hip : ip ℝ x y = 0 := by
    rw [euclideanSpaceReal_ip_eq, Fin.sum_univ_two]
    exact hperp
  have hpyth : ipNorm ℝ (x + y) ^ 2 = ipNorm ℝ x ^ 2 + ipNorm ℝ y ^ 2 := ip_pythagorean hip
  have hx : ipNorm ℝ x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [euclideanSpaceReal_ipNorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two]
  have hy : ipNorm ℝ y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [euclideanSpaceReal_ipNorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two]
  refine ⟨?_, hpyth⟩
  rw [hpyth, hx, hy]
  ring

/-- In `lp (fun _ : ℕ ↦ ℂ) 2`, `ip ℂ x y = ∑' k, x k * star (y k)`. -/
theorem lp2Complex_ip_eq (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ip ℂ x y = ∑' k : ℕ, x k * star (y k) :=
  rfl

/-- In `lp (fun _ : ℕ ↦ ℂ) 2`, `ipNorm ℂ x = √(∑' k, ‖x k‖ ^ 2)`. -/
theorem lp2Complex_ipNorm_eq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ipNorm ℂ x = √(∑' k : ℕ, ‖x k‖ ^ 2) := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm,
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.sqrt_eq_rpow]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Real.rpow_two]

/-- `lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional over `ℂ`. -/
theorem lp2Complex_not_finiteDimensional :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  set n : ℕ := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  let v : Fin (n + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℂ)
  have hne : ∀ i : Fin (n + 1), v i ≠ 0 := fun i h0 ↦ by
    have h1 := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u (i : ℕ)) h0
    simp [v] at h1
  have horth : Pairwise fun i j : Fin (n + 1) ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [v, lp.inner_single_left, lp.single_apply, hval]
  have hli : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have hle : Fintype.card (Fin (n + 1)) ≤ n := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma continuousMapIcc_intervalIntegrable {a b : ℝ} (hab : a < b)
    (f g : C(Set.Icc a b, ℂ)) :
    IntervalIntegrable
      (fun x ↦ f (Set.projIcc a b hab.le x) * star (g (Set.projIcc a b hab.le x)))
      volume a b :=
  ((f.continuous.comp continuous_projIcc).mul
    ((g.continuous.comp continuous_projIcc).star)).intervalIntegrable a b

private lemma continuousMapIcc_re_mul_star {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℂ)) (x : ℝ) :
    RCLike.re (f (Set.projIcc a b hab.le x) * star (f (Set.projIcc a b hab.le x))) =
      ‖f (Set.projIcc a b hab.le x)‖ ^ 2 := by
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- First-linear inner product on `C(Set.Icc a b, ℂ)` for `a < b`, defined via
`∫ x in a..b, f (Set.projIcc a b hab.le x) * star (g (Set.projIcc a b hab.le x))`, matching
`∫ x in a..b, f x * star (g x)` on `[a, b]`. -/
@[instance_reducible]
noncomputable def continuousMapIccInnerProduct {a b : ℝ} (hab : a < b) :
    FirstLinearInnerProduct ℂ C(Set.Icc a b, ℂ) where
  ip f g := ∫ x in a..b, f (Set.projIcc a b hab.le x) * star (g (Set.projIcc a b hab.le x))
  conj_symm f g := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [mul_comm]
  add_left f₁ f₂ g := by
    rw [← intervalIntegral.integral_add
      (continuousMapIcc_intervalIntegrable hab f₁ g)
      (continuousMapIcc_intervalIntegrable hab f₂ g)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [add_mul]
  smul_left α f g := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [mul_assoc]
  re_self_nonneg f := by
    rw [← intervalIntegral.intervalIntegral_re (continuousMapIcc_intervalIntegrable hab f f)]
    refine intervalIntegral.integral_nonneg hab.le fun x _ ↦ ?_
    rw [continuousMapIcc_re_mul_star hab f x]
    exact sq_nonneg _
  eq_zero_of_ip_self_eq_zero f hf := by
    have hnorm : ∫ x in a..b, ‖f (Set.projIcc a b hab.le x)‖ ^ 2 = 0 := by
      have h0 : RCLike.re (∫ x in a..b,
          f (Set.projIcc a b hab.le x) * star (f (Set.projIcc a b hab.le x))) = 0 := by
        rw [hf, map_zero]
      rw [← intervalIntegral.intervalIntegral_re (continuousMapIcc_intervalIntegrable hab f f)]
        at h0
      rw [← h0]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      exact (continuousMapIcc_re_mul_star hab f x).symm
    ext y
    by_contra hfy
    have hcont : ContinuousOn (fun x ↦ ‖f (Set.projIcc a b hab.le x)‖ ^ 2) (Set.Icc a b) :=
      ((f.continuous.comp continuous_projIcc).norm.pow 2).continuousOn
    have hlt : ∃ c ∈ Set.Icc a b, 0 < ‖f (Set.projIcc a b hab.le c)‖ ^ 2 := by
      refine ⟨y.1, y.2, ?_⟩
      rw [Set.projIcc_of_mem hab.le y.2]
      exact sq_pos_of_pos (norm_pos_iff.mpr hfy)
    have hpos : 0 < ∫ x in a..b, ‖f (Set.projIcc a b hab.le x)‖ ^ 2 :=
      intervalIntegral.integral_pos hab hcont (fun _ _ ↦ sq_nonneg _) hlt
    linarith

/-- Registered `FirstLinearInnerProduct ℂ C(Set.Icc a b, ℂ)` instance given `[Fact (a < b)]`. -/
noncomputable instance instFirstLinearInnerProductContinuousMapIcc {a b : ℝ} [Fact (a < b)] :
    FirstLinearInnerProduct ℂ C(Set.Icc a b, ℂ) :=
  continuousMapIccInnerProduct Fact.out

/-- Formula for the `FirstLinearInnerProduct` on `C(Set.Icc a b, ℂ)` using `Set.projIcc`. -/
theorem continuousMapIcc_ip_eq_projIcc {a b : ℝ} [h : Fact (a < b)] (f g : C(Set.Icc a b, ℂ)) :
    ip ℂ f g =
      ∫ x in a..b, f (Set.projIcc a b h.out.le x) * star (g (Set.projIcc a b h.out.le x)) :=
  rfl

/-- Formula for the `FirstLinearInnerProduct` on `C(Set.Icc a b, ℂ)` as an integral over
`x ∈ [a, b]`. -/
theorem continuousMapIcc_ip_eq_ite {a b : ℝ} [h : Fact (a < b)] (f g : C(Set.Icc a b, ℂ)) :
    ip ℂ f g =
      ∫ x in a..b, if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ * star (g ⟨x, hx⟩) else 0 := by
  rw [continuousMapIcc_ip_eq_projIcc]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hx' : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le h.out.le] using hx
  rw [Set.projIcc_of_mem h.out.le hx']
  split_ifs
  rfl

/-- Induced norm on `C(Set.Icc a b, ℂ)`: `ipNorm ℂ f = √(∫ x in a..b, ‖f ...‖ ^ 2)`. -/
theorem continuousMapIcc_ipNorm_eq {a b : ℝ} [h : Fact (a < b)] (f : C(Set.Icc a b, ℂ)) :
    ipNorm ℂ f = √(∫ x in a..b, ‖f (Set.projIcc a b h.out.le x)‖ ^ 2) := by
  rw [ipNorm_def, continuousMapIcc_ip_eq_projIcc]
  congr 1
  rw [← intervalIntegral.intervalIntegral_re (continuousMapIcc_intervalIntegrable h.out f f)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact continuousMapIcc_re_mul_star h.out f x

/-- For `a < b`, the space `C(Set.Icc a b, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem continuousMapIcc_not_finiteDimensional {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℂ C(Set.Icc a b, ℂ) := by
  intro hfin
  set n : ℕ := Module.finrank ℂ C(Set.Icc a b, ℂ)
  let r : ℝ := (b - a) / (2 * ((n : ℝ) + 1))
  have hr : 0 < r := by
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    exact div_pos (sub_pos.mpr hab) hpos
  let c : Fin (n + 1) → ℝ := fun k ↦ a + (2 * (k : ℝ) + 1) * r
  have hc : ∀ k : Fin (n + 1), c k ∈ Set.Icc a b := by
    intro k
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast k.isLt
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    refine ⟨by dsimp [c]; nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)], ?_⟩
    have hmul : (2 * (k : ℝ) + 1) * r ≤ b - a := by
      have h2r : 2 * ((n : ℝ) + 1) * r = b - a := by
        dsimp [r]
        field_simp
      calc (2 * (k : ℝ) + 1) * r ≤ 2 * ((n : ℝ) + 1) * r := by nlinarith
        _ = b - a := h2r
    dsimp [c]
    linarith
  let f : Fin (n + 1) → C(Set.Icc a b, ℂ) := fun k ↦
    ⟨fun x ↦ ((max (0 : ℝ) (1 - |(x : ℝ) - c k| / r) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (continuous_const.max
          (continuous_const.sub (((continuous_subtype_val.sub continuous_const).abs).div_const r)))⟩
  have hf_eval : ∀ k j : Fin (n + 1),
      f k ⟨c j, hc j⟩ = if k = j then (1 : ℂ) else 0 := by
    intro k j
    by_cases hkj : k = j
    · subst hkj
      simp [f]
    · have hne : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hkj
      have hdiff : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hdist : r ≤ |c j - c k| := by
        have heq : c j - c k = 2 * ((j : ℝ) - (k : ℝ)) * r := by
          dsimp [c]; ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr]
        nlinarith
      have hdiv : 1 ≤ |c j - c k| / r := (one_le_div hr).mpr hdist
      have hmax : max (0 : ℝ) (1 - |c j - c k| / r) = 0 := max_eq_left (by linarith)
      simp [f, hkj, hmax]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have heval := congrArg (fun u : C(Set.Icc a b, ℂ) ↦ u ⟨c j, hc j⟩) hg
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.coe_zero, Pi.zero_apply] at heval
    simpa [hf_eval] using heval
  have hle : Fintype.card (Fin (n + 1)) ≤ n := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Non-vacuity witness for `FirstLinearInnerProduct ℂ C(Set.Icc (0 : ℝ) 1, ℂ)` on the
non-degenerate interval `[0, 1]`, evaluating `ip ℂ 1 1 = 1` and `ipNorm ℂ 1 = 1`. -/
theorem continuousMapIcc_nonvacuity :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ip ℂ (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) 1 = 1 ∧
      ipNorm ℂ (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) = 1 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hip : ip ℂ (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) 1 = 1 := by
    rw [continuousMapIcc_ip_eq_projIcc]
    simp
  refine ⟨hip, ?_⟩
  rw [ipNorm_def, hip]
  simp

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, `ip ℝ u v = ∑' i, u i * v i`. -/
theorem lp2Real_ip_eq (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ip ℝ u v = ∑' i : ℕ, u i * v i := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ip, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [Real.inner_apply, mul_comm]

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, `ipNorm ℝ u = √(∑' i, u i ^ 2)`. -/
theorem lp2Real_ipNorm_eq (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ipNorm ℝ u = √(∑' i : ℕ, u i ^ 2) := by
  rw [FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm, ← dist_zero_right u,
    lp2_real_dist_eq]
  simp

/-- In `L^2[a, b]`, `ip ℂ f g = ∫ x in Set.Icc a b, f x * star (g x)`. -/
theorem l2Icc_ip_eq (a b : ℝ)
    (f g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc a b))) :
    ip ℂ f g = ∫ x in Set.Icc a b, f x * star (g x) :=
  rfl

/-- For `a ≤ b`, the `L^2[a, b]` inner product equals the interval integral
`∫ x in a..b, f x * star (g x)`. -/
theorem l2Icc_ip_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (f g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc a b))) :
    ip ℂ f g = ∫ x in a..b, f x * star (g x) := by
  rw [l2Icc_ip_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

/-- In `L^2[a, b]`, `ipNorm ℂ f` coincides with Mathlib's `‖f‖`. -/
theorem l2Icc_ipNorm_eq_norm (a b : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc a b))) :
    ipNorm ℂ f = ‖f‖ :=
  FirstLinearInnerProduct.ofInnerProductSpace_ipNorm_eq_norm ℂ f

/-- For `a ≤ b`, the `L^2[a, b]` norm equals `√(∫ x in a..b, ‖f x‖ ^ 2)`. -/
theorem l2Icc_ipNorm_eq {a b : ℝ} (hab : a ≤ b)
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc a b))) :
    ipNorm ℂ f = √(∫ x in a..b, ‖f x‖ ^ 2) := by
  have hsq : ipNorm ℂ f ^ 2 = ∫ x in a..b, ‖f x‖ ^ 2 := by
    rw [ipNorm_sq, l2Icc_ip_eq_intervalIntegral hab f f]
    have hint : Integrable (fun x ↦ f x * star (f x))
        (MeasureTheory.volume.restrict (Set.Icc a b)) :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f
    have hint_iv : IntervalIntegrable (fun x ↦ f x * star (f x)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hint
    rw [← intervalIntegral.intervalIntegral_re hint_iv]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← Real.sqrt_sq (ipNorm_nonneg f), hsq]

end ExamplesSec10

/-! ## Source Erratum Counterexample (`main.tex` L1992) -/

section Errata

/-- Counterexample in `EuclideanSpace ℂ (Fin 1)` to the intermediate expansion
`‖x - λ y‖^2 = ‖x‖^2 - 2 Re(λ ⟨x, y⟩) + |λ|^2 ‖y‖^2` printed in `arXiv:2510.24997`
(`main.tex` L1992): taking `x = !₂[Complex.I]`, `y = !₂[1]`, and `λ = Complex.I` yields `0` on
the left-hand side and `4` on the printed right-hand side. See `ipNorm_sub_smul_sq` for the
repaired identity with `star λ`. -/
theorem cauchy_schwarz_printed_expansion_counterexample :
    let x : EuclideanSpace ℂ (Fin 1) := !₂[Complex.I]
    let y : EuclideanSpace ℂ (Fin 1) := !₂[1]
    let lam : ℂ := Complex.I
    ipNorm ℂ (x - lam • y) ^ 2 = 0 ∧
      ipNorm ℂ x ^ 2 - 2 * RCLike.re (lam * ip ℂ x y) + ‖lam‖ ^ 2 * ipNorm ℂ y ^ 2 = 4 ∧
      ipNorm ℂ (x - lam • y) ^ 2 ≠
        ipNorm ℂ x ^ 2 - 2 * RCLike.re (lam * ip ℂ x y) + ‖lam‖ ^ 2 * ipNorm ℂ y ^ 2 := by
  intro x y lam
  have hxy : x - lam • y = 0 := by
    ext i
    fin_cases i
    simp [x, y, lam]
  have hx : ipNorm ℂ x ^ 2 = 1 := by
    rw [euclideanSpaceComplex_ipNorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [x]
  have hy : ipNorm ℂ y ^ 2 = 1 := by
    rw [euclideanSpaceComplex_ipNorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [y]
  have hip : ip ℂ x y = Complex.I := by
    rw [euclideanSpaceComplex_ip_eq]
    simp [x, y]
  have hlam : ‖lam‖ ^ 2 = 1 := by
    simp [lam]
  have hL : ipNorm ℂ (x - lam • y) ^ 2 = 0 := by
    rw [hxy, ipNorm_zero]
    norm_num
  have hR : ipNorm ℂ x ^ 2 - 2 * RCLike.re (lam * ip ℂ x y) + ‖lam‖ ^ 2 * ipNorm ℂ y ^ 2 = 4 := by
    rw [hx, hy, hlam, hip]
    change 1 - 2 * (Complex.I * Complex.I).re + 1 * 1 = 4
    norm_num
  refine ⟨hL, hR, ?_⟩
  linarith

end Errata

end Papers.arxiv_2510_24997
