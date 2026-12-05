module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_14916.DiscreteMeasures

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multi-Index Sets, Polynomial Chebyshev Systems, Tensor Quadrature, and DG Mass Matrices

Formalizes the mathematical examples and auxiliary theorems accompanying the stability theory and
applications of `arXiv:2510.14916`, proved under standard Lean axioms:

* Hyperbolic-cross, $\ell^p$-ball, and total-degree multi-index sets, their combinatorial
  cardinalities, and cut-cell discontinuous Galerkin (DG) degree and moment counts.
* Univariate polynomial Chebyshev systems on arbitrary distinct node sets, and Lebesgue-a.e.
  (hence density-a.e.) multivariate polynomial Chebyshev systems for linearly independent
  multivariate polynomial families.
* Tensorized Gaussian quadrature rules (Gauss–Hermite on $\mathbb{R}^d$ and Gauss–Legendre on
  $[-1, 1]^d$) of total-degree exactness $k$ with $Q = \lceil (k + 1) / 2 \rceil^d$ nodes,
  together with the regimes $Q < N$ ($k = 2$, $1 \le d < 4$) and $Q / N \to d! / 2^d > 1$
  ($d \ge 4$, large $k$).
* Positive definiteness of quadrature-assembled DG mass matrices under positive weights and
  full-column-rank Vandermonde evaluation matrices.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section 4.1 (`contents.tex:339`): `vandermonde_monomial_submatrix_det_ne_zero`,
    `vandermonde_poly_submatrix_det_ne_zero`, `exists_mvPolynomial_vandermonde_det_ne_zero`,
    `ae_vandermonde_det_ne_zero_of_linearIndependent_mvPolynomial`,
    `ae_pi_vandermonde_det_ne_zero_of_ac_volume`.
  - Section 5.2 (`contents.tex:416-439`, Table 2): `hyperbolicCrossIndices`, `lpBallIndices`,
    `totalDegreeIndices`, `totalDegreeFinset`, `card_totalDegreeIndices_eq_choose`,
    `table2_hyperbolicCross_d2_r20_card`, `lpOneThirdFinset2D`, `table2_lpOneThird_d2_r25_card`,
    `table2_totalDegree_d2_r10_card`, `hyperbolicCrossFinset3D`,
    `table2_hyperbolicCross_d3_r11_card`.
  - Section 5.4 (`contents.tex:535-549`): `dgReferenceDegree`, `dgPrunedCount`,
    `dgReferenceDegree_seven`, `dgPrunedCount_seven`, `dgMassMatrix`, `dgMassMatrix_posDef`.
* `supp_content.tex`:
  - Section `\label{sec:gq-highd}` (`supp_content.tex:11-19`): `gaussQuadPointsPerAxis`,
    `tensorGaussHermite_exact_of_totalDegree_le`, `tensorGaussLegendreEval`,
    `tensorGaussLegendre_exact_of_totalDegree_le`, `tensorGaussQuad_lt_totalDegree_of_k_two`,
    `tensorGaussQuad_gt_totalDegree_of_k_two_ge_four`,
    `tendsto_tensorGaussQuad_div_totalDegree`, `exists_tensorGaussQuad_gt_totalDegree`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Nat Polynomial Topology

namespace Papers.arxiv_2510_14916

/-! ### 1. Multi-index sets and cut-cell DG degree/moment counts -/

section MultiIndexSets

/-- Hyperbolic-cross multi-index set
$A_{\mathrm{HC}, r} = \{\alpha \in \mathbb{N}_0^d \mid \|\log(\alpha + 1)\|_1 \le \log(r + 1)\}$.
-/
def hyperbolicCrossIndices (d : ℕ) (r : ℝ) : Set (Fin d → ℕ) :=
  {α | (∑ j : Fin d, Real.log ((α j : ℝ) + 1)) ≤ Real.log (r + 1)}
/-- Definitional unfolding of `hyperbolicCrossIndices`. -/
theorem hyperbolicCrossIndices_def (d : ℕ) (r : ℝ) :
    hyperbolicCrossIndices d r =
      {α | (∑ j : Fin d, Real.log ((α j : ℝ) + 1)) ≤ Real.log (r + 1)} := by rfl
@[simp, grind =] theorem mem_hyperbolicCrossIndices {d : ℕ} {r : ℝ} {α : Fin d → ℕ} :
    α ∈ hyperbolicCrossIndices d r ↔
      (∑ j : Fin d, Real.log ((α j : ℝ) + 1)) ≤ Real.log (r + 1) := by rfl

/-- Product characterization of $A_{\mathrm{HC}, r}$ for $r \ge 0$:
$\alpha \in A_{\mathrm{HC}, r} \iff \prod_{j=1}^d (\alpha_j + 1) \le r + 1$. -/
theorem hyperbolicCrossIndices_mem_iff_prod {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (α : Fin d → ℕ) :
    α ∈ hyperbolicCrossIndices d r ↔ (∏ j : Fin d, ((α j : ℝ) + 1)) ≤ r + 1 := by
  have hpos : ∀ j : Fin d, (0 : ℝ) < (α j : ℝ) + 1 := fun j ↦ by positivity
  rw [mem_hyperbolicCrossIndices, ← Real.log_prod fun j _ ↦ (hpos j).ne',
    Real.log_le_log_iff (Finset.prod_pos fun j _ ↦ hpos j) (by linarith)]

/-- $\ell^p$-ball (or quasi-norm ball for $0 < p < 1$) multi-index set
$A_{p, r} = \{\alpha \in \mathbb{N}_0^d \mid \|\alpha\|_p \le r\}$. -/
def lpBallIndices (d : ℕ) (p r : ℝ) : Set (Fin d → ℕ) :=
  {α | (∑ j : Fin d, (α j : ℝ) ^ p) ^ (1 / p) ≤ r}
/-- Definitional unfolding of `lpBallIndices`. -/
theorem lpBallIndices_def (d : ℕ) (p r : ℝ) :
    lpBallIndices d p r = {α | (∑ j : Fin d, (α j : ℝ) ^ p) ^ (1 / p) ≤ r} := by rfl
@[simp, grind =] theorem mem_lpBallIndices {d : ℕ} {p r : ℝ} {α : Fin d → ℕ} :
    α ∈ lpBallIndices d p r ↔ (∑ j : Fin d, (α j : ℝ) ^ p) ^ (1 / p) ≤ r := by rfl

/-- Total-degree multi-index set $A_{\mathrm{TD}, r} = A_{1, r}$. -/
def totalDegreeIndices (d : ℕ) (r : ℝ) : Set (Fin d → ℕ) :=
  lpBallIndices d 1 r
/-- Definitional unfolding of `totalDegreeIndices`. -/
theorem totalDegreeIndices_def (d : ℕ) (r : ℝ) :
    totalDegreeIndices d r = lpBallIndices d 1 r := by rfl
@[simp, grind =] theorem mem_totalDegreeIndices {d : ℕ} {r : ℝ} {α : Fin d → ℕ} :
    α ∈ totalDegreeIndices d r ↔ (∑ j : Fin d, (α j : ℝ)) ≤ r := by
  simp [totalDegreeIndices_def, lpBallIndices_def]

/-- Finite total-degree multi-index set $\{\alpha \in \mathbb{N}_0^d \mid \sum_j \alpha_j \le k\}$
packaged as a `Finset`. -/
def totalDegreeFinset (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun α ↦ ∑ j : Fin d, α j ≤ k
/-- Definitional unfolding of `totalDegreeFinset`. -/
theorem totalDegreeFinset_def (d k : ℕ) :
    totalDegreeFinset d k =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        fun α ↦ ∑ j : Fin d, α j ≤ k := by rfl
@[simp, grind =] theorem mem_totalDegreeFinset {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ totalDegreeFinset d k ↔ ∑ j : Fin d, α j ≤ k := by
  rw [totalDegreeFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hle : α j ≤ ∑ i : Fin d, α i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [Finset.mem_range]; omega

/-- For $r \ge 0$, $A_{\mathrm{TD}, r}$ coincides with `totalDegreeFinset d ⌊r⌋₊`. -/
theorem totalDegreeIndices_eq_filter_nat (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    totalDegreeIndices d r = (totalDegreeFinset d ⌊r⌋₊ : Set (Fin d → ℕ)) := by
  ext α
  rw [mem_totalDegreeIndices, Finset.mem_coe, mem_totalDegreeFinset]
  have hcast : (∑ j : Fin d, (α j : ℝ)) = ((∑ j : Fin d, α j : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, Nat.le_floor_iff hr]

/-- Integer-radius specialization of `totalDegreeIndices_eq_filter_nat`. -/
theorem totalDegreeIndices_natCast (d k : ℕ) :
    totalDegreeIndices d (k : ℝ) = (totalDegreeFinset d k : Set (Fin d → ℕ)) := by
  simpa using totalDegreeIndices_eq_filter_nat d (Nat.cast_nonneg k)

/-- Exact stars-and-bars cardinality $|A_{\mathrm{TD}, k}| = \binom{k + d}{d}$. -/
theorem card_totalDegreeIndices_eq_choose (d k : ℕ) :
    (totalDegreeFinset d k).card = (k + d).choose d := by
  induction d generalizing k with
  | zero =>
    have huniq : totalDegreeFinset 0 k = {Fin.elim0} := by
      ext α; simp [Subsingleton.elim α Fin.elim0]
    simp [huniq]
  | succ d ih =>
    have hpart : totalDegreeFinset (d + 1) k =
        (Finset.range (k + 1)).biUnion fun m ↦
          (totalDegreeFinset d (k - m)).image (Fin.cons (α := fun _ ↦ ℕ) m) := by
      ext α
      simp only [mem_totalDegreeFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hα
        have hsum : α 0 + ∑ j : Fin d, α j.succ ≤ k := by simpa [Fin.sum_univ_succ] using hα
        refine ⟨α 0, by omega, Fin.tail α, ?_, Fin.cons_self_tail α⟩
        change ∑ j : Fin d, α j.succ ≤ k - α 0; omega
      · rintro ⟨m, hm, β, hβ, rfl⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    rw [hpart, Finset.card_biUnion]
    · have hcard : (∑ m ∈ Finset.range (k + 1),
          ((totalDegreeFinset d (k - m)).image (Fin.cons (α := fun _ ↦ ℕ) m)).card) =
          ∑ m ∈ Finset.range (k + 1), (k - m + d).choose d :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.card_image_of_injective _ (fun β₁ β₂ h ↦ by
            ext j; simpa using congrFun h j.succ), ih]
      rw [hcard]
      have hrev : (∑ m ∈ Finset.range (k + 1), (k - m + d).choose d) =
          ∑ j ∈ Finset.range (k + 1), (j + d).choose d := by
        rw [← Finset.sum_range_reflect (fun j ↦ (j + d).choose d) (k + 1)]
        exact Finset.sum_congr rfl fun m _ ↦ by simp
      rw [hrev]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose k d
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro α h₁ h₂
      obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨β₂, _, h₂'⟩ := Finset.mem_image.mp h₂
      exact hne (by simpa using (congrFun h₂' 0).symm)

/-- Table 2 cardinality for example $X_3$ ($d = 2$, $A_{\mathrm{TD}, 10}$): $66$ nodes. -/
theorem table2_totalDegree_d2_r10_card : (totalDegreeFinset 2 10).card = 66 := by
  rw [card_totalDegreeIndices_eq_choose]; decide

/-- Finite 2D hyperbolic-cross set $A_{\mathrm{HC}, r}$ (`contents.tex:417`). -/
def hyperbolicCrossFinset2D (r : ℕ) : Finset (Fin 2 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (r + 1)).filter
    fun α ↦ (α 0 + 1) * (α 1 + 1) ≤ r + 1
/-- Definitional unfolding of `hyperbolicCrossFinset2D`. -/
theorem hyperbolicCrossFinset2D_def (r : ℕ) :
    hyperbolicCrossFinset2D r = (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (r + 1)).filter
      fun α ↦ (α 0 + 1) * (α 1 + 1) ≤ r + 1 := by rfl
@[simp, grind =] theorem mem_hyperbolicCrossFinset2D {r : ℕ} {α : Fin 2 → ℕ} :
    α ∈ hyperbolicCrossFinset2D r ↔ (α 0 + 1) * (α 1 + 1) ≤ r + 1 := by
  rw [hyperbolicCrossFinset2D_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  fin_cases j <;> dsimp <;> nlinarith
/-- Cardinality $\sum_{a=0}^r \lfloor (r + 1) / (a + 1) \rfloor$ of `hyperbolicCrossFinset2D r`. -/
theorem card_hyperbolicCrossFinset2D (r : ℕ) :
    (hyperbolicCrossFinset2D r).card = ∑ a ∈ Finset.range (r + 1), (r + 1) / (a + 1) := by
  have hdiv (a b : ℕ) : b < (r + 1) / (a + 1) ↔ (a + 1) * (b + 1) ≤ r + 1 := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
  rw [show hyperbolicCrossFinset2D r = ((Finset.range (r + 1)).sigma fun a ↦
        Finset.range ((r + 1) / (a + 1))).image fun p ↦ ![p.1, p.2] by
      ext α; simp only [mem_hyperbolicCrossFinset2D, Finset.mem_image, Finset.mem_sigma,
        Finset.mem_range, hdiv]
      exact ⟨fun h ↦ ⟨⟨α 0, α 1⟩, ⟨by nlinarith, h⟩, by ext i; fin_cases i <;> rfl⟩,
        fun ⟨⟨a, b⟩, ⟨_, h⟩, e⟩ ↦ e ▸ h⟩,
    Finset.card_image_of_injective _ fun p q h ↦
      Sigma.ext (congrFun h 0) (heq_of_eq (congrFun h 1))]; simp
/-- Table 2 cardinality for $X_1$ ($d = 2$, $A_{\mathrm{HC}, 20}$, `contents.tex:430`): $70$. -/
theorem table2_hyperbolicCross_d2_r20_card : (hyperbolicCrossFinset2D 20).card = 70 := by
  rw [card_hyperbolicCrossFinset2D]; decide
/-- Section 5.3 cardinality for $d = 2$, $A_{\mathrm{HC}, 30}$ (`contents.tex:473-475`): $113$. -/
theorem hyperbolicCross_d2_r30_card : (hyperbolicCrossFinset2D 30).card = 113 := by
  rw [card_hyperbolicCrossFinset2D]; decide

/-- Set equality identifying `hyperbolicCrossIndices 2 (r : ℝ)` with `hyperbolicCrossFinset2D r`. -/
theorem hyperbolicCrossIndices_two_eq (r : ℕ) :
    hyperbolicCrossIndices 2 (r : ℝ) = (hyperbolicCrossFinset2D r : Set (Fin 2 → ℕ)) := by
  ext α
  rw [hyperbolicCrossIndices_mem_iff_prod (Nat.cast_nonneg r), Fin.prod_univ_two,
    Finset.mem_coe, mem_hyperbolicCrossFinset2D]
  exact_mod_cast Iff.rfl

/-- Finite 2D $\ell^{1/3}$-ball set $A_{1/3, r}$ (`contents.tex:418, 431`):
$a^{1/3} + b^{1/3} \le r^{1/3} \iff a + b \le r \land 27 r a b \le (r - a - b)^3$. -/
def lpOneThirdFinset2D (r : ℕ) : Finset (Fin 2 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (r + 1)).filter
    fun α ↦ α 0 + α 1 ≤ r ∧ 27 * r * α 0 * α 1 ≤ (r - α 0 - α 1) ^ 3

/-- Definitional unfolding of `lpOneThirdFinset2D`. -/
theorem lpOneThirdFinset2D_def (r : ℕ) :
    lpOneThirdFinset2D r =
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (r + 1)).filter
        fun α ↦ α 0 + α 1 ≤ r ∧ 27 * r * α 0 * α 1 ≤ (r - α 0 - α 1) ^ 3 := by rfl

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Exact arithmetic characterization of membership in `lpOneThirdFinset2D r`. -/
@[simp, grind =]
theorem mem_lpOneThirdFinset2D {r : ℕ} {α : Fin 2 → ℕ} :
    α ∈ lpOneThirdFinset2D r ↔ α ∈ lpBallIndices 2 (1 / 3 : ℝ) (r : ℝ) := by
  have hmem : α ∈ lpOneThirdFinset2D r ↔
      α 0 + α 1 ≤ r ∧ 27 * r * α 0 * α 1 ≤ (r - α 0 - α 1) ^ 3 := by
    rw [lpOneThirdFinset2D_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
    fin_cases j <;> dsimp <;> omega
  rw [hmem, mem_lpBallIndices, Fin.sum_univ_two, show (1 : ℝ) / (1 / 3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.le_zero, Nat.add_eq_zero_iff, mul_zero, zero_mul, Nat.zero_sub, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl, and_true, Nat.cast_zero]
    constructor
    · rintro ⟨h0, h1⟩; simp [h0, h1]
    · intro hle
      have h0 : 0 ≤ (α 0 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h1 : 0 ≤ (α 1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hsum_le : (α 0 : ℝ) ^ (1 / 3 : ℝ) + (α 1 : ℝ) ^ (1 / 3 : ℝ) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact (pow_pos hgt 3).not_ge hle
      have hx0 : (α 0 : ℝ) ^ (1 / 3 : ℝ) = 0 := by linarith
      have hx1 : (α 1 : ℝ) ^ (1 / 3 : ℝ) = 0 := by linarith
      have ha0 : (α 0 : ℝ) = 0 := by
        rw [← rpow_one_third_cube (Nat.cast_nonneg (α 0)), hx0]; norm_num
      have ha1 : (α 1 : ℝ) = 0 := by
        rw [← rpow_one_third_cube (Nat.cast_nonneg (α 1)), hx1]; norm_num
      exact ⟨by exact_mod_cast ha0, by exact_mod_cast ha1⟩
  · set x : ℝ := (α 0 : ℝ) ^ (1 / 3 : ℝ)
    set y : ℝ := (α 1 : ℝ) ^ (1 / 3 : ℝ)
    set c : ℝ := (r : ℝ) ^ (1 / 3 : ℝ)
    have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc0 : 0 < c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hrpos) _
    have hx3 : x ^ 3 = (α 0 : ℝ) := rpow_one_third_cube (Nat.cast_nonneg _)
    have hy3 : y ^ 3 = (α 1 : ℝ) := rpow_one_third_cube (Nat.cast_nonneg _)
    have hc3 : c ^ 3 = (r : ℝ) := rpow_one_third_cube (Nat.cast_nonneg _)
    have hfac : c ^ 3 - x ^ 3 - y ^ 3 - 3 * c * x * y =
        (c - x - y) * ((x - y) ^ 2 + x * y + c ^ 2 + c * x + c * y) := by ring
    have hq_pos : 0 < (x - y) ^ 2 + x * y + c ^ 2 + c * x + c * y := by positivity
    have hpow_equiv : (x + y) ^ 3 ≤ (r : ℝ) ↔ x + y ≤ c := by
      rw [← hc3]
      exact ⟨fun h ↦ le_of_pow_le_pow_left₀ (by decide) hc0.le h,
        fun h ↦ pow_le_pow_left₀ (add_nonneg hx0 hy0) h 3⟩
    rw [hpow_equiv]
    constructor
    · rintro ⟨hadd, hcub⟩
      have hreal_sub : (0 : ℝ) ≤ (r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ) := by
        have h1 : (α 0 : ℝ) + (α 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hadd
        linarith
      have hreal_cub : (3 * c * x * y) ^ 3 ≤ ((r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ)) ^ 3 := by
        have h1 : (27 * r * α 0 * α 1 : ℝ) ≤ ((r - α 0 - α 1 : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast hcub
        have hcast : ((r - α 0 - α 1 : ℕ) : ℝ) = (r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        calc (3 * c * x * y) ^ 3 = 27 * c ^ 3 * x ^ 3 * y ^ 3 := by ring
          _ = 27 * (r : ℝ) * (α 0 : ℝ) * (α 1 : ℝ) := by rw [hc3, hx3, hy3]
          _ ≤ ((r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ)) ^ 3 := by rwa [← hcast]
      have hlin : 3 * c * x * y ≤ (r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ) :=
        le_of_pow_le_pow_left₀ (by decide) hreal_sub hreal_cub
      have hprod : 0 ≤ (c - x - y) * ((x - y) ^ 2 + x * y + c ^ 2 + c * x + c * y) := by
        rw [← hfac, hc3, hx3, hy3]; linarith
      have hsub : 0 ≤ c - x - y := nonneg_of_mul_nonneg_left hprod hq_pos
      linarith
    · intro hxy
      have hprod : 0 ≤ (c - x - y) * ((x - y) ^ 2 + x * y + c ^ 2 + c * x + c * y) :=
        mul_nonneg (by linarith) hq_pos.le
      rw [← hfac, hc3, hx3, hy3] at hprod
      have hreal_add : (α 0 : ℝ) + (α 1 : ℝ) ≤ (r : ℝ) := by
        have h1 : 0 ≤ 3 * c * x * y := by positivity
        linarith
      have hadd : α 0 + α 1 ≤ r := by exact_mod_cast hreal_add
      refine ⟨hadd, ?_⟩
      have hcub_real : (3 * c * x * y) ^ 3 ≤ ((r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hcast : ((r - α 0 - α 1 : ℕ) : ℝ) = (r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hnat_real : (27 * (r : ℝ) * (α 0 : ℝ) * (α 1 : ℝ)) ≤
          ((r - α 0 - α 1 : ℕ) : ℝ) ^ 3 := by
        calc 27 * (r : ℝ) * (α 0 : ℝ) * (α 1 : ℝ)
            = (3 * c * x * y) ^ 3 := by rw [← hc3, ← hx3, ← hy3]; ring
          _ ≤ ((r : ℝ) - (α 0 : ℝ) - (α 1 : ℝ)) ^ 3 := hcub_real
          _ = ((r - α 0 - α 1 : ℕ) : ℝ) ^ 3 := by rw [hcast]
      exact_mod_cast hnat_real

/-- Set equality identifying `lpBallIndices 2 (1 / 3 : ℝ) (r : ℝ)` with `lpOneThirdFinset2D r`. -/
theorem lpBallIndices_oneThird_two_eq (r : ℕ) :
    lpBallIndices 2 (1 / 3 : ℝ) (r : ℝ) = (lpOneThirdFinset2D r : Set (Fin 2 → ℕ)) := by
  ext α; exact mem_lpOneThirdFinset2D.symm

/-- Exact cardinality formula for `lpOneThirdFinset2D r`. -/
theorem card_lpOneThirdFinset2D (r : ℕ) :
    (lpOneThirdFinset2D r).card =
      ∑ a ∈ Finset.range (r + 1),
        ((Finset.range (r + 1 - a)).filter fun b ↦ 27 * r * a * b ≤ (r - a - b) ^ 3).card := by
  have heq : lpOneThirdFinset2D r =
      ((Finset.range (r + 1)).sigma fun a ↦
        (Finset.range (r + 1 - a)).filter fun b ↦ 27 * r * a * b ≤ (r - a - b) ^ 3).image
        fun p ↦ ![p.1, p.2] := by
    ext α
    simp only [lpOneThirdFinset2D_def, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨_, hadd, hcub⟩
      refine ⟨⟨α 0, α 1⟩, ?_, by ext i; fin_cases i <;> rfl⟩
      dsimp; exact ⟨by omega, by omega, hcub⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hcub⟩, rfl⟩
      dsimp at ha hb hcub
      refine ⟨fun j ↦ ?_, by dsimp; omega, by simpa using hcub⟩
      fin_cases j <;> dsimp <;> omega
  rw [heq, Finset.card_image_of_injective _ fun p q h ↦
      Sigma.ext (congrFun h 0) (heq_of_eq (congrFun h 1))]
  simp [Finset.card_sigma]

/-- Table 2 cardinality for $X_2$ ($d = 2$, $A_{1/3, 25}$, `contents.tex:431`): $70$. -/
theorem table2_lpOneThird_d2_r25_card : (lpOneThirdFinset2D 25).card = 70 := by
  rw [card_lpOneThirdFinset2D]; decide

/-- Finite 3D hyperbolic-cross set $A_{\mathrm{HC}, r}$ (`contents.tex:417, 433`). -/
def hyperbolicCrossFinset3D (r : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (r + 1)).filter
    fun α ↦ (α 0 + 1) * (α 1 + 1) * (α 2 + 1) ≤ r + 1

/-- Definitional unfolding of `hyperbolicCrossFinset3D`. -/
theorem hyperbolicCrossFinset3D_def (r : ℕ) :
    hyperbolicCrossFinset3D r = (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (r + 1)).filter
      fun α ↦ (α 0 + 1) * (α 1 + 1) * (α 2 + 1) ≤ r + 1 := by rfl

@[simp, grind =] theorem mem_hyperbolicCrossFinset3D {r : ℕ} {α : Fin 3 → ℕ} :
    α ∈ hyperbolicCrossFinset3D r ↔ (α 0 + 1) * (α 1 + 1) * (α 2 + 1) ≤ r + 1 := by
  rw [hyperbolicCrossFinset3D_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have h01 : (α 0 + 1) * (α 1 + 1) ≤ r + 1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (α 2))).trans h
  have h0 : α 0 + 1 ≤ r + 1 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos (α 1))).trans h01
  have h1 : α 1 + 1 ≤ r + 1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos (α 0))).trans h01
  have h2 : α 2 + 1 ≤ r + 1 :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos (α 0)) (Nat.succ_pos (α 1)))).trans h
  fin_cases j <;> dsimp <;> omega

/-- Set equality identifying `hyperbolicCrossIndices 3 (r : ℝ)` with `hyperbolicCrossFinset3D r`. -/
theorem hyperbolicCrossIndices_three_eq (r : ℕ) :
    hyperbolicCrossIndices 3 (r : ℝ) = (hyperbolicCrossFinset3D r : Set (Fin 3 → ℕ)) := by
  ext α
  rw [hyperbolicCrossIndices_mem_iff_prod (Nat.cast_nonneg r), Fin.prod_univ_three,
    Finset.mem_coe, mem_hyperbolicCrossFinset3D]
  exact_mod_cast Iff.rfl

/-- Exact cardinality formula for `hyperbolicCrossFinset3D r`. -/
theorem card_hyperbolicCrossFinset3D (r : ℕ) :
    (hyperbolicCrossFinset3D r).card =
      ∑ a ∈ Finset.range (r + 1),
        ∑ b ∈ Finset.range ((r + 1) / (a + 1)), (r + 1) / ((a + 1) * (b + 1)) := by
  have hdiv2 (a b : ℕ) : b < (r + 1) / (a + 1) ↔ (a + 1) * (b + 1) ≤ r + 1 := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
  have hdiv3 (a b c : ℕ) :
      c < (r + 1) / ((a + 1) * (b + 1)) ↔ (a + 1) * (b + 1) * (c + 1) ≤ r + 1 := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos _)
      (Nat.succ_pos _)), mul_comm]
  have heq : hyperbolicCrossFinset3D r =
      ((Finset.range (r + 1)).sigma fun a ↦
        (Finset.range ((r + 1) / (a + 1))).sigma fun b ↦
          Finset.range ((r + 1) / ((a + 1) * (b + 1)))).image
        fun p ↦ ![p.1, p.2.1, p.2.2] := by
    ext α
    simp only [mem_hyperbolicCrossFinset3D, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_range, hdiv2, hdiv3]
    constructor
    · intro h
      have h01 : (α 0 + 1) * (α 1 + 1) ≤ r + 1 :=
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos (α 2))).trans h
      have h0 : α 0 < r + 1 := by
        have := (Nat.le_mul_of_pos_right (α 0 + 1) (Nat.succ_pos (α 1))).trans h01; omega
      refine ⟨⟨α 0, ⟨α 1, α 2⟩⟩, ⟨h0, h01, h⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨⟨a, ⟨b, c⟩⟩, ⟨_, _, h⟩, rfl⟩
      simpa using h
  have hinj : Function.Injective (fun p : (a : ℕ) × (b : ℕ) × ℕ ↦ ![p.1, p.2.1, p.2.2]) := by
    rintro ⟨a₁, ⟨b₁, c₁⟩⟩ ⟨a₂, ⟨b₂, c₂⟩⟩ h
    have ha : a₁ = a₂ := congrFun h 0
    have hb : b₁ = b₂ := congrFun h 1
    have hc : c₁ = c₂ := congrFun h 2
    subst ha hb hc; rfl
  rw [heq, Finset.card_image_of_injective _ hinj]
  simp [Finset.card_sigma]

/-- Table 2 cardinality for $X_4$ ($d = 3$, $A_{\mathrm{HC}, 11}$, `contents.tex:433`): $74$. -/
theorem table2_hyperbolicCross_d3_r11_card : (hyperbolicCrossFinset3D 11).card = 74 := by
  rw [card_hyperbolicCrossFinset3D]; decide

/-- Reference-element quadrature degree $K P + 2(P - 1)$ for curved isoparametric cut-cell DG
elements with $K = 2 P - 1$. -/
def dgReferenceDegree (P : ℕ) : ℕ :=
  (2 * P - 1) * P + 2 * (P - 1)
/-- Definitional unfolding of `dgReferenceDegree`. -/
theorem dgReferenceDegree_def (P : ℕ) :
    dgReferenceDegree P = (2 * P - 1) * P + 2 * (P - 1) := by rfl

/-- Closed form `dgReferenceDegree P = 2 * P ^ 2 + P - 2` for $P \ge 1$. -/
theorem dgReferenceDegree_eq {P : ℕ} (hP : 1 ≤ P) :
    dgReferenceDegree P = 2 * P ^ 2 + P - 2 := by
  rw [dgReferenceDegree_def]
  have h1 : (2 * P - 1) * P + P = 2 * P ^ 2 := by zify [show 1 ≤ 2 * P by omega]; ring
  omega

/-- Number of bivariate total-degree-$(2 P - 1)$ moments preserved by cut-cell DG pruning. -/
def dgPrunedCount (P : ℕ) : ℕ :=
  (totalDegreeFinset 2 (2 * P - 1)).card
/-- Definitional unfolding of `dgPrunedCount`. -/
theorem dgPrunedCount_def (P : ℕ) :
    dgPrunedCount P = (totalDegreeFinset 2 (2 * P - 1)).card := by rfl

/-- Closed form `dgPrunedCount P = P * (2 * P + 1)` for $P \ge 1$. -/
theorem dgPrunedCount_eq {P : ℕ} (hP : 1 ≤ P) :
    dgPrunedCount P = P * (2 * P + 1) := by
  rw [dgPrunedCount_def, card_totalDegreeIndices_eq_choose,
    show 2 * P - 1 + 2 = 2 * P + 1 by omega, Nat.choose_two_right,
    show 2 * P + 1 - 1 = 2 * P by omega,
    show (2 * P + 1) * (2 * P) = 2 * (P * (2 * P + 1)) by ring,
    Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Degree $P = 7$ cut-cell DG reference polynomial degree equals $103$. -/
theorem dgReferenceDegree_seven : dgReferenceDegree 7 = 103 := by
  rw [dgReferenceDegree_eq (by decide)]; decide

/-- Degree $P = 7$ cut-cell DG pruned quadrature size equals $105$. -/
theorem dgPrunedCount_seven : dgPrunedCount 7 = 105 := by
  rw [dgPrunedCount_eq (by decide)]

end MultiIndexSets

/-! ### 2. Univariate polynomial Chebyshev systems -/

section UnivariateChebyshev

/-- Every $N \times N$ submatrix of the univariate monomial Vandermonde matrix
$\mathbf{V}_{m, n} = x_m^n$ on pairwise distinct real nodes has nonzero determinant. -/
theorem vandermonde_monomial_submatrix_det_ne_zero {M N : ℕ} {x : Fin M → ℝ}
    (hx : Function.Injective x) (S : Finset (Fin M)) (hS : S.card = N) :
    ((vandermondeMatrix (fun (n : Fin N) (z : ℝ) ↦ z ^ (n : ℕ)) x).submatrix
      (S.orderEmbOfFin hS) id).det ≠ 0 := by
  have heq :
      (vandermondeMatrix (fun (n : Fin N) (z : ℝ) ↦ z ^ (n : ℕ)) x).submatrix
        (S.orderEmbOfFin hS) id =
      Matrix.vandermonde (fun i : Fin N ↦ x (S.orderEmbOfFin hS i)) := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [heq, Matrix.det_vandermonde_ne_zero_iff]
  exact hx.comp (S.orderEmbOfFin hS).injective

/-- Any linearly independent family of $N$ univariate polynomials of degree $< N$ forms a
Chebyshev system on any set of pairwise distinct real nodes. -/
theorem vandermonde_poly_submatrix_det_ne_zero {M N : ℕ} {p : Fin N → ℝ[X]}
    (hp_li : LinearIndependent ℝ p) (hp_deg : ∀ j : Fin N, (p j).natDegree < N)
    {x : Fin M → ℝ} (hx : Function.Injective x) (S : Finset (Fin M)) (hS : S.card = N) :
    ((vandermondeMatrix (fun (j : Fin N) (z : ℝ) ↦ (p j).eval z) x).submatrix
      (S.orderEmbOfFin hS) id).det ≠ 0 := by
  let A : Matrix (Fin N) (Fin N) ℝ :=
    (vandermondeMatrix (fun (j : Fin N) (z : ℝ) ↦ (p j).eval z) x).submatrix
      (S.orderEmbOfFin hS) id
  have hker : ∀ c : Fin N → ℝ, A *ᵥ c = 0 → c = 0 := fun c hc ↦ by
    let q : ℝ[X] := ∑ j : Fin N, Polynomial.C (c j) * p j
    have hq_root : ∀ i : Fin N, q.eval (x (S.orderEmbOfFin hS i)) = 0 := fun i ↦ by
      have hci := congrFun hc i
      simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, vandermondeMatrix_apply,
        id_eq, Pi.zero_apply] at hci
      rw [show q = ∑ j : Fin N, Polynomial.C (c j) * p j from rfl, Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, mul_comm] using hci
    have hq_zero : q = 0 := by
      by_contra hq_ne
      have hinj : Function.Injective (fun i : Fin N ↦ x (S.orderEmbOfFin hS i)) :=
        hx.comp (S.orderEmbOfFin hS).injective
      have hsub : (Finset.univ.image fun i : Fin N ↦ x (S.orderEmbOfFin hS i)) ⊆
          q.roots.toFinset := fun z hz ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hq_root i))
      have hcard_ge : N ≤ q.roots.toFinset.card :=
        (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] :
          N = _).trans_le (Finset.card_le_card hsub)
      have hdeg_lt : q.natDegree < N := by
        have hNpos : 0 < N := by
          by_contra hN0; have hN : N = 0 := by omega
          subst hN; exact hq_ne (by simp [q])
        refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨hNpos, fun j _ ↦ (Polynomial.natDegree_C_mul_le (c j) (p j)).trans_lt (hp_deg j)⟩
      have hcard_le := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q)
      omega
    have hlin : (Finsupp.linearCombination ℝ p) (Finsupp.equivFunOnFinite.symm c) = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Polynomial.smul_eq_C_mul, q]
        using hq_zero
    have hzero := (linearIndependent_iff.mp hp_li) (Finsupp.equivFunOnFinite.symm c) hlin
    ext j; simpa using congrFun (congrArg DFunLike.coe hzero) j
  have hinj : Function.Injective A.mulVec := fun c₁ c₂ h ↦
    sub_eq_zero.mp (hker (c₁ - c₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

end UnivariateChebyshev

/-! ### 3. Lebesgue-a.e. multivariate polynomial Chebyshev systems -/

section MultivariateChebyshev

/-- Multivariate polynomial whose evaluation at `Function.uncurry z` is $\det([p_j(z_i)])$. -/
noncomputable def vandermondeDetPoly {N d : ℕ} (p : Fin N → MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin N × Fin d) ℝ :=
  (Matrix.of fun i j : Fin N ↦ MvPolynomial.rename (fun k : Fin d ↦ (i, k)) (p j)).det
/-- Definitional unfolding of `vandermondeDetPoly`. -/
theorem vandermondeDetPoly_def {N d : ℕ} (p : Fin N → MvPolynomial (Fin d) ℝ) :
    vandermondeDetPoly p =
      (Matrix.of fun i j : Fin N ↦
        MvPolynomial.rename (fun k : Fin d ↦ (i, k)) (p j)).det := by rfl

/-- Evaluating `vandermondeDetPoly p` at `Function.uncurry z` recovers $\det([p_j(z_i)])$. -/
theorem eval_vandermondeDetPoly {N d : ℕ} (p : Fin N → MvPolynomial (Fin d) ℝ)
    (z : Fin N → Fin d → ℝ) :
    MvPolynomial.eval (Function.uncurry z) (vandermondeDetPoly p) =
      (vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) z).det := by
  rw [vandermondeDetPoly_def, RingHom.map_det]; congr 1; ext i j
  simp [Matrix.map_apply, vandermondeMatrix_apply, MvPolynomial.eval_rename, Function.comp_def]

private lemma exists_eval_ne_zero_of_ne_zero {d : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P ≠ 0) :
    ∃ y : Fin d → ℝ, MvPolynomial.eval y P ≠ 0 := by
  by_contra h; push Not at h
  have hset : {y : Fin d → ℝ | MvPolynomial.eval y P = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr h
  have : Nonempty (Fin d → ℝ) := ⟨fun _ ↦ 0⟩
  exact IsOpen.measure_ne_zero volume isOpen_univ Set.univ_nonempty
    (hset ▸ MvPolynomial.volume_setOfPred_eval_eq_zero P hP)

/-- Every linearly independent family of $N$ multivariate polynomials in $d$ real variables admits
a unisolvent $N$-point configuration with nonzero Vandermonde determinant. -/
theorem exists_mvPolynomial_vandermonde_det_ne_zero {N d : ℕ}
    {p : Fin N → MvPolynomial (Fin d) ℝ} (hp : LinearIndependent ℝ p) :
    ∃ z : Fin N → Fin d → ℝ,
      (vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) z).det ≠ 0 := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ N ih =>
    obtain ⟨z', hz'⟩ := ih (hp.comp Fin.succ (Fin.succ_injective N))
    let B : Matrix (Fin (N + 1)) (Fin (N + 1)) (MvPolynomial (Fin d) ℝ) :=
      Matrix.of fun i j ↦
        Fin.cases (p j) (fun k ↦ MvPolynomial.C (MvPolynomial.eval (z' k) (p j))) i
    let c : Fin (N + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ (j : ℕ) *
        (Matrix.of fun k l : Fin N ↦ MvPolynomial.eval (z' k) (p (j.succAbove l))).det
    have hQ_eq : B.det = ∑ j : Fin (N + 1), c j • p j := by
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : B.submatrix Fin.succ j.succAbove = MvPolynomial.C.mapMatrix
          (Matrix.of fun k l : Fin N ↦ MvPolynomial.eval (z' k) (p (j.succAbove l))) := by
        ext k l; simp [B]
      rw [hsub, ← RingHom.map_det, show B 0 j = p j by simp [B]]
      simp only [c, MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]; ring
    have hc0 : c 0 ≠ 0 := by
      have hsub0 : (Matrix.of fun k l : Fin N ↦
          MvPolynomial.eval (z' k) (p ((0 : Fin (N + 1)).succAbove l))) =
          vandermondeMatrix (fun j y ↦ MvPolynomial.eval y ((p ∘ Fin.succ) j)) z' := by
        ext k l; simp [vandermondeMatrix_apply]
      simpa only [c, Fin.val_zero, pow_zero, one_mul, hsub0] using hz'
    have hQ_ne : B.det ≠ 0 := fun hQ0 ↦ by
      have hlin : (Finsupp.linearCombination ℝ p) (Finsupp.equivFunOnFinite.symm c) = 0 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, ← hQ_eq] using hQ0
      have hzero := (linearIndependent_iff.mp hp) (Finsupp.equivFunOnFinite.symm c) hlin
      exact hc0 (by simpa using congrFun (congrArg DFunLike.coe hzero) 0)
    obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_ne_zero hQ_ne
    refine ⟨Fin.cons y z', ?_⟩
    have heval : MvPolynomial.eval y B.det =
        (vandermondeMatrix (fun j x ↦ MvPolynomial.eval x (p j)) (Fin.cons y z')).det := by
      rw [RingHom.map_det]; congr 1; ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [B, vandermondeMatrix_apply]
    rwa [← heval]

/-- `vandermondeDetPoly p` is nonzero for any linearly independent multivariate polynomial
family `p`. -/
theorem vandermondeDetPoly_ne_zero {N d : ℕ} {p : Fin N → MvPolynomial (Fin d) ℝ}
    (hp : LinearIndependent ℝ p) : vandermondeDetPoly p ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_mvPolynomial_vandermonde_det_ne_zero hp
  intro h0; exact hz (by rw [← eval_vandermondeDetPoly p z, h0, map_zero])

private lemma measurePreserving_uncurry_volume (M d : ℕ) :
    MeasurePreserving (Function.uncurry : (Fin M → Fin d → ℝ) → Fin M × Fin d → ℝ)
      volume volume := by
  let e : (Fin M → Fin d → ℝ) ≃ᵐ (Fin M × Fin d → ℝ) :=
    (MeasurableEquiv.curry (Fin M) (Fin d) ℝ).symm
  have he : (e : (Fin M → Fin d → ℝ) → Fin M × Fin d → ℝ) = Function.uncurry := rfl
  refine ⟨e.measurable, ?_⟩
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [← he, Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' Set.univ.pi s =
      Set.univ.pi fun m : Fin M ↦ Set.univ.pi fun k : Fin d ↦ s (m, k) := by ext x; simp [e]
  rw [hpre, volume_pi_pi]; simp_rw [volume_pi_pi]
  exact (Fintype.prod_prod_type (fun p : Fin M × Fin d ↦ (volume : Measure ℝ) (s p))).symm

/-- **Lebesgue-a.e. multivariate polynomial Chebyshev theorem** (`contents.tex:339`): for any
linearly independent family `p : Fin N → MvPolynomial (Fin d) ℝ`, almost every node configuration
`x : Fin M → Fin d → ℝ` makes every $N \times N$ Vandermonde submatrix nonsingular. -/
theorem ae_vandermonde_det_ne_zero_of_linearIndependent_mvPolynomial {M N d : ℕ}
    {p : Fin N → MvPolynomial (Fin d) ℝ} (hp : LinearIndependent ℝ p) :
    ∀ᵐ x ∂(volume : Measure (Fin M → Fin d → ℝ)),
      ∀ (S : Finset (Fin M)) (hS : S.card = N),
        ((vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) x).submatrix
          (S.orderEmbOfFin hS) id).det ≠ 0 := by
  rw [ae_all_iff]; intro S; rw [ae_all_iff]; intro hS
  let e : Fin N ↪o Fin M := S.orderEmbOfFin hS
  let P : MvPolynomial (Fin M × Fin d) ℝ :=
    MvPolynomial.rename (fun ik : Fin N × Fin d ↦ (e ik.1, ik.2)) (vandermondeDetPoly p)
  have hP_ne : P ≠ 0 := by
    have hinj : Function.Injective (fun ik : Fin N × Fin d ↦ (e ik.1, ik.2)) := fun a b h ↦
      Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    intro h0
    have h0' : MvPolynomial.rename (fun ik : Fin N × Fin d ↦ (e ik.1, ik.2))
        (vandermondeDetPoly p) =
        MvPolynomial.rename (fun ik : Fin N × Fin d ↦ (e ik.1, ik.2)) 0 := by simpa [P] using h0
    exact vandermondeDetPoly_ne_zero hp (MvPolynomial.rename_injective _ hinj h0')
  have hpre_zero : (volume : Measure (Fin M → Fin d → ℝ))
      (Function.uncurry ⁻¹' {u : Fin M × Fin d → ℝ | MvPolynomial.eval u P = 0}) = 0 := by
    rw [(measurePreserving_uncurry_volume M d).measure_preimage
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet]
    exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP_ne
  have hset_eq :
      {x : Fin M → Fin d → ℝ |
        ((vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) x).submatrix e id).det = 0} =
      Function.uncurry ⁻¹' {u : Fin M × Fin d → ℝ | MvPolynomial.eval u P = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, P, MvPolynomial.eval_rename]
    have hcomp : (Function.uncurry x ∘ fun ik : Fin N × Fin d ↦ (e ik.1, ik.2)) =
        Function.uncurry (fun i : Fin N ↦ x (e i)) := by ext ⟨i, k⟩; rfl
    rw [hcomp, eval_vandermondeDetPoly]
    have hmat : (vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) x).submatrix e id =
        vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) (fun i ↦ x (e i)) := by
      ext i j; simp [vandermondeMatrix_apply]
    rw [hmat]
  rw [ae_iff]; simpa only [not_not] using hset_eq.symm ▸ hpre_zero

/-- Absolute-continuity corollary: for any i.i.d. product measure $\mu^{\otimes M}$ with
$\mu \ll \mathrm{volume}$ (in particular, any Lebesgue density), linearly independent multivariate
polynomials form a Chebyshev system $\mu^{\otimes M}$-almost surely. -/
theorem ae_pi_vandermonde_det_ne_zero_of_ac_volume {M N d : ℕ}
    {p : Fin N → MvPolynomial (Fin d) ℝ} (hp : LinearIndependent ℝ p)
    {μ : Measure (Fin d → ℝ)} [SigmaFinite μ] (hμ : μ ≪ volume) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin M ↦ μ),
      ∀ (S : Finset (Fin M)) (hS : S.card = N),
        ((vandermondeMatrix (fun j y ↦ MvPolynomial.eval y (p j)) x).submatrix
          (S.orderEmbOfFin hS) id).det ≠ 0 := by
  have hpi_ac : Measure.pi (fun _ : Fin M ↦ μ) ≪ (volume : Measure (Fin M → Fin d → ℝ)) := by
    rw [volume_pi]; exact Measure.AbsolutelyContinuous.pi fun _ ↦ hμ
  exact hpi_ac.ae_le (ae_vandermonde_det_ne_zero_of_linearIndependent_mvPolynomial hp)

end MultivariateChebyshev

/-! ### 4. Tensorized Gaussian quadrature and $Q$ vs. $N$ comparisons -/

section TensorizedGaussianQuadrature

/-- Univariate node count $p = \lceil (k + 1) / 2 \rceil = \lfloor (k + 2) / 2 \rfloor$ needed for
Gaussian quadrature exactness on degree-$\le k$ polynomials (`supp_content.tex:13`). -/
def gaussQuadPointsPerAxis (k : ℕ) : ℕ :=
  (k + 2) / 2
/-- Definitional unfolding of `gaussQuadPointsPerAxis`. -/
theorem gaussQuadPointsPerAxis_def (k : ℕ) : gaussQuadPointsPerAxis k = (k + 2) / 2 := by rfl

/-- Positivity of the per-axis Gaussian quadrature node count. -/
theorem one_le_gaussQuadPointsPerAxis (k : ℕ) : 1 ≤ gaussQuadPointsPerAxis k := by
  rw [gaussQuadPointsPerAxis_def]; omega

/-- The $p$-point univariate Gaussian rule achieves degree exactness $2 p - 1 \ge k$. -/
theorem le_two_mul_gaussQuadPointsPerAxis_sub_one (k : ℕ) :
    k ≤ 2 * gaussQuadPointsPerAxis k - 1 := by
  rw [gaussQuadPointsPerAxis_def]; omega

/-- **Tensorized Gauss–Hermite exactness on total-degree-$\le k$ polynomials**: with
$p = \lceil (k + 1) / 2 \rceil$ nodes per axis ($Q = p^d$ nodes total), tensor-product
Gauss–Hermite quadrature integrates every $d$-variate polynomial of total degree $\le k$ exactly
against the standard product Gaussian measure on $\mathbb{R}^d$. -/
theorem tensorGaussHermite_exact_of_totalDegree_le (d k : ℕ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ k) :
    Quadrature.tensorGaussHermiteEval (fun _ : Fin d ↦ gaussQuadPointsPerAxis k)
        (fun y ↦ MvPolynomial.eval y p) =
      ∫ y, MvPolynomial.eval y p ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le
    (fun _ ↦ one_le_gaussQuadPointsPerAxis k) fun j ↦
      (p.degreeOf_le_totalDegree j).trans (hp.trans (le_two_mul_gaussQuadPointsPerAxis_sub_one k))

/-- Tensor-product Gauss–Legendre quadrature evaluation on $[-1, 1]^d$ using
`Polynomial.jacobiZero 0 0` and `Polynomial.gaussJacobiWeight 0 0`. -/
noncomputable def tensorGaussLegendreEval {d : ℕ} (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ idx : (j : Fin d) → Fin (N j),
    (∏ j : Fin d, Polynomial.gaussJacobiWeight 0 0 (N j) (idx j)) *
      f (fun j ↦ Polynomial.jacobiZero 0 0 (N j) (idx j))
/-- Definitional unfolding of `tensorGaussLegendreEval`. -/
theorem tensorGaussLegendreEval_def {d : ℕ} (N : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    tensorGaussLegendreEval N f =
      ∑ idx : (j : Fin d) → Fin (N j),
        (∏ j : Fin d, Polynomial.gaussJacobiWeight 0 0 (N j) (idx j)) *
          f (fun j ↦ Polynomial.jacobiZero 0 0 (N j) (idx j)) := by rfl
@[simp, grind =] theorem tensorGaussLegendreEval_apply {d : ℕ} (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    tensorGaussLegendreEval N f =
      ∑ idx : (j : Fin d) → Fin (N j),
        (∏ j : Fin d, Polynomial.gaussJacobiWeight 0 0 (N j) (idx j)) *
          f (fun j ↦ Polynomial.jacobiZero 0 0 (N j) (idx j)) := by rfl

/-- Separability of `tensorGaussLegendreEval` on coordinatewise products. -/
theorem tensorGaussLegendreEval_prod_eq {d : ℕ} (N : Fin d → ℕ) (g : Fin d → ℝ → ℝ) :
    tensorGaussLegendreEval N (fun y ↦ ∏ j : Fin d, g j (y j)) =
      ∏ j : Fin d, ∑ i : Fin (N j),
        Polynomial.gaussJacobiWeight 0 0 (N j) i * g j (Polynomial.jacobiZero 0 0 (N j) i) := by
  rw [tensorGaussLegendreEval_apply]
  have hprod : ∀ idx : (j : Fin d) → Fin (N j),
      (∏ j : Fin d, Polynomial.gaussJacobiWeight 0 0 (N j) (idx j)) *
          (∏ j : Fin d, g j (Polynomial.jacobiZero 0 0 (N j) (idx j))) =
        ∏ j : Fin d, Polynomial.gaussJacobiWeight 0 0 (N j) (idx j) *
            g j (Polynomial.jacobiZero 0 0 (N j) (idx j)) := fun _ ↦ Finset.prod_mul_distrib.symm
  simp_rw [hprod]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (j : Fin d) (i : Fin (N j)) ↦
      Polynomial.gaussJacobiWeight 0 0 (N j) i * g j (Polynomial.jacobiZero 0 0 (N j) i)).symm

/-- **Tensorized Gauss–Legendre exactness on total-degree-$\le k$ polynomials**: with
$p = \lceil (k + 1) / 2 \rceil$ nodes per axis ($Q = p^d$ nodes total), tensor-product
Gauss–Legendre quadrature integrates every $d$-variate polynomial of total degree $\le k$ exactly
over $[-1, 1]^d$. -/
theorem tensorGaussLegendre_exact_of_totalDegree_le (d k : ℕ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ k) :
    tensorGaussLegendreEval (fun _ : Fin d ↦ gaussQuadPointsPerAxis k)
        (fun y ↦ MvPolynomial.eval y p) =
      ∫ y, MvPolynomial.eval y p
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)
  have heval : ∀ y : Fin d → ℝ,
      MvPolynomial.eval y p = ∑ s ∈ p.support, p.coeff s * ∏ j : Fin d, y j ^ s j :=
    fun y ↦ MvPolynomial.eval_eq' y p
  have hlhs : tensorGaussLegendreEval (fun _ : Fin d ↦ gaussQuadPointsPerAxis k)
        (fun y ↦ MvPolynomial.eval y p) =
      ∑ s ∈ p.support, p.coeff s *
        tensorGaussLegendreEval (fun _ : Fin d ↦ gaussQuadPointsPerAxis k)
          (fun y ↦ ∏ j : Fin d, y j ^ s j) := by
    simp only [tensorGaussLegendreEval_apply, heval]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_pow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ₁ := fun m ↦
    ((continuous_pow m).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hrhs : (∫ y, MvPolynomial.eval y p ∂(Measure.pi fun _ : Fin d ↦ μ₁)) =
      ∑ s ∈ p.support, p.coeff s *
        ∫ y, (∏ j : Fin d, y j ^ s j) ∂(Measure.pi fun _ : Fin d ↦ μ₁) := by
    simp_rw [heval]
    rw [integral_finsetSum _ fun s _ ↦
      (Integrable.fintype_prod (f := fun j (x : ℝ) ↦ x ^ s j)
        (fun j ↦ hint_pow (s j))).const_mul (p.coeff s)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun s hs ↦ congrArg (p.coeff s * ·) ?_
  rw [tensorGaussLegendreEval_prod_eq _ (fun j (x : ℝ) ↦ x ^ s j),
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) ↦ x ^ s j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsj : s j < 2 * gaussQuadPointsPerAxis k := by
    have h1 : s j ≤ p.degreeOf j := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin d →₀ ℕ ↦ t j) hs
    have h2 : p.degreeOf j ≤ k := (p.degreeOf_le_totalDegree j).trans hp
    have h3 := le_two_mul_gaussQuadPointsPerAxis_sub_one k
    have h4 := one_le_gaussQuadPointsPerAxis k; omega
  have h1d := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := 0) (β := 0) (by norm_num) (by norm_num)
    ((Polynomial.natDegree_X_pow_le (s j)).trans_lt hsj)
  have hw0 : ∀ x : ℝ, Polynomial.jacobiWeight 0 0 x = 1 := fun x ↦ by
    simp [Polynomial.jacobiWeight_def]
  simp only [hw0, one_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1d
  rw [← h1d, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Exact Pochhammer identity $\binom{k + d}{d} d! = \prod_{j=0}^{d-1} (k + 1 + j)$
(`supp_content.tex:15`). -/
theorem choose_mul_factorial_eq_prod_rising (d k : ℕ) :
    (k + d).choose d * d.factorial = ∏ j ∈ Finset.range d, (k + 1 + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hstep : (k + (d + 1)).choose (d + 1) * (d + 1) = (k + d).choose d * (k + 1 + d) := by
      have h := Nat.add_one_mul_choose_eq (k + d) d
      rw [show k + (d + 1) = k + d + 1 by omega]; linarith
    calc (k + (d + 1)).choose (d + 1) * (d + 1).factorial
        = (k + (d + 1)).choose (d + 1) * (d + 1) * d.factorial := by rw [Nat.factorial_succ]; ring
      _ = (k + d).choose d * d.factorial * (k + 1 + d) := by rw [hstep]; ring

/-- For $k = 2$ and $1 \le d < 4$, tensorized Gaussian quadrature attains $Q < N$
(`supp_content.tex:18`). -/
theorem tensorGaussQuad_lt_totalDegree_of_k_two {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d < 4) :
    (gaussQuadPointsPerAxis 2) ^ d < (2 + d).choose d := by
  rw [gaussQuadPointsPerAxis_def]; interval_cases d <;> decide

/-- At $k = 2$ and $d = 4$, tensorized Gaussian quadrature already has $Q = 16 > 15 = N$. -/
theorem tensorGaussQuad_gt_totalDegree_of_k_two_d_four :
    (2 + 4).choose 4 < (gaussQuadPointsPerAxis 2) ^ 4 := by
  rw [gaussQuadPointsPerAxis_def]; decide

/-- For $k = 2$ and all $d \ge 4$, $Q = 2^d > \binom{2 + d}{d} = N$. -/
theorem tensorGaussQuad_gt_totalDegree_of_k_two_ge_four {d : ℕ} (hd : 4 ≤ d) :
    (2 + d).choose d < (gaussQuadPointsPerAxis 2) ^ d := by
  rw [gaussQuadPointsPerAxis_def, show (2 + 2) / 2 = 2 from rfl]
  have hchoose : (2 + d).choose d = (d + 2) * (d + 1) / 2 := by
    rw [show 2 + d = d + 2 by omega, Nat.choose_symm_add, Nat.choose_two_right,
      show d + 2 - 1 = d + 1 by omega]
  rw [hchoose]; suffices h : (d + 2) * (d + 1) < 2 * 2 ^ d by omega
  clear hchoose
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hlin : 2 * m + 4 ≤ (m + 2) * (m + 1) := by nlinarith
    calc (m + 1 + 2) * (m + 1 + 1) = (m + 2) * (m + 1) + (2 * m + 4) := by ring
      _ ≤ 2 * ((m + 2) * (m + 1)) := by omega
      _ < 2 * (2 * 2 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Exact asymptotic ratio (`supp_content.tex:16`): for any fixed dimension $d$,
$\frac{\lceil (k + 1) / 2 \rceil^d}{\binom{k + d}{d}} \to \frac{d!}{2^d}$ as $k \to \infty$. -/
theorem tendsto_tensorGaussQuad_div_totalDegree (d : ℕ) :
    Tendsto (fun k : ℕ ↦
        ((gaussQuadPointsPerAxis k : ℝ) ^ d) / (((k + d).choose d : ℕ) : ℝ))
      atTop (𝓝 ((d.factorial : ℝ) / (2 : ℝ) ^ d)) := by
  have hnum : Tendsto (fun k : ℕ ↦ (gaussQuadPointsPerAxis k : ℝ) / (k : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hhigh : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hreal : (k : ℝ) ≤ 2 * (gaussQuadPointsPerAxis k : ℝ) := by
        exact_mod_cast
          (by rw [gaussQuadPointsPerAxis_def]; omega : k ≤ 2 * gaussQuadPointsPerAxis k)
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hkpos]; linarith
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hreal : 2 * (gaussQuadPointsPerAxis k : ℝ) ≤ (k : ℝ) + 2 := by
        exact_mod_cast
          (by rw [gaussQuadPointsPerAxis_def]; omega : 2 * gaussQuadPointsPerAxis k ≤ k + 2)
      rw [div_le_iff₀ hkpos]
      have h1 : (1 / 2 + 1 / (k : ℝ)) * (k : ℝ) = (k : ℝ) / 2 + 1 := by field_simp [hkpos.ne']
      linarith
  have hden : Tendsto (fun k : ℕ ↦
        (∏ j ∈ Finset.range d, (((k : ℝ) + 1 + (j : ℝ)) / (k : ℝ))) / (d.factorial : ℝ))
      atTop (𝓝 (1 / (d.factorial : ℝ))) := by
    have hprod : Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range d, (((k : ℝ) + 1 + (j : ℝ)) / (k : ℝ)))
        atTop (𝓝 (∏ _j ∈ Finset.range d, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun j _ ↦ ?_
      have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (1 + (j : ℝ)) / (k : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 + (j : ℝ)))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]; ring
    simpa only [Finset.prod_const_one] using hprod.div_const (d.factorial : ℝ)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hdiv := (hnum.pow d).div hden (div_ne_zero one_ne_zero hfac_ne)
  have hlim_eq : (1 / 2 : ℝ) ^ d / (1 / (d.factorial : ℝ)) = (d.factorial : ℝ) / (2 : ℝ) ^ d := by
    field_simp [hfac_ne]; rw [← mul_pow]; norm_num
  rw [hlim_eq] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkd0 : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
  have hchoose_real : (((k + d).choose d : ℕ) : ℝ) =
      (∏ j ∈ Finset.range d, ((k : ℝ) + 1 + (j : ℝ))) / (d.factorial : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (choose_mul_factorial_eq_prod_rising d k)
    push_cast at hnat; exact (eq_div_iff hfac_ne).mpr hnat
  have hprod_div : (∏ j ∈ Finset.range d, (((k : ℝ) + 1 + (j : ℝ)) / (k : ℝ))) =
      (∏ j ∈ Finset.range d, ((k : ℝ) + 1 + (j : ℝ))) / (k : ℝ) ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  simp only [Pi.div_apply]; rw [div_pow, hprod_div, hchoose_real]; field_simp [hkd0, hfac_ne]

/-- For every dimension $d \ge 4$, tensorized Gaussian quadrature requires strictly more nodes
than the total-degree polynomial dimension for all sufficiently large $k$
(`supp_content.tex:16-18`). -/
theorem exists_tensorGaussQuad_gt_totalDegree {d : ℕ} (hd : 4 ≤ d) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, (k + d).choose d < (gaussQuadPointsPerAxis k) ^ d := by
  have hfac_gt : 2 ^ d < d.factorial := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ, Nat.factorial_succ]
      calc 2 ^ m * 2 < m.factorial * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ ≤ m.factorial * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (m + 1) * m.factorial := Nat.mul_comm _ _
  have hratio_gt : (1 : ℝ) < (d.factorial : ℝ) / (2 : ℝ) ^ d := by
    rw [one_lt_div (by positivity)]; exact_mod_cast hfac_gt
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_tensorGaussQuad_div_totalDegree d).eventually (Ioi_mem_nhds hratio_gt))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hgt := hK₀ k hk
  rw [one_lt_div (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left d k)))] at hgt
  exact_mod_cast hgt

end TensorizedGaussianQuadrature

/-! ### 5. Positive definiteness of quadrature-assembled DG mass matrices -/

section DGMassMatrix

/-- Quadrature-assembled discontinuous Galerkin mass matrix
$M_{i, j} = \sum_{q=1}^Q w_q v_i(x_q) v_j(x_q)$ (`contents.tex:549`). -/
def dgMassMatrix {X : Type*} {Q N : ℕ} (v : Fin N → X → ℝ) (x : Fin Q → X)
    (w : Fin Q → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑ q : Fin Q, w q * v i (x q) * v j (x q)
/-- Definitional unfolding of `dgMassMatrix`. -/
theorem dgMassMatrix_def {X : Type*} {Q N : ℕ} (v : Fin N → X → ℝ) (x : Fin Q → X)
    (w : Fin Q → ℝ) :
    dgMassMatrix v x w = Matrix.of fun i j ↦ ∑ q : Fin Q, w q * v i (x q) * v j (x q) := by rfl
@[simp, grind =] theorem dgMassMatrix_apply {X : Type*} {Q N : ℕ} (v : Fin N → X → ℝ)
    (x : Fin Q → X) (w : Fin Q → ℝ) (i j : Fin N) :
    dgMassMatrix v x w i j = ∑ q : Fin Q, w q * v i (x q) * v j (x q) := by rfl

/-- The quadrature-assembled DG mass matrix is symmetric (Hermitian over $\mathbb{R}$). -/
theorem dgMassMatrix_isHermitian {X : Type*} {Q N : ℕ} (v : Fin N → X → ℝ) (x : Fin Q → X)
    (w : Fin Q → ℝ) : (dgMassMatrix v x w).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, dgMassMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form identity:
$\mathbf{c}^T \mathbf{M} \mathbf{c} = \sum_q w_q ((\mathbf{V} \mathbf{c})_q)^2$. -/
theorem dgMassMatrix_quadForm {X : Type*} {Q N : ℕ} (v : Fin N → X → ℝ) (x : Fin Q → X)
    (w : Fin Q → ℝ) (c : Fin N → ℝ) :
    c ⬝ᵥ (dgMassMatrix v x w *ᵥ c) =
      ∑ q : Fin Q, w q * ((vandermondeMatrix v x *ᵥ c) q) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, dgMassMatrix_apply, vandermondeMatrix_apply]
  have h1 : (∑ i : Fin N, c i * ∑ j : Fin N, (∑ q : Fin Q, w q * v i (x q) * v j (x q)) * c j) =
      ∑ q : Fin Q, ∑ i : Fin N, ∑ j : Fin N, w q * (v i (x q) * c i) * (v j (x q) * c j) := by
    calc _ = ∑ i : Fin N, ∑ j : Fin N, ∑ q : Fin Q,
            w q * (v i (x q) * c i) * (v j (x q) * c j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin N, ∑ q : Fin Q, ∑ j : Fin N,
            w q * (v i (x q) * c i) * (v j (x q) * c j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **DG mass-matrix positive definiteness** (`contents.tex:549`): if all quadrature weights are
strictly positive and the Vandermonde evaluation matrix $\mathbf{V}$ has trivial kernel, then
`dgMassMatrix v x w` is positive definite. -/
theorem dgMassMatrix_posDef {X : Type*} {Q N : ℕ} {v : Fin N → X → ℝ} {x : Fin Q → X}
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 < w q)
    (hker : ∀ c : Fin N → ℝ, vandermondeMatrix v x *ᵥ c = 0 → c = 0) :
    (dgMassMatrix v x w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (dgMassMatrix_isHermitian v x w) fun c hc ↦ ?_
  rw [star_trivial, dgMassMatrix_quadForm]
  have hex : ∃ q₀ : Fin Q, (vandermondeMatrix v x *ᵥ c) q₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (hker c (funext hall))
  obtain ⟨q₀, hq₀⟩ := hex
  exact Finset.sum_pos' (fun q _ ↦ mul_nonneg (hw q).le (sq_nonneg _))
    ⟨q₀, Finset.mem_univ q₀, mul_pos (hw q₀) (sq_pos_of_ne_zero hq₀)⟩

/-- Corollary: positive weights together with any nonsingular $N \times N$ Vandermonde submatrix
(in particular, the Chebyshev system property with $Q \ge N$) imply `PosDef`. -/
theorem dgMassMatrix_posDef_of_exists_det_ne_zero {X : Type*} {Q N : ℕ} {v : Fin N → X → ℝ}
    {x : Fin Q → X} {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 < w q)
    (hdet : ∃ (S : Finset (Fin Q)) (hS : S.card = N),
      ((vandermondeMatrix v x).submatrix (S.orderEmbOfFin hS) id).det ≠ 0) :
    (dgMassMatrix v x w).PosDef := by
  obtain ⟨S, hS, hSdet⟩ := hdet
  refine dgMassMatrix_posDef hw fun c hc ↦ ?_
  let A : Matrix (Fin N) (Fin N) ℝ :=
    (vandermondeMatrix v x).submatrix (S.orderEmbOfFin hS) id
  have hAc : A *ᵥ c = 0 := by
    ext i; simpa [A, Matrix.mulVec, dotProduct] using congrFun hc (S.orderEmbOfFin hS i)
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hSdet)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hunit (by simpa [Matrix.mulVec_zero] using hAc)

/-- Exactness of `dgMassMatrix` when the positive quadrature rule is exact on pairwise basis
products. -/
theorem dgMassMatrix_eq_integral_of_isPositiveQuadrature {X : Type*} [MeasurableSpace X]
    {Q N : ℕ} {v : Fin N → X → ℝ} {x : Fin Q → X} {w : Fin Q → ℝ} {μ : Measure X}
    {V : Submodule ℝ (X → ℝ)} (hquad : IsPositiveQuadrature x w μ V)
    (hprod : ∀ i j : Fin N, (fun z ↦ v i z * v j z) ∈ V) (i j : Fin N) :
    dgMassMatrix v x w i j = ∫ z, v i z * v j z ∂μ := by
  rw [dgMassMatrix_apply, ((isPositiveQuadrature_def x w μ V).mp hquad).2 _ (hprod i j)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DGMassMatrix

end Papers.arxiv_2510_14916
