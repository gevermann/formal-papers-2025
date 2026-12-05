module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2511_16580.Fibonacci
public import Papers.arxiv_2511_16580.TransferMatrix

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic Structure of `H(q)`, Product Sandwich, and Refutation of Finite `H(1)`

Formalizes the first part of Section 10 (`\label{sec:Asymptotics}`, Proposition 7
`\label{prop:Hanalytic}`) of El-Mehdi Mehiri, "Block-Separated Overpartitions: Fibonacci
Structure and Euler Factorization" (`arXiv:2511.16580v2`).

## Main definitions

- `Papers.arxiv_2511_16580.blockSeparatedEval`, `blockSeparatedEvalReal`, `partitionEvalReal`:
  complex and real power-series evaluations of `b(n)` and `p(n)`.
- `Papers.arxiv_2511_16580.eulerProductComplex`, `eulerProductReal`: complex and real Euler
  products `\prod_{j \ge 1} (1 - q^j)`.
- `Papers.arxiv_2511_16580.HSeries`, `HComplex`, `HReal`: the formal series
  `H(q) = \widehat{F}_0^{(\infty)}(q) + \widehat{F}_1^{(\infty)}(q)` and its evaluations.
- `Papers.arxiv_2511_16580.goldenRatioProduct`, `goldenRatioGenProduct`: the infinite products
  `\prod_{j \ge 1} (1 + \varphi^{-1} q^j)` and
  `\prod_{j \ge 1} (1 + \varphi^{-1} q^j) / (1 - q^j)`.

## Main results

- **Golden-ratio Fibonacci bounds**: `goldenRatio_pow_le_fib_add_two`,
  `fib_add_two_le_two_mul_goldenRatio_pow`.
- **Finite-product identities and real product sandwich**: `tsum_goldenRatio_fin`,
  `tsum_partition_fin`, `summable_blockSeparatedEvalReal`, `summable_partitionEvalReal`,
  `multipliable_goldenRatioGenProduct`, `goldenRatioGenProduct_le_blockSeparatedEvalReal`,
  `blockSeparatedEvalReal_le_two_mul_goldenRatioGenProduct`, `partitionEvalReal_eq_tprod`,
  `eulerProductReal_mul_partitionEvalReal`, `eulerProductReal_pos`,
  `multipliable_goldenRatioProduct`, `eulerProductReal_mul_goldenRatioGenProduct`.
- **Euler factorization and analyticity on the unit disk (true half of Proposition 7)**:
  `HComplex_eq_eulerProductComplex_mul_blockSeparatedEval`,
  `HReal_eq_eulerProductReal_mul_blockSeparatedEvalReal`, `summable_blockSeparatedEval`,
  `summable_HComplex`, `analyticOnNhd_HComplex`, `analyticOnNhd_HReal`.
- **Disproof of the finite radial limit claim of Proposition 7**: `goldenRatioProduct_le_HReal`,
  `HReal_le_two_mul_goldenRatioProduct`, `one_add_goldenRatio_inv_mul_div_le_HReal`,
  `tendsto_HReal_atTop`, `not_tendsto_HReal_nhds`.

## Source correspondence

Corresponds to Section 10 (`\label{sec:Asymptotics}`, `main.tex:1407-1440`) of
`main.tex` (`arXiv:2511.16580v2`): factorization
`eq:factorization` (`1411-1419`) and Proposition 7 `\label{prop:Hanalytic}` (`1420-1439`),
establishing analyticity on `|q| < 1` while refuting the claimed finite limit
`H(1) := \lim_{q \to 1^-} H(q) \in (0, \infty)`.
-/

public section

namespace Papers.arxiv_2511_16580

open Filter PowerSeries
open scoped Finset NNReal PowerSeries Topology

/-! ### 1. Golden-Ratio Bounds on `Nat.fib (r + 2)` -/

/-- Lower golden-ratio bound `φ ^ r ≤ F_{r + 2}` for every `r : ℕ`. -/
theorem goldenRatio_pow_le_fib_add_two (r : ℕ) :
    Real.goldenRatio ^ r ≤ (Nat.fib (r + 2) : ℝ) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hfib : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib]
    rw [pow_one, show (1 + 2 : ℕ) = 3 from rfl, hfib]
    exact Real.goldenRatio_lt_two.le
  | more r ih0 ih1 =>
    have hsq : Real.goldenRatio ^ (r + 2) = Real.goldenRatio ^ (r + 1) + Real.goldenRatio ^ r := by
      calc Real.goldenRatio ^ (r + 2)
          = Real.goldenRatio ^ r * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio ^ r * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ (r + 1) + Real.goldenRatio ^ r := by ring
    rw [hsq, show r + 2 + 2 = (r + 2) + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
    linarith

/-- Upper golden-ratio bound `F_{r + 2} ≤ 2 * φ ^ r` for every `r : ℕ`. -/
theorem fib_add_two_le_two_mul_goldenRatio_pow (r : ℕ) :
    (Nat.fib (r + 2) : ℝ) ≤ 2 * Real.goldenRatio ^ r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have h1 := Real.one_lt_goldenRatio
    norm_num
    linarith
  | more r ih0 ih1 =>
    have hsq : 2 * Real.goldenRatio ^ (r + 2) =
        2 * Real.goldenRatio ^ (r + 1) + 2 * Real.goldenRatio ^ r := by
      calc 2 * Real.goldenRatio ^ (r + 2)
          = 2 * Real.goldenRatio ^ r * Real.goldenRatio ^ 2 := by ring
        _ = 2 * Real.goldenRatio ^ r * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = 2 * Real.goldenRatio ^ (r + 1) + 2 * Real.goldenRatio ^ r := by ring
    rw [hsq, show r + 2 + 2 = (r + 2) + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
    linarith

private theorem goldenRatio_sub_one_eq_inv : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
  apply mul_left_cancel₀ Real.goldenRatio_ne_zero
  rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero]
  linarith [Real.goldenRatio_sq]

private theorem one_add_goldenRatio_mul_div_one_sub {x : ℝ} (hx : 1 - x ≠ 0) :
    1 + Real.goldenRatio * (x / (1 - x)) = (1 + Real.goldenRatio⁻¹ * x) / (1 - x) := by
  rw [eq_div_iff hx]
  calc (1 + Real.goldenRatio * (x / (1 - x))) * (1 - x)
      = (1 - x) + Real.goldenRatio * ((x / (1 - x)) * (1 - x)) := by ring
    _ = (1 - x) + Real.goldenRatio * x := by rw [div_mul_cancel₀ _ hx]
    _ = 1 + (Real.goldenRatio - 1) * x := by ring
    _ = 1 + Real.goldenRatio⁻¹ * x := by rw [goldenRatio_sub_one_eq_inv]

/-! ### 2. Analytic Definitions, Bounded-Part Bijection, and Finite-Product Identities -/

/-- Complex generating function evaluation `F(q) = ∑_{n ≥ 0} b(n) q^n`. -/
noncomputable def blockSeparatedEval (q : ℂ) : ℂ :=
  ∑' n : ℕ, (blockSeparatedCount n : ℂ) * q ^ n

theorem blockSeparatedEval_def (q : ℂ) :
    blockSeparatedEval q = ∑' n : ℕ, (blockSeparatedCount n : ℂ) * q ^ n := by
  unfold blockSeparatedEval; rfl

/-- Real generating function evaluation `F(q) = ∑_{n ≥ 0} b(n) q^n`. -/
noncomputable def blockSeparatedEvalReal (q : ℝ) : ℝ :=
  ∑' n : ℕ, (blockSeparatedCount n : ℝ) * q ^ n

theorem blockSeparatedEvalReal_def (q : ℝ) :
    blockSeparatedEvalReal q = ∑' n : ℕ, (blockSeparatedCount n : ℝ) * q ^ n := by
  unfold blockSeparatedEvalReal; rfl

/-- Real partition generating function evaluation `∑_{n ≥ 0} p(n) q^n`. -/
noncomputable def partitionEvalReal (q : ℝ) : ℝ :=
  ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * q ^ n

theorem partitionEvalReal_def (q : ℝ) :
    partitionEvalReal q = ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * q ^ n := by
  unfold partitionEvalReal; rfl

/-- Complex Euler product `(q)_\infty = \prod_{j ≥ 1} (1 - q^j)`. -/
noncomputable def eulerProductComplex (q : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - q ^ (j + 1))

theorem eulerProductComplex_def (q : ℂ) :
    eulerProductComplex q = ∏' j : ℕ, (1 - q ^ (j + 1)) := by
  unfold eulerProductComplex; rfl

/-- Real Euler product `(q)_\infty = \prod_{j ≥ 1} (1 - q^j)`. -/
noncomputable def eulerProductReal (q : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - q ^ (j + 1))

theorem eulerProductReal_def (q : ℝ) :
    eulerProductReal q = ∏' j : ℕ, (1 - q ^ (j + 1)) := by
  unfold eulerProductReal; rfl

/-- Formal power series `H(q) = \widehat{F}_0^{(\infty)}(q) + \widehat{F}_1^{(\infty)}(q)`. -/
noncomputable def HSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  normalizedLimit₀ R + normalizedLimit₁ R

theorem HSeries_def (R : Type*) [CommRing R] :
    HSeries R = normalizedLimit₀ R + normalizedLimit₁ R := by
  unfold HSeries; rfl

/-- Complex evaluation `H(q) = ∑_{n ≥ 0} [q^n] H(q) · q^n`. -/
noncomputable def HComplex (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((HSeries ℤ).coeff n : ℂ) * q ^ n

theorem HComplex_def (q : ℂ) :
    HComplex q = ∑' n : ℕ, ((HSeries ℤ).coeff n : ℂ) * q ^ n := by
  unfold HComplex; rfl

/-- Real evaluation `H(q) = ∑_{n ≥ 0} [q^n] H(q) · q^n`. -/
noncomputable def HReal (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((HSeries ℤ).coeff n : ℝ) * q ^ n

theorem HReal_def (q : ℝ) :
    HReal q = ∑' n : ℕ, ((HSeries ℤ).coeff n : ℝ) * q ^ n := by
  unfold HReal; rfl

/-- Real infinite product `\prod_{j ≥ 1} (1 + φ⁻¹ q^j)`. -/
noncomputable def goldenRatioProduct (q : ℝ) : ℝ :=
  ∏' j : ℕ, (1 + Real.goldenRatio⁻¹ * q ^ (j + 1))

theorem goldenRatioProduct_def (q : ℝ) :
    goldenRatioProduct q = ∏' j : ℕ, (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) := by
  unfold goldenRatioProduct; rfl

/-- Real infinite product `\prod_{j ≥ 1} (1 + φ⁻¹ q^j) / (1 - q^j)`. -/
noncomputable def goldenRatioGenProduct (q : ℝ) : ℝ :=
  ∏' j : ℕ, ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1)))

theorem goldenRatioGenProduct_def (q : ℝ) :
    goldenRatioGenProduct q =
      ∏' j : ℕ, ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) := by
  unfold goldenRatioGenProduct; rfl

/-- Express `b(n)` as the sum of `Nat.fib (p.parts.toFinset.card + 2)` over `p : Nat.Partition n`.
-/
theorem blockSeparatedCount_eq_sum_fib (n : ℕ) :
    blockSeparatedCount n = ∑ p : Nat.Partition n, Nat.fib (p.parts.toFinset.card + 2) := by
  classical
  let e : {x // x ∈ blockSeparatedOverpartitions n} ≃
      Σ p : Nat.Partition n, {S : Finset ℕ // IsBlockSeparatedOverpartition p S} :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, mem_blockSeparatedOverpartitions.mp x.2⟩⟩
      invFun := fun y ↦ ⟨(y.1, y.2.1), mem_blockSeparatedOverpartitions.mpr y.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [blockSeparatedCount_def, ← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  convert card_blockSeparated_for_partition p

private theorem summable_and_tsum_prod_fin {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {N : ℕ} (f : Fin N → ℕ → R) (hf : ∀ j, Summable fun k ↦ ‖f j k‖) :
    (Summable fun m : Fin N → ℕ ↦ ‖∏ j : Fin N, f j (m j)‖) ∧
      ∑' m : Fin N → ℕ, ∏ j : Fin N, f j (m j) = ∏ j : Fin N, ∑' k : ℕ, f j k := by
  induction N with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ N ih =>
    obtain ⟨ih_norm, ih_tsum⟩ := ih (fun j : Fin N ↦ f j.succ) (fun j ↦ hf j.succ)
    let e : (Fin (N + 1) → ℕ) ≃ ℕ × (Fin N → ℕ) :=
      (Fin.consEquiv fun _ : Fin (N + 1) ↦ ℕ).symm
    have hprod_eq : ∀ m : Fin (N + 1) → ℕ,
        (∏ j : Fin (N + 1), f j (m j)) =
          f 0 (e m).1 * ∏ j : Fin N, f j.succ ((e m).2 j) := fun m ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    have hmul_norm : Summable fun p : ℕ × (Fin N → ℕ) ↦
        ‖f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j)‖ := by
      have hprod_nn : Summable fun p : ℕ × (Fin N → ℕ) ↦
          ‖f 0 p.1‖ * ‖∏ j : Fin N, f j.succ (p.2 j)‖ :=
        (hf 0).mul_of_nonneg ih_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact hprod_nn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ norm_mul_le _ _
    refine ⟨?_, ?_⟩
    · refine (e.summable_iff.mpr hmul_norm).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hprod_eq m]
    · calc ∑' m : Fin (N + 1) → ℕ, ∏ j : Fin (N + 1), f j (m j)
          = ∑' m : Fin (N + 1) → ℕ, f 0 (e m).1 * ∏ j : Fin N, f j.succ ((e m).2 j) :=
            tsum_congr hprod_eq
        _ = ∑' p : ℕ × (Fin N → ℕ), f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j) :=
            e.tsum_eq fun p ↦ f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j)
        _ = (∑' k : ℕ, f 0 k) * ∑' m : Fin N → ℕ, ∏ j : Fin N, f j.succ (m j) :=
            (tsum_mul_tsum_of_summable_norm (hf 0) ih_norm).symm
        _ = ∏ j : Fin (N + 1), ∑' k : ℕ, f j k := by
            rw [ih_tsum, Fin.prod_univ_succ]

private theorem summable_goldenRatio_factor {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {d : ℕ}
    (hd : 0 < d) :
    Summable (fun k : ℕ ↦ ‖(if k = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ (d * k)‖) := by
  have hqd : q ^ d < 1 := pow_lt_one₀ hq0 hq1 hd.ne'
  have hgeom : Summable (fun k : ℕ ↦ (q ^ d) ^ k) :=
    summable_geometric_of_lt_one (pow_nonneg hq0 d) hqd
  refine (hgeom.mul_left Real.goldenRatio).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hpos : 0 ≤ (if k = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ (d * k) := by
    have h1 : 0 ≤ (if k = 0 then (1 : ℝ) else Real.goldenRatio) := by
      split_ifs <;> linarith [Real.goldenRatio_pos]
    exact mul_nonneg h1 (pow_nonneg hq0 _)
  rw [Real.norm_of_nonneg hpos, pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg hq0 d) k)
  split_ifs
  · exact Real.one_lt_goldenRatio.le
  · exact le_rfl

private theorem tsum_goldenRatio_factor {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d) :
    ∑' k : ℕ, (if k = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ (d * k) =
      (1 + Real.goldenRatio⁻¹ * q ^ d) / (1 - q ^ d) := by
  have hqd : q ^ d < 1 := pow_lt_one₀ hq0 hq1 hd.ne'
  have hne : 1 - q ^ d ≠ 0 := sub_ne_zero.mpr hqd.ne'
  have hsum := (summable_goldenRatio_factor hq0 hq1 hd).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [↓reduceIte, mul_zero, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have htail : (fun k : ℕ ↦ Real.goldenRatio * q ^ (d * (k + 1))) =
      fun k : ℕ ↦ (Real.goldenRatio * q ^ d) * (q ^ d) ^ k := by
    ext k
    rw [mul_add, mul_one, pow_add, pow_mul]
    ring
  rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq0 d) hqd,
    mul_assoc, ← div_eq_mul_inv]
  exact one_add_goldenRatio_mul_div_one_sub hne

private theorem prod_goldenRatio_fin (N : ℕ) (q : ℝ) (m : Fin N → ℕ) :
    ∏ j : Fin N, (if m j = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ ((j.1 + 1) * m j) =
      Real.goldenRatio ^ (Finset.univ.filter fun j : Fin N ↦ m j ≠ 0).card *
        q ^ (∑ j : Fin N, (j.1 + 1) * m j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

private theorem summable_goldenRatio_fin (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : Fin N → ℕ ↦
      Real.goldenRatio ^ (Finset.univ.filter fun j : Fin N ↦ m j ≠ 0).card *
        q ^ (∑ j : Fin N, (j.1 + 1) * m j) := by
  have h := (summable_and_tsum_prod_fin
    (fun j : Fin N ↦ fun k : ℕ ↦
      (if k = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ ((j.1 + 1) * k))
    (fun j ↦ summable_goldenRatio_factor hq0 hq1 (Nat.succ_pos j.1))).1.of_norm
  exact h.congr (prod_goldenRatio_fin N q)

/-- Finite product identity for the golden-ratio weighted sum over multiplicity tuples
`m : Fin N → ℕ`. -/
theorem tsum_goldenRatio_fin (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' m : Fin N → ℕ,
        Real.goldenRatio ^ (Finset.univ.filter fun j : Fin N ↦ m j ≠ 0).card *
          q ^ (∑ j : Fin N, (j.1 + 1) * m j) =
      ∏ j : Fin N, ((1 + Real.goldenRatio⁻¹ * q ^ (j.1 + 1)) / (1 - q ^ (j.1 + 1))) := by
  have h := (summable_and_tsum_prod_fin
    (fun j : Fin N ↦ fun k : ℕ ↦
      (if k = 0 then (1 : ℝ) else Real.goldenRatio) * q ^ ((j.1 + 1) * k))
    (fun j ↦ summable_goldenRatio_factor hq0 hq1 (Nat.succ_pos j.1))).2
  rw [← tsum_congr (prod_goldenRatio_fin N q), h]
  exact Finset.prod_congr rfl fun j _ ↦ tsum_goldenRatio_factor hq0 hq1 (Nat.succ_pos j.1)

private theorem summable_and_tsum_partition_fin_normed {K : Type*} [NormedField K]
    [CompleteSpace K] (N : ℕ) {q : K} (hq : ‖q‖ < 1) :
    (Summable fun m : Fin N → ℕ ↦ ‖q ^ (∑ j : Fin N, (j.1 + 1) * m j)‖) ∧
      ∑' m : Fin N → ℕ, q ^ (∑ j : Fin N, (j.1 + 1) * m j) =
        ∏ j : Fin N, (1 - q ^ (j.1 + 1))⁻¹ := by
  have h := summable_and_tsum_prod_fin
    (fun j : Fin N ↦ fun k : ℕ ↦ q ^ ((j.1 + 1) * k))
    (fun j ↦ by
      have hqd : ‖q ^ (j.1 + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j.1)
      simpa only [pow_mul, norm_pow] using
        summable_geometric_of_lt_one (norm_nonneg _) hqd)
  have hpeq : ∀ m : Fin N → ℕ,
      (∏ j : Fin N, q ^ ((j.1 + 1) * m j)) = q ^ (∑ j : Fin N, (j.1 + 1) * m j) := fun m ↦
    Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin N ↦ (j.1 + 1) * m j) q
  refine ⟨h.1.congr fun m ↦ by rw [hpeq m], ?_⟩
  rw [← tsum_congr hpeq, h.2]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hqd : ‖q ^ (j.1 + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j.1)
  simpa only [pow_mul] using tsum_geometric_of_norm_lt_one hqd

/-- Finite product identity for the ordinary partition sum over multiplicity tuples
`m : Fin N → ℕ`. -/
theorem tsum_partition_fin (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' m : Fin N → ℕ, q ^ (∑ j : Fin N, (j.1 + 1) * m j) =
      ∏ j : Fin N, (1 - q ^ (j.1 + 1))⁻¹ :=
  (summable_and_tsum_partition_fin_normed N (by rwa [Real.norm_of_nonneg hq0])).2

/-! ### 3. Bounded-Part Partition Bijection and Real Product Sandwich -/

private def boundedPartitionsEquiv (N : ℕ) :
    (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) ≃ (Fin N → ℕ) where
  toFun x j := x.2.1.parts.count (j.1 + 1)
  invFun m :=
    ⟨∑ j : Fin N, (j.1 + 1) * m j,
      ⟨⟨∑ j : Fin N, Multiset.replicate (m j) (j.1 + 1),
        fun {a} ha ↦ by
          rw [Multiset.mem_sum] at ha
          obtain ⟨j, _, hj⟩ := ha
          rw [Multiset.eq_of_mem_replicate hj]
          exact Nat.succ_pos j.1,
        by
          simp [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩,
        fun a ha ↦ by
          rw [Multiset.mem_sum] at ha
          obtain ⟨j, _, hj⟩ := ha
          rw [Multiset.eq_of_mem_replicate hj]
          exact j.2⟩⟩
  left_inv x := by
    obtain ⟨n, ⟨p, hp⟩⟩ := x
    have hparts : (∑ j : Fin N, Multiset.replicate (p.parts.count (j.1 + 1)) (j.1 + 1)) =
        p.parts := by
      ext a
      rw [Multiset.count_sum']
      simp only [Multiset.count_replicate]
      by_cases ha0 : a = 0
      · subst ha0
        have hnot : (0 : ℕ) ∉ p.parts := fun h ↦ Nat.ne_of_gt (p.parts_pos h) rfl
        rw [Multiset.count_eq_zero_of_notMem hnot]
        exact Finset.sum_eq_zero fun j _ ↦ by simp
      · by_cases haN : a ≤ N
        · have hj : a - 1 < N := by omega
          rw [Finset.sum_eq_single (⟨a - 1, hj⟩ : Fin N)]
          · have hsucc : a - 1 + 1 = a := by omega
            simp [hsucc]
          · intro j _ hne
            have hne' : j.1 + 1 ≠ a := by
              intro heq
              apply hne
              exact Fin.ext (by dsimp only; omega)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hnot : a ∉ p.parts := fun h ↦ haN (hp a h)
          rw [Multiset.count_eq_zero_of_notMem hnot]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 + 1 ≠ a := by omega
          simp [hne]
    have hsum : ∑ j : Fin N, (j.1 + 1) * p.parts.count (j.1 + 1) = n := by
      have h1 := congrArg Multiset.sum hparts
      simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm] at h1
      exact h1.trans p.parts_sum
    have hmk : ∀ (m : ℕ) (hm : m = n) (q : Nat.Partition m) (hq : ∀ d ∈ q.parts, d ≤ N),
        q.parts = p.parts →
        (⟨m, ⟨q, hq⟩⟩ : Σ k : ℕ, {p : Nat.Partition k // ∀ d ∈ p.parts, d ≤ N}) =
          ⟨n, ⟨p, hp⟩⟩ := by
      rintro m rfl q hq hqp
      congr 1
      exact Subtype.ext (Nat.Partition.ext hqp)
    exact hmk _ hsum _ _ hparts
  right_inv m := funext fun i ↦ by
    dsimp
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem boundedPartitionsEquiv_sum {N : ℕ}
    (x : Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) :
    ∑ j : Fin N, (j.1 + 1) * boundedPartitionsEquiv N x j = x.1 := by
  have h := congrArg Sigma.fst ((boundedPartitionsEquiv N).left_inv x)
  exact h

private theorem boundedPartitionsEquiv_card {N : ℕ}
    (x : Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) :
    (Finset.univ.filter fun j : Fin N ↦ boundedPartitionsEquiv N x j ≠ 0).card =
      x.2.1.parts.toFinset.card := by
  refine Finset.card_bij (fun j _ ↦ j.1 + 1) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun d hd ↦ ?_)
  · have hcnt : x.2.1.parts.count (j.1 + 1) ≠ 0 := (Finset.mem_filter.mp hj).2
    exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hcnt)
  · have hd_mem : d ∈ x.2.1.parts := Multiset.mem_toFinset.mp hd
    have hd_pos : 0 < d := x.2.1.parts_pos hd_mem
    have hd_le : d ≤ N := x.2.2 d hd_mem
    refine ⟨⟨d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by dsimp only; omega⟩
    have hsucc : d - 1 + 1 = d := by omega
    change x.2.1.parts.count (d - 1 + 1) ≠ 0
    rw [hsucc]
    exact Multiset.count_ne_zero.mpr hd_mem

private theorem multipliable_one_add_of_summable_norm_aux {R : Type*} [NormedCommRing R]
    [NormOneClass R] [CompleteSpace R] {f : ℕ → R} (hf : Summable fun i ↦ ‖f i‖) :
    Multipliable fun i ↦ 1 + f i := by
  classical
  have hprod_norm : Summable fun s : Finset ℕ ↦ ‖∏ i ∈ s, f i‖ := by
    refine summable_of_sum_le (c := Real.exp (∑' i, ‖f i‖)) (fun _ ↦ norm_nonneg _) fun T ↦ ?_
    calc ∑ s ∈ T, ‖∏ i ∈ s, f i‖
        ≤ ∑ s ∈ T, ∏ i ∈ s, ‖f i‖ := Finset.sum_le_sum fun s _ ↦ Finset.norm_prod_le s f
      _ ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ i ∈ s, ‖f i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs ↦ Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hs))
            (fun s _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = ∏ i ∈ T.biUnion id, (1 + ‖f i‖) := (Finset.prod_one_add _).symm
      _ ≤ Real.exp (∑ i ∈ T.biUnion id, ‖f i‖) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ norm_nonneg _
      _ ≤ Real.exp (∑' i, ‖f i‖) :=
          Real.exp_le_exp.mpr (hf.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  exact multipliable_one_add_of_summable_prod hprod_norm.of_norm

private theorem multipliable_eulerProductReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun j : ℕ ↦ 1 - q ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ ↦ ‖-(q ^ (j + 1))‖) := by
    have h1 := (summable_geometric_of_lt_one hq0 hq1).mul_left q
    refine h1.congr fun j ↦ ?_
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hq0 _), pow_succ']
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable_norm_aux hgeom

/-- Positivity of the real Euler product `(q)_\infty > 0` for `0 ≤ q < 1`. -/
theorem eulerProductReal_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < eulerProductReal q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : Summable (fun j : ℕ ↦ q ^ (j + 1) / (1 - q)) := by
    have h1 := ((summable_geometric_of_lt_one hq0 hq1).mul_left q).div_const (1 - q)
    simpa [pow_succ'] using h1
  have hterm_le : ∀ j : ℕ, (1 - q ^ (j + 1))⁻¹ ≤ 1 + q ^ (j + 1) / (1 - q) := fun j ↦ by
    have hqd_pos : 0 < 1 - q ^ (j + 1) :=
      sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j))
    have hqd_le : q ^ (j + 1) ≤ q := by
      calc q ^ (j + 1) = q * q ^ j := pow_succ' q j
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hq0
        _ = q := mul_one q
    have hsub : 1 - q ≤ 1 - q ^ (j + 1) := by linarith
    have heq : (1 - q ^ (j + 1))⁻¹ = 1 + q ^ (j + 1) / (1 - q ^ (j + 1)) := by
      field_simp [hqd_pos.ne']
      ring
    rw [heq]
    gcongr
  have hlow : ∀ N : ℕ, (Real.exp (∑' j : ℕ, q ^ (j + 1) / (1 - q)))⁻¹ ≤
      ∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) := by
    intro N
    have hpos_prod : 0 < ∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) :=
      Finset.prod_pos fun j _ ↦ sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j))
    rw [inv_le_comm₀ (Real.exp_pos _) hpos_prod, ← Finset.prod_inv_distrib]
    calc ∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹
        ≤ ∏ j ∈ Finset.range N, (1 + q ^ (j + 1) / (1 - q)) := by
          clear hpos_prod
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            exact mul_le_mul ih (hterm_le n)
              (inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n))).le)
              (Finset.prod_nonneg fun j _ ↦ by
                linarith [div_nonneg (pow_nonneg hq0 (j + 1)) h1q.le])
      _ ≤ Real.exp (∑ j ∈ Finset.range N, q ^ (j + 1) / (1 - q)) :=
          Real.prod_one_add_le_exp_sum _ fun j ↦ div_nonneg (pow_nonneg hq0 _) h1q.le
      _ ≤ Real.exp (∑' j : ℕ, q ^ (j + 1) / (1 - q)) :=
          Real.exp_le_exp.mpr (hsum.sum_le_tsum _ fun j _ ↦ div_nonneg (pow_nonneg hq0 _) h1q.le)
  have htend := (multipliable_eulerProductReal hq0 hq1).hasProd.tendsto_prod_nat
  rw [eulerProductReal_def]
  exact (inv_pos.mpr (Real.exp_pos _)).trans_le (ge_of_tendsto htend (Eventually.of_forall hlow))

/-- Multipliability of `\prod_{j ≥ 1} (1 + φ⁻¹ q^j)` for `0 ≤ q < 1`. -/
theorem multipliable_goldenRatioProduct {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun j : ℕ ↦ 1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ ↦ ‖Real.goldenRatio⁻¹ * q ^ (j + 1)‖) := by
    have h1 := ((summable_geometric_of_lt_one hq0 hq1).mul_left q).mul_left Real.goldenRatio⁻¹
    refine h1.congr fun j ↦ ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (pow_nonneg hq0 _)), pow_succ']
  exact multipliable_one_add_of_summable_norm_aux hgeom

private theorem multipliable_inv_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun j : ℕ ↦ (1 - q ^ (j + 1))⁻¹) :=
  (multipliable_eulerProductReal hq0 hq1).inv₀ (eulerProductReal_pos hq0 hq1).ne'

/-- Multipliability of `\prod_{j ≥ 1} (1 + φ⁻¹ q^j) / (1 - q^j)` for `0 ≤ q < 1`. -/
theorem multipliable_goldenRatioGenProduct {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun j : ℕ ↦ (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) := by
  simpa only [div_eq_mul_inv] using
    (multipliable_goldenRatioProduct hq0 hq1).mul (multipliable_inv_one_sub_pow hq0 hq1)

/-- Product factorization `(q)_\infty \cdot \prod_{j ≥ 1} \frac{1 + φ⁻¹ q^j}{1 - q^j} =
\prod_{j ≥ 1} (1 + φ⁻¹ q^j)` for `0 ≤ q < 1`. -/
theorem eulerProductReal_mul_goldenRatioGenProduct {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    eulerProductReal q * goldenRatioGenProduct q = goldenRatioProduct q := by
  rw [eulerProductReal_def, goldenRatioGenProduct_def, goldenRatioProduct_def,
    ← (multipliable_eulerProductReal hq0 hq1).tprod_mul
      (multipliable_goldenRatioGenProduct hq0 hq1)]
  refine tprod_congr fun j ↦ ?_
  have hne : 1 - q ^ (j + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j))).ne'
  exact mul_div_cancel₀ _ hne

private theorem prod_range_le_tprod_of_one_le {f : ℕ → ℝ} (h1 : ∀ j, 1 ≤ f j)
    (hm : Multipliable f) (N : ℕ) :
    ∏ j ∈ Finset.range N, f j ≤ ∏' j : ℕ, f j := by
  have htend := hm.hasProd.tendsto_prod_nat
  have hmono : Monotone (fun n ↦ ∏ j ∈ Finset.range n, f j) :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (h1 j)) (h1 n)
  exact hmono.ge_of_tendsto htend N

private theorem sum_range_blockSeparated_le_two_mul_prod (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    ∑ n ∈ Finset.range M, (blockSeparatedCount n : ℝ) * q ^ n ≤
      2 * goldenRatioGenProduct q := by
  classical
  have h1 : ∑ n ∈ Finset.range M, (blockSeparatedCount n : ℝ) * q ^ n ≤
      2 * ∑ n ∈ Finset.range M, ∑ p : Nat.Partition n,
        Real.goldenRatio ^ p.parts.toFinset.card * q ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [blockSeparatedCount_eq_sum_fib, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hfib := fib_add_two_le_two_mul_goldenRatio_pow p.parts.toFinset.card
    nlinarith [pow_nonneg hq0 n]
  let emb : (Σ n : ℕ, Nat.Partition n) → (Fin M → ℕ) := fun x j ↦ x.2.parts.count (j.1 + 1)
  let S : Finset (Σ n : ℕ, Nat.Partition n) :=
    (Finset.range M).sigma fun n ↦ (Finset.univ : Finset (Nat.Partition n))
  have hinj : Set.InjOn emb (S : Set (Σ n : ℕ, Nat.Partition n)) := by
    intro x hx y hy hxy
    have hxM : x.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hx)).1
    have hyM : y.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hy)).1
    have hxp : ∀ d ∈ x.2.parts, d ≤ M := fun d hd ↦
      (Nat.Partition.le_of_mem_parts hd).trans hxM.le
    have hyp : ∀ d ∈ y.2.parts, d ≤ M := fun d hd ↦
      (Nat.Partition.le_of_mem_parts hd).trans hyM.le
    have heq := (boundedPartitionsEquiv M).injective (a₁ := ⟨x.1, ⟨x.2, hxp⟩⟩)
      (a₂ := ⟨y.1, ⟨y.2, hyp⟩⟩) hxy
    have h1' : x.1 = y.1 := congrArg
      (Sigma.fst : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ M}) → ℕ) heq
    cases x with | mk xn xp =>
    cases y with | mk yn yp =>
    dsimp at h1'
    subst h1'
    congr 1
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have h2 : ∑ n ∈ Finset.range M, ∑ p : Nat.Partition n,
        Real.goldenRatio ^ p.parts.toFinset.card * q ^ n ≤
      ∏ j : Fin M, ((1 + Real.goldenRatio⁻¹ * q ^ (j.1 + 1)) / (1 - q ^ (j.1 + 1))) := by
    have hsig : ∑ n ∈ Finset.range M, ∑ p : Nat.Partition n,
          Real.goldenRatio ^ p.parts.toFinset.card * q ^ n =
        ∑ x ∈ S, Real.goldenRatio ^ x.2.parts.toFinset.card * q ^ x.1 :=
      (Finset.sum_sigma (Finset.range M) (fun n ↦ (Finset.univ : Finset (Nat.Partition n)))
        (fun x ↦ Real.goldenRatio ^ x.2.parts.toFinset.card * q ^ x.1)).symm
    rw [hsig, ← tsum_goldenRatio_fin M hq0 hq1]
    have heq_img : ∑ x ∈ S, Real.goldenRatio ^ x.2.parts.toFinset.card * q ^ x.1 =
        ∑ m ∈ S.image emb,
          Real.goldenRatio ^ (Finset.univ.filter fun j : Fin M ↦ m j ≠ 0).card *
            q ^ (∑ j : Fin M, (j.1 + 1) * m j) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxM : x.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
      have hxp : ∀ d ∈ x.2.parts, d ≤ M := fun d hd ↦
        (Nat.Partition.le_of_mem_parts hd).trans hxM.le
      have hsum_eq := boundedPartitionsEquiv_sum (N := M) ⟨x.1, ⟨x.2, hxp⟩⟩
      have hcard_eq := boundedPartitionsEquiv_card (N := M) ⟨x.1, ⟨x.2, hxp⟩⟩
      change Real.goldenRatio ^ x.2.parts.toFinset.card * q ^ x.1 =
        Real.goldenRatio ^ (Finset.univ.filter fun j : Fin M ↦
          boundedPartitionsEquiv M ⟨x.1, ⟨x.2, hxp⟩⟩ j ≠ 0).card *
          q ^ (∑ j : Fin M, (j.1 + 1) * boundedPartitionsEquiv M ⟨x.1, ⟨x.2, hxp⟩⟩ j)
      rw [hsum_eq, hcard_eq]
    rw [heq_img]
    exact (summable_goldenRatio_fin M hq0 hq1).sum_le_tsum (S.image emb) fun m _ ↦
      mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (pow_nonneg hq0 _)
  have h3 : (∏ j : Fin M, ((1 + Real.goldenRatio⁻¹ * q ^ (j.1 + 1)) / (1 - q ^ (j.1 + 1)))) ≤
      goldenRatioGenProduct q := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j ↦ (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) M,
      goldenRatioGenProduct_def]
    refine prod_range_le_tprod_of_one_le (fun j ↦ ?_)
      (multipliable_goldenRatioGenProduct hq0 hq1) M
    have hden : 0 < 1 - q ^ (j + 1) := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j))
    rw [one_le_div hden]
    have hnn : 0 ≤ Real.goldenRatio⁻¹ * q ^ (j + 1) :=
      mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (pow_nonneg hq0 _)
    linarith [pow_nonneg hq0 (j + 1)]
  linarith

/-- Summability of `∑_{n ≥ 0} b(n) q^n` for `0 ≤ q < 1`. -/
theorem summable_blockSeparatedEvalReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (blockSeparatedCount n : ℝ) * q ^ n) :=
  summable_of_sum_range_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))
    (fun M ↦ sum_range_blockSeparated_le_two_mul_prod M hq0 hq1)

/-- Summability of `∑_{n ≥ 0} p(n) q^n` for `0 ≤ q < 1`. -/
theorem summable_partitionEvalReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * q ^ n) :=
  (summable_blockSeparatedEvalReal hq0 hq1).of_nonneg_of_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))
    (fun n ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_partition_le_blockSeparatedCount n)) (pow_nonneg hq0 n))

/-- Upper golden-ratio sandwich `F(q) ≤ 2 \prod_{j ≥ 1} \frac{1 + φ⁻¹ q^j}{1 - q^j}` for
`0 ≤ q < 1`. -/
theorem blockSeparatedEvalReal_le_two_mul_goldenRatioGenProduct {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    blockSeparatedEvalReal q ≤ 2 * goldenRatioGenProduct q := by
  rw [blockSeparatedEvalReal_def]
  exact (summable_blockSeparatedEvalReal hq0 hq1).tsum_le_of_sum_range_le
    (fun M ↦ sum_range_blockSeparated_le_two_mul_prod M hq0 hq1)

/-- Lower golden-ratio sandwich `\prod_{j ≥ 1} \frac{1 + φ⁻¹ q^j}{1 - q^j} ≤ F(q)` for
`0 ≤ q < 1`. -/
theorem goldenRatioGenProduct_le_blockSeparatedEvalReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    goldenRatioGenProduct q ≤ blockSeparatedEvalReal q := by
  classical
  have htend := (multipliable_goldenRatioGenProduct hq0 hq1).hasProd.tendsto_prod_nat
  rw [goldenRatioGenProduct_def]
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  rw [← Fin.prod_univ_eq_prod_range
    (fun j ↦ (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) N,
    ← tsum_goldenRatio_fin N hq0 hq1]
  have hsum_x : Summable fun x : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) ↦
      Real.goldenRatio ^ x.2.1.parts.toFinset.card * q ^ x.1 := by
    refine ((boundedPartitionsEquiv N).summable_iff.mpr
      (summable_goldenRatio_fin N hq0 hq1)).congr fun x ↦ ?_
    simp [boundedPartitionsEquiv_sum, boundedPartitionsEquiv_card]
  have htsum_eq : ∑' m : Fin N → ℕ,
      Real.goldenRatio ^ (Finset.univ.filter fun j : Fin N ↦ m j ≠ 0).card *
        q ^ (∑ j : Fin N, (j.1 + 1) * m j) =
      ∑' x : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}),
        Real.goldenRatio ^ x.2.1.parts.toFinset.card * q ^ x.1 := by
    rw [← (boundedPartitionsEquiv N).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    rw [boundedPartitionsEquiv_sum, boundedPartitionsEquiv_card]
  rw [htsum_eq]
  refine hsum_x.tsum_le_of_sum_le fun s ↦ ?_
  let K : ℕ := s.sup Sigma.fst + 1
  let emb : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) →
      (Σ n : ℕ, Nat.Partition n) := fun x ↦ ⟨x.1, x.2.1⟩
  have hinj : Function.Injective emb := by
    rintro ⟨n₁, ⟨p₁, _⟩⟩ ⟨n₂, ⟨p₂, _⟩⟩ h
    have hn : n₁ = n₂ := congrArg Sigma.fst h
    subst hn
    congr 1
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hsub : s.image emb ⊆ (Finset.range K).sigma fun n ↦ (Finset.univ : Finset (Nat.Partition n))
      := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hx)
  calc ∑ x ∈ s, Real.goldenRatio ^ x.2.1.parts.toFinset.card * q ^ x.1
      = ∑ y ∈ s.image emb, Real.goldenRatio ^ y.2.parts.toFinset.card * q ^ y.1 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    _ ≤ ∑ y ∈ (Finset.range K).sigma (fun n ↦ (Finset.univ : Finset (Nat.Partition n))),
          Real.goldenRatio ^ y.2.parts.toFinset.card * q ^ y.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (pow_nonneg hq0 _)
    _ = ∑ n ∈ Finset.range K, ∑ p : Nat.Partition n,
          Real.goldenRatio ^ p.parts.toFinset.card * q ^ n := Finset.sum_sigma _ _ _
    _ ≤ ∑ n ∈ Finset.range K, (blockSeparatedCount n : ℝ) * q ^ n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [blockSeparatedCount_eq_sum_fib, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (goldenRatio_pow_le_fib_add_two p.parts.toFinset.card) (pow_nonneg hq0 n)
    _ ≤ blockSeparatedEvalReal q := by
        rw [blockSeparatedEvalReal_def]
        exact (summable_blockSeparatedEvalReal hq0 hq1).sum_le_tsum (Finset.range K) fun n _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)

private theorem tendsto_prod_inv_one_sub_pow_complex {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹) atTop
      (nhds (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n)) := by
  classical
  have hpart_norm : Summable fun n : ℕ ↦ ‖(Fintype.card (Nat.Partition n) : ℂ) * q ^ n‖ := by
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_partitionEvalReal (norm_nonneg q) hq
  let cLe (N n : ℕ) : ℕ := Fintype.card {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}
  have hprod_eq : ∀ N : ℕ,
      (∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹) = ∑' n : ℕ, (cLe N n : ℂ) * q ^ n := by
    intro N
    obtain ⟨hs_norm, htsum⟩ := summable_and_tsum_partition_fin_normed N hq
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (1 - q ^ (j + 1))⁻¹) N, ← htsum]
    have hsum_sig : Summable fun x : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}) ↦
        q ^ x.1 := by
      refine ((boundedPartitionsEquiv N).summable_iff.mpr hs_norm.of_norm).congr fun x ↦ ?_
      simp [boundedPartitionsEquiv_sum]
    calc ∑' m : Fin N → ℕ, q ^ (∑ j : Fin N, (j.1 + 1) * m j)
        = ∑' x : (Σ n : ℕ, {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}), q ^ x.1 := by
          rw [← (boundedPartitionsEquiv N).tsum_eq]
          refine tsum_congr fun x ↦ ?_
          rw [boundedPartitionsEquiv_sum]
      _ = ∑' n : ℕ, ∑' _p : {p : Nat.Partition n // ∀ d ∈ p.parts, d ≤ N}, q ^ n :=
          hsum_sig.tsum_sigma' fun _ ↦ Summable.of_finite
      _ = ∑' n : ℕ, (cLe N n : ℂ) * q ^ n := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hprod_eq]
  refine tendsto_tsum_of_dominated_convergence hpart_norm (fun n ↦ ?_)
    (Eventually.of_forall fun N n ↦ ?_)
  · refine tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ ?_
    have hcard : cLe N n = Fintype.card (Nat.Partition n) := by
      refine Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun p ↦ ⟨p, fun d hd ↦ (Nat.Partition.le_of_mem_parts hd).trans hN⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard]
  · simp only [norm_mul, Complex.norm_natCast, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

/-- Real Euler infinite product for the partition generating function on `[0, 1)`. -/
theorem partitionEvalReal_eq_tprod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    partitionEvalReal q = ∏' j : ℕ, (1 - q ^ (j + 1))⁻¹ := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hC := tendsto_prod_inv_one_sub_pow_complex hq
  have hR : Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹) atTop
      (nhds (∏' j : ℕ, (1 - q ^ (j + 1))⁻¹)) :=
    (multipliable_inv_one_sub_pow hq0 hq1).hasProd.tendsto_prod_nat
  have hR_C : Tendsto (fun N ↦ ((∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹ : ℝ) : ℂ)) atTop
      (nhds ((∏' j : ℕ, (1 - q ^ (j + 1))⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hR
  have hpart_C : ((partitionEvalReal q : ℝ) : ℂ) =
      ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * (q : ℂ) ^ n := by
    rw [partitionEvalReal_def]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using
      Complex.ofReal_tsum (f := fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * q ^ n)
  have heq : ((∏' j : ℕ, (1 - q ^ (j + 1))⁻¹ : ℝ) : ℂ) = ((partitionEvalReal q : ℝ) : ℂ) := by
    rw [hpart_C]
    refine tendsto_nhds_unique ?_ hC
    simpa only [Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow] using hR_C
  exact (Complex.ofReal_injective heq).symm

/-- Reciprocity `(q)_\infty \sum_{n ≥ 0} p(n) q^n = 1` for `0 ≤ q < 1`. -/
theorem eulerProductReal_mul_partitionEvalReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    eulerProductReal q * partitionEvalReal q = 1 := by
  rw [eulerProductReal_def, partitionEvalReal_eq_tprod hq0 hq1,
    ← (multipliable_eulerProductReal hq0 hq1).tprod_mul (multipliable_inv_one_sub_pow hq0 hq1)]
  have h1 : (fun j : ℕ ↦ (1 - q ^ (j + 1)) * (1 - q ^ (j + 1))⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext j
    exact mul_inv_cancel₀ (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j))).ne'
  rw [h1, tprod_one]

/-! ### 4. Euler Factorization and Analyticity of `H(q)` on `|q| < 1` (Proposition 7, Part 1) -/

private theorem summable_blockSeparatedEval_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(blockSeparatedCount n : ℂ) * q ^ n‖) := by
  simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
    summable_blockSeparatedEvalReal (norm_nonneg q) hq

/-- Complex summability of `F(q) = ∑_{n ≥ 0} b(n) q^n` on `|q| < 1`. -/
theorem summable_blockSeparatedEval {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (blockSeparatedCount n : ℂ) * q ^ n) :=
  (summable_blockSeparatedEval_norm hq).of_norm

private theorem norm_coeff_pentagonalSeries_le_one (n : ℕ) :
    ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ)‖ ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]
    simp

private theorem summable_pentagonalEvalComplex_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ)‖ * ‖q‖ ^ n
      ≤ 1 * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_coeff_pentagonalSeries_le_one n)
          (pow_nonneg (norm_nonneg q) n)
    _ = ‖q‖ ^ n := one_mul _

private theorem summable_norm_sum_antidiagonal_aux {f g : ℕ → ℂ}
    (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    Summable fun n ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖ := by
  refine summable_of_sum_range_le (c := (∑' k, ‖f k‖) * (∑' l, ‖g l‖))
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖
      ≤ ∑ n ∈ Finset.range N, ∑ kl ∈ Finset.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
        refine Finset.sum_le_sum fun n _ ↦ (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun kl _ ↦ (norm_mul _ _).le
    _ ≤ ∑ kl ∈ Finset.range N ×ˢ Finset.range N, ‖f kl.1‖ * ‖g kl.2‖ := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
            mul_nonneg (norm_nonneg _) (norm_nonneg _)
          intro kl hkl
          rw [Finset.mem_biUnion] at hkl
          obtain ⟨n, hn, hkl⟩ := hkl
          rw [Finset.mem_range] at hn
          rw [Finset.mem_antidiagonal] at hkl
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩
        · intro m _ n _ hmn
          refine Finset.disjoint_left.mpr fun kl hklm hkln ↦ hmn ?_
          rw [Finset.mem_antidiagonal] at hklm hkln
          exact hklm.symm.trans hkln
    _ = (∑ k ∈ Finset.range N, ‖f k‖) * (∑ l ∈ Finset.range N, ‖g l‖) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' k, ‖f k‖) * (∑' l, ‖g l‖) :=
        mul_le_mul (hf.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (hg.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (tsum_nonneg fun _ ↦ norm_nonneg _)

private theorem summable_HComplex_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((HSeries ℤ).coeff n : ℂ) * q ^ n‖) := by
  have hmul : HSeries ℤ = PowerSeries.pentagonalSeries ℤ * blockSeparatedSeries ℤ := by
    rw [HSeries_def, pentagonalSeries_mul_blockSeparatedSeries]
  have hterm : ∀ n : ℕ, ((HSeries ℤ).coeff n : ℂ) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        (((PowerSeries.pentagonalSeries ℤ).coeff kl.1 : ℂ) * q ^ kl.1) *
          ((blockSeparatedCount kl.2 : ℂ) * q ^ kl.2) := by
    intro n
    rw [hmul, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [coeff_blockSeparatedSeries, Int.cast_mul, Int.cast_natCast, ← hadd, pow_add]
    ring
  have h1 := summable_norm_sum_antidiagonal_aux
    (f := fun k : ℕ ↦ ((PowerSeries.pentagonalSeries ℤ).coeff k : ℂ) * q ^ k)
    (g := fun l : ℕ ↦ (blockSeparatedCount l : ℂ) * q ^ l)
    (summable_pentagonalEvalComplex_norm hq)
    (summable_blockSeparatedEval_norm hq)
  exact h1.congr fun n ↦ congrArg norm (hterm n).symm

/-- Complex summability of `H(q) = ∑_{n ≥ 0} [q^n] H(q) · q^n` on `|q| < 1`. -/
theorem summable_HComplex {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ((HSeries ℤ).coeff n : ℂ) * q ^ n) :=
  (summable_HComplex_norm hq).of_norm

private theorem multipliable_eulerProductComplex {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun j : ℕ ↦ 1 - q ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ ↦ ‖-(q ^ (j + 1))‖) := by
    have h1 := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    simpa [norm_neg, norm_pow, pow_succ'] using h1
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable_norm_aux hgeom

private theorem pentagonalEvalComplex_eq_eulerProductComplex {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n = eulerProductComplex q := by
  have hpart_norm : Summable fun n : ℕ ↦ ‖(Fintype.card (Nat.Partition n) : ℂ) * q ^ n‖ := by
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_partitionEvalReal (norm_nonneg q) hq
  have hcauchy : (∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n) *
      (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) = 1 := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_pentagonalEvalComplex_norm hq) hpart_norm]
    have hterm : ∀ n : ℕ,
        (∑ kl ∈ Finset.antidiagonal n,
          (((PowerSeries.pentagonalSeries ℤ).coeff kl.1 : ℂ) * q ^ kl.1) *
            ((Fintype.card (Nat.Partition kl.2) : ℂ) * q ^ kl.2)) =
        if n = 0 then (1 : ℂ) else 0 := by
      intro n
      have hprod : (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ).coeff n =
          (1 : ℤ⟦X⟧).coeff n := by
        rw [Nat.Partition.pentagonalSeries_mul_partitionSeries]
      have hsum_eq : (∑ kl ∈ Finset.antidiagonal n,
          (((PowerSeries.pentagonalSeries ℤ).coeff kl.1 : ℂ) * q ^ kl.1) *
            ((Fintype.card (Nat.Partition kl.2) : ℂ) * q ^ kl.2)) =
          (((PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ).coeff n : ℤ) : ℂ) *
            q ^ n := by
        rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
        rw [Nat.Partition.coeff_partitionSeries, Int.cast_mul, Int.cast_natCast, ← hadd, pow_add]
        ring
      rw [hsum_eq, hprod, PowerSeries.coeff_one]
      split_ifs with h0
      · subst h0; simp
      · simp
    simp_rw [hterm]
    rw [tsum_eq_single (0 : ℕ) (fun n hn ↦ by simp [hn])]
    simp
  have heuler_mul : eulerProductComplex q *
      (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) = 1 := by
    have h1 := (multipliable_eulerProductComplex hq).hasProd.tendsto_prod_nat
    have h2 := tendsto_prod_inv_one_sub_pow_complex hq
    have hmul := h1.mul h2
    have hconst : (fun N ↦ (∏ j ∈ Finset.range N, (1 - q ^ (j + 1))) *
        ∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹) = fun _ ↦ (1 : ℂ) := by
      ext N
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hne : 1 - q ^ (j + 1) ≠ 0 := by
        intro h0
        have h1' : ‖q ^ (j + 1)‖ = 1 := by
          rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_pow] at h1'
        exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)).ne h1'
      exact mul_inv_cancel₀ hne
    rw [hconst] at hmul
    rw [eulerProductComplex_def]
    exact tendsto_nhds_unique hmul tendsto_const_nhds
  have hpart_ne : (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) ≠ 0 :=
    right_ne_zero_of_mul_eq_one heuler_mul
  exact mul_right_cancel₀ hpart_ne (hcauchy.trans heuler_mul.symm)

/-- Complex Euler factorization `H(q) = (q)_\infty F(q)` on the open unit disk `|q| < 1`. -/
theorem HComplex_eq_eulerProductComplex_mul_blockSeparatedEval {q : ℂ} (hq : ‖q‖ < 1) :
    HComplex q = eulerProductComplex q * blockSeparatedEval q := by
  have hmul : HSeries ℤ = PowerSeries.pentagonalSeries ℤ * blockSeparatedSeries ℤ := by
    rw [HSeries_def, pentagonalSeries_mul_blockSeparatedSeries]
  rw [← pentagonalEvalComplex_eq_eulerProductComplex hq, HComplex_def, blockSeparatedEval_def,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_pentagonalEvalComplex_norm hq) (summable_blockSeparatedEval_norm hq)]
  refine tsum_congr fun n ↦ ?_
  rw [hmul, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [coeff_blockSeparatedSeries, Int.cast_mul, Int.cast_natCast, ← hadd, pow_add]
  ring

/-- Real Euler factorization `H(q) = (q)_\infty F(q)` for `0 ≤ q < 1`. -/
theorem HReal_eq_eulerProductReal_mul_blockSeparatedEvalReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HReal q = eulerProductReal q * blockSeparatedEvalReal q := by
  have hq : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hC := HComplex_eq_eulerProductComplex_mul_blockSeparatedEval hq
  have hHC : ((HReal q : ℝ) : ℂ) = HComplex q := by
    rw [HReal_def, HComplex_def]
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow] using
      Complex.ofReal_tsum (f := fun n : ℕ ↦ ((HSeries ℤ).coeff n : ℝ) * q ^ n)
  have hFC : ((blockSeparatedEvalReal q : ℝ) : ℂ) = blockSeparatedEval q := by
    rw [blockSeparatedEvalReal_def, blockSeparatedEval_def]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using
      Complex.ofReal_tsum (f := fun n : ℕ ↦ (blockSeparatedCount n : ℝ) * q ^ n)
  have hEC : ((eulerProductReal q : ℝ) : ℂ) = eulerProductComplex q := by
    have hR := (multipliable_eulerProductReal hq0 hq1).hasProd.tendsto_prod_nat
    have hR_C : Tendsto (fun N ↦ ((∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) : ℝ) : ℂ)) atTop
        (nhds ((eulerProductReal q : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hR
    have hC_t := (multipliable_eulerProductComplex hq).hasProd.tendsto_prod_nat
    rw [eulerProductComplex_def]
    refine tendsto_nhds_unique ?_ hC_t
    simpa only [Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow] using hR_C
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hHC, hFC, hEC, hC]

/-- **Proposition 7 (`prop:Hanalytic`, first half — complex analyticity)**: `H(q)` is complex
analytic on the open unit disk `Metric.ball 0 1`. -/
theorem analyticOnNhd_HComplex : AnalyticOnNhd ℂ HComplex (Metric.ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((HSeries ℤ).coeff n : ℂ)
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by
      simpa [Real.norm_of_nonneg r.coe_nonneg] using hr1
    have hs : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg] using summable_HComplex_norm hq
    exact p.le_radius_of_summable hs
  have hfps : HasFPowerSeriesOnBall HComplex p 0 1 := by
    have h0 := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
    have heq : p.sum = HComplex := by
      ext q
      change FormalMultilinearSeries.ofScalarsSum _ q = HComplex q
      rw [FormalMultilinearSeries.ofScalars_sum_eq, HComplex_def]
      simp [smul_eq_mul]
    rwa [heq] at h0
  have hball : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
    ext q
    rw [Metric.mem_ball, Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  rw [hball]
  exact hfps.analyticOnNhd

/-- **Proposition 7 (`prop:Hanalytic`, first half — real analyticity)**: `H(q)` is real analytic
on `Set.Ioo (-1) 1`. -/
theorem analyticOnNhd_HReal : AnalyticOnNhd ℝ HReal (Set.Ioo (-1) 1) := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ ((HSeries ℤ).coeff n : ℝ)
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by
      simpa [Real.norm_of_nonneg r.coe_nonneg] using hr1
    have hs : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg] using summable_HComplex_norm hq
    exact p.le_radius_of_summable hs
  have hfps : HasFPowerSeriesOnBall HReal p 0 1 := by
    have h0 := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
    have heq : p.sum = HReal := by
      ext q
      change FormalMultilinearSeries.ofScalarsSum _ q = HReal q
      rw [FormalMultilinearSeries.ofScalars_sum_eq, HReal_def]
      simp [smul_eq_mul]
    rwa [heq] at h0
  have hball : Set.Ioo (-1 : ℝ) 1 = Metric.eball (0 : ℝ) 1 := by
    ext q
    rw [Set.mem_Ioo, Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.dist_eq, sub_zero, abs_lt]
  rw [hball]
  exact hfps.analyticOnNhd

/-! ### 5. Disproof of the Finite Radial Limit Claim of Proposition 7 (`main.tex:1421-1425`) -/

/-- Lower product bound `\prod_{j ≥ 1} (1 + φ⁻¹ q^j) ≤ H(q)` for `0 ≤ q < 1`. -/
theorem goldenRatioProduct_le_HReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    goldenRatioProduct q ≤ HReal q := by
  rw [HReal_eq_eulerProductReal_mul_blockSeparatedEvalReal hq0 hq1,
    ← eulerProductReal_mul_goldenRatioGenProduct hq0 hq1]
  exact mul_le_mul_of_nonneg_left (goldenRatioGenProduct_le_blockSeparatedEvalReal hq0 hq1)
    (eulerProductReal_pos hq0 hq1).le

/-- Upper product bound `H(q) ≤ 2 \prod_{j ≥ 1} (1 + φ⁻¹ q^j)` for `0 ≤ q < 1`. -/
theorem HReal_le_two_mul_goldenRatioProduct {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HReal q ≤ 2 * goldenRatioProduct q := by
  rw [HReal_eq_eulerProductReal_mul_blockSeparatedEvalReal hq0 hq1,
    ← eulerProductReal_mul_goldenRatioGenProduct hq0 hq1,
    show 2 * (eulerProductReal q * goldenRatioGenProduct q) =
      eulerProductReal q * (2 * goldenRatioGenProduct q) by ring]
  exact mul_le_mul_of_nonneg_left
    (blockSeparatedEvalReal_le_two_mul_goldenRatioGenProduct hq0 hq1)
    (eulerProductReal_pos hq0 hq1).le

private theorem one_add_sum_le_prod_one_add {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (N : ℕ) :
    1 + ∑ j ∈ Finset.range N, a j ≤ ∏ j ∈ Finset.range N, (1 + a j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ ↦ ha j
    have haN : 0 ≤ a N := ha N
    nlinarith

/-- Explicit diverging lower bound `1 + φ⁻¹ q / (1 - q) ≤ H(q)` for `0 ≤ q < 1`. -/
theorem one_add_goldenRatio_inv_mul_div_le_HReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 + Real.goldenRatio⁻¹ * q / (1 - q) ≤ HReal q := by
  have hsum : HasSum (fun j : ℕ ↦ Real.goldenRatio⁻¹ * q ^ (j + 1))
      (Real.goldenRatio⁻¹ * q / (1 - q)) := by
    have h0 := hasSum_geometric_of_lt_one hq0 hq1
    have h1 := h0.mul_left (Real.goldenRatio⁻¹ * q)
    convert h1 using 1
    · ext j; rw [pow_succ']; ring
    · rw [div_eq_mul_inv]
  have htend_lhs : Tendsto (fun N ↦ 1 + ∑ j ∈ Finset.range N, Real.goldenRatio⁻¹ * q ^ (j + 1))
      atTop (nhds (1 + Real.goldenRatio⁻¹ * q / (1 - q))) :=
    tendsto_const_nhds.add hsum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)))
      atTop (nhds (goldenRatioProduct q)) :=
    (multipliable_goldenRatioProduct hq0 hq1).hasProd.tendsto_prod_nat
  have hle : 1 + Real.goldenRatio⁻¹ * q / (1 - q) ≤ goldenRatioProduct q :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun N ↦
      one_add_sum_le_prod_one_add
        (fun j ↦ mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (pow_nonneg hq0 _)) N)
  exact hle.trans (goldenRatioProduct_le_HReal hq0 hq1)

/-- Divergence `H(q) → +∞` as `q → 1⁻`, refuting the boundedness and finite-limit claim in
Proposition 7 (`\label{prop:Hanalytic}`, `main.tex:1421-1425`). -/
theorem tendsto_HReal_atTop :
    Tendsto HReal (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hsub : Tendsto (fun q : ℝ ↦ 1 - q) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun q : ℝ ↦ 1 - q) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun q (hq : q < 1) ↦ sub_pos.mpr hq
  have hinv : Tendsto (fun q : ℝ ↦ (1 - q)⁻¹) (nhdsWithin 1 (Set.Iio 1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hnum : Tendsto (fun q : ℝ ↦ Real.goldenRatio⁻¹ * q) (nhdsWithin 1 (Set.Iio 1))
      (nhds Real.goldenRatio⁻¹) := by
    have hc : ContinuousAt (fun q : ℝ ↦ Real.goldenRatio⁻¹ * q) 1 :=
      continuousAt_const.mul continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun q : ℝ ↦ Real.goldenRatio⁻¹ * q / (1 - q))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    simpa only [div_eq_mul_inv] using
      Tendsto.pos_mul_atTop (inv_pos.mpr Real.goldenRatio_pos) hnum hinv
  have hlow : Tendsto (fun q : ℝ ↦ 1 + Real.goldenRatio⁻¹ * q / (1 - q))
      (nhdsWithin 1 (Set.Iio 1)) atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 hdiv
  refine Filter.tendsto_atTop_mono' _ ?_ hlow
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [hmem] with q hq
  exact one_add_goldenRatio_inv_mul_div_le_HReal hq.1.le hq.2

/-- **Formal disproof of Proposition 7 (`prop:Hanalytic`, second half, `main.tex:1421-1425`)**:
`H(q)` admits no finite left-hand limit as `q → 1⁻`. -/
theorem not_tendsto_HReal_nhds :
    ¬ ∃ L : ℝ, Tendsto HReal (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_HReal_atTop L hL

end Papers.arxiv_2511_16580
