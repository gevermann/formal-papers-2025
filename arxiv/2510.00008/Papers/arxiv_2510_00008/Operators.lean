module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "A Universal Space of
   Arithmetic Functions:The Banach--Hilbert Hybrid Space U", arXiv:2510.00008 (v1),
   https://arxiv.org/abs/2510.00008. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Papers.arxiv_2510_00008.LogWeightedSpace

import Mathlib.Analysis.PSeries

/-!
# Bounded Linear Operators on the Logarithmically Weighted Space `LogWeightedSpaceU`

This module formalizes Section 4 of Es-said En-naoui, *A Universal Space of Arithmetic Functions:
The Banach--Hilbert Hybrid Space U* (`arXiv:2510.00008v1`):

* Definition 4.1 & Proposition 4.2: pointwise multiplication `pointwiseMul f g` and the bounded
  linear multiplier operator `pointwiseMulOp g hg` on `LogWeightedSpaceU 𝕜` for bounded `g`,
  satisfying `‖pointwiseMulOp g hg‖ ≤ ⨆ n, ‖g n‖`.
* Definition 4.3 & Proposition 4.4 (repaired): Dirichlet convolution
  `(f : ArithmeticFunction 𝕜) * g` under the support-restricted divisor-weight bound
  `∑ d ∈ n.divisors with g d ≠ 0, logWeight (n / d) * logWeight d ≤ C * logWeight n`
  (`memLogWeightedSpaceU_mul_of_support_divisor_bound`, `dirichletConvOfSupportBound`,
  `norm_dirichletConvOfSupportBound_le`, and non-vacuity witness
  `exists_nondegenerate_support_divisor_bound`), the bounded linear convolution operator
  `dirichletMulOp g hg` for finitely supported `g` (`norm_dirichletMulOp_le`,
  `norm_dirichletMulOp_apply_le_divisorBound`, `sum_divisors_logWeight_le_of_le`), and the
  bounded linear $\ell^1$ Dirichlet convolution operator `dirichletConvL1Op g hg` for
  `Summable (fun d : ℕ ↦ ‖g d‖)` (`norm_mul_apply_le_of_summable`,
  `memLogWeightedSpaceU_mul_of_summable`, `norm_dirichletConvL1Op_le`, and infinite-support
  non-vacuity witness `exists_nondegenerate_summable_dirichletMultiplier`).
* Definition 4.5 & Proposition 4.6: the shift operators `shiftOp 𝕜 k` on `LogWeightedSpaceU 𝕜`,
  boundedness of the weight ratios `logWeight (n + k) / logWeight n` (`bddAbove_shiftRatio`), and
  the operator norm bound `‖shiftOp 𝕜 k‖ ≤ shiftConst k`.
* Definition 4.7 & Proposition 4.8: the Cesàro averaging operators `cesaroOp 𝕜 N` on
  `LogWeightedSpaceU 𝕜`, boundedness of the averaged weight ratios (`bddAbove_cesaroRatio`), and
  the operator norm bound `‖cesaroOp 𝕜 N‖ ≤ cesaroConst N` for `0 < N`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_00008

/-! ### Definition 4.1 & Proposition 4.2: Pointwise Multiplication -/

section PointwiseMultiplication

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Definition 4.1: pointwise product `(f · g)(n) = f(n) g(n)` of two arithmetic functions. -/
@[expose] def pointwiseMul (f g : ArithmeticFunction 𝕜) : ArithmeticFunction 𝕜 :=
  ⟨fun n ↦ f n * g n, by simp⟩

theorem pointwiseMul_def (f g : ArithmeticFunction 𝕜) :
    pointwiseMul f g = ⟨fun n ↦ f n * g n, by simp⟩ :=
  rfl

@[simp]
theorem pointwiseMul_apply (f g : ArithmeticFunction 𝕜) (n : ℕ) :
    pointwiseMul f g n = f n * g n :=
  rfl

/-- Any bounded arithmetic function `g` (`sup_n ‖g n‖ < ∞`) belongs to `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_of_bddAbove {g : ArithmeticFunction 𝕜}
    (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) :
    MemLogWeightedSpaceU g := by
  let B : ℝ := ⨆ n : ℕ, ‖g n‖
  have hB : 0 ≤ B := le_trans (norm_nonneg (g 0)) (le_ciSup hg 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B / Real.log 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc
    ‖g n‖ / logWeight n ≤ B / logWeight n :=
      div_le_div_of_nonneg_right (le_ciSup hg n) (logWeight_nonneg n)
    _ ≤ B / Real.log 2 :=
      div_le_div_of_nonneg_left hB hlog2 (logWeight_ge_log_two n)

/-- Pointwise multiplication by a bounded arithmetic function preserves `MemLogWeightedSpaceU`. -/
theorem memLogWeightedSpaceU_pointwiseMul_of_bddAbove {f g : ArithmeticFunction 𝕜}
    (hf : MemLogWeightedSpaceU f) (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) :
    MemLogWeightedSpaceU (pointwiseMul f g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  have hCf0 : 0 ≤ Cf := by
    have h0 : ‖f 0‖ / logWeight 0 ≤ Cf := hCf ⟨0, rfl⟩
    exact le_trans (div_nonneg (norm_nonneg _) (logWeight_nonneg 0)) h0
  refine ⟨Cf * Cg, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [pointwiseMul_apply, norm_mul, mul_div_right_comm]
  exact mul_le_mul (hCf ⟨n, rfl⟩) (hCg ⟨n, rfl⟩) (norm_nonneg _) hCf0

/-- Proposition 4.2: the pointwise multiplication operator `M_g : f ↦ f · g` as a bounded linear
operator on `LogWeightedSpaceU 𝕜` for bounded `g`. -/
@[expose] noncomputable def pointwiseMulOp (g : ArithmeticFunction 𝕜)
    (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) :
    LogWeightedSpaceU 𝕜 →L[𝕜] LogWeightedSpaceU 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LogWeightedSpaceU.ofMem (pointwiseMul (f : ArithmeticFunction 𝕜) g)
        (memLogWeightedSpaceU_pointwiseMul_of_bddAbove f.coe_memLogWeightedSpaceU hg)
      map_add' := fun f₁ f₂ ↦ by
        ext n
        simp [pointwiseMul_apply, add_mul]
      map_smul' := fun c f ↦ by
        ext n
        simp [pointwiseMul_apply, mul_assoc] }
    (⨆ n : ℕ, ‖g n‖)
    fun f ↦ by
      refine norm_le_of_forall fun n ↦ ?_
      change ‖f n * g n‖ ≤ (⨆ m : ℕ, ‖g m‖) * ‖f‖ * logWeight n
      rw [norm_mul]
      calc
        ‖f n‖ * ‖g n‖ ≤ (‖f‖ * logWeight n) * (⨆ m : ℕ, ‖g m‖) :=
          mul_le_mul (norm_apply_le f n) (le_ciSup hg n) (norm_nonneg _)
            (mul_nonneg (norm_nonneg f) (logWeight_nonneg n))
        _ = (⨆ m : ℕ, ‖g m‖) * ‖f‖ * logWeight n := by ring

@[simp]
theorem pointwiseMulOp_apply (g : ArithmeticFunction 𝕜)
    (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    pointwiseMulOp g hg f n = f n * g n :=
  rfl

/-- Proposition 4.2: pointwise norm bound `‖M_g f‖ ≤ (sup_n ‖g n‖) * ‖f‖`. -/
theorem norm_pointwiseMulOp_apply_le (g : ArithmeticFunction 𝕜)
    (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) (f : LogWeightedSpaceU 𝕜) :
    ‖pointwiseMulOp g hg f‖ ≤ (⨆ n : ℕ, ‖g n‖) * ‖f‖ := by
  refine norm_le_of_forall fun n ↦ ?_
  rw [pointwiseMulOp_apply, norm_mul]
  calc
    ‖f n‖ * ‖g n‖ ≤ (‖f‖ * logWeight n) * (⨆ m : ℕ, ‖g m‖) :=
      mul_le_mul (norm_apply_le f n) (le_ciSup hg n) (norm_nonneg _)
        (mul_nonneg (norm_nonneg f) (logWeight_nonneg n))
    _ = (⨆ m : ℕ, ‖g m‖) * ‖f‖ * logWeight n := by ring

/-- Proposition 4.2: operator norm bound `‖M_g‖ ≤ sup_n ‖g n‖`. -/
theorem norm_pointwiseMulOp_le (g : ArithmeticFunction 𝕜)
    (hg : BddAbove (Set.range fun n : ℕ ↦ ‖g n‖)) :
    ‖pointwiseMulOp g hg‖ ≤ ⨆ n : ℕ, ‖g n‖ := by
  have hB : 0 ≤ ⨆ n : ℕ, ‖g n‖ := le_trans (norm_nonneg (g 0)) (le_ciSup hg 0)
  exact ContinuousLinearMap.opNorm_le_bound _ hB (norm_pointwiseMulOp_apply_le g hg)

end PointwiseMultiplication

/-! ### Definition 4.3 & Proposition 4.4: Dirichlet Convolution -/

section DirichletConvolution

section

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem norm_mul_apply_le_of_support_divisor_bound
    (f g : LogWeightedSpaceU 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
      ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n)
    (n : ℕ) :
    ‖((f : ArithmeticFunction 𝕜) * (g : ArithmeticFunction 𝕜)) n‖ ≤
      (C * ‖f‖ * ‖g‖) * logWeight n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg f)) (norm_nonneg g))
      (logWeight_nonneg 0)
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun d k ↦ (f : ArithmeticFunction 𝕜) d *
        (g : ArithmeticFunction 𝕜) k)]
    have hfilter : ∑ d ∈ n.divisors, (f : ArithmeticFunction 𝕜) (n / d) *
          (g : ArithmeticFunction 𝕜) d =
        ∑ d ∈ n.divisors with g d ≠ 0, (f : ArithmeticFunction 𝕜) (n / d) *
          (g : ArithmeticFunction 𝕜) d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hmem ↦ ?_
      have hgd : g d = 0 := not_ne_iff.mp fun hne ↦ hmem (Finset.mem_filter.mpr ⟨hd, hne⟩)
      rw [coe_apply, coe_apply, hgd, mul_zero]
    rw [hfilter]
    have hDiv' : ∑ d ∈ n.divisors with g d ≠ 0, logWeight (n / d) * logWeight d ≤
        C * logWeight n :=
      hDiv n hn _ fun d hd ↦ Finset.mem_filter.mp hd
    calc
      ‖∑ d ∈ n.divisors with g d ≠ 0, f (n / d) * g d‖
          ≤ ∑ d ∈ n.divisors with g d ≠ 0, ‖f (n / d) * g d‖ := norm_sum_le _ _
      _ = ∑ d ∈ n.divisors with g d ≠ 0, ‖f (n / d)‖ * ‖g d‖ := by
        refine Finset.sum_congr rfl fun d _ ↦ norm_mul _ _
      _ ≤ ∑ d ∈ n.divisors with g d ≠ 0,
            (‖f‖ * logWeight (n / d)) * (‖g‖ * logWeight d) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        exact mul_le_mul (norm_apply_le f (n / d)) (norm_apply_le g d) (norm_nonneg _)
          (mul_nonneg (norm_nonneg f) (logWeight_nonneg (n / d)))
      _ = ‖f‖ * ‖g‖ * ∑ d ∈ n.divisors with g d ≠ 0, logWeight (n / d) * logWeight d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ ‖f‖ * ‖g‖ * (C * logWeight n) :=
        mul_le_mul_of_nonneg_left hDiv' (mul_nonneg (norm_nonneg f) (norm_nonneg g))
      _ = (C * ‖f‖ * ‖g‖) * logWeight n := by ring

/-- Proposition 4.4 (repaired, support-restricted bound): if `f, g ∈ LogWeightedSpaceU 𝕜` and
`0 ≤ C` satisfy `∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n` for every `n ≥ 1`
and every finset `S` of divisors `d ∣ n` with `g d ≠ 0`, then `(f : ArithmeticFunction 𝕜) * g`
belongs to `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_mul_of_support_divisor_bound
    (f g : LogWeightedSpaceU 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
      ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n) :
    MemLogWeightedSpaceU ((f : ArithmeticFunction 𝕜) * (g : ArithmeticFunction 𝕜)) := by
  refine ⟨C * ‖f‖ * ‖g‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (logWeight_pos n)).mpr
    (norm_mul_apply_le_of_support_divisor_bound f g hC hDiv n)

/-- Proposition 4.4 (repaired, support-restricted bound): the Dirichlet convolution `f * g` in
`LogWeightedSpaceU 𝕜` under a support-restricted logarithmic divisor-weight sum bound. -/
noncomputable def dirichletConvOfSupportBound
    (f g : LogWeightedSpaceU 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
      ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n) :
    LogWeightedSpaceU 𝕜 :=
  LogWeightedSpaceU.ofMem ((f : ArithmeticFunction 𝕜) * (g : ArithmeticFunction 𝕜))
    (memLogWeightedSpaceU_mul_of_support_divisor_bound f g C hC hDiv)

@[simp]
theorem dirichletConvOfSupportBound_apply
    (f g : LogWeightedSpaceU 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
      ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n)
    (n : ℕ) :
    dirichletConvOfSupportBound f g C hC hDiv n =
      ((f : ArithmeticFunction 𝕜) * (g : ArithmeticFunction 𝕜)) n := by
  rfl

/-- Proposition 4.4 (repaired, support-restricted bound): norm bound
`‖dirichletConvOfSupportBound f g C hC hDiv‖ ≤ C * ‖f‖ * ‖g‖`. -/
theorem norm_dirichletConvOfSupportBound_le
    (f g : LogWeightedSpaceU 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
      ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n) :
    ‖dirichletConvOfSupportBound f g C hC hDiv‖ ≤ C * ‖f‖ * ‖g‖ :=
  norm_le_of_forall fun n ↦ norm_mul_apply_le_of_support_divisor_bound f g hC hDiv n

/-- Restricted logarithmic divisor-weight sum bound: for `1 ≤ n`, summing
`logWeight d * logWeight (n / d)` over divisors `d ≤ M` is bounded by
`((M : ℝ) * logWeight M) * logWeight n`. -/
theorem sum_divisors_logWeight_le_of_le (M n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors with d ≤ M, logWeight d * logWeight (n / d) ≤
      ((M : ℝ) * logWeight M) * logWeight n := by
  have hsub : {d ∈ n.divisors | d ≤ M} ⊆ Finset.Icc 1 M := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩
  have hcard : ({d ∈ n.divisors | d ≤ M}.card : ℝ) ≤ (M : ℝ) := by
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact Nat.cast_le.mpr hc
  calc
    ∑ d ∈ n.divisors with d ≤ M, logWeight d * logWeight (n / d)
        ≤ ∑ _d ∈ n.divisors with _d ≤ M, logWeight M * logWeight n := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      exact mul_le_mul (logWeight_mono hd.2) (logWeight_mono (Nat.div_le_self n d))
        (logWeight_nonneg _) (logWeight_nonneg M)
    _ = ({d ∈ n.divisors | d ≤ M}.card : ℝ) * (logWeight M * logWeight n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (logWeight M * logWeight n) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (logWeight_nonneg M) (logWeight_nonneg n))
    _ = ((M : ℝ) * logWeight M) * logWeight n := by ring

theorem norm_mul_apply_le_of_finiteSupport (f : LogWeightedSpaceU 𝕜)
    {g : ArithmeticFunction 𝕜} {M : ℕ} (hM : ∀ d : ℕ, M < d → g d = 0) (n : ℕ) :
    ‖((f : ArithmeticFunction 𝕜) * g) n‖ ≤
      (∑ d ∈ Finset.Icc 1 M, ‖g d‖) * ‖f‖ * logWeight n := by
  have hB : 0 ≤ ∑ d ∈ Finset.Icc 1 M, ‖g d‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hB (norm_nonneg f)) (logWeight_nonneg 0)
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun d k ↦ (f : ArithmeticFunction 𝕜) d * g k)]
    have hfilter : ∑ d ∈ n.divisors, (f : ArithmeticFunction 𝕜) (n / d) * g d =
        ∑ d ∈ n.divisors with d ≤ M, (f : ArithmeticFunction 𝕜) (n / d) * g d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd ↦ ?_
      have hgt : M < d := Nat.lt_of_not_ge fun hle ↦ hd (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
      rw [hM d hgt, mul_zero]
    rw [hfilter]
    have hsub : {d ∈ n.divisors | d ≤ M} ⊆ Finset.Icc 1 M := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩
    calc
      ‖∑ d ∈ n.divisors with d ≤ M, f (n / d) * g d‖
          ≤ ∑ d ∈ n.divisors with d ≤ M, ‖f (n / d) * g d‖ := norm_sum_le _ _
      _ = ∑ d ∈ n.divisors with d ≤ M, ‖f (n / d)‖ * ‖g d‖ := by
        refine Finset.sum_congr rfl fun d _ ↦ norm_mul _ _
      _ ≤ ∑ d ∈ n.divisors with d ≤ M, (‖f‖ * logWeight n) * ‖g d‖ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have hfn : ‖f (n / d)‖ ≤ ‖f‖ * logWeight n :=
          (norm_apply_le f (n / d)).trans
            (mul_le_mul_of_nonneg_left (logWeight_mono (Nat.div_le_self n d)) (norm_nonneg f))
        exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
      _ = (‖f‖ * logWeight n) * ∑ d ∈ n.divisors with d ≤ M, ‖g d‖ := by
        rw [Finset.mul_sum]
      _ ≤ (‖f‖ * logWeight n) * ∑ d ∈ Finset.Icc 1 M, ‖g d‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg f) (logWeight_nonneg n))
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = (∑ d ∈ Finset.Icc 1 M, ‖g d‖) * ‖f‖ * logWeight n := by ring

/-- Dirichlet convolution with any finitely supported arithmetic function `g` maps
`LogWeightedSpaceU 𝕜` into `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_mul_of_finiteSupport (f : LogWeightedSpaceU 𝕜)
    {g : ArithmeticFunction 𝕜} {M : ℕ} (hM : ∀ d : ℕ, M < d → g d = 0) :
    MemLogWeightedSpaceU ((f : ArithmeticFunction 𝕜) * g) := by
  refine ⟨(∑ d ∈ Finset.Icc 1 M, ‖g d‖) * ‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (logWeight_pos n)).mpr (norm_mul_apply_le_of_finiteSupport f hM n)

/-- Bounded linear Dirichlet convolution operator `f ↦ f * g` on `LogWeightedSpaceU 𝕜` for any
finitely supported arithmetic function `g`. -/
@[expose] noncomputable def dirichletMulOp (g : ArithmeticFunction 𝕜)
    (hg : ∃ M : ℕ, ∀ d : ℕ, M < d → g d = 0) :
    LogWeightedSpaceU 𝕜 →L[𝕜] LogWeightedSpaceU 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LogWeightedSpaceU.ofMem ((f : ArithmeticFunction 𝕜) * g)
        (memLogWeightedSpaceU_mul_of_finiteSupport f (Classical.choose_spec hg))
      map_add' := fun f₁ f₂ ↦ by
        ext n
        simp [add_mul]
      map_smul' := fun c f ↦ by
        ext n
        simp }
    (∑ d ∈ Finset.Icc 1 (Classical.choose hg), ‖g d‖)
    fun f ↦ norm_le_of_forall fun n ↦
      norm_mul_apply_le_of_finiteSupport f (Classical.choose_spec hg) n

@[simp]
theorem dirichletMulOp_apply (g : ArithmeticFunction 𝕜)
    (hg : ∃ M : ℕ, ∀ d : ℕ, M < d → g d = 0) (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    dirichletMulOp g hg f n = ((f : ArithmeticFunction 𝕜) * g) n :=
  rfl

/-- Norm bound `‖dirichletMulOp g hg f‖ ≤ (∑ d ∈ Icc 1 M, ‖g d‖) * ‖f‖` for any support bound
`M` of `g`. -/
theorem norm_dirichletMulOp_apply_le (g : ArithmeticFunction 𝕜)
    (hg : ∃ M : ℕ, ∀ d : ℕ, M < d → g d = 0) {M : ℕ} (hM : ∀ d : ℕ, M < d → g d = 0)
    (f : LogWeightedSpaceU 𝕜) :
    ‖dirichletMulOp g hg f‖ ≤ (∑ d ∈ Finset.Icc 1 M, ‖g d‖) * ‖f‖ :=
  norm_le_of_forall fun n ↦ norm_mul_apply_le_of_finiteSupport f hM n

/-- Operator norm bound `‖dirichletMulOp g hg‖ ≤ ∑ d ∈ Icc 1 M, ‖g d‖` for any support bound
`M` of `g`. -/
theorem norm_dirichletMulOp_le (g : ArithmeticFunction 𝕜)
    (hg : ∃ M : ℕ, ∀ d : ℕ, M < d → g d = 0) {M : ℕ} (hM : ∀ d : ℕ, M < d → g d = 0) :
    ‖dirichletMulOp g hg‖ ≤ ∑ d ∈ Finset.Icc 1 M, ‖g d‖ := by
  have hB : 0 ≤ ∑ d ∈ Finset.Icc 1 M, ‖g d‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact ContinuousLinearMap.opNorm_le_bound _ hB (norm_dirichletMulOp_apply_le g hg hM)

/-- Divisor-weight norm bound `‖f * g‖ ≤ (M * logWeight M) * ‖f‖ * ‖g‖` when
`g ∈ LogWeightedSpaceU 𝕜` is supported on `d ≤ M`. -/
theorem norm_dirichletMulOp_apply_le_divisorBound (f g : LogWeightedSpaceU 𝕜) {M : ℕ}
    (hM : ∀ d : ℕ, M < d → g d = 0) :
    ‖dirichletMulOp (g : ArithmeticFunction 𝕜) ⟨M, hM⟩ f‖ ≤
      ((M : ℝ) * logWeight M) * ‖f‖ * ‖g‖ := by
  refine norm_le_of_forall fun n ↦ ?_
  rw [dirichletMulOp_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero]
    have hM0 : 0 ≤ (M : ℝ) * logWeight M :=
      mul_nonneg (Nat.cast_nonneg M) (logWeight_nonneg M)
    exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (norm_nonneg f)) (norm_nonneg g))
      (logWeight_nonneg 0)
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun d k ↦ (f : ArithmeticFunction 𝕜) d *
        (g : ArithmeticFunction 𝕜) k)]
    have hfilter : ∑ d ∈ n.divisors, (f : ArithmeticFunction 𝕜) (n / d) *
          (g : ArithmeticFunction 𝕜) d =
        ∑ d ∈ n.divisors with d ≤ M, (f : ArithmeticFunction 𝕜) (n / d) *
          (g : ArithmeticFunction 𝕜) d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd ↦ ?_
      have hgt : M < d := Nat.lt_of_not_ge fun hle ↦ hd (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
      rw [coe_apply, coe_apply, hM d hgt, mul_zero]
    rw [hfilter]
    calc
      ‖∑ d ∈ n.divisors with d ≤ M, f (n / d) * g d‖
          ≤ ∑ d ∈ n.divisors with d ≤ M, ‖f (n / d) * g d‖ := norm_sum_le _ _
      _ = ∑ d ∈ n.divisors with d ≤ M, ‖f (n / d)‖ * ‖g d‖ := by
        refine Finset.sum_congr rfl fun d _ ↦ norm_mul _ _
      _ ≤ ∑ d ∈ n.divisors with d ≤ M,
            (‖f‖ * logWeight (n / d)) * (‖g‖ * logWeight d) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        exact mul_le_mul (norm_apply_le f (n / d)) (norm_apply_le g d) (norm_nonneg _)
          (mul_nonneg (norm_nonneg f) (logWeight_nonneg (n / d)))
      _ = ‖f‖ * ‖g‖ * ∑ d ∈ n.divisors with d ≤ M, logWeight d * logWeight (n / d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ ‖f‖ * ‖g‖ * (((M : ℝ) * logWeight M) * logWeight n) :=
        mul_le_mul_of_nonneg_left (sum_divisors_logWeight_le_of_le M n hn)
          (mul_nonneg (norm_nonneg f) (norm_nonneg g))
      _ = ((M : ℝ) * logWeight M) * ‖f‖ * ‖g‖ * logWeight n := by ring

/-- Pointwise weighted bound for Dirichlet convolution with an `ℓ¹`-summable arithmetic
multiplier `g`. -/
theorem norm_mul_apply_le_of_summable (f : LogWeightedSpaceU 𝕜)
    {g : ArithmeticFunction 𝕜} (hg : Summable fun d : ℕ ↦ ‖g d‖) (n : ℕ) :
    ‖((f : ArithmeticFunction 𝕜) * g) n‖ ≤ (∑' d : ℕ, ‖g d‖) * ‖f‖ * logWeight n := by
  have hB : 0 ≤ ∑' d : ℕ, ‖g d‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hB (norm_nonneg f)) (logWeight_nonneg 0)
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun d k ↦ (f : ArithmeticFunction 𝕜) d * g k)]
    calc
      ‖∑ d ∈ n.divisors, f (n / d) * g d‖
          ≤ ∑ d ∈ n.divisors, ‖f (n / d) * g d‖ := norm_sum_le _ _
      _ = ∑ d ∈ n.divisors, ‖f (n / d)‖ * ‖g d‖ := by
        refine Finset.sum_congr rfl fun d _ ↦ norm_mul _ _
      _ ≤ ∑ d ∈ n.divisors, (‖f‖ * logWeight n) * ‖g d‖ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have hfn : ‖f (n / d)‖ ≤ ‖f‖ * logWeight n :=
          (norm_apply_le f (n / d)).trans
            (mul_le_mul_of_nonneg_left (logWeight_mono (Nat.div_le_self n d)) (norm_nonneg f))
        exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
      _ = (‖f‖ * logWeight n) * ∑ d ∈ n.divisors, ‖g d‖ := by
        rw [Finset.mul_sum]
      _ ≤ (‖f‖ * logWeight n) * ∑' d : ℕ, ‖g d‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg f) (logWeight_nonneg n))
        exact hg.sum_le_tsum n.divisors fun _ _ ↦ norm_nonneg _
      _ = (∑' d : ℕ, ‖g d‖) * ‖f‖ * logWeight n := by ring

/-- Dirichlet convolution with any `ℓ¹`-summable arithmetic function `g` maps
`LogWeightedSpaceU 𝕜` into `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_mul_of_summable (f : LogWeightedSpaceU 𝕜)
    {g : ArithmeticFunction 𝕜} (hg : Summable fun d : ℕ ↦ ‖g d‖) :
    MemLogWeightedSpaceU ((f : ArithmeticFunction 𝕜) * g) := by
  refine ⟨(∑' d : ℕ, ‖g d‖) * ‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (logWeight_pos n)).mpr (norm_mul_apply_le_of_summable f hg n)

/-- Proposition 4.4 (repaired, `ℓ¹` multiplier): bounded linear Dirichlet convolution operator
`f ↦ f * g` on `LogWeightedSpaceU 𝕜` for any arithmetic function `g` with
`∑' d, ‖g d‖ < ∞`. -/
noncomputable def dirichletConvL1Op (g : ArithmeticFunction 𝕜)
    (hg : Summable fun d : ℕ ↦ ‖g d‖) :
    LogWeightedSpaceU 𝕜 →L[𝕜] LogWeightedSpaceU 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LogWeightedSpaceU.ofMem ((f : ArithmeticFunction 𝕜) * g)
        (memLogWeightedSpaceU_mul_of_summable f hg)
      map_add' := fun f₁ f₂ ↦ by
        ext n
        simp [add_mul]
      map_smul' := fun c f ↦ by
        ext n
        simp }
    (∑' d : ℕ, ‖g d‖)
    fun f ↦ norm_le_of_forall fun n ↦ norm_mul_apply_le_of_summable f hg n

@[simp]
theorem dirichletConvL1Op_apply (g : ArithmeticFunction 𝕜)
    (hg : Summable fun d : ℕ ↦ ‖g d‖) (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    dirichletConvL1Op g hg f n = ((f : ArithmeticFunction 𝕜) * g) n := by
  rfl

/-- Norm bound `‖dirichletConvL1Op g hg f‖ ≤ (∑' d : ℕ, ‖g d‖) * ‖f‖`. -/
theorem norm_dirichletConvL1Op_apply_le (g : ArithmeticFunction 𝕜)
    (hg : Summable fun d : ℕ ↦ ‖g d‖) (f : LogWeightedSpaceU 𝕜) :
    ‖dirichletConvL1Op g hg f‖ ≤ (∑' d : ℕ, ‖g d‖) * ‖f‖ :=
  norm_le_of_forall fun n ↦ norm_mul_apply_le_of_summable f hg n

/-- Operator norm bound `‖dirichletConvL1Op g hg‖ ≤ ∑' d : ℕ, ‖g d‖`. -/
theorem norm_dirichletConvL1Op_le (g : ArithmeticFunction 𝕜)
    (hg : Summable fun d : ℕ ↦ ‖g d‖) :
    ‖dirichletConvL1Op g hg‖ ≤ ∑' d : ℕ, ‖g d‖ := by
  have hB : 0 ≤ ∑' d : ℕ, ‖g d‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  exact ContinuousLinearMap.opNorm_le_bound _ hB (norm_dirichletConvL1Op_apply_le g hg)

end

/-- Non-vacuity witness for `dirichletConvOfSupportBound`: exhibits nonzero elements
`f, g : LogWeightedSpaceU 𝕜` with `(f : ArithmeticFunction 𝕜) * g ≠ 0` and `0 < C` satisfying
the support-restricted logarithmic divisor-weight sum bound. -/
theorem exists_nondegenerate_support_divisor_bound (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (f g : LogWeightedSpaceU 𝕜) (C : ℝ),
      f ≠ 0 ∧ g ≠ 0 ∧ (f : ArithmeticFunction 𝕜) * g ≠ 0 ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ n.divisors ∧ g d ≠ 0) →
        ∑ d ∈ S, logWeight (n / d) * logWeight d ≤ C * logWeight n := by
  let u : ArithmeticFunction 𝕜 := ⟨fun n ↦ if n = 1 ∨ n = 2 then 1 else 0, by simp⟩
  have hu_mem : MemLogWeightedSpaceU u := by
    refine ⟨1 / Real.log 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [u, ArithmeticFunction.coe_mk]
    split_ifs
    · rw [norm_one]
      exact div_le_div_of_nonneg_left zero_le_one (Real.log_pos (by norm_num))
        (logWeight_ge_log_two n)
    · rw [norm_zero, zero_div]
      exact div_nonneg zero_le_one (Real.log_pos (by norm_num)).le
  let f : LogWeightedSpaceU 𝕜 := LogWeightedSpaceU.ofMem u hu_mem
  have hf1 : f 1 = 1 := by
    change u 1 = 1
    simp [u]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f 1 = 0 := by rw [h0, zero_apply]
    rw [hf1] at h1
    exact one_ne_zero h1
  have hmul1 : ((f : ArithmeticFunction 𝕜) * (f : ArithmeticFunction 𝕜)) 1 = 1 := by
    rw [coe_ofMem, ArithmeticFunction.mul_apply]
    simp [u]
  have hmul_ne : (f : ArithmeticFunction 𝕜) * (f : ArithmeticFunction 𝕜) ≠ 0 := by
    intro h0
    have h1 : ((f : ArithmeticFunction 𝕜) * (f : ArithmeticFunction 𝕜)) 1 = 0 := by
      rw [h0, _root_.zero_apply]
    rw [hmul1] at h1
    exact one_ne_zero h1
  have hC : 0 < (2 : ℝ) * logWeight 2 := mul_pos (by norm_num) (logWeight_pos 2)
  refine ⟨f, f, (2 : ℝ) * logWeight 2, hf_ne, hf_ne, hmul_ne, hC, fun n hn S hS ↦ ?_⟩
  have hsub : S ⊆ n.divisors.filter (fun d ↦ d ≤ 2) := by
    intro d hd
    have hmem := hS d hd
    rw [Finset.mem_filter]
    refine ⟨hmem.1, ?_⟩
    have hfd : (if d = 1 ∨ d = 2 then (1 : 𝕜) else 0) ≠ 0 := hmem.2
    by_contra hgt
    have hnot : ¬ (d = 1 ∨ d = 2) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hfd
    exact hfd rfl
  calc
    ∑ d ∈ S, logWeight (n / d) * logWeight d
        ≤ ∑ d ∈ n.divisors with d ≤ 2, logWeight (n / d) * logWeight d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
        mul_nonneg (logWeight_nonneg _) (logWeight_nonneg _)
    _ = ∑ d ∈ n.divisors with d ≤ 2, logWeight d * logWeight (n / d) := by
      refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    _ ≤ ((2 : ℝ) * logWeight 2) * logWeight n := sum_divisors_logWeight_le_of_le 2 n hn

/-- Infinite-support non-vacuity witness for `dirichletConvL1Op`: exhibits an arithmetic
function `g` with `∑' d, ‖g d‖ < ∞` that is strictly nonzero at every `n ≥ 1`. -/
theorem exists_nondegenerate_summable_dirichletMultiplier (𝕜 : Type*) [RCLike 𝕜] :
    ∃ g : ArithmeticFunction 𝕜,
      Summable (fun d : ℕ ↦ ‖g d‖) ∧ ∀ n : ℕ, 1 ≤ n → g n ≠ 0 := by
  let g : ArithmeticFunction 𝕜 :=
    ⟨fun n ↦ if n = 0 then 0 else ((n : 𝕜) ^ 2)⁻¹, by simp⟩
  refine ⟨g, ?_, ?_⟩
  · have heq : (fun d : ℕ ↦ ‖g d‖) = fun d : ℕ ↦ 1 / (d : ℝ) ^ 2 := by
      funext d
      rcases eq_or_ne d 0 with rfl | hd
      · simp [g]
      · simp [g, hd, norm_inv, norm_pow, one_div]
    rw [heq]
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [g, ArithmeticFunction.coe_mk]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hn0 h)]
    exact inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn0))

end DirichletConvolution

/-! ### Definition 4.5 & Proposition 4.6: Shift Operators -/

section ShiftOperators

/-- Definition 4.5: the `k`-shift `(S_k f)(n) = f(n + k)` for `n ≥ 1` (and `0` at `n = 0`) of an
arithmetic function `f`. -/
@[expose] def shiftArith {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : ArithmeticFunction 𝕜) :
    ArithmeticFunction 𝕜 :=
  ⟨fun n ↦ if n = 0 then 0 else f (n + k), rfl⟩

theorem shiftArith_def {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : ArithmeticFunction 𝕜) :
    shiftArith k f = ⟨fun n ↦ if n = 0 then 0 else f (n + k), rfl⟩ :=
  rfl

@[simp]
theorem shiftArith_zero {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : ArithmeticFunction 𝕜) :
    shiftArith k f 0 = 0 :=
  rfl

@[simp]
theorem shiftArith_apply_of_pos {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : ArithmeticFunction 𝕜)
    {n : ℕ} (hn : 0 < n) :
    shiftArith k f n = f (n + k) :=
  ite_eq_right_iff.mpr fun h0 ↦ False.elim (Nat.pos_iff_ne_zero.mp hn h0)

/-- Upper bound for the logarithmic weight ratio `logWeight (n + k) / logWeight n` over `n : ℕ+`. -/
theorem bddAbove_shiftRatio (k : ℕ) :
    BddAbove (Set.range fun n : ℕ+ ↦ logWeight ((n : ℕ) + k) / logWeight (n : ℕ)) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1k_pos : (0 : ℝ) < 1 + (k : ℝ) := by linarith
  have hlog1k : 0 ≤ Real.log (1 + (k : ℝ)) := Real.log_nonneg (by linarith)
  refine ⟨1 + Real.log (1 + (k : ℝ)) / logWeight 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := Nat.one_le_cast.mpr n.2
  have hw_pos : 0 < logWeight (n : ℕ) := logWeight_pos (n : ℕ)
  have hw_sum : logWeight ((n : ℕ) + k) ≤ Real.log (1 + (k : ℝ)) + logWeight (n : ℕ) := by
    rw [logWeight_def, logWeight_def, ← Real.log_mul h1k_pos.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  calc
    logWeight ((n : ℕ) + k) / logWeight (n : ℕ)
        ≤ (Real.log (1 + (k : ℝ)) + logWeight (n : ℕ)) / logWeight (n : ℕ) :=
      div_le_div_of_nonneg_right hw_sum hw_pos.le
    _ = Real.log (1 + (k : ℝ)) / logWeight (n : ℕ) + 1 := by
      rw [add_div, div_self hw_pos.ne']
    _ ≤ Real.log (1 + (k : ℝ)) / logWeight 1 + 1 := by
      gcongr
      · exact logWeight_pos 1
      · exact logWeight_mono n.2
    _ = 1 + Real.log (1 + (k : ℝ)) / logWeight 1 := add_comm _ _

/-- Proposition 4.6: the shift norm constant `C_k = sup_{n ≥ 1} log(2 + n + k) / log(2 + n)`. -/
@[expose] noncomputable def shiftConst (k : ℕ) : ℝ :=
  ⨆ n : ℕ+, logWeight ((n : ℕ) + k) / logWeight (n : ℕ)

theorem shiftConst_def (k : ℕ) :
    shiftConst k = ⨆ n : ℕ+, logWeight ((n : ℕ) + k) / logWeight (n : ℕ) :=
  rfl

theorem shiftConst_nonneg (k : ℕ) : 0 ≤ shiftConst k := by
  have h1 : 0 ≤ logWeight ((1 : ℕ+) + k) / logWeight (1 : ℕ+) :=
    div_nonneg (logWeight_nonneg _) (logWeight_nonneg _)
  exact le_trans h1 (le_ciSup (bddAbove_shiftRatio k) 1)

theorem norm_shiftArith_apply_le {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : LogWeightedSpaceU 𝕜)
    (n : ℕ) :
    ‖shiftArith k (f : ArithmeticFunction 𝕜) n‖ ≤ (shiftConst k * ‖f‖) * logWeight n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [shiftArith_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (shiftConst_nonneg k) (norm_nonneg f)) (logWeight_nonneg 0)
  · rw [shiftArith_apply_of_pos k _ hn]
    let m : ℕ+ := ⟨n, hn⟩
    have hratio : logWeight (n + k) ≤ shiftConst k * logWeight n :=
      (div_le_iff₀ (logWeight_pos n)).mp (le_ciSup (bddAbove_shiftRatio k) m)
    calc
      ‖f (n + k)‖ ≤ ‖f‖ * logWeight (n + k) := norm_apply_le f (n + k)
      _ ≤ ‖f‖ * (shiftConst k * logWeight n) :=
        mul_le_mul_of_nonneg_left hratio (norm_nonneg f)
      _ = (shiftConst k * ‖f‖) * logWeight n := by ring

/-- Shifting preserves membership in `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_shiftArith {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (f : LogWeightedSpaceU 𝕜) :
    MemLogWeightedSpaceU (shiftArith k (f : ArithmeticFunction 𝕜)) := by
  refine ⟨shiftConst k * ‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (logWeight_pos n)).mpr (norm_shiftArith_apply_le k f n)

/-- Proposition 4.6: the shift operator `S_k` as a bounded linear operator on
`LogWeightedSpaceU 𝕜`. -/
@[expose] noncomputable def shiftOp (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    LogWeightedSpaceU 𝕜 →L[𝕜] LogWeightedSpaceU 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LogWeightedSpaceU.ofMem (shiftArith k (f : ArithmeticFunction 𝕜))
        (memLogWeightedSpaceU_shiftArith k f)
      map_add' := fun f₁ f₂ ↦ by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [shiftArith_apply_of_pos k _ hn]
      map_smul' := fun c f ↦ by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [shiftArith_apply_of_pos k _ hn] }
    (shiftConst k)
    fun f ↦ norm_le_of_forall (norm_shiftArith_apply_le k f)

@[simp]
theorem shiftOp_zero (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (f : LogWeightedSpaceU 𝕜) :
    shiftOp 𝕜 k f 0 = 0 :=
  rfl

@[simp]
theorem shiftOp_apply_of_pos (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (f : LogWeightedSpaceU 𝕜)
    {n : ℕ} (hn : 0 < n) :
    shiftOp 𝕜 k f n = f (n + k) :=
  shiftArith_apply_of_pos k (f : ArithmeticFunction 𝕜) hn

/-- Proposition 4.6: pointwise norm bound `‖S_k f‖ ≤ C_k * ‖f‖`. -/
theorem norm_shiftOp_apply_le {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : LogWeightedSpaceU 𝕜) :
    ‖shiftOp 𝕜 k f‖ ≤ shiftConst k * ‖f‖ :=
  norm_le_of_forall (norm_shiftArith_apply_le k f)

/-- Proposition 4.6: operator norm bound `‖S_k‖ ≤ C_k`. -/
theorem norm_shiftOp_le (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    ‖shiftOp 𝕜 k‖ ≤ shiftConst k :=
  ContinuousLinearMap.opNorm_le_bound _ (shiftConst_nonneg k) (norm_shiftOp_apply_le k)

end ShiftOperators

/-! ### Definition 4.7 & Proposition 4.8: Averaging / Cesàro Operators -/

section CesaroOperators

/-- Definition 4.7: the Cesàro averaging operator `(A_N f)(n) = (1 / N) ∑_{j=1}^N f(n + j)` for
`n ≥ 1` (and `0` at `n = 0`) on arithmetic functions. -/
@[expose] noncomputable def cesaroArith {𝕜 : Type*} [RCLike 𝕜] (N : ℕ)
    (f : ArithmeticFunction 𝕜) : ArithmeticFunction 𝕜 :=
  ⟨fun n ↦ if n = 0 then 0 else ((N : 𝕜))⁻¹ * ∑ j ∈ Finset.Icc 1 N, f (n + j), rfl⟩

theorem cesaroArith_def {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : ArithmeticFunction 𝕜) :
    cesaroArith N f =
      ⟨fun n ↦ if n = 0 then 0 else ((N : 𝕜))⁻¹ * ∑ j ∈ Finset.Icc 1 N, f (n + j), rfl⟩ :=
  rfl

@[simp]
theorem cesaroArith_zero {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : ArithmeticFunction 𝕜) :
    cesaroArith N f 0 = 0 :=
  rfl

@[simp]
theorem cesaroArith_apply_of_pos {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : ArithmeticFunction 𝕜)
    {n : ℕ} (hn : 0 < n) :
    cesaroArith N f n = ((N : 𝕜))⁻¹ * ∑ j ∈ Finset.Icc 1 N, f (n + j) :=
  ite_eq_right_iff.mpr fun h0 ↦ False.elim (Nat.pos_iff_ne_zero.mp hn h0)

/-- Upper bound for the Cesàro logarithmic weight ratios over `k : ℕ+`. -/
theorem bddAbove_cesaroRatio (N : ℕ) :
    BddAbove (Set.range fun k : ℕ+ ↦
      (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight ((k : ℕ) + j) / logWeight (k : ℕ)) := by
  refine ⟨(1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, shiftConst j, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun j _ ↦ le_ciSup (bddAbove_shiftRatio j) k

/-- Proposition 4.8: the Cesàro operator norm constant
`sup_{k ≥ 1} (1 / N) ∑_{j=1}^N log(2 + k + j) / log(2 + k)`. -/
@[expose] noncomputable def cesaroConst (N : ℕ) : ℝ :=
  ⨆ k : ℕ+, (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight ((k : ℕ) + j) / logWeight (k : ℕ)

theorem cesaroConst_def (N : ℕ) :
    cesaroConst N =
      ⨆ k : ℕ+, (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N, logWeight ((k : ℕ) + j) / logWeight (k : ℕ) :=
  rfl

theorem cesaroConst_nonneg (N : ℕ) : 0 ≤ cesaroConst N := by
  have h1 : 0 ≤ (1 / (N : ℝ)) *
      ∑ j ∈ Finset.Icc 1 N, logWeight ((1 : ℕ+) + j) / logWeight (1 : ℕ+) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (logWeight_nonneg _) (logWeight_nonneg _))
  exact le_trans h1 (le_ciSup (bddAbove_cesaroRatio N) 1)

theorem norm_cesaroArith_apply_le {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜)
    (n : ℕ) :
    ‖cesaroArith N (f : ArithmeticFunction 𝕜) n‖ ≤ (cesaroConst N * ‖f‖) * logWeight n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cesaroArith_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (cesaroConst_nonneg N) (norm_nonneg f)) (logWeight_nonneg 0)
  · rw [cesaroArith_apply_of_pos N _ hn, norm_mul, norm_inv, RCLike.norm_natCast, ← one_div]
    let m : ℕ+ := ⟨n, hn⟩
    have hsup : (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N, logWeight ((m : ℕ) + j) / logWeight (m : ℕ) ≤ cesaroConst N :=
      le_ciSup (bddAbove_cesaroRatio N) m
    have hdiv_le : ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) / logWeight n ≤
        cesaroConst N := by
      calc
        ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) / logWeight n
            = (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j) / logWeight n := by
          simp_rw [mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
        _ ≤ cesaroConst N := hsup
    have hsum_ratio :
        (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j) ≤ cesaroConst N * logWeight n :=
      (div_le_iff₀ (logWeight_pos n)).mp hdiv_le
    calc
      (1 / (N : ℝ)) * ‖∑ j ∈ Finset.Icc 1 N, f (n + j)‖
          ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖f (n + j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖f‖ * logWeight (n + j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun j _ ↦ norm_apply_le f (n + j)
      _ = ‖f‖ * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ ‖f‖ * (cesaroConst N * logWeight n) :=
        mul_le_mul_of_nonneg_left hsum_ratio (norm_nonneg f)
      _ = (cesaroConst N * ‖f‖) * logWeight n := by ring

/-- Cesàro averaging preserves membership in `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_cesaroArith {𝕜 : Type*} [RCLike 𝕜] (N : ℕ)
    (f : LogWeightedSpaceU 𝕜) :
    MemLogWeightedSpaceU (cesaroArith N (f : ArithmeticFunction 𝕜)) := by
  refine ⟨cesaroConst N * ‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (logWeight_pos n)).mpr (norm_cesaroArith_apply_le N f n)

/-- Proposition 4.8: the Cesàro averaging operator `A_N` as a bounded linear operator on
`LogWeightedSpaceU 𝕜`. -/
@[expose] noncomputable def cesaroOp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    LogWeightedSpaceU 𝕜 →L[𝕜] LogWeightedSpaceU 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LogWeightedSpaceU.ofMem (cesaroArith N (f : ArithmeticFunction 𝕜))
        (memLogWeightedSpaceU_cesaroArith N f)
      map_add' := fun f₁ f₂ ↦ by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [cesaroArith_apply_of_pos N _ hn, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [cesaroArith_apply_of_pos N _ hn, ← Finset.mul_sum, mul_left_comm] }
    (cesaroConst N)
    fun f ↦ norm_le_of_forall (norm_cesaroArith_apply_le N f)

@[simp]
theorem cesaroOp_zero (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜) :
    cesaroOp 𝕜 N f 0 = 0 :=
  rfl

@[simp]
theorem cesaroOp_apply_of_pos (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜)
    {n : ℕ} (hn : 0 < n) :
    cesaroOp 𝕜 N f n = ((N : 𝕜))⁻¹ * ∑ j ∈ Finset.Icc 1 N, f (n + j) :=
  cesaroArith_apply_of_pos N (f : ArithmeticFunction 𝕜) hn

/-- Proposition 4.8: pointwise norm bound `‖A_N f‖ ≤ cesaroConst N * ‖f‖` for `0 < N`. -/
theorem norm_cesaroOp_apply_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 0 < N)
    (f : LogWeightedSpaceU 𝕜) :
    ‖cesaroOp 𝕜 N f‖ ≤ cesaroConst N * ‖f‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine norm_le_of_forall fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cesaroOp_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (cesaroConst_nonneg N) (norm_nonneg f)) (logWeight_nonneg 0)
  · rw [cesaroOp_apply_of_pos 𝕜 N f hn, norm_mul, norm_inv, RCLike.norm_natCast, ← one_div]
    let m : ℕ+ := ⟨n, hn⟩
    have hsup : (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N, logWeight ((m : ℕ) + j) / logWeight (m : ℕ) ≤ cesaroConst N :=
      le_ciSup (bddAbove_cesaroRatio N) m
    have hdiv_le : ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) / logWeight n ≤
        cesaroConst N := by
      calc
        ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) / logWeight n
            = (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j) / logWeight n := by
          simp_rw [mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
        _ ≤ cesaroConst N := hsup
    have hsum_ratio :
        (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j) ≤ cesaroConst N * logWeight n :=
      (div_le_iff₀ (logWeight_pos n)).mp hdiv_le
    calc
      (1 / (N : ℝ)) * ‖∑ j ∈ Finset.Icc 1 N, f (n + j)‖
          ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖f (n + j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hNpos.le)
      _ ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ‖f‖ * logWeight (n + j) := by
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hNpos.le)
        exact Finset.sum_le_sum fun j _ ↦ norm_apply_le f (n + j)
      _ = ‖f‖ * ((1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, logWeight (n + j)) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ ‖f‖ * (cesaroConst N * logWeight n) :=
        mul_le_mul_of_nonneg_left hsum_ratio (norm_nonneg f)
      _ = (cesaroConst N * ‖f‖) * logWeight n := by ring

/-- Proposition 4.8: operator norm bound `‖A_N‖ ≤ cesaroConst N` for `0 < N`. -/
theorem norm_cesaroOp_le (𝕜 : Type*) [RCLike 𝕜] {N : ℕ} (hN : 0 < N) :
    ‖cesaroOp 𝕜 N‖ ≤ cesaroConst N :=
  ContinuousLinearMap.opNorm_le_bound _ (cesaroConst_nonneg N) (norm_cesaroOp_apply_le hN)

end CesaroOperators

end Papers.arxiv_2510_00008

end
