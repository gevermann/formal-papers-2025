module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.ConditionedMixtures
public import Papers.arxiv_2511_12654.SetDistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Asymptotic Probability of the Overcrowding Event

This module formalizes Section 3 and Theorem 1.1 (`overcrowding probability`) of Offer Kopelevitch,
*The Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`), proving the
repaired formula with the ground-state outer product `groundOuterProd`
($\prod_{j=N-N_c}^{N-1} Q(j+1, N R^2)$) as well as the exact $c = 1$ hole-event specialization
`overcrowding_probability_hole`. See `OvercrowdingCounterexample` for the asymptotic counterexample
showing that replacing `groundOuterProd` with
$\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R)$ causes the ratio to diverge when
$c \in (1 - R^2, 1)$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Partition Function Generating Series and Tail Decay (Section 3, line 483) -/

/-- The integer partition generating series $\sum_{l=0}^{\infty} p(l) x^l$. -/
noncomputable def partitionGeneratingSeries (x : ℝ) : ℝ :=
  ∑' l : ℕ, (Fintype.card (Nat.Partition l) : ℝ) * x ^ l

/-- Definitional unfolding of `partitionGeneratingSeries`. -/
theorem partitionGeneratingSeries_def (x : ℝ) :
    partitionGeneratingSeries x =
      ∑' l : ℕ, (Fintype.card (Nat.Partition l) : ℝ) * x ^ l := by
  dsimp only [partitionGeneratingSeries]

/-- Value at $x = 0$: `partitionGeneratingSeries 0 = 1`. -/
@[simp]
theorem partitionGeneratingSeries_zero : partitionGeneratingSeries 0 = 1 := by
  rw [partitionGeneratingSeries_def]
  have hsingle :
      (∑' l : ℕ, (Fintype.card (Nat.Partition l) : ℝ) * (0 : ℝ) ^ l) =
        ∑ l ∈ ({0} : Finset ℕ), (Fintype.card (Nat.Partition l) : ℝ) * (0 : ℝ) ^ l := by
    refine tsum_eq_sum fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by simpa using hl
    simp [hl0]
  rw [hsingle, Finset.sum_singleton, pow_zero, mul_one]
  simp

/-- Summability of $\sum_{l=0}^{\infty} p(l) x^l$ for $0 \le x < 1$. -/
theorem summable_partitionGeneratingSeries {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun l : ℕ ↦ (Fintype.card (Nat.Partition l) : ℝ) * x ^ l) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by simpa using hl
    simp [hl0]
  · have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqrt_lt : Real.sqrt x < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hk_gt : 1 < (Real.sqrt x)⁻¹ := one_lt_inv₀ hsqrt_pos |>.mpr hsqrt_lt
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (partition_function_bound hk_gt)
    rw [← summable_nat_add_iff L₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (Real.sqrt_nonneg x) hsqrt_lt).comp_injective
        (add_right_injective L₀))
    have hpm := hL₀ (m + L₀) (Nat.le_add_left L₀ m)
    calc (Fintype.card (Nat.Partition (m + L₀)) : ℝ) * x ^ (m + L₀)
        ≤ ((Real.sqrt x)⁻¹) ^ (m + L₀) * x ^ (m + L₀) :=
          mul_le_mul_of_nonneg_right hpm (pow_nonneg hx0 _)
      _ = ((Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x)) ^ (m + L₀) := by
          rw [← mul_pow, Real.mul_self_sqrt hx0]
      _ = (Real.sqrt x) ^ (m + L₀) := by
          congr 1; field_simp [hsqrt_pos.ne']
      _ = ((fun n ↦ (Real.sqrt x) ^ n) ∘ fun y ↦ L₀ + y) m := by
          simp [Nat.add_comm]

/-- Positivity of the partition generating series for $0 \le x < 1$ (since $p(0) = 1$). -/
theorem partitionGeneratingSeries_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < partitionGeneratingSeries x := by
  rw [partitionGeneratingSeries_def]
  have hsum := summable_partitionGeneratingSeries hx0 hx1
  have h0 : (0 : ℝ) < (Fintype.card (Nat.Partition 0) : ℝ) * x ^ 0 := by
    simp
  exact h0.trans_le (hsum.le_tsum 0 fun l _ ↦ by positivity)

/-- Section 3 tail bound (`GinibreOvercrowdingRMTA2.tex`, line 483): for $0 \le x < 1$ and
sufficiently large $L$, $\sum_{l = L + 1}^{\infty} p(l) x^l \le x^{(L + 1) / 2}$. -/
theorem partitionGeneratingSeries_tail_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ᶠ L : ℕ in atTop,
      (∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l)) ≤
        x ^ ((L + 1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · refine eventually_atTop.mpr ⟨0, fun L _ ↦ ?_⟩
    have hzero : ∀ l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) *
        (0 : ℝ) ^ (L + 1 + l) = 0 := fun l ↦ by simp
    simp_rw [hzero]
    rw [tsum_zero]
    exact Real.rpow_nonneg le_rfl _
  · let q : ℝ := Real.sqrt (Real.sqrt x)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqrt_lt : Real.sqrt x < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hsqrt_pos
    have hq_lt : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hq2_eq : q ^ 2 = Real.sqrt x := Real.sq_sqrt hsqrt_pos.le
    have hq4_eq : q ^ 4 = x := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (Real.sqrt x) ^ 2 := by rw [hq2_eq]
        _ = x := Real.sq_sqrt hx_pos.le
    have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
    have hq3_lt : q ^ 3 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by decide)
    have hk_gt : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (partition_function_bound hk_gt)
    have htend : Tendsto (fun L : ℕ ↦ q ^ (L + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).comp (tendsto_add_atTop_nat 1)
    obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp
      (htend.eventually (eventually_le_nhds (sub_pos.mpr hq3_lt)))
    refine eventually_atTop.mpr ⟨max L₀ L₁, fun L hL ↦ ?_⟩
    have hsum_full := summable_partitionGeneratingSeries hx0 hx1
    have hsum_tail : Summable (fun l : ℕ ↦
        (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l)) := by
      have h1 := (summable_nat_add_iff (L + 1)).mpr hsum_full
      exact h1.congr fun l ↦ by ring_nf
    have hgeom : Summable (fun l : ℕ ↦ (q ^ 3) ^ (L + 1) * (q ^ 3) ^ l) :=
      (summable_geometric_of_lt_one hq3_pos.le hq3_lt).mul_left _
    have hterm : ∀ l : ℕ,
        (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l) ≤
          (q ^ 3) ^ (L + 1) * (q ^ 3) ^ l := by
      intro l
      have hpl := hL₀ (L + 1 + l) (by omega)
      calc (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l)
          ≤ (q⁻¹) ^ (L + 1 + l) * x ^ (L + 1 + l) :=
            mul_le_mul_of_nonneg_right hpl (pow_nonneg hx0 _)
        _ = (q⁻¹ * q ^ 4) ^ (L + 1 + l) := by rw [← mul_pow, hq4_eq]
        _ = (q ^ 3) ^ (L + 1 + l) := by
            congr 1; field_simp [hq_pos.ne']
        _ = (q ^ 3) ^ (L + 1) * (q ^ 3) ^ l := pow_add _ _ _
    have htsum_le :
        (∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l)) ≤
          (q ^ 3) ^ (L + 1) / (1 - q ^ 3) := by
      calc (∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l))
          ≤ ∑' l : ℕ, (q ^ 3) ^ (L + 1) * (q ^ 3) ^ l :=
            hsum_tail.tsum_le_tsum hterm hgeom
        _ = (q ^ 3) ^ (L + 1) * ∑' l : ℕ, (q ^ 3) ^ l := tsum_mul_left
        _ = (q ^ 3) ^ (L + 1) * (1 - q ^ 3)⁻¹ := by
            rw [tsum_geometric_of_lt_one hq3_pos.le hq3_lt]
        _ = (q ^ 3) ^ (L + 1) / (1 - q ^ 3) := div_eq_mul_inv _ _
    have hq_div : q ^ (L + 1) / (1 - q ^ 3) ≤ 1 :=
      (div_le_one (sub_pos.mpr hq3_lt)).mpr (hL₁ L ((le_max_right L₀ L₁).trans hL))
    have hrpow_eq : (q ^ 2) ^ (L + 1) = x ^ ((L + 1 : ℝ) / 2) := by
      rw [hq2_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring
    calc (∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l))
        ≤ (q ^ 3) ^ (L + 1) / (1 - q ^ 3) := htsum_le
      _ = (q ^ 2) ^ (L + 1) * (q ^ (L + 1) / (1 - q ^ 3)) := by ring
      _ ≤ (q ^ 2) ^ (L + 1) * 1 :=
          mul_le_mul_of_nonneg_left hq_div (pow_nonneg (sq_nonneg q) _)
      _ = x ^ ((L + 1 : ℝ) / 2) := by rw [mul_one, hrpow_eq]

/-! ### 2. Ground-State Outer Product and Inner-Factor Lower Bound (Equations (3.1)–(3.2)) -/

/-- The ground-state outer product
$$\prod_{k = N - m}^{N - 1} Q(k + 1, N R^2)$$
corresponding to the ground subset $J_{\mathbf{0}} = \{N - m, \dots, N - 1\}$.
For $m = N$ ($c = 1$), this equals $\mathbb{P}_{\mathcal{G}_N}(\forall \lambda : |\lambda| > R)$;
for $c \in (1 - R^2, 1)$, it replaces the variance-mismatched factor
$\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R)$ of Theorem 1.1 and
Equation (3.3). -/
noncomputable def groundOuterProd (N m : ℕ) (R : ℝ) : ℝ :=
  ∏ k ∈ Finset.Ico (N - m) N, Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)

/-- Definitional unfolding of `groundOuterProd`. -/
theorem groundOuterProd_def (N m : ℕ) (R : ℝ) :
    groundOuterProd N m R =
      ∏ k ∈ Finset.Ico (N - m) N, Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) := by
  dsimp only [groundOuterProd]

/-- Positivity of `groundOuterProd N m R` for `0 < N`. -/
theorem groundOuterProd_pos (N m : ℕ) (R : ℝ) : 0 < groundOuterProd N m R := by
  rw [groundOuterProd_def]
  exact Finset.prod_pos fun k _ ↦ Real.regularizedUpperGamma_pos (by positivity) _

/-- At $m = N$ ($c = 1$), `groundOuterProd N N R` equals the hole probability
$\mathbb{P}_{\mathcal{G}_N}(\forall \lambda : |\lambda| > R)$. -/
theorem groundOuterProd_hole_eq {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    groundOuterProd N N R = ginibreProbOuterCount N R N := by
  rw [groundOuterProd_def, Nat.sub_self, ← Finset.range_eq_Ico,
    prob_all_outer_eq_prod_regularizedUpperGamma hN hR]

/-- Factorization of the ground subset weight $\tilde{P}_{\mathbf{0}}$ (Equation 3.1):
$$\tilde{P}_{\mathbf{0}} =
  \prod_{k = 0}^{N - m - 1} \bigl(1 - Q(k + 1, N R^2)\bigr) \cdot
  \prod_{k = N - m}^{N - 1} Q(k + 1, N R^2).$$ -/
theorem groundSubsetWeight_eq_prod {N m : ℕ} (hm : m ≤ N) (R : ℝ) :
    subsetWeight N R (groundSubset hm).1 =
      (∏ k ∈ Finset.range (N - m),
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
        groundOuterProd N m R := by
  classical
  rw [subsetWeight_def, groundSubset_val_eq_filter hm, groundOuterProd_def]
  have h1 :
      (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ N - m ≤ k.1),
          Real.regularizedUpperGamma ((k.1 : ℝ) + 1) ((N : ℝ) * R ^ 2)) =
        ∏ k ∈ Finset.Ico (N - m) N,
          Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) := by
    refine Finset.prod_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 :
      (∏ k ∈ Finset.univ \ Finset.univ.filter (fun k : Fin N ↦ N - m ≤ k.1),
          (1 - Real.regularizedUpperGamma ((k.1 : ℝ) + 1) ((N : ℝ) * R ^ 2))) =
        ∏ k ∈ Finset.range (N - m),
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
    refine Finset.prod_bij (fun k _ ↦ k.1)
      (fun k hk ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hk
        exact Finset.mem_range.mpr hk)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.sub_le N m)⟩, by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le]
        exact Finset.mem_range.mp hk, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, mul_comm]

private lemma regularizedUpperGamma_mono_nat {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {z : ℝ}
    (hz : 0 < z) :
    Real.regularizedUpperGamma (a : ℝ) z ≤ Real.regularizedUpperGamma (b : ℝ) z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := incomplete_gamma_monotone (by omega : 1 ≤ a + d) hz
    have hstep' : Real.regularizedUpperGamma ((a + d : ℕ) : ℝ) z ≤
        Real.regularizedUpperGamma ((a + (d + 1) : ℕ) : ℝ) z := by
      simpa [Nat.add_assoc] using hstep.le
    exact (ih (by omega)).trans hstep'

private lemma one_sub_mul_le_one_sub_pow {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hmul : (1 - (m : ℝ) * q) * (1 - q) ≤ (1 - q) ^ m * (1 - q) :=
      mul_le_mul_of_nonneg_right ih h1q
    have hmq : 0 ≤ (m : ℝ) * q ^ 2 := by positivity
    push_cast
    linarith

/-- Equations (3.1)–(3.2): for $0 < R < 1$ and $1 - R^2 < c < 1$, there exist $A > 0$,
$\varepsilon > 0$, and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$,
$$1 - A N e^{-\varepsilon N} \le
  \prod_{k=0}^{N - N_c - 1} \bigl(1 - Q(k + 1, N R^2)\bigr) \le 1.$$ -/
theorem prod_one_sub_regularizedUpperGamma_ge {R c : ℝ} (hR0 : 0 < R) (_hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ A > 0, ∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      1 - A * (N : ℝ) * Real.exp (-ε * (N : ℝ)) ≤
        ∏ k ∈ Finset.range (N - overcrowdingCount c N),
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) ∧
      ∏ k ∈ Finset.range (N - overcrowdingCount c N),
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) ≤ 1 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by linarith [sq_nonneg R, show R ^ 2 < 1 by nlinarith]
  have hlam0 : 1 < R ^ 2 / (1 - c) := (one_lt_div h1c).mpr (by linarith)
  let δ : ℝ := (R ^ 2 / (1 - c) - 1) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlam0)
  let Λ : ℝ := 2 * (R ^ 2 / (1 - c))
  have hΛ : 1 + δ ≤ Λ := by dsimp [δ, Λ]; linarith
  obtain ⟨C₁, hC₁, A₀, hA₀, hasymp⟩ := incomplete_gamma_upper_asymp_Icc hδ hΛ
  let ψ₀ : ℝ := (1 + δ) - 1 - Real.log (1 + δ)
  have hψ₀ : 0 < ψ₀ := by
    have hne : Real.log (1 + δ) ≠ 0 :=
      Real.log_ne_zero.mpr ⟨by linarith, by linarith, by linarith⟩
    have hlt := Real.add_one_lt_exp hne
    rw [Real.exp_log (by linarith)] at hlt
    dsimp [ψ₀]; linarith
  let ε : ℝ := (1 - c) * ψ₀
  have hε : 0 < ε := mul_pos h1c hψ₀
  let A : ℝ := (1 / (Real.sqrt (2 * Real.pi) * δ)) * (1 + C₁ * (1 + 1 / δ ^ 2)) + 1
  have hA : 0 < A := by positivity
  let cgap : ℝ := R ^ 2 / (1 + δ) - (1 - c)
  have hcgap : 0 < cgap := by
    dsimp [cgap, δ]; rw [sub_pos, lt_div_iff₀ (by positivity)]
    have h1 : (1 - c) * (1 + (R ^ 2 / (1 - c) - 1) / 2) = (R ^ 2 + (1 - c)) / 2 := by
      field_simp [h1c.ne']; ring
    rw [h1]; linarith
  let N₀ : ℕ := Nat.ceil (A₀ / (1 - c) + 2 / cgap + 1 / c + 2) + 2
  refine ⟨A, hA, ε, hε, N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N₀] at hN; omega)
  have hN_ge : A₀ / (1 - c) + 2 / cgap + 1 / c + 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N₀] at hN; omega))
  have hm_le : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1.le N
  have hupper_le1 :
      ∏ k ∈ Finset.range (N - overcrowdingCount c N),
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · exact sub_nonneg.mpr (Real.regularizedUpperGamma_le_one _ _)
    · exact sub_le_self _ (Real.regularizedUpperGamma_nonneg _ _)
  let M : ℕ := N - overcrowdingCount c N
  let a : ℝ := (M : ℝ) + 1
  have hm_floor : (overcrowdingCount c N : ℝ) ≤ c * (N : ℝ) := by
    rw [overcrowdingCount_def]
    exact Nat.floor_le (by positivity)
  have hm_gt : c * (N : ℝ) - 1 < (overcrowdingCount c N : ℝ) := by
    rw [overcrowdingCount_def]
    exact Nat.sub_one_lt_floor _
  have hM_ge : (1 - c) * (N : ℝ) ≤ (M : ℝ) := by
    dsimp [M]; rw [Nat.cast_sub hm_le]; linarith
  have hM_le : (M : ℝ) ≤ (1 - c) * (N : ℝ) + 1 := by
    dsimp [M]; rw [Nat.cast_sub hm_le]; linarith
  have ha_ge_A₀ : A₀ ≤ a := by
    have : A₀ / (1 - c) ≤ (N : ℝ) := by
      have : 0 ≤ 2 / cgap + 1 / c + 2 := by positivity
      linarith
    have : A₀ ≤ (N : ℝ) * (1 - c) := (div_le_iff₀ h1c).mp this
    dsimp [a]; linarith
  have ha_ge_one : 1 ≤ a := by dsimp [a]; linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have ha_ge_1cN : (1 - c) * (N : ℝ) ≤ a := by dsimp [a]; linarith
  let lam : ℝ := (N : ℝ) * R ^ 2 / a
  have hlam_lo : 1 + δ ≤ lam := by
    dsimp [lam]; rw [le_div_iff₀ (by positivity)]
    have h2 : 2 / cgap ≤ (N : ℝ) := by
      have : 0 ≤ A₀ / (1 - c) + 1 / c + 2 := by positivity
      linarith
    have h2' : 2 ≤ (N : ℝ) * cgap := (div_le_iff₀ hcgap).mp h2
    have h3 : (1 + δ) * ((1 - c) * (N : ℝ) + 2) ≤ (N : ℝ) * R ^ 2 := by
      have heq : (N : ℝ) * R ^ 2 - (1 + δ) * (1 - c) * (N : ℝ) = (1 + δ) * cgap * (N : ℝ) := by
        dsimp [cgap]; field_simp [(by positivity : 0 < 1 + δ)]
      nlinarith [show (1 + δ) * 2 ≤ (1 + δ) * cgap * (N : ℝ) by nlinarith]
    dsimp [a]
    nlinarith
  have hlam_hi : lam ≤ Λ := by
    dsimp [lam, Λ]
    rw [div_le_iff₀ (by positivity)]
    calc (N : ℝ) * R ^ 2 = 1 * ((N : ℝ) * R ^ 2) := (one_mul _).symm
      _ ≤ 2 * ((1 - c) * (R ^ 2 / (1 - c)) * (N : ℝ)) := by
          field_simp [h1c.ne']; linarith [show 0 ≤ (N : ℝ) * R ^ 2 by positivity]
      _ = 2 * (R ^ 2 / (1 - c)) * ((1 - c) * (N : ℝ)) := by ring
      _ ≤ 2 * (R ^ 2 / (1 - c)) * a := mul_le_mul_of_nonneg_left ha_ge_1cN (by positivity)
  have hasymp_a := hasymp ha_ge_A₀ ⟨hlam_lo, hlam_hi⟩
  have hz_eq : lam * a = (N : ℝ) * R ^ 2 := by
    dsimp [lam]; exact div_mul_cancel₀ _ (by positivity)
  rw [hz_eq] at hasymp_a
  have hψ_mono : ψ₀ ≤ lam - 1 - Real.log lam := by
    have h1δ : 0 < 1 + δ := by positivity
    have hlam_pos : 0 < lam := h1δ.trans_le hlam_lo
    have hlog : Real.log (lam / (1 + δ)) ≤ lam / (1 + δ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlam_pos h1δ)
    rw [Real.log_div hlam_pos.ne' h1δ.ne'] at hlog
    have hlin : lam / (1 + δ) - 1 = (lam - (1 + δ)) / (1 + δ) := by
      field_simp [h1δ.ne']
    have hdiv : (lam - (1 + δ)) / (1 + δ) ≤ lam - (1 + δ) :=
      div_le_self (by linarith) (by linarith)
    dsimp [ψ₀]; linarith
  have hexp_le : Real.exp (-a * (lam - 1 - Real.log lam)) ≤ Real.exp (-ε * (N : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 : ε * (N : ℝ) ≤ a * ψ₀ := by
      dsimp [ε]
      calc (1 - c) * ψ₀ * (N : ℝ) = ((1 - c) * (N : ℝ)) * ψ₀ := by ring
        _ ≤ a * ψ₀ := mul_le_mul_of_nonneg_right ha_ge_1cN hψ₀.le
    have h2 : a * ψ₀ ≤ a * (lam - 1 - Real.log lam) :=
      mul_le_mul_of_nonneg_left hψ_mono (by positivity)
    linarith
  have hQ_le : Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) ≤ A * Real.exp (-ε * (N : ℝ)) := by
    have hlam_sub : δ ≤ lam - 1 := by linarith
    have hlam_sub_pos : 0 < lam - 1 := hδ.trans_le hlam_sub
    let M₀ : ℝ := Real.exp (-a * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)
    have hM₀_nonneg : 0 ≤ M₀ := by positivity
    have habs_up : Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) ≤
        M₀ * (1 + C₁ * (1 / a + 1 / (a * (lam - 1) ^ 2))) := by
      linarith [(abs_le.mp hasymp_a).2]
    have hη_le : 1 / a + 1 / (a * (lam - 1) ^ 2) ≤ 1 + 1 / δ ^ 2 := by
      have ha1 : 1 / a ≤ 1 := (div_le_one (by positivity)).mpr ha_ge_one
      have ha2 : 1 / (a * (lam - 1) ^ 2) ≤ 1 / δ ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (by calc δ ^ 2 = 1 * δ ^ 2 := (one_mul _).symm
                _ ≤ a * (lam - 1) ^ 2 := by gcongr)
      linarith
    have hM₀_le : M₀ ≤ (1 / (Real.sqrt (2 * Real.pi) * δ)) * Real.exp (-ε * (N : ℝ)) := by
      have hsqrt_ge1 : 1 ≤ Real.sqrt a := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha_ge_one
      have hden_pos : 0 < Real.sqrt (2 * Real.pi) * δ * 1 := by positivity
      have hden_le : Real.sqrt (2 * Real.pi) * δ * 1 ≤
          Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a := by
        have hpi_nn : 0 ≤ Real.sqrt (2 * Real.pi) * δ := by positivity
        gcongr
      dsimp [M₀]
      calc Real.exp (-a * (lam - 1 - Real.log lam)) /
            (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)
          ≤ Real.exp (-ε * (N : ℝ)) / (Real.sqrt (2 * Real.pi) * δ * 1) :=
            div_le_div₀ (Real.exp_pos _).le hexp_le hden_pos hden_le
        _ = (1 / (Real.sqrt (2 * Real.pi) * δ)) * Real.exp (-ε * (N : ℝ)) := by ring
    calc Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)
        ≤ M₀ * (1 + C₁ * (1 / a + 1 / (a * (lam - 1) ^ 2))) := habs_up
      _ ≤ M₀ * (1 + C₁ * (1 + 1 / δ ^ 2)) := by gcongr
      _ ≤ ((1 / (Real.sqrt (2 * Real.pi) * δ)) * Real.exp (-ε * (N : ℝ))) *
            (1 + C₁ * (1 + 1 / δ ^ 2)) := by gcongr
      _ = ((1 / (Real.sqrt (2 * Real.pi) * δ)) * (1 + C₁ * (1 + 1 / δ ^ 2))) *
            Real.exp (-ε * (N : ℝ)) := by ring
      _ ≤ A * Real.exp (-ε * (N : ℝ)) := by
          dsimp [A]; gcongr; linarith
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := by positivity
  have hmono_k : ∀ k ∈ Finset.range M,
      Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
        Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hmon := regularizedUpperGamma_mono_nat (a := k + 1) (b := M + 1)
      (by omega) (by omega) hNR2_pos
    simpa [a, Nat.cast_add, Nat.cast_one] using hmon
  have hQ_0 : 0 ≤ Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) :=
    Real.regularizedUpperGamma_nonneg _ _
  have hQ_1 : Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) ≤ 1 :=
    Real.regularizedUpperGamma_le_one _ _
  have hprod_ge :
      (1 - Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)) ^ M ≤
        ∏ k ∈ Finset.range M,
          (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
    calc (1 - Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)) ^ M
        = ∏ _ ∈ Finset.range M, (1 - Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range M,
            (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hQ_1) fun k hk ↦ ?_
          linarith [hmono_k k hk]
  have hbern := one_sub_mul_le_one_sub_pow hQ_0 hQ_1 M
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N _)
  have hMQ : (M : ℝ) * Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) ≤
      A * (N : ℝ) * Real.exp (-ε * (N : ℝ)) := by
    calc (M : ℝ) * Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)
        ≤ (N : ℝ) * (A * Real.exp (-ε * (N : ℝ))) :=
          mul_le_mul hM_le_N hQ_le hQ_0 hN_pos.le
      _ = A * (N : ℝ) * Real.exp (-ε * (N : ℝ)) := by ring
  refine ⟨?_, hupper_le1⟩
  dsimp [M] at hprod_ge hbern hMQ ⊢
  linarith

/-! ### 3. Overcrowding Ratio, Theorem 1.1, and Asymptotic Witness -/

private lemma ratio_partitionVec_tail_le {N m : ℕ} (hm : m ≤ N) (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    {M K : ℝ} (hK_tail :
      ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
          condSubsetWeight N m R ((subsetToPartitionVec hm).symm v) ≤
        K * condSubsetWeight N m R (groundSubset hm) * (N : ℝ) ^ (-10 : ℤ)) :
    ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
        subsetWeight N R ((subsetToPartitionVec hm).symm v).1 /
          subsetWeight N R (groundSubset hm).1 ≤
      K * (N : ℝ) ^ (-10 : ℤ) := by
  have hP0_pos : 0 < condSubsetWeight N m R (groundSubset hm) := by
    rw [condSubsetWeight_def]
    exact div_pos (subsetWeight_pos hN hR _) (sum_subsetWeight_card_pos hm hN hR)
  have hratio_eq : ∀ v : PartitionVec N m,
      subsetWeight N R ((subsetToPartitionVec hm).symm v).1 /
          subsetWeight N R (groundSubset hm).1 =
        condSubsetWeight N m R ((subsetToPartitionVec hm).symm v) /
          condSubsetWeight N m R (groundSubset hm) := fun v ↦
    (condSubsetWeight_ratio_eq_subsetWeight_ratio hm hN hR _ _).symm
  simp_rw [hratio_eq, ← Finset.sum_div]
  exact (div_le_iff₀ hP0_pos).mpr
    (hK_tail.trans_eq (by ring))

private lemma sum_typicalPartitionSet_pow {N m : ℕ} (_hm : m ≤ N) {M x : ℝ}
    (hML : 0 ≤ M * Real.log (N : ℝ))
    (hL_m : Nat.floor (M * Real.log (N : ℝ)) ≤ m)
    (hL_nm : Nat.floor (M * Real.log (N : ℝ)) ≤ N - m) :
    (∑ v ∈ typicalPartitionSet N m M, x ^ (∑ j : Fin m, v.1 j)) =
      ∑ l ∈ Finset.range (Nat.floor (M * Real.log (N : ℝ)) + 1),
        (Fintype.card (Nat.Partition l) : ℝ) * x ^ l := by
  let L : ℕ := Nat.floor (M * Real.log (N : ℝ))
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := typicalPartitionSet N m M) (t := Finset.range (L + 1))
    (g := fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j)
    (f := fun v : PartitionVec N m ↦ x ^ (∑ j : Fin m, v.1 j))
    (fun v hv ↦ by
      rw [mem_typicalPartitionSet_iff] at hv
      rw [Finset.mem_range]
      have hv' : ((∑ j : Fin m, v.1 j : ℕ) : ℝ) ≤ M * Real.log (N : ℝ) := by
        rw [Nat.cast_sum]
        exact hv
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff hML).mpr hv'))
  rw [← hfib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_le : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hfilt :
      (typicalPartitionSet N m M).filter (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l) =
        Finset.univ.filter (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_typicalPartitionSet_iff]
    constructor
    · intro h; exact h.2
    · intro hsum
      refine ⟨?_, hsum⟩
      have hcast : ((∑ j : Fin m, v.1 j : ℕ) : ℝ) = (l : ℝ) := congrArg Nat.cast hsum
      rw [Nat.cast_sum] at hcast
      exact hcast.le.trans ((Nat.cast_le.mpr hl_le).trans (Nat.floor_le hML))
  have hcongr :
      (∑ v ∈ (typicalPartitionSet N m M).filter
          (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l),
          x ^ (∑ j : Fin m, v.1 j)) =
        ∑ _ ∈ Finset.univ.filter (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l), x ^ l := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  have hcard :
      (Finset.univ.filter (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l)).card =
        Fintype.card (Nat.Partition l) := by
    have hbij :
        (Finset.univ.filter (fun v : PartitionVec N m ↦ ∑ j : Fin m, v.1 j = l)).card =
          Fintype.card {v : PartitionVec N m // ∑ i : Fin m, v.1 i = l} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp)
    rw [hbij]
    exact card_partitionVec_sum_eq (hl_le.trans hL_m) (hl_le.trans hL_nm)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- Equation (3.4): for $0 < R < 1$ and $1 - R^2 < c < 1$,
$$\frac{\mathbb{P}(\#J = N_c)}{\tilde{P}_{\mathbf{0}}} =
  \sum_{l=0}^{\infty} p(l) \left(\frac{R^2}{1 - c}\right)^{-l}
  \left(1 + O\!\left(\frac{\log^3 N}{N}\right)\right).$$ -/
theorem overcrowding_ratio_to_groundWeight {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hm : overcrowdingCount c N ≤ N),
      ∃ E : ℝ, |E| ≤ C * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) ∧
        ginibreProbOuterCount N R (overcrowdingCount c N) /
            subsetWeight N R (groundSubset hm).1 =
          partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by linarith [sq_nonneg R, show R ^ 2 < 1 by nlinarith]
  let x : ℝ := (1 - c) / R ^ 2
  have hx_pos : 0 < x := div_pos h1c (sq_pos_of_pos hR0)
  have hx_lt : x < 1 := (div_lt_one (sq_pos_of_pos hR0)).mpr (by linarith)
  have hP_pos : 0 < partitionGeneratingSeries x := partitionGeneratingSeries_pos hx_pos.le hx_lt
  have hsum_full := summable_partitionGeneratingSeries hx_pos.le hx_lt
  obtain ⟨M₀, hM₀, hset⟩ := set_distribution hR0 hR1 hc0 hc1
  have hlogx_neg : Real.log x < 0 := Real.log_neg hx_pos hx_lt
  have hneg_logx_pos : 0 < -Real.log x := neg_pos.mpr hlogx_neg
  let M : ℝ := max (M₀ + 1) (4 / (-Real.log x))
  have hM_gt : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_pos : 0 < M := hM₀.trans hM_gt
  have hM_logx : 2 ≤ (M / 2) * (-Real.log x) := by
    have h1 : 4 / (-Real.log x) ≤ M := le_max_right _ _
    have h2 : 4 ≤ M * (-Real.log x) := (div_le_iff₀ hneg_logx_pos).mp h1
    linarith
  obtain ⟨K, hK, C_sd, hCsd, N_sd, hN_sd⟩ := hset hM_gt
  obtain ⟨L_tail, hL_tail⟩ :=
    eventually_atTop.mp (partitionGeneratingSeries_tail_bound hx_pos.le hx_lt)
  let N_log : ℕ := Nat.ceil (Real.exp ((L_tail : ℝ) / M)) + 3
  let min_c : ℝ := min (c / 2) (1 - c)
  have hmin_c : 0 < min_c := by positivity
  let N_floor : ℕ := Nat.ceil ((2 * M / min_c) ^ 2 + 2 / c) + 3
  let N₀ : ℕ := max N_sd (max N_log N_floor)
  let C : ℝ := C_sd + (K + 1) / partitionGeneratingSeries x
  refine ⟨C, by positivity, N₀, fun N hN hm ↦ ?_⟩
  have hN_sd' : N_sd ≤ N := le_trans (le_max_left _ _) hN
  have hN_log' : N_log ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_floor' : N_floor ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge3 : 3 ≤ N := by dsimp [N_log] at hN_log'; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h3
  have hML_nonneg : 0 ≤ M * Real.log (N : ℝ) := mul_nonneg hM_pos.le (by linarith)
  let L : ℕ := Nat.floor (M * Real.log (N : ℝ))
  have hL_ge_tail : L_tail ≤ L := by
    have h1 : Real.exp ((L_tail : ℝ) / M) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N_log] at hN_log'; omega))
    have h2 : (L_tail : ℝ) / M ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((L_tail : ℝ) / M)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h3 : (L_tail : ℝ) ≤ Real.log (N : ℝ) * M := (div_le_iff₀ hM_pos).mp h2
    exact Nat.le_floor (by linarith)
  have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
    have h2 : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
    linarith
  have hMlog_le_minc : M * Real.log (N : ℝ) ≤ min_c * (N : ℝ) := by
    have h1 : (2 * M / min_c) ^ 2 ≤ (N : ℝ) := by
      have h' : (2 * M / min_c) ^ 2 + 2 / c ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N_floor] at hN_floor'; omega))
      linarith [show 0 ≤ 2 / c by positivity]
    have h2 : 2 * M / min_c ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le h1
    have h3 : 2 * M ≤ Real.sqrt (N : ℝ) * min_c := (div_le_iff₀ hmin_c).mp h2
    calc M * Real.log (N : ℝ) ≤ M * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sqrt hM_pos.le
      _ = (2 * M) * Real.sqrt (N : ℝ) := by ring
      _ ≤ (min_c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = min_c * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = min_c * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hL_le_m : L ≤ overcrowdingCount c N := by
    have h2c : 2 / c ≤ (N : ℝ) := by
      have h' : (2 * M / min_c) ^ 2 + 2 / c ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N_floor] at hN_floor'; omega))
      linarith [sq_nonneg (2 * M / min_c)]
    have hcN_ge2 : 1 ≤ (c / 2) * (N : ℝ) := by
      have := (div_le_iff₀ hc_pos).mp h2c
      linarith
    have hm_gt' : c * (N : ℝ) - 1 < (overcrowdingCount c N : ℝ) := by
      rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
    have hL_real : (L : ℝ) ≤ (overcrowdingCount c N : ℝ) := by
      have hL_le : (L : ℝ) ≤ M * Real.log (N : ℝ) := Nat.floor_le hML_nonneg
      have hmin : min_c * (N : ℝ) ≤ (c / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le
      linarith
    exact Nat.cast_le.mp hL_real
  have hL_le_nm : L ≤ N - overcrowdingCount c N := by
    have hm_le_cN : (overcrowdingCount c N : ℝ) ≤ c * (N : ℝ) := by
      rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
    have hL_real : (L : ℝ) ≤ ((N - overcrowdingCount c N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      have hL_le : (L : ℝ) ≤ M * Real.log (N : ℝ) := Nat.floor_le hML_nonneg
      have hmin : min_c * (N : ℝ) ≤ (1 - c) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le
      linarith
    exact Nat.cast_le.mp hL_real
  let m : ℕ := overcrowdingCount c N
  let P0 : ℝ := subsetWeight N R (groundSubset hm).1
  have hP0_pos : 0 < P0 := subsetWeight_pos (by omega) hR0 _
  let e := subsetToPartitionVec hm
  have htot_eq :
      ginibreProbOuterCount N R m / P0 =
        ∑ v : PartitionVec N m, subsetWeight N R (e.symm v).1 / P0 := by
    rw [prob_outerCountEvent_eq_sum_subsetWeight (by omega) hR0 m, Finset.sum_div]
    exact (Fintype.sum_bijective e.symm e.symm.bijective _ _ fun _ ↦ rfl).symm
  have hsplit :
      (∑ v : PartitionVec N m, subsetWeight N R (e.symm v).1 / P0) =
        ∑ v ∈ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0 +
        ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0 := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ (typicalPartitionSet N m M))).symm
  obtain ⟨htail_sd, hmain_sd⟩ := hN_sd N hN_sd' hm
  have htail_le :
      ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0 ≤
        K * (N : ℝ) ^ (-10 : ℤ) :=
    ratio_partitionVec_tail_le hm (by omega) hR0 htail_sd
  have htail_nonneg :
      0 ≤ ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0 :=
    Finset.sum_nonneg fun v _ ↦ div_nonneg (subsetWeight_pos (by omega) hR0 _).le hP0_pos.le
  have hexp_eq_x : ∀ v : PartitionVec N m,
      Real.exp (-Real.log (R ^ 2 / (1 - c)) * (∑ j : Fin m, v.1 j : ℝ)) =
        x ^ (∑ j : Fin m, v.1 j) := by
    intro v
    have hinv : R ^ 2 / (1 - c) = x⁻¹ := by dsimp [x]; rw [inv_div]
    rw [← Nat.cast_sum, hinv, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul,
      Real.exp_log hx_pos]
  let S_L : ℝ := ∑ l ∈ Finset.range (L + 1), (Fintype.card (Nat.Partition l) : ℝ) * x ^ l
  have hmain_sum_eq :
      (∑ v ∈ typicalPartitionSet N m M,
          Real.exp (-Real.log (R ^ 2 / (1 - c)) * (∑ j : Fin m, v.1 j : ℝ))) = S_L := by
    simp_rw [hexp_eq_x]
    exact sum_typicalPartitionSet_pow hm hML_nonneg hL_le_m hL_le_nm
  have hmain_diff :
      |∑ v ∈ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0 - S_L| ≤
        C_sd * S_L * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
    conv_lhs => rw [← hmain_sum_eq, ← Finset.sum_sub_distrib]
    calc |∑ v ∈ typicalPartitionSet N m M,
            (subsetWeight N R (e.symm v).1 / P0 -
              Real.exp (-Real.log (R ^ 2 / (1 - c)) * (∑ j : Fin m, v.1 j : ℝ)))|
        ≤ ∑ v ∈ typicalPartitionSet N m M,
            |subsetWeight N R (e.symm v).1 / P0 -
              Real.exp (-Real.log (R ^ 2 / (1 - c)) * (∑ j : Fin m, v.1 j : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ typicalPartitionSet N m M,
            C_sd * Real.exp (-Real.log (R ^ 2 / (1 - c)) * (∑ j : Fin m, v.1 j : ℝ)) *
              ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [← condSubsetWeight_ratio_eq_subsetWeight_ratio hm (by omega) hR0]
          exact hmain_sd v hv
      _ = C_sd * S_L * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hmain_sum_eq]
  have hS_L_le_P : S_L ≤ partitionGeneratingSeries x := by
    rw [partitionGeneratingSeries_def, ← hsum_full.sum_add_tsum_nat_add (L + 1)]
    have htail_nn :
        0 ≤ ∑' l : ℕ, (Fintype.card (Nat.Partition (l + (L + 1))) : ℝ) * x ^ (l + (L + 1)) :=
      tsum_nonneg fun _ ↦ by positivity
    dsimp [S_L]
    linarith
  have htail_ser_le : partitionGeneratingSeries x - S_L ≤ (N : ℝ) ^ (-2 : ℝ) := by
    rw [partitionGeneratingSeries_def, ← hsum_full.sum_add_tsum_nat_add (L + 1)]
    have hshift :
        (∑' l : ℕ, (Fintype.card (Nat.Partition (l + (L + 1))) : ℝ) * x ^ (l + (L + 1))) =
          ∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l) := by
      congr 1; ext l; ring_nf
    have htb :
        (∑' l : ℕ, (Fintype.card (Nat.Partition (L + 1 + l)) : ℝ) * x ^ (L + 1 + l)) ≤
          x ^ ((L + 1 : ℝ) / 2) := hL_tail L hL_ge_tail
    have hrpow_le : x ^ ((L + 1 : ℝ) / 2) ≤ (N : ℝ) ^ (-2 : ℝ) := by
      have hM_lt_L1 : M * Real.log (N : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hexp1 : M * Real.log (N : ℝ) / 2 ≤ ((L : ℝ) + 1) / 2 := by linarith
      calc x ^ ((L + 1 : ℝ) / 2)
          ≤ x ^ (M * Real.log (N : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt.le hexp1
        _ = Real.exp ((M * Real.log (N : ℝ) / 2) * Real.log x) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        _ ≤ Real.exp ((-2 : ℝ) * Real.log (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have : 2 * Real.log (N : ℝ) ≤ ((M / 2) * (-Real.log x)) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right hM_logx (by linarith)
            linarith
        _ = (N : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    dsimp [S_L]
    linarith
  have hinv_le : (N : ℝ)⁻¹ ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) := by gcongr
      _ = (Real.log (N : ℝ)) ^ 3 := by ring
  have hN10_le : (N : ℝ) ^ (-10 : ℤ) ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
    have h1 : (N : ℝ) ^ (-10 : ℤ) ≤ (N : ℝ)⁻¹ := by
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact inv_anti₀ hN_pos (le_self_pow₀ hN_gt1.le (by decide))
    exact h1.trans hinv_le
  have hN2_le : (N : ℝ) ^ (-2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
    have h1 : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      exact inv_anti₀ hN_pos (le_self_pow₀ hN_gt1.le (by decide))
    exact h1.trans hinv_le
  have htot_diff :
      |ginibreProbOuterCount N R m / P0 - partitionGeneratingSeries x| ≤
        (C_sd * partitionGeneratingSeries x + (K + 1)) *
          ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
    rw [htot_eq, hsplit]
    let s₁ : ℝ := ∑ v ∈ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0
    let s₂ : ℝ :=
      ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, subsetWeight N R (e.symm v).1 / P0
    have htri : |s₁ + s₂ - partitionGeneratingSeries x| ≤
        |s₁ - S_L| + |s₂| + |S_L - partitionGeneratingSeries x| := by
      rw [show s₁ + s₂ - partitionGeneratingSeries x =
          (s₁ - S_L) + s₂ + (S_L - partitionGeneratingSeries x) by ring]
      exact abs_add_three _ _ _
    have htail_abs : |s₂| ≤ K * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
      dsimp [s₂]
      rw [abs_of_nonneg htail_nonneg]
      exact htail_le.trans (mul_le_mul_of_nonneg_left hN10_le hK.le)
    have hser_abs :
        |S_L - partitionGeneratingSeries x| ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hS_L_le_P)]
      exact htail_ser_le.trans hN2_le
    have hmain_le' :
        C_sd * S_L * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) ≤
          C_sd * partitionGeneratingSeries x * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
      gcongr
    have htri' : |s₁ + s₂ - partitionGeneratingSeries x| ≤
        (C_sd * partitionGeneratingSeries x + (K + 1)) *
          ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
      have hm1 : |s₁ - S_L| ≤
          C_sd * partitionGeneratingSeries x * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) :=
        hmain_diff.trans hmain_le'
      linarith
    exact htri'
  let E : ℝ := (ginibreProbOuterCount N R m / P0) / partitionGeneratingSeries x - 1
  refine ⟨E, ?_, ?_⟩
  · have hE_eq : E = (ginibreProbOuterCount N R m / P0 - partitionGeneratingSeries x) /
        partitionGeneratingSeries x := by
      dsimp [E]; field_simp [hP_pos.ne']
    rw [hE_eq, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
    calc |ginibreProbOuterCount N R m / P0 - partitionGeneratingSeries x|
        ≤ (C_sd * partitionGeneratingSeries x + (K + 1)) *
            ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := htot_diff
      _ = C * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) * partitionGeneratingSeries x := by
          dsimp [C]; field_simp [hP_pos.ne']
  · change ginibreProbOuterCount N R m / P0 = partitionGeneratingSeries x * (1 + E)
    have h1E : 1 + E = (ginibreProbOuterCount N R m / P0) / partitionGeneratingSeries x := by
      dsimp [E]; ring
    rw [h1E, mul_div_cancel₀ _ hP_pos.ne']

/-- Repaired Theorem 1.1 (`overcrowding probability`) for $0 < R < 1$ and $1 - R^2 < c < 1$:
$$\mathbb{P}_{\mathcal{G}_N}\!\bigl(\#\{\lambda : |\lambda| > R\} = N_c\bigr) =
  \Bigl(\prod_{k = N - N_c}^{N - 1} Q(k + 1, N R^2)\Bigr) \cdot
  \sum_{l=0}^{\infty} p(l) \left(\frac{R^2}{1 - c}\right)^{-l}
  \left(1 + O\!\left(\frac{\log^3 N}{N}\right)\right).$$ -/
theorem overcrowding_probability {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ E : ℝ, |E| ≤ C * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) ∧
        ginibreProbOuterCount N R (overcrowdingCount c N) =
          groundOuterProd N (overcrowdingCount c N) R *
            partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E) := by
  obtain ⟨A, hA, ε, hε, N₁, hN₁⟩ := prod_one_sub_regularizedUpperGamma_ge hR0 hR1 hc0 hc1
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := overcrowding_ratio_to_groundWeight hR0 hR1 hc0 hc1
  let N_exp : ℕ := Nat.ceil ((4 / ε) ^ 2 + 2) + 3
  let C : ℝ := 2 * A + 2 * C₂
  refine ⟨C, by positivity, max N₁ (max N₂ N_exp), fun N hN ↦ ?_⟩
  have hN1' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNexp' : N_exp ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge3 : 3 ≤ N := by dsimp [N_exp] at hNexp'; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1.le N
  obtain ⟨_hinner_lo, _hinner_hi⟩ := hN₁ N hN1'
  obtain ⟨E₂, hE₂, hratio⟩ := hN₂ N hN2' hm
  let P_in : ℝ := ∏ k ∈ Finset.range (N - overcrowdingCount c N),
    (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) ((N : ℝ) * R ^ 2))
  let E₁ : ℝ := P_in - 1
  have hE₁_abs : |E₁| ≤ A * (N : ℝ) * Real.exp (-ε * (N : ℝ)) := by
    rw [abs_le]; constructor <;> dsimp [E₁, P_in] <;> linarith
  have hE₁_le_one : |E₁| ≤ 1 := by
    have hP_nn : 0 ≤ P_in := Finset.prod_nonneg fun k _ ↦
      sub_nonneg.mpr (Real.regularizedUpperGamma_le_one _ _)
    rw [abs_le]; constructor <;> dsimp [E₁, P_in] at * <;> linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
  have hexp_bound : (N : ℝ) * Real.exp (-ε * (N : ℝ)) ≤ 2 / (N : ℝ) := by
    have h4ε : (4 / ε) ^ 2 ≤ (N : ℝ) := by
      have h' : (4 / ε) ^ 2 + 2 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N_exp] at hNexp'; omega))
      linarith
    have h1 : 4 / ε ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le h4ε
    have h2 : 4 ≤ Real.sqrt (N : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have h3 : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have ha := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have hb : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
      linarith
    have h2log : 2 * Real.log (N : ℝ) ≤ ε * (N : ℝ) := by
      calc 2 * Real.log (N : ℝ)
          ≤ 4 * Real.sqrt (N : ℝ) := by linarith
        _ ≤ (ε * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
            gcongr; linarith
        _ = ε * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = ε * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
    have hexp_n : Real.exp (-ε * (N : ℝ)) ≤ (N : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      linarith
    have hpow2 : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    calc (N : ℝ) * Real.exp (-ε * (N : ℝ))
        ≤ (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
          rw [← hpow2]; exact mul_le_mul_of_nonneg_left hexp_n hN_pos.le
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 2 / (N : ℝ) := by gcongr; norm_num
  have hE₁_log : |E₁| ≤ 2 * A * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
    have h1 : 1 / (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) := by gcongr
        _ = (Real.log (N : ℝ)) ^ 3 := by ring
    calc |E₁| ≤ A * ((N : ℝ) * Real.exp (-ε * (N : ℝ))) := hE₁_abs.trans_eq (by ring)
      _ ≤ A * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hexp_bound hA.le
      _ = 2 * A * (1 / (N : ℝ)) := by ring
      _ ≤ 2 * A * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  let E : ℝ := E₁ + E₂ + E₁ * E₂
  refine ⟨E, ?_, ?_⟩
  · have h_log_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) := by positivity
    calc |E| = |E₁ + E₂ + E₁ * E₂| := rfl
      _ ≤ |E₁| + |E₂| + |E₁ * E₂| := abs_add_three _ _ _
      _ = |E₁| + |E₂| + |E₁| * |E₂| := by rw [abs_mul]
      _ ≤ |E₁| + |E₂| + 1 * |E₂| := by gcongr
      _ = |E₁| + 2 * |E₂| := by ring
      _ ≤ 2 * A * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) +
            2 * (C₂ * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))) := by linarith
      _ ≤ C * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
          dsimp [C]; linarith
  · have hP0_ne : subsetWeight N R (groundSubset hm).1 ≠ 0 :=
      (subsetWeight_pos (by omega) hR0 _).ne'
    have hprob : ginibreProbOuterCount N R (overcrowdingCount c N) =
        subsetWeight N R (groundSubset hm).1 *
          partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E₂) := by
      have h := congrArg (· * subsetWeight N R (groundSubset hm).1) hratio
      rw [div_mul_cancel₀ _ hP0_ne] at h
      linarith [show partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E₂) *
          subsetWeight N R (groundSubset hm).1 =
        subsetWeight N R (groundSubset hm).1 *
          partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E₂) by ring]
    rw [hprob, groundSubsetWeight_eq_prod hm R]
    have hPin_eq : P_in = 1 + E₁ := by dsimp [E₁]; ring
    change (P_in * groundOuterProd N (overcrowdingCount c N) R) *
        partitionGeneratingSeries ((1 - c) / R ^ 2) * (1 + E₂) = _
    rw [hPin_eq]
    dsimp [E]
    ring

/-- Exact Theorem 1.1 identity in the hole-event boundary case $c = 1$: for all $N \ge 1$ and
$R > 0$, $N_1 = N$ and
$$\mathbb{P}_{\mathcal{G}_N}\!\bigl(\#\{\lambda : |\lambda| > R\} = N\bigr) =
  \mathbb{P}_{\mathcal{G}_N}(\forall \lambda : |\lambda| > R) \cdot
  \sum_{l=0}^{\infty} p(l) \left(\frac{1 - 1}{R^2}\right)^l =
  \mathrm{groundOuterProd}\,N\,N\,R.$$ -/
theorem overcrowding_probability_hole {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    overcrowdingCount 1 N = N ∧
    ginibreProbOuterCount N R (overcrowdingCount 1 N) =
      groundOuterProd N (overcrowdingCount 1 N) R *
        partitionGeneratingSeries ((1 - (1 : ℝ)) / R ^ 2) := by
  have hm : overcrowdingCount 1 N = N := by
    rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
  refine ⟨hm, ?_⟩
  rw [hm, sub_self, zero_div, partitionGeneratingSeries_zero, mul_one,
    groundOuterProd_hole_eq hN hR]


end

end Papers.arxiv_2511_12654
