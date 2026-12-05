module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messaoud Guesba, Ismail Lakehal, Sid Ahmed
   Ould Ahmed Mahmoud, "Structural properties of 2-C-normal operators", arXiv:2510.06883,
   https://arxiv.org/abs/2510.06883. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_06883/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_06883.Basic

/-!
# Unilateral Weighted Shifts and Example 2.4 Erratum

This module formalizes the unilateral weighted shift analysis on $\ell^2(\mathbb{N}, \mathbb{C})$
from Example 2.4 of `arXiv:2510.06883` (*Structural properties of $2$-$C$-normal operators*),
including exact characterizations of $C$-normality and $2$-$C$-normality with respect to
coordinatewise conjugation `l2CoordConj ℕ`, the counterexample refuting the boundary-free claim,
and the sharp boundary repair:

1. **Bounded unilateral weighted shift (`weightedShift`)**: forward shift $e_k \mapsto \omega_k
   e_{k+1}$ for bounded weight sequences `ω : ℕ → ℂ`, together with its adjoint formula.
2. **Exact characterizations**:
   - `isCNormal_l2CoordConj_weightedShift_iff`: $C$-normal iff $\forall k,\, \omega_k = 0$.
   - `isTwoCNormalWith_l2CoordConj_weightedShift_iff`: $2$-$C$-normal iff $\forall k,\,
     \omega_k = 0 \lor \omega_{k+1} = 0$, equivalently $(\omega_0 = 0 \lor \omega_1 = 0)$ and
     $\forall m,\, \omega_{m+1} = 0 \lor \|\omega_{m+2}\| = \|\omega_m\|$.
3. **Counterexample and repaired separating witness**:
   - `altOneTwoWeights` $(1, 2, 1, 2, \dots)$ satisfies all stated hypotheses yet fails
     $2$-`l2CoordConj ℕ`-normality (`not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo`).
   - Adding the boundary condition $\omega_0 = 0 \lor \omega_1 = 0$ restores $2$-$C$-normality
     (`isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary`), realized by `altZeroOneWeights`
     $(0, 1, 0, 1, \dots)$.

## Main declarations

- `Papers.arxiv_2510_06883.weightedShift`,
  `Papers.arxiv_2510_06883.isCNormal_l2CoordConj_weightedShift_iff`,
  `Papers.arxiv_2510_06883.not_isCNormal_l2CoordConj_weightedShift_of_norm_ne`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_iff_boundary`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary`.
- `Papers.arxiv_2510_06883.altOneTwoWeights`,
  `Papers.arxiv_2510_06883.not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo`,
  `Papers.arxiv_2510_06883.altZeroOneWeights`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_altZeroOne`,
  `Papers.arxiv_2510_06883.not_isCNormal_l2CoordConj_weightedShift_altZeroOne`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Example 2.4 (L242–269): `weightedShift`, `isCNormal_l2CoordConj_weightedShift_iff`,
    `isTwoCNormalWith_l2CoordConj_weightedShift_iff`,
    `not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo`,
    `isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary`,
    `isTwoCNormalWith_l2CoordConj_weightedShift_altZeroOne`,
    `not_isCNormal_l2CoordConj_weightedShift_altZeroOne`.

## Formalization Notes

- `example.tex` (`arXiv:2510.06883`), Example 2.4 (L242–269): claims that every bounded unilateral
  weighted shift $T e_k = \omega_k e_{k+1}$ ($k \ge 1$) satisfying $|\omega_{k_0}| \ne
  |\omega_{k_0 - 1}|$ and $|\omega_{k+1}| = |\omega_{k-1}|$ ($k \ge 2$) is $2$-$C$-normal for
  the canonical conjugation $C e_k = e_k$ (and writes $(C T^*(CT)^2 - (CT)^2 C T^*) e_k$). In
  $0$-indexed coordinates, $2$-$C$-normality holds if and only if $\omega_k = 0 \lor
  \omega_{k+1} = 0$ for all $k$, equivalently $(\omega_0 = 0 \lor \omega_1 = 0)$ together with
  $\omega_{m+1} = 0 \lor \|\omega_{m+2}\| = \|\omega_m\|$. The alternating sequence
  $\omega = (1, 2, 1, 2, \dots)$ satisfies the paper's conditions yet fails $2$-$C$-normality at
  $e_1$ ($0$-based, corresponding to $e_2$ in $1$-based notation;
  `not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo`). Adding $\omega_0 = 0 \lor
  \omega_1 = 0$ repairs the statement (`isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary`),
  illustrated by $\omega = (0, 1, 0, 1, \dots)$
  (`isTwoCNormalWith_l2CoordConj_weightedShift_altZeroOne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap
open scoped ENNReal InnerProductSpace lp

section WeightedShift

private lemma exists_nonneg_bound_of_bddAbove {ω : ℕ → ℂ}
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖ω k‖ ≤ M := by
  obtain ⟨B, hB⟩ := hω
  exact ⟨max B 0, le_max_right B 0, fun k ↦ (hB ⟨k, rfl⟩).trans (le_max_left B 0)⟩

private lemma memℓp_two_summable_sq {f : ℕ → ℂ} (hf : Memℓp f 2) :
    Summable fun n ↦ ‖f n‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    hf.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma lp_norm_le_of_tsum_sq_le {f : ℕ → ℂ} (hf : Memℓp f 2) {x : ℓ²(ℕ, ℂ)}
    {M : ℝ} (hM : 0 ≤ M) (hle : ∑' n, ‖f n‖ ^ 2 ≤ M ^ 2 * ∑' n, ‖x n‖ ^ 2) :
    ‖(⟨f, hf⟩ : ℓ²(ℕ, ℂ))‖ ≤ M * ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hL : ‖(⟨f, hf⟩ : ℓ²(ℕ, ℂ))‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum hp (⟨f, hf⟩ : ℓ²(ℕ, ℂ))
  have hR : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp x
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x))
    (by rw [hL, mul_pow, hR]; exact hle)

private lemma memℓp_weightedShift {ω : ℕ → ℂ} {M : ℝ} (hωM : ∀ k, ‖ω k‖ ≤ M) (x : ℓ²(ℕ, ℂ)) :
    Memℓp (fun | 0 => (0 : ℂ) | k + 1 => ω k * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((memℓp_two_summable_sq (lp.memℓp x)).mul_left (M ^ 2))
  dsimp only; rw [norm_mul, mul_pow]; gcongr; exact hωM k

private lemma memℓp_weightedBackwardShift {ω : ℕ → ℂ} {M : ℝ} (hωM : ∀ k, ‖ω k‖ ≤ M)
    (x : ℓ²(ℕ, ℂ)) : Memℓp (fun k ↦ starRingEnd ℂ (ω k) * x (k + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((summable_nat_add_iff 1).2 (memℓp_two_summable_sq (lp.memℓp x))).mul_left (M ^ 2))
  rw [norm_mul, Complex.norm_conj, mul_pow]; gcongr; exact hωM k

/-- Bounded unilateral weighted forward shift on `ℓ²(ℕ, ℂ)` sending `e_k ↦ ω k • e_{k+1}`. -/
def weightedShift (ω : ℕ → ℂ) (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  let hEx : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖ω k‖ ≤ M := by
    obtain ⟨B, hB⟩ := hω
    exact ⟨max B 0, le_max_right B 0, fun k ↦ (hB ⟨k, rfl⟩).trans (le_max_left B 0)⟩
  let M : ℝ := Classical.choose hEx
  LinearMap.mkContinuous
    { toFun x := ⟨fun | 0 => 0 | k + 1 => ω k * x k, by
        exact memℓp_weightedShift (Classical.choose_spec hEx).2 x⟩
      map_add' x y := by
        ext n
        conv_rhs => rw [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero => dsimp only; rw [add_zero]
        | succ k => dsimp only; rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' c x := by
        ext n
        conv_rhs => rw [lp.coeFn_smul, Pi.smul_apply]
        cases n with
        | zero => dsimp only; rw [smul_zero]
        | succ k =>
          dsimp only; rw [lp.coeFn_smul, Pi.smul_apply]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    M
    (fun x ↦ by
      have hspec := Classical.choose_spec hEx
      have hf := memℓp_weightedShift hspec.2 x
      refine lp_norm_le_of_tsum_sq_le hf hspec.1 ?_
      have hs1 := memℓp_two_summable_sq hf
      rw [hs1.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 1).2 hs1)
        ((memℓp_two_summable_sq (lp.memℓp x)).mul_left _)
      rw [norm_mul, mul_pow]; gcongr; exact hspec.2 k)

/-- Value of `weightedShift ω hω x` at `0`. -/
@[simp, grind =]
theorem weightedShift_apply_zero (ω : ℕ → ℂ) (hω : BddAbove (Set.range fun k ↦ ‖ω k‖))
    (x : ℓ²(ℕ, ℂ)) : weightedShift ω hω x 0 = 0 := by rfl

/-- Value of `weightedShift ω hω x` at `k + 1`. -/
@[simp, grind =]
theorem weightedShift_apply_succ (ω : ℕ → ℂ) (hω : BddAbove (Set.range fun k ↦ ‖ω k‖))
    (x : ℓ²(ℕ, ℂ)) (k : ℕ) : weightedShift ω hω x (k + 1) = ω k * x k := by rfl

/-- Action of `weightedShift ω hω` on the `k`-th standard basis vector `lp.single 2 k 1`. -/
@[simp]
theorem weightedShift_single (ω : ℕ → ℂ) (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) (k : ℕ) :
    weightedShift ω hω (lp.single 2 k (1 : ℂ)) = ω k • lp.single 2 (k + 1) (1 : ℂ) := by
  ext n
  cases n with
  | zero => simp [lp.coeFn_single]
  | succ m =>
    simp only [weightedShift_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_single, Pi.single_apply, Nat.add_right_cancel_iff]
    by_cases h : m = k <;> simp [h]

/-- Coordinate formula for the adjoint `(weightedShift ω hω).adjoint`. -/
@[simp]
theorem adjoint_weightedShift_apply (ω : ℕ → ℂ) (hω : BddAbove (Set.range fun k ↦ ‖ω k‖))
    (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (weightedShift ω hω).adjoint x k = starRingEnd ℂ (ω k) * x (k + 1) := by
  obtain ⟨M, hM, hωM⟩ := exists_nonneg_bound_of_bddAbove hω
  let adj : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
    LinearMap.mkContinuous
      { toFun u := ⟨fun k ↦ starRingEnd ℂ (ω k) * u (k + 1), memℓp_weightedBackwardShift hωM u⟩
        map_add' u v := by
          ext k; conv_rhs => rw [lp.coeFn_add, Pi.add_apply]
          dsimp only; rw [lp.coeFn_add, Pi.add_apply, mul_add]
        map_smul' c u := by
          ext k; conv_rhs => rw [lp.coeFn_smul, Pi.smul_apply]
          dsimp only; rw [lp.coeFn_smul, Pi.smul_apply]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
      M
      (fun u ↦ by
        have hf := memℓp_weightedBackwardShift hωM u
        refine lp_norm_le_of_tsum_sq_le hf hM ?_
        have hs2 := memℓp_two_summable_sq (lp.memℓp u)
        rw [← tsum_mul_left]
        have hle1 : ∑' k, ‖starRingEnd ℂ (ω k) * u (k + 1)‖ ^ 2 ≤
            ∑' k, M ^ 2 * ‖u (k + 1)‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (memℓp_two_summable_sq hf)
            (((summable_nat_add_iff 1).2 hs2).mul_left _)
          rw [norm_mul, Complex.norm_conj, mul_pow]; gcongr; exact hωM k
        have hle2 : ∑' k, M ^ 2 * ‖u (k + 1)‖ ^ 2 ≤ ∑' n, M ^ 2 * ‖u n‖ ^ 2 := by
          rw [(hs2.mul_left (M ^ 2)).tsum_eq_zero_add]
          have h0 : 0 ≤ M ^ 2 * ‖u 0‖ ^ 2 := by positivity
          linarith
        exact hle1.trans hle2)
  have hadj_apply (u : ℓ²(ℕ, ℂ)) (m : ℕ) : adj u m = starRingEnd ℂ (ω m) * u (m + 1) := rfl
  have hadj : (weightedShift ω hω).adjoint = adj := by
    refine ((eq_adjoint_iff adj (weightedShift ω hω)).2 fun u v ↦ ?_).symm
    have hL : ⟪adj u, v⟫_ℂ = ∑' k, ⟪starRingEnd ℂ (ω k) * u (k + 1), v k⟫_ℂ := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun k ↦ by rw [hadj_apply]
    have hs : Summable fun n ↦ ⟪u n, weightedShift ω hω v n⟫_ℂ :=
      lp.summable_inner u (weightedShift ω hω v)
    have hR : ⟪u, weightedShift ω hω v⟫_ℂ = ∑' k, ⟪u (k + 1), ω k * v k⟫_ℂ := by
      rw [lp.inner_eq_tsum, hs.tsum_eq_zero_add]
      have h0 : ⟪u 0, weightedShift ω hω v 0⟫_ℂ = 0 := by
        rw [weightedShift_apply_zero, inner_zero_right]
      rw [h0, zero_add]
      exact tsum_congr fun k ↦ by rw [weightedShift_apply_succ]
    rw [hL, hR]
    refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]; ring
  rw [hadj, hadj_apply]

/-- `(weightedShift ω hω).adjoint` annihilates `lp.single 2 0 1`. -/
@[simp]
theorem adjoint_weightedShift_single_zero (ω : ℕ → ℂ)
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    (weightedShift ω hω).adjoint (lp.single 2 0 (1 : ℂ)) = 0 := by ext k; simp

/-- `(weightedShift ω hω).adjoint` maps `e_{k+1}` to `conj (ω k) • e_k`. -/
@[simp]
theorem adjoint_weightedShift_single_succ (ω : ℕ → ℂ)
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) (k : ℕ) :
    (weightedShift ω hω).adjoint (lp.single 2 (k + 1) (1 : ℂ)) =
      starRingEnd ℂ (ω k) • lp.single 2 k (1 : ℂ) := by
  ext m
  simp only [adjoint_weightedShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_single, Pi.single_apply, Nat.add_right_cancel_iff]
  by_cases h : m = k <;> simp [h]

private lemma single_coord_self (k : ℕ) (c : ℂ) :
    ((c • lp.single 2 k (1 : ℂ)) : ℓ²(ℕ, ℂ)) k = c := by
  rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one]

/-- Exact characterization of `l2CoordConj ℕ`-normality for `weightedShift ω hω`:
it holds if and only if every weight `ω k` is `0`. -/
theorem isCNormal_l2CoordConj_weightedShift_iff (ω : ℕ → ℂ)
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    IsCNormal (l2CoordConj ℕ) (weightedShift ω hω) ↔ ∀ k : ℕ, ω k = 0 := by
  constructor
  · intro hC
    rw [isCNormal_iff] at hC
    have hstep (k : ℕ) :
        l2CoordConj ℕ ((weightedShift ω hω).adjoint (weightedShift ω hω
          (l2CoordConj ℕ (lp.single 2 k (1 : ℂ))))) =
          (ω k * starRingEnd ℂ (ω k)) • lp.single 2 k (1 : ℂ) := by
      rw [l2CoordConj_single, map_one, weightedShift_single, map_smul,
        adjoint_weightedShift_single_succ, smul_smul, map_smulₛₗ, l2CoordConj_single, map_one,
        map_mul, Complex.conj_conj]
      congr 1; ring
    have h0 : ω 0 = 0 := by
      have hv := congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x 0) (hC (lp.single 2 0 (1 : ℂ)))
      rw [hstep 0, adjoint_weightedShift_single_zero, map_zero, single_coord_self, lp.coeFn_zero,
        Pi.zero_apply, Complex.mul_conj', sq_eq_zero_iff, Complex.ofReal_eq_zero,
        norm_eq_zero] at hv
      exact hv
    intro k
    induction k with
    | zero => exact h0
    | succ m ih =>
      have hv := congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x (m + 1)) (hC (lp.single 2 (m + 1) (1 : ℂ)))
      have hR : weightedShift ω hω ((weightedShift ω hω).adjoint (lp.single 2 (m + 1) (1 : ℂ))) =
          0 := by rw [adjoint_weightedShift_single_succ, ih, map_zero, zero_smul, map_zero]
      rw [hstep (m + 1), hR, single_coord_self, lp.coeFn_zero, Pi.zero_apply,
        Complex.mul_conj', sq_eq_zero_iff, Complex.ofReal_eq_zero, norm_eq_zero] at hv
      exact hv
  · intro h0
    have hS : weightedShift ω hω = 0 := by ext x n; cases n <;> simp [h0]
    rw [hS]; exact isCNormal_zero _

/-- In particular, if `‖ω (k + 1)‖ ≠ ‖ω k‖` for some `k`, `weightedShift ω hω` is not
`l2CoordConj ℕ`-normal. -/
theorem not_isCNormal_l2CoordConj_weightedShift_of_norm_ne {ω : ℕ → ℂ}
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) {k₀ : ℕ} (hk₀ : ‖ω (k₀ + 1)‖ ≠ ‖ω k₀‖) :
    ¬ IsCNormal (l2CoordConj ℕ) (weightedShift ω hω) := fun hC ↦
  hk₀ (by simp [(isCNormal_l2CoordConj_weightedShift_iff ω hω).mp hC])

/-- Exact characterization of $2$-`l2CoordConj ℕ`-normality for `weightedShift ω hω`:
it holds if and only if no two consecutive weights are simultaneously nonzero (`∀ k, ω k = 0 ∨
ω (k + 1) = 0`). -/
theorem isTwoCNormalWith_l2CoordConj_weightedShift_iff (ω : ℕ → ℂ)
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    IsTwoCNormalWith (l2CoordConj ℕ) (weightedShift ω hω) ↔
      ∀ k : ℕ, ω k = 0 ∨ ω (k + 1) = 0 := by
  let S := weightedShift ω hω
  let C := l2CoordConj ℕ
  have hC := isConjugation_l2CoordConj ℕ
  constructor
  · intro hS
    rw [isTwoCNormalWith_iff_adjoint_apply hC] at hS
    have hR_succ (k : ℕ) : S.adjoint (C (S.adjoint (S (C (lp.single 2 (k + 1) (1 : ℂ)))))) =
        (starRingEnd ℂ (ω k) * (ω (k + 1) * starRingEnd ℂ (ω (k + 1)))) •
          lp.single 2 k (1 : ℂ) := by
      simp only [C, S, l2CoordConj_single, map_one, weightedShift_single, map_smul,
        adjoint_weightedShift_single_succ, smul_smul, map_smulₛₗ, RingHomCompTriple.comp_apply,
        RingHom.id_apply, map_mul]
      congr 1; ring
    have hbase : ω 0 = 0 ∨ ω 1 = 0 := by
      have hadj1 := adjoint_weightedShift_single_succ ω hω 0
      have hL : C (S (S.adjoint (C (S.adjoint (lp.single 2 1 (1 : ℂ)))))) = 0 := by
        simp only [C, S, hadj1, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
          l2CoordConj_single, map_one, adjoint_weightedShift_single_zero, smul_zero, map_zero]
      have hv := congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x 0) (hS (lp.single 2 1 (1 : ℂ)))
      rw [hL, hR_succ 0, lp.coeFn_zero, Pi.zero_apply, single_coord_self, Complex.mul_conj'] at hv
      rcases mul_eq_zero.mp hv.symm with h0 | h1
      · exact Or.inl (by simpa using congrArg (starRingEnd ℂ) h0)
      · rw [sq_eq_zero_iff, Complex.ofReal_eq_zero, norm_eq_zero] at h1
        exact Or.inr h1
    intro k
    induction k with
    | zero => exact hbase
    | succ m ih =>
      by_contra hboth; push Not at hboth; rcases hboth with ⟨hm1, hm2⟩
      have hadjm1 := adjoint_weightedShift_single_succ ω hω m
      have hadjm2 := adjoint_weightedShift_single_succ ω hω (m + 1)
      have hL : C (S (S.adjoint (C (S.adjoint (lp.single 2 (m + 2) (1 : ℂ)))))) =
          (starRingEnd ℂ (ω (m + 1)) * (ω m * starRingEnd ℂ (ω m))) •
            lp.single 2 (m + 1) (1 : ℂ) := by
        simp only [C, S, hadjm2, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
          l2CoordConj_single, map_one, hadjm1, smul_smul, weightedShift_single, map_mul]
        congr 1; ring
      have hv := congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x (m + 1)) (hS (lp.single 2 (m + 2) (1 : ℂ)))
      rw [hL, hR_succ (m + 1), single_coord_self, single_coord_self] at hv
      have hconj_m1 : starRingEnd ℂ (ω (m + 1)) ≠ 0 := fun h0 ↦
        hm1 (by simpa using congrArg (starRingEnd ℂ) h0)
      have hcancel := mul_left_cancel₀ hconj_m1 hv
      rw [Complex.mul_conj', Complex.mul_conj'] at hcancel
      have hnorm : ‖ω m‖ ^ 2 = ‖ω (m + 2)‖ ^ 2 := by exact_mod_cast hcancel
      have hm0 : ω m ≠ 0 := fun hz ↦ by
        rw [hz, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hnorm
        exact hm2 hnorm
      exact hm0 (ih.resolve_right hm1)
  · intro hdisj
    rw [isTwoCNormalWith_iff_adjoint_apply hC]
    intro x
    have hL : C (S (S.adjoint (C (S.adjoint x)))) = 0 := by
      ext n
      cases n with
      | zero => simp [C, S]
      | succ k =>
        simp only [C, S, l2CoordConj_apply, weightedShift_apply_succ,
          adjoint_weightedShift_apply, map_mul, Complex.conj_conj, lp.coeFn_zero, Pi.zero_apply]
        rcases hdisj k with hk | hk <;> simp [hk]
    have hR : S.adjoint (C (S.adjoint (S (C x)))) = 0 := by
      ext n
      simp only [C, S, adjoint_weightedShift_apply, l2CoordConj_apply,
        weightedShift_apply_succ, map_mul, Complex.conj_conj, lp.coeFn_zero, Pi.zero_apply]
      rcases hdisj n with hn | hn <;> simp [hn]
    rw [hL, hR]

/-- Boundary-and-recurrence equivalence for $2$-`l2CoordConj ℕ`-normality of
`weightedShift ω hω`. -/
theorem isTwoCNormalWith_l2CoordConj_weightedShift_iff_boundary (ω : ℕ → ℂ)
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖)) :
    IsTwoCNormalWith (l2CoordConj ℕ) (weightedShift ω hω) ↔
      (ω 0 = 0 ∨ ω 1 = 0) ∧ ∀ m : ℕ, ω (m + 1) = 0 ∨ ‖ω (m + 2)‖ = ‖ω m‖ := by
  rw [isTwoCNormalWith_l2CoordConj_weightedShift_iff ω hω]
  refine ⟨fun h ↦ ⟨h 0, fun m ↦ ?_⟩, fun ⟨h0, hrec⟩ k ↦ ?_⟩
  · by_cases hm1 : ω (m + 1) = 0
    · exact Or.inl hm1
    · exact Or.inr (by rw [(h m).resolve_right hm1, (h (m + 1)).resolve_left hm1])
  · induction k with
    | zero => exact h0
    | succ m ih =>
      by_cases hm1 : ω (m + 1) = 0
      · exact Or.inl hm1
      · refine Or.inr ?_
        have hnorm := (hrec m).resolve_left hm1
        rw [ih.resolve_right hm1, norm_zero] at hnorm
        exact norm_eq_zero.mp hnorm

/-- Repaired positive result for weighted shifts: adding the boundary constraint
`ω 0 = 0 ∨ ω 1 = 0` to `∀ m, ‖ω (m + 2)‖ = ‖ω m‖` yields $2$-`l2CoordConj ℕ`-normality. -/
theorem isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary {ω : ℕ → ℂ}
    (hω : BddAbove (Set.range fun k ↦ ‖ω k‖))
    (h0 : ω 0 = 0 ∨ ω 1 = 0) (hrec : ∀ m : ℕ, ‖ω (m + 2)‖ = ‖ω m‖) :
    IsTwoCNormalWith (l2CoordConj ℕ) (weightedShift ω hω) :=
  (isTwoCNormalWith_l2CoordConj_weightedShift_iff_boundary ω hω).mpr ⟨h0, fun m ↦ Or.inr (hrec m)⟩

/-- Alternating weight sequence `(1, 2, 1, 2, ...)` refuting the boundary-free weighted-shift
claim. -/
def altOneTwoWeights (k : ℕ) : ℂ := if k % 2 = 0 then 1 else 2

/-- `altOneTwoWeights` is bounded above in norm. -/
theorem bddAbove_altOneTwoWeights : BddAbove (Set.range fun k ↦ ‖altOneTwoWeights k‖) :=
  ⟨2, by rintro _ ⟨k, rfl⟩; dsimp [altOneTwoWeights]; split_ifs <;> norm_num⟩

/-- `altOneTwoWeights` satisfies the norm-inequality hypothesis `‖ω 1‖ ≠ ‖ω 0‖`. -/
theorem norm_altOneTwoWeights_one_ne_zero :
    ‖altOneTwoWeights 1‖ ≠ ‖altOneTwoWeights 0‖ := by simp [altOneTwoWeights]

/-- `altOneTwoWeights` satisfies the two-step modulus recurrence `‖ω (m + 2)‖ = ‖ω m‖`. -/
theorem norm_altOneTwoWeights_add_two (m : ℕ) :
    ‖altOneTwoWeights (m + 2)‖ = ‖altOneTwoWeights m‖ := by simp [altOneTwoWeights]

/-- Disproof of the boundary-free weighted-shift claim: `weightedShift altOneTwoWeights` satisfies
all stated hypotheses (`BddAbove`, `‖ω 1‖ ≠ ‖ω 0‖`, `‖ω (m + 2)‖ = ‖ω m‖`) yet is not
$2$-`l2CoordConj ℕ`-normal. -/
theorem not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo :
    ¬ IsTwoCNormalWith (l2CoordConj ℕ)
      (weightedShift altOneTwoWeights bddAbove_altOneTwoWeights) := by
  rw [isTwoCNormalWith_l2CoordConj_weightedShift_iff]; push Not
  exact ⟨0, by simp [altOneTwoWeights], by simp [altOneTwoWeights]⟩

/-- Repaired separating weight sequence `(0, 1, 0, 1, ...)`. -/
def altZeroOneWeights (k : ℕ) : ℂ := if k % 2 = 0 then 0 else 1

/-- `altZeroOneWeights` is bounded above in norm. -/
theorem bddAbove_altZeroOneWeights : BddAbove (Set.range fun k ↦ ‖altZeroOneWeights k‖) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; dsimp [altZeroOneWeights]; split_ifs <;> norm_num⟩

/-- `altZeroOneWeights` satisfies `‖ω 1‖ ≠ ‖ω 0‖`. -/
theorem norm_altZeroOneWeights_one_ne_zero :
    ‖altZeroOneWeights 1‖ ≠ ‖altZeroOneWeights 0‖ := by simp [altZeroOneWeights]

/-- `altZeroOneWeights` satisfies `‖ω (m + 2)‖ = ‖ω m‖`. -/
theorem norm_altZeroOneWeights_add_two (m : ℕ) :
    ‖altZeroOneWeights (m + 2)‖ = ‖altZeroOneWeights m‖ := by simp [altZeroOneWeights]

/-- `weightedShift altZeroOneWeights` is $2$-`l2CoordConj ℕ`-normal. -/
theorem isTwoCNormalWith_l2CoordConj_weightedShift_altZeroOne :
    IsTwoCNormalWith (l2CoordConj ℕ)
      (weightedShift altZeroOneWeights bddAbove_altZeroOneWeights) :=
  isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary bddAbove_altZeroOneWeights
    (Or.inl (by simp [altZeroOneWeights])) norm_altZeroOneWeights_add_two

/-- `weightedShift altZeroOneWeights` fails `l2CoordConj ℕ`-normality. -/
theorem not_isCNormal_l2CoordConj_weightedShift_altZeroOne :
    ¬ IsCNormal (l2CoordConj ℕ)
      (weightedShift altZeroOneWeights bddAbove_altZeroOneWeights) :=
  not_isCNormal_l2CoordConj_weightedShift_of_norm_ne bddAbove_altZeroOneWeights
    norm_altZeroOneWeights_one_ne_zero

end WeightedShift

end Papers.arxiv_2510_06883
