module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17181.SymmetricShift
public import Papers.arxiv_2507_17181.AntisymmetricShift

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source-Claim Counterexamples for Weighted Shift Tensor Products

Genuine-carrier counterexamples on `lp (fun _ : ℕ ↦ ℂ) 2`, `SymTensorHilbert`,
`AltTensorHilbert`, and `Sym ℕ n` demonstrating statement discrepancies and proof-step
counterexamples in *The norms for symmetric and antisymmetric tensor products of the weighted shift
operators*
(`Norms_of_symmetric_tensor_of_operators-final-version.tex`),
verified under standard Lean axioms.

## Main declarations

* Equal-operator symmetric tensor power identity and Section 3.1 counterexample:
  `Papers.arxiv_2507_17181.norm_symTensorOp_const`,
  `Papers.arxiv_2507_17181.norm_symTensorOp_pair_self`,
  `Papers.arxiv_2507_17181.spikeHalfWeight`,
  `Papers.arxiv_2507_17181.spikeHalfWeight_def`,
  `Papers.arxiv_2507_17181.spikeHalf_equal_powers_counterexample`.
* Symmetric pure-tensor coordinate-sum counterexample:
  `Papers.arxiv_2507_17181.symTprod_coord_orthogonality_counterexample`.
* Classical Dirichlet shift non-regularity:
  `Papers.arxiv_2507_17181.dirichletShiftWeight`,
  `Papers.arxiv_2507_17181.dirichletShiftWeight_def`,
  `Papers.arxiv_2507_17181.dirichletShift_not_isRegularWeight_counterexample`.
* Combinatorial and weight-limit counterexamples:
  `Papers.arxiv_2507_17181.defect_union_missing_zero_fiber_counterexample`,
  `Papers.arxiv_2507_17181.shiftBeta_zero_shift_not_strict_counterexample`,
  `Papers.arxiv_2507_17181.antisym_shiftBeta_zero_shift_not_strict_counterexample`,
  `Papers.arxiv_2507_17181.symGood_ratio_zero_weight_counterexample`.

## Source correspondence

* Section 3.1 (lines 806–821, `\eqref{eq2.34}`): `norm_symTensorOp_const`,
  `norm_symTensorOp_pair_self`, `spikeHalfWeight`, `spikeHalf_equal_powers_counterexample`.
* Section 4 (line 1193, proof of `\label{prop3.1}`): `symTprod_coord_orthogonality_counterexample`.
* Section 1 (Remark 1.4(2), line 178): `dirichletShiftWeight`,
  `dirichletShift_not_isRegularWeight_counterexample`.
* Section 2 (union after `\eqref{eq8}`) and Section 3.2:
  `defect_union_missing_zero_fiber_counterexample`,
  `shiftBeta_zero_shift_not_strict_counterexample`,
  `antisym_shiftBeta_zero_shift_not_strict_counterexample`,
  `symGood_ratio_zero_weight_counterexample`.

## Formalization Notes

* **Section 3.1 (`\eqref{eq2.34}`, lines 814–821)**: The printed `(2) ⇒ (1)` step normalizes
  `‖S_α‖ = 1` with `|α_0| = 1` and `|α_k| ≤ δ < 1` for `k ≥ 1`, then claims that for some
  `K ≥ 2` one has `‖S_α^K ⊙ S_α^K‖ < ‖S_α^K‖ · ‖S_α^K‖ = 1`. In fact
  `‖T ⊙ T‖ = ‖T‖ · ‖T‖` holds identically for every bounded operator `T`
  (`norm_symTensorOp_pair_self`), and for `spikeHalfWeight` (`α_0 = 1`, `α_k = 1/2` for `k ≥ 1`)
  one has `‖S_α^K‖ = 2^{-(K - 1)} ≠ 1` and `‖S_α^K ⊙ S_α^K‖ = ‖S_α^K‖^2` for every `K ≥ 2`
  (`spikeHalf_equal_powers_counterexample`).
* **Section 4 (line 1193)**: The printed proof writes
  `‖x_1 ⊙ ⋯ ⊙ x_n‖^2 = ∑ ‖x_{1,i_1} ⋯ x_{n,i_n}‖^2 ‖e_{i_1} ⊙ ⋯ ⊙ e_{i_n}‖^2`, implicitly
  treating `{e_{i_1} ⊙ ⋯ ⊙ e_{i_n}}` as orthogonal across ordered tuples rather than unordered
  multisets; for `x₁ = e₀ + e₁` and `x₂ = e₀ - e₁`, the true squared norm is `2` while the
  ordered coordinate sum is `3` (`symTprod_coord_orthogonality_counterexample`).
* **Section 1 (Remark 1.4(2), line 178)**: Multiplication by `z` on the classical Dirichlet space
  (`α_k = √((k + 2)/(k + 1)) → 1`) satisfies `α_0 = √2 > 1`, so it is not regular and fails
  tensor-norm multiplicativity (`dirichletShift_not_isRegularWeight_counterexample`).
* **Section 2 & Section 3.2**: (i) The union display after `\eqref{eq8}` writes
  `⋃_{m=1}^{ℳ-1} E_{r,m}`, omitting the `m = 0` empty-preimage fiber
  (`defect_union_missing_zero_fiber_counterexample`); (ii) `\label{lem248}` and `\label{lemA248}`
  write strict `>` for `|β_{i_a, l_{π(a)}}|`, whereas equality `1 = 1` holds whenever `l_{π(a)} = 0`
  (`shiftBeta_zero_shift_not_strict_counterexample`,
  `antisym_shiftBeta_zero_shift_not_strict_counterexample`); and (iii) `\label{lem2.7}` omits the
  standing `‖α_k‖ → 1` assumption from `\label{lemma2.6}` (for `α ≡ 0`, the good fiber is
  always empty, `symGood_ratio_zero_weight_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17181

open Filter
open scoped Finset InnerProduct InnerProductSpace Nat Topology

/-! ### Equal-operator symmetric power identity and Section 3.1 counterexample -/

section EqualOperatorSymmetricPower

/-- For any bounded linear operator `T` on a complex inner product space `H` and any `n ≥ 1`, the
symmetric `n`-fold tensor product operator `symTensorOp (fun _ ↦ T)` has operator norm equal to
`‖T‖ ^ n`. -/
theorem norm_symTensorOp_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (hn : 1 ≤ n) (T : H →L[ℂ] H) :
    ‖InnerProductSpace.symTensorOp (fun _ : Fin n ↦ T)‖ = ‖T‖ ^ n := by
  let S := InnerProductSpace.symTensorOp (fun _ : Fin n ↦ T)
  have hupper : ‖S‖ ≤ ‖T‖ ^ n :=
    (InnerProductSpace.norm_symTensorOp_le (fun _ : Fin n ↦ T)).trans_eq (by simp)
  let C : ℝ := ‖S‖ ^ ((n : ℝ)⁻¹)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (norm_nonneg S) _
  have hC_pow : C ^ n = ‖S‖ := by
    dsimp only [C]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg S),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hT_le : ‖T‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound T hC_nn fun x ↦ ?_
    have hpow : ‖T x‖ ^ n ≤ ‖S‖ * ‖x‖ ^ n := by
      calc ‖T x‖ ^ n
          = ‖InnerProductSpace.symTprod ℂ (fun _ : Fin n ↦ T x)‖ :=
            (InnerProductSpace.norm_symTprod_const (𝕜 := ℂ) (n := n) (T x)).symm
        _ = ‖S (InnerProductSpace.symTprod ℂ (fun _ : Fin n ↦ x))‖ := by
            rw [show S = InnerProductSpace.symTensorOp (fun _ : Fin n ↦ T) from rfl,
              InnerProductSpace.symTensorOp_symTprod_const]
        _ ≤ ‖S‖ * ‖InnerProductSpace.symTprod ℂ (fun _ : Fin n ↦ x)‖ :=
            ContinuousLinearMap.le_opNorm S _
        _ = ‖S‖ * ‖x‖ ^ n := by rw [InnerProductSpace.norm_symTprod_const]
    rw [← hC_pow, ← mul_pow] at hpow
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg x))
      (by omega : n ≠ 0)).mp hpow
  have hlower : ‖T‖ ^ n ≤ ‖S‖ := by
    calc ‖T‖ ^ n ≤ C ^ n := pow_le_pow_left₀ (norm_nonneg T) hT_le n
      _ = ‖S‖ := hC_pow
  exact le_antisymm hupper hlower

/-- For any bounded linear operator `T` on a complex inner product space `H`, the binary symmetric
tensor product `symTensorOp ![T, T]` has operator norm `‖T‖ * ‖T‖`. -/
theorem norm_symTensorOp_pair_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    ‖InnerProductSpace.symTensorOp ![T, T]‖ = ‖T‖ * ‖T‖ := by
  have hfam : ![T, T] = fun _ : Fin 2 ↦ T := funext fun r ↦ by fin_cases r <;> rfl
  rw [hfam, norm_symTensorOp_const (by decide : 1 ≤ 2) T, sq]

/-- Convergent non-regular weight sequence taking value `1` at index `0` and `2⁻¹` at all
positive indices. -/
def spikeHalfWeight (k : ℕ) : ℂ := if k = 0 then 1 else (2⁻¹ : ℂ)

/-- Unfolding identity for `spikeHalfWeight`. -/
theorem spikeHalfWeight_def (k : ℕ) :
    spikeHalfWeight k = if k = 0 then 1 else (2⁻¹ : ℂ) := by rfl

private lemma norm_shiftBeta_spikeHalfWeight (k K : ℕ) (hK : 1 ≤ K) :
    ‖shiftBeta spikeHalfWeight k (K : ℤ)‖ =
      if k = 0 then (2⁻¹ : ℝ) ^ (K - 1) else (2⁻¹ : ℝ) ^ K := by
  rw [shiftBeta_ofNat]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hKeq : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hKeq, Finset.prod_range_succ']
    have hprod : ∏ m ∈ Finset.range (K - 1), spikeHalfWeight (0 + (m + 1)) =
        ∏ _m ∈ Finset.range (K - 1), (2⁻¹ : ℂ) :=
      Finset.prod_congr rfl fun m _ ↦ by
        rw [spikeHalfWeight_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [hprod, Finset.prod_const, Finset.card_range, spikeHalfWeight_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, norm_pow, norm_inv, Complex.norm_ofNat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hprod : ∏ m ∈ Finset.range K, spikeHalfWeight (k + m) =
        ∏ _m ∈ Finset.range K, (2⁻¹ : ℂ) :=
      Finset.prod_congr rfl fun m _ ↦ by
        rw [spikeHalfWeight_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [hprod, Finset.prod_const, Finset.card_range, norm_pow, norm_inv, Complex.norm_ofNat]

/-- Counterexample on `lp (fun _ : ℕ ↦ ℂ) 2` using `spikeHalfWeight`: the weight converges to
`2⁻¹`, fails regularity, has unit shift norm with all tail weights strictly below `3 / 4`, yet
for every `K ≥ 2` the symmetric square of its `K`-th power satisfies exact norm multiplicativity
`‖symTensorOp ![S^K, S^K]‖ = ‖S^K‖ * ‖S^K‖` with `‖S^K‖ = 2⁻¹ ^ (K - 1) ≠ 1`, while the
mixed pair `symTensorOp ![S, id]` is strictly contractive. -/
theorem spikeHalf_equal_powers_counterexample :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let e₀ : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    ∃ hα : BddAbove (Set.range fun k ↦ ‖spikeHalfWeight k‖),
      Filter.Tendsto spikeHalfWeight Filter.atTop (𝓝 (2⁻¹ : ℂ)) ∧
      ¬ IsRegularWeight spikeHalfWeight ∧
      ‖weightedShift e₀ spikeHalfWeight hα‖ = 1 ∧
      ‖spikeHalfWeight 0‖ = 1 ∧ (∀ k ≥ 1, ‖spikeHalfWeight k‖ < 3 / 4) ∧
      (∀ K : ℕ, 2 ≤ K →
        ‖InnerProductSpace.symTensorOp
          ![weightedShift e₀ spikeHalfWeight hα ^ K,
            weightedShift e₀ spikeHalfWeight hα ^ K]‖ =
          ‖weightedShift e₀ spikeHalfWeight hα ^ K‖ *
            ‖weightedShift e₀ spikeHalfWeight hα ^ K‖ ∧
        ‖weightedShift e₀ spikeHalfWeight hα ^ K‖ = (2⁻¹ : ℝ) ^ (K - 1) ∧
        ‖weightedShift e₀ spikeHalfWeight hα ^ K‖ ≠ 1) ∧
      ‖InnerProductSpace.symTensorOp
        ![weightedShift e₀ spikeHalfWeight hα, ContinuousLinearMap.id ℂ H₀]‖ <
        ‖weightedShift e₀ spikeHalfWeight hα‖ := by
  intro H₀ e₀
  have htend : Filter.Tendsto spikeHalfWeight Filter.atTop (𝓝 (2⁻¹ : ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [spikeHalfWeight_def, ite_eq_right_iff.mpr (fun h ↦ by omega)])
  have hα : BddAbove (Set.range fun k ↦ ‖spikeHalfWeight k‖) :=
    bddAbove_range_norm_of_tendsto htend
  have hnot : ¬ IsRegularWeight spikeHalfWeight := fun hreg ↦ by
    have h0 := (isRegularWeight_iff_norm_le htend).mp hreg 0
    rw [spikeHalfWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), norm_one, norm_inv,
      Complex.norm_ofNat] at h0
    norm_num at h0
  have hnormS : ‖weightedShift e₀ spikeHalfWeight hα‖ = 1 := by
    rw [norm_weightedShift]
    refine le_antisymm (Real.iSup_le (fun k ↦ ?_) zero_le_one) ?_
    · rw [spikeHalfWeight_def]; split_ifs <;> norm_num
    · have h0 := le_ciSup hα 0
      rwa [spikeHalfWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), norm_one] at h0
  refine ⟨hα, htend, hnot, hnormS, ?_, ?_, fun K hK ↦ ?_, ?_⟩
  · rw [spikeHalfWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), norm_one]
  · intro k hk
    rw [spikeHalfWeight_def, ite_eq_right_iff.mpr (fun h ↦ by omega), norm_inv, Complex.norm_ofNat]
    norm_num
  · have hK1 : 1 ≤ K := by omega
    have hpow_le : (2⁻¹ : ℝ) ^ K ≤ (2⁻¹ : ℝ) ^ (K - 1) := by
      rw [show K = (K - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
    have hterm_le : ∀ k : ℕ, ‖shiftBeta spikeHalfWeight k (K : ℤ)‖ ≤ (2⁻¹ : ℝ) ^ (K - 1) :=
      fun k ↦ by
        rw [norm_shiftBeta_spikeHalfWeight k K hK1]
        split_ifs
        · exact le_rfl
        · exact hpow_le
    refine ⟨norm_symTensorOp_pair_self _, ?_, ?_⟩
    · rw [norm_weightedShift_pow]
      have hbdd : BddAbove (Set.range fun k ↦ ‖shiftBeta spikeHalfWeight k (K : ℤ)‖) :=
        ⟨(2⁻¹ : ℝ) ^ (K - 1), by rintro _ ⟨k, rfl⟩; exact hterm_le k⟩
      refine le_antisymm (Real.iSup_le hterm_le (pow_nonneg (by norm_num) _)) ?_
      have h0 := le_ciSup hbdd 0
      rwa [norm_shiftBeta_spikeHalfWeight 0 K hK1,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
    · rw [norm_weightedShift_pow]
      have hlt : ⨆ k : ℕ, ‖shiftBeta spikeHalfWeight k (K : ℤ)‖ < 1 :=
        (Real.iSup_le hterm_le (pow_nonneg (by norm_num) _)).trans_lt
          (pow_lt_one₀ (by norm_num) (by norm_num) (by omega : K - 1 ≠ 0))
      exact hlt.ne
  · exact opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight e₀ hα htend hnot

end EqualOperatorSymmetricPower

/-! ### Symmetric pure-tensor coordinate-sum counterexample -/

section CoordinateSumCounterexample

/-- On `lp (fun _ : ℕ ↦ ℂ) 2` with the standard orthonormal basis `e₀`, the vectors
`x₁ = e₀ 0 + e₀ 1` and `x₂ = e₀ 0 - e₀ 1` satisfy `‖symTprod ℂ ![x₁, x₂]‖ ^ 2 = 2`, whereas the
ordered coordinate sum of
`‖e₀.repr x₁ p.1 * e₀.repr x₂ p.2‖ ^ 2 * ‖symTprod ℂ ![e₀ p.1, e₀ p.2]‖ ^ 2` over `ℕ × ℕ` equals
`3`. -/
theorem symTprod_coord_orthogonality_counterexample :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let e₀ : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    let x₁ : H₀ := e₀ 0 + e₀ 1
    let x₂ : H₀ := e₀ 0 - e₀ 1
    ‖InnerProductSpace.symTprod ℂ ![x₁, x₂]‖ ^ 2 = 2 ∧
    HasSum (fun p : ℕ × ℕ ↦ ‖e₀.repr x₁ p.1 * e₀.repr x₂ p.2‖ ^ 2 *
      ‖InnerProductSpace.symTprod ℂ ![e₀ p.1, e₀ p.2]‖ ^ 2) 3 ∧
    ‖InnerProductSpace.symTprod ℂ ![x₁, x₂]‖ ^ 2 ≠
      ∑' p : ℕ × ℕ, ‖e₀.repr x₁ p.1 * e₀.repr x₂ p.2‖ ^ 2 *
        ‖InnerProductSpace.symTprod ℂ ![e₀ p.1, e₀ p.2]‖ ^ 2 := by
  intro H₀ e₀ x₁ x₂
  have horth : ∀ a b : ℕ, ⟪e₀ a, e₀ b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp e₀.orthonormal
  have h11 : ⟪x₁, x₁⟫_ℂ = 2 := by
    dsimp only [x₁]
    rw [inner_add_left, inner_add_right, inner_add_right, horth 0 0, horth 0 1, horth 1 0,
      horth 1 1]
    norm_num
  have h22 : ⟪x₂, x₂⟫_ℂ = 2 := by
    dsimp only [x₂]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, horth 0 0, horth 0 1, horth 1 0,
      horth 1 1]
    norm_num
  have h12 : ⟪x₁, x₂⟫_ℂ = 0 := by
    dsimp only [x₁, x₂]
    rw [inner_add_left, inner_sub_right, inner_sub_right, horth 0 0, horth 0 1, horth 1 0,
      horth 1 1]
    norm_num
  have h21 : ⟪x₂, x₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h12, map_zero]
  have hnorm_sq : ‖InnerProductSpace.symTprod ℂ ![x₁, x₂]‖ ^ 2 = 2 := by
    have hre : ‖InnerProductSpace.symTprod ℂ ![x₁, x₂]‖ ^ 2 =
        RCLike.re ⟪InnerProductSpace.symTprod ℂ ![x₁, x₂],
          InnerProductSpace.symTprod ℂ ![x₁, x₂]⟫_ℂ :=
      (inner_self_eq_norm_sq _).symm
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    rw [hre, InnerProductSpace.inner_symTprod_symTprod, huniv, Finset.sum_pair hne]
    simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h11, h22, h12, h21]
    norm_num
  have hrepr1 : ∀ k : ℕ, e₀.repr x₁ k = (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) :=
    fun k ↦ by
      dsimp only [x₁]
      rw [map_add, lp.coeFn_add, Pi.add_apply, e₀.repr_self, e₀.repr_self, lp.coeFn_single,
        lp.coeFn_single, Pi.single_apply, Pi.single_apply]
  have hrepr2 : ∀ k : ℕ, e₀.repr x₂ k = (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) :=
    fun k ↦ by
      dsimp only [x₂]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, e₀.repr_self, e₀.repr_self, lp.coeFn_single,
        lp.coeFn_single, Pi.single_apply, Pi.single_apply]
  have hbasis_self : ∀ k : ℕ, ‖InnerProductSpace.symTprod ℂ ![e₀ k, e₀ k]‖ ^ 2 = 1 := fun k ↦ by
    have hconst : ![e₀ k, e₀ k] = fun _ : Fin 2 ↦ e₀ k := funext fun r ↦ by fin_cases r <;> rfl
    rw [hconst, InnerProductSpace.norm_symTprod_const, e₀.orthonormal.norm_eq_one k, one_pow,
      one_pow]
  have hbasis_ne : ∀ {a b : ℕ}, a ≠ b →
      ‖InnerProductSpace.symTprod ℂ ![e₀ a, e₀ b]‖ ^ 2 = 1 / 2 := fun {a b} hab ↦ by
    have hinj : Function.Injective ![a, b] := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all
    have hfun : ![e₀ a, e₀ b] = fun r : Fin 2 ↦ e₀ (![a, b] r) :=
      funext fun r ↦ by fin_cases r <;> rfl
    rw [hfun, InnerProductSpace.norm_symTprod_orthonormal_injective e₀.orthonormal hinj, inv_pow,
      Nat.factorial_two, Nat.cast_ofNat, Real.sq_sqrt (by norm_num)]
    norm_num
  let g : ℕ × ℕ → ℝ := fun p ↦
    (if p = (0, 0) then 1 else 0) + (if p = (0, 1) then 1 / 2 else 0) +
      (if p = (1, 0) then 1 / 2 else 0) + (if p = (1, 1) then 1 else 0)
  have hg_sum : HasSum g 3 := by
    have hsum := (((hasSum_ite_eq (0, 0) (1 : ℝ)).add
      (hasSum_ite_eq (0, 1) (1 / 2 : ℝ))).add
      (hasSum_ite_eq (1, 0) (1 / 2 : ℝ))).add
      (hasSum_ite_eq (1, 1) (1 : ℝ))
    norm_num at hsum
    exact hsum
  have hhas : HasSum (fun p : ℕ × ℕ ↦ ‖e₀.repr x₁ p.1 * e₀.repr x₂ p.2‖ ^ 2 *
      ‖InnerProductSpace.symTprod ℂ ![e₀ p.1, e₀ p.2]‖ ^ 2) 3 := by
    refine hg_sum.congr_fun fun p ↦ ?_
    rcases p with ⟨a, b⟩
    dsimp only [g]
    rcases a with _ | _ | a <;> rcases b with _ | _ | b
    · rw [hbasis_self, hrepr1, hrepr2]; norm_num
    · rw [hbasis_ne (by decide : (0 : ℕ) ≠ 1), hrepr1, hrepr2]; norm_num
    · rw [hrepr2]; simp
    · rw [hbasis_ne (by decide : (1 : ℕ) ≠ 0), hrepr1, hrepr2]; norm_num
    · rw [hbasis_self, hrepr1, hrepr2]; norm_num
    · rw [hrepr2]; simp
    · rw [hrepr1]; simp
    · rw [hrepr1]; simp
    · rw [hrepr1]; simp
  refine ⟨hnorm_sq, hhas, ?_⟩
  rw [hnorm_sq, hhas.tsum_eq]
  norm_num

end CoordinateSumCounterexample

/-! ### Classical Dirichlet shift non-regularity -/

section DirichletShift

/-- Weight sequence `k ↦ √((k + 2) / (k + 1))` for multiplication by the coordinate variable on
the classical Dirichlet space. -/
def dirichletShiftWeight (k : ℕ) : ℂ :=
  Complex.ofReal (Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1)))

/-- Unfolding identity for `dirichletShiftWeight`. -/
theorem dirichletShiftWeight_def (k : ℕ) :
    dirichletShiftWeight k =
      Complex.ofReal (Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1))) := by rfl

private lemma norm_dirichletShiftWeight (k : ℕ) :
    ‖dirichletShiftWeight k‖ = Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  rw [dirichletShiftWeight_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The Dirichlet shift weight converges to `1`, fails weight regularity, has operator norm `√2`,
and satisfies strict norm drops for both symmetric and antisymmetric tensor products with the
identity operator. -/
theorem dirichletShift_not_isRegularWeight_counterexample :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let e₀ : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    ∃ hD : BddAbove (Set.range fun k ↦ ‖dirichletShiftWeight k‖),
      Filter.Tendsto dirichletShiftWeight Filter.atTop (𝓝 1) ∧
      ¬ IsRegularWeight dirichletShiftWeight ∧
      ‖weightedShift e₀ dirichletShiftWeight hD‖ = Real.sqrt 2 ∧
      ‖InnerProductSpace.symTensorOp
        ![weightedShift e₀ dirichletShiftWeight hD, ContinuousLinearMap.id ℂ H₀]‖ <
        ‖weightedShift e₀ dirichletShiftWeight hD‖ ∧
      ‖InnerProductSpace.altTensorOp
        ![weightedShift e₀ dirichletShiftWeight hD, ContinuousLinearMap.id ℂ H₀]‖ <
        ‖weightedShift e₀ dirichletShiftWeight hD‖ := by
  intro H₀ e₀
  have htend_ratio :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) Filter.atTop (𝓝 1) := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1) by ext k; field_simp; ring]
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_sqrt : Filter.Tendsto
      (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1))) Filter.atTop (𝓝 1) := by
    have hcomp : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp htend_ratio
    rwa [Real.sqrt_one] at hcomp
  have htend : Filter.Tendsto dirichletShiftWeight Filter.atTop (𝓝 1) := by
    change Filter.Tendsto
      (Complex.ofReal ∘ fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (Complex.ofReal 1))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp htend_sqrt
  have hD : BddAbove (Set.range fun k ↦ ‖dirichletShiftWeight k‖) :=
    bddAbove_range_norm_of_tendsto htend
  have h0 : ‖dirichletShiftWeight 0‖ = Real.sqrt 2 := by
    rw [norm_dirichletShiftWeight]; norm_num
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnot : ¬ IsRegularWeight dirichletShiftWeight := fun hreg ↦ by
    have hle := (isRegularWeight_iff_norm_le htend).mp hreg 0
    rw [h0, norm_one] at hle
    exact hsqrt2.not_ge hle
  have hnormD : ‖weightedShift e₀ dirichletShiftWeight hD‖ = Real.sqrt 2 := by
    rw [norm_weightedShift]
    refine le_antisymm (Real.iSup_le (fun k ↦ ?_) (Real.sqrt_nonneg _)) ?_
    · rw [norm_dirichletShiftWeight]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hle0 := le_ciSup hD 0
      rwa [h0] at hle0
  exact ⟨hD, htend, hnot, hnormD,
    opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight e₀ hD htend hnot,
    opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight e₀ hD htend hnot⟩

end DirichletShift

/-! ### Combinatorial defect-union, zero-shift, and unit-limit counterexamples -/

section CombinatorialCounterexamples

private lemma shiftOrbitCard_one_zero : shiftOrbitCard ![(1 : ℤ), 0] = 2 := by
  have hperm : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have horb : shiftOrbit ![(1 : ℤ), 0] = {![(1 : ℤ), 0], ![(0 : ℤ), 1]} := by
    ext v; rw [mem_shiftOrbit_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨π, rfl⟩
      rcases hperm π with rfl | rfl
      · exact Or.inl (by ext r; fin_cases r <;> rfl)
      · exact Or.inr (by ext r; fin_cases r <;> rfl)
    · rintro (rfl | rfl)
      · exact ⟨1, by ext r; fin_cases r <;> rfl⟩
      · exact ⟨Equiv.swap 0 1, by ext r; fin_cases r <;> rfl⟩
  rw [shiftOrbitCard_def, horb, Finset.card_pair (by decide)]

/-- For `l = ![2, 1]`, the unordered tuple `mkSymNat ![0, 1]` of weight `1` has empty preimage and
belongs to `symFiber l 1 0` and `symDefect l 1`, showing that omitting `m = 0` from the fiber union
fails to cover `symDefect l 1`, whereas the full union `Finset.range (shiftOrbitCard l)` equals
`symDefect l 1`. -/
theorem defect_union_missing_zero_fiber_counterexample :
    let l : Fin 2 → ℤ := ![(2 : ℤ), 1]
    l 0 ≠ l 1 ∧
    mkSymNat ![0, 1] ∈ symFiber l 1 0 ∧
    mkSymNat ![0, 1] ∈ symDefect l 1 ∧
    symDefect l 1 ≠ (Finset.Ico 1 (shiftOrbitCard l)).biUnion (symFiber l 1) ∧
    symDefect l 1 = (Finset.range (shiftOrbitCard l)).biUnion (symFiber l 1) := by
  intro l
  have hne : l 0 ≠ l 1 := by decide
  have hemp : symPreimage l (mkSymNat ![0, 1]) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu ↦ ?_
    obtain ⟨π, hπ⟩ := mem_symPreimage_iff.mp hu
    have hsum := congrArg (fun t : Sym ℤ 2 ↦ (t : Multiset ℤ).sum) hπ
    rw [symNatToZ_mkSymNat, coe_mkSymZ, coe_mkSymZ, Multiset.sum_coe, Multiset.sum_coe,
      List.sum_ofFn, List.sum_ofFn, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    have hperm : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
    rcases hperm π with rfl | rfl <;> simp [l] at hsum <;> omega
  have hfib : mkSymNat ![0, 1] ∈ symFiber l 1 0 :=
    mem_symFiber_iff.mpr ⟨by simp [symWeightNat_mkSymNat], by rw [hemp, Finset.card_empty]⟩
  have hdef : mkSymNat ![0, 1] ∈ symDefect l 1 :=
    mem_symDefect_iff.mpr
      ⟨by simp [symWeightNat_mkSymNat], by rw [hemp, Finset.card_empty]; exact shiftOrbitCard_pos l⟩
  have hneq : symDefect l 1 ≠ (Finset.Ico 1 (shiftOrbitCard l)).biUnion (symFiber l 1) := by
    intro heq
    have hmem : mkSymNat ![0, 1] ∈ (Finset.Ico 1 (shiftOrbitCard l)).biUnion (symFiber l 1) :=
      heq ▸ hdef
    obtain ⟨m, hmIco, hmFib⟩ := Finset.mem_biUnion.mp hmem
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hmIco).1
    have hcard := (mem_symFiber_iff.mp hmFib).2
    rw [hemp, Finset.card_empty] at hcard
    omega
  have heq : symDefect l 1 = (Finset.range (shiftOrbitCard l)).biUnion (symFiber l 1) := by
    ext s
    simp only [mem_symDefect_iff, Finset.mem_biUnion, Finset.mem_range, mem_symFiber_iff]
    exact ⟨fun ⟨hw, hc⟩ ↦ ⟨#(symPreimage l s), hc, hw, rfl⟩,
      fun ⟨m, hm, hw, hc⟩ ↦ ⟨hw, hc ▸ hm⟩⟩
  exact ⟨hne, hfib, hdef, hneq, heq⟩

/-- On the good symmetric fiber for `l = ![1, 0]` and constant weight `1`, equality holds in the
weight-product lower bound at any coordinate with zero shift (`l 1 = 0`), refuting a strict
inequality claim there. -/
theorem shiftBeta_zero_shift_not_strict_counterexample :
    let l : Fin 2 → ℤ := ![(1 : ℤ), 0]
    let α : ℕ → ℂ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    let i : Fin 2 → ℕ := ![0, 2]
    let s : Sym ℕ 2 := mkSymNat ![1, 2]
    0 < ε ∧ ε < 1 ∧
    s ∈ symGood l α ((2 : ℤ) + shiftSum l) ε ∧
    (1 : Equiv.Perm (Fin 2)) ∈ permFixing l (symRep s) i ∧
    ‖shiftBeta α (i 1) (l ((1 : Equiv.Perm (Fin 2)) 1))‖ =
      (1 - ε) ^ (l ((1 : Equiv.Perm (Fin 2)) 1)).natAbs := by
  intro l α ε i s
  have hs_rep : symRep s = ![1, 2] :=
    symRep_mkSymNat_of_monotone fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
  have hpre02 : mkSymNat ![0, 2] ∈ symPreimage l s := by
    refine mkSymNat_mem_symPreimage_iff.mpr ⟨1, ?_⟩
    rw [← mkSymNat_symRep s, hs_rep, symNatToZ_mkSymNat]
    exact congrArg mkSymZ (funext fun r ↦ by fin_cases r <;> rfl)
  have hpre11 : mkSymNat ![1, 1] ∈ symPreimage l s := by
    refine mkSymNat_mem_symPreimage_iff.mpr ⟨1, ?_⟩
    rw [← mkSymNat_symRep s, hs_rep, symNatToZ_mkSymNat]
    exact mkSymZ_eq_iff.mpr ⟨Equiv.swap 0 1, funext fun r ↦ by fin_cases r <;> rfl⟩
  have hne_pre : mkSymNat ![0, 2] ≠ mkSymNat ![1, 1] := fun h ↦ by
    have h02 : symRep (mkSymNat ![0, 2]) = ![0, 2] :=
      symRep_mkSymNat_of_monotone fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
    have h11 : symRep (mkSymNat ![1, 1]) = ![1, 1] :=
      symRep_mkSymNat_of_monotone fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
    have hr := congrFun (congrArg symRep h) 0
    rw [h02, h11] at hr
    norm_num at hr
  have hcard_pre : #(symPreimage l s) = shiftOrbitCard l := by
    have h2 : 2 ≤ #(symPreimage l s) := by
      have hsub : {mkSymNat ![0, 2], mkSymNat ![1, 1]} ⊆ symPreimage l s :=
        Finset.insert_subset_iff.mpr ⟨hpre02, Finset.singleton_subset_iff.mpr hpre11⟩
      simpa [Finset.card_pair hne_pre] using Finset.card_le_card hsub
    exact le_antisymm (card_symPreimage_le l s) (shiftOrbitCard_one_zero.symm ▸ h2)
  have hgood : s ∈ symGood l α ((2 : ℤ) + shiftSum l) ε := by
    refine mem_symGood_iff.mpr ⟨mem_symFiber_iff.mpr ⟨?_, hcard_pre⟩, fun m π ↦ ?_⟩
    · simp [s, l, shiftSum_def, symWeightNat_mkSymNat]
    · have hm : 1 ≤ symRep s m := by rw [hs_rep]; fin_cases m <;> norm_num
      have hp : π m = 0 ∨ π m = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (π m)
      rcases hp with hpm | hpm
      · rw [hpm, show -(l 0) = (-1 : ℤ) by decide,
          lt_shiftGamma_neg_iff α (symRep s m) (by decide) (1 - ε)]
        intro a _
        rw [extWeight_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (symRep s m : ℤ) - 1 - a) h)]
        dsimp only [α, ε]; norm_num
      · rw [hpm, show -(l 1) = (0 : ℤ) by decide, shiftGamma_zero]
        dsimp only [ε]; norm_num
  refine ⟨by norm_num, by norm_num, hgood, ?_, ?_⟩
  · refine mem_permFixing_iff.mpr ?_
    rw [hs_rep]
    exact congrArg mkSymZ (funext fun r ↦ by fin_cases r <;> simp [i, l])
  · simp [α, i, l]

/-- Antisymmetric counterpart of `shiftBeta_zero_shift_not_strict_counterexample` on
`antisymGoodGap`: at `a = 1`, `l 1 = 0` yields equality `1 = 1` rather than strict `>`. -/
theorem antisym_shiftBeta_zero_shift_not_strict_counterexample :
    let l : Fin 2 → ℤ := ![(1 : ℤ), 0]
    let α : ℕ → ℂ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    let i : Fin 2 → ℕ := ![1, 8]
    let j : Fin 2 → ℕ := ![2, 8]
    0 < ε ∧ ε < 1 ∧
    j ∈ antisymGoodGap 1 l α ((9 : ℤ) + shiftSum l) ε ∧
    (1 : Equiv.Perm (Fin 2)) ∈ antisymPermFixing l j i ∧
    ‖shiftBeta α (i 1) (l ((1 : Equiv.Perm (Fin 2)) 1))‖ =
      (1 - ε) ^ (l ((1 : Equiv.Perm (Fin 2)) 1)).natAbs := by
  intro l α ε i j
  have hsum_l : shiftSum l = 1 := by simp [l, shiftSum_def]
  have habs_l : shiftAbsSum l = 1 := by simp [l, shiftAbsSum_def]
  have hj_gap : j ∈ antisymGapLayer 2 1 l (((9 : ℤ) + shiftSum l).toNat) := by
    refine mem_antisymGapLayer_iff.mpr ⟨mem_antisymStrictLayer_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hsum_l]; simp [j]
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [j]
    · intro a; fin_cases a <;> norm_num [j]
    · intro a b hab; rw [habs_l]; fin_cases a <;> fin_cases b <;> simp_all [j]
  have hpre18 : ![1, 8] ∈ antisymPreimage 1 l j := by
    refine mem_antisymPreimage_iff.mpr ⟨fun a b hab ↦ ?_, fun a ↦ ?_, 1, fun a ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases a <;> norm_num
    · fin_cases a <;> norm_num [l]
    · exact evenPermEq_iff.mpr ⟨1, Equiv.Perm.sign_one,
        funext fun a ↦ by fin_cases a <;> simp [j, l]⟩
  have hpre27 : ![2, 7] ∈ antisymPreimage 1 l j := by
    refine mem_antisymPreimage_iff.mpr ⟨fun a b hab ↦ ?_, fun a ↦ ?_, Equiv.swap 0 1,
      fun a ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases a <;> norm_num
    · fin_cases a <;> norm_num [l]
    · exact evenPermEq_iff.mpr ⟨1, Equiv.Perm.sign_one,
        funext fun a ↦ by fin_cases a <;> simp [j, l]⟩
  have hne18 : (![1, 8] : Fin 2 → ℕ) ≠ ![2, 7] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hcard_pre : #(antisymPreimage 1 l j) = shiftOrbitCard l := by
    have h2 : 2 ≤ #(antisymPreimage 1 l j) := by
      have hsub : {![1, 8], ![2, 7]} ⊆ antisymPreimage 1 l j :=
        Finset.insert_subset_iff.mpr ⟨hpre18, Finset.singleton_subset_iff.mpr hpre27⟩
      simpa [Finset.card_pair hne18] using Finset.card_le_card hsub
    exact le_antisymm (card_antisymPreimage_le 1 l j) (shiftOrbitCard_one_zero.symm ▸ h2)
  have hj_good : j ∈ antisymGoodGap 1 l α ((9 : ℤ) + shiftSum l) ε := by
    refine mem_antisymGoodGap_iff.mpr ⟨mem_antisymGapFiber_iff.mpr ⟨?_, hj_gap, hcard_pre⟩,
      fun m π ↦ ?_⟩
    · rw [hsum_l]; norm_num
    · have hm : 2 ≤ j m := by fin_cases m <;> norm_num [j]
      have hp : π m = 0 ∨ π m = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (π m)
      rcases hp with hpm | hpm
      · rw [hpm, show -(l 0) = (-1 : ℤ) by decide,
          lt_shiftGamma_neg_iff α (j m) (by decide) (1 - ε)]
        intro a _
        rw [extWeight_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (j m : ℤ) - 1 - a) h)]
        dsimp only [α, ε]; norm_num
      · rw [hpm, show -(l 1) = (0 : ℤ) by decide, shiftGamma_zero]
        dsimp only [ε]; norm_num
  refine ⟨by norm_num, by norm_num, hj_good, ?_, ?_⟩
  · refine mem_antisymPermFixing_iff.mpr ⟨fun a ↦ ?_, ?_⟩
    · fin_cases a <;> norm_num [i, l]
    · exact evenPermEq_iff.mpr ⟨1, Equiv.Perm.sign_one,
        funext fun a ↦ by fin_cases a <;> simp [i, j, l]⟩
  · simp [α, i, l]

/-- The zero weight `α ≡ 0` is convergent and regular (`IsRegularWeight α`), yet for
`l = ![1, 0]` and `ε = 1 / 2` the good fiber `symGood l α (k + shiftSum l) ε` is empty for every
`k`, so the good-fiber density ratio converges to `0` rather than `1`. This shows that the
unit-limit hypothesis `‖α k‖ → 1` is genuinely required for the density-one limit. -/
theorem symGood_ratio_zero_weight_counterexample :
    let l : Fin 2 → ℤ := ![(1 : ℤ), 0]
    let α : ℕ → ℂ := fun _ ↦ 0
    let ε : ℝ := 1 / 2
    Filter.Tendsto α Filter.atTop (𝓝 0) ∧
    IsRegularWeight α ∧
    (∀ k : ℕ, symGood l α ((k : ℤ) + shiftSum l) ε = ∅) ∧
    ¬ Filter.Tendsto (fun k : ℕ ↦
      (#(symGood l α ((k : ℤ) + shiftSum l) ε) : ℝ) /
        (Combinatorics.boundedPartCount k 2 : ℝ)) Filter.atTop (𝓝 1) := by
  intro l α ε
  have htend : Filter.Tendsto α Filter.atTop (𝓝 0) := tendsto_const_nhds
  have hreg : IsRegularWeight α := ⟨0, by simp [α], fun _ ↦ by simp [α]⟩
  have hemp : ∀ k : ℕ, symGood l α ((k : ℤ) + shiftSum l) ε = ∅ := fun k ↦ by
    refine Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_
    have hγ := (mem_symGood_iff.mp hs).2 0 1
    have hneg : -(l ((1 : Equiv.Perm (Fin 2)) 0)) = (-1 : ℤ) := by decide
    rw [hneg] at hγ
    have hle := shiftGamma_le_norm_neg α (symRep s 0) (t := (-1 : ℤ)) (by decide) (m := 0)
      (by decide)
    have hzero : extWeight α ((symRep s 0 : ℤ) - 1 - (0 : ℕ)) = 0 := by
      rw [extWeight_def]; split_ifs <;> rfl
    rw [hzero, norm_zero] at hle
    dsimp only [ε] at hγ
    linarith
  refine ⟨htend, hreg, hemp, fun hlim ↦ ?_⟩
  have hzero : (fun k : ℕ ↦ (#(symGood l α ((k : ℤ) + shiftSum l) ε) : ℝ) /
      (Combinatorics.boundedPartCount k 2 : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext k; rw [hemp k, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end CombinatorialCounterexamples

end Papers.arxiv_2507_17181
