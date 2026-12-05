module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Cristian Conde,
   "Semi-inner product and angles in Schatten ideals", arXiv:2512.00227,
   https://arxiv.org/abs/2512.00227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2512_00227.MatrixExamples

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Infinite-Dimensional Sequence-Space Example in Schatten Ideals

Formalization of the infinite-dimensional separable Hilbert-space example in Tamara Bottazzi and
Cristian Conde, *"Semi-inner product and angles in Schatten ideals"* (`arXiv:2512.00227v1`), while
re-exporting all finite-dimensional worked matrix examples from
`Papers.arxiv_2512_00227.MatrixExamples`:

- `Papers.arxiv_2512_00227.hilbertBasis_diagonal_shift_refinement_example` (Example 3.1 (2)):
  infinite-dimensional separable Hilbert-space example with diagonal `X ∈ B_p(H)` and weighted
  shift `Y ∈ B_p(H)` (`α > 1/p`) and shift `Z ∈ B_2(H)` (`γ > 1/2`) in `{A}⊥ \ {B}⊥`.

## Source correspondence

`Semi_inner_product_in_bp.tex`:
- Section 3: Example 3.1 (2) (lines 646--815).

## Formalization notes

- See `README.md#formalization-notes` (Item 4) for the sign and index-shift discrepancy in
  Example 3.1 (2) (`Semi_inner_product_in_bp.tex`, lines 794 and 805): with the definitions on
  lines 724, 741, and 769 (`0`-indexed `(-1)^{n+2} / (n+1)^γ`), the phase product at `e_{n+1}` is
  `(-1)^{2n+4} = 1` and `|X|^{(p-1)/2} e_{n+1}` contributes `(n+2)^{-α(p-1)/2}`, giving
  `0 < Re ⟨Z, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2` (rather than `< 0` as printed on line 805), which
  still yields non-orthogonality `⟨Z, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2 ≠ 0`.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal
open scoped NormedSpace

namespace Papers.arxiv_2512_00227

open TauCeti TauCeti.SchattenEnd

private noncomputable def lpDiagCLM (d : ℕ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ n, ‖d n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ d n * f n, memℓp_gen (by
        have hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ) := by
          simpa using f.2.summable (by norm_num)
        have hsum : Summable fun n : ℕ ↦ ‖d n * f n‖ ^ (2 : ℝ) := by
          refine Summable.of_nonneg_of_le
            (fun n ↦ Real.rpow_nonneg (norm_nonneg _) 2) (fun n ↦ ?_)
            (hf.mul_left (C ^ (2 : ℝ)))
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hC n) (by norm_num)) (by positivity)
        simpa using hsum)⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun n ↦ by
        change d n * (f n + g n) = d n * f n + d n * g n
        rw [mul_add])
      map_smul' := fun c f ↦ Subtype.ext (funext fun n ↦ by
        change d n * (c * f n) = c * (d n * f n)
        rw [mul_left_comm]) }
    C
    (fun f ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      have hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ) := by
        simpa using f.2.summable (by norm_num)
      have hsum_df : Summable fun n : ℕ ↦ ‖d n * f n‖ ^ (2 : ℝ) := by
        refine Summable.of_nonneg_of_le
          (fun n ↦ Real.rpow_nonneg (norm_nonneg _) 2) (fun n ↦ ?_)
          (hf.mul_left (C ^ (2 : ℝ)))
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hC n) (by norm_num)) (by positivity)
      have hle : ∑' n : ℕ, ‖d n * f n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_df (hf.mul_left (C ^ (2 : ℝ)))
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hC n) (by norm_num)) (by positivity)
      calc (∑' n : ℕ, ‖d n * f n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (C ^ (2 : ℝ) * ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by norm_num)
        _ = (C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' n : ℕ, ‖f n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity)
        _ = C * (∑' n : ℕ, ‖f n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [← Real.rpow_mul hC0, mul_one_div_cancel (by norm_num), Real.rpow_one])

private lemma lpDiagCLM_apply (d : ℕ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ n, ‖d n‖ ≤ C)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpDiagCLM d C hC0 hC f n = d n * f n := rfl

private noncomputable def lpShiftRightLI :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  { toFun := fun f ↦ ⟨fun k ↦ match k with | 0 => 0 | n + 1 => f n, memℓp_gen (by
      have hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ) := by
        simpa using f.2.summable (by norm_num)
      have hshift_sum : Summable fun k : ℕ ↦
          ‖(match k with | 0 => (0 : ℂ) | n + 1 => f n)‖ ^ (2 : ℝ) := by
        have hshift : (fun k : ℕ ↦
            ‖(match k with | 0 => (0 : ℂ) | n + 1 => f n)‖ ^ (2 : ℝ)) =
            fun k : ℕ ↦ match k with | 0 => (0 : ℝ) | n + 1 => ‖f n‖ ^ (2 : ℝ) := by
          ext k; cases k <;> simp
        rw [hshift, ← summable_nat_add_iff 1]
        exact hf
      simpa using hshift_sum)⟩
    map_add' := fun f g ↦ Subtype.ext (funext fun k ↦ by
      cases k with
      | zero => change (0 : ℂ) = 0 + 0; rw [add_zero]
      | succ n => rfl)
    map_smul' := fun c f ↦ Subtype.ext (funext fun k ↦ by
      cases k with
      | zero => change (0 : ℂ) = c * 0; rw [mul_zero]
      | succ n => rfl)
    norm_map' := fun f ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      have hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ) := by
        simpa using f.2.summable (by norm_num)
      have hshift : (fun k : ℕ ↦ ‖(match k with | 0 => (0 : ℂ) | n + 1 => f n)‖ ^ (2 : ℝ)) =
          fun k : ℕ ↦ match k with | 0 => (0 : ℝ) | n + 1 => ‖f n‖ ^ (2 : ℝ) := by
        ext k; cases k <;> simp
      change ∑' k : ℕ, ‖(match k with | 0 => (0 : ℂ) | n + 1 => f n)‖ ^ (2 : ℝ) =
        ∑' i : ℕ, ‖f i‖ ^ (2 : ℝ)
      rw [hshift, ← Summable.sum_add_tsum_nat_add 1]
      · simp
      · exact (summable_nat_add_iff 1).mp hf }

private lemma lpShiftRightLI_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    lpShiftRightLI f k = match k with | 0 => 0 | n + 1 => f n := rfl

section InfiniteDimExample

/-- **Infinite-dimensional separable Hilbert-space strict refinement (Example 3.1 (2)):**
for any `p > 1`, `α > 1 / p`, `γ > 1 / 2`, and any Hilbert basis `{e_n}_{n ∈ ℕ}` of `H`,
the diagonal operator `X e_n = ((-1)^{n+1} / (n+1)^α) e_n`, weighted shift
`Y e_n = (1 / (n+2)^α) e_{n+1}`, and Hilbert--Schmidt shift
`Z e_n = ((-1)^{n+2} / (n+1)^γ) e_{n+1}` satisfy `X, Y ∈ B_p(H)`, `Z ∈ B_2(H)`,
`⟨Z, |X|^{(p-1)/2} |Y|^{1/2}⟩_2 = 0`, and `⟨Z, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2 ≠ 0`
(in fact `0 < Re ⟨Z, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2`). -/
theorem hilbertBasis_diagonal_shift_refinement_example
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {α γ : ℝ} (hα : 1 / p < α) (hγ : 1 / 2 < γ) :
    ∃ (X Y : SchattenEnd ℂ H p hp) (U V Z : H →L[ℂ] H),
      (∀ n : ℕ, X.toContinuousLinearMap (e n) =
        ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℝ) ^ (-α) : ℝ) : ℂ)) • e n) ∧
      (∀ n : ℕ, Y.toContinuousLinearMap (e n) =
        (((n + 2 : ℝ) ^ (-α) : ℝ) : ℂ) • e (n + 1)) ∧
      (∀ n : ℕ, Z (e n) =
        ((-1 : ℂ) ^ (n + 2) * (((n + 1 : ℝ) ^ (-γ) : ℝ) : ℂ)) • e (n + 1)) ∧
      U.IsPartialIsometry ∧ U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap ∧
      V.IsPartialIsometry ∧ V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap ∧
      Z.IsHilbertSchmidt ∧
      Z.hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0 ∧
      Z.hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ≠ 0 ∧
      0 < (Z.hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)))).re := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hp0) hα
  have hγ_pos : 0 < γ := lt_trans (by norm_num) hγ
  have hαp : 1 < α * p := by
    have := (div_lt_iff₀ hp0).mp hα
    linarith
  have h2γ : 1 < 2 * γ := by linarith
  let lam : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * (((n + 1 : ℝ) ^ (-α) : ℝ) : ℂ)
  let absLam : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-α)
  let mu : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) ^ (-α)
  let nu : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 2) * (((n + 1 : ℝ) ^ (-γ) : ℝ) : ℂ)
  have habsLam_le1 : ∀ n : ℕ, absLam n ≤ 1 := fun n ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith)
  have hmu_le1 : ∀ n : ℕ, mu n ≤ 1 := fun n ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith)
  have hnu_le1 : ∀ n : ℕ, ‖nu n‖ ≤ 1 := fun n ↦ by
    simp only [nu, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith)
  let diagBuild (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) : H →L[ℂ] H :=
    e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      lpDiagCLM d (max hd.choose 0) (le_max_right _ _)
        (fun n ↦ (hd.choose_spec n).trans (le_max_left _ _)) ∘L
      e.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiag_repr : ∀ (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ),
      e.repr (diagBuild d hd x) n = d n * e.repr x n := by
    intro d hd x n
    change e.repr (e.repr.symm (lpDiagCLM d (max hd.choose 0) (le_max_right _ _)
      (fun m ↦ (hd.choose_spec m).trans (le_max_left _ _)) (e.repr x))) n = d n * e.repr x n
    rw [e.repr.apply_symm_apply]
    exact lpDiagCLM_apply _ _ _ _ _ _
  have hdiag_apply : ∀ (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (n : ℕ),
      diagBuild d hd (e n) = d n • e n := by
    intro d hd n
    apply e.repr.injective
    ext k
    rw [hdiag_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self,
      lp.single_apply]
    by_cases hkn : k = n <;> simp [hkn]
  let S_li : H →ₗᵢ[ℂ] H :=
    e.repr.symm.toLinearIsometry.comp (lpShiftRightLI.comp e.repr.toLinearIsometry)
  let S : H →L[ℂ] H := S_li.toContinuousLinearMap
  have hS_apply : ∀ n : ℕ, S (e n) = e (n + 1) := by
    intro n
    apply e.repr.injective
    ext k
    simp only [S, S_li, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self]
    rw [lpShiftRightLI_apply]
    cases k with
    | zero => simp [lp.single_apply]
    | succ m =>
        simp only [lp.single_apply]
        by_cases hmn : m = n <;> simp [hmn]
  have hS_pi : S.IsPartialIsometry :=
    S_li.isPartialIsometry_toContinuousLinearMap
  let X_op : H →L[ℂ] H := diagBuild lam ⟨1, fun n ↦ by
    simp only [lam, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact habsLam_le1 n⟩
  let absX_op : H →L[ℂ] H := diagBuild (fun n ↦ (absLam n : ℂ)) ⟨1, fun n ↦ by
    simp only [absLam, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact habsLam_le1 n⟩
  let U : H →L[ℂ] H := diagBuild (fun n ↦ (-1 : ℂ) ^ (n + 1)) ⟨1, fun n ↦ by simp⟩
  let absY_op : H →L[ℂ] H := diagBuild (fun n ↦ (mu n : ℂ)) ⟨1, fun n ↦ by
    simp only [mu, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hmu_le1 n⟩
  let Y_op : H →L[ℂ] H := S ∘L absY_op
  let diagNu : H →L[ℂ] H := diagBuild nu ⟨1, hnu_le1⟩
  let Z : H →L[ℂ] H := S ∘L diagNu
  have hX_apply : ∀ n : ℕ, X_op (e n) = lam n • e n := hdiag_apply _ _
  have habsX_apply : ∀ n : ℕ, absX_op (e n) = (absLam n : ℂ) • e n := hdiag_apply _ _
  have hU_apply : ∀ n : ℕ, U (e n) = ((-1 : ℂ) ^ (n + 1)) • e n := hdiag_apply _ _
  have habsY_apply : ∀ n : ℕ, absY_op (e n) = (mu n : ℂ) • e n := hdiag_apply _ _
  have hY_apply : ∀ n : ℕ, Y_op (e n) = (mu n : ℂ) • e (n + 1) := by
    intro n
    rw [ContinuousLinearMap.comp_apply, habsY_apply, map_smul, hS_apply]
  have hZ_apply : ∀ n : ℕ, Z (e n) = nu n • e (n + 1) := by
    intro n
    rw [ContinuousLinearMap.comp_apply, hdiag_apply, map_smul, hS_apply]
  have hinner_repr : ∀ u v : H,
      HasSum (fun n : ℕ ↦ starRingEnd ℂ (e.repr u n) * e.repr v n) ⟪u, v⟫_ℂ := by
    intro u v
    refine ((e.hasSum_repr v).mapL (innerSL ℂ u)).congr_fun fun n ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_comm,
      ← inner_conj_symm, ← e.repr_apply_apply]
  have hdiag_nonneg : ∀ (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hdC : ∃ C : ℝ, ∀ n, ‖(d n : ℂ)‖ ≤ C),
      0 ≤ diagBuild (fun n ↦ (d n : ℂ)) hdC := by
    intro d hd0 hdC
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨?_, ?_⟩
    · intro x y
      change ⟪diagBuild (fun n ↦ (d n : ℂ)) hdC x, y⟫_ℂ =
        ⟪x, diagBuild (fun n ↦ (d n : ℂ)) hdC y⟫_ℂ
      rw [← (hinner_repr (diagBuild (fun n ↦ (d n : ℂ)) hdC x) y).tsum_eq,
        ← (hinner_repr x (diagBuild (fun n ↦ (d n : ℂ)) hdC y)).tsum_eq]
      congr 1; ext n
      rw [hdiag_repr, hdiag_repr, map_mul, Complex.conj_ofReal]
      ring
    · intro x
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
        ← (hinner_repr (diagBuild (fun n ↦ (d n : ℂ)) hdC x) x).tsum_eq,
        Complex.re_tsum (hinner_repr _ x).summable]
      have hterm : ∀ n : ℕ, (starRingEnd ℂ
          (e.repr (diagBuild (fun n ↦ (d n : ℂ)) hdC x) n) * e.repr x n).re =
          d n * ‖e.repr x n‖ ^ 2 := by
        intro n
        rw [hdiag_repr, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [hterm]
      exact tsum_nonneg fun n ↦ mul_nonneg (hd0 n) (sq_nonneg _)
  have habsX_nn : 0 ≤ absX_op := hdiag_nonneg absLam (fun _ ↦ Real.rpow_nonneg (by positivity) _) _
  have habsY_nn : 0 ≤ absY_op := hdiag_nonneg mu (fun _ ↦ Real.rpow_nonneg (by positivity) _) _
  have hU_inner : ∀ y x : H, ⟪U y, U x⟫_ℂ = ⟪y, x⟫_ℂ := by
    intro y x
    rw [← (hinner_repr (U y) (U x)).tsum_eq, ← (hinner_repr y x).tsum_eq]
    congr 1; ext n
    dsimp only [U]
    rw [hdiag_repr, hdiag_repr, map_mul, map_pow, map_neg, map_one]
    have hsign : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ (n + 1) * (starRingEnd ℂ) (e.repr y n) * ((-1 : ℂ) ^ (n + 1) * e.repr x n)
        = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) *
            (starRingEnd ℂ (e.repr y n) * e.repr x n) := by
          ring
      _ = starRingEnd ℂ (e.repr y n) * e.repr x n := by rw [hsign, one_mul]
  have hS_inner : ∀ y x : H, ⟪S y, S x⟫_ℂ = ⟪y, x⟫_ℂ := fun y x ↦ S_li.inner_map_map y x
  have hU_adj_comp : U† ∘L U = 1 := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact hU_inner y x
  have hS_adj_comp : S† ∘L S = 1 := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact hS_inner y x
  have hU_pi : U.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff, hU_adj_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hUX : U ∘L absX_op = X_op := by
    ext x
    apply e.repr.injective
    ext n
    rw [ContinuousLinearMap.comp_apply]
    dsimp only [U, absX_op, X_op]
    rw [hdiag_repr, hdiag_repr, hdiag_repr]
    dsimp only [lam, absLam]
    ring
  have hVY : S ∘L absY_op = Y_op := rfl
  have hX_mod : X_op.modulus = absX_op := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp habsX_nn, ?_⟩).symm
    have hsa_absX : absX_op† = absX_op :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp habsX_nn).isSelfAdjoint.adjoint_eq
    calc absX_op ∘L absX_op
        = absX_op† ∘L absX_op := by rw [hsa_absX]
      _ = absX_op† ∘L 1 ∘L absX_op := by
            rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = absX_op† ∘L (U† ∘L U) ∘L absX_op := by rw [hU_adj_comp]
      _ = (absX_op† ∘L U†) ∘L (U ∘L absX_op) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = X_op† ∘L X_op := by rw [← ContinuousLinearMap.adjoint_comp, hUX]
  have hY_mod : Y_op.modulus = absY_op := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp habsY_nn, ?_⟩).symm
    have hsa_absY : absY_op† = absY_op :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp habsY_nn).isSelfAdjoint.adjoint_eq
    calc absY_op ∘L absY_op
        = absY_op† ∘L absY_op := by rw [hsa_absY]
      _ = absY_op† ∘L 1 ∘L absY_op := by
            rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = absY_op† ∘L (S† ∘L S) ∘L absY_op := by rw [hS_adj_comp]
      _ = (absY_op† ∘L S†) ∘L (S ∘L absY_op) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Y_op† ∘L Y_op := by rw [← ContinuousLinearMap.adjoint_comp, hVY]
  have hdiag_schatten : ∀ {q : ℝ} (hq : 1 ≤ q) (d : ℕ → ℂ) (hdC : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C),
      Summable (fun n : ℕ ↦ ‖d n‖ ^ q) →
      diagBuild d hdC ∈
        ((OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H).finiteSubmodule := by
    intro q hq d hdC hsum
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hpair : Pairwise fun m n : ℕ ↦
        ⟪diagBuild d hdC (e m), diagBuild d hdC (e n)⟫_ℂ = 0 := by
      intro m n hmn
      rw [hdiag_apply, hdiag_apply, inner_smul_left, inner_smul_right,
        e.orthonormal.2 hmn, mul_zero, mul_zero]
    have hnorm_eq : (fun n : ℕ ↦ ‖diagBuild d hdC (e n)‖) = fun n ↦ ‖d n‖ := by
      ext n
      rw [hdiag_apply, norm_smul, e.orthonormal.1 n, mul_one]
    have htend : Tendsto (fun n : ℕ ↦ ‖d n‖) cofinite (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖d n‖ ^ q) cofinite (𝓝 0) :=
        hsum.tendsto_cofinite_zero
      have hcont : Continuous fun t : ℝ ↦ t ^ (1 / q) :=
        Real.continuous_rpow_const (by positivity)
      have h1 := (hcont.tendsto 0).comp h0
      rw [Function.comp_def, Real.zero_rpow (by positivity)] at h1
      refine h1.congr fun n ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hsv : ∀ n : ℕ, (diagBuild d hdC).singularValue n =
        Real.toNNReal (TauCeti.decreasingRearrangement (fun k ↦ ‖d k‖) n) := by
      intro n
      have h1 := e.singularValue_eq_decreasingRearrangement (T := diagBuild d hdC) hpair n
      rw [hnorm_eq] at h1
      have h1' : (Real.toNNReal ((diagBuild d hdC).singularValue n : ℝ)) =
          Real.toNNReal (TauCeti.decreasingRearrangement (fun k ↦ ‖d k‖) n) :=
        congrArg Real.toNNReal h1
      simpa only [Real.toNNReal_coe] using h1'
    have hsv_coe : (fun n : ℕ ↦ ((diagBuild d hdC).singularValue n : ℝ≥0∞) ^ q) =
        fun n : ℕ ↦ ENNReal.ofReal (TauCeti.decreasingRearrangement (fun k ↦ ‖d k‖) n) ^ q := by
      ext n
      rw [hsv n, ENNReal.ofReal]
    simp only [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_schatten]
    rw [hsv_coe]
    have hrearr := TauCeti.tsum_ofReal_decreasingRearrangement_rpow
      (fun _ ↦ norm_nonneg _) htend hq0
    have htsum_eq : (∑' k : ℕ, ENNReal.ofReal (‖d k‖ ^ q)) =
        ENNReal.ofReal (∑' k : ℕ, ‖d k‖ ^ q) := by
      have hnn : Summable (fun k : ℕ ↦ (‖d k‖ ^ q).toNNReal) :=
        hsum.toNNReal
      have heq_l : (fun k : ℕ ↦ ENNReal.ofReal (‖d k‖ ^ q)) =
          fun k : ℕ ↦ ((‖d k‖ ^ q).toNNReal : ℝ≥0∞) := rfl
      have htsum_r : (∑' k : ℕ, ‖d k‖ ^ q) =
          (((∑' k : ℕ, (‖d k‖ ^ q).toNNReal) : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_tsum]
        congr 1; ext k
        exact (Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _)).symm
      rw [heq_l, ENNReal.tsum_coe_eq hnn.hasSum, htsum_r, ENNReal.ofReal_coe_nnreal]
    have hrpow_in : (∑' i : ℕ, ENNReal.ofReal ‖d i‖ ^ q) =
        ∑' i : ℕ, ENNReal.ofReal (‖d i‖ ^ q) := by
      congr 1; ext i
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (d i)) hq0.le
    rw [hrearr, hrpow_in, htsum_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hX_mem :
      X_op ∈ ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).finiteSubmodule := by
    refine hdiag_schatten hp lam _ ?_
    have h1 : (fun n : ℕ ↦ ‖lam n‖ ^ p) = fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (α * p) := by
      ext n
      simp only [lam, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity),
        one_div, Nat.cast_add, Nat.cast_one]
    rw [h1]
    exact (Real.summable_one_div_nat_rpow.mpr hαp).comp_injective (add_left_injective 1)
  have habsY_mem :
      absY_op ∈ ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).finiteSubmodule := by
    refine hdiag_schatten hp (fun n ↦ (mu n : ℂ)) _ ?_
    have h1 : (fun n : ℕ ↦ ‖(mu n : ℂ)‖ ^ p) =
        fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (α * p) := by
      ext n
      simp only [mu, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity),
        one_div, Nat.cast_add, Nat.cast_ofNat]
    rw [h1]
    exact (Real.summable_one_div_nat_rpow.mpr hαp).comp_injective (add_left_injective 2)
  have hY_mem : Y_op ∈ ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).finiteSubmodule :=
    OperatorIdealFamily.comp_left_mem_finiteSubmodule S habsY_mem
  have hdiagNu_mem : diagNu ∈
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule := by
    refine hdiag_schatten one_le_two nu _ ?_
    have h1 : (fun n : ℕ ↦ ‖nu n‖ ^ (2 : ℝ)) =
        fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * γ) := by
      ext n
      simp only [nu, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), neg_mul, mul_comm γ 2,
        Real.rpow_neg (by positivity), one_div, Nat.cast_add, Nat.cast_one]
    rw [h1]
    exact (Real.summable_one_div_nat_rpow.mpr h2γ).comp_injective (add_left_injective 1)
  have hZ_hs : Z.IsHilbertSchmidt :=
    (mem_schatten_two_iff_isHilbertSchmidt Z).mp
      (OperatorIdealFamily.comp_left_mem_finiteSubmodule S hdiagNu_mem)
  let X : SchattenEnd ℂ H p hp := ⟨X_op, hX_mem⟩
  let Y : SchattenEnd ℂ H p hp := ⟨Y_op, hY_mem⟩
  have hdiag_rpow : ∀ (d : ℕ → ℝ) (hd0 : ∀ n, 0 < d n) (hdC : ∃ C : ℝ, ∀ n, ‖(d n : ℂ)‖ ≤ C)
      {r : ℝ} (hr : 0 < r) (n : ℕ),
      ((diagBuild (fun k ↦ (d k : ℂ)) hdC) ^ r) (e n) = ((d n ^ r : ℝ) : ℂ) • e n := by
    intro d hd0 hdC r hr n
    set D_op := diagBuild (fun k ↦ (d k : ℂ)) hdC
    have hD_nn : 0 ≤ D_op := hdiag_nonneg d (fun k ↦ (hd0 k).le) hdC
    have hD_sa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD_nn).isSelfAdjoint
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ D_op) :=
      (Real.continuous_rpow_const hr.le).continuousOn
    have he_ne : e n ≠ 0 := by
      intro h0
      have h1 := e.orthonormal.1 n
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    rw [CFC.rpow_eq_cfc_real hD_nn]
    exact ContinuousLinearMap.cfc_apply_of_eigenvector hD_sa he_ne (hdiag_apply _ _ n) hcont
  let A : H →L[ℂ] H :=
    (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  let B : H →L[ℂ] H :=
    (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L S ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA_hs : A.IsHilbertSchmidt := by
    have h0 := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h0
    exact h0
  have hB_hs : B.IsHilbertSchmidt := rpow_modulus_comp_isHilbertSchmidt hp1 X Y (U† ∘L S)
  have hA_apply : ∀ n : ℕ, A (e n) =
      (((absLam n ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ) : ℝ)) : ℂ) • e n := by
    intro n
    dsimp only [A, X, Y]
    rw [hX_mod, hY_mod, ContinuousLinearMap.comp_apply,
      hdiag_rpow mu (fun _ ↦ Real.rpow_pos_of_pos (by positivity) _) _ (by norm_num) n,
      map_smul,
      hdiag_rpow absLam (fun _ ↦ Real.rpow_pos_of_pos (by positivity) _) _ (half_pos hp1_pos) n,
      smul_smul, ← Complex.ofReal_mul, mul_comm (mu n ^ (1 / 2 : ℝ))]
  have hU_adj_apply : ∀ n : ℕ, (U†) (e n) = ((-1 : ℂ) ^ (n + 1)) • e n := by
    intro n
    apply e.repr.injective
    ext m
    rw [e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hU_apply m,
      inner_smul_left, map_smul, lp.coeFn_smul, Pi.smul_apply, e.repr_self, lp.single_apply]
    by_cases hmn : m = n
    · subst hmn
      simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 m]
    · simp [e.orthonormal.2 hmn, hmn]
  have hB_apply : ∀ n : ℕ, B (e n) =
      ((-1 : ℂ) ^ (n + 2) *
        ((absLam (n + 1) ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • e (n + 1) := by
    intro n
    dsimp only [B, X, Y]
    rw [hX_mod, hY_mod, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      hdiag_rpow mu (fun _ ↦ Real.rpow_pos_of_pos (by positivity) _) _ (by norm_num) n,
      map_smul, hS_apply n, map_smul, hU_adj_apply (n + 1), map_smul, map_smul,
      hdiag_rpow absLam (fun _ ↦ Real.rpow_pos_of_pos (by positivity) _) _
        (half_pos hp1_pos) (n + 1),
      smul_smul, smul_smul]
    congr 1
    rw [Complex.ofReal_mul]
    ring
  have hZA : Z.hilbertSchmidtInner A = 0 := by
    have hZA_tc : Z† ∘L A ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      (ContinuousLinearMap.IsHilbertSchmidt.adjoint hZ_hs).comp_mem_traceClass hA_hs
    rw [← ContinuousLinearMap.operatorTrace_adjoint_comp,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hZA_tc e]
    refine HasSum.tsum_eq ?_
    have hzero : (fun n : ℕ ↦ ⟪e n, (Z† ∘L A) (e n)⟫_ℂ) = fun _ ↦ (0 : ℂ) := by
      ext n
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        hZ_apply n, hA_apply n, inner_smul_left, inner_smul_right,
        e.orthonormal.2 (Nat.succ_ne_self n), mul_zero, mul_zero]
    rw [hzero]
    exact hasSum_zero
  have hZB_re : 0 < (Z.hilbertSchmidtInner B).re := by
    have hZB_tc : Z† ∘L B ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      (ContinuousLinearMap.IsHilbertSchmidt.adjoint hZ_hs).comp_mem_traceClass hB_hs
    rw [← ContinuousLinearMap.operatorTrace_adjoint_comp,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hZB_tc e]
    have hsum_ZB : Summable fun n : ℕ ↦ ⟪e n, (Z† ∘L B) (e n)⟫_ℂ :=
      (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hZB_tc e).of_norm
    have hinner_eq : ∀ n : ℕ, ⟪e n, (Z† ∘L B) (e n)⟫_ℂ = ⟪Z (e n), B (e n)⟫_ℂ := fun n ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp_rw [hinner_eq] at hsum_ZB ⊢
    have hterm : ∀ n : ℕ, (⟪Z (e n), B (e n)⟫_ℂ).re =
        (n + 1 : ℝ) ^ (-γ) * (absLam (n + 1) ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ)) := by
      intro n
      have he_self : ⟪e (n + 1), e (n + 1)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 (n + 1)]
        norm_num
      rw [hZ_apply n, hB_apply n, inner_smul_left, inner_smul_right, he_self, mul_one]
      dsimp only [nu]
      have hsign : starRingEnd ℂ ((-1 : ℂ) ^ (n + 2)) * (-1 : ℂ) ^ (n + 2) = 1 := by
        rw [map_pow, map_neg, map_one, ← mul_pow]
        norm_num
      rw [map_mul, Complex.conj_ofReal]
      have heq : (starRingEnd ℂ) ((-1 : ℂ) ^ (n + 2)) * (((n + 1 : ℝ) ^ (-γ) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (n + 2) *
            ((absLam (n + 1) ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
          (starRingEnd ℂ ((-1 : ℂ) ^ (n + 2)) * (-1 : ℂ) ^ (n + 2)) *
            (((n + 1 : ℝ) ^ (-γ) *
              (absLam (n + 1) ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, hsign, one_mul, Complex.ofReal_re]
    have hsum_re : Summable fun n : ℕ ↦ (⟪Z (e n), B (e n)⟫_ℂ).re :=
      (Complex.reCLM.hasSum hsum_ZB.hasSum).summable
    have htsum_re : (∑' n : ℕ, ⟪Z (e n), B (e n)⟫_ℂ).re =
        ∑' n : ℕ, (⟪Z (e n), B (e n)⟫_ℂ).re :=
      ((Complex.reCLM.hasSum hsum_ZB.hasSum).tsum_eq).symm
    rw [htsum_re]
    simp_rw [hterm]
    have hsum_pos_terms : Summable fun n : ℕ ↦
        (n + 1 : ℝ) ^ (-γ) * (absLam (n + 1) ^ ((p - 1) / 2) * mu n ^ (1 / 2 : ℝ)) := by
      simpa only [hterm] using hsum_re
    refine hsum_pos_terms.tsum_pos (fun n ↦ ?_) 0 ?_
    · have h1 : 0 ≤ (n + 1 : ℝ) ^ (-γ) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ absLam (n + 1) ^ ((p - 1) / 2) :=
        Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
      have h3 : 0 ≤ mu n ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
      exact mul_nonneg h1 (mul_nonneg h2 h3)
    · have h1 : 0 < ((0 : ℕ) + 1 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < absLam ((0 : ℕ) + 1) ^ ((p - 1) / 2) :=
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _
      have h3 : 0 < mu 0 ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _
      exact mul_pos h1 (mul_pos h2 h3)
  have hZB_ne : Z.hilbertSchmidtInner B ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hZB_re
    exact lt_irrefl _ hZB_re
  have hUX' : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap := by
    change U ∘L X_op.modulus = X_op
    rw [hX_mod, hUX]
  have hVY' : S ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap := by
    change S ∘L Y_op.modulus = Y_op
    rw [hY_mod, hVY]
  exact ⟨X, Y, U, S, Z, hX_apply, hY_apply, hZ_apply, hU_pi, hUX', hS_pi, hVY', hZ_hs, hZA,
    hZB_ne, hZB_re⟩

end InfiniteDimExample

end Papers.arxiv_2512_00227
