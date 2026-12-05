module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds", arXiv:2507.18635,
   https://arxiv.org/abs/2507.18635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18635.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Classical Equiangular Lines: van Lint–Seidel and Gerzon Bounds

Formalization (under standard Lean axioms) of the classical finite-dimensional Euclidean bounds for
`γ`-equiangular lines recalled in Section 1 of K. Mahesh Krishna's paper, together with the
repaired `γ < 1` hypothesis on Gerzon's bounds, a boundary counterexample at `γ = 1`, and a
non-degenerate witness in `ℝ²`.

## Main declarations

- `Papers.arxiv_2507_18635.vanLintSeidel_bound`: the van Lint–Seidel relative inequality
  `n * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)` over any `RCLike` field `𝕜`.
- `Papers.arxiv_2507_18635.vanLintSeidel_bound_div`: the fractional relative bound
  `n ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2)` when `γ < 1 / √d`.
- `Papers.arxiv_2507_18635.gerzon_complex_bound`: Gerzon's universal bound `n ≤ d ^ 2` over any
  `RCLike` field `𝕜` under `γ < 1`.
- `Papers.arxiv_2507_18635.gerzon_real_bound`: Gerzon's universal bound `n ≤ d * (d + 1) / 2`
  over `ℝ` under `γ < 1`.
- `Papers.arxiv_2507_18635.not_gerzon_at_gamma_one`: boundary counterexample at `γ = 1`
  (`d = 1`, `n = 2`) where both Gerzon bounds fail.
- `Papers.arxiv_2507_18635.exists_equiangularLines_nondegenerate`: non-vacuity witness
  (`d = 2`, `n = 3`, `γ = 1 / 2`) formed by three regular-triangle directions in `ℝ²`.

## Source correspondence

From `MODEQU.tex` (`arXiv:2507.18635`):

- `MODEQU.tex:108-113`: `vanLintSeidel_bound`.
- `MODEQU.tex:114-121`: `vanLintSeidel_bound_div`.
- `MODEQU.tex:123-131`: `gerzon_real_bound` (repaired with
  `γ < 1`), `not_gerzon_at_gamma_one`.
- `MODEQU.tex:133-137`: `gerzon_complex_bound` (repaired with `γ < 1`).

## Formalization Notes

In `MODEQU.tex:123-138`, both the real and complex Gerzon bounds omit the
hypothesis `γ < 1` (distinct lines rather than repeated unit vectors). At `γ = 1`,
`not_gerzon_at_gamma_one` gives `n = 2` `1`-equiangular lines in `ℝ¹`, refuting both
`n ≤ d(d+1)/2` and `n ≤ d²`. Both `gerzon_real_bound` and `gerzon_complex_bound` repair the
theorem with `γ < 1`; see `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2507_18635

private lemma sum_sq_norm_inner_eq {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ} (h : IsEquiangularLines τ γ)
    (hn : 0 < n) :
    ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 =
      (n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2 := by
  have hinner (j : Fin n) :
      ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 = 1 + ((n : ℝ) - 1) * γ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : ‖⟪τ j, τ j⟫_𝕜‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one j]
      simp
    have hoff : ∑ k ∈ Finset.univ.erase j, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 =
        ∑ _k ∈ Finset.univ.erase j, γ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [h.norm_inner_of_ne (Finset.ne_of_mem_erase hk).symm]
    rw [hdiag, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sq_le_card_mul_sum_sq_norm_inner {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 ≤ (d : ℝ) * ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := by
  let S : Fin d → Fin d → 𝕜 := fun r s ↦ ∑ j : Fin n, τ j s * star (τ j r)
  have hK :
      ((∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
        ∑ r : Fin d, ∑ s : Fin d, S r s * star (S r s) := by
    have hterm (j k : Fin n) :
        ((‖⟪τ j, τ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪τ j, τ k⟫_𝕜 * star ⟪τ j, τ k⟫_𝕜 := by
      rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
    simp_rw [RCLike.ofReal_sum, hterm, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def,
      star_sum, star_mul', star_star]
    have hprod_lhs :
        (∑ j : Fin n, ∑ k : Fin n,
          (∑ x : Fin d, τ k x * star (τ j x)) * ∑ x : Fin d, star (τ k x) * τ j x) =
        ∑ p : Fin n × Fin n, ∑ q : Fin d × Fin d,
          (τ p.1 q.2 * star (τ p.1 q.1)) * star (τ p.2 q.2 * star (τ p.2 q.1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [star_mul', star_star]
      ring
    have hprod_rhs :
        (∑ r : Fin d, ∑ s : Fin d, S r s * star (S r s)) =
        ∑ q : Fin d × Fin d, ∑ p : Fin n × Fin n,
          (τ p.1 q.2 * star (τ p.1 q.1)) * star (τ p.2 q.2 * star (τ p.2 q.1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hprod_lhs, hprod_rhs, Finset.sum_comm]
  have hre :
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 =
        ∑ r : Fin d, ∑ s : Fin d, ‖S r s‖ ^ 2 := by
    have h1 := congrArg RCLike.re hK
    rw [RCLike.ofReal_re, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hdiag :
      ∑ r : Fin d, (∑ j : Fin n, ‖τ j r‖ ^ 2) ^ 2 ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := by
    rw [hre]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hdiag_term : (∑ j : Fin n, ‖τ j r‖ ^ 2) ^ 2 = ‖S r r‖ ^ 2 := by
      have hSrr : S r r = ((∑ j : Fin n, ‖τ j r‖ ^ 2 : ℝ) : 𝕜) := by
        simp only [S, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
      rw [hSrr, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hdiag_term]
    exact Finset.single_le_sum (f := fun s ↦ ‖S r s‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun r : Fin d ↦ ∑ j : Fin n, ‖τ j r‖ ^ 2)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum : (∑ r : Fin d, ∑ j : Fin n, ‖τ j r‖ ^ 2) = (n : ℝ) := by
    rw [Finset.sum_comm]
    have hnorm_sq (j : Fin n) : ∑ r : Fin d, ‖τ j r‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm j, one_pow]
    simp_rw [hnorm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d))

/-- **van Lint–Seidel relative bound**: for any `γ`-equiangular lines `{τ j}_{j=1}^n` in
`EuclideanSpace 𝕜 (Fin d)` over an `RCLike` scalar field `𝕜`,
`n * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)`. -/
theorem vanLintSeidel_bound {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ} (h : IsEquiangularLines τ γ) :
    (n : ℝ) * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hγ1 : γ ^ 2 ≤ 1 := by
      nlinarith [h.gamma_nonneg, h.gamma_le_one]
    have hsub : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr hγ1
    simpa using mul_nonneg (Nat.cast_nonneg d) hsub
  · have hineq := sq_le_card_mul_sum_sq_norm_inner h.norm_eq_one
    rw [sum_sq_norm_inner_eq h hn] at hineq
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * ((n : ℝ) * (1 - d * γ ^ 2)) ≤ (n : ℝ) * (d * (1 - γ ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos

/-- **van Lint–Seidel relative bound (fractional form)**: when `γ < 1 / √d`,
`n ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2)`. -/
theorem vanLintSeidel_bound_div {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ} (h : IsEquiangularLines τ γ)
    (hγ : γ < 1 / Real.sqrt d) :
    (n : ℝ) ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2) := by
  have hinv_pos : 0 < 1 / Real.sqrt d := lt_of_le_of_lt h.gamma_nonneg hγ
  have hsqrt_pos : 0 < Real.sqrt d := by
    rw [one_div, inv_pos] at hinv_pos
    exact hinv_pos
  have hgamma_sq : γ ^ 2 < (1 / Real.sqrt d) ^ 2 := by
    nlinarith [h.gamma_nonneg, hγ]
  have hd_sq : (1 / Real.sqrt d) ^ 2 = 1 / (d : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hd_pos : (0 : ℝ) < d := by
    by_contra hd0
    have hd_eq : (d : ℝ) = 0 := le_antisymm (le_of_not_gt hd0) (Nat.cast_nonneg d)
    rw [hd_eq, Real.sqrt_zero] at hsqrt_pos
    exact lt_irrefl 0 hsqrt_pos
  have hden_pos : 0 < 1 - (d : ℝ) * γ ^ 2 := by
    rw [hd_sq] at hgamma_sq
    have hmul : (d : ℝ) * γ ^ 2 < (d : ℝ) * (1 / (d : ℝ)) :=
      mul_lt_mul_of_pos_left hgamma_sq hd_pos
    rw [mul_one_div_cancel hd_pos.ne'] at hmul
    linarith
  exact (le_div_iff₀ hden_pos).mpr (vanLintSeidel_bound h)

/-- **Complex Gerzon universal bound** (repaired with `γ < 1`): for `γ`-equiangular lines
`{τ j}_{j=1}^n` in `EuclideanSpace 𝕜 (Fin d)` over an `RCLike` scalar field `𝕜` with `γ < 1`,
`n ≤ d ^ 2`. -/
theorem gerzon_complex_bound {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ} (h : IsEquiangularLines τ γ)
    (hγ : γ < 1) :
    n ≤ d ^ 2 := by
  simpa using h.isEquiangular.card_le_sq_of_lt hγ

private lemma card_upperTriangular (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  classical
  let S : Finset (Fin d × Fin d) := Finset.univ
  let Sle := S.filter (fun p ↦ p.1 ≤ p.2)
  let Sgt := S.filter (fun p ↦ p.2 < p.1)
  let Slt := S.filter (fun p ↦ p.1 < p.2)
  let Seq := S.filter (fun p ↦ p.1 = p.2)
  have h1 : Sle.card + Sgt.card = d * d := by
    have hdisj : Disjoint Sle Sgt := Finset.disjoint_filter.mpr fun _ _ hle hgt ↦
      not_le_of_gt hgt hle
    have hunion : Sle ∪ Sgt = S := by
      ext p
      simp only [Sle, Sgt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt p.1 p.2⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [S]
  have h2 : Slt.card + Seq.card = Sle.card := by
    have hdisj : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun _ _ hlt heq ↦
      ne_of_lt hlt heq
    have hunion : Slt ∪ Seq = Sle := by
      ext p
      simp only [Slt, Seq, Sle, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq.symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simpa [Slt, Sgt, S] using hp
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro q hq
      exact ⟨(q.2, q.1), by simpa [Slt, Sgt, S] using hq, rfl⟩
  have hdiag : Seq.card = d := by
    refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).trans (Finset.card_fin d)
    · intro p _
      exact Finset.mem_univ p.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Seq, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro i _
      exact ⟨(i, i), by simp [Seq, S], rfl⟩
  have htwice : 2 * Sle.card = d * (d + 1) := by
    have hmul : d * (d + 1) = d * d + d := by ring
    omega
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = Sle.card := by
    rw [Fintype.card_subtype]
  rw [hcard, ← htwice, Nat.mul_div_cancel_left _ (by decide)]

/-- **Real Gerzon universal bound** (repaired with `γ < 1`): for `γ`-equiangular lines
`{τ j}_{j=1}^n` in `EuclideanSpace ℝ (Fin d)` with `γ < 1`, `n ≤ d * (d + 1) / 2`. -/
theorem gerzon_real_bound {d n : ℕ} {τ : Fin n → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) (hγ : γ < 1) :
    n ≤ d * (d + 1) / 2 := by
  classical
  let P : Fin n → Matrix (Fin d) (Fin d) ℝ :=
    fun j ↦ Matrix.vecMulVec (fun i ↦ τ j i) (fun i ↦ τ j i)
  let f : Fin n → ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :=
    fun j p ↦ P j p.1.1 p.1.2
  have hPsym (j : Fin n) (r s : Fin d) : P j r s = P j s r := by
    simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hPtrans (j : Fin n) : (P j)ᵀ = P j := by
    ext r s
    exact hPsym j s r
  have htrace (j k : Fin n) : ((P j)ᵀ * P k).trace = ⟪τ j, τ k⟫_ℝ ^ 2 := by
    rw [hPtrans j]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    have hswap :
        (∑ r : Fin d, ∑ s : Fin d, τ j r * τ j s * (τ k s * τ k r)) =
          (∑ r : Fin d, τ j r * τ k r) * ∑ s : Fin d, τ j s * τ k s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hinner : (∑ r : Fin d, τ j r * τ k r) = ⟪τ j, τ k⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hswap, hinner, sq]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let M : Matrix (Fin d) (Fin d) ℝ := ∑ j : Fin n, c j • P j
    have hM_zero : M = 0 := by
      ext r s
      rcases le_or_gt r s with hrs | hsr
      · have hp := congrFun hc ⟨(r, s), hrs⟩
        simpa [M, f, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hp
      · have hp := congrFun hc ⟨(s, r), hsr.le⟩
        have hsym : M r s = M s r := by
          simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hPsym j r s]
        rw [hsym]
        simpa [M, f, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hp
    have hM_trace : (Mᵀ * M).trace = 0 := by
      simp [hM_zero]
    have hM_expand :
        (Mᵀ * M).trace = ∑ j : Fin n, ∑ k : Fin n, (c j * c k) * ⟪τ j, τ k⟫_ℝ ^ 2 := by
      have hMt : Mᵀ = ∑ j : Fin n, c j • (P j)ᵀ := by
        rw [show M = ∑ j : Fin n, c j • P j from rfl, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Matrix.transpose_smul (c j) (P j)
      rw [hMt, show M = ∑ k : Fin n, c k • P k from rfl, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, htrace]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm (j k : Fin n) :
        (c j * c k) * ⟪τ j, τ k⟫_ℝ ^ 2 =
          (if j = k then 1 - γ ^ 2 else 0) * (c j * c k) + γ ^ 2 * (c j * c k) := by
      by_cases hjk : j = k
      · subst hjk
        have hdiag : ⟪τ j, τ j⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, h.norm_eq_one j, one_pow]
        simp only [↓reduceIte, hdiag, one_pow]
        ring
      · have hnorm : ⟪τ j, τ k⟫_ℝ ^ 2 = γ ^ 2 := by
          rw [← sq_abs ⟪τ j, τ k⟫_ℝ, ← Real.norm_eq_abs, h.norm_inner_of_ne hjk]
        simp only [hjk, ↓reduceIte, hnorm]
        ring
    have hdiag :
        (∑ j : Fin n, ∑ k : Fin n, (if j = k then 1 - γ ^ 2 else 0) * (c j * c k)) =
          (1 - γ ^ 2) * ∑ j : Fin n, c j ^ 2 := by
      have hinner (j : Fin n) :
          (∑ k : Fin n, (if j = k then 1 - γ ^ 2 else 0) * (c j * c k)) =
            (1 - γ ^ 2) * c j ^ 2 := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
        simp [sq]
      simp_rw [hinner, ← Finset.mul_sum]
    have hoff :
        (∑ j : Fin n, ∑ k : Fin n, γ ^ 2 * (c j * c k)) =
          γ ^ 2 * (∑ j : Fin n, c j) ^ 2 := by
      simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
    have hquad :
        (1 - γ ^ 2) * ∑ j : Fin n, c j ^ 2 + γ ^ 2 * (∑ j : Fin n, c j) ^ 2 = 0 := by
      rw [← hdiag, ← hoff, ← Finset.sum_add_distrib]
      have hsum :
          (∑ j : Fin n,
            ((∑ k : Fin n, (if j = k then 1 - γ ^ 2 else 0) * (c j * c k)) +
              ∑ k : Fin n, γ ^ 2 * (c j * c k))) = (Mᵀ * M).trace := by
        rw [hM_expand]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (hterm j k).symm
      rw [hsum, hM_trace]
    have hdiff : 0 < 1 - γ ^ 2 := by
      nlinarith [h.gamma_nonneg, hγ]
    have hsum0 : ∑ j : Fin n, c j ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by nlinarith [sq_nonneg (∑ j : Fin n, c j)]) hdiff)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
    exact fun j ↦ sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))
  have hfin := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_upperTriangular] at hfin
  exact hfin

/-- Boundary counterexample at `γ = 1` for Gerzon's universal bounds: two identical unit vectors
in `EuclideanSpace ℝ (Fin 1)` form `1`-equiangular lines with `n = 2 > 1 = d * (d + 1) / 2 = d ^ 2`.
-/
theorem not_gerzon_at_gamma_one :
    ∃ (d n : ℕ) (τ : Fin n → EuclideanSpace ℝ (Fin d)),
      1 ≤ d ∧ 1 ≤ n ∧ IsEquiangularLines τ 1 ∧
        ¬ (n ≤ d * (d + 1) / 2) ∧ ¬ (n ≤ d ^ 2) := by
  let τ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  refine ⟨1, 2, τ, le_rfl, by decide, (isEquiangularLines_iff).mpr ⟨zero_le_one, le_rfl,
    fun j ↦ ?_, fun j k _ ↦ ?_⟩, by decide, by decide⟩
  · have hsq : ‖τ j‖ ^ 2 = 1 := by
      simp [τ, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (τ j)]
  · rw [PiLp.inner_apply]
    simp [τ]

/-- Non-vacuity witness for classical `γ`-equiangular lines: three vertices of a regular triangle
in `EuclideanSpace ℝ (Fin 2)` form `(1 / 2)`-equiangular lines (`d = 2`, `n = 3`,
`γ = 1 / 2 < 1 / √2 < 1`). -/
theorem exists_equiangularLines_nondegenerate :
    ∃ (τ : Fin 3 → EuclideanSpace ℝ (Fin 2)), IsEquiangularLines τ (1 / 2) := by
  let τ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    match j with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
    | 2 => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmul3 : (-Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = -(3 / 4) := by
    have h : (-Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = -(Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
    rw [h, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨τ, (isEquiangularLines_iff).mpr ⟨by norm_num, by norm_num, fun j ↦ ?_,
    fun j k hjk ↦ ?_⟩⟩
  · have hsq : ‖τ j‖ ^ 2 = 1 := by
      fin_cases j
      · simp [τ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      · simp only [τ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
          sq_abs]
        rw [hsq3]
        norm_num
      · simp only [τ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
          sq_abs]
        rw [show (-Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 by ring, hsq3]
        norm_num
    nlinarith [norm_nonneg (τ j)]
  · fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simp [τ, PiLp.inner_apply, Fin.sum_univ_two]
    · simp [τ, PiLp.inner_apply, Fin.sum_univ_two]
    · simp [τ, PiLp.inner_apply, Fin.sum_univ_two]
    · exact absurd rfl hjk
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [τ, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hmul3]
      norm_num
    · simp [τ, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [τ, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_comm (Real.sqrt 3 / 2), hmul3]
      norm_num
    · exact absurd rfl hjk

end Papers.arxiv_2507_18635
