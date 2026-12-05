module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.Algorithms

import Mathlib.Analysis.PSeries

/-!
# Adaptive Subgradient Splitting: Descent Inequalities, Boundedness, and Ratio Optimality

Single-step descent inequalities, unconditional trajectory boundedness, and asymptotic objective
optimality for the Adaptive Fixed-Point Subgradient Splitting Method (AFSSM) in Section 3.2 of
*Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point Constraints*
(`arXiv:2509.01151`, `PN_FSSM_submitted.tex`):

1. **Initial-iterate range counterexample**:
   `exists_isAFSSMSeq_not_mem_range_init_lemma10_counterexample`, demonstrating on $\mathbb{R}^1$
   that the one-step fractional ratio descent inequality can fail strictly at $n = 0$ when
   $x_0 \notin \mathrm{im}(T)$ and $f(x_0) < 0$.
2. **Inner-product and fractional descent inequalities**: `norm_afssm_succ_sub_sq_le_inner` (valid
   unconditionally for all $n$), `norm_sub_sq_le_of_isAFSSMSeq` (valid for all $n$ when
   $x_0 \in \mathrm{im}(T)$), and `norm_sub_sq_le_succ_of_isAFSSMSeq` (valid unconditionally at all
   successor indices $n + 1$).
3. **Unconditional boundedness and asymptotic optimality**: `isBounded_range_of_isAFSSMSeq`,
   `isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq`,
   `isCoboundedUnder_ge_fractionalRatio_of_isAFSSMSeq`, and
   `liminf_fractionalRatio_le_of_isAFSSMSeq` (using `IsAFSSMSeq.shift_one` from
   `Papers.«arxiv-2509.01151».Algorithms`), proved without assuming $x_0 \in \mathrm{im}(T)$ or any
   uniform positive lower bound on $g$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Initial-range counterexample**: `exists_isAFSSMSeq_not_mem_range_init_lemma10_counterexample`.
- **Descent inequalities**: `norm_afssm_succ_sub_sq_le_inner`, `norm_sub_sq_le_of_isAFSSMSeq`,
  `norm_sub_sq_le_succ_of_isAFSSMSeq`.
- **Boundedness and asymptotic optimality**: `isBounded_range_of_isAFSSMSeq`,
  `isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq`,
  `isCoboundedUnder_ge_fractionalRatio_of_isAFSSMSeq`,
  `liminf_fractionalRatio_le_of_isAFSSMSeq`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 3.2, Algorithm 2 (`\label{algor2}`, lines 659–695) and single-step/boundedness/optimality
  properties (`\label{2-lm-1}`, lines 700–812, Eq. `\label{2-eq1}`):
  `exists_isAFSSMSeq_not_mem_range_init_lemma10_counterexample`, `norm_afssm_succ_sub_sq_le_inner`,
  `norm_sub_sq_le_of_isAFSSMSeq`, `norm_sub_sq_le_succ_of_isAFSSMSeq`,
  `isBounded_range_of_isAFSSMSeq`, `isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq`,
  `isCoboundedUnder_ge_fractionalRatio_of_isAFSSMSeq`, `liminf_fractionalRatio_le_of_isAFSSMSeq`.

## Formalization notes

- **Statement discrepancy on initial iterate range membership (`\label{algor2}`, lines 662–664;
  `\label{2-lm-1}`, line 706 and Eq. `\label{2-eq1}`)**: Algorithm 2 initializes at $x^1 \in
  \mathbb{R}^k$ with $g(x^1) > 0$, whereas multiplying the subgradient inequality for $-g$ by
  $\theta_n = f(x^n)/g(x^n)$ uses $\theta_n \ge 0$ from `(A2)` on $\mathrm{im}(T)$. When
  $x_0 \notin \mathrm{im}(T)$ has $f(x_0) < 0$, the fractional descent bound can fail at $n = 0$
  (`exists_isAFSSMSeq_not_mem_range_init_lemma10_counterexample`). Because every successor iterate
  lies in $\mathrm{im}(T)$ (`IsAFSSMSeq.shift_one`), the fractional descent bound holds for all $n$
  under $x_0 \in \mathrm{im}(T)$ (`norm_sub_sq_le_of_isAFSSMSeq`) and unconditionally at all
  successor indices $n + 1$ (`norm_sub_sq_le_succ_of_isAFSSMSeq`), while iterate boundedness and
  $\liminf$ optimality hold unconditionally without $x_0 \in \mathrm{im}(T)$ or any uniform lower
  bound on $g$. Also, expanding $\|u^n - z\|^2$ in Eq. `\label{2-eq1}` gives $\le$ rather than $=$
  whenever $\|f'(x^n) + \theta_n h'(x^n)\| < 1$, preserving the upper bound.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Initial-Iterate Range Counterexample on $\mathbb{R}^1$ -/

section ErratumCounterexample

private lemma norm_sq_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_single_fin1 (c : ℝ) :
    ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  have hsq : ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |c| ^ 2 := by
    rw [norm_sq_fin1, PiLp.single_apply, ite_eq_left rfl, sq_abs]
  nlinarith [norm_nonneg (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)), abs_nonneg c]

private lemma summable_shift_inv_sq (c : ℕ) :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + (c : ℝ))) ^ 2) := by
  have heq : (fun n : ℕ ↦ (1 / ((n : ℝ) + (c : ℝ))) ^ 2) =
      fun n : ℕ ↦ 1 / (((n + c : ℕ) : ℝ) ^ 2) := by
    ext n; push_cast; rw [one_div_pow]
  rw [heq]
  exact (summable_nat_add_iff c).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma not_summable_shift_inv (c : ℕ) :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + (c : ℝ))) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + (c : ℝ))) = fun n : ℕ ↦ 1 / ((n + c : ℕ) : ℝ) := by
    ext n; push_cast; rfl
  rw [heq]
  exact fun h ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff c).mp h)

/-- Counterexample showing that when $x_0 \notin \mathrm{im}(T)$, all standing problem and
step-size hypotheses for AFSSM hold on $\mathbb{R}^1$ ($1$-strongly quasi-nonexpansive demiclosed
$T$ with $\mathrm{Fix}(T) = \{0\}$, globally $(1/5)$-strongly convex $f$ with $f \ge 0$ on
$\mathrm{im}(T)$, globally concave $g$ with $0 < g \le 1$ on $\mathrm{im}(T)$, $\sum_n \eta_n =
\infty$, and $\sum_n \eta_n^2 < \infty$), yet the one-step fractional ratio descent inequality
fails strictly at $n = 0$. -/
theorem exists_isAFSSMSeq_not_mem_range_init_lemma10_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)) (ρ σ M : ℝ),
      0 < ρ ∧ MonotoneOperator.IsStronglyQuasiNonexpansive ρ T ∧
        MonotoneOperator.IsDemiclosedAtZero T ∧
        z ∈ Function.fixedPoints T ∧
        0 < σ ∧ StrongConvexOn Set.univ σ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
        0 < M ∧ ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 0 < g w) ∧
        (∀ w ∈ Set.range T, g w ≤ M) ∧
        IsAFSSMSeq T f g η x df dh ∧ ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
        x 0 ∉ Set.range T ∧
        ¬ (‖x (0 + 1) - z‖ ^ 2 ≤
          ‖x 0 - z‖ ^ 2 +
            2 * g z * η 0 / afssmStepScale f g (x 0) (df 0) (dh 0) *
              (fractionalRatio f g z - fractionalRatio f g (x 0)) +
            (η 0) ^ 2 -
            ρ * ‖T (afssmAux f g (η 0) (x 0) (df 0) (dh 0)) -
              afssmAux f g (η 0) (x 0) (df 0) (dh 0)‖ ^ 2) := by
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (1 / 10 : ℝ) * (v 0) ^ 2 + v 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ 1 - 100 * (v 0) ^ 2
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 100)
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    Nat.casesOn n (EuclideanSpace.single 0 (-1 / 20 : ℝ)) (fun _ ↦ 0)
  let df : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    EuclideanSpace.single 0 ((1 / 5 : ℝ) * (x n 0) + 1)
  let dh : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    EuclideanSpace.single 0 (200 * (x n 0))
  refine ⟨T, f, g, η, x, df, dh, 0, 1, 1 / 5, 1, zero_lt_one, ?_, ?_, ?_, by norm_num, ?_, ?_,
    zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MonotoneOperator.isStronglyQuasiNonexpansive_iff]
    intro v y hy
    have hy0 : y = 0 := (Function.mem_fixedPoints_iff.mp hy).symm
    subst hy0
    simp [T]
  · exact continuous_const.isDemiclosedAtZero
  · exact Function.mem_fixedPoints_iff.mpr rfl
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hnorm : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
      rw [norm_sq_fin1, PiLp.sub_apply]
    rw [hnorm]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    linarith [show (1 / 10 : ℝ) * (a * u 0 + (1 - a) * v 0) ^ 2 + (a * u 0 + (1 - a) * v 0) -
      (a * ((1 / 10) * (u 0) ^ 2 + u 0) + (1 - a) * ((1 / 10) * (v 0) ^ 2 + v 0) -
        a * (1 - a) * ((1 / 5) / 2 * (u 0 - v 0) ^ 2)) = 0 by ring]
  · rintro w ⟨v, rfl⟩
    simp [T, f]
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hb ⊢
    have hdiff : 1 - 100 * (a * u 0 + (1 - a) * v 0) ^ 2 -
        (a * (1 - 100 * (u 0) ^ 2) + (1 - a) * (1 - 100 * (v 0) ^ 2)) =
        100 * a * (1 - a) * (u 0 - v 0) ^ 2 := by ring
    nlinarith [sq_nonneg (u 0 - v 0), mul_nonneg ha hb]
  · rintro w ⟨v, rfl⟩
    simp [T, g]
  · rintro w ⟨v, rfl⟩
    simp [T, g]
  · rw [isAFSSMSeq_iff]
    refine ⟨fun n ↦ by dsimp [η]; positivity, ?_, fun n ↦ ?_, fun n ↦ ?_, fun _ ↦ rfl⟩
    · have hx0 : x 0 0 = -1 / 20 := by simp [x]
      simp only [g, hx0]
      norm_num
    · rw [mem_hilbertSubdiff_iff]
      intro y
      simp only [df, EuclideanSpace.inner_single_left, PiLp.sub_apply, conj_trivial, f]
      nlinarith [sq_nonneg (y 0 - x n 0)]
    · rw [mem_hilbertSubdiff_iff]
      intro y
      simp only [dh, EuclideanSpace.inner_single_left, PiLp.sub_apply, conj_trivial,
        Pi.neg_apply, g]
      nlinarith [sq_nonneg (y 0 - x n 0)]
  · simpa [η] using not_summable_shift_inv 100
  · simpa [η] using summable_shift_inv_sq 100
  · rintro ⟨v, hv⟩
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv
    have hx0 : x 0 0 = -1 / 20 := by simp [x]
    simp only [T, PiLp.zero_apply] at h0
    linarith
  · have hx0_val : x 0 0 = -1 / 20 := by simp [x]
    have hfx0 : f (x 0) = -199 / 4000 := by simp only [f, hx0_val]; norm_num
    have hgx0 : g (x 0) = 3 / 4 := by simp only [g, hx0_val]; norm_num
    have hθ0 : fractionalRatio f g (x 0) = -199 / 3000 := by
      rw [fractionalRatio_apply, hfx0, hgx0]; norm_num
    have hdf0 : df 0 = EuclideanSpace.single 0 (99 / 100 : ℝ) := by
      ext i; fin_cases i; simp only [df, hx0_val, PiLp.single_apply]; norm_num
    have hdh0 : dh 0 = EuclideanSpace.single 0 (-10 : ℝ) := by
      ext i; fin_cases i; simp only [dh, hx0_val, PiLp.single_apply]; norm_num
    have hdir : df 0 + fractionalRatio f g (x 0) • dh 0 =
        EuclideanSpace.single 0 (124 / 75 : ℝ) := by
      ext i; fin_cases i
      simp only [hdf0, hdh0, hθ0, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      norm_num
    have hS0 : afssmStepScale f g (x 0) (df 0) (dh 0) = 124 / 75 := by
      rw [afssmStepScale_def, hdir, norm_single_fin1]
      norm_num
    have hu0 : afssmAux f g (η 0) (x 0) (df 0) (dh 0) =
        EuclideanSpace.single 0 (-3 / 50 : ℝ) := by
      ext i; fin_cases i
      rw [afssmAux_def, hS0, hdir]
      simp only [x, η, Nat.cast_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul]
      norm_num
    have hnorm_x0 : ‖x 0 - 0‖ ^ 2 = 1 / 400 := by
      rw [sub_zero, norm_sq_fin1, hx0_val]; norm_num
    have hnorm_u0 : ‖T (afssmAux f g (η 0) (x 0) (df 0) (dh 0)) -
        afssmAux f g (η 0) (x 0) (df 0) (dh 0)‖ ^ 2 = 9 / 2500 := by
      rw [show T (afssmAux f g (η 0) (x 0) (df 0) (dh 0)) = 0 from rfl, zero_sub, norm_neg,
        hu0, norm_single_fin1]
      norm_num
    have hfz : f 0 = 0 := by simp [f]
    have hgz : g 0 = 1 := by simp [g]
    have hθz : fractionalRatio f g 0 = 0 := by rw [fractionalRatio_apply, hfz, hgz]; norm_num
    have hx1 : ‖x (0 + 1) - 0‖ ^ 2 = 0 := by simp [x]
    have hη0 : η 0 = 1 / 100 := by simp [η]
    rw [hx1, hnorm_x0, hgz, hS0, hθz, hθ0]
    rw [show ‖T (afssmAux f g (η 0) (x 0) (df 0) (dh 0)) -
        afssmAux f g (η 0) (x 0) (df 0) (dh 0)‖ ^ 2 = 9 / 2500 from hnorm_u0, hη0]
    norm_num

end ErratumCounterexample

/-! ### 2. Inner-Product Step Inequality and Fractional Descent Bounds -/

section AFSSMStepInequalities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconditional one-step squared-norm inner-product inequality for any AFSSM trajectory and any
fixed point $z \in \mathrm{Fix}(T)$ under $\rho$-strong quasi-nonexpansiveness of $T$ (requiring
neither $x_0 \in \mathrm{im}(T)$ nor $\rho \ge 0$). -/
theorem norm_afssm_succ_sub_sq_le_inner {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {z : H} {ρ : ℝ} (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T) (hseq : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 + (η n) ^ 2 -
        2 * η n / afssmStepScale f g (x n) (df n) (dh n) *
          ⟪x n - z, df n + fractionalRatio f g (x n) • dh n⟫_ℝ -
        ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
          afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := by
  set u := afssmAux f g (η n) (x n) (df n) (dh n)
  set S := afssmStepScale f g (x n) (df n) (dh n)
  set d := df n + fractionalRatio f g (x n) • dh n
  have hsqne := MonotoneOperator.isStronglyQuasiNonexpansive_iff.mp hT_sqne u z hz
  rw [norm_sub_rev u (T u)] at hsqne
  have hexp : ‖u - z‖ ^ 2 =
      ‖x n - z‖ ^ 2 - 2 * ⟪x n - z, x n - u⟫_ℝ + ‖x n - u‖ ^ 2 := by
    rw [show u - z = (x n - z) - (x n - u) by abel, norm_sub_sq_real]
  have hdiff : x n - u = (η n / S) • d := self_sub_afssmAux f g (η n) (x n) (df n) (dh n)
  have hinner : 2 * ⟪x n - z, x n - u⟫_ℝ = 2 * η n / S * ⟪x n - z, d⟫_ℝ := by
    rw [hdiff, real_inner_smul_right]; ring
  have hnorm_sq : ‖x n - u‖ ^ 2 ≤ (η n) ^ 2 :=
    norm_sub_afssmAux_sq_le f g (η n) (x n) (df n) (dh n)
  rw [hseq.step n]
  linarith

private lemma norm_sub_sq_le_at_of_mem_range {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ : ℝ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) {n : ℕ} (hxn : x n ∈ Set.range T) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 +
        2 * g z * η n / afssmStepScale f g (x n) (df n) (dh n) *
          (fractionalRatio f g z - fractionalRatio f g (x n)) +
        (η n) ^ 2 -
        ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
          afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := by
  have hz_range : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
  have hgz_pos : 0 < g z := hg_pos z hz_range
  have hgxn_pos : 0 < g (x n) := hg_pos (x n) hxn
  have hθ_nonneg : 0 ≤ fractionalRatio f g (x n) :=
    fractionalRatio_nonneg (hf_nonneg (x n) hxn) hgxn_pos.le
  have hsub := inner_add_smul_sub_le_of_mem_hilbertSubdiff (hseq.df_mem n) (hseq.dh_mem n)
    hθ_nonneg hgxn_pos.ne' hgz_pos.ne'
  set S := afssmStepScale f g (x n) (df n) (dh n)
  set d := df n + fractionalRatio f g (x n) • dh n
  have hS_pos : 0 < S := afssmStepScale_pos f g (x n) (df n) (dh n)
  have hcoef_nonneg : 0 ≤ 2 * η n / S :=
    div_nonneg (mul_nonneg zero_le_two (hseq.eta_pos n).le) hS_pos.le
  have hinner_eq : -⟪x n - z, d⟫_ℝ = ⟪d, z - x n⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hmul : 2 * η n / S * (-⟪x n - z, d⟫_ℝ) ≤
      2 * η n / S * (g z * (fractionalRatio f g z - fractionalRatio f g (x n))) := by
    rw [hinner_eq]
    exact mul_le_mul_of_nonneg_left hsub hcoef_nonneg
  have hstep := norm_afssm_succ_sub_sq_le_inner hT_sqne hz hseq n
  have halg : 2 * η n / S * (g z * (fractionalRatio f g z - fractionalRatio f g (x n))) =
      2 * g z * η n / S * (fractionalRatio f g z - fractionalRatio f g (x n)) := by ring
  linarith

/-- Repaired one-step fractional ratio descent inequality for an AFSSM trajectory when
$x_0 \in \mathrm{im}(T)$, valid at every iteration index $n \in \mathbb{N}$. -/
theorem norm_sub_sq_le_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {z : H} {ρ : ℝ} (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T) (n : ℕ) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 +
        2 * g z * η n / afssmStepScale f g (x n) (df n) (dh n) *
          (fractionalRatio f g z - fractionalRatio f g (x n)) +
        (η n) ^ 2 -
        ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
          afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 :=
  norm_sub_sq_le_at_of_mem_range hT_sqne hz hf_nonneg hg_pos hseq (hseq.mem_range hx₀ n)

/-- Unconditional one-step fractional ratio descent inequality for an AFSSM trajectory at every
successor index $n + 1$, requiring no range condition on the initial point $x_0$. -/
theorem norm_sub_sq_le_succ_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {z : H} {ρ : ℝ} (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (n : ℕ) :
    ‖x (n + 2) - z‖ ^ 2 ≤
      ‖x (n + 1) - z‖ ^ 2 +
        2 * g z * η (n + 1) / afssmStepScale f g (x (n + 1)) (df (n + 1)) (dh (n + 1)) *
          (fractionalRatio f g z - fractionalRatio f g (x (n + 1))) +
        (η (n + 1)) ^ 2 -
        ρ * ‖T (afssmAux f g (η (n + 1)) (x (n + 1)) (df (n + 1)) (dh (n + 1))) -
          afssmAux f g (η (n + 1)) (x (n + 1)) (df (n + 1)) (dh (n + 1))‖ ^ 2 :=
  norm_sub_sq_le_at_of_mem_range hT_sqne hz hf_nonneg hg_pos hseq (hseq.mem_range_succ n)

end AFSSMStepInequalities

/-! ### 3. Unconditional Trajectory Boundedness and Liminf Ratio Optimality -/

section AFSSMBoundedAndLiminf

private lemma isBounded_range_of_eventually_norm_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {z : H} {n₀ : ℕ} {B : ℝ} (hB : ∀ n ≥ n₀, ‖x n - z‖ ^ 2 ≤ B) :
    Bornology.IsBounded (Set.range x) := by
  have hhead : Bornology.IsBounded (x '' {n : ℕ | n < n₀}) :=
    ((Set.finite_lt_nat n₀).image x).isBounded
  have htail : Bornology.IsBounded (x '' {n : ℕ | n₀ ≤ n}) := by
    refine (Metric.isBounded_closedBall (x := z) (r := max B 0 + 1)).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x n - z‖ ^ 2 ≤ max B 0 := (hB n hn).trans (le_max_left B 0)
    nlinarith [sq_nonneg (‖x n - z‖ - 1), norm_nonneg (x n - z), le_max_right B 0]
  refine (hhead.union htail).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < n₀
  · exact Or.inl ⟨n, hn, rfl⟩
  · exact Or.inr ⟨n, le_of_not_gt hn, rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Eventual nonnegativity junk-value guard for `Filter.liminf` of `fractionalRatio f g ∘ x` along
any AFSSM trajectory when $f \ge 0$ and $g > 0$ on $\mathrm{im}(T)$. -/
theorem isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) := by
  refine Filter.isBoundedUnder_of_eventually_ge (a := 0) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmem := hseq.mem_range_succ k
  exact fractionalRatio_nonneg (hf_nonneg _ hmem) (hg_pos _ hmem).le

section FiniteDimAFSSM
variable [FiniteDimensional ℝ H]

private lemma isBounded_range_of_isAFSSMSeq_of_mem_range {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ σ : ℝ} (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) (hx₀ : x 0 ∈ Set.range T) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨z, hz⟩ := hfix
  have hz_range : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
  have hgz_pos : 0 < g z := hg_pos z hz_range
  have hf_univ : ConvexOn ℝ Set.univ f := hf.convexOn (fun _ ↦ by positivity)
  obtain ⟨dfz, hdfz⟩ := ConvexOn.nonempty_hilbertSubdiff hf_univ z
  obtain ⟨dhz, hdhz⟩ := ConvexOn.nonempty_hilbertSubdiff hg.neg z
  let Φ : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2 - ∑ k ∈ Finset.range n, (η k) ^ 2
  let Sη : ℝ := ∑' k, (η k) ^ 2
  have hsum_le (n : ℕ) : ∑ k ∈ Finset.range n, (η k) ^ 2 ≤ Sη :=
    hη_sq.sum_le_tsum (Finset.range n) (fun k _ ↦ sq_nonneg (η k))
  have hΦ_step (n : ℕ) :
      Φ (n + 1) - Φ n +
        2 * η n / afssmStepScale f g (x n) (df n) (dh n) *
          ⟪x n - z, df n + fractionalRatio f g (x n) • dh n⟫_ℝ ≤ 0 := by
    have hstep := norm_afssm_succ_sub_sq_le_inner hT_sqne hz hseq n
    have hres : 0 ≤ ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
        afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
    have hΦ_diff : Φ (n + 1) - Φ n = ‖x (n + 1) - z‖ ^ 2 - ‖x n - z‖ ^ 2 - (η n) ^ 2 := by
      simp only [Φ, Finset.sum_range_succ]; ring
    linarith
  rcases antitoneOn_Ici_or_exists_maingeIndex Φ with ⟨n₀, hanti⟩ | ⟨n₀, -, -, -, -, hmainge⟩
  · refine isBounded_range_of_eventually_norm_sub_sq_le (z := z) (n₀ := n₀)
      (B := Φ n₀ + Sη) fun n hn ↦ ?_
    have hΦ_le : Φ n ≤ Φ n₀ := hanti Set.self_mem_Ici hn hn
    have hsum := hsum_le n
    dsimp only [Φ] at hΦ_le
    linarith
  · set ν := MonotoneOperator.maingeIndex Φ n₀
    set Cz : ℝ := (‖dfz‖ + fractionalRatio f g z * ‖dhz‖) / σ
    have hθz_nonneg : 0 ≤ fractionalRatio f g z :=
      fractionalRatio_nonneg (hf_nonneg z hz_range) hgz_pos.le
    have hCz_nonneg : 0 ≤ Cz :=
      div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hθz_nonneg (norm_nonneg _))) hσ.le
    have hT_qne := hT_sqne.isQuasiNonexpansive hρ
    refine isBounded_range_of_eventually_norm_sub_sq_le (z := z) (n₀ := n₀)
      (B := (Sη + 1 + Cz) ^ 2 + Sη) fun n hn ↦ ?_
    obtain ⟨_, hΦ_up, hΦ_dom⟩ := hmainge n hn
    set k := ν n
    have hxk_range : x k ∈ Set.range T := hseq.mem_range hx₀ k
    have hgxk_pos : 0 < g (x k) := hg_pos (x k) hxk_range
    have hθk_nonneg : 0 ≤ fractionalRatio f g (x k) :=
      fractionalRatio_nonneg (hf_nonneg (x k) hxk_range) hgxk_pos.le
    have hcoef_pos : 0 < 2 * η k / afssmStepScale f g (x k) (df k) (dh k) :=
      div_pos (mul_pos zero_lt_two (hseq.eta_pos k)) (afssmStepScale_pos f g (x k) (df k) (dh k))
    have hinner_nonpos : ⟪x k - z, df k + fractionalRatio f g (x k) • dh k⟫_ℝ ≤ 0 := by
      have hprod : 2 * η k / afssmStepScale f g (x k) (df k) (dh k) *
          ⟪x k - z, df k + fractionalRatio f g (x k) • dh k⟫_ℝ ≤ 0 := by
        linarith [hΦ_step k]
      exact nonpos_of_mul_nonpos_right hprod hcoef_pos
    have hsub := inner_add_smul_sub_le_of_mem_hilbertSubdiff (hseq.df_mem k) (hseq.dh_mem k)
      hθk_nonneg hgxk_pos.ne' hgz_pos.ne'
    have hθk_le : fractionalRatio f g (x k) ≤ fractionalRatio f g z := by
      have hneg : 0 ≤ ⟪df k + fractionalRatio f g (x k) • dh k, z - x k⟫_ℝ := by
        rw [real_inner_comm, ← neg_sub (x k) z, inner_neg_left]
        linarith
      have hmul_gz : 0 ≤ g z * (fractionalRatio f g z - fractionalRatio f g (x k)) :=
        hneg.trans hsub
      have hdiff_nonneg := nonneg_of_mul_nonneg_right hmul_gz hgz_pos
      linarith
    have hstrong := StrongConvexOn.mul_norm_sub_sq_le_inner_sub_of_mem_hilbertSubdiff
      hf (hseq.df_mem k) hdfz
    have hmono_h : 0 ≤ ⟪dh k - dhz, x k - z⟫_ℝ :=
      inner_sub_nonneg_of_mem_hilbertSubdiff hdhz (hseq.dh_mem k)
    have hscaled_h : 0 ≤ ⟪fractionalRatio f g (x k) • dh k -
        fractionalRatio f g (x k) • dhz, x k - z⟫_ℝ := by
      rw [← smul_sub, real_inner_smul_left]
      exact mul_nonneg hθk_nonneg hmono_h
    have hcomb : σ * ‖x k - z‖ ^ 2 ≤
        ⟪df k + fractionalRatio f g (x k) • dh k, x k - z⟫_ℝ +
          ⟪-(dfz + fractionalRatio f g (x k) • dhz), x k - z⟫_ℝ := by
      rw [inner_neg_left]
      have halg : ⟪df k - dfz, x k - z⟫_ℝ +
          ⟪fractionalRatio f g (x k) • dh k - fractionalRatio f g (x k) • dhz, x k - z⟫_ℝ =
          ⟪df k + fractionalRatio f g (x k) • dh k, x k - z⟫_ℝ -
            ⟪dfz + fractionalRatio f g (x k) • dhz, x k - z⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, inner_add_left, inner_add_left]; ring
      linarith
    have hcs : ⟪-(dfz + fractionalRatio f g (x k) • dhz), x k - z⟫_ℝ ≤
        (σ * Cz) * ‖x k - z‖ := by
      have h1 := real_inner_le_norm (-(dfz + fractionalRatio f g (x k) • dhz)) (x k - z)
      rw [norm_neg] at h1
      have h2 : ‖dfz + fractionalRatio f g (x k) • dhz‖ ≤
          ‖dfz‖ + fractionalRatio f g z * ‖dhz‖ := by
        calc ‖dfz + fractionalRatio f g (x k) • dhz‖
            ≤ ‖dfz‖ + ‖fractionalRatio f g (x k) • dhz‖ := norm_add_le _ _
          _ = ‖dfz‖ + fractionalRatio f g (x k) * ‖dhz‖ := by
              rw [norm_smul, Real.norm_of_nonneg hθk_nonneg]
          _ ≤ ‖dfz‖ + fractionalRatio f g z * ‖dhz‖ := by gcongr
      have h3 : σ * Cz = ‖dfz‖ + fractionalRatio f g z * ‖dhz‖ := mul_div_cancel₀ _ hσ.ne'
      exact h1.trans (by rw [h3]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hxk_bound : ‖x k - z‖ ≤ Cz := by
      have hsq_le : σ * ‖x k - z‖ ^ 2 ≤ (σ * Cz) * ‖x k - z‖ := by
        rw [real_inner_comm] at hinner_nonpos
        linarith
      by_contra! hgt
      have hpos : 0 < ‖x k - z‖ := hCz_nonneg.trans_lt hgt
      have hlt : (σ * Cz) * ‖x k - z‖ < σ * ‖x k - z‖ ^ 2 := by
        have : σ * Cz < σ * ‖x k - z‖ := mul_lt_mul_of_pos_left hgt hσ
        nlinarith
      linarith
    have hηk_sq : (η k) ^ 2 ≤ Sη := by
      have hsingle : ∑ m ∈ {k}, (η m) ^ 2 ≤ Sη :=
        hη_sq.sum_le_tsum {k} (fun m _ ↦ sq_nonneg (η m))
      simpa using hsingle
    have hηk_le : η k ≤ Sη + 1 := by
      nlinarith [sq_nonneg (η k - 1), hseq.eta_pos k]
    have hxk_succ_bound : ‖x (k + 1) - z‖ ≤ Sη + 1 + Cz := by
      set uk := afssmAux f g (η k) (x k) (df k) (dh k)
      have hqne := MonotoneOperator.isQuasiNonexpansive_iff.mp hT_qne uk z hz
      rw [← hseq.step k] at hqne
      have htri : ‖uk - z‖ ≤ ‖uk - x k‖ + ‖x k - z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (uk - x k) (x k - z)
      have huk : ‖uk - x k‖ ≤ η k :=
        norm_afssmAux_sub_le f g (hseq.eta_pos k).le (x k) (df k) (dh k)
      linarith
    have hΦ_succ_le : Φ (k + 1) ≤ (Sη + 1 + Cz) ^ 2 := by
      have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (k + 1), (η m) ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ sq_nonneg (η m)
      have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ (Sη + 1 + Cz) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxk_succ_bound 2
      dsimp only [Φ]
      linarith
    have hΦn_le : Φ n ≤ (Sη + 1 + Cz) ^ 2 := hΦ_dom.trans hΦ_succ_le
    have hsum_n := hsum_le n
    dsimp only [Φ] at hΦn_le
    linarith

/-- Unconditional boundedness of the iterate sequence $\{x_n\}_{n \in \mathbb{N}}$ generated by
AFSSM on a finite-dimensional real inner product space when $T$ is $\rho$-strongly
quasi-nonexpansive ($\rho \ge 0$) with $\mathrm{Fix}(T) \ne \emptyset$, $f$ is globally
$\sigma$-strongly convex ($\sigma > 0$) and nonnegative on $\mathrm{im}(T)$, $g$ is globally
concave and strictly positive on $\mathrm{im}(T)$, and $\sum_n \eta_n^2 < \infty$ (requiring
neither $x_0 \in \mathrm{im}(T)$ nor any bounds $m_g \le g \le M$). -/
theorem isBounded_range_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {ρ σ : ℝ} (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one hg_pos
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hη_sq
  have hbdd' := isBounded_range_of_isAFSSMSeq_of_mem_range hfix hT_sqne hρ hf hσ hf_nonneg hg
    hg_pos hseq' hη_sq' hx₀'
  refine (hbdd'.insert (x 0)).subset ?_
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact Set.mem_insert _ _
  | succ k => exact Set.mem_insert_of_mem _ ⟨k, rfl⟩

/-- Uniform linear upper bound `afssmStepScale ≤ (1 + Rf) + Rh * θ_n` along any bounded AFSSM
trajectory at indices where $x_n \in \mathrm{im}(T)$. -/
private lemma exists_afssmStepScale_linear_bound {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg_pos : ∀ w ∈ Set.range T, 0 < g w)
    (hseq : IsAFSSMSeq T f g η x df dh) (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ Rf Rh : ℝ, 0 ≤ Rf ∧ 0 < Rh ∧ ∀ n, x n ∈ Set.range T →
      afssmStepScale f g (x n) (df n) (dh n) ≤
        (1 + Rf) + Rh * fractionalRatio f g (x n) := by
  obtain ⟨Rf₀, hRf₀⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hf hbdd
  obtain ⟨Rh₀, hRh₀⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hg.neg hbdd
  set Rf := max Rf₀ 0
  set Rh := max Rh₀ 1
  refine ⟨Rf, Rh, le_max_right _ _, zero_lt_one.trans_le (le_max_right _ _), fun n hxn ↦ ?_⟩
  have hθ_nonneg : 0 ≤ fractionalRatio f g (x n) :=
    fractionalRatio_nonneg (hf_nonneg (x n) hxn) (hg_pos (x n) hxn).le
  have hdf_le : ‖df n‖ ≤ Rf := (hRf₀ (x n) ⟨n, rfl⟩ (df n) (hseq.df_mem n)).trans (le_max_left _ _)
  have hdh_le : ‖dh n‖ ≤ Rh := (hRh₀ (x n) ⟨n, rfl⟩ (dh n) (hseq.dh_mem n)).trans (le_max_left _ _)
  rw [afssmStepScale_def]
  have h1_le : (1 : ℝ) ≤ (1 + Rf) + Rh * fractionalRatio f g (x n) := by
    have hRf_nonneg : 0 ≤ Rf := le_max_right _ _
    have hRh_nonneg : 0 ≤ Rh := (zero_lt_one.trans_le (le_max_right _ _)).le
    have hmul_nonneg : 0 ≤ Rh * fractionalRatio f g (x n) := mul_nonneg hRh_nonneg hθ_nonneg
    linarith
  refine max_le h1_le ?_
  calc ‖df n + fractionalRatio f g (x n) • dh n‖
      ≤ ‖df n‖ + ‖fractionalRatio f g (x n) • dh n‖ := norm_add_le _ _
    _ = ‖df n‖ + fractionalRatio f g (x n) * ‖dh n‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ_nonneg]
    _ ≤ Rf + fractionalRatio f g (x n) * Rh :=
        add_le_add hdf_le (mul_le_mul_of_nonneg_left hdh_le hθ_nonneg)
    _ ≤ (1 + Rf) + Rh * fractionalRatio f g (x n) := by linarith

private lemma frequently_fractionalRatio_lt_add {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ σ : ℝ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T) (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, fractionalRatio f g (x n) < fractionalRatio f g z + ε := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  set N := max N₀ 1
  have hbdd := isBounded_range_of_isAFSSMSeq ⟨z, hz⟩ hT_sqne hρ hf hσ hf_nonneg hg hg_pos hseq hη_sq
  have hf_univ : ConvexOn ℝ Set.univ f := hf.convexOn (fun _ ↦ by positivity)
  obtain ⟨Rf, Rh, hRf, hRh, hS_bound⟩ := exists_afssmStepScale_linear_bound hf_univ hg
    hf_nonneg hg_pos hseq hbdd
  have hz_range : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
  have hgz_pos : 0 < g z := hg_pos z hz_range
  have hθz_nonneg : 0 ≤ fractionalRatio f g z :=
    fractionalRatio_nonneg (hf_nonneg z hz_range) hgz_pos.le
  set A : ℝ := (1 + Rf) + Rh * fractionalRatio f g z
  have hA_pos : 0 < A := by positivity
  have hden_pos : 0 < A + Rh * ε := by positivity
  set c : ℝ := ε / (A + Rh * ε)
  have hc_pos : 0 < c := div_pos hε hden_pos
  have hstep_tele (j : ℕ) :
      (2 * g z * c) * η (N + j) ≤
        ‖x (N + j) - z‖ ^ 2 - ‖x (N + j + 1) - z‖ ^ 2 + (η (N + j)) ^ 2 := by
    set n := N + j
    have hn_ge1 : 1 ≤ n := (le_max_right N₀ 1).trans (Nat.le_add_right N j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_ge1
    have hxn_range : x n ∈ Set.range T := hm ▸ hseq.mem_range_succ m
    have hge : fractionalRatio f g z + ε ≤ fractionalRatio f g (x n) :=
      le_of_not_gt (hN₀ n ((le_max_left N₀ 1).trans (Nat.le_add_right N j)))
    set tn := fractionalRatio f g (x n) - fractionalRatio f g z
    have htn_ge : ε ≤ tn := by dsimp only [tn]; linarith
    have htn_pos : 0 < tn := hε.trans_le htn_ge
    have hSn_le : afssmStepScale f g (x n) (df n) (dh n) ≤ A + Rh * tn := by
      have hb := hS_bound n hxn_range
      have hsum_eq : A + Rh * tn = (1 + Rf) + Rh * fractionalRatio f g (x n) := by
        dsimp only [A, tn]; ring
      linarith
    have hSn_pos := afssmStepScale_pos f g (x n) (df n) (dh n)
    have hAtn_pos : 0 < A + Rh * tn := by positivity
    have hrat₁ : c ≤ tn / (A + Rh * tn) := by
      rw [div_le_div_iff₀ hden_pos hAtn_pos]
      nlinarith
    have hrat₂ : tn / (A + Rh * tn) ≤ tn / afssmStepScale f g (x n) (df n) (dh n) :=
      div_le_div_of_nonneg_left htn_pos.le hSn_pos hSn_le
    have hrat : c ≤ tn / afssmStepScale f g (x n) (df n) (dh n) := hrat₁.trans hrat₂
    have hdesc := norm_sub_sq_le_at_of_mem_range hT_sqne hz hf_nonneg hg_pos hseq hxn_range
    have hres_nonneg : 0 ≤ ρ * ‖T (afssmAux f g (η n) (x n) (df n) (dh n)) -
        afssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hrat
      (mul_nonneg (mul_nonneg zero_le_two hgz_pos.le) (hseq.eta_pos n).le)
    have halg : 2 * g z * η n * (tn / afssmStepScale f g (x n) (df n) (dh n)) =
        -(2 * g z * η n / afssmStepScale f g (x n) (df n) (dh n) *
          (fractionalRatio f g z - fractionalRatio f g (x n))) := by
      dsimp only [tn]; ring
    linarith
  have hηN_sq : Summable (fun j ↦ (η (N + j)) ^ 2) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hη_sq
  let SηN : ℝ := ∑' j, (η (N + j)) ^ 2
  have hcoef_pos : 0 < 2 * g z * c := by positivity
  have hsum_bound (K : ℕ) :
      ∑ j ∈ Finset.range K, η (N + j) ≤ (‖x N - z‖ ^ 2 + SηN) / (2 * g z * c) := by
    rw [le_div_iff₀ hcoef_pos, mul_comm, Finset.mul_sum]
    have htele : ∑ j ∈ Finset.range K,
        (‖x (N + j) - z‖ ^ 2 - ‖x (N + j + 1) - z‖ ^ 2) =
        ‖x N - z‖ ^ 2 - ‖x (N + K) - z‖ ^ 2 := by
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [Nat.add_assoc]; ring
    have hle₁ : ∑ j ∈ Finset.range K, (2 * g z * c) * η (N + j) ≤
        ∑ j ∈ Finset.range K,
          (‖x (N + j) - z‖ ^ 2 - ‖x (N + j + 1) - z‖ ^ 2 + (η (N + j)) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ hstep_tele j
    rw [Finset.sum_add_distrib, htele] at hle₁
    have hsq_le : ∑ j ∈ Finset.range K, (η (N + j)) ^ 2 ≤ SηN :=
      hηN_sq.sum_le_tsum (Finset.range K) (fun j _ ↦ sq_nonneg _)
    linarith [sq_nonneg ‖x (N + K) - z‖]
  have hsum_shift : Summable (fun j ↦ η (j + N)) := by
    simpa only [Nat.add_comm _ N] using
      summable_of_sum_range_le (fun j ↦ (hseq.eta_pos (N + j)).le) hsum_bound
  exact hη_div ((summable_nat_add_iff N).mp hsum_shift)

/-- Coboundedness junk-value guard for `Filter.liminf` of `fractionalRatio f g ∘ x` along any
AFSSM trajectory under the standing strong-convexity and step-size hypotheses. -/
theorem isCoboundedUnder_ge_fractionalRatio_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ σ : ℝ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T) (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) := by
  have hfreq := frequently_fractionalRatio_lt_add hT_sqne hρ hz hf hσ hf_nonneg hg hg_pos
    hseq hη_div hη_sq zero_lt_one
  refine ⟨fractionalRatio f g z + 1, fun a ha ↦ ?_⟩
  rw [Filter.eventually_map] at ha
  obtain ⟨n, hlt, hge⟩ := (hfreq.and_eventually ha).exists
  exact hge.trans hlt.le

/-- Unconditional asymptotic ratio bound $\liminf_{n \to \infty} f(x_n)/g(x_n) \le f(z)/g(z)$ for
every fixed point $z \in \mathrm{Fix}(T)$ along any AFSSM trajectory under $\sum_n \eta_n = \infty$
and $\sum_n \eta_n^2 < \infty$ (requiring neither $x_0 \in \mathrm{im}(T)$ nor any bounds
$m_g \le g \le M$). -/
theorem liminf_fractionalRatio_le_of_isAFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {z : H} {ρ σ : ℝ}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T) (hf : StrongConvexOn Set.univ σ f) (hσ : 0 < σ)
    (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w) (hg : ConcaveOn ℝ Set.univ g)
    (hg_pos : ∀ w ∈ Set.range T, 0 < g w) (hseq : IsAFSSMSeq T f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop ≤ fractionalRatio f g z := by
  have hbdd_ge := isBoundedUnder_ge_fractionalRatio_of_isAFSSMSeq hf_nonneg hg_pos hseq
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq := frequently_fractionalRatio_lt_add hT_sqne hρ hz hf hσ hf_nonneg hg hg_pos
    hseq hη_div hη_sq hε
  exact Filter.liminf_le_of_frequently_le (hfreq.mono fun _ hlt ↦ hlt.le) hbdd_ge

end FiniteDimAFSSM
end AFSSMBoundedAndLiminf

end Papers.arxiv_2509_01151
