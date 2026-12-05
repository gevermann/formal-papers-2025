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

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_00008.HybridSpaceExamples
public import Papers.arxiv_2510_00008.LogWeightedSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dirichlet Series on the Logarithmically Weighted Space `LogWeightedSpaceU`

This module formalizes Example 3.5, Section 5, and Section 6.2 of Es-said En-naoui,
*A Universal Space of Arithmetic Functions: The Banach--Hilbert Hybrid Space U*
(`arXiv:2510.00008v1`):

* **Proposition 5.1**: For every `f : LogWeightedSpaceU ℂ` and every `s : ℂ` with `1 < s.re`,
  the Dirichlet series `LSeries (fun n ↦ (f : ArithmeticFunction ℂ) n) s` converges absolutely,
  its abscissa of absolute convergence is at most `1`, and
  `‖LSeries (fun n ↦ (f : ArithmeticFunction ℂ) n) s‖ ≤ ‖f‖ * logWeightLSeriesBound s.re`.
* **Proposition 5.2 (repaired half-planes)**: If `‖f n‖ ≤ C * n ^ α` for all `n ≠ 0`, then
  `LSeries (fun n ↦ (f : ArithmeticFunction ℂ) n)` is complex differentiable and holomorphic on
  `{s : ℂ | α + 1 < s.re}` (equivalently, if `‖f n‖ ≤ C * n ^ (α - 1)`, then it is holomorphic
  on `{s : ℂ | α < s.re}`).
* **Proposition 5.3**: Uniform growth bounds on vertical lines `s = σ + i t` for `1 < σ`.
* **Proposition 5.4 & Section 6.2**: Multiplicativity of Dirichlet series under Dirichlet
  convolution for `1 < s.re`, membership of every Dirichlet character `χ` in `LogWeightedSpaceU ℂ`,
  and the twisted convolution identity `D(f * χ; s) = D(f; s) * L(s, χ)`.
* **Examples 3.5 & 5.5**: Explicit membership of `ζ`, `μ`, `λ`, `Λ`, and `log` in
  `LogWeightedSpaceU ℂ` (and `LogWeightedSpaceU ℝ`), together with the classical Dirichlet series
  identities for `ζ`, `μ`, and `Λ` on `{s : ℂ | 1 < s.re}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_00008

/-! ### Absolute Convergence and Norm Bound for Dirichlet Series -/

/-- The majorizing Dirichlet series `∑_{n=1}^∞ log(2 + n) / n^σ` controlling `LSeries` norms on
`LogWeightedSpaceU ℂ` for `1 < σ`. -/
@[expose] noncomputable def logWeightLSeriesBound (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else logWeight n / (n : ℝ) ^ σ

/-- Unfolding lemma for `logWeightLSeriesBound`. -/
theorem logWeightLSeriesBound_def (σ : ℝ) :
    logWeightLSeriesBound σ = ∑' n : ℕ, if n = 0 then 0 else logWeight n / (n : ℝ) ^ σ :=
  rfl

/-- Nonnegativity of `logWeightLSeriesBound σ` for every real `σ`. -/
theorem logWeightLSeriesBound_nonneg (σ : ℝ) : 0 ≤ logWeightLSeriesBound σ := by
  rw [logWeightLSeriesBound_def]
  refine tsum_nonneg fun n ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (logWeight_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

/-- The majorizing series `∑_{n=1}^∞ log(2 + n) / n^σ` converges whenever `1 < σ`. -/
theorem summable_logWeight_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else logWeight n / (n : ℝ) ^ σ) := by
  let ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσ_sub : 1 < σ - ε := by dsimp [ε]; linarith
  have hlittle : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ ε :=
    isLittleO_log_rpow_atTop hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlittle.bound zero_lt_one)
  let N₀ : ℕ := max 2 (Nat.ceil M)
  have hdom : Summable (fun n : ℕ ↦ (2 : ℝ) ^ ε * ((n : ℝ) ^ (σ - ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hσ_sub).mul_left ((2 : ℝ) ^ ε)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : n ≠ 0 := by omega
  have h2n_pos : 0 < 2 + (n : ℝ) := by linarith
  have hM_le : M ≤ 2 + (n : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hn_ceil : (Nat.ceil M : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    linarith
  have hlog_bound : logWeight n ≤ (2 + (n : ℝ)) ^ ε := by
    have h1 := hM (2 + (n : ℝ)) hM_le
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg h2n_pos.le ε), one_mul] at h1
    rw [logWeight_def]
    exact h1
  have h2n_le : 2 + (n : ℝ) ≤ 2 * (n : ℝ) := by
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have hpow_le : (2 + (n : ℝ)) ^ ε ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    calc
      (2 + (n : ℝ)) ^ ε ≤ (2 * (n : ℝ)) ^ ε :=
        Real.rpow_le_rpow h2n_pos.le h2n_le hε.le
      _ = (2 : ℝ) ^ ε * (n : ℝ) ^ ε :=
        Real.mul_rpow (by norm_num) hn_pos.le
  have hterm_nonneg : 0 ≤ (if n = 0 then 0 else logWeight n / (n : ℝ) ^ σ) := by
    rw [ite_eq_right hn_ne]
    exact div_nonneg (logWeight_nonneg n) (Real.rpow_nonneg hn_pos.le σ)
  rw [Real.norm_of_nonneg hterm_nonneg, ite_eq_right hn_ne]
  calc
    logWeight n / (n : ℝ) ^ σ
      ≤ ((2 : ℝ) ^ ε * (n : ℝ) ^ ε) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right (hlog_bound.trans hpow_le) (Real.rpow_nonneg hn_pos.le σ)
    _ = (2 : ℝ) ^ ε * ((n : ℝ) ^ ε / (n : ℝ) ^ σ) := mul_div_assoc _ _ _
    _ = (2 : ℝ) ^ ε * (n : ℝ) ^ (ε - σ) := by rw [← Real.rpow_sub hn_pos]
    _ = (2 : ℝ) ^ ε * ((n : ℝ) ^ (σ - ε))⁻¹ := by
        rw [show ε - σ = -(σ - ε) by ring, Real.rpow_neg hn_pos.le]

/-- Every element `f : LogWeightedSpaceU ℂ` has an absolutely convergent Dirichlet series for
`1 < s.re`. -/
theorem lSeriesSummable_of_mem_logWeightedSpaceU (f : LogWeightedSpaceU ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine ((summable_logWeight_div_rpow hs).mul_left ‖f‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, ite_eq_right hn, coe_apply]
    calc
      ‖f n‖ / (n : ℝ) ^ s.re
        ≤ (‖f‖ * logWeight n) / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right (norm_apply_le f n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
      _ = ‖f‖ * (logWeight n / (n : ℝ) ^ s.re) := mul_div_assoc _ _ _

/-- The abscissa of absolute convergence of any element of `LogWeightedSpaceU ℂ` is at most `1`. -/
theorem abscissaOfAbsConv_le_one_of_mem_logWeightedSpaceU (f : LogWeightedSpaceU ℂ) :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  exact lSeriesSummable_of_mem_logWeightedSpaceU f (by simpa using hy)

/-- Quantitative Dirichlet series norm bound `‖LSeries f s‖ ≤ ‖f‖ * logWeightLSeriesBound s.re`
for `f : LogWeightedSpaceU ℂ` and `1 < s.re`. -/
theorem norm_lSeries_le (f : LogWeightedSpaceU ℂ) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s‖ ≤
      ‖f‖ * logWeightLSeriesBound s.re := by
  have hsum := lSeriesSummable_of_mem_logWeightedSpaceU f hs
  have hdom : Summable (fun n : ℕ ↦ ‖f‖ * (if n = 0 then 0 else logWeight n / (n : ℝ) ^ s.re)) :=
    (summable_logWeight_div_rpow hs).mul_left ‖f‖
  calc
    ‖LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ ↦ (f : ArithmeticFunction ℂ) k) s n‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, ‖f‖ * (if n = 0 then 0 else logWeight n / (n : ℝ) ^ s.re) := by
        refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) hdom
        rw [LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [ite_eq_right hn, ite_eq_right hn, coe_apply]
          calc
            ‖f n‖ / (n : ℝ) ^ s.re
              ≤ (‖f‖ * logWeight n) / (n : ℝ) ^ s.re :=
                div_le_div_of_nonneg_right (norm_apply_le f n)
                  (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
            _ = ‖f‖ * (logWeight n / (n : ℝ) ^ s.re) := mul_div_assoc _ _ _
    _ = ‖f‖ * logWeightLSeriesBound s.re := by
        rw [tsum_mul_left, logWeightLSeriesBound_def]

/-! ### Holomorphic Extension in Half-Planes -/

/-- If `f : LogWeightedSpaceU ℂ` satisfies `‖f n‖ ≤ C * n ^ α` for all `n ≠ 0`, then its Dirichlet
series is complex differentiable on the half-plane `{s : ℂ | α + 1 < s.re}`. -/
theorem lSeries_differentiableOn_halfPlane_add_one (f : LogWeightedSpaceU ℂ) {C α : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖(f : ArithmeticFunction ℂ) n‖ ≤ C * (n : ℝ) ^ α) :
    DifferentiableOn ℂ (LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n))
      {s : ℂ | α + 1 < s.re} := by
  have habs0 :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ≤
        ((α : EReal) + 1) :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C, h⟩
  have habs :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ≤
        ((α + 1 : ℝ) : EReal) := by
    simpa [EReal.coe_add] using habs0
  refine (LSeries_differentiableOn (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n)).mono ?_
  intro s hs
  exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs)

/-- If `f : LogWeightedSpaceU ℂ` satisfies `‖f n‖ ≤ C * n ^ α` for all `n ≠ 0`, then its Dirichlet
series is holomorphic on the half-plane `{s : ℂ | α + 1 < s.re}`. -/
theorem lSeries_analyticOnNhd_halfPlane_add_one (f : LogWeightedSpaceU ℂ) {C α : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖(f : ArithmeticFunction ℂ) n‖ ≤ C * (n : ℝ) ^ α) :
    AnalyticOnNhd ℂ (LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n))
      {s : ℂ | α + 1 < s.re} :=
  (lSeries_differentiableOn_halfPlane_add_one f h).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- If `f : LogWeightedSpaceU ℂ` satisfies `‖f n‖ ≤ C * n ^ (α - 1)` for all `n ≠ 0`, then its
Dirichlet series is complex differentiable on the half-plane `{s : ℂ | α < s.re}`. -/
theorem lSeries_differentiableOn_halfPlane (f : LogWeightedSpaceU ℂ) {C α : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖(f : ArithmeticFunction ℂ) n‖ ≤ C * (n : ℝ) ^ (α - 1)) :
    DifferentiableOn ℂ (LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n))
      {s : ℂ | α < s.re} := by
  have habs0 :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ≤
        (((α - 1 : ℝ) : EReal) + 1) :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C, h⟩
  have habs :
      LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ≤ (α : EReal) := by
    have heq : (((α - 1 : ℝ) : EReal) + 1) = (α : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_add, sub_add_cancel]
    rwa [heq] at habs0
  refine (LSeries_differentiableOn (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n)).mono ?_
  intro s hs
  exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs)

/-- If `f : LogWeightedSpaceU ℂ` satisfies `‖f n‖ ≤ C * n ^ (α - 1)` for all `n ≠ 0`, then its
Dirichlet series is holomorphic on the half-plane `{s : ℂ | α < s.re}`. -/
theorem lSeries_analyticOnNhd_halfPlane (f : LogWeightedSpaceU ℂ) {C α : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖(f : ArithmeticFunction ℂ) n‖ ≤ C * (n : ℝ) ^ (α - 1)) :
    AnalyticOnNhd ℂ (LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n))
      {s : ℂ | α < s.re} :=
  (lSeries_differentiableOn_halfPlane f h).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-! ### Uniform Growth Bounds on Vertical Lines -/

/-- Uniform vertical-line bound `‖LSeries f (σ + i t)‖ ≤ ‖f‖ * logWeightLSeriesBound σ` for
`1 < σ` and all `t : ℝ`. -/
theorem norm_lSeries_vertical_le (f : LogWeightedSpaceU ℂ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖f‖ * logWeightLSeriesBound σ := by
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by rwa [hre]
  simpa [hre] using norm_lSeries_le f hs

/-- For every `f : LogWeightedSpaceU ℂ` and `1 < σ`, the function
`t ↦ ‖LSeries f (σ + i t)‖` is bounded above on `ℝ`. -/
theorem bddAbove_vertical_lSeries (f : LogWeightedSpaceU ℂ) {σ : ℝ} (hσ : 1 < σ) :
    BddAbove (Set.range fun t : ℝ ↦
      ‖LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  refine ⟨‖f‖ * logWeightLSeriesBound σ, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact norm_lSeries_vertical_le f hσ t

/-- Proposition 5.3: supremum bound along the vertical line `Re(s) = σ > 1`. -/
theorem iSup_norm_lSeries_vertical_le (f : LogWeightedSpaceU ℂ) {σ : ℝ} (hσ : 1 < σ) :
    (⨆ t : ℝ,
      ‖LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      logWeightLSeriesBound σ * ‖f‖ := by
  refine ciSup_le fun t ↦ ?_
  exact (norm_lSeries_vertical_le f hσ t).trans_eq (mul_comm _ _)

/-! ### Dirichlet Convolution Algebra Identity and Dirichlet Character Twists -/

/-- Multiplicativity of Dirichlet series under Dirichlet convolution on `LogWeightedSpaceU ℂ` for
`1 < s.re`. -/
theorem lSeries_mul_eq_mul (f g : LogWeightedSpaceU ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ ((f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)) n) s =
      LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s *
        LSeries (fun n : ℕ ↦ (g : ArithmeticFunction ℂ) n) s :=
  ArithmeticFunction.LSeries_mul'
    (lSeriesSummable_of_mem_logWeightedSpaceU f hs)
    (lSeriesSummable_of_mem_logWeightedSpaceU g hs)

/-- Whenever `fg : LogWeightedSpaceU ℂ` represents the Dirichlet convolution
`(f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)`, its Dirichlet series factors as the
product of the Dirichlet series of `f` and `g` for `1 < s.re`. -/
theorem lSeries_eq_mul_of_coe_eq_mul {f g fg : LogWeightedSpaceU ℂ}
    (hfg : (fg : ArithmeticFunction ℂ) = (f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (fg : ArithmeticFunction ℂ) n) s =
      LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s *
        LSeries (fun n : ℕ ↦ (g : ArithmeticFunction ℂ) n) s := by
  rw [hfg]
  exact lSeries_mul_eq_mul f g hs

/-- When `(f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)` belongs to `LogWeightedSpaceU ℂ`,
the Dirichlet series of `LogWeightedSpaceU.ofMem _ hfg` factors as `LSeries f s * LSeries g s`
for `1 < s.re`. -/
theorem lSeries_ofMem_mul_eq_mul (f g : LogWeightedSpaceU ℂ)
    (hfg : MemLogWeightedSpaceU ((f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (LogWeightedSpaceU.ofMem
        ((f : ArithmeticFunction ℂ) * (g : ArithmeticFunction ℂ)) hfg : ArithmeticFunction ℂ) n) s =
      LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s *
        LSeries (fun n : ℕ ↦ (g : ArithmeticFunction ℂ) n) s :=
  lSeries_eq_mul_of_coe_eq_mul (coe_ofMem _ hfg) hs

/-- Every Dirichlet character `χ` modulo `N` satisfies `MemLogWeightedSpaceU`. -/
theorem memLogWeightedSpaceU_dirichletChar {N : ℕ} (χ : DirichletCharacter ℂ N) :
    MemLogWeightedSpaceU (dirichletCharToArithmeticFunction χ) := by
  rw [memLogWeightedSpaceU_iff]
  refine ⟨(Real.log 2)⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.log_nonneg]
  · rw [dirichletCharToArithmeticFunction_apply χ hn]
    calc
      ‖χ n‖ / logWeight n ≤ 1 / logWeight n :=
        div_le_div_of_nonneg_right (χ.norm_le_one n) (logWeight_nonneg n)
      _ ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le (Real.log_pos (by norm_num)) (logWeight_ge_log_two n)
      _ = (Real.log 2)⁻¹ := one_div _

/-- View any Dirichlet character `χ : DirichletCharacter ℂ N` as an element of
`LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def dirichletCharLogWeighted {N : ℕ} (χ : DirichletCharacter ℂ N) :
    LogWeightedSpaceU ℂ :=
  LogWeightedSpaceU.ofMem (dirichletCharToArithmeticFunction χ)
    (memLogWeightedSpaceU_dirichletChar χ)

/-- Coercion of `dirichletCharLogWeighted χ` to `ArithmeticFunction ℂ`. -/
@[simp]
theorem coe_dirichletCharLogWeighted {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ((dirichletCharLogWeighted χ : LogWeightedSpaceU ℂ) : ArithmeticFunction ℂ) =
      dirichletCharToArithmeticFunction χ :=
  rfl

/-- Evaluation of `dirichletCharLogWeighted χ` at `0`. -/
theorem dirichletCharLogWeighted_apply_zero {N : ℕ} (χ : DirichletCharacter ℂ N) :
    dirichletCharLogWeighted χ 0 = 0 :=
  map_zero (dirichletCharLogWeighted χ)

/-- Evaluation of `dirichletCharLogWeighted χ` at `n ≠ 0`. -/
@[simp]
theorem dirichletCharLogWeighted_apply_of_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    {n : ℕ} (hn : n ≠ 0) :
    dirichletCharLogWeighted χ n = χ n :=
  dirichletCharToArithmeticFunction_apply χ hn

/-- The Dirichlet series of `dirichletCharLogWeighted χ` coincides with the Dirichlet L-series
`LSeries (fun n ↦ (χ n : ℂ))`. -/
theorem lSeries_dirichletCharLogWeighted_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun n : ℕ ↦ (dirichletCharLogWeighted χ : ArithmeticFunction ℂ) n) s =
      LSeries (fun n : ℕ ↦ (χ n : ℂ)) s :=
  LSeries_congr (fun hn ↦ dirichletCharToArithmeticFunction_apply χ hn) s

/-- Convolution twist identity `D(f * χ; s) = D(f; s) * L(s, χ)` for `f : LogWeightedSpaceU ℂ`,
a Dirichlet character `χ : DirichletCharacter ℂ N`, and `1 < s.re`. -/
theorem lSeries_mul_dirichletChar_eq {N : ℕ} (f : LogWeightedSpaceU ℂ)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦
        ((f : ArithmeticFunction ℂ) * (dirichletCharLogWeighted χ : ArithmeticFunction ℂ)) n) s =
      LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s *
        LSeries (fun n : ℕ ↦ (χ n : ℂ)) s := by
  rw [lSeries_mul_eq_mul f (dirichletCharLogWeighted χ) hs,
    lSeries_dirichletCharLogWeighted_eq χ s]

/-- Section 6.2: convolution twist identity `D(f * χ; s) = D(f; s) * L(s, χ)` expressed directly
in terms of `DirichletCharacter.LFunction χ s` for `1 < s.re`. -/
theorem lSeries_mul_dirichletChar_eq_LFunction {N : ℕ} [NeZero N] (f : LogWeightedSpaceU ℂ)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦
        ((f : ArithmeticFunction ℂ) * (dirichletCharLogWeighted χ : ArithmeticFunction ℂ)) n) s =
      LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s *
        DirichletCharacter.LFunction χ s := by
  rw [lSeries_mul_dirichletChar_eq f χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs]

/-! ### Classical Arithmetic Functions in `LogWeightedSpaceU` and L-Series Identities -/

/-- Embed a real-valued arithmetic function into `ArithmeticFunction ℂ` via `Complex.ofReal`. -/
@[expose] def ofRealArith (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ where
  toFun n := ((f n : ℝ) : ℂ)
  map_zero' := by simp

/-- Pointwise evaluation of `ofRealArith f`. -/
@[simp]
theorem ofRealArith_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    ofRealArith f n = (f n : ℂ) :=
  rfl

/-- Every bounded arithmetic function belongs to `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_of_bounded {𝕜 : Type*} [RCLike 𝕜] {f : ArithmeticFunction 𝕜}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n : ℕ, ‖f n‖ ≤ B) :
    MemLogWeightedSpaceU f := by
  rw [memLogWeightedSpaceU_iff]
  refine ⟨B / Real.log 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  calc
    ‖f n‖ / logWeight n ≤ B / logWeight n :=
      div_le_div_of_nonneg_right (hf n) (logWeight_nonneg n)
    _ ≤ B / Real.log 2 :=
      div_le_div_of_nonneg_left hB (Real.log_pos (by norm_num)) (logWeight_ge_log_two n)

/-- Embedding a real-valued arithmetic function in `LogWeightedSpaceU ℝ` via `Complex.ofReal`
preserves membership in `LogWeightedSpaceU`. -/
theorem memLogWeightedSpaceU_ofRealArith (f : LogWeightedSpaceU ℝ) :
    MemLogWeightedSpaceU (ofRealArith (f : ArithmeticFunction ℝ)) := by
  rw [memLogWeightedSpaceU_iff]
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [ofRealArith_apply, Complex.norm_real, coe_apply]
  exact div_logWeight_le_norm f n

/-- Embedding of `LogWeightedSpaceU ℝ` into `LogWeightedSpaceU ℂ` via `Complex.ofReal`. -/
@[expose] noncomputable def toComplexLogWeighted (f : LogWeightedSpaceU ℝ) :
    LogWeightedSpaceU ℂ :=
  LogWeightedSpaceU.ofMem (ofRealArith (f : ArithmeticFunction ℝ))
    (memLogWeightedSpaceU_ofRealArith f)

/-- Pointwise evaluation of `toComplexLogWeighted f`. -/
@[simp]
theorem toComplexLogWeighted_apply (f : LogWeightedSpaceU ℝ) (n : ℕ) :
    toComplexLogWeighted f n = (f n : ℂ) :=
  rfl

/-- Membership of the constant arithmetic function `ζ` in `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_zeta (𝕜 : Type*) [RCLike 𝕜] :
    MemLogWeightedSpaceU (ArithmeticFunction.zeta : ArithmeticFunction 𝕜) := by
  refine memLogWeightedSpaceU_of_bounded zero_le_one fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- Membership of the Möbius function `μ` in `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_moebius (𝕜 : Type*) [RCLike 𝕜] :
    MemLogWeightedSpaceU (ArithmeticFunction.moebius : ArithmeticFunction 𝕜) := by
  refine memLogWeightedSpaceU_of_bounded zero_le_one fun n ↦ ?_
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

/-- Membership of the Liouville function `λ` in `LogWeightedSpaceU 𝕜`. -/
theorem memLogWeightedSpaceU_liouville (𝕜 : Type*) [RCLike 𝕜] :
    MemLogWeightedSpaceU (ArithmeticFunction.liouville : ArithmeticFunction 𝕜) := by
  refine memLogWeightedSpaceU_of_bounded zero_le_one fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [ArithmeticFunction.liouville_apply hn]

/-- Membership of the real logarithm arithmetic function `ArithmeticFunction.log` in
`LogWeightedSpaceU ℝ`. -/
theorem memLogWeightedSpaceU_log :
    MemLogWeightedSpaceU ArithmeticFunction.log := by
  rw [memLogWeightedSpaceU_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
    have hlog_le : Real.log (n : ℝ) ≤ logWeight n := by
      rw [logWeight_def]
      exact Real.log_le_log hn_pos (by linarith)
    rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg hlog_nonneg]
    exact (div_le_one (logWeight_pos n)).mpr hlog_le

/-- Membership of the von Mangoldt function `Λ` in `LogWeightedSpaceU ℝ`. -/
theorem memLogWeightedSpaceU_vonMangoldt :
    MemLogWeightedSpaceU ArithmeticFunction.vonMangoldt := by
  rw [memLogWeightedSpaceU_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hnonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.norm_of_nonneg hnonneg]
  refine (div_le_one (logWeight_pos n)).mpr ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [logWeight_nonneg 0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog_le : Real.log (n : ℝ) ≤ logWeight n := by
      rw [logWeight_def]
      exact Real.log_le_log hn_pos (by linarith)
    exact ArithmeticFunction.vonMangoldt_le_log.trans hlog_le

/-- The constant arithmetic function `ζ` as an element of `LogWeightedSpaceU ℝ`. -/
@[expose] noncomputable def zetaLogWeightedReal : LogWeightedSpaceU ℝ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    (memLogWeightedSpaceU_zeta ℝ)

/-- The Möbius function `μ` as an element of `LogWeightedSpaceU ℝ`. -/
@[expose] noncomputable def moebiusLogWeightedReal : LogWeightedSpaceU ℝ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    (memLogWeightedSpaceU_moebius ℝ)

/-- The Liouville function `λ` as an element of `LogWeightedSpaceU ℝ`. -/
@[expose] noncomputable def liouvilleLogWeightedReal : LogWeightedSpaceU ℝ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.liouville : ArithmeticFunction ℝ)
    (memLogWeightedSpaceU_liouville ℝ)

/-- The von Mangoldt function `Λ` as an element of `LogWeightedSpaceU ℝ`. -/
@[expose] noncomputable def vonMangoldtLogWeightedReal : LogWeightedSpaceU ℝ :=
  LogWeightedSpaceU.ofMem ArithmeticFunction.vonMangoldt memLogWeightedSpaceU_vonMangoldt

/-- The real logarithm arithmetic function `ArithmeticFunction.log` as an element of
`LogWeightedSpaceU ℝ`. -/
@[expose] noncomputable def logLogWeightedReal : LogWeightedSpaceU ℝ :=
  LogWeightedSpaceU.ofMem ArithmeticFunction.log memLogWeightedSpaceU_log

/-- The constant arithmetic function `ζ` as an element of `LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def zetaLogWeighted : LogWeightedSpaceU ℂ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
    (memLogWeightedSpaceU_zeta ℂ)

/-- The Möbius function `μ` as an element of `LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def moebiusLogWeighted : LogWeightedSpaceU ℂ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.moebius : ArithmeticFunction ℂ)
    (memLogWeightedSpaceU_moebius ℂ)

/-- The Liouville function `λ` as an element of `LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def liouvilleLogWeighted : LogWeightedSpaceU ℂ :=
  LogWeightedSpaceU.ofMem (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
    (memLogWeightedSpaceU_liouville ℂ)

/-- The von Mangoldt function `Λ` as an element of `LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def vonMangoldtLogWeighted : LogWeightedSpaceU ℂ :=
  toComplexLogWeighted vonMangoldtLogWeightedReal

/-- The logarithm arithmetic function `ArithmeticFunction.log` as an element of
`LogWeightedSpaceU ℂ`. -/
@[expose] noncomputable def logLogWeighted : LogWeightedSpaceU ℂ :=
  toComplexLogWeighted logLogWeightedReal

/-- Pointwise evaluation of `zetaLogWeighted`. -/
@[simp]
theorem zetaLogWeighted_apply (n : ℕ) :
    zetaLogWeighted n = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n :=
  rfl

/-- Pointwise evaluation of `moebiusLogWeighted`. -/
@[simp]
theorem moebiusLogWeighted_apply (n : ℕ) :
    moebiusLogWeighted n = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n :=
  rfl

/-- Pointwise evaluation of `liouvilleLogWeighted`. -/
@[simp]
theorem liouvilleLogWeighted_apply (n : ℕ) :
    liouvilleLogWeighted n = (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n :=
  rfl

/-- Pointwise evaluation of `vonMangoldtLogWeighted`. -/
@[simp]
theorem vonMangoldtLogWeighted_apply (n : ℕ) :
    vonMangoldtLogWeighted n = (ArithmeticFunction.vonMangoldt n : ℂ) :=
  rfl

/-- Pointwise evaluation of `logLogWeighted`. -/
@[simp]
theorem logLogWeighted_apply (n : ℕ) :
    logLogWeighted n = (ArithmeticFunction.log n : ℂ) :=
  rfl

/-- The Dirichlet series of `zetaLogWeighted` equals `riemannZeta s` for `1 < s.re`. -/
theorem lSeries_zetaLogWeighted {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (zetaLogWeighted : ArithmeticFunction ℂ) n) s = riemannZeta s :=
  ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs

/-- The Dirichlet series of `moebiusLogWeighted` equals `(riemannZeta s)⁻¹` for `1 < s.re`. -/
theorem lSeries_moebiusLogWeighted {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (moebiusLogWeighted : ArithmeticFunction ℂ) n) s = (riemannZeta s)⁻¹ := by
  have hmul :
      LSeries (fun n : ℕ ↦ (zetaLogWeighted : ArithmeticFunction ℂ) n) s *
        LSeries (fun n : ℕ ↦ (moebiusLogWeighted : ArithmeticFunction ℂ) n) s = 1 :=
    ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [lSeries_zetaLogWeighted hs] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- The Dirichlet series of `vonMangoldtLogWeighted` equals `-deriv riemannZeta s / riemannZeta s`
for `1 < s.re`. -/
theorem lSeries_vonMangoldtLogWeighted {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (vonMangoldtLogWeighted : ArithmeticFunction ℂ) n) s =
      -deriv riemannZeta s / riemannZeta s :=
  ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- Holomorphicity of the Dirichlet series of `moebiusLogWeighted` on `{s : ℂ | 1 < s.re}` via
the half-plane analyticity criterion with `α = 0`. -/
theorem analyticOnNhd_lSeries_moebiusLogWeighted :
    AnalyticOnNhd ℂ (LSeries (fun n : ℕ ↦ (moebiusLogWeighted : ArithmeticFunction ℂ) n))
      {s : ℂ | 1 < s.re} := by
  simpa using lSeries_analyticOnNhd_halfPlane_add_one moebiusLogWeighted (C := 1) (α := 0)
    fun n hn ↦ by
      rw [Real.rpow_zero, mul_one, coe_apply, moebiusLogWeighted_apply]
      rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

end Papers.arxiv_2510_00008

end
