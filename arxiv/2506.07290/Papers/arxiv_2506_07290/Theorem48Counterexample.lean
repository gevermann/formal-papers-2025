module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.StochasticConvergence
public import Papers.arxiv_2506_07290.PopovSeparationWitness

/-!
# Stochastic Moving-Anchor EAG-V: Theorem 4.8 Counterexample

2D counterexample (`idLocOracle` with `N = 2`, `R₀ = 420 / 361`, `R₁ = 421 / 361`, `R = 29 / 19`,
and strictly positive initial variance, plus
`theorem_4_8_stochastic_counterexample_without_c_inf_bound`) to unguarded Theorem 4.8
(`main.tex` lines 602–611, `arXiv:2506.07290v1`) when
`1 ≤ c_∞ * α_∞` is omitted, using standard Lean axioms.

## Formalization notes

In `arXiv:2506.07290v1`, Theorem 4.8 omits `1 ≤ c_∞ * α_∞`, allowing `V_k < 0` for `k ≥ 5`
even when `N = 2` and `oracleVar O z₀ > 0`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2506_07290
section Theorem48Counterexample

private def idPert (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 19 : ℝ) * max 0 (‖z‖ - 9 / 10), 0]

private lemma idLocOracle_stdBeta_zero : stdBeta 0 = 1 / 2 := by
  rw [stdBeta_def]; norm_num

private lemma idPert_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 9 / 10) :
    idPert z = 0 := by
  have h0 : (1 / 19 : ℝ) * max 0 (‖z‖ - 9 / 10) = 0 := by
    rw [max_eq_left (sub_nonpos.mpr hz), mul_zero]
  rw [idPert, h0]
  ext i; fin_cases i <;> rfl

/-- Concrete 2-component localized-perturbation oracle on `EuclideanSpace ℝ (Fin 2)` with `G = id`,
`comp 0 z = z + idPert z`, `comp 1 z = z - idPert z`, `compLip = ![420 / 361, 421 / 361]`,
`R = 29 / 19`, `C_G z = if ‖z‖ ≤ 9 / 10 then 1 else 362 / 361`, `C_G_bar = 362 / 361`, and
`K_G_bar = 724 / 361`. -/
def idLocOracle : StochasticOracle (EuclideanSpace ℝ (Fin 2)) 2 where
  G z := z
  comp i z := if i = 0 then z + idPert z else z - idPert z
  R := 29 / 19
  compLip i := if i = 0 then 420 / 361 else 421 / 361
  C_G z := if ‖z‖ ≤ 9 / 10 then 1 else 362 / 361
  C_G_bar := 362 / 361
  hN_pos := by norm_num
  hR_pos := by norm_num
  hmono z₁ _ z₂ _ := real_inner_self_nonneg
  hlip z₁ z₂ := by nlinarith [norm_nonneg (z₁ - z₂)]
  hunbiased z := by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] <;> ring
  hCG_ge_one _ := by split_ifs <;> norm_num
  hCG_le_bar _ := by split_ifs <;> norm_num
  hCG_bar_le_N := by norm_num
  hsecond_moment z := by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (↑(2 : ℕ) : ℝ)⁻¹ * (‖z + idPert z‖ ^ 2 + ‖z - idPert z‖ ^ 2) =
      ‖z‖ ^ 2 + ‖idPert z‖ ^ 2 by rw [norm_add_sq_real, norm_sub_sq_real]; push_cast; ring]
    by_cases hz : ‖z‖ ≤ 9 / 10
    · simp [hz, idPert_zero hz]
    · simp only [hz, ↓reduceIte]
      have hz_gt : 9 / 10 < ‖z‖ := lt_of_not_ge hz
      have hp : ‖idPert z‖ ^ 2 ≤ (1 / 361 : ℝ) * ‖z‖ ^ 2 := by
        rw [idPert, max_eq_right (sub_pos.mpr hz_gt).le, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        nlinarith [norm_nonneg z]
      nlinarith
  hcompLip_nonneg i := by fin_cases i <;> norm_num
  hcomp_lip i z₁ z₂ := by
    have hf : ‖idPert z₁ - idPert z₂‖ ≤ (1 / 19 : ℝ) * ‖z₁ - z₂‖ := by
      have hsub : ‖idPert z₁ - idPert z₂‖ ^ 2 =
          ((1 / 19 : ℝ) * (max 0 (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10))) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [idPert]
        ring
      have hmax :
          |max (0 : ℝ) (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10)| ≤ |‖z₁‖ - ‖z₂‖| := by
        rcases le_total (‖z₁‖ - 9 / 10) 0 with h1 | h1 <;>
          rcases le_total (‖z₂‖ - 9 / 10) 0 with h2 | h2
        · simp [max_eq_left h1, max_eq_left h2]
        · simp only [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
          exact le_trans (by linarith) (neg_le_abs _)
        · simp only [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
          exact le_trans (by linarith) (le_abs_self _)
        · simp only [max_eq_right h1, max_eq_right h2]; exact le_of_eq (by ring_nf)
      have hle1 : |max (0 : ℝ) (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10)| ≤ ‖z₁ - z₂‖ :=
        hmax.trans (abs_norm_sub_norm_le z₁ z₂)
      have hsq : ‖idPert z₁ - idPert z₂‖ ^ 2 ≤ ((1 / 19 : ℝ) * ‖z₁ - z₂‖) ^ 2 := by
        rw [hsub]
        have habs :
            (max (0 : ℝ) (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10)) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (max (0 : ℝ) (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10)),
            norm_nonneg (z₁ - z₂)]
        nlinarith
      nlinarith [norm_nonneg (idPert z₁ - idPert z₂), norm_nonneg (z₁ - z₂)]
    fin_cases i
    · calc ‖(z₁ + idPert z₁) - (z₂ + idPert z₂)‖
          = ‖(z₁ - z₂) + (idPert z₁ - idPert z₂)‖ := by abel_nf
        _ ≤ ‖z₁ - z₂‖ + ‖idPert z₁ - idPert z₂‖ := norm_add_le _ _
        _ ≤ ‖z₁ - z₂‖ + (1 / 19 : ℝ) * ‖z₁ - z₂‖ := add_le_add_right hf _
        _ ≤ (420 / 361 : ℝ) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
    · calc ‖(z₁ - idPert z₁) - (z₂ - idPert z₂)‖
          = ‖(z₁ - z₂) - (idPert z₁ - idPert z₂)‖ := by abel_nf
        _ ≤ ‖z₁ - z₂‖ + ‖idPert z₁ - idPert z₂‖ := norm_sub_le _ _
        _ ≤ ‖z₁ - z₂‖ + (1 / 19 : ℝ) * ‖z₁ - z₂‖ := add_le_add_right hf _
        _ ≤ (421 / 361 : ℝ) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
  hR_eq_sqrt := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (420 / 361 : ℝ) + (421 / 361 : ℝ) = (29 / 19) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

private lemma idLocOracle_K_G_bar : idLocOracle.K_G_bar = 724 / 361 := by
  rw [StochasticOracle.K_G_bar_def]; dsimp only [idLocOracle]; norm_num

private lemma idLocOracle_norm_sq_axis {x : ℝ} :
    ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma idLocOracle_norm_axis {x : ℝ} (hx : 0 ≤ x) :
    ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ = x := by
  rw [← Real.sqrt_sq (norm_nonneg _), idLocOracle_norm_sq_axis, Real.sqrt_sq hx]

private def ratStep48 (k : ℕ) (st : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let (x, xb, α, c) := st
  let β : ℚ := 1 / ((k : ℚ) + 2)
  let xh : ℚ := (1 - β - α) * x + β * xb
  let xn : ℚ := (1 - β) * x + β * xb - α * xh
  let δ : ℚ := 1 / (((k : ℚ) + 1) * ((k : ℚ) + 3))
  let cNext : ℚ := c / (1 + δ)
  let γ : ℚ := ((k : ℚ) + 2) / (cNext * (724 / 361) * (1 + 1 / δ))
  let xbn : ℚ := xb + γ * xn
  let αNext : ℚ := α * (1 - δ * (α ^ 2 * (841 / 361)) / (1 - α ^ 2 * (841 / 361)))
  (xn, xbn, αNext, cNext)

private def ratRun48 (b : Bool) : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 1, 1 / 3, 1)
  | 1 =>
    let x0h : ℚ := if b then 1 - (1 / 3) * (1 + 1 / 190) else 1 - (1 / 3) * (1 - 1 / 190)
    let x1 : ℚ := 1 - (1 / 3) * x0h
    let c1 : ℚ := 3 / 4
    let γ0 : ℚ := 2 / (c1 * (724 / 361) * 4)
    let xb1 : ℚ := 1 + γ0 * x1
    let α1 : ℚ := (1 / 3) * (1 - (1 / 3) * ((1 / 3) ^ 2 * (841 / 361)) / (1 -
      (1 / 3) ^ 2 * (841 / 361)))
    (x1, xb1, α1, c1)
  | k + 2 => ratStep48 (k + 1) (ratRun48 b (k + 1))

private def ratHalf48 (b : Bool) (k : ℕ) : ℚ :=
  let (x, xb, α, _) := ratRun48 b k
  let β : ℚ := 1 / ((k : ℚ) + 2)
  (1 - β - α) * x + β * xb

private def ratV48 (b : Bool) (k : ℕ) : ℚ :=
  let (x, xb, α, c) := ratRun48 b k
  let A : ℚ := α * ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2
  let B : ℚ := (k : ℚ) + 1
  A * x ^ 2 + B * x * (x - xb) + c * xb ^ 2

private lemma ratRun48_prefix_ok :
    (∀ b : Bool, ∀ k : Fin 5,
      0 ≤ (ratRun48 b (k.1 + 1)).1 ∧ (ratRun48 b (k.1 + 1)).1 ≤ 9 / 10 ∧
      0 ≤ ratHalf48 b (k.1 + 1) ∧ ratHalf48 b (k.1 + 1) ≤ 9 / 10) ∧
    (∀ b : Bool,
      0 ≤ (ratRun48 b 5).1 ∧ (ratRun48 b 5).1 ≤ 17 / 25 ∧
      0 ≤ (ratRun48 b 5).2.1 ∧ (ratRun48 b 5).2.1 ≤ 9 / 5 ∧
      (ratRun48 b 5).2.2.1 ≤ 28 / 100 ∧
      ratV48 b 5 < 0) := by
  decide +kernel

private def ubStep48 (k : ℕ) (st : ℚ × ℚ) : ℚ × ℚ :=
  let (x, zb) := st
  let β : ℚ := 1 / ((k : ℚ) + 2)
  let xn : ℚ := (511 / 625 - (19 / 25) * β) * x + (19 / 25) * β * zb
  let δ : ℚ := 1 / (((k : ℚ) + 1) * ((k : ℚ) + 3))
  let cn : ℚ := ((k : ℚ) + 3) / (2 * ((k : ℚ) + 2))
  let γ : ℚ := ((k : ℚ) + 2) / (cn * (724 / 361) * (1 + 1 / δ))
  (xn, zb + γ * xn)

private def ubRun48 : ℕ → ℚ × ℚ
  | 0 => (17 / 25, 9 / 5)
  | m + 1 => ubStep48 (m + 5) (ubRun48 m)

private lemma ubRun48_bridge_ok :
    (∀ m : Fin 4,
      0 ≤ (ubRun48 m.1).1 ∧ (ubRun48 m.1).1 ≤ 9 / 10 ∧
      0 ≤ (ubRun48 m.1).2 ∧
      (19 / 25 : ℚ) * (ubRun48 m.1).1 +
        (1 / (((m.1 + 5 : ℕ) : ℚ) + 2)) * (ubRun48 m.1).2 ≤ 9 / 10) ∧
    (0 ≤ (ubRun48 4).1 ∧ (ubRun48 4).1 ≤ 8 / 9 ∧
      0 ≤ (ubRun48 4).2 ∧ (ubRun48 4).2 ≤ 29 / 8 - 16 / 11) := by
  decide +kernel

private lemma idLocOracle_c_eq (k : ℕ) :
    eagvC 1 benchmarkDelta (k + 1) = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) := by
  induction k with
  | zero => rw [eagvC_succ, eagvC_zero, benchmarkDelta_def]; norm_num
  | succ k ih =>
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    rw [eagvC_succ, ih, benchmarkDelta_def]
    push_cast
    field_simp
    ring

private lemma idLocOracle_tail_bound (m : ℕ) :
    let x : ℝ := 16 / ((m : ℝ) + 18)
    let zb : ℝ := 29 / 8 - 16 / ((m : ℝ) + 11)
    let β : ℝ := 1 / ((m : ℝ) + 11)
    let xn : ℝ := (511 / 625 - (19 / 25) * β) * x + (19 / 25) * β * zb
    let δ : ℝ := 1 / (((m : ℝ) + 10) * ((m : ℝ) + 12))
    let cn : ℝ := ((m : ℝ) + 12) / (2 * ((m : ℝ) + 11))
    let γ : ℝ := ((m : ℝ) + 11) / (cn * (724 / 361) * (1 + 1 / δ))
    xn ≤ 16 / ((m : ℝ) + 19) ∧
      zb + γ * xn ≤ 29 / 8 - 16 / ((m : ℝ) + 12) ∧
      (19 / 25 : ℝ) * x + β * zb ≤ 9 / 10 := by
  intro x zb β xn δ cn γ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h10 : (0 : ℝ) < (m : ℝ) + 10 := by positivity
  have h11 : (0 : ℝ) < (m : ℝ) + 11 := by positivity
  have h12 : (0 : ℝ) < (m : ℝ) + 12 := by positivity
  have h18 : (0 : ℝ) < (m : ℝ) + 18 := by positivity
  have h19 : (0 : ℝ) < (m : ℝ) + 19 := by positivity
  have hdx :
      16 / ((m : ℝ) + 19) - xn =
        (817 * (m : ℝ) ^ 3 - 21328 * (m : ℝ) ^ 2 - 138787 * (m : ℝ) + 5546258) /
          (5000 * ((m : ℝ) + 11) ^ 2 * ((m : ℝ) + 18) * ((m : ℝ) + 19)) := by
    dsimp only [xn, x, zb, β]
    field_simp
    ring
  have hxn_le : xn ≤ 16 / ((m : ℝ) + 19) := by
    rw [← sub_nonneg, hdx]
    refine div_nonneg ?_ (by positivity)
    rcases le_or_gt m 20 with hm20 | hm20
    · interval_cases m <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 21 := ⟨m - 21, by omega⟩
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
  have hdzb :
      (29 / 8 - 16 / ((m : ℝ) + 12)) - (zb + γ * (16 / ((m : ℝ) + 19))) =
        (8 * (m : ℝ) + 23256) /
          (181 * ((m : ℝ) + 11) * ((m : ℝ) + 12) * ((m : ℝ) + 19)) := by
    dsimp only [zb, γ, cn, δ]
    have hδ_ne : δ ≠ 0 := by dsimp only [δ]; positivity
    have h1δ_ne : 1 + 1 / δ ≠ 0 := by positivity
    field_simp
    ring
  have hγ_nonneg : 0 ≤ γ := by dsimp only [γ, cn, δ]; positivity
  have hzb_le : zb + γ * xn ≤ 29 / 8 - 16 / ((m : ℝ) + 12) := by
    have h1 : zb + γ * xn ≤ zb + γ * (16 / ((m : ℝ) + 19)) := by nlinarith
    have h2 : zb + γ * (16 / ((m : ℝ) + 19)) ≤ 29 / 8 - 16 / ((m : ℝ) + 12) := by
      rw [← sub_nonneg, hdzb]
      positivity
    exact h1.trans h2
  have hdxh :
      (9 / 10 : ℝ) - ((19 / 25 : ℝ) * x + β * zb) =
        (180 * (m : ℝ) ^ 3 + 4043 * (m : ℝ) ^ 2 + 21731 * (m : ℝ) + 11818) /
          (200 * ((m : ℝ) + 11) ^ 2 * ((m : ℝ) + 18)) := by
    dsimp only [x, zb, β]
    field_simp
    ring
  have hxh_le : (19 / 25 : ℝ) * x + β * zb ≤ 9 / 10 := by
    rw [← sub_nonneg, hdxh]
    positivity
  exact ⟨hxn_le, hzb_le, hxh_le⟩

private lemma idLocOracle_eta :
    (1 / 3 : ℝ) ∈ Set.Ioo 0 (eagvEta idLocOracle.R idLocOracle.K_G_bar) := by
  have hR : idLocOracle.R = 29 / 19 := rfl
  rw [hR, idLocOracle_K_G_bar, eagvEta_def]
  refine ⟨by norm_num, lt_min ?_ ?_⟩ <;>
    · rw [lt_div_iff₀ (by positivity)]; refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma idLocOracle_alpha_mem_Icc (k : ℕ) (hk5 : 5 ≤ k) :
    (6 / 25 : ℝ) ≤ eagvAlpha idLocOracle.R (1 / 3) k ∧
      eagvAlpha idLocOracle.R (1 / 3) k ≤ 28 / 100 := by
  have hR : idLocOracle.R = 29 / 19 := rfl
  have hα₀_wide : (1 / 3 : ℝ) ∈ Set.Ioo 0 (3 / (4 * idLocOracle.R)) :=
    ⟨idLocOracle_eta.1, lt_of_lt_of_le idLocOracle_eta.2
      (eagvEta_le_three_div_four_mul idLocOracle.hR_pos idLocOracle.one_le_K_G_bar)⟩
  refine ⟨?_, ?_⟩
  · have h1 := (normal_alpha_lemma idLocOracle.hR_pos hα₀_wide).2.1
    have h2 := (eagvAlpha_mem_Icc idLocOracle.hR_pos hα₀_wide k).1
    have h3 : (6 / 25 : ℝ) ≤
        (1 - 3 / 4 * (((1 / 3 : ℝ) * idLocOracle.R) ^ 2 /
          (1 - ((1 / 3 : ℝ) * idLocOracle.R) ^ 2))) * (1 / 3) := by
      rw [hR]; norm_num
    exact h3.trans (h1.trans h2)
  · have hanti : Antitone (eagvAlpha idLocOracle.R (1 / 3)) :=
      (normal_alpha_lemma idLocOracle.hR_pos hα₀_wide).1.antitone
    have hk_le_5 : eagvAlpha idLocOracle.R (1 / 3) k ≤ eagvAlpha idLocOracle.R (1 / 3) 5 :=
      hanti hk5
    have h5_eq : eagvAlpha idLocOracle.R (1 / 3) 5 = ((ratRun48 true 5).2.2.1 : ℝ) := by
      rw [hR]
      dsimp only [ratRun48, ratStep48]
      rw [eagvAlpha_succ, eagvAlpha_succ, eagvAlpha_succ, eagvAlpha_succ, eagvAlpha_succ,
        eagvAlpha_zero]
      norm_num [benchmarkDelta_def]
    have hq5 : (ratRun48 true 5).2.2.1 ≤ 28 / 100 := (ratRun48_prefix_ok.2 true).2.2.2.2.1
    have h5_le : ((ratRun48 true 5).2.2.1 : ℝ) ≤ ((28 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hq5
    exact hk_le_5.trans (h5_eq ▸ h5_le.trans (by norm_num))

private lemma idLocOracle_traj_step {Ω : Type*} (_ : ℕ → Ω → Fin 2 × Fin 2 × Fin 2)
    (_ : Ω) (k : ℕ) (x xb : ℝ) (hx0 : 0 ≤ x) (hx9 : x ≤ 9 / 10)
    (i₁ : Fin 2) (xh : ℝ)
    (hxh_eq : xh = (1 - stdBeta (k + 1) - eagvAlpha idLocOracle.R (1 / 3) (k + 1)) * x +
      stdBeta (k + 1) * xb)
    (hxh0 : 0 ≤ xh) (hxh9 : xh ≤ 9 / 10)
    (hxn0 : 0 ≤ (1 - stdBeta (k + 1)) * x + stdBeta (k + 1) * xb -
      eagvAlpha idLocOracle.R (1 / 3) (k + 1) * xh)
    (hxn9 : (1 - stdBeta (k + 1)) * x + stdBeta (k + 1) * xb -
      eagvAlpha idLocOracle.R (1 / 3) (k + 1) * xh ≤ 9 / 10) :
    let α := eagvAlpha idLocOracle.R (1 / 3)
    let γ := stochEagvGamma idLocOracle.K_G_bar (eagvB stdBeta) (eagvC 1 benchmarkDelta)
      benchmarkDelta
    let xn : ℝ := (1 - stdBeta (k + 1)) * x + stdBeta (k + 1) * xb - α (k + 1) * xh
    let xbn : ℝ := xb + γ (k + 1) * xn
    stochEagvHalf idLocOracle.comp (α (k + 1)) (stdBeta (k + 1))
        (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![xb, 0]) i₁ = WithLp.toLp 2 ![xh, 0] ∧
      ∀ i₂ i₃ : Fin 2,
        stochEagvNext idLocOracle.comp (α (k + 1)) (stdBeta (k + 1))
          (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![xb, 0]) i₁ i₂ = WithLp.toLp 2 ![xn, 0] ∧
        stochEagvAnchorNext idLocOracle.comp (γ (k + 1))
          (WithLp.toLp 2 ![xb, 0]) (WithLp.toLp 2 ![xn, 0]) i₃ = WithLp.toLp 2 ![xbn, 0] := by
  intro α γ xn xbn
  have hpx : idPert (WithLp.toLp 2 ![x, 0]) = 0 :=
    idPert_zero (by rw [idLocOracle_norm_axis hx0]; exact hx9)
  have hcomp_x : idLocOracle.comp i₁ (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![x, 0] := by
    dsimp only [idLocOracle]; split_ifs <;> simp [hpx]
  have hhalf_eq :
      stochEagvHalf idLocOracle.comp (α (k + 1)) (stdBeta (k + 1))
          (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![xb, 0]) i₁ =
        WithLp.toLp 2 ![xh, 0] := by
    rw [stochEagvHalf_def, hcomp_x]
    ext j; fin_cases j
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x + stdBeta (k + 1) * (xb - x) - α (k + 1) * x = xh
      rw [hxh_eq]; dsimp only [α]; ring
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (0 : ℝ) + stdBeta (k + 1) * (0 - 0) - α (k + 1) * 0 = 0
      ring
  refine ⟨hhalf_eq, fun i₂ i₃ ↦ ?_⟩
  have hpxh : idPert (WithLp.toLp 2 ![xh, 0]) = 0 :=
    idPert_zero (by rw [idLocOracle_norm_axis hxh0]; exact hxh9)
  have hcomp_xh : idLocOracle.comp i₂ (WithLp.toLp 2 ![xh, 0]) = WithLp.toLp 2 ![xh, 0] := by
    dsimp only [idLocOracle]; split_ifs <;> simp [hpxh]
  have hnext_eq :
      stochEagvNext idLocOracle.comp (α (k + 1)) (stdBeta (k + 1))
          (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![xb, 0]) i₁ i₂ =
        WithLp.toLp 2 ![xn, 0] := by
    rw [stochEagvNext_def, hhalf_eq, hcomp_xh]
    ext j; fin_cases j
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x + stdBeta (k + 1) * (xb - x) - α (k + 1) * xh = xn
      dsimp only [xn, α]; ring
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (0 : ℝ) + stdBeta (k + 1) * (0 - 0) - α (k + 1) * 0 = 0
      ring
  have hpxn : idPert (WithLp.toLp 2 ![xn, 0]) = 0 :=
    idPert_zero (by rw [idLocOracle_norm_axis hxn0]; exact hxn9)
  have hcomp_xn : idLocOracle.comp i₃ (WithLp.toLp 2 ![xn, 0]) = WithLp.toLp 2 ![xn, 0] := by
    dsimp only [idLocOracle]; split_ifs <;> simp [hpxn]
  have hanc_eq :
      stochEagvAnchorNext idLocOracle.comp (γ (k + 1))
          (WithLp.toLp 2 ![xb, 0]) (WithLp.toLp 2 ![xn, 0]) i₃ =
        WithLp.toLp 2 ![xbn, 0] := by
    rw [stochEagvAnchorNext_def, hcomp_xn]
    ext j; fin_cases j
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change xb + γ (k + 1) * xn = xbn
      dsimp only [xbn, γ]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (0 : ℝ) + γ (k + 1) * 0 = 0
      ring
  exact ⟨hnext_eq, hanc_eq⟩

private lemma idLocOracle_prefix {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2)
    (ω : Ω) (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α := eagvAlpha idLocOracle.R (1 / 3)
    let c := eagvC 1 benchmarkDelta
    let b : Bool := decide ((idx 0 ω).1 = 0)
    let st := ratRun48 b k
    stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω =
      (WithLp.toLp 2 ![(st.1 : ℝ), 0], WithLp.toLp 2 ![(st.2.1 : ℝ), 0]) ∧
    α k = (st.2.2.1 : ℝ) ∧ c k = (st.2.2.2 : ℝ) := by
  intro z₀ α c
  have hR : idLocOracle.R = 29 / 19 := rfl
  have hK : idLocOracle.K_G_bar = 724 / 361 := idLocOracle_K_G_bar
  have hz₀_norm : ‖z₀‖ = 1 := idLocOracle_norm_axis zero_le_one
  have hpert0 : idPert z₀ = WithLp.toLp 2 ![(1 / 190 : ℝ), 0] := by
    rw [idPert, hz₀_norm, max_eq_right (by norm_num)]; norm_num
  let γ := stochEagvGamma idLocOracle.K_G_bar (eagvB stdBeta) c benchmarkDelta
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with hk1_eq | hk1_lt
    · obtain rfl : k = 0 := by omega
      intro b st
      have hcomp0 : idLocOracle.comp (idx 0 ω).1 z₀ =
          WithLp.toLp 2 ![((if b then (1 + 1 / 190 : ℚ) else (1 - 1 / 190 : ℚ)) : ℝ), 0] := by
        by_cases h0 : (idx 0 ω).1 = 0
        · have hb : b = true := by simp [b, h0]
          rw [hb]; dsimp only [idLocOracle]; simp only [h0, ↓reduceIte, hpert0]
          ext j; fin_cases j <;> simp [z₀]
        · have hb : b = false := by simp [b, h0]
          rw [hb]; dsimp only [idLocOracle]; simp only [h0, ↓reduceIte, hpert0]
          ext j; fin_cases j <;> simp [z₀]
      set x0h : ℚ := if b then 1 - (1 / 3) * (1 + 1 / 190) else 1 - (1 / 3) * (1 - 1 / 190)
      have hx0h_bounds : 0 ≤ (x0h : ℝ) ∧ (x0h : ℝ) ≤ 9 / 10 := by
        rcases Bool.eq_false_or_eq_true b with hb | hb <;>
          simp only [x0h, hb, ↓reduceIte, Bool.false_eq_true] <;> norm_num
      have hhalf0 :
          stochEagvHalf idLocOracle.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1 =
            WithLp.toLp 2 ![(x0h : ℝ), 0] := by
        dsimp only [α]
        rw [stochEagvHalf_def, idLocOracle_stdBeta_zero, eagvAlpha_zero, hcomp0]
        ext j; fin_cases j <;> simp only [z₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        · rcases Bool.eq_false_or_eq_true b with hb | hb <;>
            simp only [x0h, hb, ↓reduceIte, Bool.false_eq_true] <;> norm_num
        · simp
      have hcomp_xh0 :
          idLocOracle.comp (idx 0 ω).2.1
              (stochEagvHalf idLocOracle.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1) =
            WithLp.toLp 2 ![(x0h : ℝ), 0] := by
        rw [hhalf0]
        have hp : idPert (WithLp.toLp 2 ![(x0h : ℝ), 0]) = 0 :=
          idPert_zero (by rw [idLocOracle_norm_axis hx0h_bounds.1]; exact hx0h_bounds.2)
        dsimp only [idLocOracle]; split_ifs <;> simp [hp]
      set x1 : ℚ := 1 - (1 / 3) * x0h
      have hx1_bounds : 0 ≤ (x1 : ℝ) ∧ (x1 : ℝ) ≤ 9 / 10 := by
        rcases Bool.eq_false_or_eq_true b with hb | hb <;>
          simp only [x1, x0h, hb, ↓reduceIte, Bool.false_eq_true] <;> norm_num
      have hnext0 :
          stochEagvNext idLocOracle.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1 (idx 0 ω).2.1 =
            WithLp.toLp 2 ![(x1 : ℝ), 0] := by
        dsimp only [α]
        rw [stochEagvNext_def, hcomp_xh0, idLocOracle_stdBeta_zero, eagvAlpha_zero]
        ext j; fin_cases j <;> simp only [z₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        · rcases Bool.eq_false_or_eq_true b with hb | hb <;>
            simp only [x1, x0h, hb, ↓reduceIte, Bool.false_eq_true] <;> norm_num
        · simp
      have hcomp_x1 :
          idLocOracle.comp (idx 0 ω).2.2
              (stochEagvNext idLocOracle.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1 (idx 0 ω).2.1) =
            WithLp.toLp 2 ![(x1 : ℝ), 0] := by
        rw [hnext0]
        have hp : idPert (WithLp.toLp 2 ![(x1 : ℝ), 0]) = 0 :=
          idPert_zero (by rw [idLocOracle_norm_axis hx1_bounds.1]; exact hx1_bounds.2)
        dsimp only [idLocOracle]; split_ifs <;> simp [hp]
      have hc1_eq : c 1 = ((3 / 4 : ℚ) : ℝ) := by
        dsimp only [c]
        rw [eagvC_succ, eagvC_zero, benchmarkDelta_def]; norm_num
      have hγ0_eq :
          γ 0 = (((2 : ℚ) / ((3 / 4 : ℚ) * (724 / 361) * 4) : ℚ) : ℝ) := by
        dsimp only [γ]
        rw [stochEagvGamma_def, eagvB_stdBeta, hc1_eq, hK, benchmarkDelta_def]
        push_cast; norm_num
      have hanc0 :
          stochEagvAnchorNext idLocOracle.comp (γ 0) z₀
              (stochEagvNext idLocOracle.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1 (idx 0 ω).2.1)
              (idx 0 ω).2.2 =
            WithLp.toLp 2 ![((ratRun48 b 1).2.1 : ℝ), 0] := by
        rw [stochEagvAnchorNext_def, hcomp_x1, hγ0_eq]
        ext j; fin_cases j <;> simp only [z₀, ratRun48, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        · rcases Bool.eq_false_or_eq_true b with hb | hb <;>
            simp only [x1, x0h, hb, ↓reduceIte, Bool.false_eq_true] <;> norm_num
        · simp
      have hα1_eq : α 1 = ((ratRun48 b 1).2.2.1 : ℝ) := by
        dsimp only [α, ratRun48]
        rw [hR, eagvAlpha_succ, eagvAlpha_zero]
        norm_num
      rw [stochEagvTrajectory_def, stochEagvIter_succ, stochEagvIter_zero]
      have hnext0' :
          stochEagvNext idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0) (stdBeta 0) z₀ z₀
              (idx 0 ω).1 (idx 0 ω).2.1 =
            WithLp.toLp 2 ![((ratRun48 b 1).1 : ℝ), 0] := by
        dsimp only [ratRun48, x1, x0h] at hnext0 ⊢
        exact hnext0
      have hc1' : eagvC 1 benchmarkDelta 1 = ((ratRun48 b 1).2.2.2 : ℝ) := by
        dsimp only [ratRun48]
        exact hc1_eq
      exact ⟨Prod.ext hnext0' hanc0, hα1_eq, hc1'⟩
    · have hk_ge : 1 ≤ k := by omega
      have hk_le : k ≤ 5 := by omega
      obtain ⟨htraj_k, hα_k, hc_k⟩ := ih hk_ge hk_le
      intro b st
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm5 : m < 5 := by omega
      have hok := ratRun48_prefix_ok.1 b ⟨m, hm5⟩
      have hm1_5 : m + 1 < 5 := by omega
      have hok_succ := ratRun48_prefix_ok.1 b ⟨m + 1, hm1_5⟩
      have hq_x0 : (0 : ℚ) ≤ (ratRun48 b (m + 1)).1 := hok.1
      have hq_x9 : (ratRun48 b (m + 1)).1 ≤ 9 / 10 := hok.2.1
      have hq_xh0 : (0 : ℚ) ≤ ratHalf48 b (m + 1) := hok.2.2.1
      have hq_xh9 : ratHalf48 b (m + 1) ≤ 9 / 10 := hok.2.2.2
      have hx_bounds :
          0 ≤ ((ratRun48 b (m + 1)).1 : ℝ) ∧ ((ratRun48 b (m + 1)).1 : ℝ) ≤ 9 / 10 := by
        have hr0 : ((0 : ℚ) : ℝ) ≤ ((ratRun48 b (m + 1)).1 : ℝ) := Rat.cast_le.mpr hq_x0
        have hr9 : ((ratRun48 b (m + 1)).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_x9
        exact ⟨hr0.trans_eq' (by norm_num), hr9.trans (by norm_num)⟩
      have hxh_eq :
          (ratHalf48 b (m + 1) : ℝ) =
            (1 - stdBeta (m + 1) - α (m + 1)) * ((ratRun48 b (m + 1)).1 : ℝ) +
              stdBeta (m + 1) * ((ratRun48 b (m + 1)).2.1 : ℝ) := by
        dsimp only [ratHalf48]; rw [stdBeta_def, hα_k]; push_cast; ring
      have hxh_bounds : 0 ≤ (ratHalf48 b (m + 1) : ℝ) ∧ (ratHalf48 b (m + 1) : ℝ) ≤ 9 / 10 := by
        have hr0 : ((0 : ℚ) : ℝ) ≤ (ratHalf48 b (m + 1) : ℝ) := Rat.cast_le.mpr hq_xh0
        have hr9 : (ratHalf48 b (m + 1) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_xh9
        exact ⟨hr0.trans_eq' (by norm_num), hr9.trans (by norm_num)⟩
      have hxn_eq :
          ((ratRun48 b (m + 2)).1 : ℝ) =
            (1 - stdBeta (m + 1)) * ((ratRun48 b (m + 1)).1 : ℝ) +
              stdBeta (m + 1) * ((ratRun48 b (m + 1)).2.1 : ℝ) -
              α (m + 1) * (ratHalf48 b (m + 1) : ℝ) := by
        dsimp only [ratRun48, ratStep48, ratHalf48]; rw [stdBeta_def, hα_k]; push_cast; ring
      have hxn_bounds :
          0 ≤ ((ratRun48 b (m + 2)).1 : ℝ) ∧ ((ratRun48 b (m + 2)).1 : ℝ) ≤ 9 / 10 := by
        have hq_xn0 : (0 : ℚ) ≤ (ratRun48 b (m + 2)).1 := hok_succ.1
        have hq_xn9 : (ratRun48 b (m + 2)).1 ≤ 9 / 10 := hok_succ.2.1
        have hr0 : ((0 : ℚ) : ℝ) ≤ ((ratRun48 b (m + 2)).1 : ℝ) := Rat.cast_le.mpr hq_xn0
        have hr9 : ((ratRun48 b (m + 2)).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_xn9
        exact ⟨hr0.trans_eq' (by norm_num), hr9.trans (by norm_num)⟩
      have hc_succ : c (m + 2) = ((ratRun48 b (m + 2)).2.2.2 : ℝ) := by
        dsimp only [ratRun48, ratStep48, c]
        have hc_k' : eagvC 1 benchmarkDelta (m + 1) = ((ratRun48 b (m + 1)).2.2.2 : ℝ) := hc_k
        rw [eagvC_succ, hc_k', benchmarkDelta_def]; push_cast; ring
      have hγ_eq :
          γ (m + 1) =
            (((((m + 1 : ℕ) : ℚ) + 2) /
              ((ratRun48 b (m + 2)).2.2.2 * (724 / 361) *
                (1 + 1 / (1 / ((((m + 1 : ℕ) : ℚ) + 1) * (((m + 1 : ℕ) : ℚ) + 3))))) : ℚ) : ℝ) := by
        dsimp only [γ]
        rw [stochEagvGamma_def, eagvB_stdBeta, hc_succ, hK, benchmarkDelta_def]
        push_cast; ring
      have hxbn_eq :
          ((ratRun48 b (m + 2)).2.1 : ℝ) =
            ((ratRun48 b (m + 1)).2.1 : ℝ) + γ (m + 1) * ((ratRun48 b (m + 2)).1 : ℝ) := by
        rw [hγ_eq]; dsimp only [ratRun48, ratStep48]; push_cast; ring
      have hα_succ : α (m + 2) = ((ratRun48 b (m + 2)).2.2.1 : ℝ) := by
        dsimp only [ratRun48, ratStep48, α]
        have hα_k' : eagvAlpha idLocOracle.R (1 / 3) (m + 1) =
            ((ratRun48 b (m + 1)).2.2.1 : ℝ) := hα_k
        rw [eagvAlpha_succ, hα_k', hR]; push_cast; ring
      obtain ⟨_, hnext_ok⟩ := idLocOracle_traj_step idx ω m ((ratRun48 b (m + 1)).1 : ℝ)
        ((ratRun48 b (m + 1)).2.1 : ℝ) hx_bounds.1 hx_bounds.2 (idx (m + 1) ω).1
        (ratHalf48 b (m + 1) : ℝ) hxh_eq hxh_bounds.1 hxh_bounds.2
        (by rw [← hxn_eq]; exact hxn_bounds.1) (by rw [← hxn_eq]; exact hxn_bounds.2)
      obtain ⟨hnext_k, hanc_k⟩ := hnext_ok (idx (m + 1) ω).2.1 (idx (m + 1) ω).2.2
      rw [← hxn_eq] at hnext_k hanc_k
      rw [← hxbn_eq] at hanc_k
      rw [stochEagvTrajectory_def, stochEagvIter_succ]
      rw [stochEagvTrajectory_def] at htraj_k
      dsimp only
      rw [htraj_k]
      dsimp only [b, st] at hnext_k hanc_k hα_succ hc_succ ⊢
      rw [hnext_k, hanc_k]
      exact ⟨rfl, hα_succ, hc_succ⟩

private lemma idLocOracle_ge5 {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2)
    (ω : Ω) (n : ℕ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ x xb : ℝ,
      stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (n + 5) ω =
        (WithLp.toLp 2 ![x, 0], WithLp.toLp 2 ![xb, 0]) ∧
      0 ≤ x ∧ 0 ≤ xb ∧
      (n ≤ 4 → x ≤ ((ubRun48 n).1 : ℝ) ∧ xb ≤ ((ubRun48 n).2 : ℝ)) ∧
      (4 ≤ n → x ≤ 16 / (((n - 4 : ℕ) : ℝ) + 18) ∧
        xb ≤ 29 / 8 - 16 / (((n - 4 : ℕ) : ℝ) + 11)) := by
  intro z₀
  let α := eagvAlpha idLocOracle.R (1 / 3)
  let c := eagvC 1 benchmarkDelta
  let γ := stochEagvGamma idLocOracle.K_G_bar (eagvB stdBeta) c benchmarkDelta
  induction n with
  | zero =>
    obtain ⟨ht5, _, _⟩ := idLocOracle_prefix idx ω 5 (by norm_num) le_rfl
    set b : Bool := decide ((idx 0 ω).1 = 0)
    have hok5 := ratRun48_prefix_ok.2 b
    have hq1 : (ratRun48 b 5).1 ≤ (ubRun48 0).1 := by
      have h1 : (ratRun48 b 5).1 ≤ 17 / 25 := hok5.2.1
      have h2 : (17 / 25 : ℚ) = (ubRun48 0).1 := rfl
      exact h1.trans_eq h2
    have hq2 : (ratRun48 b 5).2.1 ≤ (ubRun48 0).2 := by
      have h1 : (ratRun48 b 5).2.1 ≤ 9 / 5 := hok5.2.2.2.1
      have h2 : (9 / 5 : ℚ) = (ubRun48 0).2 := rfl
      exact h1.trans_eq h2
    have hx0 : ((0 : ℚ) : ℝ) ≤ ((ratRun48 b 5).1 : ℝ) := Rat.cast_le.mpr hok5.1
    have hxb0 : ((0 : ℚ) : ℝ) ≤ ((ratRun48 b 5).2.1 : ℝ) := Rat.cast_le.mpr hok5.2.2.1
    refine ⟨((ratRun48 b 5).1 : ℝ), ((ratRun48 b 5).2.1 : ℝ), ht5,
      hx0.trans_eq' (by norm_num), hxb0.trans_eq' (by norm_num),
      fun _ ↦ ⟨Rat.cast_le.mpr hq1, Rat.cast_le.mpr hq2⟩,
      fun h ↦ absurd h (by norm_num)⟩
  | succ n ih =>
    obtain ⟨x, xb, htraj_n, hx0, hxb0, hle4, hge4⟩ := ih
    set k : ℕ := n + 5
    obtain ⟨hα_low, _⟩ := idLocOracle_alpha_mem_Icc k (by omega)
    have hβ_pos : 0 < stdBeta k := (stdBeta_mem_Ioo k).1
    have hβ_le : stdBeta k ≤ 1 / 7 := by
      rw [stdBeta_def, one_div, one_div]; gcongr; norm_cast; omega
    have h1βα_nonneg : 0 ≤ 1 - stdBeta k - α k := by linarith
    set xh : ℝ := (1 - stdBeta k - α k) * x + stdBeta k * xb
    have hxh0 : 0 ≤ xh := by dsimp only [xh]; positivity
    have hxh_le_ub : xh ≤ (19 / 25 : ℝ) * x + stdBeta k * xb := by
      dsimp only [xh]; nlinarith
    have hγ_eq :
        γ k = ((k : ℝ) + 2) / ((((k : ℝ) + 3) / (2 * ((k : ℝ) + 2))) * (724 / 361) *
          (1 + 1 / (1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))))) := by
      dsimp only [γ, c]
      rw [stochEagvGamma_def, eagvB_stdBeta, idLocOracle_c_eq k, idLocOracle_K_G_bar,
        benchmarkDelta_def]
      push_cast; ring
    have hγ_nonneg : 0 ≤ γ k := by rw [hγ_eq]; positivity
    set xn : ℝ := (1 - stdBeta k) * x + stdBeta k * xb - α k * xh
    have hxn_eq : xn = ((1 - stdBeta k) * (1 - α k) + α k ^ 2) * x +
        stdBeta k * (1 - α k) * xb := by dsimp only [xn, xh]; ring
    have hxn0 : 0 ≤ xn := by rw [hxn_eq]; nlinarith
    have hcoeff_le : (1 - stdBeta k) * (1 - α k) + α k ^ 2 ≤
        511 / 625 - (19 / 25 : ℝ) * stdBeta k := by
      have h1 : (1 - stdBeta k) * (1 - α k) + α k ^ 2 -
          (511 / 625 - (19 / 25 : ℝ) * stdBeta k) =
          -(α k - 6 / 25) * (19 / 25 - stdBeta k - α k) := by ring
      have h2 : 0 ≤ α k - 6 / 25 := sub_nonneg.mpr hα_low
      have h3 : 0 ≤ 19 / 25 - stdBeta k - α k := by linarith
      nlinarith
    have hxn_le_ub :
        xn ≤ (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * x +
          (19 / 25 : ℝ) * stdBeta k * xb := by
      rw [hxn_eq]
      have h1 : ((1 - stdBeta k) * (1 - α k) + α k ^ 2) * x ≤
          (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * x :=
        mul_le_mul_of_nonneg_right hcoeff_le hx0
      have h2 : stdBeta k * (1 - α k) * xb ≤ (19 / 25 : ℝ) * stdBeta k * xb := by
        have h3 : stdBeta k * (1 - α k) ≤ (19 / 25 : ℝ) * stdBeta k := by nlinarith
        exact mul_le_mul_of_nonneg_right h3 hxb0
      linarith
    set xbn : ℝ := xb + γ k * xn
    have hxbn0 : 0 ≤ xbn := by dsimp only [xbn]; positivity
    have hstep_traj :
        ∀ (hx9 : x ≤ 9 / 10) (hxh9 : xh ≤ 9 / 10) (hxn9 : xn ≤ 9 / 10),
          stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (n + 1 + 5) ω =
            (WithLp.toLp 2 ![xn, 0], WithLp.toLp 2 ![xbn, 0]) := by
      intro hx9 hxh9 hxn9
      obtain ⟨p, hp⟩ : ∃ p, k = p + 1 := ⟨n + 4, by omega⟩
      have hxh_eq' : xh = (1 - stdBeta (p + 1) - eagvAlpha idLocOracle.R (1 / 3) (p + 1)) * x +
          stdBeta (p + 1) * xb := by rw [← hp]
      have hxn0' : 0 ≤ (1 - stdBeta (p + 1)) * x + stdBeta (p + 1) * xb -
          eagvAlpha idLocOracle.R (1 / 3) (p + 1) * xh := by rw [← hp]; exact hxn0
      have hxn9' : (1 - stdBeta (p + 1)) * x + stdBeta (p + 1) * xb -
          eagvAlpha idLocOracle.R (1 / 3) (p + 1) * xh ≤ 9 / 10 := by rw [← hp]; exact hxn9
      obtain ⟨_, hnext_ok⟩ := idLocOracle_traj_step idx ω p x xb hx0 hx9
        (idx (p + 1) ω).1 xh hxh_eq' hxh0 hxh9 hxn0' hxn9'
      obtain ⟨hnext_eq, hanc_eq⟩ := hnext_ok (idx (p + 1) ω).2.1 (idx (p + 1) ω).2.2
      have hnext_k :
          stochEagvNext idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) k) (stdBeta k)
            (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![xb, 0]) (idx k ω).1 (idx k ω).2.1 =
          WithLp.toLp 2 ![xn, 0] := by simpa only [← hp] using hnext_eq
      have hanc_k :
          stochEagvAnchorNext idLocOracle.comp (γ k) (WithLp.toLp 2 ![xb, 0])
            (WithLp.toLp 2 ![xn, 0]) (idx k ω).2.2 =
          WithLp.toLp 2 ![xbn, 0] := by simpa only [← hp] using hanc_eq
      have hk1_eq : k + 1 = n + 1 + 5 := by omega
      rw [← hk1_eq, stochEagvTrajectory_def, stochEagvIter_succ]
      rw [stochEagvTrajectory_def] at htraj_n
      dsimp only
      rw [htraj_n]
      dsimp only [γ, c] at hanc_k
      rw [hnext_k, hanc_k]
    rcases le_or_gt (n + 1) 4 with hn4 | hn4
    · have hn_lt : n < 4 := by omega
      obtain ⟨hx_ub, hxb_ub⟩ := hle4 hn_lt.le
      have hq_xn9 : (ubRun48 n).1 ≤ 9 / 10 := (ubRun48_bridge_ok.1 ⟨n, hn_lt⟩).2.1
      have hr_xn9 : ((ubRun48 n).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_xn9
      have hx9 : x ≤ 9 / 10 := hx_ub.trans (hr_xn9.trans (by norm_num))
      have hxh9 : xh ≤ 9 / 10 := by
        have hq_xh :
            (19 / 25 : ℚ) * (ubRun48 n).1 +
              (1 / (((n + 5 : ℕ) : ℚ) + 2)) * (ubRun48 n).2 ≤ 9 / 10 :=
          (ubRun48_bridge_ok.1 ⟨n, hn_lt⟩).2.2.2
        have h1 : (19 / 25 : ℝ) * x + stdBeta k * xb ≤
            (19 / 25 : ℝ) * ((ubRun48 n).1 : ℝ) +
              (1 / ((n : ℝ) + 5 + 2)) * ((ubRun48 n).2 : ℝ) := by
          rw [stdBeta_def]; dsimp only [k]; push_cast
          have hβ_pos' : (0 : ℝ) ≤ 1 / ((n : ℝ) + 5 + 2) := by positivity
          have h19 : (19 / 25 : ℝ) * x ≤ (19 / 25 : ℝ) * ((ubRun48 n).1 : ℝ) := by linarith
          have h20 : (1 / ((n : ℝ) + 5 + 2)) * xb ≤
              (1 / ((n : ℝ) + 5 + 2)) * ((ubRun48 n).2 : ℝ) :=
            mul_le_mul_of_nonneg_left hxb_ub hβ_pos'
          linarith
        have hr_xh :
            (((19 / 25 : ℚ) * (ubRun48 n).1 +
              (1 / (((n + 5 : ℕ) : ℚ) + 2)) * (ubRun48 n).2 : ℚ) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) :=
          Rat.cast_le.mpr hq_xh
        push_cast at hr_xh
        exact hxh_le_ub.trans (h1.trans hr_xh)
      have hxn_le_next : xn ≤ ((ubRun48 (n + 1)).1 : ℝ) := by
        have hstep_eq :
            ((ubRun48 (n + 1)).1 : ℝ) =
              (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * ((ubRun48 n).1 : ℝ) +
                (19 / 25 : ℝ) * stdBeta k * ((ubRun48 n).2 : ℝ) := by
          dsimp only [ubRun48, ubStep48, k]; rw [stdBeta_def]; push_cast; ring
        have h511 : 0 ≤ 511 / 625 - (19 / 25 : ℝ) * stdBeta k := by linarith
        rw [hstep_eq]
        have h1 : (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * x ≤
            (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * ((ubRun48 n).1 : ℝ) :=
          mul_le_mul_of_nonneg_left hx_ub h511
        have h2 : (19 / 25 : ℝ) * stdBeta k * xb ≤
            (19 / 25 : ℝ) * stdBeta k * ((ubRun48 n).2 : ℝ) :=
          mul_le_mul_of_nonneg_left hxb_ub (by positivity)
        exact hxn_le_ub.trans (add_le_add h1 h2)
      have hxn9 : xn ≤ 9 / 10 := by
        rcases eq_or_lt_of_le hn4 with hn1_4 | hn1_lt4
        · rw [hn1_4] at hxn_le_next
          have hq41 : (ubRun48 4).1 ≤ 8 / 9 := ubRun48_bridge_ok.2.2.1
          have hr41 : ((ubRun48 4).1 : ℝ) ≤ ((8 / 9 : ℚ) : ℝ) := Rat.cast_le.mpr hq41
          exact hxn_le_next.trans (hr41.trans (by norm_num))
        · have hqn1 : (ubRun48 (n + 1)).1 ≤ 9 / 10 :=
            (ubRun48_bridge_ok.1 ⟨n + 1, hn1_lt4⟩).2.1
          have hrn1 : ((ubRun48 (n + 1)).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hqn1
          exact hxn_le_next.trans (hrn1.trans (by norm_num))
      have hxbn_le_next : xbn ≤ ((ubRun48 (n + 1)).2 : ℝ) := by
        have hstep_eq :
            ((ubRun48 (n + 1)).2 : ℝ) =
              ((ubRun48 n).2 : ℝ) + γ k * ((ubRun48 (n + 1)).1 : ℝ) := by
          rw [hγ_eq]; dsimp only [ubRun48, ubStep48, k]; push_cast; ring
        dsimp only [xbn]; rw [hstep_eq]
        exact add_le_add hxb_ub (mul_le_mul_of_nonneg_left hxn_le_next hγ_nonneg)
      refine ⟨xn, xbn, hstep_traj hx9 hxh9 hxn9, hxn0, hxbn0,
        fun _ ↦ ⟨hxn_le_next, hxbn_le_next⟩, fun hge4' ↦ ?_⟩
      have hn1_4 : n + 1 = 4 := by omega
      rw [hn1_4]
      refine ⟨?_, ?_⟩
      · have hxn4 : xn ≤ ((ubRun48 4).1 : ℝ) := hn1_4 ▸ hxn_le_next
        have hq41 : (ubRun48 4).1 ≤ 8 / 9 := ubRun48_bridge_ok.2.2.1
        have hr41 : ((ubRun48 4).1 : ℝ) ≤ ((8 / 9 : ℚ) : ℝ) := Rat.cast_le.mpr hq41
        have hsub0 : ((4 - 4 : ℕ) : ℝ) + 18 = 18 := by norm_num
        rw [hsub0]
        exact hxn4.trans (hr41.trans (by norm_num))
      · have hxbn4 : xbn ≤ ((ubRun48 4).2 : ℝ) := hn1_4 ▸ hxbn_le_next
        have hq42 : (ubRun48 4).2 ≤ 29 / 8 - 16 / 11 := ubRun48_bridge_ok.2.2.2.2
        have hr42 : ((ubRun48 4).2 : ℝ) ≤ ((29 / 8 - 16 / 11 : ℚ) : ℝ) := Rat.cast_le.mpr hq42
        have hsub0 : ((4 - 4 : ℕ) : ℝ) + 11 = 11 := by norm_num
        rw [hsub0]
        push_cast at hr42
        exact hxbn4.trans hr42
    · have hn_ge4 : 4 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨hx_ub, hxb_ub⟩ := hge4 hn_ge4
      simp only [Nat.add_sub_cancel] at hx_ub hxb_ub
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have htail := idLocOracle_tail_bound m
      dsimp only at htail
      have hk_eq_m : (k : ℝ) = (m : ℝ) + 9 := by dsimp only [k]; push_cast; ring
      have hβ_eq_m : stdBeta k = 1 / ((m : ℝ) + 11) := by
        rw [stdBeta_def, hk_eq_m]; ring
      have hx9 : x ≤ 9 / 10 := by
        have h1 : (16 : ℝ) / ((m : ℝ) + 18) ≤ 9 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hx_ub.trans h1
      have hxh9 : xh ≤ 9 / 10 := by
        have h1 : (19 / 25 : ℝ) * x + stdBeta k * xb ≤
            (19 / 25 : ℝ) * (16 / ((m : ℝ) + 18)) +
              (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11)) := by
          rw [hβ_eq_m]
          have hβp : (0 : ℝ) ≤ 1 / ((m : ℝ) + 11) := by positivity
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hxb_ub hβp)
        exact hxh_le_ub.trans (h1.trans htail.2.2)
      have hxn_le_next : xn ≤ 16 / ((m : ℝ) + 19) := by
        have h511 : 0 ≤ 511 / 625 - (19 / 25 : ℝ) * stdBeta k := by linarith
        have h1 : (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * x +
            (19 / 25 : ℝ) * stdBeta k * xb ≤
            (511 / 625 - (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11))) * (16 / ((m : ℝ) + 18)) +
              (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11)) := by
          rw [hβ_eq_m]
          rw [hβ_eq_m] at h511
          exact add_le_add (mul_le_mul_of_nonneg_left hx_ub h511)
            (mul_le_mul_of_nonneg_left hxb_ub (by positivity))
        exact hxn_le_ub.trans (h1.trans htail.1)
      have hxn9 : xn ≤ 9 / 10 := by
        have h1 : (16 : ℝ) / ((m : ℝ) + 19) ≤ 9 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hxn_le_next.trans h1
      have hxbn_le_next : xbn ≤ 29 / 8 - 16 / ((m : ℝ) + 12) := by
        have hγ_eq_m :
            γ k = ((m : ℝ) + 11) / ((((m : ℝ) + 12) / (2 * ((m : ℝ) + 11))) * (724 / 361) *
              (1 + 1 / (1 / (((m : ℝ) + 10) * ((m : ℝ) + 12))))) := by
          rw [hγ_eq, hk_eq_m]; ring_nf
        have h511 : 0 ≤ 511 / 625 - (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11)) := by
          rw [← hβ_eq_m]; linarith
        have hxn_ub_m :
            xn ≤ (511 / 625 - (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11))) * (16 / ((m : ℝ) + 18)) +
              (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11)) := by
          have h1 : (511 / 625 - (19 / 25 : ℝ) * stdBeta k) * x +
              (19 / 25 : ℝ) * stdBeta k * xb ≤
              (511 / 625 - (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11))) * (16 / ((m : ℝ) + 18)) +
                (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11)) := by
            rw [hβ_eq_m]
            exact add_le_add (mul_le_mul_of_nonneg_left hx_ub h511)
              (mul_le_mul_of_nonneg_left hxb_ub (by positivity))
          exact hxn_le_ub.trans h1
        have h1 :
            xbn ≤ (29 / 8 - 16 / ((m : ℝ) + 11)) +
              γ k * ((511 / 625 - (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11))) *
                (16 / ((m : ℝ) + 18)) +
                (19 / 25 : ℝ) * (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11))) := by
          dsimp only [xbn]
          exact add_le_add hxb_ub (mul_le_mul_of_nonneg_left hxn_ub_m hγ_nonneg)
        rw [hγ_eq_m] at h1
        exact h1.trans htail.2.1
      refine ⟨xn, xbn, hstep_traj hx9 hxh9 hxn9, hxn0, hxbn0,
        fun hle4' ↦ absurd hle4' (by omega), fun _ ↦ ?_⟩
      have hsub1 : ((m + 4 + 1 - 4 : ℕ) : ℝ) + 18 = (m : ℝ) + 19 := by
        rw [show m + 4 + 1 - 4 = m + 1 by omega]; push_cast; ring
      have hsub2 : ((m + 4 + 1 - 4 : ℕ) : ℝ) + 11 = (m : ℝ) + 12 := by
        rw [show m + 4 + 1 - 4 = m + 1 by omega]; push_cast; ring
      rw [hsub1, hsub2]
      exact ⟨hxn_le_next, hxbn_le_next⟩

private lemma idLocOracle_global {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2)
    (ω : Ω) (k : ℕ) (hk1 : 1 ≤ k) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α := eagvAlpha idLocOracle.R (1 / 3)
    ∃ x xb : ℝ,
      stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω =
        (WithLp.toLp 2 ![x, 0], WithLp.toLp 2 ![xb, 0]) ∧
      0 ≤ x ∧ x ≤ 9 / 10 ∧
      (∀ i₁ : Fin 2, ‖stochEagvHalf idLocOracle.comp (α k) (stdBeta k)
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 i₁‖ ≤
          9 / 10) := by
  intro z₀ α
  rcases le_or_gt k 5 with hk5 | hk5
  · obtain ⟨htk, hα_eq, _⟩ := idLocOracle_prefix idx ω k hk1 hk5
    set b : Bool := decide ((idx 0 ω).1 = 0)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm5 : m < 5 := by omega
    have hok := ratRun48_prefix_ok.1 b ⟨m, hm5⟩
    have hq_x0 : (0 : ℚ) ≤ (ratRun48 b (m + 1)).1 := hok.1
    have hq_x9 : (ratRun48 b (m + 1)).1 ≤ 9 / 10 := hok.2.1
    have hq_xh0 : (0 : ℚ) ≤ ratHalf48 b (m + 1) := hok.2.2.1
    have hq_xh9 : ratHalf48 b (m + 1) ≤ 9 / 10 := hok.2.2.2
    have hr0 : ((0 : ℚ) : ℝ) ≤ ((ratRun48 b (m + 1)).1 : ℝ) := Rat.cast_le.mpr hq_x0
    have hx0 : 0 ≤ ((ratRun48 b (m + 1)).1 : ℝ) := hr0.trans_eq' (by norm_num)
    have hr_x9 : ((ratRun48 b (m + 1)).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_x9
    have hx9 : ((ratRun48 b (m + 1)).1 : ℝ) ≤ 9 / 10 := hr_x9.trans (by norm_num)
    have hrh0 : ((0 : ℚ) : ℝ) ≤ (ratHalf48 b (m + 1) : ℝ) := Rat.cast_le.mpr hq_xh0
    have hxh0 : 0 ≤ (ratHalf48 b (m + 1) : ℝ) := hrh0.trans_eq' (by norm_num)
    have hr_xh9 : (ratHalf48 b (m + 1) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hq_xh9
    have hxh9 : (ratHalf48 b (m + 1) : ℝ) ≤ 9 / 10 := hr_xh9.trans (by norm_num)
    have hpx : idPert (WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0]) = 0 :=
      idPert_zero (by rw [idLocOracle_norm_axis hx0]; exact hx9)
    refine ⟨((ratRun48 b (m + 1)).1 : ℝ), ((ratRun48 b (m + 1)).2.1 : ℝ),
      htk, hx0, hx9, fun i₁ ↦ ?_⟩
    have hfst :
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (m + 1) ω).1 =
          WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0] := congrArg Prod.fst htk
    have hsnd :
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (m + 1) ω).2 =
          WithLp.toLp 2 ![((ratRun48 b (m + 1)).2.1 : ℝ), 0] := congrArg Prod.snd htk
    rw [stochEagvHalf_def, hfst, hsnd]
    have hcomp : idLocOracle.comp i₁ (WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0]) =
        WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0] := by
      dsimp only [idLocOracle]; split_ifs <;> simp [hpx]
    have hxh_eq :
        (WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
            stdBeta (m + 1) •
              (WithLp.toLp 2 ![((ratRun48 b (m + 1)).2.1 : ℝ), 0] -
                WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0]) -
            α (m + 1) • WithLp.toLp 2 ![((ratRun48 b (m + 1)).1 : ℝ), 0] =
          WithLp.toLp 2 ![(ratHalf48 b (m + 1) : ℝ), 0] := by
      dsimp only [ratHalf48]; rw [stdBeta_def]
      have hα_m : α (m + 1) = ((ratRun48 b (m + 1)).2.2.1 : ℝ) := hα_eq
      rw [hα_m]
      ext j; fin_cases j <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      · simp; ring
      · simp
    rw [hcomp, hxh_eq, idLocOracle_norm_axis hxh0]
    exact hxh9
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 5 := ⟨k - 5, by omega⟩
    obtain ⟨x, xb, htn, hx0, hxb0, hle4, hge4⟩ := idLocOracle_ge5 idx ω n
    obtain ⟨hα_low, _⟩ := idLocOracle_alpha_mem_Icc (n + 5) (by omega)
    have hβ_pos : 0 < stdBeta (n + 5) := (stdBeta_mem_Ioo (n + 5)).1
    have hβ_le : stdBeta (n + 5) ≤ 1 / 7 := by
      rw [stdBeta_def, one_div, one_div]; gcongr; norm_cast; omega
    have h1βα : 0 ≤ 1 - stdBeta (n + 5) - α (n + 5) := by linarith
    set xh : ℝ := (1 - stdBeta (n + 5) - α (n + 5)) * x + stdBeta (n + 5) * xb
    have hxh0 : 0 ≤ xh := by dsimp only [xh]; positivity
    have hx9 : x ≤ 9 / 10 := by
      rcases le_or_gt n 4 with hn4 | hn4
      · have hx_ub := (hle4 hn4).1
        rcases eq_or_lt_of_le hn4 with rfl | hn4_lt
        · have hq4 : (ubRun48 4).1 ≤ 8 / 9 := ubRun48_bridge_ok.2.2.1
          have hr4 : ((ubRun48 4).1 : ℝ) ≤ ((8 / 9 : ℚ) : ℝ) := Rat.cast_le.mpr hq4
          exact hx_ub.trans (hr4.trans (by norm_num))
        · have hqn : (ubRun48 n).1 ≤ 9 / 10 := (ubRun48_bridge_ok.1 ⟨n, hn4_lt⟩).2.1
          have hrn : ((ubRun48 n).1 : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hqn
          exact hx_ub.trans (hrn.trans (by norm_num))
      · have hx_ub := (hge4 hn4.le).1
        have hden : (0 : ℝ) < ((n - 4 : ℕ) : ℝ) + 18 := by positivity
        have h1 : (16 : ℝ) / (((n - 4 : ℕ) : ℝ) + 18) ≤ 9 / 10 := by
          rw [div_le_div_iff₀ hden (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) (n - 4)]
        exact hx_ub.trans h1
    have hxh9 : xh ≤ 9 / 10 := by
      have h1 : xh ≤ (19 / 25 : ℝ) * x + stdBeta (n + 5) * xb := by
        dsimp only [xh]; nlinarith
      rcases le_or_gt n 4 with hn4 | hn4
      · rcases eq_or_lt_of_le hn4 with rfl | hn4_lt
        · obtain ⟨hx_ub, hxb_ub⟩ := hle4 le_rfl
          have h2 : (19 / 25 : ℝ) * x + stdBeta 9 * xb ≤
              (19 / 25 : ℝ) * ((ubRun48 4).1 : ℝ) + (1 / 11 : ℝ) * ((ubRun48 4).2 : ℝ) := by
            rw [stdBeta_def]; norm_num; linarith
          have h3 : (19 / 25 : ℝ) * ((ubRun48 4).1 : ℝ) + (1 / 11 : ℝ) * ((ubRun48 4).2 : ℝ) ≤
              9 / 10 := by
            have hq41 : (ubRun48 4).1 ≤ 8 / 9 := ubRun48_bridge_ok.2.2.1
            have hq42 : (ubRun48 4).2 ≤ 29 / 8 - 16 / 11 := ubRun48_bridge_ok.2.2.2.2
            have hr41 : ((ubRun48 4).1 : ℝ) ≤ ((8 / 9 : ℚ) : ℝ) := Rat.cast_le.mpr hq41
            have hr42 : ((ubRun48 4).2 : ℝ) ≤ ((29 / 8 - 16 / 11 : ℚ) : ℝ) := Rat.cast_le.mpr hq42
            norm_num at hr41 hr42
            linarith
          exact h1.trans (h2.trans h3)
        · obtain ⟨hx_ub, hxb_ub⟩ := hle4 hn4_lt.le
          have hok_n :
              (19 / 25 : ℚ) * (ubRun48 n).1 +
                (1 / (((n + 5 : ℕ) : ℚ) + 2)) * (ubRun48 n).2 ≤ 9 / 10 :=
            (ubRun48_bridge_ok.1 ⟨n, hn4_lt⟩).2.2.2
          have h2 : (19 / 25 : ℝ) * x + stdBeta (n + 5) * xb ≤
              (19 / 25 : ℝ) * ((ubRun48 n).1 : ℝ) +
                (1 / ((n : ℝ) + 5 + 2)) * ((ubRun48 n).2 : ℝ) := by
            rw [stdBeta_def]; push_cast
            have hβp : (0 : ℝ) ≤ 1 / ((n : ℝ) + 5 + 2) := by positivity
            have h19 : (19 / 25 : ℝ) * x ≤ (19 / 25 : ℝ) * ((ubRun48 n).1 : ℝ) := by linarith
            have h20 : (1 / ((n : ℝ) + 5 + 2)) * xb ≤
                (1 / ((n : ℝ) + 5 + 2)) * ((ubRun48 n).2 : ℝ) :=
              mul_le_mul_of_nonneg_left hxb_ub hβp
            linarith
          have hr_ok :
              (((19 / 25 : ℚ) * (ubRun48 n).1 +
                (1 / (((n + 5 : ℕ) : ℚ) + 2)) * (ubRun48 n).2 : ℚ) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) :=
            Rat.cast_le.mpr hok_n
          push_cast at hr_ok
          exact h1.trans (h2.trans hr_ok)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        obtain ⟨hx_ub, hxb_ub⟩ := hge4 hn4.le
        simp only [Nat.add_sub_cancel] at hx_ub hxb_ub
        have htail := idLocOracle_tail_bound m
        have hβ_eq : stdBeta (m + 4 + 5) = 1 / ((m : ℝ) + 11) := by
          rw [stdBeta_def]; push_cast; ring
        have h2 : (19 / 25 : ℝ) * x + stdBeta (m + 4 + 5) * xb ≤
            (19 / 25 : ℝ) * (16 / ((m : ℝ) + 18)) +
              (1 / ((m : ℝ) + 11)) * (29 / 8 - 16 / ((m : ℝ) + 11)) := by
          rw [hβ_eq]
          have hβp : (0 : ℝ) ≤ 1 / ((m : ℝ) + 11) := by positivity
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hxb_ub hβp)
        exact h1.trans (h2.trans htail.2.2)
    refine ⟨x, xb, htn, hx0, hx9, fun i₁ ↦ ?_⟩
    have hfst :
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (n + 5) ω).1 =
          WithLp.toLp 2 ![x, 0] := congrArg Prod.fst htn
    have hsnd :
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (n + 5) ω).2 =
          WithLp.toLp 2 ![xb, 0] := congrArg Prod.snd htn
    rw [stochEagvHalf_def, hfst, hsnd]
    have hpx : idPert (WithLp.toLp 2 ![x, 0]) = 0 :=
      idPert_zero (by rw [idLocOracle_norm_axis hx0]; exact hx9)
    have hcomp : idLocOracle.comp i₁ (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![x, 0] := by
      dsimp only [idLocOracle]; split_ifs <;> simp [hpx]
    have hxh_vec :
        (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) +
            stdBeta (n + 5) • (WithLp.toLp 2 ![xb, 0] - WithLp.toLp 2 ![x, 0]) -
            α (n + 5) • WithLp.toLp 2 ![x, 0] =
          WithLp.toLp 2 ![xh, 0] := by
      ext j; fin_cases j <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      · simp [xh]; ring
      · simp
    rw [hcomp, hxh_vec, idLocOracle_norm_axis hxh0]
    exact hxh9

private lemma idLocOracle_summable {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < oracleVar idLocOracle z₀ ∧
      SatisfiesSummabilityCondition idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx 1 1 := by
  intro z₀
  have hz₀_norm : ‖z₀‖ = 1 := idLocOracle_norm_axis zero_le_one
  have hpert0 : idPert z₀ = WithLp.toLp 2 ![(1 / 190 : ℝ), 0] := by
    rw [idPert, hz₀_norm, max_eq_right (by norm_num)]; norm_num
  have hvar0 : oracleVar idLocOracle z₀ = 1 / 36100 := by
    rw [oracleVar_def, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * (‖z₀ + idPert z₀ - z₀‖ ^ 2 + ‖z₀ - idPert z₀ - z₀‖ ^ 2) = 1 / 36100
    have h1 : z₀ + idPert z₀ - z₀ = idPert z₀ := by abel
    have h2 : z₀ - idPert z₀ - z₀ = -idPert z₀ := by abel
    rw [h1, h2, norm_neg, hpert0, idLocOracle_norm_sq_axis]
    norm_num
  have hvar_pos : 0 < oracleVar idLocOracle z₀ := by rw [hvar0]; norm_num
  refine ⟨hvar_pos, zero_lt_one, zero_lt_one, fun k ω ↦ ?_, fun k ω ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · dsimp only
      rw [stochEagvTrajectory_def, stochEagvIter_zero]
      have hCG0 : idLocOracle.C_G z₀ = 362 / 361 := by
        change (if ‖z₀‖ ≤ 9 / 10 then (1 : ℝ) else 362 / 361) = 362 / 361
        rw [hz₀_norm]
        exact ite_eq_right_iff.2 (fun h ↦ absurd h (by norm_num))
      have hG0 : ‖idLocOracle.G z₀‖ ^ 2 = 1 := by
        change ‖z₀‖ ^ 2 = 1
        rw [hz₀_norm, one_pow]
      rw [hCG0, hG0]
      norm_num
    · obtain ⟨x, xb, htk, hx0, hx9, _⟩ :=
        idLocOracle_global idx ω k (Nat.one_le_iff_ne_zero.mpr hk0)
      have hfst :
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1 =
            WithLp.toLp 2 ![x, 0] := congrArg Prod.fst htk
      have hCGk :
          idLocOracle.C_G
              (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1 =
            1 := by
        rw [hfst]
        change (if ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 9 / 10 then (1 : ℝ) else
          362 / 361) = 1
        rw [idLocOracle_norm_axis hx0]
        exact ite_eq_left_iff.2 (fun hnot ↦ absurd hx9 hnot)
      dsimp only
      rw [hCGk, sub_self, zero_mul]
      positivity
  · rcases eq_or_ne k 0 with rfl | hk0
    · dsimp only
      rw [Fin.sum_univ_two]
      have h1 : idLocOracle.C_G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 0) - 1 ≤ 1 / 361 := by
        dsimp only [idLocOracle]; split_ifs <;> norm_num
      have h2 : idLocOracle.C_G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 1) - 1 ≤ 1 / 361 := by
        dsimp only [idLocOracle]; split_ifs <;> norm_num
      have hG1 : ‖idLocOracle.G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 0)‖ ^ 2 ≤ 1 := by
        change ‖stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 0‖ ^ 2 ≤ 1
        rw [stochEagvHalf_def, idLocOracle_stdBeta_zero, eagvAlpha_zero, sub_self, smul_zero,
          add_zero]
        have hvec0 :
            z₀ - (1 / 3 : ℝ) • idLocOracle.comp 0 z₀ = WithLp.toLp 2 ![(379 / 570 : ℝ), 0] := by
          dsimp only [idLocOracle]
          simp only [↓reduceIte, hpert0]
          ext j; fin_cases j
          · simp [z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
          · simp [z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hvec0, idLocOracle_norm_sq_axis]
        norm_num
      have hG2 : ‖idLocOracle.G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 1)‖ ^ 2 ≤ 1 := by
        change ‖stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
          (stdBeta 0) z₀ z₀ 1‖ ^ 2 ≤ 1
        rw [stochEagvHalf_def, idLocOracle_stdBeta_zero, eagvAlpha_zero, sub_self, smul_zero,
          add_zero]
        have hvec1 :
            z₀ - (1 / 3 : ℝ) • idLocOracle.comp 1 z₀ = WithLp.toLp 2 ![(381 / 570 : ℝ), 0] := by
          dsimp only [idLocOracle]
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hpert0]
          ext j; fin_cases j
          · simp [z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
          · simp [z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hvec1, idLocOracle_norm_sq_axis]
        norm_num
      have ht1 :
          (idLocOracle.C_G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
            (stdBeta 0) z₀ z₀ 0) - 1) *
            ‖idLocOracle.G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
            (stdBeta 0) z₀ z₀ 0)‖ ^ 2 ≤ 1 / 361 :=
        (mul_le_mul h1 hG1 (sq_nonneg _) (by norm_num)).trans (by norm_num)
      have ht2 :
          (idLocOracle.C_G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
            (stdBeta 0) z₀ z₀ 1) - 1) *
            ‖idLocOracle.G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) 0)
            (stdBeta 0) z₀ z₀ 1)‖ ^ 2 ≤ 1 / 361 :=
        (mul_le_mul h2 hG2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
      rw [stochEagvTrajectory_def, stochEagvIter_zero]
      have h04 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 4 = 1 := by norm_num
      rw [h04]
      linarith
    · obtain ⟨_, _, _, _, _, hnorm_half⟩ :=
        idLocOracle_global idx ω k (Nat.one_le_iff_ne_zero.mpr hk0)
      have hCG_eq : ∀ i₁ : Fin 2,
          idLocOracle.C_G (stochEagvHalf idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) k)
            (stdBeta k)
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 i₁) = 1 := by
        intro i₁
        dsimp only [idLocOracle]
        exact ite_eq_left_iff.2 (fun hnot ↦ absurd (hnorm_half i₁) hnot)
      dsimp only
      rw [Fin.sum_univ_two, hCG_eq 0, hCG_eq 1]; norm_num; positivity

private lemma idLocOracle_antitone {Ω : Type*} (idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2)
    (ω : Ω) (k : ℕ) (hk5 : 5 ≤ k) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    stochEagvLyapunovProc idLocOracle 0 (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω ≤
      stochEagvLyapunovProc idLocOracle 0 (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω := by
  intro z₀
  let α := eagvAlpha idLocOracle.R (1 / 3)
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let c := eagvC 1 benchmarkDelta
  let γ := stochEagvGamma idLocOracle.K_G_bar B c benchmarkDelta
  have hα₀_wide : (1 / 3 : ℝ) ∈ Set.Ioo 0 (3 / (4 * idLocOracle.R)) :=
    ⟨idLocOracle_eta.1, lt_of_lt_of_le idLocOracle_eta.2
      (eagvEta_le_three_div_four_mul idLocOracle.hR_pos idLocOracle.one_le_K_G_bar)⟩
  obtain ⟨x, xb, htk, hx0, hx9, hhalf9⟩ := idLocOracle_global idx ω k (by omega)
  have hfst :
      (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1 =
        WithLp.toLp 2 ![x, 0] := congrArg Prod.fst htk
  have hsnd :
      (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 =
        WithLp.toLp 2 ![xb, 0] := congrArg Prod.snd htk
  have hpx : idPert (WithLp.toLp 2 ![x, 0]) = 0 :=
    idPert_zero (by rw [idLocOracle_norm_axis hx0]; exact hx9)
  have hpxh : idPert (WithLp.toLp 2 ![((1 - stdBeta k - α k) * x + stdBeta k * xb), 0]) = 0 :=
    idPert_zero (by
      have h1 :
          WithLp.toLp 2 ![((1 - stdBeta k - α k) * x + stdBeta k * xb), 0] =
            stochEagvHalf idLocOracle.comp (α k) (stdBeta k)
              (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
              (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 0 := by
        rw [stochEagvHalf_def, hfst, hsnd]
        have hc0 : idLocOracle.comp 0 (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![x, 0] := by
          dsimp only [idLocOracle]; simp [hpx]
        rw [hc0]; ext j; fin_cases j <;>
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1]; exact hhalf9 0)
  have hnext_eq :
      (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1 =
        detEagvNext idLocOracle.G α stdBeta k
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 := by
    rw [stochEagvTrajectory_def, stochEagvIter_succ, ← stochEagvTrajectory_def]
    dsimp only
    rw [stochEagvNext_def, detEagvNext_def, stochEagvHalf_def, detEagvHalf_def, hfst, hsnd]
    have h1 : idLocOracle.comp (idx k ω).1 (WithLp.toLp 2 ![x, 0]) =
        idLocOracle.G (WithLp.toLp 2 ![x, 0]) := by
      change (if (idx k ω).1 = 0 then _ + idPert _ else _ - idPert _) = _
      rw [hpx, add_zero, sub_zero, ite_self]; rfl
    rw [h1]
    have hvec :
        (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) +
            stdBeta k • (WithLp.toLp 2 ![xb, 0] - WithLp.toLp 2 ![x, 0]) -
            α k • idLocOracle.G (WithLp.toLp 2 ![x, 0]) =
          WithLp.toLp 2 ![((1 - stdBeta k - α k) * x + stdBeta k * xb), 0] := by
      have hG : idLocOracle.G (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![x, 0] := rfl
      rw [hG]
      ext j; fin_cases j <;>
        simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hvec]
    have h2 :
        idLocOracle.comp (idx k ω).2.1
            (WithLp.toLp 2 ![((1 - stdBeta k - α k) * x + stdBeta k * xb), 0]) =
          idLocOracle.G (WithLp.toLp 2 ![((1 - stdBeta k - α k) * x + stdBeta k * xb), 0]) := by
      change (if (idx k ω).2.1 = 0 then _ + idPert _ else _ - idPert _) = _
      rw [hpxh, add_zero, sub_zero, ite_self]; rfl
    rw [h2]
  have hpxn :
      idPert (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1 =
        0 := by
    obtain ⟨xn, _, htk1, hxn0, hxn9, _⟩ := idLocOracle_global idx ω (k + 1) (by omega)
    rw [congrArg Prod.fst htk1]; exact idPert_zero (by rw [idLocOracle_norm_axis hxn0]; exact hxn9)
  have hanc_eq :
      (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).2 =
        detEagvAnchorNext idLocOracle.G γ k
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 := by
    have hz1 :
        (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1 =
          stochEagvNext idLocOracle.comp (eagvAlpha idLocOracle.R (1 / 3) k) (stdBeta k)
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2
            (idx k ω).1 (idx k ω).2.1 := rfl
    have h2 :
        idLocOracle.comp (idx k ω).2.2
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1 =
          idLocOracle.G
            (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1 := by
      change (if (idx k ω).2.2 = 0 then _ + idPert _ else _ - idPert _) = _
      rw [hpxn, add_zero, sub_zero, ite_self]; rfl
    rw [stochEagvTrajectory_def, stochEagvIter_succ, ← stochEagvTrajectory_def]
    dsimp only
    rw [stochEagvAnchorNext_def, detEagvAnchorNext_def, ← hz1, h2]
  have hα_eq : eagvGenAlpha idLocOracle.R (1 / 3) stdBeta = α :=
    funext (eagvGenAlpha_stdBeta_eq_eagvAlpha idLocOracle.hR_pos hα₀_wide)
  have hα_mem : eagvGenAlpha idLocOracle.R (1 / 3) stdBeta k ∈ Set.Ioo 0 (1 / idLocOracle.R) := by
    rw [hα_eq]; exact eagvAlpha_mem_Ioo_inv idLocOracle.hR_pos hα₀_wide k
  have hγ_mem : γ k ∈ Set.Icc 0 (eagvGamma B c benchmarkDelta k) := by
    have hB_pos : 0 < B (k + 1) := by dsimp only [B]; rw [eagvB_stdBeta]; positivity
    have hc_pos : 0 < c (k + 1) := eagvC_pos zero_lt_one (fun j ↦ (benchmarkDelta_pos j).le) _
    have hδ_pos : 0 < benchmarkDelta k := benchmarkDelta_pos k
    have hK_ge : 1 ≤ idLocOracle.K_G_bar := idLocOracle.one_le_K_G_bar
    have h1d_pos : 0 < 1 + 1 / benchmarkDelta k := by positivity
    dsimp only [γ]
    rw [stochEagvGamma_def, eagvGamma_def]
    refine ⟨by positivity, div_le_div_of_nonneg_left hB_pos.le (by positivity) ?_⟩
    nlinarith [mul_pos hc_pos h1d_pos]
  have hstep := eagvLyapunov_succ_le_of_gamma_mem_Icc idLocOracle.hR_pos stdBeta_mem_Ioo hα_mem
    zero_lt_one benchmarkDelta_pos hγ_mem
    idLocOracle.hmono idLocOracle.hlip 0
    (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
    (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2
  rw [hα_eq] at hstep
  have hstep' :
      eagvLyapunov idLocOracle.G 0 A B c (k + 1)
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).1
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx (k + 1) ω).2 ≤
        eagvLyapunov idLocOracle.G 0 A B c k
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).1
          (stochEagvTrajectory idLocOracle (1 / 3) 1 benchmarkDelta z₀ z₀ idx k ω).2 := by
    simpa only [hnext_eq, hanc_eq] using hstep
  simpa only [stochEagvLyapunovProc_def] using hstep'

/-- **Full-standing-hypotheses counterexample to unguarded Theorem 4.8 without `1 ≤ c_∞ * α_∞`**:
for `idLocOracle` (`N = 2 = n + m`, `R₀ = 420 / 361`, `R₁ = 421 / 361`, `R = 29 / 19`,
`K_G_bar = 724 / 361`, strictly positive initial variance `oracleVar O z₀ = 1 / 36100 > 0`) on ANY
probability space `(Ω, mΩ, μ)` with ANY i.i.d. uniform triple process `idx`, EVERY standing
hypothesis of Theorem 4.8 holds (`α₀ = 1 / 3`, `c₀ = 1`, `δ = benchmarkDelta`, `O.G 0 = 0`,
`z₀ = z̄₀ = (1, 0) ≠ 0`, Condition 4.1 with `C₁ = C₂ = 1`) except `1 ≤ c_∞ * α_∞`, yet
`V_k(ω) ≤ V_5(ω) < 0` for every `ω` and every `k ≥ 5`, so `V_k` fails to converge to any
nonnegative limit on a set of measure `1`. -/
theorem theorem_4_8_stochastic_counterexample_without_c_inf_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {idx : ℕ → Ω → Fin 2 × Fin 2 × Fin 2} (_ : IsIIDUniformTriples idx μ) :
    let O := idLocOracle; let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α₀ : ℝ := 1 / 3; let c₀ : ℝ := 1; let δ := benchmarkDelta
    0 < oracleVar O z₀ ∧ α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) ∧ 0 < c₀ ∧
      (∀ k, 0 < δ k) ∧ Summable (fun k ↦ Real.log (1 + δ k)) ∧
      ¬ (1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀) ∧ O.G 0 = 0 ∧ z₀ ≠ 0 ∧
      SatisfiesSummabilityCondition O α₀ c₀ δ z₀ z₀ idx 1 1 ∧
      ¬ (∀ᵐ ω ∂μ, ∃ v ≥ 0,
        Filter.Tendsto (fun k ↦ stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx k ω)
          Filter.atTop (𝓝 v)) := by
  intro O z₀ α₀ c₀ δ
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) :=
    ⟨idLocOracle_eta.1, lt_of_lt_of_le idLocOracle_eta.2
      (eagvEta_le_three_div_four_mul O.hR_pos O.one_le_K_G_bar)⟩
  have hnot_cα : ¬ (1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀) := by
    have hc_le : eagvCInf c₀ δ ≤ 1 := by
      simpa [c₀] using eagvCInf_le_eagvC zero_le_one (fun k ↦ (benchmarkDelta_pos k).le) 0
    have hα_le : eagvAlphaInf O.R α₀ ≤ 1 / 3 := by
      rw [eagvAlphaInf_def]
      exact (ciInf_le ⟨0, Set.forall_mem_range.mpr
        fun j ↦ (eagvAlpha_mem_Ioo_inv O.hR_pos hα₀_wide j).1.le⟩ 0).trans_eq
        (eagvAlpha_zero O.R α₀)
    have hα_nonneg : 0 ≤ eagvAlphaInf O.R α₀ := (normal_alpha_lemma O.hR_pos hα₀_wide).2.2.1.le
    nlinarith
  have hz₀_norm : ‖z₀‖ = 1 := idLocOracle_norm_axis zero_le_one
  have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  obtain ⟨hvar_pos, hsumm⟩ := idLocOracle_summable idx
  refine ⟨hvar_pos, idLocOracle_eta, zero_lt_one, benchmarkDelta_pos,
    summable_log_one_add_benchmarkDelta, hnot_cα, rfl, hz₀_ne, hsumm, ?_⟩
  have hle_V5 : ∀ ω k, 5 ≤ k →
      stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx k ω ≤
        stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 5 ω := by
    intro ω k hk5
    dsimp only [O, α₀, c₀, δ, z₀]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    clear hk5
    induction m with
    | zero => simp
    | succ m ih => exact (idLocOracle_antitone idx ω (m + 5) (by omega)).trans ih
  have hV5_neg : ∀ ω, stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 5 ω < 0 := by
    intro ω
    dsimp only [O, α₀, c₀, δ, z₀]
    obtain ⟨ht5, hα5, hc5⟩ := idLocOracle_prefix idx ω 5 (by norm_num) le_rfl
    set b : Bool := decide ((idx 0 ω).1 = 0)
    have hV_eq :
        stochEagvLyapunovProc idLocOracle 0 (1 / 3) 1 benchmarkDelta
            (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) idx 5 ω =
          (ratV48 b 5 : ℝ) := by
      rw [stochEagvLyapunovProc_def, ht5, eagvLyapunov_def]
      rw [eagvA_stdBeta, eagvB_stdBeta, hα5, hc5, zero_sub, norm_neg]
      have hG_norm :
          ‖idLocOracle.G (WithLp.toLp 2 ![((ratRun48 b 5).1 : ℝ), 0])‖ ^ 2 =
            ((ratRun48 b 5).1 : ℝ) ^ 2 :=
        idLocOracle_norm_sq_axis
      have hzb_norm :
          ‖WithLp.toLp 2 ![((ratRun48 b 5).2.1 : ℝ), 0]‖ ^ 2 =
            ((ratRun48 b 5).2.1 : ℝ) ^ 2 :=
        idLocOracle_norm_sq_axis
      have hinn :
          inner ℝ (idLocOracle.G (WithLp.toLp 2 ![((ratRun48 b 5).1 : ℝ), 0]))
              (WithLp.toLp 2 ![((ratRun48 b 5).1 : ℝ), 0] -
                WithLp.toLp 2 ![((ratRun48 b 5).2.1 : ℝ), 0]) =
            ((ratRun48 b 5).1 : ℝ) *
              (((ratRun48 b 5).1 : ℝ) - ((ratRun48 b 5).2.1 : ℝ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [idLocOracle]
        ring
      rw [hG_norm, hzb_norm, hinn]
      dsimp only [ratV48]; push_cast; ring
    rw [hV_eq]
    have hqV : ratV48 b 5 < (0 : ℚ) := (ratRun48_prefix_ok.2 b).2.2.2.2.2
    have hrV : (ratV48 b 5 : ℝ) < ((0 : ℚ) : ℝ) := Rat.cast_lt.mpr hqV
    exact hrV.trans_eq (by norm_num)
  intro h_ae
  have h_all_false :
      ∀ ω, ¬ (∃ v ≥ 0,
        Filter.Tendsto (fun k ↦ stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx k ω)
          Filter.atTop (𝓝 v)) := by
    intro ω ⟨v, hv0, hvt⟩
    have hv_le : v ≤ stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx 5 ω :=
      le_of_tendsto hvt (eventually_atTop.mpr ⟨5, hle_V5 ω⟩)
    linarith [hV5_neg ω]
  have huniv :
      {a : Ω | ¬ (∃ v ≥ 0,
        Filter.Tendsto (fun k ↦ stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx k a)
          Filter.atTop (𝓝 v))} = Set.univ :=
    Set.eq_univ_of_forall h_all_false
  rw [ae_iff, huniv, measure_univ] at h_ae
  exact one_ne_zero h_ae

end Theorem48Counterexample
end Papers.arxiv_2506_07290
end
