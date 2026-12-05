module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08116.PBMUnitBaseCases

/-!
# Prudnikov–Brychkov–Marichev Laplace–Hypergeometric Power-Radical Integral

This module formalizes the repaired Prudnikov–Brychkov–Marichev Laplace transform identity
(`\cite[item 2.3.7, formula 3]{pbm2}`) evaluating
`∫ τ in Ioi a, τ ^ (α - 1) * exp (-β τ) * (τ ^ 2 - a ^ 2) ^ ((k - 1) / 2)` for `k : ℕ`,
`0 < a`, `0 < β`, and `0 < α` with `∀ n : ℤ, α ≠ n`.

## Main declarations

* `Papers.arxiv_2511_08116.integral_rpow_mul_exp_neg_mul_rpow_sub_sq`:
  repaired Prudnikov–Brychkov–Marichev Laplace transform identity
  (`\cite[item 2.3.7, formula 3]{pbm2}`).

## Source correspondence

* `RandomLifetime.tex`:
  - `\cite[item 2.3.7, formula 3]{pbm2}`: `integral_rpow_mul_exp_neg_mul_rpow_sub_sq`.

## Formalization Notes

In `RandomLifetime.tex` (Section 5, Theorem 2),
the third bracketed term prints `2^{2-\alpha-k}` instead of `2` and prints the second lower
parameter of its `${}_1F_2` as `-(2\alpha+k+1)/4` instead of `-(\alpha+k-3)/2`, and omits the
non-integer condition `∀ n : ℤ, α ≠ n` required to avoid nonpositive-integer poles of the Beta
and `${}_1F_2` lower parameters. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real Nat Interval

namespace Papers.arxiv_2511_08116

private lemma lightUnitIntegral_step (k : ℕ) {alpha z : ℝ} (halpha : 0 < alpha) (hz : 0 < z) :
    lightUnitIntegral (k + 2) alpha z =
      lightUnitIntegral k (alpha + 2) z - lightUnitIntegral k alpha z := by
  rw [lightUnitIntegral_def, lightUnitIntegral_def, lightUnitIntegral_def]
  have h1 := integrableOn_lightUnit k (by linarith : 0 < alpha + 2) hz
  have h2 := integrableOn_lightUnit k halpha hz
  rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
  have hrad : (u ^ 2 - 1) ^ ((((k + 2 : ℕ) : ℝ) - 1) / 2) =
      (u ^ 2 - 1) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2) := by
    have hexp : (((k + 2 : ℕ) : ℝ) - 1) / 2 = 1 + ((k : ℝ) - 1) / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add hu2_pos, Real.rpow_one]
  have hupow : u ^ ((alpha + 2) - 1) = u ^ (alpha - 1) * u ^ 2 := by
    have hexp : (alpha + 2) - 1 = (alpha - 1) + 2 := by ring
    rw [hexp, Real.rpow_add hu_pos, Real.rpow_two]
  rw [hrad, hupow]
  ring

private lemma lightUnitClosed_step (k : ℕ) {alpha z : ℝ}
    (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    lightUnitClosed (k + 2) alpha z =
      lightUnitClosed k (alpha + 2) z - lightUnitClosed k alpha z := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hne_ak1 : ∀ n : ℕ, -((alpha + (k : ℝ) - 1) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak2 : ∀ n : ℕ, -((alpha + (k : ℝ) - 2) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak3 : ∀ n : ℕ, -((alpha + (k : ℝ) - 3) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak0' : ∀ n : ℕ, -(((alpha + 2) + (k : ℝ) - 2) / 2) + (n : ℝ) ≠ 0 := fun n h ↦ by
    have : alpha = ((2 * (n : ℤ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this
  have hne_ak1' : ∀ n : ℕ, -(((alpha + 2) + (k : ℝ) - 3) / 2) + (n : ℝ) ≠ 0 := fun n h ↦
    hne_ak1 n (by linear_combination h)
  have hpoch_rel : ∀ (x : ℝ) (n : ℕ),
      x * (ascPochhammer ℝ n).eval (x + 1) = (ascPochhammer ℝ n).eval x * (x + (n : ℝ)) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      push_cast
      linear_combination (x + (n : ℝ) + 1) * ih
  have hbeta_1F2_step : ∀ (a b2 : ℝ), 0 < a → (∀ n : ℤ, a ≠ n) → (∀ n : ℕ, b2 + (n : ℝ) ≠ 0) →
      ProbabilityTheory.beta ((((k + 2 : ℕ) : ℝ) + 1) / 2)
          (-((a + ((k + 2 : ℕ) : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 (a / 2) b2
          ((a + ((k + 2 : ℕ) : ℝ) + 1) / 2) (z ^ 2 / 4) =
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((a + 2) + (k : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 ((a + 2) / 2) b2
          (((a + 2) + (k : ℝ) + 1) / 2) (z ^ 2 / 4) -
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((a + (k : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 (a / 2) b2 ((a + (k : ℝ) + 1) / 2) (z ^ 2 / 4) := by
    intro a b2 ha ha_nonint hb2
    let x : ℝ := ((k : ℝ) + 1) / 2
    let y : ℝ := -((a + (k : ℝ) + 1) / 2)
    have hxy : x + y = -a / 2 := by dsimp only [x, y]; ring
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hxy_ne : x + y ≠ 0 := by rw [hxy]; linarith
    have hy_ne : y ≠ 0 := by dsimp only [y]; linarith
    have hgy_ne : Real.Gamma y ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm ↦ ?_
      dsimp only [y] at hm
      have : a = ((2 * (m : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact ha_nonint _ this
    have hb_lhs : ProbabilityTheory.beta ((((k + 2 : ℕ) : ℝ) + 1) / 2)
        (-((a + ((k + 2 : ℕ) : ℝ) - 1) / 2)) = (x / (x + y)) * ProbabilityTheory.beta x y := by
      have ha1 : (((k + 2 : ℕ) : ℝ) + 1) / 2 = x + 1 := by dsimp only [x]; push_cast; ring
      have ha2 : -((a + ((k + 2 : ℕ) : ℝ) - 1) / 2) = y := by dsimp only [y]; push_cast; ring
      rw [ha1, ha2, ProbabilityTheory.beta, ProbabilityTheory.beta,
        show x + 1 + y = (x + y) + 1 by ring,
        Real.Gamma_add_one hx_pos.ne', Real.Gamma_add_one hxy_ne]
      have hgxy : Real.Gamma (x + y) ≠ 0 := by
        refine Real.Gamma_ne_zero fun m hm ↦ ?_
        rw [hxy] at hm
        have : a = ((2 * (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact ha_nonint _ this
      field_simp [hxy_ne, hgxy, hgy_ne]
    have hb_rhs1 : ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((a + 2) + (k : ℝ) - 1) / 2)) =
        ProbabilityTheory.beta x y := by
      congr 1; dsimp only [y]; ring
    have hb_rhs2 : ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((a + (k : ℝ) - 1) / 2)) =
        (y / (x + y)) * ProbabilityTheory.beta x y := by
      have ha2 : -((a + (k : ℝ) - 1) / 2) = y + 1 := by dsimp only [y]; ring
      rw [ha2, ProbabilityTheory.beta, ProbabilityTheory.beta,
        show x + (y + 1) = (x + y) + 1 by ring,
        Real.Gamma_add_one hy_ne, Real.Gamma_add_one hxy_ne]
      have hgxy : Real.Gamma (x + y) ≠ 0 := by
        refine Real.Gamma_ne_zero fun m hm ↦ ?_
        rw [hxy] at hm
        have : a = ((2 * (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact ha_nonint _ this
      field_simp [hxy_ne, hgxy, hgy_ne]
      ring
    rw [hb_lhs, hb_rhs1, hb_rhs2,
      show (a + ((k + 2 : ℕ) : ℝ) + 1) / 2 = (a + (k : ℝ) + 1) / 2 + 1 by push_cast; ring,
      show ((a + 2) + (k : ℝ) + 1) / 2 = (a + (k : ℝ) + 1) / 2 + 1 by ring,
      show (a + 2) / 2 = a / 2 + 1 by ring]
    let c : ℝ := (a + (k : ℝ) + 1) / 2
    let w : ℝ := z ^ 2 / 4
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    rw [generalizedHypergeometric1F2_def (a / 2) b2 (c + 1) w,
      generalizedHypergeometric1F2_def (a / 2 + 1) b2 (c + 1) w,
      generalizedHypergeometric1F2_def (a / 2) b2 c w,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    have hs1 := (summable_generalizedHypergeometric1F2 (a / 2 + 1) (eta := b2) (zeta := c + 1)
      hb2 (fun _ ↦ by positivity) w).mul_left (ProbabilityTheory.beta x y)
    have hs2 := (summable_generalizedHypergeometric1F2 (a / 2) (eta := b2) (zeta := c)
      hb2 (fun _ ↦ by positivity) w).mul_left
      ((y / (x + y)) * ProbabilityTheory.beta x y)
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun n ↦ ?_
    have hpa := hpoch_rel (a / 2) n
    have hpc := hpoch_rel c n
    have ha2_ne : a / 2 ≠ 0 := by positivity
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
    have hp12 : (ascPochhammer ℝ n).eval b2 ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall hb2 n
    have hpa_n : (ascPochhammer ℝ n).eval (a / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) n
    have hpa1_n : (ascPochhammer ℝ n).eval (a / 2 + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) n
    have hpc_n : (ascPochhammer ℝ n).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) n
    have hpc1_n : (ascPochhammer ℝ n).eval (c + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall (fun _ ↦ by positivity) n
    field_simp [hxy_ne, ha2_ne, hc_ne, hfact, hp12, hpa_n, hpa1_n, hpc_n, hpc1_n]
    have hpa' : (ascPochhammer ℝ n).eval (a / 2 + 1) =
        ((ascPochhammer ℝ n).eval (a / 2) * (a / 2 + (n : ℝ))) / (a / 2) :=
      eq_div_of_mul_eq ha2_ne (by linear_combination hpa)
    have hpc' : (ascPochhammer ℝ n).eval (c + 1) =
        ((ascPochhammer ℝ n).eval c * (c + (n : ℝ))) / c :=
      eq_div_of_mul_eq hc_ne (by linear_combination hpc)
    rw [show (a + 2) / 2 = a / 2 + 1 by ring, hpa', hpc']
    field_simp [ha2_ne, hc_ne]
    dsimp only [x, y, c]
    ring
  have h1 := hbeta_1F2_step alpha (1 / 2) halpha hnonint (fun _ ↦ by positivity)
  have h2 := hbeta_1F2_step (alpha + 1) (3 / 2) (by positivity) (fun n hn ↦ by
    have : alpha = ((n - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact hnonint _ this) (fun _ ↦ by positivity)
  have h3 :
      2 * z ^ (1 - alpha - ((k + 2 : ℕ) : ℝ)) * Real.Gamma (alpha + ((k + 2 : ℕ) : ℝ) - 1) *
        generalizedHypergeometric1F2 (-((((k + 2 : ℕ) : ℝ) - 1) / 2))
          (-((alpha + ((k + 2 : ℕ) : ℝ) - 2) / 2)) (-((alpha + ((k + 2 : ℕ) : ℝ) - 3) / 2))
          (z ^ 2 / 4) =
      2 * z ^ (1 - (alpha + 2) - (k : ℝ)) * Real.Gamma ((alpha + 2) + (k : ℝ) - 1) *
        generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
          (-(((alpha + 2) + (k : ℝ) - 2) / 2)) (-(((alpha + 2) + (k : ℝ) - 3) / 2))
          (z ^ 2 / 4) -
      2 * z ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
        generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
          (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
          (z ^ 2 / 4) := by
    let a : ℝ := -(((k : ℝ) - 1) / 2)
    let b : ℝ := -((alpha + (k : ℝ)) / 2)
    let c : ℝ := -((alpha + (k : ℝ) - 1) / 2)
    let w : ℝ := z ^ 2 / 4
    have hak1 : alpha + (k : ℝ) - 1 ≠ 0 := fun h ↦
      hne_ak1 0 (by push_cast; linear_combination -h / 2)
    have hga_rel : Real.Gamma (alpha + (k : ℝ) + 1) =
        (alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1) * Real.Gamma (alpha + (k : ℝ) - 1) := by
      have h1 : alpha + (k : ℝ) + 1 = (alpha + (k : ℝ)) + 1 := by ring
      have h2 : alpha + (k : ℝ) = (alpha + (k : ℝ) - 1) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by positivity), h2, Real.Gamma_add_one hak1]
      simp only [add_sub_cancel_right]
      ring
    have hz_rel : z ^ (1 - alpha - (k : ℝ)) = z ^ (-1 - alpha - (k : ℝ)) * z ^ 2 := by
      have h1 : 1 - alpha - (k : ℝ) = (-1 - alpha - (k : ℝ)) + 2 := by ring
      rw [h1, Real.rpow_add hz, Real.rpow_two]
    rw [show 1 - alpha - ((k + 2 : ℕ) : ℝ) = -1 - alpha - (k : ℝ) by push_cast; ring,
      show 1 - (alpha + 2) - (k : ℝ) = -1 - alpha - (k : ℝ) by ring,
      show alpha + ((k + 2 : ℕ) : ℝ) - 1 = alpha + (k : ℝ) + 1 by push_cast; ring,
      show (alpha + 2) + (k : ℝ) - 1 = alpha + (k : ℝ) + 1 by ring,
      show -((((k + 2 : ℕ) : ℝ) - 1) / 2) = a - 1 by dsimp only [a]; push_cast; ring,
      show -((alpha + ((k + 2 : ℕ) : ℝ) - 2) / 2) = b by dsimp only [b]; push_cast; ring,
      show -((alpha + ((k + 2 : ℕ) : ℝ) - 3) / 2) = c by dsimp only [c]; push_cast; ring,
      show -(((alpha + 2) + (k : ℝ) - 2) / 2) = b by dsimp only [b]; ring,
      show -(((alpha + 2) + (k : ℝ) - 3) / 2) = c by dsimp only [c]; ring,
      show -((alpha + (k : ℝ) - 2) / 2) = b + 1 by dsimp only [b]; ring,
      show -((alpha + (k : ℝ) - 3) / 2) = c + 1 by dsimp only [c]; ring,
      hga_rel, hz_rel]
    have hfac :
        2 * z ^ (-1 - alpha - (k : ℝ)) *
          ((alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1) * Real.Gamma (alpha + (k : ℝ) - 1)) *
          generalizedHypergeometric1F2 a b c w -
        2 * (z ^ (-1 - alpha - (k : ℝ)) * z ^ 2) * Real.Gamma (alpha + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 a (b + 1) (c + 1) w =
        2 * z ^ (-1 - alpha - (k : ℝ)) *
          ((alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1) * Real.Gamma (alpha + (k : ℝ) - 1)) *
          (generalizedHypergeometric1F2 a b c w -
            (z ^ 2 / ((alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1))) *
              generalizedHypergeometric1F2 a (b + 1) (c + 1) w) := by
      have hak0 : alpha + (k : ℝ) ≠ 0 := by positivity
      field_simp [hak0, hak1]
    rw [hfac]
    congr 1
    rw [generalizedHypergeometric1F2_def (a - 1) b c w,
      generalizedHypergeometric1F2_def a b c w,
      generalizedHypergeometric1F2_def a (b + 1) (c + 1) w,
      ← tsum_mul_left]
    have hb_ne : ∀ n : ℕ, b + (n : ℝ) ≠ 0 := fun n h ↦
      hne_ak0' n (by dsimp only [b] at h; linear_combination h)
    have hc_ne : ∀ n : ℕ, c + (n : ℝ) ≠ 0 := fun n h ↦
      hne_ak1' n (by dsimp only [c] at h; linear_combination h)
    have hb1_ne : ∀ n : ℕ, (b + 1) + (n : ℝ) ≠ 0 := fun n h ↦
      hne_ak2 n (by dsimp only [b] at h; linear_combination h)
    have hc1_ne : ∀ n : ℕ, (c + 1) + (n : ℝ) ≠ 0 := fun n h ↦
      hne_ak3 n (by dsimp only [c] at h; linear_combination h)
    have hs_am1 := summable_generalizedHypergeometric1F2 (a - 1) (eta := b) (zeta := c)
      hb_ne hc_ne w
    have hs_a := summable_generalizedHypergeometric1F2 a (eta := b) (zeta := c)
      hb_ne hc_ne w
    have hs_rhs := (summable_generalizedHypergeometric1F2 a (eta := b + 1) (zeta := c + 1)
      hb1_ne hc1_ne w).mul_left (z ^ 2 / ((alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1)))
    have hdiff :
        (∑' n : ℕ, (ascPochhammer ℝ n).eval (a - 1) /
            ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) *
          (w ^ n / n.factorial)) -
        (∑' n : ℕ, (ascPochhammer ℝ n).eval a /
            ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) *
          (w ^ n / n.factorial)) =
        -(∑' m : ℕ, (z ^ 2 / ((alpha + (k : ℝ)) * (alpha + (k : ℝ) - 1))) *
          ((ascPochhammer ℝ m).eval a /
              ((ascPochhammer ℝ m).eval (b + 1) * (ascPochhammer ℝ m).eval (c + 1)) *
            (w ^ m / m.factorial))) := by
      rw [← hs_am1.tsum_sub hs_a, (hs_am1.sub hs_a).tsum_eq_zero_add]
      have hzero :
          (ascPochhammer ℝ 0).eval (a - 1) /
              ((ascPochhammer ℝ 0).eval b * (ascPochhammer ℝ 0).eval c) *
            (w ^ 0 / (0 : ℕ).factorial) -
          (ascPochhammer ℝ 0).eval a /
              ((ascPochhammer ℝ 0).eval b * (ascPochhammer ℝ 0).eval c) *
            (w ^ 0 / (0 : ℕ).factorial) = 0 := by simp
      rw [hzero, zero_add, ← tsum_neg]
      refine tsum_congr fun m ↦ ?_
      have ha_shift : (a - 1) * (ascPochhammer ℝ m).eval a =
          (ascPochhammer ℝ m).eval (a - 1) * (a - 1 + (m : ℝ)) := by
        simpa [sub_add_cancel] using hpoch_rel (a - 1) m
      have hb_shift := hpoch_rel b m
      have hc_shift := hpoch_rel c m
      have hb0 : b ≠ 0 := by simpa using hb_ne 0
      have hc0 : c ≠ 0 := by simpa using hc_ne 0
      have hak0 : alpha + (k : ℝ) ≠ 0 := by positivity
      have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hpb_m : (ascPochhammer ℝ m).eval b ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hb_ne m
      have hpc_m : (ascPochhammer ℝ m).eval c ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hc_ne m
      have hpb1_m : (ascPochhammer ℝ m).eval (b + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hb1_ne m
      have hpc1_m : (ascPochhammer ℝ m).eval (c + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_forall hc1_ne m
      have hpbm : b + (m : ℝ) ≠ 0 := hb_ne m
      have hpcm : c + (m : ℝ) ≠ 0 := hc_ne m
      have hpb1' : (ascPochhammer ℝ m).eval (b + 1) =
          ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) / b :=
        eq_div_of_mul_eq hb0 (by linear_combination hb_shift)
      have hpc1' : (ascPochhammer ℝ m).eval (c + 1) =
          ((ascPochhammer ℝ m).eval c * (c + (m : ℝ))) / c :=
        eq_div_of_mul_eq hc0 (by linear_combination hc_shift)
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        pow_succ, show w = z ^ 2 / 4 from rfl]
      field_simp [hb0, hc0, hak0, hak1, hfact, hm1, hpb_m, hpc_m, hpb1_m, hpc1_m, hpbm, hpcm]
      rw [← ha_shift, hpb1', hpc1']
      field_simp [hb0, hc0]
      dsimp only [b, c]
      ring
    linear_combination hdiff
  have h2_scaled :
      z * ProbabilityTheory.beta ((((k + 2 : ℕ) : ℝ) + 1) / 2)
          (-(((alpha + 1) + ((k + 2 : ℕ) : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 ((alpha + 1) / 2) (3 / 2)
          (((alpha + 1) + ((k + 2 : ℕ) : ℝ) + 1) / 2) (z ^ 2 / 4) =
      z * ProbabilityTheory.beta (((k : ℝ) + 1) / 2)
          (-((((alpha + 1) + 2) + (k : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 (((alpha + 1) + 2) / 2) (3 / 2)
          ((((alpha + 1) + 2) + (k : ℝ) + 1) / 2) (z ^ 2 / 4) -
      z * ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-(((alpha + 1) + (k : ℝ) - 1) / 2)) *
        generalizedHypergeometric1F2 ((alpha + 1) / 2) (3 / 2)
          (((alpha + 1) + (k : ℝ) + 1) / 2) (z ^ 2 / 4) := by
    linear_combination z * h2
  rw [lightUnitClosed_def, lightUnitClosed_def, lightUnitClosed_def]
  rw [show -((alpha + ((k + 2 : ℕ) : ℝ)) / 2) = -(((alpha + 1) + ((k + 2 : ℕ) : ℝ) - 1) / 2) by
      ring,
    show (1 + alpha) / 2 = (alpha + 1) / 2 by ring,
    show (alpha + ((k + 2 : ℕ) : ℝ)) / 2 + 1 = (((alpha + 1) + ((k + 2 : ℕ) : ℝ) + 1) / 2) by
      ring,
    show -(((alpha + 2) + (k : ℝ)) / 2) = -((((alpha + 1) + 2) + (k : ℝ) - 1) / 2) by ring,
    show (1 + (alpha + 2)) / 2 = ((alpha + 1) + 2) / 2 by ring,
    show ((alpha + 2) + (k : ℝ)) / 2 + 1 = ((((alpha + 1) + 2) + (k : ℝ) + 1) / 2) by ring,
    show -((alpha + (k : ℝ)) / 2) = -(((alpha + 1) + (k : ℝ) - 1) / 2) by ring,
    show (alpha + (k : ℝ)) / 2 + 1 = (((alpha + 1) + (k : ℝ) + 1) / 2) by ring]
  linear_combination (1 / 2 : ℝ) * (h1 - h2_scaled + h3)

private lemma lightUnit_eq_closed (k : ℕ) {alpha z : ℝ}
    (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) (hz : 0 < z) :
    lightUnitIntegral k alpha z = lightUnitClosed k alpha z := by
  induction k using Nat.strongRecOn generalizing alpha with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact lightUnit_zero_of_pos halpha hnonint hz
    · exact lightUnit_one halpha hnonint hz
    · rw [lightUnitIntegral_step k halpha hz, lightUnitClosed_step k halpha hnonint hz,
        ih k (by omega) (by positivity) (fun n hn ↦ by
          have : alpha = ((n - 2 : ℤ) : ℝ) := by push_cast; linarith
          exact hnonint _ this),
        ih k (by omega) halpha hnonint]

/-- Repaired Prudnikov–Brychkov–Marichev Laplace–hypergeometric identity
(`\cite[item 2.3.7, formula 3]{pbm2}`): for `k : ℕ`, `0 < a`, `0 < β`, and `0 < α` with
`∀ n : ℤ, α ≠ n`,
`∫ τ in Ioi a, τ ^ (α - 1) * exp (-β τ) * (τ ^ 2 - a ^ 2) ^ ((k - 1) / 2)`
equals `1/2 * a^(α+k-1) * [...]`. -/
theorem integral_rpow_mul_exp_neg_mul_rpow_sub_sq (k : ℕ) {a beta alpha : ℝ}
    (ha : 0 < a) (hbeta : 0 < beta) (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n) :
    (∫ τ in Ioi a,
        τ ^ (alpha - 1) * Real.exp (-beta * τ) * (τ ^ 2 - a ^ 2) ^ (((k : ℝ) - 1) / 2)) =
      (1 / 2 : ℝ) * a ^ (alpha + (k : ℝ) - 1) * (
        ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
          generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
            (a ^ 2 * beta ^ 2 / 4) -
        a * beta * ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
          generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
            (a ^ 2 * beta ^ 2 / 4) +
        2 * (a * beta) ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
            (a ^ 2 * beta ^ 2 / 4)) := by
  have himg : (fun u : ℝ ↦ a * u) '' Ioi (1 : ℝ) = Ioi a := by
    ext τ; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; nlinarith
    · intro hτ
      refine ⟨a⁻¹ * τ, ?_, mul_inv_cancel_left₀ ha.ne' τ⟩
      rw [← mul_lt_mul_iff_of_pos_left ha, mul_one, mul_inv_cancel_left₀ ha.ne']
      exact hτ
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  have hcongr : (∫ u in Ioi (1 : ℝ), |a * 1| •
      ((a * u) ^ (alpha - 1) * Real.exp (-beta * (a * u)) *
        ((a * u) ^ 2 - a ^ 2) ^ (((k : ℝ) - 1) / 2))) =
      a ^ (alpha + (k : ℝ) - 1) * lightUnitIntegral k alpha (a * beta) := by
    rw [lightUnitIntegral_def]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
    rw [mul_one, abs_of_pos ha, smul_eq_mul,
      Real.mul_rpow ha.le hu_pos.le,
      show (a * u) ^ 2 - a ^ 2 = a ^ 2 * (u ^ 2 - 1) by ring,
      Real.mul_rpow (sq_nonneg a) hu2_pos.le,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    have hpow : a * (a ^ (alpha - 1) * a ^ ((2 : ℕ) * (((k : ℝ) - 1) / 2))) =
        a ^ (alpha + (k : ℝ) - 1) := by
      calc a * (a ^ (alpha - 1) * a ^ ((2 : ℕ) * (((k : ℝ) - 1) / 2)))
          = a ^ (1 : ℝ) * (a ^ (alpha - 1) * a ^ ((2 : ℕ) * (((k : ℝ) - 1) / 2))) := by
            rw [Real.rpow_one]
        _ = a ^ ((1 : ℝ) + ((alpha - 1) + (2 : ℕ) * (((k : ℝ) - 1) / 2))) := by
            rw [← Real.rpow_add ha, ← Real.rpow_add ha]
        _ = a ^ (alpha + (k : ℝ) - 1) := by push_cast; congr 1; ring
    have hexp : Real.exp (-beta * (a * u)) = Real.exp (-(a * beta) * u) := by congr 1; ring
    rw [hexp]
    calc a * (a ^ (alpha - 1) * u ^ (alpha - 1) * Real.exp (-(a * beta) * u) *
            (a ^ ((2 : ℕ) * (((k : ℝ) - 1) / 2)) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
        = (a * (a ^ (alpha - 1) * a ^ ((2 : ℕ) * (((k : ℝ) - 1) / 2)))) *
            (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) *
              (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by ring
      _ = a ^ (alpha + (k : ℝ) - 1) *
            (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) *
              (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by rw [hpow]
  rw [hcongr, lightUnit_eq_closed k halpha hnonint (mul_pos ha hbeta)]
  rw [lightUnitClosed_def]
  rw [show (a * beta) ^ 2 / 4 = a ^ 2 * beta ^ 2 / 4 by ring]
  ring

end Papers.arxiv_2511_08116
