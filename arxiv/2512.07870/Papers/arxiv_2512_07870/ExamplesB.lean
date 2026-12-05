module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2512_07870.StructureB

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Examples 1–4 of Statistical Structures B (`arXiv:2512.07870`, Section 2)

Formalizes the four power-series generated statistical structures **B** of Volkov, Volkov, and
Voinalovych (2025), Section 2 (`matstud__6_.tex:201-235`): Binomial (`ω(y) = 1 + y` on `(0, 1)`),
Poisson (`ω(y) = e^y` on `(0, ∞)`), Negative Binomial (`ω(y) = (1 - y)⁻¹` on `(0, ∞)`), and
Catalan (`ω(y) = (1 - √(1 - 4y)) / (2y)` on `(0, ∞)`), under standard Lean axioms.
-/

namespace Papers.arxiv_2512_07870

public section

/-! ### Shared Moment Differentiation, Convolution & Generator-to-Structure Helpers -/

private theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ a + b * t) b x := by
  have h : HasDerivAt (fun t : ℝ ↦ a + id t * b) (0 + 1 * b) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b)
  convert h using 1 <;> [ext t; skip] <;> simp [mul_comm]
private theorem hasDerivAt_sub_mul (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ a - b * t) (-b) x := by
  convert hasDerivAt_affine a (-b) x using 1; ext t; ring
private theorem hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  convert hasDerivAt_sub_mul 1 1 x using 1; ext t; ring
private theorem hasDerivAt_one_add (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
  convert hasDerivAt_affine 1 1 x using 1; ext t; ring
private theorem PowerSeriesGeneratorB.nCoeff_eq_of_conv (G : PowerSeriesGeneratorB)
    (c : ℕ → ℕ → ℝ) (hc0 : ∀ k, c 0 k = if k = 0 then 1 else 0)
    (hc_succ : ∀ n k, ∑ p ∈ Finset.antidiagonal k, c n p.1 * G.coeff p.2 = c (n + 1) k)
    (n k : ℕ) : G.nCoeff n k = c n k := by
  induction n generalizing k with
  | zero => rw [PowerSeriesGeneratorB.nCoeff_zero, hc0]
  | succ n ih => rw [PowerSeriesGeneratorB.nCoeff_succ]; simp_rw [ih]; exact hc_succ n k
private theorem hasDerivAt_momentTerm_of_prob {prob probDeriv : ℕ → ℕ → ℝ → ℝ}
    {n m : ℕ} {x : ℝ} (hprob : ∀ k, HasDerivAt (fun x' ↦ prob n k x') (probDeriv n k x) x)
    (k : ℕ) : HasDerivAt (fun x' ↦ prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m)
      (probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
        prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1))) x := by
  convert (hprob k).mul ((hasDerivAt_sub_mul (k : ℝ) (n : ℝ) x).pow m) using 1; dsimp; ring
private noncomputable def PowerSeriesGeneratorB.toStructureB
    (G : PowerSeriesGeneratorB) (hnonempty : G.domain.Nonempty) (hopen : IsOpen G.domain)
    (prob : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    (hcov_nonneg : ∀ {x}, x ∈ G.domain → 0 ≤ covChar x)
    (hprob_eq : ∀ {n k x}, 1 ≤ n → x ∈ G.domain → G.prob n k x = prob n k x)
    (hcov_eq : ∀ {x}, x ∈ G.domain → G.covChar x = covChar x)
    (hsumm : ∀ {n x}, 1 ≤ n → x ∈ G.domain → ∀ m : ℕ,
      Summable (fun k ↦ prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m))
    (hcmom : ∀ {n x}, 1 ≤ n → x ∈ G.domain → ∀ m : ℕ,
      HasDerivAt (fun x' ↦ ∑' k, prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m)
        (∑' k, (G.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
          prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1)))) x) :
    StatisticalStructureB where
  domain := G.domain; domain_nonempty := hnonempty; domain_open := hopen
  prob := prob; probDeriv := G.probDeriv; covChar := covChar; covChar_nonneg := hcov_nonneg
  prob_nonneg {n k x} hn hx := by rw [← hprob_eq hn hx]; exact G.prob_nonneg n k hx
  hasSum_prob_one {n x} hn hx := by
    convert G.hasSum_prob_one n hx using 1; ext k; exact (hprob_eq hn hx).symm
  hasDerivAt_prob {n k x} hn hx := by
    refine (G.hasDerivAt_prob n k hx).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with x' hx'; exact (hprob_eq hn hx').symm
  ode_eq {n k x} hn hx := by rw [← hcov_eq hx, ← hprob_eq hn hx]; exact G.ode_eq n k hx
  summable_moment := hsumm; hasDerivAt_centralMoment := hcmom
private theorem summable_add_one_pow_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℕ) : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * r ^ k) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [show k ≠ 0 by simpa using hk]
  · have hs := summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr0])
    convert ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹ using 1
    ext k; push_cast; rw [pow_succ]; field_simp [hrpos.ne']
private theorem hasDerivAt_centralMoment_of_geom_bound
    (G : PowerSeriesGeneratorB) (hdom : G.domain = Set.Ioi 0)
    {prob : ℕ → ℕ → ℝ → ℝ} {covChar : ℝ → ℝ}
    {n m : ℕ} {x A r c : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 < c)
    (hprob_eq : ∀ {k x'}, x' ∈ G.domain → G.prob n k x' = prob n k x')
    (hcov_eq : ∀ {x'}, x' ∈ G.domain → G.covChar x' = covChar x')
    (hprob : ∀ x' ∈ Set.Ioo (x / 2) (x + 1), ∀ k : ℕ, prob n k x' ≤ A * r ^ k)
    (hcov : ∀ x' ∈ Set.Ioo (x / 2) (x + 1), c ≤ covChar x') :
    Summable (fun k ↦ prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m) ∧
    HasDerivAt (fun x' ↦ ∑' k, prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m)
      (∑' k, (G.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
        prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1)))) x := by
  let t : Set ℝ := Set.Ioo (x / 2) (x + 1); have hxt : x ∈ t := ⟨by linarith, by linarith⟩
  have hsub : ∀ {x'}, x' ∈ t → x' ∈ G.domain := fun hx' ↦ hdom ▸ lt_trans (half_pos hx) hx'.1
  have hprob0 : ∀ {x'}, x' ∈ t → ∀ k, 0 ≤ prob n k x' := fun hx' k ↦
    hprob_eq (hsub hx') ▸ G.prob_nonneg n k (hsub hx')
  have hA : 0 ≤ A := by simpa using le_trans (hprob0 hxt 0) (hprob x hxt 0)
  let B : ℝ := 1 + (n : ℝ) * (x + 1); have hB0 : 0 ≤ B := by positivity
  have hdiff_bound : ∀ {x'}, x' ∈ t → ∀ k : ℕ, |(k : ℝ) - (n : ℝ) * x'| ≤ B * ((k : ℝ) + 1) := by
    intro x' hx' k; have hx'0 : 0 < x' := lt_trans (half_pos hx) hx'.1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnx0 : (0 : ℝ) ≤ (n : ℝ) * (x + 1) := (by positivity); rw [abs_le]
    constructor <;> dsimp [B] <;> nlinarith [hx'.2]
  have hsumm_x : Summable (fun k ↦ prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m) := by
    refine Summable.of_norm_bounded
      ((summable_add_one_pow_mul_geometric hr0 hr1 m).mul_left (A * B ^ m)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hprob0 hxt k), abs_pow]
    exact (mul_le_mul (hprob x hxt k) (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bound hxt k) m)
      (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  refine ⟨hsumm_x, ?_⟩
  let C : ℝ := A * (B ^ (m + 1) / c + (m : ℝ) * (n : ℝ) * B ^ (m - 1))
  refine hasDerivAt_tsum_of_isPreconnected
    ((summable_add_one_pow_mul_geometric hr0 hr1 (m + 1)).mul_left C)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun k x' hx' ↦ hasDerivAt_momentTerm_of_prob (fun j ↦ ?_) k)
    (fun k x' hx' ↦ ?_) hxt hsumm_x hxt
  · refine (G.hasDerivAt_prob n j (hsub hx')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t' ht'; exact (hprob_eq (hsub ht')).symm
  · rw [Real.norm_eq_abs]
    have hcov' : c ≤ covChar x' := hcov x' hx'; have hp0 : 0 ≤ prob n k x' := hprob0 hx' k
    have hcov_ne : covChar x' ≠ 0 := (lt_of_lt_of_le hc hcov').ne'
    have hode' : covChar x' * G.probDeriv n k x' = ((k : ℝ) - (n : ℝ) * x') * prob n k x' := by
      rw [← hcov_eq (hsub hx'), ← hprob_eq (hsub hx')]; exact G.ode_eq n k (hsub hx')
    have hpderiv : G.probDeriv n k x' = ((k : ℝ) - (n : ℝ) * x') / covChar x' * prob n k x' := by
      field_simp [hcov_ne] at hode' ⊢; linarith
    have hd1 := pow_le_pow_left₀ (abs_nonneg _) (hdiff_bound hx' k) (m + 1)
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) (hdiff_bound hx' k) (m - 1)
    have hpow_mono : ((k : ℝ) + 1) ^ (m - 1) ≤ ((k : ℝ) + 1) ^ (m + 1) :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]) (by omega)
    have h1 : |G.probDeriv n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m| ≤
        A * (B ^ (m + 1) / c) * (((k : ℝ) + 1) ^ (m + 1) * r ^ k) := by
      rw [hpderiv, abs_mul, abs_mul, abs_div, abs_of_nonneg (lt_of_lt_of_le hc hcov').le,
        abs_of_nonneg hp0, abs_pow, mul_right_comm _ (prob n k x'), div_mul_eq_mul_div, ← pow_succ']
      exact (mul_le_mul (div_le_div₀ (by positivity) hd1 hc hcov') (hprob x' hx' k) hp0
        (by positivity)).trans_eq (by rw [mul_pow]; ring)
    have h2 : |prob n k x' * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x') ^ (m - 1))| ≤
        A * ((m : ℝ) * (n : ℝ) * B ^ (m - 1)) * (((k : ℝ) + 1) ^ (m + 1) * r ^ k) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0,
        abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hm2 : |(k : ℝ) - (n : ℝ) * x'| ^ (m - 1) ≤ B ^ (m - 1) * ((k : ℝ) + 1) ^ (m + 1) :=
        hd2.trans (by rw [mul_pow]; gcongr)
      exact (mul_le_mul (hprob x' hx' k) (mul_le_mul_of_nonneg_left hm2 (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans (by dsimp [C]; linarith)
private noncomputable def PowerSeriesGeneratorB.toIoiStructureB
    (G : PowerSeriesGeneratorB) (hdom : G.domain = Set.Ioi 0)
    (prob : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    (hcov_nonneg : ∀ {x}, 0 < x → 0 ≤ covChar x)
    (hprob_eq : ∀ {n k x}, 1 ≤ n → 0 < x → G.prob n k x = prob n k x)
    (hcov_eq : ∀ {x}, 0 < x → G.covChar x = covChar x)
    (hbound : ∀ {n : ℕ} {x : ℝ}, 1 ≤ n → 0 < x →
      ∃ A r c : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 < c ∧
        (∀ x' ∈ Set.Ioo (x / 2) (x + 1), ∀ k : ℕ, prob n k x' ≤ A * r ^ k) ∧
        (∀ x' ∈ Set.Ioo (x / 2) (x + 1), c ≤ covChar x')) :
    StatisticalStructureB :=
  let haux : ∀ {n : ℕ} {x : ℝ}, 1 ≤ n → x ∈ G.domain → ∀ m : ℕ,
      Summable (fun k ↦ prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m) ∧
      HasDerivAt (fun x' ↦ ∑' k, prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m)
        (∑' k, (G.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
          prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1)))) x := by
    intro n x hn hx m; have hx0 : 0 < x := by rwa [hdom] at hx
    obtain ⟨A, r, c, hr0, hr1, hc, hp, hcv⟩ := hbound hn hx0
    exact hasDerivAt_centralMoment_of_geom_bound G hdom hn hx0 hr0 hr1 hc
      (fun hx' ↦ hprob_eq hn (by rwa [hdom] at hx'))
      (fun hx' ↦ hcov_eq (by rwa [hdom] at hx')) hp hcv
  G.toStructureB (by rw [hdom]; exact ⟨1, zero_lt_one⟩) (by rw [hdom]; exact isOpen_Ioi)
    prob covChar (fun hx ↦ hcov_nonneg (by rwa [hdom] at hx))
    (fun hn hx ↦ hprob_eq hn (by rwa [hdom] at hx)) (fun hx ↦ hcov_eq (by rwa [hdom] at hx))
    (fun hn hx m ↦ (haux hn hx m).1) (fun hn hx m ↦ (haux hn hx m).2)

/-! ### Example 1: Binomial Structure (`matstud__6_.tex:201-206`) -/
/-- Power-series generator for Example 1 (`ω(y) = 1 + y`, `y(x) = x / (1 - x)` on `(0, 1)`). -/
noncomputable def binomialGeneratorB : PowerSeriesGeneratorB where
  domain := Set.Ioo 0 1
  coeff k := if k ≤ 1 then 1 else 0; coeff_nonneg k := by split_ifs <;> norm_num
  omega y := 1 + y; omegaDeriv _ := 1
  invParam x := x / (1 - x); invParamDeriv x := ((1 - x) ^ 2)⁻¹
  invParam_pos {x} hx := div_pos hx.1 (sub_pos.mpr hx.2)
  invParamDeriv_ne_zero {x} hx := inv_ne_zero (pow_ne_zero 2 (sub_pos.mpr hx.2).ne')
  hasSum_omega {x} _ := by
    convert (hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq 1 (x / (1 - x))) using 2 with k
    rcases k with _ | _ | k <;> simp
  omega_pos {x} hx := by linarith [div_pos hx.1 (sub_pos.mpr hx.2)]
  hasDerivAt_omega {x} _ := hasDerivAt_one_add (x / (1 - x))
  hasDerivAt_invParam {x} hx := by
    have hd := HasDerivAt.div (hasDerivAt_id x) (hasDerivAt_one_sub x) (sub_pos.mpr hx.2).ne'
    have hf : (id / fun t : ℝ ↦ 1 - t) = fun t : ℝ ↦ t / (1 - t) := rfl
    rw [hf] at hd; convert hd using 1; simp
  inv_eq {x} hx := by
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hom : 1 + x / (1 - x) ≠ 0 := by linarith [div_pos hx.1 (sub_pos.mpr hx.2)]
    field_simp [hx1, hom]; ring

private theorem binomialGeneratorB_nCoeff (n k : ℕ) :
    binomialGeneratorB.nCoeff n k = (n.choose k : ℝ) := by
  refine binomialGeneratorB.nCoeff_eq_of_conv (fun n k ↦ (n.choose k : ℝ))
    (fun k ↦ by rcases k with _ | k <;> simp) (fun n k ↦ ?_) n k
  dsimp [binomialGeneratorB]; rcases k with _ | k; · simp
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
      simp at hi; simp [show ¬ k + 1 - i ≤ 1 by omega]), zero_add]
  simp [Nat.choose_succ_succ]
private theorem binomialGeneratorB_prob_formula {n k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binomialGeneratorB.prob n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  rw [PowerSeriesGeneratorB.prob_def, binomialGeneratorB_nCoeff]; dsimp [binomialGeneratorB]
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  rw [show 1 + x / (1 - x) = (1 - x)⁻¹ by field_simp [hx1]; ring, inv_pow, div_inv_eq_mul, div_pow]
  by_cases hkn : k ≤ n
  · rw [show (1 - x) ^ n = (1 - x) ^ k * (1 - x) ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    field_simp [hx1]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]
private theorem binomialGeneratorB_cov_formula {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binomialGeneratorB.covChar x = x * (1 - x) := by
  rw [PowerSeriesGeneratorB.covChar_def]; dsimp [binomialGeneratorB]
  field_simp [(sub_pos.mpr hx.2).ne']

/-- Example 1: Binomial statistical structure **B** on `(0, 1)` (`matstud__6_.tex:201-206`). -/
noncomputable def binomialStructureB : StatisticalStructureB :=
  binomialGeneratorB.toStructureB ⟨1 / 2, by change (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1; norm_num⟩
    isOpen_Ioo (fun n k x ↦ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) (fun x ↦ x * (1 - x))
    (fun hx ↦ mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
    (fun _ hx ↦ binomialGeneratorB_prob_formula hx) (fun hx ↦ binomialGeneratorB_cov_formula hx)
    (fun {n x} _ _ _ ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (by simp at hk; omega : n < k)])
    (fun {n x} _ hx m ↦ by
      let f : ℕ → ℝ → ℝ := fun k x' ↦
        (n.choose k : ℝ) * x' ^ k * (1 - x') ^ (n - k) * ((k : ℝ) - (n : ℝ) * x') ^ m
      have hvan : ∀ (x' : ℝ) {k : ℕ}, k ∉ Finset.range (n + 1) → f k x' = 0 := fun x' k hk ↦ by
        dsimp [f]; simp [Nat.choose_eq_zero_of_lt (by simp at hk; omega : n < k)]
      change HasDerivAt (fun x' ↦ ∑' k, f k x') _ x
      rw [show (fun x' ↦ ∑' k, f k x') = fun x' ↦ ∑ k ∈ Finset.range (n + 1), f k x' from
          funext fun x' ↦ tsum_eq_sum fun k hk ↦ hvan x' hk,
        tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
          rw [PowerSeriesGeneratorB.probDeriv_def, binomialGeneratorB_nCoeff,
            Nat.choose_eq_zero_of_lt (by simp at hk; omega : n < k)]; simp]
      refine HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_momentTerm_of_prob
        (prob := fun n j x' ↦ (n.choose j : ℝ) * x' ^ j * (1 - x') ^ (n - j)) (fun j ↦ ?_) k
      refine (binomialGeneratorB.hasDerivAt_prob n j hx).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with x' hx'
      exact (binomialGeneratorB_prob_formula hx').symm)

/-- Equivalence of `binomialGeneratorB` and `binomialStructureB` on `(0, 1)`. -/
theorem binomialGeneratorB_eq {n k : ℕ} {x : ℝ} (_hn : 1 ≤ n) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binomialGeneratorB.prob n k x = binomialStructureB.prob n k x ∧
      binomialGeneratorB.covChar x = binomialStructureB.covChar x :=
  ⟨binomialGeneratorB_prob_formula hx, binomialGeneratorB_cov_formula hx⟩
/-! ### Example 2: Poisson Structure (`matstud__6_.tex:209-213`) -/
/-- Power-series generator for Example 2 (`ω(y) = e^y`, `y(x) = x` on `(0, ∞)`). -/
noncomputable def poissonGeneratorB : PowerSeriesGeneratorB where
  domain := Set.Ioi 0
  coeff k := (k.factorial : ℝ)⁻¹; coeff_nonneg _ := by positivity
  omega y := Real.exp y; omegaDeriv y := Real.exp y
  invParam x := x; invParamDeriv _ := 1
  invParam_pos hx := hx; invParamDeriv_ne_zero _ := one_ne_zero
  hasSum_omega {x} _ := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x; rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1; ext k; simp [div_eq_mul_inv, mul_comm]
  omega_pos {x} _ := Real.exp_pos x; hasDerivAt_omega {x} _ := Real.hasDerivAt_exp x
  hasDerivAt_invParam {x} _ := hasDerivAt_id x
  inv_eq {x} _ := by rw [div_self (Real.exp_ne_zero x), mul_one]

private theorem poissonGeneratorB_nCoeff (n k : ℕ) :
    poissonGeneratorB.nCoeff n k = (n : ℝ) ^ k / (k.factorial : ℝ) := by
  refine poissonGeneratorB.nCoeff_eq_of_conv (fun n k ↦ (n : ℝ) ^ k / (k.factorial : ℝ))
    (fun k ↦ by rcases k with _ | k <;> simp) (fun n k ↦ ?_) n k
  dsimp [poissonGeneratorB]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hbinom := add_pow (n : ℝ) 1 k; simp only [one_pow, mul_one] at hbinom
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (n : ℝ) ^ i / (i.factorial : ℝ) * ((k - i).factorial : ℝ)⁻¹ =
        (k.factorial : ℝ)⁻¹ * ((n : ℝ) ^ i * (k.choose i : ℝ)) := by
    intro i hi
    have hfac : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))]
    linear_combination (n : ℝ) ^ i * hfac.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hbinom, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_comm]
private theorem poissonGeneratorB_prob_formula (n k : ℕ) (x : ℝ) :
    poissonGeneratorB.prob n k x =
      Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k / (k.factorial : ℝ) := by
  rw [PowerSeriesGeneratorB.prob_def, poissonGeneratorB_nCoeff]; dsimp [poissonGeneratorB]
  rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
private theorem poissonGeneratorB_cov_formula (x : ℝ) : poissonGeneratorB.covChar x = x := by
  rw [PowerSeriesGeneratorB.covChar_def]; dsimp [poissonGeneratorB]; exact div_one x
private theorem pow_div_factorial_le_geom {M : ℝ} (hM : 1 ≤ M) (k : ℕ) :
    M ^ k / (k.factorial : ℝ) ≤ (2 * M) ^ (Nat.ceil (2 * M)) * (1 / 2 : ℝ) ^ k := by
  let N : ℕ := Nat.ceil (2 * M); have hN : 2 * M ≤ (N : ℝ) := Nat.le_ceil _
  have hbase : ∀ j ≤ N, M ^ j / (j.factorial : ℝ) ≤ (2 * M) ^ N * (1 / 2 : ℝ) ^ j := fun j hj ↦ by
    calc M ^ j / (j.factorial : ℝ) ≤ M ^ j :=
          div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos j))
      _ = (2 * M) ^ j * (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; congr 1; ring
      _ ≤ (2 * M) ^ N * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by positivity)
  induction k with | zero => exact hbase 0 (Nat.zero_le N) | succ k ih =>
    by_cases hk : k + 1 ≤ N; · exact hbase (k + 1) hk
    · have hk1 : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hstep : M / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      calc M ^ (k + 1) / ((k + 1).factorial : ℝ)
          = (M / ((k + 1 : ℕ) : ℝ)) * (M ^ k / (k.factorial : ℝ)) := by
            rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 * M) ^ N * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul hstep ih (by positivity) (by norm_num)
        _ = (2 * M) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

/-- Example 2: Poisson statistical structure **B** on `(0, ∞)` (`matstud__6_.tex:209-213`). -/
noncomputable def poissonStructureB : StatisticalStructureB :=
  poissonGeneratorB.toIoiStructureB rfl
    (fun n k x ↦ Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k / (k.factorial : ℝ))
    (fun x ↦ x) (fun hx ↦ hx.le)
    (fun _ _ ↦ poissonGeneratorB_prob_formula _ _ _) (fun _ ↦ poissonGeneratorB_cov_formula _)
    (fun {n x} _ hx ↦ by
      let M : ℝ := (n : ℝ) * (x + 1) + 1; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hM : 1 ≤ M := (by dsimp [M]; nlinarith)
      refine ⟨(2 * M) ^ (Nat.ceil (2 * M)), 1 / 2, x / 2,
        by norm_num, by norm_num, half_pos hx, fun x' hx' k ↦ ?_, fun _ hx' ↦ hx'.1.le⟩
      have hx'0 : 0 < x' := lt_trans (half_pos hx) hx'.1
      have hexp1 : Real.exp (-(n : ℝ) * x') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnx : (n : ℝ) * x' ≤ M := (by dsimp [M]; nlinarith [hx'.2])
      have hnum : Real.exp (-(n : ℝ) * x') * ((n : ℝ) * x') ^ k ≤ M ^ k := by
        simpa [one_mul] using mul_le_mul hexp1 (pow_le_pow_left₀ (by positivity) hnx k)
          (by positivity) zero_le_one
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (pow_div_factorial_le_geom hM k))

/-- Equivalence of `poissonGeneratorB` and `poissonStructureB` on `(0, ∞)`. -/
theorem poissonGeneratorB_eq {n k : ℕ} {x : ℝ} (_hn : 1 ≤ n) (_hx : x ∈ Set.Ioi (0 : ℝ)) :
    poissonGeneratorB.prob n k x = poissonStructureB.prob n k x ∧
      poissonGeneratorB.covChar x = poissonStructureB.covChar x :=
  ⟨poissonGeneratorB_prob_formula n k x, poissonGeneratorB_cov_formula x⟩
/-! ### Example 3: Negative Binomial Structure (`matstud__6_.tex:216-220`) -/
private theorem div_one_add_lt_one {x : ℝ} (hx : 0 < x) : x / (1 + x) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)
/-- Power-series generator for Example 3 (`ω(y) = (1 - y)⁻¹`, `y(x) = x / (1 + x)` on `(0, ∞)`). -/
noncomputable def negBinomialGeneratorB : PowerSeriesGeneratorB where
  domain := Set.Ioi 0
  coeff _ := 1; coeff_nonneg _ := zero_le_one
  omega y := (1 - y)⁻¹; omegaDeriv y := ((1 - y) ^ 2)⁻¹
  invParam x := x / (1 + x); invParamDeriv x := ((1 + x) ^ 2)⁻¹
  invParam_pos {x} (hx : 0 < x) := by positivity
  invParamDeriv_ne_zero {x} (hx : 0 < x) := by positivity
  hasSum_omega {x} (hx : 0 < x) := by
    simpa using hasSum_geometric_of_lt_one (by positivity) (div_one_add_lt_one hx)
  omega_pos hx := inv_pos.mpr (sub_pos.mpr (div_one_add_lt_one hx))
  hasDerivAt_omega {x} hx := by
    convert HasDerivAt.inv (hasDerivAt_one_sub (x / (1 + x)))
      (sub_pos.mpr (div_one_add_lt_one hx)).ne' using 1; ring
  hasDerivAt_invParam {x} (hx : 0 < x) := by
    have hd := HasDerivAt.div (hasDerivAt_id x) (hasDerivAt_one_add x) (by linarith : 1 + x ≠ 0)
    have hf : (id / fun t : ℝ ↦ 1 + t) = fun t : ℝ ↦ t / (1 + t) := rfl
    rw [hf] at hd; convert hd using 1; simp
  inv_eq {x} (hx : 0 < x) := by
    have hx1 : 1 + x ≠ 0 := (by linarith)
    rw [show 1 - x / (1 + x) = (1 + x)⁻¹ by field_simp [hx1]; ring]; field_simp [hx1]

private theorem negBinomial_choose_sum (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (n + i - 1).choose i = (n + k).choose k := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, ih, show n + (k + 1) - 1 = n + k by omega,
      show n + (k + 1) = (n + k) + 1 by omega, Nat.choose_succ_succ, add_comm]
private theorem negBinomialGeneratorB_nCoeff (n k : ℕ) :
    negBinomialGeneratorB.nCoeff n k = ((n + k - 1).choose k : ℝ) := by
  refine negBinomialGeneratorB.nCoeff_eq_of_conv (fun n k ↦ ((n + k - 1).choose k : ℝ))
    (fun k ↦ by rcases k with _ | k <;> simp) (fun n k ↦ ?_) n k
  dsimp [negBinomialGeneratorB]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [mul_one, ← Nat.cast_sum, negBinomial_choose_sum, show n + 1 + k - 1 = n + k by omega]
private theorem negBinomialGeneratorB_prob_formula {n k : ℕ} {x : ℝ} (hx : 0 < x) :
    negBinomialGeneratorB.prob n k x =
      ((n + k - 1).choose k : ℝ) * x ^ k * ((1 + x) ^ (n + k))⁻¹ := by
  rw [PowerSeriesGeneratorB.prob_def, negBinomialGeneratorB_nCoeff]; dsimp [negBinomialGeneratorB]
  have hx1 : 1 + x ≠ 0 := (by linarith)
  rw [show (1 - x / (1 + x))⁻¹ = 1 + x by field_simp [hx1]; ring, div_pow, pow_add]
  field_simp [hx1]
private theorem negBinomialGeneratorB_cov_formula {x : ℝ} (hx : 0 < x) :
    negBinomialGeneratorB.covChar x = x * (1 + x) := by
  rw [PowerSeriesGeneratorB.covChar_def]; dsimp [negBinomialGeneratorB]
  field_simp [(show 1 + x ≠ 0 by linarith)]
private theorem choose_add_le_pow (n k : ℕ) :
    ((n + k - 1).choose k : ℝ) ≤ (n : ℝ) ^ n * ((k : ℝ) + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · rcases k with _ | k <;> simp
  have hsymm : (n + k - 1).choose k = (n + k - 1).choose (n - 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ n + k - 1)]; congr 1; omega
  have hle1 : ((n + k - 1).choose (n - 1) : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ (n - 1) := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hle2 : ((n + k : ℕ) : ℝ) ^ (n - 1) ≤ ((n + k : ℕ) : ℝ) ^ n :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n + k by omega)) (by omega)
  have hle3 : ((n + k : ℕ) : ℝ) ≤ (n : ℝ) * ((k : ℝ) + 1) := by
    push_cast; nlinarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn,
      show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  rw [hsymm]; exact (hle1.trans hle2).trans
    ((pow_le_pow_left₀ (by positivity) hle3 n).trans_eq (mul_pow _ _ _))

/-- Example 3: Negative Binomial statistical structure **B** on `(0, ∞)`
(`matstud__6_.tex:216-220`). -/
noncomputable def negBinomialStructureB : StatisticalStructureB :=
  negBinomialGeneratorB.toIoiStructureB rfl
    (fun n k x ↦ ((n + k - 1).choose k : ℝ) * x ^ k * ((1 + x) ^ (n + k))⁻¹)
    (fun x ↦ x * (1 + x)) (fun {x} (hx : 0 < x) ↦ by positivity)
    (fun _ hx ↦ negBinomialGeneratorB_prob_formula hx)
    (fun hx ↦ negBinomialGeneratorB_cov_formula hx)
    (fun {n x} _ hx ↦ by
      let r₀ : ℝ := (x + 1) / (x + 2); have hr₀0 : 0 < r₀ := div_pos (by linarith) (by linarith)
      have hr₀1 : r₀ < 1 := (by rw [div_lt_one (by linarith)]; linarith); let r : ℝ := (r₀ + 1) / 2
      have hrpos : 0 < r := (by dsimp [r]; linarith); have hr1 : r < 1 := (by dsimp [r]; linarith)
      let q : ℝ := r₀ / r; have hq0 : 0 ≤ q := div_nonneg hr₀0.le hrpos.le
      have hq1 : q < 1 := (by rw [div_lt_one hrpos]; dsimp [r]; linarith)
      have hsumm_q := summable_add_one_pow_mul_geometric hq0 hq1 n
      refine ⟨(n : ℝ) ^ n * (∑' j : ℕ, ((j : ℝ) + 1) ^ n * q ^ j), r, (x / 2) * (1 + x / 2),
        hrpos.le, hr1, by positivity, fun x' hx' k ↦ ?_,
        fun x' hx' ↦ by nlinarith [hx'.1, half_pos hx]⟩
      have hx'0 : 0 < x' := lt_trans (half_pos hx) hx'.1
      have hy_le : x' / (1 + x') ≤ r₀ := by
        dsimp [r₀]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hx'.2]
      have hinv1 : ((1 + x') ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      calc ((n + k - 1).choose k : ℝ) * x' ^ k * ((1 + x') ^ (n + k))⁻¹
          = ((n + k - 1).choose k : ℝ) * (x' / (1 + x')) ^ k * ((1 + x') ^ n)⁻¹ := by
            rw [div_pow, pow_add]; field_simp [(show 1 + x' ≠ 0 by linarith)]
        _ ≤ ((n + k - 1).choose k : ℝ) * r₀ ^ k * 1 := by gcongr
        _ = ((n + k - 1).choose k : ℝ) * q ^ k * r ^ k := by
            rw [show r₀ ^ k = q ^ k * r ^ k by
              rw [← mul_pow]; congr 1; exact (div_mul_cancel₀ _ hrpos.ne').symm]; ring
        _ ≤ ((n : ℝ) ^ n * ((k : ℝ) + 1) ^ n) * q ^ k * r ^ k := by
            gcongr; exact choose_add_le_pow n k
        _ = (n : ℝ) ^ n * (((k : ℝ) + 1) ^ n * q ^ k) * r ^ k := by ring
        _ ≤ _ := by gcongr; exact hsumm_q.le_tsum k fun j _ ↦ by positivity)

/-- Equivalence of `negBinomialGeneratorB` and `negBinomialStructureB` on `(0, ∞)`. -/
theorem negBinomialGeneratorB_eq {n k : ℕ} {x : ℝ} (_hn : 1 ≤ n) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    negBinomialGeneratorB.prob n k x = negBinomialStructureB.prob n k x ∧
      negBinomialGeneratorB.covChar x = negBinomialStructureB.covChar x :=
  ⟨negBinomialGeneratorB_prob_formula hx, negBinomialGeneratorB_cov_formula hx⟩
/-! ### Example 4: Catalan Structure (`matstud__6_.tex:223-235`) -/
private theorem catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h1 := Nat.le_mul_of_pos_left (catalan k) (Nat.succ_pos k)
  rw [succ_mul_catalan_eq_centralBinom] at h1
  exact (Nat.cast_le.mpr (h1.trans (Nat.choose_le_two_pow (2 * k) k))).trans_eq
    (by push_cast; rw [pow_mul]; norm_num)
private theorem catalan_quarter_telescope (k : ℕ) :
    (catalan k : ℝ) * (1 / 4 : ℝ) ^ k =
      2 * (((2 * k).choose k : ℝ) / (4 : ℝ) ^ k -
        ((2 * (k + 1)).choose (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
  have hcat : ((k : ℝ) + 1) * (catalan k : ℝ) = ((2 * k).choose k : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have hcb : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have h := Nat.succ_mul_centralBinom_succ k; simp only [Nat.centralBinom] at h; exact_mod_cast h
  have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := (by rw [← mul_pow]; norm_num)
  rw [show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by rw [pow_succ']]
  field_simp [pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
  exact mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) (by
    linear_combination 4 * ((1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k) * hcat +
      4 * ((2 * k).choose k : ℝ) * h4 + 2 * hcb)
private theorem hasSum_catalan_of_lt_quarter {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 4) :
    HasSum (fun k : ℕ ↦ (catalan k : ℝ) * y ^ k) ((1 - Real.sqrt (1 - 4 * y)) / (2 * y)) := by
  have hsumm : Summable (fun k : ℕ ↦ (catalan k : ℝ) * y ^ k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ (mul_le_mul_of_nonneg_right (catalan_le_four_pow k) (pow_nonneg hy0.le k)).trans_eq
        (mul_pow 4 y k).symm) (summable_geometric_of_lt_one (by linarith) (by linarith))
  let S : ℝ := ∑' k : ℕ, (catalan k : ℝ) * y ^ k; have hS_hasSum := hsumm.hasSum
  have hS_le_two : S ≤ 2 := by
    refine le_of_tendsto hS_hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
    calc ∑ k ∈ Finset.range N, (catalan k : ℝ) * y ^ k
        ≤ ∑ k ∈ Finset.range N, (catalan k : ℝ) * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ by gcongr
      _ = 2 * (1 - ((2 * N).choose N : ℝ) / (4 : ℝ) ^ N) := by
          simp_rw [catalan_quarter_telescope]; rw [← Finset.mul_sum, Finset.sum_range_sub']; simp
      _ ≤ 2 := by nlinarith [show 0 ≤ ((2 * N).choose N : ℝ) / (4 : ℝ) ^ N by positivity]
  have hprod := Summable.mul_of_nonneg hsumm hsumm (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let e : (Σ k : ℕ, Finset.antidiagonal k) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1, invFun := fun q ↦ ⟨q.1 + q.2, ⟨q, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := by rintro ⟨k, ⟨⟨a, b⟩, h⟩⟩; obtain rfl := Finset.mem_antidiagonal.mp h; rfl
      right_inv := fun _ ↦ rfl }
  have hanti : HasSum (fun k : ℕ ↦ (catalan (k + 1) : ℝ) * y ^ k) (S * S) := by
    convert ((Equiv.hasSum_iff e).mpr (hS_hasSum.mul hS_hasSum hprod)).sigma
      fun _ ↦ hasSum_fintype _ using 1
    ext k; rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpow : y ^ k = y ^ (p.1.1 + p.1.2) :=
      congrArg (y ^ ·) (Finset.mem_antidiagonal.mp p.2).symm
    dsimp [e]; rw [Nat.cast_mul, hpow, pow_add]; ring
  have hshift : HasSum (fun k : ℕ ↦ (catalan (k + 1) : ℝ) * y ^ (k + 1)) (S - 1) := by
    simpa [Finset.sum_range_one, catalan_zero] using (hasSum_nat_add_iff' 1).mpr hS_hasSum
  have hshift2 : HasSum (fun k : ℕ ↦ (catalan (k + 1) : ℝ) * y ^ (k + 1)) (y * (S * S)) := by
    convert hanti.mul_left y using 1; ext k; rw [pow_succ']; ring
  have hquad : S - 1 = y * (S * S) := hshift.unique hshift2
  have hdisc : (2 * y * S - 1) ^ 2 = (Real.sqrt (1 - 4 * y)) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; linear_combination -4 * y * hquad
  have hneg : 2 * y * S - 1 ≤ 0 := (by nlinarith)
  have hroot : 2 * y * S - 1 = -Real.sqrt (1 - 4 * y) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hdisc).resolve_left
      (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - 4 * y)])
  rwa [← (show S = (1 - Real.sqrt (1 - 4 * y)) / (2 * y) by
    field_simp [(show 2 * y ≠ 0 by linarith)]; linarith)]
private theorem catalan_invParam_identities {x : ℝ} (hx : 0 < x) :
    0 < x * (1 + x) / (1 + 2 * x) ^ 2 ∧ x * (1 + x) / (1 + 2 * x) ^ 2 < 1 / 4 ∧
    1 - 4 * (x * (1 + x) / (1 + 2 * x) ^ 2) = (1 / (1 + 2 * x)) ^ 2 ∧
    Real.sqrt (1 - 4 * (x * (1 + x) / (1 + 2 * x) ^ 2)) = 1 / (1 + 2 * x) ∧
    (1 - Real.sqrt (1 - 4 * (x * (1 + x) / (1 + 2 * x) ^ 2))) /
      (2 * (x * (1 + x) / (1 + 2 * x) ^ 2)) = (1 + 2 * x) / (1 + x) := by
  have h12x : 0 < 1 + 2 * x := (by linarith); have h1x : 0 < 1 + x := (by linarith)
  have h14y : 1 - 4 * (x * (1 + x) / (1 + 2 * x) ^ 2) = (1 / (1 + 2 * x)) ^ 2 := by
    field_simp [h12x.ne']; ring
  have hsqrt : Real.sqrt (1 - 4 * (x * (1 + x) / (1 + 2 * x) ^ 2)) = 1 / (1 + 2 * x) := by
    rw [h14y, Real.sqrt_sq (by positivity)]
  have hlt : x * (1 + x) / (1 + 2 * x) ^ 2 < 1 / 4 := by
    linarith [show 0 < (1 / (1 + 2 * x)) ^ 2 by positivity]
  exact ⟨by positivity, hlt, h14y, hsqrt,
    by rw [hsqrt]; field_simp [hx.ne', h1x.ne', h12x.ne']; ring⟩
/-- Power-series generator for Example 4 (`ω(y) = (1 - √(1 - 4y)) / (2y)`,
`y(x) = x(1 + x) / (1 + 2x)^2` on `(0, ∞)`). -/
noncomputable def catalanGeneratorB : PowerSeriesGeneratorB where
  domain := Set.Ioi 0
  coeff k := (catalan k : ℝ); coeff_nonneg _ := Nat.cast_nonneg _
  omega y := (1 - Real.sqrt (1 - 4 * y)) / (2 * y)
  omegaDeriv y := (1 - 2 * y - Real.sqrt (1 - 4 * y)) / (2 * y ^ 2 * Real.sqrt (1 - 4 * y))
  invParam x := x * (1 + x) / (1 + 2 * x) ^ 2
  invParamDeriv x := ((1 + 2 * x) ^ 3)⁻¹
  invParam_pos {x} hx := (catalan_invParam_identities hx).1
  invParamDeriv_ne_zero {x} (hx : 0 < x) := by positivity
  hasSum_omega {x} hx := hasSum_catalan_of_lt_quarter
    (catalan_invParam_identities hx).1 (catalan_invParam_identities hx).2.1
  omega_pos {x} (hx : 0 < x) := by rw [(catalan_invParam_identities hx).2.2.2.2]; positivity
  hasDerivAt_omega {x} (hx : 0 < x) := by
    obtain ⟨hy0, hy1, _, _, _⟩ := catalan_invParam_identities hx
    set y : ℝ := x * (1 + x) / (1 + 2 * x) ^ 2
    have h14y : 1 - 4 * y ≠ 0 := (by linarith)
    have hs_ne : Real.sqrt (1 - 4 * y) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.sqrt (1 - 4 * t))
        (-(1 / (2 * Real.sqrt (1 - 4 * y)) * (-4))) y := by
      have h := (hasDerivAt_const y (1 : ℝ)).sub
        ((Real.hasDerivAt_sqrt h14y).comp y (hasDerivAt_sub_mul 1 4 y))
      have hf : ((fun _ : ℝ ↦ (1 : ℝ)) - ((fun s ↦ Real.sqrt s) ∘ fun t ↦ 1 - 4 * t)) =
          fun t : ℝ ↦ 1 - Real.sqrt (1 - 4 * t) := rfl
      rw [hf, zero_sub] at h; exact h
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      convert hasDerivAt_affine 0 2 y using 1; ext t; ring
    have hd := HasDerivAt.div hnum hden (by linarith : 2 * y ≠ 0)
    have hf : ((fun t : ℝ ↦ 1 - Real.sqrt (1 - 4 * t)) / fun t : ℝ ↦ 2 * t) =
        fun t : ℝ ↦ (1 - Real.sqrt (1 - 4 * t)) / (2 * t) := rfl
    rw [hf] at hd; convert hd using 1
    have hsq : Real.sqrt (1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt (by linarith)
    refine mul_left_cancel₀ hs_ne ?_
    calc Real.sqrt (1 - 4 * y) * ((1 - 2 * y - Real.sqrt (1 - 4 * y)) /
          (2 * y ^ 2 * Real.sqrt (1 - 4 * y)))
        = (2 * y - Real.sqrt (1 - 4 * y) + Real.sqrt (1 - 4 * y) ^ 2) / (2 * y ^ 2) := by
            rw [hsq]; field_simp [hy0.ne', hs_ne]; ring
      _ = Real.sqrt (1 - 4 * y) * ((-(1 / (2 * Real.sqrt (1 - 4 * y)) * (-4)) * (2 * y) -
            (1 - Real.sqrt (1 - 4 * y)) * 2) / (2 * y) ^ 2) := by
            field_simp [hy0.ne', hs_ne]
            have hss : Real.sqrt (1 - y * 4) * (Real.sqrt (1 - y * 4))⁻¹ = 1 :=
              mul_inv_cancel₀ (by simpa [mul_comm] using hs_ne)
            linear_combination -4 * y * hss
  hasDerivAt_invParam {x} (hx : 0 < x) := by
    have h12x : 1 + 2 * x ≠ 0 := (by linarith)
    have hnum : HasDerivAt (fun t : ℝ ↦ t * (1 + t)) (1 * (1 + x) + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_one_add x)
    have hd := HasDerivAt.div hnum ((hasDerivAt_affine 1 2 x).pow 2) (pow_ne_zero 2 h12x)
    have hf : ((fun t : ℝ ↦ t * (1 + t)) / (fun t : ℝ ↦ 1 + 2 * t) ^ 2) =
        fun t : ℝ ↦ t * (1 + t) / (1 + 2 * t) ^ 2 := rfl
    rw [hf] at hd; convert hd using 1; dsimp; field_simp [h12x]; ring
  inv_eq {x} (hx : 0 < x) := by
    obtain ⟨_, _, _, hsqrt, homega⟩ := catalan_invParam_identities hx
    set y : ℝ := x * (1 + x) / (1 + 2 * x) ^ 2; rw [homega, hsqrt]; dsimp [y]
    field_simp [hx.ne', (show 1 + x ≠ 0 by linarith), (show 1 + 2 * x ≠ 0 by linarith)]; ring

private noncomputable def catalanBallot (n k : ℕ) : ℝ :=
  ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ)
private theorem catalanBallot_zero {n : ℕ} (hn : 1 ≤ n) : catalanBallot n 0 = 1 := by
  dsimp [catalanBallot]; simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
private theorem catalanBallot_one (k : ℕ) : catalanBallot 1 k = (catalan k : ℝ) := by
  dsimp [catalanBallot]
  have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
  have hcat := succ_mul_catalan_eq_centralBinom k; simp only [Nat.centralBinom] at hcat
  have hnat : (2 * k + 1).choose k = (2 * k + 1) * catalan k :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by
      have h1 := Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsymm, ← h1, ← hcat, Nat.succ_eq_add_one]; ring)
  rw [hnat]; push_cast; field_simp [(show 2 * (k : ℝ) + 1 ≠ 0 by positivity)]
private theorem catalanBallot_one_succ (m : ℕ) : catalanBallot 1 (m + 1) = catalanBallot 2 m := by
  dsimp [catalanBallot]
  have h1 : (((m + 1) * ((2 * m + 2) + 1).choose (m + 1) : ℕ) : ℝ) =
      ((((2 * m + 2) + 1) * (2 * m + 2).choose m : ℕ) : ℝ) :=
    congrArg Nat.cast (by linarith [Nat.add_one_mul_choose_eq (2 * m + 2) m])
  rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]; push_cast at h1 ⊢
  field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity), (show 2 * (m : ℝ) + 2 + 1 ≠ 0 by positivity)]
  linarith
private theorem catalanBallot_rec {n m : ℕ} (hn : 1 ≤ n) :
    catalanBallot (n + 1) (m + 1) = catalanBallot n (m + 1) + catalanBallot (n + 2) m := by
  dsimp [catalanBallot]; let N : ℕ := 2 * m + n + 1
  have hrel1 : (((m + 1) * (N + 2).choose (m + 1) : ℕ) : ℝ) =
      (((N + 2) * (N + 1).choose m : ℕ) : ℝ) :=
    congrArg Nat.cast (by linarith [Nat.add_one_mul_choose_eq (N + 1) m])
  have hrel2 : (((m + 1) * (N + 1).choose (m + 1) : ℕ) : ℝ) =
      ((((N + 1) - m) * (N + 1).choose m : ℕ) : ℝ) :=
    congrArg Nat.cast (by linarith [Nat.choose_succ_right_eq (N + 1) m])
  have hsN : (N + 1) - m = m + n + 2 :=
    Nat.sub_eq_of_eq_add (by change (2 * m + n + 1) + 1 = m + n + 2 + m; ring)
  rw [hsN] at hrel2; rw [show 2 * (m + 1) + (n + 1) = N + 2 by dsimp [N]; omega,
    show 2 * (m + 1) + n = N + 1 by dsimp [N]; omega,
    show 2 * m + (n + 2) = N + 1 by dsimp [N]; omega]
  have hN_val : (N : ℝ) = 2 * (m : ℝ) + (n : ℝ) + 1 := (by dsimp [N]; push_cast; ring)
  push_cast at hrel1 hrel2 ⊢; rw [hN_val] at hrel1
  field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity),
    (show 2 * (m : ℝ) + (n : ℝ) + 2 ≠ 0 by positivity),
    (show 2 * (m : ℝ) + (n : ℝ) + 3 ≠ 0 by positivity)]
  exact mul_left_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0) (by
    linear_combination
      ((n : ℝ) + 1) * (2 * ((m : ℝ) + 1) + (n : ℝ)) * (2 * (m : ℝ) + ((n : ℝ) + 2)) * hrel1 -
      ((n : ℝ) * (2 * ((m : ℝ) + 1) + ((n : ℝ) + 1)) * (2 * (m : ℝ) + ((n : ℝ) + 2))) * hrel2)
private theorem catalanBallot_conv_left : ∀ (k n : ℕ), 1 ≤ n →
    ∑ i ∈ Finset.range (k + 1), catalanBallot 1 i * catalanBallot n (k - i) =
      catalanBallot (n + 1) k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hn; rcases k with _ | k; · simp [catalanBallot_zero hn,
      catalanBallot_zero (show 1 ≤ n + 1 by omega), catalanBallot_zero le_rfl]
    rw [Finset.sum_range_succ', Nat.sub_zero, catalanBallot_zero le_rfl, one_mul]
    have hterm1 : ∀ i ∈ Finset.range (k + 1),
        catalanBallot 1 (i + 1) * catalanBallot n (k + 1 - (i + 1)) =
          (∑ j ∈ Finset.range (i + 1), catalanBallot 1 j * catalanBallot 1 (i - j)) *
            catalanBallot n (k - i) := by
      intro i hi; have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.add_sub_add_right, catalanBallot_one_succ, ← ih i (by omega) 1 le_rfl]
    rw [Finset.sum_congr rfl hterm1]
    have hswap : (∑ i ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (i + 1), catalanBallot 1 j * catalanBallot 1 (i - j)) *
            catalanBallot n (k - i)) =
        ∑ j ∈ Finset.range (k + 1), catalanBallot 1 j *
          ∑ i ∈ Finset.range (k - j + 1), catalanBallot 1 i * catalanBallot n (k - j - i) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; exact ⟨by omega, by omega⟩
      · rcases p with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_range] at hp
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · rcases q with ⟨j, i⟩; exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp
        rw [show k - p.2 - (p.1 - p.2) = k - p.1 by omega]; ring
    have hinner : ∀ j ∈ Finset.range (k + 1), catalanBallot 1 j *
        (∑ i ∈ Finset.range (k - j + 1), catalanBallot 1 i * catalanBallot n (k - j - i)) =
        catalanBallot 1 j * catalanBallot (n + 1) (k - j) :=
      fun j _ ↦ congrArg (catalanBallot 1 j * ·) (ih (k - j) (by omega) n hn)
    rw [hswap, Finset.sum_congr rfl hinner, ih k (by omega) (n + 1) (by omega),
      catalanBallot_rec hn, show n + 1 + 1 = n + 2 by omega, add_comm]

/-- Closed-form `n`-fold Catalan convolution coefficients
`b_k = (n / (2k + n)) C_{2k + n}^k` for `1 ≤ n` (`matstud__6_.tex:229`). -/
theorem catalanGeneratorB_nCoeff {n k : ℕ} (hn : 1 ≤ n) :
    catalanGeneratorB.nCoeff n k =
      ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ) := by
  change catalanGeneratorB.nCoeff n k = catalanBallot n k
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rw [PowerSeriesGeneratorB.nCoeff_succ]; simp_rw [PowerSeriesGeneratorB.nCoeff_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_eq_zero (fun i _ ↦ by simp), zero_add]; dsimp [catalanGeneratorB]
    simp [catalanBallot_one]
  | succ n hn ih =>
    rw [PowerSeriesGeneratorB.nCoeff_succ]; simp_rw [ih]; dsimp [catalanGeneratorB]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp_rw [← catalanBallot_one]
    rw [← Finset.sum_range_reflect (fun i ↦ catalanBallot n i * catalanBallot 1 (k - i))]
    have href : (∑ j ∈ Finset.range (k + 1),
          catalanBallot n (k + 1 - 1 - j) * catalanBallot 1 (k - (k + 1 - 1 - j))) =
        ∑ j ∈ Finset.range (k + 1), catalanBallot 1 j * catalanBallot n (k - j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Nat.add_sub_cancel,
        Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]
    rw [href]; exact catalanBallot_conv_left k n hn

private theorem catalanGeneratorB_prob_formula {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : 0 < x) :
    catalanGeneratorB.prob n k x =
      ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ) *
        x ^ k * (1 + x) ^ (n + k) * ((1 + 2 * x) ^ (n + 2 * k))⁻¹ := by
  rw [PowerSeriesGeneratorB.prob_def, catalanGeneratorB_nCoeff hn]
  have homega := (catalan_invParam_identities hx).2.2.2.2; dsimp [catalanGeneratorB] at homega ⊢
  rw [homega, div_pow, mul_pow, div_pow, ← pow_mul, pow_add (1 + x) n k,
    pow_add (1 + 2 * x) n (2 * k)]
  field_simp [(show 1 + x ≠ 0 by linarith), (show 1 + 2 * x ≠ 0 by linarith)]
private theorem catalanGeneratorB_cov_formula {x : ℝ} (hx : 0 < x) :
    catalanGeneratorB.covChar x = x * (1 + x) * (1 + 2 * x) := by
  rw [PowerSeriesGeneratorB.covChar_def]; dsimp [catalanGeneratorB]
  field_simp [(show 1 + 2 * x ≠ 0 by linarith)]

/-- Example 4: Catalan statistical structure **B** on `(0, ∞)` (`matstud__6_.tex:223-235`). -/
noncomputable def catalanStructureB : StatisticalStructureB :=
  catalanGeneratorB.toIoiStructureB rfl
    (fun n k x ↦ ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ) *
      x ^ k * (1 + x) ^ (n + k) * ((1 + 2 * x) ^ (n + 2 * k))⁻¹)
    (fun x ↦ x * (1 + x) * (1 + 2 * x)) (fun {x} (hx : 0 < x) ↦ by positivity)
    (fun hn hx ↦ catalanGeneratorB_prob_formula hn hx) (fun hx ↦ catalanGeneratorB_cov_formula hx)
    (fun {n x} _ hx ↦ by
      let r : ℝ := 1 - 1 / (2 * x + 3) ^ 2
      have hr0 : 0 ≤ r := by dsimp [r]; linarith [(div_le_one_of_le₀
        (one_le_pow₀ (by linarith : 1 ≤ 2 * x + 3)) (by positivity : 0 ≤ (2 * x + 3) ^ 2))]
      have hr1 : r < 1 := (by dsimp [r]; linarith [show 0 < 1 / (2 * x + 3) ^ 2 by positivity])
      refine ⟨(2 : ℝ) ^ n, r, (x / 2) * (1 + x / 2) * (1 + 2 * (x / 2)),
        hr0, hr1, by positivity, fun x' hx' k ↦ ?_, fun x' hx' ↦ ?_⟩
      · have hx'0 : 0 < x' := lt_trans (half_pos hx) hx'.1
        have hballot : catalanBallot n k ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ k := by
          dsimp [catalanBallot]
          have hfrac : (n : ℝ) / (2 * (k : ℝ) + (n : ℝ)) ≤ 1 := div_le_one_of_le₀
            (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]) (by positivity)
          have hch : (Nat.choose (2 * k + n) k : ℝ) ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ k :=
            (Nat.cast_le.mpr (Nat.choose_le_two_pow (2 * k + n) k)).trans_eq
              (by push_cast; rw [pow_add, pow_mul, mul_comm]; congr 1; norm_num)
          nlinarith [show (0 : ℝ) ≤ (Nat.choose (2 * k + n) k : ℝ) from Nat.cast_nonneg _]
        have h4y : 4 * (x' * (1 + x') / (1 + 2 * x') ^ 2) ≤ r := by
          dsimp [r]; have h14 := (catalan_invParam_identities hx'0).2.2.1
          have hsq : 1 / (2 * x + 3) ^ 2 ≤ 1 / (1 + 2 * x') ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [hx'.2])
          rw [one_div_pow] at h14; linarith
        have homega_le : ((1 + x') / (1 + 2 * x')) ^ n ≤ 1 :=
          pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith))
        calc ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ) *
                x' ^ k * (1 + x') ^ (n + k) * ((1 + 2 * x') ^ (n + 2 * k))⁻¹
            = catalanBallot n k * (x' * (1 + x') / (1 + 2 * x') ^ 2) ^ k *
                ((1 + x') / (1 + 2 * x')) ^ n := by
              dsimp [catalanBallot]; rw [div_pow, mul_pow, div_pow, ← pow_mul,
                pow_add (1 + x') n k, pow_add (1 + 2 * x') n (2 * k)]
              field_simp [(show 1 + x' ≠ 0 by linarith), (show 1 + 2 * x' ≠ 0 by linarith)]
          _ ≤ ((2 : ℝ) ^ n * (4 : ℝ) ^ k) * (x' * (1 + x') / (1 + 2 * x') ^ 2) ^ k * 1 := by gcongr
          _ = (2 : ℝ) ^ n * (4 * (x' * (1 + x') / (1 + 2 * x') ^ 2)) ^ k := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ n * r ^ k := by gcongr
      · have h2 : 1 + 2 * (x / 2) ≤ 1 + 2 * x' := (by linarith [hx'.1])
        have h1 : x / 2 * (1 + x / 2) ≤ x' * (1 + x') := (by nlinarith [hx'.1])
        nlinarith [show 0 ≤ x / 2 * (1 + x / 2) by positivity])

/-- Equivalence of `catalanGeneratorB` and `catalanStructureB` on `(0, ∞)`. -/
theorem catalanGeneratorB_eq {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    catalanGeneratorB.prob n k x = catalanStructureB.prob n k x ∧
      catalanGeneratorB.covChar x = catalanStructureB.covChar x :=
  ⟨catalanGeneratorB_prob_formula hn hx, catalanGeneratorB_cov_formula hx⟩

/-! ### Public API Lemmas (`domain`, `prob`, `covChar`) -/

@[simp] theorem binomialStructureB_domain : binomialStructureB.domain = Set.Ioo 0 1 := by
  dsimp only [binomialStructureB]; rfl
@[simp] theorem binomialStructureB_prob (n k : ℕ) (x : ℝ) :
    binomialStructureB.prob n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  dsimp only [binomialStructureB]; rfl
@[simp] theorem binomialStructureB_covChar (x : ℝ) :
    binomialStructureB.covChar x = x * (1 - x) := by
  dsimp only [binomialStructureB]; rfl

@[simp] theorem poissonStructureB_domain : poissonStructureB.domain = Set.Ioi 0 := by
  dsimp only [poissonStructureB]; rfl
@[simp] theorem poissonStructureB_prob (n k : ℕ) (x : ℝ) :
    poissonStructureB.prob n k x =
      Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k / (k.factorial : ℝ) := by
  dsimp only [poissonStructureB]; rfl
@[simp] theorem poissonStructureB_covChar (x : ℝ) :
    poissonStructureB.covChar x = x := by
  dsimp only [poissonStructureB]; rfl

@[simp] theorem negBinomialStructureB_domain : negBinomialStructureB.domain = Set.Ioi 0 := by
  dsimp only [negBinomialStructureB]; rfl
@[simp] theorem negBinomialStructureB_prob (n k : ℕ) (x : ℝ) :
    negBinomialStructureB.prob n k x =
      ((n + k - 1).choose k : ℝ) * x ^ k * ((1 + x) ^ (n + k))⁻¹ := by
  dsimp only [negBinomialStructureB]; rfl
@[simp] theorem negBinomialStructureB_covChar (x : ℝ) :
    negBinomialStructureB.covChar x = x * (1 + x) := by
  dsimp only [negBinomialStructureB]; rfl

@[simp] theorem catalanStructureB_domain : catalanStructureB.domain = Set.Ioi 0 := by
  dsimp only [catalanStructureB]; rfl
@[simp] theorem catalanStructureB_prob (n k : ℕ) (x : ℝ) :
    catalanStructureB.prob n k x =
      ((n : ℝ) / (2 * (k : ℝ) + (n : ℝ))) * (Nat.choose (2 * k + n) k : ℝ) *
        x ^ k * (1 + x) ^ (n + k) * ((1 + 2 * x) ^ (n + 2 * k))⁻¹ := by
  dsimp only [catalanStructureB]; rfl
@[simp] theorem catalanStructureB_covChar (x : ℝ) :
    catalanStructureB.covChar x = x * (1 + x) * (1 + 2 * x) := by
  dsimp only [catalanStructureB]; rfl

end
end Papers.arxiv_2512_07870
