module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.Concentration
public import Papers.arxiv_2510_15473.ErrorMartingale
public import Papers.arxiv_2510_15473.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Linear Excess-Token Bound After `(K, 1/(2n))`-Smoothing

Formalizes Section 4.4 of `arXiv:2510.15473v1`: after a
`(K, 1/(2n))`-smoothing sequence, the total number of tokens above the average load `avgLoad x₀`
is at most `16 * n` with probability at least `1 - 2 / n^2` (`toNToken_standard`, `toNToken_hs`).

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section LinearTokensBound

private lemma choose_le_exp_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hnat : n.choose k * Nat.factorial k ≤ n ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg k) i)
      (Nat.cast_nonneg (Nat.factorial i))) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have h3 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero k hk_ne)]
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := h1
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := h3
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg (Nat.cast_nonneg n) hk_pos.le) k)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, div_mul_eq_mul_div, mul_comm (n : ℝ) (Real.exp 1)]

/-- Upper bound `Real.log 2 < 3 / 4`. -/
theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith
    calc (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
      _ = Real.exp 3 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp_gt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    by_contra h
    push Not at h
    have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (3 / 4 : ℝ) = 3 by norm_num] at hpow
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt

private lemma sum_Icc_two_div_pow_two_le (M : ℕ) :
    ∑ i ∈ Finset.Icc 2 M, (i : ℝ) / (2 : ℝ) ^ i ≤ 3 / 2 := by
  have hstep : ∀ i : ℕ, 2 ≤ i →
      (i : ℝ) / (2 : ℝ) ^ i = ((i - 1 : ℕ) + 2 : ℝ) / (2 : ℝ) ^ (i - 1) -
        ((i : ℝ) + 2) / (2 : ℝ) ^ i := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show 2 + j - 1 = j + 1 by omega, show 2 + j = (j + 1) + 1 by omega, pow_succ]
    push_cast
    field_simp
    ring
  rcases lt_or_ge M 2 with hM | hM
  · have : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · have htel : ∀ m : ℕ, 2 ≤ m →
        ∑ i ∈ Finset.Icc 2 m, (i : ℝ) / (2 : ℝ) ^ i =
          3 / 2 - ((m : ℝ) + 2) / (2 : ℝ) ^ m := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => simp; norm_num
      | succ d ih =>
        have hIcc : Finset.Icc 2 (2 + (d + 1)) =
            insert (2 + d + 1) (Finset.Icc 2 (2 + d)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, hstep (2 + d + 1) (by omega),
          show 2 + d + 1 - 1 = 2 + d by omega]
        push_cast
        ring
    rw [htel M hM]
    linarith [show (0 : ℝ) ≤ ((M : ℝ) + 2) / (2 : ℝ) ^ M by positivity]

private lemma toNToken_e0_prob {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t₁ : ℕ) (K : ℝ) (hx₀ : natDiscr x₀ ≤ K)
    (hsmooth : IsSmoothingSeq M t₁ K (1 / (2 * (Fintype.card V : ℝ))))
    (hn2 : 2 ≤ Fintype.card V) :
    let E0 : Set Ω := {ω | ∀ w : V,
      (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀ ≤
        6 * Real.sqrt (Real.log (Fintype.card V : ℝ))}
    MeasurableSet E0ᶜ ∧ P.real E0ᶜ ≤ 1 / (Fintype.card V : ℝ) ^ 2 := by
  intro E0
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by positivity
  have hn2_r : 2 ≤ n := by dsimp only [n]; exact_mod_cast hn2
  have ht1 : 1 ≤ t₁ := ((isSmoothingSeq_iff _ _ _ _).mp hsmooth).1
  have hlog : (2 / 3 : ℝ) < Real.log n :=
    two_thirds_lt_log_two.trans_le (Real.log_le_log (by norm_num) hn2_r)
  let δ : ℝ := 6 * Real.sqrt (Real.log n)
  have hsqrt_gt : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log n) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hκ_le : 1 / (2 * n) ≤ δ := by
    have h1 : 1 / (2 * n) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    dsimp only [δ]; linarith
  have hδκ : 4 * Real.sqrt (Real.log n) ≤ δ - 1 / (2 * n) := by
    have h1 : 1 / (2 * n) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    dsimp only [δ]; linarith
  have hsq : 4 * Real.log n ≤ (δ - 1 / (2 * n)) ^ 2 / 4 := by
    have h1 : 16 * Real.log n ≤ (δ - 1 / (2 * n)) ^ 2 := by
      calc 16 * Real.log n = (4 * Real.sqrt (Real.log n)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Real.log n)]; ring
        _ ≤ (δ - 1 / (2 * n)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hδκ 2
    linarith
  let bad : V → Set Ω := fun w ↦
    {ω | δ ≤ |(standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀|}
  have hbad_meas : ∀ w, MeasurableSet (bad w) := fun w ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_standardRun_coord M hM sCoins hs_meas x₀ t₁ w)).sub measurable_const))
  have hE0_sub : E0ᶜ ⊆ ⋃ w : V, bad w := by
    intro ω hω
    simp only [Set.mem_compl_iff, E0, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨w, hw⟩ := hω
    exact Set.mem_iUnion.mpr ⟨w, by
      change δ ≤ |_ - _|
      exact hw.le.trans (le_abs_self _)⟩
  have hE0_meas : MeasurableSet E0ᶜ := by
    rw [show E0ᶜ = ⋃ w : V, {ω | δ <
        (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀} by
      ext ω
      simp only [Set.mem_compl_iff, E0, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion,
        δ, n]]
    exact MeasurableSet.iUnion fun w ↦ measurableSet_lt measurable_const
      (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_standardRun_coord M hM sCoins hs_meas x₀ t₁ w)).sub measurable_const)
  have hbad_prob : ∀ w, P.real (bad w) ≤ 2 / n ^ 4 := fun w ↦ by
    let a : V → ℝ := fun u ↦ if u = w then 1 else 0
    have ha_nn : ∀ u, 0 ≤ a u := fun u ↦ by
      dsimp only [a]; by_cases hu : u = w <;> simp [hu]
    have ha_sum : ∑ u : V, a u = 1 := by simp [a]
    have ha_sq : ∑ u : V, a u ^ 2 = 1 := by simp [a]
    have hax : ∀ ω, ∑ u : V, a u *
        (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ) =
        (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) := fun ω ↦ by
      simp [a]
    have hcb := chernoffBound_standard M hM sCoins hs_meas hs_fair hs_ind x₀ t₁ K
      (1 / (2 * n)) ht1 (by positivity) hx₀ hsmooth a ha_nn ha_sum hκ_le
    simp_rw [hax, ha_sq] at hcb
    refine hcb.trans ?_
    have hexp : Real.exp (-((δ - 1 / (2 * n)) ^ 2 / (4 * 1))) ≤
        Real.exp (-4 * Real.log n) := Real.exp_le_exp.mpr (by linarith)
    rw [show -4 * Real.log n = Real.log ((n ^ 4)⁻¹) by
        rw [Real.log_inv, Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)] at hexp
    nlinarith [show 2 * (n ^ 4)⁻¹ = 2 / n ^ 4 by ring]
  have hunion : P.real E0ᶜ ≤ 1 / n ^ 2 := by
    calc P.real E0ᶜ
        ≤ P.real (⋃ w : V, bad w) := measureReal_mono hE0_sub
      _ ≤ ∑ w : V, P.real (bad w) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _ : V, (2 / n ^ 4) := Finset.sum_le_sum fun w _ ↦ hbad_prob w
      _ = 2 / n ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change (Fintype.card V : ℝ) * (2 / n ^ 4) = 2 / n ^ 3
          have hn_ne : n ≠ 0 := hn_pos.ne'
          change n * (2 / n ^ 4) = 2 / n ^ 3
          field_simp [hn_ne]
      _ ≤ n / n ^ 3 := div_le_div_of_nonneg_right hn2_r (by positivity)
      _ = 1 / n ^ 2 := by
          have hn_ne : n ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]
  exact ⟨hE0_meas, hunion⟩

private lemma toNToken_ei_exp_bound (n k i : ℕ) (hn1097 : 1097 ≤ n) (hi1 : 1 ≤ i)
    (him : (i : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)))
    (hk_ge : (n : ℝ) / (2 : ℝ) ^ i ≤ (k : ℝ)) :
    2 * Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) ≤
      1 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (1097 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1097
  have hlog_n : (7 : ℝ) < Real.log (n : ℝ) := by
    have hexp7 : Real.exp 7 < 1097 := by
      calc Real.exp 7 = (Real.exp 1) ^ 7 := by
            rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        _ < (2.7182818286 : ℝ) ^ 7 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
        _ < 1097 := by norm_num
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr (hexp7.trans_le hn_real)
  have htarget : Real.log 2 + 3 * Real.log (n : ℝ) ≤
      -((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · have harg : 1 + ((1 : ℕ) : ℝ) * Real.log 2 - (9 / 4 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 ≤ -1 / 2 := by
        push_cast; linarith [log_two_lt_three_fourths]
      have hneg : (n : ℝ) / 4 ≤
          -((k : ℝ) * (1 + ((1 : ℕ) : ℝ) * Real.log 2 - (9 / 4 : ℝ) * ((1 : ℕ) : ℝ) ^ 2)) := by
        have hk_half : (n : ℝ) / 2 ≤ (k : ℝ) := by simpa using hk_ge
        nlinarith
      have hexp_n4 : 2 * (n : ℝ) ^ 3 ≤ Real.exp ((n : ℝ) / 4) := by
        have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity) 6
        have hterm : ((n : ℝ) / 4) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp ((n : ℝ) / 4) :=
          (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j)
            (Nat.cast_nonneg (Nat.factorial j))) (Finset.mem_range.mpr (by decide))).trans hsum
        have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
        rw [h5] at hterm
        have hn2 : (1203409 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        have hstep : 2 * (n : ℝ) ^ 3 * 122880 ≤ (n : ℝ) ^ 5 := by
          calc 2 * (n : ℝ) ^ 3 * 122880 = 245760 * (n : ℝ) ^ 3 := by ring
            _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hn3_nn
            _ = (n : ℝ) ^ 5 := by ring
        have hpoly : 2 * (n : ℝ) ^ 3 ≤ ((n : ℝ) / 4) ^ 5 / 120 := by linarith
        exact hpoly.trans hterm
      have hlog_le : Real.log 2 + 3 * Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
        rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by norm_num),
          show 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (pow_pos hn_pos 3)]
        exact hexp_n4
      exact hlog_le.trans hneg
    · have hi_r : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_three_fourths.le.trans (by norm_num)
      have harg : 1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2 ≤
          -(3 / 2 : ℝ) * (i : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (i : ℝ) ^ 2 := by nlinarith
        have h2 : (i : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * (i : ℝ) ^ 2 := by nlinarith
        linarith
      have hx_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
      have hx2 : (Real.sqrt (Real.log (n : ℝ))) ^ 2 = Real.log (n : ℝ) :=
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ))
      generalize hx_def : Real.sqrt (Real.log (n : ℝ)) = x at him hx_nn hx2
      have hx_gt : (5 / 2 : ℝ) < x := by
        have h52 : (5 / 2 : ℝ) ^ 2 < x ^ 2 := by linarith
        nlinarith
      have h2i_exp : (2 : ℝ) ^ i ≤ Real.exp ((3 / 2 : ℝ) * x) := by
        have h2i_eq : (2 : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log 2) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.exp_nat_mul]
        rw [h2i_eq]
        exact Real.exp_le_exp.mpr (by
          calc (i : ℝ) * Real.log 2
              ≤ (2 * x) * (3 / 4 : ℝ) :=
                mul_le_mul him log_two_lt_three_fourths.le (Real.log_pos (by norm_num)).le
                  (by positivity)
            _ = (3 / 2 : ℝ) * x := by ring)
      have hu_ge : (2 / 5 : ℝ) * x ^ 2 ≤ x ^ 2 - (3 / 2 : ℝ) * x := by nlinarith
      have hu_nn : 0 ≤ x ^ 2 - (3 / 2 : ℝ) * x := by
        have : 0 ≤ (2 / 5 : ℝ) * x ^ 2 := by positivity
        linarith
      have hexp_u : 1 + (x ^ 2 - (3 / 2 : ℝ) * x) + (x ^ 2 - (3 / 2 : ℝ) * x) ^ 2 / 2 ≤
          Real.exp (x ^ 2 - (3 / 2 : ℝ) * x) := by
        have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
        simpa [Finset.sum_range_succ, Nat.factorial] using hsum
      have h6_exp : Real.log 2 + 3 * x ^ 2 ≤ 6 * Real.exp (x ^ 2 - (3 / 2 : ℝ) * x) := by
        have hu2 : (4 / 25 : ℝ) * x ^ 4 ≤ (x ^ 2 - (3 / 2 : ℝ) * x) ^ 2 := by
          have h0 : ((2 / 5 : ℝ) * x ^ 2) ^ 2 ≤ (x ^ 2 - (3 / 2 : ℝ) * x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hu_ge 2
          linarith
        have hx4 : 7 * x ^ 2 ≤ x ^ 4 := by nlinarith [hx2]
        have hquad : 6 + (144 / 25 : ℝ) * x ^ 2 ≤
            6 * (1 + (x ^ 2 - (3 / 2 : ℝ) * x) + (x ^ 2 - (3 / 2 : ℝ) * x) ^ 2 / 2) := by
          nlinarith
        have hlog2_lt6 : Real.log 2 ≤ 6 := log_two_lt_three_fourths.le.trans (by norm_num)
        nlinarith
      have hstep_k : 6 * ((n : ℝ) / (2 : ℝ) ^ i) ≤
          -((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
        have hprod : (3 / 2 : ℝ) * (i : ℝ) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ i) ≤
            -((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
          calc (3 / 2 : ℝ) * (i : ℝ) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ i)
              ≤ (3 / 2 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ) :=
                mul_le_mul_of_nonneg_left hk_ge (by positivity)
            _ ≤ -((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
                nlinarith
        have h6 : 6 * ((n : ℝ) / (2 : ℝ) ^ i) ≤
            (3 / 2 : ℝ) * (i : ℝ) ^ 2 * ((n : ℝ) / (2 : ℝ) ^ i) :=
          mul_le_mul_of_nonneg_right (by nlinarith)
            (div_nonneg hn_pos.le (pow_nonneg (by norm_num) i))
        exact h6.trans hprod
      have hexp_u_le : 6 * Real.exp (x ^ 2 - (3 / 2 : ℝ) * x) ≤ 6 * ((n : ℝ) / (2 : ℝ) ^ i) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [le_div_iff₀ (by positivity)]
        have hn_eq : (n : ℝ) = Real.exp (x ^ 2) := by rw [hx2, Real.exp_log hn_pos]
        rw [hn_eq]
        have hmul : Real.exp (x ^ 2 - (3 / 2 : ℝ) * x) * (2 : ℝ) ^ i ≤
            Real.exp (x ^ 2 - (3 / 2 : ℝ) * x) * Real.exp ((3 / 2 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left h2i_exp (Real.exp_pos _).le
        rwa [← Real.exp_add, sub_add_cancel] at hmul
      nth_rw 1 [hx2] at h6_exp
      exact h6_exp.trans (hexp_u_le.trans hstep_k)
  have hlog_eq : Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) ≤
      (2 * (n : ℝ) ^ 3)⁻¹ := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_inv,
      Real.log_mul (by norm_num) (pow_ne_zero 3 hn_pos.ne'), Real.log_pow]
    push_cast; linarith
  calc 2 * Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2))
      ≤ 2 * (2 * (n : ℝ) ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hlog_eq (by norm_num)
    _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']

private lemma toNToken_ei_prob {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t₁ : ℕ) (K : ℝ) (hx₀ : natDiscr x₀ ≤ K)
    (hsmooth : IsSmoothingSeq M t₁ K (1 / (2 * (Fintype.card V : ℝ))))
    (hn1097 : 1097 ≤ Fintype.card V) {i : ℕ} (hi1 : 1 ≤ i)
    (him : (i : ℝ) ≤ 2 * Real.sqrt (Real.log (Fintype.card V : ℝ))) :
    let n : ℕ := Fintype.card V
    let k : ℕ := n / 2 ^ i + 1
    let Ei : Set Ω := {ω | (Finset.univ.filter fun u : V ↦
      avgLoad x₀ + 4 * (i : ℝ) ≤
        (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ)).card < k}
    MeasurableSet Eiᶜ ∧ P.real Eiᶜ ≤ 1 / (n : ℝ) ^ 3 := by
  intro n k Ei
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by
    dsimp only [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have ht1 : 1 ≤ t₁ := ((isSmoothingSeq_iff _ _ _ _).mp hsmooth).1
  have hk_ge1 : 1 ≤ k := Nat.succ_pos _
  have hk_gt : (n : ℝ) / (2 : ℝ) ^ i < (k : ℝ) := by
    have h2pos : 0 < 2 ^ i := pow_pos (by norm_num) i
    have hdiv := Nat.lt_mul_div_succ n h2pos
    have hcast : (n : ℝ) < (2 : ℝ) ^ i * (k : ℝ) := by
      exact_mod_cast (by simpa [k, Nat.mul_comm] using hdiv)
    exact (div_lt_iff₀' (by positivity)).mpr hcast
  let badSet (S : Finset V) : Set Ω :=
    {ω | ∀ u ∈ S, avgLoad x₀ + 4 * (i : ℝ) ≤
      (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ)}
  have hEi_sub : Eiᶜ ⊆ ⋃ S ∈ Finset.univ.powersetCard k, badSet S := by
    intro ω hω
    simp only [Set.mem_compl_iff, Ei, Set.mem_ofPred_eq, not_lt] at hω
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩) ?_
    intro u hu
    exact (Finset.mem_filter.mp (hS_sub hu)).2
  have hEi_meas : MeasurableSet Eiᶜ := by
    rw [show Eiᶜ = ⋃ S ∈ Finset.univ.powersetCard k, badSet S by
      refine Set.Subset.antisymm hEi_sub ?_
      intro ω hω
      simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        exists_prop] at hω
      obtain ⟨S, hScard, hSω⟩ := hω
      simp only [Set.mem_compl_iff, Ei, Set.mem_ofPred_eq, not_lt]
      rw [← hScard]
      exact Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hSω u hu⟩]
    refine Finset.measurableSet_biUnion _ fun S _ ↦ ?_
    have hS_eq : badSet S = ⋂ u ∈ S,
        {ω | avgLoad x₀ + 4 * (i : ℝ) ≤
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ)} := by
      ext ω; simp [badSet]
    rw [hS_eq]
    exact Finset.measurableSet_biInter _ fun u _ ↦
      measurableSet_le measurable_const
        ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_standardRun_coord M hM sCoins hs_meas x₀ t₁ u))
  have hbad_prob : ∀ S ∈ Finset.univ.powersetCard k,
      P.real (badSet S) ≤ 2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ)) := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let a : V → ℝ := fun w ↦ if w ∈ S then (k : ℝ)⁻¹ else 0
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have ha_nn : ∀ w, 0 ≤ a w := fun w ↦ by
      dsimp only [a]; split_ifs <;> positivity
    have ha_sum : ∑ w : V, a w = 1 := by
      simp [a, Finset.sum_ite_mem, hScard, hk_pos_r.ne']
    have ha_sq : ∑ w : V, a w ^ 2 = (k : ℝ)⁻¹ := by
      have hsq_pt : ∀ w, a w ^ 2 = if w ∈ S then ((k : ℝ)⁻¹) ^ 2 else 0 := fun w ↦ by
        dsimp only [a]; split_ifs <;> simp
      simp_rw [hsq_pt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hScard,
        nsmul_eq_mul, sq]
      field_simp [hk_pos_r.ne']
    have hsub_S : badSet S ⊆ {ω | 4 * (i : ℝ) ≤ |∑ w : V, a w *
        (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀|} := by
      intro ω hω
      have hge : avgLoad x₀ + 4 * (i : ℝ) ≤ ∑ w : V, a w *
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) := by
        calc avgLoad x₀ + 4 * (i : ℝ)
            = ∑ w : V, a w * (avgLoad x₀ + 4 * (i : ℝ)) := by
              rw [← Finset.sum_mul, ha_sum, one_mul]
          _ ≤ ∑ w : V, a w * (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              by_cases hw : w ∈ S
              · exact mul_le_mul_of_nonneg_left (hω w hw) (ha_nn w)
              · simp [a, hw]
      exact (show 4 * (i : ℝ) ≤ _ from by linarith).trans (le_abs_self _)
    have hκ_le : 1 / (2 * (n : ℝ)) ≤ 4 * (i : ℝ) := by
      have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hdiv : 1 / (2 * (n : ℝ)) ≤ (1 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have h3i : 3 * (i : ℝ) ≤ 4 * (i : ℝ) - 1 / (2 * (n : ℝ)) := by
      have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hdiv : 1 / (2 * (n : ℝ)) ≤ (1 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hcb := chernoffBound_standard M hM sCoins hs_meas hs_fair hs_ind x₀ t₁ K
      (1 / (2 * (n : ℝ))) ht1 (by positivity) hx₀ hsmooth a ha_nn ha_sum hκ_le
    rw [ha_sq] at hcb
    refine (measureReal_mono hsub_S).trans (hcb.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq_ge : (3 * (i : ℝ)) ^ 2 ≤ (4 * (i : ℝ) - 1 / (2 * (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3i 2
    have hdiv_ge : (9 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ) / 4 ≤
        (4 * (i : ℝ) - 1 / (2 * (n : ℝ))) ^ 2 / (4 * (k : ℝ)⁻¹) := by
      rw [show (9 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ) / 4 =
          ((3 * (i : ℝ)) ^ 2) / (4 * (k : ℝ)⁻¹) by field_simp [hk_pos_r.ne']; ring]
      exact div_le_div_of_nonneg_right hsq_ge (by positivity)
    linarith
  have hchoose_exp : (n.choose k : ℝ) *
      (2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ))) ≤
      2 * Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
    have hc1 := choose_le_exp_mul_div_pow n k hk_ge1
    have hbase : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 * (2 : ℝ) ^ i := by
      have hdiv_le : (n : ℝ) / (k : ℝ) ≤ (2 : ℝ) ^ i := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hk_ge1)]
        have := (div_lt_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)).mp hk_gt
        linarith
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos 1).le
    have hpow_le : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k ≤
        (Real.exp 1 * (2 : ℝ) ^ i) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    have hexp_eq : (Real.exp 1 * (2 : ℝ) ^ i) ^ k =
        Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2)) := by
      have h2i : (2 : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log 2) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_nat_mul]
      rw [h2i, ← Real.exp_add, ← Real.exp_nat_mul]
    have hc2 : (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2)) :=
      hc1.trans (hpow_le.trans_eq hexp_eq)
    calc (n.choose k : ℝ) * (2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ)))
        ≤ Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2)) *
            (2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = 2 * Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
  have hexp_bound := toNToken_ei_exp_bound n k i hn1097 hi1 him hk_gt.le
  have hunion : P.real Eiᶜ ≤ 1 / (n : ℝ) ^ 3 := by
    calc P.real Eiᶜ
        ≤ P.real (⋃ S ∈ Finset.univ.powersetCard k, badSet S) :=
          measureReal_mono hEi_sub (measure_ne_top P _)
      _ ≤ ∑ S ∈ Finset.univ.powersetCard k, P.real (badSet S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.univ.powersetCard k,
            (2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ))) :=
          Finset.sum_le_sum hbad_prob
      _ = (n.choose k : ℝ) * (2 * Real.exp (-(9 / 4 : ℝ) * (i : ℝ) ^ 2 * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 2 * Real.exp ((k : ℝ) * (1 + (i : ℝ) * Real.log 2 - (9 / 4 : ℝ) * (i : ℝ) ^ 2)) :=
          hchoose_exp
      _ ≤ 1 / (n : ℝ) ^ 3 := hexp_bound
  exact ⟨hEi_meas, hunion⟩

/-- Linear excess-token bound after a `(K, 1/(2n))`-smoothing sequence for
the standard discrete process. -/
theorem toNToken_standard {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ s e, Measurable (sCoins s e))
    (hs_fair : ∀ s e, P.real {ω | sCoins s e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P)
    (x₀ : V → ℕ) (t₁ : ℕ) (K : ℝ) (hx₀ : natDiscr x₀ ≤ K)
    (hsmooth : IsSmoothingSeq M t₁ K (1 / (2 * (Fintype.card V : ℝ)))) :
    P.real {ω | ∑ w : V, max ((standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) -
      avgLoad x₀) 0 ≤ 16 * (Fintype.card V : ℝ)} ≥
      1 - 2 / (Fintype.card V : ℝ) ^ 2 := by
  let n : ℕ := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hcard : n = 1 := le_antisymm hn1 Fintype.card_pos
    change _ ≥ 1 - 2 / (n : ℝ) ^ 2
    rw [hcard]
    norm_num
    exact (by norm_num : (-1 : ℝ) ≤ 0).trans measureReal_nonneg
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let E0 : Set Ω := {ω | ∀ w : V,
      (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀ ≤
        6 * Real.sqrt (Real.log (n : ℝ))}
    obtain ⟨hE0_meas, hE0_prob⟩ := toNToken_e0_prob M hM sCoins hs_meas hs_fair hs_ind x₀ t₁ K
      hx₀ hsmooth hn2
    by_cases hn1096 : n ≤ 1096
    · have hlog_le : Real.log (n : ℝ) ≤ 64 / 9 := by
        have h7 : (n : ℝ) < Real.exp 7 := by
          have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have hpow : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
            pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
          rw [← Real.exp_nat_mul, mul_one] at hpow
          have hn_r : (n : ℝ) ≤ 1096 := by exact_mod_cast hn1096
          norm_num at hpow
          linarith
        have hlog7 : Real.log (n : ℝ) < 7 := (Real.log_lt_iff_lt_exp hn_pos).mpr h7
        linarith
      have h6_le16 : 6 * Real.sqrt (Real.log (n : ℝ)) ≤ 16 := by
        have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ 8 / 3 := by
          calc Real.sqrt (Real.log (n : ℝ))
              ≤ Real.sqrt ((8 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
            _ = 8 / 3 := Real.sqrt_sq (by norm_num)
        linarith
      have hE0_sub : E0 ⊆ {ω | ∑ w : V, max
          ((standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀) 0 ≤
          16 * (n : ℝ)} := fun ω hω ↦ by
        calc ∑ w : V, max ((standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) -
              avgLoad x₀) 0
            ≤ ∑ _ : V, (16 : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ max_le ((hω w).trans h6_le16) (by norm_num)
          _ = 16 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hE0_ge : 1 - 2 / (n : ℝ) ^ 2 ≤ P.real E0 := by
        rw [← compl_compl E0, measureReal_compl hE0_meas, probReal_univ]
        linarith [show 1 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ 2 by
          rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num]
      exact hE0_ge.trans (measureReal_mono hE0_sub)
    · have hn1097 : 1097 ≤ n := by omega
      let m : ℕ := Nat.floor (2 * Real.sqrt (Real.log (n : ℝ)))
      let Ei : ℕ → Set Ω := fun i ↦ {ω | (Finset.univ.filter fun u : V ↦
        avgLoad x₀ + 4 * (i : ℝ) ≤
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ)).card < n / 2 ^ i + 1}
      have hEi_all : ∀ i ∈ Finset.Icc 1 m,
          MeasurableSet (Ei i)ᶜ ∧ P.real (Ei i)ᶜ ≤ 1 / (n : ℝ) ^ 3 := fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have him : (i : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans
            (Nat.floor_le (by positivity))
        exact toNToken_ei_prob M hM sCoins hs_meas hs_fair hs_ind x₀ t₁ K hx₀ hsmooth
          hn1097 hi1 him
      let badAll : Set Ω := E0ᶜ ∪ ⋃ i ∈ Finset.Icc 1 m, (Ei i)ᶜ
      have hbadAll_meas : MeasurableSet badAll :=
        hE0_meas.union (Finset.measurableSet_biUnion _ fun i hi ↦ (hEi_all i hi).1)
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
        have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
        have h4n : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn_r : (1097 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1097
          nlinarith
        have h2sqrt : 2 * Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) := by
          calc 2 * Real.sqrt (Real.log (n : ℝ))
              = Real.sqrt (4 * Real.log (n : ℝ)) := by
                rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from
                    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm,
                  ← Real.sqrt_mul (by norm_num)]
                congr 1; ring
            _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h4n
            _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
        exact (Nat.floor_le (by positivity)).trans h2sqrt
      have hbadAll_prob : P.real badAll ≤ 2 / (n : ℝ) ^ 2 := by
        calc P.real badAll
            ≤ P.real E0ᶜ + P.real (⋃ i ∈ Finset.Icc 1 m, (Ei i)ᶜ) := measureReal_union_le _ _
          _ ≤ P.real E0ᶜ + ∑ i ∈ Finset.Icc 1 m, P.real (Ei i)ᶜ :=
              add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
          _ ≤ 1 / (n : ℝ) ^ 2 + ∑ _ ∈ Finset.Icc 1 m, (1 / (n : ℝ) ^ 3) :=
              add_le_add hE0_prob (Finset.sum_le_sum fun i hi ↦ (hEi_all i hi).2)
          _ = 1 / (n : ℝ) ^ 2 + (m : ℝ) * (1 / (n : ℝ) ^ 3) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show m + 1 - 1 = m by omega]
          _ ≤ 1 / (n : ℝ) ^ 2 + (n : ℝ) * (1 / (n : ℝ) ^ 3) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hm_le_n
                (div_nonneg zero_le_one (pow_nonneg hn_pos.le 3)))
          _ = 2 / (n : ℝ) ^ 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
              field_simp [hn_ne]; ring
      have hgood_sub : badAllᶜ ⊆ {ω | ∑ w : V, max
          ((standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀) 0 ≤
          16 * (n : ℝ)} := by
        intro ω hω
        simp only [badAll, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, exists_prop,
          not_or, not_exists, not_and, not_not] at hω
        obtain ⟨hω0, hωi⟩ := hω
        let f : V → ℝ := fun w ↦
          (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - avgLoad x₀
        let slice : ℕ → Finset V := fun i ↦
          Finset.univ.filter fun w : V ↦ 4 * ((i : ℝ) - 1) < f w ∧ f w ≤ 4 * (i : ℝ)
        have hlt_m1 : ∀ w : V, f w < 4 * ((m + 1 : ℕ) : ℝ) := fun w ↦ by
          have hm1 : 2 * Real.sqrt (Real.log (n : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one _
          have hlog_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
          have hw0 : f w ≤ 6 * Real.sqrt (Real.log (n : ℝ)) := hω0 w
          linarith
        have hdisj : (Finset.Icc 1 (m + 1) : Set ℕ).PairwiseDisjoint slice := fun i _ j _ hne ↦ by
          change Disjoint (slice i) (slice j)
          rw [Finset.disjoint_left]
          intro w hwi hwj
          have hi_b := (Finset.mem_filter.mp hwi).2
          have hj_b := (Finset.mem_filter.mp hwj).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hij : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
            linarith
          · have hji : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
            linarith
        have hpos_cover : Finset.univ.filter (fun w : V ↦ 0 < f w) =
            (Finset.Icc 1 (m + 1)).biUnion slice := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, slice]
          constructor
          · intro hw_pos
            let i := Nat.ceil (f w / 4)
            have hi1 : 1 ≤ i := Nat.ceil_pos.mpr (by linarith)
            have him1 : i ≤ m + 1 := Nat.ceil_le.mpr (by
              have := hlt_m1 w; linarith)
            refine ⟨i, ⟨hi1, him1⟩, ?_, ?_⟩
            · have hlt_ceil : ((i : ℝ) - 1) < f w / 4 := by
                by_contra h
                push Not at h
                have hle : i ≤ i - 1 := Nat.ceil_le.mpr (by
                  rw [Nat.cast_sub hi1]; push_cast; linarith)
                omega
              linarith
            · have hle_ceil : f w / 4 ≤ (i : ℝ) := Nat.le_ceil _
              linarith
          · rintro ⟨i, ⟨hi1, _⟩, hgt, _⟩
            have hi_ge : (0 : ℝ) ≤ (i : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
              linarith
            linarith
        have hsum_pos : ∑ w : V, max (f w) 0 =
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ 0 < f w), f w := by
          have hpt : ∀ w : V, max (f w) 0 = if 0 < f w then f w else 0 := fun w ↦ by
            by_cases h : 0 < f w
            · simp [h, max_eq_left h.le]
            · simp [h, max_eq_right (not_lt.mp h)]
          simp_rw [hpt, Finset.sum_filter]
        rw [Set.mem_ofPred_eq]
        change ∑ w : V, max (f w) 0 ≤ 16 * (n : ℝ)
        rw [hsum_pos, hpos_cover, Finset.sum_biUnion hdisj]
        have hslice_le : ∀ i ∈ Finset.Icc 1 (m + 1),
            ∑ w ∈ slice i, f w ≤
              if i = 1 then 4 * (n : ℝ)
              else 8 * (n : ℝ) * ((i : ℝ) / (2 : ℝ) ^ i) := fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have him1 : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
          have hterm : ∑ w ∈ slice i, f w ≤ (slice i).card * (4 * (i : ℝ)) := by
            calc ∑ w ∈ slice i, f w
                ≤ ∑ _ ∈ slice i, (4 * (i : ℝ)) :=
                  Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2.2
              _ = (slice i).card * (4 * (i : ℝ)) := by simp [nsmul_eq_mul]
          by_cases hieq : i = 1
          · subst hieq
            simp only [↓reduceIte]
            have hcard_le : ((slice 1).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (slice 1))
            push_cast at hterm ⊢
            nlinarith
          · simp only [hieq, ↓reduceIte]
            have hi2 : 2 ≤ i := by omega
            have hj_mem : i - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hEj := hωi (i - 1) hj_mem
            simp only [Ei, Set.mem_ofPred_eq] at hEj
            have hsub_s : slice i ⊆ Finset.univ.filter fun u : V ↦
                avgLoad x₀ + 4 * ((i - 1 : ℕ) : ℝ) ≤
                  (standardRun M hM (fun s e ↦ sCoins s e ω) x₀ t₁ u : ℝ) := by
              intro u hu
              have hu_b := (Finset.mem_filter.mp hu).2.1
              have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
                rw [Nat.cast_sub hi1]; norm_num
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by dsimp only [f] at hu_b; linarith⟩
            have hcard_nat : (slice i).card ≤ n / 2 ^ (i - 1) := by
              have h1 := (Finset.card_le_card hsub_s).trans_lt hEj
              omega
            have hcard_real : ((slice i).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (i - 1) := by
              have hnat : ((slice i).card : ℝ) ≤ ((n / 2 ^ (i - 1) : ℕ) : ℝ) := by
                exact_mod_cast hcard_nat
              have hdiv : ((n / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (i - 1) := by
                rw [le_div_iff₀ (by positivity)]
                exact_mod_cast Nat.div_mul_le_self n (2 ^ (i - 1))
              exact hnat.trans hdiv
            calc ∑ w ∈ slice i, f w
                ≤ ((slice i).card : ℝ) * (4 * (i : ℝ)) := hterm
              _ ≤ ((n : ℝ) / (2 : ℝ) ^ (i - 1)) * (4 * (i : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard_real (by positivity)
              _ = 8 * (n : ℝ) * ((i : ℝ) / (2 : ℝ) ^ i) := by
                  have hpow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
                    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
                  rw [hpow]; ring
        have hIcc_split : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        calc ∑ i ∈ Finset.Icc 1 (m + 1), ∑ w ∈ slice i, f w
            ≤ ∑ i ∈ Finset.Icc 1 (m + 1),
                (if i = 1 then 4 * (n : ℝ) else 8 * (n : ℝ) * ((i : ℝ) / (2 : ℝ) ^ i)) :=
              Finset.sum_le_sum hslice_le
          _ = 4 * (n : ℝ) + ∑ i ∈ Finset.Icc 2 (m + 1),
                8 * (n : ℝ) * ((i : ℝ) / (2 : ℝ) ^ i) := by
              rw [hIcc_split, Finset.sum_insert (by simp)]
              simp only [↓reduceIte]
              congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have : i ≠ 1 := by have := (Finset.mem_Icc.mp hi).1; omega
              simp only [this, ↓reduceIte]
          _ = 4 * (n : ℝ) + 8 * (n : ℝ) * ∑ i ∈ Finset.Icc 2 (m + 1), (i : ℝ) / (2 : ℝ) ^ i := by
              rw [← Finset.mul_sum]
          _ ≤ 4 * (n : ℝ) + 8 * (n : ℝ) * (3 / 2 : ℝ) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (sum_Icc_two_div_pow_two_le (m + 1)) (mul_nonneg (by norm_num) hn_pos.le))
          _ = 16 * (n : ℝ) := by ring
      have hbad_ge : 1 - 2 / (n : ℝ) ^ 2 ≤ P.real badAllᶜ := by
        rw [measureReal_compl hbadAll_meas, probReal_univ]
        linarith
      exact hbad_ge.trans (measureReal_mono hgood_sub)

/-- Linear excess-token bound after a `(K, 1/(2n))`-smoothing sequence for
the height-sensitive process. -/
theorem toNToken_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hc_meas : ∀ s e h, Measurable (coins s e h))
    (hc_fair : ∀ s e h, P.real {ω | coins s e h ω = true} = 1 / 2)
    (hc_ind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) (t₁ : ℕ) (K : ℝ)
    (hx₀ : natDiscr cfg₀.load ≤ K)
    (hsmooth : IsSmoothingSeq M t₁ K (1 / (2 * (Fintype.card V : ℝ)))) :
    P.real {ω | ∑ w : V, max (((hsRun M hM (fun s e h ↦ coins s e h ω)
        cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load) 0 ≤ 16 * (Fintype.card V : ℝ)} ≥
      1 - 2 / (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨hs_meas, hs_fair, hs_ind, heq⟩ := hsRun_load_prob_eq M hM coins hc_meas hc_fair
    hc_ind hvalid t₁ (fun x ↦ ∑ w : V, max ((x w : ℝ) - avgLoad cfg₀.load) 0 ≤
      16 * (Fintype.card V : ℝ))
  exact heq ▸ toNToken_standard M hM _ hs_meas hs_fair hs_ind cfg₀.load t₁ K hx₀ hsmooth

end LinearTokensBound

end Papers.arxiv_2510_15473
