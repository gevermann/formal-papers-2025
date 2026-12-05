module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20119.LegendreHypergeom

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Singularity Dichotomy for the Associated Legendre Equation

This module proves the south-pole singularity dichotomy (Proposition 4.2, `prop:singularity`) for
solutions of the associated Legendre differential equation on `(0, π)` that are regular at the
north pole `θ = 0`, building on `Papers.«arxiv-2512.20119».LegendreHypergeom`.

## Main Results
- `isRegularAtSouthPole_assocLegendreHypergeom_of_terminating`: south-pole boundedness when
  `ν - |m| ∈ ℕ` or `(-ν - 1) - |m| ∈ ℕ` via hypergeometric polynomial termination.
- `tendsto_abs_assocLegendreHypergeom_atTop_southPole`: south-pole blow-up `|Θ(θ)| → +∞` as
  `θ → π⁻` in the non-terminating regime via logarithmic (`m = 0`) and binomial (`m ≠ 0`) series
  comparison.
- `isRegularAtSouthPole_iff_general` and `proposition_singularity_dichotomy`: exact south-pole
  regularity characterization (Proposition 4.2, `prop:singularity`).

Counterexamples to the literal `sin(νπ) = 0` prose remark (`Remark 4.1`) live in
`Papers.«arxiv-2512.20119».Counterexamples`.
-/

namespace Papers.arxiv_2512_20119

open Filter Topology Real

public section

/-! ### Private Hypergeometric Series Helpers -/

private lemma ordinaryHypergeometricSeries_radius_ge_one {a b c : ℝ} (hc : 0 < c) :
    1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases ha : ∃ k : ℕ, (k : ℝ) = -a
  · rcases ha with ⟨k, hk⟩
    rw [show a = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  · by_cases hb : ∃ k : ℕ, (k : ℝ) = -b
    · rcases hb with ⟨k, hk⟩
      rw [show b = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    · have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := fun kn ↦
        ⟨fun h ↦ ha ⟨kn, h⟩, fun h ↦ hb ⟨kn, h⟩,
          fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
      rw [ordinaryHypergeometricSeries_radius_eq_one (𝔸 := ℝ) a b c habc]

private lemma hypergeom_coeff_recurrence {a b c : ℝ} (hc : 0 < c) (n : ℕ) :
    ((n + 1 : ℝ) * (c + n)) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  unfold ordinaryHypergeometricCoefficient
  have hcn : (ascPochhammer ℝ n).eval c ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcn1 : c + (n : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ascPochhammer_succ_right]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  field_simp [hcn, hcn1, hnf, hn1]

private lemma summable_norm_of_radius_ge_one {u : ℕ → ℝ}
    (hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖u n‖ * r ^ n) := by
  let ρ : NNReal := ⟨r, hr0⟩
  have hρ : (ρ : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ u).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr1) hr
  have hs := (FormalMultilinearSeries.ofScalars ℝ u).summable_norm_mul_pow hρ
  change Summable (fun n : ℕ ↦ ‖u n‖ * (ρ : ℝ) ^ n)
  simpa [Real.norm_eq_abs] using hs

private lemma sin_half_sq_eq (θ : ℝ) : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
  linarith

private lemma sin_half_sq_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Real.sin (θ / 2) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sin_half_sq_eq]
  have h1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ.2.le hθ.1
  have h2 : -1 < Real.cos θ := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (le_refl π) hθ.2
  exact ⟨by linarith, by linarith⟩

/-! ### South-Pole Regularity Dichotomy -/

/-- When either `ν - |m|` or `(-ν - 1) - |m|` is a non-negative integer, the hypergeometric
series terminates and `assocLegendreHypergeom ν m` is regular at the south pole `θ = π⁻`. -/
theorem isRegularAtSouthPole_assocLegendreHypergeom_of_terminating {ν m : ℝ}
    (h : (∃ k : ℕ, ν - |m| = k) ∨ (∃ k : ℕ, (-ν - 1) - |m| = k)) :
    IsRegularAtSouthPole (assocLegendreHypergeom ν m) := by
  set a : ℝ := |m| - ν
  set b : ℝ := ν + |m| + 1
  set c : ℝ := |m| + 1
  have hterm : ∃ k : ℕ, (k : ℝ) = -a ∨ (k : ℝ) = -b := by
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, Or.inl (by linarith)⟩
    · exact ⟨k, Or.inr (by linarith)⟩
  rcases hterm with ⟨k, hk⟩
  have hpoly : ∀ x : ℝ, ordinaryHypergeometric a b c x =
      ∑ n ∈ Finset.range (k + 1), ordinaryHypergeometricCoefficient a b c n * x ^ n := fun x ↦ by
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hkn : k < n := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hzero : ordinaryHypergeometricSeries ℝ a b c n = 0 :=
      ordinaryHypergeometricSeries_eq_zero_of_neg_nat (𝔸 := ℝ) a b c (hk.imp id Or.inl) hkn
    have happ := congrFun (congrArg DFunLike.coe hzero) (fun _ ↦ x)
    rw [ordinaryHypergeometricSeries_apply_eq] at happ
    simpa [ordinaryHypergeometricCoefficient] using happ
  have hcont : Continuous (assocLegendreHypergeom ν m) := by
    have h1 : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ |m|) :=
      Real.continuous_sin.rpow_const fun _ ↦ Or.inr (abs_nonneg m)
    have h2 : Continuous (fun θ : ℝ ↦ ordinaryHypergeometric a b c (Real.sin (θ / 2) ^ 2)) := by
      simp_rw [hpoly]
      fun_prop
    exact h1.mul h2
  have hlim : Tendsto (assocLegendreHypergeom ν m) (𝓝[<] π)
      (𝓝 (assocLegendreHypergeom ν m π)) :=
    (hcont.tendsto π).mono_left nhdsWithin_le_nhds
  refine ⟨|assocLegendreHypergeom ν m π| + 1, ?_⟩
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with θ hθ
  rw [Real.dist_eq] at hθ
  linarith [abs_sub_abs_le_abs_sub (assocLegendreHypergeom ν m θ) (assocLegendreHypergeom ν m π)]

private lemma hypergeom_coeff_ne_zero {a b c : ℝ}
    (ha : ∀ k : ℕ, (k : ℝ) ≠ -a) (hb : ∀ k : ℕ, (k : ℝ) ≠ -b) (hc : 0 < c) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n ≠ 0 := by
  unfold ordinaryHypergeometricCoefficient
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpa : (ascPochhammer ℝ n).eval a ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact ha k hk
  have hpb : (ascPochhammer ℝ n).eval b ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact hb k hk
  have hpc : (ascPochhammer ℝ n).eval c ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hnf) hpa) hpb) (inv_ne_zero hpc)

private lemma multichoose_recurrence (α : ℝ) (n : ℕ) :
    ((n + 1 : ℝ)) * Ring.choose (α + (n + 1 : ℕ) - 1) (n + 1) =
      (α + n) * Ring.choose (α + n - 1) n := by
  have h1 : ∀ k : ℕ,
      (k.factorial : ℝ) * Ring.choose (α + k - 1) k = (ascPochhammer ℝ k).eval α :=
    fun k ↦ by
      rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval]
  have hsucc := h1 (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, ← h1 n] at hsucc
  rw [Nat.cast_add, Nat.cast_one]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (by linear_combination hsucc)

private lemma multichoose_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < Ring.choose (α + n - 1) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hrec := multichoose_recurrence α k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hαk : 0 < α + k := by positivity
    nlinarith

private lemma tail_ratio_lower_bound {ν α : ℝ} (hα : 0 ≤ α)
    {u b : ℕ → ℝ} {N : ℕ} (hN1 : 1 ≤ N) (hN2 : 2 * |ν * (ν + 1)| ≤ (N : ℝ))
    (huN : u N ≠ 0) (hb_pos : ∀ n ≥ N, 0 < b n)
    (hrec : ∀ n ≥ N,
      u (n + 1) / b (n + 1) =
        (1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1))) * (u n / b n)) :
    ∃ c₀ > 0, (∀ n ≥ N, 0 < u n / u N) ∧ ∀ n ≥ N, c₀ * b n ≤ |u n| := by
  set K : ℝ := |ν * (ν + 1)|
  have hK_nn : 0 ≤ K := abs_nonneg _
  have hfactor : ∀ n ≥ N,
      (1 + 2 * K / (n + 1 : ℝ)) / (1 + 2 * K / (n : ℝ)) ≤
        1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hn))
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have h2K : 2 * K ≤ (n : ℝ) := le_trans hN2 (by exact_mod_cast hn)
    have hstep1 : 1 - K / ((n : ℝ) * (n + 1)) ≤
        1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) := by
      have h3 : ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) ≤
          K / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      have h4 : K / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) ≤ K / ((n : ℝ) * (n + 1)) :=
        div_le_div_of_nonneg_left hK_nn (by positivity) (by nlinarith)
      linarith
    have hstep2 : (1 + 2 * K / (n + 1 : ℝ)) / (1 + 2 * K / (n : ℝ)) ≤
        1 - K / ((n : ℝ) * (n + 1)) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp [hn_pos.ne', hn1_pos.ne']
      nlinarith
    exact le_trans hstep2 hstep1
  have hpos_fac : ∀ n ≥ N, 0 < 1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1)) :=
    fun n hn ↦ lt_of_lt_of_le (by
      have : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hn))
      positivity) (hfactor n hn)
  have hsign : ∀ n ≥ N, 0 < u n / u N := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [div_self huN]
      exact zero_lt_one
    | succ k hk ih =>
      have hbk := hb_pos k hk
      have hbk1 := hb_pos (k + 1) (Nat.le_succ_of_le hk)
      have hratio : u (k + 1) / u N =
          (1 - ν * (ν + 1) / (((k : ℝ) + α) * ((k : ℝ) + α + 1))) *
            (b (k + 1) / b k) * (u k / u N) := by
        have hrec_k := hrec k hk
        field_simp [hbk.ne', hbk1.ne', huN] at hrec_k ⊢
        linarith
      rw [hratio]
      have hpf := hpos_fac k hk
      positivity
  set c₀ : ℝ := |u N| / (b N * (1 + 2 * K / (N : ℝ)))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hc₀_pos : 0 < c₀ := by
    have hbN := hb_pos N le_rfl
    have huN_pos := abs_pos.mpr huN
    positivity
  refine ⟨c₀, hc₀_pos, hsign, fun n hn ↦ ?_⟩
  have hbound : c₀ * (1 + 2 * K / (n : ℝ)) ≤ |u n| / b n := by
    induction n, hn using Nat.le_induction with
    | base =>
      dsimp [c₀]
      have h2 : (0 : ℝ) < 1 + 2 * K / (N : ℝ) := by positivity
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h2.ne']
    | succ k hk ih =>
      have hbk := hb_pos k hk
      have hbk1 := hb_pos (k + 1) (Nat.le_succ_of_le hk)
      have hposf := hpos_fac k hk
      have habs_rec : |u (k + 1)| / b (k + 1) =
          (1 - ν * (ν + 1) / (((k : ℝ) + α) * ((k : ℝ) + α + 1))) * (|u k| / b k) := by
        have := congrArg abs (hrec k hk)
        rwa [abs_div, abs_of_pos hbk1, abs_mul, abs_of_pos hposf, abs_div, abs_of_pos hbk] at this
      have hk_pos : (0 : ℝ) < k := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hk))
      have hden_pos : (0 : ℝ) < 1 + 2 * K / (k : ℝ) := by positivity
      have hmul : c₀ * (1 + 2 * K / (k + 1 : ℝ)) =
          ((1 + 2 * K / (k + 1 : ℝ)) / (1 + 2 * K / (k : ℝ))) *
            (c₀ * (1 + 2 * K / (k : ℝ))) := by
        symm
        rw [mul_left_comm, div_mul_cancel₀ _ hden_pos.ne', mul_comm]
      rw [habs_rec, Nat.cast_add, Nat.cast_one, hmul]
      exact mul_le_mul (hfactor k hk) ih (by positivity) hposf.le
  have h1_le : 1 ≤ 1 + 2 * K / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hn))
    linarith [show 0 ≤ 2 * K / (n : ℝ) by positivity]
  exact (le_div_iff₀ (hb_pos n hn)).mp (le_trans (by nlinarith) hbound)

private lemma tail_sum_lower_bound {u b : ℕ → ℝ} {N : ℕ} {c₀ t S : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hc₀ : 0 < c₀) (huN : u N ≠ 0)
    (hsu_norm : Summable (fun n : ℕ ↦ ‖u n‖ * t ^ n))
    (hsb : HasSum (fun n : ℕ ↦ b n * t ^ n) S) (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hsign : ∀ n ≥ N, 0 < u n / u N) (hge : ∀ n ≥ N, c₀ * b n ≤ |u n|) :
    c₀ * (S - ∑ n ∈ Finset.range N, b n) - (∑ n ∈ Finset.range N, |u n|) ≤
      |∑' n : ℕ, u n * t ^ n| := by
  have hsu : Summable (fun n : ℕ ↦ u n * t ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow, abs_of_pos ht0] using hsu_norm)
  have hsplit_u := (hsu.sum_add_tsum_nat_add N).symm
  have hsplit_b : S =
      (∑ n ∈ Finset.range N, b n * t ^ n) + ∑' n : ℕ, b (n + N) * t ^ (n + N) := by
    rw [← hsb.tsum_eq, hsb.summable.sum_add_tsum_nat_add N]
  have hhead_u : |∑ n ∈ Finset.range N, u n * t ^ n| ≤ ∑ n ∈ Finset.range N, |u n| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
      rw [abs_mul, abs_pow, abs_of_pos ht0]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0.le ht1.le)
  have hhead_b : ∑ n ∈ Finset.range N, b n * t ^ n ≤ ∑ n ∈ Finset.range N, b n :=
    Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (hb_nn n) (pow_le_one₀ ht0.le ht1.le)
  let sgn : ℝ := if 0 < u N then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp [sgn]
    split_ifs
    · norm_num
    · norm_num
  have hterm_eq : ∀ n : ℕ,
      |u (n + N)| * t ^ (n + N) = sgn * (u (n + N) * t ^ (n + N)) := fun n ↦ by
    have hpos := hsign (n + N) (Nat.le_add_left N n)
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_pos ((div_pos_iff_of_pos_right h).mp hpos), one_mul]
    · have hneg : u N < 0 := lt_of_le_of_ne (le_of_not_gt h) huN
      have huneg : u (n + N) < 0 := by
        by_contra hge0
        push Not at hge0
        exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hge0 hneg.le) hpos
      rw [abs_of_neg huneg]
      ring
  have htail_eq : |∑' n : ℕ, u (n + N) * t ^ (n + N)| = ∑' n : ℕ, |u (n + N)| * t ^ (n + N) := by
    simp_rw [hterm_eq]
    rw [tsum_mul_left]
    have hnn : 0 ≤ sgn * ∑' n : ℕ, u (n + N) * t ^ (n + N) := by
      rw [← tsum_mul_left]
      refine tsum_nonneg fun n ↦ ?_
      rw [← hterm_eq n]
      positivity
    calc |∑' n : ℕ, u (n + N) * t ^ (n + N)|
        = |sgn * ∑' n : ℕ, u (n + N) * t ^ (n + N)| := by rw [abs_mul, hsgn_abs, one_mul]
      _ = sgn * ∑' n : ℕ, u (n + N) * t ^ (n + N) := abs_of_nonneg hnn
  have htail_ge : c₀ * ∑' n : ℕ, b (n + N) * t ^ (n + N) ≤
      ∑' n : ℕ, |u (n + N)| * t ^ (n + N) := by
    rw [← tsum_mul_left]
    refine (((summable_nat_add_iff N).mpr hsb.summable).mul_left c₀).tsum_le_tsum (fun n ↦ ?_)
      (by simpa [Real.norm_eq_abs] using (summable_nat_add_iff N).mpr hsu_norm)
    calc c₀ * (b (n + N) * t ^ (n + N)) = (c₀ * b (n + N)) * t ^ (n + N) := by ring
      _ ≤ |u (n + N)| * t ^ (n + N) :=
        mul_le_mul_of_nonneg_right (hge (n + N) (Nat.le_add_left N n)) (pow_nonneg ht0.le _)
  have htri : |∑' n : ℕ, u (n + N) * t ^ (n + N)| - |∑ n ∈ Finset.range N, u n * t ^ n| ≤
      |∑' n : ℕ, u n * t ^ n| := by
    rw [hsplit_u]
    simpa [sub_neg_eq_add, add_comm] using
      abs_sub_abs_le_abs_sub (∑' n : ℕ, u (n + N) * t ^ (n + N))
        (-(∑ n ∈ Finset.range N, u n * t ^ n))
  rw [htail_eq] at htri
  nlinarith

/-- In the non-terminating regime, `|assocLegendreHypergeom ν m θ| → +∞` as `θ → π⁻`. -/
theorem tendsto_abs_assocLegendreHypergeom_atTop_southPole {ν m : ℝ}
    (h₁ : ∀ k : ℕ, ν - |m| ≠ k) (h₂ : ∀ k : ℕ, (-ν - 1) - |m| ≠ k) :
    Tendsto (fun θ ↦ |assocLegendreHypergeom ν m θ|) (𝓝[<] π) atTop := by
  set α : ℝ := |m|
  set a : ℝ := α - ν
  set b : ℝ := ν + α + 1
  set c : ℝ := α + 1
  have hα_nn : 0 ≤ α := abs_nonneg m
  have hc : 0 < c := by positivity
  set u : ℕ → ℝ := ordinaryHypergeometricCoefficient a b c
  have hu_ne : ∀ n : ℕ, u n ≠ 0 :=
    hypergeom_coeff_ne_zero (fun k hk ↦ h₁ k (by linarith)) (fun k hk ↦ h₂ k (by linarith)) hc
  have hr₀ : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius :=
    ordinaryHypergeometricSeries_radius_ge_one hc
  set N : ℕ := max 1 (Nat.ceil (2 * |ν * (ν + 1)|)) + 1
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 * |ν * (ν + 1)| ≤ (N : ℝ) := by
    have h1 : 2 * |ν * (ν + 1)| ≤ (Nat.ceil (2 * |ν * (ν + 1)|) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * |ν * (ν + 1)|) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 1 _) (Nat.le_succ _)
    linarith
  have hu_tsum : ∀ t : ℝ, ordinaryHypergeometric a b c t = ∑' n : ℕ, u n * t ^ n := fun t ↦ by
    rw [ordinaryHypergeometric_eq_tsum]
    simp [u]
  have ht_tend : Tendsto (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (𝓝[<] π) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) := by fun_prop
      simpa using (hcont.tendsto π).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
      exact (sin_half_sq_mem_Ioo hθ).2
  have h1mt : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
      simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  by_cases hm : m = 0
  · have hα0 : α = 0 := by simp [α, hm]
    let bv : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
    have hrec_b : ∀ n ≥ N,
        u (n + 1) / bv (n + 1) =
          (1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1))) * (u n / bv n) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hn))
      have hn1_pos : (0 : ℝ) < n + 1 := by positivity
      have hr := hypergeom_coeff_recurrence (a := a) (b := b) hc n
      change ((n + 1 : ℝ) * (c + n)) * u (n + 1) = (a + n) * (b + n) * u n at hr
      have hcn : c + (n : ℝ) = n + 1 := by
        simp only [c, hα0]
        ring
      have hab : (a + (n : ℝ)) * (b + (n : ℝ)) =
          ((n : ℝ) + α) * ((n : ℝ) + α + 1) - ν * (ν + 1) := by
        simp only [a, b]
        ring
      rw [hcn, hab] at hr
      rw [hα0, add_zero] at hr ⊢
      dsimp [bv]
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos.ne', hn1_pos.ne'] at hr ⊢
      linear_combination hr
    obtain ⟨c₀, hc₀_pos, hsign, hge⟩ := tail_ratio_lower_bound hα_nn hN1 hN2 (hu_ne N)
      (fun n hn ↦ by
        have : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN1 hn))
        dsimp [bv]
        positivity) hrec_b
    let C₁ : ℝ := ∑ n ∈ Finset.range N, |u n|
    let C₂ : ℝ := ∑ n ∈ Finset.range N, bv n
    have hlog_top : Tendsto (fun t : ℝ ↦ c₀ * (-Real.log (1 - t) - C₂) - C₁) (𝓝[<] 1) atTop :=
      (((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1mt)).atTop_add
        tendsto_const_nhds).const_mul_atTop hc₀_pos).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' _ ?_ (hlog_top.comp ht_tend)
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    have htI := sin_half_sq_mem_Ioo hθ
    have hsum_bv : HasSum (fun n : ℕ ↦ bv n * (Real.sin (θ / 2) ^ 2) ^ n)
        (-Real.log (1 - Real.sin (θ / 2) ^ 2)) := by
      rw [← hasSum_nat_add_iff' 1]
      have habs_lt : |Real.sin (θ / 2) ^ 2| < 1 := by
        rw [abs_of_pos htI.1]
        exact htI.2
      convert Real.hasSum_pow_div_log_of_abs_lt_one habs_lt using 1
      · ext n
        dsimp [bv]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      · simp [bv]
    have hlow := tail_sum_lower_bound htI.1 htI.2 hc₀_pos (hu_ne N)
      (summable_norm_of_radius_ge_one hr₀ htI.1.le htI.2) hsum_bv
      (fun n ↦ by
        dsimp [bv]
        positivity) hsign hge
    rw [← hu_tsum] at hlow
    have hEq : assocLegendreHypergeom ν m θ =
        ordinaryHypergeometric a b c (Real.sin (θ / 2) ^ 2) := by
      simp [assocLegendreHypergeom_apply, a, b, c, α, hm]
    rwa [hEq]
  · have hα_pos : 0 < α := abs_pos.mpr hm
    let bv : ℕ → ℝ := fun n ↦ Ring.choose (α + n - 1) n
    have hrec_b : ∀ n ≥ N,
        u (n + 1) / bv (n + 1) =
          (1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1))) * (u n / bv n) := fun n _ ↦ by
      have hn1_pos : (0 : ℝ) < n + 1 := by positivity
      have hnα_pos : 0 < (n : ℝ) + α := by positivity
      have hnα1_pos : 0 < (n : ℝ) + α + 1 := by positivity
      have hbn_pos : 0 < bv n := multichoose_pos hα_pos n
      have hbn1_pos : 0 < bv (n + 1) := multichoose_pos hα_pos (n + 1)
      have hr : (n + 1 : ℝ) * ((n : ℝ) + α + 1) * u (n + 1) =
          (((n : ℝ) + α) * ((n : ℝ) + α + 1) - ν * (ν + 1)) * u n := by
        have h' := hypergeom_coeff_recurrence (a := a) (b := b) hc n
        change ((n + 1 : ℝ) * (c + n)) * u (n + 1) = (a + n) * (b + n) * u n at h'
        have hcn : c + (n : ℝ) = (n : ℝ) + α + 1 := by
          simp only [c]
          ring
        have hab : (a + (n : ℝ)) * (b + (n : ℝ)) =
            ((n : ℝ) + α) * ((n : ℝ) + α + 1) - ν * (ν + 1) := by
          simp only [a, b]
          ring
        rw [hcn, hab] at h'
        exact h'
      have hbm : (n + 1 : ℝ) * bv (n + 1) = (α + n) * bv n := multichoose_recurrence α n
      have hfac_ne :
          (n + 1 : ℝ) * ((n : ℝ) + α + 1) * ((n : ℝ) + α) * (bv n * bv (n + 1)) ≠ 0 := by
        positivity
      apply mul_left_cancel₀ hfac_ne
      have hL : (n + 1 : ℝ) * ((n : ℝ) + α + 1) * ((n : ℝ) + α) * (bv n * bv (n + 1)) *
          (u (n + 1) / bv (n + 1)) =
          ((n : ℝ) + α) * bv n * ((n + 1 : ℝ) * ((n : ℝ) + α + 1) * u (n + 1)) := by
        field_simp [hbn1_pos.ne']
      have hR : (n + 1 : ℝ) * ((n : ℝ) + α + 1) * ((n : ℝ) + α) * (bv n * bv (n + 1)) *
          ((1 - ν * (ν + 1) / (((n : ℝ) + α) * ((n : ℝ) + α + 1))) * (u n / bv n)) =
          (((n : ℝ) + α) * ((n : ℝ) + α + 1) - ν * (ν + 1)) * u n *
            ((n + 1 : ℝ) * bv (n + 1)) := by
        field_simp [hbn_pos.ne', hnα_pos.ne', hnα1_pos.ne']
      rw [hL, hR, hr, hbm]
      ring
    obtain ⟨c₀, hc₀_pos, hsign, hge⟩ := tail_ratio_lower_bound hα_nn hN1 hN2 (hu_ne N)
      (fun n _ ↦ multichoose_pos hα_pos n) hrec_b
    let C₁ : ℝ := ∑ n ∈ Finset.range N, |u n|
    let C₂ : ℝ := ∑ n ∈ Finset.range N, bv n
    have hblow : Tendsto (fun t : ℝ ↦
        c₀ * (4 * t) ^ (α / 2) * (1 - t) ^ (-(α / 2)) -
          (c₀ * C₂ + C₁) * (4 * t * (1 - t)) ^ (α / 2)) (𝓝[<] 1) atTop := by
      have hpow_top : Tendsto (fun t : ℝ ↦ (1 - t) ^ (-(α / 2))) (𝓝[<] 1) atTop := by
        have hpos : Tendsto (fun x : ℝ ↦ x ^ (α / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((Real.continuous_rpow_const (by positivity)).tendsto 0 |>.mono_left
              nhdsWithin_le_nhds).trans (by rw [Real.zero_rpow (by positivity)])) ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Real.rpow_pos_of_pos hx _
        refine ((tendsto_inv_nhdsGT_zero.comp hpos).comp h1mt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [Real.rpow_neg (sub_pos.mpr ht).le]
      have h4t : Tendsto (fun t : ℝ ↦ c₀ * (4 * t) ^ (α / 2)) (𝓝[<] 1)
          (𝓝 (c₀ * (4 : ℝ) ^ (α / 2))) := by
        have hcont : Continuous (fun t : ℝ ↦ c₀ * (4 * t) ^ (α / 2)) :=
          continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
            fun _ ↦ Or.inr (by positivity))
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hterm2 : Tendsto (fun t : ℝ ↦ (c₀ * C₂ + C₁) * (4 * t * (1 - t)) ^ (α / 2))
          (𝓝[<] 1) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ (c₀ * C₂ + C₁) * (4 * t * (1 - t)) ^ (α / 2)) := by
          have hpoly : Continuous (fun t : ℝ ↦ 4 * t * (1 - t)) := by fun_prop
          exact continuous_const.mul (hpoly.rpow_const fun _ ↦ Or.inr (by positivity))
        simpa [Real.zero_rpow (by positivity : α / 2 ≠ 0)] using
          (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa [sub_eq_add_neg] using
        (h4t.pos_mul_atTop (by positivity) hpow_top).atTop_add hterm2.neg
    refine tendsto_atTop_mono' _ ?_ (hblow.comp ht_tend)
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    set t : ℝ := Real.sin (θ / 2) ^ 2
    have htI : t ∈ Set.Ioo (0 : ℝ) 1 := sin_half_sq_mem_Ioo hθ
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr htI.2
    have hsum_bv : HasSum (fun n : ℕ ↦ bv n * t ^ n) (1 / (1 - t) ^ α) := by
      have ht_ball : t ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos htI.1]
        exact ENNReal.ofReal_lt_one.mpr htI.2
      simpa [bv, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
        (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero α).hasSum ht_ball
    have hlow := tail_sum_lower_bound htI.1 htI.2 hc₀_pos (hu_ne N)
      (summable_norm_of_radius_ge_one hr₀ htI.1.le htI.2) hsum_bv
      (fun n ↦ (multichoose_pos hα_pos n).le) hsign hge
    rw [← hu_tsum] at hlow
    have hsin_sq : Real.sin θ ^ 2 = 4 * t * (1 - t) := by
      rw [show t = (1 - Real.cos θ) / 2 from sin_half_sq_eq θ, Real.sin_sq]
      ring
    have hsin_pow : (Real.sin θ) ^ α = (4 * t * (1 - t)) ^ (α / 2) := by
      rw [← hsin_sq, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsp.le]
      congr 1
      ring
    have hprod_pow : (4 * t * (1 - t)) ^ (α / 2) * (1 / (1 - t) ^ α) =
        (4 * t) ^ (α / 2) * (1 - t) ^ (-(α / 2)) := by
      rw [Real.mul_rpow (by linarith [htI.1]) h1mt_pos.le, one_div, ← Real.rpow_neg h1mt_pos.le,
        mul_assoc, ← Real.rpow_add h1mt_pos]
      congr 2
      ring
    rw [assocLegendreHypergeom_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsp α), hsin_pow]
    have hnn : 0 ≤ (4 * t * (1 - t)) ^ (α / 2) := by
      have ht0 := htI.1
      positivity
    calc c₀ * (4 * t) ^ (α / 2) * (1 - t) ^ (-(α / 2)) -
            (c₀ * C₂ + C₁) * (4 * t * (1 - t)) ^ (α / 2)
        = (4 * t * (1 - t)) ^ (α / 2) * (c₀ * (1 / (1 - t) ^ α - C₂) - C₁) := by
          linear_combination -c₀ * hprod_pow
      _ ≤ (4 * t * (1 - t)) ^ (α / 2) * |ordinaryHypergeometric a b c t| :=
          mul_le_mul_of_nonneg_left hlow hnn

/-! ### Main Public Theorems -/

/-- General south-pole regularity characterization for all real `ν, m`: a nontrivial north-pole
regular solution of the associated Legendre ODE is regular at `θ = π⁻` if and only if
`ν - |m| ∈ ℕ` or `(-ν - 1) - |m| ∈ ℕ`. -/
theorem isRegularAtSouthPole_iff_general {ν m : ℝ} {Θ : ℝ → ℝ}
    (hsol : IsAssocLegendreSol ν m Θ) (hreg : IsRegularAtNorthPole Θ)
    (hne : ∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0) :
    IsRegularAtSouthPole Θ ↔
      (∃ k : ℕ, ν - |m| = k) ∨ (∃ k : ℕ, (-ν - 1) - |m| = k) := by
  obtain ⟨C, hC⟩ := eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole hsol hreg
  have hC_ne : C ≠ 0 := by
    rintro rfl
    rcases hne with ⟨θ, hθ, hΘ⟩
    exact hΘ (by simpa using hC θ hθ)
  have hEq : Θ =ᶠ[𝓝[<] π] fun θ ↦ C * assocLegendreHypergeom ν m θ := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact hC θ hθ
  constructor
  · intro ⟨B, hB⟩
    by_contra hnot
    push Not at hnot
    have hblow_C : Tendsto (fun θ ↦ |Θ θ|) (𝓝[<] π) atTop := by
      refine ((tendsto_abs_assocLegendreHypergeom_atTop_southPole hnot.1 hnot.2).const_mul_atTop
        (abs_pos.mpr hC_ne)).congr' ?_
      filter_upwards [hEq] with θ hθ
      simp only [hθ, abs_mul]
    obtain ⟨θ, h1, h2⟩ := (Filter.Eventually.and hB
      (hblow_C.eventually (Ioi_mem_atTop (B + 1)))).exists
    linarith
  · intro hterm
    rcases (isRegularAtSouthPole_assocLegendreHypergeom_of_terminating hterm).const_mul C with
      ⟨B, hB⟩
    refine ⟨B, ?_⟩
    filter_upwards [hB, hEq] with θ h1 h2
    rwa [h2]

/-- Singularity dichotomy (Proposition 4.2, `prop:singularity`): for `ν ≥ 0`, every nontrivial
north-pole regular solution of the associated Legendre equation satisfies:
1. in the sectoral case `ν = m > 0`, it is a nonzero multiple of `(sin θ)^m`, regular at both
   poles, and vanishes at both `0⁺` and `π⁻`;
2. in general for `ν ≥ 0`, it is regular at the south pole `θ = π⁻` if and only if
   `ν - |m| = k` for some `k : ℕ`. -/
theorem proposition_singularity_dichotomy {ν m : ℝ} (hν : 0 ≤ ν) {Θ : ℝ → ℝ}
    (hsol : IsAssocLegendreSol ν m Θ) (hreg : IsRegularAtNorthPole Θ)
    (hne : ∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0) :
    ((ν = m ∧ 0 < m) →
      (∃ C ≠ 0, ∀ θ ∈ Set.Ioo 0 π, Θ θ = C * (Real.sin θ) ^ m) ∧
      IsRegularAtSouthPole Θ ∧
      Tendsto Θ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto Θ (𝓝[<] π) (𝓝 0)) ∧
    (IsRegularAtSouthPole Θ ↔ ∃ k : ℕ, ν - |m| = k) := by
  have hiff : IsRegularAtSouthPole Θ ↔ ∃ k : ℕ, ν - |m| = k := by
    rw [isRegularAtSouthPole_iff_general hsol hreg hne]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨k, hk⟩)
    · exact h
    · exfalso
      linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg m]
  refine ⟨?_, hiff⟩
  rintro ⟨hνm, hm⟩
  obtain ⟨C, hC⟩ := eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole hsol hreg
  have hC_ne : C ≠ 0 := by
    rintro rfl
    rcases hne with ⟨θ, hθ, hΘ⟩
    exact hΘ (by simpa using hC θ hθ)
  have hformula : ∀ θ ∈ Set.Ioo 0 π, Θ θ = C * (Real.sin θ) ^ m := fun θ hθ ↦ by
    rw [hC θ hθ, hνm, assocLegendreHypergeom_sectoral_of_nonneg hm.le]
  have hS : IsRegularAtSouthPole Θ :=
    hiff.mpr ⟨0, by rw [hνm, abs_of_pos hm, sub_self, Nat.cast_zero]⟩
  have hcont : Continuous (fun θ : ℝ ↦ C * (Real.sin θ) ^ m) :=
    continuous_const.mul (Real.continuous_sin.rpow_const fun _ ↦ Or.inr hm.le)
  have hlim0 : Tendsto Θ (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa [Real.zero_rpow hm.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      : Tendsto (fun θ : ℝ ↦ C * (Real.sin θ) ^ m) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact (hformula θ hθ).symm
  have hlimpi : Tendsto Θ (𝓝[<] π) (𝓝 0) := by
    refine (by simpa [Real.zero_rpow hm.ne'] using (hcont.tendsto π).mono_left nhdsWithin_le_nhds
      : Tendsto (fun θ : ℝ ↦ C * (Real.sin θ) ^ m) (𝓝[<] π) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact (hformula θ hθ).symm
  exact ⟨⟨C, hC_ne, hformula⟩, hS, hlim0, hlimpi⟩

end

end Papers.arxiv_2512_20119
