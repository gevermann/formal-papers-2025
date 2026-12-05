module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Siebert, "Simple in-place yet
   comparison-optimal Mergesort", arXiv:2509.24540, https://arxiv.org/abs/2509.24540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24540.Defs
public import Mathlib.Computability.AkraBazzi.AkraBazzi
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Akra–Bazzi Recurrence Analysis for In-Place Merging (Section 3.1)

Formalization of Equation (2) (`eqn:recurrence`) and its Akra–Bazzi solution in Section 3.1
(`sec:analysis`, `main.tex`, lines 820–841) of Christian Siebert,
*Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`), instantiated directly
via Mathlib's `AkraBazziRecurrence`.

## Main definitions

* `mergeAkraA`, `mergeAkraB`: the recurrence weights `a_i = 1` and contraction ratios
  `b_i = 1 / 2` for `i : Fin 2` (`main.tex`, lines 834–835).
* `mergeAkraG`: the logarithmic driving term `g(x) = c₁ * Real.log (max x 1) + c₂`.

## Main results

* `mergeAkra_p_eq_one`: proof that the Akra–Bazzi exponent satisfies `p = 1`
  (`main.tex`, lines 835–837).
* `akraBazzi_merge_eq2_isBigO`: any recurrence `T(n) = g(n) + 2 * T(⌊n/2⌋)` (`n ≥ 2`,
  `T(0) > 0, T(1) > 0`) satisfies `T =O[atTop] (fun n : ℕ ↦ (n : ℝ))` (`main.tex`, line 838).
* `akraBazzi_merge_balanced_isBigO`: any recurrence
  `T(n) = g(n) + T(⌊n/2⌋) + T(⌈n/2⌉)` (`n ≥ 2`, `T(0) > 0, T(1) > 0`) satisfies
  `T =O[atTop] (fun n : ℕ ↦ (n : ℝ))`.
-/

open Filter Asymptotics

public section

namespace Papers.arxiv_2509_24540

/-- Recurrence weights `a_i = 1` for `i : Fin 2` (`main.tex`, line 835). -/
@[expose] def mergeAkraA : Fin 2 → ℝ := fun _ ↦ 1

/-- Recurrence contraction ratios `b_i = 1 / 2` for `i : Fin 2` (`main.tex`, line 835). -/
@[expose] noncomputable def mergeAkraB : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2

/-- Nonnegative logarithmic driving term `g(x) = c₁ * log(max x 1) + c₂` (`main.tex`, line 834). -/
@[expose] noncomputable def mergeAkraG (c₁ c₂ : ℝ) (x : ℝ) : ℝ :=
  c₁ * Real.log (max x 1) + c₂

/-- For `1 ≤ x`, `mergeAkraG c₁ c₂ x` simplifies to `c₁ * Real.log x + c₂`. -/
theorem mergeAkraG_eq_of_one_le {c₁ c₂ x : ℝ} (hx : 1 ≤ x) :
    mergeAkraG c₁ c₂ x = c₁ * Real.log x + c₂ := by
  simp only [mergeAkraG, max_eq_left hx]

/-- `mergeAkraG c₁ c₂ x` is nonnegative whenever `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem mergeAkraG_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (x : ℝ) :
    0 ≤ mergeAkraG c₁ c₂ x :=
  add_nonneg (mul_nonneg hc₁ (Real.log_nonneg (le_max_right x 1))) hc₂

private theorem growsPolynomially_mergeAkraG {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    AkraBazziRecurrence.GrowsPolynomially (mergeAkraG c₁ c₂) := by
  have h1 : AkraBazziRecurrence.GrowsPolynomially (fun x : ℝ ↦ c₁ * Real.log x + c₂) := by
    refine AkraBazziRecurrence.GrowsPolynomially.add
      (AkraBazziRecurrence.growsPolynomially_log.const_mul)
      AkraBazziRecurrence.growsPolynomially_const ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg hc₁ (Real.log_nonneg hx)
    · filter_upwards with _
      exact hc₂
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [mergeAkraG, max_eq_left hx]

private theorem isLittleO_const_div_log_sq :
    (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have ho := isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos
  have hnat : (fun n : ℕ ↦ Real.log (n : ℝ) ^ (2 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    ho.comp_tendsto tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff] at hnat ⊢
  intro c hc
  filter_upwards [hnat hc, eventually_ge_atTop 3] with n hnc hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_sq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (le_of_lt hlog_sq_pos),
    Real.norm_of_nonneg (le_of_lt hn_pos)] at hnc
  rw [norm_one, Real.norm_of_nonneg (div_nonneg (le_of_lt hn_pos) (le_of_lt hlog_sq_pos))]
  rw [← mul_div_assoc, le_div_iff₀ hlog_sq_pos]
  calc (1 : ℝ) * (Real.log (n : ℝ)) ^ 2
      = (Real.log (n : ℝ)) ^ 2 := one_mul _
    _ ≤ c * (n : ℝ) := hnc

private theorem dist_floor_half_isLittleO :
    (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hbound : (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with n
    rw [norm_one, mul_one, Real.norm_eq_abs]
    have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2 : n ≤ 2 * (n / 2) + 1 := by omega
    have h1R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2R : (n : ℝ) ≤ (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith
  exact hbound.trans_isLittleO isLittleO_const_div_log_sq

private theorem dist_ceil_half_isLittleO :
    (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hbound : (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with n
    rw [norm_one, mul_one, Real.norm_eq_abs]
    have h1 : n ≤ 2 * ((n + 1) / 2) := by omega
    have h2 : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have h1R : (n : ℝ) ≤ (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith
  exact hbound.trans_isLittleO isLittleO_const_div_log_sq

private theorem real_log_le_two_mul_rpow_half {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hsq : x = (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
    norm_num
  have hlog : Real.log x = 2 * Real.log (x ^ (1 / 2 : ℝ)) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  linarith

private theorem asympBound_mergeAkra_isBigO {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hp : AkraBazziRecurrence.p mergeAkraA mergeAkraB = 1) :
    AkraBazziRecurrence.asympBound (mergeAkraG c₁ c₂) mergeAkraA mergeAkraB =O[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  have hsum32 : Summable (fun u : ℕ ↦ ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum2 : Summable (fun u : ℕ ↦ ((u : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum_bound : ∀ n : ℕ,
      ∑ u ∈ Finset.range n, mergeAkraG c₁ c₂ (u : ℝ) / (u : ℝ) ^ (2 : ℝ) ≤
        2 * c₁ * (∑' u : ℕ, ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
          c₂ * (∑' u : ℕ, ((u : ℝ) ^ (2 : ℝ))⁻¹) := by
    intro n
    calc ∑ u ∈ Finset.range n, mergeAkraG c₁ c₂ (u : ℝ) / (u : ℝ) ^ (2 : ℝ)
        ≤ ∑ u ∈ Finset.range n,
            (2 * c₁ * ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹ + c₂ * ((u : ℝ) ^ (2 : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rcases eq_or_ne u 0 with rfl | hu0
          · simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0),
              Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), div_zero, inv_zero,
              mul_zero, add_zero, le_refl]
          · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hu0)
            have hupos : (0 : ℝ) < (u : ℝ) := by linarith
            simp only [mergeAkraG, max_eq_left hu1, add_div]
            have hlog_le := real_log_le_two_mul_rpow_half hu1
            have hdiv1 : c₁ * Real.log (u : ℝ) / (u : ℝ) ^ (2 : ℝ) ≤
                2 * c₁ * ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              have hpow : (u : ℝ) ^ (1 / 2 : ℝ) / (u : ℝ) ^ (2 : ℝ) =
                  ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                rw [← Real.rpow_sub hupos]
                have hsub : (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) := by norm_num
                rw [hsub, Real.rpow_neg (le_of_lt hupos)]
              calc c₁ * Real.log (u : ℝ) / (u : ℝ) ^ (2 : ℝ)
                  ≤ c₁ * (2 * (u : ℝ) ^ (1 / 2 : ℝ)) / (u : ℝ) ^ (2 : ℝ) := by gcongr
                _ = 2 * c₁ * ((u : ℝ) ^ (1 / 2 : ℝ) / (u : ℝ) ^ (2 : ℝ)) := by ring
                _ = 2 * c₁ * ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hpow]
            have hdiv2 : c₂ / (u : ℝ) ^ (2 : ℝ) = c₂ * ((u : ℝ) ^ (2 : ℝ))⁻¹ := div_eq_mul_inv _ _
            linarith
      _ = 2 * c₁ * (∑ u ∈ Finset.range n, ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
            c₂ * (∑ u ∈ Finset.range n, ((u : ℝ) ^ (2 : ℝ))⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * c₁ * (∑' u : ℕ, ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
            c₂ * (∑' u : ℕ, ((u : ℝ) ^ (2 : ℝ))⁻¹) := by
          gcongr
          · exact hsum32.sum_le_tsum _ (fun i _ ↦ by positivity)
          · exact hsum2.sum_le_tsum _ (fun i _ ↦ by positivity)
  set M := 2 * c₁ * (∑' u : ℕ, ((u : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
    c₂ * (∑' u : ℕ, ((u : ℝ) ^ (2 : ℝ))⁻¹)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + M, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [AkraBazziRecurrence.asympBound_def', hp, Real.rpow_one, h11]
  have hsum_nonneg :
      0 ≤ ∑ u ∈ Finset.range n, mergeAkraG c₁ c₂ (u : ℝ) / (u : ℝ) ^ (2 : ℝ) := by
    refine Finset.sum_nonneg fun u _ ↦ div_nonneg ?_ (by positivity)
    unfold mergeAkraG
    exact add_nonneg (mul_nonneg hc₁ (Real.log_nonneg (le_max_right _ _))) hc₂
  have hbound_n := hsum_bound n
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_of_nonneg (mul_nonneg hn_nonneg (by linarith)),
    Real.norm_of_nonneg hn_nonneg]
  nlinarith

/-- Exponent identity (`main.tex`, lines 835–837): for `a_i = 1`, `b_i = 1 / 2` (`k = 2`),
the Akra–Bazzi exponent `p` equals `1`. -/
theorem mergeAkra_p_eq_one {T : ℕ → ℝ} {g : ℝ → ℝ} {r : Fin 2 → ℕ → ℕ}
    (R : AkraBazziRecurrence T g mergeAkraA mergeAkraB r) :
    AkraBazziRecurrence.p mergeAkraA mergeAkraB = 1 := by
  apply R.injective_sumCoeffsExp
  dsimp only
  rw [R.sumCoeffsExp_p_eq_one]
  simp only [Fin.sum_univ_two, mergeAkraA, mergeAkraB, Real.rpow_one]
  norm_num

/-- Equation (2) (`eqn:recurrence`, `main.tex`, lines 821–838) via Mathlib's Akra–Bazzi theorem:
any recurrence `T(n) = (c₁ log(max n 1) + c₂) + 2 * T(⌊n/2⌋)` (`n ≥ 2`, `T(0) > 0, T(1) > 0`,
`c₁, c₂ ≥ 0`) satisfies `T =O[atTop] (fun n : ℕ ↦ (n : ℝ))`. -/
theorem akraBazzi_merge_eq2_isBigO {T : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hT0 : 0 < T 0) (hT1 : 0 < T 1)
    (hrec : ∀ n : ℕ, 2 ≤ n → T n = 2 * T (n / 2) + mergeAkraG c₁ c₂ n) :
    T =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  let R : AkraBazziRecurrence T (mergeAkraG c₁ c₂) mergeAkraA mergeAkraB (fun _ n ↦ n / 2) :=
    { n₀ := 2
      n₀_gt_zero := by omega
      a_pos := fun _ ↦ by norm_num [mergeAkraA]
      b_pos := fun _ ↦ by norm_num [mergeAkraB]
      b_lt_one := fun _ ↦ by norm_num [mergeAkraB]
      g_nonneg := fun x _ ↦ by
        unfold mergeAkraG
        exact add_nonneg (mul_nonneg hc₁ (Real.log_nonneg (le_max_right _ _))) hc₂
      g_grows_poly := growsPolynomially_mergeAkraG hc₁ hc₂
      h_rec := fun n hn ↦ by
        rw [hrec n hn]
        simp only [Fin.sum_univ_two, mergeAkraA, one_mul]
        ring
      T_gt_zero' := fun n hn ↦ by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> assumption
      r_lt_n := fun _ n hn ↦ by omega
      dist_r_b := fun _ ↦ dist_floor_half_isLittleO }
  have hp : AkraBazziRecurrence.p mergeAkraA mergeAkraB = 1 := mergeAkra_p_eq_one R
  exact R.isBigO_asympBound.trans (asympBound_mergeAkra_isBigO hc₁ hc₂ hp)

/-- Balanced floor/ceiling version of Equation (2) (`main.tex`, lines 821–838) via Mathlib's
Akra–Bazzi theorem: any recurrence `T(n) = (c₁ log(max n 1) + c₂) + T(⌊n/2⌋) + T(⌈n/2⌉)`
(`n ≥ 2`, `T(0) > 0, T(1) > 0`, `c₁, c₂ ≥ 0`) satisfies `T =O[atTop] (fun n : ℕ ↦ (n : ℝ))`. -/
theorem akraBazzi_merge_balanced_isBigO {T : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hT0 : 0 < T 0) (hT1 : 0 < T 1)
    (hrec : ∀ n : ℕ, 2 ≤ n → T n = T (n / 2) + T ((n + 1) / 2) + mergeAkraG c₁ c₂ n) :
    T =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  let rFn : Fin 2 → ℕ → ℕ := fun i n ↦ if i = 0 then n / 2 else (n + 1) / 2
  let R : AkraBazziRecurrence T (mergeAkraG c₁ c₂) mergeAkraA mergeAkraB rFn :=
    { n₀ := 2
      n₀_gt_zero := by omega
      a_pos := fun _ ↦ by norm_num [mergeAkraA]
      b_pos := fun _ ↦ by norm_num [mergeAkraB]
      b_lt_one := fun _ ↦ by norm_num [mergeAkraB]
      g_nonneg := fun x _ ↦ by
        unfold mergeAkraG
        exact add_nonneg (mul_nonneg hc₁ (Real.log_nonneg (le_max_right _ _))) hc₂
      g_grows_poly := growsPolynomially_mergeAkraG hc₁ hc₂
      h_rec := fun n hn ↦ by
        rw [hrec n hn]
        simp only [Fin.sum_univ_two, mergeAkraA, rFn, one_mul, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one]
      T_gt_zero' := fun n hn ↦ by
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> assumption
      r_lt_n := fun _ n hn ↦ by
        dsimp only [rFn]; split_ifs <;> omega
      dist_r_b := fun i ↦ by
        fin_cases i
        · simpa [rFn, mergeAkraB] using dist_floor_half_isLittleO
        · simpa [rFn, mergeAkraB] using dist_ceil_half_isLittleO }
  have hp : AkraBazziRecurrence.p mergeAkraA mergeAkraB = 1 := mergeAkra_p_eq_one R
  exact R.isBigO_asympBound.trans (asympBound_mergeAkra_isBigO hc₁ hc₂ hp)

end Papers.arxiv_2509_24540
