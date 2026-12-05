module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.StarCoupon
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exploration Time of Star Models: Tight General and Asymptotic Bounds

Formalization of the general star-family exploration theorem and its corollaries in Section 5.2 of
Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning
Tree Models* (`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `starLowerBound`, `starUpperBound`, `starLowerBound_eq_factored`, `starUpperBound_eq_factored`,
  `stars_exploration_bounds`: general high-probability exploration time bounds for $k \ge 2$
  distinct $n$-vertex stars (`thm:urst-some-stars`).
- `weak_stars_concentration`: relative $(1 \pm \varepsilon)$ concentration around
  $(n - k)\sqrt{\pi k / 2}$ (`thm:weak-stars`).
- `third_stars_tight_bound_exp`, `third_stars_tight_bound`: tight
  $\sqrt{2\pi / 27}\, n^{3/2} \pm n \ln^2 n$ exploration time for $\lceil n / 3 \rceil$ stars
  (`cor:urst-half-stars`).
- `all_stars_exploration_bounds`: $\Theta(n \ln n)$ exploration time for all $n$ stars
  (`cor:urst-all-stars`).

## Source correspondence

- Section 5.2 (`arXiv:2508.03361v1`, `main.tex` L1512–1530, L1742–1834): `thm:weak-stars`,
  `cor:urst-half-stars`, `thm:urst-some-stars`, `cor:urst-all-stars`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal BigOperators Papers.arxiv_2508_03361

private theorem log_le_rpow_div' {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  rw [le_div_iff₀ ha, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)]

private theorem exp_neg_le_inv' {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos x) hx]; linarith [Real.add_one_le_exp x]

private theorem log_four_bounds' : (5 / 4 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 3 / 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private theorem toENNReal_le_ofReal_iff' {x : ℝ} (hx : 0 ≤ x) (e : ℕ∞) :
    ENat.toENNReal e ≤ ENNReal.ofReal x ↔ e ≤ (⌊x⌋₊ : ℕ∞) := by
  cases e with
  | top => simp [ENNReal.ofReal_ne_top]
  | coe m =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast m, ENNReal.ofReal_le_ofReal_iff hx,
      Nat.cast_le, Nat.le_floor_iff hx]

/-! ### Exploration time of arbitrary sets of stars (`thm:urst-some-stars`) -/

/-- Lower bound function $f_-(k)$ in Theorem `thm:urst-some-stars` (`arXiv:2508.03361v1`,
Section 5.2), written in division-free expanded form so that the $k = n$ specialization in
Corollary `cor:urst-all-stars` has no division by zero. -/
noncomputable def starLowerBound (n k : ℕ) (C : ℝ) : ℝ :=
  (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) *
    (((n : ℝ) - (k : ℝ)) - Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) - 2 * Real.sqrt k)

theorem starLowerBound_def (n k : ℕ) (C : ℝ) :
    starLowerBound n k C =
      (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) *
        (((n : ℝ) - (k : ℝ)) - Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) -
          2 * Real.sqrt k) := by
  rw [starLowerBound]

/-- Upper bound function $f_+(k)$ in Theorem `thm:urst-some-stars` (`arXiv:2508.03361v1`,
Section 5.2), written in division-free expanded form. -/
noncomputable def starUpperBound (n k : ℕ) (C : ℝ) : ℝ :=
  (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) *
    (((n : ℝ) - (k : ℝ)) + Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) + 2 * Real.sqrt k)

theorem starUpperBound_def (n k : ℕ) (C : ℝ) :
    starUpperBound n k C =
      (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) *
        (((n : ℝ) - (k : ℝ)) + Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) +
          2 * Real.sqrt k) := by
  rw [starUpperBound]

private theorem starBound_sqrt_factor {n k : ℕ} (hkn : k < n) (C : ℝ) :
    Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) =
      ((n : ℝ) - (k : ℝ)) * Real.sqrt (C * Real.log k / ((n : ℝ) - (k : ℝ))) ∧
    Real.sqrt k =
      ((n : ℝ) - (k : ℝ)) * Real.sqrt ((k : ℝ) / ((n : ℝ) - (k : ℝ)) ^ 2) := by
  let d : ℝ := (n : ℝ) - (k : ℝ)
  have hd_pos : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr hkn); have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  refine ⟨?_, ?_⟩
  · have hrew : C * d * Real.log k = d ^ 2 * (C * Real.log k / d) := by field_simp [hd_ne]
    dsimp only [d] at hrew ⊢; rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le]
  · dsimp only [d] at hd_pos hd_ne ⊢
    rw [Real.sqrt_div (Nat.cast_nonneg k), Real.sqrt_sq hd_pos.le, mul_div_cancel₀ _ hd_ne]

/-- For $k < n$, `starLowerBound n k C` equals the factored ratio formula
$\mathbb{E}[\tau_1](n - k)(1 - \sqrt{C \ln k / (n - k)} - 2 \sqrt{k / (n - k)^2})$ displayed in
Theorem `thm:urst-some-stars`. -/
theorem starLowerBound_eq_factored {n k : ℕ} (hkn : k < n) (C : ℝ) :
    starLowerBound n k C =
      (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) * ((n : ℝ) - (k : ℝ)) *
        (1 - Real.sqrt (C * Real.log k / ((n : ℝ) - (k : ℝ))) -
          2 * Real.sqrt ((k : ℝ) / ((n : ℝ) - (k : ℝ)) ^ 2)) := by
  rcases starBound_sqrt_factor hkn C with ⟨h1, h2⟩; rw [starLowerBound_def, h1, h2]; ring

/-- For $k < n$, `starUpperBound n k C` equals the factored ratio formula
$\mathbb{E}[\tau_1](n - k)(1 + \sqrt{C \ln k / (n - k)} + 2 \sqrt{k / (n - k)^2})$ displayed in
Theorem `thm:urst-some-stars`. -/
theorem starUpperBound_eq_factored {n k : ℕ} (hkn : k < n) (C : ℝ) :
    starUpperBound n k C =
      (∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)) * ((n : ℝ) - (k : ℝ)) *
        (1 + Real.sqrt (C * Real.log k / ((n : ℝ) - (k : ℝ))) +
          2 * Real.sqrt ((k : ℝ) / ((n : ℝ) - (k : ℝ)) ^ 2)) := by
  rcases starBound_sqrt_factor hkn C with ⟨h1, h2⟩; rw [starUpperBound_def, h1, h2]; ring

private theorem card_le_and_three_le_of_stars {n k : ℕ} (hk : 2 ≤ k)
    {S : Finset (SimpleGraph (Fin n))} (hS_card : S.card = k)
    (hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c) :
    k ≤ n ∧ 3 ≤ n := by
  classical
  have hsub : S ⊆ Finset.univ.image (starAt (V := Fin n)) := fun F hF ↦ by
    rcases hS_stars F hF with ⟨c, rfl⟩; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  have hkn : k ≤ n := by
    calc k = S.card := hS_card.symm
      _ ≤ (Finset.univ.image (starAt (V := Fin n))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  refine ⟨hkn, ?_⟩; by_contra hlt3; have hn2 : n = 2 := by omega
  subst hn2
  have hsub1 : S ⊆ {starAt (0 : Fin 2)} := fun F hF ↦ by
    rcases hS_stars F hF with ⟨c, rfl⟩
    rw [Finset.mem_singleton]; ext u v; rw [starAt_adj, starAt_adj]
    fin_cases c <;> fin_cases u <;> fin_cases v <;> decide
  have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
  omega

/-- **Theorem `thm:urst-some-stars`** (`arXiv:2508.03361v1`, Section 5.2): there exists a universal
constant $d > 0$ such that for all $k \ge 2$, $C \ge 2$, and any set $S$ of $k$ distinct $n$-vertex
stars on `Fin n`, for $\mathcal{G} \sim (S, \mathrm{unif})$,
$\mathbb{P}[\max\{f_-(k), \frac{1}{10} k \ln k\} \le \mathrm{Texp}(\mathcal{G}) \le
f_+(k) + C k \ln k] \ge 1 - 3 k^{-d C} - 4 \exp(-d k^{4/5} / \ln k)$. -/
theorem stars_exploration_bounds :
    ∃ d : ℝ, 0 < d ∧
      ∀ {n k : ℕ}, 2 ≤ k →
        ∀ {C : ℝ}, 2 ≤ C →
          ∀ (S : Finset (SimpleGraph (Fin n))), S.card = k →
            (∀ F ∈ S, ∃ c : Fin n, F = starAt c) →
            1 - 3 * (k : ℝ) ^ (-d * C) -
                4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
              (rstMeasure (uniformOnFinset S)).real
                {G : TemporalGraph (Fin n) |
                  ENNReal.ofReal
                      (max (starLowerBound n k C) ((1 / 10 : ℝ) * (k : ℝ) * Real.log k)) ≤
                    ENat.toENNReal (texp G) ∧
                  ENat.toENNReal (texp G) ≤
                    ENNReal.ofReal (starUpperBound n k C + C * (k : ℝ) * Real.log k)} := by
  let c_min : ℝ := min ((18000 : ℝ)⁻¹) (birthdayConcConst / 2)
  have hc_min_pos : 0 < c_min := lt_min (by norm_num) (half_pos birthdayConcConst_pos)
  let K₀ : ℕ := max (10 ^ 10) ⌈(2 : ℝ) ^ (1 / c_min)⌉₊
  have hK₀_pos : 0 < (K₀ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left (10 ^ 10) _))
  let d : ℝ := min c_min ((2 * (K₀ : ℝ))⁻¹)
  have hd_pos : 0 < d := lt_min hc_min_pos (by positivity)
  have hd_le_c' : d ≤ (18000 : ℝ)⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have hd_le_half_bc : d ≤ birthdayConcConst / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hd_le_half : d ≤ 1 / 2 := by linarith [hd_le_c']
  have hd_le_inv : d ≤ (2 * (K₀ : ℝ))⁻¹ := min_le_right _ _
  refine ⟨d, hd_pos, fun {n k} hk {C} hC S hS_card hS_stars ↦ ?_⟩
  rcases card_le_and_three_le_of_stars hk hS_card hS_stars with ⟨hkn, hn3_nat⟩
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  by_cases hk_lt : k < K₀
  · have hlog_ge : (1 / 2 : ℝ) ≤ Real.log k := by
      linarith [Real.log_two_gt_d9,
        Real.log_le_log zero_lt_two (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
    have hrpow_le : (k : ℝ) ^ ((4 : ℝ) / 5) ≤ (K₀ : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)).trans_eq (Real.rpow_one _)).trans
        (by exact_mod_cast hk_lt.le)
    have harg_le1 : d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 := mul_le_mul hd_le_inv hrpow_le (by positivity) (by positivity)
      have h2 : (2 * (K₀ : ℝ))⁻¹ * (K₀ : ℝ) = 1 / 2 := by field_simp [ne_of_gt hK₀_pos]
      linarith
    have hexp1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    have hmono : Real.exp (-1) ≤ Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) :=
      Real.exp_le_exp.mpr (by linarith [show -d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
        -(d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring])
    exact (show 1 - 3 * (k : ℝ) ^ (-d * C) -
        4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤ 0 by
      linarith [Real.rpow_nonneg hk_pos.le (-d * C)]).trans measureReal_nonneg
  · push Not at hk_lt
    have hk_10 : 10 ^ 10 ≤ k := (le_max_left (10 ^ 10) _).trans hk_lt
    have hk_2pow : (2 : ℝ) ^ (1 / c_min) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right (10 ^ 10) _).trans hk_lt))
    let μ := uniformOnFinset S
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (hS_card ▸ hk0))
    have hn3 : 3 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; exact hn3_nat
    let K : Finset (Fin n) := starCentres S; let L : Finset (Fin n) := Finset.univ \ K
    have hK_card : K.card = k := (card_starCentres hn3 hS_stars).trans hS_card
    have hL_card : L.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hK_card]
    let Eτ := ∫ Y : ℕ → Fin k, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure k)
    have hEτ_sqrt : Real.sqrt k ≤ Eτ := sqrt_k_le_integral_birthdayGap hk_10
    have hf_hi_nn : 0 ≤ starUpperBound n k C := by
      rw [starUpperBound_def]
      have hnmk : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
      exact mul_nonneg (le_trans (Real.sqrt_nonneg k) hEτ_sqrt) (by positivity)
    have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    let lo_tot : ℝ := max (starLowerBound n k C) ((1 / 10 : ℝ) * (k : ℝ) * Real.log k)
    let hi_tot : ℝ := starUpperBound n k C + C * (k : ℝ) * Real.log k
    have hhi_tot_nn : 0 ≤ hi_tot := by dsimp only [hi_tot]; positivity
    let Target : Set (TemporalGraph (Fin n)) :=
      {G | ENNReal.ofReal lo_tot ≤ ENat.toENNReal (texp G) ∧
        ENat.toENNReal (texp G) ≤ ENNReal.ofReal hi_tot}
    have hTarget_meas : MeasurableSet Target := measurableSet_texp_interval lo_tot hhi_tot_nn
    rw [show (rstMeasure μ).real Target = 1 - (rstMeasure μ).real Targetᶜ by
      rw [probReal_compl_eq_one_sub hTarget_meas]; ring]
    let EvK : Set (TemporalGraph (Fin n)) :=
      {G | ENNReal.ofReal ((1 / 10 : ℝ) * (k : ℝ) * Real.log k) ≤
          ENat.toENNReal (visitTime G (K : Set (Fin n))) ∧
        ENat.toENNReal (visitTime G (K : Set (Fin n))) ≤ ENNReal.ofReal (C * (k : ℝ) * Real.log k)}
    have hEvK_meas : MeasurableSet EvK :=
      measurableSet_visitTime_interval (K : Set (Fin n)) _ (by positivity)
    have hEvK_compl : (rstMeasure μ).real EvKᶜ ≤
        (k : ℝ) ^ (-d * C) + 4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) := by
      have h1 := visitTime_centres_concentration_explicit hk_10 hkn hC S hS_card hS_stars
      have hcompl : (rstMeasure μ).real EvKᶜ ≤
          (k : ℝ) ^ (-C / 2) +
            4 * Real.exp (-(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) := by
        rw [probReal_compl_eq_one_sub hEvK_meas]; dsimp only [μ, EvK, K] at h1 ⊢; linarith
      refine hcompl.trans (add_le_add (Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
      rw [show -(18000 : ℝ)⁻¹ * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
          -(18000 : ℝ)⁻¹ * ((k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring,
        show -d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
          -d * ((k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring]
      nlinarith [show 0 ≤ (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k by positivity]
    let EvConn : Set (TemporalGraph (Fin n)) := {G | AlwaysConnected G}
    have hEvConn_real : (rstMeasure μ).real EvConnᶜ = 0 := by
      have hT : ∀ F ∈ (S : Set (SimpleGraph (Fin n))), F.IsTree := fun F hF ↦ by
        rcases hS_stars F (Finset.mem_coe.mp hF) with ⟨c, rfl⟩; exact starAt_isTree c
      rw [Measure.real, show EvConnᶜ = {G | ¬AlwaysConnected G} from rfl,
        ae_iff.mp (rstMeasure_ae_alwaysConnected hT μ (uniformOnFinset_compl_eq_zero S)),
        ENNReal.toReal_zero]
    let T₁ : ℕ := ⌊C * (k : ℝ) * Real.log k⌋₊
    have hK_union_L : (K : Set (Fin n)) ∪ (L : Set (Fin n)) = Set.univ := by
      rw [← Finset.coe_union, Finset.union_sdiff_of_subset (Finset.subset_univ K), Finset.coe_univ]
    by_cases hL2 : 2 ≤ L.card
    · have hL_r : (L.card : ℝ) = (n : ℝ) - (k : ℝ) := by rw [hL_card, Nat.cast_sub hkn]
      let t : ℝ := Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * Real.log k)
      let BadL : Set (TemporalGraph (Fin n)) :=
        {G | t + (k : ℝ) + 1 ≤ |((visitTime G (L : Set (Fin n))).toNat : ℝ) - (L.card : ℝ) * Eτ|}
      have hBadL_meas : MeasurableSet BadL :=
        (continuous_abs.measurable.comp (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          (measurable_visitTime_toNat (L : Set (Fin n)))).sub_const _)) measurableSet_Ici
      have hBadL_prob : (rstMeasure μ).real BadL ≤ 2 * (k : ℝ) ^ (-birthdayConcConst * C) := by
        refine (visitTime_noncentres_concentration hk0 S hS_card hS_stars hL2
          (Real.sqrt_nonneg _)).trans_eq ?_
        congr 1; rw [Real.rpow_def_of_pos hk_pos]; congr 1
        have hnmk_pos : 0 < (n : ℝ) - (k : ℝ) := by
          linarith [show (2 : ℝ) ≤ (L.card : ℝ) by exact_mod_cast hL2]
        have hLk_ne : (L.card : ℝ) * (k : ℝ) ≠ 0 := by rw [hL_r]; positivity
        rw [Real.sq_sqrt (by positivity), hL_r]; field_simp [hLk_ne]
      let BadL_shift : Set (TemporalGraph (Fin n)) := (fun G ↦ shift G T₁) ⁻¹' BadL
      have hBadL_shift_prob :
          (rstMeasure μ).real BadL_shift ≤ 2 * (k : ℝ) ^ (-birthdayConcConst * C) := by
        rw [Measure.real, ← Measure.map_apply (measurable_shift T₁) hBadL_meas,
          rstMeasure_map_shift μ T₁, ← Measure.real]; exact hBadL_prob
      have herr_le : t + (k : ℝ) + 1 ≤
          Eτ * (Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) + 2 * Real.sqrt k) := by
        have hnmk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
        have h1 : t ≤ Eτ * Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) := by
          dsimp only [t]; rw [show C * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * Real.log k =
            (C * ((n : ℝ) - (k : ℝ)) * Real.log k) * (k : ℝ) by ring,
            Real.sqrt_mul (by positivity), mul_comm Eτ]
          exact mul_le_mul_of_nonneg_left hEτ_sqrt (Real.sqrt_nonneg _)
        have h2k_eq : 2 * (k : ℝ) = Real.sqrt k * (2 * Real.sqrt k) := by
          calc 2 * (k : ℝ) = 2 * (Real.sqrt k * Real.sqrt k) := by rw [Real.mul_self_sqrt hk_pos.le]
            _ = Real.sqrt k * (2 * Real.sqrt k) := by ring
        linarith [(show (k : ℝ) + 1 ≤ 2 * (k : ℝ) by linarith).trans
          (h2k_eq.le.trans (mul_le_mul_of_nonneg_right hEτ_sqrt (by positivity)))]
      have hsub_compl : Targetᶜ ⊆ EvKᶜ ∪ (EvConnᶜ ∪ (BadL ∪ BadL_shift)) := fun G hG ↦ by
        rw [Set.mem_union, Set.mem_union, Set.mem_union]; by_contra hnot; push Not at hnot
        rcases hnot with ⟨hK_ok, hC_ok, hL_ok, hLs_ok⟩
        rw [Set.mem_compl_iff, not_not] at hK_ok hC_ok
        dsimp only [BadL, Set.mem_ofPred_eq] at hL_ok
        rw [show BadL_shift = (fun G' ↦ shift G' T₁) ⁻¹' BadL from rfl, Set.mem_preimage] at hLs_ok
        dsimp only [BadL, Set.mem_ofPred_eq] at hLs_ok; apply hG
        have hvt_fin : ∀ H : TemporalGraph (Fin n), AlwaysConnected H →
            visitTime H (L : Set (Fin n)) ≠ ⊤ := fun H hH ↦
          ne_top_of_le_ne_top (ENat.natCast_ne_top _)
            ((visitTime_le_texp H _).trans (texp_le_sq_of_alwaysConnected hH))
        have hlo_L : starLowerBound n k C ≤ ((visitTime G (L : Set (Fin n))).toNat : ℝ) := by
          rw [starLowerBound_def]; have habs := (abs_lt.mp (not_le.mp hL_ok)).1
          rw [hL_r] at habs; linarith
        have hhi_L :
            ((visitTime (shift G T₁) (L : Set (Fin n))).toNat : ℝ) ≤ starUpperBound n k C := by
          rw [starUpperBound_def]; have habs := (abs_lt.mp (not_le.mp hLs_ok)).2
          rw [hL_r] at habs; linarith
        refine ⟨?_, ?_⟩
        · rw [ENNReal.ofReal_max]
          refine max_le ?_ (hK_ok.1.trans (ENat.toENNReal_mono (visitTime_le_texp G _)))
          have hcoe : ENat.toENNReal (visitTime G (L : Set (Fin n))) =
              ENNReal.ofReal ((visitTime G (L : Set (Fin n))).toNat : ℝ) := by
            conv_lhs => rw [← ENat.natCast_toNat (hvt_fin G hC_ok)]
            rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_le_ofReal hlo_L).trans
            (hcoe.symm.le.trans (ENat.toENNReal_mono (visitTime_le_texp G _)))
        · have hvtK_le := (toENNReal_le_ofReal_iff' (by positivity) _).mp hK_ok.2
          let T₂ : ℕ := ⌊starUpperBound n k C⌋₊
          have hvtL_le : visitTime (shift G T₁) (L : Set (Fin n)) ≤ (T₂ : ℕ∞) := by
            rw [← ENat.natCast_toNat (hvt_fin (shift G T₁) (hC_ok.shift T₁)), Nat.cast_le]
            exact Nat.le_floor hhi_L
          have htexp_le : texp G ≤ ((T₁ + T₂ : ℕ) : ℕ∞) :=
            (texp_le_natCast_iff G (T₁ + T₂)).mpr fun v₀ ↦ by
              rw [← hK_union_L]
              exact exploresIn_union_shift ((visitTime_le_natCast_iff G _ T₁).mp hvtK_le v₀)
                ((visitTime_le_natCast_iff (shift G T₁) _ T₂).mp hvtL_le)
          have hsum_le : ((T₁ + T₂ : ℕ) : ℝ) ≤ hi_tot := by
            rw [Nat.cast_add]; dsimp only [hi_tot, T₁, T₂]
            linarith [Nat.floor_le (show 0 ≤ C * (k : ℝ) * Real.log k by positivity),
              Nat.floor_le hf_hi_nn]
          exact (ENat.toENNReal_mono htexp_le).trans
            (by rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast];
                exact ENNReal.ofReal_le_ofReal hsum_le)
      have h4_absorb : 4 * (k : ℝ) ^ (-birthdayConcConst * C) ≤ 2 * (k : ℝ) ^ (-d * C) := by
        have hk_c : 2 ≤ (k : ℝ) ^ c_min := by
          have h1 := Real.rpow_le_rpow (by positivity) hk_2pow hc_min_pos.le
          rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel (ne_of_gt hc_min_pos),
            Real.rpow_one] at h1
        have hexp_ge : c_min ≤ (birthdayConcConst - d) * C := by
          have hcm : c_min ≤ birthdayConcConst :=
            (min_le_right _ _).trans (by linarith [birthdayConcConst_pos])
          nlinarith [hd_le_half_bc]
        have h2_le : 2 ≤ (k : ℝ) ^ ((birthdayConcConst - d) * C) :=
          hk_c.trans (Real.rpow_le_rpow_of_exponent_le hk1 hexp_ge)
        have hsplit : (k : ℝ) ^ (-birthdayConcConst * C) *
            (k : ℝ) ^ ((birthdayConcConst - d) * C) = (k : ℝ) ^ (-d * C) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        nlinarith [Real.rpow_pos_of_pos hk_pos (-birthdayConcConst * C)]
      have hunion : (rstMeasure μ).real Targetᶜ ≤
          (rstMeasure μ).real EvKᶜ + ((rstMeasure μ).real EvConnᶜ +
            ((rstMeasure μ).real BadL + (rstMeasure μ).real BadL_shift)) :=
        (measureReal_mono hsub_compl (measure_ne_top _ _)).trans
          ((measureReal_union_le EvKᶜ _).trans (add_le_add le_rfl
            ((measureReal_union_le EvConnᶜ _).trans
              (add_le_add le_rfl (measureReal_union_le BadL BadL_shift)))))
      linarith
    · push Not at hL2
      have hnmk_le1 : (n : ℝ) - (k : ℝ) ≤ 1 := by
        have h1 : n - k ≤ 1 := by rw [← hL_card]; omega
        rw [← Nat.cast_sub hkn]; exact_mod_cast h1
      have hf_lo_nonpos : starLowerBound n k C ≤ 0 := by
        rw [starLowerBound_def]
        refine mul_nonpos_of_nonneg_of_nonpos (le_trans (Real.sqrt_nonneg k) hEτ_sqrt) ?_
        have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt k :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (show 4 ≤ k by omega))
        linarith [Real.sqrt_nonneg (C * ((n : ℝ) - (k : ℝ)) * Real.log k)]
      have hmax_eq : lo_tot = (1 / 10 : ℝ) * (k : ℝ) * Real.log k :=
        max_eq_right (hf_lo_nonpos.trans (by positivity))
      have hsub_compl : Targetᶜ ⊆ EvKᶜ ∪ EvConnᶜ := fun G hG ↦ by
        rw [Set.mem_union]; by_contra hnot; push Not at hnot; rcases hnot with ⟨hK_ok, hC_ok⟩
        rw [Set.mem_compl_iff, not_not] at hK_ok hC_ok; apply hG; refine ⟨?_, ?_⟩
        · rw [hmax_eq]; exact hK_ok.1.trans (ENat.toENNReal_mono (visitTime_le_texp G _))
        · have hvtK_le := (toENNReal_le_ofReal_iff' (by positivity) _).mp hK_ok.2
          have hexp_L : ∀ u : Fin n, ExploresIn (shift G T₁) (L : Set (Fin n)) u (n - 1) :=
            fun u ↦ by
              by_cases hL_ne : L.Nonempty
              · rcases hL_ne with ⟨w, hwL⟩
                have hL_card1 : L.card = 1 := by have := Finset.card_pos.mpr ⟨w, hwL⟩; omega
                rcases Finset.card_eq_one.mp hL_card1 with ⟨z, hLz⟩
                have hzw : w = z := Finset.mem_singleton.mp (hLz ▸ hwL)
                rcases alwaysConnected_reachable_of_card_sub_one hC_ok T₁ u w with ⟨p⟩
                simp only [Fintype.card_fin] at p; refine ⟨w, p, ?_⟩
                rw [hLz, ← hzw, Finset.coe_singleton, Set.singleton_subset_iff]
                exact p.end_mem_visited
              · rw [Finset.not_nonempty_iff_eq_empty.mp hL_ne, Finset.coe_empty]
                exact ⟨u, TemporalWalk.nil (shift G T₁) (n - 1) u, Set.empty_subset _⟩
          have htexp_le : texp G ≤ ((T₁ + (n - 1) : ℕ) : ℕ∞) :=
            (texp_le_natCast_iff G (T₁ + (n - 1))).mpr fun v₀ ↦ by
              rw [← hK_union_L]
              exact exploresIn_union_shift ((visitTime_le_natCast_iff G _ T₁).mp hvtK_le v₀) hexp_L
          have hnm1_le_hi : ((n - 1 : ℕ) : ℝ) ≤ starUpperBound n k C := by
            have h1 : n - 1 ≤ k := by have : n - k ≤ 1 := by rw [← hL_card]; omega
                                      omega
            have hk_le : ((n - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
              linarith [show ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast h1]
            rw [starUpperBound_def]
            have h2k_eq : 2 * (k : ℝ) = Real.sqrt k * (2 * Real.sqrt k) := by
              rw [show Real.sqrt k * (2 * Real.sqrt k) =
                2 * (Real.sqrt k * Real.sqrt k) by ring, Real.mul_self_sqrt hk_pos.le]
            have hnmk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
            exact hk_le.trans (h2k_eq.le.trans (mul_le_mul hEτ_sqrt
              (by linarith [Real.sqrt_nonneg (C * ((n : ℝ) - (k : ℝ)) * Real.log k)])
              (by positivity) (le_trans (Real.sqrt_nonneg k) hEτ_sqrt)))
          have hsum_le : ((T₁ + (n - 1) : ℕ) : ℝ) ≤ hi_tot := by
            rw [Nat.cast_add]; dsimp only [hi_tot, T₁]
            linarith [Nat.floor_le (show 0 ≤ C * (k : ℝ) * Real.log k by positivity)]
          exact (ENat.toENNReal_mono htexp_le).trans
            (by rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast];
                exact ENNReal.ofReal_le_ofReal hsum_le)
      have hunion : (rstMeasure μ).real Targetᶜ ≤
          (rstMeasure μ).real EvKᶜ + (rstMeasure μ).real EvConnᶜ :=
        (measureReal_mono hsub_compl (measure_ne_top _ _)).trans (measureReal_union_le EvKᶜ EvConnᶜ)
      linarith [Real.rpow_nonneg hk_pos.le (-d * C)]

/-! ### Corollaries: relative concentration, $\lceil n/3 \rceil$ stars, and all $n$ stars -/

private theorem ofReal_interval_sub_abs_texp {n : ℕ} {lo hi M Δ : ℝ}
    (hlo : M - Δ ≤ lo) (hhi0 : 0 ≤ hi) (hhi : hi ≤ M + Δ) :
    {G : TemporalGraph (Fin n) |
      ENNReal.ofReal lo ≤ ENat.toENNReal (texp G) ∧
        ENat.toENNReal (texp G) ≤ ENNReal.ofReal hi} ⊆
      {G : TemporalGraph (Fin n) | texp G < ⊤ ∧ |((texp G).toNat : ℝ) - M| ≤ Δ} := by
  rintro G ⟨h1, h2⟩
  have hfin : texp G ≠ ⊤ := fun htop ↦ by simp [htop, ENNReal.ofReal_ne_top] at h2
  have hcoe : ENat.toENNReal (texp G) = ENNReal.ofReal ((texp G).toNat : ℝ) := by
    conv_lhs => rw [← ENat.natCast_toNat hfin]
    rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  rw [hcoe] at h1 h2
  have hge := (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1
  have hle := (ENNReal.ofReal_le_ofReal_iff hhi0).mp h2
  exact ⟨lt_top_iff_ne_top.mpr hfin, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem div_log_ge_rpow_three_fifths {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) :
    (d / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog5 : Real.log k ≤ 5 * (k : ℝ) ^ ((1 : ℝ) / 5) := by
    linarith [log_le_rpow_div' hk_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  have hsplit : (k : ℝ) ^ ((4 : ℝ) / 5) =
      (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hk_pos]; norm_num
  rw [le_div_iff₀ hlog_pos, hsplit]
  have hm := mul_le_mul_of_nonneg_left hlog5
    (show 0 ≤ (d / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) by positivity)
  linarith [show (d / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) * (5 * (k : ℝ) ^ ((1 : ℝ) / 5)) =
    d * ((k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5)) by ring]

private theorem exp_k45_le_rpow_neg_three_fifths {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) :
    4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
      (20 / d) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg := div_log_ge_rpow_three_fifths hk hd
  have hpos : 0 < (d / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) := by positivity
  rw [show -d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
    -(d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring]
  have hi := (exp_neg_le_inv' (lt_of_lt_of_le hpos harg)).trans (inv_anti₀ hpos harg)
  have heq : 4 * ((d / 5) * (k : ℝ) ^ ((3 : ℝ) / 5))⁻¹ =
      (20 / d) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
    rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hk_pos.le, mul_inv, inv_div]
    ring
  linarith

private theorem starBounds_approx {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) (C : ℝ) :
    let D := (n : ℝ) - (k : ℝ)
    let s := Real.sqrt (Real.pi * (k : ℝ) / 2)
    let err := 2 * D + 2 * s * (Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k)
    D * s - err ≤ starLowerBound n k C ∧
      0 ≤ starUpperBound n k C ∧
      starUpperBound n k C ≤ D * s + err := by
  intro D s err
  have hk0 : 0 < k := by omega
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
  rcases integral_birthdayGap_bounds hk0 with ⟨hlo, hhi⟩
  rw [starLowerBound_def, starUpperBound_def]
  generalize ∫ X : ℕ → Fin k, (birthdayGap X 0 : ℝ) ∂(unifSeqMeasure k) = Eτ at hlo hhi ⊢
  have hs_ge2 : 2 ≤ s := Real.le_sqrt_of_sq_le (by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_gt_three])
  have hEτ_nn : 0 ≤ Eτ := by linarith
  have hEτ_2s : Eτ ≤ 2 * s := by linarith
  let δ := Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k
  have hED_lo : (s - 2) * D ≤ Eτ * D := mul_le_mul_of_nonneg_right (by linarith) hD_nn
  have hED_hi : Eτ * D ≤ (s + 2) * D := mul_le_mul_of_nonneg_right (by linarith) hD_nn
  have hEδ : Eτ * δ ≤ 2 * s * δ := mul_le_mul_of_nonneg_right hEτ_2s (by positivity)
  rw [show (n : ℝ) - (k : ℝ) - Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) -
      2 * Real.sqrt k = D - δ by dsimp only [D, δ]; ring,
    show (n : ℝ) - (k : ℝ) + Real.sqrt (C * ((n : ℝ) - (k : ℝ)) * Real.log k) +
      2 * Real.sqrt k = D + δ by dsimp only [D, δ]; ring]
  exact ⟨by dsimp only [err]; linarith, mul_nonneg hEτ_nn (by positivity),
    by dsimp only [err]; linarith⟩

/-- **Theorem `thm:weak-stars`** (`arXiv:2508.03361v1`, Section 5.2): for every $\varepsilon > 0$,
there exists $N_\varepsilon$ such that whenever $N_\varepsilon \le k \le n - N_\varepsilon \sqrt{n}
\ln n$ and $S$ is a set of $k$ distinct $n$-vertex stars on `Fin n`, for $\mathcal{G} \sim
(S, \mathrm{unif})$ and $T = (n - k)\sqrt{\pi k / 2}$,
$\mathbb{P}[|\mathrm{Texp}(\mathcal{G}) - T| \le \varepsilon T] \ge 1 - \varepsilon$. -/
theorem weak_stars_concentration {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, ∀ {n k : ℕ}, N_ε ≤ k →
      (k : ℝ) ≤ (n : ℝ) - (N_ε : ℝ) * Real.sqrt n * Real.log n →
      ∀ (S : Finset (SimpleGraph (Fin n))), S.card = k →
        (∀ F ∈ S, ∃ c : Fin n, F = starAt c) →
        let T := ((n : ℝ) - (k : ℝ)) * Real.sqrt (Real.pi * (k : ℝ) / 2)
        1 - ε ≤ (rstMeasure (uniformOnFinset S)).real
          {G : TemporalGraph (Fin n) | texp G < ⊤ ∧ |((texp G).toNat : ℝ) - T| ≤ ε * T} := by
  rcases stars_exploration_bounds with ⟨d, hd_pos, hstars⟩
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _; have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  set w : ℝ := max (max 100 ((32 / ε₀) ^ 2))
    (max ((6 / ε₀) ^ (1 / (2 * d))) ((40 / (d * ε₀)) ^ ((5 : ℝ) / 3)))
  refine ⟨⌈w⌉₊, fun {n k} hk hkn_gap S hS_card hS_stars ↦ ?_⟩; intro T
  have hw_100 : 100 ≤ w := (le_max_left 100 _).trans (le_max_left _ _)
  have hw_sq : (32 / ε₀) ^ 2 ≤ w := (le_max_right 100 _).trans (le_max_left _ _)
  have hw_d1 : (6 / ε₀) ^ (1 / (2 * d)) ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hw_d2 : (40 / (d * ε₀)) ^ ((5 : ℝ) / 3) ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hk_w : w ≤ (k : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast hk)
  have hk100 : 100 ≤ k := by exact_mod_cast (hw_100.trans hk_w)
  have hk2 : 2 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  rcases card_le_and_three_le_of_stars hk2 hS_card hS_stars with ⟨hkn, _⟩
  have : IsProbabilityMeasure (uniformOnFinset S) :=
    isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (hS_card ▸ hk0))
  have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  let D : ℝ := (n : ℝ) - (k : ℝ); let s : ℝ := Real.sqrt (Real.pi * (k : ℝ) / 2)
  have hsqrt_k10 : 10 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by exact_mod_cast hk100)
  have hlogk_ge1 : 1 ≤ Real.log k := (by norm_num : (1 : ℝ) ≤ 5 / 4).trans
    (log_four_bounds'.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk4)))
  have hD_ge : w * Real.sqrt k * Real.log k ≤ D := by
    have h1 := mul_le_mul (Nat.le_ceil w) (Real.sqrt_le_sqrt hn_ge_k)
      (Real.sqrt_nonneg k) (by positivity)
    have h2 := mul_le_mul h1 (Real.log_le_log hk_pos hn_ge_k) (by linarith) (by positivity)
    dsimp only [D]; linarith only [h2, hkn_gap]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hs_ge : Real.sqrt k ≤ s := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs_ge
  have hT_eq : T = D * s := rfl
  have hT_pos : 0 < T := mul_pos hD_pos hs_pos
  have hT_ge_wklog : w * (k : ℝ) * Real.log k ≤ T := by
    calc w * (k : ℝ) * Real.log k
        = w * (Real.sqrt k * Real.sqrt k) * Real.log k := by rw [Real.mul_self_sqrt hk_pos.le]
      _ = (w * Real.sqrt k * Real.log k) * Real.sqrt k := by ring
      _ ≤ D * s := mul_le_mul hD_ge hs_ge (Real.sqrt_nonneg k) hD_pos.le
  have h32_εw : 32 ≤ ε₀ * w := by
    have h1 : 1 ≤ 32 / ε₀ := (le_div_iff₀ hε₀_pos).mpr (by linarith only [hε₀_half])
    have h2 : 32 / ε₀ ≤ w := (by nlinarith only [h1] : 32 / ε₀ ≤ (32 / ε₀) ^ 2).trans hw_sq
    linarith only [(div_le_iff₀ hε₀_pos).mp h2]
  have h32_εs : 32 ≤ ε₀ * s := by
    have hsw : 32 / ε₀ ≤ s :=
      (Real.le_sqrt_of_sq_le hw_sq).trans ((Real.sqrt_le_sqrt hk_w).trans hs_ge)
    linarith only [(div_le_iff₀ hε₀_pos).mp hsw]
  have hpA : 2 * D ≤ (ε₀ / 4) * T := by rw [hT_eq]; nlinarith only [hD_pos, h32_εs]
  have hpB : 2 * s * Real.sqrt (2 * D * Real.log k) ≤ (ε₀ / 4) * T := by
    have hsq : Real.sqrt (2 * D * Real.log k) ≤ (ε₀ / 8) * D := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have hε2w : 1024 ≤ ε₀ ^ 2 * w := by
        have h := (div_le_iff₀ (pow_pos hε₀_pos 2)).mp (by simpa [div_pow] using hw_sq)
        linarith only [h]
      have hD10 : 10 * w * Real.log k ≤ D := by
        have hw10 : 10 * w ≤ w * Real.sqrt k := by
          have hm := mul_le_mul_of_nonneg_left hsqrt_k10 (show 0 ≤ w by linarith only [hw_100])
          linarith only [hm, show w * 10 = 10 * w by ring]
        exact (mul_le_mul_of_nonneg_right hw10 (by linarith only [hlogk_ge1])).trans hD_ge
      have h1 : 2 * Real.log k ≤ (ε₀ ^ 2 / 64) * (10 * w * Real.log k) := by
        have hlog0 : 0 ≤ Real.log k := by linarith only [hlogk_ge1]
        have hm := mul_le_mul_of_nonneg_right hε2w hlog0
        have heq : (ε₀ ^ 2 / 64) * (10 * w * Real.log k) =
            (10 / 64) * (ε₀ ^ 2 * w * Real.log k) := by ring
        linarith only [hm, hlogk_ge1, heq]
      have h2 := mul_le_mul_of_nonneg_left hD10 (show 0 ≤ ε₀ ^ 2 / 64 by positivity)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hD_pos.le
      linarith only [h3, show (ε₀ ^ 2 / 64) * D * D = ((ε₀ / 8) * D) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * s by positivity)
    rw [hT_eq]; linarith only [hm, show 2 * s * (ε₀ / 8 * D) = ε₀ / 4 * (D * s) by ring]
  have hpC : 2 * s * (2 * Real.sqrt k) ≤ (ε₀ / 4) * T := by
    have h1 : 4 * Real.sqrt k ≤ (ε₀ / 4) * (w * Real.sqrt k) := by
      have hm := mul_le_mul_of_nonneg_right h32_εw (Real.sqrt_nonneg k)
      linarith only [hm, Real.sqrt_nonneg k,
        show (ε₀ / 4) * (w * Real.sqrt k) = (ε₀ * w * Real.sqrt k) / 4 by ring]
    have h2 : w * Real.sqrt k ≤ D := by
      have hm := mul_le_mul_of_nonneg_left hlogk_ge1
        (mul_nonneg (show 0 ≤ w by linarith only [hw_100]) (Real.sqrt_nonneg k))
      linarith only [hm, hD_ge, show w * Real.sqrt k * 1 = w * Real.sqrt k by ring]
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 := mul_le_mul_of_nonneg_right h3 hs_pos.le
    rw [hT_eq]; linarith only [h4, show (ε₀ / 4 * D) * s = ε₀ / 4 * (D * s) by ring]
  have hpD : 2 * (k : ℝ) * Real.log k ≤ (ε₀ / 4) * T := by
    have hnn : 0 ≤ (k : ℝ) * Real.log k := by positivity
    have h1 := mul_le_mul_of_nonneg_right h32_εw hnn
    have h2 := mul_le_mul_of_nonneg_left hT_ge_wklog (show 0 ≤ ε₀ / 4 by positivity)
    linarith only [h1, h2, hnn,
      show (ε₀ / 4) * (w * (k : ℝ) * Real.log k) = (ε₀ * w * ((k : ℝ) * Real.log k)) / 4 by ring]
  rcases starBounds_approx hk4 hkn 2 with ⟨hb_lo, hb_nn, hb_hi⟩
  change D * s - (2 * D + 2 * s * (Real.sqrt (2 * D * Real.log k) + 2 * Real.sqrt k)) ≤ _ at hb_lo
  change _ ≤ D * s + (2 * D + 2 * s * (Real.sqrt (2 * D * Real.log k) + 2 * Real.sqrt k)) at hb_hi
  have hεT : ε₀ * T ≤ ε * T := mul_le_mul_of_nonneg_right hε₀_le hT_pos.le
  have hε₀T_nn : 0 ≤ ε₀ * T := mul_nonneg hε₀_pos.le hT_pos.le
  have hlo_ok : T - ε * T ≤ max (starLowerBound n k 2) ((1 / 10 : ℝ) * (k : ℝ) * Real.log k) :=
    le_max_of_le_left (by
      rw [hT_eq] at hpA hpB hpC hεT hε₀T_nn ⊢
      linarith only [hb_lo, hpA, hpB, hpC, hεT, hε₀T_nn,
        show ε₀ / 4 * (D * s) = (ε₀ * (D * s)) / 4 by ring])
  have hhi_nn : 0 ≤ starUpperBound n k 2 + 2 * (k : ℝ) * Real.log k :=
    add_nonneg hb_nn (by positivity)
  have hhi_ok : starUpperBound n k 2 + 2 * (k : ℝ) * Real.log k ≤ T + ε * T := by
    rw [hT_eq] at hpA hpB hpC hpD hεT ⊢; linarith only [hb_hi, hpA, hpB, hpC, hpD, hεT]
  have htail1 : 3 * (k : ℝ) ^ (-d * 2) ≤ ε₀ / 2 := by
    have hk_2d : 6 / ε₀ ≤ (k : ℝ) ^ (2 * d) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hw_d1.trans hk_w) (by positivity : 0 ≤ 2 * d)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at h1
    have hinv : (k : ℝ) ^ (-d * 2) ≤ ε₀ / 6 := by
      rw [show -d * 2 = -(2 * d) by ring, Real.rpow_neg hk_pos.le,
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hk_pos _)]
      linarith only [(div_le_iff₀ hε₀_pos).mp hk_2d]
    linarith only [hinv]
  have htail2 : 4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤ ε₀ / 2 := by
    refine (exp_k45_le_rpow_neg_three_fifths hk2 hd_pos).trans ?_
    have hk_35 : 40 / (d * ε₀) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hw_d2.trans hk_w)
        (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rwa [← Real.rpow_mul (by positivity), show ((5 : ℝ) / 3) * (3 / 5) = 1 by norm_num,
        Real.rpow_one] at h1
    have hinv : (k : ℝ) ^ (-(3 : ℝ) / 5) ≤ d * ε₀ / 40 := by
      rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hk_pos.le,
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hk_pos _)]
      have hm := (div_le_iff₀ (mul_pos hd_pos hε₀_pos)).mp hk_35
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 20 / d by positivity)
    have heq : (20 / d) * (d * ε₀ / 40) = ε₀ / 2 := by
      calc (20 / d) * (d * ε₀ / 40) = (d / d) * (ε₀ / 2) := by ring
        _ = ε₀ / 2 := by rw [div_self (ne_of_gt hd_pos), one_mul]
    linarith only [hm, heq]
  have hmain := hstars hk2 (C := 2) le_rfl S hS_card hS_stars
  have hmono := measureReal_mono (ofReal_interval_sub_abs_texp hlo_ok hhi_nn hhi_ok)
    (measure_ne_top (rstMeasure (uniformOnFinset S)) _)
  linarith only [hmain, hmono, htail1, htail2, hε₀_le]

private theorem third_stars_interval_ok {n : ℕ} (hn : 10000 ≤ n) :
    let k := (n + 2) / 3
    let C := Real.log n
    let M_t := Real.sqrt (2 * Real.pi / 27) * (n : ℝ) ^ ((3 : ℝ) / 2)
    let Δ := (n : ℝ) * (Real.log n) ^ 2
    2 ≤ C ∧
      M_t - Δ ≤ max (starLowerBound n k C) ((1 / 10 : ℝ) * (k : ℝ) * Real.log k) ∧
      0 ≤ starUpperBound n k C + C * (k : ℝ) * Real.log k ∧
      starUpperBound n k C + C * (k : ℝ) * Real.log k ≤ M_t + Δ := by
  intro k C M_t Δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk4 : 4 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lo : (n : ℝ) / 3 ≤ (k : ℝ) := by
    have : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show n ≤ 3 * k by omega)
    linarith
  have hk_hi : (k : ℝ) ≤ ((n : ℝ) + 2) / 3 := by
    have : 3 * (k : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 3 * k ≤ n + 2 by omega)
    linarith
  have hlogn_ge8 : 8 ≤ C := by
    have hexp8 : Real.exp 8 < 10000 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ h1 (Real.exp_nonneg 1) (by decide)).trans (by norm_num)
    exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp8.le.trans (by exact_mod_cast hn))
  have hlogk_le : Real.log k ≤ C := Real.log_le_log hk_pos (Nat.cast_le.mpr hkn)
  let D : ℝ := (n : ℝ) - (k : ℝ)
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
  let s : ℝ := Real.sqrt (Real.pi * (k : ℝ) / 2)
  let s₀ : ℝ := Real.sqrt (Real.pi * ((n : ℝ) / 3) / 2)
  have hMt_eq : M_t = (2 * (n : ℝ) / 3) * s₀ := by
    dsimp only [M_t, s₀]
    have hrp : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one]
    have hsq : Real.sqrt (Real.pi * ((n : ℝ) / 3) / 2) = Real.sqrt (Real.pi / 6) * Real.sqrt n := by
      rw [show Real.pi * ((n : ℝ) / 3) / 2 = (Real.pi / 6) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have hconst : (2 / 3 : ℝ) * Real.sqrt (Real.pi / 6) = Real.sqrt (2 * Real.pi / 27) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hrp, hsq]; linear_combination (n : ℝ) * Real.sqrt n * hconst.symm
  have hs₀_le_s : s₀ ≤ s := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hs_le_s₀2 : s ≤ s₀ + 2 := (Real.sqrt_le_left (by positivity)).mpr (by
    have hs₀_sq : s₀ ^ 2 = Real.pi * ((n : ℝ) / 3) / 2 := Real.sq_sqrt (by positivity)
    have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
    nlinarith [Real.pi_lt_four])
  have hk_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hk_hi, this]
  have hs_le_sqrtn : s ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four, hk_half])
  have hDs_lo : M_t - (n : ℝ) ≤ D * s := by
    have h1 : (2 * (n : ℝ) / 3 - 1) * s₀ ≤ D * s :=
      mul_le_mul (by dsimp only [D]; linarith only [hk_hi]) hs₀_le_s (by positivity) hD_nn
    have hsqrtn_le_n : Real.sqrt n ≤ (n : ℝ) := (Real.sqrt_le_left hn_pos.le).mpr
      (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith)
    have hs₀_le_n : s₀ ≤ (n : ℝ) := (hs₀_le_s.trans hs_le_sqrtn).trans hsqrtn_le_n
    rw [hMt_eq]; linarith only [h1, hs₀_le_n]
  have hDs_hi : D * s ≤ M_t + 2 * (n : ℝ) := by
    have h1 : D * s ≤ (2 * (n : ℝ) / 3) * (s₀ + 2) :=
      mul_le_mul (by dsimp only [D]; linarith only [hk_lo]) hs_le_s₀2
        (Real.sqrt_nonneg _) (by positivity)
    rw [hMt_eq]; linarith only [h1]
  have herr_le : 2 * D + 2 * s * (Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k) ≤
      6 * (n : ℝ) + 2 * (n : ℝ) * C := by
    have h1 : Real.sqrt (C * D * Real.log k) ≤ Real.sqrt n * C := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have hDk : D * Real.log k ≤ (n : ℝ) * C :=
        mul_le_mul (by dsimp only [D]; linarith only [hk_pos]) hlogk_le
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) hn_pos.le
      have hm := mul_le_mul_of_nonneg_left hDk (show 0 ≤ C by linarith only [hlogn_ge8])
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith only [hm]
    have hsk : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt (Nat.cast_le.mpr hkn)
    have hprod : 2 * s * (Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k) ≤
        2 * Real.sqrt n * (Real.sqrt n * C + 2 * Real.sqrt n) :=
      mul_le_mul (by linarith only [hs_le_sqrtn]) (by linarith only [h1, hsk])
        (by positivity) (by positivity)
    have hsq : 2 * Real.sqrt n * (Real.sqrt n * C + 2 * Real.sqrt n) =
        2 * (n : ℝ) * C + 4 * (n : ℝ) := by
      calc 2 * Real.sqrt n * (Real.sqrt n * C + 2 * Real.sqrt n)
          = 2 * (Real.sqrt n * Real.sqrt n) * C + 4 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 2 * (n : ℝ) * C + 4 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    have hD_le : D ≤ (n : ℝ) := by dsimp only [D]; linarith only [hk_pos]
    linarith only [hprod, hsq, hD_le]
  have hCk_le : C * (k : ℝ) * Real.log k ≤ (1 / 2 : ℝ) * Δ := by
    have hm1 := mul_le_mul hk_half hlogk_le
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ C by linarith only [hlogn_ge8])
    dsimp only [Δ, C] at hm2 ⊢; linarith only [hm2]
  have hhalf_Δ : 8 * (n : ℝ) + 2 * (n : ℝ) * C ≤ (1 / 2 : ℝ) * Δ := by
    have hc1 := mul_le_mul_of_nonneg_left hlogn_ge8 hn_pos.le
    have hc2 := mul_le_mul_of_nonneg_left hlogn_ge8
      (mul_nonneg hn_pos.le (by linarith only [hlogn_ge8]))
    dsimp only [Δ, C] at hc1 hc2 ⊢; linarith only [hc1, hc2]
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
  rcases starBounds_approx hk4 hkn C with ⟨hb_lo, hb_nn, hb_hi⟩
  change D * s - (2 * D + 2 * s * (Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k)) ≤ _ at hb_lo
  change _ ≤ D * s + (2 * D + 2 * s * (Real.sqrt (C * D * Real.log k) + 2 * Real.sqrt k)) at hb_hi
  refine ⟨by linarith only [hlogn_ge8], le_max_of_le_left ?_,
    add_nonneg hb_nn (by positivity), ?_⟩
  · linarith only [hb_lo, hDs_lo, herr_le, hhalf_Δ, hn_pos, hΔ_nn]
  · linarith only [hb_hi, hDs_hi, herr_le, hCk_le, hhalf_Δ]

private theorem third_stars_tail_ok {d : ℝ} (hd_pos : 0 < d) {n : ℕ} (hn10000 : 10000 ≤ n)
    (hn_R : max ((max 260 (30 / d)) ^ (10 : ℕ)) (Real.exp (Real.sqrt (12 / d))) ≤ (n : ℝ)) :
    let k := (n + 2) / 3
    3 * (k : ℝ) ^ (-d * Real.log n) +
        4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
      (n : ℝ) ^ (-(d / 4) * Real.log n) := by
  intro k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lo : (n : ℝ) / 3 ≤ (k : ℝ) := by
    have : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show n ≤ 3 * k by omega)
    linarith
  have hsqrt_n_le_k : Real.sqrt n ≤ (k : ℝ) :=
    ((Real.sqrt_le_left (by positivity)).mpr
      (by have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 9 ≤ n by omega)
          nlinarith)).trans hk_lo
  have hlogk_half : (1 / 2 : ℝ) * Real.log n ≤ Real.log k := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_n_le_k
    rwa [Real.log_sqrt hn_pos.le, div_eq_inv_mul, ← one_div] at h
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 10)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu10 : u ^ (10 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast u 10, ← Real.rpow_mul hn_pos.le]; norm_num
  have hu_max : max 260 (30 / d) ≤ u := by
    by_contra hlt
    have hp := pow_lt_pow_left₀ (not_le.mp hlt) hu_pos.le (by decide : 10 ≠ 0)
    rw [hu10] at hp; exact not_le_of_gt hp ((le_max_left _ _).trans hn_R)
  have hu260 : 260 ≤ u := (le_max_left _ _).trans hu_max
  have hdu30 : 30 ≤ d * u := by
    have h := (div_le_iff₀ hd_pos).mp ((le_max_right _ _).trans hu_max); linarith only [h]
  have hlogn_le : Real.log n ≤ 10 * u := by
    have heq : Real.log n = 10 * Real.log u := by rw [← hu10, Real.log_pow]; ring
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  set L : ℝ := (d / 4) * (Real.log n) ^ 2
  have hL_ge3 : 3 ≤ L := by
    have hsq : Real.sqrt (12 / d) ≤ Real.log n :=
      (Real.le_log_iff_exp_le hn_pos).mpr ((le_max_right _ _).trans hn_R)
    have h12 : 12 / d ≤ (Real.log n) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hm := (div_le_iff₀ hd_pos).mp h12; dsimp only [L]; linarith only [hm]
  have hexp3_ge8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ zero_le_two h2 3)
  rw [show (n : ℝ) ^ (-(d / 4) * Real.log n) = Real.exp (-L) by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [L]; ring]
  have htail1 : 3 * (k : ℝ) ^ (-d * Real.log n) ≤ (1 / 2 : ℝ) * Real.exp (-L) := by
    rw [Real.rpow_def_of_pos hk_pos]
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hm := mul_le_mul_of_nonneg_right hlogk_half (mul_nonneg hd_pos.le hlogn_nn)
    have h1 : Real.exp (Real.log k * (-d * Real.log n)) ≤ Real.exp (-L) * Real.exp (-L) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      dsimp only [L] at hm ⊢; linarith only [hm]
    have h2 : Real.exp (-L) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos L)]
      have h8 : (8 : ℝ) ≤ Real.exp L := hexp3_ge8.trans (Real.exp_le_exp.mpr hL_ge3)
      linarith only [h8]
    nlinarith only [h1, h2, Real.exp_pos (-L)]
  have htail2 : 4 * Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
      (1 / 2 : ℝ) * Real.exp (-L) := by
    have hu3_le : u ^ (3 : ℕ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hu5_eq : Real.sqrt n = u ^ (5 : ℕ) := by
        rw [← hu10, show u ^ (10 : ℕ) = (u ^ (5 : ℕ)) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg hu_pos.le 5)]
      have hrp := Real.rpow_le_rpow (pow_nonneg hu_pos.le 5) (hu5_eq ▸ hsqrt_n_le_k)
        (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rwa [← Real.rpow_natCast u 5, ← Real.rpow_mul hu_pos.le,
        show ((5 : ℕ) : ℝ) * (3 / 5) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrp
    have hL_ub : L ≤ 25 * d * u ^ (2 : ℕ) := by
      have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hsq := pow_le_pow_left₀ hlogn_nn hlogn_le 2
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ d / 4 by positivity)
      dsimp only [L]; linarith only [hm]
    have hdu2 : 3 ≤ d * u ^ (2 : ℕ) := by
      have hm := mul_le_mul hdu30 (show (1 : ℝ) ≤ u by linarith only [hu260])
        zero_le_one (by positivity)
      linarith only [hm, show d * u * u = d * u ^ (2 : ℕ) by ring]
    have hu3_dom : 26 * d * u ^ (2 : ℕ) ≤ (d / 5) * u ^ (3 : ℕ) := by
      have hm := mul_le_mul_of_nonneg_right hu260 (show 0 ≤ (d / 5) * u ^ (2 : ℕ) by positivity)
      linarith only [hm, show 260 * ((d / 5) * u ^ (2 : ℕ)) = 52 * d * u ^ (2 : ℕ) by ring,
        show u * ((d / 5) * u ^ (2 : ℕ)) = (d / 5) * u ^ (3 : ℕ) by ring,
        mul_nonneg hd_pos.le (pow_nonneg hu_pos.le 2)]
    have harg_ge : L + 3 ≤ d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k :=
      (by linarith only [hL_ub, hdu2, hu3_dom] : L + 3 ≤ (d / 5) * u ^ (3 : ℕ)).trans
        ((mul_le_mul_of_nonneg_left hu3_le (by positivity)).trans
          (div_log_ge_rpow_three_fifths hk2 hd_pos))
    have hexp_le : Real.exp (-d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) ≤
        Real.exp (-3) * Real.exp (-L) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [harg_ge,
        show -d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k =
          -(d * (k : ℝ) ^ ((4 : ℝ) / 5) / Real.log k) by ring])
    have hexp_m3 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 3)]; linarith only [hexp3_ge8]
    nlinarith only [hexp_le, hexp_m3, Real.exp_pos (-L)]
  linarith only [htail1, htail2]

/-- **Theorem `cor:urst-half-stars` (explicit super-polynomial bound)** (`arXiv:2508.03361v1`,
Section 5.2): there exist $c_0 > 0$ and $N_0$ such that for all $n \ge N_0$ and any set $S$ of
$\lceil n / 3 \rceil = (n + 2) / 3$ distinct $n$-vertex stars on `Fin n`, for $\mathcal{G} \sim
(S, \mathrm{unif})$,
$\mathbb{P}[|\mathrm{Texp}(\mathcal{G}) - \sqrt{2\pi / 27}\, n^{3/2}| \le n \ln^2 n] \ge
1 - n^{-c_0 \ln n}$. -/
theorem third_stars_tight_bound_exp :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (S : Finset (SimpleGraph (Fin n))), S.card = (n + 2) / 3 →
        (∀ F ∈ S, ∃ c : Fin n, F = starAt c) →
        1 - (n : ℝ) ^ (-c₀ * Real.log n) ≤
          (rstMeasure (uniformOnFinset S)).real
            {G : TemporalGraph (Fin n) | texp G < ⊤ ∧
              |((texp G).toNat : ℝ) - Real.sqrt (2 * Real.pi / 27) * (n : ℝ) ^ ((3 : ℝ) / 2)| ≤
                (n : ℝ) * (Real.log n) ^ 2} := by
  rcases stars_exploration_bounds with ⟨d, hd_pos, hstars⟩
  let R₀ : ℝ := max ((max 260 (30 / d)) ^ (10 : ℕ)) (Real.exp (Real.sqrt (12 / d)))
  refine ⟨d / 4, by positivity, max 10000 ⌈R₀⌉₊, fun n hn S hS_card hS_stars ↦ ?_⟩
  have hn10000 : 10000 ≤ n := (le_max_left 10000 _).trans hn
  have hn_R : R₀ ≤ (n : ℝ) :=
    (Nat.le_ceil R₀).trans (Nat.cast_le.mpr ((le_max_right 10000 _).trans hn))
  have : IsProbabilityMeasure (uniformOnFinset S) :=
    isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (by omega))
  rcases third_stars_interval_ok hn10000 with ⟨hC2, hlo_ok, hhi_nn, hhi_ok⟩
  have htail := third_stars_tail_ok hd_pos hn10000 hn_R
  have hmain := hstars (show 2 ≤ (n + 2) / 3 by omega) hC2 S hS_card hS_stars
  have hmono := measureReal_mono (ofReal_interval_sub_abs_texp hlo_ok hhi_nn hhi_ok)
    (measure_ne_top (rstMeasure (uniformOnFinset S)) _)
  rw [show -(d / 4) * Real.log n = -(d / 4) * Real.log n from rfl] at htail
  linarith only [hmain, hmono, htail]

/-- **Theorem `cor:urst-half-stars`** (`arXiv:2508.03361v1`, Section 5.2): for every $M \in
\mathbb{R}$, there exists $N_M$ such that for all $n \ge N_M$ and any set $S$ of $\lceil n / 3
\rceil = (n + 2) / 3$ distinct $n$-vertex stars on `Fin n`,
$\mathbb{P}[|\mathrm{Texp}(\mathcal{G}) - \sqrt{2\pi / 27}\, n^{3/2}| \le n \ln^2 n] \ge
1 - n^{-M}$ (i.e., $1 - n^{-\omega(1)}$). -/
theorem third_stars_tight_bound (M : ℝ) :
    ∃ N_M : ℕ, ∀ n ≥ N_M,
      ∀ (S : Finset (SimpleGraph (Fin n))), S.card = (n + 2) / 3 →
        (∀ F ∈ S, ∃ c : Fin n, F = starAt c) →
        1 - (n : ℝ) ^ (-M) ≤
          (rstMeasure (uniformOnFinset S)).real
            {G : TemporalGraph (Fin n) | texp G < ⊤ ∧
              |((texp G).toNat : ℝ) - Real.sqrt (2 * Real.pi / 27) * (n : ℝ) ^ ((3 : ℝ) / 2)| ≤
                (n : ℝ) * (Real.log n) ^ 2} := by
  rcases third_stars_tight_bound_exp with ⟨c₀, hc₀_pos, N₀, hexp⟩
  refine ⟨max (max N₀ 2) ⌈Real.exp (max 0 M / c₀)⌉₊, fun n hn S hS_card hS_stars ↦ ?_⟩
  have hn0 : N₀ ≤ n := ((le_max_left N₀ 2).trans (le_max_left _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right N₀ 2).trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp (max 0 M / c₀) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hlog_ge : max 0 M / c₀ ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
  have hM_le : M ≤ c₀ * Real.log n :=
    (le_max_right 0 M).trans ((div_le_iff₀ hc₀_pos).mp hlog_ge |>.trans_eq (mul_comm _ _))
  have hrp : (n : ℝ) ^ (-c₀ * Real.log n) ≤ (n : ℝ) ^ (-M) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
  linarith [hexp n hn0 S hS_card hS_stars]

/-- **Corollary `cor:urst-all-stars`** (`arXiv:2508.03361v1`, Section 5.2): there exist $c > 0$
and $N_0$ such that for all $n \ge N_0$ and any set $S$ of $n$ distinct $n$-vertex stars on
`Fin n`, for $\mathcal{G} \sim (S, \mathrm{unif})$,
$\mathbb{P}[\frac{1}{10} n \ln n \le \mathrm{Texp}(\mathcal{G}) \le 3 n \ln n] \ge 1 - n^{-c}$. -/
theorem all_stars_exploration_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (S : Finset (SimpleGraph (Fin n))), S.card = n →
        (∀ F ∈ S, ∃ v : Fin n, F = starAt v) →
        1 - (n : ℝ) ^ (-c) ≤
          (rstMeasure (uniformOnFinset S)).real
            {G : TemporalGraph (Fin n) |
              ENNReal.ofReal ((1 / 10 : ℝ) * (n : ℝ) * Real.log n) ≤ ENat.toENNReal (texp G) ∧
              ENat.toENNReal (texp G) ≤ ENNReal.ofReal (3 * (n : ℝ) * Real.log n)} := by
  rcases stars_exploration_bounds with ⟨d, hd_pos, hstars⟩
  let c : ℝ := min (d / 2) (1 / 5); have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let N₀ : ℕ := max (max 1000 ⌈(6 : ℝ) ^ (2 / d)⌉₊) ⌈(40 / d) ^ ((5 : ℝ) / 2)⌉₊
  refine ⟨c, hc_pos, N₀, fun n hn S hS_card hS_stars ↦ ?_⟩
  have hn1000 : 1000 ≤ n := ((le_max_left 1000 _).trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have : IsProbabilityMeasure (uniformOnFinset S) :=
    isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (by omega))
  have hlogn_ge6 : 6 ≤ Real.log n := by
    have hexp6 : Real.exp 6 < 1000 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ h1 (Real.exp_nonneg 1) (by decide)).trans (by norm_num)
    exact (Real.le_log_iff_exp_le hn_pos).mpr (hexp6.le.trans (by exact_mod_cast hn1000))
  rcases starBounds_approx (show 4 ≤ n by omega) le_rfl 2 with ⟨_, _, hb_hi⟩
  have hlo_eq : max (starLowerBound n n 2) ((1 / 10 : ℝ) * (n : ℝ) * Real.log n) =
      (1 / 10 : ℝ) * (n : ℝ) * Real.log n := by
    refine max_eq_right (le_trans (b := 0) ?_ (by positivity))
    rw [starLowerBound_def, sub_self]; simp only [mul_zero, zero_mul, Real.sqrt_zero, sub_zero]
    rcases integral_birthdayGap_bounds (show 0 < n by omega) with ⟨hE_lo, _⟩
    have hs2 : 2 ≤ Real.sqrt (Real.pi * (n : ℝ) / 2) := Real.le_sqrt_of_sq_le (by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      nlinarith [Real.pi_gt_three])
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [Real.sqrt_nonneg n])
  have hhi_le : starUpperBound n n 2 + 2 * (n : ℝ) * Real.log n ≤ 3 * (n : ℝ) * Real.log n := by
    simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero, zero_add] at hb_hi
    have hs_ub : Real.sqrt (Real.pi * (n : ℝ) / 2) ≤ (3 / 2 : ℝ) * Real.sqrt n :=
      (Real.sqrt_le_left (by positivity)).mpr (by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith [Real.pi_lt_four])
    have h6n : 2 * Real.sqrt (Real.pi * (n : ℝ) / 2) * (2 * Real.sqrt n) ≤ 6 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hs_ub (show 0 ≤ 4 * Real.sqrt n by positivity)
      calc 2 * Real.sqrt (Real.pi * (n : ℝ) / 2) * (2 * Real.sqrt n)
          = Real.sqrt (Real.pi * (n : ℝ) / 2) * (4 * Real.sqrt n) := by ring
        _ ≤ (3 / 2 : ℝ) * Real.sqrt n * (4 * Real.sqrt n) := hm
        _ = 6 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 6 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    have hlog_n : 6 * (n : ℝ) ≤ (n : ℝ) * Real.log n := by
      have hm := mul_le_mul_of_nonneg_left hlogn_ge6 hn_pos.le; linarith only [hm]
    linarith only [hb_hi, h6n, hlog_n]
  have hsub :
      {G : TemporalGraph (Fin n) |
        ENNReal.ofReal (max (starLowerBound n n 2) ((1 / 10 : ℝ) * (n : ℝ) * Real.log n)) ≤
          ENat.toENNReal (texp G) ∧
        ENat.toENNReal (texp G) ≤
          ENNReal.ofReal (starUpperBound n n 2 + 2 * (n : ℝ) * Real.log n)} ⊆
      {G : TemporalGraph (Fin n) |
        ENNReal.ofReal ((1 / 10 : ℝ) * (n : ℝ) * Real.log n) ≤ ENat.toENNReal (texp G) ∧
        ENat.toENNReal (texp G) ≤ ENNReal.ofReal (3 * (n : ℝ) * Real.log n)} :=
    fun _ ⟨h1, h2⟩ ↦ ⟨by rwa [← hlo_eq], h2.trans (ENNReal.ofReal_le_ofReal hhi_le)⟩
  have htail1 : 3 * (n : ℝ) ^ (-d * 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    have hn_6 : 6 ≤ (n : ℝ) ^ (d / 2) := by
      have h1 : (6 : ℝ) ^ (2 / d) ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (((le_max_right 1000 _).trans (le_max_left _ _)).trans hn))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ d / 2)
      rwa [← Real.rpow_mul (by norm_num),
        show (2 / d) * (d / 2) = 1 by rw [div_mul_div_comm, mul_comm 2 d,
          div_self (mul_ne_zero (ne_of_gt hd_pos) two_ne_zero)], Real.rpow_one] at h2
    have hexp_le : -d * 2 ≤ -c - d / 2 := by have : c ≤ d / 2 := min_le_left _ _; linarith
    have hr1 : (n : ℝ) ^ (-d * 2) ≤ (n : ℝ) ^ (-c) * ((n : ℝ) ^ (d / 2))⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le).trans_eq
        (by rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le (d / 2)])
    have hinv : ((n : ℝ) ^ (d / 2))⁻¹ ≤ 1 / 6 := by
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hn_pos _)]; linarith only [hn_6]
    have hm := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hn_pos.le (-c))
    linarith only [hr1, hm]
  have htail2 : 4 * Real.exp (-d * (n : ℝ) ^ ((4 : ℝ) / 5) / Real.log n) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    refine (exp_k45_le_rpow_neg_three_fifths (by omega) hd_pos).trans ?_
    have hn_40 : 40 / d ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 : (40 / d) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rwa [← Real.rpow_mul (by positivity), show ((5 : ℝ) / 2) * (2 / 5) = 1 by norm_num,
        Real.rpow_one] at h2
    have hr : (n : ℝ) ^ (-(3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5) =
        (n : ℝ) ^ (-(1 : ℝ) / 5) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hm := mul_le_mul_of_nonneg_left hn_40
      (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 5) by positivity)
    have heq : (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 5) * (40 / d) =
        (20 / d) * (n : ℝ) ^ (-(3 : ℝ) / 5) := by ring
    have hc_le : (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ (n : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by have : c ≤ 1 / 5 := min_le_right _ _; linarith)
    linarith only [hm, heq, hr, hc_le,
      show (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5)) by ring]
  have hmain := hstars (show 2 ≤ n by omega) (C := 2) le_rfl S hS_card hS_stars
  have hmono := measureReal_mono hsub (measure_ne_top (rstMeasure (uniformOnFinset S)) _)
  linarith only [hmain, hmono, htail1, htail2]

end Papers.arxiv_2508_03361
