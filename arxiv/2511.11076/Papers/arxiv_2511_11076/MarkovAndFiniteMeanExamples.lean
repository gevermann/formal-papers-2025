module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.SeriesCriteria
public import PaperLib.Analysis.Asymptotics.LaplaceRegularVariation
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Markov and Finite-Mean Birth-and-Death CTRW Criteria (Sections 4.1–4.2)

Formalization of Sections 4.1 and 4.2 of Pilipenko and Tkachenko (`arXiv:2511.11076`):

1. **Markov case (`\label{Markov case}`)**: exponential waiting times
   $\tau_i^\pm \sim \mathrm{Exp}(a_i)$ ($a_i > 0$), yielding exact Laplace defects
   $\Phi_i = 1 / (1 + a_i)$ and general and homogeneous explosion/implosion criteria
   (`\eqref{eqn: Mark. case exp. cond.}`–`\eqref{eqn: Mark. case imp. cond. case p=q}`).
2. **Waiting times with finite first moments (`\label{waiting times with first moments}`)**:
   rescaled waiting times $\tau_i^\pm \stackrel{d}{=} \tau^\pm / a_i^\pm$ with
   $\mathsf{E}\tau^\pm < \infty$, establishing the asymptotic equivalence
   $1 - \mathsf{E}\mathrm{e}^{-\tau_i} \sim
   \frac{p_i}{a_i^+} \mathsf{E}\tau^+ + \frac{q_i}{a_i^-} \mathsf{E}\tau^-$
   and coincidence with the Markov criteria when $a_i^+ = a_i^-$.

## Main declarations

* `waitingLawsValid_expMeasure`, `jumpLaplaceDefect_expMeasure`,
  `explosionSeries_expMeasure_iff`, `implosionSeries_expMeasure_iff`,
  `explosionSeries_expMeasure_homog_iff`, `implosionSeries_expMeasure_homog_iff`.
* `waitingLawsValid_rescaled`, `jumpLaplaceDefect_rescaled_finiteMean_isEquivalent`,
  `explosionSeries_rescaled_finiteMean_iff_expMeasure`,
  `implosionSeries_rescaled_finiteMean_iff_expMeasure`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Sections 4.1–4.2, lines 240–289):
* `\eqref{eqn: Mark. case exp. cond.}`: `explosionSeries_expMeasure_iff`.
* `\eqref{eqn: Mark. case exp. cond. homog. case}`: `explosionSeries_expMeasure_homog_iff`.
* `\eqref{eqn: Mark. case imp. cond.}`: `implosionSeries_expMeasure_iff`.
* `\eqref{eqn: Mark. case imp. cond. homog. case p<q}`,
  `\eqref{eqn: Mark. case imp. cond. case p=q}`: `implosionSeries_expMeasure_homog_iff`.
* Section 4.2 (`\label{waiting times with first moments}`):
  `jumpLaplaceDefect_rescaled_finiteMean_isEquivalent`,
  `explosionSeries_rescaled_finiteMean_iff_expMeasure`,
  `implosionSeries_rescaled_finiteMean_iff_expMeasure`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2511_11076

/-! ### 1. Shared Asymptotic and Homogeneous Helper Lemmas -/

private lemma ae_pos_of_measure_Ioi_zero_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ by ext x; simp,
    prob_compl_eq_one_sub₀ measurableSet_Ioi.nullMeasurableSet, hpos]
  norm_num

private lemma eventually_bounds_of_isEquivalent_pos {u v : ℕ → ℝ}
    (huv : u ~[atTop] v) (hv : ∀ᶠ i in atTop, 0 < v i) :
    ∀ᶠ i in atTop, (1 / 2) * v i ≤ u i ∧ u i ≤ (3 / 2) * v i := by
  have hlim : Tendsto (fun i : ℕ ↦ u i / v i) atTop (𝓝 1) := by
    have h0 := (huv.isLittleO.tendsto_div_nhds_zero).add_const 1
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hv] with i hvi
    dsimp only [Pi.sub_apply]
    rw [sub_div, div_self hvi.ne', sub_add_cancel]
  have hmem : ∀ᶠ i in atTop, u i / v i ∈ Ioo ((1 : ℝ) / 2) (3 / 2) :=
    hlim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hv, hmem] with i hvi h
  exact ⟨(lt_div_iff₀ hvi).mp h.1 |>.le, (div_lt_iff₀ hvi).mp h.2 |>.le⟩

private lemma summable_iff_of_eventually_bounds_local {u v w : ℕ → ℝ}
    (hv : ∀ i : ℕ, 0 ≤ v i) (hw : ∀ i : ℕ, 0 ≤ w i) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hev : ∀ᶠ i in atTop, c₁ * v i ≤ u i ∧ u i ≤ c₂ * v i) :
    Summable (fun i : ℕ ↦ u i * w i) ↔ Summable (fun i : ℕ ↦ v i * w i) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff N (f := fun i ↦ u i * w i),
    ← summable_nat_add_iff N (f := fun i ↦ v i * w i)]
  have hu_nn : ∀ d : ℕ, 0 ≤ u (d + N) * w (d + N) := fun d ↦
    mul_nonneg ((mul_nonneg hc₁.le (hv _)).trans (hN _ (Nat.le_add_left N d)).1) (hw _)
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (hv _) (hw _)) (fun d ↦ ?_)
      (hsum.mul_left c₁⁻¹)
    calc v (d + N) * w (d + N)
        = c₁⁻¹ * (c₁ * v (d + N) * w (d + N)) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (u (d + N) * w (d + N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hN (d + N) (Nat.le_add_left N d)).1 (hw _)) (inv_nonneg.mpr hc₁.le)
  · intro hsum
    refine Summable.of_nonneg_of_le hu_nn (fun d ↦ ?_) (hsum.mul_left c₂)
    calc u (d + N) * w (d + N)
        ≤ (c₂ * v (d + N)) * w (d + N) :=
            mul_le_mul_of_nonneg_right (hN (d + N) (Nat.le_add_left N d)).2 (hw _)
      _ = c₂ * (v (d + N) * w (d + N)) := by ring

private lemma prod_Icc_split_local {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∏ m ∈ Finset.Icc a b, f m) * (∏ m ∈ Finset.Icc (b + 1) c, f m) =
      ∏ m ∈ Finset.Icc a c, f m := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
    simp only [Finset.mem_Icc] at hm1 hm2; omega)]

private lemma homog_scaleStep_eq {p : ℕ → ℝ} {p₀ : ℝ} (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀)
    (k : ℕ) : scaleStep p k = ((1 - p₀) / p₀) ^ k := by
  rw [scaleStep_def, birthDeathScaleStep_def,
    Finset.prod_congr rfl fun j hj ↦ by rw [hhom j (Finset.mem_Icc.mp hj).1],
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma homog_explosion_inner_eq {p : ℕ → ℝ} {p₀ : ℝ} (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀)
    {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) / (∏ m ∈ Finset.Icc i (i + k), p m) =
      (1 / p₀) * ((1 - p₀) / p₀) ^ k := by
  have hnum : ∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m) = (1 - p₀) ^ k := by
    rw [Finset.prod_congr rfl fun m hm ↦ by
        rw [hhom m (by have := (Finset.mem_Icc.mp hm).1; omega)],
      Finset.prod_const, Nat.card_Icc]; congr 1; omega
  have hden : ∏ m ∈ Finset.Icc i (i + k), p m = p₀ ^ (k + 1) := by
    rw [Finset.prod_congr rfl fun m hm ↦ by
        rw [hhom m (by have := (Finset.mem_Icc.mp hm).1; omega)],
      Finset.prod_const, Nat.card_Icc]; congr 1; omega
  rw [hnum, hden, pow_succ', div_pow]; ring

private lemma homog_explosion_inner_zero_eq {p : ℕ → ℝ} (hp0 : p 0 = 1) {p₀ : ℝ}
    (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) (k : ℕ) :
    (∏ m ∈ Finset.Icc (0 + 1) (0 + k), (1 - p m)) / (∏ m ∈ Finset.Icc 0 (0 + k), p m) =
      ((1 - p₀) / p₀) ^ k := by
  simp only [zero_add]
  have hsplit := prod_Icc_split_local (a := 0) (b := 0) (c := k) (by omega) (Nat.zero_le k) p
  rw [Finset.Icc_self, Finset.prod_singleton, hp0, one_mul] at hsplit
  rw [← hsplit, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl fun m hm ↦ by rw [hhom m (Finset.mem_Icc.mp hm).1],
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma homog_implosion_inner_eq {p : ℕ → ℝ} {p₀ : ℝ} (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀)
    (i : ℕ) :
    (∑ k ∈ Finset.range (i + 1),
      (∏ m ∈ Finset.Icc (k + 1) i, p m) / (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) =
    (1 / (1 - p₀)) * ∑ j ∈ Finset.range (i + 1), (p₀ / (1 - p₀)) ^ j := by
  have hterm : ∀ k ∈ Finset.range (i + 1),
      (∏ m ∈ Finset.Icc (k + 1) i, p m) / (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m)) =
        (1 / (1 - p₀)) * (p₀ / (1 - p₀)) ^ (i - k) := fun k hk ↦ by
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnum : ∏ m ∈ Finset.Icc (k + 1) i, p m = p₀ ^ (i - k) := by
      rw [Finset.prod_congr rfl fun m hm ↦ by
          rw [hhom m (by have := (Finset.mem_Icc.mp hm).1; omega)],
        Finset.prod_const, Nat.card_Icc]; congr 1; omega
    have hden : ∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m) = (1 - p₀) ^ (i - k + 1) := by
      rw [Finset.prod_congr rfl fun m hm ↦ by
          rw [hhom m (by have := (Finset.mem_Icc.mp hm).1; omega)],
        Finset.prod_const, Nat.card_Icc]; congr 1; omega
    rw [hnum, hden, pow_succ', div_pow, div_mul_eq_div_div]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  simpa only [Nat.add_sub_cancel] using
    Finset.sum_range_reflect (fun j ↦ (p₀ / (1 - p₀)) ^ j) (i + 1)

lemma homog_explosion_criterion_iff
    {p φ : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    ((∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ φ i *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ↔
      Summable φ ∧ 1 - p₀ < p₀ := by
  set r : ℝ := (1 - p₀) / p₀
  have hr0 : 0 < r := div_pos (sub_pos.mpr hp₀1) hp₀0
  have hrow1 : ∀ hr1 : r < 1, (fun i : ℕ ↦ φ (i + 1) *
      ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1 + 1) (i + 1 + k), (1 - p m)) /
        (∏ m ∈ Finset.Icc (i + 1) (i + 1 + k), p m)) =
      fun i : ℕ ↦ ((1 / p₀) * (1 - r)⁻¹) * φ (i + 1) := fun hr1 ↦ by
    ext i
    simp only [homog_explosion_inner_eq hhom (by omega : 1 ≤ i + 1), tsum_mul_left]
    rw [show (fun k : ℕ ↦ ((1 - p₀) / p₀) ^ k) = fun k : ℕ ↦ r ^ k from rfl,
      tsum_geometric_of_lt_one hr0.le hr1]; ring
  constructor
  · rintro ⟨hinner, houter⟩
    have hr1 : r < 1 := by
      have h0 := hinner 0
      simp only [homog_explosion_inner_zero_eq hp.1 hhom] at h0
      by_contra! hge
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds h0.tendsto_atTop_zero
        (Eventually.of_forall fun k ↦ one_le_pow₀ hge)]
    have hlt : 1 - p₀ < p₀ := by
      dsimp only [r] at hr1
      exact (div_lt_one hp₀0).mp hr1
    refine ⟨?_, hlt⟩
    rw [← summable_nat_add_iff 1]
    have houter1 := (summable_nat_add_iff 1).mpr houter
    rwa [hrow1 hr1, summable_mul_left_iff
      (mul_pos (one_div_pos.mpr hp₀0) (inv_pos.mpr (sub_pos.mpr hr1))).ne'] at houter1
  · rintro ⟨hsum, hlt⟩
    have hr1 : r < 1 := by
      dsimp only [r]
      exact (div_lt_one hp₀0).mpr hlt
    have hgeom := summable_geometric_of_lt_one hr0.le hr1
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · simpa only [homog_explosion_inner_zero_eq hp.1 hhom] using hgeom
      · simpa only [homog_explosion_inner_eq hhom (Nat.one_le_iff_ne_zero.mpr hi)] using
          hgeom.mul_left _
    · rw [← summable_nat_add_iff 1, hrow1 hr1]
      exact ((summable_nat_add_iff 1).mpr hsum).mul_left _

lemma homog_implosion_criterion_iff
    {p φ : ℕ → ℝ} (hφ : ∀ i : ℕ, 0 ≤ φ i)
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    (Summable (fun i : ℕ ↦ φ (i + 1) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p)) ↔
      (Summable (fun i : ℕ ↦ φ (i + 1)) ∧ p₀ < 1 - p₀) ∨
        (Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * φ (i + 1)) ∧ p₀ = 1 - p₀) := by
  have hscale : ∀ k : ℕ, scaleStep p k = ((1 - p₀) / p₀) ^ k := homog_scaleStep_eq hhom
  have hq₀0 : 0 < 1 - p₀ := sub_pos.mpr hp₀1
  rcases lt_trichotomy p₀ (1 - p₀) with hlt | heq | hgt
  · have hdiv : ¬ Summable (scaleStep p) := fun hs ↦ by
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
        (Eventually.of_forall fun k ↦ by
          rw [hscale]; exact one_le_pow₀ ((one_le_div hp₀0).mpr hlt.le))]
    set r : ℝ := p₀ / (1 - p₀)
    have hr0 : 0 < r := div_pos hp₀0 hq₀0
    have hr1 : r < 1 := (div_lt_one hq₀0).mpr hlt
    simp only [hdiv, not_false_eq_true, and_true, hlt, hlt.ne, and_false, or_false,
      show (fun i : ℕ ↦ φ (i + 1) *
        ∑ k ∈ Finset.range (i + 1), (∏ m ∈ Finset.Icc (k + 1) i, p m) /
          (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) =
        fun i : ℕ ↦ ((1 / (1 - p₀)) * ∑ j ∈ Finset.range (i + 1), r ^ j) * φ (i + 1) by
          ext i; rw [homog_implosion_inner_eq hhom i]; ring]
    have hbnds := summable_iff_of_eventually_bounds_local
      (u := fun i : ℕ ↦ (1 / (1 - p₀)) * ∑ j ∈ Finset.range (i + 1), r ^ j)
      (fun _ ↦ zero_le_one) (fun i ↦ hφ (i + 1))
      (c₁ := 1 / (1 - p₀)) (c₂ := (1 / (1 - p₀)) * (1 - r)⁻¹)
      (one_div_pos.mpr hq₀0) (Eventually.of_forall fun i ↦ ?_)
    · simpa only [one_mul] using hbnds
    · have hgeom_ge : 1 ≤ ∑ j ∈ Finset.range (i + 1), r ^ j := by
        simpa using Finset.single_le_sum (fun j _ ↦ pow_nonneg hr0.le j)
          (Finset.mem_range.mpr (Nat.zero_lt_succ i))
      have hgeom_le : ∑ j ∈ Finset.range (i + 1), r ^ j ≤ (1 - r)⁻¹ :=
        ((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range (i + 1))
          fun j _ ↦ pow_nonneg hr0.le j).trans_eq (tsum_geometric_of_lt_one hr0.le hr1)
      exact ⟨by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgeom_ge (one_div_nonneg.mpr hq₀0.le),
        by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgeom_le (one_div_nonneg.mpr hq₀0.le)⟩
  · have hdiv : ¬ Summable (scaleStep p) := fun hs ↦ by
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
        (Eventually.of_forall fun k ↦ by rw [hscale, ← heq, div_self hp₀0.ne', one_pow])]
    have hq₀_half : 1 - p₀ = 1 / 2 := by linarith
    have hratio1 : p₀ / (1 - p₀) = 1 := by rw [← heq, div_self hp₀0.ne']
    have hcongr : (fun i : ℕ ↦ φ (i + 1) *
        ∑ k ∈ Finset.range (i + 1), (∏ m ∈ Finset.Icc (k + 1) i, p m) /
          (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) =
        fun i : ℕ ↦ 2 * (((i + 1 : ℕ) : ℝ) * φ (i + 1)) := by
      ext i; rw [homog_implosion_inner_eq hhom i, hratio1, hq₀_half]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
    rw [hcongr, summable_mul_left_iff (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨fun ⟨h1, _⟩ ↦ Or.inr ⟨h1, heq⟩, fun h ↦ by
      rcases h with ⟨_, hlt⟩ | ⟨h1, _⟩
      · exact absurd heq (ne_of_lt hlt)
      · exact ⟨h1, hdiv⟩⟩
  · have hconv : Summable (scaleStep p) := by
      rw [show scaleStep p = fun k : ℕ ↦ ((1 - p₀) / p₀) ^ k from funext hscale]
      exact summable_geometric_of_lt_one (div_pos hq₀0 hp₀0).le ((div_lt_one hp₀0).mpr hgt)
    simp [hconv, show ¬ p₀ < 1 - p₀ by linarith, show p₀ ≠ 1 - p₀ by linarith]

/-! ### 2. Section 4.1: Markov Case (`\label{Markov case}`) -/

/-- Exponential waiting-time laws `expMeasure (a i)` with `a i > 0` satisfy `WaitingLawsValid`. -/
theorem waitingLawsValid_expMeasure {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) :
    WaitingLawsValid (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) := by
  have hprob : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (a i)) := fun i ↦
    ProbabilityTheory.isProbabilityMeasure_expMeasure (ha i)
  refine ⟨hprob, hprob, ?_, ?_⟩
  all_goals intro i; rw [TauCeti.Probability.measure_Ioi_expMeasure (ha i) 0]; simp

/-- For exponential waiting times with rate `a i > 0`, the Laplace defect equals
$\Phi_i = 1 - \mathsf{E}\mathrm{e}^{-\tau_i} = \frac{1}{1 + a_i}$. -/
theorem jumpLaplaceDefect_expMeasure (p : ℕ → ℝ) {a : ℕ → ℝ} {i : ℕ} (ha : 0 < a i) :
    jumpLaplaceDefect p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) i =
      1 / (1 + a i) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := a i) (t := -1) ha (by linarith)
  rw [mgf, show (fun ω : ℝ ↦ Real.exp (-1 * id ω)) = fun x : ℝ ↦ Real.exp (-x) by ext x; simp]
    at hmgf
  rw [jumpLaplaceDefect_def, jumpLaplace_def,
    show ∫ x : ℝ, Real.exp (-x) ∂(expMeasure (a i)) = a i / (a i + 1) by
      linarith [show a i / (a i - -1) = a i / (a i + 1) by ring]]
  have ha1 : a i + 1 ≠ 0 := by linarith
  field_simp [ha1]; ring

private lemma summable_inv_add_one_mul_iff {a b : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i)
    (hb_ge : ∀ i : ℕ, 1 ≤ b i) :
    Summable (fun i : ℕ ↦ (1 / (1 + a i)) * b i) ↔ Summable (fun i : ℕ ↦ (1 / a i) * b i) := by
  have hb_nn : ∀ i : ℕ, 0 ≤ b i := fun i ↦ zero_le_one.trans (hb_ge i)
  constructor
  · intro hsum
    have hlim : Tendsto (fun i : ℕ ↦ 1 / (1 + a i)) atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ div_nonneg zero_le_one (by linarith [ha i]))
        (fun i ↦ le_mul_of_one_le_right (div_nonneg zero_le_one (by linarith [ha i])) (hb_ge i))
        hsum.tendsto_atTop_zero
    have hev : ∀ᶠ i in atTop, 1 ≤ a i := by
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
      rw [div_lt_div_iff₀ (by linarith [ha i]) (by norm_num : (0 : ℝ) < 2)] at hi; linarith
    refine (summable_iff_of_eventually_bounds_local (fun i ↦ div_nonneg zero_le_one (ha i).le)
      hb_nn (c₁ := 1 / 2) (c₂ := 1) (by norm_num) ?_).mp hsum
    filter_upwards [hev] with i hi
    refine ⟨?_, by rw [one_mul]; exact one_div_le_one_div_of_le (ha i) (by linarith)⟩
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by linarith [ha i]) (by linarith)
  · intro hsum
    exact Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (div_nonneg zero_le_one (by linarith [ha i])) (hb_nn i))
      (fun i ↦ mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (ha i) (by linarith)) (hb_nn i))
      hsum

/-- General Markov explosion criterion (`\eqref{eqn: Mark. case exp. cond.}`). -/
theorem explosionSeries_expMeasure_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i) :
    ExplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) ↔
      (∀ i : ℕ, Summable (fun k : ℕ ↦
        (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m))) ∧
      Summable (fun i : ℕ ↦ (1 / a i) *
        ∑' k : ℕ, (∏ m ∈ Finset.Icc (i + 1) (i + k), (1 - p m)) /
          (∏ m ∈ Finset.Icc i (i + k), p m)) := by
  rw [(explosionSeries_eq_tsum_defect hp (waitingLawsValid_expMeasure ha)).1]
  simp only [jumpLaplaceDefect_expMeasure p (ha _)]
  exact and_congr_right fun hinner ↦ summable_inv_add_one_mul_iff ha fun i ↦
    (one_le_explosion_inner_zero hp i).trans
      ((hinner i).le_tsum 0 fun k _ ↦ explosion_inner_nonneg hp i k)

/-- General Markov implosion criterion (`\eqref{eqn: Mark. case imp. cond.}`). -/
theorem implosionSeries_expMeasure_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i) :
    ImplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) ↔
      Summable (fun i : ℕ ↦ (1 / a (i + 1)) *
        ∑ k ∈ Finset.range (i + 1),
          (∏ m ∈ Finset.Icc (k + 1) i, p m) /
            (∏ m ∈ Finset.Icc (k + 1) (i + 1), (1 - p m))) ∧
      ¬ Summable (scaleStep p) := by
  rw [(implosionSeries_eq_tsum_defect hp (waitingLawsValid_expMeasure ha)).1]
  simp only [jumpLaplaceDefect_expMeasure p (ha _)]
  exact and_congr_left fun _ ↦
    summable_inv_add_one_mul_iff (fun i ↦ ha (i + 1)) (one_le_implosion_inner_sum hp)

/-- Homogeneous Markov explosion criterion (`\eqref{eqn: Mark. case exp. cond. homog. case}`). -/
theorem explosionSeries_expMeasure_homog_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    ExplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) ↔
      Summable (fun i : ℕ ↦ 1 / a i) ∧ 1 - p₀ < p₀ := by
  rw [explosionSeries_expMeasure_iff hp ha, homog_explosion_criterion_iff hp hp₀0 hp₀1 hhom]

/-- Homogeneous Markov implosion criteria
(`\eqref{eqn: Mark. case imp. cond. homog. case p<q}`,
`\eqref{eqn: Mark. case imp. cond. case p=q}`). -/
theorem implosionSeries_expMeasure_homog_iff
    {p a : ℕ → ℝ} (hp : BirthDeathRatesValid p) (ha : ∀ i : ℕ, 0 < a i)
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hhom : ∀ i : ℕ, 1 ≤ i → p i = p₀) :
    ImplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) ↔
      (Summable (fun i : ℕ ↦ 1 / a (i + 1)) ∧ p₀ < 1 - p₀) ∨
        (Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) / a (i + 1)) ∧ p₀ = 1 - p₀) := by
  rw [implosionSeries_expMeasure_iff hp ha,
    homog_implosion_criterion_iff (fun i ↦ div_nonneg zero_le_one (ha i).le) hp₀0 hp₀1 hhom]
  simp only [mul_one_div]

/-! ### 3. Section 4.2: Waiting Times with Finite First Moments
(`\label{waiting times with first moments}`) -/

/-- Rescaling probability measures supported on `(0, ∞)` by positive factors `aPlus i, aMinus i > 0`
preserves `WaitingLawsValid`. -/
theorem waitingLawsValid_rescaled {μ₀Plus μ₀Minus : Measure ℝ}
    [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    {aPlus aMinus : ℕ → ℝ} (haPlus : ∀ i : ℕ, 0 < aPlus i) (haMinus : ∀ i : ℕ, 0 < aMinus i) :
    WaitingLawsValid (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
      (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) := by
  have hmPlus : ∀ i : ℕ, Measurable (fun x : ℝ ↦ x / aPlus i) := fun _ ↦ by fun_prop
  have hmMinus : ∀ i : ℕ, Measurable (fun x : ℝ ↦ x / aMinus i) := fun _ ↦ by fun_prop
  refine ⟨fun i ↦ ⟨by rw [Measure.map_apply (hmPlus i) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩,
    fun i ↦ ⟨by rw [Measure.map_apply (hmMinus i) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [Measure.map_apply (hmPlus i) measurableSet_Ioi,
      show (fun x : ℝ ↦ x / aPlus i) ⁻¹' Ioi 0 = Ioi 0 by
        ext x; simp [div_pos_iff_of_pos_right (haPlus i)], hμ₀Plus]
  · dsimp only; rw [Measure.map_apply (hmMinus i) measurableSet_Ioi,
      show (fun x : ℝ ↦ x / aMinus i) ⁻¹' Ioi 0 = Ioi 0 by
        ext x; simp [div_pos_iff_of_pos_right (haMinus i)], hμ₀Minus]

lemma integral_exp_neg_map_div (μ₀ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∫ y : ℝ, Real.exp (-y) ∂(μ₀.map (fun x ↦ x / c)) =
      ∫ x : ℝ, Real.exp (-c⁻¹ * x) ∂μ₀ := by
  rw [integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x / c)).aemeasurable
    continuous_neg.rexp.aestronglyMeasurable]
  congr 1 with x; congr 1; field_simp [hc]

/-- Section 4.2 asymptotic equivalence for rescaled waiting times with finite positive means:
$1 - \mathsf{E}\mathrm{e}^{-\tau_i} \sim
\frac{p_i}{a_i^+} \mathsf{E}\tau^+ + \frac{q_i}{a_i^-} \mathsf{E}\tau^-$ as $i \to \infty$. -/
theorem jumpLaplaceDefect_rescaled_finiteMean_isEquivalent
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ}
    [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    (hintPlus : Integrable id μ₀Plus) (hintMinus : Integrable id μ₀Minus)
    (hmPlus : 0 < ∫ x : ℝ, x ∂μ₀Plus) (hmMinus : 0 < ∫ x : ℝ, x ∂μ₀Minus)
    {aPlus aMinus : ℕ → ℝ} (haPlus : ∀ i : ℕ, 0 < aPlus i) (haMinus : ∀ i : ℕ, 0 < aMinus i)
    (haPlus_lim : Tendsto aPlus atTop atTop) (haMinus_lim : Tendsto aMinus atTop atTop) :
    jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) ~[atTop]
      (fun i : ℕ ↦ (p i / aPlus i) * (∫ x : ℝ, x ∂μ₀Plus) +
        ((1 - p i) / aMinus i) * (∫ x : ℝ, x ∂μ₀Minus)) := by
  have hlimPlus := (Asymptotics.tendsto_one_sub_integral_exp_neg_mul_div measurable_id
    ((ae_pos_of_measure_Ioi_zero_eq_one hμ₀Plus).mono fun _ h ↦ h.le) hintPlus).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp haPlus_lim)
  have hlimMinus := (Asymptotics.tendsto_one_sub_integral_exp_neg_mul_div measurable_id
    ((ae_pos_of_measure_Ioi_zero_eq_one hμ₀Minus).mono fun _ h ↦ h.le) hintMinus).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp haMinus_lim)
  set mPlus : ℝ := ∫ x : ℝ, x ∂μ₀Plus
  set mMinus : ℝ := ∫ x : ℝ, x ∂μ₀Minus
  let u : ℕ → ℝ := fun i ↦
    (1 - ∫ x : ℝ, Real.exp (-(aPlus i)⁻¹ * x) ∂μ₀Plus) / (aPlus i)⁻¹ - mPlus
  let v : ℕ → ℝ := fun i ↦
    (1 - ∫ x : ℝ, Real.exp (-(aMinus i)⁻¹ * x) ∂μ₀Minus) / (aMinus i)⁻¹ - mMinus
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u, mPlus] using hlimPlus.sub_const mPlus
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v, mMinus] using hlimMinus.sub_const mMinus
  let D : ℕ → ℝ := fun i ↦ (p i / aPlus i) * mPlus + ((1 - p i) / aMinus i) * mMinus
  have hD_pos : ∀ i : ℕ, 0 < D i := fun i ↦ by
    dsimp only [D]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [hp.1, sub_self, zero_div, zero_mul, add_zero]
      exact mul_pos (div_pos zero_lt_one (haPlus 0)) hmPlus
    · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
      have hq0 : 0 < 1 - p i := sub_pos.mpr hp1; have ha1 := haPlus i; have ha2 := haMinus i
      positivity
  have hratio : Tendsto (fun i : ℕ ↦
      (jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) i - D i) / D i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa using (hu.abs.div_const mPlus).add (hv.abs.div_const mMinus))
    have herr : jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) i - D i =
        (p i / aPlus i) * u i + ((1 - p i) / aMinus i) * v i := by
      rw [jumpLaplaceDefect_eq_convex, integral_exp_neg_map_div μ₀Plus (haPlus i).ne',
        integral_exp_neg_map_div μ₀Minus (haMinus i).ne']
      dsimp only [u, v, D]
      rw [div_sub' (inv_ne_zero (haPlus i).ne'), div_sub' (inv_ne_zero (haMinus i).ne')]
      field_simp [(haPlus i).ne', (haMinus i).ne']; ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD_pos i), herr, div_le_iff₀ (hD_pos i)]
    have hp_nn : 0 ≤ p i / aPlus i := by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [hp.1]; exact div_nonneg zero_le_one (haPlus 0).le
      · exact div_nonneg (hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)).1.le (haPlus i).le
    have hq_nn : 0 ≤ (1 - p i) / aMinus i := by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [hp.1]; simp
      · exact div_nonneg (sub_pos.mpr (hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)).2).le (haMinus i).le
    have h1 : (p i / aPlus i) * |u i| ≤ (|u i| / mPlus) * D i := by
      calc (p i / aPlus i) * |u i|
          = (|u i| / mPlus) * ((p i / aPlus i) * mPlus) := by field_simp [hmPlus.ne']
        _ ≤ (|u i| / mPlus) * D i := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_nonneg hq_nn hmMinus.le))
            (div_nonneg (abs_nonneg _) hmPlus.le)
    have h2 : ((1 - p i) / aMinus i) * |v i| ≤ (|v i| / mMinus) * D i := by
      calc ((1 - p i) / aMinus i) * |v i|
          = (|v i| / mMinus) * (((1 - p i) / aMinus i) * mMinus) := by field_simp [hmMinus.ne']
        _ ≤ (|v i| / mMinus) * D i := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (mul_nonneg hp_nn hmPlus.le))
            (div_nonneg (abs_nonneg _) hmMinus.le)
    calc |(p i / aPlus i) * u i + ((1 - p i) / aMinus i) * v i|
        ≤ |(p i / aPlus i) * u i| + |((1 - p i) / aMinus i) * v i| := abs_add_le _ _
      _ = (p i / aPlus i) * |u i| + ((1 - p i) / aMinus i) * |v i| := by
            rw [abs_mul, abs_of_nonneg hp_nn, abs_mul, abs_of_nonneg hq_nn]
      _ ≤ (|u i| / mPlus) * D i + (|v i| / mMinus) * D i := add_le_add h1 h2
      _ = (|u i| / mPlus + |v i| / mMinus) * D i := by ring
  have hlim1 : Tendsto (fun i : ℕ ↦
      jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / aPlus i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / aMinus i)) i / D i) atTop (𝓝 1) := by
    have h1 := hratio.add_const 1
    rw [zero_add] at h1
    refine h1.congr fun i ↦ ?_
    rw [sub_div, div_self (hD_pos i).ne', sub_add_cancel]
  exact Asymptotics.isEquivalent_of_tendsto_one hlim1

private lemma rescaled_finiteMean_defect_bounds_equal_rates
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ}
    [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    (hintPlus : Integrable id μ₀Plus) (hintMinus : Integrable id μ₀Minus)
    (hmPlus : 0 < ∫ x : ℝ, x ∂μ₀Plus) (hmMinus : 0 < ∫ x : ℝ, x ∂μ₀Minus)
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (ha_lim : Tendsto a atTop atTop) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ i in atTop,
      c₁ * (1 / a i) ≤
        jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / a i))
          (fun i ↦ μ₀Minus.map (fun x ↦ x / a i)) i ∧
      jumpLaplaceDefect p (fun i ↦ μ₀Plus.map (fun x ↦ x / a i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / a i)) i ≤
        c₂ * (1 / a i) := by
  have heq := jumpLaplaceDefect_rescaled_finiteMean_isEquivalent hp hμ₀Plus hμ₀Minus
    hintPlus hintMinus hmPlus hmMinus ha ha ha_lim ha_lim
  have hb := eventually_bounds_of_isEquivalent_pos heq (Eventually.of_forall fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [hp.1, sub_self, zero_div, zero_mul, add_zero]
      exact mul_pos (div_pos zero_lt_one (ha 0)) hmPlus
    · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
      have hq0 : 0 < 1 - p i := sub_pos.mpr hp1; have hai := ha i; positivity)
  set m₁ := min (∫ x : ℝ, x ∂μ₀Plus) (∫ x : ℝ, x ∂μ₀Minus)
  set m₂ := max (∫ x : ℝ, x ∂μ₀Plus) (∫ x : ℝ, x ∂μ₀Minus)
  refine ⟨(1 / 2) * m₁, mul_pos (by norm_num) (lt_min hmPlus hmMinus),
    (3 / 2) * m₂, mul_pos (by norm_num) (lt_max_of_lt_left hmPlus), ?_⟩
  filter_upwards [hb] with i ⟨hlo, hhi⟩
  have ⟨hp_nn, hq_nn⟩ : 0 ≤ p i ∧ 0 ≤ 1 - p i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp.1]; norm_num
    · obtain ⟨hp0, hp1⟩ := hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)
      exact ⟨hp0.le, (sub_pos.mpr hp1).le⟩
  have h1 : m₁ * (1 / a i) ≤
      (p i / a i) * (∫ x : ℝ, x ∂μ₀Plus) + ((1 - p i) / a i) * (∫ x : ℝ, x ∂μ₀Minus) := by
    calc m₁ * (1 / a i) = (p i * m₁ + (1 - p i) * m₁) * (1 / a i) := by ring
      _ ≤ (p i * (∫ x : ℝ, x ∂μ₀Plus) + (1 - p i) * (∫ x : ℝ, x ∂μ₀Minus)) * (1 / a i) :=
            mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp_nn)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hq_nn))
              (one_div_pos.mpr (ha i)).le
      _ = (p i / a i) * (∫ x : ℝ, x ∂μ₀Plus) + ((1 - p i) / a i) * (∫ x : ℝ, x ∂μ₀Minus) := by ring
  have h2 : (p i / a i) * (∫ x : ℝ, x ∂μ₀Plus) + ((1 - p i) / a i) * (∫ x : ℝ, x ∂μ₀Minus) ≤
      m₂ * (1 / a i) := by
    calc (p i / a i) * (∫ x : ℝ, x ∂μ₀Plus) + ((1 - p i) / a i) * (∫ x : ℝ, x ∂μ₀Minus)
        = (p i * (∫ x : ℝ, x ∂μ₀Plus) + (1 - p i) * (∫ x : ℝ, x ∂μ₀Minus)) * (1 / a i) := by ring
      _ ≤ (p i * m₂ + (1 - p i) * m₂) * (1 / a i) :=
            mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp_nn)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hq_nn))
              (one_div_pos.mpr (ha i)).le
      _ = m₂ * (1 / a i) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Coincidence with the Markov explosion criterion when $a_i^+ = a_i^- = a_i \to \infty$
and $0 < \mathsf{E}\tau^\pm < \infty$ (Section 4.2, line 288). -/
theorem explosionSeries_rescaled_finiteMean_iff_expMeasure
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ}
    [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    (hintPlus : Integrable id μ₀Plus) (hintMinus : Integrable id μ₀Minus)
    (hmPlus : 0 < ∫ x : ℝ, x ∂μ₀Plus) (hmMinus : 0 < ∫ x : ℝ, x ∂μ₀Minus)
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (ha_lim : Tendsto a atTop atTop) :
    ExplosionSeriesConv p (fun i ↦ μ₀Plus.map (fun x ↦ x / a i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / a i)) ↔
      ExplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) := by
  obtain ⟨c₁, hc₁, _, _, hbnds⟩ := rescaled_finiteMean_defect_bounds_equal_rates hp
    hμ₀Plus hμ₀Minus hintPlus hintMinus hmPlus hmMinus ha ha_lim
  rw [explosionSeries_iff_of_defect_bounds hp (waitingLawsValid_rescaled hμ₀Plus hμ₀Minus ha ha)
      (fun i ↦ div_nonneg zero_le_one (ha i).le) hc₁ hbnds,
    explosionSeries_expMeasure_iff hp ha]

/-- Coincidence with the Markov implosion criterion when $a_i^+ = a_i^- = a_i \to \infty$
and $0 < \mathsf{E}\tau^\pm < \infty$ (Section 4.2, line 288). -/
theorem implosionSeries_rescaled_finiteMean_iff_expMeasure
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μ₀Plus μ₀Minus : Measure ℝ}
    [IsProbabilityMeasure μ₀Plus] [IsProbabilityMeasure μ₀Minus]
    (hμ₀Plus : μ₀Plus (Ioi 0) = 1) (hμ₀Minus : μ₀Minus (Ioi 0) = 1)
    (hintPlus : Integrable id μ₀Plus) (hintMinus : Integrable id μ₀Minus)
    (hmPlus : 0 < ∫ x : ℝ, x ∂μ₀Plus) (hmMinus : 0 < ∫ x : ℝ, x ∂μ₀Minus)
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < a i) (ha_lim : Tendsto a atTop atTop) :
    ImplosionSeriesConv p (fun i ↦ μ₀Plus.map (fun x ↦ x / a i))
        (fun i ↦ μ₀Minus.map (fun x ↦ x / a i)) ↔
      ImplosionSeriesConv p (fun i ↦ expMeasure (a i)) (fun i ↦ expMeasure (a i)) := by
  obtain ⟨c₁, hc₁, _, _, hbnds⟩ := rescaled_finiteMean_defect_bounds_equal_rates hp
    hμ₀Plus hμ₀Minus hintPlus hintMinus hmPlus hmMinus ha ha_lim
  rw [implosionSeries_iff_of_defect_bounds hp (waitingLawsValid_rescaled hμ₀Plus hμ₀Minus ha ha)
      (fun i ↦ div_nonneg zero_le_one (ha i).le) hc₁ hbnds,
    implosionSeries_expMeasure_iff hp ha]

end Papers.arxiv_2511_11076
