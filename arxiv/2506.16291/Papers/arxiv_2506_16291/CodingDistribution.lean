module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs

import PaperLib.Dynamics.IntervalMap.MonotoneBranch
import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Coding Distribution and the Lyapunov Spectrum at Infinity

Formalization of Section 2.3 and Proposition 1.6 of Fang–Moreira–Wang–Zhang
(`arXiv:2506.16291v1`).

## Main declarations

* `dimH_ge_liminf_of_cantor_gaps`, `dimH_ge_ennreal_liminf_of_cantor_gaps`: Lemma 2.4
  (Falconer, Example 4.6), Hausdorff dimension lower bound for nested Cantor-type sets with
  antitone sibling gaps.
* `dimH_le_liminf_of_fin_cover`: Lemma 2.5 (Falconer, Proposition 4.1), Hausdorff
  dimension upper bound from sequences of finite covers with vanishing diameters.
* `summable_pnat_rpow_inv`, `tsum_pnat_rpow_inv_pos`, `tsum_pnat_rpow_inv_ennreal`,
  `tsum_fin_pnat_prod_rpow_ennreal_eq`, `summable_fin_pnat_prod_rpow`,
  `tsum_fin_pnat_prod_rpow_eq`: `p`-series summability and product factorization over finite
  `ℕ+`-words.
* `MarkovRenyiMap.dimH_codingBox`, `MarkovRenyiMap.dimH_codingBox_eq_ofReal_liminf`: Proposition
  2.3, computing the Hausdorff dimension of the coding box
  `E({s_n}, {t_n})` via an orientation-independent Cantor-tree lower bound and finite-cover upper
  bound.
* `MarkovRenyiMap.dimH_codingBox_exp`: Corollary 2.6, `dim_H E({e^n}, {e^n}) = 1 / γ`.
* `MarkovRenyiMap.dimH_lambdaInfty`: Proposition 2.7,
  `dim_H Λ_∞ = 1 / γ`.
* `MarkovRenyiMap.lyapunovSpectrum_top`: Proposition 1.6, `L(∞) = 1 / γ`.

## Source correspondence

* Section 2.3 (`MR_FMWZ.tex`, Lemmas 2.4 and 2.5, Proposition 2.3, Corollary 2.6,
  Proposition 2.7).
* Section 1.2 & Section 2.3 (`MR_FMWZ.tex`, Proposition 1.6).
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Section 1: Falconer Hausdorff dimension bounds (Lemmas 2.4 and 2.5) -/

/-- Lemma 2.4 (Falconer, Example 4.6): Hausdorff dimension lower bound for a nested
Cantor-type intersection `⋂ k, E k` whose basic closed intervals split into `m k ≥ 2` children
separated by antitone positive gaps `ε k`. -/
theorem dimH_ge_liminf_of_cantor_gaps {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}
    {ε : ℕ → ℝ} {E : ℕ → Set ℝ}
    (hm : ∀ k, 2 ≤ m k) (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : ∀ k, ε (k + 1) ≤ ε k)
    (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y|)
    (hsub : ∀ k ω, Icc (a k ω) (b k ω) ⊆ E k) :
    ENNReal.ofReal (liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop) ≤
      dimH (⋂ k : ℕ, E k) :=
  MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps
    hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hsub

/-- `ℝ≥0∞`-valued `liminf` form of Lemma 2.4 (Falconer, Example 4.6). -/
theorem dimH_ge_ennreal_liminf_of_cantor_gaps {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}
    {ε : ℕ → ℝ} {E : ℕ → Set ℝ}
    (hm : ∀ k, 2 ≤ m k) (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : ∀ k, ε (k + 1) ≤ ε k)
    (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y|)
    (hsub : ∀ k ω, Icc (a k ω) (b k ω) ⊆ E k) :
    liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k)))) atTop ≤
      dimH (⋂ k : ℕ, E k) :=
  MeasureTheory.ennreal_liminf_le_dimH_iInter_of_cantor_tree_gaps
    hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hsub

/-- Lemma 2.5 (Falconer, Proposition 4.1): if a set `F` in an extended metric space is
covered at each stage `n` by `N n` sets of extended diameter at most `δ n` with `δ n → 0`, then
`dim_H F ≤ liminf_{n → ∞} log (N n) / (-log (δ n))`. -/
theorem dimH_le_liminf_of_fin_cover {X : Type*} [EMetricSpace X] {F : Set X}
    {N : ℕ → ℕ} {δ : ℕ → ℝ} {U : ∀ n : ℕ, Fin (N n) → Set X}
    (hδ_pos : ∀ n, 0 < δ n) (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hcov : ∀ n, F ⊆ ⋃ i : Fin (N n), U n i)
    (hdiam : ∀ n i, Metric.ediam (U n i) ≤ ENNReal.ofReal (δ n)) :
    dimH F ≤ liminf (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (N n : ℝ) / (-Real.log (δ n)))) atTop := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  refine dimH_le fun d hd_top ↦ by_contra fun hnot ↦ ?_
  push Not at hnot
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hnot)
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hnot
  have hlt1 : ∀ᶠ n : ℕ in atTop, δ n < 1 := hδ_tend.eventually (gt_mem_nhds zero_lt_one)
  have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hδ_tend
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) F
    (fun n ↦ ENNReal.ofReal (δ n)) hr_tend U (Eventually.of_forall hdiam)
    (Eventually.of_forall hcov)
  have hfreq_le_one : ∃ᶠ n : ℕ in atTop,
      ∑ i : Fin (N n), Metric.ediam (U n i) ^ (d : ℝ) ≤ (1 : ℝ≥0∞) := by
    refine (hfreq.and_eventually hlt1).mono fun n ⟨hn_lt, hδ1⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos (N n) with hN0 | hN_pos
    · have _ : IsEmpty (Fin (N n)) := hN0 ▸ Fin.isEmpty; simp
    · have hN_rpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hN_pos
      have hden_pos : 0 < -Real.log (δ n) := neg_pos.mpr (Real.log_neg (hδ_pos n) hδ1)
      have hratio_lt : Real.log (N n : ℝ) / (-Real.log (δ n)) < (d : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal] at hn_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hn_lt
      have hprod_le : (N n : ℝ) * (δ n) ^ (d : ℝ) ≤ 1 := by
        have hpos := mul_pos hN_rpos (Real.rpow_pos_of_pos (hδ_pos n) (d : ℝ))
        have hlog : Real.log ((N n : ℝ) * (δ n) ^ (d : ℝ)) < 0 := by
          rw [Real.log_mul hN_rpos.ne' (Real.rpow_pos_of_pos (hδ_pos n) _).ne',
            Real.log_rpow (hδ_pos n)]
          linarith [(div_lt_iff₀ hden_pos).mp hratio_lt]
        rw [← Real.exp_log hpos, ← Real.exp_zero]; exact (Real.exp_lt_exp.mpr hlog).le
      calc
        ∑ i : Fin (N n), Metric.ediam (U n i) ^ (d : ℝ)
          ≤ ∑ _i : Fin (N n), (ENNReal.ofReal (δ n)) ^ (d : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hdiam n i) hd_pos.le
        _ = ENNReal.ofReal ((N n : ℝ) * (δ n) ^ (d : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_rpow_of_pos (hδ_pos n), ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ 1 := (ENNReal.ofReal_le_ofReal hprod_le).trans_eq ENNReal.ofReal_one
  have hlim_le := liminf_le_of_frequently_le hfreq_le_one (by isBoundedDefault)
  exact ((hmeas_le.trans hlim_le).trans_lt ENNReal.one_lt_top).ne hd_top

/-! ### Section 2: `ℕ+` `p`-series and product factorization over finite words -/

/-- Summability of the `p`-series `∑' k : ℕ+, (k : ℝ)^(-p)` for `1 < p`. -/
lemma summable_pnat_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ (-p) :=
  ((Real.summable_nat_rpow_inv.mpr hp).comp_injective PNat.coe_injective).congr fun _ ↦
    (Real.rpow_neg (Nat.cast_nonneg _) p).symm

/-- Positivity of the `p`-series `∑' k : ℕ+, (k : ℝ)^(-p)` for `1 < p`. -/
lemma tsum_pnat_rpow_inv_pos {p : ℝ} (hp : 1 < p) :
    0 < ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-p) := by
  have h1 : (1 : ℝ) ≤ ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-p) := by
    simpa using (summable_pnat_rpow_inv hp).le_tsum (1 : ℕ+)
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

/-- Identification of the `ℝ≥0∞`-valued and `ℝ`-valued `p`-series over `ℕ+` for `1 < p`. -/
lemma tsum_pnat_rpow_inv_ennreal {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p))) =
      ENNReal.ofReal (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-p)) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (summable_pnat_rpow_inv hp)).symm

/-- Product factorization of the `ℝ≥0∞`-valued `p`-series over finite words `w : Fin n → ℕ+`. -/
lemma tsum_fin_pnat_prod_rpow_ennreal_eq (n : ℕ) (p : ℝ) :
    (∑' w : Fin n → ℕ+, ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p))) =
      (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p))) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin n → ℕ+) × ℕ+ ≃ (Fin (n + 1) → ℕ+) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← e.tsum_eq, tsum_prod']
    have hterm : ∀ (w : Fin n → ℕ+) (k : ℕ+),
        ENNReal.ofReal
            ((∏ j : Fin (n + 1), (((Fin.snoc w k : Fin (n + 1) → ℕ+) j : ℕ) : ℝ)) ^ (-p)) =
          ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p)) *
            ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p)) := fun w k ↦ by
      have hP : 0 ≤ ∏ j : Fin n, ((w j : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hprod : (∏ j : Fin (n + 1), (((Fin.snoc w k : Fin (n + 1) → ℕ+) j : ℕ) : ℝ)) =
          (∏ j : Fin n, ((w j : ℕ) : ℝ)) * ((k : ℕ) : ℝ) := by
        rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod, Real.mul_rpow hP (Nat.cast_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hP _)]
    simp_rw [e, Equiv.coe_fn_mk, hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih,
      pow_succ]

/-- Summability of `w ↦ (∏ j, (w j : ℝ)) ^ (-p)` over `Fin n → ℕ+` for `1 < p`. -/
lemma summable_fin_pnat_prod_rpow (n : ℕ) {p : ℝ} (hp : 1 < p) :
    Summable fun w : Fin n → ℕ+ ↦ (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p) := by
  have hne_top :
      (∑' w : Fin n → ℕ+, ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p))) ≠ ∞ := by
    rw [tsum_fin_pnat_prod_rpow_ennreal_eq, tsum_pnat_rpow_inv_ennreal hp]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hne_top).congr fun _ ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)

/-- Product factorization of the `ℝ`-valued `p`-series over finite words `w : Fin n → ℕ+`:
`∑' w : Fin n → ℕ+, (∏ j, (w j : ℝ)) ^ (-p) = (∑' k : ℕ+, (k : ℝ) ^ (-p)) ^ n` for `1 < p`. -/
lemma tsum_fin_pnat_prod_rpow_eq (n : ℕ) {p : ℝ} (hp : 1 < p) :
    (∑' w : Fin n → ℕ+, (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p)) =
      (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-p)) ^ n := by
  have hnn : ∀ w : Fin n → ℕ+, 0 ≤ (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p) := fun _ ↦
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _
  have h1 : ENNReal.ofReal (∑' w : Fin n → ℕ+, (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p)) =
      ENNReal.ofReal ((∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-p)) ^ n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn (summable_fin_pnat_prod_rpow n hp),
      tsum_fin_pnat_prod_rpow_ennreal_eq, tsum_pnat_rpow_inv_ennreal hp,
      ENNReal.ofReal_pow (tsum_pnat_rpow_inv_pos hp).le]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn)
    (pow_nonneg (tsum_pnat_rpow_inv_pos hp).le n)).mp h1

/-! ### Section 3: Helper lemmas and Proposition 2.3 -/

private lemma prod_range_mono_of_one_le {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ f k) {a b : ℕ} (h : a ≤ b) :
    ∏ k ∈ Finset.range a, f k ≤ ∏ k ∈ Finset.range b, f k := by
  rw [← Finset.prod_range_mul_prod_Ico f h]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun k _ ↦ by linarith [hf k])
    (Finset.one_le_prod₀ fun k _ ↦ hf k)

private lemma exists_pos_ratio_bound {s t : ℕ → ℝ} (hs : ∀ k, 2 ≤ s k) (ht : ∀ k, 2 ≤ t k)
    (hratio : 0 < liminf (fun n : ℕ ↦ ((s n / t n : ℝ) : EReal)) atTop) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ k : ℕ, θ * t k < s k := by
  obtain ⟨c, hc0, hc_lt⟩ := EReal.exists_between_coe_real hratio
  have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp hc0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hc_lt)
  have hfin : ∀ M : ℕ, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ k < M, θ₀ ≤ s k / t k := fun M ↦ by
    induction M with
    | zero => exact ⟨1, zero_lt_one, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ m ih =>
      obtain ⟨θ₀, hθ₀, hm⟩ := ih
      have hpos : 0 < s m / t m := div_pos (by linarith [hs m]) (by linarith [ht m])
      refine ⟨min θ₀ (s m / t m), lt_min hθ₀ hpos, fun k hk ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact (min_le_left _ _).trans (hm k hlt)
      · exact min_le_right _ _
  obtain ⟨θ₀, hθ₀, hfin_le⟩ := hfin N
  refine ⟨min c θ₀ / 2, half_pos (lt_min hc_pos hθ₀),
    fun k ↦ (lt_div_iff₀ (by linarith [ht k])).mp ?_⟩
  by_cases hk : k < N
  · exact (half_lt_self (lt_min hc_pos hθ₀)).trans_le ((min_le_right _ _).trans (hfin_le k hk))
  · exact (half_lt_self (lt_min hc_pos hθ₀)).trans_le
      ((min_le_left _ _).trans (EReal.coe_lt_coe_iff.mp (hN k (not_lt.mp hk))).le)

private lemma boxCount_bounds {s t : ℝ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    let m := ⌊s + t⌋₊ - ⌊s⌋₊
    2 ≤ m ∧ t / 2 < (m : ℝ) ∧ (m : ℝ) < 2 * t ∧ ⌊t⌋₊ ≤ m := by
  intro m
  have hadd : ⌊s⌋₊ + ⌊t⌋₊ ≤ ⌊s + t⌋₊ := Nat.le_floor (by
    push_cast; exact add_le_add (Nat.floor_le (by linarith)) (Nat.floor_le (by linarith)))
  have htle : ⌊t⌋₊ ≤ m := by omega
  have hm_ge2 : 2 ≤ m := (Nat.le_floor (by exact_mod_cast ht)).trans htle
  have hm_cast : (m : ℝ) = (⌊s + t⌋₊ : ℝ) - (⌊s⌋₊ : ℝ) := Nat.cast_sub (by omega)
  have hle_m : (⌊t⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast htle
  refine ⟨hm_ge2, by linarith [Nat.lt_floor_add_one t], ?_, htle⟩
  linarith [Nat.floor_le (by linarith : 0 ≤ s + t), Nat.lt_floor_add_one s]

private lemma tendsto_denom_div_succ_atTop {γ : ℝ} (hγ : 1 < γ) {s t : ℕ → ℝ}
    (hs : ∀ k, 2 ≤ s k) (ht : ∀ k, 2 ≤ t k)
    (hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ)) atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (hθ_lt : ∀ k, θ * t k < s k) :
    Tendsto (fun n : ℕ ↦
      (γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)) / ((n : ℝ) + 1))
      atTop atTop := by
  have hshift : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), Real.log (s k)) / ((n : ℝ) + 1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hgrow.comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun n : ℕ ↦
      (γ - 1) * ((∑ k ∈ Finset.range (n + 1), Real.log (s k)) / ((n : ℝ) + 1)) -
        max (-Real.log θ) 0) atTop atTop :=
    (hshift.const_mul_atTop (sub_pos.mpr hγ)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun n ↦ ?_) hmul
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_t : Real.log (t n) ≤ Real.log (s n) + max (-Real.log θ) 0 := by
    have h1 := Real.log_lt_log (mul_pos hθ (by linarith [ht n])) (hθ_lt n)
    rw [Real.log_mul hθ.ne' (by linarith [ht n])] at h1
    linarith [le_max_left (-Real.log θ) 0]
  have hlog_sn_le : Real.log (s n) ≤ ∑ k ∈ Finset.range (n + 1), Real.log (s k) := by
    rw [Finset.sum_range_succ]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) ↦
      Real.log_nonneg (by linarith [hs k] : (1 : ℝ) ≤ s k)]
  have hc_div : max (-Real.log θ) 0 / ((n : ℝ) + 1) ≤ max (-Real.log θ) 0 :=
    div_le_self (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    (γ - 1) * ((∑ k ∈ Finset.range (n + 1), Real.log (s k)) / ((n : ℝ) + 1)) -
        max (-Real.log θ) 0
      ≤ ((γ - 1) * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - max (-Real.log θ) 0) /
          ((n : ℝ) + 1) := by rw [sub_div, mul_div_assoc]; linarith
    _ ≤ (γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le

private lemma liminf_ofReal_eq_ofReal_liminf {f : ℕ → ℝ}
    (hf_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hf_bdd : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, f n ≤ B) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal (f n)) atTop = ENNReal.ofReal (liminf f atTop) := by
  obtain ⟨B, hB⟩ := hf_bdd
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr hf_nn⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f := ⟨B, eventually_map.mpr hB⟩
  have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop f := hbdd_le.isCoboundedUnder_ge
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
    rcases eq_or_ne x ⊤ with rfl | hx_ne
    · exact le_top
    · have hx_pos : 0 < x.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hx)) hx_ne
      have hx_gt : liminf f atTop < x.toReal := by
        rw [← ENNReal.ofReal_toReal hx_ne] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mp hx
      exact liminf_le_of_frequently_le
        ((frequently_lt_of_liminf_lt hcob_ge hx_gt).mono fun n hn ↦
          (ENNReal.ofReal_le_ofReal hn.le).trans_eq (ENNReal.ofReal_toReal hx_ne))
        (by isBoundedDefault)
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
    have hL_pos : 0 < liminf f atTop := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hx)
    have hx_lt : x.toReal < liminf f atTop := by
      rw [← ENNReal.ofReal_toReal hx_ne] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hx
    exact le_liminf_of_le (by isBoundedDefault)
      ((eventually_lt_of_lt_liminf hx_lt hbdd_ge).mono fun n hn ↦
        (ENNReal.ofReal_toReal hx_ne).symm.trans_le (ENNReal.ofReal_le_ofReal hn.le))

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

private lemma cylinder_prefix_subset {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (d : ℕ → ℕ+) :
    M.cylinder (fun j : Fin L₂ ↦ d j.1) ⊆ M.cylinder (fun j : Fin L₁ ↦ d j.1) := fun _ hx ↦
  (mem_cylinder_iff M).mpr fun j ↦ (mem_cylinder_iff M).mp hx ⟨j.1, lt_of_lt_of_le j.2 hL⟩

private lemma dimH_codingBox_ge {s t : ℕ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ s k) (ht : ∀ k : ℕ, 2 ≤ t k)
    (hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ)) atTop atTop)
    (hratio : 0 < liminf (fun n : ℕ ↦ ((s n / t n : ℝ) : EReal)) atTop) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((∑ k ∈ Finset.range n, Real.log (t k)) /
        (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)))) atTop ≤
      dimH (M.codingBox s t) := by
  obtain ⟨θ, hθ_pos, hθ_lt⟩ := exists_pos_ratio_bound hs ht hratio
  set A : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, Real.log (t k)
  set B : ℕ → ℝ := fun n ↦ M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)
  set f : ℕ → ℝ := fun n ↦ A n / B n
  have hB_grow := tendsto_denom_div_succ_atTop M.hγ hs ht hgrow hθ_pos hθ_lt
  set m : ℕ → ℕ := fun k ↦ ⌊s k + t k⌋₊ - ⌊s k⌋₊
  by_cases hfin : ({k : ℕ | 3 ≤ m k}).Finite
  · -- Case 1: only finitely many `k` satisfy `3 ≤ m k`, so `f n → 0` and the RHS `liminf` is `0`.
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, m k < 3 := by
      obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
      exact ⟨M₀ + 1, fun k hk ↦ by_contra fun h ↦ by have := hM₀ (not_lt.mp h); omega⟩
    have hA_bound : ∀ n ≥ K₀, A n / ((n : ℝ) + 1) ≤ A K₀ + Real.log 3 := fun n hn ↦ by
      have htail : ∑ k ∈ Finset.Ico K₀ n, Real.log (t k) ≤ ((n : ℝ) + 1) * Real.log 3 := by
        calc
          ∑ k ∈ Finset.Ico K₀ n, Real.log (t k)
            ≤ ∑ _k ∈ Finset.Ico K₀ n, Real.log 3 := Finset.sum_le_sum fun k hk ↦ by
              have hfl : ⌊t k⌋₊ ≤ 2 := by
                have h1 := (boxCount_bounds (hs k) (ht k)).2.2.2
                have h2 := hK₀ k (Finset.mem_Ico.mp hk).1
                dsimp only [m] at h2; omega
              have hfl_r : (⌊t k⌋₊ : ℝ) ≤ 2 := by exact_mod_cast hfl
              exact Real.log_le_log (by linarith [ht k]) (by linarith [Nat.lt_floor_add_one (t k)])
          _ = ((n - K₀ : ℕ) : ℝ) * Real.log 3 := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) * Real.log 3 := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Nat.sub_le n K₀).trans (Nat.le_succ n))
              (Real.log_nonneg (by norm_num))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hA0 : 0 ≤ A K₀ := Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by linarith [ht k])
      rw [show A n = A K₀ + ∑ k ∈ Finset.Ico K₀ n, Real.log (t k) by
        simp only [A, ← Finset.sum_range_add_sum_Ico _ hn], add_div]
      gcongr
      · exact div_le_self hA0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      · exact (div_le_iff₀ hpos).mpr (by linarith [htail])
    have hf_zero : Tendsto f atTop (𝓝 0) := by
      have hbound : Tendsto (fun n : ℕ ↦ (A K₀ + Real.log 3) / (B n / ((n : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp hB_grow).const_mul (A K₀ + Real.log 3)
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [hB_grow.eventually (Ioi_mem_atTop (0 : ℝ))] with n hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by linarith [ht k]))
          ((div_pos_iff_of_pos_right hpos).mp hn).le
      · filter_upwards [eventually_ge_atTop K₀,
          hB_grow.eventually (Ioi_mem_atTop (0 : ℝ))] with n hn hBpos
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show f n = (A n / ((n : ℝ) + 1)) / (B n / ((n : ℝ) + 1)) by
          simp only [f]; rw [div_div_div_cancel_right₀ hpos.ne']]
        exact div_le_div_of_nonneg_right (hA_bound n hn) hBpos.le
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hf_zero
    rw [htend.liminf_eq]; exact zero_le
  · -- Case 2: infinitely many `k` satisfy `3 ≤ m k`. Build an orientation-independent Cantor tree.
    classical
    have hinf : (Set.ofPred (fun k : ℕ ↦ 3 ≤ m k)).Infinite := hfin
    let kSeq : ℕ → ℕ := Nat.nth (fun k : ℕ ↦ 3 ≤ m k)
    have hkSeq_mono : StrictMono kSeq := Nat.nth_strictMono hinf
    have hkSeq_mem : ∀ r : ℕ, 3 ≤ m (kSeq r) := Nat.nth_mem_of_infinite hinf
    have hkSeq_range : Set.range kSeq = {k : ℕ | 3 ≤ m k} := Nat.range_nth_of_infinite hinf
    let M_tree : ℕ → ℕ := fun r ↦ (m (kSeq r) + 1) / 2
    have hM_ge2 : ∀ r : ℕ, 2 ≤ M_tree r := fun r ↦ by
      have := hkSeq_mem r; dsimp only [M_tree]; omega
    let fullDigit : (∀ r : ℕ, Fin (M_tree r)) → ℕ → ℕ+ := fun ω k ↦
      if h : ∃ r : ℕ, kSeq r = k then ⟨⌊s k⌋₊ + 1 + 2 * (ω h.choose).1, by omega⟩
      else ⟨⌊s k⌋₊ + 1, by omega⟩
    have hfullDigit_at : ∀ ω r,
        fullDigit ω (kSeq r) = ⟨⌊s (kSeq r)⌋₊ + 1 + 2 * (ω r).1, by omega⟩ := fun ω r ↦ by
      have hex : ∃ q : ℕ, kSeq q = kSeq r := ⟨r, rfl⟩
      have hch : hex.choose = r := hkSeq_mono.injective hex.choose_spec
      apply PNat.eq
      simp only [fullDigit, hex, ↓reduceDIte, PNat.mk_coe]
      congr 2; exact congrArg (fun q ↦ (ω q).1) hch
    have hfullDigit_mem : ∀ ω k,
        s k < ((fullDigit ω k : ℕ) : ℝ) ∧ ((fullDigit ω k : ℕ) : ℝ) ≤ s k + t k := fun ω k ↦ by
      by_cases h : ∃ r : ℕ, kSeq r = k
      · rcases h with ⟨r, rfl⟩
        rw [hfullDigit_at ω r]
        have hi : (ω r).1 < (m (kSeq r) + 1) / 2 := (ω r).2
        have hfl_le : ⌊s (kSeq r)⌋₊ ≤ ⌊s (kSeq r) + t (kSeq r)⌋₊ :=
          Nat.floor_mono (by linarith [ht (kSeq r)])
        have hle_fl : ⌊s (kSeq r)⌋₊ + 1 + 2 * (ω r).1 ≤ ⌊s (kSeq r) + t (kSeq r)⌋₊ := by
          dsimp only [m] at hi; omega
        refine ⟨?_, ?_⟩
        · change s (kSeq r) < ((⌊s (kSeq r)⌋₊ + 1 + 2 * (ω r).1 : ℕ) : ℝ)
          push_cast; linarith [Nat.lt_floor_add_one (s (kSeq r))]
        · change ((⌊s (kSeq r)⌋₊ + 1 + 2 * (ω r).1 : ℕ) : ℝ) ≤ s (kSeq r) + t (kSeq r)
          exact (by exact_mod_cast hle_fl : _ ≤ (⌊s (kSeq r) + t (kSeq r)⌋₊ : ℝ)).trans
            (Nat.floor_le (by linarith [hs (kSeq r), ht (kSeq r)]))
      · simp only [fullDigit, h, ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · change s k < ((⌊s k⌋₊ + 1 : ℕ) : ℝ); push_cast; exact Nat.lt_floor_add_one (s k)
        · change ((⌊s k⌋₊ + 1 : ℕ) : ℝ) ≤ s k + t k
          push_cast; linarith [Nat.floor_le (by linarith [hs k] : 0 ≤ s k), ht k]
    have hfullDigit_congr : ∀ {r : ℕ} {ω ω' : ∀ j : ℕ, Fin (M_tree j)},
        (∀ q < r, ω q = ω' q) → ∀ k < kSeq r, fullDigit ω k = fullDigit ω' k := by
      intro r ω ω' hpre k hk
      apply PNat.eq
      by_cases h : ∃ q : ℕ, kSeq q = k
      · simp only [fullDigit, h, ↓reduceDIte, PNat.mk_coe]
        rw [hpre h.choose (hkSeq_mono.lt_iff_lt.mp (h.choose_spec.symm ▸ hk))]
      · simp only [fullDigit, h, ↓reduceDIte, PNat.mk_coe]
    let pWord : (∀ r : ℕ, Fin (M_tree r)) → (L : ℕ) → Fin L → ℕ+ := fun ω L j ↦ fullDigit ω j.1
    let a : ℕ → (∀ r : ℕ, Fin (M_tree r)) → ℝ := fun r ω ↦
      match r with | 0 => 0 | r + 1 => M.cylLeft (pWord ω (kSeq r + 1))
    let b : ℕ → (∀ r : ℕ, Fin (M_tree r)) → ℝ := fun r ω ↦
      match r with | 0 => 1 | r + 1 => M.cylRight (pWord ω (kSeq r + 1))
    have hle : ∀ r ω, a r ω ≤ b r ω := fun r ω ↦ by
      cases r with
      | zero => exact zero_le_one
      | succ r => exact (M.cylLeft_lt_cylRight (Nat.succ_pos _) _).le
    have hnest : ∀ r ω, Icc (a (r + 1) ω) (b (r + 1) ω) ⊆ Icc (a r ω) (b r ω) := fun r ω ↦ by
      cases r with
      | zero =>
        exact Icc_subset_Icc (M.cylLeft_nonneg (Nat.succ_pos _) _)
          (M.cylRight_le_one (Nat.succ_pos _) _)
      | succ r =>
        dsimp only [a, b]
        rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos _),
          ← M.closure_cylinder_eq_Icc (Nat.succ_pos _)]
        exact closure_mono (M.cylinder_prefix_subset
          (Nat.add_le_add_right (hkSeq_mono (Nat.lt_succ_self r)).le 1) (fullDigit ω))
    have ha_mono : ∀ r ω, a r ω ≤ a (r + 1) ω := fun r ω ↦
      ((Icc_subset_Icc_iff (hle (r + 1) ω)).mp (hnest r ω)).1
    have hb_anti : ∀ r ω, b (r + 1) ω ≤ b r ω := fun r ω ↦
      ((Icc_subset_Icc_iff (hle (r + 1) ω)).mp (hnest r ω)).2
    have hpWord_congr : ∀ r ω ω', (∀ q < r + 1, ω q = ω' q) →
        pWord ω (kSeq r + 1) = pWord ω' (kSeq r + 1) := fun r ω ω' hpre ↦
      funext fun j ↦ hfullDigit_congr hpre j.1
        (lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (hkSeq_mono (Nat.lt_succ_self r))))
    have ha_dep : ∀ r ω ω', (∀ q < r, ω q = ω' q) → a r ω = a r ω' := fun r ω ω' hpre ↦ by
      cases r with
      | zero => rfl
      | succ r => dsimp only [a]; rw [hpWord_congr r ω ω' hpre]
    have hb_dep : ∀ r ω ω', (∀ q < r, ω q = ω' q) → b r ω = b r ω' := fun r ω ω' hpre ↦ by
      cases r with
      | zero => rfl
      | succ r => dsimp only [b]; rw [hpWord_congr r ω ω' hpre]
    set κ : ℝ := 1 + 1 / θ
    have hκ_gt1 : 1 < κ := by linarith [one_div_pos.mpr hθ_pos]
    have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt1
    let ε : ℕ → ℝ := fun r ↦
      M.C⁻¹ ^ (kSeq r + 1) / (κ ^ (kSeq r + 1) * ∏ j ∈ Finset.range (kSeq r + 1), s j) ^ M.γ
    have hε_pos : ∀ r, 0 < ε r := fun r ↦ div_pos
      (pow_pos (inv_pos.mpr (zero_lt_one.trans M.hC)) _)
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hκ_pos _)
        (Finset.prod_pos fun j _ ↦ by linarith [hs j])) _)
    have hε_anti : ∀ r, ε (r + 1) ≤ ε r := fun r ↦ by
      have hL : kSeq r + 1 ≤ kSeq (r + 1) + 1 :=
        Nat.add_le_add_right (hkSeq_mono (Nat.lt_succ_self r)).le 1
      have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
      have hP_pos : 0 < ∏ j ∈ Finset.range (kSeq r + 1), s j :=
        Finset.prod_pos fun j _ ↦ by linarith [hs j]
      have hP_le := prod_range_mono_of_one_le (f := s) (fun j ↦ by linarith [hs j]) hL
      exact div_le_div₀ (pow_nonneg (inv_nonneg.mpr hC_pos.le) _)
        (pow_le_pow_of_le_one (inv_nonneg.mpr hC_pos.le) (inv_le_one_of_one_le₀ M.hC.le) hL)
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hκ_pos _) hP_pos) _)
        (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hκ_pos.le _) hP_pos.le)
          (mul_le_mul (pow_le_pow_right₀ hκ_gt1.le hL) hP_le hP_pos.le (pow_nonneg hκ_pos.le _))
          (zero_lt_one.trans M.hγ).le)
    have hsep_aux : ∀ r ω ω', (∀ q < r, ω q = ω' q) → (ω r).1 < (ω' r).1 →
        ∀ x ∈ Icc (a (r + 1) ω) (b (r + 1) ω),
        ∀ y ∈ Icc (a (r + 1) ω') (b (r + 1) ω'), ε r ≤ |x - y| := by
      intro r ω ω' hpre hlt x hx y hy
      set w := pWord ω (kSeq r)
      have hw_eq : pWord ω' (kSeq r) = w := funext fun j ↦ (hfullDigit_congr hpre j.1 j.2).symm
      set d₁ := fullDigit ω (kSeq r)
      set d₂ := fullDigit ω' (kSeq r)
      have hsnoc1 : pWord ω (kSeq r + 1) = Fin.snoc w d₁ :=
        funext fun j ↦ Fin.lastCases (by simp [pWord, d₁]) (fun i ↦ by simp [pWord, w]) j
      have hsnoc2 : pWord ω' (kSeq r + 1) = Fin.snoc w d₂ :=
        funext fun j ↦ Fin.lastCases (by simp [pWord, d₂]) (fun i ↦ by rw [← hw_eq]; simp [pWord]) j
      have hx' : x ∈ closure (M.cylinder (Fin.snoc w d₁)) := by
        rw [← hsnoc1, M.closure_cylinder_eq_Icc (Nat.succ_pos _)]; exact hx
      have hy' : y ∈ closure (M.cylinder (Fin.snoc w d₂)) := by
        rw [← hsnoc2, M.closure_cylinder_eq_Icc (Nat.succ_pos _)]; exact hy
      have hd_gap : (d₁ : ℕ) + 2 ≤ (d₂ : ℕ) := by
        simp only [d₁, d₂, hfullDigit_at ω r, hfullDigit_at ω' r, PNat.mk_coe]; omega
      set w' : Fin (kSeq r + 1) → ℕ+ := Fin.snoc w (d₁ + 1)
      have hprod_le : ∏ j : Fin (kSeq r + 1), ((w' j : ℕ) : ℝ) ≤
          κ ^ (kSeq r + 1) * ∏ j ∈ Finset.range (kSeq r + 1), s j := by
        have hst : ∀ k, s k + t k ≤ κ * s k := fun k ↦ by
          have ht_le : t k < (1 / θ) * s k := by
            rw [one_div, inv_mul_eq_div, lt_div_iff₀' hθ_pos]; exact hθ_lt k
          dsimp only [κ]; linarith
        have hstep : ∀ j : Fin (kSeq r + 1), ((w' j : ℕ) : ℝ) ≤ κ * s j.1 := fun j ↦ by
          refine Fin.lastCases ?_ ?_ j
          · simp only [w', Fin.snoc_last, Fin.val_last]
            have hle_r : (((d₁ + 1 : ℕ+) : ℕ) : ℝ) ≤ ((d₂ : ℕ) : ℝ) := by
              exact_mod_cast (show (d₁ : ℕ) + 1 ≤ (d₂ : ℕ) by omega)
            exact hle_r.trans ((hfullDigit_mem ω' (kSeq r)).2.trans (hst (kSeq r)))
          · intro i; simp only [w', Fin.snoc_castSucc, Fin.val_castSucc, w, pWord]
            exact (hfullDigit_mem ω i.1).2.trans (hst i.1)
        calc
          ∏ j : Fin (kSeq r + 1), ((w' j : ℕ) : ℝ)
            ≤ ∏ j : Fin (kSeq r + 1), (κ * s j.1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hstep j
          _ = κ ^ (kSeq r + 1) * ∏ j ∈ Finset.range (kSeq r + 1), s j := by
              rw [Fin.prod_univ_eq_prod_range (fun j ↦ κ * s j), Finset.prod_mul_distrib,
                Finset.prod_const, Finset.card_range]
      have hP_pos : 0 < ∏ j : Fin (kSeq r + 1), ((w' j : ℕ) : ℝ) :=
        Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w' j).pos
      exact (div_le_div_of_nonneg_left (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans M.hC).le) _)
        (Real.rpow_pos_of_pos hP_pos _)
        (Real.rpow_le_rpow hP_pos.le hprod_le (zero_lt_one.trans M.hγ).le)).trans
        ((M.cylinder_diam_bounds (Nat.succ_pos (kSeq r)) w').1.trans
          (M.cylinder_snoc_separated w hd_gap hx' hy'))
    have hsep : ∀ r ω ω', (∀ q < r, ω q = ω' q) → ω r ≠ ω' r →
        ∀ x ∈ Icc (a (r + 1) ω) (b (r + 1) ω),
        ∀ y ∈ Icc (a (r + 1) ω') (b (r + 1) ω'), ε r ≤ |x - y| := by
      intro r ω ω' hpre hne x hx y hy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsep_aux r ω ω' hpre hlt x hx y hy
      · rw [abs_sub_comm]; exact hsep_aux r ω' ω (fun q hq ↦ (hpre q hq).symm) hgt y hy x hx
    have hmem : ∀ ω x, (∀ r, x ∈ Icc (a r ω) (b r ω)) →
        x ∈ M.codingBox s t ∪ M.boundarySet := fun ω x hx ↦ by
      by_cases hQ : x ∈ M.boundarySet
      · exact Or.inr hQ
      · left
        have hstep : ∀ k : ℕ, (M.toFun^[k]) x ∈ M.interval (fullDigit ω k) := fun k ↦ by
          have hcyl : x ∈ M.cylinder (pWord ω (kSeq k + 1)) := by
            have hcl : x ∈ closure (M.cylinder (pWord ω (kSeq k + 1))) := by
              rw [M.closure_cylinder_eq_Icc (Nat.succ_pos _)]; exact hx (k + 1)
            exact by_contra fun hnot ↦
              hQ (M.closure_cylinder_sdiff_cylinder_subset_boundarySet _ ⟨hcl, hnot⟩)
          exact (mem_cylinder_iff M).mp hcyl ⟨k, Nat.lt_succ_of_le (hkSeq_mono.id_le k)⟩
        refine ⟨(mem_repeller_iff M).mpr fun k ↦ (mem_openUnion_iff M).mpr ⟨_, hstep k⟩, fun k ↦ ?_⟩
        rw [M.coding_eq_of_mem_interval (hstep k)]; exact hfullDigit_mem ω k
    have hdim_eq : dimH (M.codingBox s t ∪ M.boundarySet) = dimH (M.codingBox s t) := by
      rw [dimH_union, M.countable_boundarySet.dimH_zero, max_eq_left zero_le]
    have hM_gt_quarter : ∀ r : ℕ, t (kSeq r) / 4 < (M_tree r : ℝ) := fun r ↦ by
      have h2m_r : (m (kSeq r) : ℝ) ≤ 2 * (M_tree r : ℝ) := by
        exact_mod_cast (show m (kSeq r) ≤ 2 * M_tree r by dsimp only [M_tree]; omega)
      linarith [(boxCount_bounds (hs (kSeq r)) (ht (kSeq r))).2.1]
    have hnum_ge : ∀ r : ℕ,
        A (kSeq r) - (kSeq r : ℝ) * Real.log 4 ≤
          Real.log (∏ q ∈ Finset.range r, (M_tree q : ℝ)) := fun r ↦ by
      rw [Real.log_prod fun q _ ↦ Nat.cast_ne_zero.mpr (by have := hM_ge2 q; omega)]
      let img := (Finset.range r).image kSeq
      have himg_sub : img ⊆ Finset.range (kSeq r) := fun j hj ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (hkSeq_mono (Finset.mem_range.mp hq))
      have hA_split : A (kSeq r) =
          (∑ j ∈ img, Real.log (t j)) + ∑ j ∈ Finset.range (kSeq r) \ img, Real.log (t j) := by
        dsimp only [A]; rw [Finset.sum_sdiff_eq_sub himg_sub, add_sub_cancel]
      have hsum_img : ∑ j ∈ img, Real.log (t j) ≤
          (∑ q ∈ Finset.range r, Real.log (M_tree q : ℝ)) + (img.card : ℝ) * Real.log 4 := by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ hkSeq_mono.injective hab),
          Finset.card_image_of_injective _ hkSeq_mono.injective, Finset.card_range]
        calc
          ∑ q ∈ Finset.range r, Real.log (t (kSeq q))
            ≤ ∑ q ∈ Finset.range r, (Real.log (M_tree q : ℝ) + Real.log 4) :=
              Finset.sum_le_sum fun q _ ↦ by
                have h1 := Real.log_lt_log (by linarith [ht (kSeq q)]) (hM_gt_quarter q)
                rw [Real.log_div (by linarith [ht (kSeq q)]) (by norm_num)] at h1; linarith
          _ = (∑ q ∈ Finset.range r, Real.log (M_tree q : ℝ)) + (r : ℝ) * Real.log 4 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_rest : ∑ j ∈ Finset.range (kSeq r) \ img, Real.log (t j) ≤
          ((Finset.range (kSeq r) \ img).card : ℝ) * Real.log 4 := by
        calc
          ∑ j ∈ Finset.range (kSeq r) \ img, Real.log (t j)
            ≤ ∑ _j ∈ Finset.range (kSeq r) \ img, Real.log 4 := Finset.sum_le_sum fun j hj ↦ by
              have hj_lt := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
              have hj_nrange : j ∉ Set.range kSeq := fun ⟨q, hq⟩ ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr
                  ⟨q, Finset.mem_range.mpr (hkSeq_mono.lt_iff_lt.mp (hq.symm ▸ hj_lt)), hq⟩)
              rw [hkSeq_range] at hj_nrange
              have hfl2 : (⌊t j⌋₊ : ℝ) ≤ 2 := by
                exact_mod_cast (boxCount_bounds (hs j) (ht j)).2.2.2.trans
                  (show m j ≤ 2 by have : ¬ (3 ≤ m j) := hj_nrange; omega)
              exact Real.log_le_log (by linarith [ht j]) (by linarith [Nat.lt_floor_add_one (t j)])
          _ = ((Finset.range (kSeq r) \ img).card : ℝ) * Real.log 4 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_add : ((Finset.range (kSeq r) \ img).card : ℝ) + (img.card : ℝ) =
          (kSeq r : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card himg_sub).trans (Finset.card_range _)
      have hmul4 := congrArg (· * Real.log 4) hcard_add
      linarith
    set K₁ : ℝ := Real.log M.C + M.γ * Real.log κ + Real.log 4
    have hden_le : ∀ r : ℕ,
        -Real.log ((M_tree r : ℝ) * ε r) ≤ B (kSeq r) + ((kSeq r : ℝ) + 1) * K₁ := fun r ↦ by
      have hM_pos : (0 : ℝ) < (M_tree r : ℝ) := Nat.cast_pos.mpr (by have := hM_ge2 r; omega)
      have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
      have hP_pos : 0 < ∏ j ∈ Finset.range (kSeq r + 1), s j :=
        Finset.prod_pos fun j _ ↦ by linarith [hs j]
      have hlog_M : -Real.log (M_tree r : ℝ) ≤ -Real.log (t (kSeq r)) + Real.log 4 := by
        have h1 := Real.log_lt_log (by linarith [ht (kSeq r)]) (hM_gt_quarter r)
        rw [Real.log_div (by linarith [ht (kSeq r)]) (by norm_num)] at h1; linarith
      have hlog_ε : -Real.log (ε r) =
          ((kSeq r : ℝ) + 1) * (Real.log M.C + M.γ * Real.log κ) +
            M.γ * ∑ j ∈ Finset.range (kSeq r + 1), Real.log (s j) := by
        dsimp only [ε]
        rw [Real.log_div (pow_pos (inv_pos.mpr hC_pos) _).ne'
            (Real.rpow_pos_of_pos (mul_pos (pow_pos hκ_pos _) hP_pos) _).ne',
          Real.log_pow, Real.log_inv, Real.log_rpow (mul_pos (pow_pos hκ_pos _) hP_pos),
          Real.log_mul (pow_pos hκ_pos _).ne' hP_pos.ne', Real.log_pow,
          Real.log_prod fun j _ ↦ (by linarith [hs j] : s j ≠ 0)]
        push_cast; ring
      have h1_le : (1 : ℝ) ≤ (kSeq r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (kSeq r)]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [Real.log_mul hM_pos.ne' (hε_pos r).ne', neg_add, hlog_ε]; dsimp only [B, K₁]; nlinarith
    refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    obtain ⟨y, hxy, hy_lt⟩ := exists_between hx
    have hy_ev := eventually_lt_of_lt_liminf hy_lt
    have hy_ne : y ≠ ⊤ := by
      obtain ⟨n, hn⟩ := hy_ev.exists; exact (hn.trans ENNReal.ofReal_lt_top).ne
    have hx_ne : x ≠ ⊤ := (hxy.trans_le (le_of_lt (lt_top_iff_ne_top.mpr hy_ne))).ne
    set s₀ : ℝ := x.toReal; set s₁ : ℝ := y.toReal
    have hs_lt : s₀ < s₁ := (ENNReal.toReal_lt_toReal hx_ne hy_ne).mpr hxy
    have hf_ev : ∀ᶠ n : ℕ in atTop, s₁ < f n := hy_ev.mono fun n hn ↦ by
      rw [← ENNReal.ofReal_toReal hy_ne] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hn))).mp hn
    have hgap_ev : ∀ᶠ r : ℕ in atTop,
        (1 : ℝ) ≤ (∏ q ∈ Finset.range r, (M_tree q : ℝ)) * ((M_tree r : ℝ) * ε r) ^ s₀ := by
      have hB_big : ∀ᶠ n : ℕ in atTop,
          0 < B n ∧ (s₀ * K₁ + Real.log 4) / (s₁ - s₀) ≤ B n / ((n : ℝ) + 1) := by
        filter_upwards [hB_grow.eventually (Ioi_mem_atTop (0 : ℝ)),
          hB_grow.eventually (Ici_mem_atTop ((s₀ * K₁ + Real.log 4) / (s₁ - s₀)))] with n h1 h2
        exact ⟨(div_pos_iff_of_pos_right (by positivity)).mp h1, h2⟩
      filter_upwards [hkSeq_mono.tendsto_atTop.eventually (hf_ev.and hB_big)] with r
        ⟨hfr, hBpos, hBdiv⟩
      set n := kSeq r
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hA_gt : s₁ * B n < A n := (lt_div_iff₀ hBpos).mp hfr
      have hmul_B : s₀ * (((n : ℝ) + 1) * K₁) + ((n : ℝ) + 1) * Real.log 4 ≤ (s₁ - s₀) * B n := by
        have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀' (sub_pos.mpr hs_lt)).mp hBdiv) hpos.le
        have hsimp : ((n : ℝ) + 1) * ((s₁ - s₀) * (B n / ((n : ℝ) + 1))) = (s₁ - s₀) * B n := by
          field_simp [hpos.ne']
        linarith
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hP_pos : 0 < ∏ q ∈ Finset.range r, (M_tree q : ℝ) :=
        Finset.prod_pos fun q _ ↦ Nat.cast_pos.mpr (by have := hM_ge2 q; omega)
      have hMe_pos : 0 < (M_tree r : ℝ) * ε r :=
        mul_pos (Nat.cast_pos.mpr (by have := hM_ge2 r; omega)) (hε_pos r)
      have hlog_nn : 0 ≤ Real.log ((∏ q ∈ Finset.range r, (M_tree q : ℝ)) *
          ((M_tree r : ℝ) * ε r) ^ s₀) := by
        rw [Real.log_mul hP_pos.ne' (Real.rpow_pos_of_pos hMe_pos _).ne', Real.log_rpow hMe_pos]
        have hs₀_nn : 0 ≤ s₀ := ENNReal.toReal_nonneg
        have h1 := mul_le_mul_of_nonneg_left (hden_le r) hs₀_nn
        nlinarith [hnum_ge r]
      rw [← Real.exp_zero, ← Real.exp_log (mul_pos hP_pos (Real.rpow_pos_of_pos hMe_pos _))]
      exact Real.exp_le_exp.mpr hlog_nn
    have hle_dim := MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps
      hM_ge2 hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hmem hgap_ev
    rwa [ENNReal.ofReal_toReal hx_ne, hdim_eq] at hle_dim

private lemma dimH_codingBox_le {s t : ℕ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ s k) (ht : ∀ k : ℕ, 2 ≤ t k)
    (hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ)) atTop atTop)
    (hratio : 0 < liminf (fun n : ℕ ↦ ((s n / t n : ℝ) : EReal)) atTop) :
    dimH (M.codingBox s t) ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal
        ((∑ k ∈ Finset.range n, Real.log (t k)) /
          (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)))) atTop := by
  obtain ⟨θ, hθ_pos, hθ_lt⟩ := exists_pos_ratio_bound hs ht hratio
  set A : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, Real.log (t k)
  set B : ℕ → ℝ := fun n ↦ M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)
  set f : ℕ → ℝ := fun n ↦ A n / B n
  have hB_grow := tendsto_denom_div_succ_atTop M.hγ hs ht hgrow hθ_pos hθ_lt
  set lo : ℕ → ℕ+ := fun k ↦ ⟨⌊s k⌋₊ + 1, Nat.succ_pos _⟩
  set hi : ℕ → ℕ+ := fun k ↦ ⟨⌊s k + t k⌋₊, Nat.floor_pos.mpr (by linarith [hs k, ht k])⟩
  set m : ℕ → ℕ := fun k ↦ ⌊s k + t k⌋₊ - ⌊s k⌋₊
  let boxDigit : (k : ℕ) → Fin (m k) → ℕ+ := fun k i ↦ ⟨⌊s k⌋₊ + 1 + i.1, by omega⟩
  have hboxDigit_gt : ∀ k (i : Fin (m k)), s k < ((boxDigit k i : ℕ) : ℝ) := fun k i ↦ by
    change s k < ((⌊s k⌋₊ + 1 + i.1 : ℕ) : ℝ); push_cast; linarith [Nat.lt_floor_add_one (s k)]
  have hboxDigit_surj : ∀ k (d : ℕ+), s k < ((d : ℕ) : ℝ) → ((d : ℕ) : ℝ) ≤ s k + t k →
      ∃ i : Fin (m k), boxDigit k i = d := fun k d hlo hhi ↦ by
    have h1 : ⌊s k⌋₊ + 1 ≤ (d : ℕ) :=
      Nat.succ_le_of_lt ((Nat.floor_lt (by linarith [hs k])).mpr hlo)
    have h2 : (d : ℕ) ≤ ⌊s k + t k⌋₊ := (Nat.le_floor_iff (by linarith [hs k, ht k])).mpr hhi
    exact ⟨⟨(d : ℕ) - (⌊s k⌋₊ + 1), by dsimp only [m]; omega⟩,
      PNat.eq (by change ⌊s k⌋₊ + 1 + ((d : ℕ) - (⌊s k⌋₊ + 1)) = (d : ℕ); omega)⟩
  let N : ℕ → ℕ := fun n ↦ ∏ k ∈ Finset.range n, m k
  have hcard : ∀ n : ℕ, Fintype.card (∀ j : Fin n, Fin (m j.1)) = N n := fun n ↦ by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]; exact Fin.prod_univ_eq_prod_range m n
  let e : ∀ n : ℕ, Fin (N n) ≃ (∀ j : Fin n, Fin (m j.1)) :=
    fun n ↦ (Fintype.equivFinOfCardEq (hcard n)).symm
  let U : ∀ n : ℕ, Fin (N n) → Set ℝ := fun n idx ↦
    ⋃ d ∈ Finset.Icc (lo n) (hi n),
      closure (M.cylinder (Fin.snoc (fun j ↦ boxDigit j.1 (e n idx j)) d))
  let δ : ℕ → ℝ := fun n ↦ 2 * M.C ^ (n + 1) * t n / (∏ k ∈ Finset.range (n + 1), s k) ^ M.γ
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos
    (mul_pos (mul_pos zero_lt_two (pow_pos hC_pos _)) (by linarith [ht n]))
    (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ by linarith [hs k]) _)
  have hneg_log_δ : ∀ n : ℕ,
      -Real.log (δ n) = B n - ((n : ℝ) + 1) * Real.log M.C - Real.log 2 := fun n ↦ by
    have hP : 0 < ∏ k ∈ Finset.range (n + 1), s k := Finset.prod_pos fun k _ ↦ by linarith [hs k]
    dsimp only [δ, B]
    rw [Real.log_div (mul_pos (mul_pos zero_lt_two (pow_pos hC_pos _)) (by linarith [ht n])).ne'
        (Real.rpow_pos_of_pos hP _).ne',
      Real.log_mul (mul_pos zero_lt_two (pow_pos hC_pos _)).ne' (by linarith [ht n]),
      Real.log_mul two_ne_zero (pow_pos hC_pos _).ne', Real.log_pow, Real.log_rpow hP,
      Real.log_prod fun k _ ↦ (by linarith [hs k] : s k ≠ 0)]
    push_cast; ring
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hdiv_tend : Tendsto (fun n : ℕ ↦
        B n / ((n : ℝ) + 1) - Real.log M.C - Real.log 2) atTop atTop :=
      (hB_grow.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hneg_tend : Tendsto (fun n : ℕ ↦ -Real.log (δ n)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hdiv_tend
      filter_upwards [hdiv_tend.eventually (Ici_mem_atTop (0 : ℝ))] with n hn
      rw [hneg_log_δ n]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul := le_mul_of_one_le_left hn h1_le
      have hsimp : ((n : ℝ) + 1) * (B n / ((n : ℝ) + 1) - Real.log M.C - Real.log 2) =
          B n - ((n : ℝ) + 1) * Real.log M.C - ((n : ℝ) + 1) * Real.log 2 := by
        field_simp [hpos.ne']
      nlinarith
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_iff.mp hneg_tend)).congr
      fun n ↦ Real.exp_log (hδ_pos n)
  have hcov : ∀ n : ℕ, M.codingBox s t ⊆ ⋃ idx : Fin (N n), U n idx := fun n x hx ↦ by
    have hch : ∀ j : Fin n, ∃ i : Fin (m j.1), boxDigit j.1 i = M.coding x j.1 := fun j ↦
      hboxDigit_surj j.1 (M.coding x j.1) (hx.2 j.1).1 (hx.2 j.1).2
    let p : ∀ j : Fin n, Fin (m j.1) := fun j ↦ (hch j).choose
    refine mem_iUnion.mpr ⟨(e n).symm p, mem_iUnion₂.mpr ⟨M.coding x n, Finset.mem_Icc.mpr ⟨
      Nat.succ_le_of_lt ((Nat.floor_lt (by linarith [hs n])).mpr (hx.2 n).1),
      (Nat.le_floor_iff (by linarith [hs n, ht n])).mpr (hx.2 n).2⟩, subset_closure ?_⟩⟩
    have hword : Fin.snoc (fun j : Fin n ↦ boxDigit j.1 (e n ((e n).symm p) j)) (M.coding x n) =
        fun j : Fin (n + 1) ↦ M.coding x j.1 :=
      funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [p, (hch i).choose_spec]) j
    rw [hword]; exact M.mem_cylinder_coding hx.1 (n + 1)
  have hdiam : ∀ n idx, Metric.ediam (U n idx) ≤ ENNReal.ofReal (δ n) := fun n idx ↦ by
    set w : Fin n → ℕ+ := fun j ↦ boxDigit j.1 (e n idx j)
    have hcard_Icc : (Finset.Icc (lo n) (hi n)).card = m n :=
      (PNat.card_Icc (lo n) (hi n)).trans (by
        change ⌊s n + t n⌋₊ + 1 - (⌊s n⌋₊ + 1) = m n; dsimp only [m]; omega)
    have hP_pos : 0 < ∏ k ∈ Finset.range (n + 1), s k :=
      Finset.prod_pos fun k _ ↦ by linarith [hs k]
    have hterm : ∀ d ∈ Finset.Icc (lo n) (hi n),
        Metric.diam (M.cylinder (Fin.snoc w d)) ≤
          M.C ^ (n + 1) / (∏ k ∈ Finset.range (n + 1), s k) ^ M.γ := fun d hd ↦ by
      set wd : Fin (n + 1) → ℕ+ := Fin.snoc w d
      have hd_gt : s n < ((d : ℕ) : ℝ) := by
        have h1 : (⌊s n⌋₊ : ℝ) + 1 ≤ ((d : ℕ) : ℝ) := by
          exact_mod_cast (show ⌊s n⌋₊ + 1 ≤ (d : ℕ) from (Finset.mem_Icc.mp hd).1)
        linarith [Nat.lt_floor_add_one (s n)]
      have hprod_ge : ∏ k ∈ Finset.range (n + 1), s k ≤
          ∏ j : Fin (n + 1), ((wd j : ℕ) : ℝ) := by
        rw [← Fin.prod_univ_eq_prod_range s (n + 1)]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hs j.1]) fun j _ ↦
          Fin.lastCases (by simp only [wd, Fin.snoc_last, Fin.val_last]; exact hd_gt.le)
            (fun i ↦ by simp only [wd, Fin.snoc_castSucc, Fin.val_castSucc, w]
                        exact (hboxDigit_gt i.1 (e n idx i)).le) j
      exact (M.cylinder_diam_bounds (Nat.succ_pos n) wd).2.trans
        (div_le_div_of_nonneg_left (pow_nonneg hC_pos.le _) (Real.rpow_pos_of_pos hP_pos _)
          (Real.rpow_le_rpow hP_pos.le hprod_ge (zero_lt_one.trans M.hγ).le))
    calc
      Metric.ediam (U n idx)
        ≤ ∑ d ∈ Finset.Icc (lo n) (hi n),
            ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w d))) :=
          M.ediam_biUnion_closure_cylinder_snoc_le w (lo n) (hi n)
      _ = ENNReal.ofReal (∑ d ∈ Finset.Icc (lo n) (hi n),
            Metric.diam (M.cylinder (Fin.snoc w d))) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Metric.diam_nonneg).symm
      _ ≤ ENNReal.ofReal (δ n) := ENNReal.ofReal_le_ofReal (by
          calc
            ∑ d ∈ Finset.Icc (lo n) (hi n), Metric.diam (M.cylinder (Fin.snoc w d))
              ≤ (m n : ℝ) * (M.C ^ (n + 1) / (∏ k ∈ Finset.range (n + 1), s k) ^ M.γ) := by
                simpa only [Finset.sum_const, hcard_Icc, nsmul_eq_mul] using
                  Finset.sum_le_sum hterm
            _ ≤ (2 * t n) * (M.C ^ (n + 1) / (∏ k ∈ Finset.range (n + 1), s k) ^ M.γ) :=
                mul_le_mul_of_nonneg_right (boxCount_bounds (hs n) (ht n)).2.2.1.le
                  (div_nonneg (pow_nonneg hC_pos.le _) (Real.rpow_nonneg hP_pos.le _))
            _ = δ n := by dsimp only [δ]; ring)
  refine (dimH_le_liminf_of_fin_cover hδ_pos hδ_tend hcov hdiam).trans ?_
  have hlogN_le : ∀ n : ℕ, Real.log (N n : ℝ) ≤ A n + (n : ℝ) * Real.log 2 := fun n ↦ by
    have hprod_le : (N n : ℝ) ≤ 2 ^ n * ∏ k ∈ Finset.range n, t k := by
      calc
        (N n : ℝ) = ∏ k ∈ Finset.range n, (m k : ℝ) := by dsimp only [N]; rw [Nat.cast_prod]
        _ ≤ ∏ k ∈ Finset.range n, (2 * t k) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦
              (boxCount_bounds (hs k) (ht k)).2.2.1.le
        _ = 2 ^ n * ∏ k ∈ Finset.range n, t k := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hN_pos : (0 : ℝ) < (N n : ℝ) := by
      dsimp only [N]; rw [Nat.cast_prod]
      exact Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr
        (lt_of_lt_of_le (by norm_num) (boxCount_bounds (hs k) (ht k)).1)
    calc
      Real.log (N n : ℝ) ≤ Real.log (2 ^ n * ∏ k ∈ Finset.range n, t k) :=
        Real.log_le_log hN_pos hprod_le
      _ = A n + (n : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (Finset.prod_pos fun k _ ↦ by linarith [ht k]).ne',
          Real.log_pow, Real.log_prod fun k _ ↦ (by linarith [ht k] : t k ≠ 0)]; ring
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx_ne
  · exact le_top
  · obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hx
    have hy_ne : y ≠ ⊤ := (hy_lt.trans_le (le_of_lt (lt_top_iff_ne_top.mpr hx_ne))).ne
    set s₁ : ℝ := y.toReal; set s₂ : ℝ := x.toReal
    have hs₁_pos : 0 < s₁ := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hy_gt)) hy_ne
    have hs_lt : s₁ < s₂ := (ENNReal.toReal_lt_toReal hy_ne hx_ne).mpr hy_lt
    have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs_lt
    have hfreq_f : ∃ᶠ n : ℕ in atTop, f n < s₁ :=
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hy_gt).mono fun n hn ↦ by
        rw [← ENNReal.ofReal_toReal hy_ne] at hn; exact (ENNReal.ofReal_lt_ofReal_iff hs₁_pos).mp hn
    set K₂ : ℝ := Real.log 2 + s₂ * (Real.log M.C + Real.log 2)
    have hev_B : ∀ᶠ n : ℕ in atTop,
        0 < B n ∧ 0 < -Real.log (δ n) ∧ K₂ / (s₂ - s₁) ≤ B n / ((n : ℝ) + 1) := by
      filter_upwards [hB_grow.eventually
        (Ici_mem_atTop (max 1 (max (Real.log M.C + Real.log 2 + 1) (K₂ / (s₂ - s₁)))))] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 ≤ B n / ((n : ℝ) + 1) := (le_max_left _ _).trans hn
      have h2 : Real.log M.C + Real.log 2 + 1 ≤ B n / ((n : ℝ) + 1) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have h3 : K₂ / (s₂ - s₁) ≤ B n / ((n : ℝ) + 1) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hneg_pos : 0 < -Real.log (δ n) := by
        rw [hneg_log_δ n]
        have hmul := (le_div_iff₀ hpos).mp h2
        have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      exact ⟨(div_pos_iff_of_pos_right hpos).mp (lt_of_lt_of_le zero_lt_one h1), hneg_pos, h3⟩
    refine liminf_le_of_frequently_le ((hfreq_f.and_eventually hev_B).mono fun n
      ⟨hfn, hBpos, hneg_pos, hBdiv⟩ ↦ ?_) (by isBoundedDefault)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hA_lt : A n < s₁ * B n := (div_lt_iff₀ hBpos).mp hfn
    have hmul_B : ((n : ℝ) + 1) * K₂ ≤ (s₂ - s₁) * B n := by
      have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀' (sub_pos.mpr hs_lt)).mp hBdiv) hpos.le
      have hsimp : ((n : ℝ) + 1) * ((s₂ - s₁) * (B n / ((n : ℝ) + 1))) = (s₂ - s₁) * B n := by
        field_simp [hpos.ne']
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hratio_le : Real.log (N n : ℝ) / (-Real.log (δ n)) ≤ s₂ := by
      rw [div_le_iff₀ hneg_pos, hneg_log_δ n]
      have hN := hlogN_le n
      have hs2_log2 : s₂ * Real.log 2 ≤ ((n : ℝ) + 1) * (s₂ * Real.log 2) :=
        le_mul_of_one_le_left (mul_nonneg hs₂_pos.le hlog2_nn) h1_le
      dsimp only [K₂] at hmul_B
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hratio_le).trans_eq (ENNReal.ofReal_toReal hx_ne)

/-- Proposition 2.3: Hausdorff dimension of the coding box
`M.codingBox s t` under `s_k, t_k ≥ 2`, `(1/n) ∑_{k<n} log s_k → ∞`, and
`liminf (s_n / t_n) > 0`. -/
theorem dimH_codingBox {s t : ℕ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ s k) (ht : ∀ k : ℕ, 2 ≤ t k)
    (hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ)) atTop atTop)
    (hratio : 0 < liminf (fun n : ℕ ↦ ((s n / t n : ℝ) : EReal)) atTop) :
    dimH (M.codingBox s t) =
      liminf (fun n : ℕ ↦ ENNReal.ofReal
        ((∑ k ∈ Finset.range n, Real.log (t k)) /
          (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n)))) atTop :=
  le_antisymm (M.dimH_codingBox_le hs ht hgrow hratio) (M.dimH_codingBox_ge hs ht hgrow hratio)

/-- Real-valued `liminf` form of Proposition 2.3: since the coding
box dimension ratio is eventually nonnegative and bounded above, `liminf (ofReal ∘ f)` coincides
with `ofReal (liminf f)`. -/
theorem dimH_codingBox_eq_ofReal_liminf {s t : ℕ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ s k) (ht : ∀ k : ℕ, 2 ≤ t k)
    (hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ)) atTop atTop)
    (hratio : 0 < liminf (fun n : ℕ ↦ ((s n / t n : ℝ) : EReal)) atTop) :
    dimH (M.codingBox s t) =
      ENNReal.ofReal (liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, Real.log (t k)) /
          (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (t n))) atTop) := by
  rw [M.dimH_codingBox hs ht hgrow hratio]
  obtain ⟨θ, hθ_pos, hθ_lt⟩ := exists_pos_ratio_bound hs ht hratio
  set cθ : ℝ := max (-Real.log θ) 0
  have hcθ_nn : 0 ≤ cθ := le_max_right _ _
  have hlog_t_le : ∀ k : ℕ, Real.log (t k) ≤ Real.log (s k) + cθ := fun k ↦ by
    have h1 := Real.log_lt_log (mul_pos hθ_pos (by linarith [ht k])) (hθ_lt k)
    rw [Real.log_mul hθ_pos.ne' (by linarith [ht k])] at h1; linarith [le_max_left (-Real.log θ) 0]
  have hS_grow : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), Real.log (s k)) / ((n : ℝ) + 1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hgrow.comp (tendsto_add_atTop_nat 1)
  have hB_grow := tendsto_denom_div_succ_atTop M.hγ hs ht hgrow hθ_pos hθ_lt
  refine liminf_ofReal_eq_ofReal_liminf ?_ ⟨4 / (M.γ - 1), ?_⟩
  · filter_upwards [hB_grow.eventually (Ioi_mem_atTop (0 : ℝ))] with n hn
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by linarith [ht k]))
      ((div_pos_iff_of_pos_right (by positivity)).mp hn).le
  · filter_upwards [hS_grow.eventually (Ici_mem_atTop (max cθ (2 * cθ / (M.γ - 1) + 1)))] with n hn
    set S := ∑ k ∈ Finset.range (n + 1), Real.log (s k)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hS_ge1 : ((n : ℝ) + 1) * cθ ≤ S := by
      linarith [(le_div_iff₀ hpos).mp ((le_max_left _ _).trans hn)]
    have hS_ge2 : 2 * cθ / (M.γ - 1) + 1 ≤ S / ((n : ℝ) + 1) := (le_max_right _ _).trans hn
    have hγ1 : 0 < M.γ - 1 := sub_pos.mpr M.hγ
    have hS_pos : 0 < S := (div_pos_iff_of_pos_right hpos).mp
      (lt_of_lt_of_le (by have : 0 ≤ 2 * cθ / (M.γ - 1) := by positivity
                          linarith) hS_ge2)
    have hA_le : ∑ k ∈ Finset.range n, Real.log (t k) ≤ 2 * S := by
      have h1 : ∑ k ∈ Finset.range n, Real.log (t k) ≤
          (∑ k ∈ Finset.range n, Real.log (s k)) + (n : ℝ) * cθ := by
        simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hlog_t_le k
      have h2 : ∑ k ∈ Finset.range n, Real.log (s k) ≤ S := by
        dsimp only [S]; rw [Finset.sum_range_succ]
        linarith [Real.log_nonneg (by linarith [hs n] : (1 : ℝ) ≤ s n)]
      nlinarith
    have hB_ge : ((M.γ - 1) / 2) * S ≤ M.γ * S - Real.log (t n) := by
      have hlog_sn : Real.log (s n) ≤ S := by
        dsimp only [S]; rw [Finset.sum_range_succ]
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) ↦
          Real.log_nonneg (by linarith [hs k] : (1 : ℝ) ≤ s k)]
      have hc_le : cθ ≤ ((M.γ - 1) / 2) * S := by
        have h1 : 2 * cθ / (M.γ - 1) ≤ S := by
          have := (le_div_iff₀ hpos).mp hS_ge2
          have hnn : 0 ≤ 2 * cθ / (M.γ - 1) := by positivity
          nlinarith
        linarith [(div_le_iff₀ hγ1).mp h1]
      linarith [hlog_t_le n]
    have hB_pos : 0 < M.γ * S - Real.log (t n) :=
      lt_of_lt_of_le (mul_pos (half_pos hγ1) hS_pos) hB_ge
    rw [div_le_iff₀ hB_pos]
    have hmul : (4 / (M.γ - 1)) * (((M.γ - 1) / 2) * S) = 2 * S := by
      field_simp [hγ1.ne']; ring
    exact hA_le.trans (hmul.symm.trans_le (mul_le_mul_of_nonneg_left hB_ge (by positivity)))

/-! ### Section 4: Corollary 2.6, `dimH_lambdaInfty`, and Proposition 1.6 -/

private lemma sum_range_add_one_real (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Corollary 2.6: the exponential coding box `E({e^n}, {e^n})` has Hausdorff dimension `1 / γ`.
-/
theorem dimH_codingBox_exp :
    dimH (M.codingBox (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))
      (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))) = ENNReal.ofReal (1 / M.γ) := by
  have hexp_ge2 : ∀ k : ℕ, 2 ≤ Real.exp ((k + 1 : ℕ)) := fun k ↦
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.succ_pos k))
  have hlog_exp : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, Real.log (Real.exp ((k + 1 : ℕ))) =
        (n : ℝ) * ((n : ℝ) + 1) / 2 := fun n ↦ by
    simp only [Real.log_exp]; exact sum_range_add_one_real n
  have hgrow : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, Real.log (Real.exp ((k + 1 : ℕ)))) / (n : ℝ)) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) + 1) / 2 =
          (∑ k ∈ Finset.range n, Real.log (Real.exp ((k + 1 : ℕ)))) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hlog_exp n]; field_simp [hn_ne]
    refine Filter.Tendsto.congr' hev ?_
    simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (by norm_num : (0 : ℝ) < 2⁻¹)
  have hratio : 0 < liminf (fun n : ℕ ↦
      ((Real.exp ((n + 1 : ℕ)) / Real.exp ((n + 1 : ℕ)) : ℝ) : EReal)) atTop := by
    have h1 : (fun n : ℕ ↦ ((Real.exp ((n + 1 : ℕ)) / Real.exp ((n + 1 : ℕ)) : ℝ) : EReal)) =
        fun _ ↦ (1 : EReal) := funext fun n ↦ by rw [div_self (Real.exp_pos _).ne']; rfl
    rw [h1, liminf_const]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  rw [M.dimH_codingBox hexp_ge2 hexp_ge2 hgrow hratio]
  have hreal_tend : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, Real.log (Real.exp ((k + 1 : ℕ)))) /
        (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (Real.exp ((k + 1 : ℕ))) -
          Real.log (Real.exp ((n + 1 : ℕ))))) atTop (𝓝 (1 / M.γ)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        1 / (M.γ + (2 * M.γ - 2) / (n : ℝ)) =
          (∑ k ∈ Finset.range n, Real.log (Real.exp ((k + 1 : ℕ)))) /
            (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (Real.exp ((k + 1 : ℕ))) -
              Real.log (Real.exp ((n + 1 : ℕ)))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hlog_exp n, hlog_exp (n + 1), Real.log_exp]; push_cast
      have hden_ne : M.γ * (n : ℝ) + (2 * M.γ - 2) ≠ 0 := by nlinarith [M.hγ]
      field_simp [hn_pos.ne', hn1_ne, hden_ne]; ring
    refine Filter.Tendsto.congr' hev ?_
    have hden : Tendsto (fun n : ℕ ↦ M.γ + (2 * M.γ - 2) / (n : ℝ)) atTop (𝓝 (M.γ + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).const_add M.γ
    rw [add_zero] at hden
    exact tendsto_const_nhds.div hden (zero_lt_one.trans M.hγ).ne'
  exact ((ENNReal.continuous_ofReal.tendsto (1 / M.γ)).comp hreal_tend).liminf_eq

/-- Every point of the exponential coding box `E({e^n}, {e^n})` has
`(1 / n) ∑_{k < n} log a_{k+1}(x) → ∞`. -/
lemma tendsto_logCodingSum_div_atTop_of_mem_codingBox_exp {x : ℝ}
    (hx : x ∈ M.codingBox (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))
      (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))) :
    Tendsto (fun n : ℕ ↦ M.logCodingSum x n / (n : ℝ)) atTop atTop := by
  have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (by norm_num : (0 : ℝ) < 2⁻¹)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ M.logCodingSum x n := by
    rw [← sum_range_add_one_real n]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := Real.log_lt_log (Real.exp_pos _) (hx.2 k).1
    rw [Real.log_exp] at h1; exact h1.le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]; linarith

/-- Inclusion `E({e^n}, {e^n}) ⊆ Λ_∞`. -/
lemma codingBox_exp_subset_lambdaInfty :
    M.codingBox (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))
      (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ))) ⊆ M.lambdaInfty := fun _ hx ↦
  ⟨hx.1, (EReal.tendsto_coe_atTop.comp
    (M.tendsto_logCodingSum_div_atTop_of_mem_codingBox_exp hx)).limsup_eq⟩

/-- Proposition 2.7: the fast-coding set `Λ_∞` has Hausdorff
dimension `1 / γ`. -/
theorem dimH_lambdaInfty : dimH M.lambdaInfty = ENNReal.ofReal (1 / M.γ) := by
  refine le_antisymm ?_ ((M.dimH_codingBox_exp).symm.trans_le
    (dimH_mono M.codingBox_exp_subset_lambdaInfty))
  have hupper : ∀ ε : ℝ, 0 < ε → dimH M.lambdaInfty ≤ ENNReal.ofReal ((1 + 2 * ε) / M.γ) := by
    intro ε hε
    have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    set s : ℝ := (1 + 2 * ε) / M.γ
    have hs_pos : 0 < s := div_pos (by linarith) hγ_pos
    have hp : 1 < 1 + ε := by linarith
    set Jε : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(1 + ε))
    have hJε_pos : 0 < Jε := tsum_pnat_rpow_inv_pos hp
    set K₀ : ℝ := max ((2 * M.C ^ s * Jε) ^ ε⁻¹) ((2 * M.C) ^ M.γ⁻¹)
    set K : ℝ := max 2 K₀ + 1
    have hK_pos : 0 < K := by linarith [le_max_left 2 K₀]
    have hKε : 2 * M.C ^ s * Jε ≤ K ^ ε := by
      have h1 : (2 * M.C ^ s * Jε) ^ ε⁻¹ ≤ K := by
        linarith [(le_max_left _ ((2 * M.C) ^ M.γ⁻¹)).trans (le_max_right 2 K₀)]
      have hnn : 0 ≤ 2 * M.C ^ s * Jε := by positivity
      simpa only [Real.rpow_inv_rpow hnn hε.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hε.le
    have hKγ : 2 * M.C ≤ K ^ M.γ := by
      have h1 : (2 * M.C) ^ M.γ⁻¹ ≤ K := by
        linarith [(le_max_right ((2 * M.C ^ s * Jε) ^ ε⁻¹) _).trans (le_max_right 2 K₀)]
      have hnn : 0 ≤ 2 * M.C := by positivity
      simpa only [Real.rpow_inv_rpow hnn hγ_pos.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hγ_pos.le
    let ι : ℕ → Type := fun N ↦ Σ m : ℕ, Fin (N + m + 1) → ℕ+
    let t : ∀ N : ℕ, ι N → Set ℝ := fun N p ↦
      if K ^ (N + p.1 + 1) ≤ ∏ j : Fin (N + p.1 + 1), ((p.2 j : ℕ) : ℝ) then M.cylinder p.2 else ∅
    let r : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
    have hdiam_le : ∀ N : ℕ, ∀ p : ι N, Metric.ediam (t N p) ≤ r N := fun N ⟨m, w⟩ ↦ by
      dsimp only [t, r]; split_ifs with hcond
      · rw [M.ediam_cylinder_eq (Nat.succ_pos _)]; refine ENNReal.ofReal_le_ofReal ?_
        have hCK : M.C / K ^ M.γ ≤ 1 / 2 :=
          (div_le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _) zero_lt_two).mpr (by linarith)
        calc
          Metric.diam (M.cylinder w)
            ≤ M.C ^ (N + m + 1) / (∏ j : Fin (N + m + 1), ((w j : ℕ) : ℝ)) ^ M.γ :=
              (M.cylinder_diam_bounds (Nat.succ_pos _) w).2
          _ ≤ M.C ^ (N + m + 1) / (K ^ (N + m + 1)) ^ M.γ :=
              div_le_div_of_nonneg_left (pow_nonneg hC_pos.le _)
                (Real.rpow_pos_of_pos (pow_pos hK_pos _) _)
                (Real.rpow_le_rpow (pow_pos hK_pos _).le hcond hγ_pos.le)
          _ = (M.C / K ^ M.γ) ^ (N + m + 1) := by
              rw [div_pow, ← Real.rpow_natCast K, ← Real.rpow_mul hK_pos.le,
                mul_comm ((N + m + 1 : ℕ) : ℝ), Real.rpow_mul hK_pos.le, Real.rpow_natCast]
          _ ≤ (1 / 2 : ℝ) ^ (N + 1) :=
              (pow_le_pow_left₀ (by positivity) hCK _).trans
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      · simp
    have hcov : ∀ N : ℕ, M.lambdaInfty ⊆ ⋃ p : ι N, t N p := fun N x hx ↦ by
      have hlt_top : ((Real.log K : ℝ) : EReal) <
          limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop := by
        rw [hx.2]; exact EReal.coe_lt_top _
      have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_top
      obtain ⟨n, hn_gt, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (N + 1))).exists
      have hlog_lt : Real.log (K ^ n) < Real.log (M.codingProd x n : ℝ) := by
        rw [Real.log_pow, ← M.logCodingSum_eq_log_codingProd x n]
        exact (lt_div_iff₀' (Nat.cast_pos.mpr (by omega))).mp (EReal.coe_lt_coe_iff.mp hn_gt)
      have hK_le : K ^ n ≤ (M.codingProd x n : ℝ) := by
        rw [← Real.exp_log (pow_pos hK_pos n),
          ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
        exact (Real.exp_lt_exp.mpr hlog_lt).le
      set m := n - (N + 1)
      have hnm : N + m + 1 = n := by omega
      let w : Fin (N + m + 1) → ℕ+ := fun j ↦ M.coding x j.1
      have hw_prod : (∏ j : Fin (N + m + 1), ((w j : ℕ) : ℝ)) = (M.codingProd x n : ℝ) := by
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ ((M.coding x j : ℕ) : ℝ)), hnm]
        exact (Nat.cast_prod (fun j ↦ (M.coding x j : ℕ)) (Finset.range n)).symm
      refine mem_iUnion.mpr ⟨⟨m, w⟩, ?_⟩
      have hcond' : K ^ (N + m + 1) ≤ ∏ j : Fin (N + m + 1), ((w j : ℕ) : ℝ) := by
        rw [hw_prod, hnm]; exact hK_le
      dsimp only [t]; simp only [hcond', ↓reduceIte]
      exact M.mem_cylinder_coding hx.1 (N + m + 1)
    have hmeas_le := Measure.hausdorffMeasure_le_liminf_tsum s M.lambdaInfty r hr_tend t
      (Eventually.of_forall hdiam_le) (Eventually.of_forall hcov)
    have hsum_le_two : ∀ N : ℕ, ∑' p : ι N, Metric.ediam (t N p) ^ s ≤ (2 : ℝ≥0∞) := fun N ↦ by
      rw [tsum_sigma']
      have hterm_m : ∀ m : ℕ,
          ∑' w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m ↦ by
        have hterm_w : ∀ w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s ≤
            ENNReal.ofReal ((M.C ^ s / K ^ ε) ^ (N + m + 1)) *
              ENNReal.ofReal ((∏ j : Fin (N + m + 1), ((w j : ℕ) : ℝ)) ^ (-(1 + ε))) := fun w ↦ by
          dsimp only [t]; split_ifs with hcond
          · rw [M.ediam_cylinder_eq (Nat.succ_pos _),
              ENNReal.ofReal_rpow_of_pos (M.diam_cylinder_pos (Nat.succ_pos _) w),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            set P := ∏ j : Fin (N + m + 1), ((w j : ℕ) : ℝ)
            have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos
            have hKε_le : (K ^ ε) ^ (N + m + 1) ≤ P ^ ε := by
              rw [← Real.rpow_natCast (K ^ ε), ← Real.rpow_mul hK_pos.le, mul_comm ε,
                Real.rpow_mul hK_pos.le, Real.rpow_natCast]
              exact Real.rpow_le_rpow (pow_pos hK_pos _).le hcond hε.le
            calc
              Metric.diam (M.cylinder w) ^ s
                ≤ (M.C ^ (N + m + 1) / P ^ M.γ) ^ s := Real.rpow_le_rpow Metric.diam_nonneg
                    (M.cylinder_diam_bounds (Nat.succ_pos _) w).2 hs_pos.le
              _ = (M.C ^ s) ^ (N + m + 1) / (P ^ ε * P ^ (1 + ε)) := by
                  rw [Real.div_rpow (pow_nonneg hC_pos.le _) (Real.rpow_nonneg hP_pos.le _),
                    ← Real.rpow_natCast M.C, ← Real.rpow_mul hC_pos.le,
                    mul_comm ((N + m + 1 : ℕ) : ℝ), Real.rpow_mul hC_pos.le, Real.rpow_natCast,
                    ← Real.rpow_mul hP_pos.le,
                    show M.γ * s = ε + (1 + ε) by dsimp only [s]; field_simp [hγ_pos.ne']; ring,
                    Real.rpow_add hP_pos]
              _ ≤ (M.C ^ s) ^ (N + m + 1) / ((K ^ ε) ^ (N + m + 1) * P ^ (1 + ε)) :=
                  div_le_div_of_nonneg_left (by positivity)
                    (mul_pos (pow_pos (Real.rpow_pos_of_pos hK_pos _) _)
                      (Real.rpow_pos_of_pos hP_pos _))
                    (mul_le_mul_of_nonneg_right hKε_le (Real.rpow_nonneg hP_pos.le _))
              _ = (M.C ^ s / K ^ ε) ^ (N + m + 1) * P ^ (-(1 + ε)) := by
                  rw [Real.rpow_neg hP_pos.le, div_pow, div_mul_eq_div_div, div_eq_mul_inv]
          · simp [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs_pos]
        calc
          ∑' w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s
            ≤ ENNReal.ofReal ((M.C ^ s / K ^ ε) ^ (N + m + 1)) *
                (ENNReal.ofReal Jε) ^ (N + m + 1) := by
              simpa only [ENNReal.tsum_mul_left, tsum_fin_pnat_prod_rpow_ennreal_eq,
                tsum_pnat_rpow_inv_ennreal hp] using tsum_le_tsum hterm_w
          _ = ENNReal.ofReal ((M.C ^ s * Jε / K ^ ε) ^ (N + m + 1)) := by
              rw [← ENNReal.ofReal_pow hJε_pos.le, ← ENNReal.ofReal_mul (by positivity),
                ← mul_pow, div_mul_eq_mul_div]
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal (by
              have hle : M.C ^ s * Jε / K ^ ε ≤ 1 / 2 :=
                (div_le_div_iff₀ (Real.rpow_pos_of_pos hK_pos _) zero_lt_two).mpr (by linarith)
              exact (pow_le_pow_left₀ (by positivity) hle _).trans
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
      calc
        ∑' m : ℕ, ∑' w : Fin (N + m + 1) → ℕ+, Metric.ediam (t N ⟨m, w⟩) ^ s
          ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := tsum_le_tsum hterm_m
        _ = (2 : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two,
              tsum_geometric_two]; norm_num
    have hne_top : μH[s] M.lambdaInfty ≠ ∞ := by
      have hlim_le : liminf (fun N : ℕ ↦ ∑' p : ι N, Metric.ediam (t N p) ^ s) atTop ≤ 2 :=
        liminf_le_of_frequently_le (Eventually.of_forall hsum_le_two).frequently
          (by isBoundedDefault)
      exact ((hmeas_le.trans hlim_le).trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
    let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
    have hdim_le : dimH M.lambdaInfty ≤ (s_nn : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hne_top
    rwa [← ENNReal.ofReal_coe_nnreal] at hdim_le
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx_ne
  · exact le_top
  · have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
    have hx_gt : 1 / M.γ < x.toReal := by
      have hx_pos := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hx)) hx_ne
      rw [← ENNReal.ofReal_toReal hx_ne] at hx; exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mp hx
    have hε_pos : 0 < (x.toReal * M.γ - 1) / 2 := by
      linarith [(div_lt_iff₀ hγ_pos).mp hx_gt]
    have hle := hupper ((x.toReal * M.γ - 1) / 2) hε_pos
    rwa [show (1 + 2 * ((x.toReal * M.γ - 1) / 2)) / M.γ = x.toReal by
      field_simp [hγ_pos.ne']; ring, ENNReal.ofReal_toReal hx_ne] at hle

/-- Inclusion `E({e^n}, {e^n}) ⊆ J(∞)` (the infinite Lyapunov exponent level set). -/
lemma codingBox_exp_subset_lyapunovLevelSet_top :
    M.codingBox (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ)))
      (fun n : ℕ ↦ Real.exp ((n + 1 : ℕ))) ⊆ M.lyapunovLevelSet ⊤ := fun x hx ↦ by
  refine ⟨hx.1, ?_⟩
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  have hlow : Tendsto (fun n : ℕ ↦
      M.γ * (M.logCodingSum x n / (n : ℝ)) - Real.log M.C) atTop atTop :=
    ((M.tendsto_logCodingSum_div_atTop_of_mem_codingBox_exp hx).const_mul_atTop hγ_pos).atTop_add
      tendsto_const_nhds
  have hreal : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have habs := (abs_sub_le_iff.mp (M.abs_gamma_mul_logCodingSum_sub_log_deriv_le hx.1 n)).1
    rw [le_div_iff₀ hn_pos]
    have hmul : (M.γ * (M.logCodingSum x n / (n : ℝ)) - Real.log M.C) * (n : ℝ) =
        M.γ * M.logCodingSum x n - (n : ℝ) * Real.log M.C := by field_simp [hn_pos.ne']
    linarith
  simpa only [Function.comp_def, EReal.coe_ennreal_top] using EReal.tendsto_coe_atTop.comp hreal

/-- Inclusion `J(∞) ⊆ Λ_∞`. -/
lemma lyapunovLevelSet_top_subset_lambdaInfty :
    M.lyapunovLevelSet ⊤ ⊆ M.lambdaInfty := fun x hx ↦ by
  refine ⟨hx.1, ?_⟩
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  have hderiv_top :
      Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have ht := hx.2; rw [EReal.coe_ennreal_top] at ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (EReal.coe_lt_top B)))
    exact ⟨N, fun n hn ↦ (EReal.coe_lt_coe_iff.mp (hN n hn)).le⟩
  have hcoding_top : Tendsto (fun n : ℕ ↦ M.logCodingSum x n / (n : ℝ)) atTop atTop := by
    have hlow : Tendsto (fun n : ℕ ↦
        (Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) - Real.log M.C) * M.γ⁻¹) atTop atTop :=
      (hderiv_top.atTop_add tendsto_const_nhds).atTop_mul_const (inv_pos.mpr hγ_pos)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have habs := (abs_sub_le_iff.mp (M.abs_gamma_mul_logCodingSum_sub_log_deriv_le hx.1 n)).2
    have h1 : Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) - Real.log M.C ≤
        M.γ * (M.logCodingSum x n / (n : ℝ)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
      have hmul : (M.γ * (M.logCodingSum x n / (n : ℝ)) + Real.log M.C) * (n : ℝ) =
          M.γ * M.logCodingSum x n + (n : ℝ) * Real.log M.C := by field_simp [hn_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hγ_pos).le
    rwa [mul_comm M.γ, mul_assoc, mul_inv_cancel₀ hγ_pos.ne', mul_one] at h2
  exact (EReal.tendsto_coe_atTop.comp hcoding_top).limsup_eq

/-- Proposition 1.6: the classical Lyapunov spectrum at infinity equals `1 / γ`. -/
theorem lyapunovSpectrum_top : M.lyapunovSpectrum ⊤ = ENNReal.ofReal (1 / M.γ) :=
  le_antisymm
    ((dimH_mono M.lyapunovLevelSet_top_subset_lambdaInfty).trans_eq M.dimH_lambdaInfty)
    ((M.dimH_codingBox_exp).symm.trans_le (dimH_mono M.codingBox_exp_subset_lyapunovLevelSet_top))

end MarkovRenyiMap

end Papers.arxiv_2506_16291
