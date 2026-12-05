module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a BBP-type formula for
   $\pi^2$ in the golden ratio base", arXiv:2508.03743 (v1), https://arxiv.org/abs/2508.03743.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03743.Preliminaries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ZetaValues

/-!
# Golden-Ratio Machin-Like Formula for $\zeta(3)$

Formalization of Section 1 (Theorem 2) and Section 5 (Lemma 4, Lemma 5 item 1, Theorem 2, and
Appendix A.3) of Benoit Cloitre, *On a BBP-type formula for $\pi^2$ in the golden ratio base*,
`arXiv:2508.03743v1`.

## Main declarations

* `Papers.arxiv_2508_03743.hierarchicalSeries`: the rapidly converging hierarchical $5$-adic
  series $M_s(w) = \sum_{j=0}^\infty 5^{-sj} \sum_{r=1}^4 \sum_{k=0}^\infty
  \frac{(w^{5^j})^{5k+r}}{(5k+r)^s}$.
* `Papers.arxiv_2508_03743.polylog_eq_hierarchicalSeries`: $5$-adic re-indexing identity
  $\mathrm{Li}_s(w) = M_s(w)$ for integers $s \ge 1$ and $\lVert w \rVert < 1$ (Lemma 4).
* `Papers.arxiv_2508_03743.polylog_three_inv_goldenRatio_sq`: exact trilogarithm evaluation
  $\mathrm{Li}_3(\phi^{-2}) = \frac{4}{5}\zeta(3) + \frac{2}{3}(\ln \phi)^3 -
  \frac{2}{15}\pi^2 \ln \phi$ (Lemma 5, item 1).
* `Papers.arxiv_2508_03743.machin_formula_riemannZeta_three`: Machin-like polynomial identity
  expressing $\zeta(3)$ in terms of $M_1(\phi^{-2})$, $M_2(\phi^{-1})$, $M_2(\phi^{-2})$, and
  $M_3(\phi^{-2})$ (Theorem 2).

## Source correspondence

* Section 1, Theorem 2 and Section 5 (`lem:equiv_M_Li`, `lem:polylog_ids` item 1, Proof of
  Theorem 2, and Appendix A.3) of `BBP_golden_V19.tex` (`arXiv:2508.03743v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03743

open Complex Real Filter Set TauCeti.Polylog
open scoped Topology

noncomputable section

/-! ### Hierarchical 5-adic series $M_s(w)$ and Lemma 4 -/

/-- Hierarchical $5$-adic series
$M_s(w) = \sum_{j=0}^{\infty} 5^{-sj} \sum_{r=1}^{4} \sum_{k=0}^{\infty}
\frac{(w^{5^j})^{5k+r}}{(5k+r)^s}$. -/
@[expose] def hierarchicalSeries (s : ℕ) (w : ℂ) : ℂ :=
  ∑' j : ℕ, (5 : ℂ) ^ (-(s * j : ℤ)) *
    ∑ r ∈ Finset.Icc 1 4, ∑' k : ℕ, (w ^ (5 ^ j)) ^ (5 * k + r) / ((5 * k + r : ℂ) ^ s)

@[simp]
theorem hierarchicalSeries_def (s : ℕ) (w : ℂ) :
    hierarchicalSeries s w =
      ∑' j : ℕ, (5 : ℂ) ^ (-(s * j : ℤ)) *
        ∑ r ∈ Finset.Icc 1 4, ∑' k : ℕ, (w ^ (5 ^ j)) ^ (5 * k + r) / ((5 * k + r : ℂ) ^ s) :=
  rfl

private def fiveAdicIndex (x : ℕ × Finset.Icc 1 4 × ℕ) : ℕ :=
  (5 * x.2.2 + x.2.1.1) * 5 ^ x.1 - 1

private lemma fiveAdicIndex_add_one (x : ℕ × Finset.Icc 1 4 × ℕ) :
    fiveAdicIndex x + 1 = (5 * x.2.2 + x.2.1.1) * 5 ^ x.1 := by
  rcases x with ⟨j, ⟨r, hr⟩, k⟩
  rw [Finset.mem_Icc] at hr
  have hpos : 1 ≤ (5 * k + r) * 5 ^ j :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  simp only [fiveAdicIndex]
  omega

private lemma fiveAdicIndex_injective : Function.Injective fiveAdicIndex := by
  rintro ⟨j₁, ⟨r₁, hr₁⟩, k₁⟩ ⟨j₂, ⟨r₂, hr₂⟩, k₂⟩ h
  rw [Finset.mem_Icc] at hr₁ hr₂
  have h1 : (5 * k₁ + r₁) * 5 ^ j₁ = (5 * k₂ + r₂) * 5 ^ j₂ := by
    have h1' := congrArg (· + 1) h
    simpa only [fiveAdicIndex_add_one] using h1'
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 5 ^ j₂ = 5 ^ j₁ * 5 ^ (j₂ - j₁) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow, ← mul_assoc, mul_right_comm] at h1
      have hc := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 5)) h1
      have hd : 5 ∣ (5 * k₂ + r₂) * 5 ^ (j₂ - j₁) :=
        dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
      rw [← hc] at hd
      omega
    · have hpow : 5 ^ j₁ = 5 ^ j₂ * 5 ^ (j₁ - j₂) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, ← mul_assoc, mul_right_comm] at h1
      have hc := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 5)) h1
      have hd : 5 ∣ (5 * k₁ + r₁) * 5 ^ (j₁ - j₂) :=
        dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
      rw [hc] at hd
      omega
  subst hj
  have hc := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 5)) h1
  have hr : r₁ = r₂ := by omega
  have hk : k₁ = k₂ := by omega
  subst hr hk
  rfl

private lemma fiveAdicIndex_surjective : Function.Surjective fiveAdicIndex := by
  intro n
  have hex : ∀ m : ℕ, 0 < m → ∃ j r k : ℕ, 1 ≤ r ∧ r ≤ 4 ∧ (5 * k + r) * 5 ^ j = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hd : 5 ∣ m
      · obtain ⟨m', rfl⟩ := hd
        have hm'0 : 0 < m' := by omega
        obtain ⟨j, r, k, hr1, hr4, hrec⟩ := ih m' (by omega) hm'0
        refine ⟨j + 1, r, k, hr1, hr4, ?_⟩
        calc
          (5 * k + r) * 5 ^ (j + 1) = ((5 * k + r) * 5 ^ j) * 5 := by
            rw [pow_succ]; ring
          _ = m' * 5 := by rw [hrec]
          _ = 5 * m' := mul_comm _ _
      · refine ⟨0, m % 5, m / 5, by omega, by omega, ?_⟩
        simp only [pow_zero, mul_one]
        omega
  obtain ⟨j, r, k, hr1, hr4, hrec⟩ := hex (n + 1) (Nat.succ_pos n)
  refine ⟨⟨j, ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr4⟩⟩, k⟩, ?_⟩
  have h1 := fiveAdicIndex_add_one ⟨j, ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr4⟩⟩, k⟩
  dsimp only at h1
  omega

private lemma summable_polylog_term {s : ℕ} (hs : 1 ≤ s) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ s)) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg w) hw)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  have hnorm_n : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    exact_mod_cast Complex.norm_natCast (n + 1)
  rw [norm_div, norm_pow, norm_pow, hnorm_n]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hden : (1 : ℝ) ≤ (n + 1 : ℝ) ^ s := hn1.trans (by simpa using pow_le_pow_right₀ hn1 hs)
  have hnum : ‖w‖ ^ (n + 1) / (n + 1 : ℝ) ^ s ≤ ‖w‖ ^ (n + 1) / 1 :=
    div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) _) zero_lt_one hden
  simpa only [div_one] using hnum

/-- Equality between the polylogarithm $\mathrm{Li}_s(w)$ and the hierarchical $5$-adic series
$M_s(w)$ for integers $s \ge 1$ and $\lVert w \rVert < 1$ (Lemma 4). -/
theorem polylog_eq_hierarchicalSeries {s : ℕ} (hs : 1 ≤ s) {w : ℂ} (hw : ‖w‖ < 1) :
    polylog (s : ℤ) w = hierarchicalSeries s w := by
  rw [polylog_eq_tsum s hw, hierarchicalSeries_def]
  set f : ℕ → ℂ := fun n ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ s)
  let e : ℕ × Finset.Icc 1 4 × ℕ ≃ ℕ :=
    Equiv.ofBijective fiveAdicIndex ⟨fiveAdicIndex_injective, fiveAdicIndex_surjective⟩
  have hf : Summable f := summable_polylog_term hs hw
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change ∑' p : ℕ × Finset.Icc 1 4 × ℕ, (f ∘ e) p = _
  rw [hfe.tsum_prod]
  refine tsum_congr fun j ↦ ?_
  have hfj : Summable (fun y : Finset.Icc 1 4 × ℕ ↦ f (e ⟨j, y⟩)) :=
    hfe.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  change ∑' y : Finset.Icc 1 4 × ℕ, f (e ⟨j, y⟩) = _
  rw [hfj.tsum_prod, tsum_fintype, Finset.univ_eq_attach, Finset.mul_sum,
    ← Finset.sum_attach (Finset.Icc 1 4)
      (fun r ↦ (5 : ℂ) ^ (-(s * j : ℤ)) * ∑' k : ℕ, (w ^ (5 ^ j)) ^ (5 * k + r) /
        ((5 * k + r : ℂ) ^ s))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hidx : e ⟨j, r, k⟩ + 1 = (5 * k + r.1) * 5 ^ j := fiveAdicIndex_add_one ⟨j, r, k⟩
  dsimp only [f]
  rw [← Nat.cast_add_one, hidx, pow_mul', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
    pow_right_comm (5 : ℂ) j s, ← pow_mul]
  rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, div_mul_eq_div_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_comm]
  push_cast
  ring

/-! ### Trilogarithm identities and evaluation at $\phi^{-2}$ -/

private lemma hasDerivAt_polylog_three {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (MultipleZeta.polylog 3) (MultipleZeta.polylog 2 x / x) x := by
  have h := MultipleZeta.hasDerivAt_multiplePolylog_ofReal_cons_replicate_one
    (by decide : 1 ≤ 2) 0 hx hx0
  simp only [List.replicate_zero, MultipleZeta.multiplePolylog_singleton_ofReal,
    Nat.reduceAdd] at h
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re,
    ← Complex.ofReal_div] using hre

private lemma dilogarithm_neg_div_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    MultipleZeta.polylog 2 (-x / (1 - x)) =
      -MultipleZeta.polylog 2 x - (1 / 2 : ℝ) * (Real.log (1 - x)) ^ 2 := by
  set g : ℝ → ℝ := fun t ↦
    MultipleZeta.polylog 2 t + MultipleZeta.polylog 2 (-t / (1 - t)) +
      (1 / 2 : ℝ) * (Real.log (1 - t)) ^ 2
  have hu_mem : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), -t / (1 - t) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    rcases Set.mem_Ico.mp ht with ⟨ht0, ht1⟩
    have ht1' : t < 1 := ht1.trans (by norm_num)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1'
    change -t / (1 - t) ∈ Set.Icc (-1 : ℝ) 1
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h1t]
      linarith
    · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) h1t.le).trans zero_le_one
  have hcont : ContinuousOn g (Set.Ico (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · refine (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).mono fun t ht ↦ ?_
      rcases Set.mem_Ico.mp ht with ⟨ht0, ht1⟩
      exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht0, ht1.le.trans (by norm_num)⟩
    · refine (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp ?_ hu_mem
      exact continuousOn_neg.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by
          have ht1' : t < 1 := (Set.mem_Ico.mp ht).2.trans (by norm_num)
          change 1 - t ≠ 0
          linarith
    · refine continuousOn_const.mul ((Real.continuousOn_log.comp
        (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_).pow 2)
      have ht1' : t < 1 := (Set.mem_Ico.mp ht).2.trans (by norm_num)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      change 1 - t ≠ 0
      linarith
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g 0 t := by
    intro t ⟨ht0, ht1⟩
    have h1t_ne : 1 - t ≠ 0 := by linarith
    have hd1 : HasDerivAt (MultipleZeta.polylog 2) (-Real.log (1 - t) / t) t :=
      MultipleZeta.hasDerivAt_polylog_two ht0.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h1t : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have hu : HasDerivAt (fun y : ℝ ↦ -y / (1 - y)) (-1 / (1 - t) ^ 2) t := by
      have h := (hasDerivAt_id t).neg.div h1t h1t_ne
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      field_simp [h1t_ne]
      ring
    have hut0 : -t / (1 - t) ≠ 0 := div_ne_zero (by linarith) h1t_ne
    have hut_abs : |-t / (1 - t)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_pos (by linarith : 0 < 1 - t),
        div_lt_one (by linarith)]
      linarith
    have hlog_u : Real.log (1 - -t / (1 - t)) = -Real.log (1 - t) := by
      have h1u : 1 - -t / (1 - t) = (1 - t)⁻¹ := by
        field_simp [h1t_ne]
        ring
      rw [h1u, Real.log_inv]
    have hd2 : HasDerivAt (fun y : ℝ ↦ MultipleZeta.polylog 2 (-y / (1 - y)))
        (Real.log (1 - t) / (t * (1 - t))) t := by
      have h := (MultipleZeta.hasDerivAt_polylog_two hut0 hut_abs).comp t hu
      refine h.congr_deriv ?_
      rw [hlog_u]
      field_simp [ht0.ne', h1t_ne]
    have hd3 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 - y)) ^ 2)
        (-Real.log (1 - t) / (1 - t)) t := by
      have h := (((Real.hasDerivAt_log h1t_ne).comp t h1t).pow 2).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [Function.comp_def]
      field_simp [h1t_ne]
      ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    field_simp [ht0.ne', h1t_ne]
    ring
  have hconst_oo : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 2), g a = g b :=
    fun a ha b hb ↦ Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo (0 : ℝ) (1 / 2))
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffOn t ht), ContinuousLinearMap.toSpanSingleton_zero]) ha hb
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
  have hlim_const : Tendsto g (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact hconst_oo x hx_mem t ht
  have hlim_zero : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    have h0 := (hcont.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ico_self)
    rwa [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] at h0
  have hg0 : g 0 = 0 := by
    simp [g]
  have hgx : g x = 0 := by
    rw [← hg0]
    exact tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [g] at hgx
  linarith

private lemma riemannZeta_three_eq_tsum :
    riemannZeta 3 = ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℂ) ^ 3) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)
  simp only [Nat.cast_ofNat] at hz
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 3) := by
    refine Summable.of_norm_bounded hasSum_zeta_two.summable fun n ↦ ?_
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ hn1 (by decide))
  rw [hz, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add, Nat.cast_add, Nat.cast_one]

private lemma polylog_three_one_eq_re_riemannZeta_three :
    MultipleZeta.polylog 3 1 = (riemannZeta 3).re := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℂ) ^ 3)) := by
    simpa using Complex.summable_ofReal.mpr
      (MultipleZeta.summable_polylog_of_abs_le_one (by decide : 2 ≤ 3)
        (by norm_num : |(1 : ℝ)| ≤ 1))
  rw [riemannZeta_three_eq_tsum, Complex.re_tsum hsum, MultipleZeta.polylog_def]
  refine tsum_congr fun n ↦ ?_
  have hcast : ((1 / ((n + 1 : ℝ) ^ 3) : ℝ) : ℂ) = 1 / ((n + 1 : ℂ) ^ 3) := by push_cast; rfl
  rw [one_pow, ← hcast, Complex.ofReal_re]

private lemma ofReal_re_riemannZeta_three : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℂ) ^ 3)) := by
    simpa using Complex.summable_ofReal.mpr
      (MultipleZeta.summable_polylog_of_abs_le_one (by decide : 2 ≤ 3)
        (by norm_num : |(1 : ℝ)| ≤ 1))
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, riemannZeta_three_eq_tsum, Complex.im_tsum hsum]
    have him0 : ∀ n : ℕ, ((1 : ℂ) / ((n + 1 : ℂ) ^ 3)).im = 0 := fun n ↦ by
      have hcast : ((1 / ((n + 1 : ℝ) ^ 3) : ℝ) : ℂ) = 1 / ((n + 1 : ℂ) ^ 3) := by push_cast; rfl
      rw [← hcast, Complex.ofReal_im]
    simp only [him0, tsum_zero]

private lemma tendsto_log_mul_log_one_sub_sq :
    Tendsto (fun x : ℝ ↦ Real.log x * (Real.log (1 - x)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ -(4 * x * |x * Real.log x|)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(4 * x * |x * Real.log x|)) (𝓝 0)
        (𝓝 (-(4 * 0 * |0 * Real.log 0|))) :=
      (((continuous_const.mul continuous_id).mul
        (Real.continuous_mul_log.abs)).neg).tendsto 0
    simp only [mul_zero, zero_mul, abs_zero, neg_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun _ ↦ (0 : ℝ))
    hmul tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    have hlog_le0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
    have hneg_log_le : -Real.log (1 - x) ≤ 2 * x := by
      rw [← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      have hmul_1x : ((1 - x)⁻¹ - 1) * (1 - x) = x := by
        field_simp [h1x.ne']
        ring
      have hsub : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        have hmul_le : ((1 - x)⁻¹ - 1) * (1 - x) ≤ (2 * x) * (1 - x) := by nlinarith
        exact le_of_mul_le_mul_right hmul_le h1x
      linarith
    have hsq : (Real.log (1 - x)) ^ 2 ≤ 4 * x ^ 2 := by
      nlinarith [neg_nonneg.mpr hlog_le0]
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx0.le (by linarith)
    have habs : |x * Real.log x| = -x * Real.log x := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_neg)]
      ring
    rw [habs]
    nlinarith [sq_nonneg x]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x ⟨hx0, hx1⟩
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx0.le (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hlog_neg (sq_nonneg _)

/-- Landen's trilogarithm functional equation on $(0, 1/2)$:
$\mathrm{Li}_3(x) + \mathrm{Li}_3(1 - x) + \mathrm{Li}_3(-x/(1 - x)) =
\zeta(3) + \frac{\pi^2}{6}\ln(1 - x) - \frac{1}{2}\ln x (\ln(1 - x))^2 +
\frac{1}{6}(\ln(1 - x))^3$. -/
private lemma landen_trilogarithm {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    MultipleZeta.polylog 3 x + MultipleZeta.polylog 3 (1 - x) +
        MultipleZeta.polylog 3 (-x / (1 - x)) =
      (riemannZeta 3).re + Real.pi ^ 2 / 6 * Real.log (1 - x) -
        (1 / 2 : ℝ) * Real.log x * (Real.log (1 - x)) ^ 2 +
        (1 / 6 : ℝ) * (Real.log (1 - x)) ^ 3 := by
  set F : ℝ → ℝ := fun t ↦
    MultipleZeta.polylog 3 t + MultipleZeta.polylog 3 (1 - t) +
      MultipleZeta.polylog 3 (-t / (1 - t)) -
      (Real.pi ^ 2 / 6 * Real.log (1 - t) -
        (1 / 2 : ℝ) * Real.log t * (Real.log (1 - t)) ^ 2 +
        (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F 0 t := by
    intro t ⟨ht0, ht1⟩
    have h1t_pos : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (MultipleZeta.polylog 3) (MultipleZeta.polylog 2 t / t) t :=
      hasDerivAt_polylog_three ht0.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun y : ℝ ↦ MultipleZeta.polylog 3 (1 - y))
        (-MultipleZeta.polylog 2 (1 - t) / (1 - t)) t := by
      have h := (hasDerivAt_polylog_three h1t_pos.ne'
        (abs_lt.mpr ⟨by linarith, by linarith⟩)).comp t hsub1
      refine h.congr_deriv ?_
      ring
    have hu : HasDerivAt (fun y : ℝ ↦ -y / (1 - y)) (-1 / (1 - t) ^ 2) t := by
      have h := (hasDerivAt_id t).neg.div hsub1 h1t_pos.ne'
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      field_simp [h1t_pos.ne']
      ring
    have hut0 : -t / (1 - t) ≠ 0 := div_ne_zero (by linarith) h1t_pos.ne'
    have hut_abs : |-t / (1 - t)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_pos h1t_pos, div_lt_one h1t_pos]
      linarith
    have hd3 : HasDerivAt (fun y : ℝ ↦ MultipleZeta.polylog 3 (-y / (1 - y)))
        (MultipleZeta.polylog 2 (-t / (1 - t)) / (t * (1 - t))) t := by
      have h := (hasDerivAt_polylog_three hut0 hut_abs).comp t hu
      refine h.congr_deriv ?_
      field_simp [ht0.ne', h1t_pos.ne']
    have hlog_1t : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - t)) t := by
      have h := (Real.hasDerivAt_log h1t_pos.ne').comp t hsub1
      refine h.congr_deriv ?_
      ring
    have hd_log1 : HasDerivAt (fun y : ℝ ↦ Real.pi ^ 2 / 6 * Real.log (1 - y))
        (-Real.pi ^ 2 / (6 * (1 - t))) t := by
      refine (hlog_1t.const_mul (Real.pi ^ 2 / 6)).congr_deriv ?_
      field_simp [h1t_pos.ne']
    have hd_log2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log y * (Real.log (1 - y)) ^ 2)
        ((Real.log (1 - t)) ^ 2 / (2 * t) - Real.log t * Real.log (1 - t) / (1 - t)) t := by
      have ha := (Real.hasDerivAt_log ht0.ne').const_mul (1 / 2 : ℝ)
      have hb := hlog_1t.pow 2
      refine (ha.mul hb).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp [ht0.ne', h1t_pos.ne']
      ring
    have hd_log3 : HasDerivAt (fun y : ℝ ↦ (1 / 6 : ℝ) * (Real.log (1 - y)) ^ 3)
        (-(Real.log (1 - t)) ^ 2 / (2 * (1 - t))) t := by
      refine ((hlog_1t.pow 3).const_mul (1 / 6 : ℝ)).congr_deriv ?_
      field_simp [h1t_pos.ne']
      ring
    refine (((hd1.add hd2).add hd3).sub ((hd_log1.sub hd_log2).add hd_log3)).congr_deriv ?_
    have href := MultipleZeta.polylog_two_add_polylog_two_one_sub ht0 (by linarith : t < 1)
    have hneg := dilogarithm_neg_div_one_sub ht0 ht1
    have hli2_1t : MultipleZeta.polylog 2 (1 - t) =
        Real.pi ^ 2 / 6 - MultipleZeta.polylog 2 t - Real.log t * Real.log (1 - t) := by
      linarith
    rw [hli2_1t, hneg]
    field_simp [ht0.ne', h1t_pos.ne']
    ring
  have hconst_oo : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 2), F a = F b :=
    fun a ha b hb ↦ Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo (0 : ℝ) (1 / 2))
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffOn t ht), ContinuousLinearMap.toSpanSingleton_zero]) ha hb
  have hlim_const : Tendsto F (𝓝[>] 0) (𝓝 (F x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact hconst_oo x ⟨hx0, hx1⟩ t ht
  have hpoly_cont : ContinuousOn (fun t : ℝ ↦
      MultipleZeta.polylog 3 t + MultipleZeta.polylog 3 (1 - t) +
        MultipleZeta.polylog 3 (-t / (1 - t)) -
        (Real.pi ^ 2 / 6 * Real.log (1 - t) + (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3))
      (Set.Ico (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_
    · refine (MultipleZeta.continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).mono fun t ht ↦ ?_
      rcases Set.mem_Ico.mp ht with ⟨ht0, ht1⟩
      exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht0, ht1.le.trans (by norm_num)⟩
    · refine (MultipleZeta.continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).comp
        (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
      rcases Set.mem_Ico.mp ht with ⟨ht0, ht1⟩
      exact ⟨by linarith, by linarith⟩
    · refine (MultipleZeta.continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).comp
        (continuousOn_neg.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          have ht1' : t < 1 := (Set.mem_Ico.mp ht).2.trans (by norm_num)
          change 1 - t ≠ 0
          linarith) fun t ht ↦ ?_
      rcases Set.mem_Ico.mp ht with ⟨ht0, ht1⟩
      have ht1' : t < 1 := ht1.trans (by norm_num)
      have h1t : 0 < 1 - t := sub_pos.mpr ht1'
      change -t / (1 - t) ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by rw [le_div_iff₀ h1t]; linarith,
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) h1t.le).trans zero_le_one⟩
    · have hlogc : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Set.Ico (0 : ℝ) (1 / 2)) :=
        Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          have ht1' : t < 1 := (Set.mem_Ico.mp ht).2.trans (by norm_num)
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          change 1 - t ≠ 0
          linarith
      exact (continuousOn_const.mul hlogc).add (continuousOn_const.mul (hlogc.pow 3))
  have hlim_poly : Tendsto (fun t : ℝ ↦
      MultipleZeta.polylog 3 t + MultipleZeta.polylog 3 (1 - t) +
        MultipleZeta.polylog 3 (-t / (1 - t)) -
        (Real.pi ^ 2 / 6 * Real.log (1 - t) + (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3))
      (𝓝[>] 0) (𝓝 ((riemannZeta 3).re)) := by
    have h0 := (hpoly_cont.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ico_self)
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] at h0
    have hval0 : MultipleZeta.polylog 3 0 + MultipleZeta.polylog 3 (1 - 0) +
        MultipleZeta.polylog 3 (-0 / (1 - 0)) -
        (Real.pi ^ 2 / 6 * Real.log (1 - 0) + (1 / 6 : ℝ) * (Real.log (1 - 0)) ^ 3) =
        (riemannZeta 3).re := by
      have hp0 : MultipleZeta.polylog 3 0 = 0 := by simp [MultipleZeta.polylog_def]
      simp only [sub_zero, neg_zero, zero_div, hp0, Real.log_one, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
      exact polylog_three_one_eq_re_riemannZeta_three
    rwa [hval0] at h0
  have hlim_zero : Tendsto F (𝓝[>] 0) (𝓝 ((riemannZeta 3).re)) := by
    have h := hlim_poly.add (tendsto_log_mul_log_one_sub_sq.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr fun t ↦ ?_
    dsimp only [F]
    ring
  have hFx : F x = (riemannZeta 3).re := tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [F] at hFx
  linarith

private lemma polylog_three_duplication {y : ℝ} (hy : |y| < 1) :
    MultipleZeta.polylog 3 y + MultipleZeta.polylog 3 (-y) =
      (1 / 4 : ℝ) * MultipleZeta.polylog 3 (y ^ 2) := by
  have hy1 : |y| ≤ 1 := hy.le
  have hneg_y : |-y| ≤ 1 := by rwa [abs_neg]
  have hy2 : |y ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg y) hy1
  rw [MultipleZeta.polylog_def 3 y, MultipleZeta.polylog_def 3 (-y),
    MultipleZeta.polylog_def 3 (y ^ 2)]
  have hs1 := MultipleZeta.summable_polylog_of_abs_le_one (by decide : 2 ≤ 3) hy1
  have hs2 := MultipleZeta.summable_polylog_of_abs_le_one (by decide : 2 ≤ 3) hneg_y
  have hs3 := MultipleZeta.summable_polylog_of_abs_le_one (by decide : 2 ≤ 3) hy2
  set f : ℕ → ℝ := fun n ↦
    y ^ (n + 1) / ((n + 1 : ℝ) ^ 3) + (-y) ^ (n + 1) / ((n + 1 : ℝ) ^ 3)
  set g : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * ((y ^ 2) ^ (m + 1) / ((m + 1 : ℝ) ^ 3))
  rw [← hs1.tsum_add hs2, ← tsum_mul_left]
  change ∑' n : ℕ, f n = ∑' m : ℕ, g m
  have hf : Summable f := hs1.add hs2
  have heven : ∀ m : ℕ, f (2 * m) = 0 := by
    intro m
    dsimp only [f]
    rw [Odd.neg_pow ⟨m, rfl⟩ y]
    ring
  have hodd : ∀ m : ℕ, f (2 * m + 1) = g m := by
    intro m
    dsimp only [f, g]
    have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [hexp, Even.neg_pow ⟨m + 1, by ring⟩ y, pow_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring
  let e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change ∑' p : ℕ ⊕ ℕ, (f ∘ e) p = _
  rw [Summable.tsum_sum (hfe.comp_injective Sum.inl_injective)
    (hfe.comp_injective Sum.inr_injective)]
  have he_inl : ∀ m : ℕ, (f ∘ e) (Sum.inl m) = 0 := fun m ↦ by
    simpa [e, Equiv.natSumNatEquivNat_apply] using heven m
  have he_inr : ∀ m : ℕ, (f ∘ e) (Sum.inr m) = g m := fun m ↦ by
    simpa [e, Equiv.natSumNatEquivNat_apply] using hodd m
  simp only [he_inl, he_inr, tsum_zero, zero_add]

/-- Exact trilogarithm evaluation at $\phi^{-2}$ (Lemma 5, item 1):
$\mathrm{Li}_3(\phi^{-2}) = \frac{4}{5}\zeta(3) + \frac{2}{3}(\ln \phi)^3 -
\frac{2}{15}\pi^2 \ln \phi$. -/
theorem polylog_three_inv_goldenRatio_sq :
    polylog 3 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) =
      (4 / 5 : ℂ) * riemannZeta 3 +
        (2 / 3 : ℂ) * ((Real.log Real.goldenRatio : ℝ) : ℂ) ^ 3 -
        (2 / 15 : ℂ) * ((Real.pi ^ 2 * Real.log Real.goldenRatio : ℝ) : ℂ) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hphi_sq_gt : (2 : ℝ) < Real.goldenRatio ^ 2 := by nlinarith
  have hx0 : 0 < (Real.goldenRatio ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hx1 : (Real.goldenRatio ^ 2)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hland := landen_trilogarithm hx0 hx1
  rw [one_sub_inv_goldenRatio_sq] at hland
  have hneg_arg : -((Real.goldenRatio ^ 2)⁻¹) / Real.goldenRatio⁻¹ = -Real.goldenRatio⁻¹ := by
    field_simp [hphi_pos.ne']
  rw [hneg_arg] at hland
  have hy_abs : |Real.goldenRatio⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hphi_pos), inv_lt_one_iff₀]
    right
    linarith
  have hdup := polylog_three_duplication hy_abs
  rw [inv_pow] at hdup
  have hlog1 : Real.log ((Real.goldenRatio ^ 2)⁻¹) = -2 * Real.log Real.goldenRatio := by
    rw [Real.log_inv, Real.log_pow]
    ring
  have hlog2 : Real.log Real.goldenRatio⁻¹ = -Real.log Real.goldenRatio := Real.log_inv _
  rw [hlog1, hlog2] at hland
  have hreal : MultipleZeta.polylog 3 ((Real.goldenRatio ^ 2)⁻¹) =
      (4 / 5 : ℝ) * (riemannZeta 3).re +
        (2 / 3 : ℝ) * (Real.log Real.goldenRatio) ^ 3 -
        (2 / 15 : ℝ) * (Real.pi ^ 2 * Real.log Real.goldenRatio) := by
    linarith
  have hnorm : ‖(((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    linarith
  have hbridge := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 hnorm
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at hbridge
  rw [← hbridge, MultipleZeta.multiplePolylog_singleton_ofReal, hreal]
  push_cast
  rw [ofReal_re_riemannZeta_three]

/-! ### Machin-like formula for $\zeta(3)$ (Theorem 2) -/

/-- Golden-ratio Machin-like formula for $\zeta(3)$ (Theorem 2):
$\zeta(3) = \frac{5}{4} M_3(\phi^{-2}) + \big(M_2(\phi^{-1}) + M_2(\phi^{-2})\big) M_1(\phi^{-2}) +
\frac{7}{6} \big(M_1(\phi^{-2})\big)^3$. -/
theorem machin_formula_riemannZeta_three :
    riemannZeta 3 =
      (5 / 4 : ℂ) * hierarchicalSeries 3 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) +
        (hierarchicalSeries 2 ((Real.goldenRatio⁻¹ : ℝ) : ℂ) +
          hierarchicalSeries 2 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ)) *
          hierarchicalSeries 1 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) +
        (7 / 6 : ℂ) * (hierarchicalSeries 1 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ)) ^ 3 := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hnorm1 : ‖((Real.goldenRatio⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hphi_pos), inv_lt_one_iff₀]
    exact Or.inr hphi_gt
  have hnorm2 : ‖(((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_lt_one_iff₀]
    exact Or.inr (by nlinarith)
  rw [← polylog_eq_hierarchicalSeries (by decide : 1 ≤ 3) hnorm2,
    ← polylog_eq_hierarchicalSeries (by decide : 1 ≤ 2) hnorm1,
    ← polylog_eq_hierarchicalSeries (by decide : 1 ≤ 2) hnorm2,
    ← polylog_eq_hierarchicalSeries (by decide : 1 ≤ 1) hnorm2]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [polylog_three_inv_goldenRatio_sq, polylog_one_inv_goldenRatio_sq]
  have hpi := pi_sq_eq_polylog_goldenRatio
  have hli2 :
      polylog 2 ((Real.goldenRatio⁻¹ : ℝ) : ℂ) +
          polylog 2 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) =
        ((Real.pi ^ 2 : ℝ) : ℂ) / 6 - 2 * ((Real.log Real.goldenRatio : ℝ) : ℂ) ^ 2 := by
    linear_combination -hpi / 6
  rw [hli2]
  push_cast
  ring

end

end Papers.arxiv_2508_03743
