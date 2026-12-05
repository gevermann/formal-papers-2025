module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.BBGNAlg
public import Papers.arxiv_2510_20288.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_20288.HSTOptMatching
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# BBGN Algorithm Expected Cost Bound on HST Metrics (`arXiv:2510.20288`, Section 4)

Completes Section 4 of `arXiv:2510.20288` (*Smoothed Analysis of Online Metric Matching with a
Single Sample: Beyond Metric Distortion*) by proving **Theorem `thm:cost-bbgn`** (`cost_bbgn`,
`main.tex` lines 609–615) for the causal `bbgnAlg` algorithm constructed in `BBGNState.lean` and
bounded deterministically in `BBGNAlg.lean`.

The proof applies Cauchy–Schwarz deterministically across active height-`j` nodes `V_j^+` and their
`Δ` children, bounds the squared logarithmic factor deterministically via concavity of
`t ↦ (log_2 t)^2` on `[4, ∞)` and monotonicity of `t ↦ t * (log_2 (4 n / t))^2` on `(0, n / 2]`,
and bounds the expected squared root-sum via Jensen's inequality and the Poisson–Binomial variance
identity `TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure`.

## Main results

* `Papers.arxiv_2510_20288.cost_bbgn`: **Theorem `thm:cost-bbgn`** with explicit universal
  constant `12 * √2`, for any `Δ`-ary `α`-HST with `α ≥ 2` and `Δ^(h - 1) ≤ n / 2`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory TauCeti.Probability

section BBGNMain

/-! ### Concavity and Monotonicity of Logarithmic Factors -/

private lemma concaveOn_sq_logb_two :
    ConcaveOn ℝ (Set.Ici (4 : ℝ)) (fun t ↦ (Real.logb 2 t) ^ 2) := by
  let L : ℝ := Real.log 2
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let f : ℝ → ℝ := fun t ↦ (Real.logb 2 t) ^ 2
  let f' : ℝ → ℝ := fun t ↦ (2 / L ^ 2) * (Real.log t / t)
  have hderiv1 : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have hlog : HasDerivAt (fun x ↦ Real.log x / L) (t⁻¹ / L) t :=
      (Real.hasDerivAt_log ht.ne').div_const L
    have hsq : HasDerivAt (fun x ↦ (Real.log x / L) ^ 2)
        (2 * (Real.log t / L) ^ (2 - 1) * (t⁻¹ / L)) t := hlog.pow 2
    have hval : 2 * (Real.log t / L) ^ (2 - 1) * (t⁻¹ / L) = f' t := by
      dsimp only [f']
      rw [pow_one]
      field_simp [ht.ne', hL_ne]
    rw [hval] at hsq
    exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [f, Real.logb, L])
  have hderiv1_eq : ∀ t : ℝ, 0 < t → deriv f t = f' t := fun t ht ↦ (hderiv1 t ht).deriv
  have hderiv2 : ∀ t : ℝ, 0 < t →
      HasDerivAt (deriv f) ((2 / L ^ 2) * ((1 - Real.log t) / t ^ 2)) t := by
    intro t ht
    have hq : HasDerivAt (fun x ↦ Real.log x / x)
        ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_log ht.ne').div (hasDerivAt_id t) ht.ne'
    have hq' : HasDerivAt f' ((2 / L ^ 2) * ((1 - Real.log t) / t ^ 2)) t := by
      have hm := hq.const_mul (2 / L ^ 2)
      have hval : (t⁻¹ * t - Real.log t * 1) / t ^ 2 = (1 - Real.log t) / t ^ 2 := by
        rw [inv_mul_cancel₀ ht.ne', mul_one]
      rwa [hval] at hm
    have hev : deriv f =ᶠ[nhds t] f' := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact hderiv1_eq x hx
    exact hq'.congr_of_eventuallyEq hev
  refine concaveOn_of_deriv2_nonpos' (convex_Ici 4) ?_ ?_ ?_
  · intro t ht
    exact (hderiv1 t (by linarith [Set.mem_Ici.1 ht])).differentiableAt.differentiableWithinAt
  · intro t ht
    exact (hderiv2 t (by linarith [Set.mem_Ici.1 ht])).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht4 : (4 : ℝ) ≤ t := Set.mem_Ici.1 ht
    have ht_pos : 0 < t := by linarith
    change deriv (deriv f) t ≤ 0
    rw [(hderiv2 t ht_pos).deriv]
    have hlog_ge : (1 : ℝ) ≤ Real.log t := by
      have hexp : Real.exp 1 ≤ t := by
        have := Real.exp_one_lt_d9
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) hexp
    have hnum : 1 - Real.log t ≤ 0 := by linarith
    have hcoef : 0 ≤ 2 / L ^ 2 := by positivity
    have hfrac : (1 - Real.log t) / t ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hfrac

private lemma monotoneOn_mul_sq_logb_four_div {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun t ↦ t * (Real.logb 2 (4 * c / t)) ^ 2) (Set.Ioc 0 (c / 2)) := by
  let L : ℝ := Real.log 2
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let A : ℝ := Real.log (4 * c)
  let g : ℝ → ℝ := fun t ↦ t * (Real.logb 2 (4 * c / t)) ^ 2
  let g' : ℝ → ℝ := fun t ↦ ((A - Real.log t) * (A - Real.log t - 2)) / L ^ 2
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have hinner : HasDerivAt (fun x ↦ (A - Real.log x) / L) ((-t⁻¹) / L) t := by
      have hsub : HasDerivAt (fun x ↦ A - Real.log x) (0 - t⁻¹) t :=
        (hasDerivAt_const t A).sub (Real.hasDerivAt_log ht.ne')
      simpa using hsub.div_const L
    have hsq : HasDerivAt (fun x ↦ ((A - Real.log x) / L) ^ 2)
        (2 * ((A - Real.log t) / L) ^ (2 - 1) * ((-t⁻¹) / L)) t := hinner.pow 2
    have hmul : HasDerivAt (fun x ↦ x * ((A - Real.log x) / L) ^ 2)
        (1 * ((A - Real.log t) / L) ^ 2 +
          t * (2 * ((A - Real.log t) / L) ^ (2 - 1) * ((-t⁻¹) / L))) t :=
      (hasDerivAt_id t).mul hsq
    have hval : 1 * ((A - Real.log t) / L) ^ 2 +
        t * (2 * ((A - Real.log t) / L) ^ (2 - 1) * ((-t⁻¹) / L)) = g' t := by
      dsimp only [g']
      rw [pow_one]
      field_simp [ht.ne', hL_ne]
      ring
    rw [hval] at hmul
    have hev : g =ᶠ[nhds t] (fun x ↦ x * ((A - Real.log x) / L) ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      dsimp only [g]
      rw [Real.logb, Real.log_div (by positivity) hx.ne']
    exact hmul.congr_of_eventuallyEq hev
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (c / 2)) ?_ ?_ ?_
  · intro t ht
    exact (hderiv t ht.1).continuousAt.continuousWithinAt
  · intro t ht
    have ht_mem := interior_subset ht
    exact (hderiv t ht_mem.1).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem := interior_subset ht
    have ht_pos : 0 < t := ht_mem.1
    have ht_le : t ≤ c / 2 := ht_mem.2
    rw [(hderiv t ht_pos).deriv]
    have hge8 : (8 : ℝ) ≤ 4 * c / t := by
      rw [le_div_iff₀ ht_pos]
      linarith
    have hexp2 : Real.exp 2 ≤ 4 * c / t := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 1 * Real.exp 1 < 8 := by
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      linarith
    have hlog_ge2 : (2 : ℝ) ≤ A - Real.log t := by
      have hrew : A - Real.log t = Real.log (4 * c / t) :=
        (Real.log_div (by positivity) ht_pos.ne').symm
      rw [hrew]
      calc
        (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (4 * c / t) := Real.log_le_log (Real.exp_pos 2) hexp2
    have hnum_nn : 0 ≤ (A - Real.log t) * (A - Real.log t - 2) := by nlinarith
    exact div_nonneg hnum_nn (sq_nonneg L)

/-! ### Deterministic Level Bounds and Finite-Space Jensen / Variance Helpers -/

private lemma sum_serverCount_nodesAtHeight {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (S : Fin n → HSTLeaf Δ h α hα) {j : ℕ} (hj : j ≤ h) :
    ∑ v ∈ nodesAtHeight Δ h j, serverCount S v = n := by
  have h1 : ∀ v : HSTNode Δ h,
      serverCount S v = ∑ i : Fin n, if v.inSubtree (S i) then 1 else 0 := by
    intro v
    rw [serverCount_eq_card, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have huniq : ∀ i : Fin n,
      (∑ v ∈ nodesAtHeight Δ h j, if v.inSubtree (S i) then 1 else 0) = 1 := by
    intro i
    let w := (S i).ancestor j hj
    have hw : w ∈ nodesAtHeight Δ h j := mem_nodesAtHeight_iff.2 ((S i).ancestor_height j hj)
    rw [Finset.sum_eq_single w]
    · simp only [w, (S i).ancestor_inSubtree j hj, ↓reduceIte]
    · intro v hv hne
      have hnot : ¬ v.inSubtree (S i) := by
        intro hin
        apply hne
        have hvh : v.height = j := mem_nodesAtHeight_iff.1 hv
        have heq := (HSTNode.inSubtree_iff_eq_ancestor (v := v) (u := S i)).1 hin
        simpa only [w, hvh] using heq.symm
      simp [hnot]
    · intro h0; exact absurd hw h0
  simp [huniq]

private lemma sum_sq_logb_four_serverCount_le {Δ h n j : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (hΔ : 1 ≤ Δ) (hj1 : 1 ≤ j) (hjh : j ≤ h)
    (hcap : ((Δ ^ (h - 1) : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    (S : Fin n → HSTLeaf Δ h α hα) :
    ∑ v ∈ (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v),
        (Real.logb 2 (4 * (serverCount S v : ℝ))) ^ 2 ≤
      ((Δ ^ (h - j) : ℕ) : ℝ) *
        (Real.logb 2 (4 * (n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ))) ^ 2 := by
  set Vpos := (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v)
  have hpow_le_nat : Δ ^ (h - j) ≤ Δ ^ (h - 1) := Nat.pow_le_pow_right hΔ (by omega)
  have hpow_pos_nat : 1 ≤ Δ ^ (h - j) := Nat.one_le_pow _ _ hΔ
  have hpow_pos : (0 : ℝ) < ((Δ ^ (h - j) : ℕ) : ℝ) := by exact_mod_cast hpow_pos_nat
  have hpow_le : ((Δ ^ (h - j) : ℕ) : ℝ) ≤ (n : ℝ) / 2 :=
    (Nat.cast_le.2 hpow_le_nat).trans hcap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hk0 : Vpos.card = 0
  · have hemp : Vpos = ∅ := Finset.card_eq_zero.1 hk0
    rw [hemp, Finset.sum_empty]
    positivity
  · have hk_pos_nat : 1 ≤ Vpos.card := Nat.pos_of_ne_zero hk0
    have hk_pos : (0 : ℝ) < (Vpos.card : ℝ) := by exact_mod_cast hk_pos_nat
    have hk_le_pow_nat : Vpos.card ≤ Δ ^ (h - j) := by
      calc
        Vpos.card ≤ (nodesAtHeight Δ h j).card := Finset.card_filter_le _ _
        _ = Δ ^ (h - j) := card_nodesAtHeight (Δ := Δ) (h := h) hjh
    have hk_le_pow : (Vpos.card : ℝ) ≤ ((Δ ^ (h - j) : ℕ) : ℝ) := by
      exact_mod_cast hk_le_pow_nat
    have hk_le_half : (Vpos.card : ℝ) ≤ (n : ℝ) / 2 := hk_le_pow.trans hpow_le
    let w : HSTNode Δ h → ℝ := fun _ ↦ (Vpos.card : ℝ)⁻¹
    have hw0 : ∀ v ∈ Vpos, 0 ≤ w v := fun _ _ ↦ by positivity
    have hw1 : ∑ v ∈ Vpos, w v = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have hmem4 : ∀ v ∈ Vpos, 4 * (serverCount S v : ℝ) ∈ Set.Ici (4 : ℝ) := by
      intro v hv
      have h1 : (1 : ℝ) ≤ (serverCount S v : ℝ) := by
        exact_mod_cast (Finset.mem_filter.1 hv).2
      change (4 : ℝ) ≤ 4 * (serverCount S v : ℝ)
      linarith
    have hjensen := concaveOn_sq_logb_two.le_map_sum hw0 hw1 hmem4
    simp only [smul_eq_mul, w, ← Finset.mul_sum] at hjensen
    rw [Finset.mul_sum (a := (4 : ℝ))] at hjensen
    have hsum_le_n : ∑ v ∈ Vpos, (serverCount S v : ℝ) ≤ (n : ℝ) := by
      have hnat : ∑ v ∈ Vpos, serverCount S v ≤ ∑ v ∈ nodesAtHeight Δ h j, serverCount S v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [sum_serverCount_nodesAtHeight S hjh] at hnat
      exact_mod_cast hnat
    have havg_ge4 : (4 : ℝ) ≤ (Vpos.card : ℝ)⁻¹ * ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ) := by
      have hsum4 : (Vpos.card : ℝ) * 4 ≤ ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ) := by
        calc
          (Vpos.card : ℝ) * 4 = ∑ _v ∈ Vpos, (4 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ Set.mem_Ici.1 (hmem4 v hv)
      calc
        (4 : ℝ) = (Vpos.card : ℝ)⁻¹ * ((Vpos.card : ℝ) * 4) := by field_simp [hk_pos.ne']
        _ ≤ (Vpos.card : ℝ)⁻¹ * ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ) :=
          mul_le_mul_of_nonneg_left hsum4 (by positivity)
    have havg_le : (Vpos.card : ℝ)⁻¹ * ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ) ≤
        4 * (n : ℝ) / (Vpos.card : ℝ) := by
      rw [div_eq_inv_mul, ← Finset.mul_sum]
      have h1 : 4 * ∑ v ∈ Vpos, (serverCount S v : ℝ) ≤ 4 * (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlog_mono :
        (Real.logb 2 ((Vpos.card : ℝ)⁻¹ * ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ))) ^ 2 ≤
          (Real.logb 2 (4 * (n : ℝ) / (Vpos.card : ℝ))) ^ 2 := by
      have hnn : 0 ≤ Real.logb 2 ((Vpos.card : ℝ)⁻¹ * ∑ v ∈ Vpos, 4 * (serverCount S v : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) havg_le
      nlinarith
    have hstepA : ∑ v ∈ Vpos, (Real.logb 2 (4 * (serverCount S v : ℝ))) ^ 2 ≤
        (Vpos.card : ℝ) * (Real.logb 2 (4 * (n : ℝ) / (Vpos.card : ℝ))) ^ 2 := by
      have hcomb := hjensen.trans hlog_mono
      have hmul := mul_le_mul_of_nonneg_left hcomb hk_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
    have hstepB := monotoneOn_mul_sq_logb_four_div hn_pos
      ⟨hk_pos, hk_le_half⟩ ⟨hpow_pos, hpow_le⟩ hk_le_pow
    exact hstepA.trans hstepB

private lemma sum_childNode_eq_nodesAtHeight {Δ h j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h)
    (g : HSTNode Δ h → ℝ) :
    ∑ v ∈ nodesAtHeight Δ h j,
        (if hv : v.1.1 < h then ∑ i : Fin Δ, g (childNode v hv i) else 0) =
      ∑ u ∈ nodesAtHeight Δ h (j - 1), g u := by
  have hlt : ∀ v ∈ nodesAtHeight Δ h j, v.1.1 < h := by
    intro v hv
    have hvh : h - v.1.1 = j := mem_nodesAtHeight_iff.1 hv
    have := v.1.2
    omega
  have h1 : ∑ v ∈ nodesAtHeight Δ h j,
        (if hv : v.1.1 < h then ∑ i : Fin Δ, g (childNode v hv i) else 0) =
      ∑ p ∈ (nodesAtHeight Δ h j).attach ×ˢ (Finset.univ : Finset (Fin Δ)),
        g (childNode p.1.1 (hlt p.1.1 p.1.2) p.2) := by
    rw [Finset.sum_product, ← Finset.sum_attach (nodesAtHeight Δ h j)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [hlt v.1 v.2, ↓reduceDIte]
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ childNode p.1.1 (hlt p.1.1 p.1.2) p.2) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_nodesAtHeight_iff, childNode_height]
    rw [mem_nodesAtHeight_iff.1 p.1.2]
  · rintro ⟨⟨⟨d₁, p₁⟩, hv₁⟩, i₁⟩ _ ⟨⟨⟨d₂, p₂⟩, hv₂⟩, i₂⟩ _ heq
    have hd1 : d₁.1 = h - j := by
      have hvh : h - d₁.1 = j := mem_nodesAtHeight_iff.1 hv₁
      have := d₁.2; omega
    have hd2 : d₂.1 = h - j := by
      have hvh : h - d₂.1 = j := mem_nodesAtHeight_iff.1 hv₂
      have := d₂.2; omega
    have hd_eq : d₁ = d₂ := Fin.ext (hd1.trans hd2.symm)
    subst hd_eq
    have hchild := heq
    rw [childNode_eq, childNode_eq] at hchild
    have hfn : Fin.snoc (α := fun _ ↦ Fin Δ) p₁ i₁ = Fin.snoc (α := fun _ ↦ Fin Δ) p₂ i₂ := by
      rcases Sigma.mk.inj_iff.1 hchild with ⟨_, h2⟩
      exact eq_of_heq h2
    have hp_eq : p₁ = p₂ := funext fun k ↦ by
      have hk := congrFun hfn k.castSucc
      simpa [Fin.snoc_castSucc] using hk
    have hi_eq : i₁ = i₂ := by
      have hlast := congrFun hfn (Fin.last d₁.1)
      simpa [Fin.snoc_last] using hlast
    subst hp_eq; subst hi_eq
    rfl
  · intro u hu
    have huh : h - u.1.1 = j - 1 := mem_nodesAtHeight_iff.1 hu
    have hu_le : u.1.1 ≤ h := Nat.le_of_lt_succ u.1.2
    have hu_pos : 1 ≤ u.1.1 := by omega
    let v : HSTNode Δ h :=
      ⟨⟨u.1.1 - 1, by omega⟩, fun k ↦ u.2 ⟨k.1, by have hk : k.1 < u.1.1 - 1 := k.2; omega⟩⟩
    have hv_mem : v ∈ nodesAtHeight Δ h j := by
      rw [mem_nodesAtHeight_iff]
      change h - (u.1.1 - 1) = j
      omega
    let i : Fin Δ := u.2 ⟨u.1.1 - 1, by omega⟩
    refine ⟨(⟨v, hv_mem⟩, i), Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    rw [childNode_eq]
    have hlen : v.1.1 + 1 = u.1.1 := by dsimp [v]; omega
    refine Sigma.ext (Fin.ext hlen) ?_
    refine Function.hfunext (congrArg Fin hlen) fun a b ↦ ?_
    have hval_eq : ∀ {m k : ℕ} (hmk : m = k) (x : Fin m) (y : Fin k), HEq x y → x.1 = y.1 := by
      rintro m _ rfl x y hxy; rw [eq_of_heq hxy]
    refine Fin.lastCases (fun hab ↦ ?_) (fun r hab ↦ ?_) a
    · have hab_val : (Fin.last v.1.1).1 = b.1 := hval_eq hlen (Fin.last v.1.1) b hab
      have hb : b = ⟨u.1.1 - 1, by omega⟩ := Fin.ext hab_val.symm
      rw [hb]
      exact heq_of_eq (by simp [Fin.snoc_last, i])
    · have hab_val : r.castSucc.1 = b.1 := hval_eq hlen r.castSucc b hab
      have hr_lt : r.1 < u.1.1 - 1 := r.2
      have hb : b = ⟨r.1, by omega⟩ := Fin.ext hab_val.symm
      rw [hb]
      exact heq_of_eq (by simp [Fin.snoc_castSucc, v])
  · intro _ _; rfl

private lemma sum_childSurplus_sq_le {Δ h n j : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (hj1 : 1 ≤ j) (hjh : j ≤ h) (S R : Fin n → HSTLeaf Δ h α hα) :
    ∑ v ∈ nodesAtHeight Δ h j, (childSurplus S R v : ℝ) ^ 2 ≤
      (Δ : ℝ) * ∑ u ∈ nodesAtHeight Δ h (j - 1),
        ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 := by
  have h1 : ∀ v ∈ nodesAtHeight Δ h j,
      (childSurplus S R v : ℝ) ^ 2 ≤
        (Δ : ℝ) * (if hv : v.1.1 < h then
          ∑ i : Fin Δ,
            ((requestCount R (childNode v hv i) : ℝ) - (serverCount S (childNode v hv i) : ℝ)) ^ 2
        else 0) := by
    intro v hv
    have hvh : h - v.1.1 = j := mem_nodesAtHeight_iff.1 hv
    have hv_lt : v.1.1 < h := by have := v.1.2; omega
    simp only [hv_lt, ↓reduceDIte]
    rw [childSurplus_eq S R v hv_lt, Nat.cast_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Δ))
      (fun _ ↦ (1 : ℝ))
      (fun i ↦ ((requestCount R (childNode v hv_lt i) -
        serverCount S (childNode v hv_lt i) : ℕ) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    set a := requestCount R (childNode v hv_lt i)
    set b := serverCount S (childNode v hv_lt i)
    by_cases hle : b ≤ a
    · rw [Nat.cast_sub hle]
    · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero, zero_pow (by norm_num)]
      exact sq_nonneg _
  calc
    ∑ v ∈ nodesAtHeight Δ h j, (childSurplus S R v : ℝ) ^ 2
      ≤ ∑ v ∈ nodesAtHeight Δ h j,
          (Δ : ℝ) * (if hv : v.1.1 < h then
            ∑ i : Fin Δ,
              ((requestCount R (childNode v hv i) : ℝ) -
                (serverCount S (childNode v hv i) : ℝ)) ^ 2
          else 0) := Finset.sum_le_sum h1
    _ = (Δ : ℝ) * ∑ v ∈ nodesAtHeight Δ h j,
          (if hv : v.1.1 < h then
            ∑ i : Fin Δ,
              ((requestCount R (childNode v hv i) : ℝ) -
                (serverCount S (childNode v hv i) : ℝ)) ^ 2
          else 0) := by rw [← Finset.mul_sum]
    _ = (Δ : ℝ) * ∑ u ∈ nodesAtHeight Δ h (j - 1),
          ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 := by
        rw [sum_childNode_eq_nodesAtHeight hj1 hjh
          (fun u ↦ ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2)]

private lemma integral_sqrt_le_sqrt_integral {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫ x, Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hsum_w : ∑ x : X, μ.real {x} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset X) : Set X)
        (fun x : X ↦ ({x} : Set X)) := by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.2 hxy
    have hunion : (⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X)) = Set.univ := by
      ext x; simp
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      hunion, probReal_univ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x ↦ Real.sqrt (μ.real {x})) (fun x ↦ Real.sqrt (μ.real {x} * f x))
  have hlhs : ∑ x : X, Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {x} * f x) =
      ∑ x : X, μ.real {x} * Real.sqrt (f x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.sqrt_mul measureReal_nonneg, ← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
  have hrhs1 : ∑ x : X, Real.sqrt (μ.real {x}) ^ 2 = 1 := by
    rw [← hsum_w]
    refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt measureReal_nonneg
  have hrhs2 : ∑ x : X, Real.sqrt (μ.real {x} * f x) ^ 2 = ∑ x : X, μ.real {x} * f x := by
    refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg measureReal_nonneg (hf x))
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hint_nn : 0 ≤ ∑ x : X, μ.real {x} * f x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg (hf x)
  exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hint_nn]) (Real.sqrt_nonneg _)

private lemma integral_sq_sub_iid {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    ∫ S, (∫ R, (f R - f S) ^ 2 ∂μ) ∂μ = 2 * variance f μ := by
  set m : ℝ := ∫ R, f R ∂μ
  have hm0 : ∫ R, (f R - m) ∂μ = 0 := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul, sub_self]
  have hexp : ∀ S R : X, (f R - f S) ^ 2 =
      (f R - m) ^ 2 + (f S - m) ^ 2 - 2 * (f S - m) * (f R - m) := fun S R ↦ by ring
  have hinner : ∀ S : X, ∫ R, (f R - f S) ^ 2 ∂μ =
      (∫ R, (f R - m) ^ 2 ∂μ) + (f S - m) ^ 2 := by
    intro S
    simp_rw [hexp S]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul,
      integral_const_mul, hm0, mul_zero, sub_zero]
  simp_rw [hinner]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul,
    ← two_mul, variance_eq_integral (measurable_of_countable _).aemeasurable]

private lemma sum_subtreeExpected_nodesAtHeight {Δ h n : ℕ} {α : ℝ} {hα : 1 ≤ α}
    (D : Fin n → Measure (HSTLeaf Δ h α hα)) [∀ i, IsProbabilityMeasure (D i)]
    {j : ℕ} (hj : j ≤ h) :
    ∑ u ∈ nodesAtHeight Δ h j, subtreeExpected D u = (n : ℝ) := by
  simp_rw [subtreeExpected_eq]
  rw [Finset.sum_comm]
  have hprob_one : ∀ i : Fin n, ∑ u ∈ nodesAtHeight Δ h j, subtreeProb (D i) u = 1 := by
    intro i
    simp_rw [subtreeProb_eq]
    have hdisj : Set.PairwiseDisjoint (↑(nodesAtHeight Δ h j) : Set (HSTNode Δ h))
        (fun u : HSTNode Δ h ↦ {x : HSTLeaf Δ h α hα | u.inSubtree x}) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 := HSTNode.inSubtree_iff_eq_ancestor.1 hx₁
      have h2 := HSTNode.inSubtree_iff_eq_ancestor.1 hx₂
      have hh1 : u₁.height = j := mem_nodesAtHeight_iff.1 hu₁
      have hh2 : u₂.height = j := mem_nodesAtHeight_iff.1 hu₂
      have heq_anc : x.ancestor u₁.height u₁.height_le = x.ancestor u₂.height u₂.height_le := by
        simp only [hh1, hh2]
      exact hne (h1.symm.trans (heq_anc.trans h2))
    have hunion : (⋃ u ∈ nodesAtHeight Δ h j,
        {x : HSTLeaf Δ h α hα | u.inSubtree x}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨x.ancestor j hj, mem_nodesAtHeight_iff.2 (x.ancestor_height j hj),
        HSTLeaf.ancestor_inSubtree x j hj⟩
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ trivial), hunion, probReal_univ]
  simp [hprob_one]

/-! ### Main Theorem (`thm:cost-bbgn`) -/

/-- **Theorem `thm:cost-bbgn`** (`main.tex` lines 609–615):
for any `Δ`-ary `α`-HST metric with height `h`, `α ≥ 2`, and `Δ^(h - 1) ≤ n / 2`, and any product
distribution `D = ∏_{i=1}^n D_i` on `HSTLeaf Δ h α _`,
`cost(BBGN; D, D) ≤ 12 √2 · √n · ∑_{j=1}^h (√(Δ^{h-j+1}) / α^{h-j}) · log_2(n / Δ^{h-j})`. -/
theorem cost_bbgn {Δ h n : ℕ} {α : ℝ} (hα2 : 2 ≤ α)
    (hcap : ((Δ ^ (h - 1) : ℕ) : ℝ) ≤ (n : ℝ) / 2)
    (D : Fin n → Measure (HSTLeaf Δ h α (by linarith)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := Δ) (h := h) (hα := by linarith) n) (Measure.pi D) ≤
      12 * Real.sqrt 2 * Real.sqrt n *
        ∑ j ∈ Finset.Icc 1 h,
          (Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) / α ^ (h - j)) *
            Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) := by
  have hα1 : 1 ≤ α := by linarith
  set μ := Measure.pi D
  -- Handle `h = 0` directly: `Icc 1 0 = ∅` and `bbgn_worst_bound` gives `algCost ≤ 0`.
  by_cases hh0 : h = 0
  · subst hh0
    have hzero : ∀ S R : Fin n → HSTLeaf Δ 0 α hα1,
        algCost (bbgnAlg (Δ := Δ) (h := 0) (hα := hα1) n) S R ≤ 0 := by
      intro S R
      have hb := bbgn_worst_bound (Δ := Δ) (h := 0) (hα := hα1) hα2 S R
      simpa using hb
    have hle0 : expAlgCostBoth (bbgnAlg (Δ := Δ) (h := 0) (hα := hα1) n) μ ≤ 0 := by
      rw [expAlgCostBoth_eq]
      calc
        ∫ S, expAlgCost (bbgnAlg n) S μ ∂μ
          ≤ ∫ _S, (0 : ℝ) ∂μ :=
            integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
              rw [expAlgCost_eq]
              exact (integral_mono Integrable.of_finite Integrable.of_finite (hzero S)).trans
                (by simp)
        _ = 0 := by simp
    simpa using hle0
  -- Handle `Δ = 0` with `h ≥ 1`: `HSTLeaf 0 h α hα1` is empty, forcing `n = 0`.
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    have hn0 : n = 0 := by
      by_contra hne
      have h0 : 0 < n := Nat.pos_of_ne_zero hne
      have hne_leaf : Nonempty (HSTLeaf 0 h α hα1) := by
        by_contra hemp
        have hu : (Set.univ : Set (HSTLeaf 0 h α hα1)) = ∅ := by
          ext x; exact absurd ⟨x⟩ hemp
        have h1 : D ⟨0, h0⟩ Set.univ = 1 := measure_univ
        rw [hu, measure_empty] at h1
        exact zero_ne_one h1
      rcases hne_leaf with ⟨x⟩
      exact Fin.elim0 (x.coords ⟨0, Nat.pos_of_ne_zero hh0⟩)
    subst hn0
    have hzero : ∀ S R : Fin 0 → HSTLeaf 0 h α hα1,
        algCost (bbgnAlg (Δ := 0) (h := h) (hα := hα1) 0) S R ≤ 0 := by
      intro S R
      have hb := bbgn_worst_bound (Δ := 0) (h := h) (hα := hα1) hα2 S R
      have hrhs : ∀ j ∈ Finset.Icc 1 h,
          ∑ v ∈ (nodesAtHeight 0 h j).filter (fun v ↦ 1 ≤ serverCount S v),
            Real.logb 2 (4 * (serverCount S v : ℝ)) * (childSurplus S R v : ℝ) = 0 := by
        intro j _
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have h1 : 1 ≤ serverCount S v := (Finset.mem_filter.1 hv).2
        rw [serverCount_eq_card] at h1
        have h0 : (Finset.univ.filter (fun i : Fin 0 ↦ v.inSubtree (S i))).card = 0 := by simp
        omega
      simp only [Finset.sum_congr rfl fun j hj ↦ congrArg _ (hrhs j hj), mul_zero,
        Finset.sum_const_zero] at hb
      exact hb
    have hle0 : expAlgCostBoth (bbgnAlg (Δ := 0) (h := h) (hα := hα1) 0) μ ≤ 0 := by
      rw [expAlgCostBoth_eq]
      calc
        ∫ S, expAlgCost (bbgnAlg 0) S μ ∂μ
          ≤ ∫ _S, (0 : ℝ) ∂μ :=
            integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
              rw [expAlgCost_eq]
              exact (integral_mono Integrable.of_finite Integrable.of_finite (hzero S)).trans
                (by simp)
        _ = 0 := by simp
    simpa using hle0
  -- Main case: `1 ≤ h` and `1 ≤ Δ`.
  have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
  have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
  -- Step 1: For every `(S, R)` and every `j ∈ Icc 1 h`, bound the height-`j` sum deterministically.
  have hlevel_det : ∀ j ∈ Finset.Icc 1 h, ∀ S R : Fin n → HSTLeaf Δ h α hα1,
      ∑ v ∈ (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v),
          Real.logb 2 (4 * (serverCount S v : ℝ)) * (childSurplus S R v : ℝ) ≤
        3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
          Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) *
          Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) := by
    intro j hj S R
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hjh : j ≤ h := (Finset.mem_Icc.1 hj).2
    set Vpos := (nodesAtHeight Δ h j).filter (fun v ↦ 1 ≤ serverCount S v)
    have hpow_le_nat : Δ ^ (h - j) ≤ Δ ^ (h - 1) := Nat.pow_le_pow_right hΔ1 (by omega)
    have hpow_pos_nat : 1 ≤ Δ ^ (h - j) := Nat.one_le_pow _ _ hΔ1
    have hpow_pos : (0 : ℝ) < ((Δ ^ (h - j) : ℕ) : ℝ) := by exact_mod_cast hpow_pos_nat
    have hpow_le : ((Δ ^ (h - j) : ℕ) : ℝ) ≤ (n : ℝ) / 2 :=
      (Nat.cast_le.2 hpow_le_nat).trans hcap
    have hratio_ge2 : (2 : ℝ) ≤ (n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpow_pos]
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hratio_ge2
    have hlog4_le :
        Real.logb 2 (4 * (n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) ≤
          3 * Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) := by
      rw [mul_div_assoc, Real.logb_mul (by norm_num) (by positivity)]
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Vpos
      (fun v ↦ Real.logb 2 (4 * (serverCount S v : ℝ)))
      (fun v ↦ (childSurplus S R v : ℝ))
    have hfac1 : ∑ v ∈ Vpos, (Real.logb 2 (4 * (serverCount S v : ℝ))) ^ 2 ≤
        ((Δ ^ (h - j) : ℕ) : ℝ) *
          (3 * Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ))) ^ 2 := by
      refine (sum_sq_logb_four_serverCount_le hΔ1 hj1 hjh hcap S).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
      have hnn : 0 ≤ Real.logb 2 (4 * (n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by
          rw [le_div_iff₀ hpow_pos]; linarith)
      nlinarith
    have hfac2 : ∑ v ∈ Vpos, (childSurplus S R v : ℝ) ^ 2 ≤
        (Δ : ℝ) * ∑ u ∈ nodesAtHeight Δ h (j - 1),
          ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 := by
      have hsub : ∑ v ∈ Vpos, (childSurplus S R v : ℝ) ^ 2 ≤
          ∑ v ∈ nodesAtHeight Δ h j, (childSurplus S R v : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ sq_nonneg _)
      exact hsub.trans (sum_childSurplus_sq_le hj1 hjh S R)
    have hsq_le :
        (∑ v ∈ Vpos, Real.logb 2 (4 * (serverCount S v : ℝ)) * (childSurplus S R v : ℝ)) ^ 2 ≤
          (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
            Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) *
            Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2)) ^ 2 := by
      have hprod := mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      have hrhs_eq :
          (((Δ ^ (h - j) : ℕ) : ℝ) *
              (3 * Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ))) ^ 2) *
            ((Δ : ℝ) * ∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) =
          (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
            Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) *
            Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2)) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hpow_succ : ((Δ ^ (h - j + 1) : ℕ) : ℝ) = ((Δ ^ (h - j) : ℕ) : ℝ) * (Δ : ℝ) := by
          rw [pow_succ, Nat.cast_mul]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt hsum_nn, hpow_succ]
        ring
      exact (hcs.trans hprod).trans (le_of_eq hrhs_eq)
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- Step 2: For each `j ∈ Icc 1 h`, bound the expected root-sum by `√2 * √n`.
  have hlevel_exp : ∀ j ∈ Finset.Icc 1 h,
      ∫ S, (∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
          ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ ≤
        Real.sqrt 2 * Real.sqrt n := by
    intro j hj
    have hjh : j ≤ h := (Finset.mem_Icc.1 hj).2
    have hsq_u : ∀ u : HSTNode Δ h,
        ∫ S, (∫ R, ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 ∂μ) ∂μ ≤
          2 * subtreeExpected D u := by
      intro u
      have hrew : ∀ S R : Fin n → HSTLeaf Δ h α hα1,
          ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 =
            ((requestCount R u : ℝ) - (requestCount S u : ℝ)) ^ 2 := by
        intro S R; rw [serverCount_eq_requestCount]
      simp_rw [hrew]
      rw [integral_sq_sub_iid μ (fun R ↦ (requestCount R u : ℝ))]
      set p : Fin n → unitInterval := fun i ↦
        ⟨(D i).real {x : HSTLeaf Δ h α hα1 | u.inSubtree x}, by simp⟩
      have hlaw : HasLaw (fun R : Fin n → HSTLeaf Δ h α hα1 ↦ requestCount R u)
          (poissonBinomialMeasure p) μ := by
        have h := hasLaw_card_filter_mem_pi D
          (s := fun _ ↦ {x : HSTLeaf Δ h α hα1 | u.inSubtree x}) (fun _ ↦ trivial)
        simpa [requestCount_eq_card] using h
      have hmap : μ.map (fun R : Fin n → HSTLeaf Δ h α hα1 ↦ (requestCount R u : ℝ)) =
          (poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ) := by
        rw [← hlaw.map_eq, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        rfl
      have hvar : variance (fun R : Fin n → HSTLeaf Δ h α hα1 ↦ (requestCount R u : ℝ)) μ =
          ∑ i : Fin n, (p i : ℝ) * (1 - (p i : ℝ)) := by
        calc
          variance (fun R : Fin n → HSTLeaf Δ h α hα1 ↦ (requestCount R u : ℝ)) μ
            = variance id (μ.map (fun R ↦ (requestCount R u : ℝ))) :=
              (variance_map measurable_id.aemeasurable
                (measurable_of_countable _).aemeasurable).symm
          _ = variance id ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) := by rw [hmap]
          _ = ∑ i : Fin n, (p i : ℝ) * (1 - (p i : ℝ)) :=
              variance_id_map_cast_poissonBinomialMeasure p
      rw [hvar, subtreeExpected_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
      rw [subtreeProb_eq]
      have hp0 : (0 : ℝ) ≤ (p i : ℝ) := (p i).2.1
      have hp1 : (p i : ℝ) ≤ 1 := (p i).2.2
      nlinarith
    have hinner_jensen : ∀ S : Fin n → HSTLeaf Δ h α hα1,
        ∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ ≤
          Real.sqrt (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) := by
      intro S
      exact integral_sqrt_le_sqrt_integral μ _
        (fun R ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have houter_jensen :
        ∫ S, Real.sqrt (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ ≤
          Real.sqrt (∫ S, (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ) :=
      integral_sqrt_le_sqrt_integral μ _
        (fun S ↦ integral_nonneg fun R ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_int :
        ∫ S, (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ ≤
          2 * (n : ℝ) := by
      have hcomm : ∀ S : Fin n → HSTLeaf Δ h α hα1,
          ∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ =
            ∑ u ∈ nodesAtHeight Δ h (j - 1),
              ∫ R, ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 ∂μ :=
        fun S ↦ integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)
      simp_rw [hcomm]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      calc
        ∑ u ∈ nodesAtHeight Δ h (j - 1),
            ∫ S, (∫ R, ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2 ∂μ) ∂μ
          ≤ ∑ u ∈ nodesAtHeight Δ h (j - 1), 2 * subtreeExpected D u :=
            Finset.sum_le_sum fun u _ ↦ hsq_u u
        _ = 2 * ∑ u ∈ nodesAtHeight Δ h (j - 1), subtreeExpected D u := by
            rw [← Finset.mul_sum]
        _ = 2 * (n : ℝ) := by
            rw [sum_subtreeExpected_nodesAtHeight D (by omega)]
    calc
      ∫ S, (∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
          ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ
        ≤ ∫ S, Real.sqrt (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hinner_jensen
      _ ≤ Real.sqrt (∫ S, (∫ R, (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ) := houter_jensen
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hsum_int
      _ = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) (n : ℝ)
  -- Step 3: Integrate `bbgn_worst_bound` + `hlevel_det` and apply `hlevel_exp`.
  have hpointwise : ∀ S R : Fin n → HSTLeaf Δ h α hα1,
      algCost (bbgnAlg (Δ := Δ) (h := h) (hα := hα1) n) S R ≤
        4 * ∑ j ∈ Finset.Icc 1 h,
          (α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
          Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) := by
    intro S R
    refine (bbgn_worst_bound (Δ := Δ) (h := h) (hα := hα1) hα2 S R).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlevel_det j hj S R) (zpow_nonneg (by linarith) _)
  have hinner_int : ∀ S : Fin n → HSTLeaf Δ h α hα1,
      expAlgCost (bbgnAlg (Δ := Δ) (h := h) (hα := hα1) n) S μ ≤
        4 * ∑ j ∈ Finset.Icc 1 h,
          (α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
          ∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ := by
    intro S
    rw [expAlgCost_eq]
    calc
      ∫ R, algCost (bbgnAlg n) S R ∂μ
        ≤ ∫ R, 4 * ∑ j ∈ Finset.Icc 1 h,
            (α ^ ((j : ℤ) - (h : ℤ)) *
              (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
                Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
            Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite (hpointwise S)
      _ = 4 * ∑ j ∈ Finset.Icc 1 h,
            (α ^ ((j : ℤ) - (h : ℤ)) *
              (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
                Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
            ∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
              ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
  rw [expAlgCostBoth_eq]
  calc
    ∫ S, expAlgCost (bbgnAlg n) S μ ∂μ
      ≤ ∫ S, 4 * ∑ j ∈ Finset.Icc 1 h,
          (α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
          ∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hinner_int
    _ = 4 * ∑ j ∈ Finset.Icc 1 h,
          (α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
          ∫ S, (∫ R, Real.sqrt (∑ u ∈ nodesAtHeight Δ h (j - 1),
            ((requestCount R u : ℝ) - (serverCount S u : ℝ)) ^ 2) ∂μ) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
    _ ≤ 4 * ∑ j ∈ Finset.Icc 1 h,
          (α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)))) *
          (Real.sqrt 2 * Real.sqrt n) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjh : j ≤ h := (Finset.mem_Icc.1 hj).2
        have hpow_le_nat : Δ ^ (h - j) ≤ Δ ^ (h - 1) := Nat.pow_le_pow_right hΔ1 (by omega)
        have hpow_pos : (0 : ℝ) < ((Δ ^ (h - j) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow (h - j) Δ hΔ1
        have hpow_le : ((Δ ^ (h - j) : ℕ) : ℝ) ≤ (n : ℝ) / 2 :=
          (Nat.cast_le.2 hpow_le_nat).trans hcap
        have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) :=
          Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hpow_pos]; linarith)
        have hcoef_nn : 0 ≤ α ^ ((j : ℤ) - (h : ℤ)) *
            (3 * Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ))) :=
          mul_nonneg (zpow_nonneg (by linarith) _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hlevel_exp j hj) hcoef_nn
    _ = 12 * Real.sqrt 2 * Real.sqrt n *
          ∑ j ∈ Finset.Icc 1 h,
            (Real.sqrt ((Δ ^ (h - j + 1) : ℕ) : ℝ) / α ^ (h - j)) *
              Real.logb 2 ((n : ℝ) / ((Δ ^ (h - j) : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjh : j ≤ h := (Finset.mem_Icc.1 hj).2
        have hzpow : α ^ ((j : ℤ) - (h : ℤ)) = (α ^ (h - j))⁻¹ := by
          rw [show (j : ℤ) - (h : ℤ) = -((h - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        rw [hzpow, div_eq_mul_inv]
        ring

end BBGNMain

end Papers.arxiv_2510_20288
