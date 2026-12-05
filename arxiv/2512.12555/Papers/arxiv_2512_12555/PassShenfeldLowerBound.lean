module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.InfConvOptimality
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.PDE.HopfLax.Basic
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Subsolution
import TauCeti.Topology.Order.Interval

/-!
# Unconditional Lower Bound `mmotInfConvCost ≤ passShenfeldCost`

This module establishes the unconditional lower bound `C(μ₁, ..., μ_N) ≤ PS(μ₁, ..., μ_N)` for
the Pass–Shenfeld dynamical multi-marginal optimal transport problem with infimal convolution cost
`c(x₁, ..., x_N) = inf_{z ∈ E} ∑_{i=1}^N ‖x_i - z‖^q` (`1 ≤ q < ∞`) and diagonally supported
initial coupling `ω`, without invoking the external preprint `arXiv:2509.22494v2`:

* `lintegral_infConvCost_end_le_action_of_ae_diagonal`: any narrowly continuous solution `(γ, v)`
  of the continuity equation on `Fin N → E` starting on the diagonal satisfies
  `∫ c(x) dγ_1(x) ≤ ∫_0^1 ∫ c(v_t(x)) dγ_t(x) dt`.
* `mmotInfConvCost_le_lintegral_action_of_ae_diagonal`: `mmotInfConvCost q μ` is bounded above by
  the action of any admissible diagonal-start continuity-equation curve.
* `mmotInfConvCost_le_passShenfeldCost_of_ae_diagonal` and `mmotInfConvCost_le_passShenfeldCost`:
  unconditional lower bound `mmotInfConvCost q μ ≤ passShenfeldCost (infConvCost q) ω μ` for any
  diagonally supported initial measure `ω` (in particular `ω = (y ↦ (y, ..., y))_# ν`).

## Proof method

For `N = n + 1`, the shift-invariant cost `infConvCostReal q` factors through the linear
projection `p₀ : (Fin N → E) →L[ℝ] H₀` onto the sum-zero hyperplane `H₀ = {y | ∑ i, y i = 0}`.
On `H₀`, the reduced Lagrangian `L₀ y = infConvCostReal q y` is continuous, convex, symmetric,
nonnegative, and coercive (`‖y‖^q ≤ 2^(q + 1) * L₀ y`). Truncating `L₀` at level `M ≥ 0` and
running the Hopf–Lax flow backwards from `t = 1 - δ` yields a bounded continuous Hamilton–Jacobi
subsolution vanishing on `{0} × {diagonal}`, to which
`TauCeti.IsContinuityEquation.ofReal_integral_sub_integral_le_lintegral_of_add_smul_le` applies.
Sending `δ → 0⁺` via narrow continuity and `M → ∞` via monotone convergence completes the bound.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2512_12555

section HopfLaxCoercive

/-- Far-field bound for the Hopf–Lax functional of a coercive nonnegative Lagrangian `L` satisfying
`C * ‖w‖ ^ q ≤ L w` (`C > 0`, `1 ≤ q`). -/
private lemma le_add_lagrangian_of_far {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L φ : H → ℝ} {q C t₀ t m c : ℝ} {x₀ x y : H} (hq : 1 ≤ q) (hC : 0 < C)
    (hL : ∀ w, C * ‖w‖ ^ q ≤ L w) (hm' : ∀ z, m ≤ φ z)
    (ht : 0 < t) (hS : t ≤ 2 * t₀) (hx : ‖x - x₀‖ < 1)
    (hy : 2 + (|c - m| / C) * (2 * t₀) ^ (q - 1) < ‖y - x₀‖) :
    c ≤ φ y + t * L (t⁻¹ • (x - y)) := by
  have hD : 0 < (2 * t₀) ^ (q - 1) := Real.rpow_pos_of_pos (by linarith) _
  set D := (2 * t₀) ^ (q - 1)
  have hfar : 1 + (|c - m| / C) * D ≤ ‖x - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub y x x₀
    rw [norm_sub_rev y x] at this
    linarith
  have h1 : 1 ≤ ‖x - y‖ := le_trans (by nlinarith [div_nonneg (abs_nonneg (c - m)) hC.le]) hfar
  have hmax : t ^ (q - 1) ≤ D := Real.rpow_le_rpow ht.le hS (by linarith)
  have hpen : C * (‖x - y‖ ^ q / t ^ (q - 1)) ≤ t * L (t⁻¹ • (x - y)) := by
    have hnorm : ‖t⁻¹ • (x - y)‖ ^ q = ‖x - y‖ ^ q / t ^ q := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
        Real.mul_rpow (inv_nonneg.2 ht.le) (norm_nonneg _), Real.inv_rpow ht.le, inv_mul_eq_div]
    have htpow : t * (C * (‖x - y‖ ^ q / t ^ q)) = C * (‖x - y‖ ^ q / t ^ (q - 1)) := by
      rw [Real.rpow_sub_one ht.ne']
      field_simp
    calc C * (‖x - y‖ ^ q / t ^ (q - 1))
        = t * (C * (‖x - y‖ ^ q / t ^ q)) := htpow.symm
      _ = t * (C * ‖t⁻¹ • (x - y)‖ ^ q) := by rw [hnorm]
      _ ≤ t * L (t⁻¹ • (x - y)) := mul_le_mul_of_nonneg_left (hL _) ht.le
  calc c ≤ m + C * ((1 + (|c - m| / C) * D) / D) := by
        have h : C * ((1 + (|c - m| / C) * D) / D) = C / D + |c - m| := by field_simp
        rw [h]
        linarith [le_abs_self (c - m), div_pos hC hD]
    _ ≤ m + C * (‖x - y‖ ^ q / D) := by
        gcongr
        exact hfar.trans (Real.self_le_rpow_of_one_le h1 hq)
    _ ≤ m + C * (‖x - y‖ ^ q / t ^ (q - 1)) := by gcongr
    _ ≤ φ y + t * L (t⁻¹ • (x - y)) := by linarith [hm' y, hpen]

/-- Joint continuity of the Hopf–Lax functional on `{z | 0 < z.1}` for a continuous, coercive,
nonnegative Lagrangian on a proper normed space and a continuous bounded-below initial datum. -/
private lemma continuousOn_hopfLax_of_coercive {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {L φ : H → ℝ} {q C : ℝ}
    (hq : 1 ≤ q) (hC : 0 < C) (hL_cont : Continuous L) (hL_nonneg : ∀ w, 0 ≤ L w)
    (hL_coerc : ∀ w, C * ‖w‖ ^ q ≤ L w) (hφ_cont : Continuous φ) (hφb : BddBelow (range φ)) :
    ContinuousOn (fun z : ℝ × H ↦ TauCeti.hopfLax L φ z.1 z.2) {z | 0 < z.1} := by
  have hlsc : LowerSemicontinuousOn (fun z : ℝ × H ↦ TauCeti.hopfLax L φ z.1 z.2)
      {z | 0 < z.1} := by
    obtain ⟨m, hm⟩ := hφb
    have hm' (y : H) : m ≤ φ y := hm (mem_range_self y)
    rintro ⟨t₀, x₀⟩ (ht₀ : 0 < t₀) c hc
    obtain ⟨c', hcc', hc'⟩ := exists_between hc
    set τ := t₀ / 2
    set D := (2 * t₀) ^ (q - 1)
    set R := 2 + (|c' - m| / C) * D
    set F : ℝ × H → H → ℝ := fun z y ↦ φ y + max z.1 τ * L ((max z.1 τ)⁻¹ • (z.2 - y))
    have hτ : 0 < τ := half_pos ht₀
    have hu (z : ℝ × H) (hz : τ < z.1) :
        TauCeti.hopfLax L φ z.1 z.2 = ⨅ y, F z y := by
      simp only [TauCeti.hopfLax_def, F, max_eq_left hz.le]
    have hFb (z : ℝ × H) : BddBelow (range (F z)) :=
      ⟨m, forall_mem_range.2 fun y ↦ le_add_of_le_of_nonneg (hm' y)
        (mul_nonneg (le_max_of_le_right hτ.le) (hL_nonneg _))⟩
    have hF₀ (y : H) : c' < F (t₀, x₀) y := by
      have h : c' < TauCeti.hopfLax L φ t₀ x₀ := hc'
      rw [hu (t₀, x₀) (half_lt_self ht₀)] at h
      exact h.trans_le (ciInf_le (hFb _) y)
    have hFcont : Continuous (fun z : (ℝ × H) × H ↦ F z.1 z.2) := by
      have hmax : Continuous (fun z : (ℝ × H) × H ↦ max z.1.1 τ) :=
        (continuous_fst.comp continuous_fst).max continuous_const
      refine (hφ_cont.comp continuous_snd).add (hmax.mul (hL_cont.comp ?_))
      refine (hmax.inv₀ fun z ↦ (lt_max_of_lt_right hτ).ne').smul ?_
      exact (continuous_snd.comp continuous_fst).sub continuous_snd
    have hFlsc (y : H) :
        LowerSemicontinuousAt (fun z : (ℝ × H) × H ↦ F z.1 z.2) ((t₀, x₀), y) :=
      hFcont.continuousAt.lowerSemicontinuousAt
    have hK : ∀ᶠ z in 𝓝 (t₀, x₀), ∀ y ∈ Metric.closedBall x₀ R, c' < F z y :=
      (isCompact_closedBall x₀ R).eventually_forall_of_forall_eventually fun y _ ↦
        hFlsc y c' (hF₀ y)
    have hnear : ∀ᶠ z : ℝ × H in 𝓝 (t₀, x₀), (τ < z.1 ∧ z.1 < 2 * t₀) ∧ ‖z.2 - x₀‖ < 1 := by
      refine ((continuous_fst.tendsto (t₀, x₀)).eventually
        (Ioo_mem_nhds (half_lt_self ht₀ : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀))).and ?_
      simpa [← dist_eq_norm] using (continuous_snd.tendsto (t₀, x₀)).eventually
        (Metric.ball_mem_nhds x₀ one_pos)
    filter_upwards [nhdsWithin_le_nhds (hK.and hnear)] with z ⟨hzK, ⟨hτ', hS⟩, hx⟩
    rw [hu z hτ']
    refine hcc'.trans_le (le_ciInf fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall x₀ R
    · exact (hzK y hy).le
    rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    simp only [F, max_eq_left hτ'.le]
    exact le_add_lagrangian_of_far hq hC hL_coerc hm' (hτ.trans hτ') hS.le hx hy
  exact continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨hlsc,
    TauCeti.upperSemicontinuousOn_hopfLax hφb ⟨0, forall_mem_range.2 hL_nonneg⟩ hL_cont⟩

end HopfLaxCoercive

section SumZeroReduction

/-- The hyperplane `{y : Fin N → E | ∑ i, y i = 0}` on which `infConvCostReal q` is coercive. -/
private def zeroSumSubspace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    Submodule ℝ (Fin N → E) where
  carrier := {y | ∑ i : Fin N, y i = 0}
  add_mem' {a b} ha hb := by
    have ha' : ∑ i : Fin N, a i = 0 := ha
    have hb' : ∑ i : Fin N, b i = 0 := hb
    change ∑ i : Fin N, (a + b) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    have ha' : ∑ i : Fin N, a i = 0 := ha
    change ∑ i : Fin N, (c • a) i = 0
    simp only [Pi.smul_apply, ← Finset.smul_sum, ha', smul_zero]

/-- Continuous linear projection `x ↦ (x_i - N⁻¹ ∑_j x_j)_i` onto the sum-zero hyperplane. -/
private noncomputable def centerProj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    (Fin (n + 1) → E) →L[ℝ] zeroSumSubspace E (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨fun i ↦ x i - ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), x j, by
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        simp only [zeroSumSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1), smul_smul, mul_inv_cancel₀ hn, one_smul,
          sub_self]⟩
      map_add' := fun x y ↦ by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib, smul_add]
        abel
      map_smul' := fun r x ↦ by
        ext i
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, ← Finset.smul_sum,
          smul_sub, smul_comm r] }

private lemma centerProj_eq_zero_of_all_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {x : Fin (n + 1) → E}
    (hx : ∀ i j : Fin (n + 1), x i = x j) :
    centerProj E n x = 0 := by
  ext i
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hsum : ∑ j : Fin (n + 1), x j = ((n + 1 : ℕ) : ℝ) • x i := by
    calc ∑ j : Fin (n + 1), x j
        = ∑ _j : Fin (n + 1), x i := Finset.sum_congr rfl fun j _ ↦ hx j i
      _ = (n + 1) • x i := by simp
      _ = ((n + 1 : ℕ) : ℝ) • x i := (Nat.cast_smul_eq_nsmul ℝ (n + 1) (x i)).symm
  simp only [centerProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Submodule.coe_zero, Pi.zero_apply, hsum, smul_smul, inv_mul_cancel₀ hn,
    one_smul, sub_self]

private lemma infConvCostReal_centerProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (q : ℝ) (x : Fin (n + 1) → E) :
    infConvCostReal q ((centerProj E n x : zeroSumSubspace E (n + 1)) : Fin (n + 1) → E) =
      infConvCostReal q x :=
  infConvCostReal_sub_const q x (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), x j)

end SumZeroReduction

section LowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Subsolution estimate at time `1 - δ` (`0 < δ < 1/2`) for the `M`-truncated cost. -/
private lemma ofReal_integral_min_infConvCostReal_le_of_pos {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ : ℝ → FiniteMeasure (Fin (n + 1) → E)} {v : ℝ → (Fin (n + 1) → E) → (Fin (n + 1) → E)}
    (hcont : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin (n + 1) → E))) v 0 1)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hdiag : ∀ᵐ x ∂(γ 0 : Measure (Fin (n + 1) → E)), ∀ i j : Fin (n + 1), x i = x j)
    {M : ℝ} (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ < 1 / 2) :
    ENNReal.ofReal (∫ x, min (infConvCostReal q x) M ∂(γ (1 - δ) : Measure (Fin (n + 1) → E))) ≤
      ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin (n + 1) → E)) := by
  let H₀ := zeroSumSubspace E (n + 1)
  let p₀ := centerProj E n
  let L₀ : H₀ → ℝ := fun y ↦ infConvCostReal q (y : Fin (n + 1) → E)
  have hL₀_nonneg (y : H₀) : 0 ≤ L₀ y := infConvCostReal_nonneg q _
  have hL₀_zero : L₀ 0 = 0 := infConvCostReal_zero (zero_lt_one.trans_le hq).ne'
  have hL₀_neg (y : H₀) : L₀ (-y) = L₀ y := infConvCostReal_neg q _
  have hL₀_conv : ConvexOn ℝ univ L₀ :=
    (convexOn_infConvCostReal (E := E) hq).comp_linearMap H₀.subtype
  have hL₀_cont : Continuous L₀ :=
    (continuous_infConvCostReal (E := E) hq).comp continuous_subtype_val
  have hL₀_bdd : BddBelow (range L₀) := ⟨0, forall_mem_range.2 hL₀_nonneg⟩
  have hC : 0 < (2 : ℝ) ^ (-(q + 1)) := Real.rpow_pos_of_pos two_pos _
  have hL₀_coerc (y : H₀) : (2 : ℝ) ^ (-(q + 1)) * ‖y‖ ^ q ≤ L₀ y := by
    have hco := norm_rpow_le_infConvCostReal_of_sum_eq_zero (Nat.succ_pos n) hq y.2
    change ‖y‖ ^ q ≤ (2 : ℝ) ^ (q + 1) * L₀ y at hco
    rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    exact hco
  let φ : H₀ → ℝ := fun y ↦ min (L₀ y) M
  let g : H₀ → ℝ := fun y ↦ -φ y
  have hφ_nonneg (y : H₀) : 0 ≤ φ y := le_min (hL₀_nonneg y) hM
  have hφ_le_M (y : H₀) : φ y ≤ M := min_le_right _ _
  have hg_cont : Continuous g := (hL₀_cont.min continuous_const).neg
  have hgb : BddBelow (range g) := ⟨-M, forall_mem_range.2 fun y ↦ neg_le_neg (hφ_le_M y)⟩
  have hH_cont := continuousOn_hopfLax_of_coercive hq hC hL₀_cont hL₀_nonneg hL₀_coerc hg_cont hgb
  let W : ℝ × (Fin (n + 1) → E) → ℝ :=
    fun z ↦ -TauCeti.hopfLax L₀ g (max (1 - z.1) (δ / 4)) (p₀ z.2)
  have hW_cont : Continuous W :=
    (hH_cont.comp_continuous
      (f := fun z : ℝ × (Fin (n + 1) → E) ↦ (max (1 - z.1) (δ / 4), p₀ z.2))
      (((continuous_const.sub continuous_fst).max continuous_const).prodMk
        (p₀.continuous.comp continuous_snd))
      fun z ↦ lt_max_of_lt_right (div_pos hδ zero_lt_four)).neg
  have hW_bound (z : ℝ × (Fin (n + 1) → E)) : ‖W z‖ ≤ M := by
    have hlo : -M ≤ TauCeti.hopfLax L₀ g (max (1 - z.1) (δ / 4)) (p₀ z.2) := by
      simpa using TauCeti.add_mul_le_hopfLax (m := -M) (l := 0)
        (fun y ↦ neg_le_neg (hφ_le_M y)) hL₀_nonneg (le_max_of_le_right (by positivity)) (p₀ z.2)
    have hhi : TauCeti.hopfLax L₀ g (max (1 - z.1) (δ / 4)) (p₀ z.2) ≤ 0 := by
      have h1 := TauCeti.hopfLax_le_add_mul (t := max (1 - z.1) (δ / 4)) hgb hL₀_bdd
        (le_max_of_le_right (div_nonneg hδ.le zero_lt_four.le)) (p₀ z.2)
      rw [hL₀_zero, mul_zero, add_zero] at h1
      exact h1.trans (neg_nonpos.2 (hφ_nonneg _))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsub : ∀ w, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z : ℝ × (Fin (n + 1) → E),
      z.1 ∈ Ioo (0 - δ / 4) (1 - δ + δ / 4) →
      W (z + s • (1, w)) ≤ W z + s * infConvCostReal q w := by
    intro w
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 4)] with s hs z hz
    have h1_lt : δ / 4 < 1 - z.1 := by linarith [hz.2]
    have h2_lt : δ / 4 < 1 - (z.1 + s) := by linarith [hz.2, hs.2]
    have ht1 : max (1 - z.1) (δ / 4) = 1 - z.1 := max_eq_left h1_lt.le
    have ht2 : max (1 - (z.1 + s * 1)) (δ / 4) = 1 - z.1 - s := by
      rw [mul_one, max_eq_left (by linarith [hz.2, hs.2, hδ])]
      ring
    simp only [W, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ht1, ht2]
    have hHL := TauCeti.hopfLax_add_add_smul_le hgb hL₀_bdd hL₀_conv
      (by linarith [hz.2, hs.2, hδ]) hs.1.le (p₀ (z.2 + s • w)) (-p₀ w)
    have htime : 1 - z.1 - s + s = 1 - z.1 := by ring
    have hspace : p₀ (z.2 + s • w) + s • (-p₀ w) = p₀ z.2 := by
      rw [p₀.map_add, p₀.map_smul, smul_neg, add_neg_cancel_right]
    have hLw : L₀ (p₀ w) = infConvCostReal q w := infConvCostReal_centerProj q w
    rw [ht2, htime, hspace, hL₀_neg, hLw] at hHL
    linarith
  have hU := (hcont.mono le_rfl (by linarith : 1 - δ ≤
    1)).ofReal_integral_sub_integral_le_lintegral_of_add_smul_le
    (hγ.mono (Icc_subset_Icc_right (by linarith))) (by linarith : (0 : ℝ) ≤ 1 - δ)
    hW_cont.measurable hW_bound (ae_of_all _ fun _ ↦ hW_cont.continuousAt.upperSemicontinuousAt)
    (ae_of_all _ fun _ ↦ hW_cont.continuousAt.lowerSemicontinuousAt)
    (by positivity : (0 : ℝ) < δ / 4) (L := infConvCostReal q) hsub
  have hW0_ae : ∀ᵐ x ∂(γ 0 : Measure (Fin (n + 1) → E)), W (0, x) = 0 := by
    filter_upwards [hdiag] with x hx
    have hpx : p₀ x = 0 := centerProj_eq_zero_of_all_eq hx
    have ht0 : max (1 - (0 : ℝ)) (δ / 4) = 1 := by
      rw [sub_zero]
      exact max_eq_left (by linarith [hδ_half])
    simp only [W, hpx, ht0]
    have h0_eq : TauCeti.hopfLax L₀ g 1 0 = 0 := by
      refine le_antisymm ?_ (TauCeti.le_hopfLax fun y ↦ ?_)
      · have hle := TauCeti.hopfLax_le_add_mul hgb hL₀_bdd zero_le_one (0 : H₀)
        simpa [g, φ, hL₀_zero, min_eq_left hM] using hle
      · simp only [g, φ, inv_one, one_smul, zero_sub, hL₀_neg]
        linarith [min_le_left (L₀ y) M]
    rw [h0_eq, neg_zero]
  have hInt0 : ∫ x, W (0, x) ∂(γ 0 : Measure (Fin (n + 1) → E)) = 0 :=
    integral_eq_zero_of_ae hW0_ae
  have hIntEnd :
      ∫ x, min (infConvCostReal q x) M ∂(γ (1 - δ) : Measure (Fin (n + 1) → E)) ≤
        ∫ x, W (1 - δ, x) ∂(γ (1 - δ) : Measure (Fin (n + 1) → E)) := by
    have hf_int : Integrable (fun x ↦ min (infConvCostReal q x) M)
        (γ (1 - δ) : Measure (Fin (n + 1) → E)) :=
      Integrable.of_bound
        ((continuous_infConvCostReal hq).min continuous_const).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (infConvCostReal_nonneg q x) hM)]
          exact min_le_right _ _)
    have hW_int : Integrable (fun x ↦ W (1 - δ, x)) (γ (1 - δ) : Measure (Fin (n + 1) → E)) :=
      Integrable.of_bound (hW_cont.comp (Continuous.prodMk_right (1 - δ))).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ hW_bound (1 - δ, x))
    refine integral_mono hf_int hW_int fun x ↦ ?_
    have ht1 : max (1 - (1 - δ)) (δ / 4) = δ := by
      rw [sub_sub_cancel]
      exact max_eq_left (by linarith [hδ])
    simp only [W, ht1]
    have hle := TauCeti.hopfLax_le_add_mul hgb hL₀_bdd hδ.le (p₀ x)
    dsimp only [g] at hle
    rw [hL₀_zero, mul_zero, add_zero] at hle
    have hmin_eq : min (infConvCostReal q x) M = φ (p₀ x) := by
      dsimp only [φ, L₀]
      rw [infConvCostReal_centerProj]
    rw [hmin_eq]
    linarith
  refine (ENNReal.ofReal_le_ofReal (by linarith [hInt0, hIntEnd])).trans (hU.trans ?_)
  refine (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith : 1 - δ ≤ 1))).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ lintegral_congr fun x ↦ ?_
  exact (infConvCost_eq_ofReal_infConvCostReal (zero_lt_one.trans_le hq) (v t x)).symm

/-- Passing `δ → 0⁺` via narrow continuity yields the truncated cost bound at time `1`. -/
private lemma ofReal_integral_min_infConvCostReal_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ : ℝ → FiniteMeasure (Fin (n + 1) → E)} {v : ℝ → (Fin (n + 1) → E) → (Fin (n + 1) → E)}
    (hcont : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin (n + 1) → E))) v 0 1)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hdiag : ∀ᵐ x ∂(γ 0 : Measure (Fin (n + 1) → E)), ∀ i j : Fin (n + 1), x i = x j)
    {M : ℝ} (hM : 0 ≤ M) :
    ENNReal.ofReal (∫ x, min (infConvCostReal q x) M ∂(γ 1 : Measure (Fin (n + 1) → E))) ≤
      ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin (n + 1) → E)) := by
  let ψ : (Fin (n + 1) → E) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ min (infConvCostReal q x) M)
    ((continuous_infConvCostReal hq).min continuous_const) M fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (infConvCostReal_nonneg q x) hM)]
      exact min_le_right _ _
  have hlim : Tendsto
      (fun δ : ℝ ↦ ∫ x, min (infConvCostReal q x) M ∂(γ (1 - δ) : Measure (Fin (n + 1) → E)))
      (𝓝[>] 0)
      (𝓝 (∫ x, min (infConvCostReal q x) M ∂(γ 1 : Measure (Fin (n + 1) → E)))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
      ((hγ 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
        (TauCeti.tendsto_sub_nhdsGT_nhdsWithin_Icc zero_lt_one)) ψ
  refine le_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  exact ofReal_integral_min_infConvCostReal_le_of_pos hq hcont hγ hdiag hM hδ.1 hδ.2

/-- **Diagonal-start continuity-equation action lower bound**: for `1 ≤ q`, any narrowly
continuous solution `(γ, v)` of the continuity equation on `Fin N → E` starting on the diagonal
satisfies `∫ c(x) dγ_1(x) ≤ ∫_0^1 ∫ c(v_t(x)) dγ_t(x) dt`. -/
theorem lintegral_infConvCost_end_le_action_of_ae_diagonal {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ : ℝ → FiniteMeasure (Fin N → E)} {v : ℝ → (Fin N → E) → (Fin N → E)}
    (hcont : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin N → E))) v 0 1)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hdiag : ∀ᵐ x ∂(γ 0 : Measure (Fin N → E)), ∀ i j : Fin N, x i = x j) :
    ∫⁻ x, infConvCost q x ∂(γ 1 : Measure (Fin N → E)) ≤
      ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin N → E)) := by
  cases N with
  | zero =>
    have hzero (x : Fin 0 → E) : infConvCost q x = 0 := by simp [infConvCost_def]
    simp only [hzero, lintegral_zero, zero_le]
  | succ n =>
    have hstep (k : ℕ) :
        ∫⁻ x, ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ))
            ∂(γ 1 : Measure (Fin (n + 1) → E)) ≤
          ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin (n + 1) → E)) := by
      have hint : Integrable (fun x ↦ min (infConvCostReal q x) (k : ℝ))
          (γ 1 : Measure (Fin (n + 1) → E)) :=
        Integrable.of_bound
          ((continuous_infConvCostReal hq).min continuous_const).aestronglyMeasurable (k : ℝ)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (infConvCostReal_nonneg q x) k.cast_nonneg)]
            exact min_le_right _ _)
      have hnn : 0 ≤ᵐ[(γ 1 : Measure (Fin (n + 1) → E))]
          fun x ↦ min (infConvCostReal q x) (k : ℝ) :=
        ae_of_all _ fun x ↦ le_min (infConvCostReal_nonneg q x) k.cast_nonneg
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ofReal_integral_min_infConvCostReal_le hq hcont hγ hdiag k.cast_nonneg
    have hmeas (k : ℕ) :
        Measurable fun x : Fin (n + 1) → E ↦ ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_infConvCostReal hq).min continuous_const).measurable
    have hmono : Monotone fun k : ℕ ↦ fun x : Fin (n + 1) → E ↦
        ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ)) := fun k₁ k₂ hk₁₂ x ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hk₁₂))
    have hsup (x : Fin (n + 1) → E) :
        (⨆ k : ℕ, ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ))) = infConvCost q x := by
      rw [infConvCost_eq_ofReal_infConvCostReal (zero_lt_one.trans_le hq)]
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (infConvCostReal q x)
      exact le_iSup_of_le k (by rw [min_eq_left hk])
    calc ∫⁻ x, infConvCost q x ∂(γ 1 : Measure (Fin (n + 1) → E))
        = ∫⁻ x, ⨆ k : ℕ, ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ))
            ∂(γ 1 : Measure (Fin (n + 1) → E)) := lintegral_congr fun x ↦ (hsup x).symm
      _ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (min (infConvCostReal q x) (k : ℝ))
            ∂(γ 1 : Measure (Fin (n + 1) → E)) := lintegral_iSup hmeas hmono
      _ ≤ ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin (n + 1) → E)) :=
          iSup_le hstep

/-- For `1 ≤ q`, any admissible continuity-equation flow starting on the diagonal with terminal
marginals `μ` has action at least `mmotInfConvCost q μ`. -/
theorem mmotInfConvCost_le_lintegral_action_of_ae_diagonal {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {μ : Fin N → Measure E} {γ : ℝ → FiniteMeasure (Fin N → E)}
    {v : ℝ → (Fin N → E) → (Fin N → E)}
    (hcont : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin N → E))) v 0 1)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hdiag : ∀ᵐ x ∂(γ 0 : Measure (Fin N → E)), ∀ i j : Fin N, x i = x j)
    (hend : ∀ i, (γ 1 : Measure (Fin N → E)).map (Function.eval i) = μ i) :
    mmotInfConvCost q μ ≤
      ∫⁻ t in Ioo 0 1, ∫⁻ x, infConvCost q (v t x) ∂(γ t : Measure (Fin N → E)) := by
  rw [mmotInfConvCost_def]
  exact (iInf₂_le (γ 1 : Measure (Fin N → E)) ⟨hend⟩).trans
    (lintegral_infConvCost_end_le_action_of_ae_diagonal hq hcont hγ hdiag)

/-- **Unconditional Pass–Shenfeld lower bound for diagonally supported initial couplings**: for
any `1 ≤ q` and any initial measure `ω` supported almost everywhere on the diagonal,
`C(μ₁, ..., μ_N) ≤ PS(μ₁, ..., μ_N)` holds for the infimal convolution cost `infConvCost q`. -/
theorem mmotInfConvCost_le_passShenfeldCost_of_ae_diagonal {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (ω : Measure (Fin N → E)) (hω : ∀ᵐ x ∂ω, ∀ i j : Fin N, x i = x j)
    (μ : Fin N → Measure E) :
    mmotInfConvCost q μ ≤ passShenfeldCost (infConvCost q) ω μ := by
  rw [passShenfeldCost_def]
  refine le_iInf₂ fun γ v ↦ le_iInf fun hcont ↦ le_iInf fun hγ ↦
    le_iInf fun h0 ↦ le_iInf fun hend ↦ ?_
  have hdiag : ∀ᵐ x ∂(γ 0 : Measure (Fin N → E)), ∀ i j : Fin N, x i = x j := h0 ▸ hω
  exact mmotInfConvCost_le_lintegral_action_of_ae_diagonal hq hcont hγ hdiag hend

/-- **Unconditional Pass–Shenfeld lower bound**: for `1 ≤ q` and any reference measure `ν`,
`mmotInfConvCost q μ ≤ passShenfeldCost (infConvCost q) (ν.map fun y _ ↦ y) μ`. -/
theorem mmotInfConvCost_le_passShenfeldCost {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (ν : Measure E) (μ : Fin N → Measure E) :
    mmotInfConvCost q μ ≤ passShenfeldCost (infConvCost q) (ν.map fun y (_ : Fin N) ↦ y) μ :=
  mmotInfConvCost_le_passShenfeldCost_of_ae_diagonal hq _ (ae_diagonal_map_diagonal (N := N) ν) μ

/-- Convenience `ℝ≥0∞`-exponent form of `mmotInfConvCost_le_passShenfeldCost` for `1 ≤ p < ∞`. -/
theorem mmotInfConvCost_toReal_le_passShenfeldCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (ν : Measure E) (μ : Fin N → Measure E) :
    mmotInfConvCost p.toReal μ ≤
      passShenfeldCost (infConvCost p.toReal) (ν.map fun y (_ : Fin N) ↦ y) μ :=
  mmotInfConvCost_le_passShenfeldCost (by simpa using ENNReal.toReal_mono hp_top hp) ν μ

end LowerBound

end Papers.arxiv_2512_12555
