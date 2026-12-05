module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import Papers.arxiv_2510_04558.WindingProduct
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Meromorphicity, Poles, and the Quasi-Elliptic Function $\mathcal{W}(w, q)$

This module formalizes Assertion A(i) and equations (7)–(8) from Section 6 of Kyoji Saito's
preprint *Winding quotients for virtual period maps of rank 1* (`arXiv:2510.04558`, CC0 1.0).

## Main declarations

* `exhaustingDomain`, `windingVPlusTail`, `windingVPlusTail_compact_majoration`,
  `hasSumLocallyUniformlyOn_windingVPlusTail`: exhausting domains `𝒰_n` and compact-uniform
  convergence of the tail sums `(3)_n`.
* `differentiableOn_windingVPlus`, `differentiableOn_windingVMinus`, `differentiableOn_windingV`:
  joint two-variable holomorphy away from the pole divisors.
* `meromorphicOn_windingVPlus`, `meromorphicOn_windingVMinus`, `meromorphicOn_windingV`,
  `residue_windingV_pole`: fixed-`q` meromorphicity, simple poles, and residues `-q^(-m)`.
* `windingW`, `differentiableOn_windingW`, `meromorphicOn_windingW`, `residue_windingW_pole`:
  double-pole series `𝒲(w, q)`, holomorphy, meromorphicity, and residues `q^(-m)`.
* `windingW_eq_mul_deriv`, `windingW_mul_left`, `windingW_inv`: equations (7) and (8).

## Source correspondence

Formalizes Section 6, Assertion A(i) and equations (7)–(8), of
`WindMorphism12_5Final.tex` (lines 350–466).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2510_04558

/-! ### Private analytic helpers for power-geometric series and pole separation -/

private lemma one_sub_zpow_mul_zpow_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {m k : ℤ} (hmk : m ≠ k) : 1 - q ^ (-m) * q ^ k ≠ 0 := by
  intro h
  have h1 : q ^ (k - m) = 1 := by
    rw [← neg_add_eq_sub, zpow_add₀ hq0]; exact (sub_eq_zero.mp h).symm
  have hnorm : ‖q‖ ^ (k - m) = ‖q‖ ^ (0 : ℤ) := by rw [← norm_zpow, h1, norm_one, zpow_zero]
  exact hmk (by linarith [(zpow_right_inj₀ (norm_pos_iff.mpr hq0) hq.ne).mp hnorm])

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := fun h0 ↦ by
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hz; exact lt_irrefl 1 hz

private lemma norm_le_add_of_mem_ball {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.ball z₀ r) :
    ‖z‖ ≤ ‖z₀‖ + r := by
  have hd : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  rw [← sub_add_cancel z z₀]; linarith [norm_add_le (z - z₀) z₀]

private lemma norm_fderiv_mul_pow_le {w q : ℂ} {M ρ : ℝ} (m : ℕ)
    (hw : ‖w‖ ≤ M) (hq : ‖q‖ ≤ ρ) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) :
    ‖(q ^ m) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (w * (m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤
      ρ ^ m + M * (m : ℝ) * ρ ^ (m - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hfst := norm_fst_le v; have hsnd := norm_snd_le v
  calc ‖((q ^ m) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (w * (m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) v‖
      = ‖q ^ m * v.1 + w * (m : ℂ) * q ^ (m - 1) * v.2‖ := by simp [mul_assoc]
    _ ≤ ‖q‖ ^ m * ‖v.1‖ + ‖w‖ * (m : ℝ) * ‖q‖ ^ (m - 1) * ‖v.2‖ := by
      simpa [norm_mul, norm_pow] using norm_add_le (q ^ m * v.1) (w * (m : ℂ) * q ^ (m - 1) * v.2)
    _ ≤ ρ ^ m * ‖v‖ + M * (m : ℝ) * ρ ^ (m - 1) * ‖v‖ := by gcongr
    _ = (ρ ^ m + M * (m : ℝ) * ρ ^ (m - 1)) * ‖v‖ := by ring

private lemma hasFDerivAt_mul_pow (m : ℕ) (w q : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 * p.2 ^ m)
      ((q ^ m) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (w * (m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (w, q) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (w, q) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.2 ^ m)
      (((m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (w, q) := by
    simpa [nsmul_eq_mul] using
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (w, q))).pow m
  exact (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)

private lemma summable_coe_mul_pow_shift {M ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    Summable fun k : ℕ ↦ ρ ^ (k + N) + M * ((k + N : ℕ) : ℝ) * ρ ^ (k + N - 1) := by
  have hρn : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0] using hρ1
  have h0 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ n := by
    simpa [Nat.cast_add, Nat.cast_one, add_mul] using
      ((hasSum_coe_mul_geometric_of_norm_lt_one hρn).summable.add
        (summable_geometric_of_lt_one hρ0 hρ1))
  have hs2 : Summable fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using h0
  exact ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hρ0 hρ1)).add
    (by simpa [mul_assoc] using ((summable_nat_add_iff N).mpr hs2).mul_left M)

private lemma tsum_geom_succ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' k : ℕ, ρ ^ (k + 1) = ρ / (1 - ρ) := by
  rw [tsum_congr (fun k ↦ pow_succ' ρ k), tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1,
    div_eq_mul_inv]

/-! ### Assertion A(i): Exhausting domains and tail convergence for `(3)_n` -/

/-- The exhausting open domain
`𝒰_n := {(w, q) ∈ ℂ × 𝔻ˣ | ‖w‖ < ‖q‖⁻¹ ^ (n + 1)}` from Section 6. -/
def exhaustingDomain (n : ℕ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ‖p.1‖ < ‖p.2‖⁻¹ ^ (n + 1)}

theorem exhaustingDomain_def (n : ℕ) : exhaustingDomain n =
    {p : ℂ × ℂ | 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ‖p.1‖ < ‖p.2‖⁻¹ ^ (n + 1)} := by rfl

@[simp]
theorem mem_exhaustingDomain_iff {n : ℕ} {p : ℂ × ℂ} :
    p ∈ exhaustingDomain n ↔ 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ‖p.1‖ < ‖p.2‖⁻¹ ^ (n + 1) := by
  exact Iff.rfl

private lemma mem_exhaustingDomain_iff_mul_lt_one {n : ℕ} {p : ℂ × ℂ} :
    p ∈ exhaustingDomain n ↔ 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ‖p.1‖ * ‖p.2‖ ^ (n + 1) < 1 := by
  rw [mem_exhaustingDomain_iff]
  refine and_congr_right fun hq0 ↦ and_congr_right fun _ ↦ ?_
  rw [inv_pow, inv_eq_one_div, lt_div_iff₀ (pow_pos hq0 (n + 1))]

/-- Each exhausting domain `𝒰_n` is open in `ℂ × ℂ`. -/
theorem isOpen_exhaustingDomain (n : ℕ) : IsOpen (exhaustingDomain n) := by
  rw [show exhaustingDomain n = {p : ℂ × ℂ | 0 < ‖p.2‖} ∩
      ({p : ℂ × ℂ | ‖p.2‖ < 1} ∩ {p : ℂ × ℂ | ‖p.1‖ * ‖p.2‖ ^ (n + 1) < 1}) from
    Set.ext fun p ↦ by rw [mem_exhaustingDomain_iff_mul_lt_one]; rfl]
  exact (isOpen_lt continuous_const continuous_snd.norm).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_fst.norm.mul (continuous_snd.norm.pow (n + 1))) continuous_const))

/-- The exhausting domains form an increasing chain: `m ≤ n → 𝒰_m ⊆ 𝒰_n`. -/
theorem exhaustingDomain_mono {m n : ℕ} (hmn : m ≤ n) :
    exhaustingDomain m ⊆ exhaustingDomain n := fun _ hp ↦ by
  rw [mem_exhaustingDomain_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans_le
    (pow_le_pow_right₀ ((one_le_inv₀ hp.1).mpr hp.2.1.le) (Nat.add_le_add_right hmn 1))⟩

/-- The union of `𝒰_n` over `n ≥ 0` exhausts `ℂ × 𝔻ˣ`. -/
theorem iUnion_exhaustingDomain_eq :
    (⋃ n : ℕ, exhaustingDomain n) = Set.univ ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}) := by
  ext p
  simp only [Set.mem_iUnion, mem_exhaustingDomain_iff, Set.mem_prod, Set.mem_univ, Set.mem_sdiff,
    Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff, true_and, norm_pos_iff]
  refine ⟨fun ⟨_, h0, h1, _⟩ ↦ ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr h1)).comp
      (tendsto_add_atTop_nat 1)).eventually_gt_atTop ‖p.1‖)
  exact ⟨n, h0, h1, hn n le_rfl⟩

private lemma exists_exhaustingDomain {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ n : ℕ, (w, q) ∈ exhaustingDomain n := by
  have hp : (w, q) ∈ (Set.univ : Set ℂ) ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}) :=
    ⟨Set.mem_univ _, Metric.mem_ball.mpr (by simpa [dist_zero_right] using hq), hq0⟩
  rwa [← iUnion_exhaustingDomain_eq, Set.mem_iUnion] at hp

private def invExhaustingDomain (n : ℕ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ≠ 0 ∧ (p.1⁻¹, p.2) ∈ exhaustingDomain n}

private lemma isOpen_invExhaustingDomain (n : ℕ) : IsOpen (invExhaustingDomain n) := by
  rw [show invExhaustingDomain n = (({0}ᶜ : Set ℂ) ×ˢ Set.univ) ∩
      ((fun p : ℂ × ℂ ↦ (p.1⁻¹, p.2)) ⁻¹' exhaustingDomain n) from
    Set.ext fun p ↦ by simp [invExhaustingDomain]]
  exact ((continuousOn_fst.inv₀ (s := ({0}ᶜ : Set ℂ) ×ˢ Set.univ) fun _ hp ↦ hp.1).prodMk
    continuousOn_snd).isOpen_inter_preimage
      (isOpen_compl_singleton.prod isOpen_univ) (isOpen_exhaustingDomain n)

private lemma one_sub_mul_zpow_neg_ne_zero_of_lt {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) {m : ℕ}
    (hlt : ‖w⁻¹ * q ^ (m + 1)‖ < 1) : 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0 := by
  intro h0
  have h1 : w * q ^ (-(m + 1 : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
  have hpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hzw : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hinv : w⁻¹ * q ^ (m + 1) = 1 := by
    rw [hzw] at h1; field_simp [hw, hpow] at h1 ⊢; exact h1.symm
  rw [hinv, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma norm_inv_mul_pow_lt_one_of_mem_invExhaustingDomain {n : ℕ} {p : ℂ × ℂ}
    (hp : p ∈ invExhaustingDomain n) {m : ℕ} (hm : n ≤ m) :
    ‖p.1⁻¹ * p.2 ^ (m + 1)‖ < 1 := by
  obtain ⟨_, hq1, hmul⟩ := mem_exhaustingDomain_iff_mul_lt_one.mp hp.2
  rw [show m + 1 = (n + 1) + (m - n) by omega, pow_add, ← mul_assoc, norm_mul, norm_pow]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1.le))
    (by simpa only [norm_mul, norm_pow] using hmul)

private lemma norm_mul_pow_lt_one_of_mem_exhaustingDomain {n : ℕ} {p : ℂ × ℂ}
    (hp : p ∈ exhaustingDomain n) {m : ℕ} (hm : n + 1 ≤ m) :
    ‖p.1 * p.2 ^ m‖ < 1 := by
  obtain ⟨_, hq1, hmul⟩ := mem_exhaustingDomain_iff_mul_lt_one.mp hp
  rw [show m = (n + 1) + (m - (n + 1)) by omega, pow_add, ← mul_assoc, norm_mul, norm_pow]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1.le))
    (by simpa only [norm_mul, norm_pow] using hmul)

private lemma eventually_range {α : Type*} {F : Filter α} {P : ℕ → α → Prop}
    (n : ℕ) (h : ∀ m < n, ∀ᶠ x in F, P m x) :
    ∀ᶠ x in F, ∀ m ∈ Finset.range n, P m x := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ _ hm ↦ by simp at hm
  | succ k ih =>
    filter_upwards [ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h k (Nat.lt_succ_self k)] with
      x hxk hk m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hm) with hlt | rfl
    · exact hxk m (Finset.mem_range.mpr hlt)
    · exact hk

private lemma nhdsNE_one_sub_zpow_ne_zero (w : ℂ) {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) :
    ∀ᶠ z in 𝓝[≠] w, 1 - z * q ^ k ≠ 0 := by
  have hsub : ∀ z : ℂ, z ≠ q ^ (-k) → 1 - z * q ^ k ≠ 0 := fun z hz h0 ↦ hz (by
    have h1 : z * q ^ k = 1 := (sub_eq_zero.mp h0).symm
    calc z = (z * q ^ k) * q ^ (-k) := by
          rw [mul_assoc, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, mul_one]
      _ = q ^ (-k) := by rw [h1, one_mul])
  by_cases hw : w = q ^ (-k)
  · subst hw; filter_upwards [self_mem_nhdsWithin] with z hz; exact hsub z hz
  · filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw)] with z hz
    exact hsub z hz

private lemma eventually_nhds_prod_one_sub_zpow_neg_ne_zero {p : ℂ × ℂ} (hw : p.1 ≠ 0)
    (hq0 : 0 < ‖p.2‖) (hq1 : ‖p.2‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - p.1 * p.2 ^ (-(m + 1 : ℤ)) ≠ 0) :
    ∀ᶠ x in 𝓝 p, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ‖x.2‖ < 1 ∧
      ∀ m : ℕ, 1 - x.1 * x.2 ^ (-(m + 1 : ℤ)) ≠ 0 := by
  have hqne : p.2 ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hqne hq1 (w := p.1⁻¹)
  have hmem : invExhaustingDomain n ∈ 𝓝 p := (isOpen_invExhaustingDomain n).mem_nhds ⟨hw, hn⟩
  have hfin : ∀ᶠ x in 𝓝 p, ∀ m ∈ Finset.range n, 1 - x.1 * x.2 ^ (-(m + 1 : ℤ)) ≠ 0 :=
    eventually_range n fun m _ ↦ by
      have hc : ContinuousAt (fun x : ℂ × ℂ ↦ 1 - x.1 * x.2 ^ (-(m + 1 : ℤ))) p :=
        continuousAt_const.sub
          (continuousAt_fst.mul (continuousAt_snd.zpow₀ (-(m + 1 : ℤ)) (Or.inl hqne)))
      exact hc.eventually_ne (hdiv m)
  filter_upwards [hmem, hfin] with x hx hxf
  have hxq0 : x.2 ≠ 0 := norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hx.2).1
  have hxq1 : ‖x.2‖ < 1 := (mem_exhaustingDomain_iff.mp hx.2).2.1
  refine ⟨hx.1, hxq0, hxq1, fun m ↦ ?_⟩
  rcases lt_or_ge m n with hm | hm
  · exact hxf m (Finset.mem_range.mpr hm)
  · exact one_sub_mul_zpow_neg_ne_zero_of_lt hx.1 hxq0
      (norm_inv_mul_pow_lt_one_of_mem_invExhaustingDomain hx hm)

private lemma eventually_invExhausting_poles {F : Filter ℂ} {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hF : F ≤ 𝓝 w)
    (hfin : ∀ m : ℕ, ∀ᶠ z in F, 1 - z * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    ∀ᶠ z in F, z ≠ 0 ∧ ∀ m : ℕ, 1 - z * q ^ (-(m + 1 : ℤ)) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := w⁻¹)
  have hmem : {z : ℂ | (z, q) ∈ invExhaustingDomain n} ∈ F := hF
    (((isOpen_invExhaustingDomain n).preimage (continuous_id.prodMk continuous_const)).mem_nhds
      ⟨hw, hn⟩)
  filter_upwards [hmem, eventually_range n fun m _ ↦ hfin m] with z hz hzf
  refine ⟨hz.1, fun m ↦ ?_⟩
  rcases lt_or_ge m n with hm | hm
  · exact hzf m (Finset.mem_range.mpr hm)
  · exact one_sub_mul_zpow_neg_ne_zero_of_lt hz.1 hq0
      (norm_inv_mul_pow_lt_one_of_mem_invExhaustingDomain hz hm)

private lemma eventually_exhausting_poles {F : Filter ℂ} {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hF : F ≤ 𝓝 w) (hfin : ∀ m : ℕ, ∀ᶠ z in F, 1 - z * q ^ m ≠ 0) :
    ∀ᶠ z in F, ∀ m : ℕ, 1 - z * q ^ m ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := w)
  have hmem : {z : ℂ | (z, q) ∈ exhaustingDomain n} ∈ F := hF
    (((isOpen_exhaustingDomain n).preimage (continuous_id.prodMk continuous_const)).mem_nhds hn)
  filter_upwards [hmem, eventually_range (n + 1) fun m _ ↦ hfin m] with z hz hzf m
  rcases lt_or_ge m (n + 1) with hm | hm
  · exact hzf m (Finset.mem_range.mpr hm)
  · exact one_sub_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one_of_mem_exhaustingDomain hz hm)

private lemma eventually_bilateral_poles {F : Filter ℂ} {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hF : F ≤ 𝓝 w) (hpos : ∀ m : ℕ, ∀ᶠ z in F, 1 - z * q ^ m ≠ 0)
    (hneg : ∀ m : ℕ, ∀ᶠ z in F, 1 - z * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    ∀ᶠ z in F, z ≠ 0 ∧ ∀ m : ℤ, 1 - z * q ^ m ≠ 0 := by
  filter_upwards [eventually_exhausting_poles hq0 hq hF hpos,
    eventually_invExhausting_poles hw hq0 hq hF hneg] with z hzp ⟨hz0, hzn⟩
  refine ⟨hz0, fun m ↦ ?_⟩
  rcases m with k | k
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hzp k
  · exact hzn k

/-- Any `w ≠ 0` has a punctured neighborhood avoiding `w = 0` and all negative-power poles. -/
theorem eventually_nhdsNE_one_sub_zpow_neg_ne_zero {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 ∧ ∀ m : ℕ, 1 - z * q ^ (-(m + 1 : ℤ)) ≠ 0 :=
  eventually_invExhausting_poles hw hq0 hq nhdsWithin_le_nhds fun m ↦
    nhdsNE_one_sub_zpow_ne_zero w hq0 (-(m + 1 : ℤ))

/-- Any point `w ≠ 0` off the negative poles has a neighborhood avoiding `0` and all negative
poles. -/
theorem eventually_nhds_one_sub_zpow_neg_ne_zero {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ ∀ m : ℕ, 1 - z * q ^ (-(m + 1 : ℤ)) ≠ 0 :=
  eventually_invExhausting_poles hw hq0 hq le_rfl fun m ↦
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z * q ^ (-(m + 1 : ℤ))) w).eventually_ne
      (hdiv m)

/-- Any `w ≠ 0` has a punctured neighborhood avoiding `w = 0` and all bilateral poles
`1 - z q^m = 0` (`m ∈ ℤ`). -/
theorem eventually_nhdsNE_one_sub_zpow_ne_zero {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 ∧ ∀ m : ℤ, 1 - z * q ^ m ≠ 0 :=
  eventually_bilateral_poles hw hq0 hq nhdsWithin_le_nhds
    (fun m ↦ by simpa only [zpow_natCast] using nhdsNE_one_sub_zpow_ne_zero w hq0 (m : ℤ))
    (fun m ↦ nhdsNE_one_sub_zpow_ne_zero w hq0 (-(m + 1 : ℤ)))

/-- Any `w ≠ 0` off all bilateral poles has a neighborhood avoiding `w = 0` and all poles
`1 - z q^m = 0` (`m ∈ ℤ`). -/
theorem eventually_nhds_one_sub_zpow_ne_zero {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ ∀ m : ℤ, 1 - z * q ^ m ≠ 0 :=
  eventually_bilateral_poles hw hq0 hq le_rfl
    (fun m ↦ (by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z * q ^ m) w).eventually_ne
      (by simpa only [zpow_natCast] using hdiv (m : ℤ)))
    (fun m ↦ (by fun_prop :
        ContinuousAt (fun z : ℂ ↦ 1 - z * q ^ (-(m + 1 : ℤ))) w).eventually_ne
      (hdiv (-(m + 1 : ℤ))))

/-- The tail sum `(3)_n` of `𝒱_+(w, q)` obtained by omitting indices `m = 0, …, n`. -/
def windingVPlusTail (n : ℕ) (w q : ℂ) : ℂ :=
  ∑' k : ℕ, w * q ^ (k + n + 1) / (1 - w * q ^ (k + n + 1))

theorem windingVPlusTail_def (n : ℕ) (w q : ℂ) : windingVPlusTail n w q =
    ∑' k : ℕ, w * q ^ (k + n + 1) / (1 - w * q ^ (k + n + 1)) := by rfl

/-- Splitting `𝒱_+(w, q)` into its first `n + 1` rational terms plus the tail `(3)_n`. -/
theorem windingVPlus_eq_sum_add_tail {n : ℕ} {w q : ℂ} (hq : ‖q‖ < 1) :
    windingVPlus w q =
      (∑ m ∈ Finset.range (n + 1), w * q ^ m / (1 - w * q ^ m)) + windingVPlusTail n w q := by
  rw [windingVPlus_def, windingVPlusTail_def,
    ← (summable_windingVPlus (w := w) hq).sum_add_tsum_nat_add (n + 1)]
  congr 1

/-- Compact majoration bound (paper lines 420–421) for the tail `(3)_n` on any nonempty compact
`K ⊆ 𝒰_n`. -/
theorem windingVPlusTail_compact_majoration {n : ℕ} {K : Set (ℂ × ℂ)}
    (hKU : K ⊆ exhaustingDomain n) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C₀ C₁ ρ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ C₁ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ p ∈ K, ‖p.1 * p.2 ^ n‖ ≤ C₀ ∧ ‖p.1 * p.2 ^ (n + 1)‖ ≤ C₁ ∧ ‖p.2‖ ≤ ρ) ∧
      (∀ k : ℕ, ∀ p ∈ K,
        ‖p.1 * p.2 ^ (k + n + 1) / (1 - p.1 * p.2 ^ (k + n + 1))‖ ≤
          (C₀ / (1 - C₁)) * ρ ^ (k + 1)) ∧
      ∑' k : ℕ, (C₀ / (1 - C₁)) * ρ ^ (k + 1) = (C₀ / (1 - C₁)) * (ρ / (1 - ρ)) := by
  obtain ⟨p₀, _, hmax₀⟩ :=
    hK.exists_isMaxOn hne (continuousOn_fst.mul (continuousOn_snd.pow n)).norm
  obtain ⟨p₁, hp₁, hmax₁⟩ :=
    hK.exists_isMaxOn hne (continuousOn_fst.mul (continuousOn_snd.pow (n + 1))).norm
  obtain ⟨p₂, hp₂, hmax₂⟩ := hK.exists_isMaxOn hne continuousOn_snd.norm
  set C₀ := ‖p₀.1 * p₀.2 ^ n‖; set C₁ := ‖p₁.1 * p₁.2 ^ (n + 1)‖; set ρ := ‖p₂.2‖
  have hC₁1 : C₁ < 1 := by
    simpa [C₁, norm_mul, norm_pow] using (mem_exhaustingDomain_iff_mul_lt_one.mp (hKU hp₁)).2.2
  obtain ⟨hρ0, hρ1, _⟩ := mem_exhaustingDomain_iff.mp (hKU hp₂)
  refine ⟨C₀, C₁, ρ, norm_nonneg _, norm_nonneg _, hC₁1, hρ0, hρ1,
    fun p hp ↦ ⟨hmax₀ hp, hmax₁ hp, hmax₂ hp⟩, fun k p hp ↦ ?_,
    by rw [tsum_mul_left, tsum_geom_succ hρ0.le hρ1]⟩
  have hmul : ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ C₀ * ρ ^ (k + 1) := by
    rw [show k + n + 1 = n + (k + 1) by omega, pow_add, ← mul_assoc, norm_mul, norm_pow]
    exact mul_le_mul (hmax₀ hp) (pow_le_pow_left₀ (norm_nonneg _) (hmax₂ hp) _)
      (by positivity) (norm_nonneg _)
  have hleC₁ : ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ C₁ := by
    rw [show k + n + 1 = (n + 1) + k by omega, pow_add, ← mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_exhaustingDomain_iff.mp (hKU hp)).2.1.le)).trans (by simpa [C₁] using hmax₁ hp)
  have hden : 1 - C₁ ≤ ‖1 - p.1 * p.2 ^ (k + n + 1)‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (p.1 * p.2 ^ (k + n + 1)), (norm_one : ‖(1 : ℂ)‖ = 1)]
  rw [norm_div]
  exact (div_le_div₀ (by positivity) hmul (sub_pos.mpr hC₁1) hden).trans_eq (by ring)

/-- The tail sum `(3)_n` converges locally uniformly on `𝒰_n`. -/
theorem hasSumLocallyUniformlyOn_windingVPlusTail (n : ℕ) :
    HasSumLocallyUniformlyOn
      (fun (k : ℕ) (p : ℂ × ℂ) ↦ p.1 * p.2 ^ (k + n + 1) / (1 - p.1 * p.2 ^ (k + n + 1)))
      (fun p : ℂ × ℂ ↦ windingVPlusTail n p.1 p.2) (exhaustingDomain n) := by
  refine hasSumLocallyUniformlyOn_of_forall_compact (isOpen_exhaustingDomain n) fun K hKU hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hasSumUniformlyOn_iff_tendstoUniformlyOn, tendstoUniformlyOn_empty]
  obtain ⟨_, _, ρ, _, _, _, hρ0, hρ1, _, hbd, _⟩ :=
    windingVPlusTail_compact_majoration hKU hK hne
  exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0.le hρ1)).mul_left _) hbd)

private lemma polydisc_in_exhaustingDomain {n : ℕ} {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ exhaustingDomain n) :
    ∃ r M ρ θ : ℝ, 0 < r ∧ 0 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧
      (∀ p ∈ Metric.ball p₀.1 r ×ˢ Metric.ball p₀.2 r,
        ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ ρ ∧ M * ρ ^ (n + 1) = θ) ∧
      (∀ k : ℕ, ∀ p ∈ Metric.ball p₀.1 r ×ˢ Metric.ball p₀.2 r,
        ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ θ * ρ ^ k) ∧
      (∀ k : ℕ, ∀ p ∈ Metric.ball p₀.1 r ×ˢ Metric.ball p₀.2 r,
        1 - θ ≤ ‖1 - p.1 * p.2 ^ (k + n + 1)‖) := by
  obtain ⟨hq0, hq1, hmul⟩ := mem_exhaustingDomain_iff_mul_lt_one.mp hp₀
  let φ : ℝ → ℝ := fun t ↦ (‖p₀.1‖ + t) * (‖p₀.2‖ + t) ^ (n + 1)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (by fun_prop : ContinuousAt φ 0) (1 - φ 0)
    (sub_pos.mpr (by simpa [φ] using hmul))
  set r : ℝ := min (δ / 2) (min ((1 - ‖p₀.2‖) / 2) (‖p₀.2‖ / 2))
  have hr : 0 < r := lt_min (half_pos hδ0) (lt_min (half_pos (sub_pos.mpr hq1)) (half_pos hq0))
  set M := ‖p₀.1‖ + r; set ρ := ‖p₀.2‖ + r; set θ := M * ρ ^ (n + 1)
  have hM0 : 0 ≤ M := by positivity
  have hρpos : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    have hr1 : r ≤ (1 - ‖p₀.2‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ρ]; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    have hrd : r ≤ δ / 2 := min_le_left _ _
    have hlt := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith)
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hnorm_lt : ∀ k : ℕ, ∀ p ∈ Metric.ball p₀.1 r ×ˢ Metric.ball p₀.2 r,
      ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ θ * ρ ^ k := fun k p hp ↦ by
    rw [show k + n + 1 = (n + 1) + k by omega, pow_add, ← mul_assoc, norm_mul, norm_mul,
      norm_pow, norm_pow, show θ = M * ρ ^ (n + 1) from rfl]
    exact mul_le_mul (mul_le_mul (norm_le_add_of_mem_ball hp.1)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_add_of_mem_ball hp.2) _)
      (by positivity) hM0) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_add_of_mem_ball hp.2) _)
      (by positivity) (by positivity)
  refine ⟨r, M, ρ, θ, hr, hM0, hρpos, hρ1, hθ0, hθ1,
    fun p hp ↦ ⟨norm_le_add_of_mem_ball hp.1, norm_le_add_of_mem_ball hp.2, rfl⟩,
    hnorm_lt, fun k p hp ↦ ?_⟩
  have hle := (hnorm_lt k p hp).trans (mul_le_of_le_one_right hθ0 (pow_le_one₀ hρpos.le hρ1.le))
  linarith [norm_sub_norm_le (1 : ℂ) (p.1 * p.2 ^ (k + n + 1)), (norm_one : ‖(1 : ℂ)‖ = 1)]

private lemma differentiableOn_tail_comp {n : ℕ} (φ φ' : ℂ → ℂ)
    (hφ_diff : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt φ (φ' z) z)
    (B₀ B₁ : ℝ → ℝ) (hB₀ : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → 0 ≤ B₀ θ)
    (hB₁ : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → 0 ≤ B₁ θ)
    (hφ_bd : ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 → ∀ z : ℂ,
      ‖z‖ ≤ θ → 1 - θ ≤ ‖1 - z‖ → ‖φ z‖ ≤ B₀ θ * ‖z‖ ∧ ‖φ' z‖ ≤ B₁ θ) :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ ∑' k : ℕ, φ (p.1 * p.2 ^ (k + n + 1))) (exhaustingDomain n) := by
  intro p₀ hp₀
  obtain ⟨r, M, ρ, θ, hr, hM0, hρ0, hρ1, hθ0, hθ1, hs_bd, hnorm_lt, hden_ge⟩ :=
    polydisc_in_exhaustingDomain hp₀
  set s := Metric.ball p₀.1 r ×ˢ Metric.ball p₀.2 r
  have hp₀_s : p₀ ∈ s := ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hle_θ : ∀ k : ℕ, ∀ p ∈ s, ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ θ := fun k p hp ↦
    (hnorm_lt k p hp).trans (mul_le_of_le_one_right hθ0 (pow_le_one₀ hρ0.le hρ1.le))
  let g' : ℕ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun k p ↦
    φ' (p.1 * p.2 ^ (k + n + 1)) • ((p.2 ^ (k + n + 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (p.1 * ((k + n + 1 : ℕ) : ℂ) * p.2 ^ (k + n + 1 - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hg_fd : ∀ k : ℕ, ∀ p ∈ s, HasFDerivAt (fun p ↦ φ (p.1 * p.2 ^ (k + n + 1))) (g' k p) p :=
    fun k p hp ↦ (hφ_diff _ ((hle_θ k p hp).trans_lt hθ1)).comp_hasFDerivAt p
      (hasFDerivAt_mul_pow (k + n + 1) p.1 p.2)
  have hg'_bd : ∀ k : ℕ, ∀ p ∈ s, ‖g' k p‖ ≤
      B₁ θ * (ρ ^ (k + (n + 1)) + M * ((k + (n + 1) : ℕ) : ℝ) * ρ ^ (k + (n + 1) - 1)) := by
    intro k p hp; obtain ⟨hw, hq, _⟩ := hs_bd p hp
    rw [show g' k p = _ from rfl, norm_smul]
    refine mul_le_mul (hφ_bd hθ0 hθ1 _ (hle_θ k p hp) (hden_ge k p hp)).2 ?_
      (norm_nonneg _) (hB₁ θ hθ0 hθ1)
    simpa [Nat.add_assoc] using norm_fderiv_mul_pow_le (k + n + 1) hw hq hM0 hρ0.le
  have hg0 : Summable fun k : ℕ ↦ φ (p₀.1 * p₀.2 ^ (k + n + 1)) :=
    (((summable_geometric_of_lt_one hρ0.le hρ1).mul_left θ).mul_left (B₀ θ)).of_norm_bounded
      fun k ↦ (hφ_bd hθ0 hθ1 _ (hle_θ k p₀ hp₀_s) (hden_ge k p₀ hp₀_s)).1.trans
        (mul_le_mul_of_nonneg_left (hnorm_lt k p₀ hp₀_s) (hB₀ θ hθ0 hθ1))
  exact (hasFDerivAt_tsum_of_isPreconnected
    ((summable_coe_mul_pow_shift (M := M) hρ0.le hρ1 (n + 1)).mul_left (B₁ θ))
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((convex_ball p₀.1 r).isPreconnected.prod (convex_ball p₀.2 r).isPreconnected)
    hg_fd hg'_bd hp₀_s hg0 hp₀_s).differentiableAt.differentiableWithinAt

/-- The tail sum `(3)_n` is jointly holomorphic on `𝒰_n`. -/
theorem differentiableOn_windingVPlusTail (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingVPlusTail n p.1 p.2) (exhaustingDomain n) := by
  refine differentiableOn_tail_comp (fun z ↦ z / (1 - z)) (fun z ↦ ((1 - z) ^ 2)⁻¹)
    (fun z hz ↦ ?_) (fun θ ↦ (1 - θ)⁻¹) (fun θ ↦ (1 - θ)⁻¹ ^ 2)
    (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by positivity) fun {θ} _ h1 z _ hden ↦ ?_
  · have hne := one_sub_ne_zero_of_norm_lt_one hz
    exact (((hasDerivAt_id z).fun_div ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z))
      hne).congr_deriv (by simp only [id_eq]; field_simp [hne]; ring))
  · have hpos : 0 < 1 - θ := sub_pos.mpr h1
    refine ⟨?_, ?_⟩
    · rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg z) hpos hden).trans_eq
        (by rw [div_eq_inv_mul, mul_comm])
    rw [norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (lt_of_lt_of_le hpos hden) hpos).mpr hden) 2

/-- Cancellation identity at `w = 1` for `𝒱_-`:
`𝒱_-(w, q) = -𝒱_+(q w⁻¹, q)` for `w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`, away from negative poles. -/
theorem windingVMinus_eq_neg_windingVPlus_shift {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    windingVMinus w q = -windingVPlus (q * w⁻¹) q := by
  rw [windingVMinus_eq_tsum_inv hw hq0 hq hdiv, windingVPlus_def, ← tsum_neg]
  exact tsum_congr fun m ↦ by
    rw [neg_div, pow_succ', show q * w⁻¹ * q ^ m = w⁻¹ * (q * q ^ m) by ring]

/-- Joint two-variable holomorphy of `𝒱_+` at every point off the pole divisor. -/
theorem differentiableAt_windingVPlus {p : ℂ × ℂ} (hq0 : 0 < ‖p.2‖) (hq1 : ‖p.2‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - p.1 * p.2 ^ m ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ windingVPlus x.1 x.2) p := by
  have hp_mem : p ∈ (Set.univ : Set ℂ) ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}) :=
    ⟨Set.mem_univ _, Metric.mem_ball.mpr (by simpa [dist_zero_right] using hq1),
      norm_pos_iff.mp hq0⟩
  rw [← iUnion_exhaustingDomain_eq, Set.mem_iUnion] at hp_mem
  obtain ⟨n, hn⟩ := hp_mem
  have htail := (differentiableOn_windingVPlusTail n p hn).differentiableAt
    ((isOpen_exhaustingDomain n).mem_nhds hn)
  have hsum : DifferentiableAt ℂ
      (fun x : ℂ × ℂ ↦ ∑ m ∈ Finset.range (n + 1), x.1 * x.2 ^ m / (1 - x.1 * x.2 ^ m)) p :=
    DifferentiableAt.fun_sum fun m _ ↦ by fun_prop (disch := exact hdiv m)
  refine (hsum.add htail).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_exhaustingDomain n).mem_nhds hn] with x hx
  exact windingVPlus_eq_sum_add_tail (mem_exhaustingDomain_iff.mp hx).2.1

/-- Joint two-variable holomorphy of `𝒱_+` away from `{1 - w q^m = 0}` (`m ≥ 0`). -/
theorem differentiableOn_windingVPlus :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingVPlus p.1 p.2)
      {p : ℂ × ℂ | 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ∀ m : ℕ, 1 - p.1 * p.2 ^ m ≠ 0} :=
  fun _ hp ↦ (differentiableAt_windingVPlus hp.1 hp.2.1 hp.2.2).differentiableWithinAt

private lemma one_sub_shift_mul_pow_ne_zero {w q : ℂ} (hw : w ≠ 0)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) (m : ℕ) :
    1 - (q * w⁻¹) * q ^ m ≠ 0 := by
  intro hm; apply hdiv m
  have h1 : q * w⁻¹ * q ^ m = 1 := (sub_eq_zero.mp hm).symm
  field_simp [hw] at h1
  rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    show q ^ (m + 1) = w by rw [pow_succ', h1], mul_inv_cancel₀ hw, sub_self]

/-- Joint two-variable holomorphy of `𝒱_-` at every point off its pole divisor
(including `w = 1`). -/
theorem differentiableAt_windingVMinus {p : ℂ × ℂ} (hw : p.1 ≠ 0) (hq0 : 0 < ‖p.2‖)
    (hq1 : ‖p.2‖ < 1) (hdiv : ∀ m : ℕ, 1 - p.1 * p.2 ^ (-(m + 1 : ℤ)) ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ windingVMinus x.1 x.2) p := by
  have hvp : DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ windingVPlus x.1 x.2) (p.2 * p.1⁻¹, p.2) :=
    differentiableAt_windingVPlus hq0 hq1 (one_sub_shift_mul_pow_ne_zero hw hdiv)
  have hmap : DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ (x.2 * x.1⁻¹, x.2)) p :=
    (differentiableAt_snd.fun_mul (differentiableAt_fst.inv hw)).prodMk differentiableAt_snd
  refine (hvp.comp p hmap).neg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_nhds_prod_one_sub_zpow_neg_ne_zero hw hq0 hq1 hdiv] with x hx
  exact windingVMinus_eq_neg_windingVPlus_shift hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

/-- Joint two-variable holomorphy of `𝒱_-` away from `{1 - w q^m = 0}` (`m < 0`). -/
theorem differentiableOn_windingVMinus :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingVMinus p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧
        ∀ m : ℕ, 1 - p.1 * p.2 ^ (-(m + 1 : ℤ)) ≠ 0} :=
  fun _ hp ↦ (differentiableAt_windingVMinus hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).differentiableWithinAt

/-- Joint two-variable holomorphy of `𝒱` at every point off `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem differentiableAt_windingV {p : ℂ × ℂ} (hw : p.1 ≠ 0) (hq0 : 0 < ‖p.2‖)
    (hq1 : ‖p.2‖ < 1) (hdiv : ∀ m : ℤ, 1 - p.1 * p.2 ^ m ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ windingV x.1 x.2) p := by
  have hp := differentiableAt_windingVPlus hq0 hq1 fun m ↦ by simpa using hdiv m
  have hm := differentiableAt_windingVMinus hw hq0 hq1 fun m ↦ hdiv (-(m + 1 : ℤ))
  rw [show (fun x : ℂ × ℂ ↦ windingV x.1 x.2) =
    fun x : ℂ × ℂ ↦ windingVPlus x.1 x.2 + windingVMinus x.1 x.2 from
      funext fun x ↦ windingV_def x.1 x.2]
  exact hp.fun_add hm

/-- Joint two-variable holomorphy of `𝒱` away from `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem differentiableOn_windingV :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingV p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ∀ m : ℤ, 1 - p.1 * p.2 ^ m ≠ 0} :=
  fun _ hp ↦ (differentiableAt_windingV hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).differentiableWithinAt

private lemma analyticAt_slice_of_differentiableOn {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {w q : ℂ} (hp : (w, q) ∈ U) :
    AnalyticAt ℂ (fun z : ℂ ↦ f (z, q)) w :=
  (hf.comp (differentiableOn_id.prodMk (differentiableOn_const q)) fun _ hz ↦ hz).analyticAt
    ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)

private lemma analyticAt_windingVPlusTail {n : ℕ} {w q : ℂ}
    (h : (w, q) ∈ exhaustingDomain n) : AnalyticAt ℂ (fun z : ℂ ↦ windingVPlusTail n z q) w :=
  analyticAt_slice_of_differentiableOn (isOpen_exhaustingDomain n)
    (differentiableOn_windingVPlusTail n) h

/-- Fixed-`q` meromorphicity of `w ↦ 𝒱_+(w, q)` on all of `ℂ`. -/
theorem meromorphicOn_windingVPlus {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    MeromorphicOn (fun w : ℂ ↦ windingVPlus w q) Set.univ := fun w _ ↦ by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := w)
  rw [show (fun z : ℂ ↦ windingVPlus z q) =
      (fun z : ℂ ↦ ∑ m ∈ Finset.range (n + 1), z * q ^ m / (1 - z * q ^ m)) +
        fun z : ℂ ↦ windingVPlusTail n z q from funext fun z ↦ windingVPlus_eq_sum_add_tail hq]
  exact (MeromorphicAt.fun_sum fun m _ ↦ by fun_prop).add
    (analyticAt_windingVPlusTail hn).meromorphicAt

/-- Fixed-`q` analyticity of `w ↦ 𝒱_+(w, q)` away from the poles `q ^ (-m)`. -/
theorem analyticAt_windingVPlus {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ m ≠ 0) : AnalyticAt ℂ (fun z : ℂ ↦ windingVPlus z q) w := by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := w)
  rw [show (fun z : ℂ ↦ windingVPlus z q) =
      (fun z : ℂ ↦ ∑ m ∈ Finset.range (n + 1), z * q ^ m / (1 - z * q ^ m)) +
        fun z : ℂ ↦ windingVPlusTail n z q from funext fun z ↦ windingVPlus_eq_sum_add_tail hq]
  exact (Finset.analyticAt_fun_sum _ fun m _ ↦ by fun_prop (disch := exact hdiv m)).add
    (analyticAt_windingVPlusTail hn)

/-- Fixed-`q` meromorphicity of `w ↦ 𝒱_-(w, q)` on `ℂˣ` (including `w = 1`). -/
theorem meromorphicOn_windingVMinus {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    MeromorphicOn (fun w : ℂ ↦ windingVMinus w q) ({0}ᶜ : Set ℂ) := by
  intro w (hw : w ≠ 0)
  have hm : MeromorphicAt (fun z : ℂ ↦ windingVPlus (q * z⁻¹) q) w :=
    (meromorphicOn_windingVPlus hq0 hq (q * w⁻¹) (Set.mem_univ _)).comp_analyticAt
      (g := fun z : ℂ ↦ q * z⁻¹) (by fun_prop (disch := exact hw))
  refine hm.neg.congr ?_
  filter_upwards [eventually_nhdsNE_one_sub_zpow_neg_ne_zero hw hq0 hq] with z hz
  exact (windingVMinus_eq_neg_windingVPlus_shift hz.1 hq0 hq hz.2).symm

/-- Fixed-`q` analyticity of `w ↦ 𝒱_-(w, q)` away from `w = 0` and `q ^ (m + 1)`. -/
theorem analyticAt_windingVMinus {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ windingVMinus z q) w := by
  have hq_inv : AnalyticAt ℂ (fun z : ℂ ↦ q * z⁻¹) w := by fun_prop (disch := exact hw)
  have han : AnalyticAt ℂ (fun z : ℂ ↦ windingVPlus (q * z⁻¹) q) w :=
    (analyticAt_windingVPlus hq0 hq (one_sub_shift_mul_pow_ne_zero hw hdiv)).comp
      (g := fun z : ℂ ↦ windingVPlus z q) (f := fun z : ℂ ↦ q * z⁻¹) hq_inv
  refine han.neg.congr ?_
  filter_upwards [eventually_nhds_one_sub_zpow_neg_ne_zero hw hq0 hq hdiv] with z hz
  exact (windingVMinus_eq_neg_windingVPlus_shift hz.1 hq0 hq hz.2).symm

/-- Fixed-`q` meromorphicity of `w ↦ 𝒱(w, q)` on `ℂˣ`. -/
theorem meromorphicOn_windingV {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    MeromorphicOn (fun w : ℂ ↦ windingV w q) ({0}ᶜ : Set ℂ) := fun w hw ↦ by
  rw [show (fun z : ℂ ↦ windingV z q) = fun z : ℂ ↦ windingVPlus z q + windingVMinus z q from
    funext fun z ↦ windingV_def z q]
  exact (meromorphicOn_windingVPlus hq0 hq w (Set.mem_univ w)).fun_add
    (meromorphicOn_windingVMinus hq0 hq w hw)

/-- Fixed-`q` analyticity of `w ↦ 𝒱(w, q)` away from `w = 0` and `{q ^ (-m) | m ∈ ℤ}`. -/
theorem analyticAt_windingV {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) : AnalyticAt ℂ (fun z : ℂ ↦ windingV z q) w := by
  rw [show (fun z : ℂ ↦ windingV z q) = fun z : ℂ ↦ windingVPlus z q + windingVMinus z q from
    funext fun z ↦ windingV_def z q]
  exact (analyticAt_windingVPlus hq0 hq fun m ↦ by simpa using hdiv m).fun_add
    (analyticAt_windingVMinus hw hq0 hq fun m ↦ hdiv (-(m + 1 : ℤ)))

private lemma one_div_one_sub_mul_zpow_eq (w q : ℂ) (hq0 : q ≠ 0) (m : ℤ) :
    1 / (1 - w * q ^ m) = (-q ^ (-m)) * (w - q ^ (-m))⁻¹ := by
  have hqm := zpow_ne_zero m hq0
  have hinv : q ^ (-m) * q ^ m = 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  by_cases hw : w = q ^ (-m)
  · subst hw; rw [hinv, sub_self, div_zero, sub_self, inv_zero, mul_zero]
  · have hsub : w - q ^ (-m) ≠ 0 := sub_ne_zero.mpr hw
    have hden : 1 - w * q ^ m = -(q ^ m) * (w - q ^ (-m)) := by
      calc 1 - w * q ^ m = q ^ (-m) * q ^ m - w * q ^ m := by rw [hinv]
        _ = -(q ^ m) * (w - q ^ (-m)) := by ring
    rw [hden]; field_simp [hqm, hsub]; rw [zpow_neg]; simp [mul_inv_cancel₀ hqm]

private lemma meromorphicOrderAt_one_div_one_sub {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    meromorphicOrderAt (fun w : ℂ ↦ 1 / (1 - w * q ^ m)) (q ^ (-m)) = -1 := by
  have hfun : (fun w : ℂ ↦ 1 / (1 - w * q ^ m)) =
      fun w : ℂ ↦ (w - q ^ (-m)) ^ (-1 : ℤ) • (-q ^ (-m)) := funext fun w ↦ by
    rw [one_div_one_sub_mul_zpow_eq w q hq0 m, smul_eq_mul, zpow_neg_one, mul_comm]
  rw [hfun, show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
    meromorphicOrderAt_eq_int_iff (by fun_prop)]
  exact ⟨fun _ ↦ -q ^ (-m), analyticAt_const, neg_ne_zero.mpr (zpow_ne_zero _ hq0),
    Filter.Eventually.of_forall fun _ ↦ rfl⟩

private lemma residue_one_div_one_sub {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    TauCeti.Contour.residue (fun w : ℂ ↦ 1 / (1 - w * q ^ m)) (q ^ (-m)) = -q ^ (-m) := by
  rw [show (fun w : ℂ ↦ 1 / (1 - w * q ^ m)) = fun w ↦ (-q ^ (-m)) * (w - q ^ (-m))⁻¹ from
    funext fun w ↦ one_div_one_sub_mul_zpow_eq w q hq0 m]
  exact TauCeti.Contour.residue_const_mul_sub_inv (-q ^ (-m)) (q ^ (-m))

private lemma principalPart_nhdsNE_add {f g : ℂ → ℂ} {q : ℂ} {m : ℤ}
    (hfg : (fun w : ℂ ↦ f w - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-m))] g) :
    f =ᶠ[𝓝[≠] (q ^ (-m))] (fun w : ℂ ↦ 1 / (1 - w * q ^ m)) + g := by
  filter_upwards [hfg] with w hw; simp only [Pi.add_apply, ← hw]; ring

private lemma meromorphicOrderAt_eq_neg_one_of_principalPart {f : ℂ → ℂ} {q : ℂ}
    (hq0 : q ≠ 0) (m : ℤ)
    (h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ f w - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-m))] g) :
    meromorphicOrderAt f (q ^ (-m)) = -1 := by
  obtain ⟨g, hg, hfg⟩ := h
  rw [meromorphicOrderAt_congr (principalPart_nhdsNE_add hfg),
    meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt (by
      rw [meromorphicOrderAt_one_div_one_sub hq0 m]
      exact lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hg.meromorphicOrderAt_nonneg),
    meromorphicOrderAt_one_div_one_sub hq0 m]

private lemma residue_eq_neg_zpow_of_principalPart {f : ℂ → ℂ} {q : ℂ}
    (hq0 : q ≠ 0) (m : ℤ)
    (h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ f w - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-m))] g) :
    TauCeti.Contour.residue f (q ^ (-m)) = -q ^ (-m) := by
  obtain ⟨g, hg, hfg⟩ := h
  rw [TauCeti.Contour.residue_congr_nhdsNE (principalPart_nhdsNE_add hfg),
    TauCeti.Contour.residue_add (by simp_rw [one_div_one_sub_mul_zpow_eq _ q hq0 m]; fun_prop)
      hg.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg, add_zero, residue_one_div_one_sub hq0 m]

/-- Subtracting the `m`-th summand `w q^m / (1 - w q^m)` removes the pole of `𝒱_+` at `q^(-m)`
on a punctured neighborhood. -/
theorem windingVPlus_sub_term_analyticAt {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-(m : ℤ))) ∧
      (fun w : ℂ ↦ windingVPlus w q - w * q ^ m / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-(m : ℤ)))]
        g := by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := q ^ (-(m : ℤ)))
  set N := max n m
  let g : ℂ → ℂ := fun w ↦
    (∑ k ∈ (Finset.range (N + 1)).erase m, w * q ^ k / (1 - w * q ^ k)) +
      windingVPlusTail N w q
  refine ⟨g, (Finset.analyticAt_fun_sum _ fun k hk ↦ ?_).add
      (analyticAt_windingVPlusTail (exhaustingDomain_mono (le_max_left n m) hn)), ?_⟩
  · have hkm : (m : ℤ) ≠ (k : ℤ) := fun heq ↦ (Finset.mem_erase.mp hk).1 (Int.ofNat.inj heq).symm
    have hne : 1 - q ^ (-(m : ℤ)) * q ^ k ≠ 0 := by
      simpa only [zpow_natCast] using one_sub_zpow_mul_zpow_ne_zero hq0 hq hkm
    fun_prop (disch := exact hne)
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    dsimp only [g]
    rw [windingVPlus_eq_sum_add_tail (n := N) hq, ← Finset.add_sum_erase (Finset.range (N + 1)) _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n m)))]
    ring

/-- Principal part `1 / (1 - w q^m)` of `𝒱_+(w, q)` at `w = q^(-m)` (`m ≥ 0`) on `𝓝[≠] q^(-m)`. -/
theorem windingVPlus_principalPart_nhdsNE {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-(m : ℤ))) ∧
      (fun w : ℂ ↦ windingVPlus w q - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-(m : ℤ)))] g := by
  obtain ⟨g, hg, hfg⟩ := windingVPlus_sub_term_analyticAt hq0 hq m
  refine ⟨fun w ↦ g w - 1, hg.sub analyticAt_const, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with w hgw hw
  have hne : 1 - w * q ^ m ≠ 0 := fun h0 ↦ hw (by
    have h1 : w * q ^ (m : ℤ) = 1 := (sub_eq_zero.mp (by simpa using h0)).symm
    calc w = w * q ^ (m : ℤ) * q ^ (-(m : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, mul_one]
      _ = q ^ (-(m : ℤ)) := by rw [h1, one_mul])
  rw [← hgw]
  field_simp [hne]; ring

/-- `𝒱_+(w, q)` has a simple pole at `w = q^(-m)` (`m ≥ 0`). -/
theorem meromorphicOrderAt_windingVPlus_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    meromorphicOrderAt (fun w : ℂ ↦ windingVPlus w q) (q ^ (-(m : ℤ))) = -1 :=
  meromorphicOrderAt_eq_neg_one_of_principalPart hq0 (m : ℤ) (by
    simpa only [zpow_natCast] using windingVPlus_principalPart_nhdsNE hq0 hq m)

/-- Residue of `𝒱_+(w, q)` at `w = q^(-m)` (`m ≥ 0`) is `-q^(-m)`. -/
theorem residue_windingVPlus_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.Contour.residue (fun w : ℂ ↦ windingVPlus w q) (q ^ (-(m : ℤ))) =
      -q ^ (-(m : ℤ)) :=
  residue_eq_neg_zpow_of_principalPart hq0 (m : ℤ) (by
    simpa only [zpow_natCast] using windingVPlus_principalPart_nhdsNE hq0 hq m)

private lemma tendsto_const_mul_inv_nhdsNE {q w₀ : ℂ} (hq0 : q ≠ 0) (hw₀ : w₀ ≠ 0) :
    Tendsto (fun w : ℂ ↦ q * w⁻¹) (𝓝[≠] w₀) (𝓝[≠] (q * w₀⁻¹)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuousAt_const.mul (continuousAt_inv₀ hw₀)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw h0
  exact hw (inv_inj.mp (mul_left_cancel₀ hq0 h0))

/-- Principal part `1 / (1 - w q^m)` of `𝒱_-(w, q)` at `w = q^(-m)` (`m < 0`) on
`𝓝[≠] q^(-m)`. -/
theorem windingVMinus_sub_principalPart_analyticAt {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {m : ℤ} (hm : m < 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ windingVMinus w q - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-m))] g := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
  have hw₀ : q ^ (- -((k + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  have hshift_pt : q * (q ^ (- -((k + 1 : ℕ) : ℤ)))⁻¹ = q ^ (-(k : ℤ)) := by
    rw [neg_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul,
      zpow_neg, zpow_natCast]
  obtain ⟨gplus, hgplus, hfg⟩ := windingVPlus_sub_term_analyticAt hq0 hq k
  rw [← hshift_pt] at hgplus hfg
  have han : AnalyticAt ℂ (fun w : ℂ ↦ -gplus (q * w⁻¹)) (q ^ (- -((k + 1 : ℕ) : ℤ))) :=
    (hgplus.comp (g := gplus) (f := fun w : ℂ ↦ q * w⁻¹) (by fun_prop (disch := exact hw₀))).neg
  refine ⟨fun w ↦ -gplus (q * w⁻¹), han, ?_⟩
  have hcomp := hfg.comp_tendsto (tendsto_const_mul_inv_nhdsNE hq0 hw₀)
  filter_upwards [hcomp, eventually_nhdsNE_one_sub_zpow_neg_ne_zero hw₀ hq0 hq] with
      w hgw ⟨hw, hdiv⟩
  have h2 : -(w⁻¹ * q ^ (k + 1)) / (1 - w⁻¹ * q ^ (k + 1)) =
      -(q * w⁻¹ * q ^ k / (1 - q * w⁻¹ * q ^ k)) := by rw [neg_div, pow_succ']; congr 2 <;> ring
  simp only [Function.comp_apply] at hgw
  rw [← hgw, windingVMinus_eq_neg_windingVPlus_shift hw hq0 hq hdiv,
    show -((k + 1 : ℕ) : ℤ) = -(k + 1 : ℤ) by omega,
    neg_term_eq_inv_term hw hq0 k (by simpa only [Nat.cast_add, Nat.cast_one] using hdiv k), h2]
  ring

/-- `𝒱_-(w, q)` has a simple pole at `w = q^(-m)` (`m < 0`). -/
theorem meromorphicOrderAt_windingVMinus_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {m : ℤ} (hm : m < 0) : meromorphicOrderAt (fun w : ℂ ↦ windingVMinus w q) (q ^ (-m)) = -1 :=
  meromorphicOrderAt_eq_neg_one_of_principalPart hq0 m
    (windingVMinus_sub_principalPart_analyticAt hq0 hq hm)

/-- Residue of `𝒱_-(w, q)` at `w = q^(-m)` (`m < 0`) is `-q^(-m)`. -/
theorem residue_windingVMinus_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {m : ℤ} (hm : m < 0) :
    TauCeti.Contour.residue (fun w : ℂ ↦ windingVMinus w q) (q ^ (-m)) = -q ^ (-m) :=
  residue_eq_neg_zpow_of_principalPart hq0 m (windingVMinus_sub_principalPart_analyticAt hq0 hq hm)

/-- Principal part `1 / (1 - w q^m)` of `𝒱(w, q)` at `w = q^(-m)` (`m ∈ ℤ`) on `𝓝[≠] q^(-m)`.
-/
theorem windingV_principalPart_nhdsNE {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ windingV w q - 1 / (1 - w * q ^ m)) =ᶠ[𝓝[≠] (q ^ (-m))] g := by
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0 with k
    obtain ⟨gplus, hgplus, hfg⟩ := windingVPlus_principalPart_nhdsNE hq0 hq k
    refine ⟨gplus + (fun w ↦ windingVMinus w q), hgplus.add (analyticAt_windingVMinus
      (zpow_ne_zero _ hq0) hq0 hq fun j ↦
        one_sub_zpow_mul_zpow_ne_zero hq0 hq (m := (k : ℤ)) (by omega)), ?_⟩
    filter_upwards [hfg] with w hw
    simp only [Pi.add_apply, windingV_def, zpow_natCast] at hw ⊢; linear_combination hw
  · obtain ⟨gminus, hgminus, hfg⟩ := windingVMinus_sub_principalPart_analyticAt hq0 hq hm0
    refine ⟨(fun w ↦ windingVPlus w q) + gminus,
      (analyticAt_windingVPlus hq0 hq fun j ↦ by
        simpa only [zpow_natCast] using one_sub_zpow_mul_zpow_ne_zero hq0 hq
          (ne_of_lt (lt_of_lt_of_le hm0 (Int.natCast_nonneg j)))).add hgminus, ?_⟩
    filter_upwards [hfg] with w hw
    simp only [Pi.add_apply, windingV_def] at hw ⊢; linear_combination hw

/-- `𝒱(w, q)` has a simple pole at `w = q^(-m)` for every `m ∈ ℤ`. -/
theorem meromorphicOrderAt_windingV_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    meromorphicOrderAt (fun w : ℂ ↦ windingV w q) (q ^ (-m)) = -1 :=
  meromorphicOrderAt_eq_neg_one_of_principalPart hq0 m (windingV_principalPart_nhdsNE hq0 hq m)

/-- Residue of `𝒱(w, q)` at `w = q^(-m)` (`m ∈ ℤ`) is `-q^(-m)` (Assertion A(i)). -/
theorem residue_windingV_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    TauCeti.Contour.residue (fun w : ℂ ↦ windingV w q) (q ^ (-m)) = -q ^ (-m) :=
  residue_eq_neg_zpow_of_principalPart hq0 m (windingV_principalPart_nhdsNE hq0 hq m)

/-! ### Equations (7)–(8): The $q$-elliptic function `𝒲(w, q)` -/

/-- The doubly-infinite series `𝒲(w, q) := ∑_{m ∈ ℤ} w q^m / (1 - w q^m)^2` of equation (7). -/
def windingW (w q : ℂ) : ℂ :=
  ∑' m : ℤ, w * q ^ m / (1 - w * q ^ m) ^ 2

theorem windingW_def (w q : ℂ) : windingW w q = ∑' m : ℤ, w * q ^ m / (1 - w * q ^ m) ^ 2 := by
  rfl

/-- Term-reversal identity for `𝒲`: for `w ≠ 0` and `q ≠ 0` away from the pole
`1 - w q^{-m} = 0`, `w q^{-m} / (1 - w q^{-m})^2 = w⁻¹ q^m / (1 - w⁻¹ q^m)^2`. -/
theorem windingW_neg_term_eq_inv_term {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (m : ℤ)
    (h1 : 1 - w * q ^ (-m) ≠ 0) :
    w * q ^ (-m) / (1 - w * q ^ (-m)) ^ 2 = w⁻¹ * q ^ m / (1 - w⁻¹ * q ^ m) ^ 2 := by
  have hqm := zpow_ne_zero m hq0
  have hprod : (w * q ^ (-m)) * (w⁻¹ * q ^ m) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hw, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  have h2 : 1 - w⁻¹ * q ^ m ≠ 0 := fun h0 ↦ h1 (by
    have hz2 : w⁻¹ * q ^ m = 1 := (sub_eq_zero.mp h0).symm
    rw [hz2, mul_one] at hprod; rw [hprod, sub_self])
  rw [zpow_neg]; field_simp [hw, hqm, h1, h2]; ring

private lemma windingW_neg_nat_term {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (n : ℕ)
    (h1 : 1 - w * q ^ (-(n : ℤ)) ≠ 0) :
    w * q ^ (-(n : ℤ)) / (1 - w * q ^ (-(n : ℤ))) ^ 2 = w⁻¹ * q ^ n / (1 - w⁻¹ * q ^ n) ^ 2 := by
  simpa only [zpow_natCast] using windingW_neg_term_eq_inv_term hw hq0 (n : ℤ) h1

private lemma summable_pow_div_one_sub_sq {a w q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ a * q ^ m / (1 - w * q ^ m) ^ 2 := by
  have hlim : Tendsto (fun m : ℕ ↦ ‖w‖ * ‖q‖ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).const_mul ‖w‖
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
  rw [← summable_nat_add_iff N]
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖a‖
  refine (((summable_nat_add_iff N).mpr hgeom).mul_left 4).of_norm_bounded fun k ↦ ?_
  have hle : ‖w * q ^ (k + N)‖ ≤ 1 / 2 := by
    simpa [norm_mul, norm_pow] using (hN (k + N) (Nat.le_add_left N k)).le
  have hden : (1 / 2 : ℝ) ≤ ‖1 - w * q ^ (k + N)‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (w * q ^ (k + N)), (norm_one : ‖(1 : ℂ)‖ = 1)]
  rw [norm_div, norm_pow, norm_mul, norm_pow]
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by nlinarith : (1 / 4 : ℝ) ≤ ‖1 - w * q ^ (k + N)‖ ^ 2)).trans_eq (by ring)

/-- Summability of the positive `m ≥ 0` half of `𝒲(w, q)` for `‖q‖ < 1`. -/
theorem summable_windingWPos {w q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2 := summable_pow_div_one_sub_sq hq

private lemma summable_windingWNeg {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) ^ 2 := by
  have hlim : Tendsto (fun m : ℕ ↦ ‖w⁻¹‖ * ‖q‖ ^ (m + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).comp
      (tendsto_add_atTop_nat 1)).const_mul ‖w⁻¹‖
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
  have htail := (summable_nat_add_iff (N + 1)).mpr (summable_windingWPos (w := w⁻¹) hq)
  rw [← summable_nat_add_iff N]
  refine htail.congr fun k ↦ ?_
  have hlt : ‖w⁻¹ * q ^ (k + N + 1)‖ < 1 := by
    have hlt_half : ‖w⁻¹‖ * ‖q‖ ^ (k + N + 1) < 1 / 2 := by
      simpa only [Function.comp_apply] using hN (k + N) (Nat.le_add_left N k)
    rw [norm_mul, norm_pow]
    linarith
  have hdiv : 1 - w * q ^ (-((k + N + 1 : ℕ) : ℤ)) ≠ 0 :=
    one_sub_mul_zpow_neg_ne_zero_of_lt hw hq0 hlt
  have hterm := windingW_neg_nat_term hw hq0 (k + N + 1) hdiv
  simp only [Nat.cast_add, Nat.cast_one] at hterm
  rw [← add_assoc, ← hterm]
  simp only [Nat.cast_add]

/-- Summability of the bilateral series `𝒲(w, q)` for `w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`. -/
theorem summable_windingW {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun m : ℤ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2 := by
  let f : ℤ → ℂ := fun m ↦ w * q ^ m / (1 - w * q ^ m) ^ 2
  exact Summable.of_nat_of_neg_add_one
    (by simpa only [f, zpow_natCast] using summable_windingWPos (w := w) hq)
    (by simpa only [f] using summable_windingWNeg hw hq0 hq)

/-- Splitting `𝒲(w, q)` into its `m ≥ 0` and `m < 0` halves. -/
theorem windingW_eq_add_split {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    windingW w q = (∑' m : ℕ, w * q ^ m / (1 - w * q ^ m) ^ 2) +
      ∑' m : ℕ, w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) ^ 2 := by
  let f : ℤ → ℂ := fun m ↦ w * q ^ m / (1 - w * q ^ m) ^ 2
  rw [windingW_def, tsum_of_nat_of_neg_add_one (f := f)
    (by simpa only [f, zpow_natCast] using summable_windingWPos (w := w) hq)
    (by simpa only [f] using summable_windingWNeg hw hq0 hq)]
  simp only [f, zpow_natCast]

/-- Positive tail sum `∑_{k > n} w q^k / (1 - w q^k)^2` of `𝒲(w, q)`. -/
def windingWPosTail (n : ℕ) (w q : ℂ) : ℂ :=
  ∑' k : ℕ, w * q ^ (k + n + 1) / (1 - w * q ^ (k + n + 1)) ^ 2

theorem windingWPosTail_def (n : ℕ) (w q : ℂ) : windingWPosTail n w q =
    ∑' k : ℕ, w * q ^ (k + n + 1) / (1 - w * q ^ (k + n + 1)) ^ 2 := by rfl

/-- Negative tail sum `∑_{k > n} w q^{-k} / (1 - w q^{-k})^2` of `𝒲(w, q)`. -/
def windingWNegTail (n : ℕ) (w q : ℂ) : ℂ :=
  ∑' k : ℕ, w * q ^ (-(k + n + 1 : ℤ)) / (1 - w * q ^ (-(k + n + 1 : ℤ))) ^ 2

theorem windingWNegTail_def (n : ℕ) (w q : ℂ) : windingWNegTail n w q =
    ∑' k : ℕ, w * q ^ (-(k + n + 1 : ℤ)) / (1 - w * q ^ (-(k + n + 1 : ℤ))) ^ 2 := by rfl

/-- Negative-tail reflection identity: `windingWNegTail n w q = windingWPosTail n w⁻¹ q` for
`w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`, away from tail poles. -/
theorem windingWNegTail_eq_posTail_inv {n : ℕ} {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hdiv : ∀ k : ℕ, 1 - w * q ^ (-(k + n + 1 : ℤ)) ≠ 0) :
    windingWNegTail n w q = windingWPosTail n w⁻¹ q := by
  have hs : Summable fun k : ℕ ↦ w⁻¹ * q ^ (k + n + 1) / (1 - w⁻¹ * q ^ (k + n + 1)) ^ 2 := by
    simpa only [add_assoc] using
      (summable_nat_add_iff (n + 1)).mpr (summable_windingWPos (w := w⁻¹) hq)
  refine (hs.hasSum.congr_fun fun k ↦ ?_).tsum_eq
  have hnat : 1 - w * q ^ (-((k + n + 1 : ℕ) : ℤ)) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hdiv k
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
    windingW_neg_nat_term hw hq0 (k + n + 1) hnat

/-- Decomposition of `𝒲(w, q)` into finite principal sums plus positive and negative tails. -/
theorem windingW_eq_sum_add_tails {n₁ n₂ : ℕ} {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    windingW w q =
      (∑ m ∈ Finset.range (n₁ + 1), w * q ^ m / (1 - w * q ^ m) ^ 2) +
        windingWPosTail n₁ w q +
        (∑ m ∈ Finset.range n₂,
          w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) ^ 2) +
        windingWNegTail n₂ w q := by
  rw [windingW_eq_add_split hw hq0 hq,
    ← (summable_windingWPos (w := w) hq).sum_add_tsum_nat_add (n₁ + 1),
    ← (summable_windingWNeg hw hq0 hq).sum_add_tsum_nat_add n₂,
    windingWPosTail_def, windingWNegTail_def,
    show (∑' k : ℕ, w * q ^ (k + (n₁ + 1)) / (1 - w * q ^ (k + (n₁ + 1))) ^ 2) =
      ∑' k : ℕ, w * q ^ (k + n₁ + 1) / (1 - w * q ^ (k + n₁ + 1)) ^ 2 from
      tsum_congr fun k ↦ by ring_nf,
    show (∑' k : ℕ, w * q ^ (-((k + n₂ : ℕ) + 1 : ℤ)) /
        (1 - w * q ^ (-((k + n₂ : ℕ) + 1 : ℤ))) ^ 2) =
      ∑' k : ℕ, w * q ^ (-(k + n₂ + 1 : ℤ)) / (1 - w * q ^ (-(k + n₂ + 1 : ℤ))) ^ 2 from
      tsum_congr fun k ↦ by rw [Nat.cast_add, add_assoc]]; ring

/-- Compact majoration bound for the positive tail of `𝒲(w, q)` on any nonempty compact
`K ⊆ 𝒰_n`. -/
theorem windingWPosTail_compact_majoration {n : ℕ} {K : Set (ℂ × ℂ)}
    (hKU : K ⊆ exhaustingDomain n) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C₀ C₁ ρ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ C₁ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ k : ℕ, ∀ p ∈ K,
        ‖p.1 * p.2 ^ (k + n + 1) / (1 - p.1 * p.2 ^ (k + n + 1)) ^ 2‖ ≤
          (C₀ / (1 - C₁) ^ 2) * ρ ^ (k + 1)) ∧
      ∑' k : ℕ, (C₀ / (1 - C₁) ^ 2) * ρ ^ (k + 1) = (C₀ / (1 - C₁) ^ 2) * (ρ / (1 - ρ)) := by
  obtain ⟨C₀, C₁, ρ, hC₀, hC₁0, hC₁1, hρ0, hρ1, hbd, hVbd, _⟩ :=
    windingVPlusTail_compact_majoration hKU hK hne
  refine ⟨C₀, C₁, ρ, hC₀, hC₁0, hC₁1, hρ0, hρ1, fun k p hp ↦ ?_,
    by rw [tsum_mul_left, tsum_geom_succ hρ0.le hρ1]⟩
  have hleC₁ : ‖p.1 * p.2 ^ (k + n + 1)‖ ≤ C₁ := by
    rw [show k + n + 1 = (n + 1) + k by omega, pow_add, ← mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_exhaustingDomain_iff.mp (hKU hp)).2.1.le)).trans (hbd p hp).2.1
  have hden : 1 - C₁ ≤ ‖1 - p.1 * p.2 ^ (k + n + 1)‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (p.1 * p.2 ^ (k + n + 1)), (norm_one : ‖(1 : ℂ)‖ = 1)]
  rw [norm_div, norm_pow, sq, ← div_div, ← norm_div]
  exact (div_le_div₀ (by positivity) (hVbd k p hp) (sub_pos.mpr hC₁1) hden).trans_eq
    (by field_simp [(sub_pos.mpr hC₁1).ne'])

/-- Locally uniform convergence of `windingWPosTail n` on `𝒰_n`. -/
theorem hasSumLocallyUniformlyOn_windingWPosTail (n : ℕ) :
    HasSumLocallyUniformlyOn
      (fun (k : ℕ) (p : ℂ × ℂ) ↦ p.1 * p.2 ^ (k + n + 1) / (1 - p.1 * p.2 ^ (k + n + 1)) ^ 2)
      (fun p : ℂ × ℂ ↦ windingWPosTail n p.1 p.2) (exhaustingDomain n) := by
  refine hasSumLocallyUniformlyOn_of_forall_compact (isOpen_exhaustingDomain n) fun K hKU hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hasSumUniformlyOn_iff_tendstoUniformlyOn, tendstoUniformlyOn_empty]
  obtain ⟨C₀, C₁, ρ, _, _, _, hρ0, hρ1, hbd, _⟩ :=
    windingWPosTail_compact_majoration hKU hK hne
  exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0.le hρ1)).mul_left _) hbd)

private lemma one_sub_mul_zpow_neg_ne_zero_of_mem_invExhaustingDomain {n : ℕ} {p : ℂ × ℂ}
    (hp : p ∈ invExhaustingDomain n) (k : ℕ) :
    1 - p.1 * p.2 ^ (-(k + n + 1 : ℤ)) ≠ 0 := by
  have hq0 : p.2 ≠ 0 := norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hp.2).1
  simpa only [Nat.cast_add, add_assoc] using one_sub_mul_zpow_neg_ne_zero_of_lt hp.1 hq0
    (norm_inv_mul_pow_lt_one_of_mem_invExhaustingDomain hp (Nat.le_add_left n k))

/-- Locally uniform convergence of `windingWNegTail n` on
`{p | p.1 ≠ 0 ∧ (p.1⁻¹, p.2) ∈ 𝒰_n}`. -/
theorem hasSumLocallyUniformlyOn_windingWNegTail (n : ℕ) :
    HasSumLocallyUniformlyOn
      (fun (k : ℕ) (p : ℂ × ℂ) ↦
        p.1 * p.2 ^ (-(k + n + 1 : ℤ)) / (1 - p.1 * p.2 ^ (-(k + n + 1 : ℤ))) ^ 2)
      (fun p : ℂ × ℂ ↦ windingWNegTail n p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ (p.1⁻¹, p.2) ∈ exhaustingDomain n} := by
  have hcomp := (hasSumLocallyUniformlyOn_windingWPosTail n).comp
    (fun p : ℂ × ℂ ↦ (p.1⁻¹, p.2)) (fun (_ : ℂ × ℂ) (hp : _ ∈ invExhaustingDomain n) ↦ hp.2)
    ((continuousOn_fst.inv₀
      (fun (_ : ℂ × ℂ) (hp : _ ∈ invExhaustingDomain n) ↦ hp.1)).prodMk continuousOn_snd)
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hcomp ⊢
  refine (hcomp.congr fun s p (hp : p ∈ invExhaustingDomain n) ↦ Finset.sum_congr rfl fun k _ ↦
    ?_).congr_right fun p (hp : p ∈ invExhaustingDomain n) ↦ (windingWNegTail_eq_posTail_inv hp.1
      (norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hp.2).1)
      (mem_exhaustingDomain_iff.mp hp.2).2.1
      (one_sub_mul_zpow_neg_ne_zero_of_mem_invExhaustingDomain hp)).symm
  have h1 : 1 - p.1 * p.2 ^ (-((k + n + 1 : ℕ) : ℤ)) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      one_sub_mul_zpow_neg_ne_zero_of_mem_invExhaustingDomain hp k
  rw [show (-(k + n + 1 : ℤ)) = -((k + n + 1 : ℕ) : ℤ) by omega]
  exact (windingW_neg_nat_term hp.1
    (norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hp.2).1) (k + n + 1) h1).symm

/-- Joint two-variable holomorphy of `windingWPosTail n` on `𝒰_n`. -/
theorem differentiableOn_windingWPosTail (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingWPosTail n p.1 p.2) (exhaustingDomain n) := by
  refine differentiableOn_tail_comp (fun z ↦ z / (1 - z) ^ 2)
    (fun z ↦ (1 + z) / (1 - z) ^ 3) (fun z hz ↦ ?_)
    (fun θ ↦ (1 - θ)⁻¹ ^ 2) (fun θ ↦ (1 + θ) / (1 - θ) ^ 3)
    (fun _ _ _ ↦ by positivity) (fun θ h0 h1 ↦ by positivity) fun {θ} _ h1 z hle hden ↦ ?_
  · have hne := one_sub_ne_zero_of_norm_lt_one hz
    exact (((hasDerivAt_id z).fun_div
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).fun_pow 2)
      (pow_ne_zero 2 hne)).congr_deriv (by simp only [id_eq]; field_simp [hne]; ring))
  · have hpos : 0 < 1 - θ := sub_pos.mpr h1
    refine ⟨?_, ?_⟩
    · rw [norm_div, norm_pow]
      exact (div_le_div_of_nonneg_left (norm_nonneg z) (sq_pos_of_pos hpos)
        (pow_le_pow_left₀ hpos.le hden 2)).trans_eq (by rw [div_eq_inv_mul, inv_pow, mul_comm])
    have hnum : ‖1 + z‖ ≤ 1 + θ :=
      (norm_add_le 1 z).trans (by simpa only [norm_one] using add_le_add_right hle 1)
    rw [norm_div, norm_pow]
    exact div_le_div₀ (by positivity) hnum (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hden 3)

/-- Joint two-variable holomorphy of `windingWNegTail n` on
`{p | p.1 ≠ 0 ∧ (p.1⁻¹, p.2) ∈ 𝒰_n}`. -/
theorem differentiableOn_windingWNegTail (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingWNegTail n p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ (p.1⁻¹, p.2) ∈ exhaustingDomain n} := by
  have hcomp : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingWPosTail n p.1⁻¹ p.2)
      (invExhaustingDomain n) :=
    (differentiableOn_windingWPosTail n).comp
      (fun p (hp : p ∈ invExhaustingDomain n) ↦
        ((differentiableAt_fst.inv hp.1).prodMk differentiableAt_snd).differentiableWithinAt)
      fun _ (hp : _ ∈ invExhaustingDomain n) ↦ hp.2
  exact hcomp.congr fun p (hp : p ∈ invExhaustingDomain n) ↦
    windingWNegTail_eq_posTail_inv hp.1 (norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hp.2).1)
      (mem_exhaustingDomain_iff.mp hp.2).2.1
      (one_sub_mul_zpow_neg_ne_zero_of_mem_invExhaustingDomain hp)

/-- Joint two-variable holomorphy of `𝒲` at every point off `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem differentiableAt_windingW {p : ℂ × ℂ} (hw : p.1 ≠ 0) (hq0 : 0 < ‖p.2‖)
    (hq1 : ‖p.2‖ < 1) (hdiv : ∀ m : ℤ, 1 - p.1 * p.2 ^ m ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ windingW x.1 x.2) p := by
  have hq_ne : p.2 ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨n₁, hn₁⟩ := exists_exhaustingDomain hq_ne hq1 (w := p.1)
  obtain ⟨n₂, hn₂⟩ := exists_exhaustingDomain hq_ne hq1 (w := p.1⁻¹)
  have ht1 := (differentiableOn_windingWPosTail n₁ p hn₁).differentiableAt
    ((isOpen_exhaustingDomain n₁).mem_nhds hn₁)
  have ht2 := (differentiableOn_windingWNegTail n₂ p ⟨hw, hn₂⟩).differentiableAt
    ((isOpen_invExhaustingDomain n₂).mem_nhds ⟨hw, hn₂⟩)
  have hs1 : DifferentiableAt ℂ
      (fun x : ℂ × ℂ ↦ ∑ m ∈ Finset.range (n₁ + 1), x.1 * x.2 ^ m / (1 - x.1 * x.2 ^ m) ^ 2)
      p := DifferentiableAt.fun_sum fun m _ ↦ by
    fun_prop (disch := exact pow_ne_zero 2 (by simpa using hdiv m))
  have hs2 : DifferentiableAt ℂ
      (fun x : ℂ × ℂ ↦ ∑ m ∈ Finset.range n₂,
        x.1 * x.2 ^ (-(m + 1 : ℤ)) / (1 - x.1 * x.2 ^ (-(m + 1 : ℤ))) ^ 2) p := by
    refine DifferentiableAt.fun_sum fun m _ ↦ ?_
    have hnum : DifferentiableAt ℂ (fun x : ℂ × ℂ ↦ x.1 * x.2 ^ (-(m + 1 : ℤ))) p :=
      differentiableAt_fst.fun_mul (differentiableAt_snd.zpow (Or.inl hq_ne))
    have hden : DifferentiableAt ℂ
        (fun x : ℂ × ℂ ↦ (1 - x.1 * x.2 ^ (-(m + 1 : ℤ))) ^ 2) p :=
      ((differentiableAt_const (1 : ℂ)).fun_sub hnum).pow 2
    simpa only [← div_eq_mul_inv] using
      hnum.fun_mul (hden.fun_inv (pow_ne_zero 2 (hdiv (-(m + 1 : ℤ)))))
  refine (((hs1.add ht1).add hs2).add ht2).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_exhaustingDomain n₁).inter (isOpen_invExhaustingDomain n₂)).mem_nhds
    ⟨hn₁, hw, hn₂⟩] with x hx
  exact windingW_eq_sum_add_tails hx.2.1
    (norm_pos_iff.mp (mem_exhaustingDomain_iff.mp hx.1).1)
    (mem_exhaustingDomain_iff.mp hx.1).2.1

/-- Joint two-variable holomorphy of `𝒲` away from `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem differentiableOn_windingW :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingW p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < 1 ∧ ∀ m : ℤ, 1 - p.1 * p.2 ^ m ≠ 0} :=
  fun _ hp ↦ (differentiableAt_windingW hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).differentiableWithinAt

private lemma analyticAt_windingWPosTail {n : ℕ} {w q : ℂ}
    (h : (w, q) ∈ exhaustingDomain n) : AnalyticAt ℂ (fun z : ℂ ↦ windingWPosTail n z q) w :=
  analyticAt_slice_of_differentiableOn (isOpen_exhaustingDomain n)
    (differentiableOn_windingWPosTail n) h

private lemma analyticAt_windingWNegTail {n : ℕ} {w q : ℂ} (hw : w ≠ 0)
    (h : (w⁻¹, q) ∈ exhaustingDomain n) : AnalyticAt ℂ (fun z : ℂ ↦ windingWNegTail n z q) w :=
  analyticAt_slice_of_differentiableOn (isOpen_invExhaustingDomain n)
    (differentiableOn_windingWNegTail n) ⟨hw, h⟩

private lemma analyticAt_windingW_posFin {w q : ℂ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 - w * q ^ j ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∑ j ∈ s, z * q ^ j / (1 - z * q ^ j) ^ 2) w :=
  Finset.analyticAt_fun_sum _ fun j hj ↦ by fun_prop (disch := exact pow_ne_zero 2 (hs j hj))

private lemma analyticAt_windingW_negFin {w q : ℂ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 - w * q ^ (-(j + 1 : ℤ)) ≠ 0) :
    AnalyticAt ℂ
      (fun z : ℂ ↦ ∑ j ∈ s, z * q ^ (-(j + 1 : ℤ)) / (1 - z * q ^ (-(j + 1 : ℤ))) ^ 2) w :=
  Finset.analyticAt_fun_sum _ fun j hj ↦ by fun_prop (disch := exact pow_ne_zero 2 (hs j hj))

/-- Fixed-`q` meromorphicity of `w ↦ 𝒲(w, q)` on `ℂˣ`. -/
theorem meromorphicOn_windingW {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    MeromorphicOn (fun w : ℂ ↦ windingW w q) ({0}ᶜ : Set ℂ) := by
  intro w (hw : w ≠ 0)
  obtain ⟨n₁, hn₁⟩ := exists_exhaustingDomain hq0 hq (w := w)
  obtain ⟨n₂, hn₂⟩ := exists_exhaustingDomain hq0 hq (w := w⁻¹)
  have hs1 : MeromorphicAt
      (fun z : ℂ ↦ ∑ m ∈ Finset.range (n₁ + 1), z * q ^ m / (1 - z * q ^ m) ^ 2) w :=
    MeromorphicAt.fun_sum fun m _ ↦ by fun_prop
  have hs2 : MeromorphicAt
      (fun z : ℂ ↦ ∑ m ∈ Finset.range n₂,
        z * q ^ (-(m + 1 : ℤ)) / (1 - z * q ^ (-(m + 1 : ℤ))) ^ 2) w :=
    MeromorphicAt.fun_sum fun m _ ↦ by fun_prop
  refine (((hs1.add (analyticAt_windingWPosTail hn₁).meromorphicAt).add hs2).add
    (analyticAt_windingWNegTail hw hn₂).meromorphicAt).congr
      (EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
  exact (windingW_eq_sum_add_tails hz hq0 hq).symm

/-- Fixed-`q` analyticity of `w ↦ 𝒲(w, q)` away from `w = 0` and `{q ^ (-m) | m ∈ ℤ}`. -/
theorem analyticAt_windingW {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) : AnalyticAt ℂ (fun z : ℂ ↦ windingW z q) w := by
  obtain ⟨n₁, hn₁⟩ := exists_exhaustingDomain hq0 hq (w := w)
  obtain ⟨n₂, hn₂⟩ := exists_exhaustingDomain hq0 hq (w := w⁻¹)
  have hs1 := analyticAt_windingW_posFin (w := w) (q := q) (Finset.range (n₁ + 1))
    fun j _ ↦ by simpa using hdiv j
  have hs2 := analyticAt_windingW_negFin (w := w) (q := q) (Finset.range n₂)
    fun j _ ↦ hdiv (-(j + 1 : ℤ))
  refine (((hs1.add (analyticAt_windingWPosTail hn₁)).add hs2).add
    (analyticAt_windingWNegTail hw hn₂)).congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
  exact (windingW_eq_sum_add_tails hz hq0 hq).symm

/-- Partial-fraction identity for the `𝒲` summand away from `1 - w q^m = 0`:
`w q^m / (1 - w q^m)^2 = 1 / (1 - w q^m)^2 - 1 / (1 - w q^m)`. -/
theorem windingW_term_eq_sub_principalPart (w q : ℂ) (m : ℤ) (h : 1 - w * q ^ m ≠ 0) :
    w * q ^ m / (1 - w * q ^ m) ^ 2 = 1 / (1 - w * q ^ m) ^ 2 - 1 / (1 - w * q ^ m) := by
  field_simp [h]; ring

private lemma windingW_term_eq_zpow_smul {w q : ℂ} (m : ℤ) (hw : w ≠ q ^ (-m)) (hq0 : q ≠ 0) :
    w * q ^ m / (1 - w * q ^ m) ^ 2 =
      (w - q ^ (-m)) ^ (-2 : ℤ) • (q ^ (-2 * m) + (w - q ^ (-m)) * q ^ (-m)) := by
  have hqm := zpow_ne_zero m hq0
  have hinv : q ^ (-m) * q ^ m = 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  have hsub : w - q ^ (-m) ≠ 0 := sub_ne_zero.mpr hw
  have hden : 1 - w * q ^ m = -(q ^ m) * (w - q ^ (-m)) := by
    calc 1 - w * q ^ m = q ^ (-m) * q ^ m - w * q ^ m := by rw [hinv]
      _ = -(q ^ m) * (w - q ^ (-m)) := by ring
  have hpow1 : (w - q ^ (-m)) ^ (-2 : ℤ) = ((w - q ^ (-m)) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hpow2 : q ^ (-2 * m) = (q ^ m)⁻¹ ^ 2 := by
    rw [show (-2 : ℤ) * m = -(m + m) by omega, zpow_neg, zpow_add₀ hq0, mul_inv, sq]
  rw [hden, smul_eq_mul, hpow1, hpow2, zpow_neg]; field_simp [hqm, hsub]; ring

private lemma meromorphicOrderAt_windingW_term {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    meromorphicOrderAt (fun w : ℂ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2) (q ^ (-m)) = -2 := by
  let h : ℂ → ℂ := fun w ↦
    (w - q ^ (-m)) ^ (-2 : ℤ) • (q ^ (-2 * m) + (w - q ^ (-m)) * q ^ (-m))
  have hev : (fun w : ℂ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2) =ᶠ[𝓝[≠] (q ^ (-m))] h := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact windingW_term_eq_zpow_smul m hw hq0
  rw [meromorphicOrderAt_congr hev, show (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) from rfl,
    meromorphicOrderAt_eq_int_iff (by dsimp only [h]; fun_prop)]
  exact ⟨fun w ↦ q ^ (-2 * m) + (w - q ^ (-m)) * q ^ (-m), by fun_prop,
    by simpa using zpow_ne_zero _ hq0, Filter.Eventually.of_forall fun _ ↦ rfl⟩

private lemma residue_windingW_term {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    TauCeti.Contour.residue (fun w : ℂ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2) (q ^ (-m)) =
      q ^ (-m) := by
  let g : ℂ → ℂ := fun w ↦ q ^ (-2 * m) + (w - q ^ (-m)) * q ^ (-m)
  have hev : (fun w : ℂ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2) =ᶠ[𝓝[≠] (q ^ (-m))]
      fun w ↦ (w - q ^ (-m)) ^ (-2 : ℤ) • g w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact windingW_term_eq_zpow_smul m hw hq0
  have hres := TauCeti.Contour.residue_eq_of_order_lt_zero (n := (-2 : ℤ)) (by omega)
    (g := g) (by fun_prop) (by simpa [g] using zpow_ne_zero _ hq0) hev
  have hd : HasDerivAt g (q ^ (-m)) (q ^ (-m)) := by
    simpa [g] using (((hasDerivAt_id (q ^ (-m))).sub_const _).mul_const (q ^ (-m))).const_add
      (q ^ (-2 * m))
  rw [hres, show (-1 - (-2 : ℤ)).toNat = 1 by omega, iteratedDeriv_one, hd.deriv]; simp

/-- Removing the double-pole principal part `1 / (1 - w q^m)^2 - 1 / (1 - w q^m)` yields a
function analytic at `w = q^(-m)` on a punctured neighborhood for every `m ∈ ℤ`. -/
theorem windingW_sub_principalPart_analyticAt {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ windingW w q - (1 / (1 - w * q ^ m) ^ 2 - 1 / (1 - w * q ^ m))) =ᶠ[
        𝓝[≠] (q ^ (-m))] g := by
  have hw₀ : q ^ (-m) ≠ 0 := zpow_ne_zero _ hq0
  obtain ⟨n₁, hn₁⟩ := exists_exhaustingDomain hq0 hq (w := q ^ (-m))
  obtain ⟨n₂, hn₂⟩ := exists_exhaustingDomain hq0 hq (w := (q ^ (-m))⁻¹)
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0 with k
    set N₁ := max n₁ k
    have hs1 := analyticAt_windingW_posFin (w := q ^ (-(k : ℤ))) (q := q)
      ((Finset.range (N₁ + 1)).erase k) fun j hj ↦ by
        have hkj : (k : ℤ) ≠ (j : ℤ) :=
          fun heq ↦ (Finset.mem_erase.mp hj).1 (Int.ofNat.inj heq).symm
        simpa only [zpow_natCast] using one_sub_zpow_mul_zpow_ne_zero hq0 hq hkj
    have hs2 := analyticAt_windingW_negFin (w := q ^ (-(k : ℤ))) (q := q) (Finset.range n₂)
      fun j _ ↦ one_sub_zpow_mul_zpow_ne_zero hq0 hq (by omega)
    let g : ℂ → ℂ := fun w ↦
      (∑ j ∈ (Finset.range (N₁ + 1)).erase k, w * q ^ j / (1 - w * q ^ j) ^ 2) +
        windingWPosTail N₁ w q +
        (∑ j ∈ Finset.range n₂, w * q ^ (-(j + 1 : ℤ)) / (1 - w * q ^ (-(j + 1 : ℤ))) ^ 2) +
        windingWNegTail n₂ w q
    have hg : AnalyticAt ℂ g (q ^ (-(k : ℤ))) :=
      ((hs1.add (analyticAt_windingWPosTail (exhaustingDomain_mono (le_max_left n₁ k) hn₁))).add
        hs2).add (analyticAt_windingWNegTail hw₀ hn₂)
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw₀),
      nhdsNE_one_sub_zpow_ne_zero (q ^ (-(k : ℤ))) hq0 (k : ℤ)] with w hw hne
    have hk : w * q ^ k / (1 - w * q ^ k) ^ 2 =
        1 / (1 - w * q ^ (k : ℤ)) ^ 2 - 1 / (1 - w * q ^ (k : ℤ)) := by
      rw [← zpow_natCast q k]; exact windingW_term_eq_sub_principalPart w q (k : ℤ) hne
    dsimp only [g]
    rw [windingW_eq_sum_add_tails (n₁ := N₁) (n₂ := n₂) hw hq0 hq,
      ← Finset.add_sum_erase (Finset.range (N₁ + 1)) _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n₁ k))), hk]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    set N₂ := max n₂ (k + 1)
    have hs1 := analyticAt_windingW_posFin (w := q ^ (- -((k + 1 : ℕ) : ℤ))) (q := q)
      (Finset.range (n₁ + 1)) fun j _ ↦ by
        have hkj : -((k + 1 : ℕ) : ℤ) ≠ (j : ℤ) := by omega
        simpa only [zpow_natCast] using one_sub_zpow_mul_zpow_ne_zero hq0 hq hkj
    have hs2 := analyticAt_windingW_negFin (w := q ^ (- -((k + 1 : ℕ) : ℤ))) (q := q)
      ((Finset.range N₂).erase k) fun j hj ↦
        one_sub_zpow_mul_zpow_ne_zero hq0 hq fun heq ↦ (Finset.mem_erase.mp hj).1 (by omega)
    let g : ℂ → ℂ := fun w ↦
      (∑ j ∈ Finset.range (n₁ + 1), w * q ^ j / (1 - w * q ^ j) ^ 2) +
        windingWPosTail n₁ w q +
        (∑ j ∈ (Finset.range N₂).erase k,
          w * q ^ (-(j + 1 : ℤ)) / (1 - w * q ^ (-(j + 1 : ℤ))) ^ 2) +
        windingWNegTail N₂ w q
    have hg : AnalyticAt ℂ g (q ^ (- -((k + 1 : ℕ) : ℤ))) :=
      ((hs1.add (analyticAt_windingWPosTail hn₁)).add hs2).add
        (analyticAt_windingWNegTail hw₀ (exhaustingDomain_mono (le_max_left n₂ (k + 1)) hn₂))
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw₀),
      nhdsNE_one_sub_zpow_ne_zero (q ^ (- -((k + 1 : ℕ) : ℤ))) hq0
        (-((k + 1 : ℕ) : ℤ))] with w hw hne
    have hk : w * q ^ (-(k + 1 : ℤ)) / (1 - w * q ^ (-(k + 1 : ℤ))) ^ 2 =
        1 / (1 - w * q ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 -
          1 / (1 - w * q ^ (-((k + 1 : ℕ) : ℤ))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        windingW_term_eq_sub_principalPart w q (-(k + 1 : ℤ))
          (by simpa only [Nat.cast_add, Nat.cast_one] using hne)
    dsimp only [g]
    rw [windingW_eq_sum_add_tails (n₁ := n₁) (n₂ := N₂) hw hq0 hq,
      ← Finset.add_sum_erase (Finset.range N₂) _
        (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n₂ (k + 1)))),
      hk]
    ring

private lemma windingW_split_nhdsNE {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ (-m)) ∧
      (fun w : ℂ ↦ windingW w q) =ᶠ[𝓝[≠] (q ^ (-m))]
        (fun w : ℂ ↦ w * q ^ m / (1 - w * q ^ m) ^ 2) + g := by
  obtain ⟨g, hg, hfg⟩ := windingW_sub_principalPart_analyticAt hq0 hq m
  refine ⟨g, hg, ?_⟩
  filter_upwards [hfg, nhdsNE_one_sub_zpow_ne_zero (q ^ (-m)) hq0 m] with w hgw hne
  simp only [Pi.add_apply, ← hgw, windingW_term_eq_sub_principalPart w q m hne]
  ring

/-- `𝒲(w, q)` has a double pole at `w = q^(-m)` for every `m ∈ ℤ`. -/
theorem meromorphicOrderAt_windingW_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    meromorphicOrderAt (fun w : ℂ ↦ windingW w q) (q ^ (-m)) = -2 := by
  obtain ⟨g, hg, hsplit⟩ := windingW_split_nhdsNE hq0 hq m
  rw [meromorphicOrderAt_congr hsplit, meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt (by
    rw [meromorphicOrderAt_windingW_term hq0 m]
    exact lt_of_lt_of_le (by decide : (-2 : WithTop ℤ) < 0) hg.meromorphicOrderAt_nonneg),
    meromorphicOrderAt_windingW_term hq0 m]

/-- Residue of `𝒲(w, q)` at `w = q^(-m)` (`m ∈ ℤ`) is `+q^(-m)`. -/
theorem residue_windingW_pole {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    TauCeti.Contour.residue (fun w : ℂ ↦ windingW w q) (q ^ (-m)) = q ^ (-m) := by
  obtain ⟨g, hg, hsplit⟩ := windingW_split_nhdsNE hq0 hq m
  rw [TauCeti.Contour.residue_congr_nhdsNE hsplit,
    TauCeti.Contour.residue_add (by fun_prop) hg.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg, add_zero, residue_windingW_term hq0 m]

private lemma hasDerivAt_mul_div_one_sub {w c : ℂ} (h : 1 - w * c ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ z * c / (1 - z * c)) (c / (1 - w * c) ^ 2) w := by
  refine (((hasDerivAt_id w).mul_const c).fun_div
    ((hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).mul_const c)) h).congr_deriv ?_
  simp only [id_eq]; field_simp [h]; ring

/-- Termwise differentiation of `𝒱_+(w, q)` with respect to `w`. -/
theorem hasDerivAt_windingVPlus {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ m ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ windingVPlus z q) (∑' m : ℕ, q ^ m / (1 - w * q ^ m) ^ 2) w := by
  obtain ⟨n, hn⟩ := exists_exhaustingDomain hq0 hq (w := w)
  have hV : IsOpen {z : ℂ | (z, q) ∈ exhaustingDomain n} :=
    (isOpen_exhaustingDomain n).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hn)
  have hKU : Metric.closedBall w r ×ˢ {q} ⊆ exhaustingDomain n := by
    rintro ⟨w', q'⟩ ⟨hp1, hp2⟩; obtain rfl := Set.mem_singleton_iff.mp hp2; exact hcb hp1
  obtain ⟨C₀, C₁, ρ, _, _, _, hρ0, hρ1, _, hbd, _⟩ := windingVPlusTail_compact_majoration hKU
    ((isCompact_closedBall w r).prod isCompact_singleton)
    ⟨(w, q), Metric.mem_closedBall_self hr.le, Set.mem_singleton q⟩
  let F : ℕ → ℂ → ℂ := fun k z ↦ z * q ^ (k + n + 1) / (1 - z * q ^ (k + n + 1))
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball w r) := fun k z hz ↦ by
    have hmul : ‖z * q ^ (k + n + 1)‖ < 1 := by
      rw [show k + n + 1 = (n + 1) + k by omega, pow_add, ← mul_assoc, norm_mul, norm_mul,
        norm_pow, norm_pow]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le))
        (mem_exhaustingDomain_iff_mul_lt_one.mp (hcb (Metric.ball_subset_closedBall hz))).2.2
    exact (by fun_prop (disch := exact one_sub_ne_zero_of_norm_lt_one hmul) :
      DifferentiableAt ℂ (F k) z).differentiableWithinAt
  have hsum_deriv := Complex.hasSum_deriv_of_summable_norm
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0.le hρ1)).mul_left
      (C₀ / (1 - C₁))) hF_diff Metric.isOpen_ball
    (fun k z hz ↦ hbd k (z, q) ⟨Metric.ball_subset_closedBall hz, Set.mem_singleton q⟩)
    (Metric.mem_ball_self hr)
  have htail_hd : HasDerivAt (fun z : ℂ ↦ windingVPlusTail n z q)
      (∑' k : ℕ, deriv (F k) w) w :=
    hsum_deriv.tsum_eq ▸ (analyticAt_windingVPlusTail hn).differentiableAt.hasDerivAt
  have hsum_hd := HasDerivAt.fun_sum (u := Finset.range (n + 1))
    fun m _ ↦ hasDerivAt_mul_div_one_sub (hdiv m)
  have hs_pos : Summable fun m : ℕ ↦ q ^ m / (1 - w * q ^ m) ^ 2 := by
    simpa only [one_mul] using summable_pow_div_one_sub_sq (a := 1) (w := w) hq
  refine ((hsum_hd.fun_add htail_hd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ windingVPlus_eq_sum_add_tail hq)).congr_deriv ?_
  have hF_deriv : ∀ k : ℕ, deriv (F k) w = q ^ (k + n + 1) / (1 - w * q ^ (k + n + 1)) ^ 2 :=
    fun k ↦ (hasDerivAt_mul_div_one_sub (hdiv (k + n + 1))).deriv
  simp_rw [hF_deriv]
  rw [← hs_pos.sum_add_tsum_nat_add (n + 1)]
  exact congr_arg (_ + ·) (tsum_congr fun k ↦ by rw [Nat.add_assoc])

/-- Termwise differentiation of `𝒱_-(w, q)` with respect to `w`. -/
theorem hasDerivAt_windingVMinus {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ windingVMinus z q)
      (∑' m : ℕ, q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) ^ 2) w := by
  have hshift := hasDerivAt_windingVPlus hq0 hq (one_sub_shift_mul_pow_ne_zero hw hdiv)
  have hinv : HasDerivAt (fun z : ℂ ↦ q * z⁻¹) (-q * w⁻¹ ^ 2) w := by
    convert (hasDerivAt_inv hw).const_mul q using 1; rw [inv_pow]; ring
  refine ((hshift.comp w hinv).neg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_nhds_one_sub_zpow_neg_ne_zero hw hq0 hq hdiv] with z hz
    exact windingVMinus_eq_neg_windingVPlus_shift hz.1 hq0 hq hz.2
  · rw [← tsum_mul_right, ← tsum_neg]; refine tsum_congr fun m ↦ ?_
    have hqm := pow_ne_zero (m + 1) hq0
    have hzw : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hzw]; field_simp [hw, hqm, hdiv m, one_sub_shift_mul_pow_ne_zero hw hdiv m]
    rw [pow_succ']; ring

/-- Termwise differentiation of `𝒱(w, q)` with respect to `w`. -/
theorem hasDerivAt_windingV {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ windingV z q)
      ((∑' m : ℕ, q ^ m / (1 - w * q ^ m) ^ 2) +
        ∑' m : ℕ, q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) ^ 2) w := by
  have hp := hasDerivAt_windingVPlus hq0 hq fun m ↦ by simpa using hdiv m
  have hm := hasDerivAt_windingVMinus hw hq0 hq fun m ↦ hdiv (-(m + 1 : ℤ))
  rw [show (fun z : ℂ ↦ windingV z q) = fun z ↦ windingVPlus z q + windingVMinus z q from
    funext fun z ↦ windingV_def z q]
  exact hp.fun_add hm

/-- Equation (7): `𝒲(w, q) = w ∂_w 𝒱(w, q)` away from `w = 0` and `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingW_eq_mul_deriv {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    windingW w q = w * deriv (fun z : ℂ ↦ windingV z q) w := by
  rw [(hasDerivAt_windingV hw hq0 hq hdiv).deriv, windingW_eq_add_split hw hq0 hq, mul_add,
    ← tsum_mul_left, ← tsum_mul_left]
  congr 1 <;> exact tsum_congr fun m ↦ by ring

/-- Equation (8), first identity: `q`-multiplicative periodicity `𝒲(q w, q) = 𝒲(w, q)` for
`w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`, away from `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingW_mul_left {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) : windingW (q * w) q = windingW w q := by
  have hqw : q * w ≠ 0 := mul_ne_zero hq0 hw
  have hdiv_qw : ∀ m : ℤ, 1 - (q * w) * q ^ m ≠ 0 := fun m ↦ by
    simpa only [show (q * w) * q ^ m = w * q ^ (m + 1) by rw [zpow_add_one₀ hq0]; ring] using
      hdiv (m + 1)
  have hd_w : HasDerivAt (fun z : ℂ ↦ windingV z q) (deriv (fun z : ℂ ↦ windingV z q) w) w :=
    (hasDerivAt_windingV hw hq0 hq hdiv).differentiableAt.hasDerivAt
  have hd_qw : HasDerivAt (fun z : ℂ ↦ windingV z q)
      (deriv (fun z : ℂ ↦ windingV z q) (q * w)) (q * w) :=
    (hasDerivAt_windingV hqw hq0 hq hdiv_qw).differentiableAt.hasDerivAt
  have hcomp := hd_qw.comp w (by simpa using (hasDerivAt_id w).const_mul q :
    HasDerivAt (fun z : ℂ ↦ q * z) q w)
  have hshift :
      HasDerivAt (fun z : ℂ ↦ windingV (q * z) q) (deriv (fun z : ℂ ↦ windingV z q) w) w := by
    refine (hd_w.add_const (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhds_one_sub_zpow_ne_zero hw hq0 hq hdiv] with z ⟨hz0, hzdiv⟩
    have hz1 : z ≠ 1 := fun h1 ↦ hzdiv 0 (by simp [h1])
    linear_combination -(windingV_eq_shift_sub_one hz0 hz1 hq0 hq hzdiv)
  have hder : deriv (fun z : ℂ ↦ windingV z q) (q * w) * q = deriv (fun z : ℂ ↦ windingV z q) w :=
    hcomp.unique hshift
  calc windingW (q * w) q = (q * w) * deriv (fun z : ℂ ↦ windingV z q) (q * w) :=
        windingW_eq_mul_deriv hqw hq0 hq hdiv_qw
    _ = w * (deriv (fun z : ℂ ↦ windingV z q) (q * w) * q) := by ring
    _ = w * deriv (fun z : ℂ ↦ windingV z q) w := by rw [hder]
    _ = windingW w q := (windingW_eq_mul_deriv hw hq0 hq hdiv).symm

/-- Equation (8), second identity: inversion symmetry `𝒲(w⁻¹, q) = 𝒲(w, q)` for `w ≠ 0`,
`q ≠ 0`, `‖q‖ < 1`, away from `{1 - w q^m = 0}` (`m ∈ ℤ`). -/
theorem windingW_inv {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) : windingW w⁻¹ q = windingW w q := by
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr (summable_windingW hw hq0 hq).hasSum
  exact (hneg.congr_fun fun m ↦ (windingW_neg_term_eq_inv_term hw hq0 m (hdiv (-m))).symm).tsum_eq

/-! ### Non-vacuity and concrete residue witnesses -/

/-- Non-vacuity witness at `(w, q) = (-1, 1/2)`: the pole divisor is avoided,
`𝒲(-1, 1/2) = -deriv (𝒱(·, 1/2)) (-1)`, and `Re 𝒲(-1, 1/2) ≤ -1/4 < 0`, so `𝒲(-1, 1/2) ≠ 0`. -/
theorem witness_windingW_neg_one_half :
    (∀ m : ℤ, 1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m ≠ 0) ∧
      windingW (-1) (1 / 2) = -deriv (fun z : ℂ ↦ windingV z (1 / 2)) (-1) ∧
      (windingW (-1) (1 / 2)).re ≤ -1 / 4 ∧ windingW (-1) (1 / 2) ≠ 0 := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hq1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hdiv : ∀ m : ℤ, 1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m ≠ 0 := fun m hm ↦ by
    have hre : (1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m).re = 0 := by rw [hm, Complex.zero_re]
    have hpow : (((1 / 2 : ℂ) ^ m).re) = (1 / 2 : ℝ) ^ m := by
      rw [show (1 / 2 : ℂ) ^ m = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hpos : 0 < (1 / 2 : ℝ) ^ m := zpow_pos (by norm_num) m
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num] at hre
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, hpow] at hre; linarith
  have hsum := summable_windingW (w := -1) (by norm_num) hq0 hq1
  have hre_val : ∀ m : ℤ,
      ((-1 : ℂ) * (1 / 2 : ℂ) ^ m / (1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m) ^ 2).re =
        -((1 / 2 : ℝ) ^ m / (1 + (1 / 2 : ℝ) ^ m) ^ 2) := fun m ↦ by
    rw [show (-1 : ℂ) * (1 / 2 : ℂ) ^ m / (1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m) ^ 2 =
      (((-((1 / 2 : ℝ) ^ m / (1 + (1 / 2 : ℝ) ^ m) ^ 2) : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  have hle : (windingW (-1) (1 / 2)).re ≤ -1 / 4 := by
    rw [windingW_def, Complex.re_tsum hsum]
    have hre_sum : Summable fun m : ℤ ↦ (1 / 2 : ℝ) ^ m / (1 + (1 / 2 : ℝ) ^ m) ^ 2 :=
      (Complex.reCLM.summable hsum).neg.congr fun m ↦ by
        change -((-1 : ℂ) * (1 / 2 : ℂ) ^ m / (1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ m) ^ 2).re = _
        rw [hre_val m, neg_neg]
    have h0 : (1 / 4 : ℝ) ≤ ∑' m : ℤ, (1 / 2 : ℝ) ^ m / (1 + (1 / 2 : ℝ) ^ m) ^ 2 :=
      le_trans (by norm_num) (hre_sum.le_tsum 0 fun m _ ↦ by positivity)
    simp_rw [hre_val, tsum_neg]; linarith
  exact ⟨hdiv, by simpa using windingW_eq_mul_deriv (by norm_num) hq0 hq1 hdiv, hle,
    fun h0 ↦ by rw [h0, Complex.zero_re] at hle; linarith⟩

/-- Concrete pole/residue witness at `(w, q) = (1, 1/2)`:
`𝒱_-` is analytic at `w = 1`, `𝒱` has a simple pole at `w = 1` with residue `-1`, and `𝒲` has
a double pole at `w = 1` with residue `+1`. -/
theorem witness_residue_one_half :
    AnalyticAt ℂ (fun w : ℂ ↦ windingVMinus w (1 / 2)) 1 ∧
      meromorphicOrderAt (fun w : ℂ ↦ windingV w (1 / 2)) 1 = -1 ∧
      TauCeti.Contour.residue (fun w : ℂ ↦ windingV w (1 / 2)) 1 = -1 ∧
      meromorphicOrderAt (fun w : ℂ ↦ windingW w (1 / 2)) 1 = -2 ∧
      TauCeti.Contour.residue (fun w : ℂ ↦ windingW w (1 / 2)) 1 = 1 := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hq1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have han := analyticAt_windingVMinus one_ne_zero hq0 hq1 fun m ↦ by
    simpa using one_sub_zpow_mul_zpow_ne_zero hq0 hq1 (m := 0) (k := -(m + 1 : ℤ)) (by omega)
  refine ⟨han, by simpa using meromorphicOrderAt_windingV_pole hq0 hq1 0,
    by simpa using residue_windingV_pole hq0 hq1 0,
    by simpa using meromorphicOrderAt_windingW_pole hq0 hq1 0,
    by simpa using residue_windingW_pole hq0 hq1 0⟩

end Papers.arxiv_2510_04558

end
