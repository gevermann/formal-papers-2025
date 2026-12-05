module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.HardyCutoffs
public import Papers.arxiv_2512_04479.SecondOrderTaylor

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Hardy-Cutoff Approximation in Reduced Variations and Bilinear Second-Variation Bound

Density of variations vanishing on an open neighborhood of the broken set $\mathcal{B}_h$ inside
the reduced variation space $\mathcal{S}_h$, together with compact exhaustion and Hardy collar
bounds and the boundedness estimate for the bilinear second variation $\delta^2 E^*_\varepsilon$,
under standard Lean axioms.

## Main results

* `Papers.arxiv_2512_04479.exists_goodSet_compact_exhaustion`.
* `Papers.arxiv_2512_04479.setIntegral_split_broken_good`.
* `Papers.arxiv_2512_04479.exists_supported_goodSet_approx`.
* `Papers.arxiv_2512_04479.exists_secondVariationBilin_bound`.
* `Papers.arxiv_2512_04479.hardy_firstOrder_collar_L2_bound`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4, Theorem 4.2: density of variations supported away from
    $\mathcal{B}_h$ in value and strain (`exists_supported_goodSet_approx`) and continuity of the
    bilinear second variation (`exists_secondVariationBilin_bound`), together with the shared
    compact exhaustion and first-order Hardy collar helpers used for Theorem 4.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section HardyApproximation

variable {lam : ℝ}

/-- Compact exhaustion of `(0, lam) \ brokenSet hlam h` by finitely many pairwise disjoint
maximal open components `(a i, b i)` leaving tail integral `≤ θ` for any integrable density `f`. -/
theorem exists_goodSet_compact_exhaustion (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo 0 lam) volume)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (m : ℕ) (a b : Fin m → ℝ) (K_set : Set ℝ),
      (∀ i, a i < b i) ∧
      (∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam \ brokenSet hlam h) ∧
      (∀ i, a i = 0 ∨ a i ∈ brokenSet hlam h) ∧
      (∀ i, b i = lam ∨ b i ∈ brokenSet hlam h) ∧
      (Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      K_set ⊆ Ioo 0 lam \ brokenSet hlam h ∧
      K_set ⊆ ⋃ i : Fin m, Ioo (a i) (b i) ∧
      ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, f y ≤ θ := by
  classical
  obtain ⟨_, _, hh_str⟩ := (mem_admissibleSet_iff hlam h).1 hh
  let K : ℕ → Set ℝ := fun k ↦
    {y ∈ Icc (lam / (k + 3 : ℝ)) (lam - lam / (k + 3 : ℝ)) |
      1 / (k + 1 : ℝ) ≤ invDefStrain hlam h y}
  have hK_sub_Ioo : ∀ k, K k ⊆ Ioo 0 lam \ brokenSet hlam h := fun k y hy ↦ by
    have hk3 : (3 : ℝ) ≤ k + 3 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hlt1 : 0 < lam / (k + 3 : ℝ) := div_pos hlam (by positivity)
    have hlt2 : lam / (k + 3 : ℝ) < lam := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    refine ⟨⟨lt_of_lt_of_le hlt1 hy.1.1, lt_of_le_of_lt hy.1.2 (by linarith)⟩, fun hm ↦ ?_⟩
    linarith [hy.2, ((mem_brokenSet_iff hlam h y).1 hm).2,
      show (0 : ℝ) < 1 / (k + 1 : ℝ) from by positivity]
  have hK_mono : Monotone K := fun i j hij y hy ↦ by
    have h1 : lam / (j + 3 : ℝ) ≤ lam / (i + 3 : ℝ) := div_le_div_of_nonneg_left hlam.le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)
    have h2 : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ⟨⟨h1.trans hy.1.1, hy.1.2.trans (by linarith)⟩, h2.trans hy.2⟩
  have hK_union : (⋃ k : ℕ, K k) = Ioo 0 lam \ brokenSet hlam h := by
    refine Subset.antisymm (iUnion_subset hK_sub_Ioo) fun y ⟨hyIoo, hnotB⟩ ↦ ?_
    have hpos : 0 < invDefStrain hlam h y := lt_of_le_of_ne (hh_str y (Ioo_subset_Icc_self hyIoo))
      fun h0 ↦ hnotB ((mem_brokenSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo, h0.symm⟩)
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hpos
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (div_pos hyIoo.1 hlam)
    obtain ⟨k₃, hk₃⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hyIoo.2) hlam)
    let k := max k₁ (max k₂ k₃)
    have hlam_lt : ∀ {j : ℕ} {z : ℝ}, 1 / (j + 1 : ℝ) < z / lam → j + 1 ≤ k + 3 →
        lam / (k + 3 : ℝ) < z := fun {j z} hj hjk ↦ by
      have hle : (1 : ℝ) / (k + 3 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjk)
      have h1 : lam / (k + 3 : ℝ) ≤ lam * (1 / (j + 1 : ℝ)) := by
        rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_left (by simpa using hle) hlam.le
      have h2 := (lt_div_iff₀ hlam).1 hj; nlinarith
    refine mem_iUnion.2 ⟨k, ⟨⟨(hlam_lt hk₂ (by dsimp [k]; omega)).le,
      by linarith [hlam_lt hk₃ (by dsimp [k]; omega)]⟩, (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)).trans hk₁.le⟩⟩
  have hK_meas : ∀ k, MeasurableSet (K k) := fun k ↦
    isClosed_Icc.measurableSet.inter
      (isClosed_le continuous_const (continuous_invDefStrain hlam h)).measurableSet
  have ht_mon := MeasureTheory.tendsto_setIntegral_of_monotone hK_meas hK_mono
    (hf_int.mono_set (hK_union ▸ sdiff_subset))
  rw [hK_union] at ht_mon
  obtain ⟨k, hk_tail⟩ := Metric.tendsto_atTop.1 ht_mon θ hθ
  have htail_bound : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K k, f y ≤ θ := by
    have hsplit : ∫ y in Ioo 0 lam \ brokenSet hlam h, f y =
        (∫ y in K k, f y) + ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K k, f y := by
      conv_lhs => rw [← union_sdiff_cancel (hK_sub_Ioo k)]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_Ioo.diff (measurableSet_brokenSet hlam h)).diff (hK_meas k))
        (hf_int.mono_set ((hK_sub_Ioo k).trans sdiff_subset))
        (hf_int.mono_set (sdiff_subset.trans sdiff_subset))
    have hd := hk_tail k le_rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
  have hcomp_cov : ∀ x : K k, ∃ p : ℝ × ℝ, p.1 < x.1 ∧ x.1 < p.2 ∧
      Ioo p.1 p.2 ⊆ Ioo 0 lam \ brokenSet hlam h ∧ (p.1 = 0 ∨ p.1 ∈ brokenSet hlam h) ∧
      (p.2 = lam ∨ p.2 ∈ brokenSet hlam h) ∧ ∀ a' b', Ioo a' b' ⊆ Ioo 0 lam \ brokenSet hlam h →
        ¬ Disjoint (Ioo p.1 p.2) (Ioo a' b') → Ioo a' b' ⊆ Ioo p.1 p.2 := fun x ↦ by
    obtain ⟨a, b, ha, hb, hsub, hae, hbe, hmax⟩ := open_good_component hlam h (hK_sub_Ioo k x.2)
    exact ⟨(a, b), ha, hb, hsub, hae, hbe, hmax⟩
  choose comp hcomp using hcomp_cov
  have hK_comp : IsCompact (K k) := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le continuous_const (continuous_invDefStrain hlam h)))
    fun _ hy ↦ hy.1
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : K k ↦ Ioo (comp x).1 (comp x).2)
    (fun _ ↦ isOpen_Ioo) fun y hy ↦
      mem_iUnion.2 ⟨⟨y, hy⟩, (hcomp ⟨y, hy⟩).1, (hcomp ⟨y, hy⟩).2.1⟩
  let S : Finset (ℝ × ℝ) := t.image comp
  let m : ℕ := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let a : Fin m → ℝ := fun i ↦ (e i).1.1
  let b : Fin m → ℝ := fun i ↦ (e i).1.2
  have hp_mem : ∀ i : Fin m, ∃ x : K k, a i = (comp x).1 ∧ b i = (comp x).2 := fun i ↦
    let ⟨x, _, hxeq⟩ := Finset.mem_image.1 (e i).2
    ⟨x, congrArg Prod.fst hxeq.symm, congrArg Prod.snd hxeq.symm⟩
  have hab : ∀ i, a i < b i := fun i ↦ by
    obtain ⟨x, ha_eq, hb_eq⟩ := hp_mem i; rw [ha_eq, hb_eq]; exact (hcomp x).1.trans (hcomp x).2.1
  have hsub_ab : ∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam \ brokenSet hlam h := fun i ↦ by
    obtain ⟨x, ha_eq, hb_eq⟩ := hp_mem i; rw [ha_eq, hb_eq]; exact (hcomp x).2.2.1
  have ha_end : ∀ i, a i = 0 ∨ a i ∈ brokenSet hlam h := fun i ↦ by
    obtain ⟨x, ha_eq, _⟩ := hp_mem i; rw [ha_eq]; exact (hcomp x).2.2.2.1
  have hb_end : ∀ i, b i = lam ∨ b i ∈ brokenSet hlam h := fun i ↦ by
    obtain ⟨x, _, hb_eq⟩ := hp_mem i; rw [hb_eq]; exact (hcomp x).2.2.2.2.1
  have hdisj : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
    intro i j hij; by_contra hnotd
    obtain ⟨xi, hai, hbi⟩ := hp_mem i; obtain ⟨xj, haj, hbj⟩ := hp_mem j
    have h1 : Ioo (a j) (b j) ⊆ Ioo (a i) (b i) := by
      rw [hai, hbi]; exact (hcomp xi).2.2.2.2.2 (a j) (b j) (hsub_ab j) (by rwa [← hai, ← hbi])
    have h2 : Ioo (a i) (b i) ⊆ Ioo (a j) (b j) := by
      rw [haj, hbj]; exact (hcomp xj).2.2.2.2.2 (a i) (b i) (hsub_ab i)
        (fun hd ↦ hnotd (by rw [← haj, ← hbj] at hd; exact hd.symm))
    have h12 := (Ioo_subset_Ioo_iff (hab i)).1 h2
    have h21 := (Ioo_subset_Ioo_iff (hab j)).1 h1
    exact hij (e.injective (Subtype.ext (Prod.ext
      (le_antisymm h21.1 h12.1) (le_antisymm h12.2 h21.2))))
  have hKk_sub : K k ⊆ ⋃ i : Fin m, Ioo (a i) (b i) := fun y hyK ↦ by
    obtain ⟨x, hxt, hyI⟩ := mem_iUnion₂.1 (ht hyK)
    obtain ⟨i, hi⟩ := e.surjective ⟨comp x, Finset.mem_image_of_mem comp hxt⟩
    exact mem_iUnion.2 ⟨i, by dsimp [a, b]; rw [congrArg Subtype.val hi]; exact hyI⟩
  exact ⟨m, a, b, K k, hab, hsub_ab, ha_end, hb_end, hdisj, hK_sub_Ioo k, hKk_sub, htail_bound⟩

private lemma exists_collar_delta_sum_lt (hlam : 0 < lam) {h : BarH2 lam} {m : ℕ}
    (hm_pos : 0 < m) {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    (hsub_ab : ∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam \ brokenSet hlam h) (η : BarH2 lam)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, δ ≤ 1 ∧ (∀ i : Fin m, 5 * δ ≤ b i - a i) ∧
      ∑ i : Fin m, ((∫ t in a i..a i + δ, invDefCurv η t ^ 2) +
        (∫ t in b i - δ..b i, invDefCurv η t ^ 2)) < θ := by
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm_pos)
  let d_min : ℝ := (Finset.univ : Finset (Fin m)).inf' hne_fin fun i ↦ (b i - a i) / 5
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff hne_fin).2 fun i _ ↦ by linarith [hab i]
  let g_ind : ℝ → ℝ := (Ioo 0 lam).indicator fun y ↦ invDefCurv η y ^ 2
  have hg_int : Integrable g_ind volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (memLp_invDefCurv η).integrable_sq
  have hcollar_tendsto : ∀ i : Fin m,
      Tendsto (fun δ : ℝ ↦ (∫ t in a i..a i + δ, invDefCurv η t ^ 2) +
        (∫ t in b i - δ..b i, invDefCurv η t ^ 2)) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hL : Tendsto (fun δ : ℝ ↦ ∫ t in a i..a i + δ, invDefCurv η t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x ↦ ∫ t in a i..x, g_ind t) (𝓝 (a i)) (𝓝 0) := by
        simpa using (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg_int.intervalIntegrable) (a i)).tendsto (a i)
      have ht : Tendsto (fun δ : ℝ ↦ a i + δ) (𝓝[>] 0) (𝓝 (a i)) := by
        simpa using ((tendsto_const_nhds (x := a i)).add
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine (hc.comp ht).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hab i))] with δ hδ
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (a i + δ)] with t ht htu
      rw [uIoc_of_le (by linarith [hδ.1])] at htu
      have htIoo : t ∈ Ioo (a i) (b i) :=
        ⟨htu.1, (lt_of_le_of_ne htu.2 ht).trans (by linarith [hδ.2])⟩
      exact indicator_of_mem (hsub_ab i htIoo).1 _
    have hR : Tendsto (fun δ : ℝ ↦ ∫ t in b i - δ..b i, invDefCurv η t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x ↦ ∫ t in b i..x, g_ind t) (𝓝 (b i)) (𝓝 0) := by
        simpa using (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg_int.intervalIntegrable) (b i)).tendsto (b i)
      have ht : Tendsto (fun δ : ℝ ↦ b i - δ) (𝓝[>] 0) (𝓝 (b i)) := by
        simpa using ((tendsto_const_nhds (x := b i)).sub
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hneg : Tendsto (fun δ : ℝ ↦ -∫ t in b i..b i - δ, g_ind t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.comp ht).neg
      refine hneg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hab i))] with δ hδ
      rw [← intervalIntegral.integral_symm]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (b i)] with t ht htu
      rw [uIoc_of_le (by linarith [hδ.1])] at htu
      have htIoo : t ∈ Ioo (a i) (b i) :=
        ⟨(by linarith [hδ.2] : a i < b i - δ).trans htu.1, lt_of_le_of_ne htu.2 ht⟩
      exact indicator_of_mem (hsub_ab i htIoo).1 _
    simpa only [add_zero] using hL.add hR
  obtain ⟨r_c, hr_c, hball_c⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcollar_tendsto i) θ hθ
  let δ : ℝ := min 1 (min (d_min / 2) (r_c / 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hd_min_pos) (half_pos hr_c))
  have hδ_lt : δ < d_min :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hd_min_pos)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun i ↦ ?_, ?_⟩
  · have := hδ_lt.trans_le (Finset.inf'_le (f := fun j ↦ (b j - a j) / 5) (Finset.mem_univ i))
    linarith
  · have hd := hball_c hδ_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_c))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))] at hd
    exact hd

/-- Splitting of an integrable integral on `(0, lam)` into the broken set, the uncovered
complement, and finitely many pairwise disjoint open good-set components `(a i, b i)`. -/
theorem setIntegral_split_broken_good {hlam : 0 < lam} {h : BarH2 lam} {m : ℕ} {a b : Fin m → ℝ}
    (hsub_ab : ∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam \ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    {F : ℝ → ℝ} (hF : IntegrableOn F (Ioo 0 lam) volume) :
    ∫ y in Ioo 0 lam, F y =
      (∫ y in Ioo 0 lam ∩ brokenSet hlam h, F y) +
      (∫ y in (Ioo 0 lam \ brokenSet hlam h) \ ⋃ i : Fin m, Ioo (a i) (b i), F y) +
      ∑ i : Fin m, ∫ y in Ioo (a i) (b i), F y := by
  let G_int : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hG_meas : MeasurableSet G_int := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hG_sub : G_int ⊆ Ioo 0 lam \ brokenSet hlam h := iUnion_subset hsub_ab
  have hs1 : ∫ y in Ioo 0 lam, F y =
      (∫ y in Ioo 0 lam ∩ brokenSet hlam h, F y) + ∫ y in Ioo 0 lam \ brokenSet hlam h, F y := by
    conv_lhs => rw [← inter_union_sdiff (Ioo 0 lam) (brokenSet hlam h)]
    exact MeasureTheory.setIntegral_union disjoint_inf_sdiff
      (measurableSet_Ioo.diff (measurableSet_brokenSet hlam h))
      (hF.mono_set inter_subset_left) (hF.mono_set sdiff_subset)
  have hs2 : ∫ y in Ioo 0 lam \ brokenSet hlam h, F y =
      (∫ y in G_int, F y) + ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, F y := by
    conv_lhs => rw [← union_sdiff_cancel hG_sub]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_Ioo.diff (measurableSet_brokenSet hlam h)).diff hG_meas)
      (hF.mono_set (hG_sub.trans sdiff_subset))
      (hF.mono_set (sdiff_subset.trans sdiff_subset))
  have hG_sum : ∫ y in G_int, F y = ∑ i : Fin m, ∫ y in Ioo (a i) (b i), F y :=
    MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hdisj
      (fun i ↦ hF.mono_set (fun y hy ↦ (hsub_ab i hy).1))
  linarith

/-- **Density of `goodSet`-supported variations in `reducedVariations`**: every
`η ∈ reducedVariations hlam h` can be approximated in `BarH2 lam` by variations
`φ ∈ reducedVariations hlam h` that vanish identically on an open neighborhood of
`brokenSet hlam h`. -/
theorem exists_supported_goodSet_approx (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {η : BarH2 lam} (hη : η ∈ reducedVariations hlam h)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ φ ∈ reducedVariations hlam h, ‖φ - η‖ ≤ γ ∧
      ∃ U_B : Set ℝ, IsOpen U_B ∧ brokenSet hlam h ⊆ U_B ∧
        ∀ y ∈ U_B ∩ Icc 0 lam, invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0 := by
  classical
  obtain ⟨hη_adm, hη_strB, hη_valB⟩ := (mem_reducedVariations_iff hlam h η).1 hη
  have hη_test : η ∈ testSubmodule hlam := ((mem_admissibleVariations_iff hlam h η).1 hη_adm).1
  rcases (brokenSet hlam h).eq_empty_or_nonempty with hemp | _
  · exact ⟨η, hη, by simpa using hγ.le, ∅, isOpen_empty, hemp.subset, by simp⟩
  let C_P : ℝ := 2 * lam + 2 * lam ^ 2 + 1
  have hCP_pos : 0 < C_P := by dsimp [C_P]; positivity
  let τ : ℝ := γ / (2 * C_P)
  have hτ_pos : 0 < τ := div_pos hγ (by positivity)
  have hcurv_int : IntegrableOn (fun y ↦ invDefCurv η y ^ 2) (Ioo 0 lam) volume :=
    (memLp_invDefCurv η).integrable_sq
  obtain ⟨m, a, b, K_set, hab, hsub_ab, ha_end, hb_end, hdisj, _, hKk_sub, htail_bound⟩ :=
    exists_goodSet_compact_exhaustion hlam hh hcurv_int (by positivity : 0 < τ ^ 2 / 4)
  have hcurv_B : invDefCurv η =ᵐ[volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 :=
    ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam η (isClosed_brokenSet hlam h) hη_strB
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hKk_empty : K_set = ∅ := eq_empty_of_subset_empty fun y hy ↦ by
      obtain ⟨i, _⟩ := mem_iUnion.1 (hKk_sub hy); exact Fin.elim0 (hm0 ▸ i)
    have htot : ∫ y in Ioo 0 lam, invDefCurv η y ^ 2 ≤ τ ^ 2 / 4 := by
      have hsplit : ∫ y in Ioo 0 lam, invDefCurv η y ^ 2 =
          (∫ y in Ioo 0 lam ∩ brokenSet hlam h, invDefCurv η y ^ 2) +
            ∫ y in Ioo 0 lam \ brokenSet hlam h, invDefCurv η y ^ 2 := by
        conv_lhs => rw [← inter_union_sdiff (Ioo 0 lam) (brokenSet hlam h)]
        exact MeasureTheory.setIntegral_union disjoint_inf_sdiff
          (measurableSet_Ioo.diff (measurableSet_brokenSet hlam h))
          (hcurv_int.mono_set inter_subset_left) (hcurv_int.mono_set sdiff_subset)
      have h0_B : ∫ y in Ioo 0 lam ∩ brokenSet hlam h, invDefCurv η y ^ 2 = 0 := by
        rw [MeasureTheory.integral_congr_ae (show (fun y ↦ invDefCurv η y ^ 2) =ᵐ[
          volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 from
          hcurv_B.mono fun y hy ↦ by simp [hy])]; simp
      have hdiff : (Ioo 0 lam \ brokenSet hlam h) \ K_set = Ioo 0 lam \ brokenSet hlam h := by
        simp [hKk_empty]
      linarith [hdiff ▸ htail_bound]
    have h0_mem : (0 : BarH2 lam) ∈ reducedVariations hlam h :=
      (mem_reducedVariations_iff hlam h 0).2 ⟨(mem_admissibleVariations_iff hlam h 0).2
        ⟨Submodule.zero_mem _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    refine ⟨0, h0_mem, ?_, univ, isOpen_univ, subset_univ _, fun _ _ ↦ by simp⟩
    rw [zero_sub, norm_neg]
    have hsq := (poincare_barH2_test hlam hη_test).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot) hCP_pos.le)
    rw [show τ ^ 2 / 4 = (τ / 2) ^ 2 by ring, Real.sqrt_sq (half_pos hτ_pos).le] at hsq
    have hhalf : C_P * (τ / 2) = γ / 4 := by dsimp [τ]; field_simp [hCP_pos.ne']; ring
    dsimp [C_P] at hsq hhalf; linarith
  obtain ⟨δ, hδ_pos, _, hlen_5δ, hδ_sum⟩ := exists_collar_delta_sum_lt hlam hm_pos hab
    hsub_ab η (by positivity : 0 < (τ / 2) ^ 2 / 9250)
  let sL : Fin m → ℝ → ℝ := fun i y ↦ (y - (a i + δ / 2)) / (δ / 2)
  let sR : Fin m → ℝ → ℝ := fun i y ↦ ((b i - δ / 2) - y) / (δ / 2)
  let cutL : Fin m → ℝ → ℝ := fun i y ↦ if a i ∈ brokenSet hlam h then quinticStep (sL i y) else 1
  let cutL' : Fin m → ℝ → ℝ := fun i y ↦
    if a i ∈ brokenSet hlam h then (δ / 2)⁻¹ * quinticStepDeriv (sL i y) else 0
  let cutL'' : Fin m → ℝ → ℝ := fun i y ↦
    if a i ∈ brokenSet hlam h then ((δ / 2) ^ 2)⁻¹ * quinticStepDeriv2 (sL i y) else 0
  let cutR : Fin m → ℝ → ℝ := fun i y ↦ if b i ∈ brokenSet hlam h then quinticStep (sR i y) else 1
  let cutR' : Fin m → ℝ → ℝ := fun i y ↦
    if b i ∈ brokenSet hlam h then -(δ / 2)⁻¹ * quinticStepDeriv (sR i y) else 0
  let cutR'' : Fin m → ℝ → ℝ := fun i y ↦
    if b i ∈ brokenSet hlam h then ((δ / 2) ^ 2)⁻¹ * quinticStepDeriv2 (sR i y) else 0
  let c : Fin m → ℝ → ℝ := fun i y ↦ cutL i y * cutR i y
  let c' : Fin m → ℝ → ℝ := fun i y ↦ cutL' i y * cutR i y + cutL i y * cutR' i y
  let c'' : Fin m → ℝ → ℝ := fun i y ↦
    cutL'' i y * cutR i y + 2 * cutL' i y * cutR' i y + cutL i y * cutR'' i y
  have hcut_d : ∀ i y, HasDerivAt (cutL i) (cutL' i y) y ∧ HasDerivAt (cutL' i) (cutL'' i y) y ∧
      HasDerivAt (cutR i) (cutR' i y) y ∧ HasDerivAt (cutR' i) (cutR'' i y) y := fun i y ↦ by
    have hsL : HasDerivAt (sL i) (δ / 2)⁻¹ y := by
      simpa [sL, div_eq_mul_inv] using ((hasDerivAt_id y).sub_const (a i + δ / 2)).div_const (δ / 2)
    have hsR : HasDerivAt (sR i) (-(δ / 2)⁻¹) y := by
      simpa [sR, div_eq_mul_inv] using
        ((hasDerivAt_id y).const_sub (b i - δ / 2)).div_const (δ / 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [cutL, cutL']
      split_ifs <;> [exact ((hasDerivAt_quinticStep _).comp y hsL).congr_deriv (by ring);
        exact hasDerivAt_const y 1]
    · dsimp [cutL', cutL'']
      split_ifs <;> [exact (((hasDerivAt_quinticStepDeriv _).comp y hsL).const_mul _).congr_deriv
        (by ring); exact hasDerivAt_const y 0]
    · dsimp [cutR, cutR']
      split_ifs <;> [exact ((hasDerivAt_quinticStep _).comp y hsR).congr_deriv (by ring);
        exact hasDerivAt_const y 1]
    · dsimp [cutR', cutR'']
      split_ifs <;> [exact (((hasDerivAt_quinticStepDeriv _).comp y hsR).const_mul _).congr_deriv
        (by ring); exact hasDerivAt_const y 0]
  have hc_d1 : ∀ i y, HasDerivAt (c i) (c' i y) y := fun i y ↦ (hcut_d i y).1.mul (hcut_d i y).2.2.1
  have hc_d2 : ∀ i y, HasDerivAt (c' i) (c'' i y) y := fun i y ↦
    (((hcut_d i y).2.1.mul (hcut_d i y).2.2.1).add
      ((hcut_d i y).1.mul (hcut_d i y).2.2.2)).congr_deriv (by dsimp [c'']; ring)
  have hc_cont : ∀ i, Continuous (c i) ∧ Continuous (c' i) ∧ Continuous (c'' i) := fun i ↦ by
    have hc_at : ∀ {f f' : ℝ → ℝ}, (∀ y, HasDerivAt f (f' y) y) → Continuous f :=
      fun hd ↦ continuous_iff_continuousAt.2 fun y ↦ (hd y).continuousAt
    have hL0 := hc_at fun y ↦ (hcut_d i y).1; have hL1 := hc_at fun y ↦ (hcut_d i y).2.1
    have hR0 := hc_at fun y ↦ (hcut_d i y).2.2.1; have hR1 := hc_at fun y ↦ (hcut_d i y).2.2.2
    have hL2 : Continuous (cutL'' i) := by
      dsimp [cutL'', sL]; split_ifs
      · exact continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop))
      · exact continuous_const
    have hR2 : Continuous (cutR'' i) := by
      dsimp [cutR'', sR]; split_ifs
      · exact continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop))
      · exact continuous_const
    refine ⟨hc_at (hc_d1 i), hc_at (hc_d2 i), by dsimp [c'']; fun_prop⟩
  have hη_memLp_i : ∀ i, MemLp (invDefStrain hlam η) 2 (volume.restrict (Ioo (a i) (b i))) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩
        (invDefVal hlam η) (invDefStrain hlam η) 1 := fun i ↦ by
    have _ : IsFiniteMeasure (volume.restrict (Ioo (a i) (b i))) := ⟨by simp [Real.volume_Ioo]⟩
    obtain ⟨Cs, hCs⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_invDefStrain hlam η).continuousOn
    have h0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
        (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 η))
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 η)) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 η)).hasWeakLineDerivOn 1
    have hval_ae : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 η) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 lam)] invDefVal hlam η := by
      rw [TauCeti.Wkp.value_lowerOrder_one η]; exact value_ae_eq_invDefVal hlam η
    refine ⟨MemLp.of_bound ((continuous_invDefStrain hlam η).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) Cs (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hCs y (Ioo_subset_Icc_self hy)),
      ((h0.mono (show (⟨Ioo (a i) (b i), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from
        fun y hy ↦ (hsub_ab i hy).1)).congr_ae (ae_restrict_of_ae_restrict_of_subset
        (fun y hy ↦ (hsub_ab i hy).1) hval_ae)).congr_ae_deriv
        (ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hsub_ab i hy).1)
          (gradient_lowerOrder_ae_eq_invDefStrain hlam η))⟩
  have hweak_η : ∀ i, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩
      (invDefStrain hlam η) (invDefCurv η) 1 := fun i ↦ by
    have h0 := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder η).mono
      (show (⟨Ioo (a i) (b i), isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from
        fun y hy ↦ (hsub_ab i hy).1)
    exact (h0.congr_ae (ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hsub_ab i hy).1)
      (gradient_lowerOrder_ae_eq_invDefStrain hlam η))).congr_ae_deriv
        (Eventually.of_forall fun y ↦ (invDefCurv_def η y).symm)
  have hleib2 : ∀ i, MemLp (fun y ↦ c'' i y * invDefVal hlam η y +
      2 * c' i y * invDefStrain hlam η y + c i y * invDefCurv η y) 2
      (volume.restrict (Ioo (a i) (b i))) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩
        (fun y ↦ c' i y * invDefVal hlam η y + c i y * invDefStrain hlam η y)
        (fun y ↦ c'' i y * invDefVal hlam η y +
          2 * c' i y * invDefStrain hlam η y + c i y * invDefCurv η y) 1 := fun i ↦ by
    have hA := hasWeakLineDerivOn_mul_of_hasDerivAt (hab i) (hc_d2 i) (hc_cont i).2.2
      (continuous_invDefVal hlam η).continuousOn (hη_memLp_i i).1 (hη_memLp_i i).2
    have hB := hasWeakLineDerivOn_mul_of_hasDerivAt (hab i) (hc_d1 i) (hc_cont i).2.1
      (continuous_invDefStrain hlam η).continuousOn
      ((memLp_invDefCurv η).mono_measure
        (Measure.restrict_mono (fun y hy ↦ (hsub_ab i hy).1) le_rfl)) (hweak_η i)
    refine ⟨(hA.1.add hB.1).ae_eq (Eventually.of_forall fun _ ↦ by rw [Pi.add_apply]; ring),
      (hA.2.add hB.2).congr_ae_deriv (Eventually.of_forall fun _ ↦ by rw [Pi.add_apply]; ring)⟩
  have hbdy_zero : ∀ i,
      (a i ∈ brokenSet hlam h → ∀ y ≤ a i + δ / 2, c i y = 0 ∧ c' i y = 0) ∧
      (b i ∈ brokenSet hlam h → ∀ y ≥ b i - δ / 2, c i y = 0 ∧ c' i y = 0) := fun i ↦ by
    refine ⟨fun haB y hy ↦ ?_, fun hbB y hy ↦ ?_⟩
    · have hle : sL i y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le
      have h1 : cutL i y = 0 := by
        dsimp [cutL]; split_ifs; exact quinticStep_eq_zero_of_le_zero hle
      have h2 : cutL' i y = 0 := by
        dsimp [cutL']; split_ifs; rw [quinticStepDeriv_eq_zero_of_le_zero hle, mul_zero]
      exact ⟨by simp [c, h1], by simp [c', h1, h2]⟩
    · have hle : sR i y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le
      have h1 : cutR i y = 0 := by
        dsimp [cutR]; split_ifs; exact quinticStep_eq_zero_of_le_zero hle
      have h2 : cutR' i y = 0 := by
        dsimp [cutR']; split_ifs; rw [quinticStepDeriv_eq_zero_of_le_zero hle, mul_zero]
      exact ⟨by simp [c, h1], by simp [c', h1, h2]⟩
  obtain ⟨φ, hφ_Icc, hφ_out, hφ_curv⟩ := exists_barH2_piecewise_glue hlam a b hab
    (fun i y hy ↦ (hsub_ab i hy).1) hdisj
    (fun i y ↦ c i y * invDefVal hlam η y)
    (fun i y ↦ c' i y * invDefVal hlam η y + c i y * invDefStrain hlam η y)
    (fun i y ↦ c'' i y * invDefVal hlam η y +
      2 * c' i y * invDefStrain hlam η y + c i y * invDefCurv η y)
    (fun i ↦ (hc_cont i).1.continuousOn.mul (continuous_invDefVal hlam η).continuousOn)
    (fun i ↦ ((hc_cont i).2.1.continuousOn.mul (continuous_invDefVal hlam η).continuousOn).add
      ((hc_cont i).1.continuousOn.mul (continuous_invDefStrain hlam η).continuousOn))
    (fun i y hy ↦ (hc_d1 i y).mul (hasDerivAt_invDefVal hlam η (hsub_ab i hy).1))
    (fun i ↦ (hleib2 i).1) (fun i ↦ (hleib2 i).2)
    (fun θ hθ0 hθl ↦ Finset.sum_eq_zero fun i _ ↦ by
      have ha0 : c i (a i) * invDefVal hlam η (a i) * θ (a i) = 0 := (ha_end i).elim
        (fun h0 ↦ by rw [h0, hθ0, mul_zero])
        (fun haB ↦ by rw [((hbdy_zero i).1 haB (a i) (by linarith)).1]; ring)
      have hb0 : c i (b i) * invDefVal hlam η (b i) * θ (b i) = 0 := (hb_end i).elim
        (fun hl ↦ by rw [hl, hθl, mul_zero])
        (fun hbB ↦ by rw [((hbdy_zero i).2 hbB (b i) (by linarith)).1]; ring)
      linarith)
    (fun θ hθ0 hθl ↦ Finset.sum_eq_zero fun i _ ↦ by
      have ha0 : (c' i (a i) * invDefVal hlam η (a i) +
          c i (a i) * invDefStrain hlam η (a i)) * θ (a i) = 0 := (ha_end i).elim
        (fun h0 ↦ by rw [h0, hθ0, mul_zero])
        (fun haB ↦ by rw [((hbdy_zero i).1 haB (a i) (by linarith)).1,
          ((hbdy_zero i).1 haB (a i) (by linarith)).2]; ring)
      have hb0 : (c' i (b i) * invDefVal hlam η (b i) +
          c i (b i) * invDefStrain hlam η (b i)) * θ (b i) = 0 := (hb_end i).elim
        (fun hl ↦ by rw [hl, hθl, mul_zero])
        (fun hbB ↦ by rw [((hbdy_zero i).2 hbB (b i) (by linarith)).1,
          ((hbdy_zero i).2 hbB (b i) (by linarith)).2]; ring)
      linarith)
  let J : Fin m → Set ℝ := fun i ↦
    Icc (if a i ∈ brokenSet hlam h then a i + δ / 2 else a i)
      (if b i ∈ brokenSet hlam h then b i - δ / 2 else b i)
  let U_B : Set ℝ := (⋃ i : Fin m, J i)ᶜ
  have hUB_open : IsOpen U_B := (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc).isOpen_compl
  have hB_sub_UB : brokenSet hlam h ⊆ U_B := fun y hyB hm ↦ by
    obtain ⟨i, hyJ⟩ := mem_iUnion.1 hm; dsimp [J] at hyJ
    have hlt_a : a i < y := by
      by_cases haB : a i ∈ brokenSet hlam h
      · linarith [show a i + δ / 2 ≤ y by simpa [haB] using hyJ.1]
      · exact lt_of_le_of_ne (by simpa [haB] using hyJ.1) fun h0 ↦ haB (h0 ▸ hyB)
    have hlt_b : y < b i := by
      by_cases hbB : b i ∈ brokenSet hlam h
      · linarith [show y ≤ b i - δ / 2 by simpa [hbB] using hyJ.2]
      · exact lt_of_le_of_ne (by simpa [hbB] using hyJ.2) fun h0 ↦ hbB (h0.symm ▸ hyB)
    exact (hsub_ab i ⟨hlt_a, hlt_b⟩).2 hyB
  have hφ_zero_UB : ∀ y ∈ U_B ∩ Icc 0 lam,
      invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0 := fun y ⟨hyUB, hyIcc⟩ ↦ by
    by_cases hex_i : ∃ i : Fin m, y ∈ Icc (a i) (b i)
    · obtain ⟨i, hyI⟩ := hex_i
      have hnotJ : y ∉ J i := fun hm ↦ hyUB (mem_iUnion.2 ⟨i, hm⟩)
      dsimp [J] at hnotJ; rw [mem_Icc, not_and_or] at hnotJ
      have hc0 : c i y = 0 ∧ c' i y = 0 := by
        rcases hnotJ with hL | hR
        · by_cases haB : a i ∈ brokenSet hlam h
          · exact (hbdy_zero i).1 haB y (by simpa [haB] using hL : y < a i + δ / 2).le
          · exact absurd hyI.1 (by simpa [haB] using hL)
        · by_cases hbB : b i ∈ brokenSet hlam h
          · exact (hbdy_zero i).2 hbB y (by simpa [hbB] using hR : b i - δ / 2 < y).le
          · exact absurd hyI.2 (by simpa [hbB] using hR)
      rw [(hφ_Icc i y hyI).1, (hφ_Icc i y hyI).2, hc0.1, hc0.2]; simp
    · push Not at hex_i; exact hφ_out y hyIcc hex_i
  have hφ_test : φ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff]; refine ⟨?_, ?_⟩
    · by_cases hex0 : ∃ i : Fin m, (0 : ℝ) ∈ Icc (a i) (b i)
      · obtain ⟨i, hi0⟩ := hex0
        rw [(hφ_Icc i 0 hi0).1, ((mem_testSubmodule_iff hlam η).1 hη_test).1, mul_zero]
      · push Not at hex0; exact (hφ_out 0 (left_mem_Icc.2 hlam.le) hex0).1
    · by_cases hexl : ∃ i : Fin m, lam ∈ Icc (a i) (b i)
      · obtain ⟨i, hil⟩ := hexl
        rw [(hφ_Icc i lam hil).1, ((mem_testSubmodule_iff hlam η).1 hη_test).2, mul_zero]
      · push Not at hexl; exact (hφ_out lam (right_mem_Icc.2 hlam.le) hexl).1
  have hzB : ∀ y ∈ brokenSet hlam h, invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0 :=
    fun y hyB ↦ hφ_zero_UB y ⟨hB_sub_UB hyB, ((mem_brokenSet_iff hlam h y).1 hyB).1⟩
  have hφ_red : φ ∈ reducedVariations hlam h :=
    (mem_reducedVariations_iff hlam h φ).2 ⟨(mem_admissibleVariations_iff hlam h φ).2
      ⟨hφ_test, fun y hyB ↦ (hzB y hyB).2.ge,
        fun y_c hyC ↦ (hzB y_c (crackFaces_subset_brokenSet hlam h hyC)).1⟩,
      fun y hyB ↦ (hzB y hyB).2, fun y hyB ↦ (hzB y hyB).1⟩
  refine ⟨φ, hφ_red, ?_, U_B, hUB_open, hB_sub_UB, hφ_zero_UB⟩
  have hsub_test : φ - η ∈ testSubmodule hlam := Submodule.sub_mem _ hφ_test hη_test
  have hcurv_diff : invDefCurv (φ - η) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ invDefCurv φ y - invDefCurv η y := by
    have h1 : φ - η = φ + (-1 : ℝ) • η := by simp [sub_eq_add_neg]
    filter_upwards [h1 ▸ invDefCurv_add_ae φ ((-1 : ℝ) • η),
      invDefCurv_smul_ae (-1 : ℝ) η] with y hy1 hy2
    rw [hy1, hy2]; ring
  let G_int : Set ℝ := ⋃ i : Fin m, Ioo (a i) (b i)
  have hG_meas : MeasurableSet G_int := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hG_sub : G_int ⊆ Ioo 0 lam \ brokenSet hlam h := iUnion_subset hsub_ab
  have hqs_bnd : ∀ t : ℝ, |quinticStep t - 1| ≤ 1 ∧ (δ / 2)⁻¹ * |quinticStepDeriv t| ≤ 4 / δ ∧
      ((δ / 2) ^ 2)⁻¹ * |quinticStepDeriv2 t| ≤ 60 / δ ^ 2 := fun t ↦
    ⟨abs_le.2 ⟨by linarith [(quinticStep_bounds t).1.1], by linarith [(quinticStep_bounds t).1.2]⟩,
     by rw [show 4 / δ = (δ / 2)⁻¹ * 2 by field_simp [hδ_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_left (quinticStep_bounds t).2.1 (by positivity),
     by rw [show 60 / δ ^ 2 = ((δ / 2) ^ 2)⁻¹ * 15 by field_simp [hδ_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_left (quinticStep_bounds t).2.2 (by positivity)⟩
  have htot_diff : ∫ y in Ioo 0 lam, invDefCurv (φ - η) y ^ 2 ≤ τ ^ 2 := by
    have heq_sq : ∫ y in Ioo 0 lam, invDefCurv (φ - η) y ^ 2 =
        ∫ y in Ioo 0 lam, (invDefCurv φ y - invDefCurv η y) ^ 2 :=
      MeasureTheory.integral_congr_ae (hcurv_diff.mono fun y hy ↦ by simp [hy])
    rw [heq_sq]
    have hint_diff : IntegrableOn (fun y ↦ (invDefCurv φ y - invDefCurv η y) ^ 2)
        (Ioo 0 lam) volume := (memLp_invDefCurv φ |>.sub (memLp_invDefCurv η)).integrable_sq
    have hs1 : ∫ y in Ioo 0 lam, (invDefCurv φ y - invDefCurv η y) ^ 2 =
        (∫ y in Ioo 0 lam ∩ brokenSet hlam h, (invDefCurv φ y - invDefCurv η y) ^ 2) +
          ∫ y in Ioo 0 lam \ brokenSet hlam h, (invDefCurv φ y - invDefCurv η y) ^ 2 := by
      conv_lhs => rw [← inter_union_sdiff (Ioo 0 lam) (brokenSet hlam h)]
      exact MeasureTheory.setIntegral_union disjoint_inf_sdiff
        (measurableSet_Ioo.diff (measurableSet_brokenSet hlam h))
        (hint_diff.mono_set inter_subset_left) (hint_diff.mono_set sdiff_subset)
    have h0_B :
        ∫ y in Ioo 0 lam ∩ brokenSet hlam h, (invDefCurv φ y - invDefCurv η y) ^ 2 = 0 := by
      have hφ_B := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam φ (isClosed_brokenSet hlam h)
        ((mem_reducedVariations_iff hlam h φ).1 hφ_red).2.1
      rw [MeasureTheory.integral_congr_ae (show (fun y ↦ (invDefCurv φ y - invDefCurv η y) ^ 2)
        =ᵐ[volume.restrict (Ioo 0 lam ∩ brokenSet hlam h)] 0 from by
        filter_upwards [hφ_B, hcurv_B] with y hy1 hy2; simp [hy1, hy2])]; simp
    have hs2 : ∫ y in Ioo 0 lam \ brokenSet hlam h, (invDefCurv φ y - invDefCurv η y) ^ 2 =
        (∫ y in G_int, (invDefCurv φ y - invDefCurv η y) ^ 2) +
          ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int,
            (invDefCurv φ y - invDefCurv η y) ^ 2 := by
      conv_lhs => rw [← union_sdiff_cancel hG_sub]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_Ioo.diff (measurableSet_brokenSet hlam h)).diff hG_meas)
        (hint_diff.mono_set (hG_sub.trans sdiff_subset))
        (hint_diff.mono_set (sdiff_subset.trans sdiff_subset))
    have hrest : ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int,
        (invDefCurv φ y - invDefCurv η y) ^ 2 ≤ τ ^ 2 / 4 := by
      have hφ0_out :
          invDefCurv φ =ᵐ[volume.restrict ((Ioo 0 lam \ brokenSet hlam h) \ G_int)] 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (sdiff_subset.trans sdiff_subset) hφ_curv,
          ae_restrict_mem ((measurableSet_Ioo.diff (measurableSet_brokenSet hlam h)).diff hG_meas)]
          with y hy hy_mem
        rw [hy]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [show y ∉ Ioo (a i) (b i) from fun hm ↦ hy_mem.2 (mem_iUnion.2 ⟨i, hm⟩)]
      calc ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, (invDefCurv φ y - invDefCurv η y) ^ 2
          = ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ G_int, invDefCurv η y ^ 2 :=
            MeasureTheory.integral_congr_ae (hφ0_out.mono fun y hy ↦ by simp [hy])
        _ ≤ ∫ y in (Ioo 0 lam \ brokenSet hlam h) \ K_set, invDefCurv η y ^ 2 :=
            setIntegral_mono_set (hcurv_int.mono_set (sdiff_subset.trans sdiff_subset))
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (sdiff_subset_sdiff Subset.rfl hKk_sub))
        _ ≤ τ ^ 2 / 4 := htail_bound
    have hG_sum : ∫ y in G_int, (invDefCurv φ y - invDefCurv η y) ^ 2 =
        ∑ i : Fin m, ∫ y in Ioo (a i) (b i), (invDefCurv φ y - invDefCurv η y) ^ 2 :=
      MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hdisj
        (fun i ↦ hint_diff.mono_set (fun y hy ↦ (hsub_ab i hy).1))
    have hi_bound : ∀ i : Fin m,
        ∫ y in Ioo (a i) (b i), (invDefCurv φ y - invDefCurv η y) ^ 2 ≤
          9250 * ((∫ t in a i..a i + δ, invDefCurv η t ^ 2) +
            (∫ t in b i - δ..b i, invDefCurv η t ^ 2)) := fun i ↦ by
      have haIcc : a i ∈ Icc 0 lam := (ha_end i).elim
        (fun h0 ↦ by rw [h0]; exact left_mem_Icc.2 hlam.le)
        (fun hm ↦ ((mem_brokenSet_iff hlam h (a i)).1 hm).1)
      have hbIcc : b i ∈ Icc 0 lam := (hb_end i).elim
        (fun hl ↦ by rw [hl]; exact right_mem_Icc.2 hlam.le)
        (fun hm ↦ ((mem_brokenSet_iff hlam h (b i)).1 hm).1)
      have hlen : 5 * δ ≤ b i - a i := hlen_5δ i
      have hae_i : invDefCurv φ =ᵐ[volume.restrict (Ioo (a i) (b i))]
          fun y ↦ c'' i y * invDefVal hlam η y + 2 * c' i y * invDefStrain hlam η y +
            c i y * invDefCurv η y := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hsub_ab i hy).1) hφ_curv,
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        rw [hy, Finset.sum_eq_single i]
        · simp [hyI]
        · intro j _ hji; simp [Set.disjoint_left.1 (hdisj hji.symm) hyI]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [MeasureTheory.integral_congr_ae (hae_i.mono fun y hy ↦ by rw [hy]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
      let f_i : ℝ → ℝ := fun y ↦ (c'' i y * invDefVal hlam η y +
        2 * c' i y * invDefStrain hlam η y + (c i y - 1) * invDefCurv η y) ^ 2
      have hfi_eq : (fun y ↦ (c'' i y * invDefVal hlam η y +
          2 * c' i y * invDefStrain hlam η y + c i y * invDefCurv η y - invDefCurv η y) ^ 2) =
          f_i := funext fun y ↦ by dsimp [f_i]; ring
      rw [hfi_eq]
      have hfi_int : IntervalIntegrable f_i volume (a i) (b i) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab i).le).2
          ((hint_diff.mono_set (fun y hy ↦ (hsub_ab i hy).1)).congr_fun_ae
            (hae_i.mono fun y hy ↦ by dsimp [f_i]; rw [hy]; ring))
      have hfi_sub : ∀ {x₁ x₂ : ℝ}, a i ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b i →
          IntervalIntegrable f_i volume x₁ x₂ := fun hx₁ hx₁₂ hx₂ ↦
        hfi_int.mono_set (by
          rw [uIcc_of_le hx₁₂, uIcc_of_le (hab i).le]; exact Icc_subset_Icc hx₁ hx₂)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hfi_sub (x₁ := a i) (x₂ := a i + δ) le_rfl (by linarith) (by linarith))
          (hfi_sub (x₁ := a i + δ) (x₂ := b i) (by linarith) (by linarith) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hfi_sub (x₁ := a i + δ) (x₂ := b i - δ) (by linarith) (by linarith) (by linarith))
          (hfi_sub (x₁ := b i - δ) (x₂ := b i) (by linarith) (by linarith) le_rfl)]
      have hcutL_one : ∀ y, a i + δ ≤ y → cutL i y = 1 ∧ cutL' i y = 0 ∧ cutL'' i y = 0 :=
        fun y hy ↦ by
          have h1 : 1 ≤ sL i y := (one_le_div (half_pos hδ_pos)).2 (by linarith)
          refine ⟨?_, ?_, ?_⟩
          · dsimp [cutL]; split_ifs <;> [exact quinticStep_eq_one_of_one_le h1; rfl]
          · dsimp [cutL']; split_ifs <;> [rw [quinticStepDeriv_eq_zero_of_one_le h1, mul_zero]; rfl]
          · dsimp [cutL'']
            split_ifs <;> [rw [quinticStepDeriv2_eq_zero_of_one_le h1, mul_zero]; rfl]
      have hcutR_one : ∀ y, y ≤ b i - δ → cutR i y = 1 ∧ cutR' i y = 0 ∧ cutR'' i y = 0 :=
        fun y hy ↦ by
          have h1 : 1 ≤ sR i y := (one_le_div (half_pos hδ_pos)).2 (by linarith)
          refine ⟨?_, ?_, ?_⟩
          · dsimp [cutR]; split_ifs <;> [exact quinticStep_eq_one_of_one_le h1; rfl]
          · dsimp [cutR']; split_ifs <;> [rw [quinticStepDeriv_eq_zero_of_one_le h1, mul_zero]; rfl]
          · dsimp [cutR'']
            split_ifs <;> [rw [quinticStepDeriv2_eq_zero_of_one_le h1, mul_zero]; rfl]
      have hmid0 : ∫ y in a i + δ..b i - δ, f_i y = 0 := by
        rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
        rw [uIcc_of_le (by linarith)] at hy
        obtain ⟨hL0, hL1, hL2⟩ := hcutL_one y hy.1
        obtain ⟨hR0, hR1, hR2⟩ := hcutR_one y hy.2
        simp [f_i, c, c', c'', hL0, hL1, hL2, hR0, hR1, hR2]
      have hf_L : ∀ y ∈ Icc (a i) (a i + δ), f_i y = (cutL'' i y * invDefVal hlam η y +
          2 * cutL' i y * invDefStrain hlam η y + (cutL i y - 1) * invDefCurv η y) ^ 2 :=
        fun y hy ↦ by
          obtain ⟨h0, h1, h2⟩ := hcutR_one y (by linarith [hy.2])
          simp [f_i, c, c', c'', h0, h1, h2]
      have hf_R : ∀ y ∈ Icc (b i - δ) (b i), f_i y = (cutR'' i y * invDefVal hlam η y +
          2 * cutR' i y * invDefStrain hlam η y + (cutR i y - 1) * invDefCurv η y) ^ 2 :=
        fun y hy ↦ by
          obtain ⟨h0, h1, h2⟩ := hcutL_one y (by linarith [hy.1])
          simp [f_i, c, c', c'', h0, h1, h2]
      have hL_bound : ∫ y in a i..a i + δ, f_i y ≤
          9250 * ∫ t in a i..a i + δ, invDefCurv η t ^ 2 := by
        by_cases haB : a i ∈ brokenSet hlam h
        · have hcL_int : IntervalIntegrable
              (fun y ↦ (cutL'' i y * invDefVal hlam η y +
                2 * cutL' i y * invDefStrain hlam η y + (cutL i y - 1) * invDefCurv η y) ^ 2)
              volume (a i) (a i + δ) :=
            (hfi_sub (x₁ := a i) (x₂ := a i + δ) le_rfl (by linarith) (by linarith)).congr
              fun y hy ↦ hf_L y (Ioc_subset_Icc_self
                (uIoc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy))
          rw [intervalIntegral.integral_congr fun y hy ↦
            hf_L y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
          refine collar_cutoff_L2_bound hlam η haIcc
            ⟨haIcc.1.trans (by linarith), by linarith [hbIcc.2]⟩
            hδ_pos (by ring) (Or.inl rfl) (hη_valB (a i) haB) (hη_strB (a i) haB) hcL_int
            (fun y _ ↦ by dsimp [cutL]; split_ifs; exact (hqs_bnd (sL i y)).1)
            (fun y _ ↦ by
              dsimp [cutL']; split_ifs
              rw [abs_mul, abs_of_pos (inv_pos.2 (half_pos hδ_pos))]; exact (hqs_bnd (sL i y)).2.1)
            (fun y _ ↦ by
              dsimp [cutL'']; split_ifs
              rw [abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos (half_pos hδ_pos)))]
              exact (hqs_bnd (sL i y)).2.2)
        · have h0 : ∫ y in a i..a i + δ, f_i y = 0 := by
            rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
            rw [hf_L y (uIcc_of_le (le_add_of_nonneg_right hδ_pos.le) ▸ hy)]
            have hL0 : cutL i y = 1 := by dsimp [cutL]; split_ifs; rfl
            have hL1 : cutL' i y = 0 := by dsimp [cutL']; split_ifs; rfl
            have hL2 : cutL'' i y = 0 := by dsimp [cutL'']; split_ifs; rfl
            simp [hL0, hL1, hL2]
          rw [h0]; exact mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      have hR_bound : ∫ y in b i - δ..b i, f_i y ≤
          9250 * ∫ t in b i - δ..b i, invDefCurv η t ^ 2 := by
        by_cases hbB : b i ∈ brokenSet hlam h
        · have hcR_int : IntervalIntegrable
              (fun y ↦ (cutR'' i y * invDefVal hlam η y +
                2 * cutR' i y * invDefStrain hlam η y + (cutR i y - 1) * invDefCurv η y) ^ 2)
              volume (b i - δ) (b i) :=
            (hfi_sub (x₁ := b i - δ) (x₂ := b i) (by linarith) (by linarith) le_rfl).congr
              fun y hy ↦ hf_R y (Ioc_subset_Icc_self
                (uIoc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy))
          rw [intervalIntegral.integral_congr fun y hy ↦
            hf_R y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
          refine collar_cutoff_L2_bound hlam η
            ⟨by linarith [haIcc.1], (by linarith : b i - δ ≤ b i).trans hbIcc.2⟩
            hbIcc hδ_pos (by ring) (Or.inr rfl) (hη_valB (b i) hbB) (hη_strB (b i) hbB) hcR_int
            (fun y _ ↦ by dsimp [cutR]; split_ifs; exact (hqs_bnd (sR i y)).1)
            (fun y _ ↦ by
              dsimp [cutR']; split_ifs
              rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 (half_pos hδ_pos))]
              exact (hqs_bnd (sR i y)).2.1)
            (fun y _ ↦ by
              dsimp [cutR'']; split_ifs
              rw [abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos (half_pos hδ_pos)))]
              exact (hqs_bnd (sR i y)).2.2)
        · have h0 : ∫ y in b i - δ..b i, f_i y = 0 := by
            rw [intervalIntegral.integral_congr fun y hy ↦ ?_, intervalIntegral.integral_zero]
            rw [hf_R y (uIcc_of_le (sub_le_self (b i) hδ_pos.le) ▸ hy)]
            have hR0 : cutR i y = 1 := by dsimp [cutR]; split_ifs; rfl
            have hR1 : cutR' i y = 0 := by dsimp [cutR']; split_ifs; rfl
            have hR2 : cutR'' i y = 0 := by dsimp [cutR'']; split_ifs; rfl
            simp [hR0, hR1, hR2]
          rw [h0]; exact mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      linarith
    have hG_le : ∫ y in G_int, (invDefCurv φ y - invDefCurv η y) ^ 2 ≤ τ ^ 2 / 4 := by
      calc ∫ y in G_int, (invDefCurv φ y - invDefCurv η y) ^ 2
          = ∑ i : Fin m, ∫ y in Ioo (a i) (b i), (invDefCurv φ y - invDefCurv η y) ^ 2 := hG_sum
        _ ≤ ∑ i : Fin m, 9250 * ((∫ t in a i..a i + δ, invDefCurv η t ^ 2) +
              (∫ t in b i - δ..b i, invDefCurv η t ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hi_bound i
        _ = 9250 * ∑ i : Fin m, ((∫ t in a i..a i + δ, invDefCurv η t ^ 2) +
              (∫ t in b i - δ..b i, invDefCurv η t ^ 2)) := by rw [← Finset.mul_sum]
        _ ≤ 9250 * ((τ / 2) ^ 2 / 9250) := mul_le_mul_of_nonneg_left hδ_sum.le (by norm_num)
        _ = τ ^ 2 / 4 := by ring
    linarith [hs1, h0_B, hs2, hrest, hG_le, sq_nonneg τ]
  have hsq := (poincare_barH2_test hlam hsub_test).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot_diff) hCP_pos.le)
  rw [Real.sqrt_sq hτ_pos.le] at hsq
  have hhalf : C_P * τ = γ / 2 := by dsimp [τ]; field_simp [hCP_pos.ne']
  dsimp [C_P] at hsq hhalf; linarith

/-- Continuity bound for the bilinear second variation `secondVariationBilin ε W_star hlam h`. -/
theorem exists_secondVariationBilin_bound {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h : BarH2 lam) :
    ∃ K_sv > (0 : ℝ), ∀ a b : BarH2 lam,
      |secondVariationBilin ε W_star hlam h a b| ≤ K_sv * ‖a‖ * ‖b‖ := by
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  obtain ⟨M_mod, hM_mod⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    ((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).continuousOn
  refine ⟨ε ^ 2 + |M_mod| * lam * C_str ^ 2 + 1, by positivity, fun a b ↦ ?_⟩
  have hcurv_sq_le : ∀ u : BarH2 lam, ∫ y in (0 : ℝ)..lam, invDefCurv u y ^ 2 ≤ ‖u‖ ^ 2 :=
    fun u ↦ by
      rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
      have hle : ∫ y in Ioo 0 lam, invDefCurv u y ^ 2 ≤
          ∫ y in Ioo 0 lam, ‖TauCeti.Wkp.iteratedGradient 1 u y‖ ^ 2 := by
        refine setIntegral_mono_ae ((memLp_invDefCurv u).integrable_sq)
          ((Lp.memLp _).norm.integrable_sq) (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [invDefCurv_def, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa using (TauCeti.Wkp.iteratedGradient 1 u y).le_opNorm (1 : ℝ)) 2
      rw [MeasureTheory.Lp.integral_norm_sq_eq_norm_sq] at hle
      exact hle.trans
        (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.Wkp.norm_iteratedGradient_le 1 u) 2)
  have hnorm : |secondVariationBilin ε W_star hlam h a b| ≤
      ∫ y in (0 : ℝ)..lam, |ε ^ 2 * invDefCurv a y * invDefCurv b y +
        invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam a y * invDefStrain hlam b y| := by
    rw [secondVariationBilin_def]; simp only [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hlam.le
  refine hnorm.trans ?_
  have hi_curv_ab : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv a y * invDefCurv b y)
      volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam a b).const_mul (ε ^ 2)).congr fun _ _ ↦ by ring
  have hi_str_ab : IntervalIntegrable (fun y ↦ invModulus W_star (invDefStrain hlam h y) *
      invDefStrain hlam a y * invDefStrain hlam b y) volume 0 lam :=
    ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
      (continuous_invDefStrain hlam a)).mul
      (continuous_invDefStrain hlam b)).intervalIntegrable 0 lam
  have h1 : ∫ y in (0 : ℝ)..lam, |ε ^ 2 * invDefCurv a y * invDefCurv b y| ≤
      ε ^ 2 * ‖a‖ * ‖b‖ := by
    have hzero_int : ∀ u v : BarH2 lam, (u = 0 ∨ v = 0) →
        ∫ y in (0 : ℝ)..lam, |ε ^ 2 * invDefCurv u y * invDefCurv v y| = 0 := fun u v huv ↦ by
      have hz : (TauCeti.Wkp.iteratedGradient 1 (0 : BarH2 lam) : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[
          volume.restrict (Ioo 0 lam)] 0 := by
        rw [← TauCeti.Wkp.iteratedGradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
      rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_congr_ae (show (fun y ↦ |ε ^ 2 * invDefCurv u y * invDefCurv v y|)
        =ᵐ[volume.restrict (Ioo 0 lam)] 0 from hz.mono fun y hy ↦ by
          rcases huv with rfl | rfl <;> simp [invDefCurv_def, hy])]; simp
    by_cases ha0 : ‖a‖ = 0
    · rw [hzero_int a b (Or.inl (norm_eq_zero.1 ha0)), ha0]; simp
    · by_cases hb0 : ‖b‖ = 0
      · rw [hzero_int a b (Or.inr (norm_eq_zero.1 hb0)), hb0]; simp
      · have hhi := ((intervalIntegrable_invDefCurv_sq hlam a).const_mul (1 / (2 * ‖a‖ ^ 2))).add
          ((intervalIntegrable_invDefCurv_sq hlam b).const_mul (1 / (2 * ‖b‖ ^ 2)))
        have hmono := intervalIntegral.integral_mono_on hlam.le hi_curv_ab.abs
          (hhi.const_mul (ε ^ 2 * ‖a‖ * ‖b‖)) fun y _ ↦ by
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
          have hsq := sq_nonneg (|invDefCurv a y| / ‖a‖ - |invDefCurv b y| / ‖b‖)
          rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs] at hsq
          have hdiv0 : (|invDefCurv a y| / ‖a‖) * (|invDefCurv b y| / ‖b‖) ≤
              (invDefCurv a y ^ 2 / ‖a‖ ^ 2 + invDefCurv b y ^ 2 / ‖b‖ ^ 2) / 2 := by linarith
          have hdiv : (|invDefCurv a y| / ‖a‖) * (|invDefCurv b y| / ‖b‖) ≤
              (1 / (2 * ‖a‖ ^ 2)) * invDefCurv a y ^ 2 +
                (1 / (2 * ‖b‖ ^ 2)) * invDefCurv b y ^ 2 := hdiv0.trans_eq (by ring)
          have hle := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ ε ^ 2 * ‖a‖ * ‖b‖ by positivity)
          have heq : (ε ^ 2 * ‖a‖ * ‖b‖) *
              ((|invDefCurv a y| / ‖a‖) * (|invDefCurv b y| / ‖b‖)) =
              ε ^ 2 * |invDefCurv a y| * |invDefCurv b y| := by field_simp [ha0, hb0]
          rwa [heq] at hle
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            ((intervalIntegrable_invDefCurv_sq hlam a).const_mul _)
            ((intervalIntegrable_invDefCurv_sq hlam b).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
        have hquad : ∀ u : BarH2 lam, ‖u‖ ≠ 0 →
            1 / (2 * ‖u‖ ^ 2) * ∫ y in (0 : ℝ)..lam, invDefCurv u y ^ 2 ≤ 1 / 2 := fun u hu ↦ by
          have h1u := mul_le_mul_of_nonneg_left (hcurv_sq_le u)
            (show 0 ≤ 1 / (2 * ‖u‖ ^ 2) by positivity)
          have h1eq : 1 / (2 * ‖u‖ ^ 2) * ‖u‖ ^ 2 = 1 / 2 := by field_simp [hu]
          rwa [h1eq] at h1u
        exact hmono.trans (by
          nlinarith [hquad a ha0, hquad b hb0, show 0 ≤ ε ^ 2 * ‖a‖ * ‖b‖ by positivity])
  have h2 : ∫ y in (0 : ℝ)..lam, |invModulus W_star (invDefStrain hlam h y) *
      invDefStrain hlam a y * invDefStrain hlam b y| ≤ |M_mod| * lam * C_str ^ 2 * ‖a‖ * ‖b‖ := by
    have hmono := intervalIntegral.integral_mono_on hlam.le hi_str_ab.abs
      (intervalIntegrable_const (c := |M_mod| * C_str ^ 2 * ‖a‖ * ‖b‖)) fun y hy ↦ by
        rw [abs_mul, abs_mul]
        have hm1 : |invModulus W_star (invDefStrain hlam h y)| ≤ |M_mod| :=
          (Real.norm_eq_abs _ ▸ hM_mod y hy).trans (le_abs_self M_mod)
        have h12 := mul_le_mul hm1 (Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam a y)
          (abs_nonneg _) (abs_nonneg _)
        exact (mul_le_mul h12 (Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam b y)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans_eq (by ring)
  have htri := intervalIntegral.integral_mono_on hlam.le
    ((hi_curv_ab.add hi_str_ab).abs) (hi_curv_ab.abs.add hi_str_ab.abs) fun y _ ↦ abs_add_le _ _
  rw [intervalIntegral.integral_add hi_curv_ab.abs hi_str_ab.abs] at htri
  nlinarith [show 0 ≤ ‖a‖ * ‖b‖ by positivity]

/-- First-order `L²` Hardy collar bounds on `[r₁, r₂]` (`r₂ - r₁ = δ`) when `invDefStrain η r₀ = 0`
at an endpoint `r₀ ∈ {r₁, r₂}`. -/
theorem hardy_firstOrder_collar_L2_bound (hlam : 0 < lam) (η : BarH2 lam) {r₁ r₂ r₀ δ : ℝ}
    (hr₁ : r₁ ∈ Icc 0 lam) (hr₂ : r₂ ∈ Icc 0 lam) (hδ : 0 < δ) (hlen : r₂ - r₁ = δ)
    (hr₀ : r₀ = r₁ ∨ r₀ = r₂) (hη'0 : invDefStrain hlam η r₀ = 0)
    {c c' : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc r₁ r₂))
    (hc'_int : IntervalIntegrable
      (fun y ↦ (c' y * invDefStrain hlam η y + (c y - 1) * invDefCurv η y) ^ 2) volume r₁ r₂)
    (hc0 : ∀ y ∈ Icc r₁ r₂, |c y - 1| ≤ 1) (hc1 : ∀ y ∈ Icc r₁ r₂, |c' y| ≤ 4 / δ) :
    ∫ y in r₁..r₂, (c' y * invDefStrain hlam η y + (c y - 1) * invDefCurv η y) ^ 2 ≤
        34 * ∫ t in r₁..r₂, invDefCurv η t ^ 2 ∧
      ∫ y in r₁..r₂, ((c y - 1) * invDefStrain hlam η y) ^ 2 ≤
        δ ^ 2 * ∫ t in r₁..r₂, invDefCurv η t ^ 2 := by
  have hr₁₂ : r₁ ≤ r₂ := by linarith
  have hr₀Icc : r₀ ∈ Icc 0 lam := hr₀.elim (· ▸ hr₁) (· ▸ hr₂)
  let M := ∫ t in r₁..r₂, invDefCurv η t ^ 2
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hr₁₂ fun _ _ ↦ sq_nonneg _
  have hsub_uIcc : uIcc r₁ r₂ ⊆ uIcc 0 lam := by
    rw [uIcc_of_le hr₁₂, uIcc_of_le hlam.le]; exact Icc_subset_Icc hr₁.1 hr₂.2
  have hcurv_int := (intervalIntegrable_invDefCurv_sq hlam η).mono_set hsub_uIcc
  have hstr_bnd : ∀ y ∈ Icc r₁ r₂, |invDefStrain hlam η y| ≤ Real.sqrt δ * Real.sqrt M := by
    intro y hy
    have hyIcc : y ∈ Icc 0 lam := ⟨hr₁.1.trans hy.1, hy.2.trans hr₂.2⟩
    have hftc := integral_invDefCurv_eq_sub hlam η hr₀Icc hyIcc
    rw [hη'0, sub_zero] at hftc
    let a' := min r₀ y; let b' := max r₀ y
    have hab' : a' ≤ b' := min_le_max
    have hint_abs : |invDefStrain hlam η y| ≤ ∫ s in a'..b', |invDefCurv η s| := by
      rw [← hftc]
      rcases le_total r₀ y with hle | hle
      · simp only [a', b', min_eq_left hle, max_eq_right hle]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := invDefCurv η) (μ := volume) hle
      · simp only [a', b', min_eq_right hle, max_eq_left hle]
        rw [intervalIntegral.integral_symm y r₀, abs_neg]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := invDefCurv η) (μ := volume) hle
    have hlen' : b' - a' ≤ δ := by
      rcases le_total r₀ y with hle | hle
      · simp only [a', b', min_eq_left hle, max_eq_right hle]
        rcases hr₀ with rfl | rfl <;> linarith [hy.1, hy.2]
      · simp only [a', b', min_eq_right hle, max_eq_left hle]
        rcases hr₀ with rfl | rfl <;> linarith [hy.1, hy.2]
    have hsub_ab' : uIcc a' b' ⊆ uIcc 0 lam := by
      rw [uIcc_of_le hab', uIcc_of_le hlam.le]
      exact Icc_subset_Icc (hr₁.1.trans (le_min (hr₀.elim (fun h ↦ by linarith)
        (fun h ↦ by linarith)) hy.1)) ((max_le (hr₀.elim (fun h ↦ by linarith)
        (fun h ↦ by linarith)) hy.2).trans hr₂.2)
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab' (g := fun s ↦ |invDefCurv η s|)
      (by simpa only [sq_abs] using (intervalIntegrable_invDefCurv_sq hlam η).mono_set hsub_ab')
    simp only [sq_abs] at hcs
    have hsub_int : ∫ s in a'..b', invDefCurv η s ^ 2 ≤ M := by
      dsimp [M]
      rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hr₁₂,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set
        (MeasureTheory.IntegrableOn.mono_set ((memLp_invDefCurv η).integrable_sq)
          (Ioo_subset_Ioo hr₁.1 hr₂.2))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo
          (le_min (hr₀.elim (fun h ↦ by linarith) (fun h ↦ by linarith)) hy.1)
          (max_le (hr₀.elim (fun h ↦ by linarith) (fun h ↦ by linarith)) hy.2)))
    exact hint_abs.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hlen')
      (Real.sqrt_le_sqrt hsub_int) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  refine ⟨?_, ?_⟩
  · have hpt1 : ∀ y ∈ Icc r₁ r₂, (c' y * invDefStrain hlam η y + (c y - 1) * invDefCurv η y) ^ 2 ≤
        2 * (16 / δ * M) + 2 * invDefCurv η y ^ 2 := fun y hy ↦ by
      have ht1 : |c' y| * |invDefStrain hlam η y| ≤ (4 / Real.sqrt δ) * Real.sqrt M := by
        calc |c' y| * |invDefStrain hlam η y|
            ≤ (4 / δ) * (Real.sqrt δ * Real.sqrt M) :=
              mul_le_mul (hc1 y hy) (hstr_bnd y hy) (abs_nonneg _) (by positivity)
          _ = (4 / Real.sqrt δ ^ 2) * (Real.sqrt δ * Real.sqrt M) := by rw [hsqδ]
          _ = (4 / Real.sqrt δ) * Real.sqrt M := by field_simp [hsqrt_ne]
      have ht2 : |c y - 1| * |invDefCurv η y| ≤ |invDefCurv η y| := by
        simpa using mul_le_mul_of_nonneg_right (hc0 y hy) (abs_nonneg _)
      have htri := abs_add_le (c' y * invDefStrain hlam η y) ((c y - 1) * invDefCurv η y)
      rw [abs_mul, abs_mul] at htri
      have hlin : |c' y * invDefStrain hlam η y + (c y - 1) * invDefCurv η y| ≤
          (4 / Real.sqrt δ) * Real.sqrt M + |invDefCurv η y| := by linarith
      have hsq1 : ((4 / Real.sqrt δ) * Real.sqrt M) ^ 2 = 16 / δ * M := by
        rw [mul_pow, div_pow, hsqδ, Real.sq_sqrt hM_nn]; norm_num
      rw [← sq_abs]
      calc |c' y * invDefStrain hlam η y + (c y - 1) * invDefCurv η y| ^ 2
          ≤ ((4 / Real.sqrt δ) * Real.sqrt M + |invDefCurv η y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlin 2
        _ ≤ 2 * (16 / δ * M) + 2 * invDefCurv η y ^ 2 := by
            rw [← sq_abs (invDefCurv η y)]
            nlinarith [sq_nonneg ((4 / Real.sqrt δ) * Real.sqrt M - |invDefCurv η y|)]
    have hmono1 := intervalIntegral.integral_mono_on hr₁₂ hc'_int
      (intervalIntegrable_const.add (hcurv_int.const_mul 2)) hpt1
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcurv_int.const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, hlen,
      intervalIntegral.integral_const_mul] at hmono1
    have hcancel : δ * (2 * (16 / δ * M)) = 32 * M := by field_simp [hδ.ne']; ring
    dsimp [M] at hmono1 hcancel; linarith
  · have hcont_val : IntervalIntegrable (fun y ↦ ((c y - 1) * invDefStrain hlam η y) ^ 2)
        volume r₁ r₂ :=
      (((hc_cont.sub continuousOn_const).mul
        (continuous_invDefStrain hlam η).continuousOn).pow 2).intervalIntegrable_of_Icc hr₁₂
    have hpt2 : ∀ y ∈ Icc r₁ r₂, ((c y - 1) * invDefStrain hlam η y) ^ 2 ≤ δ * M := fun y hy ↦ by
      have habs : |(c y - 1) * invDefStrain hlam η y| ≤ Real.sqrt δ * Real.sqrt M := by
        rw [abs_mul]
        simpa using mul_le_mul (hc0 y hy) (hstr_bnd y hy) (abs_nonneg _) (by norm_num)
      rw [← sq_abs]
      calc |(c y - 1) * invDefStrain hlam η y| ^ 2 ≤ (Real.sqrt δ * Real.sqrt M) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = δ * M := by rw [mul_pow, hsqδ, Real.sq_sqrt hM_nn]
    have hmono2 := intervalIntegral.integral_mono_on hr₁₂ hcont_val intervalIntegrable_const hpt2
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono2
    exact hmono2.trans_eq (by dsimp [M]; ring)

end HardyApproximation

end Papers.arxiv_2512_04479

end
