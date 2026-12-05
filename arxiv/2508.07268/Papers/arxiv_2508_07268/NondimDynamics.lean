module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hirotaka Kuma, Yikan Liu,
   Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang, "Threshold dynamics in time-delay systems:
   polynomial β-control in a pressing process and connections to blow-up", arXiv:2508.07268,
   https://arxiv.org/abs/2508.07268. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07268.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence, Uniqueness, and Non-Plateau Threshold Dynamics

This module formalizes the global existence and uniqueness of $C^1([0, \infty))$ solutions to the
nondimensionalized delay differential equation via the method of steps, the explicit closed-form
solution on $[1, 2]$, and the strict crossing (non-plateau) theorem at threshold $u = 1$ from
Section 3.1 of Kimura et al. (`arXiv:2508.07268`).

## Main declarations

- `nondimSol`: constructive global solution of the nondimensionalized DDE via the method of steps.
- `isNondimSol_nondimSol`, `isNondimSol_eqOn`, and `existsUnique_isNondimSol_on_Ici`: existence
  and uniqueness on $[0, \infty)$ for all $\beta > 0$ and $w_0 \in \mathbb{R}$.
- `nondimSol_eq_closed_form_Icc_one_two`: exact closed-form integral formula on $[1, 2]$.
- `strict_crossing_of_threshold` and `IsNondimSol.strict_crossing`: strict positivity of $u'(t_*)$
  and strict crossing $u(t) < 1$ ($t < t_*$), $u(t) > 1$ ($t > t_*$) whenever $u(t_*) = 1$.

## Source correspondence

- Theorem 3.1 (`nondimSol`, `isNondimSol_nondimSol`, `isNondimSol_eqOn`,
  `existsUnique_isNondimSol_on_Ici`)
- Theorem 3.2 (`\label{Th:non-decreasing}`, `\eqref{eq:delay}`, `strict_crossing_of_threshold`,
  `IsNondimSol.strict_crossing`)
- Closed-form formula on $[1, 2]$ in the proof of Proposition 3.4
  (`nondimSol_eq_closed_form_Icc_one_two`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_07268

open Set Filter
open scoped Topology Interval

private noncomputable def nondimStep (β w₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ w₀ * t
  | k + 1 =>
    let prev := nondimStep β w₀ k
    fun t ↦
      if t ≤ ((k + 1 : ℕ) : ℝ) then prev t
      else prev ((k + 1 : ℕ) : ℝ) + ∫ s in ((k + 1 : ℕ) : ℝ)..t, w₀ * |1 - prev (s - 1)| ^ β

private lemma nondimStep_eq_of_le (β w₀ : ℝ) {m k : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht : t ≤ ((m + 1 : ℕ) : ℝ)) :
    nondimStep β w₀ k t = nondimStep β w₀ m t := by
  induction k with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst hm
    rfl
  | succ k ih =>
    rcases Nat.of_le_succ hmk with hmk' | rfl
    · have ht' : t ≤ ((k + 1 : ℕ) : ℝ) :=
        ht.trans (Nat.cast_le.mpr (Nat.add_le_add_right hmk' 1))
      have hite :
          (if t ≤ ((k + 1 : ℕ) : ℝ) then nondimStep β w₀ k t
           else nondimStep β w₀ k ((k + 1 : ℕ) : ℝ) +
             ∫ s in ((k + 1 : ℕ) : ℝ)..t, w₀ * |1 - nondimStep β w₀ k (s - 1)| ^ β) =
          nondimStep β w₀ k t :=
        ite_eq_left ht'
      change (if t ≤ ((k + 1 : ℕ) : ℝ) then nondimStep β w₀ k t
        else nondimStep β w₀ k ((k + 1 : ℕ) : ℝ) +
          ∫ s in ((k + 1 : ℕ) : ℝ)..t, w₀ * |1 - nondimStep β w₀ k (s - 1)| ^ β) =
        nondimStep β w₀ m t
      rw [hite, ih hmk']
    · rfl

/-- Constructive global solution $u(\cdot; \beta, w_0)$ of the nondimensionalized delay
differential equation \eqref{sys_normalize}, defined inductively on $[k, k + 1]$ by the method
of steps. -/
noncomputable def nondimSol (β w₀ t : ℝ) : ℝ :=
  nondimStep β w₀ ⌊max t 0⌋₊ t

private lemma nondimSol_eq_nondimStep (β w₀ : ℝ) {k : ℕ} {t : ℝ} (ht : t ≤ ((k + 1 : ℕ) : ℝ)) :
    nondimSol β w₀ t = nondimStep β w₀ k t := by
  unfold nondimSol
  have hfl : ⌊max t 0⌋₊ ≤ k + 1 :=
    Nat.floor_le_of_le (max_le ht (Nat.cast_nonneg _))
  have htfl : t ≤ ((⌊max t 0⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (le_max_left t 0).trans (Nat.lt_floor_add_one (max t 0)).le
  rcases Nat.of_le_succ hfl with hle | heq
  · exact (nondimStep_eq_of_le β w₀ hle htfl).symm
  · rw [heq]
    exact nondimStep_eq_of_le β w₀ (Nat.le_succ k) ht

lemma nondimSol_eq_linear (β w₀ : ℝ) {t : ℝ} (ht : t ≤ 1) :
    nondimSol β w₀ t = w₀ * t := by
  have h1 : t ≤ ((0 + 1 : ℕ) : ℝ) := by simpa using ht
  rw [nondimSol_eq_nondimStep β w₀ h1]
  rfl

lemma nondimSol_eq_integral_step (β w₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht1 : (k : ℝ) ≤ t) (ht2 : t ≤ (k : ℝ) + 1) :
    nondimSol β w₀ t =
      nondimSol β w₀ k + ∫ s in (k : ℝ)..t, w₀ * |1 - nondimSol β w₀ (s - 1)| ^ β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have ht2' : t ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
    have : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hk' : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := le_rfl
  rw [nondimSol_eq_nondimStep β w₀ ht2', nondimSol_eq_nondimStep β w₀ hk']
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [intervalIntegral.integral_same, add_zero]
    exact nondimStep_eq_of_le β w₀ (Nat.le_succ m) hk'
  · have hnotle : ¬ t ≤ ((m + 1 : ℕ) : ℝ) := not_le.mpr hlt
    have hite :
        (if t ≤ ((m + 1 : ℕ) : ℝ) then nondimStep β w₀ m t
         else nondimStep β w₀ m ((m + 1 : ℕ) : ℝ) +
           ∫ s in ((m + 1 : ℕ) : ℝ)..t, w₀ * |1 - nondimStep β w₀ m (s - 1)| ^ β) =
        nondimStep β w₀ m ((m + 1 : ℕ) : ℝ) +
          ∫ s in ((m + 1 : ℕ) : ℝ)..t, w₀ * |1 - nondimStep β w₀ m (s - 1)| ^ β :=
      ite_eq_right hnotle
    change (if t ≤ ((m + 1 : ℕ) : ℝ) then nondimStep β w₀ m t
      else nondimStep β w₀ m ((m + 1 : ℕ) : ℝ) +
        ∫ s in ((m + 1 : ℕ) : ℝ)..t, w₀ * |1 - nondimStep β w₀ m (s - 1)| ^ β) = _
    rw [hite]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hlt.le] at hs
    have hs1 : s - 1 ≤ ((m + 1 : ℕ) : ℝ) := by
      have : s ≤ ((m + 1 : ℕ) : ℝ) + 1 := hs.2.trans ht2
      linarith
    rw [nondimSol_eq_nondimStep β w₀ hs1]

private lemma continuous_rpow_abs_one_sub {β : ℝ} (hβ : 0 < β) :
    Continuous fun r : ℝ ↦ |1 - r| ^ β :=
  ((continuous_const.sub continuous_id').abs).rpow_const fun _ ↦ Or.inr hβ.le

private lemma hasDerivWithinAt_integral_Icc {a b t : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, g s) (g t) (Icc a b) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have hmeas : StronglyMeasurableAtFilter g (𝓝[>] a) :=
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a).filter_mono
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    have hcont : ContinuousWithinAt g (Ioi a) a :=
      (hg a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      (by simp [IntervalIntegrable]) hmeas hcont).mono Icc_subset_Ici_self
  · rcases lt_or_eq_of_le ht.2 with htb | rfl
    · have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
        (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨hta, htb⟩
      have hcont : ContinuousAt g t := hg.continuousAt (Icc_mem_nhds hta htb)
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hg.mono (Icc_subset_Icc_right htb.le)).intervalIntegrable_of_Icc hta.le)
        hmeas hcont).hasDerivWithinAt
    · have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] t) :=
        (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hab))
      have hcont : ContinuousWithinAt g (Iic t) t :=
        (hg t ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (hg.intervalIntegrable_of_Icc hab.le) hmeas hcont).mono Icc_subset_Iic_self

private lemma mem_nhdsWithin_Icc_sub {a₀ a : ℝ} (ha₀_lt : a₀ < a) :
    Icc a₀ a ∈ 𝓝[Icc 0 a] a :=
  Filter.mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha₀_lt)))
    fun _ hx ↦ ⟨hx.2.le, hx.1.2⟩

private lemma nondimSol_contDiffOn_and_deriv {β w₀ : ℝ} (hβ : 0 < β) (k : ℕ) :
    ContDiffOn ℝ 1 (nondimSol β w₀) (Icc 0 ((k + 1 : ℕ) : ℝ)) ∧
      ∀ t ∈ Ioo (1 : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (nondimSol β w₀) (w₀ * |1 - nondimSol β w₀ (t - 1)| ^ β) t := by
  induction k with
  | zero =>
    refine ⟨?_, by simp⟩
    have hlin : ContDiffOn ℝ 1 (fun t : ℝ ↦ w₀ * t) (Icc 0 ((0 + 1 : ℕ) : ℝ)) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    refine hlin.congr fun t ht ↦ ?_
    have ht1 : t ≤ 1 := by simpa using ht.2
    exact nondimSol_eq_linear β w₀ ht1
  | succ k ih =>
    set a : ℝ := ((k + 1 : ℕ) : ℝ)
    set b : ℝ := ((k + 1 + 1 : ℕ) : ℝ)
    have ha1 : (1 : ℝ) ≤ a := by
      simp [a]
    have hab : a < b := by
      dsimp [a, b]
      push_cast
      linarith
    have hb_eq : b = a + 1 := by
      dsimp [a, b]
      push_cast
      ring
    set g : ℝ → ℝ := fun s ↦ w₀ * |1 - nondimSol β w₀ (s - 1)| ^ β
    have hg_cont : ContinuousOn g (Icc a b) := by
      refine continuousOn_const.mul ((continuous_rpow_abs_one_sub hβ).comp_continuousOn ?_)
      refine ih.1.continuousOn.comp (continuous_id'.sub continuous_const).continuousOn ?_
      intro s hs
      exact ⟨by linarith [hs.1, ha1], by linarith [hs.2, hb_eq]⟩
    have h_int_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (nondimSol β w₀) (g t) (Icc a b) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun x ↦ nondimSol β w₀ a + ∫ s in a..x, g s) (g t) (Icc a b) t :=
        (hasDerivWithinAt_integral_Icc hab hg_cont ht).const_add (nondimSol β w₀ a)
      refine h1.congr (fun s hs ↦ ?_) ?_
      · exact nondimSol_eq_integral_step β w₀ (Nat.succ_le_succ (Nat.zero_le k)) hs.1
          (hb_eq ▸ hs.2)
      · exact nondimSol_eq_integral_step β w₀ (Nat.succ_le_succ (Nat.zero_le k)) ht.1
          (hb_eq ▸ ht.2)
    have h_deriv_one : HasDerivWithinAt (nondimSol β w₀) (g 1) (Icc 0 b) 1 := by
      have hleft1 : HasDerivWithinAt (nondimSol β w₀) (g 1) (Icc 0 1) 1 := by
        have hlin : HasDerivWithinAt (fun x : ℝ ↦ w₀ * x) w₀ (Icc 0 1) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).const_mul w₀).hasDerivWithinAt
        have hg1 : g 1 = w₀ := by simp [g, nondimSol_eq_linear β w₀ zero_le_one]
        rw [hg1]
        exact hlin.congr (fun s hs ↦ nondimSol_eq_linear β w₀ hs.2)
          (nondimSol_eq_linear β w₀ le_rfl)
      rcases k with _ | m
      · have ha_one : a = 1 := by simp [a]
        have hright1 : HasDerivWithinAt (nondimSol β w₀) (g 1) (Icc 1 b) 1 := by
          rw [← ha_one]
          exact h_int_deriv a ⟨le_rfl, hab.le⟩
        have hunion := hleft1.union hright1
        rwa [Icc_union_Icc_eq_Icc zero_le_one (ha1.trans hab.le)] at hunion
      · have ha_gt_one : (1 : ℝ) < a := by
          dsimp [a]
          push_cast
          linarith
        have hnhds1 : Icc (0 : ℝ) a ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds zero_lt_one ha_gt_one
        have hd1 : DifferentiableAt ℝ (nondimSol β w₀) 1 :=
          (ih.1.differentiableOn one_ne_zero).differentiableAt hnhds1
        have heq : deriv (nondimSol β w₀) 1 = g 1 :=
          (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _
            hd1.hasDerivAt.hasDerivWithinAt hleft1
        exact (heq ▸ hd1.hasDerivAt).hasDerivWithinAt
    have h_deriv_Ioo : ∀ t ∈ Ioo (1 : ℝ) b, HasDerivAt (nondimSol β w₀) (g t) t := by
      intro t ht
      rcases lt_trichotomy t a with hta | rfl | hta
      · exact ih.2 t ⟨ht.1, hta⟩
      · have hright : HasDerivWithinAt (nondimSol β w₀) (g a) (Icc a b) a :=
          h_int_deriv a ⟨le_rfl, hab.le⟩
        have hleft : HasDerivWithinAt (nondimSol β w₀) (g a) (Icc 0 a) a := by
          rcases k with _ | m
          · exfalso
            have ha_one : a = 1 := by simp [a]
            linarith [ht.1]
          · set a₀ : ℝ := ((m + 1 : ℕ) : ℝ)
            have ha₀1 : (1 : ℝ) ≤ a₀ := by
              simp [a₀]
            have ha₀_lt : a₀ < a := by
              dsimp [a₀, a]
              push_cast
              linarith
            have ha_eq : a = a₀ + 1 := by
              dsimp [a₀, a]
              push_cast
              ring
            have hg_cont0 : ContinuousOn g (Icc a₀ a) := by
              refine continuousOn_const.mul ((continuous_rpow_abs_one_sub hβ).comp_continuousOn ?_)
              refine ih.1.continuousOn.comp (continuous_id'.sub continuous_const).continuousOn ?_
              intro s hs
              exact ⟨by linarith [hs.1, ha₀1], by linarith [hs.2, ha_eq]⟩
            have h0 : HasDerivWithinAt (nondimSol β w₀) (g a) (Icc a₀ a) a := by
              have h1' : HasDerivWithinAt (fun x ↦ nondimSol β w₀ a₀ + ∫ s in a₀..x, g s)
                  (g a) (Icc a₀ a) a :=
                (hasDerivWithinAt_integral_Icc ha₀_lt hg_cont0 ⟨ha₀_lt.le, le_rfl⟩).const_add
                  (nondimSol β w₀ a₀)
              refine h1'.congr (fun s hs ↦ ?_) ?_
              · exact nondimSol_eq_integral_step β w₀ (Nat.succ_le_succ (Nat.zero_le m)) hs.1
                  (ha_eq ▸ hs.2)
              · exact nondimSol_eq_integral_step β w₀ (Nat.succ_le_succ (Nat.zero_le m)) ha₀_lt.le
                  (ha_eq ▸ le_rfl)
            exact h0.mono_of_mem_nhdsWithin (mem_nhdsWithin_Icc_sub ha₀_lt)
        have hunion : HasDerivWithinAt (nondimSol β w₀) (g a) (Icc 0 a ∪ Icc a b) a :=
          hleft.union hright
        rw [Icc_union_Icc_eq_Icc (Nat.cast_nonneg _) hab.le] at hunion
        exact hunion.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) ht.2)
      · exact (h_int_deriv t ⟨hta.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds hta ht.2)
    refine ⟨?_, h_deriv_Ioo⟩
    set f' : ℝ → ℝ := fun t ↦ if t ≤ 1 then w₀ else g t
    have hb_gt_one : 1 < b := lt_of_le_of_lt ha1 hab
    have hf'_cont : ContinuousOn f' (Icc 0 b) := by
      have h1 : ContinuousOn f' (Icc 0 1) :=
        (continuousOn_const (c := w₀)).congr fun t ht ↦ by simp [f', ht.2]
      have hg1_cont : ContinuousOn g (Icc 1 b) := by
        refine continuousOn_const.mul ((continuous_rpow_abs_one_sub hβ).comp_continuousOn ?_)
        refine ih.1.continuousOn.comp (continuous_id'.sub continuous_const).continuousOn ?_
        intro s hs
        exact ⟨by linarith [hs.1], by linarith [hs.2, hb_eq]⟩
      have h2 : ContinuousOn f' (Icc 1 b) := by
        refine hg1_cont.congr fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.1 with rfl | ht1
        · simp [f', g, nondimSol_eq_linear β w₀ zero_le_one]
        · simp [f', not_le.mpr ht1]
      have hunion := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      rwa [Icc_union_Icc_eq_Icc zero_le_one hb_gt_one.le] at hunion
    have hdiff_all : ∀ t ∈ Icc 0 b, HasDerivWithinAt (nondimSol β w₀) (f' t) (Icc 0 b) t := by
      intro t ht
      rcases lt_or_eq_of_le ht.1 with ht0 | rfl
      · rcases lt_or_eq_of_le ht.2 with htb | rfl
        · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
          · have hlin : HasDerivAt (fun x : ℝ ↦ w₀ * x) w₀ t := by
              simpa using (hasDerivAt_id t).const_mul w₀
            have heq : f' t = w₀ := by simp [f', ht1.le]
            rw [heq]
            refine (hlin.congr_of_eventuallyEq ?_).hasDerivWithinAt
            filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
            exact nondimSol_eq_linear β w₀ hs.2.le
          · have heq : f' 1 = g 1 := by
              simp [f', g, nondimSol_eq_linear β w₀ zero_le_one]
            rw [heq]
            exact h_deriv_one
          · have heq : f' t = g t := by simp [f', not_le.mpr ht1]
            rw [heq]
            exact (h_deriv_Ioo t ⟨ht1, htb⟩).hasDerivWithinAt
        · have heq : f' b = g b := by
            have hb1 : ¬ b ≤ 1 := not_le.mpr hb_gt_one
            simp [f', hb1]
          rw [heq]
          exact (h_int_deriv b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Icc_sub hab)
      · have hlin : HasDerivWithinAt (fun x : ℝ ↦ w₀ * x) w₀ (Icc 0 b) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul w₀).hasDerivWithinAt
        have heq : f' 0 = w₀ := by simp [f']
        rw [heq]
        refine hlin.congr_of_eventuallyEq_of_mem ?_ ⟨le_rfl, zero_le_one.trans hb_gt_one.le⟩
        filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with s hs
        exact nondimSol_eq_linear β w₀ hs
    have hunique : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc (zero_lt_one.trans hb_gt_one)
    exact (contDiffOn_one_iff_derivWithin hunique).mpr
      ⟨fun t ht ↦ (hdiff_all t ht).differentiableWithinAt,
       hf'_cont.congr fun t ht ↦ (hdiff_all t ht).derivWithin (hunique t ht)⟩

/-- **Theorem 3.1 (Existence)**: For every $\beta > 0$ and $w_0 \in \mathbb{R}$, `nondimSol β w₀`
is a $C^1([0, \infty))$ solution of the nondimensionalized DDE \eqref{sys_normalize}. -/
theorem isNondimSol_nondimSol {β w₀ : ℝ} (hβ : 0 < β) :
    IsNondimSol β w₀ (nondimSol β w₀) := by
  refine ⟨?_, fun t ht ↦ nondimSol_eq_linear β w₀ ht.2, fun t ht ↦ ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun t _ ↦ ?_
    set k : ℕ := ⌊t⌋₊
    have htk : t < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one t
    refine ⟨Iio ((k + 1 : ℕ) : ℝ), isOpen_Iio, htk, ?_⟩
    exact (nondimSol_contDiffOn_and_deriv hβ k).1.mono fun s hs ↦ ⟨hs.1, hs.2.le⟩
  · set k : ℕ := ⌊t⌋₊
    have htk : t < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one t
    exact (nondimSol_contDiffOn_and_deriv hβ k).2 t ⟨ht, htk⟩

/-- **Theorem 3.1 (Uniqueness)**: Any two $C^1([0, \infty))$ solutions of the nondimensionalized
DDE \eqref{sys_normalize} agree identically on $[0, \infty)$. -/
theorem isNondimSol_eqOn (β w₀ : ℝ) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsNondimSol β w₀ u₁) (hu₂ : IsNondimSol β w₀ u₂) :
    EqOn u₁ u₂ (Ici 0) := by
  have hstep : ∀ k : ℕ, EqOn u₁ u₂ (Icc 0 ((k + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht' : t ∈ Icc 0 1 := by simpa using ht
      rw [hu₁.eq_linear ht', hu₂.eq_linear ht']
    | succ k ih =>
      set a : ℝ := ((k + 1 : ℕ) : ℝ)
      set b : ℝ := ((k + 1 + 1 : ℕ) : ℝ)
      have hb_eq : b = a + 1 := by dsimp [a, b]; push_cast; ring
      have ha1 : (1 : ℝ) ≤ a := by
        simp [a]
      intro t ht
      rcases le_or_gt t a with hta | hta
      · exact ih ⟨ht.1, hta⟩
      · have hcont : ContinuousOn (fun s ↦ u₁ s - u₂ s) (Icc a t) :=
          ((hu₁.continuousOn.mono Icc_subset_Ici_self).sub
            (hu₂.continuousOn.mono Icc_subset_Ici_self)).mono
            (Icc_subset_Icc (Nat.cast_nonneg _) ht.2)
        have hdiff : ∀ s ∈ Ioo a t, HasDerivAt (fun r ↦ u₁ r - u₂ r) 0 s := by
          intro s hs
          have hs1 : 1 < s := ha1.trans_lt hs.1
          have hs_prev : s - 1 ∈ Icc 0 a :=
            ⟨by linarith [ha1, hs.1], by linarith [hs.2, ht.2, hb_eq]⟩
          have h1 := hu₁.hasDerivAt_of_gt hs1
          have h2 := hu₂.hasDerivAt_of_gt hs1
          rw [ih hs_prev] at h1
          have hsub : HasDerivAt (fun r ↦ u₁ r - u₂ r)
              (w₀ * |1 - u₂ (s - 1)| ^ β - w₀ * |1 - u₂ (s - 1)| ^ β) s :=
            h1.sub h2
          rwa [sub_self] at hsub
        rcases exists_hasDerivAt_eq_slope (fun r ↦ u₁ r - u₂ r) (fun _ ↦ 0) hta hcont hdiff with
          ⟨_, _, hc⟩
        have ha_mem : a ∈ Icc 0 a := ⟨Nat.cast_nonneg _, le_rfl⟩
        have hsub0 : u₁ t - u₂ t - (u₁ a - u₂ a) = 0 := by
          have hmul := (div_eq_iff (sub_ne_zero.mpr hta.ne')).mp hc.symm
          linarith
        have hdiff_zero : u₁ t - u₂ t = 0 := by linarith [ih ha_mem]
        exact sub_eq_zero.mp hdiff_zero
  intro t ht
  set k : ℕ := ⌊t⌋₊
  have htk : t ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one t).le
  exact hstep k ⟨ht, htk⟩

/-- **Theorem 3.1**: Existence and uniqueness on $[0, \infty)$ of a $C^1([0, \infty))$ solution to
\eqref{sys_normalize} for every $\beta > 0$ and $w_0 \in \mathbb{R}$. -/
theorem existsUnique_isNondimSol_on_Ici {β w₀ : ℝ} (hβ : 0 < β) :
    ∃ u, IsNondimSol β w₀ u ∧ ∀ v, IsNondimSol β w₀ v → EqOn v u (Ici 0) :=
  ⟨nondimSol β w₀, isNondimSol_nondimSol hβ,
    fun _ hv ↦ isNondimSol_eqOn β w₀ hv (isNondimSol_nondimSol hβ)⟩

/-- Closed-form expression for the nondimensional solution $u(t; \beta, w_0)$ on $[1, 2]$ when
$0 \le w_0 \le 1$ and $\beta > 0$. -/
theorem nondimSol_eq_closed_form_Icc_one_two {β w₀ t : ℝ} (hβ : 0 < β)
    (hw₀_nonneg : 0 ≤ w₀) (hw₀_le : w₀ ≤ 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    nondimSol β w₀ t = w₀ + (1 - (1 - w₀ * (t - 1)) ^ (β + 1)) / (β + 1) := by
  have hstep := nondimSol_eq_integral_step β w₀ le_rfl (by simpa using ht1)
    (by norm_num; exact ht2)
  simp only [Nat.cast_one] at hstep
  rw [hstep, nondimSol_eq_linear β w₀ le_rfl, mul_one]
  have hβ1 : β + 1 ≠ 0 := by linarith
  set F : ℝ → ℝ := fun s ↦ (1 - (1 - w₀ * (s - 1)) ^ (β + 1)) / (β + 1)
  have hF_cont : ContinuousOn F (Icc 1 t) := by
    refine ((continuous_const.sub ?_).div_const (β + 1)).continuousOn
    exact ((continuous_const.sub
      (continuous_const.mul (continuous_id'.sub continuous_const))).rpow_const
      fun _ ↦ Or.inr (by linarith))
  have hF_deriv : ∀ s ∈ Ioo 1 t, HasDerivAt F (w₀ * |1 - nondimSol β w₀ (s - 1)| ^ β) s := by
    intro s hs
    have hs1 : s - 1 ≤ 1 := by linarith [hs.2, ht2]
    have hpos : 0 < 1 - w₀ * (s - 1) := by
      have : w₀ * (s - 1) < 1 := by
        rcases eq_or_lt_of_le hw₀_le with rfl | hwlt
        · linarith [hs.2, ht2]
        · exact lt_of_le_of_lt (mul_le_of_le_one_right hw₀_nonneg (by linarith [hs.1])) hwlt
      linarith
    have hinner : HasDerivAt (fun r : ℝ ↦ 1 - w₀ * (r - 1)) (-w₀) s := by
      have hd := ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul w₀
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub hd
      refine hsub.congr_deriv ?_
      ring
    have hrpow : HasDerivAt ((fun x : ℝ ↦ x ^ (β + 1)) ∘ (fun r : ℝ ↦ 1 - w₀ * (r - 1)))
        ((β + 1) * (1 - w₀ * (s - 1)) ^ (β + 1 - 1) * (-w₀)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp s hinner
    have hF' : HasDerivAt F (w₀ * (1 - w₀ * (s - 1)) ^ β) s := by
      have hnum := (hasDerivAt_const s (1 : ℝ)).sub hrpow
      have hdiv := hnum.div_const (β + 1)
      have hsub : β + 1 - 1 = β := by ring
      rw [hsub] at hdiv
      refine hdiv.congr_deriv ?_
      field_simp [hβ1]
      ring
    rw [nondimSol_eq_linear β w₀ hs1, abs_of_pos hpos]
    exact hF'
  have hint_cont : ContinuousOn (fun s ↦ w₀ * |1 - nondimSol β w₀ (s - 1)| ^ β) (Icc 1 t) := by
    refine continuousOn_const.mul ((continuous_rpow_abs_one_sub hβ).comp_continuousOn ?_)
    refine (isNondimSol_nondimSol hβ).continuousOn.comp
      (continuous_id'.sub continuous_const).continuousOn ?_
    intro s hs
    exact sub_nonneg.mpr hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hF_cont
    (fun s hs ↦ hF_deriv s hs) (hint_cont.intervalIntegrable_of_Icc ht1)]
  simp [F]

/-- **Theorem 3.2 (Strict Crossing / Non-Plateau Property)**: Suppose $w_0 > 0$,
$\beta \in \mathbb{R}$, $a + 1 < b$, $u \in C^0([a, b]) \cap C^1([a + 1, b])$ satisfies
$u'(t) = w_0 \lvert 1 - u(t - 1) \rvert^\beta$ on $[a + 1, b]$, and $u(t) < 1$ on $[a, a + 1]$.
If $u(t_*) = 1$ for some $t_* \in (a + 1, b)$, then $u'(t_*) > 0$, $u(t) < 1$ on $[a, t_*)$, and
$u(t) > 1$ on $(t_*, b]$. -/
theorem strict_crossing_of_threshold {w₀ β a b tStar : ℝ} {u : ℝ → ℝ}
    (hw₀ : 0 < w₀)
    (hcont : ContinuousOn u (Icc a b))
    (hc1 : ContDiffOn ℝ 1 u (Icc (a + 1) b))
    (hdelay : ∀ t ∈ Icc (a + 1) b,
      HasDerivWithinAt u (w₀ * |1 - u (t - 1)| ^ β) (Icc (a + 1) b) t)
    (hinit : ∀ t ∈ Icc a (a + 1), u t < 1)
    (htStar_mem : tStar ∈ Ioo (a + 1) b)
    (htStar_eq : u tStar = 1) :
    0 < deriv u tStar ∧
      (∀ t ∈ Ico a tStar, u t < 1) ∧
      (∀ t ∈ Ioc tStar b, 1 < u t) := by
  have hmono : MonotoneOn u (Icc (a + 1) b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (a + 1) b)
      (hcont.mono (Icc_subset_Icc_left (by linarith)))
      ((hc1.differentiableOn one_ne_zero).mono interior_subset) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd := (hdelay t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hd.deriv]
    exact mul_nonneg hw₀.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hlt_before : ∀ t ∈ Ico a tStar, u t < 1 := by
    intro t₀ ht₀
    by_contra hnot
    push Not at hnot
    have ht₀_gt : a + 1 < t₀ := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge hnot (hinit t₀ ⟨ht₀.1, hle⟩)
    have ht₀_eq : u t₀ = 1 :=
      le_antisymm (htStar_eq ▸ hmono ⟨ht₀_gt.le, ht₀.2.le.trans htStar_mem.2.le⟩
        ⟨htStar_mem.1.le, htStar_mem.2.le⟩ ht₀.2.le) hnot
    have hconst_step : ∀ n : ℕ, a < t₀ - n →
        ∀ s ∈ Icc (t₀ - n) (tStar - n), u s = 1 := by
      intro n
      induction n with
      | zero =>
        intro _ s hs
        simp only [Nat.cast_zero, sub_zero] at hs
        refine le_antisymm ?_ ?_
        · exact htStar_eq ▸ hmono ⟨ht₀_gt.le.trans hs.1, hs.2.trans htStar_mem.2.le⟩
            ⟨htStar_mem.1.le, htStar_mem.2.le⟩ hs.2
        · exact ht₀_eq ▸ hmono ⟨ht₀_gt.le, ht₀.2.le.trans htStar_mem.2.le⟩
            ⟨ht₀_gt.le.trans hs.1, hs.2.trans htStar_mem.2.le⟩ hs.1
      | succ n ih =>
        intro ha_lt
        have ha_lt_prev : a < t₀ - n := by push_cast at ha_lt; linarith
        have hprev := ih ha_lt_prev
        have hopen : ∀ s ∈ Ioo (t₀ - ((n + 1 : ℕ) : ℝ)) (tStar - ((n + 1 : ℕ) : ℝ)), u s = 1 := by
          intro s hs
          have hs1_mem : s + 1 ∈ Ioo (t₀ - n) (tStar - n) := by
            push_cast at hs
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs1_gt : a + 1 < s + 1 := by
            have : a + 1 < t₀ - n := by push_cast at ha_lt; linarith
            linarith [hs1_mem.1]
          have hs1_lt : s + 1 < b := by
            have : tStar - n ≤ tStar := sub_le_self _ (Nat.cast_nonneg _)
            linarith [hs1_mem.2, htStar_mem.2]
          have hnhds : Ioo (t₀ - n) (tStar - n) ∈ 𝓝 (s + 1) :=
            Ioo_mem_nhds hs1_mem.1 hs1_mem.2
          have hderiv0 : HasDerivAt u 0 (s + 1) := by
            refine (hasDerivAt_const (s + 1) (1 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [hnhds] with r hr
            exact hprev r ⟨hr.1.le, hr.2.le⟩
          have hd_eq := (hdelay (s + 1) ⟨hs1_gt.le, hs1_lt.le⟩).hasDerivAt
            (Icc_mem_nhds hs1_gt hs1_lt)
          have hzero : w₀ * |1 - u (s + 1 - 1)| ^ β = 0 := by
            rw [← hd_eq.deriv, hderiv0.deriv]
          rw [add_sub_cancel_right] at hzero
          have habs0 : |1 - u s| ^ β = 0 := (mul_eq_zero.mp hzero).resolve_left hw₀.ne'
          have habs0' : |1 - u s| = 0 := by
            by_contra hne
            exact absurd habs0 (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr
              (fun h ↦ hne (by simp [h])))) β).ne'
          exact (sub_eq_zero.mp (abs_eq_zero.mp habs0')).symm
        set c : ℝ := t₀ - ((n + 1 : ℕ) : ℝ)
        set d : ℝ := tStar - ((n + 1 : ℕ) : ℝ)
        have hcd : c < d := by dsimp [c, d]; linarith [ht₀.2]
        have hsub_ab : Icc c d ⊆ Icc a b := by
          refine Icc_subset_Icc ha_lt.le ?_
          have : d ≤ tStar := by dsimp [d]; exact sub_le_self _ (Nat.cast_nonneg _)
          exact this.trans htStar_mem.2.le
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hcs
        · have hlim_u : Tendsto u (𝓝[>] c) (𝓝 (u c)) :=
            (hcont c (hsub_ab ⟨le_rfl, hcd.le⟩)).mono_of_mem_nhdsWithin
              (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hcd)
                (nhdsWithin_mono c hsub_ab self_mem_nhdsWithin))
          have hlim_1 : Tendsto u (𝓝[>] c) (𝓝 1) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hcd] with r hr
            exact (hopen r hr).symm
          exact tendsto_nhds_unique hlim_u hlim_1
        · rcases lt_or_eq_of_le hs.2 with hsd | rfl
          · exact hopen s ⟨hcs, hsd⟩
          · have hlim_u : Tendsto u (𝓝[<] d) (𝓝 (u d)) :=
              (hcont d (hsub_ab ⟨hcd.le, le_rfl⟩)).mono_of_mem_nhdsWithin
                (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hcd)
                  (nhdsWithin_mono d hsub_ab self_mem_nhdsWithin))
            have hlim_1 : Tendsto u (𝓝[<] d) (𝓝 1) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Ioo_mem_nhdsLT hcd] with r hr
              exact (hopen r hr).symm
            exact tendsto_nhds_unique hlim_u hlim_1
    set n : ℕ := ⌊t₀ - a⌋₊
    have hnonneg : 0 ≤ t₀ - a := by linarith [ht₀_gt]
    have hge_a : a ≤ t₀ - n := by
      have : (n : ℝ) ≤ t₀ - a := Nat.floor_le hnonneg
      linarith
    have hlt_a1 : t₀ - n < a + 1 := by
      have : t₀ - a < (n : ℝ) + 1 := Nat.lt_floor_add_one (t₀ - a)
      linarith
    rcases eq_or_lt_of_le hge_a with ha_eq | ha_lt
    · have hn_ne : n ≠ 0 := by
        intro hn0
        rw [hn0, Nat.cast_zero, sub_zero] at ha_eq
        linarith [ht₀_gt]
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      have hm_lt : a < t₀ - m := by
        have : (n : ℝ) = (m : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
        linarith
      have hm_le : t₀ - m ≤ a + 1 := by
        have : (n : ℝ) = (m : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
        linarith
      have hm_lt_tStar : t₀ - m ≤ tStar - m := by linarith [ht₀.2]
      have hu1 := hconst_step m hm_lt (t₀ - m) ⟨le_rfl, hm_lt_tStar⟩
      linarith [hinit (t₀ - m) ⟨hm_lt.le, hm_le⟩]
    · have hu1 := hconst_step n ha_lt (t₀ - n) ⟨le_rfl, by linarith [ht₀.2]⟩
      linarith [hinit (t₀ - n) ⟨ha_lt.le, hlt_a1.le⟩]
  have hd_tStar : HasDerivAt u (w₀ * |1 - u (tStar - 1)| ^ β) tStar :=
    (hdelay tStar ⟨htStar_mem.1.le, htStar_mem.2.le⟩).hasDerivAt
      (Icc_mem_nhds htStar_mem.1 htStar_mem.2)
  have hderiv_pos : 0 < deriv u tStar := by
    rw [hd_tStar.deriv]
    have hmem : tStar - 1 ∈ Ico a tStar := ⟨by linarith [htStar_mem.1], by linarith⟩
    have h1_sub_pos : 0 < 1 - u (tStar - 1) := sub_pos.mpr (hlt_before (tStar - 1) hmem)
    exact mul_pos hw₀ (Real.rpow_pos_of_pos (abs_pos.mpr h1_sub_pos.ne') β)
  have hgt_after : ∀ t ∈ Ioc tStar b, 1 < u t := by
    have hlim : Tendsto (slope u tStar) (𝓝[≠] tStar) (𝓝 (deriv u tStar)) :=
      hasDerivAt_iff_tendsto_slope.mp hd_tStar.differentiableAt.hasDerivAt
    have hsub_ne : (Ioi tStar) ⊆ ({tStar}ᶜ : Set ℝ) := fun _ hx hmem ↦ hx.ne' hmem
    have hev : ∀ᶠ t in 𝓝[>] tStar, 0 < slope u tStar t :=
      (hlim.mono_left (nhdsWithin_mono tStar hsub_ne)).eventually (lt_mem_nhds hderiv_pos)
    rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hev with ⟨c, hc_gt, hc_sub⟩
    set c' : ℝ := min c b
    have hc'_gt : tStar < c' := lt_min hc_gt htStar_mem.2
    have h_near : ∀ s ∈ Ioc tStar c', 1 < u s := by
      intro s hs
      have hquot : 0 < slope u tStar s := hc_sub ⟨hs.1, hs.2.trans (min_le_left c b)⟩
      rw [slope_def_field] at hquot
      have hsub_pos : 0 < u s - u tStar :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hs.1)).mp hquot
      linarith [htStar_eq]
    intro t ht
    rcases le_or_gt t c' with htc' | htc'
    · exact h_near t ⟨ht.1, htc'⟩
    · have hc'_mem : c' ∈ Ioc tStar c' := ⟨hc'_gt, le_rfl⟩
      have h1 : 1 < u c' := h_near c' hc'_mem
      have h2 : u c' ≤ u t :=
        hmono ⟨htStar_mem.1.le.trans hc'_gt.le, min_le_right c b⟩
          ⟨htStar_mem.1.le.trans ht.1.le, ht.2⟩ htc'.le
      exact h1.trans_le h2
  exact ⟨hderiv_pos, hlt_before, hgt_after⟩

/-- Specialization of Theorem 3.2 (`strict_crossing_of_threshold`) to a global solution $u$ of the
nondimensionalized DDE \eqref{sys_normalize} with $0 < w_0 < 1$ and $\beta \in \mathbb{R}$: if
$u(t_*) = 1$ for some $t_* > 1$, then $u'(t_*) > 0$, $u(t) < 1$ on $[0, t_*)$, and $u(t) > 1$ on
$(t_*, \infty)$. -/
theorem IsNondimSol.strict_crossing {β w₀ tStar : ℝ} {u : ℝ → ℝ}
    (hu : IsNondimSol β w₀ u) (hw₀_pos : 0 < w₀) (hw₀_lt : w₀ < 1)
    (htStar_gt : 1 < tStar) (htStar_eq : u tStar = 1) :
    0 < deriv u tStar ∧
      (∀ t ∈ Ico 0 tStar, u t < 1) ∧
      (∀ t > tStar, 1 < u t) := by
  have hmain : ∀ b > tStar,
      0 < deriv u tStar ∧
        (∀ t ∈ Ico 0 tStar, u t < 1) ∧
        (∀ t ∈ Ioc tStar b, 1 < u t) := by
    intro b hb
    have h := strict_crossing_of_threshold (a := 0) (b := b) (tStar := tStar) (u := u)
      hw₀_pos
      (hu.continuousOn.mono Icc_subset_Ici_self)
      (by
        rw [zero_add]
        exact hu.contDiffOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
      (fun t ht ↦ by
        rw [zero_add] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht1
        · have h1 : w₀ * |1 - u (1 - 1)| ^ β = w₀ := by
            simp [hu.at_zero]
          rw [h1]
          exact hu.hasDerivAt_one.hasDerivWithinAt
        · exact (hu.hasDerivAt_of_gt ht1).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
        rw [hu.eq_linear ht']
        exact (mul_le_of_le_one_right hw₀_pos.le ht'.2).trans_lt hw₀_lt)
      ⟨by linarith, hb⟩
      htStar_eq
    exact h
  obtain ⟨hd, hlt, _⟩ := hmain (tStar + 1) (by linarith)
  exact ⟨hd, hlt, fun t ht ↦ (hmain (t + 1) (by linarith)).2.2 t ⟨ht, by linarith⟩⟩

/-- Existence and uniqueness on $[0, \infty)$ of a $C^1([0, \infty))$ solution to the
dimensional pressing system \eqref{sys_general} for $l, \tau, \beta > 0$ and
$v_0 \in \mathbb{R}$. -/
theorem existsUnique_isDimensionalPressSol_on_Ici {v₀ l τ β : ℝ}
    (hl : 0 < l) (hτ : 0 < τ) (hβ : 0 < β) :
    ∃ x, IsDimensionalPressSol v₀ l τ β x ∧
      ∀ y, IsDimensionalPressSol v₀ l τ β y → EqOn y x (Ici 0) := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_isNondimSol_on_Ici (w₀ := τ * v₀ / l) hβ
  refine ⟨dimOfNondim l τ u, ?_, ?_⟩
  · have hx := isDimensionalPressSol_dimOfNondim hl hτ hu
    have hv : l * (τ * v₀ / l) / τ = v₀ := by field_simp [hl.ne', hτ.ne']
    rwa [hv] at hx
  · intro y hy t ht
    have hyu : IsNondimSol β (τ * v₀ / l) (nondimOfDim l τ y) :=
      (isDimensionalPressSol_iff_isNondimSol hl hτ y).mp hy
    have heq : nondimOfDim l τ y (t / τ) = u (t / τ) :=
      hu_uniq _ hyu (div_nonneg ht hτ.le)
    rw [dimOfNondim_def, ← heq, nondimOfDim_def, mul_div_cancel₀ _ hτ.ne',
      mul_div_cancel₀ _ hl.ne']

/-- Non-vacuity and existence for the piecewise velocity formulation
\eqref{vel_sys}--\eqref{x_ini}. -/
theorem exists_isVelocityEquationSol {v₀ l τ β : ℝ}
    (hl : 0 < l) (hτ : 0 < τ) (hβ : 0 < β) :
    ∃ x, IsVelocityEquationSol v₀ l τ β x := by
  obtain ⟨x, hx, _⟩ := existsUnique_isDimensionalPressSol_on_Ici (v₀ := v₀) hl hτ hβ
  exact ⟨x, (isVelocityEquationSol_iff_isDimensionalPressSol hτ x).mpr hx⟩

/-- Explicit value $u(2; 1, 3/4) = 39/32 > 1$ from the closed-form formula on $[1, 2]$. -/
theorem nondimSol_beta_one_three_quarters_at_two :
    nondimSol 1 (3 / 4) 2 = 39 / 32 := by
  rw [nondimSol_eq_closed_form_Icc_one_two one_pos (by norm_num) (by norm_num)
    (by norm_num) le_rfl]
  have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [h2, Real.rpow_natCast]
  norm_num

/-- Explicit value $u(2; 1, 1/4) = 15/32 < 1$ from the closed-form formula on $[1, 2]$. -/
theorem nondimSol_beta_one_one_quarter_at_two :
    nondimSol 1 (1 / 4) 2 = 15 / 32 := by
  rw [nondimSol_eq_closed_form_Icc_one_two one_pos (by norm_num) (by norm_num)
    (by norm_num) le_rfl]
  have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [h2, Real.rpow_natCast]
  norm_num

/-- Unconditional non-vacuity witness for Theorem 3.2 (`strict_crossing_of_threshold` and
`IsNondimSol.strict_crossing`): for $\beta = 1$ and $w_0 = 3/4 \in (0, 1)$, `nondimSol 1 (3/4)`
crosses $1$ at a point $t_* \in (1, 2)$ with strictly positive derivative. -/
theorem exists_nondimSol_crossing_beta_one :
    ∃ tStar ∈ Ioo (1 : ℝ) 2,
      nondimSol 1 (3 / 4) tStar = 1 ∧
      0 < deriv (nondimSol 1 (3 / 4)) tStar ∧
      (∀ t ∈ Ico (0 : ℝ) tStar, nondimSol 1 (3 / 4) t < 1) ∧
      (∀ t > tStar, 1 < nondimSol 1 (3 / 4) t) := by
  have hu : IsNondimSol 1 (3 / 4) (nondimSol 1 (3 / 4)) := isNondimSol_nondimSol one_pos
  have hcont : ContinuousOn (nondimSol 1 (3 / 4)) (Icc 1 2) :=
    hu.continuousOn.mono fun t ht ↦ zero_le_one.trans ht.1
  have hu1 : nondimSol 1 (3 / 4) 1 = 3 / 4 := hu.at_one
  have hu2 : nondimSol 1 (3 / 4) 2 = 39 / 32 := nondimSol_beta_one_three_quarters_at_two
  have hmem : (1 : ℝ) ∈ Icc (nondimSol 1 (3 / 4) 1) (nondimSol 1 (3 / 4) 2) := by
    rw [hu1, hu2]
    constructor <;> norm_num
  obtain ⟨tStar, htStar_icc, htStar_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hcont hmem
  have htStar_gt : 1 < tStar := lt_of_le_of_ne htStar_icc.1 fun h ↦ by
    rw [← h, hu1] at htStar_eq
    norm_num at htStar_eq
  have htStar_lt : tStar < 2 := lt_of_le_of_ne htStar_icc.2 fun h ↦ by
    rw [h, hu2] at htStar_eq
    norm_num at htStar_eq
  obtain ⟨hd, hlt, hgt⟩ :=
    hu.strict_crossing (by norm_num) (by norm_num) htStar_gt htStar_eq
  exact ⟨tStar, ⟨htStar_gt, htStar_lt⟩, htStar_eq, hd, hlt, hgt⟩

end Papers.arxiv_2508_07268
