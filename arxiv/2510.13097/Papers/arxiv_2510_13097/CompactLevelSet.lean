module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_13097.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Level-Set and Thickened Level-Set Estimates on Compact Intervals

This module formalizes Section 2 of `arXiv:2510.13097v1` under standard Lean axioms, establishing
piecewise strict monotonicity, uniform finiteness of exact level sets, and uniform `O(δ)` Lebesgue
measure bounds for the sublevel sets `E^m_{λ,δ}` and `δ`-thickened level sets `ℰ^m_{λ,δ}` of `C^m`
profiles satisfying `HasNonvanishingDerivUpTo` on `[L₁, L₂]`, plus the `(L₁, L₂)` corollary.

## Main declarations

* `Papers.arxiv_2510_13097.exists_piecewise_strictMono_or_strictAnti`
* `Papers.arxiv_2510_13097.exists_finite_and_ncard_levelSet_le`
* `Papers.arxiv_2510_13097.exists_min_lt_max_on_Icc`
* `Papers.arxiv_2510_13097.exists_local_measure_sublevelSet_Icc_le`
* `Papers.arxiv_2510_13097.exists_measure_sublevelSet_Icc_le`
* `Papers.arxiv_2510_13097.exists_measure_thickenedLevelSet_Icc_le`
* `Papers.arxiv_2510_13097.exists_measure_thickenedLevelSet_Ioo_le`

## Source correspondence

* `arXiv:2510.13097v1`, Section 2:
  - Lemma 2.1: `exists_piecewise_strictMono_or_strictAnti`
  - Lemma 2.2:
    `exists_finite_and_ncard_levelSet_le`
  - Lemma 2.3: `exists_min_lt_max_on_Icc`,
    `exists_local_measure_sublevelSet_Icc_le`
  - Lemma 2.4: `exists_measure_sublevelSet_Icc_le`
  - Lemma 2.5 (`\label{mathcal{E}(lambda)}`): `exists_measure_thickenedLevelSet_Icc_le`,
    `exists_measure_thickenedLevelSet_Ioo_le`

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_13097

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Smoothness, iterated derivatives, and interval calculus helpers -/

private lemma continuousOn_iteratedDerivWithin_Icc {m j : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ m v (Set.Icc L₁ L₂)) (hj : j ≤ m) :
    ContinuousOn (iteratedDerivWithin j v (Set.Icc L₁ L₂)) (Set.Icc L₁ L₂) :=
  hv.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hL)

private lemma hasDerivAt_iteratedDerivWithin_Icc {m j : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ m v (Set.Icc L₁ L₂)) (hj : j < m) {x : ℝ}
    (hx : x ∈ Set.Ioo L₁ L₂) :
    HasDerivAt (iteratedDerivWithin j v (Set.Icc L₁ L₂))
      (iteratedDerivWithin (j + 1) v (Set.Icc L₁ L₂) x) x := by
  have hmem : Set.Icc L₁ L₂ ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j v (Set.Icc L₁ L₂)) (Set.Icc L₁ L₂) :=
    hv.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hL)
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hmem]
  exact ((hdiff x (Set.Ioo_subset_Icc_self hx)).differentiableAt hmem).hasDerivAt

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hda : ∀ w ∈ Set.Ioo a b, HasDerivAt f (f' w) w)
    (hpos : ∀ w ∈ Set.Ioo a b, 0 ≤ f' w) : MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun w hw ↦ (hda w (interior_Icc (a := a) (b := b) ▸ hw)).differentiableAt
      |>.differentiableWithinAt)
    fun w hw ↦ by rw [interior_Icc] at hw; rw [(hda w hw).deriv]; exact hpos w hw

private lemma exists_min_nonzero_iteratedDerivWithin {m : ℕ} {v : ℝ → ℝ} {s : Set ℝ}
    (hv : HasNonvanishingDerivUpTo m v s) {y : ℝ} (hy : y ∈ s) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ iteratedDerivWithin k v s y ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → iteratedDerivWithin j v s y = 0 := by
  classical
  rw [hasNonvanishingDerivUpTo_iff] at hv
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ iteratedDerivWithin k v s y ≠ 0 := by
    by_contra! hnone
    have hzero : ∑ j ∈ Finset.Icc 1 m, |iteratedDerivWithin j v s y| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hnone j (Finset.mem_Icc.mp hj).1
        (Finset.mem_Icc.mp hj).2]
    linarith [hv.2.2 y hy]
  obtain ⟨hk1, hkm, hkne⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hk1, hkm, hkne, fun j hj1 hjk ↦
    by_contra fun hjne ↦ Nat.find_min hex hjk ⟨hj1, hjk.le.trans hkm, hjne⟩⟩

/-! ### Piecewise strict monotonicity and uniform level-set cardinality -/

private lemma rolle_seq_step {m j : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ m v (Set.Icc L₁ L₂)) (hj : j < m) {x₀ : ℝ} {z : ℕ → ℝ}
    (hz_mem : ∀ n, z n ∈ Set.Icc L₁ L₂)
    (hz_zero : ∀ n, iteratedDerivWithin j v (Set.Icc L₁ L₂) (z n) = 0)
    (hz_lim : Tendsto z atTop (𝓝 x₀)) (hz_ord : StrictMono z ∨ StrictAnti z) :
    ∃ w : ℕ → ℝ, (∀ n, w n ∈ Set.Icc L₁ L₂) ∧
      (∀ n, iteratedDerivWithin (j + 1) v (Set.Icc L₁ L₂) (w n) = 0) ∧
      Tendsto w atTop (𝓝 x₀) ∧ (StrictMono w ∨ StrictAnti w) := by
  have hcont := continuousOn_iteratedDerivWithin_Icc hL hv hj.le
  have hrolle : ∀ {a b : ℝ}, a ∈ Set.Icc L₁ L₂ → b ∈ Set.Icc L₁ L₂ → a < b →
      iteratedDerivWithin j v (Set.Icc L₁ L₂) a = 0 →
      iteratedDerivWithin j v (Set.Icc L₁ L₂) b = 0 →
      ∃ c ∈ Set.Ioo a b, iteratedDerivWithin (j + 1) v (Set.Icc L₁ L₂) c = 0 :=
    fun ha hb hab ha0 hb0 ↦ by
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hab
        (hcont.mono (Set.Icc_subset_Icc ha.1 hb.2)) (ha0.trans hb0.symm)
      exact ⟨c, hc, by rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds
        (Icc_mem_nhds (lt_of_le_of_lt ha.1 hc.1) (lt_of_lt_of_le hc.2 hb.2)), hd]⟩
  rcases hz_ord with hmono | hanti
  · choose w hw hw0 using fun n ↦ hrolle (hz_mem n) (hz_mem (n + 1)) (hmono (Nat.lt_succ_self n))
      (hz_zero n) (hz_zero (n + 1))
    exact ⟨w, fun n ↦ ⟨(hz_mem n).1.trans (hw n).1.le, (hw n).2.le.trans (hz_mem (n + 1)).2⟩, hw0,
      tendsto_of_tendsto_of_tendsto_of_le_of_le hz_lim (hz_lim.comp (tendsto_add_atTop_nat 1))
        (fun n ↦ (hw n).1.le) (fun n ↦ (hw n).2.le),
      Or.inl (strictMono_nat_of_lt_succ fun n ↦ (hw n).2.trans (hw (n + 1)).1)⟩
  · choose w hw hw0 using fun n ↦ hrolle (hz_mem (n + 1)) (hz_mem n) (hanti (Nat.lt_succ_self n))
      (hz_zero (n + 1)) (hz_zero n)
    exact ⟨w, fun n ↦ ⟨(hz_mem (n + 1)).1.trans (hw n).1.le, (hw n).2.le.trans (hz_mem n).2⟩, hw0,
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hz_lim.comp (tendsto_add_atTop_nat 1)) hz_lim
        (fun n ↦ (hw n).1.le) (fun n ↦ (hw n).2.le),
      Or.inr (strictAnti_nat_of_succ_lt fun n ↦ (hw (n + 1)).2.trans (hw n).1)⟩

private lemma finite_criticalSet_Icc {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    { x ∈ Set.Icc L₁ L₂ | derivWithin v (Set.Icc L₁ L₂) x = 0 }.Finite := by
  by_contra hinf; let C := { x ∈ Set.Icc L₁ L₂ | derivWithin v (Set.Icc L₁ L₂) x = 0 }
  have : Infinite C := Set.Infinite.to_subtype hinf
  obtain ⟨f, hf⟩ := Infinite.exists_strictMono_or_strictAnti C
  obtain ⟨x₀, hx₀, φ, hφ, hz₁_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ (f n).2.1
  have hz₁_ord : StrictMono (fun n ↦ (f (φ n)).1) ∨ StrictAnti (fun n ↦ (f (φ n)).1) :=
    hf.imp (fun h _ _ hij ↦ h (hφ hij)) fun h _ _ hij ↦ h (hφ hij)
  obtain ⟨k, hk1, hkm, hkne, _⟩ := exists_min_nonzero_iteratedDerivWithin hv hx₀
  rw [hasNonvanishingDerivUpTo_iff] at hv
  have hall : ∀ d : ℕ, 1 + d ≤ m → ∃ z : ℕ → ℝ, (∀ n, z n ∈ Set.Icc L₁ L₂) ∧
      (∀ n, iteratedDerivWithin (1 + d) v (Set.Icc L₁ L₂) (z n) = 0) ∧
      Tendsto z atTop (𝓝 x₀) ∧ (StrictMono z ∨ StrictAnti z) := fun d ↦ by
    induction d with
    | zero => exact fun _ ↦ ⟨fun n ↦ (f (φ n)).1, fun n ↦ (f (φ n)).2.1,
        fun n ↦ by simpa [iteratedDerivWithin_one] using (f (φ n)).2.2, hz₁_lim, hz₁_ord⟩
    | succ d ih =>
      intro _; obtain ⟨z, hzm, hz0, hzl, hzo⟩ := ih (by omega)
      simpa [Nat.add_assoc] using rolle_seq_step hL hv.2.1 (by omega) hzm hz0 hzl hzo
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  obtain ⟨z, hz_mem, hz_zero, hz_lim, _⟩ := hall d hkm
  have hlim1 := ((continuousOn_iteratedDerivWithin_Icc hL hv.2.1 hkm) x₀ hx₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
      (Filter.Eventually.of_forall hz_mem))
  have hlim0 : Tendsto (fun n ↦ iteratedDerivWithin (1 + d) v (Set.Icc L₁ L₂) (z n)) atTop
      (𝓝 0) := by simp [hz_zero]
  exact hkne (tendsto_nhds_unique hlim1 hlim0)

private lemma not_opposite_sign_on_Ioo {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0) {u w : ℝ} (hu : u ∈ Set.Ioo a b) (hw : w ∈ Set.Ioo a b)
    (hneg : g u < 0) (hpos : 0 < g w) : False := by
  rcases le_total u w with huw | hwu
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc huw
      (hg.mono (Set.Icc_subset_Icc hu.1.le hw.2.le)) ⟨hneg.le, hpos.le⟩
    exact hne z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hw.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hwu
      (hg.mono (Set.Icc_subset_Icc hw.1.le hu.2.le)) ⟨hneg.le, hpos.le⟩
    exact hne z ⟨lt_of_lt_of_le hw.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩ hz0

private lemma strictMonoOn_or_strictAntiOn_of_derivWithin_ne_zero {m : ℕ} {L₁ L₂ a b : ℝ}
    (hL : L₁ < L₂) {v : ℝ → ℝ} (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂))
    (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc L₁ L₂)
    (hne : ∀ x ∈ Set.Ioo a b, derivWithin v (Set.Icc L₁ L₂) x ≠ 0) :
    StrictMonoOn v (Set.Icc a b) ∨ StrictAntiOn v (Set.Icc a b) := by
  rw [hasNonvanishingDerivUpTo_iff] at hv
  have hcont_d : ContinuousOn (derivWithin v (Set.Icc L₁ L₂)) (Set.Icc a b) :=
    (iteratedDerivWithin_one (𝕜 := ℝ) (f := v) (s := Set.Icc L₁ L₂) ▸
      continuousOn_iteratedDerivWithin_Icc hL hv.2.1 hv.1).mono hsub
  have hc : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hderiv_eq : ∀ x ∈ Set.Ioo a b, deriv v x = derivWithin v (Set.Icc L₁ L₂) x := fun x hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt (hsub ⟨le_rfl, hab.le⟩).1 hx.1)
      (lt_of_lt_of_le hx.2 (hsub ⟨hab.le, le_rfl⟩).2))).symm
  rcases lt_or_gt_of_ne (hne _ hc) with hc_neg | hc_pos
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) (hv.2.1.continuousOn.mono hsub)
      fun x hx ↦ ?_)
    rw [interior_Icc] at hx; rw [hderiv_eq x hx]
    exact (lt_or_gt_of_ne (hne x hx)).resolve_right
      (not_opposite_sign_on_Ioo hcont_d hne hc hx hc_neg)
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) (hv.2.1.continuousOn.mono hsub)
      fun x hx ↦ ?_)
    rw [interior_Icc] at hx; rw [hderiv_eq x hx]
    exact (lt_or_gt_of_ne (hne x hx)).resolve_left fun hn ↦
      not_opposite_sign_on_Ioo hcont_d hne hx hc hn hc_pos

private lemma strictMonoOn_Icc_trans {a b c : ℝ} {v : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn v (Set.Icc a b)) (h2 : StrictMonoOn v (Set.Icc b c)) :
    StrictMonoOn v (Set.Icc a c) := fun x hx y hy hxy ↦ by
  rcases le_or_gt y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact (h1 ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb).trans (h2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby)

private lemma strictAntiOn_Icc_trans {a b c : ℝ} {v : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn v (Set.Icc a b)) (h2 : StrictAntiOn v (Set.Icc b c)) :
    StrictAntiOn v (Set.Icc a c) := fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp <|
  strictMonoOn_Icc_trans (v := fun z ↦ -v z) hab hbc (fun _ ha _ hb h ↦ neg_lt_neg (h1 ha hb h))
    (fun _ ha _ hb h ↦ neg_lt_neg (h2 ha hb h)) hx hy hxy

private def IsAltMonoPartition (L₁ L₂ : ℝ) (v : ℝ → ℝ) (N : ℕ) (y : Fin (N + 1) → ℝ) : Prop :=
  y 0 = L₁ ∧ y ⟨N, Nat.lt_succ_self N⟩ = L₂ ∧ StrictMono y ∧
    (∀ j : Fin N, StrictMonoOn v (Set.Icc (y j.castSucc) (y j.succ)) ∨
      StrictAntiOn v (Set.Icc (y j.castSucc) (y j.succ))) ∧
    ∀ (j : Fin N) (hlt : j.val + 1 < N),
      StrictMonoOn v (Set.Icc (y j.castSucc) (y j.succ)) ↔
        StrictAntiOn v (Set.Icc (y ⟨j.val + 1, Nat.lt_succ_of_lt hlt⟩)
          (y ⟨j.val + 2, Nat.succ_lt_succ hlt⟩))

private lemma coalesce_monotone_partition {L₁ L₂ : ℝ} {v : ℝ → ℝ} :
    ∀ (M : ℕ), 1 ≤ M → ∀ x : Fin (M + 1) → ℝ,
      x 0 = L₁ → x ⟨M, Nat.lt_succ_self M⟩ = L₂ → StrictMono x →
      (∀ j : Fin M, StrictMonoOn v (Set.Icc (x j.castSucc) (x j.succ)) ∨
        StrictAntiOn v (Set.Icc (x j.castSucc) (x j.succ))) →
      ∃ N : ℕ, 1 ≤ N ∧ ∃ y : Fin (N + 1) → ℝ, IsAltMonoPartition L₁ L₂ v N y := by
  intro M; induction M with
  | zero => intro hM; omega
  | succ k ih =>
    intro _ x hx0 hxM hx_mono hmono
    by_cases halt : ∀ (j : Fin (k + 1)) (hlt : j.val + 1 < k + 1),
        StrictMonoOn v (Set.Icc (x j.castSucc) (x j.succ)) ↔
          StrictAntiOn v (Set.Icc (x ⟨j.val + 1, Nat.lt_succ_of_lt hlt⟩)
            (x ⟨j.val + 2, Nat.succ_lt_succ hlt⟩))
    · exact ⟨k + 1, Nat.succ_pos k, x, hx0, hxM, hx_mono, hmono, halt⟩
    · simp only [not_forall] at halt; obtain ⟨j, hlt, hnot_iff⟩ := halt
      let p : Fin (k + 2) := ⟨j.val + 1, Nat.lt_succ_of_lt hlt⟩
      let x' : Fin (k + 1) → ℝ := fun i ↦ x (p.succAbove i)
      have hx'0 : x' 0 = L₁ := by
        simpa [x', Fin.succAbove_of_castSucc_lt p 0 (Fin.mk_lt_mk.mpr (Nat.succ_pos _))] using hx0
      have hx'k : x' ⟨k, Nat.lt_succ_self k⟩ = L₂ := by
        simpa [x', Fin.succAbove_of_le_castSucc p ⟨k, Nat.lt_succ_self k⟩
          (Fin.mk_le_mk.mpr (by simp; omega))] using hxM
      refine ih (by omega) x' hx'0 hx'k (hx_mono.comp p.strictMono_succAbove) fun i ↦ ?_
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · have hc : p.succAbove i.castSucc = ⟨i.val, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt p i.castSucc (Fin.mk_lt_mk.mpr (by simp; omega))
        have hs : p.succAbove i.succ = ⟨i.val + 1, by omega⟩ :=
          Fin.succAbove_of_castSucc_lt p i.succ (Fin.mk_lt_mk.mpr (by simp; omega))
        simpa [x', hc, hs] using hmono ⟨i.val, by omega⟩
      · have hc : p.succAbove i.castSucc = j.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt p _ (Fin.mk_lt_mk.mpr (by simp; omega))]; ext; exact hij
        have hs : p.succAbove i.succ = ⟨j.val + 2, Nat.succ_lt_succ hlt⟩ := by
          rw [Fin.succAbove_of_le_castSucc p _ (Fin.mk_le_mk.mpr (by simp; omega))]; ext; simp [hij]
        simp only [x', hc, hs]; let j2 : Fin (k + 1) := ⟨j.val + 1, hlt⟩
        have hj_lt : x j.castSucc < x j.succ := hx_mono Fin.castSucc_lt_succ
        have hj2_lt : x j2.castSucc < x j2.succ := hx_mono Fin.castSucc_lt_succ
        have hexcl : ∀ {a b : ℝ}, a < b →
            ¬ (StrictMonoOn v (Set.Icc a b) ∧ StrictAntiOn v (Set.Icc a b)) := fun hab ⟨hm, ha⟩ ↦
          lt_asymm (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
            (ha ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
        rcases hmono j with hm1 | ha1 <;> rcases hmono j2 with hm2 | ha2
        · exact Or.inl (strictMonoOn_Icc_trans hj_lt.le hj2_lt.le hm1 hm2)
        · exact False.elim (hnot_iff ⟨fun _ ↦ ha2, fun _ ↦ hm1⟩)
        · exact False.elim (hnot_iff ⟨fun hm ↦ False.elim (hexcl hj_lt ⟨hm, ha1⟩),
            fun ha ↦ False.elim (hexcl hj2_lt ⟨hm2, ha⟩)⟩)
        · exact Or.inr (strictAntiOn_Icc_trans hj_lt.le hj2_lt.le ha1 ha2)
      · have hc : p.succAbove i.castSucc = ⟨i.val + 1, by omega⟩ :=
          Fin.succAbove_of_le_castSucc p i.castSucc (Fin.mk_le_mk.mpr (by simp; omega))
        have hs : p.succAbove i.succ = ⟨i.val + 2, by omega⟩ :=
          Fin.succAbove_of_le_castSucc p i.succ (Fin.mk_le_mk.mpr (by simp; omega))
        simpa [x', hc, hs] using hmono ⟨i.val + 1, by omega⟩

/-- A `C^m` function on `[L₁, L₂]` (`L₁ < L₂`) whose derivatives of orders `1, …, m` never vanish
simultaneously admits a finite strictly increasing partition `L₁ = y_0 < y_1 < ⋯ < y_N = L₂` on
whose closed subintervals `v` is strictly monotone with strictly alternating monotonicity
directions. -/
theorem exists_piecewise_strictMono_or_strictAnti {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ y : Fin (N + 1) → ℝ,
      y 0 = L₁ ∧ y ⟨N, Nat.lt_succ_self N⟩ = L₂ ∧ StrictMono y ∧
      (∀ j : Fin N, StrictMonoOn v (Set.Icc (y j.castSucc) (y j.succ)) ∨
        StrictAntiOn v (Set.Icc (y j.castSucc) (y j.succ))) ∧
      (∀ (j : Fin N) (hlt : j.val + 1 < N),
        StrictMonoOn v (Set.Icc (y j.castSucc) (y j.succ)) ↔
          StrictAntiOn v (Set.Icc (y ⟨j.val + 1, Nat.lt_succ_of_lt hlt⟩)
            (y ⟨j.val + 2, Nat.succ_lt_succ hlt⟩))) := by
  classical
  have hC := finite_criticalSet_Icc hL hv; let P : Finset ℝ := hC.toFinset ∪ {L₁, L₂}
  have hL1_mem : L₁ ∈ P := Finset.mem_union_right _ (by simp)
  have hL2_mem : L₂ ∈ P := Finset.mem_union_right _ (by simp)
  have hP_sub : ∀ z ∈ P, z ∈ Set.Icc L₁ L₂ := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzC | hzL
    · exact (hC.mem_toFinset.mp hzC).1
    · rcases Finset.mem_insert.mp hzL with rfl | hz2 <;> [exact left_mem_Icc.mpr hL.le;
        (rw [Finset.mem_singleton.mp hz2]; exact right_mem_Icc.mpr hL.le)]
  have hcard : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨L₁, hL1_mem, L₂, hL2_mem, hL.ne⟩
  let M : ℕ := P.card - 1; let iso := P.orderIsoOfFin (show P.card = M + 1 by omega)
  let x : Fin (M + 1) → ℝ := fun i ↦ (iso i).1
  have hx_mono : StrictMono x := fun _ _ hij ↦ iso.strictMono hij
  have hi1 : x (iso.symm ⟨L₁, hL1_mem⟩) = L₁ := congrArg Subtype.val (iso.apply_symm_apply _)
  have hi2 : x (iso.symm ⟨L₂, hL2_mem⟩) = L₂ := congrArg Subtype.val (iso.apply_symm_apply _)
  have hx0 : x 0 = L₁ := le_antisymm (hi1 ▸ hx_mono.monotone (Fin.zero_le _)) (hP_sub _ (iso 0).2).1
  have hxM : x ⟨M, Nat.lt_succ_self M⟩ = L₂ :=
    le_antisymm (hP_sub _ (iso _).2).2 (hi2 ▸ hx_mono.monotone (Fin.le_last _))
  refine coalesce_monotone_partition M (by omega) x hx0 hxM hx_mono fun j ↦ ?_
  have hsub : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc L₁ L₂ :=
    Set.Icc_subset_Icc (hP_sub _ (iso j.castSucc).2).1 (hP_sub _ (iso j.succ).2).2
  refine strictMonoOn_or_strictAntiOn_of_derivWithin_ne_zero hL hv (hx_mono Fin.castSucc_lt_succ)
    hsub fun z hz hz0 ↦ ?_
  have hzP : z ∈ P := Finset.mem_union_left _ (hC.mem_toFinset.mpr ⟨hsub ⟨hz.1.le, hz.2.le⟩, hz0⟩)
  have hx_idx : x (iso.symm ⟨z, hzP⟩) = z := congrArg Subtype.val (iso.apply_symm_apply ⟨z, hzP⟩)
  have hlt1 : j.val < (iso.symm ⟨z, hzP⟩).val :=
    Fin.lt_def.mp (hx_mono.lt_iff_lt.mp (hx_idx ▸ hz.1))
  have hlt2 : (iso.symm ⟨z, hzP⟩).val < j.val + 1 :=
    Fin.lt_def.mp (hx_mono.lt_iff_lt.mp (hx_idx ▸ hz.2))
  omega

private lemma Icc_eq_iUnion_partition {N : ℕ} (hN : 1 ≤ N) {L₁ L₂ : ℝ} {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = L₁) (hyN : y ⟨N, Nat.lt_succ_self N⟩ = L₂) (hy_mono : StrictMono y) :
    Set.Icc L₁ L₂ = ⋃ j : Fin N, Set.Icc (y j.castSucc) (y j.succ) := by
  ext z; simp only [Set.mem_Icc, Set.mem_iUnion]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun ⟨j, hj1, hj2⟩ ↦
    ⟨hy0 ▸ (hy_mono.monotone (Fin.zero_le j.castSucc)).trans hj1,
      hj2.trans (hyN ▸ hy_mono.monotone (Fin.le_last j.succ))⟩⟩
  rcases eq_or_lt_of_le hz2 with rfl | hlt
  · have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ := by ext; simp; omega
    exact ⟨⟨N - 1, by omega⟩,
      (hy_mono.monotone Fin.castSucc_lt_succ.le).trans (by rw [hsucc, hyN]), by rw [hsucc, hyN]⟩
  · classical
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ z < y i
    have hS_ne : S.Nonempty := ⟨⟨N, Nat.lt_succ_self N⟩, by simp [S, hyN, hlt]⟩
    let i := S.min' hS_ne; have hzi : z < y i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (i := i) fun h0 ↦ by linarith [h0 ▸ hzi]
    refine ⟨j, by_contra fun hgt ↦ ?_, (hj ▸ hzi).le⟩
    have hle : i ≤ j.castSucc :=
      Finset.min'_le S j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
    exact not_le_of_gt Fin.castSucc_lt_succ (hj ▸ hle)

/-- A `C^m` function on `[L₁, L₂]` (`L₁ < L₂`) satisfying `HasNonvanishingDerivUpTo` has finite
level sets whose cardinalities are bounded uniformly in `λ ∈ ℝ`. -/
theorem exists_finite_and_ncard_levelSet_le {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ lam : ℝ,
      (levelSet (Set.Icc L₁ L₂) v lam).Finite ∧
        (levelSet (Set.Icc L₁ L₂) v lam).ncard ≤ N₀ := by
  obtain ⟨N, hN, y, hy0, hyN, hy_mono, hmono, _⟩ := exists_piecewise_strictMono_or_strictAnti hL hv
  have hcov := Icc_eq_iUnion_partition hN hy0 hyN hy_mono; refine ⟨N, hN, fun lam ↦ ?_⟩
  have hex : ∀ z : levelSet (Set.Icc L₁ L₂) v lam,
      ∃ j : Fin N, z.1 ∈ Set.Icc (y j.castSucc) (y j.succ) := fun z ↦
    Set.mem_iUnion.mp (hcov ▸ (mem_levelSet_iff.mp z.2).1)
  choose f hf using hex
  have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    have hb : b.1 ∈ Set.Icc (y (f a).castSucc) (y (f a).succ) := hab ▸ hf b
    have hval := (mem_levelSet_iff.mp a.2).2.trans (mem_levelSet_iff.mp b.2).2.symm
    exact (hmono (f a)).elim (fun hm ↦ hm.injOn (hf a) hb hval) fun ha ↦ ha.injOn (hf a) hb hval
  have : Finite (levelSet (Set.Icc L₁ L₂) v lam) := Finite.of_injective f hf_inj
  exact ⟨Set.toFinite _, by rw [← Nat.card_coe_set_eq]; exact
    (Nat.card_le_card_of_injective f hf_inj).trans_eq (Nat.card_fin N)⟩

/-! ### Local and global Lebesgue measure bounds for sublevel and thickened level sets -/

private lemma rpow_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≠ 0) :
    (x ^ ((1 : ℝ) / (k : ℝ))) ^ k = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel (Nat.cast_ne_zero.mpr hk),
    Real.rpow_one]

private lemma pow_add_pow_le_add_pow {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) {k : ℕ} (hk : 1 ≤ k) :
    u ^ k + h ^ k ≤ (u + h) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 0 ≤ u ^ (1 + d) := pow_nonneg hu _; have h2 : 0 ≤ h ^ (1 + d) := pow_nonneg hh _
    calc u ^ (1 + (d + 1)) + h ^ (1 + (d + 1)) = u ^ (1 + d) * u + h ^ (1 + d) * h := by ring
      _ ≤ (u ^ (1 + d) + h ^ (1 + d)) * (u + h) := by nlinarith
      _ ≤ (u + h) ^ (1 + d) * (u + h) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (u + h) ^ (1 + (d + 1)) := by ring

private lemma volume_le_of_sub_le {L₁ L₂ L : ℝ} {S : Set ℝ} (hS : S ⊆ Set.Icc L₁ L₂) (hL : 0 ≤ L)
    (hsub : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b - a ≤ L) : volume S ≤ ENNReal.ofReal L := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbdd₁ : BddBelow S := ⟨L₁, fun x hx ↦ (hS hx).1⟩
    have hbdd₂ : BddAbove S := ⟨L₂, fun x hx ↦ (hS hx).2⟩
    have hle_inf : ∀ b ∈ S, b - L ≤ sInf S := fun b hb ↦ le_csInf hne fun a ha ↦ by
      rcases le_or_gt a b with hab | _ <;> [linarith [hsub a ha b hb hab]; linarith]
    have hsup : sSup S ≤ sInf S + L := csSup_le hne fun b hb ↦ by linarith [hle_inf b hb]
    have hS_Icc : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx ↦ ⟨csInf_le hbdd₁ hx, le_csSup hbdd₂ hx⟩
    exact (measure_mono hS_Icc).trans
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith))

private lemma hasDerivAt_scaled_pow (α s y₀ x : ℝ) (n : ℕ) :
    HasDerivAt (fun w : ℝ ↦ (α / (n + 1).factorial) * (s * (w - y₀)) ^ (n + 1))
      (s * ((α / n.factorial) * (s * (x - y₀)) ^ n)) x := by
  have hlin : HasDerivAt (fun w : ℝ ↦ s * (w - y₀)) s x := by
    convert ((hasDerivAt_id x).sub_const y₀).const_mul s using 1 <;> [ext w; skip] <;> simp
  have hpow : ∀ d : ℕ, HasDerivAt (fun w : ℝ ↦ (s * (w - y₀)) ^ (d + 1))
      (((d + 1 : ℕ) : ℝ) * s * (s * (x - y₀)) ^ d) x := fun d ↦ by
    induction d with
    | zero => convert hlin using 1 <;> [ext w; skip] <;> simp
    | succ d ih =>
      convert ih.mul hlin using 1 <;> [ext w; skip] <;> [simp only [Pi.mul_apply]; push_cast] <;>
        ring
  convert (hpow n).const_mul (α / (n + 1).factorial) using 1
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac]; field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity, hne2]

private lemma half_increment_bound {m k : ℕ} {L₁ L₂ p q y₀ α σ s : ℝ} (hL : L₁ < L₂)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ m v (Set.Icc L₁ L₂)) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hpq : Set.Icc p q ⊆ Set.Icc L₁ L₂) (hy₀ : y₀ ∈ Set.Icc p q) (hα : 0 < α) (hσ : |σ| = 1)
    (hs : s = 1 ∨ s = -1) (hside : ∀ z ∈ Set.Icc p q, 0 ≤ s * (z - y₀))
    (hzero : ∀ j, 1 ≤ j → j < k → iteratedDerivWithin j v (Set.Icc L₁ L₂) y₀ = 0)
    (hdom : ∀ z ∈ Set.Icc p q, α ≤ σ * iteratedDerivWithin k v (Set.Icc L₁ L₂) z) :
    ∀ a ∈ Set.Icc p q, ∀ b ∈ Set.Icc p q, a ≤ b →
      (α / k.factorial) * (b - a) ^ k ≤ |v b - v a| := by
  intro a ha b hb hab; have hpq_le : p ≤ q := ha.1.trans (hab.trans hb.2)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let φ : ℕ → ℝ → ℝ := fun n w ↦ (s ^ n * σ) *
      iteratedDerivWithin (k - 1 - n) v (Set.Icc L₁ L₂) w -
    s * ((α / (n + 1).factorial) * (s * (w - y₀)) ^ (n + 1))
  have hmono_φ : ∀ n < k, (∀ w ∈ Set.Icc p q, (α / n.factorial) * (s * (w - y₀)) ^ n ≤
      s ^ n * σ * iteratedDerivWithin (k - n) v (Set.Icc L₁ L₂) w) →
      MonotoneOn (φ n) (Set.Icc p q) := fun n hn hbd ↦ by
    have hj_lt : k - 1 - n < m := by omega
    have hcont : ContinuousOn (φ n) (Set.Icc p q) := ((continuousOn_iteratedDerivWithin_Icc hL hv
      hj_lt.le).mono hpq |>.const_mul _).sub (by fun_prop)
    have hda : ∀ w ∈ Set.Ioo p q, HasDerivAt (φ n)
        ((s ^ n * σ) * iteratedDerivWithin (k - n) v (Set.Icc L₁ L₂) w -
          s * (s * ((α / n.factorial) * (s * (w - y₀)) ^ n))) w := fun w hw ↦ by
      have hwI : w ∈ Set.Ioo L₁ L₂ := ⟨lt_of_le_of_lt (hpq ⟨le_rfl, hpq_le⟩).1 hw.1,
        lt_of_lt_of_le hw.2 (hpq ⟨hpq_le, le_rfl⟩).2⟩
      rw [← show k - 1 - n + 1 = k - n by omega]
      exact ((hasDerivAt_iteratedDerivWithin_Icc hL hv hj_lt hwI).const_mul _).sub
        ((hasDerivAt_scaled_pow α s y₀ w n).const_mul s)
    exact monotoneOn_Icc_of_hasDerivAt_nonneg hcont hda fun w hw ↦ by
      rw [← mul_assoc s s, hs2, one_mul]; exact sub_nonneg.mpr (hbd w ⟨hw.1.le, hw.2.le⟩)
  have hstep : ∀ n < k, ∀ z ∈ Set.Icc p q, (α / n.factorial) * (s * (z - y₀)) ^ n ≤
      s ^ n * σ * iteratedDerivWithin (k - n) v (Set.Icc L₁ L₂) z := fun n ↦ by
    induction n with
    | zero => intro _ z hz; simpa using hdom z hz
    | succ n ih =>
      intro hn z hz; have hm := hmono_φ n (by omega) (ih (by omega))
      have hφ0 : φ n y₀ = 0 := by simp [φ, hzero (k - 1 - n) (by omega) (by omega)]
      have hsφ : 0 ≤ s * φ n z := by
        rcases hs with rfl | rfl
        · simpa [hφ0] using hm hy₀ hz (by linarith [hside z hz])
        · linarith [show φ n z ≤ 0 by simpa [hφ0] using hm hz hy₀ (by linarith [hside z hz])]
      dsimp only [φ] at hsφ; rw [show k - 1 - n = k - (n + 1) by omega] at hsφ
      have hexp : s * ((s ^ n * σ) * iteratedDerivWithin (k - (n + 1)) v (Set.Icc L₁ L₂) z -
          s * ((α / (n + 1).factorial) * (s * (z - y₀)) ^ (n + 1))) =
        s ^ (n + 1) * σ * iteratedDerivWithin (k - (n + 1)) v (Set.Icc L₁ L₂) z -
          (α / (n + 1).factorial) * (s * (z - y₀)) ^ (n + 1) := by
        rw [pow_succ, mul_sub, ← mul_assoc s s, hs2, one_mul]; ring
      linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1; rw [Nat.add_comm 1 d] at *
  have hψ_le := sub_nonneg.mpr (hmono_φ d (by omega) (hstep d (by omega)) ha hb hab)
  dsimp only [φ] at hψ_le; rw [show 1 + d - 1 - d = 0 by omega, iteratedDerivWithin_zero] at hψ_le
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hupper : (s ^ d * σ) * (v b - v a) ≤ |v b - v a| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_pow, hs_abs, one_pow, hσ]; ring)
  have hdiff : (α / (d + 1).factorial) * (b - a) ^ (d + 1) ≤
      s * ((α / (d + 1).factorial) * (s * (b - y₀)) ^ (d + 1)) -
        s * ((α / (d + 1).factorial) * (s * (a - y₀)) ^ (d + 1)) := by
    have hcoef : 0 ≤ α / (d + 1).factorial := by positivity
    rcases hs with rfl | rfl
    · have hpow := pow_add_pow_le_add_pow (by linarith [hside a ha] : 0 ≤ a - y₀)
        (sub_nonneg.mpr hab) (by omega : 1 ≤ d + 1)
      rw [show a - y₀ + (b - a) = b - y₀ by ring] at hpow; simp only [one_mul]; nlinarith
    · have hpow := pow_add_pow_le_add_pow (by linarith [hside b hb] : 0 ≤ y₀ - b)
        (sub_nonneg.mpr hab) (by omega : 1 ≤ d + 1)
      rw [show y₀ - b + (b - a) = y₀ - a by ring] at hpow
      rw [show (-1 : ℝ) * (b - y₀) = y₀ - b by ring, show (-1 : ℝ) * (a - y₀) = y₀ - a by ring]
      nlinarith
  linarith

private lemma exists_local_sublevel_bound_at_point {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc L₁ L₂) :
    ∃ ε C_loc : ℝ, 0 < ε ∧ 0 < C_loc ∧
      ∀ (lam' : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        volume (Set.Icc L₁ L₂ ∩ Set.Icc (y₀ - ε) (y₀ + ε) ∩
            sublevelSet (Set.Icc L₁ L₂) v m lam' δ) ≤ ENNReal.ofReal (C_loc * δ) := by
  obtain ⟨k, hk1, hkm, hkne, hzero⟩ := exists_min_nonzero_iteratedDerivWithin hv hy₀
  rw [hasNonvanishingDerivUpTo_iff] at hv
  let c : ℝ := iteratedDerivWithin k v (Set.Icc L₁ L₂) y₀; let α : ℝ := |c| / 2
  have hα : 0 < α := half_pos (abs_pos.mpr hkne); let σ : ℝ := if 0 ≤ c then 1 else -1
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσc : σ * c = 2 * α := by
    simp only [σ, α]; split_ifs with hcp <;> [rw [abs_of_nonneg hcp];
      rw [abs_of_neg (not_le.mp hcp)]] <;> ring
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((continuousOn_iteratedDerivWithin_Icc hL hv.2.1 hkm y₀ hy₀).tendsto
      (Metric.closedBall_mem_nhds c hα))
  let ε : ℝ := r / 2; have hε : 0 < ε := half_pos hr
  have hdom : ∀ z ∈ Set.Icc L₁ L₂ ∩ Set.Icc (y₀ - ε) (y₀ + ε),
      α ≤ σ * iteratedDerivWithin k v (Set.Icc L₁ L₂) z := fun z ⟨hzI, hzε⟩ ↦ by
    have hzb : z ∈ Metric.ball y₀ r := Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; dsimp only [ε] at hzε; exact ⟨by linarith [hzε.1],
        by linarith [hzε.2]⟩)
    have hdist : |iteratedDerivWithin k v (Set.Icc L₁ L₂) z - c| ≤ α := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hball ⟨hzb, hzI⟩
    have hdist' : |σ * iteratedDerivWithin k v (Set.Icc L₁ L₂) z - 2 * α| ≤ α := by
      rwa [← hσc, show σ * iteratedDerivWithin k v (Set.Icc L₁ L₂) z - σ * c =
        σ * (iteratedDerivWithin k v (Set.Icc L₁ L₂) z - c) by ring, abs_mul, hσ, one_mul]
    linarith [(abs_le.mp hdist').1]
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let M : ℝ := (2 * (k.factorial : ℝ) / α) ^ ((1 : ℝ) / (k : ℝ))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  have hMk : M ^ k = 2 * (k.factorial : ℝ) / α := rpow_inv_natCast_pow (by positivity) (by omega)
  refine ⟨ε, 2 * M, hε, mul_pos two_pos hM_pos, fun lam' δ hδ ↦ ?_⟩
  have hMδ : 0 ≤ M * δ := mul_nonneg hM_pos.le hδ.1.le
  let S₁ := Set.Icc (max L₁ (y₀ - ε)) y₀ ∩ sublevelSet (Set.Icc L₁ L₂) v m lam' δ
  let S₂ := Set.Icc y₀ (min L₂ (y₀ + ε)) ∩ sublevelSet (Set.Icc L₁ L₂) v m lam' δ
  have hwidth : ∀ (a b : ℝ), a ∈ sublevelSet (Set.Icc L₁ L₂) v m lam' δ →
      b ∈ sublevelSet (Set.Icc L₁ L₂) v m lam' δ → a ≤ b →
      (α / k.factorial) * (b - a) ^ k ≤ |v b - v a| → b - a ≤ M * δ := fun a b ha hb _ hinc ↦ by
    have ha_lt := abs_lt.mp (mem_sublevelSet_iff.mp ha).2
    have hb_lt := abs_lt.mp (mem_sublevelSet_iff.mp hb).2
    have hmul : (α / k.factorial) * (b - a) ^ k ≤ 2 * δ ^ k := hinc.trans <| abs_le.mpr
      ⟨by linarith [pow_le_pow_of_le_one hδ.1.le hδ.2 hkm],
        by linarith [pow_le_pow_of_le_one hδ.1.le hδ.2 hkm]⟩
    refine le_of_pow_le_pow_left₀ (n := k) (by omega) hMδ ?_; rw [mul_pow, hMk]
    calc (b - a) ^ k = (k.factorial / α) * ((α / k.factorial) * (b - a) ^ k) := by
          field_simp [hα.ne', hfac_pos.ne']
      _ ≤ (k.factorial / α) * (2 * δ ^ k) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * k.factorial / α * δ ^ k := by ring
  have hvol1 : volume S₁ ≤ ENNReal.ofReal (M * δ) :=
    volume_le_of_sub_le (L₁ := L₁) (L₂ := L₂) (fun _ hz ↦ (mem_sublevelSet_iff.mp hz.2).1) hMδ
      fun a ha b hb hab ↦ hwidth a b ha.2 hb.2 hab <| half_increment_bound (s := -1) hL hv.2.1 hk1
        hkm (Set.Icc_subset_Icc (le_max_left _ _) hy₀.2) ⟨max_le hy₀.1 (by linarith), le_rfl⟩
        hα hσ (Or.inr rfl) (fun z hz ↦ by linarith [hz.2]) hzero
        (fun z hz ↦ hdom z ⟨⟨(le_max_left _ _).trans hz.1, hz.2.trans hy₀.2⟩,
          ⟨(le_max_right _ _).trans hz.1, by linarith [hz.2, hε]⟩⟩) a ha.1 b hb.1 hab
  have hvol2 : volume S₂ ≤ ENNReal.ofReal (M * δ) :=
    volume_le_of_sub_le (L₁ := L₁) (L₂ := L₂) (fun _ hz ↦ (mem_sublevelSet_iff.mp hz.2).1) hMδ
      fun a ha b hb hab ↦ hwidth a b ha.2 hb.2 hab <| half_increment_bound (s := 1) hL hv.2.1 hk1
        hkm (Set.Icc_subset_Icc hy₀.1 (min_le_left _ _)) ⟨le_rfl, le_min hy₀.2 (by linarith)⟩
        hα hσ (Or.inl rfl) (fun z hz ↦ by linarith [hz.1]) hzero
        (fun z hz ↦ hdom z ⟨⟨hy₀.1.trans hz.1, hz.2.trans (min_le_left _ _)⟩,
          ⟨by linarith [hz.1, hε], hz.2.trans (min_le_right _ _)⟩⟩) a ha.1 b hb.1 hab
  have hsub_u : Set.Icc L₁ L₂ ∩ Set.Icc (y₀ - ε) (y₀ + ε) ∩
      sublevelSet (Set.Icc L₁ L₂) v m lam' δ ⊆ S₁ ∪ S₂ := fun z ⟨⟨hzI, hzε⟩, hzs⟩ ↦
    (le_total z y₀).elim (fun h ↦ Or.inl ⟨⟨max_le hzI.1 hzε.1, h⟩, hzs⟩)
      fun h ↦ Or.inr ⟨⟨h, le_min hzI.2 hzε.2⟩, hzs⟩
  exact (measure_mono hsub_u).trans ((measure_union_le S₁ S₂).trans
    ((add_le_add hvol1 hvol2).trans_eq (by rw [← ENNReal.ofReal_add hMδ hMδ]; ring_nf)))

/-- A `C^m` function on `[L₁, L₂]` (`L₁ < L₂`) satisfying `HasNonvanishingDerivUpTo` attains its
minimum `v₁` and maximum `v₂` on `[L₁, L₂]` with `v₁ < v₂`. -/
theorem exists_min_lt_max_on_Icc {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    ∃ v₁ v₂ : ℝ, IsLeast (v '' Set.Icc L₁ L₂) v₁ ∧ IsGreatest (v '' Set.Icc L₁ L₂) v₂ ∧
      v₁ < v₂ := by
  have hcomp : IsCompact (v '' Set.Icc L₁ L₂) := isCompact_Icc.image_of_continuousOn
    (hasNonvanishingDerivUpTo_iff _ _ _ |>.mp hv).2.1.continuousOn
  have hne : (v '' Set.Icc L₁ L₂).Nonempty := ⟨v L₁, L₁, left_mem_Icc.mpr hL.le, rfl⟩
  obtain ⟨v₁, hv₁⟩ := hcomp.exists_isLeast hne; obtain ⟨v₂, hv₂⟩ := hcomp.exists_isGreatest hne
  obtain ⟨N, hN, y, hy0, hyN, hy_mono, hmono, _⟩ := exists_piecewise_strictMono_or_strictAnti hL hv
  let j₀ : Fin N := ⟨0, hN⟩; have hj₀_lt : y j₀.castSucc < y j₀.succ := hy_mono Fin.castSucc_lt_succ
  have ha_mem : v (y j₀.castSucc) ∈ v '' Set.Icc L₁ L₂ :=
    ⟨_, ⟨hy0 ▸ le_rfl, hyN ▸ hy_mono.monotone (Fin.le_last _)⟩, rfl⟩
  have hb_mem : v (y j₀.succ) ∈ v '' Set.Icc L₁ L₂ :=
    ⟨_, ⟨hy0 ▸ hy_mono.monotone (Fin.zero_le _), hyN ▸ hy_mono.monotone (Fin.le_last _)⟩, rfl⟩
  refine ⟨v₁, v₂, hv₁, hv₂, (hmono j₀).elim ?_ ?_⟩
  · exact fun hm ↦ (hv₁.2 ha_mem).trans_lt
      ((hm ⟨le_rfl, hj₀_lt.le⟩ ⟨hj₀_lt.le, le_rfl⟩ hj₀_lt).trans_le (hv₂.2 hb_mem))
  · exact fun ha ↦ (hv₁.2 hb_mem).trans_lt
      ((ha ⟨le_rfl, hj₀_lt.le⟩ ⟨hj₀_lt.le, le_rfl⟩ hj₀_lt).trans_le (hv₂.2 ha_mem))

/-- Local uniform `O(δ)` Lebesgue measure estimate for `sublevelSet (Set.Icc L₁ L₂) v m lam' δ`
for parameters `lam'` in a neighborhood `(lam - δ₀^m, lam + δ₀^m)` of any `lam ∈ [v₁, v₂]`. -/
theorem exists_local_measure_sublevelSet_Icc_le {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) {v₁ v₂ : ℝ}
    (hv₁ : IsLeast (v '' Set.Icc L₁ L₂) v₁) (hv₂ : IsGreatest (v '' Set.Icc L₁ L₂) v₂)
    {lam : ℝ} (hlam : lam ∈ Set.Icc v₁ v₂) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ lam' ∈ Set.Ioo (lam - δ₀ ^ m) (lam + δ₀ ^ m),
      ∀ δ ∈ Set.Ioc 0 δ₀,
        volume (sublevelSet (Set.Icc L₁ L₂) v m lam' δ) ≤ ENNReal.ofReal (C * δ) := by
  classical
  obtain ⟨hm1, hv_cd, _⟩ := hasNonvanishingDerivUpTo_iff _ _ _ |>.mp hv
  have hcont := hv_cd.continuousOn
  obtain ⟨x₁, hx₁, rfl⟩ := hv₁.1; obtain ⟨x₂, hx₂, rfl⟩ := hv₂.1
  have hE_ne : (levelSet (Set.Icc L₁ L₂) v lam).Nonempty := by
    rcases le_total x₁ x₂ with h12 | h21
    · obtain ⟨ξ, hξ, hξv⟩ := intermediate_value_Icc h12
        (hcont.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2)) hlam
      exact ⟨ξ, mem_levelSet_iff.mpr ⟨⟨hx₁.1.trans hξ.1, hξ.2.trans hx₂.2⟩, hξv⟩⟩
    · obtain ⟨ξ, hξ, hξv⟩ := intermediate_value_Icc' h21
        (hcont.mono (Set.Icc_subset_Icc hx₂.1 hx₁.2)) hlam
      exact ⟨ξ, mem_levelSet_iff.mpr ⟨⟨hx₂.1.trans hξ.1, hξ.2.trans hx₁.2⟩, hξv⟩⟩
  obtain ⟨_, _, hfin_all⟩ := exists_finite_and_ncard_levelSet_le hL hv
  have hE_fin := (hfin_all lam).1; let F : Finset ℝ := hE_fin.toFinset
  choose ε Cloc hε hCloc hbound using fun y : F ↦
    exists_local_sublevel_bound_at_point hL hv (mem_levelSet_iff.mp (hE_fin.mem_toFinset.mp y.2)).1
  let U : Set ℝ := ⋃ y : F, Set.Ioo (y.1 - ε y) (y.1 + ε y); let K : Set ℝ := Set.Icc L₁ L₂ \ U
  have hex_δ₀ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ lam' ∈ Set.Ioo (lam - δ₀ ^ m) (lam + δ₀ ^ m),
      ∀ δ ∈ Set.Ioc 0 δ₀, sublevelSet (Set.Icc L₁ L₂) v m lam' δ ⊆ U := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · exact ⟨1 / 2, by norm_num, le_rfl, fun _ _ _ _ z hz ↦
        by_contra fun hzU ↦ hK_emp.subset ⟨(mem_sublevelSet_iff.mp hz).1, hzU⟩⟩
    · have hcont_abs : ContinuousOn (fun z ↦ |v z - lam|) K :=
        ((hcont.mono Set.sdiff_subset).sub continuousOn_const).abs
      obtain ⟨η, ⟨z₀, hz₀K, rfl⟩, hη_le⟩ := ((isCompact_Icc.diff
        (isOpen_iUnion fun _ ↦ isOpen_Ioo)).image_of_continuousOn hcont_abs).exists_isLeast
        (hK_ne.image _)
      have hz₀_ne : v z₀ ≠ lam := fun hval ↦ by
        have hzF : z₀ ∈ F := hE_fin.mem_toFinset.mpr (mem_levelSet_iff.mpr ⟨hz₀K.1, hval⟩)
        exact hz₀K.2 (Set.mem_iUnion.mpr ⟨⟨z₀, hzF⟩, by linarith [hε ⟨z₀, hzF⟩],
          by linarith [hε ⟨z₀, hzF⟩]⟩)
      have hη_pos : 0 < |v z₀ - lam| := abs_pos.mpr (sub_ne_zero.mpr hz₀_ne)
      let r₀ : ℝ := (|v z₀ - lam| / 2) ^ ((1 : ℝ) / (m : ℝ))
      have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (half_pos hη_pos) _
      have hr₀_pow : r₀ ^ m = |v z₀ - lam| / 2 := rpow_inv_natCast_pow (half_pos hη_pos).le
        (by omega)
      let δ₀ : ℝ := min (1 / 2) r₀
      refine ⟨δ₀, lt_min (by norm_num) hr₀_pos, min_le_left _ _, fun lam' hlam' δ hδ z hz ↦ ?_⟩
      by_contra hzU; have hzv := abs_lt.mp (mem_sublevelSet_iff.mp hz).2
      have hge : |v z₀ - lam| ≤ |v z - lam| := hη_le ⟨z, ⟨(mem_sublevelSet_iff.mp hz).1, hzU⟩, rfl⟩
      have hδ₀_pow : δ₀ ^ m ≤ |v z₀ - lam| / 2 :=
        (pow_le_pow_left₀ (lt_min (by norm_num) hr₀_pos).le (min_le_right _ _) m).trans_eq hr₀_pow
      have hlt : |v z - lam| < δ ^ m + δ₀ ^ m := abs_lt.mpr
        ⟨by linarith [hlam'.1, hzv.1], by linarith [hlam'.2, hzv.2]⟩
      linarith [pow_le_pow_left₀ hδ.1.le hδ.2 m]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hsub_U⟩ := hex_δ₀; obtain ⟨ξ, hξ⟩ := hE_ne
  refine ⟨δ₀, ∑ y : F, Cloc y, hδ₀_pos, Finset.sum_pos (fun y _ ↦ hCloc y)
    ⟨⟨ξ, hE_fin.mem_toFinset.mpr hξ⟩, Finset.mem_univ _⟩, fun lam' hlam' δ hδ ↦ ?_⟩
  have hcov_sub : sublevelSet (Set.Icc L₁ L₂) v m lam' δ ⊆
      ⋃ y : F, (Set.Icc L₁ L₂ ∩ Set.Icc (y.1 - ε y) (y.1 + ε y) ∩
        sublevelSet (Set.Icc L₁ L₂) v m lam' δ) := fun z hz ↦
    let ⟨y, hy⟩ := Set.mem_iUnion.mp (hsub_U lam' hlam' δ hδ hz)
    Set.mem_iUnion.mpr ⟨y, ⟨(mem_sublevelSet_iff.mp hz).1, Set.Ioo_subset_Icc_self hy⟩, hz⟩
  exact (measure_mono hcov_sub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun y _ ↦ hbound y lam' δ
      ⟨hδ.1, hδ.2.trans (hδ₀_le.trans (by norm_num))⟩).trans_eq
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hCloc y).le hδ.1.le,
            ← Finset.sum_mul])))

/-- Uniform-in-`λ` `O(δ)` Lebesgue measure estimate for `sublevelSet (Set.Icc L₁ L₂) v m lam δ`
for `C^m` profiles satisfying `HasNonvanishingDerivUpTo` on `[L₁, L₂]`. -/
theorem exists_measure_sublevelSet_Icc_le {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    ∃ C₀ δ₀ : ℝ, 0 < C₀ ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (sublevelSet (Set.Icc L₁ L₂) v m lam δ) ≤ ENNReal.ofReal (C₀ * δ) := by
  classical
  have hm1 : 1 ≤ m := (hasNonvanishingDerivUpTo_iff _ _ _ |>.mp hv).1
  obtain ⟨v₁, v₂, hv₁, hv₂, hv12⟩ := exists_min_lt_max_on_Icc hL hv
  choose δloc Cloc hδloc hCloc hbound using
    fun x : Set.Icc v₁ v₂ ↦ exists_local_measure_sublevelSet_Icc_le hL hv hv₁ hv₂ x.2
  let U : Set.Icc v₁ v₂ → Set ℝ := fun x ↦ Set.Ioo (x.1 - δloc x ^ m) (x.1 + δloc x ^ m)
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, by linarith [pow_pos (hδloc ⟨w, hw⟩) m],
      by linarith [pow_pos (hδloc ⟨w, hw⟩) m]⟩
  obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.mp (hF_cov (left_mem_Icc.mpr hv12.le))
  obtain ⟨r, hr, hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_biUnion fun _ _ ↦ isOpen_Ioo) hF_cov
  have hF_ne : F.Nonempty := ⟨x₀, hx₀⟩; let r₀ : ℝ := (r / 2) ^ ((1 : ℝ) / (m : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (half_pos hr) _
  have hr₀_pow : r₀ ^ m = r / 2 := rpow_inv_natCast_pow (half_pos hr).le (by omega)
  let δ₀ : ℝ := min (1 / 2) (min (F.inf' hF_ne δloc) r₀)
  refine ⟨F.sup' hF_ne Cloc, δ₀, lt_of_lt_of_le (hCloc x₀) (Finset.le_sup' Cloc hx₀),
    ⟨lt_min (by norm_num) (lt_min ((Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ hδloc x) hr₀_pos),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, fun δ hδ lam ↦ ?_⟩
  by_cases hlam_in : lam ∈ Set.Ioo (v₁ - r) (v₂ + r)
  · have hlam_B : lam ∈ ⋃ x ∈ F, U x := hthick <| by
      rcases lt_or_ge lam v₁ with hlt1 | hge1
      · exact Metric.mem_thickening_iff.mpr ⟨v₁, left_mem_Icc.mpr hv12.le,
          by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hlam_in.1]⟩
      · rcases le_or_gt lam v₂ with hle2 | hgt2
        · exact Metric.self_subset_thickening hr _ ⟨hge1, hle2⟩
        · exact Metric.mem_thickening_iff.mpr ⟨v₂, right_mem_Icc.mpr hv12.le,
            by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hlam_in.2]⟩
    obtain ⟨x, hxF, hlam_Ux⟩ := Set.mem_iUnion₂.mp hlam_B
    have hδ_le_x : δ ≤ δloc x := hδ.2.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (Finset.inf'_le δloc hxF)))
    exact (hbound x lam hlam_Ux δ ⟨hδ.1, hδ_le_x⟩).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Finset.le_sup' Cloc hxF) hδ.1.le))
  · have hempty : sublevelSet (Set.Icc L₁ L₂) v m lam δ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hlam_in <| by
        have ⟨hyI, hy_lt⟩ := mem_sublevelSet_iff.mp hy
        have hδ_pow : δ ^ m < r := by
          linarith [pow_le_pow_left₀ hδ.1.le
            (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))) m, hr₀_pow]
        exact ⟨by linarith [hv₁.2 ⟨y, hyI, rfl⟩, (abs_lt.mp hy_lt).2],
          by linarith [hv₂.2 ⟨y, hyI, rfl⟩, (abs_lt.mp hy_lt).1]⟩
    simp [hempty]

private lemma volume_thickening_ordConnected_le {L₁ L₂ δ : ℝ} {S : Set ℝ}
    (hS : S ⊆ Set.Icc L₁ L₂) (hord : ∀ a ∈ S, ∀ b ∈ S, Set.Icc a b ⊆ S) (hδ : 0 < δ) :
    volume (Metric.thickening δ S) ≤ volume S + ENNReal.ofReal (2 * δ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbdd₁ : BddBelow S := ⟨L₁, fun x hx ↦ (hS hx).1⟩
    have hbdd₂ : BddAbove S := ⟨L₂, fun x hx ↦ (hS hx).2⟩
    have hthick_sub : Metric.thickening δ S ⊆ Set.Ioo (sInf S - δ) (sSup S + δ) := fun x hx ↦ by
      obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx; rw [Real.dist_eq, abs_lt] at hxz
      exact ⟨by linarith [csInf_le hbdd₁ hz], by linarith [le_csSup hbdd₂ hz]⟩
    have hIoo_sub : Set.Ioo (sInf S) (sSup S) ⊆ S := fun x ⟨hxs, hxt⟩ ↦
      let ⟨a, ha, hax⟩ := (csInf_lt_iff hbdd₁ hne).mp hxs
      let ⟨b, hb, hxb⟩ := (lt_csSup_iff hbdd₂ hne).mp hxt
      hord a ha b hb ⟨hax.le, hxb.le⟩
    calc volume (Metric.thickening δ S)
        ≤ volume (Set.Ioo (sInf S - δ) (sSup S + δ)) := measure_mono hthick_sub
      _ = ENNReal.ofReal (sSup S - sInf S) + ENNReal.ofReal (2 * δ) := by
          rw [Real.volume_Ioo, show sSup S + δ - (sInf S - δ) = (sSup S - sInf S) + 2 * δ by ring]
          exact ENNReal.ofReal_add (sub_nonneg.mpr (csInf_le_csSup hne hbdd₁ hbdd₂)) (by positivity)
      _ ≤ volume S + ENNReal.ofReal (2 * δ) := by
          rw [← Real.volume_Ioo]; exact add_le_add (measure_mono hIoo_sub) le_rfl

/-- Uniform-in-`λ` `O(δ)` Lebesgue measure estimate for
`thickenedLevelSet (Set.Icc L₁ L₂) v m lam δ` for `C^m` profiles satisfying
`HasNonvanishingDerivUpTo` on `[L₁, L₂]`. -/
theorem exists_measure_thickenedLevelSet_Icc_le {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (Set.Icc L₁ L₂)) :
    ∃ C₀' δ₀ : ℝ, 0 < C₀' ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (thickenedLevelSet (Set.Icc L₁ L₂) v m lam δ) ≤ ENNReal.ofReal (C₀' * δ) := by
  obtain ⟨N, hN, y, hy0, hyN, hy_mono, hmono, _⟩ := exists_piecewise_strictMono_or_strictAnti hL hv
  have hcov := Icc_eq_iUnion_partition hN hy0 hyN hy_mono
  obtain ⟨C₀, δ₀, hC₀_pos, hδ₀_mem, hsub_bound⟩ := exists_measure_sublevelSet_Icc_le hL hv
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨(N : ℝ) * (C₀ + 2), δ₀, by positivity, hδ₀_mem, fun δ hδ lam ↦ ?_⟩
  let S : Fin N → Set ℝ := fun j ↦
    Set.Icc (y j.castSucc) (y j.succ) ∩ sublevelSet (Set.Icc L₁ L₂) v m lam δ
  have hsub_eq : sublevelSet (Set.Icc L₁ L₂) v m lam δ = ⋃ j : Fin N, S j := by
    ext z; simp only [S, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hz ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ (mem_sublevelSet_iff.mp hz).1)
      ⟨j, hj, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  have hthick_sub : thickenedLevelSet (Set.Icc L₁ L₂) v m lam δ ⊆
      ⋃ j : Fin N, Metric.thickening δ (S j) := by
    rw [thickenedLevelSet_eq_inter_thickening, hsub_eq, Metric.thickening_iUnion]
    exact Set.inter_subset_right
  have hS_bound : ∀ j : Fin N,
      volume (Metric.thickening δ (S j)) ≤ ENNReal.ofReal ((C₀ + 2) * δ) := fun j ↦ by
    have hord : ∀ a ∈ S j, ∀ b ∈ S j, Set.Icc a b ⊆ S j :=
      fun a ⟨haI, haS⟩ b ⟨hbI, hbS⟩ z ⟨haz, hzb⟩ ↦ by
        have hz_j : z ∈ Set.Icc (y j.castSucc) (y j.succ) := ⟨haI.1.trans haz, hzb.trans hbI.2⟩
        have hzI : z ∈ Set.Icc L₁ L₂ := hcov ▸ Set.mem_iUnion.mpr ⟨j, hz_j⟩
        have hva := abs_lt.mp (mem_sublevelSet_iff.mp haS).2
        have hvb := abs_lt.mp (mem_sublevelSet_iff.mp hbS).2
        refine ⟨hz_j, mem_sublevelSet_iff.mpr ⟨hzI, ?_⟩⟩
        rcases hmono j with hm | ha_anti
        · exact abs_lt.mpr ⟨by linarith [hm.monotoneOn haI hz_j haz],
            by linarith [hm.monotoneOn hz_j hbI hzb]⟩
        · exact abs_lt.mpr ⟨by linarith [ha_anti.antitoneOn hz_j hbI hzb],
            by linarith [ha_anti.antitoneOn haI hz_j haz]⟩
    have hSj_sub : S j ⊆ Set.Icc L₁ L₂ := fun _ hz ↦ (mem_sublevelSet_iff.mp hz.2).1
    exact (volume_thickening_ordConnected_le hSj_sub hord hδ.1).trans
      ((add_le_add ((measure_mono Set.inter_subset_right).trans (hsub_bound δ hδ lam)) le_rfl)
        |>.trans_eq (by rw [← ENNReal.ofReal_add (mul_nonneg hC₀_pos.le hδ.1.le)
          (mul_nonneg zero_le_two hδ.1.le)]; ring_nf))
  calc volume (thickenedLevelSet (Set.Icc L₁ L₂) v m lam δ)
      ≤ ∑ j : Fin N, volume (Metric.thickening δ (S j)) :=
        (measure_mono hthick_sub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin N, ENNReal.ofReal ((C₀ + 2) * δ) := Finset.sum_le_sum fun j _ ↦ hS_bound j
    _ = ENNReal.ofReal ((N : ℝ) * (C₀ + 2) * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]; ring_nf

/-- Uniform-in-`λ` `O(δ)` Lebesgue measure estimate for
`thickenedLevelSet (Set.Ioo L₁ L₂) v m lam δ` for `C^m` profiles satisfying
`HasNonvanishingDerivUpTo` on `closure (Set.Ioo L₁ L₂)`. -/
theorem exists_measure_thickenedLevelSet_Ioo_le {m : ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Set.Ioo L₁ L₂))) :
    ∃ C₀' δ₀ : ℝ, 0 < C₀' ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (thickenedLevelSet (Set.Ioo L₁ L₂) v m lam δ) ≤ ENNReal.ofReal (C₀' * δ) := by
  obtain ⟨C₀', δ₀, hC₀', hδ₀, hbound⟩ :=
    exists_measure_thickenedLevelSet_Icc_le hL (closure_Ioo hL.ne ▸ hv)
  refine ⟨C₀', δ₀, hC₀', hδ₀, fun δ hδ lam ↦ ?_⟩
  have hsub : sublevelSet (Set.Ioo L₁ L₂) v m lam δ ⊆ sublevelSet (Set.Icc L₁ L₂) v m lam δ :=
    fun _ hz ↦ mem_sublevelSet_iff.mpr ⟨Set.Ioo_subset_Icc_self (mem_sublevelSet_iff.mp hz).1,
      (mem_sublevelSet_iff.mp hz).2⟩
  exact (measure_mono fun _ hy ↦ mem_thickenedLevelSet_iff.mpr
    ⟨Set.Ioo_subset_Icc_self (mem_thickenedLevelSet_iff.mp hy).1,
      (Metric.infEDist_anti hsub).trans_lt (mem_thickenedLevelSet_iff.mp hy).2⟩).trans
    (hbound δ hδ lam)

end Papers.arxiv_2510_13097
