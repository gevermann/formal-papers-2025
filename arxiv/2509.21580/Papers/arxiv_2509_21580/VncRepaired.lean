/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Hadjisavvas, Felipe Lara,
   "Characterizations of Strongly Quasiconvex Functions", arXiv:2509.21580,
   https://arxiv.org/abs/2509.21580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21580/README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp

/-!
# Repaired Vladimirov–Nesterov–Chekanov Lemma

Formalization (under standard Lean axioms) of the repaired Vladimirov–Nesterov–Chekanov
differential inequality lemma discussed in Section 1 of Nicolas Hadjisavvas and Felipe Lara,
*Characterizations of Strongly Quasiconvex Functions* (`arXiv:2509.21580v1`,
`Had-Lara-2025.tex`, lines 149–190).

Replacing the endpoint comparison $g(u) \ge g(a)$ in the quoted lemma from `[VNC-2, p. 22]` with
the pairwise sublevel comparison $g(u) \ge g(v)$ for $u, v \in [0, a]$ and restricting the convex
combination parameter to $\lambda \in (0, 1)$ restores both quasiconvexity of $g$ on $[0, a]$ and
the integral estimate
$$g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$$
for every $a > 0$, every nonnegative Lebesgue-integrable function $\kappa$ on $[0, a]$, and every
absolutely continuous function $g$ on $[0, a]$ with $g(0) = 0$ and $g(a) \le 0$.

## Main declarations

* `vladimirov_nesterov_chekanov_lemma`: the repaired Vladimirov–Nesterov–Chekanov lemma
  establishing `QuasiconvexOn ℝ (Set.Icc 0 a) g` and
  $g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$ for all $\lambda \in (0, 1)$
  under the pairwise sublevel differential inequality at differentiability points of $g$.
* `vladimirov_nesterov_chekanov_lemma_of_forall`: specialization assuming the pairwise sublevel
  differential inequality at all points $u, v \in [0, a]$ with $g(v) \le g(u)$.
* `vladimirov_nesterov_chekanov_lemma_witness`: concrete intended-domain non-vacuity witness on
  $[0, 1]$ with $\kappa(t) = t$ and $g(t) = t(t - 1)$ jointly inhabiting all hypotheses and
  conclusions of `vladimirov_nesterov_chekanov_lemma`.

## Source correspondence

* `Had-Lara-2025.tex`, Section 1, Lemma 1 and discussion (lines 154–190): repaired in
  `vladimirov_nesterov_chekanov_lemma` and `vladimirov_nesterov_chekanov_lemma_of_forall`, with
  intended-domain witness `vladimirov_nesterov_chekanov_lemma_witness`.

## Formalization Notes

See `Papers/arxiv_2509_21580/VncCounterexample.lean` and `README.md#formalization-notes` for the
counterexamples showing why the unamended condition $g(u) \ge g(a)$ and parameter range
$\lambda \in \,]0, a[$ in the quoted Lemma 1 fail without the repair formalized here.
-/

public section

namespace Papers.arxiv_2509_21580

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

section RepairedLemmaHelpers

/-- Step 1 of the repaired Vladimirov–Nesterov–Chekanov lemma: the pairwise sublevel differential
inequality forces `g` to be quasiconvex on `[0, a]`. -/
private lemma vnc_quasiconvexOn {a : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_nonneg : ∀ t ∈ Icc 0 a, 0 ≤ κ t)
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a)
    (hderiv : ∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u →
      ∀ v ∈ Icc 0 a, g v ≤ g u → κ |u - v| * |u - v| ≤ deriv g u * (u - v)) :
    QuasiconvexOn ℝ (Icc 0 a) g := by
  have hg_cont : ContinuousOn g (Icc 0 a) := uIcc_of_le ha.le ▸ hg_ac.continuousOn
  have h_between : ∀ ⦃x⦄, x ∈ Icc 0 a → ∀ ⦃y⦄, y ∈ Icc 0 a → ∀ ⦃z⦄, z ∈ Ioo x y →
      g z ≤ max (g x) (g y) := by
    intro x hx y hy z hxz
    by_contra! hgt
    set M := max (g x) (g y)
    let S : Set ℝ := Icc x z ∩ g ⁻¹' Iic M
    have hxS : x ∈ S := ⟨⟨le_rfl, hxz.1.le⟩, le_max_left _ _⟩
    have hS_bdd : BddAbove S := ⟨z, fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S :=
      (hg_cont.mono (Icc_subset_Icc hx.1 (hxz.2.le.trans hy.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    set α := sSup S
    have hα_mem : α ∈ S := hS_closed.csSup_mem ⟨x, hxS⟩ hS_bdd
    have hgα : g α ≤ M := hα_mem.2
    have hαz : α < z := lt_of_le_of_ne hα_mem.1.2 fun heq ↦ by
      rw [heq] at hgα
      linarith
    have hM_lt : ∀ u ∈ Ioc α z, M < g u := by
      intro u hu
      by_contra! hle
      have huS : u ∈ S := ⟨⟨hα_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩
      exact hu.1.not_ge (le_csSup hS_bdd huS)
    have hsub : uIcc α z ⊆ uIcc 0 a := by
      rw [uIcc_of_le hαz.le, uIcc_of_le ha.le]
      exact Icc_subset_Icc (hx.1.trans hα_mem.1.1) (hxz.2.le.trans hy.2)
    have hg_αz : AbsolutelyContinuousOnInterval g α z := hg_ac.mono hsub
    have hzero_int : ∫ u in α..z, deriv g u = 0 := by
      rw [← intervalIntegral.integral_zero (a := α) (b := z)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg_αz.ae_differentiableAt, volume.ae_ne α, volume.ae_ne z]
        with u hdu _ huz hu_mem
      rw [uIoc_of_le hαz.le] at hu_mem
      have hu_oo : u ∈ Ioo α z := ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 huz⟩
      have hu_cc : u ∈ uIcc α z := uIoc_subset_uIcc (by rwa [uIoc_of_le hαz.le])
      have hdiff : DifferentiableAt ℝ g u := hdu hu_cc
      have hu0a : u ∈ Icc 0 a :=
        ⟨hx.1.trans (hα_mem.1.1.trans hu_oo.1.le), hu_oo.2.le.trans (hxz.2.le.trans hy.2)⟩
      have hMu : M < g u := hM_lt u ⟨hu_oo.1, hu_oo.2.le⟩
      have hpos_x : 0 ≤ deriv g u := by
        have hux : 0 < u - x := by linarith [hα_mem.1.1, hu_oo.1]
        have h1 := hderiv u hu0a hdiff x hx ((le_max_left _ _).trans hMu.le)
        rw [abs_of_pos hux] at h1
        have hκx : 0 ≤ κ (u - x) * (u - x) :=
          mul_nonneg (hκ_nonneg _ ⟨hux.le, by linarith [hx.1, hu0a.2]⟩) hux.le
        nlinarith
      have hneg_y : deriv g u ≤ 0 := by
        have hyu : 0 < y - u := by linarith [hu_oo.2, hxz.2]
        have h2 := hderiv u hu0a hdiff y hy ((le_max_right _ _).trans hMu.le)
        rw [abs_sub_comm, abs_of_pos hyu] at h2
        have hκy : 0 ≤ κ (y - u) * (y - u) :=
          mul_nonneg (hκ_nonneg _ ⟨hyu.le, by linarith [hu0a.1, hy.2]⟩) hyu.le
        nlinarith
      linarith
    have hftc := hg_αz.integral_deriv_eq_sub
    linarith
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Icc 0 a, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hp with rfl | hp'
  · have hq1 : q = 1 := by linarith
    simp [hq1]
  rcases eq_or_lt_of_le hq with rfl | hq'
  · have hp1 : p = 1 := by linarith
    simp [hp1]
  have hp_eq : p = 1 - q := by linarith only [hpq]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h1 : p * x + q * y - x = q * (y - x) := by rw [hp_eq]; ring
    have h2 : y - (p * x + q * y) = p * (y - x) := by
      have hq_eq : q = 1 - p := by linarith only [hpq]
      rw [hq_eq]; ring
    exact h_between hx hy
      ⟨by linarith only [h1, mul_pos hq' (sub_pos.mpr hxy)],
       by linarith only [h2, mul_pos hp' (sub_pos.mpr hxy)]⟩
  · have : p * x + q * x = x := by rw [hp_eq]; ring
    simp [this]
  · rw [max_comm]
    have h1 : p * x + q * y - y = p * (x - y) := by
      have hq_eq : q = 1 - p := by linarith only [hpq]
      rw [hq_eq]; ring
    have h2 : x - (p * x + q * y) = q * (x - y) := by rw [hp_eq]; ring
    exact h_between hy hx
      ⟨by linarith only [h1, mul_pos hp' (sub_pos.mpr hyx)],
       by linarith only [h2, mul_pos hq' (sub_pos.mpr hyx)]⟩

/-- Left-branch antitonicity of a quasiconvex function up to a minimizer `w`. -/
private lemma quasiconvexOn_antitoneOn_Icc {a w : ℝ} {g : ℝ → ℝ}
    (hqc : QuasiconvexOn ℝ (Icc 0 a) g) (hw : w ∈ Icc 0 a)
    (hmin : ∀ t ∈ Icc 0 a, g w ≤ g t) :
    AntitoneOn g (Icc 0 w) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases eq_or_lt_of_le ht₁.2 with rfl | hlt
  · have h2 : t₂ = t₁ := le_antisymm ht₂.2 h12
    simp [h2]
  · set θ := (w - t₂) / (w - t₁)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht₂.2) (sub_pos.mpr hlt).le
    have hθ1 : 0 ≤ 1 - θ := by
      have : 1 - θ = (t₂ - t₁) / (w - t₁) := by
        dsimp [θ]
        field_simp [(sub_pos.mpr hlt).ne']
        ring
      rw [this]
      exact div_nonneg (sub_nonneg.mpr h12) (sub_pos.mpr hlt).le
    have hcomb : θ • t₁ + (1 - θ) • w = t₂ := by
      simp only [smul_eq_mul, θ]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have ht₁' : t₁ ∈ Icc 0 a := ⟨ht₁.1, ht₁.2.trans hw.2⟩
    have hle := (quasiconvexOn_iff_le_max.mp hqc).2 ht₁' hw hθ0 hθ1 (add_sub_cancel θ 1)
    rw [hcomb, max_eq_left (hmin t₁ ht₁')] at hle
    exact hle

/-- Right-branch monotonicity of a quasiconvex function from a minimizer `w` onward. -/
private lemma quasiconvexOn_monotoneOn_Icc {a w : ℝ} {g : ℝ → ℝ}
    (hqc : QuasiconvexOn ℝ (Icc 0 a) g) (hw : w ∈ Icc 0 a)
    (hmin : ∀ t ∈ Icc 0 a, g w ≤ g t) :
    MonotoneOn g (Icc w a) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases eq_or_lt_of_le ht₂.1 with hweq | hlt
  · have h1 : t₁ = t₂ := le_antisymm h12 (hweq ▸ ht₁.1)
    simp [h1]
  · set θ := (t₂ - t₁) / (t₂ - w)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h12) (sub_pos.mpr hlt).le
    have hθ1 : 0 ≤ 1 - θ := by
      have : 1 - θ = (t₁ - w) / (t₂ - w) := by
        dsimp [θ]
        field_simp [(sub_pos.mpr hlt).ne']
        ring
      rw [this]
      exact div_nonneg (sub_nonneg.mpr ht₁.1) (sub_pos.mpr hlt).le
    have hcomb : θ • w + (1 - θ) • t₂ = t₁ := by
      simp only [smul_eq_mul, θ]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have ht₂' : t₂ ∈ Icc 0 a := ⟨hw.1.trans ht₂.1, ht₂.2⟩
    have hle := (quasiconvexOn_iff_le_max.mp hqc).2 hw ht₂' hθ0 hθ1 (add_sub_cancel θ 1)
    rw [hcomb, max_eq_right (hmin t₂ ht₂')] at hle
    exact hle

/-- Every value of a quasiconvex function on `[0, a]` with `g 0 = 0` and `g a ≤ 0` is nonpositive.
-/
private lemma quasiconvexOn_nonpos_of_endpoints {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hqc : QuasiconvexOn ℝ (Icc 0 a) g) (hg0 : g 0 = 0) (hga : g a ≤ 0) :
    ∀ t ∈ Icc 0 a, g t ≤ 0 := by
  intro t ht
  set θ := (a - t) / a
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.2) ha.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = t / a := by dsimp [θ]; field_simp [ha.ne']; ring
    rw [this]
    exact div_nonneg ht.1 ha.le
  have hcomb : θ • (0 : ℝ) + (1 - θ) • a = t := by
    simp only [smul_eq_mul, θ]
    field_simp [ha.ne']
    ring
  have hle := (quasiconvexOn_iff_le_max.mp hqc).2
    ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ hθ0 hθ1 (add_sub_cancel θ 1)
  rw [hcomb, hg0, max_eq_left hga] at hle
  exact hle

/-- Clamped chord-length parameter $\mathrm{clamp}_{[0, a]}(s) = \max(0, \min(s, a))$. -/
private def vncClamp (a s : ℝ) : ℝ :=
  max 0 (min s a)

private lemma vncClamp_mem_Icc {a : ℝ} (ha : 0 < a) (s : ℝ) : vncClamp a s ∈ Icc 0 a :=
  ⟨le_max_left _ _, max_le ha.le (min_le_right _ _)⟩

private lemma vncClamp_eq_self {a s : ℝ} (hs : s ∈ Icc 0 a) : vncClamp a s = s := by
  rw [vncClamp, min_eq_left hs.2, max_eq_right hs.1]

private lemma abs_vncClamp_sub_le (a s₁ s₂ : ℝ) :
    |vncClamp a s₁ - vncClamp a s₂| ≤ |s₁ - s₂| := by
  have hlip : LipschitzWith 1 (vncClamp a) :=
    LipschitzWith.const_max (LipschitzWith.id.min_const a) 0
  simpa [Real.dist_eq] using hlip.dist_le_mul s₁ s₂

/-- Admissible left-endpoint set $S_t = \{\xi \in [\max(0, w - t), \min(w, a - t)] \mid
g(\xi + t) \le g(\xi)\}$ for a chord of length $t \in [0, a]$. -/
private def vncChordSet (a w : ℝ) (g : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  Icc (max 0 (w - t)) (min w (a - t)) ∩ {ξ : ℝ | g (ξ + t) - g ξ ≤ 0}

/-- Left endpoint $x(s)$ of the sublevel chord of length $\mathrm{clamp}_{[0, a]}(s)$. -/
private noncomputable def vncChordLeft (a w : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (vncChordSet a w g (vncClamp a s))

/-- Right endpoint $u(s) = x(s) + \mathrm{clamp}_{[0, a]}(s)$ of the sublevel chord. -/
private noncomputable def vncChordRight (a w : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  vncChordLeft a w g s + vncClamp a s

private lemma vncChordSet_csSup_mem {a w : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 a)) (hg0 : g 0 = 0)
    (hg_nonpos : ∀ y ∈ Icc 0 a, g y ≤ 0)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y)
    {t : ℝ} (ht : t ∈ Icc 0 a) :
    sSup (vncChordSet a w g t) ∈ vncChordSet a w g t := by
  set L := max 0 (w - t)
  set R := min w (a - t)
  have hLR : L ≤ R := by
    simp only [L, R, le_min_iff, max_le_iff]
    exact ⟨⟨hw.1, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith [hw.2]⟩⟩
  have hL_mem : L ∈ vncChordSet a w g t := by
    refine ⟨⟨le_rfl, hLR⟩, ?_⟩
    simp only [mem_ofPred_eq, sub_nonpos, L]
    rcases le_total 0 (w - t) with hwt | hwt
    · rw [max_eq_right hwt, sub_add_cancel]
      exact hmin (w - t) ⟨hwt, by linarith [hw.2, ht.1]⟩
    · rw [max_eq_left hwt, zero_add, hg0]
      exact hg_nonpos t ht
  have hbdd : BddAbove (vncChordSet a w g t) := ⟨R, fun _ hξ ↦ hξ.1.2⟩
  have hsub1 : Icc L R ⊆ Icc 0 a := fun ξ hξ ↦
    ⟨(le_max_left 0 (w - t)).trans hξ.1, hξ.2.trans ((min_le_left w (a - t)).trans hw.2)⟩
  have hsub2 : MapsTo (fun ξ ↦ ξ + t) (Icc L R) (Icc 0 a) := fun ξ hξ ↦
    ⟨by linarith [le_max_left 0 (w - t), hξ.1, ht.1],
     by linarith [min_le_right w (a - t), hξ.2]⟩
  have hφ_cont : ContinuousOn (fun ξ ↦ g (ξ + t) - g ξ) (Icc L R) :=
    (hg_cont.comp (continuousOn_id.add continuousOn_const) hsub2).sub (hg_cont.mono hsub1)
  have hclosed : IsClosed (vncChordSet a w g t) :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  exact hclosed.csSup_mem ⟨L, hL_mem⟩ hbdd

private lemma vncChord_props {a w : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 a)) (hg0 : g 0 = 0)
    (hg_nonpos : ∀ y ∈ Icc 0 a, g y ≤ 0)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y) :
    (∀ s ∈ Icc 0 a, vncChordLeft a w g s ∈ Icc 0 w ∧
      vncChordRight a w g s ∈ Icc w a ∧
      vncChordRight a w g s = vncChordLeft a w g s + s ∧
      g (vncChordRight a w g s) ≤ g (vncChordLeft a w g s)) ∧
    vncChordLeft a w g 0 = w ∧ vncChordRight a w g 0 = w ∧
    vncChordLeft a w g a = 0 ∧ vncChordRight a w g a = a ∧
    (∀ s ∈ Icc 0 a, vncChordRight a w g s < a →
      g (vncChordRight a w g s) = g (vncChordLeft a w g s)) := by
  have hmem_s : ∀ s ∈ Icc 0 a, vncChordLeft a w g s ∈ vncChordSet a w g s := by
    intro s hs
    dsimp [vncChordLeft]
    rw [vncClamp_eq_self hs]
    exact vncChordSet_csSup_mem hg_cont hg0 hg_nonpos hw hmin hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨hL, hR⟩, hg_le⟩ := hmem_s s hs
    simp only [mem_ofPred_eq, sub_nonpos] at hg_le
    have hur : vncChordRight a w g s = vncChordLeft a w g s + s := by
      rw [vncChordRight, vncClamp_eq_self hs]
    refine ⟨⟨(le_max_left _ _).trans hL, hR.trans (min_le_left _ _)⟩,
      ⟨?_, ?_⟩, hur, hur ▸ hg_le⟩
    · rw [hur]; linarith [le_max_right 0 (w - s), hL]
    · rw [hur]; linarith [min_le_right w (a - s), hR]
  · obtain ⟨⟨hL, hR⟩, _⟩ := hmem_s 0 ⟨le_rfl, ha.le⟩
    have hLw : max 0 (w - 0) = w := by simp [hw.1]
    have hRw : min w (a - 0) = w := by simp [hw.2]
    linarith
  · obtain ⟨⟨hL, hR⟩, _⟩ := hmem_s 0 ⟨le_rfl, ha.le⟩
    rw [vncChordRight, vncClamp_eq_self ⟨le_rfl, ha.le⟩, add_zero]
    have hLw : max 0 (w - 0) = w := by simp [hw.1]
    have hRw : min w (a - 0) = w := by simp [hw.2]
    linarith
  · obtain ⟨⟨hL, hR⟩, _⟩ := hmem_s a ⟨ha.le, le_rfl⟩
    have hLa : max 0 (w - a) = 0 := max_eq_left (sub_nonpos.mpr hw.2)
    have hRa : min w (a - a) = 0 := by simp [hw.1]
    linarith
  · obtain ⟨⟨hL, hR⟩, _⟩ := hmem_s a ⟨ha.le, le_rfl⟩
    rw [vncChordRight, vncClamp_eq_self ⟨ha.le, le_rfl⟩]
    have hLa : max 0 (w - a) = 0 := max_eq_left (sub_nonpos.mpr hw.2)
    have hRa : min w (a - a) = 0 := by simp [hw.1]
    linarith
  · intro s hs hu_lt
    obtain ⟨⟨hL, hR⟩, hg_le⟩ := hmem_s s hs
    simp only [mem_ofPred_eq, sub_nonpos] at hg_le
    have hur : vncChordRight a w g s = vncChordLeft a w g s + s := by
      rw [vncChordRight, vncClamp_eq_self hs]
    rw [hur] at hu_lt ⊢
    refine le_antisymm hg_le ?_
    by_contra! hstrict
    set x₀ := vncChordLeft a w g s
    set R := min w (a - s)
    have hx₀w : x₀ < w := by
      refine lt_of_le_of_ne (hR.trans (min_le_left _ _)) fun hxw ↦ ?_
      have hws_mem : w + s ∈ Icc 0 a := ⟨by linarith [hw.1, hs.1], by linarith [hxw]⟩
      linarith [hmin (w + s) hws_mem, hxw ▸ hstrict]
    have hx₀R : x₀ < R := lt_min hx₀w (by linarith)
    have hbdd : BddAbove (vncChordSet a w g s) := ⟨R, fun _ hξ ↦ hξ.1.2⟩
    have hR_pos : 0 < g (R + s) - g R := by
      by_contra! hR_le
      have hR_mem : R ∈ vncChordSet a w g s := ⟨⟨hL.trans hR, le_rfl⟩, hR_le⟩
      have hR_le_x₀ : R ≤ x₀ := by
        dsimp only [x₀, vncChordLeft]
        rw [vncClamp_eq_self hs]
        exact le_csSup hbdd hR_mem
      linarith
    have hφ_cont : ContinuousOn (fun ξ ↦ g (ξ + s) - g ξ) (Icc x₀ R) := by
      have hs1 : Icc x₀ R ⊆ Icc 0 a := fun ξ hξ ↦
        ⟨(le_max_left 0 (w - s)).trans (hL.trans hξ.1),
         hξ.2.trans ((min_le_left w (a - s)).trans hw.2)⟩
      have hs2 : MapsTo (fun ξ ↦ ξ + s) (Icc x₀ R) (Icc 0 a) := fun ξ hξ ↦
        ⟨by linarith [(le_max_left 0 (w - s)).trans (hL.trans hξ.1), hs.1],
         by linarith [min_le_right w (a - s), hξ.2]⟩
      exact (hg_cont.comp (continuousOn_id.add continuousOn_const) hs2).sub (hg_cont.mono hs1)
    have h0_mem : (0 : ℝ) ∈ Icc (g (x₀ + s) - g x₀) (g (R + s) - g R) :=
      ⟨by linarith, hR_pos.le⟩
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := intermediate_value_Icc hx₀R.le hφ_cont h0_mem
    have hx₀_lt_ξ₁ : x₀ < ξ₁ := lt_of_le_of_ne hξ₁_mem.1 fun heq ↦ by linarith [heq ▸ hξ₁_eq]
    have hξ₁_in : ξ₁ ∈ vncChordSet a w g s :=
      ⟨⟨hL.trans hξ₁_mem.1, hξ₁_mem.2⟩, hξ₁_eq.le⟩
    have hξ₁_le : ξ₁ ≤ x₀ := by
      dsimp only [x₀, vncChordLeft]
      rw [vncClamp_eq_self hs]
      exact le_csSup hbdd hξ₁_in
    linarith

private lemma vncChord_lipschitz {a w : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 a)) (hg0 : g 0 = 0)
    (hg_nonpos : ∀ y ∈ Icc 0 a, g y ≤ 0)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y)
    (hanti_g : AntitoneOn g (Icc 0 w)) (hmono_g : MonotoneOn g (Icc w a)) :
    AntitoneOn (vncChordLeft a w g) (Icc 0 a) ∧
      MonotoneOn (vncChordRight a w g) (Icc 0 a) ∧
      LipschitzWith 1 (vncChordLeft a w g) ∧
      LipschitzWith 1 (vncChordRight a w g) := by
  have hstep : ∀ ⦃t₁⦄, t₁ ∈ Icc 0 a → ∀ ⦃t₂⦄, t₂ ∈ Icc 0 a → t₁ ≤ t₂ →
      sSup (vncChordSet a w g t₂) ≤ sSup (vncChordSet a w g t₁) ∧
      sSup (vncChordSet a w g t₁) - (t₂ - t₁) ≤ sSup (vncChordSet a w g t₂) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hm1 := vncChordSet_csSup_mem hg_cont hg0 hg_nonpos hw hmin ht₁
    have hm2 := vncChordSet_csSup_mem hg_cont hg0 hg_nonpos hw hmin ht₂
    have hb1 : BddAbove (vncChordSet a w g t₁) := ⟨min w (a - t₁), fun _ hξ ↦ hξ.1.2⟩
    have hb2 : BddAbove (vncChordSet a w g t₂) := ⟨min w (a - t₂), fun _ hξ ↦ hξ.1.2⟩
    constructor
    · refine csSup_le ⟨_, hm2⟩ fun ξ hξ ↦ ?_
      by_contra! hlt
      have hξ_Icc1 : ξ ∈ Icc (max 0 (w - t₁)) (min w (a - t₁)) :=
        ⟨hm1.1.1.trans hlt.le, hξ.1.2.trans (min_le_min le_rfl (by linarith))⟩
      have hgt1 : 0 < g (ξ + t₁) - g ξ := by
        by_contra! hle1
        exact hlt.not_ge (le_csSup hb1 ⟨hξ_Icc1, hle1⟩)
      have hξt₁ : ξ + t₁ ∈ Icc w a :=
        ⟨by linarith [le_max_right 0 (w - t₁), hξ_Icc1.1],
         by linarith [min_le_right w (a - t₁), hξ_Icc1.2]⟩
      have hξt₂ : ξ + t₂ ∈ Icc w a :=
        ⟨by linarith [le_max_right 0 (w - t₂), hξ.1.1],
         by linarith [min_le_right w (a - t₂), hξ.1.2]⟩
      have hmono12 := hmono_g hξt₁ hξt₂ (by linarith)
      have hle2 : g (ξ + t₂) - g ξ ≤ 0 := hξ.2
      linarith
    · set ξ₀ := sSup (vncChordSet a w g t₁) - (t₂ - t₁)
      rcases le_or_gt ξ₀ (max 0 (w - t₂)) with hleL | hgtL
      · exact hleL.trans hm2.1.1
      · refine le_csSup hb2 ⟨⟨hgtL.le, ?_⟩, ?_⟩
        · refine le_min ?_ ?_
          · linarith [hm1.1.2.trans (min_le_left w (a - t₁))]
          · linarith [hm1.1.2.trans (min_le_right w (a - t₁))]
        · simp only [mem_ofPred_eq, sub_nonpos]
          have hsum : ξ₀ + t₂ = sSup (vncChordSet a w g t₁) + t₁ := by dsimp [ξ₀]; ring
          rw [hsum]
          have hξ₀_mem : ξ₀ ∈ Icc 0 w :=
            ⟨(le_max_left 0 (w - t₂)).trans hgtL.le,
             by linarith [hm1.1.2.trans (min_le_left w (a - t₁))]⟩
          have hx₁_mem : sSup (vncChordSet a w g t₁) ∈ Icc 0 w :=
            ⟨(le_max_left 0 (w - t₁)).trans hm1.1.1, hm1.1.2.trans (min_le_left w (a - t₁))⟩
          have hg1 : g (sSup (vncChordSet a w g t₁) + t₁) ≤ g (sSup (vncChordSet a w g t₁)) := by
            have := hm1.2; simp only [mem_ofPred_eq, sub_nonpos] at this; exact this
          exact hg1.trans (hanti_g hξ₀_mem hx₁_mem (by dsimp [ξ₀]; linarith))
  have hanti_x : AntitoneOn (vncChordLeft a w g) (Icc 0 a) := by
    intro s₁ hs₁ s₂ hs₂ h12
    rw [vncChordLeft, vncChordLeft, vncClamp_eq_self hs₁, vncClamp_eq_self hs₂]
    exact (hstep hs₁ hs₂ h12).1
  have hmono_u : MonotoneOn (vncChordRight a w g) (Icc 0 a) := by
    intro s₁ hs₁ s₂ hs₂ h12
    rw [vncChordRight, vncChordRight, vncChordLeft, vncChordLeft,
      vncClamp_eq_self hs₁, vncClamp_eq_self hs₂]
    linarith [(hstep hs₁ hs₂ h12).2]
  have hlip_x : LipschitzWith 1 (vncChordLeft a w g) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, vncChordLeft]
    set t₁ := vncClamp a s₁
    set t₂ := vncClamp a s₂
    have ht₁ := vncClamp_mem_Icc ha s₁
    have ht₂ := vncClamp_mem_Icc ha s₂
    have h_abs : |sSup (vncChordSet a w g t₁) - sSup (vncChordSet a w g t₂)| ≤ |t₁ - t₂| := by
      rcases le_total t₁ t₂ with h12 | h21
      · obtain ⟨ha1, ha2⟩ := hstep ht₁ ht₂ h12
        rw [abs_of_nonneg (sub_nonneg.mpr ha1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith
      · obtain ⟨ha1, ha2⟩ := hstep ht₂ ht₁ h21
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha1), abs_of_nonneg (sub_nonneg.mpr h21)]
        linarith
    exact h_abs.trans (abs_vncClamp_sub_le a s₁ s₂)
  have hlip_u : LipschitzWith 1 (vncChordRight a w g) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, vncChordRight, vncChordLeft]
    set t₁ := vncClamp a s₁
    set t₂ := vncClamp a s₂
    have ht₁ := vncClamp_mem_Icc ha s₁
    have ht₂ := vncClamp_mem_Icc ha s₂
    have h_abs :
        |sSup (vncChordSet a w g t₁) + t₁ - (sSup (vncChordSet a w g t₂) + t₂)| ≤ |t₁ - t₂| := by
      rcases le_total t₁ t₂ with h12 | h21
      · obtain ⟨ha1, ha2⟩ := hstep ht₁ ht₂ h12
        rw [abs_sub_comm, abs_of_nonneg (by linarith),
          abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith
      · obtain ⟨ha1, ha2⟩ := hstep ht₂ ht₁ h21
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr h21)]
        linarith
    exact h_abs.trans (abs_vncClamp_sub_le a s₁ s₂)
  exact ⟨hanti_x, hmono_u, hlip_x, hlip_u⟩

/-- Pullback of almost-everywhere differentiability of `g` along a measurable, monotone,
absolutely continuous reparameterization `θ` at points with `0 < deriv θ s`. -/
private lemma ae_differentiableAt_comp_of_monotoneOn {a : ℝ} (ha : 0 < a) {g θ : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a)
    (hθ_meas : Measurable θ) (hθ_ac : AbsolutelyContinuousOnInterval θ 0 a)
    (hθ_mono : MonotoneOn θ (Icc 0 a)) (hmap : MapsTo θ (Icc 0 a) (Icc 0 a)) :
    ∀ᵐ s, s ∈ Icc 0 a → 0 < deriv θ s → DifferentiableAt ℝ g (θ s) := by
  let Iθ : Set ℝ := Icc (θ 0) (θ a)
  let N : Set ℝ := {y ∈ Iθ | ¬ DifferentiableAt ℝ g y}
  have hIθ_sub : Iθ ⊆ uIcc 0 a := by
    rw [uIcc_of_le ha.le]
    exact fun y hy ↦ ⟨(hmap ⟨le_rfl, ha.le⟩).1.trans hy.1, hy.2.trans (hmap ⟨ha.le, le_rfl⟩).2⟩
  have hN_vol : volume N = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hg_ac.ae_differentiableAt] with y hy hyN
    exact hyN.2 (hy (hIθ_sub hyN.1))
  have hN_rest : (volume.restrict Iθ) N = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s := Iθ) (μ := volume) N).trans_eq hN_vol)
  let B : Set ℝ := toMeasurable (volume.restrict Iθ) N
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable _ _
  have hNB : N ⊆ B := subset_toMeasurable _ _
  have hB_zero : (volume.restrict Iθ) B = 0 := by rw [measure_toMeasurable, hN_rest]
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (deriv θ s)
  have hmap_eq := hθ_ac.map_withDensity_deriv_of_monotoneOn ha.le hθ_mono
  have hpre_meas : MeasurableSet (θ ⁻¹' B) := hθ_meas hB_meas
  have hlint : ∫⁻ s in θ ⁻¹' B, f s ∂μ = 0 := by
    rw [← withDensity_apply f hpre_meas, ← Measure.map_apply hθ_meas hB_meas, hmap_eq]
    exact hB_zero
  have hf_ae : f =ᵐ[μ.restrict (θ ⁻¹' B)] 0 :=
    (lintegral_eq_zero_iff (measurable_deriv θ).ennreal_ofReal).mp hlint
  rw [EventuallyEq, ae_restrict_iff' hpre_meas, ae_restrict_iff' measurableSet_Icc] at hf_ae
  filter_upwards [hf_ae] with s hs hs_mem hpos
  by_contra hndiff
  have hθs_mem : θ s ∈ Iθ :=
    ⟨hθ_mono ⟨le_rfl, ha.le⟩ hs_mem hs_mem.1, hθ_mono hs_mem ⟨ha.le, le_rfl⟩ hs_mem.2⟩
  have hf0 : ENNReal.ofReal (deriv θ s) = 0 := hs hs_mem (hNB ⟨hθs_mem, hndiff⟩)
  linarith [ENNReal.ofReal_eq_zero.mp hf0]

/-- Antitone counterpart of `ae_differentiableAt_comp_of_monotoneOn`, deduced by reflecting the
parameter interval via $t \mapsto a - t$. -/
private lemma ae_differentiableAt_comp_of_antitoneOn {a : ℝ} (ha : 0 < a) {g θ : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a)
    (hθ_lip : LipschitzWith 1 θ)
    (hθ_anti : AntitoneOn θ (Icc 0 a)) (hmap : MapsTo θ (Icc 0 a) (Icc 0 a)) :
    ∀ᵐ s, s ∈ Icc 0 a → deriv θ s < 0 → DifferentiableAt ℝ g (θ s) := by
  let ψ : ℝ → ℝ := fun t ↦ θ (a - t)
  have hψ_lip : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    have hsub : (a - t₁) - (a - t₂) = -(t₁ - t₂) := by ring
    have hd := hθ_lip.dist_le_mul (a - t₁) (a - t₂)
    simpa only [ψ, NNReal.coe_one, one_mul, Real.dist_eq, hsub, abs_neg] using hd
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 a :=
    hψ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hψ_mono : MonotoneOn ψ (Icc 0 a) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    hθ_anti ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)
  have hψ_map : MapsTo ψ (Icc 0 a) (Icc 0 a) := fun t ht ↦
    hmap ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hae := ae_differentiableAt_comp_of_monotoneOn ha hg_ac
    hψ_lip.continuous.measurable hψ_ac hψ_mono hψ_map
  have hae_ref := (volume.measurePreserving_sub_left a).quasiMeasurePreserving.ae hae
  filter_upwards [hae_ref] with s hs hs_mem hneg
  have has_mem : a - s ∈ Icc 0 a := ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
  have hdψ : 0 < deriv ψ (a - s) := by
    dsimp [ψ]
    rw [deriv_comp_const_sub, sub_sub_cancel]
    linarith
  simpa [ψ, sub_sub_cancel] using hs has_mem hdψ

/-- Step 4 of the repaired Vladimirov–Nesterov–Chekanov lemma: integrating the almost-everywhere
chord derivative bound $\kappa(s) \le (g \circ u)'(s) + (g \circ x)'(s)$ over $[s_*, a]$ yields
$\int_{s_*}^a \kappa(s)\,ds \le g(a) - g(u(s_*)) - g(x(s_*))$. -/
private lemma vnc_integral_chord_tail_le {a w : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_int : IntegrableOn κ (Icc 0 a))
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0)
    (hg_nonpos : ∀ y ∈ Icc 0 a, g y ≤ 0)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y)
    (hanti_g : AntitoneOn g (Icc 0 w)) (hmono_g : MonotoneOn g (Icc w a))
    (hderiv : ∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u →
      ∀ v ∈ Icc 0 a, g v ≤ g u → κ |u - v| * |u - v| ≤ deriv g u * (u - v))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 a) :
    ∫ s in s₀..a, κ s ≤
      g a - g (vncChordRight a w g s₀) - g (vncChordLeft a w g s₀) := by
  have hg_cont : ContinuousOn g (Icc 0 a) := uIcc_of_le ha.le ▸ hg_ac.continuousOn
  obtain ⟨hprops, hx0, hu0, hxa, hua, heq_lt⟩ :=
    vncChord_props ha hg_cont hg0 hg_nonpos hw hmin
  obtain ⟨hanti_x, hmono_u, hlip_x, hlip_u⟩ :=
    vncChord_lipschitz ha hg_cont hg0 hg_nonpos hw hmin hanti_g hmono_g
  set x := vncChordLeft a w g
  set u := vncChordRight a w g
  have hx_ac : AbsolutelyContinuousOnInterval x 0 a :=
    hlip_x.lipschitzOnWith.absolutelyContinuousOnInterval
  have hu_ac : AbsolutelyContinuousOnInterval u 0 a :=
    hlip_u.lipschitzOnWith.absolutelyContinuousOnInterval
  have hx_map : MapsTo x (Icc 0 a) (Icc 0 a) := fun s hs ↦
    ⟨(hprops s hs).1.1, (hprops s hs).1.2.trans hw.2⟩
  have hu_map : MapsTo u (Icc 0 a) (Icc 0 a) := fun s hs ↦
    ⟨hw.1.trans (hprops s hs).2.1.1, (hprops s hs).2.1.2⟩
  have hgu_ac : AbsolutelyContinuousOnInterval (g ∘ u) 0 a :=
    hg_ac.comp_monotoneOn hu_ac (uIcc_of_le ha.le ▸ hmono_u)
      (by rw [uIcc_of_le ha.le]; exact hu_map)
  have hgx_ac : AbsolutelyContinuousOnInterval (g ∘ x) 0 a :=
    hg_ac.comp_antitoneOn hx_ac (uIcc_of_le ha.le ▸ hanti_x)
      (by rw [uIcc_of_le ha.le]; exact hx_map)
  have hae_gu := hg_ac.ae_deriv_comp_of_monotoneOn hu_ac ha.le hmono_u
    (uIcc_of_le ha.le ▸ hu_map)
  have hae_gx := hg_ac.ae_deriv_comp_of_antitoneOn hx_ac ha.le hanti_x
    (uIcc_of_le ha.le ▸ hx_map)
  have hae_diff_u := ae_differentiableAt_comp_of_monotoneOn ha hg_ac
    hlip_u.continuous.measurable hu_ac hmono_u hu_map
  have hae_diff_x := ae_differentiableAt_comp_of_antitoneOn ha hg_ac
    hlip_x hanti_x hx_map
  have hae_ineq : ∀ᵐ s ∂volume.restrict (Icc s₀ a),
      κ s ≤ deriv (g ∘ u) s + deriv (g ∘ x) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hx_ac.ae_differentiableAt, hu_ac.ae_differentiableAt,
      hae_gu, hae_gx, hae_diff_u, hae_diff_x, volume.ae_ne 0, volume.ae_ne a]
      with s hdx hdu hgu_ch hgx_ch hdiff_u hdiff_x hs_ne0 hs_nea hs_mem
    have hs0a : s ∈ Icc 0 a := ⟨hs₀.1.trans hs_mem.1, hs_mem.2⟩
    have hsuIcc : s ∈ uIcc 0 a := uIcc_of_le ha.le ▸ hs0a
    have hs_oo : s ∈ Ioo 0 a :=
      ⟨lt_of_le_of_ne hs0a.1 hs_ne0.symm, lt_of_le_of_ne hs0a.2 hs_nea⟩
    have hnhds : Icc 0 a ∈ 𝓝 s := Icc_mem_nhds hs_oo.1 hs_oo.2
    have hdx_s : DifferentiableAt ℝ x s := hdx hsuIcc
    have hdu_s : DifferentiableAt ℝ u s := hdu hsuIcc
    have hdu_nonneg : 0 ≤ deriv u s := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact hmono_u.derivWithin_nonneg
    have hdx_nonpos : deriv x s ≤ 0 := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact hanti_x.derivWithin_nonpos
    have hux_sum : deriv u s - deriv x s = 1 := by
      have heq_nhds : u =ᶠ[𝓝 s] fun t ↦ x t + t := by
        filter_upwards [hnhds] with t ht
        exact (hprops t ht).2.2.1
      have hd_add : HasDerivAt u (deriv x s + 1) s :=
        (hdx_s.hasDerivAt.add (hasDerivAt_id s)).congr_of_eventuallyEq heq_nhds
      linarith [hd_add.deriv]
    have hterm_u : κ s * deriv u s ≤ deriv (g ∘ u) s := by
      have hch : deriv (g ∘ u) s = deriv u s * deriv g (u s) := by
        simpa [smul_eq_mul] using hgu_ch hsuIcc
      rw [hch]
      rcases eq_or_lt_of_le hdu_nonneg with hdu0 | hdu_pos
      · simp [← hdu0]
      · have hus_lt_a : u s < a := by
          refine lt_of_le_of_ne (hu_map hs0a).2 fun hus_eq ↦ ?_
          have h1 : HasDerivWithinAt u (deriv u s) (Ici s) s := hdu_s.hasDerivAt.hasDerivWithinAt
          have h2 : HasDerivWithinAt u 0 (Ici s) s := by
            refine (hasDerivWithinAt_const s (Ici s) a).congr_of_eventuallyEq ?_ hus_eq
            filter_upwards [Icc_mem_nhdsGE hs_oo.2] with t ht
            exact le_antisymm (hu_map ⟨hs0a.1.trans ht.1, ht.2⟩).2
              (hus_eq ▸ hmono_u hs0a ⟨hs0a.1.trans ht.1, ht.2⟩ ht.1)
          have hd1 := h1.derivWithin (uniqueDiffWithinAt_Ici s)
          have hd2 := h2.derivWithin (uniqueDiffWithinAt_Ici s)
          linarith
        have hg_eq : g (u s) = g (x s) := heq_lt s hs0a hus_lt_a
        have hus_sub : u s - x s = s := by linarith [(hprops s hs0a).2.2.1]
        have hd_ineq := hderiv (u s) (hu_map hs0a) (hdiff_u hs0a hdu_pos)
          (x s) (hx_map hs0a) hg_eq.symm.le
        rw [hus_sub, abs_of_pos hs_oo.1] at hd_ineq
        have hκ_le : κ s ≤ deriv g (u s) := le_of_mul_le_mul_right hd_ineq hs_oo.1
        exact (mul_le_mul_of_nonneg_right hκ_le hdu_nonneg).trans_eq (mul_comm _ _)
    have hterm_x : κ s * (-deriv x s) ≤ deriv (g ∘ x) s := by
      have hch : deriv (g ∘ x) s = deriv x s * deriv g (x s) := by
        simpa [smul_eq_mul] using hgx_ch hsuIcc
      rw [hch]
      rcases eq_or_lt_of_le hdx_nonpos with hdx0 | hdx_neg
      · simp [hdx0]
      · have hxs_sub : x s - u s = -s := by linarith only [(hprops s hs0a).2.2.1]
        have hd_ineq := hderiv (x s) (hx_map hs0a) (hdiff_x hs0a hdx_neg)
          (u s) (hu_map hs0a) (hprops s hs0a).2.2.2
        rw [hxs_sub, abs_neg, abs_of_pos hs_oo.1] at hd_ineq
        have hκ_le : κ s ≤ -deriv g (x s) := by
          have : κ s * s ≤ (-deriv g (x s)) * s := by linarith only [hd_ineq]
          exact le_of_mul_le_mul_right this hs_oo.1
        calc κ s * (-deriv x s)
          _ ≤ (-deriv g (x s)) * (-deriv x s) :=
            mul_le_mul_of_nonneg_right hκ_le (neg_nonneg.mpr hdx_nonpos)
          _ = deriv x s * deriv g (x s) := by ring
    have hκ_comb : κ s * deriv u s + κ s * (-deriv x s) = κ s := by
      linear_combination κ s * hux_sum
    linarith only [hterm_u, hterm_x, hκ_comb]
  have hsub_s₀ : uIcc s₀ a ⊆ uIcc 0 a := by
    rw [uIcc_of_le hs₀.2, uIcc_of_le ha.le]
    exact Icc_subset_Icc hs₀.1 le_rfl
  have hgu_s₀ : AbsolutelyContinuousOnInterval (g ∘ u) s₀ a := hgu_ac.mono hsub_s₀
  have hgx_s₀ : AbsolutelyContinuousOnInterval (g ∘ x) s₀ a := hgx_ac.mono hsub_s₀
  have hκ_int_s₀ : IntervalIntegrable κ volume s₀ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.2).mpr
      (hκ_int.mono_set (Icc_subset_Icc hs₀.1 le_rfl))
  have hmono_int := intervalIntegral.integral_mono_ae_restrict hs₀.2 hκ_int_s₀
    (hgu_s₀.intervalIntegrable_deriv.add hgx_s₀.intervalIntegrable_deriv) hae_ineq
  rw [intervalIntegral.integral_add hgu_s₀.intervalIntegrable_deriv
      hgx_s₀.intervalIntegrable_deriv,
    hgu_s₀.integral_deriv_eq_sub, hgx_s₀.integral_deriv_eq_sub] at hmono_int
  simp only [Function.comp_apply] at hmono_int
  rw [hua, hxa, hg0] at hmono_int
  linarith only [hmono_int]

/-- Step 5a: final integral bound at `z = l * a` when `w ≤ z`. -/
private lemma vnc_bound_of_min_le {a w : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_int : IntegrableOn κ (Icc 0 a))
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) (hga : g a ≤ 0)
    (hqc : QuasiconvexOn ℝ (Icc 0 a) g)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y)
    (hderiv : ∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u →
      ∀ v ∈ Icc 0 a, g v ≤ g u → κ |u - v| * |u - v| ≤ deriv g u * (u - v))
    {l : ℝ} (hl : l ∈ Ioo 0 1) (hwz : w ≤ l * a) :
    g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t := by
  set z := l * a
  have hz0 : 0 < z := mul_pos hl.1 ha
  have hza : z < a := by simpa [z] using mul_lt_of_lt_one_left ha hl.2
  have hg_cont : ContinuousOn g (Icc 0 a) := uIcc_of_le ha.le ▸ hg_ac.continuousOn
  have hg_nonpos := quasiconvexOn_nonpos_of_endpoints ha hqc hg0 hga
  have hanti_g := quasiconvexOn_antitoneOn_Icc hqc hw hmin
  have hmono_g := quasiconvexOn_monotoneOn_Icc hqc hw hmin
  obtain ⟨hprops, _, hu0, _, hua, heq_lt⟩ := vncChord_props ha hg_cont hg0 hg_nonpos hw hmin
  obtain ⟨_, _, _, hlip_u⟩ :=
    vncChord_lipschitz ha hg_cont hg0 hg_nonpos hw hmin hanti_g hmono_g
  have hz_mem_u : z ∈ Icc (vncChordRight a w g 0) (vncChordRight a w g a) := by
    rw [hu0, hua]
    exact ⟨hwz, hza.le⟩
  obtain ⟨s₀, hs₀, hus₀⟩ :=
    intermediate_value_Icc ha.le hlip_u.continuous.continuousOn hz_mem_u
  have hg_xs₀ : g (vncChordLeft a w g s₀) = g z := by
    have := heq_lt s₀ hs₀ (hus₀.trans_lt hza)
    rw [hus₀] at this
    exact this.symm
  have hs₀_le_z : s₀ ≤ z := by
    have hx_nonneg : 0 ≤ vncChordLeft a w g s₀ := (hprops s₀ hs₀).1.1
    linarith [(hprops s₀ hs₀).2.2.1, hus₀]
  have hκ_int_0s₀ : IntervalIntegrable κ volume 0 s₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.1).mpr
      (hκ_int.mono_set (Icc_subset_Icc le_rfl hs₀.2))
  have hκ_int_s₀a : IntervalIntegrable κ volume s₀ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.2).mpr
      (hκ_int.mono_set (Icc_subset_Icc hs₀.1 le_rfl))
  have hhead : (a - z) * (∫ s in 0..s₀, κ s) ≤ s₀ * (g a - g z) := by
    have hg_za : AbsolutelyContinuousOnInterval g z a := by
      refine hg_ac.mono ?_
      rw [uIcc_of_le hza.le, uIcc_of_le ha.le]
      exact Icc_subset_Icc hz0.le le_rfl
    have hae_r : ∀ᵐ r ∂volume.restrict (Icc z a),
        (∫ s in 0..s₀, κ s) ≤ s₀ * deriv g r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hg_za.ae_differentiableAt, volume.ae_ne z, volume.ae_ne a]
        with r hdr hrz hra hr_mem
      have hr_oo : r ∈ Ioo z a :=
        ⟨lt_of_le_of_ne hr_mem.1 hrz.symm, lt_of_le_of_ne hr_mem.2 hra⟩
      have hdiff_r : DifferentiableAt ℝ g r := hdr (uIcc_of_le hza.le ▸ hr_mem)
      have hmono_s : ∫ s in 0..s₀, κ s ≤ ∫ _ in 0..s₀, deriv g r := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hs₀.1 hκ_int_0s₀
          intervalIntegrable_const fun s hs_oo ↦ ?_
        set v := r - s
        have hxs₀_lt_v : vncChordLeft a w g s₀ < v := by
          linarith [(hprops s₀ hs₀).2.2.1, hus₀, hr_oo.1, hs_oo.2]
        have hv_lt_r : v < r := by dsimp [v]; linarith [hs_oo.1]
        have hv_mem : v ∈ Icc 0 a :=
          ⟨((hprops s₀ hs₀).1.1).trans hxs₀_lt_v.le, hv_lt_r.le.trans hr_oo.2.le⟩
        have hgv_le : g v ≤ g r := by
          set θ := (r - v) / (r - vncChordLeft a w g s₀)
          have hden : 0 < r - vncChordLeft a w g s₀ := by linarith
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
          have hθ1 : 0 ≤ 1 - θ := by
            have : 1 - θ = (v - vncChordLeft a w g s₀) / (r - vncChordLeft a w g s₀) := by
              dsimp [θ]; field_simp [hden.ne']; ring
            rw [this]; exact div_nonneg (sub_nonneg.mpr hxs₀_lt_v.le) hden.le
          have hcomb : θ • vncChordLeft a w g s₀ + (1 - θ) • r = v := by
            simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
          have hxs₀_0a : vncChordLeft a w g s₀ ∈ Icc 0 a :=
            ⟨(hprops s₀ hs₀).1.1, (hprops s₀ hs₀).1.2.trans hw.2⟩
          have hr_0a : r ∈ Icc 0 a := ⟨hz0.le.trans hr_oo.1.le, hr_oo.2.le⟩
          have hq := (quasiconvexOn_iff_le_max.mp hqc).2 hxs₀_0a hr_0a hθ0 hθ1
            (add_sub_cancel θ 1)
          have hgz_gr : g z ≤ g r := hmono_g ⟨hwz, hza.le⟩ ⟨hwz.trans hr_oo.1.le, hr_oo.2.le⟩
            hr_oo.1.le
          rw [hcomb, hg_xs₀, max_eq_right hgz_gr] at hq
          exact hq
        have hd_ineq := hderiv r ⟨hz0.le.trans hr_oo.1.le, hr_oo.2.le⟩ hdiff_r v hv_mem hgv_le
        have hrs : r - v = s := by dsimp [v]; ring
        rw [hrs, abs_of_pos hs_oo.1] at hd_ineq
        exact le_of_mul_le_mul_right hd_ineq hs_oo.1
      simpa using hmono_s
    have hint_r := intervalIntegral.integral_mono_ae_restrict hza.le intervalIntegrable_const
      (hg_za.intervalIntegrable_deriv.const_mul s₀) hae_r
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, hg_za.integral_deriv_eq_sub] at hint_r
    exact hint_r
  have hgz_le_ga : g z ≤ g a := hmono_g ⟨hwz, hza.le⟩ ⟨hw.2, le_rfl⟩ hza.le
  have hhead' : (1 - l) * (∫ s in 0..s₀, κ s) ≤ l * (-g z) := by
    have ha_sub : a - z = (1 - l) * a := by dsimp [z]; ring
    have hmul1 : s₀ * (g a - g z) ≤ z * (g a - g z) :=
      mul_le_mul_of_nonneg_right hs₀_le_z (sub_nonneg.mpr hgz_le_ga)
    have hmul2 : z * (g a - g z) ≤ z * (-g z) :=
      mul_le_mul_of_nonneg_left (by linarith only [hga]) hz0.le
    have h1 : (1 - l) * (∫ s in 0..s₀, κ s) * a ≤ l * (-g z) * a := by
      have hz_eq : z = l * a := rfl
      calc (1 - l) * (∫ s in 0..s₀, κ s) * a
        _ = (a - z) * (∫ s in 0..s₀, κ s) := by rw [ha_sub]; ring
        _ ≤ s₀ * (g a - g z) := hhead
        _ ≤ z * (-g z) := hmul1.trans hmul2
        _ = l * (-g z) * a := by rw [hz_eq]; ring
    exact le_of_mul_le_mul_right h1 ha
  have htail := vnc_integral_chord_tail_le ha hκ_int hg_ac hg0 hg_nonpos hw hmin
    hanti_g hmono_g hderiv hs₀
  rw [hus₀, hg_xs₀] at htail
  have htail' : ∫ s in s₀..a, κ s ≤ 2 * (-g z) := by linarith only [htail, hga]
  have htotal : ∫ s in 0..a, κ s = (∫ s in 0..s₀, κ s) + ∫ s in s₀..a, κ s :=
    (intervalIntegral.integral_add_adjacent_intervals hκ_int_0s₀ hκ_int_s₀a).symm
  have hgz_nonpos : g z ≤ 0 := hg_nonpos z ⟨hz0.le, hza.le⟩
  have hquad : l * (2 - l) ≤ 1 := by
    have hsq : 0 ≤ (1 - l) ^ 2 := sq_nonneg (1 - l)
    have hid : l * (2 - l) + (1 - l) ^ 2 = 1 := by ring
    linarith only [hsq, hid]
  have hcomb1 := mul_le_mul_of_nonneg_left hhead' hl.1.le
  have hcomb2 := mul_le_mul_of_nonneg_left htail' (mul_nonneg hl.1.le (sub_pos.mpr hl.2).le)
  have hcomb3 := mul_le_mul_of_nonneg_right hquad (neg_nonneg.mpr hgz_nonpos)
  have halg : (-l * (1 - l)) * ((∫ s in 0..s₀, κ s) + ∫ s in s₀..a, κ s) =
      -(l * ((1 - l) * ∫ s in 0..s₀, κ s) + l * (1 - l) * ∫ s in s₀..a, κ s) := by ring
  have halg2 : l * (l * (-g z)) + l * (1 - l) * (2 * (-g z)) = l * (2 - l) * (-g z) := by ring
  rw [htotal, halg]
  linarith only [hcomb1, hcomb2, hcomb3, halg2]

/-- Step 5b: final integral bound at `z = l * a` when `z ≤ w`. -/
private lemma vnc_bound_of_le_min {a w : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_int : IntegrableOn κ (Icc 0 a))
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) (hga : g a ≤ 0)
    (hqc : QuasiconvexOn ℝ (Icc 0 a) g)
    (hw : w ∈ Icc 0 a) (hmin : ∀ y ∈ Icc 0 a, g w ≤ g y)
    (hderiv : ∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u →
      ∀ v ∈ Icc 0 a, g v ≤ g u → κ |u - v| * |u - v| ≤ deriv g u * (u - v))
    {l : ℝ} (hl : l ∈ Ioo 0 1) (hzw : l * a ≤ w) :
    g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t := by
  set z := l * a
  have hz0 : 0 < z := mul_pos hl.1 ha
  have hza : z < a := by simpa [z] using mul_lt_of_lt_one_left ha hl.2
  have hg_cont : ContinuousOn g (Icc 0 a) := uIcc_of_le ha.le ▸ hg_ac.continuousOn
  have hg_nonpos := quasiconvexOn_nonpos_of_endpoints ha hqc hg0 hga
  have hanti_g := quasiconvexOn_antitoneOn_Icc hqc hw hmin
  have hmono_g := quasiconvexOn_monotoneOn_Icc hqc hw hmin
  obtain ⟨hprops, hx0, _, hxa, _, heq_lt⟩ := vncChord_props ha hg_cont hg0 hg_nonpos hw hmin
  obtain ⟨_, _, hlip_x, _⟩ :=
    vncChord_lipschitz ha hg_cont hg0 hg_nonpos hw hmin hanti_g hmono_g
  have hz_mem_x : z ∈ Icc (vncChordLeft a w g a) (vncChordLeft a w g 0) := by
    rw [hxa, hx0]
    exact ⟨hz0.le, hzw⟩
  obtain ⟨s₀, hs₀, hxs₀⟩ :=
    intermediate_value_Icc' ha.le hlip_x.continuous.continuousOn hz_mem_x
  have hs₀_le : s₀ ≤ (1 - l) * a := by
    have hu_le_a : vncChordRight a w g s₀ ≤ a := (hprops s₀ hs₀).2.1.2
    have hur : vncChordRight a w g s₀ = z + s₀ := by
      rw [(hprops s₀ hs₀).2.2.1, hxs₀]
    dsimp [z] at hur
    linarith
  have hκ_int_0s₀ : IntervalIntegrable κ volume 0 s₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.1).mpr
      (hκ_int.mono_set (Icc_subset_Icc le_rfl hs₀.2))
  have hκ_int_s₀a : IntervalIntegrable κ volume s₀ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.2).mpr
      (hκ_int.mono_set (Icc_subset_Icc hs₀.1 le_rfl))
  have hhead : z * (∫ s in 0..s₀, κ s) ≤ s₀ * (-g z) := by
    have hg_0z : AbsolutelyContinuousOnInterval g 0 z := by
      refine hg_ac.mono ?_
      rw [uIcc_of_le hz0.le, uIcc_of_le ha.le]
      exact Icc_subset_Icc le_rfl hza.le
    have hae_r : ∀ᵐ r ∂volume.restrict (Icc 0 z),
        (∫ s in 0..s₀, κ s) ≤ (-s₀) * deriv g r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hg_0z.ae_differentiableAt, volume.ae_ne 0, volume.ae_ne z]
        with r hdr hr0 hrz hr_mem
      have hr_oo : r ∈ Ioo 0 z :=
        ⟨lt_of_le_of_ne hr_mem.1 hr0.symm, lt_of_le_of_ne hr_mem.2 hrz⟩
      have hdiff_r : DifferentiableAt ℝ g r := hdr (uIcc_of_le hz0.le ▸ hr_mem)
      have hmono_s : ∫ s in 0..s₀, κ s ≤ ∫ _ in 0..s₀, -deriv g r := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hs₀.1 hκ_int_0s₀
          intervalIntegrable_const fun s hs_oo ↦ ?_
        set v := r + s
        have hr_lt_v : r < v := by dsimp [v]; linarith [hs_oo.1]
        have hv_lt_u : v < vncChordRight a w g s₀ := by
          linarith [(hprops s₀ hs₀).2.2.1, hxs₀, hr_oo.2, hs_oo.2]
        have hv_mem : v ∈ Icc 0 a :=
          ⟨hr_oo.1.le.trans hr_lt_v.le, hv_lt_u.le.trans (hprops s₀ hs₀).2.1.2⟩
        have hgv_le : g v ≤ g r := by
          set θ := (vncChordRight a w g s₀ - v) / (vncChordRight a w g s₀ - r)
          have hden : 0 < vncChordRight a w g s₀ - r := by linarith
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hv_lt_u.le) hden.le
          have hθ1 : 0 ≤ 1 - θ := by
            have : 1 - θ = (v - r) / (vncChordRight a w g s₀ - r) := by
              dsimp [θ]; field_simp [hden.ne']; ring
            rw [this]; exact div_nonneg (sub_nonneg.mpr hr_lt_v.le) hden.le
          have hcomb : θ • r + (1 - θ) • vncChordRight a w g s₀ = v := by
            simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
          have hr_0a : r ∈ Icc 0 a := ⟨hr_oo.1.le, hr_oo.2.le.trans hza.le⟩
          have hus₀_0a : vncChordRight a w g s₀ ∈ Icc 0 a :=
            ⟨hw.1.trans (hprops s₀ hs₀).2.1.1, (hprops s₀ hs₀).2.1.2⟩
          have hq := (quasiconvexOn_iff_le_max.mp hqc).2 hr_0a hus₀_0a hθ0 hθ1
            (add_sub_cancel θ 1)
          have hgu_gr : g (vncChordRight a w g s₀) ≤ g r := by
            have h1 : g (vncChordRight a w g s₀) ≤ g z := hxs₀ ▸ (hprops s₀ hs₀).2.2.2
            have h2 : g z ≤ g r :=
              hanti_g ⟨hr_oo.1.le, hr_oo.2.le.trans hzw⟩ ⟨hz0.le, hzw⟩ hr_oo.2.le
            exact h1.trans h2
          rw [hcomb, max_eq_left hgu_gr] at hq
          exact hq
        have hd_ineq := hderiv r ⟨hr_oo.1.le, hr_oo.2.le.trans hza.le⟩ hdiff_r v hv_mem hgv_le
        have hrs : r - v = -s := by dsimp [v]; ring
        rw [hrs, abs_neg, abs_of_pos hs_oo.1] at hd_ineq
        have : κ s * s ≤ (-deriv g r) * s := by linarith
        exact le_of_mul_le_mul_right this hs_oo.1
      have : ∫ _ in 0..s₀, -deriv g r = (-s₀) * deriv g r := by simp
      linarith
    have hint_r := intervalIntegral.integral_mono_ae_restrict hz0.le intervalIntegrable_const
      (hg_0z.intervalIntegrable_deriv.const_mul (-s₀)) hae_r
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hg_0z.integral_deriv_eq_sub, hg0, sub_zero] at hint_r
    linarith
  have hgz_nonpos : g z ≤ 0 := hg_nonpos z ⟨hz0.le, hza.le⟩
  have hhead' : l * (∫ s in 0..s₀, κ s) ≤ (1 - l) * (-g z) := by
    have hmul : s₀ * (-g z) ≤ ((1 - l) * a) * (-g z) :=
      mul_le_mul_of_nonneg_right hs₀_le (neg_nonneg.mpr hgz_nonpos)
    have h1 : l * (∫ s in 0..s₀, κ s) * a ≤ (1 - l) * (-g z) * a := by
      have hz_eq : z = l * a := rfl
      calc l * (∫ s in 0..s₀, κ s) * a
        _ = z * (∫ s in 0..s₀, κ s) := by rw [hz_eq]; ring
        _ ≤ s₀ * (-g z) := hhead
        _ ≤ ((1 - l) * a) * (-g z) := hmul
        _ = (1 - l) * (-g z) * a := by ring
    exact le_of_mul_le_mul_right h1 ha
  have htail := vnc_integral_chord_tail_le ha hκ_int hg_ac hg0 hg_nonpos hw hmin
    hanti_g hmono_g hderiv hs₀
  have htail' : ∫ s in s₀..a, κ s ≤ 2 * (-g z) := by
    rw [hxs₀] at htail
    rcases eq_or_lt_of_le (hprops s₀ hs₀).2.1.2 with hu_eq_a | hu_lt_a
    · rw [hu_eq_a] at htail
      linarith only [htail, hgz_nonpos]
    · have hgu_eq : g (vncChordRight a w g s₀) = g z := by
        rw [heq_lt s₀ hs₀ hu_lt_a, hxs₀]
      rw [hgu_eq] at htail
      linarith only [htail, hga]
  have htotal : ∫ s in 0..a, κ s = (∫ s in 0..s₀, κ s) + ∫ s in s₀..a, κ s :=
    (intervalIntegral.integral_add_adjacent_intervals hκ_int_0s₀ hκ_int_s₀a).symm
  have hquad : 1 - l ^ 2 ≤ 1 := by
    have hsq : 0 ≤ l ^ 2 := sq_nonneg l
    linarith only [hsq]
  have hcomb1 := mul_le_mul_of_nonneg_left hhead' (sub_pos.mpr hl.2).le
  have hcomb2 := mul_le_mul_of_nonneg_left htail' (mul_nonneg hl.1.le (sub_pos.mpr hl.2).le)
  have hcomb3 := mul_le_mul_of_nonneg_right hquad (neg_nonneg.mpr hgz_nonpos)
  have halg : (-l * (1 - l)) * ((∫ s in 0..s₀, κ s) + ∫ s in s₀..a, κ s) =
      -((1 - l) * (l * ∫ s in 0..s₀, κ s) + l * (1 - l) * ∫ s in s₀..a, κ s) := by ring
  have halg2 : (1 - l) * ((1 - l) * (-g z)) + l * (1 - l) * (2 * (-g z)) =
      (1 - l ^ 2) * (-g z) := by ring
  rw [htotal, halg]
  linarith only [hcomb1, hcomb2, hcomb3, halg2]

end RepairedLemmaHelpers

/-- Repaired Vladimirov–Nesterov–Chekanov lemma: for $a > 0$, a nonnegative integrable modulus
$\kappa$ on $[0, a]$, and an absolutely continuous function $g : \mathbb{R} \to \mathbb{R}$ on
$[0, a]$ with $g(0) = 0$ and $g(a) \le 0$, if
$$\kappa(|u - v|)\,|u - v| \le g'(u)(u - v)$$
holds at every point $u \in [0, a]$ where $g$ is differentiable and every $v \in [0, a]$ with
$g(v) \le g(u)$, then $g$ is quasiconvex on $[0, a]$ and satisfies
$$g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$$
for all $\lambda \in (0, 1)$. Neither $\kappa(0) = 0$ nor $\kappa \not\equiv 0$ is needed. -/
theorem vladimirov_nesterov_chekanov_lemma {a : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_nonneg : ∀ t ∈ Icc 0 a, 0 ≤ κ t)
    (hκ_int : IntegrableOn κ (Icc 0 a))
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0) (hga : g a ≤ 0)
    (hderiv : ∀ u ∈ Icc 0 a, DifferentiableAt ℝ g u →
      ∀ v ∈ Icc 0 a, g v ≤ g u → κ |u - v| * |u - v| ≤ deriv g u * (u - v)) :
    QuasiconvexOn ℝ (Icc 0 a) g ∧
      ∀ l ∈ Ioo 0 1, g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t := by
  have hqc := vnc_quasiconvexOn ha hκ_nonneg hg_ac hderiv
  refine ⟨hqc, fun l hl ↦ ?_⟩
  have hg_cont : ContinuousOn g (Icc 0 a) := uIcc_of_le ha.le ▸ hg_ac.continuousOn
  obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) hg_cont
  rcases le_total w (l * a) with hwz | hzw
  · exact vnc_bound_of_min_le ha hκ_int hg_ac hg0 hga hqc hw hmin hderiv hl hwz
  · exact vnc_bound_of_le_min ha hκ_int hg_ac hg0 hga hqc hw hmin hderiv hl hzw

/-- Specialization of `vladimirov_nesterov_chekanov_lemma` when the pairwise sublevel differential
inequality is supplied unconditionally for all $u, v \in [0, a]$ with $g(v) \le g(u)$. -/
theorem vladimirov_nesterov_chekanov_lemma_of_forall {a : ℝ} (ha : 0 < a) {κ g : ℝ → ℝ}
    (hκ_nonneg : ∀ t ∈ Icc 0 a, 0 ≤ κ t)
    (hκ_int : IntegrableOn κ (Icc 0 a))
    (hg_ac : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0) (hga : g a ≤ 0)
    (hderiv : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, g v ≤ g u →
      κ |u - v| * |u - v| ≤ deriv g u * (u - v)) :
    QuasiconvexOn ℝ (Icc 0 a) g ∧
      ∀ l ∈ Ioo 0 1, g (l * a) ≤ -l * (1 - l) * ∫ t in 0..a, κ t :=
  vladimirov_nesterov_chekanov_lemma ha hκ_nonneg hκ_int hg_ac hg0 hga
    fun u hu _ v hv hgvu ↦ hderiv u hu v hv hgvu

/-- Intended-domain non-vacuity witness for `vladimirov_nesterov_chekanov_lemma` on `[0, 1]`
with $\kappa(t) = t$ and $g(t) = t(t - 1)$, showing all hypotheses hold jointly and concluding
quasiconvexity of $g$ on $[0, 1]$ and the integral bound on $(0, 1)$. -/
theorem vladimirov_nesterov_chekanov_lemma_witness :
    (0 : ℝ) < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t) ∧
      IntegrableOn (fun t : ℝ ↦ t) (Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t * (t - 1)) 0 1 ∧
      (fun t : ℝ ↦ t * (t - 1)) 0 = 0 ∧
      (fun t : ℝ ↦ t * (t - 1)) 1 ≤ 0 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t : ℝ ↦ t * (t - 1)) u →
        ∀ v ∈ Icc (0 : ℝ) 1, v * (v - 1) ≤ u * (u - 1) →
          |u - v| * |u - v| ≤ deriv (fun t : ℝ ↦ t * (t - 1)) u * (u - v)) ∧
      (QuasiconvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ t * (t - 1)) ∧
        ∀ l ∈ Ioo (0 : ℝ) 1, l * (l - 1) ≤ -l * (1 - l) * ∫ t in (0 : ℝ)..1, t) := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hκ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t := fun _ ht ↦ ht.1
  have hκ_int : IntegrableOn (fun t : ℝ ↦ t) (Icc 0 1) :=
    continuous_id.continuousOn.integrableOn_Icc
  have hg_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t * (t - 1)) 0 1 := by
    have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ t * (t - 1)) (uIcc 0 1) := by fun_prop
    exact hcd.absolutelyContinuousOnInterval
  have hg0 : (fun t : ℝ ↦ t * (t - 1)) 0 = 0 := by norm_num
  have hga : (fun t : ℝ ↦ t * (t - 1)) 1 ≤ 0 := by norm_num
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t : ℝ ↦ t * (t - 1)) u →
      ∀ v ∈ Icc (0 : ℝ) 1, v * (v - 1) ≤ u * (u - 1) →
        |u - v| * |u - v| ≤ deriv (fun t : ℝ ↦ t * (t - 1)) u * (u - v) := by
    intro u _ _ v _ hgvu
    have hdu : HasDerivAt (fun t : ℝ ↦ t * (t - 1)) (1 * (u - 1) + u * 1) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_id u).sub_const 1)
    rw [hdu.deriv, ← sq, sq_abs]
    linarith
  obtain ⟨hqc, hbound⟩ :=
    vladimirov_nesterov_chekanov_lemma ha hκ_nonneg hκ_int hg_ac hg0 hga hderiv
  refine ⟨ha, hκ_nonneg, hκ_int, hg_ac, hg0, hga, hderiv, hqc, fun l hl ↦ ?_⟩
  simpa only [mul_one] using hbound l hl

end Papers.arxiv_2509_21580
