/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Curvilinear Half-Strip Geometry and Characteristic Boundary Inverses

This module formalizes the planar curvilinear half-strip domain, its standing regularity and
subcharacteristic slope hypotheses, the characteristic boundary coordinates $\gamma_+$ and
$\gamma_-$, their global inverses $\Phi_+$ and $\Phi_-$, first and second derivative formulas, and
monotone epigraph characterizations in characteristic coordinates for `arXiv:2507.08859v1`.

## Main declarations

- `Papers.arxiv_2507_08859.openStrip`, `Papers.arxiv_2507_08859.closedStrip`: the open
  curvilinear half-strip
  $Q = \{(t, x) \in \mathbb{R}^2 : 0 < t \wedge \gamma(t) < x < l\}$ and its closed counterpart
  $\overline{Q} = \{(t, x) \in \mathbb{R}^2 : 0 \le t \wedge \gamma(t) \le x \le l\}$.
- `Papers.arxiv_2507_08859.isOpen_openStrip`, `Papers.arxiv_2507_08859.isClosed_closedStrip`,
  `Papers.arxiv_2507_08859.closure_openStrip_eq_closedStrip`,
  `Papers.arxiv_2507_08859.uniqueDiffOn_closedStrip`:
  topological and unique-differentiability properties of $Q$ and $\overline{Q}$.
- `Papers.arxiv_2507_08859.IsCurvilinearHalfStrip`: standing geometric and regularity assumptions
  on
  $(a, l, \gamma)$, together with concrete witnesses
  `Papers.arxiv_2507_08859.isCurvilinearHalfStrip_zero`
  and `Papers.arxiv_2507_08859.isCurvilinearHalfStrip_linear_neg`.
- `Papers.arxiv_2507_08859.gammaPlus`, `Papers.arxiv_2507_08859.gammaMinus`: characteristic
  boundary maps
  $\gamma_\pm(t) = \gamma(t) \pm a t$, strict monotonicity/antitonicity, sign bounds, and images.
- `Papers.arxiv_2507_08859.assertion_1_x_add_at_nonneg`,
  `Papers.arxiv_2507_08859.assertion_2_existsUnique_gammaPlus`,
  `Papers.arxiv_2507_08859.assertion_3_existsUnique_gammaMinus`,
  `Papers.arxiv_2507_08859.assertion_4_existsUnique_charPlus_inter`,
  `Papers.arxiv_2507_08859.assertion_5_existsUnique_charMinus_inter`: characteristic intersection
  results.
- `Papers.arxiv_2507_08859.phiPlus`, `Papers.arxiv_2507_08859.phiMinus`: characteristic boundary
  inverses
  $\Phi_+ : [0, \infty) \to [0, \infty)$ and $\Phi_- : (-\infty, 0] \to [0, \infty)$, their $C^1$
  and $C^2$ regularity, first and second derivative formulas, and characteristic epigraph bridges
  `Papers.arxiv_2507_08859.gamma_lt_charMid_iff` and
  `Papers.arxiv_2507_08859.gamma_le_charMid_iff`.

## Source correspondence

- Section 1 (p. 1, line 96): planar curvilinear half-strip $Q$ (`openStrip`) and $\overline{Q}$
  (`closedStrip`).
- Section 1, Eq. (4) (p. 1, lines 110–115) and Section 3 (p. 3, line 179, $\gamma(0) = 0$):
  standing boundary hypotheses (`IsCurvilinearHalfStrip`).
- Section 2, Assertions 1–5 (p. 2, lines 128–136): `assertion_1_x_add_at_nonneg`,
  `assertion_2_existsUnique_gammaPlus`, `assertion_3_existsUnique_gammaMinus`,
  `assertion_4_existsUnique_charPlus_inter`, `assertion_5_existsUnique_charMinus_inter`.
- Section 2, line 142 and Eqs. (6)–(7) (p. 2, lines 145–150): `gammaPlus`, `gammaMinus`, `phiPlus`,
  `phiMinus`, `derivWithin_phiMinus`, `derivWithin_derivWithin_phiMinus`, `derivWithin_phiPlus`,
  `derivWithin_derivWithin_phiPlus`, `strictMonoOn_phiPlus`, `strictAntiOn_phiMinus`.

## Formalization Notes

- Formalization note on Section 1, Eq. (4) (`arXiv:2507.08859v1`, p. 1): the initial condition
  interval $[0, l]$ at $t = 0$ in Eq. (2) and the characteristic reflection base point
  $(r_0 = 0, \gamma(r_0) = 0)$ in Section 3 (p. 3, line 179) require $\gamma(0) = 0$, which is also
  needed for Assertions 1–3 in Section 2; `IsCurvilinearHalfStrip` includes `γ 0 = 0` explicitly.
- Statement discrepancy in Section 2, Eq. (6) (`arXiv:2507.08859v1`, p. 2, line 147): Eq. (6) prints
  the domain of $\Phi_-$ as $t \in [0, \infty)$, whereas $\Phi_-$ is the inverse of
  $\gamma_- : [0, \infty) \to (-\infty, 0]$ (Assertion 3 and Eq. (15)), so its domain is
  $(-\infty, 0]$ (`Set.Iic 0`). The derivative and $C^1$/$C^2$ theorems for `phiMinus` are stated on
  `Set.Iic 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2507_08859

/-! ### 1. Planar curvilinear half-strip sets -/

/-- The open curvilinear half-strip
$Q = \{(t, x) \in \mathbb{R}^2 : 0 < t \wedge \gamma(t) < x \wedge x < l\}$. -/
def openStrip (l : ℝ) (γ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ γ p.1 < p.2 ∧ p.2 < l }

/-- The closed curvilinear half-strip
$\overline{Q} = \{(t, x) \in \mathbb{R}^2 : 0 \le t \wedge \gamma(t) \le x \wedge x \le l\}$. -/
def closedStrip (l : ℝ) (γ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l }

/-- Unfolding identity for `openStrip`. -/
theorem openStrip_def (l : ℝ) (γ : ℝ → ℝ) :
    openStrip l γ = { p | 0 < p.1 ∧ γ p.1 < p.2 ∧ p.2 < l } := rfl

/-- Unfolding identity for `closedStrip`. -/
theorem closedStrip_def (l : ℝ) (γ : ℝ → ℝ) :
    closedStrip l γ = { p | 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l } := rfl

/-- Pointwise membership characterization for `openStrip`. -/
@[simp, grind =]
theorem mem_openStrip {l : ℝ} {γ : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ openStrip l γ ↔ 0 < p.1 ∧ γ p.1 < p.2 ∧ p.2 < l := Iff.rfl

/-- Pointwise membership characterization for `closedStrip`. -/
@[simp, grind =]
theorem mem_closedStrip {l : ℝ} {γ : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ closedStrip l γ ↔ 0 ≤ p.1 ∧ γ p.1 ≤ p.2 ∧ p.2 ≤ l := Iff.rfl

/-- Every point of the open curvilinear half-strip lies in the closed curvilinear half-strip. -/
theorem openStrip_subset_closedStrip {l : ℝ} {γ : ℝ → ℝ} :
    openStrip l γ ⊆ closedStrip l γ :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- If $\gamma$ is continuous on $(0, \infty)$, then `openStrip l γ` is open in $\mathbb{R}^2$. -/
theorem isOpen_openStrip {l : ℝ} {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Set.Ioi 0)) :
    IsOpen (openStrip l γ) := by
  have hU : IsOpen (Prod.fst ⁻¹' Set.Ioi (0 : ℝ) : Set (ℝ × ℝ)) :=
    isOpen_Ioi.preimage continuous_fst
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - γ p.1) (Prod.fst ⁻¹' Set.Ioi 0) :=
    continuous_snd.continuousOn.sub (hγ.comp continuous_fst.continuousOn fun _ hp ↦ hp)
  convert (hsub.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))).inter
      ((isOpen_Iio (a := l)).preimage continuous_snd) using 1
  ext ⟨t, x⟩; simp [sub_pos, and_assoc]

/-- If $\gamma$ is continuous on $[0, \infty)$, then `openStrip l γ` is open in $\mathbb{R}^2$. -/
theorem isOpen_openStrip_of_continuousOn_Ici {l : ℝ} {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ici 0)) : IsOpen (openStrip l γ) :=
  isOpen_openStrip (hγ.mono Set.Ioi_subset_Ici_self)

/-- If $\gamma$ is continuous on $[0, \infty)$, then `closedStrip l γ` is closed in
$\mathbb{R}^2$. -/
theorem isClosed_closedStrip {l : ℝ} {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Set.Ici 0)) :
    IsClosed (closedStrip l γ) := by
  have hF : IsClosed (Prod.fst ⁻¹' Set.Ici (0 : ℝ) : Set (ℝ × ℝ)) :=
    isClosed_Ici.preimage continuous_fst
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - γ p.1) (Prod.fst ⁻¹' Set.Ici 0) :=
    continuous_snd.continuousOn.sub (hγ.comp continuous_fst.continuousOn fun _ hp ↦ hp)
  convert (hsub.preimage_isClosed_of_isClosed hF (isClosed_Ici (a := (0 : ℝ)))).inter
      ((isClosed_Iic (a := l)).preimage continuous_snd) using 1
  ext ⟨t, x⟩; simp [sub_nonneg, and_assoc]

/-- When $\gamma$ is continuous on $[0, \infty)$ and satisfies $\gamma(t) < l$ for all $t \ge 0$,
the topological closure of `openStrip l γ` equals `closedStrip l γ`. -/
theorem closure_openStrip_eq_closedStrip {l : ℝ} {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ici 0)) (hγl : ∀ t ∈ Set.Ici 0, γ t < l) :
    closure (openStrip l γ) = closedStrip l γ := by
  refine Subset.antisymm
    ((isClosed_closedStrip hγ).closure_subset_iff.2 openStrip_subset_closedStrip) fun ⟨t, x⟩ hp ↦ ?_
  have ht : 0 ≤ t := hp.1
  have hγx : γ t ≤ x := hp.2.1
  have hxl : x ≤ l := hp.2.2
  have hlt : γ t < l := hγl t ht
  have hlen : 0 < l - γ t := sub_pos.2 hlt
  set s : ℝ := (x - γ t) / (l - γ t)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hγx) hlen.le
  have hs1 : s ≤ 1 := (div_le_one hlen).2 (sub_le_sub_right hxl _)
  let tn : ℕ → ℝ := fun n ↦ t + 1 / ((n : ℝ) + 1)
  let εn : ℕ → ℝ := fun n ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)
  let sn : ℕ → ℝ := fun n ↦ (1 - εn n) * s + εn n * (1 / 2)
  let xn : ℕ → ℝ := fun n ↦ (1 - sn n) * γ (tn n) + sn n * l
  have htn_lim : Tendsto tn atTop (𝓝 t) := by
    simpa [tn] using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hεn_lim : Tendsto εn atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat
  have htn_Ici : ∀ n, tn n ∈ Set.Ici (0 : ℝ) := fun n ↦ by
    change 0 ≤ t + 1 / ((n : ℝ) + 1); positivity
  have hγ_lim : Tendsto (fun n ↦ γ (tn n)) atTop (𝓝 (γ t)) :=
    (hγ t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htn_lim, Eventually.of_forall htn_Ici⟩)
  have hsn_lim : Tendsto sn atTop (𝓝 s) := by
    simpa [sn] using (((tendsto_const_nhds.sub hεn_lim).mul tendsto_const_nhds).add
      (hεn_lim.mul tendsto_const_nhds) : Tendsto (fun n ↦ (1 - εn n) * s + εn n * (1 / 2))
        atTop (𝓝 ((1 - 0) * s + 0 * (1 / 2))))
  have hxn_lim : Tendsto xn atTop (𝓝 x) := by
    have hx_eq : (1 - s) * γ t + s * l = x := by
      have hne : l - γ t ≠ 0 := hlen.ne'
      dsimp [s]; field_simp [hne]; ring
    rw [← hx_eq]
    exact ((tendsto_const_nhds.sub hsn_lim).mul hγ_lim).add (hsn_lim.mul tendsto_const_nhds)
  refine mem_closure_of_tendsto (htn_lim.prodMk_nhds hxn_lim) ?_
  filter_upwards [(tendsto_order.1 hγ_lim).2 l hlt] with n hγn_lt
  have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hε0 : 0 < εn n := div_pos one_pos hden_pos
  have hε1 : εn n ≤ 1 / 2 := by
    dsimp [εn]; rw [div_le_div_iff₀ hden_pos two_pos]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsn0 : 0 < sn n := by
    have h1 : 0 ≤ (1 - εn n) * s := mul_nonneg (by linarith) hs0
    dsimp [sn]; linarith
  have hsn1 : sn n < 1 := by
    have h1 : (1 - εn n) * s ≤ 1 - εn n := mul_le_of_le_one_right (by linarith) hs1
    dsimp [sn]; linarith
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨by dsimp [tn]; linarith, by dsimp [xn]; nlinarith, by dsimp [xn]; nlinarith⟩

/-- Helper producing a tangent cone vector in $\mathbb{R}^2$ along $h \to 0^+$. -/
private lemma mem_tangentConeAt_nhdsGT {s : Set (ℝ × ℝ)} {p v : ℝ × ℝ} {d : ℝ → ℝ × ℝ}
    (hd1 : Tendsto (fun h ↦ (d h).1) (𝓝[>] 0) (𝓝 0))
    (hd2 : Tendsto (fun h ↦ (d h).2) (𝓝[>] 0) (𝓝 0))
    (hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ), p + d h ∈ s)
    (hlim : Tendsto (fun h : ℝ ↦ (h⁻¹ * (d h).1, h⁻¹ * (d h).2)) (𝓝[>] 0) (𝓝 v)) :
    v ∈ tangentConeAt ℝ s p := by
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) := by
    rw [← Prod.mk_zero_zero]; exact hd1.prodMk_nhds hd2
  exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun h ↦ h⁻¹) d hd0 hmem hlim

/-- If $\gamma$ is differentiable on $[0, \infty)$ and satisfies $\gamma(t) < l$ for all $t \ge 0$,
then `closedStrip l γ` has unique differentials everywhere on $\mathbb{R}^2$. -/
theorem uniqueDiffOn_closedStrip {l : ℝ} {γ : ℝ → ℝ}
    (hγ : DifferentiableOn ℝ γ (Set.Ici 0)) (hγl : ∀ t ∈ Set.Ici 0, γ t < l) :
    UniqueDiffOn ℝ (closedStrip l γ) := by
  intro ⟨t, x⟩ hp
  have ht : 0 ≤ t := hp.1
  have hγx : γ t ≤ x := hp.2.1
  have hxl : x ≤ l := hp.2.2
  have hlt : γ t < l := hγl t ht
  refine ⟨?_, subset_closure hp⟩
  have hid0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hvert : ((0 : ℝ), (1 : ℝ)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (closedStrip l γ) (t, x)) := by
    rcases lt_or_eq_of_le hxl with hxl_lt | hxl_eq
    · refine Submodule.subset_span (mem_tangentConeAt_nhdsGT (d := fun h ↦ (0, h))
        tendsto_const_nhds hid0 ?_ ?_)
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxl_lt)] with h hh
        exact ⟨by simpa using ht, by simp; linarith [hh.1], by simp; linarith [hh.2]⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp [inv_mul_cancel₀ hh.ne']
    · subst x
      have hneg : ((0 : ℝ), (-1 : ℝ)) ∈ tangentConeAt ℝ (closedStrip l γ) (t, l) := by
        refine mem_tangentConeAt_nhdsGT (d := fun h ↦ (0, -h)) tendsto_const_nhds
          (by simpa using hid0.neg) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with h hh
          exact ⟨by simpa using ht, by simp; linarith [hh.2], by simp; linarith [hh.1]⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp [inv_mul_cancel₀ hh.ne']
      simpa using Submodule.neg_mem _ (Submodule.subset_span hneg)
  have hhor : ∃ w : ℝ, ((1 : ℝ), w) ∈
      Submodule.span ℝ (tangentConeAt ℝ (closedStrip l γ) (t, x)) := by
    have hadd_Ioi : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hid0, by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); change t < t + h; linarith⟩
    have hIoi_sub : Set.Ioi t ⊆ Set.Ici 0 := fun s (hs : t < s) ↦ by change 0 ≤ s; linarith
    rcases eq_or_lt_of_le hγx with hγx_eq | hγx_lt
    · subst x
      refine ⟨derivWithin γ (Set.Ici 0) t, Submodule.subset_span ?_⟩
      have hd : HasDerivWithinAt γ (derivWithin γ (Set.Ici 0) t) (Set.Ioi t) t :=
        ((hγ t ht).hasDerivWithinAt).mono hIoi_sub
      have hslope : Tendsto (slope γ t) (𝓝[>] t) (𝓝 (derivWithin γ (Set.Ici 0) t)) :=
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd
      have hγ_cont : Tendsto (fun h ↦ γ (t + h) - γ t) (𝓝[>] 0) (𝓝 0) := by
        simpa [sub_self] using ((hd.continuousWithinAt.tendsto.comp hadd_Ioi).sub
          (tendsto_const_nhds (x := γ t)))
      refine mem_tangentConeAt_nhdsGT (d := fun h ↦ (h, γ (t + h) - γ t)) hid0 hγ_cont ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have hth : t + h ∈ Set.Ici (0 : ℝ) := by change 0 ≤ t + h; linarith
        exact ⟨hth, by simp, by simp [(hγl (t + h) hth).le]⟩
      · have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ * (γ (t + h) - γ t)) (𝓝[>] 0)
            (𝓝 (derivWithin γ (Set.Ici 0) t)) := by
          simpa [slope, Function.comp_def] using hslope.comp hadd_Ioi
        refine (tendsto_const_nhds.prodMk_nhds h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp [inv_mul_cancel₀ hh.ne']
    · refine ⟨0, Submodule.subset_span ?_⟩
      have hγ_lt_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), γ (t + h) < x :=
        (tendsto_order.1 (((hγ.continuousOn t ht).mono hIoi_sub).tendsto.comp hadd_Ioi)).2 x hγx_lt
      refine mem_tangentConeAt_nhdsGT (d := fun h ↦ (h, 0)) hid0 tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hγ_lt_ev] with h (hh : 0 < h) hγh
        exact ⟨by change 0 ≤ t + h; linarith, by simpa using hγh.le, by simpa using hxl⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp [inv_mul_cancel₀ hh.ne']
  rcases hhor with ⟨w, hw⟩
  have hspan_top : Submodule.span ℝ (tangentConeAt ℝ (closedStrip l γ) (t, x)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, v⟩ -
    have hlin : (u, v) = u • ((1 : ℝ), w) + (v - u * w) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hlin]
    exact Submodule.add_mem _ (Submodule.smul_mem _ u hw)
      (Submodule.smul_mem _ (v - u * w) hvert)
  rw [hspan_top]
  exact dense_univ

/-! ### 2. Standing curvilinear half-strip hypotheses -/

/-- Standing geometric and smoothness assumptions on the curvilinear half-strip parameters
$(a, l, \gamma)$: positive wave speed $a > 0$, positive upper endpoint $l > 0$, anchored left
boundary $\gamma(0) = 0$ of class $C^1([0, \infty))$ with subcharacteristic slope
$\gamma'(t) \in (-a, a)$ on $[0, \infty)$, characteristic divergence
$\lim_{t \to +\infty} (\gamma(t) \pm a t) = \pm \infty$, and non-intersection $\gamma(t) \ne l$ on
$[0, \infty)$. -/
structure IsCurvilinearHalfStrip (a l : ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Positivity of the wave propagation speed $a$. -/
  a_pos : 0 < a
  /-- Positivity of the right boundary coordinate $l$. -/
  l_pos : 0 < l
  /-- Left boundary starts at the origin at $t = 0$. -/
  gamma_zero : γ 0 = 0
  /-- Continuous differentiability of $\gamma$ on $[0, \infty)$. -/
  contDiffOn_gamma : ContDiffOn ℝ 1 γ (Set.Ici 0)
  /-- Strict subcharacteristic slope bound $\gamma'(t) \in (-a, a)$ on $[0, \infty)$. -/
  deriv_gamma_mem : ∀ t ∈ Set.Ici 0, derivWithin γ (Set.Ici 0) t ∈ Set.Ioo (-a) a
  /-- Forward characteristic boundary coordinate diverges to $+\infty$. -/
  tendsto_gammaPlus : Filter.Tendsto (fun t ↦ γ t + a * t) Filter.atTop Filter.atTop
  /-- Backward characteristic boundary coordinate diverges to $-\infty$. -/
  tendsto_gammaMinus : Filter.Tendsto (fun t ↦ γ t - a * t) Filter.atTop Filter.atBot
  /-- Left boundary curve $x = \gamma(t)$ never meets the upper boundary $x = l$ on
  $[0, \infty)$. -/
  gamma_ne_l : ∀ t ∈ Set.Ici 0, γ t ≠ l

/-- Equivalence unpacking all standing conditions of `IsCurvilinearHalfStrip`. -/
@[simp, grind =]
theorem isCurvilinearHalfStrip_iff {a l : ℝ} {γ : ℝ → ℝ} :
    IsCurvilinearHalfStrip a l γ ↔
      0 < a ∧ 0 < l ∧ γ 0 = 0 ∧ ContDiffOn ℝ 1 γ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, derivWithin γ (Set.Ici 0) t ∈ Set.Ioo (-a) a) ∧
        Filter.Tendsto (fun t ↦ γ t + a * t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ γ t - a * t) Filter.atTop Filter.atBot ∧
        (∀ t ∈ Set.Ici 0, γ t ≠ l) :=
  ⟨fun h ↦ ⟨h.a_pos, h.l_pos, h.gamma_zero, h.contDiffOn_gamma, h.deriv_gamma_mem,
      h.tendsto_gammaPlus, h.tendsto_gammaMinus, h.gamma_ne_l⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace IsCurvilinearHalfStrip

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Continuity of $\gamma$ on $[0, \infty)$ extracted from `IsCurvilinearHalfStrip`. -/
theorem continuousOn_gamma (h : IsCurvilinearHalfStrip a l γ) : ContinuousOn γ (Set.Ici 0) :=
  h.contDiffOn_gamma.continuousOn

/-- Differentiability of $\gamma$ on $[0, \infty)$ extracted from `IsCurvilinearHalfStrip`. -/
theorem differentiableOn_gamma (h : IsCurvilinearHalfStrip a l γ) :
    DifferentiableOn ℝ γ (Set.Ici 0) := h.contDiffOn_gamma.differentiableOn one_ne_zero

/-- Lower subcharacteristic derivative bound $-a < \gamma'(t)$ for $t \in [0, \infty)$. -/
theorem deriv_gamma_gt_neg_a (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    -a < derivWithin γ (Set.Ici 0) t := (h.deriv_gamma_mem t ht).1

/-- Upper subcharacteristic derivative bound $\gamma'(t) < a$ for $t \in [0, \infty)$. -/
theorem deriv_gamma_lt_a (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin γ (Set.Ici 0) t < a := (h.deriv_gamma_mem t ht).2

/-- Strict positivity $0 < a + \gamma'(t)$ for $t \in [0, \infty)$. -/
theorem a_add_deriv_gamma_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 < a + derivWithin γ (Set.Ici 0) t := by linarith [h.deriv_gamma_gt_neg_a ht]

/-- Strict positivity $0 < a - \gamma'(t)$ for $t \in [0, \infty)$. -/
theorem a_sub_deriv_gamma_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 < a - derivWithin γ (Set.Ici 0) t := by linarith [h.deriv_gamma_lt_a ht]

/-- Because $\gamma(0) = 0 < l$, $\gamma$ is continuous on $[0, \infty)$, and $\gamma(t) \ne l$
for all $t \ge 0$, the intermediate value theorem forces $\gamma(t) < l$ for all $t \ge 0$. -/
theorem gamma_lt_l (h : IsCurvilinearHalfStrip a l γ) : ∀ t ∈ Set.Ici 0, γ t < l := by
  intro t ht
  by_contra hnot; push Not at hnot
  obtain ⟨s, hs, hsl⟩ := intermediate_value_Icc ht
    (h.continuousOn_gamma.mono Set.Icc_subset_Ici_self)
    ⟨by linarith [h.gamma_zero, h.l_pos], hnot⟩
  exact h.gamma_ne_l s hs.1 hsl

/-- Openness of `openStrip l γ` under `IsCurvilinearHalfStrip`. -/
theorem isOpen_openStrip (h : IsCurvilinearHalfStrip a l γ) : IsOpen (openStrip l γ) :=
  isOpen_openStrip_of_continuousOn_Ici h.continuousOn_gamma

/-- Closedness of `closedStrip l γ` under `IsCurvilinearHalfStrip`. -/
theorem isClosed_closedStrip (h : IsCurvilinearHalfStrip a l γ) : IsClosed (closedStrip l γ) :=
  Papers.arxiv_2507_08859.isClosed_closedStrip h.continuousOn_gamma

/-- Closure identity $\overline{Q} = \mathrm{closure}(Q)$ under `IsCurvilinearHalfStrip`. -/
theorem closure_openStrip_eq (h : IsCurvilinearHalfStrip a l γ) :
    closure (openStrip l γ) = closedStrip l γ :=
  closure_openStrip_eq_closedStrip h.continuousOn_gamma h.gamma_lt_l

/-- Unique differentiability on $\overline{Q}$ under `IsCurvilinearHalfStrip`. -/
theorem uniqueDiffOn_closedStrip (h : IsCurvilinearHalfStrip a l γ) :
    UniqueDiffOn ℝ (closedStrip l γ) :=
  Papers.arxiv_2507_08859.uniqueDiffOn_closedStrip h.differentiableOn_gamma h.gamma_lt_l

end IsCurvilinearHalfStrip

/-- A straight half-strip $\gamma \equiv 0$ satisfies `IsCurvilinearHalfStrip a l (fun _ ↦ 0)` for
every $a > 0$ and $l > 0$. -/
theorem isCurvilinearHalfStrip_zero {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    IsCurvilinearHalfStrip a l (fun _ ↦ 0) where
  a_pos := ha
  l_pos := hl
  gamma_zero := rfl
  contDiffOn_gamma := contDiffOn_const
  deriv_gamma_mem t ht := by
    rw [(hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact ⟨neg_lt_zero.2 ha, ha⟩
  tendsto_gammaPlus := by simpa [zero_add] using tendsto_id.const_mul_atTop ha
  tendsto_gammaMinus := by
    simpa [zero_sub, neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha)
  gamma_ne_l _ _ := hl.ne

/-- A receding linear boundary $\gamma(t) = -c t$ with $0 \le c < a$ and $l > 0$ satisfies
`IsCurvilinearHalfStrip a l (fun t ↦ -c * t)`. -/
theorem isCurvilinearHalfStrip_linear_neg {a l c : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hc0 : 0 ≤ c) (hca : c < a) :
    IsCurvilinearHalfStrip a l (fun t ↦ -c * t) where
  a_pos := ha
  l_pos := hl
  gamma_zero := by ring
  contDiffOn_gamma := contDiffOn_const.mul contDiffOn_id
  deriv_gamma_mem t ht := by
    have hd : HasDerivWithinAt (fun s : ℝ ↦ -c * s) (-c) (Set.Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_mul (-c)
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact ⟨by linarith, by linarith⟩
  tendsto_gammaPlus := by
    have heq : (fun t : ℝ ↦ -c * t + a * t) = fun t ↦ (a - c) * t := by ext t; ring
    rw [heq]; exact tendsto_id.const_mul_atTop (sub_pos.2 hca)
  tendsto_gammaMinus := by
    have heq : (fun t : ℝ ↦ -c * t - a * t) = fun t ↦ (-c - a) * t := by ext t; ring
    rw [heq]; exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  gamma_ne_l t ht := by
    have hct : 0 ≤ c * t := mul_nonneg hc0 ht
    linarith

/-! ### 3. Characteristic boundary functions `gammaPlus` and `gammaMinus` -/

/-- The forward characteristic boundary function $\gamma_+(t) = \gamma(t) + a t$. -/
def gammaPlus (a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ := γ t + a * t

/-- The backward characteristic boundary function $\gamma_-(t) = \gamma(t) - a t$. -/
def gammaMinus (a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ := γ t - a * t

/-- Unfolding identity for `gammaPlus`. -/
theorem gammaPlus_def (a : ℝ) (γ : ℝ → ℝ) : gammaPlus a γ = fun t ↦ γ t + a * t := rfl

/-- Unfolding identity for `gammaMinus`. -/
theorem gammaMinus_def (a : ℝ) (γ : ℝ → ℝ) : gammaMinus a γ = fun t ↦ γ t - a * t := rfl

/-- Pointwise evaluation of `gammaPlus`. -/
@[simp, grind =]
theorem gammaPlus_apply (a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : gammaPlus a γ t = γ t + a * t := rfl

/-- Pointwise evaluation of `gammaMinus`. -/
@[simp, grind =]
theorem gammaMinus_apply (a : ℝ) (γ : ℝ → ℝ) (t : ℝ) : gammaMinus a γ t = γ t - a * t := rfl

section GammaPlusMinus

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- At $t = 0$, the forward characteristic boundary coordinate vanishes. -/
theorem gammaPlus_zero (h : IsCurvilinearHalfStrip a l γ) : gammaPlus a γ 0 = 0 := by
  simp [h.gamma_zero]

/-- At $t = 0$, the backward characteristic boundary coordinate vanishes. -/
theorem gammaMinus_zero (h : IsCurvilinearHalfStrip a l γ) : gammaMinus a γ 0 = 0 := by
  simp [h.gamma_zero]

/-- Derivative of `gammaPlus a γ` within $[0, \infty)$ at $t \in [0, \infty)$. -/
theorem hasDerivWithinAt_gammaPlus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ}
    (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (gammaPlus a γ) (derivWithin γ (Set.Ici 0) t + a) (Set.Ici 0) t :=
  (h.differentiableOn_gamma t ht).hasDerivWithinAt.add
    (by simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_mul a)

/-- Formula for `derivWithin (gammaPlus a γ) (Set.Ici 0) t` on $[0, \infty)$. -/
theorem derivWithin_gammaPlus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin (gammaPlus a γ) (Set.Ici 0) t = derivWithin γ (Set.Ici 0) t + a :=
  (hasDerivWithinAt_gammaPlus h ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Derivative of `gammaMinus a γ` within $[0, \infty)$ at $t \in [0, \infty)$. -/
theorem hasDerivWithinAt_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ}
    (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (gammaMinus a γ) (derivWithin γ (Set.Ici 0) t - a) (Set.Ici 0) t :=
  (h.differentiableOn_gamma t ht).hasDerivWithinAt.sub
    (by simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_mul a)

/-- Formula for `derivWithin (gammaMinus a γ) (Set.Ici 0) t` on $[0, \infty)$. -/
theorem derivWithin_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin (gammaMinus a γ) (Set.Ici 0) t = derivWithin γ (Set.Ici 0) t - a :=
  (hasDerivWithinAt_gammaMinus h ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of `gammaPlus a γ` on $[0, \infty)$. -/
theorem continuousOn_gammaPlus (h : IsCurvilinearHalfStrip a l γ) :
    ContinuousOn (gammaPlus a γ) (Set.Ici 0) :=
  h.continuousOn_gamma.add (continuousOn_const.mul continuousOn_id)

/-- Continuity of `gammaMinus a γ` on $[0, \infty)$. -/
theorem continuousOn_gammaMinus (h : IsCurvilinearHalfStrip a l γ) :
    ContinuousOn (gammaMinus a γ) (Set.Ici 0) :=
  h.continuousOn_gamma.sub (continuousOn_const.mul continuousOn_id)

/-- Forward characteristic boundary map $\gamma_+$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_gammaPlus (h : IsCurvilinearHalfStrip a l γ) :
    StrictMonoOn (gammaPlus a γ) (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuousOn_gammaPlus h)
    (fun _ ht ↦ (hasDerivWithinAt_gammaPlus h (interior_subset ht)).mono interior_subset)
    (fun _ ht ↦ by linarith [h.a_add_deriv_gamma_pos (interior_subset ht)])

/-- Backward characteristic boundary map $\gamma_-$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_gammaMinus (h : IsCurvilinearHalfStrip a l γ) :
    StrictAntiOn (gammaMinus a γ) (Set.Ici 0) := by
  have hneg : StrictMonoOn (fun t ↦ -gammaMinus a γ t) (Set.Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuousOn_gammaMinus h).neg
      (fun _ ht ↦ (hasDerivWithinAt_gammaMinus h (interior_subset ht)).neg.mono interior_subset)
      (fun _ ht ↦ by linarith [h.a_sub_deriv_gamma_pos (interior_subset ht)])
  exact fun _ hs _ ht hst ↦ neg_lt_neg_iff.1 (hneg hs ht hst)

/-- For $t > 0$, $\gamma_+(t) > 0$. -/
theorem gammaPlus_pos_of_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : 0 < t) :
    0 < gammaPlus a γ t := by
  rw [← gammaPlus_zero h]; exact strictMonoOn_gammaPlus h self_mem_Ici ht.le ht

/-- For $t \ge 0$, $\gamma_+(t) \ge 0$. -/
theorem gammaPlus_nonneg (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 ≤ gammaPlus a γ t := by
  rw [← gammaPlus_zero h]; exact (strictMonoOn_gammaPlus h).monotoneOn self_mem_Ici ht ht

/-- For $t > 0$, $\gamma_-(t) < 0$. -/
theorem gammaMinus_neg_of_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : 0 < t) :
    gammaMinus a γ t < 0 := by
  rw [← gammaMinus_zero h]; exact strictAntiOn_gammaMinus h self_mem_Ici ht.le ht

/-- For $t \ge 0$, $\gamma_-(t) \le 0$. -/
theorem gammaMinus_nonpos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    gammaMinus a γ t ≤ 0 := by
  rw [← gammaMinus_zero h]; exact (strictAntiOn_gammaMinus h).antitoneOn self_mem_Ici ht ht

/-- Subcharacteristic upper cone bound $\gamma(t) < a t$ for all $t > 0$. -/
theorem gamma_lt_mul_of_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : 0 < t) :
    γ t < a * t := sub_lt_zero.1 (gammaMinus_neg_of_pos h ht)

/-- Subcharacteristic lower cone bound $-a t < \gamma(t)$ for all $t > 0$. -/
theorem neg_mul_lt_gamma_of_pos (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : 0 < t) :
    -a * t < γ t := by have hpos : 0 < γ t + a * t := gammaPlus_pos_of_pos h ht; linarith

/-- The image of $[0, \infty)$ under $\gamma_+$ is $[0, \infty)$. -/
theorem image_gammaPlus_Ici (h : IsCurvilinearHalfStrip a l γ) :
    gammaPlus a γ '' Set.Ici 0 = Set.Ici 0 := by
  refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact gammaPlus_nonneg h ht) ?_
  simpa only [gammaPlus_zero h] using isPreconnected_Ici.intermediate_value_Ici
    (a := (0 : ℝ)) (l := atTop) self_mem_Ici (Filter.le_principal_iff.2 (Filter.mem_atTop 0))
    (continuousOn_gammaPlus h) h.tendsto_gammaPlus

/-- The image of $[0, \infty)$ under $\gamma_-$ is $(-\infty, 0]$. -/
theorem image_gammaMinus_Ici (h : IsCurvilinearHalfStrip a l γ) :
    gammaMinus a γ '' Set.Ici 0 = Set.Iic 0 := by
  refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact gammaMinus_nonpos h ht) ?_
  simpa only [gammaMinus_zero h] using isPreconnected_Ici.intermediate_value_Iic
    (a := (0 : ℝ)) (l := atTop) self_mem_Ici (Filter.le_principal_iff.2 (Filter.mem_atTop 0))
    (continuousOn_gammaMinus h) h.tendsto_gammaMinus

/-! ### 4. Characteristic intersection properties (Assertions 1–5) -/

/-- Strict positivity $0 < x_0 + a t_0$ for every interior point $p_0 = (t_0, x_0) \in Q$. -/
theorem assertion_1_x_add_at_pos (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ openStrip l γ) : 0 < p₀.2 + a * p₀.1 := by
  have hpos : 0 < γ p₀.1 + a * p₀.1 := gammaPlus_pos_of_pos h hp₀.1
  linarith [hp₀.2.1]

/-- Nonnegativity $0 \le x_0 + a t_0$ for every point $p_0 = (t_0, x_0) \in Q$. -/
theorem assertion_1_x_add_at_nonneg (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ openStrip l γ) : 0 ≤ p₀.2 + a * p₀.1 :=
  (assertion_1_x_add_at_pos h hp₀).le

/-- Nonnegativity $0 \le x_0 + a t_0$ for every point $p_0 = (t_0, x_0) \in \overline{Q}$. -/
theorem x_add_at_nonneg_of_mem_closedStrip (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ closedStrip l γ) : 0 ≤ p₀.2 + a * p₀.1 := by
  have hnn : 0 ≤ γ p₀.1 + a * p₀.1 := gammaPlus_nonneg h hp₀.1
  linarith [hp₀.2.1]

/-- Upper characteristic bound $x_0 - a t_0 \le l$ for every point
$p_0 = (t_0, x_0) \in \overline{Q}$. -/
theorem x_sub_at_le_l_of_mem_closedStrip (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ closedStrip l γ) : p₀.2 - a * p₀.1 ≤ l := by
  have hat : 0 ≤ a * p₀.1 := mul_nonneg h.a_pos.le hp₀.1
  linarith [hp₀.2.2]

/-- For every $\alpha \in [0, \infty)$, the equation $\gamma(t) + a t = \alpha$ has a unique
solution $t \in [0, \infty)$. -/
theorem assertion_2_existsUnique_gammaPlus (h : IsCurvilinearHalfStrip a l γ) {α : ℝ}
    (hα : α ∈ Set.Ici 0) : ∃! t : ℝ, t ∈ Set.Ici 0 ∧ γ t + a * t = α := by
  have hmem : α ∈ gammaPlus a γ '' Set.Ici 0 := by rwa [image_gammaPlus_Ici h]
  rcases hmem with ⟨t, ht, htα⟩
  exact ⟨t, ⟨ht, htα⟩, fun s ⟨hs, hsα⟩ ↦
    (strictMonoOn_gammaPlus h).injOn hs ht (hsα.trans htα.symm)⟩

/-- For every $\alpha \in (-\infty, 0]$, the equation $\gamma(t) - a t = \alpha$ has a unique
solution $t \in [0, \infty)$. -/
theorem assertion_3_existsUnique_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {α : ℝ}
    (hα : α ∈ Set.Iic 0) : ∃! t : ℝ, t ∈ Set.Ici 0 ∧ γ t - a * t = α := by
  have hmem : α ∈ gammaMinus a γ '' Set.Ici 0 := by rwa [image_gammaMinus_Ici h]
  rcases hmem with ⟨t, ht, htα⟩
  exact ⟨t, ⟨ht, htα⟩, fun s ⟨hs, hsα⟩ ↦
    (strictAntiOn_gammaMinus h).injOn hs ht (hsα.trans htα.symm)⟩

/-- For every $p_0 = (t_0, x_0) \in Q$, the boundary curve $(t, \gamma(t))$ ($t \ge 0$) intersects
the forward characteristic line $x + a t = x_0 + a t_0$ at a unique time $t \in [0, \infty)$. -/
theorem assertion_4_existsUnique_charPlus_inter (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ openStrip l γ) :
    ∃! t : ℝ, t ∈ Set.Ici 0 ∧ γ t + a * t = p₀.2 + a * p₀.1 :=
  assertion_2_existsUnique_gammaPlus h (assertion_1_x_add_at_nonneg h hp₀)

/-- For every $p_0 = (t_0, x_0) \in Q$ satisfying $x_0 - a t_0 \le 0$, the boundary curve
$(t, \gamma(t))$ ($t \ge 0$) intersects the backward characteristic line $x - a t = x_0 - a t_0$
at a unique time $t \in [0, \infty)$. -/
theorem assertion_5_existsUnique_charMinus_inter (h : IsCurvilinearHalfStrip a l γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ openStrip l γ) (hchar : p₀.2 - a * p₀.1 ≤ 0) :
    ∃! t : ℝ, t ∈ Set.Ici 0 ∧ γ t - a * t = p₀.2 - a * p₀.1 := by
  have hmem : p₀.2 - a * p₀.1 ∈ Set.Icc (gammaMinus a γ p₀.1) (gammaMinus a γ 0) :=
    ⟨by dsimp [gammaMinus]; linarith [hp₀.2.1], by simpa only [gammaMinus_zero h] using hchar⟩
  obtain ⟨t, htIcc, ht_eq⟩ := intermediate_value_Icc' hp₀.1.le
    ((continuousOn_gammaMinus h).mono Set.Icc_subset_Ici_self) hmem
  exact ⟨t, ⟨htIcc.1, ht_eq⟩, fun s ⟨hs, hs_eq⟩ ↦
    (strictAntiOn_gammaMinus h).injOn hs htIcc.1 (hs_eq.trans ht_eq.symm)⟩

end GammaPlusMinus

/-! ### 5. Characteristic boundary inverses `phiPlus` and `phiMinus` -/

/-- The inverse $\Phi_+$ of $\gamma_+ : [0, \infty) \to [0, \infty)$, defined via
`Function.invFunOn (gammaPlus a γ) (Set.Ici 0)`. -/
noncomputable def phiPlus (a : ℝ) (γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Function.invFunOn (gammaPlus a γ) (Set.Ici 0) z

/-- The inverse $\Phi_-$ of $\gamma_- : [0, \infty) \to (-\infty, 0]$, defined via
`Function.invFunOn (gammaMinus a γ) (Set.Ici 0)`. -/
noncomputable def phiMinus (a : ℝ) (γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Function.invFunOn (gammaMinus a γ) (Set.Ici 0) z

/-- Unfolding identity for `phiPlus`. -/
theorem phiPlus_def (a : ℝ) (γ : ℝ → ℝ) (z : ℝ) :
    phiPlus a γ z = Function.invFunOn (gammaPlus a γ) (Set.Ici 0) z := rfl

/-- Unfolding identity for `phiMinus`. -/
theorem phiMinus_def (a : ℝ) (γ : ℝ → ℝ) (z : ℝ) :
    phiMinus a γ z = Function.invFunOn (gammaMinus a γ) (Set.Ici 0) z := rfl

section PhiInverses

variable {a l : ℝ} {γ : ℝ → ℝ}

private lemma bijOn_gammaPlus (h : IsCurvilinearHalfStrip a l γ) :
    Set.BijOn (gammaPlus a γ) (Set.Ici 0) (Set.Ici 0) :=
  ⟨fun _ ht ↦ gammaPlus_nonneg h ht, (strictMonoOn_gammaPlus h).injOn, (image_gammaPlus_Ici h).ge⟩

private lemma bijOn_gammaMinus (h : IsCurvilinearHalfStrip a l γ) :
    Set.BijOn (gammaMinus a γ) (Set.Ici 0) (Set.Iic 0) :=
  ⟨fun _ ht ↦ gammaMinus_nonpos h ht, (strictAntiOn_gammaMinus h).injOn,
    (image_gammaMinus_Ici h).ge⟩

/-- For $z \in [0, \infty)$, $\Phi_+(z) \ge 0$. -/
theorem phiPlus_nonneg (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Ici 0) :
    0 ≤ phiPlus a γ z := (bijOn_gammaPlus h).surjOn.mapsTo_invFunOn hz

/-- Right-inverse identity $\gamma_+(\Phi_+(z)) = z$ for $z \in [0, \infty)$. -/
theorem gammaPlus_phiPlus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Ici 0) :
    gammaPlus a γ (phiPlus a γ z) = z := (bijOn_gammaPlus h).surjOn.rightInvOn_invFunOn hz

/-- Left-inverse identity $\Phi_+(\gamma_+(t)) = t$ for $t \in [0, \infty)$. -/
theorem phiPlus_gammaPlus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    phiPlus a γ (gammaPlus a γ t) = t := (bijOn_gammaPlus h).injOn.leftInvOn_invFunOn ht

/-- At $z = 0$, $\Phi_+(0) = 0$. -/
theorem phiPlus_zero (h : IsCurvilinearHalfStrip a l γ) : phiPlus a γ 0 = 0 := by
  simpa only [gammaPlus_zero h] using phiPlus_gammaPlus h (self_mem_Ici (a := (0 : ℝ)))

/-- Strict monotonicity of $\Phi_+$ on $[0, \infty)$. -/
theorem strictMonoOn_phiPlus (h : IsCurvilinearHalfStrip a l γ) :
    StrictMonoOn (phiPlus a γ) (Set.Ici 0) := fun _ hz₁ _ hz₂ hz ↦ by
  rw [← (strictMonoOn_gammaPlus h).lt_iff_lt (phiPlus_nonneg h hz₁) (phiPlus_nonneg h hz₂),
    gammaPlus_phiPlus h hz₁, gammaPlus_phiPlus h hz₂]; exact hz

/-- For $z > 0$, $\Phi_+(z) > 0$. -/
theorem phiPlus_pos_of_pos (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : 0 < z) :
    0 < phiPlus a γ z := by
  rw [← phiPlus_zero h]; exact strictMonoOn_phiPlus h self_mem_Ici hz.le hz

/-- For $z \in (-\infty, 0]$, $\Phi_-(z) \ge 0$. -/
theorem phiMinus_nonneg (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Iic 0) :
    0 ≤ phiMinus a γ z := (bijOn_gammaMinus h).surjOn.mapsTo_invFunOn hz

/-- Right-inverse identity $\gamma_-(\Phi_-(z)) = z$ for $z \in (-\infty, 0]$. -/
theorem gammaMinus_phiMinus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Iic 0) :
    gammaMinus a γ (phiMinus a γ z) = z := (bijOn_gammaMinus h).surjOn.rightInvOn_invFunOn hz

/-- Left-inverse identity $\Phi_-(\gamma_-(t)) = t$ for $t \in [0, \infty)$. -/
theorem phiMinus_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    phiMinus a γ (gammaMinus a γ t) = t := (bijOn_gammaMinus h).injOn.leftInvOn_invFunOn ht

/-- At $z = 0$, $\Phi_-(0) = 0$. -/
theorem phiMinus_zero (h : IsCurvilinearHalfStrip a l γ) : phiMinus a γ 0 = 0 := by
  simpa only [gammaMinus_zero h] using phiMinus_gammaMinus h (self_mem_Ici (a := (0 : ℝ)))

/-- Strict antitonicity of $\Phi_-$ on $(-\infty, 0]$. -/
theorem strictAntiOn_phiMinus (h : IsCurvilinearHalfStrip a l γ) :
    StrictAntiOn (phiMinus a γ) (Set.Iic 0) := fun _ hz₁ _ hz₂ hz ↦ by
  rw [← (strictAntiOn_gammaMinus h).lt_iff_gt (phiMinus_nonneg h hz₁) (phiMinus_nonneg h hz₂),
    gammaMinus_phiMinus h hz₁, gammaMinus_phiMinus h hz₂]; exact hz

/-- For $z < 0$, $\Phi_-(z) > 0$. -/
theorem phiMinus_pos_of_neg (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z < 0) :
    0 < phiMinus a γ z := by
  rw [← phiMinus_zero h]; exact strictAntiOn_phiMinus h hz.le self_mem_Iic hz

/-- Continuity of $\Phi_+$ on $[0, \infty)$. -/
theorem continuousOn_phiPlus (h : IsCurvilinearHalfStrip a l γ) :
    ContinuousOn (phiPlus a γ) (Set.Ici 0) := by
  let e : Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) :=
    ((strictMonoOn_gammaPlus h).orderIso (gammaPlus a γ) (Set.Ici 0)).trans
      (Set.orderIsoOfEq _ _ (image_gammaPlus_Ici h))
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Ici (0 : ℝ)).domRestrict (phiPlus a γ) = fun z ↦ (e.symm z : ℝ) := by
    ext ⟨z, hz⟩
    have hval : gammaPlus a γ (e.symm ⟨z, hz⟩ : ℝ) = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    exact (congrArg (phiPlus a γ) hval.symm).trans (phiPlus_gammaPlus h (e.symm ⟨z, hz⟩).2)
  rw [heq]
  exact continuous_subtype_val.comp e.symm.continuous

/-- Continuity of $\Phi_-$ on $(-\infty, 0]$. -/
theorem continuousOn_phiMinus (h : IsCurvilinearHalfStrip a l γ) :
    ContinuousOn (phiMinus a γ) (Set.Iic 0) := by
  have himg : (fun t ↦ -gammaMinus a γ t) '' Set.Ici 0 = Set.Ici 0 := by
    rw [show (fun t ↦ -gammaMinus a γ t) '' Set.Ici 0 = Neg.neg '' (gammaMinus a γ '' Set.Ici 0)
      from (Set.image_image _ _ _).symm, image_gammaMinus_Ici h]
    simp
  let e : Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) :=
    ((strictAntiOn_gammaMinus h).neg.orderIso (fun t ↦ -gammaMinus a γ t) (Set.Ici 0)).trans
      (Set.orderIsoOfEq _ _ himg)
  let negMap : Set.Iic (0 : ℝ) → Set.Ici (0 : ℝ) := fun z ↦ ⟨-z.1, neg_nonneg.2 z.2⟩
  have hneg_cont : Continuous negMap := Continuous.subtype_mk continuous_subtype_val.neg _
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Iic (0 : ℝ)).domRestrict (phiMinus a γ) = fun z ↦ (e.symm (negMap z) : ℝ) := by
    ext ⟨z, hz⟩
    have hval : -gammaMinus a γ (e.symm (negMap ⟨z, hz⟩) : ℝ) = -z :=
      congrArg Subtype.val (e.apply_symm_apply (negMap ⟨z, hz⟩))
    exact (congrArg (phiMinus a γ) (neg_inj.1 hval).symm).trans
      (phiMinus_gammaMinus h (e.symm (negMap ⟨z, hz⟩)).2)
  rw [heq]
  exact continuous_subtype_val.comp (e.symm.continuous.comp hneg_cont)

/-- Helper transferring a nonzero 1D `HasDerivWithinAt` on a local left inverse to
`HasDerivWithinAt` of the inverse map. -/
private lemma hasDerivWithinAt_of_invOn {f g : ℝ → ℝ} {s t : Set ℝ} {z d : ℝ}
    (hz : z ∈ s) (hd : d ≠ 0)
    (hg_cont : ContinuousWithinAt g s z) (hg_maps : MapsTo g s t)
    (hf : HasDerivWithinAt f d t (g z))
    (hfg : ∀ x ∈ s, f (g x) = x) :
    HasDerivWithinAt g (1 / d) s z := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd)
  have hf_fderiv : HasFDerivWithinAt f (e : ℝ →L[ℝ] ℝ) t (g z) := hf
  have hg_fderiv : HasFDerivWithinAt g (e.symm : ℝ →L[ℝ] ℝ) s z :=
    hf_fderiv.of_local_left_inverse (hg_cont.tendsto_nhdsWithin hg_maps) hz
      (eventually_nhdsWithin_of_forall hfg)
  convert hg_fderiv.hasDerivWithinAt using 1
  simp [e, one_div]

/-- Helper computing the second derivative of an inverse map whose first derivative on `s` equals
`w ↦ 1 / (γ' (g w) + c)`. -/
private lemma derivWithin_inv_second_formula {g : ℝ → ℝ} {s : Set ℝ} {c z : ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0))
    (hz : z ∈ s) (hg_maps : MapsTo g s (Set.Ici 0))
    (hd : derivWithin γ (Set.Ici 0) (g z) + c ≠ 0)
    (hg_deriv : HasDerivWithinAt g (1 / (derivWithin γ (Set.Ici 0) (g z) + c)) s z)
    (hg_eq : ∀ w ∈ s, derivWithin g s w = 1 / (derivWithin γ (Set.Ici 0) (g w) + c)) :
    derivWithin (derivWithin g s) s z =
      -derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (g z) /
        (derivWithin γ (Set.Ici 0) (g z) + c) ^ 3 := by
  have hγ'_c1 : ContDiffOn ℝ 1 (derivWithin γ (Set.Ici 0)) (Set.Ici 0) :=
    hγ2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd_γ' : HasDerivWithinAt (derivWithin γ (Set.Ici 0))
      (derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (g z)) (Set.Ici 0) (g z) :=
    (hγ'_c1.differentiableOn one_ne_zero (g z) (hg_maps hz)).hasDerivWithinAt
  have hd_inv : HasDerivWithinAt (fun w ↦ (derivWithin γ (Set.Ici 0) (g w) + c)⁻¹)
      (-(derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (g z) *
          (1 / (derivWithin γ (Set.Ici 0) (g z) + c))) /
        (derivWithin γ (Set.Ici 0) (g z) + c) ^ 2) s z :=
    ((hd_γ'.comp z hg_deriv hg_maps).add_const c).inv hd
  have hd_congr : HasDerivWithinAt (derivWithin g s)
      (-(derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (g z) *
          (1 / (derivWithin γ (Set.Ici 0) (g z) + c))) /
        (derivWithin γ (Set.Ici 0) (g z) + c) ^ 2) s z :=
    hd_inv.congr (fun w hw ↦ by simp [hg_eq w hw, one_div]) (by simp [hg_eq z hz, one_div])
  rw [hd_congr.derivWithin (hs z hz)]
  field_simp [hd]

/-- Helper establishing $C^1$ and $C^2$ regularity of an inverse map `g` on `s` from its
first-derivative formula `1 / (γ' (g z) + c)`. -/
private lemma contDiffOn_one_of_inv_deriv {g : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ1 : ContDiffOn ℝ 1 γ (Set.Ici 0))
    (hg_diff : DifferentiableOn ℝ g s) (hg_cont : ContinuousOn g s)
    (hg_maps : MapsTo g s (Set.Ici 0))
    (hd : ∀ z ∈ s, derivWithin γ (Set.Ici 0) (g z) + c ≠ 0)
    (hg_eq : ∀ z ∈ s, derivWithin g s z = 1 / (derivWithin γ (Set.Ici 0) (g z) + c)) :
    ContDiffOn ℝ 1 g s := by
  rw [contDiffOn_one_iff_derivWithin hs]
  refine ⟨hg_diff, ContinuousOn.congr ?_ hg_eq⟩
  have hγ' : ContinuousOn (derivWithin γ (Set.Ici 0)) (Set.Ici 0) :=
    hγ1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  exact continuousOn_const.div ((hγ'.comp hg_cont hg_maps).add continuousOn_const) hd

private lemma contDiffOn_two_of_inv_deriv {g : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0))
    (hg_c1 : ContDiffOn ℝ 1 g s) (hg_maps : MapsTo g s (Set.Ici 0))
    (hd : ∀ z ∈ s, derivWithin γ (Set.Ici 0) (g z) + c ≠ 0)
    (hg_eq : ∀ z ∈ s, derivWithin g s z = 1 / (derivWithin γ (Set.Ici 0) (g z) + c)) :
    ContDiffOn ℝ 2 g s := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  refine ⟨hg_c1.differentiableOn one_ne_zero, by simp, ContDiffOn.congr ?_ hg_eq⟩
  have hγ' : ContDiffOn ℝ 1 (derivWithin γ (Set.Ici 0)) (Set.Ici 0) :=
    hγ2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  exact contDiffOn_const.div ((hγ'.comp hg_c1 hg_maps).add contDiffOn_const) hd

/-- First derivative of $\Phi_-$ within $(-\infty, 0]$ at $z \in (-\infty, 0]$:
$\Phi_-'(z) = \frac{1}{\gamma'(\Phi_-(z)) - a}$. -/
theorem hasDerivWithinAt_phiMinus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ}
    (hz : z ∈ Set.Iic 0) :
    HasDerivWithinAt (phiMinus a γ)
      (1 / (derivWithin γ (Set.Ici 0) (phiMinus a γ z) - a)) (Set.Iic 0) z := by
  have ht : phiMinus a γ z ∈ Set.Ici 0 := phiMinus_nonneg h hz
  have hd : derivWithin γ (Set.Ici 0) (phiMinus a γ z) - a ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos ht]
  exact hasDerivWithinAt_of_invOn hz hd (continuousOn_phiMinus h z hz)
    (fun _ hw ↦ phiMinus_nonneg h hw) (hasDerivWithinAt_gammaMinus h ht)
    (fun _ hw ↦ gammaMinus_phiMinus h hw)

/-- Formula for `derivWithin (phiMinus a γ) (Set.Iic 0) z` on $(-\infty, 0]$. -/
theorem derivWithin_phiMinus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Iic 0) :
    derivWithin (phiMinus a γ) (Set.Iic 0) z =
      1 / (derivWithin γ (Set.Ici 0) (phiMinus a γ z) - a) :=
  (hasDerivWithinAt_phiMinus h hz).derivWithin (uniqueDiffOn_Iic 0 z hz)

/-- Continuous differentiability $\Phi_- \in C^1((-\infty, 0])$. -/
theorem contDiffOn_one_phiMinus (h : IsCurvilinearHalfStrip a l γ) :
    ContDiffOn ℝ 1 (phiMinus a γ) (Set.Iic 0) :=
  contDiffOn_one_of_inv_deriv (c := -a) (uniqueDiffOn_Iic 0) h.contDiffOn_gamma
    (fun _ hz ↦ (hasDerivWithinAt_phiMinus h hz).differentiableWithinAt)
    (continuousOn_phiMinus h) (fun _ hz ↦ phiMinus_nonneg h hz)
    (fun _ hz ↦ by linarith [h.a_sub_deriv_gamma_pos (phiMinus_nonneg h hz)])
    (fun _ hz ↦ by simpa only [sub_eq_add_neg] using derivWithin_phiMinus h hz)

/-- Second derivative formula for $\Phi_-$ on $(-\infty, 0]$ when $\gamma \in C^2([0, \infty))$:
$\Phi_-''(z) = -\frac{\gamma''(\Phi_-(z))}{(\gamma'(\Phi_-(z)) - a)^3}$. -/
theorem derivWithin_derivWithin_phiMinus (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0)) {z : ℝ} (hz : z ∈ Set.Iic 0) :
    derivWithin (derivWithin (phiMinus a γ) (Set.Iic 0)) (Set.Iic 0) z =
      -derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (phiMinus a γ z) /
        (derivWithin γ (Set.Ici 0) (phiMinus a γ z) - a) ^ 3 := by
  have hd : derivWithin γ (Set.Ici 0) (phiMinus a γ z) + (-a) ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos (phiMinus_nonneg h hz)]
  simpa only [sub_eq_add_neg] using derivWithin_inv_second_formula (uniqueDiffOn_Iic 0) hγ2 hz
    (fun _ hw ↦ phiMinus_nonneg h hw) hd
    (by simpa only [sub_eq_add_neg] using hasDerivWithinAt_phiMinus h hz)
    (fun _ hw ↦ by simpa only [sub_eq_add_neg] using derivWithin_phiMinus h hw)

/-- Twice continuous differentiability $\Phi_- \in C^2((-\infty, 0])$ when
$\gamma \in C^2([0, \infty))$. -/
theorem contDiffOn_two_phiMinus (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0)) :
    ContDiffOn ℝ 2 (phiMinus a γ) (Set.Iic 0) :=
  contDiffOn_two_of_inv_deriv (c := -a) (uniqueDiffOn_Iic 0) hγ2
    (contDiffOn_one_phiMinus h) (fun _ hz ↦ phiMinus_nonneg h hz)
    (fun _ hz ↦ by linarith [h.a_sub_deriv_gamma_pos (phiMinus_nonneg h hz)])
    (fun _ hz ↦ by simpa only [sub_eq_add_neg] using derivWithin_phiMinus h hz)

/-- First derivative of $\Phi_+$ within $[0, \infty)$ at $z \in [0, \infty)$:
$\Phi_+'(z) = \frac{1}{\gamma'(\Phi_+(z)) + a}$. -/
theorem hasDerivWithinAt_phiPlus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ}
    (hz : z ∈ Set.Ici 0) :
    HasDerivWithinAt (phiPlus a γ)
      (1 / (derivWithin γ (Set.Ici 0) (phiPlus a γ z) + a)) (Set.Ici 0) z := by
  have ht : phiPlus a γ z ∈ Set.Ici 0 := phiPlus_nonneg h hz
  have hd : derivWithin γ (Set.Ici 0) (phiPlus a γ z) + a ≠ 0 := by
    linarith [h.a_add_deriv_gamma_pos ht]
  exact hasDerivWithinAt_of_invOn hz hd (continuousOn_phiPlus h z hz)
    (fun _ hw ↦ phiPlus_nonneg h hw) (hasDerivWithinAt_gammaPlus h ht)
    (fun _ hw ↦ gammaPlus_phiPlus h hw)

/-- Formula for `derivWithin (phiPlus a γ) (Set.Ici 0) z` on $[0, \infty)$. -/
theorem derivWithin_phiPlus (h : IsCurvilinearHalfStrip a l γ) {z : ℝ} (hz : z ∈ Set.Ici 0) :
    derivWithin (phiPlus a γ) (Set.Ici 0) z =
      1 / (derivWithin γ (Set.Ici 0) (phiPlus a γ z) + a) :=
  (hasDerivWithinAt_phiPlus h hz).derivWithin (uniqueDiffOn_Ici 0 z hz)

/-- Continuous differentiability $\Phi_+ \in C^1([0, \infty))$. -/
theorem contDiffOn_one_phiPlus (h : IsCurvilinearHalfStrip a l γ) :
    ContDiffOn ℝ 1 (phiPlus a γ) (Set.Ici 0) :=
  contDiffOn_one_of_inv_deriv (uniqueDiffOn_Ici 0) h.contDiffOn_gamma
    (fun _ hz ↦ (hasDerivWithinAt_phiPlus h hz).differentiableWithinAt)
    (continuousOn_phiPlus h) (fun _ hz ↦ phiPlus_nonneg h hz)
    (fun _ hz ↦ by linarith [h.a_add_deriv_gamma_pos (phiPlus_nonneg h hz)])
    (fun _ hz ↦ derivWithin_phiPlus h hz)

/-- Second derivative formula for $\Phi_+$ on $[0, \infty)$ when $\gamma \in C^2([0, \infty))$:
$\Phi_+''(z) = -\frac{\gamma''(\Phi_+(z))}{(\gamma'(\Phi_+(z)) + a)^3}$. -/
theorem derivWithin_derivWithin_phiPlus (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0)) {z : ℝ} (hz : z ∈ Set.Ici 0) :
    derivWithin (derivWithin (phiPlus a γ) (Set.Ici 0)) (Set.Ici 0) z =
      -derivWithin (derivWithin γ (Set.Ici 0)) (Set.Ici 0) (phiPlus a γ z) /
        (derivWithin γ (Set.Ici 0) (phiPlus a γ z) + a) ^ 3 :=
  derivWithin_inv_second_formula (uniqueDiffOn_Ici 0) hγ2 hz
    (fun _ hw ↦ phiPlus_nonneg h hw)
    (by linarith [h.a_add_deriv_gamma_pos (phiPlus_nonneg h hz)])
    (hasDerivWithinAt_phiPlus h hz) (fun _ hw ↦ derivWithin_phiPlus h hw)

/-- Twice continuous differentiability $\Phi_+ \in C^2([0, \infty))$ when
$\gamma \in C^2([0, \infty))$. -/
theorem contDiffOn_two_phiPlus (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Set.Ici 0)) :
    ContDiffOn ℝ 2 (phiPlus a γ) (Set.Ici 0) :=
  contDiffOn_two_of_inv_deriv (uniqueDiffOn_Ici 0) hγ2
    (contDiffOn_one_phiPlus h) (fun _ hz ↦ phiPlus_nonneg h hz)
    (fun _ hz ↦ by linarith [h.a_add_deriv_gamma_pos (phiPlus_nonneg h hz)])
    (fun _ hz ↦ derivWithin_phiPlus h hz)

/-! ### Monotone epigraph bridge for characteristic coordinates -/

private lemma charMid_time_mem_Ici (ha : 0 < a) {ξ η : ℝ} (hξ : ξ ∈ Set.Iic 0)
    (hη : η ∈ Set.Ici 0) : (η - ξ) / (2 * a) ∈ Set.Ici 0 :=
  div_nonneg (by linarith [show ξ ≤ 0 from hξ, show 0 ≤ η from hη]) (by positivity)

private lemma mul_charMid_time (ha : 0 < a) (ξ η : ℝ) :
    a * ((η - ξ) / (2 * a)) = (η - ξ) / 2 := by field_simp [ha.ne']

/-- Strict epigraph characterization in characteristic coordinates $(\xi, \eta) \in
(-\infty, 0] \times [0, \infty)$: the point $((\eta - \xi)/(2a), (\xi + \eta)/2)$ lies strictly
above $x = \gamma(t)$ if and only if $\gamma_+(\Phi_-(\xi)) < \eta$. -/
theorem gamma_lt_charMid_iff (h : IsCurvilinearHalfStrip a l γ) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Iic 0) (hη : η ∈ Set.Ici 0) :
    γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 ↔ gammaPlus a γ (phiMinus a γ ξ) < η := by
  have hs : (η - ξ) / (2 * a) ∈ Set.Ici 0 := charMid_time_mem_Ici h.a_pos hξ hη
  have ht : phiMinus a γ ξ ∈ Set.Ici 0 := phiMinus_nonneg h hξ
  have ht_eq : γ (phiMinus a γ ξ) - a * phiMinus a γ ξ = ξ := gammaMinus_phiMinus h hξ
  have hstep : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 ↔
      gammaMinus a γ ((η - ξ) / (2 * a)) < gammaMinus a γ (phiMinus a γ ξ) := by
    dsimp [gammaMinus]; rw [ht_eq, mul_charMid_time h.a_pos ξ η]
    constructor <;> intro hlt <;> linarith
  rw [hstep, (strictAntiOn_gammaMinus h).lt_iff_gt hs ht, lt_div_iff₀ (mul_pos two_pos h.a_pos)]
  dsimp [gammaPlus]; constructor <;> intro hlt <;> linarith [ht_eq]

/-- Strict epigraph characterization in characteristic coordinates via $\gamma_- \circ \Phi_+$:
for $\xi \le 0$ and $\eta \ge 0$, $\gamma((\eta - \xi)/(2a)) < (\xi + \eta)/2$ if and only if
$\gamma_-(\Phi_+(\eta)) < \xi$. -/
theorem gamma_lt_charMid_iff_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Iic 0) (hη : η ∈ Set.Ici 0) :
    γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 ↔ gammaMinus a γ (phiPlus a γ η) < ξ := by
  have hs : (η - ξ) / (2 * a) ∈ Set.Ici 0 := charMid_time_mem_Ici h.a_pos hξ hη
  have ht : phiPlus a γ η ∈ Set.Ici 0 := phiPlus_nonneg h hη
  have ht_eq : γ (phiPlus a γ η) + a * phiPlus a γ η = η := gammaPlus_phiPlus h hη
  have hstep : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 ↔
      gammaPlus a γ ((η - ξ) / (2 * a)) < gammaPlus a γ (phiPlus a γ η) := by
    dsimp [gammaPlus]; rw [ht_eq, mul_charMid_time h.a_pos ξ η]
    constructor <;> intro hlt <;> linarith
  rw [hstep, (strictMonoOn_gammaPlus h).lt_iff_lt hs ht, div_lt_iff₀ (mul_pos two_pos h.a_pos)]
  dsimp [gammaMinus]; constructor <;> intro hlt <;> linarith [ht_eq]

/-- Non-strict epigraph characterization in characteristic coordinates $(\xi, \eta) \in
(-\infty, 0] \times [0, \infty)$: $\gamma((\eta - \xi)/(2a)) \le (\xi + \eta)/2$ if and only if
$\gamma_+(\Phi_-(\xi)) \le \eta$. -/
theorem gamma_le_charMid_iff (h : IsCurvilinearHalfStrip a l γ) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Iic 0) (hη : η ∈ Set.Ici 0) :
    γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 ↔ gammaPlus a γ (phiMinus a γ ξ) ≤ η := by
  have hs : (η - ξ) / (2 * a) ∈ Set.Ici 0 := charMid_time_mem_Ici h.a_pos hξ hη
  have ht : phiMinus a γ ξ ∈ Set.Ici 0 := phiMinus_nonneg h hξ
  have ht_eq : γ (phiMinus a γ ξ) - a * phiMinus a γ ξ = ξ := gammaMinus_phiMinus h hξ
  have hstep : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 ↔
      gammaMinus a γ ((η - ξ) / (2 * a)) ≤ gammaMinus a γ (phiMinus a γ ξ) := by
    dsimp [gammaMinus]; rw [ht_eq, mul_charMid_time h.a_pos ξ η]
    constructor <;> intro hle <;> linarith
  rw [hstep, (strictAntiOn_gammaMinus h).le_iff_ge hs ht, le_div_iff₀ (mul_pos two_pos h.a_pos)]
  dsimp [gammaPlus]; constructor <;> intro hle <;> linarith [ht_eq]

/-- Non-strict epigraph characterization in characteristic coordinates via $\gamma_- \circ \Phi_+$:
for $\xi \le 0$ and $\eta \ge 0$, $\gamma((\eta - \xi)/(2a)) \le (\xi + \eta)/2$ if and only if
$\gamma_-(\Phi_+(\eta)) \le \xi$. -/
theorem gamma_le_charMid_iff_gammaMinus (h : IsCurvilinearHalfStrip a l γ) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Iic 0) (hη : η ∈ Set.Ici 0) :
    γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 ↔ gammaMinus a γ (phiPlus a γ η) ≤ ξ := by
  have hs : (η - ξ) / (2 * a) ∈ Set.Ici 0 := charMid_time_mem_Ici h.a_pos hξ hη
  have ht : phiPlus a γ η ∈ Set.Ici 0 := phiPlus_nonneg h hη
  have ht_eq : γ (phiPlus a γ η) + a * phiPlus a γ η = η := gammaPlus_phiPlus h hη
  have hstep : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 ↔
      gammaPlus a γ ((η - ξ) / (2 * a)) ≤ gammaPlus a γ (phiPlus a γ η) := by
    dsimp [gammaPlus]; rw [ht_eq, mul_charMid_time h.a_pos ξ η]
    constructor <;> intro hle <;> linarith
  rw [hstep, (strictMonoOn_gammaPlus h).le_iff_le hs ht, div_le_iff₀ (mul_pos two_pos h.a_pos)]
  dsimp [gammaMinus]; constructor <;> intro hle <;> linarith [ht_eq]

end PhiInverses

end Papers.arxiv_2507_08859
