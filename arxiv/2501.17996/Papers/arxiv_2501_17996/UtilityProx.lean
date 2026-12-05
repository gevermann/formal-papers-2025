module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fangzhao Zhang, Stephen Boyd, "Solving Large Multicommodity Network Flow Problems on GPUs",
arXiv:2501.17996 (dated 2025-04-03), https://arxiv.org/abs/2501.17996. Original paper copyright
(c) 2025 Fangzhao Zhang and Stephen Boyd, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Closed Convex Utility Extensions, Separable Dual Proximal Operators, and Explicit Formulas

Formalization of the utility-function convex extension, separable Fenchel conjugation, network
extended negative utility, and explicit one-dimensional dual proximal operator formulas from
Fangzhao Zhang and Stephen Boyd, *Solving Large Multicommodity Network Flow Problems on GPUs*
(`arXiv:2501.17996`), Sections 2.1–2.3 and Section 2.5.

## Main declarations

* `Papers.arxiv_2501_17996.uExtNeg`, `Papers.arxiv_2501_17996.uExtNeg_def`,
  `Papers.arxiv_2501_17996.uExtNeg_of_pos`,
  `Papers.arxiv_2501_17996.uExtNeg_zero`, `Papers.arxiv_2501_17996.uExtNeg_of_neg`,
  `Papers.arxiv_2501_17996.uExtNeg_ne_bot`,
  `Papers.arxiv_2501_17996.isProper_uExtNeg`,
  `Papers.arxiv_2501_17996.lowerSemicontinuous_uExtNeg`,
  `Papers.arxiv_2501_17996.convex_epigraph_uExtNeg`,
  `Papers.arxiv_2501_17996.uExtNeg_strict_midpoint`,
  `Papers.arxiv_2501_17996.uExtNeg_strict_midpoint_toReal`: closed convex extended-real extension
  of `-u` from
  `(0, ∞)` to `ℝ` and strict midpoint convexity.
* `Papers.arxiv_2501_17996.mem_subdifferential_uExtNeg_of_hasDerivAt`,
  `Papers.arxiv_2501_17996.eq_neg_deriv_of_mem_subdifferential_uExtNeg`,
  `Papers.arxiv_2501_17996.eq_neg_deriv_of_mem_subdifferential_fenchelConjugate_uExtNeg`:
  subdifferential and
  derivative bridge on `(0, ∞)` and Fenchel-conjugate reciprocity.
* `Papers.arxiv_2501_17996.fenchelConjugate_sum_eq`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_sum`:
  separability of the Fenchel conjugate and dual proximal operator on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2501_17996.mcfExtNegUtility`, `Papers.arxiv_2501_17996.mcfExtNegUtility_def`,
  `Papers.arxiv_2501_17996.mcfExtNegUtility_ne_bot`,
  `Papers.arxiv_2501_17996.isProper_mcfExtNegUtility`,
  `Papers.arxiv_2501_17996.convex_epigraph_mcfExtNegUtility`,
  `Papers.arxiv_2501_17996.lowerSemicontinuous_mcfExtNegUtility`,
  `Papers.arxiv_2501_17996.fenchelConjugate_zero_real_eq_erealIndicator`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_zero_real`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_mcfExtNegUtility_self`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_mcfExtNegUtility_ne`: network extended
  negative utility
  and entrywise diagonal/off-diagonal dual proximal decomposition.
* `Papers.arxiv_2501_17996.weightedLogUtil`, `Papers.arxiv_2501_17996.weightedLogUtil_def`,
  `Papers.arxiv_2501_17996.strictConcaveOn_weightedLogUtil`,
  `Papers.arxiv_2501_17996.strictMonoOn_weightedLogUtil`,
  `Papers.arxiv_2501_17996.tendsto_weightedLogUtil_nhdsGT_zero`,
  `Papers.arxiv_2501_17996.uExtNeg_weightedLogUtil_zero`,
  `Papers.arxiv_2501_17996.fenchelConjugate_uExtNeg_weightedLogUtil`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil`: weighted
  logarithmic utility,
  its Fenchel conjugate, and its closed-form dual proximal operator.
* `Papers.arxiv_2501_17996.weightedPowerUtil`, `Papers.arxiv_2501_17996.weightedPowerUtil_def`,
  `Papers.arxiv_2501_17996.strictConcaveOn_weightedPowerUtil`,
  `Papers.arxiv_2501_17996.strictMonoOn_weightedPowerUtil`,
  `Papers.arxiv_2501_17996.uExtNeg_weightedPowerUtil_zero`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil`: weighted power
  utility and
  the unique negative root equation characterizing its dual proximal operator.
* `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil_one_one_zero`,
  `Papers.«arxiv-
  2501.17996».proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil_one_half_one_zero`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_mcfExtNegUtility_fin2_witness`: concrete
  non-vacuity
  evaluations on explicit parameters and a two-node heterogeneous network.

## Source correspondence

Read against `flow_paper.tex` (`arXiv:2501.17996`):

* Section 2.1 (`L85–106`): `Papers.arxiv_2501_17996.uExtNeg`,
  `Papers.arxiv_2501_17996.mcfExtNegUtility`,
  `Papers.arxiv_2501_17996.weightedLogUtil`, `Papers.arxiv_2501_17996.weightedPowerUtil`.
* Section 2.1–2.2 (`L450–541`): extended negative utility `-U` and `(-U)^*` appearing in the
  reduced Lagrangian and PDHG dual update.
* Section 2.3 ("Second proximal operator", `L570–598`) and Section 2.5 (`L728–732`):
  `Papers.arxiv_2501_17996.fenchelConjugate_sum_eq`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_sum`,
  `Papers.arxiv_2501_17996.fenchelConjugate_zero_real_eq_erealIndicator`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_zero_real`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_mcfExtNegUtility_self`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_mcfExtNegUtility_ne`,
  `Papers.arxiv_2501_17996.fenchelConjugate_uExtNeg_weightedLogUtil`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil`,
  `Papers.arxiv_2501_17996.proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_17996

/-! ### Private `EReal` arithmetic and semicontinuity helpers -/

section Helpers

private lemma coe_add_sub_add {a b : ℝ} {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    ((a + b : ℝ) : EReal) - (u + v) = ((a : EReal) - u) + ((b : EReal) - v) := by
  induction u with
  | bot => exact (hu rfl).elim
  | coe r =>
    induction v with
    | bot => exact (hv rfl).elim
    | coe s => norm_cast; ring
    | top => simp
  | top => rw [EReal.top_add_of_ne_bot hv, EReal.sub_top, EReal.sub_top, EReal.bot_add]

private lemma sum_ne_bot {ι : Type*} (s : Finset ι) (b : ι → EReal)
    (hb : ∀ p ∈ s, b p ≠ ⊥) : (∑ p ∈ s, b p) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.sum_insert hps, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hb p (Finset.mem_insert_self p s),
      ih fun q hq ↦ hb q (Finset.mem_insert_of_mem hq)⟩

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma sum_ne_top {ι : Type*} (s : Finset ι) (b : ι → EReal)
    (hb : ∀ p ∈ s, b p ≠ ⊤) : (∑ p ∈ s, b p) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.sum_insert hps]
    exact EReal.add_ne_top (hb p (Finset.mem_insert_self p s))
      (ih fun q hq ↦ hb q (Finset.mem_insert_of_mem hq))

private lemma coe_sum_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → EReal)
    (hb : ∀ p ∈ s, b p ≠ ⊥) :
    ((∑ p ∈ s, a p : ℝ) : EReal) - ∑ p ∈ s, b p = ∑ p ∈ s, ((a p : EReal) - b p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.sum_insert hps, Finset.sum_insert hps, Finset.sum_insert hps]
    have hbp : b p ≠ ⊥ := hb p (Finset.mem_insert_self p s)
    have hbs : (∑ q ∈ s, b q) ≠ ⊥ := sum_ne_bot s b fun q hq ↦ hb q (Finset.mem_insert_of_mem hq)
    rw [coe_add_sub_add hbp hbs, ih fun q hq ↦ hb q (Finset.mem_insert_of_mem hq)]

private lemma iSup_add_iSup {ι κ : Sort*} (u : ι → EReal) (v : κ → EReal) :
    (⨆ i, ⨆ j, (u i + v j)) = (⨆ i, u i) + (⨆ j, v j) := by
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun j ↦ add_le_add (le_iSup u i) (le_iSup v j))
    (EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_)
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 hb
  exact (add_le_add hi.le hj.le).trans
    ((le_iSup _ j).trans (le_iSup (fun i' ↦ ⨆ j', (u i' + v j')) i))

private lemma ne_top_of_sum_le_coe {ι : Type*} (s : Finset ι) (b : ι → EReal)
    (hb : ∀ p ∈ s, b p ≠ ⊥) {r : ℝ} (hsum : (∑ p ∈ s, b p) ≤ (r : EReal))
    {p : ι} (hp : p ∈ s) : b p ≠ ⊤ := by
  classical
  intro htop
  rw [← Finset.add_sum_erase s b hp, htop] at hsum
  have herase : (∑ q ∈ s.erase p, b q) ≠ ⊥ :=
    sum_ne_bot (s.erase p) b fun q hq ↦ hb q (Finset.mem_of_mem_erase hq)
  rw [EReal.top_add_of_ne_bot herase, top_le_iff] at hsum
  exact EReal.coe_ne_top r hsum

private lemma lowerSemicontinuous_add_ereal {α : Type*} [TopologicalSpace α]
    {f g : α → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  rcases eq_or_ne (f x) ⊥ with hfb | hfb
  · simp [hfb] at hy
  rcases eq_or_ne (g x) ⊥ with hgb | hgb
  · simp [hgb] at hy
  rcases eq_or_ne y ⊥ with rfl | hyb
  · filter_upwards [hf x ⊥ (bot_lt_iff_ne_bot.2 hfb), hg x ⊥ (bot_lt_iff_ne_bot.2 hgb)] with
      z hfz hgz
    change (⊥ : EReal) < f z + g z
    rw [bot_lt_iff_ne_bot, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hfz.ne', hgz.ne'⟩
  have hyt : y ≠ ⊤ := fun htop ↦ not_top_lt (htop ▸ hy)
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, y = r := ⟨y.toReal, (EReal.coe_toReal hyt hyb).symm⟩
  dsimp only at hy
  have hex : ∃ a b : ℝ, (a : EReal) < f x ∧ (b : EReal) < g x ∧ r < a + b := by
    induction hfx : f x with
    | bot => exact (hfb hfx).elim
    | top =>
      induction hgx : g x with
      | bot => exact (hgb hgx).elim
      | top => exact ⟨r, 1, EReal.coe_lt_top _, EReal.coe_lt_top _, by linarith⟩
      | coe c₂ =>
        refine ⟨r - c₂ + 2, c₂ - 1, EReal.coe_lt_top _, ?_, by linarith⟩
        rw [EReal.coe_lt_coe_iff]; linarith
    | coe c₁ =>
      induction hgx : g x with
      | bot => exact (hgb hgx).elim
      | top =>
        refine ⟨c₁ - 1, r - c₁ + 2, ?_, EReal.coe_lt_top _, by linarith⟩
        rw [EReal.coe_lt_coe_iff]; linarith
      | coe c₂ =>
        rw [hfx, hgx, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
        set δ := (c₁ + c₂ - r) / 3
        have hδ : 0 < δ := by simp only [δ]; linarith
        have hδ_sum : r < c₁ - δ + (c₂ - δ) := by simp only [δ]; linarith
        refine ⟨c₁ - δ, c₂ - δ, ?_, ?_, hδ_sum⟩ <;> rw [EReal.coe_lt_coe_iff] <;> linarith
  obtain ⟨a, b, ha, hb, hr⟩ := hex
  filter_upwards [hf x (a : EReal) ha, hg x (b : EReal) hb] with z hfz hgz
  exact (EReal.coe_lt_coe_iff.2 hr).trans_le
    (by rw [EReal.coe_add]; exact add_le_add hfz.le hgz.le)

private lemma lowerSemicontinuous_sum_ereal {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → EReal) (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact lowerSemicontinuous_add_ereal (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ### 1D closed convex extension of `-u` from `(0, ∞)` -/

section UtilityExtension

/-- Closed convex extended-real extension of `-u` from `(0, ∞)` to `ℝ`, taking value `-u s` for
`0 < s`, `⨆ t > 0, (-u t : EReal)` at `s = 0`, and `⊤` for `s < 0`. -/
def uExtNeg (u : ℝ → ℝ) (s : ℝ) : EReal := by
  classical exact
    if 0 < s then ((-u s : ℝ) : EReal)
    else if s = 0 then ⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal)
    else ⊤

/-- The defining `ite` formula of `Papers.arxiv_2501_17996.uExtNeg`. -/
theorem uExtNeg_def (u : ℝ → ℝ) (s : ℝ) :
    uExtNeg u s = @ite EReal (0 < s) (Classical.propDecidable _) ((-u s : ℝ) : EReal)
      (@ite EReal (s = 0) (Classical.propDecidable _)
        (⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal)) ⊤) := rfl

@[simp, grind =]
theorem uExtNeg_of_pos {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    uExtNeg u s = ((-u s : ℝ) : EReal) := by
  rw [uExtNeg_def]; exact ite_eq_left hs

/-- At `s = 0`, `Papers.arxiv_2501_17996.uExtNeg u 0` is the supremum over `t > 0` of `(-u t :
EReal)`. -/
theorem uExtNeg_zero (u : ℝ → ℝ) :
    uExtNeg u 0 = ⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal) := by
  rw [uExtNeg_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

@[simp, grind =]
theorem uExtNeg_of_neg {u : ℝ → ℝ} {s : ℝ} (hs : s < 0) : uExtNeg u s = ⊤ := by
  rw [uExtNeg_def, ite_eq_right (not_lt.2 hs.le), ite_eq_right hs.ne]

@[simp]
theorem uExtNeg_ne_bot (u : ℝ → ℝ) (s : ℝ) : uExtNeg u s ≠ ⊥ := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [uExtNeg_of_neg hs]; simp
  · rw [uExtNeg_zero]
    have hle : ((-u 1 : ℝ) : EReal) ≤ ⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal) :=
      le_iSup (fun t : Set.Ioi (0 : ℝ) ↦ ((-u t.1 : ℝ) : EReal)) ⟨1, zero_lt_one⟩
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  · rw [uExtNeg_of_pos hs]; exact EReal.coe_ne_bot _

/-- For any `u : ℝ → ℝ`, `Papers.arxiv_2501_17996.uExtNeg u` is proper (it never takes `⊥` and is
finite at `1`).
-/
theorem isProper_uExtNeg (u : ℝ → ℝ) : TauCeti.IsProper (uExtNeg u) :=
  (TauCeti.isProper_iff).2 ⟨uExtNeg_ne_bot u, 1, by simp [zero_lt_one]⟩

/-- If `u` is monotone nondecreasing and continuous on `(0, ∞)`, then
`Papers.arxiv_2501_17996.uExtNeg u` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_uExtNeg {u : ℝ → ℝ} (hmono : MonotoneOn u (Set.Ioi 0))
    (hcont : ContinuousOn u (Set.Ioi 0)) : LowerSemicontinuous (uExtNeg u) := by
  intro x y hy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [uExtNeg_of_neg hx] at hy
    filter_upwards [isOpen_Iio.mem_nhds hx] with x' (hx' : x' < 0)
    rwa [uExtNeg_of_neg hx']
  · rw [uExtNeg_zero] at hy
    obtain ⟨t, ht⟩ := lt_iSup_iff.1 hy
    filter_upwards [isOpen_Iio.mem_nhds t.2] with x' (hx' : x' < t.1)
    rcases lt_trichotomy x' 0 with hx'0 | rfl | hx'0
    · rw [uExtNeg_of_neg hx'0]; exact ht.trans (EReal.coe_lt_top _)
    · rw [uExtNeg_zero]; exact hy
    · rw [uExtNeg_of_pos hx'0]
      refine ht.trans_le (EReal.coe_le_coe_iff.2 (neg_le_neg ?_))
      exact hmono hx'0 t.2 hx'.le
  · rw [uExtNeg_of_pos hx] at hy
    have hcu : ContinuousAt (fun z ↦ ((-u z : ℝ) : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp
        (hcont.continuousAt (isOpen_Ioi.mem_nhds hx)).neg
    filter_upwards [isOpen_Ioi.mem_nhds hx, hcu.eventually (lt_mem_nhds hy)] with x' hx' hlt
    rw [uExtNeg_of_pos hx']
    exact hlt

/-- If `u` is concave on `(0, ∞)`, then the real epigraph of `Papers.arxiv_2501_17996.uExtNeg u`
is convex. -/
theorem convex_epigraph_uExtNeg {u : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ioi 0) u) :
    Convex ℝ {p : ℝ × ℝ | uExtNeg u p.1 ≤ (p.2 : EReal)} := by
  have hcont : ContinuousOn u (Set.Ioi 0) := hconc.continuousOn isOpen_Ioi
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ -u x) := hconc.neg
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hp₁_nonneg : 0 ≤ p₁.1 := by
    by_contra! hlt
    rw [uExtNeg_of_neg hlt, top_le_iff] at hp₁
    exact EReal.coe_ne_top _ hp₁
  have hp₂_nonneg : 0 ≤ p₂.1 := by
    by_contra! hlt
    rw [uExtNeg_of_neg hlt, top_le_iff] at hp₂
    exact EReal.coe_ne_top _ hp₂
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hp₂
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp₁
  have hzero_pos : ∀ (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hcd : c + d = 1)
      (r₁ r₂ : ℝ) (hr₁ : uExtNeg u 0 ≤ (r₁ : EReal))
      {x₂ : ℝ} (hx₂ : 0 < x₂) (hr₂ : uExtNeg u x₂ ≤ (r₂ : EReal)),
      uExtNeg u (c * 0 + d * x₂) ≤ ((c * r₁ + d * r₂ : ℝ) : EReal) := by
    intro c d hc hd hcd r₁ r₂ hr₁ x₂ hx₂ hr₂
    rw [uExtNeg_zero] at hr₁
    rw [uExtNeg_of_pos hx₂, EReal.coe_le_coe_iff] at hr₂
    have hpos : 0 < c * 0 + d * x₂ := by positivity
    rw [uExtNeg_of_pos hpos, EReal.coe_le_coe_iff]
    have hbound : ∀ t : ℝ, 0 < t → -u (c * t + d * x₂) ≤ c * r₁ + d * r₂ := by
      intro t ht
      have hrt : -u t ≤ r₁ := EReal.coe_le_coe_iff.1
        ((le_iSup (fun s : Set.Ioi (0 : ℝ) ↦ ((-u s.1 : ℝ) : EReal)) ⟨t, ht⟩).trans hr₁)
      have hccomb := hconv.2 ht hx₂ hc.le hd.le hcd
      simp only [smul_eq_mul] at hccomb
      linarith [mul_le_mul_of_nonneg_left hrt hc.le, mul_le_mul_of_nonneg_left hr₂ hd.le]
    have hcont_lim : Tendsto (fun t ↦ -u (c * t + d * x₂)) (𝓝[>] 0)
        (𝓝 (-u (c * 0 + d * x₂))) := by
      have hmem : c * 0 + d * x₂ ∈ Set.Ioi (0 : ℝ) := hpos
      exact ((hcont.continuousAt (isOpen_Ioi.mem_nhds hmem)).neg.tendsto.comp
        (Continuous.tendsto' (by fun_prop) 0 _ rfl)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hcont_lim (eventually_mem_nhdsWithin.mono fun t ht ↦ hbound t ht)
  rcases hp₁_nonneg.eq_or_lt with hp₁0 | hp₁pos <;>
    rcases hp₂_nonneg.eq_or_lt with hp₂0 | hp₂pos
  · rw [← hp₁0] at hp₁ ⊢
    rw [← hp₂0] at hp₂ ⊢
    simp only [mul_zero, add_zero]
    have hsum1 : a * p₁.2 + b * p₁.2 = p₁.2 := by rw [← add_mul, hab, one_mul]
    have hsum2 : a * p₂.2 + b * p₂.2 = p₂.2 := by rw [← add_mul, hab, one_mul]
    rcases le_total p₁.2 p₂.2 with h12 | h21
    · exact hp₁.trans (EReal.coe_le_coe_iff.2 (by nlinarith [mul_le_mul_of_nonneg_left h12 hb]))
    · exact hp₂.trans (EReal.coe_le_coe_iff.2 (by nlinarith [mul_le_mul_of_nonneg_left h21 ha]))
  · rw [← hp₁0] at hp₁ ⊢
    exact hzero_pos a b ha_pos hb_pos hab p₁.2 p₂.2 hp₁ hp₂pos hp₂
  · rw [← hp₂0] at hp₂ ⊢
    have hsym := hzero_pos b a hb_pos ha_pos (by linarith) p₂.2 p₁.2 hp₂ hp₁pos hp₁
    simpa [add_comm] using hsym
  · have hpos : 0 < a * p₁.1 + b * p₂.1 := by positivity
    rw [uExtNeg_of_pos hp₁pos, EReal.coe_le_coe_iff] at hp₁
    rw [uExtNeg_of_pos hp₂pos, EReal.coe_le_coe_iff] at hp₂
    rw [uExtNeg_of_pos hpos, EReal.coe_le_coe_iff]
    have hccomb := hconv.2 hp₁pos hp₂pos ha_pos.le hb_pos.le hab
    simp only [smul_eq_mul] at hccomb
    linarith [mul_le_mul_of_nonneg_left hp₁ ha_pos.le, mul_le_mul_of_nonneg_left hp₂ hb_pos.le]

/-- Real-representative strict midpoint convexity of `Papers.arxiv_2501_17996.uExtNeg u` on `[0,
∞)` when `uExtNeg u a ≠ ⊤` and `0 < b`. -/
theorem uExtNeg_strict_midpoint_toReal {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ioi 0) u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) (ha_top : uExtNeg u a ≠ ⊤) :
    2 * (-u ((a + b) / 2)) < (uExtNeg u a).toReal + (-u b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hepi := convex_epigraph_uExtNeg hu.concaveOn
    have hhalf1 : (0 + b) / 2 = b / 2 := by ring
    have hq1 : (b / 4 : ℝ) = (2⁻¹ : ℝ) * 0 + (2⁻¹ : ℝ) * (b / 2) := by ring
    have hq3 : (3 * b / 4 : ℝ) = (2⁻¹ : ℝ) * (b / 2) + (2⁻¹ : ℝ) * b := by ring
    have hcomb1 := hepi (x := (0, (uExtNeg u 0).toReal)) (y := (b / 2, -u (b / 2)))
      (by simp [EReal.coe_toReal ha_top (uExtNeg_ne_bot u 0)])
      (by simp [uExtNeg_of_pos (half_pos hb)])
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity) (by norm_num)
    have hcomb3 := hepi (x := (b / 2, -u (b / 2))) (y := (b, -u b))
      (by simp [uExtNeg_of_pos (half_pos hb)])
      (by simp [uExtNeg_of_pos hb])
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity) (by norm_num)
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb1 hcomb3
    rw [← hq1, uExtNeg_of_pos (by positivity), EReal.coe_le_coe_iff] at hcomb1
    rw [← hq3, uExtNeg_of_pos (by positivity), EReal.coe_le_coe_iff] at hcomb3
    have h2 : (0 : ℝ) < 2⁻¹ := by positivity
    have h22 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    have hstrict := hu.2 (show (0 : ℝ) < b / 4 by positivity)
      (show (0 : ℝ) < 3 * b / 4 by positivity) (by linarith) h2 h2 h22
    simp only [smul_eq_mul] at hstrict
    have hmid : (2⁻¹ : ℝ) * (b / 4) + 2⁻¹ * (3 * b / 4) = b / 2 := by ring
    rw [hmid] at hstrict
    rw [hhalf1]
    linarith
  · rw [uExtNeg_of_pos ha_pos, EReal.toReal_coe]
    have h2 : (0 : ℝ) < 2⁻¹ := by positivity
    have h22 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    have hstrict := hu.2 ha_pos hb hab h2 h2 h22
    simp only [smul_eq_mul] at hstrict
    have hmid : (2⁻¹ : ℝ) * a + 2⁻¹ * b = (a + b) / 2 := by ring
    rw [hmid] at hstrict
    linarith

/-- Extended-real strict midpoint convexity of `Papers.arxiv_2501_17996.uExtNeg u` on `[0, ∞)`
when `uExtNeg u a ≠ ⊤` and `0 < b`. -/
theorem uExtNeg_strict_midpoint {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ioi 0) u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) (ha_top : uExtNeg u a ≠ ⊤) :
    ((2 : ℝ) : EReal) * uExtNeg u ((a + b) / 2) < uExtNeg u a + uExtNeg u b := by
  have hmid : 0 < (a + b) / 2 := by linarith
  rw [uExtNeg_of_pos hmid, uExtNeg_of_pos hb, ← EReal.coe_toReal ha_top (uExtNeg_ne_bot u a),
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  exact uExtNeg_strict_midpoint_toReal hu ha hb hab ha_top

end UtilityExtension

/-! ### Subdifferential and derivative bridge on `(0, ∞)` -/

section SubdifferentialBridge

/-- At a positive point `s` where `u` is differentiable with derivative `u'` and concave on
`(0, ∞)`, `-u'` lies in the subdifferential of `Papers.arxiv_2501_17996.uExtNeg u` at `s`. -/
theorem mem_subdifferential_uExtNeg_of_hasDerivAt {u : ℝ → ℝ} {s u' : ℝ}
    (hs : 0 < s) (hu : ConcaveOn ℝ (Set.Ioi 0) u) (hd : HasDerivAt u u' s) :
    -u' ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg u) s := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨uExtNeg_ne_bot u s, by rw [uExtNeg_of_pos hs]; exact EReal.coe_ne_top _, fun s' ↦ ?_⟩
  rw [uExtNeg_of_pos hs, innerₗ_apply_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hpos_ineq : ∀ t : ℝ, 0 < t → -u s + (-u' * (t - s)) ≤ -u t := by
    intro t ht
    have hconv : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ -u x) := hu.neg
    have hdn : HasDerivAt (fun x ↦ -u x) (-u') s := hd.neg
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hslope := hconv.le_slope_of_hasDerivAt hs ht hst hdn
      rw [slope_def_field] at hslope
      have hsub : 0 < t - s := sub_pos.2 hst
      have hmul := (le_div_iff₀ hsub).1 hslope
      linarith
    · simp
    · have hslope := hconv.slope_le_of_hasDerivAt ht hs hts hdn
      rw [slope_def_field] at hslope
      have hsub : 0 < s - t := sub_pos.2 hts
      have hmul := (div_le_iff₀ hsub).1 hslope
      linarith
  rcases lt_trichotomy s' 0 with hs' | rfl | hs'
  · rw [uExtNeg_of_neg hs']; exact le_top
  · rw [uExtNeg_zero]
    rcases eq_or_ne (⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal)) ⊤ with htop | htop
    · rw [htop]; exact le_top
    have hbot : (⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal)) ≠ ⊥ := by
      simp
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    set M := (⨆ t : Set.Ioi (0 : ℝ), ((-u t.1 : ℝ) : EReal)).toReal
    have hle_M : ∀ t : ℝ, 0 < t → -u s + (-u' * (t - s)) ≤ M := fun t ht ↦ by
      have hle : ((-u t : ℝ) : EReal) ≤ (M : EReal) := by
        simpa only [M, EReal.coe_toReal htop hbot] using
          le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ((-u x.1 : ℝ) : EReal)) ⟨t, ht⟩
      exact (hpos_ineq t ht).trans (EReal.coe_le_coe_iff.1 hle)
    have htend : Tendsto (fun t : ℝ ↦ -u s + (-u' * (t - s))) (𝓝[>] 0)
        (𝓝 (-u s + (-u' * (0 - s)))) :=
      (Continuous.tendsto' (by fun_prop) 0 _ rfl).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun t ht ↦ hle_M t ht)
  · rw [uExtNeg_of_pos hs', ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hpos_ineq s' hs'

/-- At a positive point `s` where `u` has derivative `u'`, any subgradient `y` of
`Papers.arxiv_2501_17996.uExtNeg u` at `s` equals `-u'`. -/
theorem eq_neg_deriv_of_mem_subdifferential_uExtNeg {u : ℝ → ℝ} {s u' y : ℝ}
    (hs : 0 < s) (hd : HasDerivAt u u' s)
    (hy : y ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg u) s) : y = -u' := by
  have hsub : ∀ s' : ℝ, 0 < s' → -u s + y * (s' - s) ≤ -u s' := fun s' hs' ↦ by
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hy s'
    rw [uExtNeg_of_pos hs, uExtNeg_of_pos hs', innerₗ_apply_apply] at hle
    simp only [RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  have hslope_r : Tendsto (fun h : ℝ ↦ (u (s + h) - u s) / h) (𝓝[>] 0) (𝓝 u') := by
    have hadd : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝 s) :=
      (Continuous.tendsto' (by fun_prop) 0 s (by simp)).mono_left nhdsWithin_le_nhds
    have hne : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[≠] s) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hadd, eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) ↦ by simp [hh.ne']⟩
    have ht' := (hasDerivAt_iff_tendsto_slope.1 hd).comp hne
    refine ht'.congr' (eventually_mem_nhdsWithin.mono fun h _ ↦ ?_)
    simp [slope_def_field]
  have hslope_l : Tendsto (fun h : ℝ ↦ (u (s - h) - u s) / (-h)) (𝓝[>] 0) (𝓝 u') := by
    have hsub_t : Tendsto (fun h : ℝ ↦ s - h) (𝓝[>] 0) (𝓝 s) :=
      (Continuous.tendsto' (by fun_prop) 0 s (by simp)).mono_left nhdsWithin_le_nhds
    have hne : Tendsto (fun h : ℝ ↦ s - h) (𝓝[>] 0) (𝓝[≠] s) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hsub_t,
        eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) ↦ by simp [sub_eq_self, hh.ne']⟩
    have ht' := (hasDerivAt_iff_tendsto_slope.1 hd).comp hne
    refine ht'.congr' (eventually_mem_nhdsWithin.mono fun h _ ↦ ?_)
    simp [slope_def_field, sub_eq_add_neg]
  have hle_right : u' ≤ -y := by
    refine le_of_tendsto hslope_r ?_
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
    have hs' := hsub (s + h) (by linarith)
    rw [add_sub_cancel_left] at hs'
    exact (div_le_iff₀ hh).2 (by linarith)
  have hle_left : -y ≤ u' := by
    refine ge_of_tendsto hslope_l ?_
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT hs] with h (hh : 0 < h) hhs
    have hs' := hsub (s - h) (by linarith [hhs.2])
    rw [show s - h - s = -h by ring] at hs'
    rw [le_div_iff_of_neg (neg_lt_zero.2 hh)]
    linarith
  linarith

/-- If `u` is concave and monotone on `(0, ∞)`, `0 < s`, `HasDerivAt u u' s`, and `s` is a
subgradient of `(Papers.arxiv_2501_17996.uExtNeg u)⋆` at `y`, then `y = -u'`. -/
theorem eq_neg_deriv_of_mem_subdifferential_fenchelConjugate_uExtNeg {u : ℝ → ℝ} {s u' y : ℝ}
    (hu : ConcaveOn ℝ (Set.Ioi 0) u) (hmono : MonotoneOn u (Set.Ioi 0))
    (hs : 0 < s) (hd : HasDerivAt u u' s)
    (hy : s ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg u)) y) :
    y = -u' := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg u)) = uExtNeg u :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (convex_epigraph_uExtNeg hu)
      (lowerSemicontinuous_uExtNeg hmono (hu.continuousOn isOpen_Ioi)) (uExtNeg_ne_bot u)
  have hy' : y ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg u) s := by
    have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) (y := y)
      (by rw [flip_innerₗ]; exact congrFun hbiconj s)
    rw [flip_innerₗ] at hiff
    exact hiff.1 hy
  exact eq_neg_deriv_of_mem_subdifferential_uExtNeg hs hd hy'

end SubdifferentialBridge

/-! ### Separable conjugate and proximal operator on `EuclideanSpace ℝ ι` -/

section SeparableProx

private lemma innerₗ_euclideanSpace_apply {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    innerₗ (EuclideanSpace ℝ ι) x y = ∑ p : ι, innerₗ ℝ (x p) (y p) := by
  rw [innerₗ_apply_apply, PiLp.inner_apply]
  rfl

private lemma iSup_sum_eq_sum_iSup {ι : Type*} (s : Finset ι) (g : ι → ℝ → EReal) :
    (⨆ t : ι → ℝ, ∑ p ∈ s, g p (t p)) = ∑ p ∈ s, ⨆ x : ℝ, g p x := by
  classical
  refine le_antisymm (iSup_le fun t ↦ Finset.sum_le_sum fun p _ ↦ le_iSup (g p) (t p)) ?_
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_iSup (fun _ : ι → ℝ ↦ (0 : EReal)) 0
  | @insert p s hps ih =>
    rw [Finset.sum_insert hps]
    refine (add_le_add le_rfl ih).trans ?_
    rw [← iSup_add_iSup]
    refine iSup_le fun x ↦ iSup_le fun t ↦ ?_
    have heq : g p x + ∑ q ∈ s, g q (t q) =
        ∑ q ∈ insert p s, g q (Function.update t p x q) := by
      rw [Finset.sum_insert hps, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hps)]
    rw [heq]
    exact le_iSup (fun u : ι → ℝ ↦ ∑ q ∈ insert p s, g q (u q)) (Function.update t p x)

/-- The Fenchel conjugate of a coordinatewise sum of proper `EReal`-valued functions on
`EuclideanSpace ℝ ι` splits as the sum of the one-dimensional conjugates. -/
theorem fenchelConjugate_sum_eq {ι : Type*} [Fintype ι] (φ : ι → ℝ → EReal)
    (hφ : ∀ p, TauCeti.IsProper (φ p)) (Y : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (fun T ↦ ∑ p : ι, φ p (T p)) Y =
      ∑ p : ι, TauCeti.fenchelConjugate (innerₗ ℝ) (φ p) (Y p) := by
  rw [TauCeti.fenchelConjugate_apply]
  simp_rw [TauCeti.fenchelConjugate_apply]
  have hcongr : ∀ T : EuclideanSpace ℝ ι,
      ((innerₗ (EuclideanSpace ℝ ι) T Y : ℝ) : EReal) - ∑ p : ι, φ p (T p) =
        ∑ p : ι, (((innerₗ ℝ (T p) (Y p) : ℝ) : EReal) - φ p (T p)) := fun T ↦ by
    rw [innerₗ_euclideanSpace_apply]
    exact coe_sum_sub_sum Finset.univ (fun p ↦ innerₗ ℝ (T p) (Y p)) (fun p ↦ φ p (T p))
      fun p _ ↦ (hφ p).ne_bot (T p)
  simp_rw [hcongr]
  have heq : (⨆ T : EuclideanSpace ℝ ι, ∑ p : ι, (((innerₗ ℝ (T p) (Y p) : ℝ) : EReal) -
      φ p (T p))) =
      ⨆ t : ι → ℝ, ∑ p : ι, (((innerₗ ℝ (t p) (Y p) : ℝ) : EReal) - φ p (t p)) := by
    refine le_antisymm
      (iSup_le fun T ↦ le_iSup (fun t : ι → ℝ ↦ ∑ p : ι, (((innerₗ ℝ (t p) (Y p) : ℝ) : EReal) -
        φ p (t p))) (WithLp.ofLp T))
      (iSup_le fun t ↦ le_iSup (fun T : EuclideanSpace ℝ ι ↦
        ∑ p : ι, (((innerₗ ℝ (T p) (Y p) : ℝ) : EReal) - φ p (T p))) (WithLp.toLp 2 t))
  rw [heq]
  exact iSup_sum_eq_sum_iSup Finset.univ fun p x ↦ ((innerₗ ℝ x (Y p) : ℝ) : EReal) - φ p x

/-- The proximal operator of the Fenchel conjugate of a coordinatewise sum of proper, convex,
lower semicontinuous functions on `EuclideanSpace ℝ ι` separates coordinatewise. -/
theorem proximalMap_fenchelConjugate_sum {ι : Type*} [Fintype ι] (φ : ι → ℝ → EReal)
    (hφ : ∀ p, TauCeti.IsProper (φ p) ∧ Convex ℝ {q : ℝ × ℝ | φ p q.1 ≤ q.2} ∧
      LowerSemicontinuous (φ p))
    {β : ℝ≥0} (hβ : 0 < β) (Y : EuclideanSpace ℝ ι) (p : ι) :
    TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (fun T ↦ ∑ q, φ q (T q))) β Y p =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (φ p)) β (Y p) := by
  let Φ : EuclideanSpace ℝ ι → EReal := fun T ↦ ∑ q, φ q (T q)
  let Φstar : EuclideanSpace ℝ ι → EReal :=
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) Φ
  have hφ_prop : ∀ q, TauCeti.IsProper (φ q) := fun q ↦ (hφ q).1
  have hconj_prop : ∀ q, TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ ℝ) (φ q)) := fun q ↦
    TauCeti.isProper_fenchelConjugate_innerₗ (hφ q).1 (hφ q).2.1 (hφ q).2.2
  have hΦstar_eq : ∀ Z : EuclideanSpace ℝ ι,
      Φstar Z = ∑ q : ι, TauCeti.fenchelConjugate (innerₗ ℝ) (φ q) (Z q) :=
    fenchelConjugate_sum_eq φ hφ_prop
  have hΦstar_prop : TauCeti.IsProper Φstar := by
    refine (TauCeti.isProper_iff).2 ⟨fun Z ↦ ?_, ?_⟩
    · rw [hΦstar_eq Z]
      exact sum_ne_bot Finset.univ _ fun q _ ↦ (hconj_prop q).ne_bot (Z q)
    · choose z₀ hz₀ using fun q ↦ (hconj_prop q).exists_ne_top
      refine ⟨WithLp.toLp 2 z₀, ?_⟩
      rw [hΦstar_eq (WithLp.toLp 2 z₀)]
      exact sum_ne_top Finset.univ _ fun q _ ↦ hz₀ q
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 fun q ↦
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (φ q)) β (Y q)
  have hz_sub : ∀ q, ((β : ℝ)⁻¹ • (Y q - z q)) ∈
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) (φ q)) (z q) :=
    fun q ↦ TauCeti.smul_sub_proximalMap_mem_subdifferential (hconj_prop q)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (φ q))
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (φ q)) hβ (Y q)
  have hz_global : ((β : ℝ)⁻¹ • (Y - z)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) Φstar z := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hΦstar_prop.ne_bot z, ?_, fun W ↦ ?_⟩
    · rw [hΦstar_eq z]
      exact sum_ne_top Finset.univ _ fun q _ ↦
        TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) (hz_sub q)
    · rw [hΦstar_eq z, hΦstar_eq W, innerₗ_euclideanSpace_apply]
      have hterm : ∀ q : ι,
          TauCeti.fenchelConjugate (innerₗ ℝ) (φ q) (z q) +
            ((innerₗ ℝ ((W - z) q) (((β : ℝ)⁻¹ • (Y - z)) q) : ℝ) : EReal) ≤
          TauCeti.fenchelConjugate (innerₗ ℝ) (φ q) (W q) := fun q ↦
        TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) (hz_sub q) (W q)
      have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hterm q
      rw [Finset.sum_add_distrib] at hsum
      have hcoe : (∑ q : ι, ((innerₗ ℝ ((W - z) q) (((β : ℝ)⁻¹ • (Y - z)) q) : ℝ) : EReal)) =
          ((∑ q : ι, innerₗ ℝ (W q - z q) ((β : ℝ)⁻¹ • (Y q - z q)) : ℝ) : EReal) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, coe_sum_ereal]
      rw [hcoe] at hsum
      exact hsum
  have hz_eq : z = TauCeti.proximalMap Φstar β Y :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦstar_prop
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) Φ)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ Φ) hβ).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦstar_prop
        (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) Φ) hβ).2
        hz_global)
  exact (congrArg (fun T : EuclideanSpace ℝ ι ↦ T p) hz_eq).symm

end SeparableProx

/-! ### Network extended negative utility and diagonal/off-diagonal proximal splitting -/

section NetworkUtility

/-- Extended-real negative network utility `-U(T)` on `EuclideanSpace ℝ (V × V)`, equal to `0` on
diagonal entries `(i, i)` and `Papers.arxiv_2501_17996.uExtNeg (u i j) (T (i, j))` on off-diagonal
entries
`i ≠ j`. -/
def mcfExtNegUtility {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) : EReal :=
  ∑ p : V × V, if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p)

/-- Defining formula of `Papers.arxiv_2501_17996.mcfExtNegUtility`. -/
theorem mcfExtNegUtility_def {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) :
    mcfExtNegUtility u T =
      ∑ p : V × V, if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p) := rfl

@[simp]
theorem mcfExtNegUtility_ne_bot {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) : mcfExtNegUtility u T ≠ ⊥ := by
  rw [mcfExtNegUtility_def]
  exact sum_ne_bot Finset.univ _ fun p _ ↦ by
    split_ifs <;> simp [uExtNeg_ne_bot]

/-- For any edge utility family `u`, `Papers.arxiv_2501_17996.mcfExtNegUtility u` is proper. -/
theorem isProper_mcfExtNegUtility {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ) :
    TauCeti.IsProper (mcfExtNegUtility u) := by
  refine (TauCeti.isProper_iff).2 ⟨mcfExtNegUtility_ne_bot u, WithLp.toLp 2 (fun _ ↦ 1), ?_⟩
  rw [mcfExtNegUtility_def]
  exact sum_ne_top Finset.univ _ fun p _ ↦ by
    split_ifs
    · exact EReal.zero_ne_top
    · simp [zero_lt_one]

/-- If every off-diagonal `u i j` is concave on `(0, ∞)`, then
`Papers.arxiv_2501_17996.mcfExtNegUtility u` has
a convex real epigraph. -/
theorem convex_epigraph_mcfExtNegUtility {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → V → ℝ → ℝ} (hconc : ∀ i j, i ≠ j → ConcaveOn ℝ (Set.Ioi 0) (u i j)) :
    Convex ℝ {p : EuclideanSpace ℝ (V × V) × ℝ | mcfExtNegUtility u p.1 ≤ (p.2 : EReal)} := by
  let φ : V × V → ℝ → EReal := fun q s ↦
    if q.1 = q.2 then (0 : EReal) else uExtNeg (u q.1 q.2) s
  have hφ_bot : ∀ q s, φ q s ≠ ⊥ := fun q s ↦ by
    dsimp only [φ]
    split_ifs <;> simp [uExtNeg_ne_bot]
  have hφ_conv : ∀ q, Convex ℝ {r : ℝ × ℝ | φ q r.1 ≤ (r.2 : EReal)} := fun q ↦ by
    dsimp only [φ]
    split_ifs with hq
    · intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
      nlinarith
    · exact convex_epigraph_uExtNeg (hconc q.1 q.2 hq)
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rw [mcfExtNegUtility_def] at hp₁ hp₂ ⊢
  have hp₁_top : ∀ q : V × V, φ q (p₁.1 q) ≠ ⊤ := fun q ↦
    ne_top_of_sum_le_coe Finset.univ (fun r ↦ φ r (p₁.1 r)) (fun r _ ↦ hφ_bot r _) hp₁
      (Finset.mem_univ q)
  have hp₂_top : ∀ q : V × V, φ q (p₂.1 q) ≠ ⊤ := fun q ↦
    ne_top_of_sum_le_coe Finset.univ (fun r ↦ φ r (p₂.1 r)) (fun r _ ↦ hφ_bot r _) hp₂
      (Finset.mem_univ q)
  have hsum_le : ∀ q : V × V, φ q ((a • p₁.1 + b • p₂.1) q) ≤
      ((a * (φ q (p₁.1 q)).toReal + b * (φ q (p₂.1 q)).toReal : ℝ) : EReal) := fun q ↦
    TauCeti.le_coe_of_convex_epigraph (hφ_conv q) (hp₁_top q) (hp₂_top q) ha hb hab
  have hle_total := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hsum_le q
  have hcoe_sum :
      (∑ q : V × V, ((a * (φ q (p₁.1 q)).toReal + b * (φ q (p₂.1 q)).toReal : ℝ) : EReal)) =
        ((a * (∑ q : V × V, (φ q (p₁.1 q)).toReal) +
          b * (∑ q : V × V, (φ q (p₂.1 q)).toReal) : ℝ) : EReal) := by
    have hreal :
        (∑ q : V × V, (a * (φ q (p₁.1 q)).toReal + b * (φ q (p₂.1 q)).toReal)) =
          a * (∑ q : V × V, (φ q (p₁.1 q)).toReal) +
            b * (∑ q : V × V, (φ q (p₂.1 q)).toReal) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    simpa only [coe_sum_ereal] using congrArg (fun r : ℝ ↦ (r : EReal)) hreal
  rw [hcoe_sum] at hle_total
  refine hle_total.trans (EReal.coe_le_coe_iff.2 ?_)
  have hr₁ : ∑ q : V × V, (φ q (p₁.1 q)).toReal ≤ p₁.2 := by
    rw [← EReal.coe_le_coe_iff]
    refine le_trans ?_ hp₁
    have hcongr : ∑ q : V × V, ((φ q (p₁.1 q)).toReal : EReal) = ∑ q : V × V, φ q (p₁.1 q) :=
      Finset.sum_congr rfl fun q _ ↦ EReal.coe_toReal (hp₁_top q) (hφ_bot q _)
    rw [coe_sum_ereal, hcongr]
  have hr₂ : ∑ q : V × V, (φ q (p₂.1 q)).toReal ≤ p₂.2 := by
    rw [← EReal.coe_le_coe_iff]
    refine le_trans ?_ hp₂
    have hcongr : ∑ q : V × V, ((φ q (p₂.1 q)).toReal : EReal) = ∑ q : V × V, φ q (p₂.1 q) :=
      Finset.sum_congr rfl fun q _ ↦ EReal.coe_toReal (hp₂_top q) (hφ_bot q _)
    rw [coe_sum_ereal, hcongr]
  linarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- If every off-diagonal `u i j` is monotone nondecreasing and continuous on `(0, ∞)`, then
`Papers.arxiv_2501_17996.mcfExtNegUtility u` is lower semicontinuous. -/
theorem lowerSemicontinuous_mcfExtNegUtility {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → V → ℝ → ℝ} (hmono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Set.Ioi 0))
    (hcont : ∀ i j, i ≠ j → ContinuousOn (u i j) (Set.Ioi 0)) :
    LowerSemicontinuous (mcfExtNegUtility u) := by
  simp_rw [funext (mcfExtNegUtility_def u)]
  refine lowerSemicontinuous_sum_ereal Finset.univ _ fun q _ ↦ ?_
  split_ifs with hq
  · exact lowerSemicontinuous_const
  · exact (lowerSemicontinuous_uExtNeg (hmono q.1 q.2 hq) (hcont q.1 q.2 hq)).comp
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) q)

/-- The Fenchel conjugate of the zero function `0 : ℝ → EReal` is the indicator of `{0}`. -/
theorem fenchelConjugate_zero_real_eq_erealIndicator :
    TauCeti.fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal) = TauCeti.erealIndicator ({0} : Set ℝ) := by
  ext y
  rw [TauCeti.fenchelConjugate_apply]
  by_cases hy : y = 0
  · subst hy
    rw [TauCeti.erealIndicator_of_mem (mem_singleton 0)]
    simp [innerₗ_apply_apply]
  · rw [TauCeti.erealIndicator_of_notMem (mem_singleton_iff.not.2 hy)]
    refine eq_top_iff.2 (le_iSup_iff.2 fun b hb ↦ ?_)
    induction b with
    | bot =>
      have h0 := hb 0
      simp at h0
    | coe r =>
      have h1 := hb ((r + 1) / y)
      simp only [Pi.zero_apply, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        EReal.coe_le_coe_iff] at h1
      rw [mul_comm, div_mul_cancel₀ _ hy] at h1
      linarith
    | top => exact le_rfl

/-- For `0 < β`, the proximal operator of the Fenchel conjugate of `0 : ℝ → EReal` is identically
`0`. -/
theorem proximalMap_fenchelConjugate_zero_real {β : ℝ≥0} (hβ : 0 < β) (y : ℝ) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal)) β y = 0 := by
  rw [fenchelConjugate_zero_real_eq_erealIndicator]
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator ({0} : Set ℝ)) :=
    TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty 0)
  have hconv : Convex ℝ {p : ℝ × ℝ | TauCeti.erealIndicator ({0} : Set ℝ) p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator ({0} : Set ℝ)) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hβ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hβ).2 ?_)).symm
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.erealIndicator_ne_bot _ _, by simp, fun x' ↦ ?_⟩
  by_cases hx' : x' = 0
  · subst hx'; simp
  · rw [TauCeti.erealIndicator_of_notMem (mem_singleton_iff.not.2 hx')]; exact le_top

private lemma mcf_coord_props {V : Type*} [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hconc : ∀ i j, i ≠ j → ConcaveOn ℝ (Set.Ioi 0) (u i j))
    (hmono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Set.Ioi 0)) (p : V × V) :
    let φ : V × V → ℝ → EReal := fun q s ↦
      if q.1 = q.2 then (0 : EReal) else uExtNeg (u q.1 q.2) s
    TauCeti.IsProper (φ p) ∧ Convex ℝ {q : ℝ × ℝ | φ p q.1 ≤ q.2} ∧
      LowerSemicontinuous (φ p) := by
  dsimp only
  split_ifs with hp
  · refine ⟨TauCeti.isProper_coe (0 : ℝ → ℝ), ?_, lowerSemicontinuous_const⟩
    intro r₁ hr₁ r₂ hr₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    nlinarith
  · exact ⟨isProper_uExtNeg _, convex_epigraph_uExtNeg (hconc p.1 p.2 hp),
      lowerSemicontinuous_uExtNeg (hmono p.1 p.2 hp) ((hconc p.1 p.2 hp).continuousOn isOpen_Ioi)⟩

/-- On any diagonal entry `(i, i)`, the dual proximal operator of
`Papers.arxiv_2501_17996.mcfExtNegUtility u` vanishes identically. -/
theorem proximalMap_fenchelConjugate_mcfExtNegUtility_self {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → V → ℝ → ℝ} (hconc : ∀ i j, i ≠ j → ConcaveOn ℝ (Set.Ioi 0) (u i j))
    (hmono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Set.Ioi 0))
    {β : ℝ≥0} (hβ : 0 < β) (Y : EuclideanSpace ℝ (V × V)) (i : V) :
    TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u))
        β Y (i, i) = 0 := by
  let φ : V × V → ℝ → EReal := fun q s ↦
    if q.1 = q.2 then (0 : EReal) else uExtNeg (u q.1 q.2) s
  have hcongr : mcfExtNegUtility u = fun T ↦ ∑ q, φ q (T q) :=
    funext (mcfExtNegUtility_def u)
  rw [hcongr, proximalMap_fenchelConjugate_sum φ (mcf_coord_props hconc hmono) hβ Y (i, i)]
  have hφii : φ (i, i) = (0 : ℝ → EReal) := by ext s; simp [φ]
  rw [hφii, proximalMap_fenchelConjugate_zero_real hβ]

/-- On any off-diagonal entry `(i, j)` (`i ≠ j`), the dual proximal operator of
`Papers.arxiv_2501_17996.mcfExtNegUtility u` reduces to the 1D dual proximal operator of
`Papers.arxiv_2501_17996.uExtNeg (u i j)`. -/
theorem proximalMap_fenchelConjugate_mcfExtNegUtility_ne {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → V → ℝ → ℝ} (hconc : ∀ i j, i ≠ j → ConcaveOn ℝ (Set.Ioi 0) (u i j))
    (hmono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Set.Ioi 0))
    {β : ℝ≥0} (hβ : 0 < β) (Y : EuclideanSpace ℝ (V × V)) {i j : V} (hij : i ≠ j) :
    TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u))
        β Y (i, j) =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u i j))) β (Y (i, j)) := by
  let φ : V × V → ℝ → EReal := fun q s ↦
    if q.1 = q.2 then (0 : EReal) else uExtNeg (u q.1 q.2) s
  have hcongr : mcfExtNegUtility u = fun T ↦ ∑ q, φ q (T q) :=
    funext (mcfExtNegUtility_def u)
  rw [hcongr, proximalMap_fenchelConjugate_sum φ (mcf_coord_props hconc hmono) hβ Y (i, j)]
  have hφij : φ (i, j) = uExtNeg (u i j) := by ext s; simp [φ, hij]
  rw [hφij]

end NetworkUtility

/-! ### Explicit 1D dual proximal formulas for logarithmic and power utilities -/

section ExplicitUtilities

/-- Weighted logarithmic utility `u(s) = w * log s`. -/
def weightedLogUtil (w s : ℝ) : ℝ := w * Real.log s

/-- Defining formula of `Papers.arxiv_2501_17996.weightedLogUtil`. -/
theorem weightedLogUtil_def (w s : ℝ) : weightedLogUtil w s = w * Real.log s := rfl

/-- For `w > 0`, `Papers.arxiv_2501_17996.weightedLogUtil w` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_weightedLogUtil {w : ℝ} (hw : 0 < w) :
    StrictConcaveOn ℝ (Set.Ioi 0) (weightedLogUtil w) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [weightedLogUtil_def, smul_eq_mul]
  have hlt := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt
  calc a * (w * Real.log x) + b * (w * Real.log y)
      = w * (a * Real.log x + b * Real.log y) := by ring
    _ < w * Real.log (a * x + b * y) := mul_lt_mul_of_pos_left hlt hw

/-- For `w > 0`, `Papers.arxiv_2501_17996.weightedLogUtil w` is strictly monotone on `(0, ∞)`. -/
theorem strictMonoOn_weightedLogUtil {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (weightedLogUtil w) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  simp only [weightedLogUtil_def]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_log hx hy hxy) hw

/-- For `w > 0`, `Papers.arxiv_2501_17996.weightedLogUtil w` tends to `-∞` as `s → 0⁺`. -/
theorem tendsto_weightedLogUtil_nhdsGT_zero {w : ℝ} (hw : 0 < w) :
    Tendsto (weightedLogUtil w) (𝓝[>] 0) atBot := by
  simp_rw [funext (weightedLogUtil_def w)]
  exact Real.tendsto_log_nhdsGT_zero.const_mul_atBot hw

/-- For `w > 0`, `Papers.arxiv_2501_17996.uExtNeg (Papers.arxiv_2501_17996.weightedLogUtil w) 0
= ⊤`. -/
theorem uExtNeg_weightedLogUtil_zero {w : ℝ} (hw : 0 < w) :
    uExtNeg (weightedLogUtil w) 0 = ⊤ := by
  by_contra htop
  have hbot : uExtNeg (weightedLogUtil w) 0 ≠ ⊥ := uExtNeg_ne_bot _ _
  set M := (uExtNeg (weightedLogUtil w) 0).toReal
  have hev : ∀ᶠ t in 𝓝[>] 0, weightedLogUtil w t ≤ -M - 1 :=
    tendsto_atBot.1 (tendsto_weightedLogUtil_nhdsGT_zero hw) (-M - 1)
  obtain ⟨t, htr, ht0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hle : ((-weightedLogUtil w t : ℝ) : EReal) ≤ (M : EReal) := by
    rw [EReal.coe_toReal htop hbot, uExtNeg_zero]
    exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦ ((-weightedLogUtil w s.1 : ℝ) : EReal)) ⟨t, ht0⟩
  rw [EReal.coe_le_coe_iff] at hle
  linarith

/-- Explicit Fenchel conjugate of `Papers.arxiv_2501_17996.uExtNeg
(Papers.arxiv_2501_17996.weightedLogUtil w)` for `w > 0`:
`⊤` for `y ≥ 0` and `w * log w - w - w * log (-y)` for `y < 0`. -/
theorem fenchelConjugate_uExtNeg_weightedLogUtil {w : ℝ} (hw : 0 < w) (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedLogUtil w)) y =
      if 0 ≤ y then ⊤ else ((w * Real.log w - w - w * Real.log (-y) : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  split_ifs with hy
  · by_contra htop
    have hbot : (⨆ x : ℝ, ((innerₗ ℝ x y : ℝ) : EReal) -
        uExtNeg (weightedLogUtil w) x) ≠ ⊥ := by
      simpa only [TauCeti.fenchelConjugate_apply] using
        (isProper_uExtNeg (weightedLogUtil w)).fenchelConjugate_ne_bot (innerₗ ℝ) y
    set r := (⨆ x : ℝ, ((innerₗ ℝ x y : ℝ) : EReal) - uExtNeg (weightedLogUtil w) x).toReal
    set s := Real.exp ((|r| + 1) / w)
    have hs : 0 < s := Real.exp_pos _
    have hle : ((innerₗ ℝ s y : ℝ) : EReal) - uExtNeg (weightedLogUtil w) s ≤ (r : EReal) := by
      rw [EReal.coe_toReal htop hbot]
      exact le_iSup (fun x : ℝ ↦ ((innerₗ ℝ x y : ℝ) : EReal) - uExtNeg (weightedLogUtil w) x) s
    rw [uExtNeg_of_pos hs, innerₗ_apply_apply] at hle
    simp only [RCLike.inner_apply, conj_trivial, weightedLogUtil_def, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    have hlog : Real.log s = (|r| + 1) / w := Real.log_exp _
    rw [hlog, sub_neg_eq_add, mul_div_cancel₀ _ hw.ne'] at hle
    have hsy : 0 ≤ y * s := mul_nonneg hy hs.le
    linarith [le_abs_self r]
  · have hy_neg : y < 0 := not_le.1 hy
    have hny : 0 < -y := neg_pos.2 hy_neg
    refine le_antisymm (iSup_le fun s ↦ ?_) ?_
    · rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [uExtNeg_of_neg hs, EReal.sub_top]; exact bot_le
      · rw [uExtNeg_weightedLogUtil_zero hw, EReal.sub_top]; exact bot_le
      · rw [uExtNeg_of_pos hs, innerₗ_apply_apply]
        simp only [RCLike.inner_apply, conj_trivial, weightedLogUtil_def, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have hpos : 0 < s * (-y) / w := by positivity
        have hlog_ineq := Real.log_le_sub_one_of_pos hpos
        have hlog_id : Real.log (s * (-y) / w) = Real.log s + Real.log (-y) - Real.log w := by
          rw [Real.log_div (mul_pos hs hny).ne' hw.ne', Real.log_mul hs.ne' hny.ne']
        rw [hlog_id] at hlog_ineq
        have hmul := mul_le_mul_of_nonneg_left hlog_ineq hw.le
        have hrw : w * (s * (-y) / w - 1) = -y * s - w := by field_simp
        rw [hrw] at hmul
        linarith
    · set s₀ := w / (-y)
      have hs₀ : 0 < s₀ := div_pos hw hny
      have hle := le_iSup (fun s : ℝ ↦
        ((innerₗ ℝ s y : ℝ) : EReal) - uExtNeg (weightedLogUtil w) s) s₀
      refine le_trans ?_ hle
      rw [uExtNeg_of_pos hs₀, innerₗ_apply_apply]
      simp only [RCLike.inner_apply, conj_trivial, weightedLogUtil_def, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hlog : Real.log s₀ = Real.log w - Real.log (-y) :=
        Real.log_div hw.ne' hny.ne'
      have hys₀ : y * s₀ = -w := by simp only [s₀]; field_simp [hy_neg.ne]
      rw [hlog, hys₀]
      linarith

/-- Explicit closed-form dual proximal operator for `Papers.arxiv_2501_17996.weightedLogUtil w`
(`w > 0`, `β > 0`): `prox_{β (-u)^*}(y) = (y - √(y^2 + 4 β w)) / 2`. -/
theorem proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil {w : ℝ} (hw : 0 < w)
    {β : ℝ≥0} (hβ : 0 < β) (y : ℝ) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedLogUtil w))) β y =
      (y - Real.sqrt (y ^ 2 + 4 * (β : ℝ) * w)) / 2 := by
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  set R := Real.sqrt (y ^ 2 + 4 * (β : ℝ) * w)
  set z := (y - R) / 2
  have hR2 : R ^ 2 = y ^ 2 + 4 * (β : ℝ) * w := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hz_neg : z < 0 := by
    have hlt : y < R := by nlinarith [sq_nonneg y]
    simp only [z]; linarith
  set s := w / (-z)
  have hs_pos : 0 < s := div_pos hw (neg_pos.2 hz_neg)
  have hquad : z ^ 2 - y * z - (β : ℝ) * w = 0 := by
    simp only [z]
    nlinarith [hR2]
  have hs_eq : (β : ℝ)⁻¹ * (y - z) = s := by
    simp only [s]
    have hnz : (-z) ≠ 0 := (neg_pos.2 hz_neg).ne'
    rw [← div_eq_inv_mul, div_eq_div_iff hβ'.ne' hnz]
    linarith [hquad]
  have hderiv : HasDerivAt (fun x ↦ weightedLogUtil w x) (w / s) s := by
    simpa only [weightedLogUtil_def, div_eq_mul_inv] using
      (Real.hasDerivAt_log hs_pos.ne').const_mul w
  have hz_sub_u : z ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg (weightedLogUtil w)) s := by
    have hzw : -(w / s) = z := by
      simp only [s]; field_simp
    rw [← hzw]
    exact mem_subdifferential_uExtNeg_of_hasDerivAt hs_pos
      (strictConcaveOn_weightedLogUtil hw).concaveOn hderiv
  have hs_sub_conj : ((β : ℝ)⁻¹ • (y - z)) ∈
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedLogUtil w))) z := by
    rw [smul_eq_mul, hs_eq]
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ ℝ) hz_sub_u
  have hprop : TauCeti.IsProper (uExtNeg (weightedLogUtil w)) := isProper_uExtNeg _
  have hconv : Convex ℝ {p : ℝ × ℝ | uExtNeg (weightedLogUtil w) p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_uExtNeg (strictConcaveOn_weightedLogUtil hw).concaveOn
  have hlsc : LowerSemicontinuous (uExtNeg (weightedLogUtil w)) :=
    lowerSemicontinuous_uExtNeg (strictMonoOn_weightedLogUtil hw).monotoneOn
      ((strictConcaveOn_weightedLogUtil hw).concaveOn.continuousOn isOpen_Ioi)
  have hconj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hprop hconv hlsc
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hconj_prop
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _) hβ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hconj_prop
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _) hβ).2 hs_sub_conj)).symm

/-- Weighted power utility `u(s) = w * s ^ γ`. -/
def weightedPowerUtil (w γ s : ℝ) : ℝ := w * s ^ γ

/-- Defining formula of `Papers.arxiv_2501_17996.weightedPowerUtil`. -/
theorem weightedPowerUtil_def (w γ s : ℝ) : weightedPowerUtil w γ s = w * s ^ γ := rfl

/-- For `w > 0` and `0 < γ < 1`, `Papers.arxiv_2501_17996.weightedPowerUtil w γ` is strictly
concave on `(0, ∞)`. -/
theorem strictConcaveOn_weightedPowerUtil {w γ : ℝ} (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (weightedPowerUtil w γ) := by
  have hrpow := (Real.strictConcaveOn_rpow hγ0 hγ1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [weightedPowerUtil_def, smul_eq_mul]
  have hlt := hrpow.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt
  calc a * (w * x ^ γ) + b * (w * y ^ γ)
      = w * (a * x ^ γ + b * y ^ γ) := by ring
    _ < w * (a * x + b * y) ^ γ := mul_lt_mul_of_pos_left hlt hw

/-- For `w > 0` and `0 < γ`, `Papers.arxiv_2501_17996.weightedPowerUtil w γ` is strictly monotone
on `(0, ∞)`. -/
theorem strictMonoOn_weightedPowerUtil {w γ : ℝ} (hw : 0 < w) (hγ0 : 0 < γ) :
    StrictMonoOn (weightedPowerUtil w γ) (Set.Ioi 0) := fun _ hx _ _ hxy ↦ by
  simp only [weightedPowerUtil_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hx) hxy hγ0) hw

/-- For `w > 0` and `0 < γ`, `Papers.arxiv_2501_17996.uExtNeg
(Papers.arxiv_2501_17996.weightedPowerUtil w γ) 0 = 0`. -/
theorem uExtNeg_weightedPowerUtil_zero {w γ : ℝ} (hw : 0 < w) (hγ0 : 0 < γ) :
    uExtNeg (weightedPowerUtil w γ) 0 = 0 := by
  rw [uExtNeg_zero]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rw [weightedPowerUtil_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact neg_nonpos.2 (mul_nonneg hw.le (Real.rpow_nonneg t.2.le γ))
  · by_contra! hlt
    have hbot : (⨆ t : Set.Ioi (0 : ℝ), ((-weightedPowerUtil w γ t.1 : ℝ) : EReal)) ≠ ⊥ := by
      simpa only [uExtNeg_zero] using uExtNeg_ne_bot (weightedPowerUtil w γ) 0
    have htop : (⨆ t : Set.Ioi (0 : ℝ), ((-weightedPowerUtil w γ t.1 : ℝ) : EReal)) ≠ ⊤ :=
      hlt.ne_top
    set r := (⨆ t : Set.Ioi (0 : ℝ), ((-weightedPowerUtil w γ t.1 : ℝ) : EReal)).toReal
    have hr_neg : r < 0 := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot, EReal.coe_zero]
      exact hlt
    have hcont : ContinuousAt (fun t : ℝ ↦ -(w * t ^ γ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const hγ0.le)).neg.continuousAt
    have hev : ∀ᶠ t in 𝓝[>] 0, r < -(w * t ^ γ) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by simpa [Real.zero_rpow hγ0.ne'] using hr_neg))
    obtain ⟨t, htr, ht0⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hle : ((-weightedPowerUtil w γ t : ℝ) : EReal) ≤ (r : EReal) := by
      rw [EReal.coe_toReal htop hbot]
      exact le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ((-weightedPowerUtil w γ x.1 : ℝ) : EReal))
        ⟨t, ht0⟩
    rw [weightedPowerUtil_def, EReal.coe_le_coe_iff] at hle
    linarith

private lemma weightedPowerUtil_rpow_eq {w γ β : ℝ} (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 < β) {y t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs_eq : s = (y + t) / β) :
    let c₁ := γ / (1 - γ)
    let c₂ := β * (1 / γ - 1) * (w * γ) ^ (1 / (1 - γ))
    (t = w * γ * s ^ (γ - 1) ↔ t ^ (c₁ + 2) + y * t ^ (c₁ + 1) - c₁ * c₂ = 0) := by
  intro c₁ c₂
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hc1_1 : c₁ + 1 = 1 / (1 - γ) := by
    simp only [c₁]; field_simp; ring
  have hc1_2 : c₁ + 2 = 1 / (1 - γ) + 1 := by linarith
  have hc1c2 : c₁ * c₂ = β * (w * γ) ^ (1 / (1 - γ)) := by
    simp only [c₁, c₂]; field_simp
  have hpow_split : t ^ (c₁ + 2) + y * t ^ (c₁ + 1) = t ^ (1 / (1 - γ)) * (t + y) := by
    rw [hc1_2, hc1_1, Real.rpow_add ht, Real.rpow_one]
    ring
  have hty : t + y = β * s := by rw [hs_eq]; field_simp; ring
  have hpow_inv : (w * γ) ^ (1 / (1 - γ)) = t ^ (1 / (1 - γ)) * s ↔
      t = w * γ * s ^ (γ - 1) := by
    have hwγ : 0 < w * γ := mul_pos hw hγ0
    have hinv : (s ^ (1 - γ)) ^ (1 / (1 - γ)) = s := by
      rw [← Real.rpow_mul hs.le, mul_one_div_cancel h1γ.ne', Real.rpow_one]
    have hinv2 : ((w * γ) ^ (1 / (1 - γ))) ^ (1 - γ) = w * γ := by
      rw [← Real.rpow_mul hwγ.le, one_div_mul_cancel h1γ.ne', Real.rpow_one]
    constructor
    · intro h
      have hpow := congrArg (fun x ↦ x ^ (1 - γ)) h
      rw [hinv2, Real.mul_rpow (Real.rpow_nonneg ht.le _) hs.le,
        ← Real.rpow_mul ht.le, one_div_mul_cancel h1γ.ne', Real.rpow_one] at hpow
      have hneg : s ^ (γ - 1) = (s ^ (1 - γ))⁻¹ := by
        rw [← Real.rpow_neg hs.le, neg_sub]
      rw [hneg, eq_comm, mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hs _).ne']
      exact hpow
    · intro h
      have hpos_eq : t * s ^ (1 - γ) = w * γ := by
        rw [h, mul_assoc, ← Real.rpow_add hs, show γ - 1 + (1 - γ) = 0 by ring,
          Real.rpow_zero, mul_one]
      have hpow := congrArg (fun x ↦ x ^ (1 / (1 - γ))) hpos_eq
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hs.le _), hinv] at hpow
      exact hpow.symm
  rw [hpow_split, hty, hc1c2, sub_eq_zero]
  constructor
  · intro h
    have h' := hpow_inv.2 h
    calc t ^ (1 / (1 - γ)) * (β * s) = β * (t ^ (1 / (1 - γ)) * s) := by ring
      _ = β * (w * γ) ^ (1 / (1 - γ)) := by rw [h']
  · intro h
    refine hpow_inv.1 ?_
    have h' : β * (t ^ (1 / (1 - γ)) * s) = β * (w * γ) ^ (1 / (1 - γ)) := by
      linarith [h]
    exact mul_left_cancel₀ hβ.ne' h'.symm

/-- Characterization of the dual proximal operator of `Papers.arxiv_2501_17996.uExtNeg
(weightedPowerUtil w γ)`
for `w > 0`, `0 < γ < 1`, and `β > 0`: `z := prox_{β (-u)^*}(y)` is the unique negative real
number satisfying `(-z)^(c₁ + 2) + y * (-z)^(c₁ + 1) - c₁ * c₂ = 0`. -/
theorem proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil {w γ : ℝ} (hw : 0 < w)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {β : ℝ≥0} (hβ : 0 < β) (y : ℝ) :
    let c₁ := γ / (1 - γ)
    let c₂ := (β : ℝ) * (1 / γ - 1) * (w * γ) ^ (1 / (1 - γ))
    let z := TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ))) β y
    z < 0 ∧ (-z) ^ (c₁ + 2) + y * (-z) ^ (c₁ + 1) - c₁ * c₂ = 0 ∧
      ∀ z' < 0, (-z') ^ (c₁ + 2) + y * (-z') ^ (c₁ + 1) - c₁ * c₂ = 0 → z' = z := by
  intro c₁ c₂ z
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  have hprop : TauCeti.IsProper (uExtNeg (weightedPowerUtil w γ)) := isProper_uExtNeg _
  have hconv : Convex ℝ {p : ℝ × ℝ | uExtNeg (weightedPowerUtil w γ) p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_uExtNeg (strictConcaveOn_weightedPowerUtil hw hγ0 hγ1).concaveOn
  have hlsc : LowerSemicontinuous (uExtNeg (weightedPowerUtil w γ)) :=
    lowerSemicontinuous_uExtNeg (strictMonoOn_weightedPowerUtil hw hγ0).monotoneOn
      ((strictConcaveOn_weightedPowerUtil hw hγ0 hγ1).concaveOn.continuousOn isOpen_Ioi)
  have hconj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hprop hconv hlsc
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ))) =
      uExtNeg (weightedPowerUtil w γ) :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc (uExtNeg_ne_bot _)
  set s := (β : ℝ)⁻¹ * (y - z)
  have hs_sub_conj : s ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ))) z := by
    simpa only [s, smul_eq_mul] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential hconj_prop
        (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _)
        (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _) hβ y
  have hz_sub_u : z ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ)) s := by
    have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) (y := z)
      (by rw [flip_innerₗ]; exact congrFun hbiconj s)
    rw [flip_innerₗ] at hiff
    exact hiff.1 hs_sub_conj
  have hs_nonneg : 0 ≤ s := by
    by_contra! hneg
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hz_sub_u
    rw [uExtNeg_of_neg hneg] at htop
    exact htop rfl
  have hs_pos : 0 < s := by
    refine hs_nonneg.lt_of_ne' fun hs0 ↦ ?_
    rw [hs0] at hz_sub_u
    have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
    set t₀ := (w / (2 * (|z| + 1))) ^ (1 / (1 - γ))
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hz_sub_u t₀
    rw [uExtNeg_weightedPowerUtil_zero hw hγ0, uExtNeg_of_pos ht₀, innerₗ_apply_apply,
      weightedPowerUtil_def, sub_zero, zero_add] at hle
    simp only [RCLike.inner_apply, conj_trivial, EReal.coe_le_coe_iff] at hle
    have htpow : t₀ ^ (1 - γ) = w / (2 * (|z| + 1)) := by
      simp only [t₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1γ.ne', Real.rpow_one]
    have hmul : t₀ * t₀ ^ (-γ) = t₀ ^ (1 - γ) := by
      have ht1 := Real.rpow_add ht₀ 1 (-γ)
      rw [Real.rpow_one, ← sub_eq_add_neg] at ht1
      exact ht1.symm
    have hle2 : w ≤ t₀ ^ (1 - γ) * (-z) := by
      have hpos : 0 < t₀ ^ (-γ) := Real.rpow_pos_of_pos ht₀ _
      have hmul' := mul_le_mul_of_nonneg_right (show w * t₀ ^ γ ≤ t₀ * (-z) by linarith) hpos.le
      rw [mul_assoc, ← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero, mul_one, mul_assoc,
        mul_comm (-z), ← mul_assoc, hmul] at hmul'
      exact hmul'
    rw [htpow] at hle2
    have hbd : w / (2 * (|z| + 1)) * (-z) ≤ w / 2 := by
      have hneg_le : -z ≤ |z| + 1 := by linarith [neg_le_abs z]
      calc w / (2 * (|z| + 1)) * (-z)
          ≤ w / (2 * (|z| + 1)) * (|z| + 1) := mul_le_mul_of_nonneg_left hneg_le (by positivity)
        _ = w / 2 := by field_simp
    linarith
  have hderiv : HasDerivAt (fun x ↦ weightedPowerUtil w γ x) (w * γ * s ^ (γ - 1)) s := by
    simpa only [weightedPowerUtil_def, mul_assoc] using
      (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).const_mul w
  have hz_eq : z = -(w * γ * s ^ (γ - 1)) :=
    eq_neg_deriv_of_mem_subdifferential_uExtNeg hs_pos hderiv hz_sub_u
  have hz_neg : z < 0 := by
    rw [hz_eq]
    exact neg_lt_zero.2 (mul_pos (mul_pos hw hγ0) (Real.rpow_pos_of_pos hs_pos _))
  have hs_rw : s = (y + (-z)) / β := by
    simp only [s]; field_simp; ring
  have heq : (-z) ^ (c₁ + 2) + y * (-z) ^ (c₁ + 1) - c₁ * c₂ = 0 :=
    (weightedPowerUtil_rpow_eq hw hγ0 hγ1 hβ' (neg_pos.2 hz_neg) hs_pos hs_rw).1
      (by rw [hz_eq, neg_neg])
  refine ⟨hz_neg, heq, fun z' hz' heq' ↦ ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have ht'_pos : 0 < -z' := neg_pos.2 hz'
  have hc1c2_pos : 0 < c₁ * c₂ := by
    have hc1 : 0 < c₁ := div_pos hγ0 h1γ
    have hc2 : 0 < c₂ := mul_pos (mul_pos hβ' (sub_pos.2 (one_lt_one_div hγ0 hγ1)))
      (Real.rpow_pos_of_pos (mul_pos hw hγ0) _)
    exact mul_pos hc1 hc2
  have hc1_1 : c₁ + 1 = 1 / (1 - γ) := by simp only [c₁]; field_simp; ring
  have hc1_2 : c₁ + 2 = 1 / (1 - γ) + 1 := by linarith
  have hfac : (-z') ^ (1 / (1 - γ)) * (-z' + y) = c₁ * c₂ := by
    have hsplit : (-z') ^ (c₁ + 2) + y * (-z') ^ (c₁ + 1) =
        (-z') ^ (1 / (1 - γ)) * (-z' + y) := by
      rw [hc1_2, hc1_1, Real.rpow_add ht'_pos, Real.rpow_one]
      ring
    linarith
  have hzy'_pos : 0 < -z' + y := by
    have hpow_pos : 0 < (-z') ^ (1 / (1 - γ)) := Real.rpow_pos_of_pos ht'_pos _
    nlinarith
  set s' := (y + (-z')) / β
  have hs'_pos : 0 < s' := div_pos (by linarith) hβ'
  have hz'_eq : z' = -(w * γ * s' ^ (γ - 1)) := by
    have hpow' := (weightedPowerUtil_rpow_eq hw hγ0 hγ1 hβ' ht'_pos hs'_pos rfl).2 heq'
    linarith
  have hderiv' : HasDerivAt (fun x ↦ weightedPowerUtil w γ x) (w * γ * s' ^ (γ - 1)) s' := by
    simpa only [weightedPowerUtil_def, mul_assoc] using
      (Real.hasDerivAt_rpow_const (Or.inl hs'_pos.ne')).const_mul w
  have hz'_sub : z' ∈ TauCeti.subdifferential (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ)) s' := by
    rw [hz'_eq]
    exact mem_subdifferential_uExtNeg_of_hasDerivAt hs'_pos
      (strictConcaveOn_weightedPowerUtil hw hγ0 hγ1).concaveOn hderiv'
  have hs'_sub_conj : ((β : ℝ)⁻¹ • (y - z')) ∈
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil w γ))) z' := by
    have hs'_rw : (β : ℝ)⁻¹ • (y - z') = s' := by
      simp only [s', smul_eq_mul]; field_simp; ring
    rw [hs'_rw]
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ ℝ) hz'_sub
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hconj_prop
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _) hβ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hconj_prop
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _) hβ).2 hs'_sub_conj)

end ExplicitUtilities

/-! ### Concrete non-vacuity evaluations -/

section Witnesses

/-- Concrete evaluation of the weighted logarithmic dual proximal operator at `w = 1`, `β = 1`,
`y = 0`, returning `-1`. -/
theorem proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil_one_one_zero :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedLogUtil 1))) 1 0 =
      -1 := by
  rw [proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil zero_lt_one zero_lt_one 0]
  rw [show (0 : ℝ) ^ 2 + 4 * ((1 : ℝ≥0) : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete evaluation of the weighted power dual proximal operator at `w = 1`, `γ = 1 / 2`,
`β = 1`, `y = 0`, verifying `z < 0` and `(-z) ^ 3 = 1 / 4`. -/
theorem proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil_one_half_one_zero :
    let z := TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil 1 (1 / 2)))) 1 0
    z < 0 ∧ (-z) ^ (3 : ℝ) = (1 / 4 : ℝ) := by
  have h := proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil
    (w := 1) (γ := 1 / 2) zero_lt_one (by norm_num) (by norm_num) (β := 1) zero_lt_one 0
  dsimp only at h
  simp only [NNReal.coe_one] at h
  norm_num at h
  refine ⟨h.1, ?_⟩
  simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
    sub_eq_zero.1 h.2.1

/-- Non-vacuity witness for `Papers.arxiv_2501_17996.mcfExtNegUtility` on a two-node network (`Fin
2`) with heterogeneous logarithmic and power edge utilities at `β = 1` and `Y = 0`: diagonal entries
vanish, the `(0, 1)` logarithmic entry evaluates to `-1`, and the `(1, 0)` power entry `z` satisfies
`z < 0` and `(-z) ^ 3 = 1 / 4`. -/
theorem proximalMap_fenchelConjugate_mcfExtNegUtility_fin2_witness :
    let u : Fin 2 → Fin 2 → ℝ → ℝ := fun i j ↦
      if i = 0 ∧ j = 1 then weightedLogUtil 1 else weightedPowerUtil 1 (1 / 2)
    let P := TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2))) (mcfExtNegUtility u))
      1 0
    P (0, 0) = 0 ∧ P (1, 1) = 0 ∧ P (0, 1) = -1 ∧ P (1, 0) < 0 ∧ (-P (1, 0)) ^ (3 : ℝ) = 1 / 4 := by
  intro u P
  have hconc : ∀ i j : Fin 2, i ≠ j → ConcaveOn ℝ (Set.Ioi 0) (u i j) := by
    intro i j _
    dsimp only [u]
    split_ifs
    · exact (strictConcaveOn_weightedLogUtil zero_lt_one).concaveOn
    · exact (strictConcaveOn_weightedPowerUtil zero_lt_one (by norm_num) (by norm_num)).concaveOn
  have hmono : ∀ i j : Fin 2, i ≠ j → MonotoneOn (u i j) (Set.Ioi 0) := by
    intro i j _
    dsimp only [u]
    split_ifs
    · exact (strictMonoOn_weightedLogUtil zero_lt_one).monotoneOn
    · exact (strictMonoOn_weightedPowerUtil zero_lt_one (by norm_num)).monotoneOn
  have h00 : P (0, 0) = 0 :=
    proximalMap_fenchelConjugate_mcfExtNegUtility_self hconc hmono zero_lt_one 0 0
  have h11 : P (1, 1) = 0 :=
    proximalMap_fenchelConjugate_mcfExtNegUtility_self hconc hmono zero_lt_one 0 1
  have h01 : P (0, 1) = -1 := by
    have hne := proximalMap_fenchelConjugate_mcfExtNegUtility_ne hconc hmono zero_lt_one 0
      (show (0 : Fin 2) ≠ 1 by decide)
    have hu01 : u 0 1 = weightedLogUtil 1 := by simp [u]
    have hlog := proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil_one_one_zero
    simpa [P, hu01] using hne.trans hlog
  have h10 : P (1, 0) < 0 ∧ (-P (1, 0)) ^ (3 : ℝ) = 1 / 4 := by
    have hne := proximalMap_fenchelConjugate_mcfExtNegUtility_ne hconc hmono zero_lt_one 0
      (show (1 : Fin 2) ≠ 0 by decide)
    have hu10 : u 1 0 = weightedPowerUtil 1 (1 / 2) := by simp [u]
    have hw := proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil_one_half_one_zero
    have heq : P (1, 0) = TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (weightedPowerUtil 1 (1 / 2)))) 1 0 := by
      simpa [P, hu10] using hne
    simpa [heq] using hw
  exact ⟨h00, h11, h01, h10.1, h10.2⟩

end Witnesses

end Papers.arxiv_2501_17996
