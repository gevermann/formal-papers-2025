module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04650.Criteria

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Closure Properties for Weierstrass Functions

Product, power, composition, and real-power closure theorems for Weierstrass functions on the
intervals `(0, 1]` and `[1, ∞)`, formalizing and repairing Corollary 2, Remark 2,
Corollary 3, and Corollary 4 in Section 2 of Halina Wiśniewska,
*"Weierstrass functions and a generalization of the additive-multiplicative Weierstrass
inequality"* (`arXiv:2512.04650v1`), verified using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_04650.isWeierstrassFun_mul_of_monotoneOn`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_mul_of_antitoneOn`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_monotoneOn`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_antitoneOn`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_monotoneOn_interior`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_finset_prod_of_antitoneOn_interior`:
  repaired binary and finite (`k ≥ 2`) product closure theorems for positive `C^1` submultiplicative
  functions normalized at `1` sharing a common monotonicity direction (both full-domain and
  interior-domain `weierstrassDerivOp` monotonicity forms).
* `Papers.arxiv_2512_04650.isWeierstrassFun_pow`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_pow_of_isWeierstrassFun`:
  repaired natural-number power closure theorems (Remark 2).
* `Papers.arxiv_2512_04650.isLeftWeierstrass_comp`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_comp`:
  composition closure theorems for `l`-Weierstrass and Weierstrass self-maps (Corollary 3).
* `Papers.arxiv_2512_04650.isWeierstrassFun_rpow`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_rpow_of_contDiffOn`:
  real-power closure theorems (`1 ≤ α` in general and `1 < α` for `C^1` functions, Corollary 4).
* `Papers.arxiv_2512_04650.isWeierstrassFun_mul_self_Ici_one`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_prod_two_sq_Ici_one`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_prod_sq_Ici_one`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_sq_Ici_one`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_sq_comp_sq_Ici_one`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_rpow_three_halves_Ici_one`:
  unconditional non-degenerate witnesses on `[1, ∞)` instantiating Corollaries 2, 3, and 4 and
  Remark 2.

## Formalization notes

* In `arXiv:2512.04650v1` Corollary 2 (`\label{lem1}`, lines 216–227) and Remark 2
  (lines 230–232), positivity of the factors on `J` (as in Definition 1) and a shared
  monotonicity direction among all factors are explicitly assumed; see
  `Papers/arxiv_2512_04650/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2512_04650/Errata.lean` for details and counterexamples.
* For Corollary 4, `Papers.arxiv_2512_04650.isWeierstrassFun_rpow_of_contDiffOn`
  matches the paper's `1 < α` and `ContDiffOn ℝ 1 f J` hypotheses directly, while
  `Papers.arxiv_2512_04650.isWeierstrassFun_rpow` also covers the general `1 ≤ α` case.
-/

public section

namespace Papers.arxiv_2512_04650

section ContinuityHelpers

open scoped Topology

private lemma IsWeierstrassInterval.uniqueDiffOn {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    UniqueDiffOn ℝ J := by
  rw [isWeierstrassInterval_iff] at hJ
  rcases hJ with rfl | rfl
  · exact uniqueDiffOn_Ioc (0 : ℝ) 1
  · exact uniqueDiffOn_Ici (1 : ℝ)

private lemma IsWeierstrassInterval.mul_mem_interior {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {x y : ℝ} (hx : x ∈ interior J) (hy : y ∈ interior J) :
    x * y ∈ interior J := by
  rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
  · rw [interior_Ioc] at hx hy ⊢
    exact ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  · rw [interior_Ici] at hx hy ⊢
    exact one_lt_mul_of_lt_of_le hx hy.le

private lemma IsWeierstrassInterval.mem_closure_interior {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {x : ℝ} (hx : x ∈ J) :
    x ∈ closure (interior J) := by
  rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
  · rw [interior_Ioc, closure_Ioo zero_ne_one]
    exact ⟨hx.1.le, hx.2⟩
  · rw [interior_Ici, closure_Ioi]
    exact hx

private lemma monotoneOn_of_continuousOn_interior {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {h : ℝ → ℝ} (hcont : ContinuousOn h J) (hmono : MonotoneOn h (interior J)) :
    MonotoneOn h J := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
  · have hx_int : x ∈ interior (Set.Ioc (0 : ℝ) 1) := by
      rw [interior_Ioc]
      exact ⟨hx.1, hlt.trans_le hy.2⟩
    rcases eq_or_lt_of_le hy.2 with hy1 | hy_lt
    · subst hy1
      have hsub_int : Set.Ioo x 1 ⊆ interior (Set.Ioc (0 : ℝ) 1) := by
        rw [interior_Ioc]
        exact fun z hz ↦ ⟨hx.1.trans hz.1, hz.2⟩
      have hsub_J : Set.Ioo x 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
        hsub_int.trans interior_subset
      have : Filter.NeBot (𝓝[Set.Ioo x 1] 1) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
        exact ⟨hlt.le, le_rfl⟩
      have htend : Filter.Tendsto h (𝓝[Set.Ioo x 1] 1) (𝓝 (h 1)) :=
        (hcont 1 hy).mono hsub_J
      have hev : ∀ᶠ z in 𝓝[Set.Ioo x 1] 1, h x ≤ h z :=
        eventually_nhdsWithin_of_forall fun z hz ↦ hmono hx_int (hsub_int hz) hz.1.le
      exact ge_of_tendsto htend hev
    · have hy_int : y ∈ interior (Set.Ioc (0 : ℝ) 1) := by
        rw [interior_Ioc]
        exact ⟨hx.1.trans hlt, hy_lt⟩
      exact hmono hx_int hy_int hlt.le
  · have hy_int : y ∈ interior (Set.Ici (1 : ℝ)) := by
      rw [interior_Ici]
      exact lt_of_le_of_lt hx hlt
    rcases eq_or_lt_of_le hx with hx1 | hx_gt
    · subst hx1
      have hsub_int : Set.Ioo 1 y ⊆ interior (Set.Ici (1 : ℝ)) := by
        rw [interior_Ici]
        exact fun z hz ↦ hz.1
      have hsub_J : Set.Ioo 1 y ⊆ Set.Ici (1 : ℝ) :=
        hsub_int.trans interior_subset
      have : Filter.NeBot (𝓝[Set.Ioo 1 y] 1) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
        exact ⟨le_rfl, hlt.le⟩
      have htend : Filter.Tendsto h (𝓝[Set.Ioo 1 y] 1) (𝓝 (h 1)) :=
        (hcont 1 hx).mono hsub_J
      have hev : ∀ᶠ z in 𝓝[Set.Ioo 1 y] 1, h z ≤ h y :=
        eventually_nhdsWithin_of_forall fun z hz ↦ hmono (hsub_int hz) hy_int hz.2.le
      exact le_of_tendsto htend hev
    · have hx_int : x ∈ interior (Set.Ici (1 : ℝ)) := by
        rw [interior_Ici]
        exact hx_gt
      exact hmono hx_int hy_int hlt.le

private lemma continuousOn_weierstrassDerivOp {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f J) :
    ContinuousOn (weierstrassDerivOp f J) J := by
  have hf' : ContDiffOn ℝ 0 (derivWithin f J) J :=
    hf.derivWithin hJ.uniqueDiffOn (by norm_num)
  simpa only [weierstrassDerivOp_def, id_eq] using continuousOn_id.fun_mul hf'.continuousOn

private lemma continuousOn_extend_ineq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {F : ℝ → ℝ} (hcont : ContinuousOn F J)
    (hineq : ∀ x ∈ interior J, ∀ y ∈ interior J, F x + F y - 1 ≤ F (x * y)) :
    ∀ x ∈ J, ∀ y ∈ J, F x + F y - 1 ≤ F (x * y) := by
  have hstep1 : ∀ x ∈ J, ∀ y ∈ interior J, F x + F y - 1 ≤ F (x * y) := by
    intro x hx y hy
    have : Filter.NeBot (𝓝[interior J] x) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hJ.mem_closure_interior hx)
    have hFx : Filter.Tendsto F (𝓝[interior J] x) (𝓝 (F x)) :=
      (hcont x hx).mono interior_subset
    have hmul_tend :
        Filter.Tendsto (fun t ↦ t * y) (𝓝[interior J] x) (𝓝[interior J] (x * y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ hJ.mul_mem_interior ht hy
    have hFxy : Filter.Tendsto (fun t ↦ F (t * y)) (𝓝[interior J] x) (𝓝 (F (x * y))) :=
      ((hcont (x * y) (hJ.mul_mem hx (interior_subset hy))).mono
        interior_subset).tendsto.comp hmul_tend
    have hlhs :
        Filter.Tendsto (fun t ↦ F t + F y - 1) (𝓝[interior J] x) (𝓝 (F x + F y - 1)) :=
      (hFx.add tendsto_const_nhds).sub tendsto_const_nhds
    have hev : ∀ᶠ t in 𝓝[interior J] x, F t + F y - 1 ≤ F (t * y) :=
      eventually_nhdsWithin_of_forall fun t ht ↦ hineq t ht y hy
    exact le_of_tendsto_of_tendsto hlhs hFxy hev
  intro x hx y hy
  have : Filter.NeBot (𝓝[interior J] y) :=
    mem_closure_iff_nhdsWithin_neBot.mp (hJ.mem_closure_interior hy)
  have hFy : Filter.Tendsto F (𝓝[interior J] y) (𝓝 (F y)) :=
    (hcont y hy).mono interior_subset
  have hmul_tend : Filter.Tendsto (fun s ↦ x * s) (𝓝[interior J] y) (𝓝[J] (x * y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ hJ.mul_mem hx (interior_subset hs)
  have hFxy : Filter.Tendsto (fun s ↦ F (x * s)) (𝓝[interior J] y) (𝓝 (F (x * y))) :=
    (hcont (x * y) (hJ.mul_mem hx hy)).tendsto.comp hmul_tend
  have hlhs : Filter.Tendsto (fun s ↦ F x + F s - 1) (𝓝[interior J] y) (𝓝 (F x + F y - 1)) :=
    (tendsto_const_nhds.add hFy).sub tendsto_const_nhds
  have hev : ∀ᶠ s in 𝓝[interior J] y, F x + F s - 1 ≤ F (x * s) :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hstep1 x hx s hs
  exact le_of_tendsto_of_tendsto hlhs hFxy hev

end ContinuityHelpers

section ClosureProperties

private lemma submultiplicative_mul {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f g : ℝ → ℝ}
    (hfpos : ∀ x ∈ J, 0 < f x) (hgpos : ∀ x ∈ J, 0 < g x)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J) :
    IsSubmultiplicativeOn (fun x ↦ f x * g x) J := by
  intro x hx y hy
  exact (mul_le_mul (hfsub x hx y hy) (hgsub x hx y hy)
    (hgpos (x * y) (hJ.mul_mem hx hy)).le (mul_pos (hfpos x hx) (hfpos y hy)).le).trans_eq
    (by ring)

private lemma weierstrassDerivOp_mul_eq {J : Set ℝ}
    {f g : ℝ → ℝ} (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    {x : ℝ} (hx : x ∈ J) :
    weierstrassDerivOp (fun t ↦ f t * g t) J x =
      weierstrassDerivOp f J x * g x + f x * weierstrassDerivOp g J x := by
  rw [weierstrassDerivOp_apply, weierstrassDerivOp_apply, weierstrassDerivOp_apply,
    derivWithin_fun_mul (hfc.differentiableOn_one x hx) (hgc.differentiableOn_one x hx)]
  ring

private lemma weierstrassFun_mul_bundle_of_monotoneOn {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f g : ℝ → ℝ}
    (hfpos : ∀ x ∈ J, 0 < f x) (hgpos : ∀ x ∈ J, 0 < g x)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J)
    (hgop : MonotoneOn (weierstrassDerivOp g J) J)
    (hfmono : MonotoneOn f J) (hgmono : MonotoneOn g J) :
    (∀ x ∈ J, 0 < f x * g x) ∧ (f 1 * g 1 = 1) ∧ ContDiffOn ℝ 1 (fun x ↦ f x * g x) J ∧
      IsSubmultiplicativeOn (fun x ↦ f x * g x) J ∧
      MonotoneOn (weierstrassDerivOp (fun x ↦ f x * g x) J) J ∧
      MonotoneOn (fun x ↦ f x * g x) J := by
  have hpos : ∀ x ∈ J, 0 < f x * g x := fun x hx ↦ mul_pos (hfpos x hx) (hgpos x hx)
  have h1 : f 1 * g 1 = 1 := by rw [hf1, hg1, mul_one]
  have hc : ContDiffOn ℝ 1 (fun x ↦ f x * g x) J := hfc.mul hgc
  have hsub := submultiplicative_mul hJ hfpos hgpos hfsub hgsub
  have hop : MonotoneOn (weierstrassDerivOp (fun x ↦ f x * g x) J) J := by
    intro x hx y hy hxy
    rw [weierstrassDerivOp_mul_eq hfc hgc hx, weierstrassDerivOp_mul_eq hfc hgc hy]
    have hfx_op : 0 ≤ weierstrassDerivOp f J x :=
      mul_nonneg (hJ.pos_of_mem hx).le hfmono.derivWithin_nonneg
    have hgx_op : 0 ≤ weierstrassDerivOp g J x :=
      mul_nonneg (hJ.pos_of_mem hx).le hgmono.derivWithin_nonneg
    exact add_le_add
      (mul_le_mul (hfop hx hy hxy) (hgmono hx hy hxy) (hgpos x hx).le
        (hfx_op.trans (hfop hx hy hxy)))
      (mul_le_mul (hfmono hx hy hxy) (hgop hx hy hxy) hgx_op (hfpos y hy).le)
  have hmono : MonotoneOn (fun x ↦ f x * g x) J := fun x hx y hy hxy ↦
    mul_le_mul (hfmono hx hy hxy) (hgmono hx hy hxy) (hgpos x hx).le (hfpos y hy).le
  exact ⟨hpos, h1, hc, hsub, hop, hmono⟩

private lemma weierstrassFun_mul_bundle_of_antitoneOn {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f g : ℝ → ℝ}
    (hfpos : ∀ x ∈ J, 0 < f x) (hgpos : ∀ x ∈ J, 0 < g x)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J)
    (hgop : MonotoneOn (weierstrassDerivOp g J) J)
    (hfanti : AntitoneOn f J) (hganti : AntitoneOn g J) :
    (∀ x ∈ J, 0 < f x * g x) ∧ (f 1 * g 1 = 1) ∧ ContDiffOn ℝ 1 (fun x ↦ f x * g x) J ∧
      IsSubmultiplicativeOn (fun x ↦ f x * g x) J ∧
      MonotoneOn (weierstrassDerivOp (fun x ↦ f x * g x) J) J ∧
      AntitoneOn (fun x ↦ f x * g x) J := by
  have hpos : ∀ x ∈ J, 0 < f x * g x := fun x hx ↦ mul_pos (hfpos x hx) (hgpos x hx)
  have h1 : f 1 * g 1 = 1 := by rw [hf1, hg1, mul_one]
  have hc : ContDiffOn ℝ 1 (fun x ↦ f x * g x) J := hfc.mul hgc
  have hsub := submultiplicative_mul hJ hfpos hgpos hfsub hgsub
  have hop : MonotoneOn (weierstrassDerivOp (fun x ↦ f x * g x) J) J := by
    intro x hx y hy hxy
    rw [weierstrassDerivOp_mul_eq hfc hgc hx, weierstrassDerivOp_mul_eq hfc hgc hy]
    have hfx_op : weierstrassDerivOp f J x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hJ.pos_of_mem hx).le hfanti.derivWithin_nonpos
    have hgy_op : weierstrassDerivOp g J y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hJ.pos_of_mem hy).le hganti.derivWithin_nonpos
    have hterm1 : weierstrassDerivOp f J x * g x ≤ weierstrassDerivOp f J y * g y := by
      have hmul := mul_le_mul (neg_le_neg (hfop hx hy hxy)) (hganti hx hy hxy)
        (hgpos y hy).le (neg_nonneg.mpr hfx_op)
      linarith
    have hterm2 : f x * weierstrassDerivOp g J x ≤ f y * weierstrassDerivOp g J y := by
      have hmul := mul_le_mul (hfanti hx hy hxy) (neg_le_neg (hgop hx hy hxy))
        (neg_nonneg.mpr hgy_op) (hfpos x hx).le
      linarith
    exact add_le_add hterm1 hterm2
  have hanti : AntitoneOn (fun x ↦ f x * g x) J := fun x hx y hy hxy ↦
    mul_le_mul (hfanti hx hy hxy) (hganti hx hy hxy) (hgpos y hy).le (hfpos x hx).le
  exact ⟨hpos, h1, hc, hsub, hop, hanti⟩

/-- Binary product closure for Weierstrass functions: the product of two positive `C^1`
submultiplicative non-decreasing functions on `J` normalized at `1` whose `weierstrassDerivOp`
operators are monotone on `J` is a Weierstrass function on `J`. -/
theorem isWeierstrassFun_mul_of_monotoneOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f g : ℝ → ℝ} (hfpos : ∀ x ∈ J, 0 < f x) (hgpos : ∀ x ∈ J, 0 < g x)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J)
    (hgop : MonotoneOn (weierstrassDerivOp g J) J)
    (hfmono : MonotoneOn f J) (hgmono : MonotoneOn g J) :
    IsWeierstrassFun (fun x ↦ f x * g x) J := by
  obtain ⟨hpos, h1, hc, hsub, hop, _⟩ := weierstrassFun_mul_bundle_of_monotoneOn hJ
    hfpos hgpos hf1 hg1 hfc hgc hfsub hgsub hfop hgop hfmono hgmono
  exact (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr
    ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hc (hop.mono interior_subset),
      hsub⟩

/-- Binary product closure for Weierstrass functions: the product of two positive `C^1`
submultiplicative non-increasing functions on `J` normalized at `1` whose `weierstrassDerivOp`
operators are monotone on `J` is a Weierstrass function on `J`. -/
theorem isWeierstrassFun_mul_of_antitoneOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f g : ℝ → ℝ} (hfpos : ∀ x ∈ J, 0 < f x) (hgpos : ∀ x ∈ J, 0 < g x)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J)
    (hgop : MonotoneOn (weierstrassDerivOp g J) J)
    (hfanti : AntitoneOn f J) (hganti : AntitoneOn g J) :
    IsWeierstrassFun (fun x ↦ f x * g x) J := by
  obtain ⟨hpos, h1, hc, hsub, hop, _⟩ := weierstrassFun_mul_bundle_of_antitoneOn hJ
    hfpos hgpos hf1 hg1 hfc hgc hfsub hgsub hfop hgop hfanti hganti
  exact (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr
    ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hc (hop.mono interior_subset),
      hsub⟩

/-- Finite product closure (`k ≥ 2`) for positive `C^1` submultiplicative non-decreasing
functions on `J` normalized at `1` whose `weierstrassDerivOp` operators are monotone on `J`. -/
theorem isWeierstrassFun_finset_prod_of_monotoneOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ → ℝ)
    (hpos : ∀ j, ∀ x ∈ J, 0 < f j x) (h1 : ∀ j, f j 1 = 1)
    (hfc : ∀ j, ContDiffOn ℝ 1 (f j) J) (hsub : ∀ j, IsSubmultiplicativeOn (f j) J)
    (hop : ∀ j, MonotoneOn (weierstrassDerivOp (f j) J) J)
    (hmono : ∀ j, MonotoneOn (f j) J) :
    IsWeierstrassFun (fun x ↦ ∏ j : Fin k, f j x) J := by
  have hbundle : ∀ {n : ℕ}, 2 ≤ n → ∀ g : Fin n → ℝ → ℝ,
      (∀ j, ∀ x ∈ J, 0 < g j x) → (∀ j, g j 1 = 1) →
      (∀ j, ContDiffOn ℝ 1 (g j) J) → (∀ j, IsSubmultiplicativeOn (g j) J) →
      (∀ j, MonotoneOn (weierstrassDerivOp (g j) J) J) → (∀ j, MonotoneOn (g j) J) →
      (∀ x ∈ J, 0 < ∏ j : Fin n, g j x) ∧ (∏ j : Fin n, g j 1 = 1) ∧
        ContDiffOn ℝ 1 (fun x ↦ ∏ j : Fin n, g j x) J ∧
        IsSubmultiplicativeOn (fun x ↦ ∏ j : Fin n, g j x) J ∧
        MonotoneOn (weierstrassDerivOp (fun x ↦ ∏ j : Fin n, g j x) J) J ∧
        MonotoneOn (fun x ↦ ∏ j : Fin n, g j x) J := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro g gp g1 gc gs gop gm
      simpa only [Fin.prod_univ_two] using
        weierstrassFun_mul_bundle_of_monotoneOn hJ (gp 0) (gp 1) (g1 0) (g1 1)
          (gc 0) (gc 1) (gs 0) (gs 1) (gop 0) (gop 1) (gm 0) (gm 1)
    | succ m _ ih =>
      intro g gp g1 gc gs gop gm
      obtain ⟨ppos, p1, pc, psub, pop, pm⟩ := ih (fun j ↦ g j.castSucc)
        (fun j ↦ gp j.castSucc) (fun j ↦ g1 j.castSucc) (fun j ↦ gc j.castSucc)
        (fun j ↦ gs j.castSucc) (fun j ↦ gop j.castSucc) (fun j ↦ gm j.castSucc)
      simpa only [Fin.prod_univ_castSucc] using
        weierstrassFun_mul_bundle_of_monotoneOn hJ ppos (gp (Fin.last m)) p1 (g1 (Fin.last m))
          pc (gc (Fin.last m)) psub (gs (Fin.last m)) pop (gop (Fin.last m)) pm (gm (Fin.last m))
  obtain ⟨hpos', h1', hc', hsub', hop', _⟩ := hbundle hk f hpos h1 hfc hsub hop hmono
  exact (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr
    ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos' h1' hc'
      (hop'.mono interior_subset), hsub'⟩

/-- Finite product closure (`k ≥ 2`) for positive `C^1` submultiplicative non-increasing
functions on `J` normalized at `1` whose `weierstrassDerivOp` operators are monotone on `J`. -/
theorem isWeierstrassFun_finset_prod_of_antitoneOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ → ℝ)
    (hpos : ∀ j, ∀ x ∈ J, 0 < f j x) (h1 : ∀ j, f j 1 = 1)
    (hfc : ∀ j, ContDiffOn ℝ 1 (f j) J) (hsub : ∀ j, IsSubmultiplicativeOn (f j) J)
    (hop : ∀ j, MonotoneOn (weierstrassDerivOp (f j) J) J)
    (hanti : ∀ j, AntitoneOn (f j) J) :
    IsWeierstrassFun (fun x ↦ ∏ j : Fin k, f j x) J := by
  have hbundle : ∀ {n : ℕ}, 2 ≤ n → ∀ g : Fin n → ℝ → ℝ,
      (∀ j, ∀ x ∈ J, 0 < g j x) → (∀ j, g j 1 = 1) →
      (∀ j, ContDiffOn ℝ 1 (g j) J) → (∀ j, IsSubmultiplicativeOn (g j) J) →
      (∀ j, MonotoneOn (weierstrassDerivOp (g j) J) J) → (∀ j, AntitoneOn (g j) J) →
      (∀ x ∈ J, 0 < ∏ j : Fin n, g j x) ∧ (∏ j : Fin n, g j 1 = 1) ∧
        ContDiffOn ℝ 1 (fun x ↦ ∏ j : Fin n, g j x) J ∧
        IsSubmultiplicativeOn (fun x ↦ ∏ j : Fin n, g j x) J ∧
        MonotoneOn (weierstrassDerivOp (fun x ↦ ∏ j : Fin n, g j x) J) J ∧
        AntitoneOn (fun x ↦ ∏ j : Fin n, g j x) J := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro g gp g1 gc gs gop ga
      simpa only [Fin.prod_univ_two] using
        weierstrassFun_mul_bundle_of_antitoneOn hJ (gp 0) (gp 1) (g1 0) (g1 1)
          (gc 0) (gc 1) (gs 0) (gs 1) (gop 0) (gop 1) (ga 0) (ga 1)
    | succ m _ ih =>
      intro g gp g1 gc gs gop ga
      obtain ⟨ppos, p1, pc, psub, pop, pa⟩ := ih (fun j ↦ g j.castSucc)
        (fun j ↦ gp j.castSucc) (fun j ↦ g1 j.castSucc) (fun j ↦ gc j.castSucc)
        (fun j ↦ gs j.castSucc) (fun j ↦ gop j.castSucc) (fun j ↦ ga j.castSucc)
      simpa only [Fin.prod_univ_castSucc] using
        weierstrassFun_mul_bundle_of_antitoneOn hJ ppos (gp (Fin.last m)) p1 (g1 (Fin.last m))
          pc (gc (Fin.last m)) psub (gs (Fin.last m)) pop (gop (Fin.last m)) pa (ga (Fin.last m))
  obtain ⟨hpos', h1', hc', hsub', hop', _⟩ := hbundle hk f hpos h1 hfc hsub hop hanti
  exact (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr
    ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos' h1' hc'
      (hop'.mono interior_subset), hsub'⟩

/-- Interior-domain finite product closure (`k ≥ 2`) for positive `C^1` submultiplicative
non-decreasing functions on `J` normalized at `1` whose `weierstrassDerivOp` operators are monotone
on `interior J`, matching Theorem 2's interior monotonicity hypothesis via continuity on `J`. -/
theorem isWeierstrassFun_finset_prod_of_monotoneOn_interior {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ → ℝ)
    (hpos : ∀ j, ∀ x ∈ J, 0 < f j x) (h1 : ∀ j, f j 1 = 1)
    (hfc : ∀ j, ContDiffOn ℝ 1 (f j) J) (hsub : ∀ j, IsSubmultiplicativeOn (f j) J)
    (hop : ∀ j, MonotoneOn (weierstrassDerivOp (f j) J) (interior J))
    (hmono : ∀ j, MonotoneOn (f j) J) :
    IsWeierstrassFun (fun x ↦ ∏ j : Fin k, f j x) J :=
  isWeierstrassFun_finset_prod_of_monotoneOn hJ hk f hpos h1 hfc hsub
    (fun j ↦ monotoneOn_of_continuousOn_interior hJ
      (continuousOn_weierstrassDerivOp hJ (hfc j)) (hop j))
    hmono

/-- Interior-domain finite product closure (`k ≥ 2`) for positive `C^1` submultiplicative
non-increasing functions on `J` normalized at `1` whose `weierstrassDerivOp` operators are monotone
on `interior J`, matching Theorem 2's interior monotonicity hypothesis via continuity on `J`. -/
theorem isWeierstrassFun_finset_prod_of_antitoneOn_interior {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ → ℝ)
    (hpos : ∀ j, ∀ x ∈ J, 0 < f j x) (h1 : ∀ j, f j 1 = 1)
    (hfc : ∀ j, ContDiffOn ℝ 1 (f j) J) (hsub : ∀ j, IsSubmultiplicativeOn (f j) J)
    (hop : ∀ j, MonotoneOn (weierstrassDerivOp (f j) J) (interior J))
    (hanti : ∀ j, AntitoneOn (f j) J) :
    IsWeierstrassFun (fun x ↦ ∏ j : Fin k, f j x) J :=
  isWeierstrassFun_finset_prod_of_antitoneOn hJ hk f hpos h1 hfc hsub
    (fun j ↦ monotoneOn_of_continuousOn_interior hJ
      (continuousOn_weierstrassDerivOp hJ (hfc j)) (hop j))
    hanti

private lemma convexOn_increment_le {g : ℝ → ℝ} {S : Set ℝ} (hg : ConvexOn ℝ S g)
    {x₁ x₂ b : ℝ} (hx₁ : x₁ ∈ S) (hx₂b : x₂ + b ∈ S) (hx₁₂ : x₁ ≤ x₂) (hb : 0 ≤ b) :
    g (x₁ + b) + g x₂ ≤ g x₁ + g (x₂ + b) := by
  by_cases hD : (x₂ + b) - x₁ = 0
  · have hx_eq : x₁ = x₂ := by linarith
    have hb0 : b = 0 := by linarith
    subst hx_eq; subst hb0; simp
  · have hD_pos : 0 < (x₂ + b) - x₁ := lt_of_le_of_ne (by linarith) (Ne.symm hD)
    set t : ℝ := b / ((x₂ + b) - x₁)
    have ht_nonneg : 0 ≤ t := div_nonneg hb hD_pos.le
    have h1mt_nonneg : 0 ≤ 1 - t := by
      rw [sub_nonneg]
      exact (div_le_one hD_pos).mpr (by linarith)
    have hsum : (1 - t) + t = 1 := by ring
    have hsum' : t + (1 - t) = 1 := by ring
    have hcomb1 : (1 - t) • x₁ + t • (x₂ + b) = x₁ + b := by
      simp only [smul_eq_mul, t]
      field_simp [hD_pos.ne']
      ring
    have hcomb2 : t • x₁ + (1 - t) • (x₂ + b) = x₂ := by
      simp only [smul_eq_mul, t]
      field_simp [hD_pos.ne']
      ring
    have hc1 := hg.2 hx₁ hx₂b h1mt_nonneg ht_nonneg hsum
    have hc2 := hg.2 hx₁ hx₂b ht_nonneg h1mt_nonneg hsum'
    rw [hcomb1] at hc1
    rw [hcomb2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    linarith

/-- Real-power closure (`1 ≤ α`): for any Weierstrass function `f` on `J` and any `1 ≤ α`,
`fun x ↦ (f x) ^ α` is a Weierstrass function on `J`. -/
theorem isWeierstrassFun_rpow {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : IsWeierstrassFun f J) {α : ℝ} (hα : 1 ≤ α) :
    IsWeierstrassFun (fun x ↦ (f x) ^ α) J := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hpos : ∀ x ∈ J, 0 < (f x) ^ α := fun x hx ↦ Real.rpow_pos_of_pos (hf.pos hx) α
  have h1 : (f 1) ^ α = 1 := by rw [hf.map_one, Real.one_rpow]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) := convexOn_rpow hα
  refine ⟨hpos, h1, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rcases hf.range_subset_Ioc_or_Ici with hIoc | hIci
    · have hfx := hIoc (Set.mem_image_of_mem f hx)
      have hfy := hIoc (Set.mem_image_of_mem f hy)
      by_cases hle : f x + f y - 1 ≤ 0
      · have hfxα : (f x) ^ α ≤ f x := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hfx.1 hfx.2 hα
        have hfyα : (f y) ^ α ≤ f y := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hfy.1 hfy.2 hα
        have hxy_pos : 0 < (f (x * y)) ^ α := Real.rpow_pos_of_pos (hf.pos (hJ.mul_mem hx hy)) α
        linarith
      · push Not at hle
        have hincr := convexOn_increment_le hconv (x₁ := f x + f y - 1) (x₂ := f y)
          (b := 1 - f y) (by exact hle.le) (by norm_num) (by linarith [hfx.2])
          (sub_nonneg.mpr hfy.2)
        have hsum1 : f x + f y - 1 + (1 - f y) = f x := by ring
        have hsum2 : f y + (1 - f y) = 1 := by ring
        rw [hsum1, hsum2, Real.one_rpow] at hincr
        have hrpow : (f x + f y - 1) ^ α ≤ (f (x * y)) ^ α :=
          Real.rpow_le_rpow hle.le (hf.add_sub_one_le hx hy) hα0
        linarith
    · have hfx : 1 ≤ f x := hIci (Set.mem_image_of_mem f hx)
      have hfy : 1 ≤ f y := hIci (Set.mem_image_of_mem f hy)
      have hincr := convexOn_increment_le hconv (x₁ := 1) (x₂ := f x)
        (b := f y - 1) (by norm_num) (by change (0 : ℝ) ≤ f x + (f y - 1); linarith)
        hfx (sub_nonneg.mpr hfy)
      have hsum1 : (1 : ℝ) + (f y - 1) = f y := by ring
      have hsum2 : f x + (f y - 1) = f x + f y - 1 := by ring
      rw [hsum1, hsum2, Real.one_rpow] at hincr
      have hrpow : (f x + f y - 1) ^ α ≤ (f (x * y)) ^ α :=
        Real.rpow_le_rpow (by linarith) (hf.add_sub_one_le hx hy) hα0
      linarith
  · calc
      (f (x * y)) ^ α ≤ (f x * f y) ^ α :=
        Real.rpow_le_rpow (hf.pos (hJ.mul_mem hx hy)).le (hf.le_mul hx hy) hα0
      _ = (f x) ^ α * (f y) ^ α := Real.mul_rpow (hf.pos hx).le (hf.pos hy).le

/-- Real-power closure for `C^1` Weierstrass functions (`1 < α`), matching Corollary 4 of
`arXiv:2512.04650v1`. -/
theorem isWeierstrassFun_rpow_of_contDiffOn {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : IsWeierstrassFun f J) (hfc : ContDiffOn ℝ 1 f J)
    {α : ℝ} (hα : 1 < α) :
    IsWeierstrassFun (fun x ↦ (f x) ^ α) J := by
  have hbase := isWeierstrassFun_rpow hJ hf hα.le
  have hFcont : ContinuousOn (fun x ↦ (f x) ^ α) J :=
    hfc.continuousOn.rpow_const fun x hx ↦ Or.inl (hf.pos hx).ne'
  refine ⟨fun x hx ↦ hbase.pos hx, hbase.map_one, fun x hx y hy ↦ ⟨?_, hbase.le_mul hx hy⟩⟩
  exact continuousOn_extend_ineq hJ hFcont
    (fun u hu v hv ↦ hbase.add_sub_one_le (interior_subset hu) (interior_subset hv)) x hx y hy

/-- Natural-number power closure for any Weierstrass function `f` on `J`. -/
theorem isWeierstrassFun_pow_of_isWeierstrassFun {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : IsWeierstrassFun f J) (k : ℕ) :
    IsWeierstrassFun (fun x ↦ (f x) ^ k) J := by
  cases k with
  | zero =>
    exact ⟨fun _ _ ↦ zero_lt_one, rfl, fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  | succ m =>
    have hk_real : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    simpa only [Real.rpow_natCast] using isWeierstrassFun_rpow hJ hf hk_real

/-- Positive integer power closure (`k ≥ 2`) for positive `C^1` submultiplicative functions
normalized at `1` whose `weierstrassDerivOp` is monotone on `J` (repaired Remark 2). -/
theorem isWeierstrassFun_pow {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1) (hf : ContDiffOn ℝ 1 f J)
    (hsub : IsSubmultiplicativeOn f J) (hop : MonotoneOn (weierstrassDerivOp f J) J)
    {k : ℕ} (hk : 2 ≤ k) :
    IsWeierstrassFun (fun x ↦ (f x) ^ k) J := by
  have hwf : IsWeierstrassFun f J :=
    (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn f J).mpr
      ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hf
        (hop.mono interior_subset), hsub⟩
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_of_lt hk
  simpa only [Real.rpow_natCast] using isWeierstrassFun_rpow hJ hwf hk_real

/-- Composition preservation for left-Weierstrass functions: under `C^1` self-maps `f, g : J → J`
normalized at `1` with `f`, `g`, `derivWithin g J`, and `weierstrassDerivOp f J` monotone on `J`,
both `weierstrassDerivOp (g ∘ f) J` is monotone on `J` and `g ∘ f` is left-Weierstrass on `J`. -/
theorem isLeftWeierstrass_comp {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f g : ℝ → ℝ}
    (hfmaps : Set.MapsTo f J J) (hgmaps : Set.MapsTo g J J)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfmono : MonotoneOn f J) (hgmono : MonotoneOn g J)
    (hg'mono : MonotoneOn (derivWithin g J) J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J) :
    MonotoneOn (weierstrassDerivOp (g ∘ f) J) J ∧ IsLeftWeierstrass (g ∘ f) J := by
  have hcomp_c : ContDiffOn ℝ 1 (g ∘ f) J := hgc.comp hfc hfmaps
  have hop_eq : ∀ x ∈ J,
      weierstrassDerivOp (g ∘ f) J x = derivWithin g J (f x) * weierstrassDerivOp f J x := by
    intro x hx
    rw [weierstrassDerivOp_apply, weierstrassDerivOp_apply,
      derivWithin_comp x (hgc.differentiableOn_one (f x) (hfmaps hx))
        (hfc.differentiableOn_one x hx) hfmaps]
    ring
  have hop : MonotoneOn (weierstrassDerivOp (g ∘ f) J) J := by
    intro x hx y hy hxy
    rw [hop_eq x hx, hop_eq y hy]
    have hg'_nonneg : 0 ≤ derivWithin g J (f x) := hgmono.derivWithin_nonneg
    have hfx_op : 0 ≤ weierstrassDerivOp f J x :=
      mul_nonneg (hJ.pos_of_mem hx).le hfmono.derivWithin_nonneg
    have hgf_mono := hg'mono (hfmaps hx) (hfmaps hy) (hfmono hx hy hxy)
    exact mul_le_mul hgf_mono (hfop hx hy hxy) hfx_op (hg'_nonneg.trans hgf_mono)
  have hpos : ∀ x ∈ J, 0 < (g ∘ f) x := fun x hx ↦ hJ.pos_of_mem (hgmaps (hfmaps hx))
  have h1 : (g ∘ f) 1 = 1 := by simp [Function.comp_apply, hf1, hg1]
  exact ⟨hop, isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hcomp_c
    (hop.mono interior_subset)⟩

/-- Composition closure for Weierstrass functions on `J` under the hypotheses of
`isLeftWeierstrass_comp` together with submultiplicativity of `f` and `g`. -/
theorem isWeierstrassFun_comp {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f g : ℝ → ℝ}
    (hfmaps : Set.MapsTo f J J) (hgmaps : Set.MapsTo g J J)
    (hfc : ContDiffOn ℝ 1 f J) (hgc : ContDiffOn ℝ 1 g J)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfmono : MonotoneOn f J) (hgmono : MonotoneOn g J)
    (hg'mono : MonotoneOn (derivWithin g J) J)
    (hfop : MonotoneOn (weierstrassDerivOp f J) J)
    (hfsub : IsSubmultiplicativeOn f J) (hgsub : IsSubmultiplicativeOn g J) :
    IsWeierstrassFun (g ∘ f) J := by
  have hl := (isLeftWeierstrass_comp hJ hfmaps hgmaps hfc hgc hf1 hg1 hfmono hgmono
    hg'mono hfop).2
  have hsub : IsSubmultiplicativeOn (g ∘ f) J := by
    intro x hx y hy
    simp only [Function.comp_apply]
    have hle := hgmono (hfmaps (hJ.mul_mem hx hy)) (hJ.mul_mem (hfmaps hx) (hfmaps hy))
      (hfsub x hx y hy)
    exact hle.trans (hgsub (f x) (hfmaps hx) (f y) (hfmaps hy))
  exact (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr ⟨hl, hsub⟩

end ClosureProperties

section ClosureWitnesses

private lemma sq_weierstrass_props_Ici_one :
    (∀ x ∈ Set.Ici (1 : ℝ), 0 < x ^ 2) ∧ ((1 : ℝ) ^ 2 = 1) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x ^ 2) (Set.Ici 1)) (Set.Ici 1) ∧
      MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) ∧
      MonotoneOn (derivWithin (fun x : ℝ ↦ x ^ 2) (Set.Ici 1)) (Set.Ici 1) := by
  have hpos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < x ^ 2 :=
    fun x (hx : 1 ≤ x) ↦ sq_pos_of_pos (zero_lt_one.trans_le hx)
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) :=
    (contDiff_id.pow 2).contDiffOn
  have hsub : IsSubmultiplicativeOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) :=
    fun x _ y _ ↦ (mul_pow x y 2).le
  have hd : ∀ x ∈ Set.Ici (1 : ℝ),
      derivWithin (fun t : ℝ ↦ t ^ 2) (Set.Ici 1) x = 2 * x := by
    intro x hx
    have hderiv : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ici 1) x := by
      simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
    exact hderiv.derivWithin (uniqueDiffOn_Ici (1 : ℝ) x hx)
  have hop : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x ^ 2) (Set.Ici 1)) (Set.Ici 1) := by
    intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
    rw [weierstrassDerivOp_apply, weierstrassDerivOp_apply, hd x hx, hd y hy]
    nlinarith
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) :=
    fun x (hx : 1 ≤ x) _ _ hxy ↦ pow_le_pow_left₀ (zero_le_one.trans hx) hxy 2
  have hd_mono : MonotoneOn (derivWithin (fun x : ℝ ↦ x ^ 2) (Set.Ici 1)) (Set.Ici 1) := by
    intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
    rw [hd x hx, hd y hy]
    linarith
  exact ⟨hpos, h1, hc, hsub, hop, hmono, hd_mono⟩

/-- Non-degenerate binary product witness on `[1, ∞)` instantiating Corollary 2:
`x ↦ x * x` is a Weierstrass function on `[1, ∞)`. -/
theorem isWeierstrassFun_mul_self_Ici_one :
    IsWeierstrassFun (fun x : ℝ ↦ x * x) (Set.Ici 1) := by
  have hpos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < x := fun x (hx : 1 ≤ x) ↦ zero_lt_one.trans_le hx
  have h1 : (fun x : ℝ ↦ x) 1 = 1 := rfl
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ x) (Set.Ici 1) := contDiff_id.contDiffOn
  have hsub : IsSubmultiplicativeOn (fun x : ℝ ↦ x) (Set.Ici 1) := fun _ _ _ _ ↦ le_rfl
  have hop : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x) (Set.Ici 1)) (Set.Ici 1) := by
    have hop_eq : ∀ x ∈ Set.Ici (1 : ℝ),
        weierstrassDerivOp (fun t : ℝ ↦ t) (Set.Ici 1) x = x := by
      intro x hx
      change weierstrassDerivOp id (Set.Ici 1) x = x
      rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hasDerivAt_id x).hasDerivWithinAt
        (uniqueDiffOn_Ici (1 : ℝ) x hx), mul_one]
    intro x hx y hy hxy
    rwa [hop_eq x hx, hop_eq y hy]
  exact isWeierstrassFun_mul_of_monotoneOn isWeierstrassInterval_Ici_one
    hpos hpos h1 h1 hc hc hsub hsub hop hop monotoneOn_id monotoneOn_id

/-- Non-degenerate binary product witness on `[1, ∞)` for `x ↦ x ^ 2` instantiating the
interior-domain form of Corollary 2. -/
theorem isWeierstrassFun_prod_two_sq_Ici_one :
    IsWeierstrassFun (fun x : ℝ ↦ ∏ _j : Fin 2, x ^ 2) (Set.Ici 1) := by
  obtain ⟨hpos, h1, hc, hsub, hop, hmono, _⟩ := sq_weierstrass_props_Ici_one
  exact isWeierstrassFun_finset_prod_of_monotoneOn_interior isWeierstrassInterval_Ici_one le_rfl
    (fun _ x ↦ x ^ 2) (fun _ ↦ hpos) (fun _ ↦ h1) (fun _ ↦ hc) (fun _ ↦ hsub)
    (fun _ ↦ hop.mono interior_subset) (fun _ ↦ hmono)

/-- Non-degenerate `k`-ary (`k ≥ 2`) product witness on `[1, ∞)` for `x ↦ x ^ 2` instantiating
Corollary 2. -/
theorem isWeierstrassFun_prod_sq_Ici_one {k : ℕ} (hk : 2 ≤ k) :
    IsWeierstrassFun (fun x : ℝ ↦ ∏ _j : Fin k, x ^ 2) (Set.Ici 1) := by
  obtain ⟨hpos, h1, hc, hsub, hop, hmono, _⟩ := sq_weierstrass_props_Ici_one
  exact isWeierstrassFun_finset_prod_of_monotoneOn isWeierstrassInterval_Ici_one hk
    (fun _ x ↦ x ^ 2) (fun _ ↦ hpos) (fun _ ↦ h1) (fun _ ↦ hc) (fun _ ↦ hsub)
    (fun _ ↦ hop) (fun _ ↦ hmono)

/-- Non-degenerate witness on `[1, ∞)` for `x ↦ x ^ 2` instantiating Remark 2. -/
theorem isWeierstrassFun_sq_Ici_one :
    IsWeierstrassFun (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) := by
  have hpos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < x := fun x (hx : 1 ≤ x) ↦ zero_lt_one.trans_le hx
  have hop : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x) (Set.Ici 1)) (Set.Ici 1) := by
    have hop_eq : ∀ x ∈ Set.Ici (1 : ℝ),
        weierstrassDerivOp (fun t : ℝ ↦ t) (Set.Ici 1) x = x := by
      intro x hx
      change weierstrassDerivOp id (Set.Ici 1) x = x
      rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hasDerivAt_id x).hasDerivWithinAt
        (uniqueDiffOn_Ici (1 : ℝ) x hx), mul_one]
    intro x hx y hy hxy
    rwa [hop_eq x hx, hop_eq y hy]
  exact isWeierstrassFun_pow isWeierstrassInterval_Ici_one hpos rfl contDiff_id.contDiffOn
    (fun _ _ _ _ ↦ le_rfl) hop le_rfl

/-- Non-degenerate composition witness on `[1, ∞)` instantiating Corollary 3:
`(fun x : ℝ ↦ x ^ 2) ∘ (fun x : ℝ ↦ x ^ 2)` is a Weierstrass function on `[1, ∞)`. -/
theorem isWeierstrassFun_sq_comp_sq_Ici_one :
    IsWeierstrassFun ((fun x : ℝ ↦ x ^ 2) ∘ (fun x : ℝ ↦ x ^ 2)) (Set.Ici 1) := by
  obtain ⟨_, h1, hc, hsub, hop, hmono, hd_mono⟩ := sq_weierstrass_props_Ici_one
  have hmaps : Set.MapsTo (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) (Set.Ici 1) :=
    fun x (hx : 1 ≤ x) ↦ one_le_pow₀ hx
  exact isWeierstrassFun_comp isWeierstrassInterval_Ici_one hmaps hmaps hc hc h1 h1
    hmono hmono hd_mono hop hsub hsub

/-- Non-degenerate real-power witness on `[1, ∞)` instantiating Corollary 4:
`x ↦ x ^ (3 / 2 : ℝ)` is a Weierstrass function on `[1, ∞)`. -/
theorem isWeierstrassFun_rpow_three_halves_Ici_one :
    IsWeierstrassFun (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (Set.Ici 1) :=
  isWeierstrassFun_rpow_of_contDiffOn isWeierstrassInterval_Ici_one
    (isWeierstrassFun_id isWeierstrassInterval_Ici_one) contDiff_id.contDiffOn (by norm_num)

end ClosureWitnesses

end Papers.arxiv_2512_04650
