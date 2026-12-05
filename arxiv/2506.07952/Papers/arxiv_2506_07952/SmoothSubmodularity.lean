module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_07952.ModularityAndDR

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth Characterizations of Submodularity (`arXiv:2506.07952`)

Box domains `boxIcc`, coordinate partial derivatives `partialDeriv`, and first-order,
second-order, and `ContDiffOn ℝ 2` characterizations of submodularity and strict submodularity
from George Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of
Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Box domains & partial derivatives**: `Papers.arxiv_2506_07952.boxIcc`,
  `Papers.arxiv_2506_07952.mem_boxIcc_iff`,
  `Papers.arxiv_2506_07952.isCompact_boxIcc`,
  `Papers.arxiv_2506_07952.convex_boxIcc`,
  `Papers.arxiv_2506_07952.partialDeriv`,
  `Papers.arxiv_2506_07952.partialDeriv_eq_fderiv`,
  `Papers.arxiv_2506_07952.partialDeriv_sub_const`,
  `Papers.arxiv_2506_07952.partialDeriv_add_smul`,
  `Papers.arxiv_2506_07952.hasDerivAt_add_smul_single`,
  `Papers.arxiv_2506_07952.add_smul_single_mem_boxIcc`,
  `Papers.arxiv_2506_07952.contDiffOn_differentiableOn_partialDeriv`.
- **Smooth submodularity (`prop:1st2ndOrderSub`)**:
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_of_partialDeriv`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_boxIcc_of_partialDeriv_lt`,
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_iff_partialDeriv`,
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_of_sndPartialDeriv`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_boxIcc_of_sndPartialDeriv_lt`,
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_iff_sndPartialDeriv`,
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_iff_contDiffOn`,
  `Papers.arxiv_2506_07952.isSubmodularOn_boxIcc_of_contDiffOn`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_boxIcc_of_contDiffOn_lt`.

## Source correspondence

- `preliminaries.tex`: first- and second-order characterizations on closed boxes.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section BoxAndPartialDeriv

/-- Product of closed real intervals `∏ i, [a i, b i]`. -/
def boxIcc {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))

theorem boxIcc_def {n : ℕ} (a b : Fin n → ℝ) :
    boxIcc a b = Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := rfl

@[simp, grind =] theorem mem_boxIcc_iff {n : ℕ} (a b x : Fin n → ℝ) :
    x ∈ boxIcc a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i :=
  ⟨fun h i ↦ h i (Set.mem_univ _), fun h i _ ↦ h i⟩

/-- `boxIcc a b` is compact in `Fin n → ℝ`. -/
theorem isCompact_boxIcc {n : ℕ} (a b : Fin n → ℝ) : IsCompact (boxIcc a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `boxIcc a b` is convex in `Fin n → ℝ`. -/
theorem convex_boxIcc {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (boxIcc a b) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

/-- The `i`-th partial derivative of `F : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ F (Function.update x i t)) (x i)

theorem partialDeriv_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv F i x = deriv (fun t ↦ F (Function.update x i t)) (x i) := rfl

/-- Express `partialDeriv F i x` via the Fréchet derivative `fderiv ℝ F x (Pi.single i 1)`. -/
lemma partialDeriv_eq_fderiv {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) (i : Fin n) :
    partialDeriv F i x = fderiv ℝ F x (Pi.single i 1) := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt_of_eq (x i)
    (_root_.hasDerivAt_update x i (x i)) (Function.update_eq_self i x).symm
  simpa only [partialDeriv_def, Function.comp_def] using hcomp.deriv

/-- Subtracting a constant preserves `partialDeriv`. -/
lemma partialDeriv_sub_const {n : ℕ} (F : (Fin n → ℝ) → ℝ) (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv (fun y ↦ F y - c) i x = partialDeriv F i x := by
  simp only [partialDeriv_def, deriv_sub_const]

/-- Linearity of `partialDeriv` for `F + c * H` at a point of differentiability. -/
lemma partialDeriv_add_smul {n : ℕ} {F H : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i : Fin n}
    (hF : DifferentiableAt ℝ F x) (hH : DifferentiableAt ℝ H x) (c : ℝ) :
    partialDeriv (fun y ↦ F y + c * H y) i x = partialDeriv F i x + c * partialDeriv H i x := by
  have hd : HasFDerivAt (fun y ↦ F y + c * H y) (fderiv ℝ F x + c • fderiv ℝ H x) x := by
    convert! hF.hasFDerivAt.add (hH.hasFDerivAt.const_smul c)
  rw [partialDeriv_eq_fderiv hd.differentiableAt i, hd.fderiv, partialDeriv_eq_fderiv hF i,
    partialDeriv_eq_fderiv hH i]
  simp

/-- A `ContDiffOn ℝ 2` function on an open set `U` is differentiable and has `ContDiffOn ℝ 1`
partial derivatives on `U`. -/
lemma contDiffOn_differentiableOn_partialDeriv {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    DifferentiableOn ℝ F U ∧ ∀ i, ContDiffOn ℝ 1 (partialDeriv F i) U := by
  have hdiff : DifferentiableOn ℝ F U := hF.differentiableOn (by decide)
  refine ⟨hdiff, fun i ↦ ?_⟩
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU one_add_one_eq_two.le
  have hcomp : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ F x (Pi.single i 1)) U := by
    convert! (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd
      using 1
  exact hcomp.congr fun x hx ↦ partialDeriv_eq_fderiv (hdiff.differentiableAt (hU.mem_nhds hx)) i

/-- Directional derivative along coordinate ray `s ↦ x + s • e_i`. -/
lemma hasDerivAt_add_smul_single {n : ℕ} {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hF : DifferentiableOn ℝ F U) (x : Fin n → ℝ) (i : Fin n) (s : ℝ)
    (hmem : x + s • Pi.single i 1 ∈ U) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • Pi.single i 1))
      (partialDeriv F i (x + s • Pi.single i 1)) s := by
  have hd_at := hF.differentiableAt (hU.mem_nhds hmem)
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update x i (x i + t)) (Pi.single i (1 : ℝ)) s := by
    have h := (_root_.hasDerivAt_update x i (x i + s)).scomp s ((hasDerivAt_id' s).const_add (x i))
    simpa [Function.comp_def] using h
  have heq : (fun t : ℝ ↦ x + t • Pi.single i 1) = fun t : ℝ ↦ Function.update x i (x i + t) := by
    ext t k; by_cases h : k = i <;> simp [h]
  have hline' : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i 1) (Pi.single i (1 : ℝ)) s := by
    rw [heq]; exact hline
  simpa only [Function.comp_def, partialDeriv_eq_fderiv hd_at i] using
    hd_at.hasFDerivAt.comp_hasDerivAt s hline'

/-- Convexity along coordinate intervals in `boxIcc a b`. -/
lemma add_smul_single_mem_boxIcc {n : ℕ} {a b x : Fin n → ℝ} (hx : x ∈ boxIcc a b)
    {i : Fin n} {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    (hxt : x + t • Pi.single i 1 ∈ boxIcc a b) : x + s • Pi.single i 1 ∈ boxIcc a b := by
  rw [mem_boxIcc_iff] at hx hxt ⊢; intro k; by_cases hki : k = i
  · subst hki; have h1 := (hx k).1; have h2 := (hxt k).2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2 ⊢
    exact ⟨by linarith, by linarith⟩
  · simpa [Pi.single_eq_of_ne hki] using hx k

end BoxAndPartialDeriv

section SmoothSubmodularity

private lemma boxIcc_corner_mem {n : ℕ} {a b x : Fin n → ℝ} (hx : x ∈ boxIcc a b)
    {i j : Fin n} (hij : i ≠ j) {a_i a_j s : ℝ} (hs0 : 0 ≤ s) (hsa : s ≤ a_i)
    (hxi : x + a_i • Pi.single i 1 ∈ boxIcc a b)
    (hxj : x + a_j • Pi.single j 1 ∈ boxIcc a b) :
    x + s • Pi.single i 1 + a_j • Pi.single j 1 ∈ boxIcc a b := by
  have hxj' : x + a_j • Pi.single j 1 + a_i • Pi.single i 1 ∈ boxIcc a b := by
    rw [mem_boxIcc_iff] at hx hxi hxj ⊢; intro k; by_cases hki : k = i
    · rw [hki]; simpa [hij] using hxi i
    · by_cases hkj : k = j
      · rw [hkj]; simpa [hij.symm] using hxj j
      · simpa [hki, hkj] using hx k
  rw [add_right_comm]; exact add_smul_single_mem_boxIcc hxj hs0 hsa hxj'

private lemma boxIcc_slice_hasDerivAt {n : ℕ} {a b : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    {x : Fin n → ℝ} (hx : x ∈ boxIcc a b) {i j : Fin n} (hij : i ≠ j) {a_i a_j : ℝ}
    (hxi : x + a_i • Pi.single i 1 ∈ boxIcc a b) (hxj : x + a_j • Pi.single j 1 ∈ boxIcc a b) :
    ∀ s ∈ Set.Icc 0 a_i, HasDerivAt
      (fun t ↦ F (x + t • Pi.single i 1) - F (x + a_j • Pi.single j 1 + t • Pi.single i 1))
      (partialDeriv F i (x + s • Pi.single i 1) -
        partialDeriv F i (x + s • Pi.single i 1 + a_j • Pi.single j 1)) s := fun s hs ↦ by
  have hd1 := hasDerivAt_add_smul_single hU hF x i s
    (hsub (add_smul_single_mem_boxIcc hx hs.1 hs.2 hxi))
  have hd2 := hasDerivAt_add_smul_single hU hF (x + a_j • Pi.single j 1) i s
    (hsub (by rw [add_right_comm]; exact boxIcc_corner_mem hx hij hs.1 hs.2 hxi hxj))
  convert hd1.sub hd2 using 1; simp [add_right_comm]

/-- **First-order sufficiency for submodularity**: if `partialDeriv F i` is coordinatewise
antitone in `j ≠ i` on `boxIcc a b`, then `F` is submodular on `boxIcc a b`. -/
theorem isSubmodularOn_boxIcc_of_partialDeriv {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    (hle : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      partialDeriv F i (x + t • Pi.single j 1) ≤ partialDeriv F i x) :
    IsSubmodularOn (boxIcc a b) F := by
  rw [boxIcc_def, isSubmodularOn_pi_iff_diminishingReturns]
  intro x hx i j hij a_i a_j hai haj hxi hxj
  rw [← boxIcc_def] at hx hxi hxj
  have hφ := boxIcc_slice_hasDerivAt hU hsub hF hx hij hxi hxj
  have hmono : MonotoneOn (fun s ↦ F (x + s • Pi.single i 1) -
      F (x + a_j • Pi.single j 1 + s • Pi.single i 1)) (Set.Icc 0 a_i) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a_i)
      (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hφ s hs').deriv, sub_nonneg]
        exact hle _ (add_smul_single_mem_boxIcc hx hs'.1 hs'.2 hxi) i j hij a_j haj
          (boxIcc_corner_mem hx hij hs'.1 hs'.2 hxi hxj)
  have h0ai := hmono (Set.left_mem_Icc.mpr hai.le) (Set.right_mem_Icc.mpr hai.le) hai.le
  simp only [zero_smul, add_zero] at h0ai; rw [add_right_comm] at h0ai; linarith

/-- **First-order sufficiency for strict submodularity**: if `partialDeriv F i` strictly
decreases as `x j` (`j ≠ i`) increases on `boxIcc a b`, then `F` is strictly submodular on
`boxIcc a b`. -/
theorem isStrictlySubmodularOn_boxIcc_of_partialDeriv_lt {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    (hlt : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      partialDeriv F i (x + t • Pi.single j 1) < partialDeriv F i x) :
    IsStrictlySubmodularOn (boxIcc a b) F := by
  rw [boxIcc_def, isStrictlySubmodularOn_pi_iff_diminishingReturns]
  intro x hx i j hij a_i a_j hai haj hxi hxj
  rw [← boxIcc_def] at hx hxi hxj
  let φ : ℝ → ℝ :=
    fun s ↦ F (x + s • Pi.single i 1) - F (x + a_j • Pi.single j 1 + s • Pi.single i 1)
  have hφ := boxIcc_slice_hasDerivAt hU hsub hF hx hij hxi hxj
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hai
    (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ s (Set.Ioo_subset_Icc_self hs))
  have hc' := Set.Ioo_subset_Icc_self hc
  have hpos : 0 < (φ a_i - φ 0) / (a_i - 0) := by
    rw [← hslope, sub_pos]
    exact hlt _ (add_smul_single_mem_boxIcc hx hc'.1 hc'.2 hxi) i j hij a_j haj
      (boxIcc_corner_mem hx hij hc'.1 hc'.2 hxi hxj)
  have hlt_φ : φ 0 < φ a_i := by
    have hmul := mul_pos hpos hai; rw [sub_zero, div_mul_cancel₀ _ hai.ne'] at hmul; linarith
  simp only [φ, zero_smul, add_zero] at hlt_φ; rw [add_right_comm] at hlt_φ; linarith

private lemma boxIcc_slope_nonpos {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hx : x ∈ boxIcc a b) (k : Fin n) {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (hright : ∀ s : ℝ, 0 < s → x + s • Pi.single k 1 ∈ boxIcc a b → (g s - g 0) / s ≤ 0)
    (hleft : ∀ s : ℝ, 0 < s → x + (-s) • Pi.single k 1 ∈ boxIcc a b → (g 0 - g (-s)) / s ≤ 0) :
    g' ≤ 0 := by
  by_cases hxk : x k < b k
  · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun s (hs : s ∈ Set.Ioi 0) ↦ hs.ne'))) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxk)] with s hs
    have hxs : x + s • Pi.single k 1 ∈ boxIcc a b := (mem_boxIcc_iff _ _ _).mpr fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact ⟨by linarith [((mem_boxIcc_iff a b x).mp hx m).1, hs.1], by linarith [hs.2]⟩
      · simpa [hmk] using (mem_boxIcc_iff a b x).mp hx m
    simpa [slope_def_field, sub_zero] using hright s hs.1 hxs
  · have hxk_eq : x k = b k := le_antisymm ((mem_boxIcc_iff a b x).mp hx k).2 (not_lt.mp hxk)
    have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      Filter.Tendsto.mono_right ((continuous_neg.continuousWithinAt).tendsto_nhdsWithin
        (fun s hs ↦ Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (Set.mem_Ioi.mp hs).ne')))
        (by simp)
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg).comp hneg) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hab k))] with s hs
    have hxs : x + (-s) • Pi.single k 1 ∈ boxIcc a b := (mem_boxIcc_iff _ _ _).mpr fun m ↦ by
      by_cases hmk : m = k
      · subst hmk
        simp only [neg_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        exact ⟨by linarith [hs.2, hxk_eq], by linarith [hs.1, ((mem_boxIcc_iff a b x).mp hx m).2]⟩
      · simpa [hmk] using (mem_boxIcc_iff a b x).mp hx m
    have hdiv : (g (-s) - g 0) / (-s) = (g 0 - g (-s)) / s := by field_simp [hs.1.ne']; ring
    simpa [Function.comp_apply, slope_def_field, sub_zero, hdiv] using hleft s hs.1 hxs

/-- **First-order equivalence on non-degenerate boxes**: when `a i < b i` for all `i`,
submodularity on `boxIcc a b` is equivalent to antitone partial derivatives `∂_i F` in `j ≠ i`. -/
theorem isSubmodularOn_boxIcc_iff_partialDeriv {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U) :
    IsSubmodularOn (boxIcc a b) F ↔
      ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
        x + t • Pi.single j 1 ∈ boxIcc a b →
        partialDeriv F i (x + t • Pi.single j 1) ≤ partialDeriv F i x := by
  refine ⟨fun hsubmod x hx i j hij t ht hxt ↦ ?_,
    isSubmodularOn_boxIcc_of_partialDeriv hU hsub hF⟩
  rw [boxIcc_def, isSubmodularOn_pi_iff_diminishingReturns, ← boxIcc_def] at hsubmod
  let g : ℝ → ℝ :=
    fun s ↦ F (x + t • Pi.single j 1 + s • Pi.single i 1) - F (x + s • Pi.single i 1)
  have hg : HasDerivAt g (partialDeriv F i (x + t • Pi.single j 1) - partialDeriv F i x) 0 := by
    have h1 := hasDerivAt_add_smul_single hU hF (x + t • Pi.single j 1) i 0
      (by simpa using hsub hxt)
    have h2 := hasDerivAt_add_smul_single hU hF x i 0 (by simpa using hsub hx)
    convert h1.sub h2 using 1; simp
  have hle0 := boxIcc_slope_nonpos hab hx i hg ?_ ?_
  · linarith
  · intro s hs hxs
    have hdr := hsubmod x hx i j hij s t hs ht hxs hxt
    simp only [g, zero_smul, add_zero]; rw [add_right_comm]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  · intro s hs hxs
    let z := x + (-s) • Pi.single i 1
    have hzt : z + t • Pi.single j 1 ∈ boxIcc a b := (mem_boxIcc_iff _ _ _).mpr fun k ↦ by
      by_cases hki : k = i
      · rw [hki]; simpa [z, hij] using (mem_boxIcc_iff a b _).mp hxs i
      · by_cases hkj : k = j
        · rw [hkj]; simpa [z, hij.symm] using (mem_boxIcc_iff a b _).mp hxt j
        · simpa [z, hki, hkj] using (mem_boxIcc_iff a b _).mp hxt k
    have hzs : z + s • Pi.single i 1 = x := by simp [z, add_assoc]
    have hdr := hsubmod z hxs i j hij s t hs ht (hzs ▸ hx) hzt
    rw [hzs] at hdr
    simp only [g, zero_smul, add_zero, show x + t • Pi.single j 1 + (-s) • Pi.single i 1 =
      z + t • Pi.single j 1 by simp [z, add_right_comm]]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le

/-- **Second-order sufficiency for submodularity**: nonpositive off-diagonal mixed partial
derivatives `∂_j ∂_i F ≤ 0` on `boxIcc a b` imply submodularity on `boxIcc a b`. -/
theorem isSubmodularOn_boxIcc_of_sndPartialDeriv {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    (hDF : ∀ i, DifferentiableOn ℝ (partialDeriv F i) U)
    (hle : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x ≤ 0) :
    IsSubmodularOn (boxIcc a b) F := by
  refine isSubmodularOn_boxIcc_of_partialDeriv hU hsub hF fun x hx i j hij t ht hxt ↦ ?_
  let ψ : ℝ → ℝ := fun s ↦ partialDeriv F i (x + s • Pi.single j 1)
  have hψ : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt ψ (partialDeriv (partialDeriv F i) j (x + s • Pi.single j 1)) s :=
    fun s hs ↦ hasDerivAt_add_smul_single hU (hDF i) x j s
      (hsub (add_smul_single_mem_boxIcc hx hs.1 hs.2 hxt))
  have hanti : AntitoneOn ψ (Set.Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      have hs' := interior_subset hs; rw [(hψ s hs').deriv]
      exact hle _ (add_smul_single_mem_boxIcc hx hs'.1 hs'.2 hxt) i j hij
  simpa [ψ] using hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le

/-- **Second-order sufficiency for strict submodularity**: strictly negative off-diagonal mixed
partial derivatives `∂_j ∂_i F < 0` on `boxIcc a b` imply strict submodularity. -/
theorem isStrictlySubmodularOn_boxIcc_of_sndPartialDeriv_lt {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    (hDF : ∀ i, DifferentiableOn ℝ (partialDeriv F i) U)
    (hlt : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x < 0) :
    IsStrictlySubmodularOn (boxIcc a b) F := by
  refine isStrictlySubmodularOn_boxIcc_of_partialDeriv_lt hU hsub hF
    fun x hx i j hij t ht hxt ↦ ?_
  let ψ : ℝ → ℝ := fun s ↦ partialDeriv F i (x + s • Pi.single j 1)
  have hψ : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt ψ (partialDeriv (partialDeriv F i) j (x + s • Pi.single j 1)) s :=
    fun s hs ↦ hasDerivAt_add_smul_single hU (hDF i) x j s
      (hsub (add_smul_single_mem_boxIcc hx hs.1 hs.2 hxt))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ ht
    (fun s hs ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (Set.Ioo_subset_Icc_self hs))
  have hc' := Set.Ioo_subset_Icc_self hc
  have hneg : (ψ t - ψ 0) / (t - 0) < 0 := by
    rw [← hslope]; exact hlt _ (add_smul_single_mem_boxIcc hx hc'.1 hc'.2 hxt) i j hij
  have hmul := mul_neg_of_neg_of_pos hneg ht; rw [sub_zero, div_mul_cancel₀ _ ht.ne'] at hmul
  simpa [ψ] using hmul

/-- **Second-order equivalence on non-degenerate boxes**: when `a i < b i` for all `i`,
submodularity on `boxIcc a b` is equivalent to `∂_j ∂_i F ≤ 0` for all `i ≠ j`. -/
theorem isSubmodularOn_boxIcc_iff_sndPartialDeriv {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : DifferentiableOn ℝ F U)
    (hDF : ∀ i, DifferentiableOn ℝ (partialDeriv F i) U) :
    IsSubmodularOn (boxIcc a b) F ↔
      ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x ≤ 0 := by
  refine ⟨fun hsubmod x hx i j hij ↦ ?_,
    isSubmodularOn_boxIcc_of_sndPartialDeriv hU hsub hF hDF⟩
  have h1 := (isSubmodularOn_boxIcc_iff_partialDeriv hab hU hsub hF).mp hsubmod
  let ψ : ℝ → ℝ := fun s ↦ partialDeriv F i (x + s • Pi.single j 1)
  have hψ0 : HasDerivAt ψ (partialDeriv (partialDeriv F i) j x) 0 := by
    simpa [ψ] using hasDerivAt_add_smul_single hU (hDF i) x j 0 (by simpa using hsub hx)
  refine boxIcc_slope_nonpos hab hx j hψ0 ?_ ?_
  · intro s hs hxs
    exact div_nonpos_of_nonpos_of_nonneg (by simp [ψ]; linarith [h1 x hx i j hij s hs hxs]) hs.le
  · intro s hs hxs
    have hle := h1 (x + (-s) • Pi.single j 1) hxs i j hij s hs (by simpa [add_assoc] using hx)
    rw [add_assoc, neg_smul, neg_add_cancel, add_zero] at hle
    exact div_nonpos_of_nonpos_of_nonneg (by simp [ψ]; linarith) hs.le

/-- Second-order characterization for `ContDiffOn ℝ 2 F U` on a non-degenerate box `boxIcc a b`. -/
theorem isSubmodularOn_boxIcc_iff_contDiffOn {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : ContDiffOn ℝ 2 F U) :
    IsSubmodularOn (boxIcc a b) F ↔
      ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x ≤ 0 :=
  let ⟨hd, hDF⟩ := contDiffOn_differentiableOn_partialDeriv hU hF
  isSubmodularOn_boxIcc_iff_sndPartialDeriv hab hU hsub hd
    (fun i ↦ (hDF i).differentiableOn (by decide))

/-- Second-order sufficiency for `ContDiffOn ℝ 2 F U` on `boxIcc a b`. -/
theorem isSubmodularOn_boxIcc_of_contDiffOn {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : ContDiffOn ℝ 2 F U)
    (hle : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x ≤ 0) :
    IsSubmodularOn (boxIcc a b) F :=
  let ⟨hd, hDF⟩ := contDiffOn_differentiableOn_partialDeriv hU hF
  isSubmodularOn_boxIcc_of_sndPartialDeriv hU hsub hd
    (fun i ↦ (hDF i).differentiableOn (by decide)) hle

/-- Strict second-order sufficiency for `ContDiffOn ℝ 2 F U` on `boxIcc a b`. -/
theorem isStrictlySubmodularOn_boxIcc_of_contDiffOn_lt {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hF : ContDiffOn ℝ 2 F U)
    (hlt : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → partialDeriv (partialDeriv F i) j x < 0) :
    IsStrictlySubmodularOn (boxIcc a b) F :=
  let ⟨hd, hDF⟩ := contDiffOn_differentiableOn_partialDeriv hU hF
  isStrictlySubmodularOn_boxIcc_of_sndPartialDeriv_lt hU hsub hd
    (fun i ↦ (hDF i).differentiableOn (by decide)) hlt

end SmoothSubmodularity

end Papers.arxiv_2506_07952
