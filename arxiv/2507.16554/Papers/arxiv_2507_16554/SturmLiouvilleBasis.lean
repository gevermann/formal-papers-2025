module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.Basic
public import Papers.arxiv_2507_16554.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Fundamental Basis, Wronskians, and Abel Reduction

This module develops the Section 2 Sturm–Liouville fundamental-solution theory for
`-y'' + q(x) y = ρ² y` on `[0, L]` with `q ∈ L²(0, L)`, proven under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_16554.IsClassicalSLSol.toIsSturmLiouvilleSol`,
  `Papers.arxiv_2507_16554.eq_linear_comb_of_isClassicalSLSol`,
  `Papers.arxiv_2507_16554.eq_of_isClassicalSLSol`: equivalence between classical
  twice-differentiable Sturm–Liouville solutions and Savchuk–Shkalikov Carathéodory pairs,
  basis expansion, and uniqueness.
* `Papers.arxiv_2507_16554.hasDerivWithinAt_slPhi`,
  `Papers.arxiv_2507_16554.hasDerivWithinAt_slS`,
  `Papers.arxiv_2507_16554.derivWithin_slPhi_eq`,
  `Papers.arxiv_2507_16554.derivWithin_slS_eq`,
  `Papers.arxiv_2507_16554.sl_wronskian_within_eq_one`,
  `Papers.arxiv_2507_16554.sl_wronskian_eq_one`,
  `Papers.arxiv_2507_16554.slT_eq`: `C¹[0, L]` interval derivatives of `φ(ρ, ·)` and `S(ρ, ·)`
  for `q ∈ L²(0, L)`, unit Wronskian identity, and right-endpoint solution identity `T(ρ, L) = 0`,
  `T'(ρ, L) = 1`.
* `Papers.arxiv_2507_16554.slS_zero_eq_abel`,
  `Papers.arxiv_2507_16554.nsbfCoeffS0_abel`,
  `Papers.arxiv_2507_16554.nsbfRecCoeffG_zero`,
  `Papers.arxiv_2507_16554.nsbfRecCoeffS_zero`: Abel reduction of order at `ρ = 0` and
  base-case consistency of the recursive NSBF coefficient procedure.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 2 (`eq:PrincipalEq`–`RemarkAbelForS`).

## Formalization Notes

None.
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

private lemma slPhi_fun_eq (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) :
    slPhi L q ρ = fun x ↦ SingularSturmLiouville.fundC L (slPrimitive q) x (ρ ^ 2) :=
  funext (slPhi_apply L q ρ)

private lemma slS_fun_eq (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) :
    slS L q ρ = fun x ↦ SingularSturmLiouville.fundS L (slPrimitive q) x (ρ ^ 2) :=
  funext (slS_apply L q ρ)

/-- Construct a Carathéodory Sturm–Liouville solution pair `(y, yQ)` on `[0, L]` from continuity
on `[0, L]` and classical interior derivatives on `(0, L)`. -/
theorem isSturmLiouvilleSol_of_hasDerivAt_Ioo {L : ℝ} {σ : ℝ → ℝ} {lam : ℂ}
    {y yQ : ℝ → ℂ} (hL : 0 ≤ L) (hσ_c : ContinuousOn σ (Icc 0 L))
    (hy_c : ContinuousOn y (Icc 0 L)) (hyQ_c : ContinuousOn yQ (Icc 0 L))
    (hy_d : ∀ x ∈ Ioo 0 L, HasDerivAt y ((σ x : ℂ) * y x + yQ x) x)
    (hyQ_d : ∀ x ∈ Ioo 0 L,
      HasDerivAt yQ (-((σ x : ℂ) * yQ x + ((σ x : ℂ) ^ 2 + lam) * y x)) x) :
    SingularSturmLiouville.IsSturmLiouvilleSol L σ lam y yQ := by
  refine SingularSturmLiouville.isSturmLiouvilleSol_iff.mpr
    ⟨hL, hy_c, hyQ_c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    have hc : ContinuousOn (fun t ↦ (σ t : ℂ) * y t + yQ t) (Icc 0 L) :=
      ((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hy_c).add hyQ_c
    linear_combination -(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hy_c.mono hsub)
      (fun t ht ↦ hy_d t ⟨ht.1, ht.2.trans_le hx.2⟩)
      ((hc.mono hsub).intervalIntegrable_of_Icc hx.1))
  · have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    have hc : ContinuousOn (fun t ↦ -((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t))
        (Icc 0 L) :=
      (((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hyQ_c).add
        ((((Complex.continuous_ofReal.comp_continuousOn hσ_c).pow 2).add
          continuousOn_const).mul hy_c)).neg
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hyQ_c.mono hsub)
      (fun t ht ↦ hyQ_d t ⟨ht.1, ht.2.trans_le hx.2⟩)
      ((hc.mono hsub).intervalIntegrable_of_Icc hx.1)
    rw [intervalIntegral.integral_neg] at heq; linear_combination -heq

/-- Every classical Sturm–Liouville solution `y` of `-y'' + q y = lam y` on `[0, L]` (`0 < L`)
defines a Savchuk–Shkalikov Carathéodory solution `(y, y' - σ y)` with primitive potential
`σ(x) = ∫_0^x q(t) dt`. -/
theorem IsClassicalSLSol.toIsSturmLiouvilleSol {L : ℝ} {q : ℝ → ℝ} {lam : ℂ} {y : ℝ → ℂ}
    (h : IsClassicalSLSol L q lam y) :
    SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) lam y
      (fun x ↦ derivWithin y (Icc 0 L) x - (slPrimitive q x : ℂ) * y x) := by
  obtain ⟨hL, hq, hy, hdy⟩ := isClassicalSLSol_iff.mp h
  have hy_c : ContinuousOn y (Icc 0 L) := fun x hx ↦ (hy x hx).continuousWithinAt
  have hdy_c : ContinuousOn (derivWithin y (Icc 0 L)) (Icc 0 L) := fun x hx ↦
    (hdy x hx).continuousWithinAt
  have hσ_c := continuousOn_slPrimitive hL.le (memLp_of_continuousOn hq)
  refine isSturmLiouvilleSol_of_hasDerivAt_Ioo hL.le hσ_c hy_c
    (hdy_c.sub ((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hy_c))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hd := (hy x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    convert hd using 1; ring
  · have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    convert ((hdy x (Ioo_subset_Icc_self hx)).hasDerivAt hnhds).sub
      ((hasDerivAt_slPrimitive hq hx).ofReal_comp.mul
        ((hy x (Ioo_subset_Icc_self hx)).hasDerivAt hnhds)) using 1
    ring

/-- Interval differentiability of a Carathéodory Sturm–Liouville solution `y` on `[0, L]`
for `q ∈ L²(0, L)`. -/
theorem hasDerivWithinAt_of_isSturmLiouvilleSol {L : ℝ} {q : ℝ → ℝ} {lam : ℂ}
    {y yQ : ℝ → ℂ} (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (h : SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) lam y yQ)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt y ((slPrimitive q x : ℂ) * y x + yQ x) (Icc 0 L) x := by
  let g (t : ℝ) : ℂ := (slPrimitive q t : ℂ) * y t + yQ t
  have hg_c : ContinuousOn g (Icc 0 L) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_slPrimitive h.nonneg_length hq)).mul h.continuousOn).add
      h.continuousOn_quasi
  have : Fact (x ∈ Icc 0 L) := ⟨hx⟩
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := x) (s := Icc 0 L)
    (t := Icc 0 L) ((hg_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg_c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg_c x hx)
  exact (h1.const_add (y 0)).congr (fun t ht ↦ h.eq_add_integral ht) (h.eq_add_integral hx)

/-- Interval differentiability of the quasi-derivative `y^[1]` of a Carathéodory Sturm–Liouville
solution on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem hasDerivWithinAt_of_isSturmLiouvilleSol_quasi {L : ℝ} {q : ℝ → ℝ} {lam : ℂ}
    {y yQ : ℝ → ℂ} (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (h : SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) lam y yQ)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt yQ (-((slPrimitive q x : ℂ) * yQ x +
      ((slPrimitive q x : ℂ) ^ 2 + lam) * y x)) (Icc 0 L) x := by
  let gQ (t : ℝ) : ℂ := (slPrimitive q t : ℂ) * yQ t + ((slPrimitive q t : ℂ) ^ 2 + lam) * y t
  have hσ_c := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_slPrimitive h.nonneg_length hq)
  have hgQ_c : ContinuousOn gQ (Icc 0 L) :=
    (hσ_c.mul h.continuousOn_quasi).add (((hσ_c.pow 2).add continuousOn_const).mul h.continuousOn)
  have : Fact (x ∈ Icc 0 L) := ⟨hx⟩
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := x) (s := Icc 0 L)
    (t := Icc 0 L) ((hgQ_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hgQ_c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hgQ_c x hx)
  exact (((hasDerivWithinAt_const x (Icc 0 L) (yQ 0)).sub h1).congr
    (fun t ht ↦ h.quasi_eq_sub_integral ht) (h.quasi_eq_sub_integral hx)).congr_deriv
    (by dsimp only [gQ]; ring)

private lemma hasDerivAt_of_isSturmLiouvilleSol_of_mem_Ioo {L : ℝ} {q : ℝ → ℝ} {lam : ℂ}
    {y yQ : ℝ → ℂ} (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (h : SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) lam y yQ)
    {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt y ((slPrimitive q x : ℂ) * y x + yQ x) x :=
  (hasDerivWithinAt_of_isSturmLiouvilleSol hq h (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Continuity of `slPhi L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem continuousOn_slPhi {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) :
    ContinuousOn (slPhi L q ρ) (Icc 0 L) := by
  rw [slPhi_fun_eq]
  exact (SingularSturmLiouville.isSturmLiouvilleSol_fundC hL (memLp_slPrimitive hL hq)
    (ρ ^ 2)).continuousOn

/-- Continuity of `slS L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem continuousOn_slS {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) :
    ContinuousOn (slS L q ρ) (Icc 0 L) := by
  rw [slS_fun_eq]
  exact (SingularSturmLiouville.isSturmLiouvilleSol_fundS hL (memLp_slPrimitive hL hq)
    (ρ ^ 2)).continuousOn

/-- Interval differentiability of `slPhi L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem hasDerivWithinAt_slPhi {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (slPhi L q ρ) ((slPrimitive q x : ℂ) * slPhi L q ρ x +
      SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2)) (Icc 0 L) x := by
  rw [slPhi_fun_eq]
  exact hasDerivWithinAt_of_isSturmLiouvilleSol hq
    (SingularSturmLiouville.isSturmLiouvilleSol_fundC hL (memLp_slPrimitive hL hq) (ρ ^ 2)) hx

/-- Interval differentiability of `slS L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem hasDerivWithinAt_slS {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (slS L q ρ) ((slPrimitive q x : ℂ) * slS L q ρ x +
      SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2)) (Icc 0 L) x := by
  rw [slS_fun_eq]
  exact hasDerivWithinAt_of_isSturmLiouvilleSol hq
    (SingularSturmLiouville.isSturmLiouvilleSol_fundS hL (memLp_slPrimitive hL hq) (ρ ^ 2)) hx

/-- Interior differentiability of `slPhi L q ρ` on `(0, L)` for `q ∈ L²(0, L)`. -/
theorem hasDerivAt_slPhi {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (slPhi L q ρ) (deriv (slPhi L q ρ) x) x := by
  have hd := (hasDerivWithinAt_slPhi hL hq ρ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  exact hd.deriv ▸ hd

/-- Interior differentiability of `slS L q ρ` on `(0, L)` for `q ∈ L²(0, L)`. -/
theorem hasDerivAt_slS {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (slS L q ρ) (deriv (slS L q ρ) x) x := by
  have hd := (hasDerivWithinAt_slS hL hq ρ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  exact hd.deriv ▸ hd

/-- Interval derivative formula `φ'(ρ, x) = σ(x) φ(ρ, x) + φ^[1](ρ, x)` on `[0, L]`. -/
theorem derivWithin_slPhi_eq {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    derivWithin (slPhi L q ρ) (Icc 0 L) x = (slPrimitive q x : ℂ) * slPhi L q ρ x +
      SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2) :=
  (hasDerivWithinAt_slPhi hL.le hq ρ hx).derivWithin (uniqueDiffOn_Icc hL x hx)

/-- Interval derivative formula `S'(ρ, x) = σ(x) S(ρ, x) + S^[1](ρ, x)` on `[0, L]`. -/
theorem derivWithin_slS_eq {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    derivWithin (slS L q ρ) (Icc 0 L) x = (slPrimitive q x : ℂ) * slS L q ρ x +
      SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2) :=
  (hasDerivWithinAt_slS hL.le hq ρ hx).derivWithin (uniqueDiffOn_Icc hL x hx)

/-- Every classical Sturm–Liouville solution `y` of `-y'' + q y = ρ² y` on `[0, L]` is a linear
combination `y(x) = y(0) φ(ρ, x) + y'(0) S(ρ, x)` of the fundamental solutions. -/
theorem eq_linear_comb_of_isClassicalSLSol {L : ℝ} {q : ℝ → ℝ} {ρ : ℂ} {y : ℝ → ℂ}
    (h : IsClassicalSLSol L q (ρ ^ 2) y) {x : ℝ} (hx : x ∈ Icc 0 L) :
    y x = y 0 * slPhi L q ρ x + derivWithin y (Icc 0 L) 0 * slS L q ρ x := by
  obtain ⟨hL, hq, _, _⟩ := isClassicalSLSol_iff.mp h
  simpa only [slPrimitive_zero, Complex.ofReal_zero, zero_mul, sub_zero, slPhi_apply, slS_apply]
    using SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol
      (memLp_slPrimitive hL.le (memLp_of_continuousOn hq)) h.toIsSturmLiouvilleSol hx

/-- Uniqueness of classical Sturm–Liouville solutions with prescribed `(y 0, derivWithin y)` on
`[0, L]`. -/
theorem eq_of_isClassicalSLSol {L : ℝ} {q : ℝ → ℝ} {ρ : ℂ} {y₁ y₂ : ℝ → ℂ}
    (h₁ : IsClassicalSLSol L q (ρ ^ 2) y₁) (h₂ : IsClassicalSLSol L q (ρ ^ 2) y₂)
    (hy0 : y₁ 0 = y₂ 0)
    (hdy0 : derivWithin y₁ (Icc 0 L) 0 = derivWithin y₂ (Icc 0 L) 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    y₁ x = y₂ x := by
  rw [eq_linear_comb_of_isClassicalSLSol h₁ hx, eq_linear_comb_of_isClassicalSLSol h₂ hx,
    hy0, hdy0]

/-- Unit Wronskian identity `φ(ρ, x) S'(ρ, x) - φ'(ρ, x) S(ρ, x) = 1` on `[0, L]` using
interval derivatives, for `q ∈ L²(0, L)`. -/
theorem sl_wronskian_within_eq_one {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    slPhi L q ρ x * derivWithin (slS L q ρ) (Icc 0 L) x -
      derivWithin (slPhi L q ρ) (Icc 0 L) x * slS L q ρ x = 1 := by
  rw [derivWithin_slPhi_eq hL hq ρ hx, derivWithin_slS_eq hL hq ρ hx]
  have hW := SingularSturmLiouville.fund_wronskian_eq_one hL.le (memLp_slPrimitive hL.le hq) hx
    (ρ ^ 2)
  rw [← slPhi_apply, ← slS_apply] at hW; linear_combination hW

/-- Unit Wronskian identity `φ(ρ, x) S'(ρ, x) - φ'(ρ, x) S(ρ, x) = 1` at interior points
`x ∈ (0, L)` for `q ∈ L²(0, L)`. -/
theorem sl_wronskian_eq_one {L : ℝ} {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    slPhi L q ρ x * deriv (slS L q ρ) x - deriv (slPhi L q ρ) x * slS L q ρ x = 1 := by
  have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [← derivWithin_of_mem_nhds hnhds, ← derivWithin_of_mem_nhds hnhds]
  exact sl_wronskian_within_eq_one (hx.1.trans hx.2) hq ρ (Ioo_subset_Icc_self hx)

/-- Right-endpoint solution identity (`eq:Identity`): `T(ρ, L) = 0` and `T'(ρ, L) = 1`. -/
theorem slT_eq {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L) (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (ρ : ℂ) :
    slT L q ρ L = 0 ∧ derivWithin (slT L q ρ) (Icc 0 L) L = 1 := by
  refine ⟨slT_right L q ρ, ?_⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hS := hasDerivWithinAt_slS hL.le hq ρ hLmem
  have hPhi := hasDerivWithinAt_slPhi hL.le hq ρ hLmem
  rw [← derivWithin_slS_eq hL hq ρ hLmem] at hS
  rw [← derivWithin_slPhi_eq hL hq ρ hLmem] at hPhi
  rw [(((hS.const_mul (slPhi L q ρ L)).sub (hPhi.mul_const (slS L q ρ L))).congr
    (fun x _ ↦ slT_def L q ρ x) (slT_def L q ρ L)).derivWithin (uniqueDiffOn_Icc hL L hLmem)]
  exact sl_wronskian_within_eq_one hL hq ρ hLmem

/-- Carathéodory Sturm–Liouville solution pair for `T(ρ, x) = φ(ρ, L) S(ρ, x) - S(ρ, L) φ(ρ, x)`
on `[0, L]` (`q ∈ L²(0, L)`). -/
theorem isSturmLiouvilleSol_slT {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) :
    SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) (ρ ^ 2) (slT L q ρ)
      (fun x ↦ slPhi L q ρ L * SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2) -
        SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2) * slS L q ρ L) := by
  have hσ_lp := memLp_slPrimitive hL hq
  have h2 := ((SingularSturmLiouville.isSturmLiouvilleSol_fundS hL hσ_lp (ρ ^ 2)).smul
    (slPhi L q ρ L)).sub hσ_lp
    ((SingularSturmLiouville.isSturmLiouvilleSol_fundC hL hσ_lp (ρ ^ 2)).smul (slS L q ρ L))
  have h1 : (slPhi L q ρ L • fun x ↦ SingularSturmLiouville.fundS L (slPrimitive q) x (ρ ^ 2)) -
      (slS L q ρ L • fun x ↦ SingularSturmLiouville.fundC L (slPrimitive q) x (ρ ^ 2)) =
      slT L q ρ := by
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slT_def, slPhi_apply, slS_apply]
    ring
  have hq : (slPhi L q ρ L •
        fun x ↦ SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2)) -
      (slS L q ρ L • fun x ↦ SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2)) =
      fun x ↦ slPhi L q ρ L * SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2) -
        SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2) * slS L q ρ L := by
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [h1, hq] at h2

/-- Interval differentiability of `slT L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem hasDerivWithinAt_slT {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (slT L q ρ)
      ((slPrimitive q x : ℂ) * slT L q ρ x +
        (slPhi L q ρ L * SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2) -
          SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2) * slS L q ρ L))
      (Icc 0 L) x :=
  hasDerivWithinAt_of_isSturmLiouvilleSol hq (isSturmLiouvilleSol_slT hL hq ρ) hx

/-- Interval derivative formula for `slT L q ρ` on `[0, L]` for `q ∈ L²(0, L)`. -/
theorem derivWithin_slT_eq {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    derivWithin (slT L q ρ) (Icc 0 L) x =
      (slPrimitive q x : ℂ) * slT L q ρ x +
        (slPhi L q ρ L * SingularSturmLiouville.fundSQuasi L (slPrimitive q) x (ρ ^ 2) -
          SingularSturmLiouville.fundCQuasi L (slPrimitive q) x (ρ ^ 2) * slS L q ρ L) :=
  (hasDerivWithinAt_slT hL.le hq ρ hx).derivWithin (uniqueDiffOn_Icc hL x hx)

/-- Left-endpoint value `T(ρ, 0) = -S(ρ, L)`. -/
@[simp]
theorem slT_zero (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) : slT L q ρ 0 = -slS L q ρ L := by
  rw [slT_def, slS_zero, slPhi_zero]; ring

/-- Left-endpoint interval derivative `T'(ρ, 0) = φ(ρ, L)` within `[0, L]`. -/
theorem derivWithin_slT_zero {L : ℝ} {q : ℝ → ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) :
    derivWithin (slT L q ρ) (Icc 0 L) 0 = slPhi L q ρ L := by
  rw [derivWithin_slT_eq hL hq ρ ⟨le_rfl, hL.le⟩, slPrimitive_zero, Complex.ofReal_zero, zero_mul,
    zero_add, SingularSturmLiouville.fundSQuasi_zero, SingularSturmLiouville.fundCQuasi_zero,
    mul_one, zero_mul, sub_zero]

/-- Right-endpoint uniqueness for Carathéodory Sturm–Liouville solutions: if `y(L) = 0` and
`y^[1](L) = 0`, then `y(x) = 0` for all `x ∈ [0, L]`. -/
theorem eq_zero_of_isSturmLiouvilleSol_right {L : ℝ} {q : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (hL : 0 ≤ L) (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (h : SingularSturmLiouville.IsSturmLiouvilleSol L (slPrimitive q) lam y yQ)
    (hyL : y L = 0) (hyQL : yQ L = 0) {x : ℝ} (hx : x ∈ Icc 0 L) : y x = 0 := by
  have hσ_lp := memLp_slPrimitive hL hq
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hW := SingularSturmLiouville.fund_wronskian_eq_one hL hσ_lp hLmem lam
  have h1 : y 0 * SingularSturmLiouville.fundC L (slPrimitive q) L lam +
      yQ 0 * SingularSturmLiouville.fundS L (slPrimitive q) L lam = 0 := by
    rw [← SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol hσ_lp h hLmem, hyL]
  have h2 : y 0 * SingularSturmLiouville.fundCQuasi L (slPrimitive q) L lam +
      yQ 0 * SingularSturmLiouville.fundSQuasi L (slPrimitive q) L lam = 0 := by
    rw [← SingularSturmLiouville.quasi_eq_linear_comb_of_isSturmLiouvilleSol hσ_lp h hLmem, hyQL]
  have hy0 : y 0 = 0 := by
    linear_combination -y 0 * hW +
      SingularSturmLiouville.fundSQuasi L (slPrimitive q) L lam * h1 -
      SingularSturmLiouville.fundS L (slPrimitive q) L lam * h2
  have hyQ0 : yQ 0 = 0 := by
    linear_combination -yQ 0 * hW -
      SingularSturmLiouville.fundCQuasi L (slPrimitive q) L lam * h1 +
      SingularSturmLiouville.fundC L (slPrimitive q) L lam * h2
  rw [SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol hσ_lp h hx, hy0, hyQ0,
    zero_mul, zero_mul, add_zero]

/-- Abel reduction of order at `ρ = 0` (`RemarkAbelForS`): when `φ(0, t) ≠ 0` on `[0, L]`,
`S(0, x) = φ(0, x) ∫_0^x (1 / φ(0, t)²) dt` for every `x ∈ [0, L]`. -/
theorem slS_zero_eq_abel {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (hφ : ∀ t ∈ Icc 0 L, slPhi L q 0 t ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    slS L q 0 x = slPhi L q 0 x * ∫ t in (0 : ℝ)..x, (1 / slPhi L q 0 t ^ 2) := by
  have hφ_c := continuousOn_slPhi hL hq 0
  have hS_c := continuousOn_slS hL hq 0
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hderiv : ∀ t ∈ Ioo 0 x,
      HasDerivAt (fun s ↦ slS L q 0 s / slPhi L q 0 s) (1 / slPhi L q 0 t ^ 2) t := fun t ht ↦ by
    have htL : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans_le hx.2⟩
    refine ((hasDerivAt_slS hL hq 0 htL).div (hasDerivAt_slPhi hL hq 0 htL)
      (hφ t (Ioo_subset_Icc_self htL))).congr_deriv ?_
    rw [show deriv (slS L q 0) t * slPhi L q 0 t - slS L q 0 t * deriv (slPhi L q 0) t =
      slPhi L q 0 t * deriv (slS L q 0) t - deriv (slPhi L q 0) t * slS L q 0 t by ring,
      sl_wronskian_eq_one hq 0 htL]
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((hS_c.div hφ_c hφ).mono hsub) hderiv
    (((continuousOn_const.div (hφ_c.pow 2) (fun t ht ↦ pow_ne_zero 2 (hφ t ht))).mono hsub
      ).intervalIntegrable_of_Icc hx.1)
  simp only [Pi.div_apply, slS_zero, slPhi_zero, zero_div, sub_zero] at hint_eq
  rw [hint_eq, mul_div_cancel₀ _ (hφ x hx)]

/-- Abel relation between the zeroth NSBF coefficients `g₀(x)` and `s₀(x)` (`RemarkAbelForS`). -/
theorem nsbfCoeffS0_abel {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L)))
    (hφ : ∀ t ∈ Icc 0 L, slPhi L q 0 t ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (nsbfCoeffS0 L q x / 3 + 1) * (x : ℂ) =
      (nsbfCoeffG0 L q x + 1) * ∫ t in (0 : ℝ)..x, (1 / (nsbfCoeffG0 L q t + 1) ^ 2) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [← nsbfCoeffS0_eq L q hx0, slS_zero_eq_abel hL hq hφ hx]; simp only [nsbfCoeffG0_eq]

/-- Base-case formula `g_0(x) = f(x) - 1` for the recursive NSBF procedure (`Remark recursive`). -/
theorem nsbfRecCoeffG_zero (f : ℝ → ℂ) (x : ℝ) :
    nsbfRecCoeffG f 0 x = f x - 1 := by
  simp only [nsbfRecCoeffG_apply, mul_zero, zero_add, nsbfRecSigma_one, pow_zero, div_one]; ring

/-- Consistency of `nsbfRecCoeffG (slPhi L q 0) 0` with `nsbfCoeffG0 L q`. -/
theorem nsbfRecCoeffG_zero_slPhi (L : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    nsbfRecCoeffG (slPhi L q 0) 0 x = nsbfCoeffG0 L q x := by
  rw [nsbfRecCoeffG_zero, nsbfCoeffG0_apply]

private lemma nsbfRecSigma_two_eq {f : ℝ → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hf_c : ContinuousOn f (Icc 0 x))
    (hf_d : ∀ u ∈ Ioo 0 x, HasDerivAt f (deriv f u) u)
    (hf_dc : IntervalIntegrable (deriv f) volume 0 x) (hf0 : f 0 = 1) :
    nsbfRecSigma f 2 x =
      3 * (-(x : ℂ) / 2 + (1 / 2 : ℂ) * f x * ∫ u in (0 : ℝ)..x, (1 / f u ^ 2)) := by
  have heta : ∀ t ∈ Icc 0 x,
      (∫ u in (0 : ℝ)..t, ((u : ℂ) * deriv f u + (((0 + 1 : ℕ) : ℂ) - 1) * f u) *
        nsbfRecSigma f 0 u) = (f t - 1) / 2 := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Icc 0 x := Icc_subset_Icc_right ht.2
    have hae : ∀ᵐ u ∂volume, u ∈ uIoc 0 t →
        ((u : ℂ) * deriv f u + (((0 + 1 : ℕ) : ℂ) - 1) * f u) * nsbfRecSigma f 0 u =
          deriv f u / 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu _
      have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      simp only [nsbfRecSigma_zero]
      rw [show (((0 + 1 : ℕ) : ℂ) - 1) = 0 by norm_num, zero_mul, add_zero]; field_simp
    have hsub_u : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) x := by
      rw [uIcc_of_le ht.1, uIcc_of_le hx0]; exact hsub
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf_c.mono hsub)
        (fun u hu ↦ hf_d u ⟨hu.1, hu.2.trans_le ht.2⟩) (hf_dc.mono_set hsub_u), hf0]
  have htheta : ∫ u in (0 : ℝ)..x, (1 / f u ^ 2) *
      ((∫ s in (0 : ℝ)..u, ((s : ℂ) * deriv f s + (((0 + 1 : ℕ) : ℂ) - 1) * f s) *
        nsbfRecSigma f 0 s) - (u : ℂ) * f u * nsbfRecSigma f 0 u) =
      -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..x, (1 / f u ^ 2) := by
    have hae : ∀ᵐ u ∂volume, u ∈ uIoc 0 x →
        (1 / f u ^ 2) * ((∫ s in (0 : ℝ)..u, ((s : ℂ) * deriv f s +
          (((0 + 1 : ℕ) : ℂ) - 1) * f s) * nsbfRecSigma f 0 s) -
          (u : ℂ) * f u * nsbfRecSigma f 0 u) = -(1 / 2 : ℂ) * (1 / f u ^ 2) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu hux
      have huI : u ∈ Icc 0 x := Ioc_subset_Icc_self (uIoc_of_le hx0 ▸ hux)
      have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      rw [heta u huI, nsbfRecSigma_zero]; field_simp; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  rw [nsbfRecSigma_succ_succ]; dsimp only; simp only [↓reduceIte, one_mul]
  change ((2 * ((0 + 1 : ℕ) : ℂ) + 1) / (2 * ((0 + 1 : ℕ) : ℂ) - 3)) *
      ((x : ℂ) ^ 2 * nsbfRecSigma f 0 x + f x * ∫ u in (0 : ℝ)..x, (1 / f u ^ 2) *
        ((∫ s in (0 : ℝ)..u, ((s : ℂ) * deriv f s + (((0 + 1 : ℕ) : ℂ) - 1) * f s) *
          nsbfRecSigma f 0 s) - (u : ℂ) * f u * nsbfRecSigma f 0 u)) =
    3 * (-(x : ℂ) / 2 + (1 / 2 : ℂ) * f x * ∫ u in (0 : ℝ)..x, (1 / f u ^ 2))
  rw [htheta, nsbfRecSigma_zero, show (2 : ℂ) * ((0 + 1 : ℕ) : ℂ) + 1 = 3 by norm_num,
    show (2 : ℂ) * ((0 + 1 : ℕ) : ℂ) - 3 = -1 by norm_num]
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp; ring

/-- Base-case formula `s_0(x) = 3 (f(x) (∫_0^x 1/f(u)² du) / x - 1)` for the recursive NSBF
procedure (`Remark recursive`). -/
theorem nsbfRecCoeffS_zero {f : ℝ → ℂ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≠ 0)
    (hf_c : ContinuousOn f (Icc 0 x))
    (hf_d : ∀ u ∈ Ioo 0 x, HasDerivAt f (deriv f u) u)
    (hf_dc : IntervalIntegrable (deriv f) volume 0 x) (hf0 : f 0 = 1) :
    nsbfRecCoeffS f 0 x = 3 * (f x * (∫ u in (0 : ℝ)..x, (1 / f u ^ 2)) / (x : ℂ) - 1) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [nsbfRecCoeffS_apply]
  simp only [mul_zero, zero_add, pow_one]
  rw [nsbfRecSigma_two_eq hx0 hf_c hf_d hf_dc hf0]
  field_simp; ring

/-- Consistency of `nsbfRecCoeffS (slPhi L q 0) 0` with `nsbfCoeffS0 L q` on `(0, L]` when
`slPhi L q 0` is nonvanishing on `[0, L]`. -/
theorem nsbfRecCoeffS_zero_slPhi {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (hφ : ∀ t ∈ Icc 0 L, slPhi L q 0 t ≠ 0)
    {x : ℝ} (hx : x ∈ Ioc 0 L) :
    nsbfRecCoeffS (slPhi L q 0) 0 x = nsbfCoeffS0 L q x := by
  have hsolC := SingularSturmLiouville.isSturmLiouvilleSol_fundC hL (memLp_slPrimitive hL hq)
    ((0 : ℂ) ^ 2)
  have hφ_c := continuousOn_slPhi hL hq 0
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hsub_u : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) L := by
    rw [uIcc_of_le hx.1.le, uIcc_of_le hL]; exact hsub
  let dPhi : ℝ → ℂ := fun u ↦ (slPrimitive q u : ℂ) * slPhi L q 0 u +
    SingularSturmLiouville.fundCQuasi L (slPrimitive q) u ((0 : ℂ) ^ 2)
  have hdPhi_c : ContinuousOn dPhi (Icc 0 L) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_slPrimitive hL hq)).mul hφ_c).add
      hsolC.continuousOn_quasi
  have hint_df : IntervalIntegrable (deriv (slPhi L q 0)) volume 0 x :=
    ((hdPhi_c.intervalIntegrable_of_Icc hL).mono_set hsub_u).congr_uIoo fun u hu ↦ by
      rw [uIoo_of_le hx.1.le] at hu
      have hd := hasDerivAt_of_isSturmLiouvilleSol_of_mem_Ioo hq hsolC ⟨hu.1, hu.2.trans_le hx.2⟩
      rw [slPhi_fun_eq]; simpa only [dPhi, slPhi_apply] using hd.deriv.symm
  rw [nsbfRecCoeffS_zero hx.1.le hx.1.ne' (hφ_c.mono hsub)
    (fun u hu ↦ hasDerivAt_slPhi hL hq 0 ⟨hu.1, hu.2.trans_le hx.2⟩) hint_df (slPhi_zero L q 0),
    nsbfCoeffS0_apply, slS_zero_eq_abel hL hq hφ ⟨hx.1.le, hx.2⟩]

end

end Papers.arxiv_2507_16554
