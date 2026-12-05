module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20034.Basic
public import Papers.arxiv_2503_20034.InfiniteProduct

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Symmetrized Cornalba–Shiffman Lemma and Single-Period Instantiation

This module packages the symmetrized Cornalba–Shiffman entire map `Papers.arxiv_2503_20034.csMap`
constructed in `Papers/arxiv_2503_20034/InfiniteProduct.lean` into the full statement of
`\label{lem:fancy_CS}` and instantiates `\label{ex:single_period}` via `single_period_example`
from `Papers/arxiv_2503_20034/Basic.lean`.

## Main declarations

- **Isolated zeros**:
  - `Papers.arxiv_2503_20034.IsIsolatedZero`, `Papers.arxiv_2503_20034.isIsolatedZero_def`,
    `Papers.arxiv_2503_20034.isIsolatedZero_iff`,
    `Papers.arxiv_2503_20034.IsIsolatedZero.eq_zero`,
    `Papers.arxiv_2503_20034.IsIsolatedZero.exists_nhds_inter_eq_singleton`.
  - `Papers.arxiv_2503_20034.isIsolatedZero_of_hasStrictFDerivAt`,
    `Papers.arxiv_2503_20034.isIsolatedZero_of_differentiable_bijective_fderiv`.
  - `Papers.arxiv_2503_20034.exists_isIsolatedZero_and_not_isIsolatedZero`: `[Nontrivial]`
    non-vacuity and
    non-tautology witnesses.
- **Symmetrized zero layers and zero set**:
  - `Papers.arxiv_2503_20034.symmZeroLayer`, `Papers.arxiv_2503_20034.symmZeroLayer_def`,
    `Papers.arxiv_2503_20034.mem_symmZeroLayer_iff`,
    `Papers.arxiv_2503_20034.symmZeroLayer_subset_ball`.
  - `Papers.arxiv_2503_20034.symmZeroLayerFinset`,
    `Papers.arxiv_2503_20034.symmZeroLayerFinset_def`,
    `Papers.arxiv_2503_20034.coe_symmZeroLayerFinset`,
    `Papers.arxiv_2503_20034.mem_symmZeroLayerFinset_iff`,
    `Papers.arxiv_2503_20034.card_symmZeroLayerFinset`.
  - `Papers.arxiv_2503_20034.symmZeroSet`, `Papers.arxiv_2503_20034.symmZeroSet_def`,
    `Papers.arxiv_2503_20034.mem_symmZeroSet_iff`,
    `Papers.arxiv_2503_20034.symmZeroLayer_subset_symmZeroSet`.
- **Properties of `csMap`**:
  - `Papers.arxiv_2503_20034.isIsolatedZero_csMap_of_mem_symmZeroSet`.
  - `Papers.arxiv_2503_20034.one_le_maxModulus_csMap`,
    `Papers.arxiv_2503_20034.maxModulus_csMap_le`,
    `Papers.arxiv_2503_20034.log_maxModulus_csMap_le`,
    `Papers.arxiv_2503_20034.isOrderZero_csMap`,
    `Papers.arxiv_2503_20034.deriv_csMap_one_z_eq_zero`.
- **Main theorems**:
  - `Papers.arxiv_2503_20034.exists_symmetrized_cornalbaShiffman`: full statement of
    `\label{lem:fancy_CS}`
    with a uniform absolute constant `C > 1` independent of the period and rate sequences.
  - `Papers.arxiv_2503_20034.exists_single_period_orderZero`: concrete order-zero instantiation of
    `\label{ex:single_period}` for any fixed period `p ≥ 1` and any rate sequence `m : ℕ → ℕ`.

## Source correspondence

In `P-periodic-points.tex`:

- Section 3.2 (`\label{ex:single_period}`, lines 266--276):
  `Papers.arxiv_2503_20034.exists_single_period_orderZero`.
- Section 3.2 (`\label{lem:fancy_CS}`, lines 292--396): `Papers.arxiv_2503_20034.symmZeroLayer`,
  `Papers.arxiv_2503_20034.symmZeroLayerFinset`, `Papers.arxiv_2503_20034.symmZeroSet`,
  `Papers.arxiv_2503_20034.IsIsolatedZero`,
  `Papers.arxiv_2503_20034.isIsolatedZero_csMap_of_mem_symmZeroSet`,
  `Papers.arxiv_2503_20034.log_maxModulus_csMap_le`,
  `Papers.arxiv_2503_20034.isOrderZero_csMap`,
  `Papers.arxiv_2503_20034.deriv_csMap_one_z_eq_zero`,
  `Papers.arxiv_2503_20034.exists_symmetrized_cornalbaShiffman`.

## Formalization Notes

Minor inaccuracies in `\label{ex:single_period}` and `\label{lem:fancy_CS}` of
`P-periodic-points.tex` (the omitted `z_j ≠ 0` and `1 ≤ p`
conditions and `k - 1` typo in `\label{ex:single_period}`, and the proof typos `m_n + p_n` for
`m_n * p_n`, `+2^{-m}` for `-2^{-m}`, and `Q(2^n)` for `Q_n(2^n)` in `\label{lem:fancy_CS}`) are
documented and resolved in `Papers/arxiv_2503_20034/Basic.lean` and
`Papers/arxiv_2503_20034/InfiniteProduct.lean`. The packaged statements proved here preserve all
main conclusions in full generality.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2503_20034

/-! ### Isolated zeros -/

section IsolatedZero

variable {E F : Type*} [TopologicalSpace E] [Zero F]

/-- A point `x` is an **isolated zero** of `G : E → F` if `G x = 0` and `x` is the unique zero of
`G` in some neighborhood of `x`. -/
def IsIsolatedZero (G : E → F) (x : E) : Prop :=
  G x = 0 ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, G y = 0 → y = x

/-- Unfolding identity for `Papers.arxiv_2503_20034.IsIsolatedZero`. -/
theorem isIsolatedZero_def (G : E → F) (x : E) :
    IsIsolatedZero G x = (G x = 0 ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, G y = 0 → y = x) := by
  rfl

/-- Equivalence characterization of `Papers.arxiv_2503_20034.IsIsolatedZero`. -/
@[simp, grind =]
theorem isIsolatedZero_iff {G : E → F} {x : E} :
    IsIsolatedZero G x ↔ G x = 0 ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, G y = 0 → y = x := by
  rfl

/-- An isolated zero of `G` satisfies `G x = 0`. -/
theorem IsIsolatedZero.eq_zero {G : E → F} {x : E} (h : IsIsolatedZero G x) : G x = 0 :=
  h.1

/-- An isolated zero `x` of `G` has a neighborhood intersecting the zero locus `{y | G y = 0}` in
the singleton `{x}`. -/
theorem IsIsolatedZero.exists_nhds_inter_eq_singleton {G : E → F} {x : E}
    (h : IsIsolatedZero G x) :
    ∃ U ∈ 𝓝 x, U ∩ {y | G y = 0} = {x} := by
  obtain ⟨hx0, U, hU, hiso⟩ := h
  refine ⟨U, hU, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyU, hy0⟩
    exact Set.mem_singleton_iff.2 (hiso y hyU hy0)
  · rintro y rfl
    exact ⟨mem_of_mem_nhds hU, hx0⟩

end IsolatedZero

section IsolatedZeroIFT

/-- **Inverse Function Theorem isolation criterion for zeros.** If `G x = 0` and `G` has an
invertible strict Fréchet derivative `L : E ≃L[𝕜] F` at `x` (with `E` complete), then `x` is an
isolated zero of `G`. -/
theorem isIsolatedZero_of_hasStrictFDerivAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : E → F} {x : E} (hGx : G x = 0) (L : E ≃L[𝕜] F)
    (hderiv : HasStrictFDerivAt G (L : E →L[𝕜] F) x) :
    IsIsolatedZero G x := by
  refine ⟨hGx, {y | hderiv.localInverse G L x (G y) = y}, hderiv.eventually_left_inverse, ?_⟩
  intro y hy hGy
  have hleft : hderiv.localInverse G L x (G y) = y := hy
  rw [hGy, ← hGx, hderiv.localInverse_apply_image] at hleft
  exact hleft.symm

/-- For a holomorphic map `G : E → F` between finite-dimensional complex normed spaces, any zero
`x` at which `fderiv ℂ G x` is bijective is an isolated zero. -/
theorem isIsolatedZero_of_differentiable_bijective_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : E → F} (hG : Differentiable ℂ G) {x : E} (hGx : G x = 0)
    (hbij : Function.Bijective (fderiv ℂ G x)) :
    IsIsolatedZero G x := by
  have hE : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hF : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hanal : AnalyticAt ℂ G x :=
    hG.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem
  have hstrict : HasStrictFDerivAt G (fderiv ℂ G x) x := hanal.hasStrictFDerivAt
  let L : E ≃L[ℂ] F :=
    (LinearEquiv.ofBijective (fderiv ℂ G x).toLinearMap hbij).toContinuousLinearEquiv
  have hL : (L : E →L[ℂ] F) = fderiv ℂ G x := by
    ext v
    rfl
  rw [← hL] at hstrict
  exact isIsolatedZero_of_hasStrictFDerivAt hGx L hstrict

/-- On every pair of nontrivial real normed spaces `E` and `F`, `IsIsolatedZero` is both inhabited
(by `x ↦ ‖x‖ • v` at `0` for `v ≠ 0`) and refuted among zeros (by the constant zero map at `0`). -/
theorem exists_isIsolatedZero_and_not_isIsolatedZero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    (∃ (G : E → F) (x : E), IsIsolatedZero G x) ∧
      (∃ (G : E → F) (x : E), G x = 0 ∧ ¬ IsIsolatedZero G x) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨⟨fun x ↦ ‖x‖ • v, 0, ?_⟩, ⟨fun _ ↦ 0, 0, rfl, ?_⟩⟩
  · refine ⟨by simp, Set.univ, Filter.univ_mem, fun y _ hy ↦ ?_⟩
    exact norm_eq_zero.1 ((smul_eq_zero.1 hy).resolve_right hv)
  · rintro ⟨_, U, hU, hiso⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let y : E := (r / (2 * ‖e‖)) • e
    have hyU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
      calc r / (2 * ‖e‖) * ‖e‖ = r / 2 := by field_simp [he_pos.ne']
        _ < r := half_lt_self hr
    have hyeq : y = 0 := hiso y hyU rfl
    have hcoeff : r / (2 * ‖e‖) ≠ 0 :=
      (div_pos hr (mul_pos zero_lt_two (norm_pos_iff.2 he))).ne'
    exact he ((smul_eq_zero.1 hyeq).resolve_left hcoeff)

end IsolatedZeroIFT

/-! ### Symmetrized zero layers `Z_n` and zero set `Z` -/

section SymmZeroSet

/-- The `n`-th symmetrized zero layer `Z_n` of points `(e^{2πiℓ/p} / j, 2^n)` for `1 ≤ j ≤ m` and
`0 ≤ ℓ < p`. -/
noncomputable def symmZeroLayer (p m n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {x | ∃ j ∈ Finset.Icc 1 m, ∃ l ∈ Finset.range p,
    x = WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ), (2 : ℂ) ^ n]}

/-- Unfolding identity for `Papers.arxiv_2503_20034.symmZeroLayer`. -/
theorem symmZeroLayer_def (p m n : ℕ) :
    symmZeroLayer p m n =
      {x | ∃ j ∈ Finset.Icc 1 m, ∃ l ∈ Finset.range p,
        x = WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ), (2 : ℂ) ^ n]} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2503_20034.symmZeroLayer`. -/
@[simp, grind =]
theorem mem_symmZeroLayer_iff {p m n : ℕ} {x : EuclideanSpace ℂ (Fin 2)} :
    x ∈ symmZeroLayer p m n ↔
      ∃ j, 1 ≤ j ∧ j ≤ m ∧ ∃ l < p,
        x = WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ), (2 : ℂ) ^ n] := by
  simp [symmZeroLayer_def, and_assoc]

private lemma norm_exp_rot (p l : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ))‖ = 1 := by
  have harg : (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (l : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Explicit `Finset` realization of the `n`-th symmetrized zero layer `symmZeroLayer p m n`. -/
noncomputable def symmZeroLayerFinset (p m n : ℕ) : Finset (EuclideanSpace ℂ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 m ×ˢ Finset.range p).image fun jl ↦
    WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (jl.2 : ℂ) / (p : ℂ)) / (jl.1 : ℂ), (2 : ℂ) ^ n]

/-- Unfolding identity for `Papers.arxiv_2503_20034.symmZeroLayerFinset`. -/
theorem symmZeroLayerFinset_def (p m n : ℕ) :
    symmZeroLayerFinset p m n =
      (by
        classical
        exact (Finset.Icc 1 m ×ˢ Finset.range p).image fun jl ↦
          WithLp.toLp 2
            ![Complex.exp (2 * Real.pi * Complex.I * (jl.2 : ℂ) / (p : ℂ)) / (jl.1 : ℂ),
              (2 : ℂ) ^ n]) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2503_20034.symmZeroLayerFinset`. -/
@[simp, grind =]
theorem mem_symmZeroLayerFinset_iff {p m n : ℕ} {x : EuclideanSpace ℂ (Fin 2)} :
    x ∈ symmZeroLayerFinset p m n ↔
      ∃ j, 1 ≤ j ∧ j ≤ m ∧ ∃ l < p,
        x = WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ), (2 : ℂ) ^ n] := by
  classical
  simp only [symmZeroLayerFinset_def, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, l, ⟨⟨hj1, hjm⟩, hlp⟩, rfl⟩
    exact ⟨j, hj1, hjm, l, hlp, rfl⟩
  · rintro ⟨j, hj1, hjm, l, hlp, rfl⟩
    exact ⟨j, l, ⟨⟨hj1, hjm⟩, hlp⟩, rfl⟩

/-- The coercion of `symmZeroLayerFinset p m n` to a `Set` equals `symmZeroLayer p m n`. -/
@[simp, grind =]
theorem coe_symmZeroLayerFinset (p m n : ℕ) :
    (symmZeroLayerFinset p m n : Set (EuclideanSpace ℂ (Fin 2))) = symmZeroLayer p m n := by
  ext x
  simp only [Finset.mem_coe, mem_symmZeroLayerFinset_iff, mem_symmZeroLayer_iff]

/-- Cardinality of the `n`-th symmetrized zero layer: `(symmZeroLayerFinset p m n).card = m * p`. -/
theorem card_symmZeroLayerFinset (p m n : ℕ) :
    (symmZeroLayerFinset p m n).card = m * p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [symmZeroLayerFinset_def]
  rw [symmZeroLayerFinset_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at ha hb
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (a.2 : ℂ) / (p : ℂ)) / (a.1 : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (b.2 : ℂ) / (p : ℂ)) / (b.1 : ℂ) := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hab
    have hnorm : ((a.1 : ℝ))⁻¹ = ((b.1 : ℝ))⁻¹ := by
      have hn := congrArg norm h0
      simpa only [norm_div, norm_exp_rot, Complex.norm_natCast, one_div] using hn
    have h1 : a.1 = b.1 := Nat.cast_injective (inv_injective hnorm)
    have ha1_ne : (a.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (a.2 : ℂ) / (p : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (b.2 : ℂ) / (p : ℂ)) := by
      rw [h1] at h0
      exact (div_left_inj₀ (h1 ▸ ha1_ne)).1 h0
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp
    have hpow : ∀ l : ℕ, ζ ^ l = Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) := by
      intro l
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have h2 : a.2 = b.2 := hζ.pow_inj ha.2 hb.2 (by rw [hpow, hpow, hexp])
    exact Prod.ext h1 h2

/-- Every point of `symmZeroLayer p m n` lies strictly inside `Metric.ball 0 (2 ^ n + 1)`. -/
theorem symmZeroLayer_subset_ball (p m n : ℕ) :
    symmZeroLayer p m n ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) ((2 : ℝ) ^ n + 1) := by
  intro x hx
  rw [mem_symmZeroLayer_iff] at hx
  obtain ⟨j, hj1, _, l, _, rfl⟩ := hx
  rw [mem_ball_zero_iff]
  have hx0 : ‖Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_exp_rot, Complex.norm_natCast]
    exact (div_le_one (by positivity : (0 : ℝ) < j)).2 (by exact_mod_cast hj1)
  have hx1 : ‖(2 : ℂ) ^ n‖ = (2 : ℝ) ^ n := by
    rw [norm_pow, Complex.norm_ofNat]
  have hsq : ‖WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ),
        (2 : ℂ) ^ n]‖ ^ 2 < ((2 : ℝ) ^ n + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx1]
    have hsq0 : ‖Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ))]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2
    ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ), (2 : ℂ) ^ n]),
    show (0 : ℝ) < (2 : ℝ) ^ n + 1 by positivity]

/-- The union `Z = ⋃_{n ≥ 1} Z_n` of all symmetrized zero layers for period sequence `p` and rate
sequence `m`. -/
noncomputable def symmZeroSet (p m : ℕ → ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  ⋃ n : ℕ, symmZeroLayer (p (n + 1)) (m (n + 1)) (n + 1)

/-- Unfolding identity for `Papers.arxiv_2503_20034.symmZeroSet`. -/
theorem symmZeroSet_def (p m : ℕ → ℕ) :
    symmZeroSet p m = ⋃ n : ℕ, symmZeroLayer (p (n + 1)) (m (n + 1)) (n + 1) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2503_20034.symmZeroSet`. -/
@[simp, grind =]
theorem mem_symmZeroSet_iff {p m : ℕ → ℕ} {x : EuclideanSpace ℂ (Fin 2)} :
    x ∈ symmZeroSet p m ↔
      ∃ n, 1 ≤ n ∧ ∃ j, 1 ≤ j ∧ j ≤ m n ∧ ∃ l < p n,
        x = WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
            (2 : ℂ) ^ n] := by
  rw [symmZeroSet_def, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_symmZeroLayer_iff] at hk
    exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hk⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn, mem_symmZeroLayer_iff]
    exact h

/-- Each layer `symmZeroLayer (p n) (m n) n` with `1 ≤ n` is contained in `symmZeroSet p m`. -/
theorem symmZeroLayer_subset_symmZeroSet (p m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    symmZeroLayer (p n) (m n) n ⊆ symmZeroSet p m := by
  intro x hx
  rw [mem_symmZeroSet_iff]
  exact ⟨n, hn, mem_symmZeroLayer_iff.1 hx⟩

end SymmZeroSet

/-! ### Isolated zeros, uniform growth bound, and order zero for `csMap` -/

section CSMapProperties

/-- Every point of `symmZeroSet p m` is an isolated zero of `csMap p m` whenever `∀ n, 1 ≤ p n`. -/
theorem isIsolatedZero_csMap_of_mem_symmZeroSet {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ symmZeroSet p m) :
    IsIsolatedZero (csMap p m) x := by
  rw [mem_symmZeroSet_iff] at hx
  obtain ⟨n, hn, j, hj1, hjm, l, _, rfl⟩ := hx
  exact isIsolatedZero_of_differentiable_bijective_fderiv (differentiable_csMap hp)
    (csMap_root p m hn hj1 hjm l) (fderiv_csMap_root_bijective hp hn hj1 hjm l)

/-- Uniform lower bound `1 ≤ maxModulus (csMap p m) R` for all `0 ≤ R` (ensuring
`0 < maxModulus (csMap p m) R` and `0 ≤ Real.log (maxModulus (csMap p m) R)`). -/
theorem one_le_maxModulus_csMap {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ maxModulus (csMap p m) R := by
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Metric.closedBall 0 R := by
    simpa [mem_closedBall_zero_iff] using hR
  have hcoord : (1 : ℝ) = ‖csMap p m 0 1‖ := by
    simp [csMap_apply_one, csSecond_def, dyadicProd_zero]
  calc (1 : ℝ) = ‖csMap p m 0 1‖ := hcoord
    _ ≤ ‖csMap p m 0‖ := PiLp.norm_apply_le (csMap p m 0) 1
    _ ≤ maxModulus (csMap p m) R :=
      norm_le_maxModulus (differentiable_csMap hp).continuous h0

/-- Uniform upper bound `maxModulus (csMap p m) R ≤ exp (2 * (log (R + 1)) ^ 2 + 5)` for all
`R : ℝ`, independent of `p` and `m`. -/
theorem maxModulus_csMap_le {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (R : ℝ) :
    maxModulus (csMap p m) R ≤ Real.exp (2 * (Real.log (R + 1)) ^ 2 + 5) := by
  refine maxModulus_le_of_forall_norm_le (Real.exp_nonneg _) fun x hx ↦ ?_
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have hlog : Real.log (‖x‖ + 1) ≤ Real.log (R + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_nn : 0 ≤ Real.log (‖x‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg x])
  have hsq : (Real.log (‖x‖ + 1)) ^ 2 ≤ (Real.log (R + 1)) ^ 2 := by
    nlinarith
  exact (norm_csMap_le hp x).trans (Real.exp_le_exp.2 (by linarith))

/-- Uniform logarithmic maximum-modulus bound
`Real.log (maxModulus (csMap p m) R) ≤ 40 * (Real.log (R + 1)) ^ 2 + 5` for all `0 ≤ R` and all
period/rate sequences with `∀ n, 1 ≤ p n`. -/
theorem log_maxModulus_csMap_le {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) {R : ℝ} (hR : 0 ≤ R) :
    Real.log (maxModulus (csMap p m) R) ≤ 40 * (Real.log (R + 1)) ^ 2 + 5 := by
  have hpos : 0 < maxModulus (csMap p m) R :=
    lt_of_lt_of_le zero_lt_one (one_le_maxModulus_csMap hp hR)
  have hle : maxModulus (csMap p m) R ≤ Real.exp (40 * (Real.log (R + 1)) ^ 2 + 5) :=
    (maxModulus_csMap_le hp R).trans
      (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.log (R + 1))]))
  simpa only [Real.log_exp] using Real.log_le_log hpos hle

/-- The symmetrized Cornalba–Shiffman map `csMap p m` has order zero whenever `∀ n, 1 ≤ p n`. -/
theorem isOrderZero_csMap {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) :
    IsOrderZero (csMap p m) := by
  refine isOrderZero_of_norm_le_exp_sq_log (C₁ := Real.exp 5) (C₂ := 2) fun x ↦ ?_
  calc ‖csMap p m x‖ ≤ Real.exp (2 * (Real.log (‖x‖ + 1)) ^ 2 + 5) := norm_csMap_le hp x
    _ = Real.exp 5 * Real.exp (2 * (Real.log (‖x‖ + 1)) ^ 2) := by
      rw [← Real.exp_add, add_comm]

/-- The partial derivative with respect to `z` of the second coordinate of `csMap p m` vanishes
identically (`∂g₂ / ∂z ≡ 0`). -/
theorem deriv_csMap_one_z_eq_zero (p m : ℕ → ℕ) (z w : ℂ) :
    deriv (fun ζ ↦ csMap p m (WithLp.toLp 2 ![ζ, w]) 1) z = 0 := by
  have hfun : (fun ζ ↦ csMap p m (WithLp.toLp 2 ![ζ, w]) 1) = fun _ ↦ csSecond w := by
    ext ζ
    simp [csMap_apply_one]
  rw [hfun, deriv_const]

end CSMapProperties

/-! ### Symmetrized Cornalba–Shiffman lemma and single-period instantiation -/

section MainTheorems

/-- **Symmetrized Cornalba–Shiffman Lemma.** There exists a uniform constant `C > 1` such that for
every sequence of periods `p : ℕ → ℕ` with `∀ n, 1 ≤ p n` and every rate sequence `m : ℕ → ℕ`,
there is an entire order-zero map `G : ℂ² → ℂ²` whose isolated zeros contain `symmZeroSet p m`,
whose partial `z`-derivative of the first coordinate is nonvanishing and rotationally equivariant
along every prescribed orbit, whose second coordinate is independent of `z` with nonvanishing
`w`-derivative on `symmZeroSet p m`, and whose maximum modulus satisfies
`log M_G(R) ≤ 40 * (log (R + 1)) ^ 2 + C` for all `R ≥ 0`. -/
theorem exists_symmetrized_cornalbaShiffman :
    ∃ C : ℝ, 1 < C ∧
      ∀ (p m : ℕ → ℕ), (∀ n, 1 ≤ p n) →
        ∃ G : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
          Differentiable ℂ G ∧
          IsOrderZero G ∧
          (∀ x ∈ symmZeroSet p m, IsIsolatedZero G x) ∧
          (∀ n, 1 ≤ n → ∀ j ∈ Finset.Icc 1 (m n), ∀ l ∈ Finset.range (p n),
            let z₀ : ℂ := ((j : ℂ)⁻¹)
            let zₗ : ℂ := (planeRot (p n))^[l] z₀
            let dz : ℂ → ℂ := fun z ↦ deriv (fun ζ ↦ (G (WithLp.toLp 2 ![ζ, (2 : ℂ) ^ n])) 0) z
            dz zₗ ≠ 0 ∧
            dz zₗ = Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ))) * dz z₀) ∧
          (∀ x ∈ symmZeroSet p m, deriv (fun w ↦ (G (WithLp.toLp 2 ![x 0, w])) 1) (x 1) ≠ 0) ∧
          (∀ z₁ z₂ w : ℂ, (G (WithLp.toLp 2 ![z₁, w])) 1 = (G (WithLp.toLp 2 ![z₂, w])) 1) ∧
          (∀ R : ℝ, 0 ≤ R → Real.log (maxModulus G R) ≤ 40 * (Real.log (R + 1)) ^ 2 + C) := by
  refine ⟨5, by norm_num, fun p m hp ↦ ⟨csMap p m, differentiable_csMap hp, isOrderZero_csMap hp,
    fun x hx ↦ isIsolatedZero_csMap_of_mem_symmZeroSet hp hx, ?_, ?_, ?_,
    fun R hR ↦ log_maxModulus_csMap_le hp hR⟩⟩
  · intro n hn j hj l _
    rcases Finset.mem_Icc.1 hj with ⟨hj1, hjm⟩
    dsimp only
    have hfun : (fun ζ ↦ csMap p m (WithLp.toLp 2 ![ζ, (2 : ℂ) ^ n]) 0) =
        fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n) := by
      ext ζ
      simp [csMap_apply_zero]
    rw [hfun, planeRot_iterate]
    refine ⟨?_, deriv_csFirst_z_rot_equivariant p m hn l ((j : ℂ)⁻¹)⟩
    rw [← div_eq_mul_inv]
    exact deriv_csFirst_z_ne_zero hn (hp n) hj1 hjm l
  · intro x hx
    rw [mem_symmZeroSet_iff] at hx
    obtain ⟨n, hn, j, _, _, l, _, rfl⟩ := hx
    have hfun : (fun w ↦ csMap p m (WithLp.toLp 2
        ![(WithLp.toLp 2
          ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
            (2 : ℂ) ^ n]) 0, w]) 1) = dyadicProd := by
      ext w
      simp [csMap_apply_one, csSecond_def]
    rw [hfun]
    exact deriv_dyadicProd_two_pow_ne_zero hn
  · intro z₁ z₂ w
    simp [csMap_apply_one]

/-- **Single-period entire order-zero instantiation.** For every fixed period `p ≥ 1` and every
rate sequence `m : ℕ → ℕ`, there exists an explicit entire order-zero map `F_p : ℂ² → ℂ²`
(obtained by rescaling `csMap` and adding the rotation `(planeRot p z, w)`) whose count of
`p`-primitive periodic points in `Metric.ball 0 (2 ^ n)` is at least `m n` for every `n : ℕ`. -/
theorem exists_single_period_orderZero {p : ℕ} (hp : 1 ≤ p) (m : ℕ → ℕ) :
    ∃ F_p : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      Differentiable ℂ F_p ∧
      IsOrderZero F_p ∧
      ∀ n : ℕ, (m n : ℕ∞) ≤ primitivePeriodicCount F_p p ((2 : ℝ) ^ n) := by
  classical
  let G : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    csMap (fun _ ↦ p) (fun k ↦ m (k - 1))
  let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ G ((4 : ℂ) • x)
  have hF_diff : Differentiable ℂ F :=
    (differentiable_csMap (fun _ ↦ hp)).comp (differentiable_id.const_smul (4 : ℂ))
  have hF_ord : IsOrderZero F :=
    (isOrderZero_csMap (fun _ ↦ hp)).comp_smul (4 : ℂ)
  have hzeros : ∀ n : ℕ, ∃ S : Finset (EuclideanSpace ℂ (Fin 2)),
      S.card = m n ∧
      (∀ x ∈ S, x ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) ((2 : ℝ) ^ n)) ∧
      (∀ x ∈ S, p = 1 ∨ x 0 ≠ 0) ∧
      (∀ x ∈ S, ∀ l < p, F (WithLp.toLp 2 ![(planeRot p)^[l] (x 0), x 1]) = 0) := by
    intro n
    let pt : ℕ → EuclideanSpace ℂ (Fin 2) :=
      fun j ↦ WithLp.toLp 2 ![((4 : ℂ) * (j : ℂ))⁻¹, (2 : ℂ) ^ (n + 1) / 4]
    refine ⟨(Finset.Icc 1 (m n)).image pt, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc, Nat.add_sub_cancel]
      · intro a ha b hb hab
        have h0 : ((4 : ℂ) * (a : ℂ))⁻¹ = ((4 : ℂ) * (b : ℂ))⁻¹ := by
          simpa [pt] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hab
        have hmul : (4 : ℂ) * (a : ℂ) = (4 : ℂ) * (b : ℂ) := inv_injective h0
        exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hmul)
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [mem_ball_zero_iff]
      have hx0 : ‖((4 : ℂ) * (j : ℂ))⁻¹‖ ≤ 1 / 4 := by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have h4j : (4 : ℝ) ≤ 4 * (j : ℝ) := by linarith
        simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 4) h4j
      have hx1 : ‖(2 : ℂ) ^ (n + 1) / 4‖ = (2 : ℝ) ^ n / 2 := by
        rw [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat, pow_succ]
        ring
      have hsq : ‖pt j‖ ^ 2 < ((2 : ℝ) ^ n) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, hx1]
        have h0sq : ‖((4 : ℂ) * (j : ℂ))⁻¹‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          nlinarith [norm_nonneg (((4 : ℂ) * (j : ℂ))⁻¹)]
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith [norm_nonneg (pt j), show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      simp only [pt, Matrix.cons_val_zero]
      exact Or.inr (inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega))))
    · intro x hx l _
      rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.1 hj with ⟨hj1, hjm⟩
      have hscale : (4 : ℂ) • WithLp.toLp 2 ![(planeRot p)^[l] ((pt j) 0), (pt j) 1] =
          WithLp.toLp 2
            ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ),
              (2 : ℂ) ^ (n + 1)] := by
        ext i
        fin_cases i
        · simp only [pt, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero,
            planeRot_iterate]
          have h4 : (4 : ℂ) ≠ 0 := by norm_num
          field_simp [h4]
        · simp only [pt, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          have h4 : (4 : ℂ) ≠ 0 := by norm_num
          field_simp [h4]
      change G ((4 : ℂ) • WithLp.toLp 2 ![(planeRot p)^[l] ((pt j) 0), (pt j) 1]) = 0
      rw [hscale]
      exact csMap_root (fun _ ↦ p) (fun k ↦ m (k - 1)) (Nat.succ_le_succ (Nat.zero_le n))
        hj1 (by simpa using hjm) l
  exact ⟨fun x ↦ F x + WithLp.toLp 2 ![planeRot p (x 0), x 1],
    single_period_example hp hF_diff hF_ord m hzeros⟩

end MainTheorems

end Papers.arxiv_2503_20034

end
