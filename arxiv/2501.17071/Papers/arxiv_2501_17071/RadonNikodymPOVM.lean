module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Radon-Nikodym Theorem for POVMs (Appendix A)

This module formalizes Appendix A (`sec:radonnikodymPOVM`, `main.tex:314-359`), specifically
Robinson's characterization of decomposable POVMs on separable Hilbert spaces
([Robinson 2014, Theorem 3.3.2], paraphrased at `main.tex:340-353`) and the discrete special case
`Ω = ℕ` (`main.tex:355-356`).

## Main results

* `Papers.arxiv_2501_17071.robinson_unbounded_density_counterexample`: shows that without the
  a.e. norm bound `Q(x) ≤ 1` (`‖Q(x)‖ ≤ 1`), condition `(ii)` in `main.tex:347-351` does not imply
  condition `(i)` (`‖M(X)‖ ≤ λ(X)`).
* `Papers.arxiv_2501_17071.robinson_povm_radonNikodym_iff`: the sharp equivalence on any
  separable complex Hilbert space `H` and `σ`-finite measure `λ`:
  `(∀ X, MeasurableSet X → ENNReal.ofReal ‖M.effect X‖ ≤ λ X)` holds if and only if `M` admits a
  weakly `λ`-measurable density `Q : Ω → B(H)` with `0 ≤ Q(x) ≤ 1` `λ`-a.e. and
  `M(X) = ∫_X Q(x) dλ(x)` weakly for all measurable `X`.
* `Papers.arxiv_2501_17071.decomposablePOVMOfNat`: every POVM on `ℕ` is decomposable with
  respect to counting measure (`main.tex:355-356`).
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

section Counterexample

/-- Counterexample showing that condition `(ii)` in the paraphrased statement of
Appendix A (`main.tex:340-353`) without the bound `Q(x) ≤ 1` (`‖Q(x)‖ ≤ 1`) does not imply
condition `(i)` (`‖M(X)‖ ≤ λ(X)`): on `Ω = Unit`, `H = ℂ`, `λ = (1/2) • δ_()`, `M(univ) = 1`,
the positive density `Q(()) = 2 • 1` represents `M` with respect to `λ`, yet
`‖M(univ)‖ = 1 > 1/2 = λ(univ)`. -/
theorem robinson_unbounded_density_counterexample :
    ∃ (lam : Measure Unit) (_ : SigmaFinite lam) (M : POVM ℂ Unit) (Q : Unit → (ℂ →L[ℂ] ℂ)),
      (∀ x, (Q x).IsPositive) ∧
      (∀ ψ φ : ℂ, Measurable (fun x ↦ ⟪ψ, Q x φ⟫_ℂ)) ∧
      (∀ X : Set Unit, MeasurableSet X → ∀ ψ φ : ℂ,
        IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam ∧
        ⟪ψ, M.effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂lam) ∧
      ¬ (∀ X : Set Unit, MeasurableSet X → ENNReal.ofReal ‖M.effect X‖ ≤ lam X) := by
  classical
  let lam : Measure Unit := ENNReal.ofReal (1 / 2) • Measure.dirac ()
  have hfin : IsFiniteMeasure lam :=
    ⟨by simp [lam]⟩
  let M : POVM ℂ Unit :=
    { effect := fun X ↦ if () ∈ X then (1 : ℂ →L[ℂ] ℂ) else 0
      effect_isPositive := fun X _ ↦ by
        split_ifs
        · exact ContinuousLinearMap.isPositive_one
        · exact ContinuousLinearMap.isPositive_zero
      effect_empty := by simp
      effect_univ := by simp
      effect_iUnion := fun f _ hdisj ψ φ ↦ by
        classical
        by_cases hex : ∃ n, () ∈ f n
        · obtain ⟨n, hn⟩ := hex
          have hmem : () ∈ ⋃ m, f m := Set.mem_iUnion.mpr ⟨n, hn⟩
          simp only [hmem, ↓reduceIte]
          have hsingle := hasSum_single n
            (f := fun m ↦ ⟪ψ, (if () ∈ f m then (1 : ℂ →L[ℂ] ℂ) else 0) φ⟫_ℂ) fun m hm ↦ by
            have hnot : () ∉ f m := fun h ↦ Set.disjoint_left.mp (hdisj hm) h hn
            simp [hnot]
          simpa [hn] using hsingle
        · have hnot : () ∉ ⋃ m, f m := by simpa [Set.mem_iUnion] using hex
          simp only [hnot, ↓reduceIte, zero_apply, inner_zero_right]
          have hall : ∀ m, ⟪ψ, (if () ∈ f m then (1 : ℂ →L[ℂ] ℂ) else 0) φ⟫_ℂ = 0 := by
            intro m
            have hm : () ∉ f m := fun h ↦ hex ⟨m, h⟩
            simp [hm]
          simpa only [hall] using (hasSum_zero (α := ℂ)) }
  let Q : Unit → (ℂ →L[ℂ] ℂ) := fun _ ↦ (1 : ℂ →L[ℂ] ℂ) + (1 : ℂ →L[ℂ] ℂ)
  refine ⟨lam, inferInstance, M, Q, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ContinuousLinearMap.isPositive_one.add ContinuousLinearMap.isPositive_one
  · intro ψ φ
    exact measurable_const (a := ⟪ψ, ((1 : ℂ →L[ℂ] ℂ) + (1 : ℂ →L[ℂ] ℂ)) φ⟫_ℂ)
  · intro X hX ψ φ
    refine ⟨IntegrableOn.of_finite (Set.toFinite X), ?_⟩
    rw [← integral_indicator hX, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_unique, Measure.real, lam, smul_apply, smul_eq_mul,
      Measure.dirac_apply' () (measurableSet_singleton ()),
      Set.indicator_of_mem (Set.mem_singleton ()), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    by_cases hmem : () ∈ X
    · simp only [M, Q, hmem, ↓reduceIte, Set.indicator_of_mem hmem, add_apply,
        one_apply_eq_self, inner_add_right, Complex.real_smul]
      push_cast
      ring
    · simp [M, Q, hmem]
  · intro hle
    have huniv := hle Set.univ MeasurableSet.univ
    have hnorm : ‖M.effect Set.univ‖ = 1 := by
      simp [M]
    have hlam : lam Set.univ = ENNReal.ofReal (1 / 2) := by
      simp [lam]
    rw [hnorm, hlam] at huniv
    have hreal : (1 : ℝ) ≤ 1 / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp huniv
    linarith

end Counterexample

section RatComplexHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Gaussian rational `a + b i ∈ ℂ` used to build a countable dense `ℚ[i]`-subspace. -/
private def ratComplex (a b : ℚ) : ℂ :=
  (a : ℂ) + (b : ℂ) * Complex.I

private lemma dense_range_ratComplex : Dense (Set.range fun p : ℚ × ℚ ↦ ratComplex p.1 p.2) := by
  rw [Metric.dense_iff]
  intro z ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
  refine ⟨ratComplex a b, ?_, ⟨(a, b), rfl⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  have hre : |(ratComplex a b - z).re| < ε / 2 := by
    simp only [ratComplex, Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ratCast_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [abs_lt]
    constructor <;> linarith
  have him : |(ratComplex a b - z).im| < ε / 2 := by
    simp only [ratComplex, Complex.sub_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.ratCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [abs_lt]
    constructor <;> linarith
  have hle : ‖ratComplex a b - z‖ ≤ |(ratComplex a b - z).re| + |(ratComplex a b - z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith

/-- The `ℚ[i]`-linear span of a subset `S ⊆ H`, given as finite sums of `ratComplex` multiples. -/
private def ratComplexSpan (S : Set H) : Set H :=
  Set.range fun l : List (ℚ × ℚ × S) ↦ (l.map fun p ↦ ratComplex p.1 p.2.1 • (p.2.2 : H)).sum

private lemma subset_ratComplexSpan (S : Set H) : S ⊆ ratComplexSpan S := by
  intro x hx
  refine ⟨[(1, 0, ⟨x, hx⟩)], ?_⟩
  simp [ratComplex]

private lemma zero_mem_ratComplexSpan (S : Set H) : (0 : H) ∈ ratComplexSpan S :=
  ⟨[], by simp⟩

private lemma add_mem_ratComplexSpan {S : Set H} {u v : H} (hu : u ∈ ratComplexSpan S)
    (hv : v ∈ ratComplexSpan S) : u + v ∈ ratComplexSpan S := by
  obtain ⟨l₁, rfl⟩ := hu
  obtain ⟨l₂, rfl⟩ := hv
  exact ⟨l₁ ++ l₂, by simp⟩

private lemma smul_mem_ratComplexSpan {S : Set H} (a b : ℚ) {u : H}
    (hu : u ∈ ratComplexSpan S) : ratComplex a b • u ∈ ratComplexSpan S := by
  obtain ⟨l, rfl⟩ := hu
  refine ⟨l.map fun p ↦ (a * p.1 - b * p.2.1, a * p.2.1 + b * p.1, p.2.2), ?_⟩
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, ih]
    congr 1
    rw [smul_smul]
    congr 1
    simp only [ratComplex]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma neg_mem_ratComplexSpan {S : Set H} {u : H} (hu : u ∈ ratComplexSpan S) :
    -u ∈ ratComplexSpan S := by
  have h := smul_mem_ratComplexSpan (-1) 0 hu
  simpa [ratComplex] using h

private lemma sub_mem_ratComplexSpan {S : Set H} {u v : H} (hu : u ∈ ratComplexSpan S)
    (hv : v ∈ ratComplexSpan S) : u - v ∈ ratComplexSpan S := by
  rw [sub_eq_add_neg]
  exact add_mem_ratComplexSpan hu (neg_mem_ratComplexSpan hv)

private lemma I_smul_mem_ratComplexSpan {S : Set H} {u : H} (hu : u ∈ ratComplexSpan S) :
    Complex.I • u ∈ ratComplexSpan S := by
  have h := smul_mem_ratComplexSpan 0 1 hu
  simpa [ratComplex] using h

private lemma countable_ratComplexSpan {S : Set H} (hS : S.Countable) :
    (ratComplexSpan S).Countable := by
  have : Countable S := hS.to_subtype
  exact Set.countable_range _

end RatComplexHelpers

section RobinsonTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Easy direction `(ii) → (i)` of Robinson's Theorem 3.3.2: a weakly `λ`-measurable density `Q`
with `0 ≤ Q(x) ≤ 1` `λ`-a.e. implies `‖M(X)‖ ≤ λ(X)` for every measurable `X`. -/
lemma norm_effect_le_of_density_le_one {lam : Measure Ω} (M : POVM H Ω)
    (Q : Ω → (H →L[ℂ] H))
    (hQ_bound : ∀ᵐ x ∂lam, (Q x).IsPositive ∧ Q x ≤ 1)
    (hQ_int : ∀ X, MeasurableSet X → ∀ ψ φ : H,
      IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam ∧
      ⟪ψ, M.effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂lam)
    {X : Set Ω} (hX : MeasurableSet X) :
    ENNReal.ofReal ‖M.effect X‖ ≤ lam X := by
  by_cases htop : lam X = ∞
  · rw [htop]; exact le_top
  have hfin : lam X < ∞ := lt_top_iff_ne_top.mpr htop
  -- First show `Re ⟪u, M(X) u⟫ ≤ (lam X).toReal * ‖u‖^2` for all `u : H`.
  have hre_le : ∀ u : H, (⟪u, M.effect X u⟫_ℂ).re ≤ (lam X).toReal * ‖u‖ ^ 2 := by
    intro u
    obtain ⟨hint, heq⟩ := hQ_int X hX u u
    have hre := Complex.reCLM.integral_comp_comm hint
    have h1 : (⟪u, M.effect X u⟫_ℂ).re = ∫ x in X, (⟪u, Q x u⟫_ℂ).re ∂lam := by
      simpa [heq] using hre.symm
    rw [h1]
    have hle_ae : ∀ᵐ x ∂(lam.restrict X), (⟪u, Q x u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
      refine ae_restrict_of_ae (hQ_bound.mono fun x hx ↦ ?_)
      have hsub := (ContinuousLinearMap.le_def.mp hx.2).re_inner_nonneg_right u
      change 0 ≤ (⟪u, ((1 : H →L[ℂ] H) - Q x) u⟫_ℂ).re at hsub
      rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re] at hsub
      have hu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) u
      linarith
    have hconst_int : IntegrableOn (fun _ : Ω ↦ ‖u‖ ^ 2) X lam :=
      integrableOn_const htop
    calc ∫ x in X, (⟪u, Q x u⟫_ℂ).re ∂lam
        ≤ ∫ _x in X, ‖u‖ ^ 2 ∂lam :=
          integral_mono_ae (Complex.reCLM.integrable_comp hint) hconst_int hle_ae
      _ = (lam X).toReal * ‖u‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
  -- Now deduce `‖M(X)‖ ≤ (lam X).toReal` using the elementary positivity trick from `Defs.lean`!
  have hnorm_le : ‖M.effect X‖ ≤ (lam X).toReal := by
    have hpos := M.effect_isPositive X hX
    have hc_nn : 0 ≤ (lam X).toReal := ENNReal.toReal_nonneg
    refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun u ↦ ?_
    set c : ℝ := (lam X).toReal
    set v : H := M.effect X u
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul]
      have hu0 : (⟪u, v⟫_ℂ).re = 0 :=
        le_antisymm (by simpa [hc0] using hre_le u) (M.inner_effect_nonneg hX u)
      -- For any `t : ℝ`, `0 ≤ Re ⟪u - t • v, M(X)(u - t • v)⟫ = -2 t ‖v‖^2 + t^2 Re ⟪v, M(X) v⟫`.
      -- And `Re ⟪v, M(X) v⟫ ≤ 0`, so `-2 t ‖v‖^2 ≥ 0` for all `t`, forcing `‖v‖ = 0`!
      have hv0 : (⟪v, M.effect X v⟫_ℂ).re = 0 :=
        le_antisymm (by simpa [hc0] using hre_le v) (M.inner_effect_nonneg hX v)
      have hquad := hpos.re_inner_nonneg_right (u - v)
      have hsym : ⟪u, M.effect X v⟫_ℂ = ⟪v, v⟫_ℂ := by
        simpa [v] using (hpos.inner_left_eq_inner_right u v).symm
      have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym] at hquad
      change 0 ≤ ((⟪u, v⟫_ℂ - ⟪v, v⟫_ℂ) - (⟪v, v⟫_ℂ - ⟪v, M.effect X v⟫_ℂ)).re at hquad
      simp only [Complex.sub_re, hu0, hv0, hv_sq] at hquad
      have hvn : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      rw [hvn]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      -- Put `x = c • u - v`: `0 ≤ Re ⟪c • u - v, M(X)(c • u - v)⟫`
      -- `= c^2 Re ⟪u, v⟫ - 2 c ‖v‖^2 + Re ⟪v, M(X) v⟫ ≤ c^2 Re ⟪u, v⟫ - c ‖v‖^2`.
      have hquad := hpos.re_inner_nonneg_right ((c : ℂ) • u - v)
      have hsym : ⟪u, M.effect X v⟫_ℂ = ⟪v, v⟫_ℂ := by
        simpa [v] using (hpos.inner_left_eq_inner_right u v).symm
      have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
      have hexp : (⟪(c : ℂ) • u - v, M.effect X ((c : ℂ) • u - v)⟫_ℂ).re =
          c ^ 2 * (⟪u, v⟫_ℂ).re - 2 * c * ‖v‖ ^ 2 + (⟪v, M.effect X v⟫_ℂ).re := by
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hsym]
        change ((starRingEnd ℂ (c : ℂ) * ((c : ℂ) * ⟪u, v⟫_ℂ) - starRingEnd ℂ (c : ℂ) * ⟪v, v⟫_ℂ) -
          ((c : ℂ) * ⟪v, v⟫_ℂ - ⟪v, M.effect X v⟫_ℂ)).re = _
        simp only [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.sub_re,
          Complex.re_ofReal_mul, hv_sq]
        ring
      change 0 ≤ (⟪(c : ℂ) • u - v, M.effect X ((c : ℂ) • u - v)⟫_ℂ).re at hquad
      rw [hexp] at hquad
      have hv_le : (⟪v, M.effect X v⟫_ℂ).re ≤ c * ‖v‖ ^ 2 := hre_le v
      have hcs : (⟪u, v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm u v)
      have hstep : c * ‖v‖ ^ 2 ≤ c ^ 2 * (‖u‖ * ‖v‖) := by nlinarith
      by_cases hv0 : ‖v‖ = 0
      · rw [hv0]; exact mul_nonneg hc_nn (norm_nonneg u)
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        exact le_of_mul_le_mul_left (by linarith : (c * ‖v‖) * ‖v‖ ≤ (c * ‖v‖) * (c * ‖u‖))
          (mul_pos hc_pos hv_pos)
  calc ENNReal.ofReal ‖M.effect X‖
      ≤ ENNReal.ofReal (lam X).toReal := ENNReal.ofReal_le_ofReal hnorm_le
    _ = lam X := ENNReal.ofReal_toReal htop

omit [CompleteSpace H] in
/-- Cauchy-Schwarz inequality for a bounded positive Hermitian `ℚ[i]`-sesquilinear form on a
`ℚ[i]`-subspace `D ⊆ H`. -/
private lemma norm_sesq_le_of_ratComplex_pos {D : Set H}
    (hadd : ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D)
    (hsmul : ∀ (a b : ℚ), ∀ u ∈ D, ratComplex a b • u ∈ D)
    (f : H → H → ℂ)
    (hdiag : ∀ u ∈ D, (f u u).im = 0 ∧ 0 ≤ (f u u).re ∧ (f u u).re ≤ ‖u‖ ^ 2)
    (haddL : ∀ u ∈ D, ∀ w ∈ D, ∀ v ∈ D, f (u + w) v = f u v + f w v)
    (haddR : ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, f u (v + w) = f u v + f u w)
    (hsmulL : ∀ (a b : ℚ), ∀ u ∈ D, ∀ v ∈ D,
      f (ratComplex a b • u) v = star (ratComplex a b) * f u v)
    (hsmulR : ∀ (a b : ℚ), ∀ u ∈ D, ∀ v ∈ D,
      f u (ratComplex a b • v) = ratComplex a b * f u v)
    (hherm : ∀ u ∈ D, ∀ v ∈ D, f u v = star (f v u))
    {u v : H} (hu : u ∈ D) (hv : v ∈ D) :
    ‖f u v‖ ≤ ‖u‖ * ‖v‖ := by
  -- For all `z ∈ ℂ`, show `0 ≤ (f u u).re + 2 * (z * f u v).re + ‖z‖^2 * (f v v).re`.
  have hpoly_rat : ∀ p : ℚ × ℚ,
      0 ≤ (f u u).re + 2 * (ratComplex p.1 p.2 * f u v).re +
        ‖ratComplex p.1 p.2‖ ^ 2 * (f v v).re := by
    intro ⟨a, b⟩
    set z : ℂ := ratComplex a b
    have hzv : z • v ∈ D := hsmul a b v hv
    have huzv : u + z • v ∈ D := hadd u hu (z • v) hzv
    have hnn : 0 ≤ (f (u + z • v) (u + z • v)).re := (hdiag _ huzv).2.1
    have hexp : f (u + z • v) (u + z • v) =
        f u u + z * f u v + star z * f v u + (star z * z) * f v v := by
      rw [haddL u hu _ hzv _ huzv, haddR u hu u hu _ hzv, haddR _ hzv u hu _ hzv,
        hsmulR a b u hu v hv, hsmulL a b v hv u hu, hsmulL a b v hv _ hzv,
        hsmulR a b v hv v hv]
      ring
    rw [hexp] at hnn
    have hconj_eq : star z * f v u = star (z * f u v) := by
      rw [star_mul', hherm u hu v hv, star_star, mul_comm]
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hconj_eq, hzz] at hnn
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_ofReal_mul] at hnn
    linarith
  have hpoly_all : ∀ z : ℂ,
      0 ≤ (f u u).re + 2 * (z * f u v).re + ‖z‖ ^ 2 * (f v v).re := by
    intro z
    have hcont : Continuous (fun w : ℂ ↦
        (f u u).re + 2 * (w * f u v).re + ‖w‖ ^ 2 * (f v v).re) := by fun_prop
    have hclosed : IsClosed {w : ℂ |
        0 ≤ (f u u).re + 2 * (w * f u v).re + ‖w‖ ^ 2 * (f v v).re} :=
      isClosed_le continuous_const hcont
    have hsub : Set.range (fun p : ℚ × ℚ ↦ ratComplex p.1 p.2) ⊆
        {w : ℂ | 0 ≤ (f u u).re + 2 * (w * f u v).re + ‖w‖ ^ 2 * (f v v).re} := by
      rintro _ ⟨p, rfl⟩
      exact hpoly_rat p
    have hcl := dense_range_ratComplex.closure_eq
    have hz : z ∈ closure (Set.range fun p : ℚ × ℚ ↦ ratComplex p.1 p.2) := by rw [hcl]; trivial
    exact hclosed.closure_subset_iff.mpr hsub hz
  -- Now take `z = -(t : ℂ) * star (f u v)` for real `t`:
  -- `0 ≤ A - 2 t ‖f u v‖^2 + t^2 ‖f u v‖^2 B` for all `t : ℝ`.
  set A : ℝ := (f u u).re
  set B : ℝ := (f v v).re
  set r : ℝ := ‖f u v‖
  have hA_nn : 0 ≤ A := (hdiag u hu).2.1
  have hB_nn : 0 ≤ B := (hdiag v hv).2.1
  have hA_le : A ≤ ‖u‖ ^ 2 := (hdiag u hu).2.2
  have hB_le : B ≤ ‖v‖ ^ 2 := (hdiag v hv).2.2
  have hquad_real : ∀ t : ℝ, 0 ≤ A - 2 * t * r ^ 2 + t ^ 2 * r ^ 2 * B := by
    intro t
    have h := hpoly_all (-(t : ℂ) * star (f u v))
    have h1 : (-(t : ℂ) * star (f u v) * f u v).re = -(t * r ^ 2) := by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, neg_mul,
        ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    have h2 : ‖-(t : ℂ) * star (f u v)‖ ^ 2 = t ^ 2 * r ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs]
    rw [h1, h2] at h
    linarith
  have hcs_sq : r ^ 2 ≤ A * B := by
    by_cases hr0 : r = 0
    · rw [hr0, zero_pow two_ne_zero]; exact mul_nonneg hA_nn hB_nn
    · have hr_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      by_cases hB0 : B = 0
      · have hlin := hquad_real ((A + 1) / (2 * r ^ 2))
        rw [hB0, mul_zero, add_zero] at hlin
        have hcalc : 2 * ((A + 1) / (2 * r ^ 2)) * r ^ 2 = A + 1 := by field_simp [hr_pos.ne']
        linarith
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hmin := hquad_real (1 / B)
        have hcalc : A - 2 * (1 / B) * r ^ 2 + (1 / B) ^ 2 * r ^ 2 * B = A - r ^ 2 / B := by
          field_simp [hB_pos.ne']; ring
        rw [hcalc] at hmin
        have hdiv : r ^ 2 / B ≤ A := by linarith
        exact (div_le_iff₀ hB_pos).mp hdiv
  have hprod : r ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    calc r ^ 2 ≤ A * B := hcs_sq
      _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul hA_le hB_le hB_nn (sq_nonneg _)
      _ = (‖u‖ * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (f u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- **Appendix A — Robinson's Theorem 3.3.2 (sharp repaired form, `main.tex:340-353`)**:
Let `H` be a separable complex Hilbert space, `(Ω, Σ)` a measurable space, `λ` a `σ`-finite
measure, and `M : POVM H Ω`. Then `‖M(X)‖ ≤ λ(X)` for every measurable `X` if and only if there
exists a weakly `λ`-measurable positive-operator-valued map `Q : Ω → B(H)` with `0 ≤ Q(x) ≤ 1`
`λ`-a.e. (in fact everywhere) such that `M(X) = ∫_X Q(x) dλ(x)` weakly for all measurable `X`. -/
theorem robinson_povm_radonNikodym_iff [TopologicalSpace.SeparableSpace H] {lam : Measure Ω}
    [SigmaFinite lam] (M : POVM H Ω) :
    (∀ X : Set Ω, MeasurableSet X → ENNReal.ofReal ‖M.effect X‖ ≤ lam X) ↔
      ∃ Q : Ω → (H →L[ℂ] H),
        (∀ ψ φ : H, Measurable fun x ↦ ⟪ψ, Q x φ⟫_ℂ) ∧
        (∀ᵐ x ∂lam, (Q x).IsPositive ∧ Q x ≤ 1) ∧
        (∀ X : Set Ω, MeasurableSet X → ∀ ψ φ : H,
          IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam ∧
          ⟪ψ, M.effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂lam) := by
  constructor
  · intro hdom
    classical
    -- Step 1: Build a countable dense `ℚ[i]`-subspace `D ⊆ H`.
    obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense H
    let D : Set H := ratComplexSpan S
    have hD_count : D.Countable := countable_ratComplexSpan hS_count
    have hD_dense : Dense D := hS_dense.mono (subset_ratComplexSpan S)
    have : Countable D := hD_count.to_subtype
    -- Step 2: For every `u : H`, `M.outcomeMeasure u ≤ ‖u‖^2 • lam`, giving a bounded RN
    -- derivative.
    have hmeas_le : ∀ u : H, M.outcomeMeasure u ≤ ENNReal.ofReal (‖u‖ ^ 2) • lam := by
      intro u
      rw [Measure.le_iff]
      intro X hX
      rw [M.outcomeMeasure_apply u hX, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hre : (⟪u, M.effect X u⟫_ℂ).re ≤ ‖M.effect X‖ * ‖u‖ ^ 2 := by
        calc (⟪u, M.effect X u⟫_ℂ).re
            ≤ ‖⟪u, M.effect X u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖u‖ * ‖M.effect X u‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖M.effect X‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
          _ = ‖M.effect X‖ * ‖u‖ ^ 2 := by ring
      calc ENNReal.ofReal (⟪u, M.effect X u⟫_ℂ).re
          ≤ ENNReal.ofReal (‖M.effect X‖ * ‖u‖ ^ 2) := ENNReal.ofReal_le_ofReal hre
        _ = ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal ‖M.effect X‖ := by
            rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ ENNReal.ofReal (‖u‖ ^ 2) * lam X :=
            mul_le_mul_of_nonneg_left (hdom X hX) zero_le
    let d : H → Ω → ℝ := fun u x ↦ ((M.outcomeMeasure u).rnDeriv lam x).toReal
    have hd_meas : ∀ u : H, Measurable (d u) :=
      fun u ↦ ((M.outcomeMeasure u).measurable_rnDeriv lam).ennreal_toReal
    have hd_le_ae : ∀ u : H, ∀ᵐ x ∂lam, 0 ≤ d u x ∧ d u x ≤ ‖u‖ ^ 2 := by
      intro u
      have hrn : ∀ᵐ x ∂lam, (M.outcomeMeasure u).rnDeriv lam x ≤ ENNReal.ofReal (‖u‖ ^ 2) :=
        rnDeriv_le_of_le_smul (hmeas_le u)
      filter_upwards [hrn] with x hx
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      calc ((M.outcomeMeasure u).rnDeriv lam x).toReal
          ≤ (ENNReal.ofReal (‖u‖ ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
        _ = ‖u‖ ^ 2 := ENNReal.toReal_ofReal (sq_nonneg _)
    have hd_int : ∀ (u : H) {X : Set Ω}, MeasurableSet X →
        IntegrableOn (d u) X lam ∧ ∫ x in X, d u x ∂lam = (⟪u, M.effect X u⟫_ℂ).re := by
      intro u X hX
      have habs : M.outcomeMeasure u ≪ lam := Measure.absolutelyContinuous_of_le_smul (hmeas_le u)
      have hint_full : Integrable (d u) lam := Measure.integrable_toReal_rnDeriv
      refine ⟨hint_full.integrableOn, ?_⟩
      have hlint : ∫⁻ x in X, (M.outcomeMeasure u).rnDeriv lam x ∂lam =
          ENNReal.ofReal (⟪u, M.effect X u⟫_ℂ).re := by
        rw [← withDensity_apply _ hX, Measure.withDensity_rnDeriv_eq _ _ habs,
          M.outcomeMeasure_apply u hX]
      have hfin_ae : ∀ᵐ x ∂(lam.restrict X), (M.outcomeMeasure u).rnDeriv lam x ≠ ∞ :=
        ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _ |>.mono fun _ hx ↦ hx.ne)
      have hofReal : ENNReal.ofReal (∫ x in X, d u x ∂lam) =
          ENNReal.ofReal (⟪u, M.effect X u⟫_ℂ).re := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        rw [← hlint]
        refine lintegral_congr_ae (hfin_ae.mono fun x hx ↦ ENNReal.ofReal_toReal hx)
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) (M.inner_effect_nonneg hX u)).mp hofReal
    -- Step 3: Define the polarized form `b x u v` and verify its integral equals `⟪u, M(X) v⟫_ℂ`.
    let b : Ω → H → H → ℂ := fun x u v ↦
      ((d (u + v) x : ℂ) - (d (u - v) x : ℂ) -
        Complex.I * (d (u + Complex.I • v) x : ℂ) +
        Complex.I * (d (u - Complex.I • v) x : ℂ)) / 4
    have hb_meas : ∀ u v : H, Measurable (fun x ↦ b x u v) := fun u v ↦ by
      unfold b
      have h1 : Measurable fun x ↦ (d (u + v) x : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (hd_meas _)
      have h2 : Measurable fun x ↦ (d (u - v) x : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (hd_meas _)
      have h3 : Measurable fun x ↦ (d (u + Complex.I • v) x : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (hd_meas _)
      have h4 : Measurable fun x ↦ (d (u - Complex.I • v) x : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (hd_meas _)
      fun_prop
    have hb_int : ∀ (u v : H) {X : Set Ω}, MeasurableSet X →
        IntegrableOn (fun x ↦ b x u v) X lam ∧
        ∫ x in X, b x u v ∂lam = ⟪u, M.effect X v⟫_ℂ := by
      intro u v X hX
      have h1 := hd_int (u + v) hX
      have h2 := hd_int (u - v) hX
      have h3 := hd_int (u + Complex.I • v) hX
      have h4 := hd_int (u - Complex.I • v) hX
      have hi1 : IntegrableOn (fun x ↦ (d (u + v) x : ℂ)) X lam :=
        Complex.ofRealCLM.integrable_comp h1.1
      have hi2 : IntegrableOn (fun x ↦ (d (u - v) x : ℂ)) X lam :=
        Complex.ofRealCLM.integrable_comp h2.1
      have hi3 : IntegrableOn (fun x ↦ (d (u + Complex.I • v) x : ℂ)) X lam :=
        Complex.ofRealCLM.integrable_comp h3.1
      have hi4 : IntegrableOn (fun x ↦ (d (u - Complex.I • v) x : ℂ)) X lam :=
        Complex.ofRealCLM.integrable_comp h4.1
      have hint : IntegrableOn (fun x ↦ b x u v) X lam := by
        unfold b
        exact (((hi1.sub hi2).sub (hi3.const_mul Complex.I)).add
          (hi4.const_mul Complex.I)).div_const 4
      refine ⟨hint, ?_⟩
      have heq1 : ∫ x in X, (d (u + v) x : ℂ) ∂lam = ⟪u + v, M.effect X (u + v)⟫_ℂ := by
        simpa only [Complex.ofRealCLM_apply, h1.2, M.ofReal_re_inner_effect hX] using
          Complex.ofRealCLM.integral_comp_comm h1.1
      have heq2 : ∫ x in X, (d (u - v) x : ℂ) ∂lam = ⟪u - v, M.effect X (u - v)⟫_ℂ := by
        simpa only [Complex.ofRealCLM_apply, h2.2, M.ofReal_re_inner_effect hX] using
          Complex.ofRealCLM.integral_comp_comm h2.1
      have heq3 : ∫ x in X, (d (u + Complex.I • v) x : ℂ) ∂lam =
          ⟪u + Complex.I • v, M.effect X (u + Complex.I • v)⟫_ℂ := by
        simpa only [Complex.ofRealCLM_apply, h3.2, M.ofReal_re_inner_effect hX] using
          Complex.ofRealCLM.integral_comp_comm h3.1
      have heq4 : ∫ x in X, (d (u - Complex.I • v) x : ℂ) ∂lam =
          ⟪u - Complex.I • v, M.effect X (u - Complex.I • v)⟫_ℂ := by
        simpa only [Complex.ofRealCLM_apply, h4.2, M.ofReal_re_inner_effect hX] using
          Complex.ofRealCLM.integral_comp_comm h4.1
      have hi12 : IntegrableOn (fun x ↦ (d (u + v) x : ℂ) - (d (u - v) x : ℂ)) X lam :=
        hi1.sub hi2
      have hi123 : IntegrableOn (fun x ↦ (d (u + v) x : ℂ) - (d (u - v) x : ℂ) -
          Complex.I * (d (u + Complex.I • v) x : ℂ)) X lam :=
        hi12.sub (hi3.const_mul Complex.I)
      have hcalc : ∫ x in X, b x u v ∂lam =
          (⟪u + v, M.effect X (u + v)⟫_ℂ - ⟪u - v, M.effect X (u - v)⟫_ℂ -
            Complex.I * ⟪u + Complex.I • v, M.effect X (u + Complex.I • v)⟫_ℂ +
            Complex.I * ⟪u - Complex.I • v, M.effect X (u - Complex.I • v)⟫_ℂ) / 4 := by
        unfold b
        rw [integral_div, integral_add hi123 (hi4.const_mul Complex.I),
          integral_sub hi12 (hi3.const_mul Complex.I),
          integral_sub hi1 hi2, integral_const_mul, integral_const_mul, heq1, heq2, heq3, heq4]
      rw [hcalc]
      -- Use polarization `inner_map_polarization'` + symmetry of `M.effect X`!
      have hsym := (M.effect_isPositive X hX).inner_left_eq_inner_right
      have hpol := inner_map_polarization' (M.effect X).toLinearMap u v
      simp only [ContinuousLinearMap.coe_coe] at hpol
      rw [← hsym u v, hpol]
      simp_rw [hsym]
    -- Helper: two integrable functions with identical set integrals on all measurable sets are
    -- equal a.e.
    have hae_of_int : ∀ {f g : Ω → ℂ}, Integrable f lam → Integrable g lam →
        (∀ X, MeasurableSet X → ∫ x in X, f x ∂lam = ∫ x in X, g x ∂lam) →
        f =ᵐ[lam] g := by
      intro f g hf hg hset
      exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ ↦ hf.integrableOn) (fun s _ _ ↦ hg.integrableOn)
        (fun s hs _ ↦ hset s hs)
    -- Step 4: Collect all countable a.e. algebraic identities on `D`.
    have h_diag : ∀ u : D, ∀ᵐ x ∂lam,
        b x u.1 u.1 = (d u.1 x : ℂ) ∧ 0 ≤ d u.1 x ∧ d u.1 x ≤ ‖u.1‖ ^ 2 := by
      intro u
      have h1 : (fun x ↦ b x u.1 u.1) =ᵐ[lam] (fun x ↦ (d u.1 x : ℂ)) :=
        hae_of_int (integrableOn_univ.mp (hb_int u.1 u.1 MeasurableSet.univ).1)
          (Complex.ofRealCLM.integrable_comp
            (integrableOn_univ.mp (hd_int u.1 MeasurableSet.univ).1))
          (fun X hX ↦ by
            rw [(hb_int u.1 u.1 hX).2]
            have hof := Complex.ofRealCLM.integral_comp_comm (hd_int u.1 hX).1
            simpa [(hd_int u.1 hX).2, M.ofReal_re_inner_effect hX] using hof.symm)
      filter_upwards [h1, hd_le_ae u.1] with x hx1 hx2
      exact ⟨hx1, hx2.1, hx2.2⟩
    have h_addL : ∀ u w v : D, ∀ᵐ x ∂lam, b x (u.1 + w.1) v.1 = b x u.1 v.1 + b x w.1 v.1 := by
      intro u w v
      refine hae_of_int (integrableOn_univ.mp (hb_int (u.1 + w.1) v.1 MeasurableSet.univ).1)
        ((integrableOn_univ.mp (hb_int u.1 v.1 MeasurableSet.univ).1).add
          (integrableOn_univ.mp (hb_int w.1 v.1 MeasurableSet.univ).1))
        fun X hX ↦ ?_
      rw [(hb_int (u.1 + w.1) v.1 hX).2,
        integral_add (hb_int u.1 v.1 hX).1 (hb_int w.1 v.1 hX).1,
        (hb_int u.1 v.1 hX).2, (hb_int w.1 v.1 hX).2, inner_add_left]
    have h_addR : ∀ u v w : D, ∀ᵐ x ∂lam, b x u.1 (v.1 + w.1) = b x u.1 v.1 + b x u.1 w.1 := by
      intro u v w
      refine hae_of_int (integrableOn_univ.mp (hb_int u.1 (v.1 + w.1) MeasurableSet.univ).1)
        ((integrableOn_univ.mp (hb_int u.1 v.1 MeasurableSet.univ).1).add
          (integrableOn_univ.mp (hb_int u.1 w.1 MeasurableSet.univ).1))
        fun X hX ↦ ?_
      rw [(hb_int u.1 (v.1 + w.1) hX).2,
        integral_add (hb_int u.1 v.1 hX).1 (hb_int u.1 w.1 hX).1,
        (hb_int u.1 v.1 hX).2, (hb_int u.1 w.1 hX).2, map_add, inner_add_right]
    have h_smulL : ∀ (p : ℚ × ℚ) (u v : D), ∀ᵐ x ∂lam,
        b x (ratComplex p.1 p.2 • u.1) v.1 = star (ratComplex p.1 p.2) * b x u.1 v.1 := by
      intro p u v
      refine hae_of_int
        (integrableOn_univ.mp (hb_int (ratComplex p.1 p.2 • u.1) v.1 MeasurableSet.univ).1)
        ((integrableOn_univ.mp (hb_int u.1 v.1 MeasurableSet.univ).1).const_mul _)
        fun X hX ↦ ?_
      rw [(hb_int _ _ hX).2, integral_const_mul, (hb_int u.1 v.1 hX).2, inner_smul_left,
        Complex.star_def]
    have h_smulR : ∀ (p : ℚ × ℚ) (u v : D), ∀ᵐ x ∂lam,
        b x u.1 (ratComplex p.1 p.2 • v.1) = ratComplex p.1 p.2 * b x u.1 v.1 := by
      intro p u v
      refine hae_of_int
        (integrableOn_univ.mp (hb_int u.1 (ratComplex p.1 p.2 • v.1) MeasurableSet.univ).1)
        ((integrableOn_univ.mp (hb_int u.1 v.1 MeasurableSet.univ).1).const_mul _)
        fun X hX ↦ ?_
      rw [(hb_int _ _ hX).2, integral_const_mul, (hb_int u.1 v.1 hX).2, map_smul, inner_smul_right]
    have h_herm : ∀ u v : D, ∀ᵐ x ∂lam, b x u.1 v.1 = star (b x v.1 u.1) := by
      intro u v
      refine hae_of_int (integrableOn_univ.mp (hb_int u.1 v.1 MeasurableSet.univ).1)
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (integrableOn_univ.mp (hb_int v.1 u.1 MeasurableSet.univ).1))
        fun X hX ↦ ?_
      rw [(hb_int u.1 v.1 hX).2]
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hb_int v.1 u.1 hX).1
      have hsym := (M.effect_isPositive X hX).inner_left_eq_inner_right u.1 v.1
      simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
        (hb_int v.1 u.1 hX).2, hsym, inner_conj_symm] using hconj.symm
    -- Combine all 6 countable a.e. statements into one single full-measure set `Ω'`.
    have hall_ae : ∀ᵐ x ∂lam,
        (∀ u : D, b x u.1 u.1 = (d u.1 x : ℂ) ∧ 0 ≤ d u.1 x ∧ d u.1 x ≤ ‖u.1‖ ^ 2) ∧
        (∀ u w v : D, b x (u.1 + w.1) v.1 = b x u.1 v.1 + b x w.1 v.1) ∧
        (∀ u v w : D, b x u.1 (v.1 + w.1) = b x u.1 v.1 + b x u.1 w.1) ∧
        (∀ (p : ℚ × ℚ) (u v : D),
          b x (ratComplex p.1 p.2 • u.1) v.1 = star (ratComplex p.1 p.2) * b x u.1 v.1) ∧
        (∀ (p : ℚ × ℚ) (u v : D),
          b x u.1 (ratComplex p.1 p.2 • v.1) = ratComplex p.1 p.2 * b x u.1 v.1) ∧
        (∀ u v : D, b x u.1 v.1 = star (b x v.1 u.1)) := by
      refine (ae_all_iff.mpr h_diag).and <|
        (ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun w ↦ ae_all_iff.mpr fun v ↦ h_addL u w v).and <|
        (ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun w ↦ h_addR u v w).and <|
        (ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ h_smulL p u v).and <|
        (ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ h_smulR p u v).and
        (ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ h_herm u v)
    -- Shrink to a measurable full-measure set `G ⊆ {x | Good x}`.
    let Good : Ω → Prop := fun x ↦
      (∀ u : D, b x u.1 u.1 = (d u.1 x : ℂ) ∧ 0 ≤ d u.1 x ∧ d u.1 x ≤ ‖u.1‖ ^ 2) ∧
      (∀ u w v : D, b x (u.1 + w.1) v.1 = b x u.1 v.1 + b x w.1 v.1) ∧
      (∀ u v w : D, b x u.1 (v.1 + w.1) = b x u.1 v.1 + b x u.1 w.1) ∧
      (∀ (p : ℚ × ℚ) (u v : D),
        b x (ratComplex p.1 p.2 • u.1) v.1 = star (ratComplex p.1 p.2) * b x u.1 v.1) ∧
      (∀ (p : ℚ × ℚ) (u v : D),
        b x u.1 (ratComplex p.1 p.2 • v.1) = ratComplex p.1 p.2 * b x u.1 v.1) ∧
      (∀ u v : D, b x u.1 v.1 = star (b x v.1 u.1))
    have hGood_ae : ∀ᵐ x ∂lam, Good x := hall_ae
    let G : Set Ω := (toMeasurable lam {x | ¬ Good x})ᶜ
    have hG_meas : MeasurableSet G := (measurableSet_toMeasurable lam _).compl
    have hG_sub : ∀ x ∈ G, Good x := by
      intro x hx
      by_contra hnot
      exact hx (subset_toMeasurable lam {x | ¬ Good x} hnot)
    have hG_ae : ∀ᵐ x ∂lam, x ∈ G := by
      rw [ae_iff]
      simp only [G, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable]
      exact ae_iff.mp hGood_ae
    -- Step 5: For every `x ∈ G`, extend `b x` from dense `D` to a bounded positive operator `Q x`.
    have hGood_cs : ∀ {x : Ω}, Good x → ∀ {u v : H}, u ∈ D → v ∈ D → ‖b x u v‖ ≤ ‖u‖ * ‖v‖ := by
      intro x hx u v hu hv
      refine norm_sesq_le_of_ratComplex_pos
        (fun _ ha _ hb ↦ add_mem_ratComplexSpan ha hb)
        (fun a c _ ha ↦ smul_mem_ratComplexSpan a c ha)
        (b x)
        (fun w hw ↦ by
          obtain ⟨h1, h2, h3⟩ := hx.1 ⟨w, hw⟩
          rw [h1]
          exact ⟨Complex.ofReal_im _, by simpa using h2, by simpa using h3⟩)
        (fun u₁ hu₁ w₁ hw₁ v₁ hv₁ ↦ hx.2.1 ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩ ⟨v₁, hv₁⟩)
        (fun u₁ hu₁ v₁ hv₁ w₁ hw₁ ↦ hx.2.2.1 ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ ⟨w₁, hw₁⟩)
        (fun a c u₁ hu₁ v₁ hv₁ ↦ hx.2.2.2.1 (a, c) ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩)
        (fun a c u₁ hu₁ v₁ hv₁ ↦ hx.2.2.2.2.1 (a, c) ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩)
        (fun u₁ hu₁ v₁ hv₁ ↦ hx.2.2.2.2.2 ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩)
        hu hv
    -- Choose a canonical approximating sequence `approx ψ : ℕ → H` in `D` for each `ψ : H`.
    have hex_seq : ∀ ψ : H, ∃ s : ℕ → H, (∀ n, s n ∈ D) ∧ Tendsto s atTop (𝓝 ψ) := by
      intro ψ
      have hmem : ψ ∈ closure D := by rw [hD_dense.closure_eq]; trivial
      exact mem_closure_iff_seq_limit.mp hmem
    let approx : H → ℕ → H := fun ψ ↦ Classical.choose (hex_seq ψ)
    have happrox_mem : ∀ ψ n, approx ψ n ∈ D := fun ψ ↦ (Classical.choose_spec (hex_seq ψ)).1
    have happrox_lim : ∀ ψ, Tendsto (approx ψ) atTop (𝓝 ψ) :=
      fun ψ ↦ (Classical.choose_spec (hex_seq ψ)).2
    -- For `x ∈ G`, show `fun n ↦ b x (u n) (v n)` is Cauchy whenever `u n → ψ`, `v n → φ` in `D`,
    -- and depends only on `(ψ, φ)`!
    have hGood_sub : ∀ {x : Ω}, Good x → ∀ {u₁ u₂ v₁ v₂ : H},
        u₁ ∈ D → u₂ ∈ D → v₁ ∈ D → v₂ ∈ D →
        ‖b x u₁ v₁ - b x u₂ v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
      intro x hx u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
      have h1 : b x u₁ v₁ - b x u₂ v₁ = b x (u₁ - u₂) v₁ := by
        have hadd := hx.2.1 ⟨u₁ - u₂, sub_mem_ratComplexSpan hu₁ hu₂⟩ ⟨u₂, hu₂⟩ ⟨v₁, hv₁⟩
        rw [sub_add_cancel] at hadd
        rw [hadd, add_sub_cancel_right]
      have h2 : b x u₂ v₁ - b x u₂ v₂ = b x u₂ (v₁ - v₂) := by
        have hadd := hx.2.2.1 ⟨u₂, hu₂⟩ ⟨v₁ - v₂, sub_mem_ratComplexSpan hv₁ hv₂⟩ ⟨v₂, hv₂⟩
        rw [sub_add_cancel] at hadd
        rw [hadd, add_sub_cancel_right]
      calc ‖b x u₁ v₁ - b x u₂ v₂‖
          = ‖(b x u₁ v₁ - b x u₂ v₁) + (b x u₂ v₁ - b x u₂ v₂)‖ := by ring_nf
        _ ≤ ‖b x u₁ v₁ - b x u₂ v₁‖ + ‖b x u₂ v₁ - b x u₂ v₂‖ := norm_add_le _ _
        _ = ‖b x (u₁ - u₂) v₁‖ + ‖b x u₂ (v₁ - v₂)‖ := by rw [h1, h2]
        _ ≤ ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ :=
            add_le_add (hGood_cs hx (sub_mem_ratComplexSpan hu₁ hu₂) hv₁)
              (hGood_cs hx hu₂ (sub_mem_ratComplexSpan hv₁ hv₂))
    -- Define the extended sesquilinear form `B x ψ φ := lim_n b x (approx ψ n) (approx φ n)` on
    -- `G`.
    let B : Ω → H → H → ℂ := fun x ψ φ ↦
      if x ∈ G then limUnder atTop (fun n ↦ b x (approx ψ n) (approx φ n)) else 0
    -- Prove convergence for ANY approximating sequences in `D` to `B x ψ φ`!
    have hB_tendsto : ∀ {x : Ω}, x ∈ G → ∀ {ψ φ : H} {u v : ℕ → H},
        (∀ n, u n ∈ D) → Tendsto u atTop (𝓝 ψ) →
        (∀ n, v n ∈ D) → Tendsto v atTop (𝓝 φ) →
        Tendsto (fun n ↦ b x (u n) (v n)) atTop (𝓝 (B x ψ φ)) := by
      intro x hxG ψ φ u v hu_mem hu_lim hv_mem hv_lim
      have hx := hG_sub x hxG
      -- First show any sequence `(b x (u n) (v n))` is Cauchy.
      have hcauchy : ∀ {u' v' : ℕ → H} {ψ' φ' : H},
          (∀ n, u' n ∈ D) → Tendsto u' atTop (𝓝 ψ') →
          (∀ n, v' n ∈ D) → Tendsto v' atTop (𝓝 φ') →
          CauchySeq (fun n ↦ b x (u' n) (v' n)) := by
        intro u' v' ψ' φ' hu'm hu'l hv'm hv'l
        obtain ⟨Cu, hCu⟩ := hu'l.norm.isBoundedUnder_le
        obtain ⟨Cv, hCv⟩ := hv'l.norm.isBoundedUnder_le
        set C : ℝ := max 1 (max Cu Cv)
        have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hcu := Metric.cauchySeq_iff.mp hu'l.cauchySeq (ε / (2 * C)) (by positivity)
        have hcv := Metric.cauchySeq_iff.mp hv'l.cauchySeq (ε / (2 * C)) (by positivity)
        obtain ⟨Nu, hNu⟩ := hcu
        obtain ⟨Nv, hNv⟩ := hcv
        rw [Filter.eventually_map] at hCu hCv
        rw [Filter.eventually_atTop] at hCu hCv
        obtain ⟨N1, hN1⟩ := hCu
        obtain ⟨N2, hN2⟩ := hCv
        refine ⟨max (max Nu Nv) (max N1 N2), fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have hm1 : N1 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
        have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
        have hm2 : N2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
        have hmu : Nu ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
        have hnu : Nu ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
        have hmv : Nv ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
        have hnv : Nv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
        have h1 := hGood_sub hx (hu'm m) (hu'm n) (hv'm m) (hv'm n)
        have hdu : ‖u' m - u' n‖ < ε / (2 * C) := by
          simpa [dist_eq_norm] using hNu m hmu n hnu
        have hdv : ‖v' m - v' n‖ < ε / (2 * C) := by
          simpa [dist_eq_norm] using hNv m hmv n hnv
        have hvm : ‖v' m‖ ≤ C :=
          le_trans (hN2 m hm2) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hun : ‖u' n‖ ≤ C :=
          le_trans (hN1 n hn1) (le_trans (le_max_left _ _) (le_max_right _ _))
        calc ‖b x (u' m) (v' m) - b x (u' n) (v' n)‖
            ≤ ‖u' m - u' n‖ * ‖v' m‖ + ‖u' n‖ * ‖v' m - v' n‖ := h1
          _ ≤ ‖u' m - u' n‖ * C + C * ‖v' m - v' n‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hvm (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hun (norm_nonneg _))
          _ < (ε / (2 * C)) * C + C * (ε / (2 * C)) :=
              add_lt_add (mul_lt_mul_of_pos_right hdu hC_pos) (mul_lt_mul_of_pos_left hdv hC_pos)
          _ = ε := by field_simp [hC_pos.ne']; ring
      have hconv0 : ∃ L, Tendsto (fun n ↦ b x (approx ψ n) (approx φ n)) atTop (𝓝 L) :=
        cauchySeq_tendsto_of_complete
          (hcauchy (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ) (happrox_lim φ))
      have hlim0 : Tendsto (fun n ↦ b x (approx ψ n) (approx φ n)) atTop (𝓝 (B x ψ φ)) := by
        simp only [B, hxG, ↓reduceIte]
        exact hconv0.choose_spec.limUnder_eq ▸ hconv0.choose_spec
      -- Show `b x (u n) (v n) - b x (approx ψ n) (approx φ n) → 0`!
      have hdiff0 : Tendsto (fun n ↦ b x (u n) (v n) -
        b x (approx ψ n) (approx φ n)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ hGood_sub hx (hu_mem n) (happrox_mem ψ n) (hv_mem n) (happrox_mem φ n)) ?_
        have h1 : Tendsto (fun n ↦ ‖u n - approx ψ n‖) atTop (𝓝 0) := by
          have := (hu_lim.sub (happrox_lim ψ)).norm
          simpa using this
        have h2 : Tendsto (fun n ↦ ‖v n - approx φ n‖) atTop (𝓝 0) := by
          have := (hv_lim.sub (happrox_lim φ)).norm
          simpa using this
        have h3 := (h1.mul hv_lim.norm).add ((happrox_lim ψ).norm.mul h2)
        simpa using h3
      have hadd := hdiff0.add hlim0
      simpa using hadd
    -- Properties of `B x` for `x ∈ G`:
    have hB_on_D : ∀ {x : Ω}, x ∈ G → ∀ {u v : H}, u ∈ D → v ∈ D → B x u v = b x u v := by
      intro x hxG u v hu hv
      have h := hB_tendsto hxG (fun _ ↦ hu) tendsto_const_nhds (fun _ ↦ hv) tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds h |>.symm
    have hB_norm : ∀ {x : Ω}, x ∈ G → ∀ ψ φ : H, ‖B x ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := by
      intro x hxG ψ φ
      have ht := (hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ)
        (happrox_lim φ)).norm
      have hr := (happrox_lim ψ).norm.mul (happrox_lim φ).norm
      exact le_of_tendsto_of_tendsto ht hr (Eventually.of_forall fun n ↦
        hGood_cs (hG_sub x hxG) (happrox_mem ψ n) (happrox_mem φ n))
    have hB_addR : ∀ {x : Ω}, x ∈ G → ∀ ψ φ₁ φ₂ : H, B x ψ (φ₁ + φ₂) = B x ψ φ₁ + B x ψ φ₂ := by
      intro x hxG ψ φ₁ φ₂
      have hx := hG_sub x hxG
      have hL := hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ)
        (fun n ↦ add_mem_ratComplexSpan (happrox_mem φ₁ n) (happrox_mem φ₂ n))
        ((happrox_lim φ₁).add (happrox_lim φ₂))
      have hR := (hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ₁)
        (happrox_lim φ₁)).add
        (hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ₂) (happrox_lim φ₂))
      have heq : (fun n ↦ b x (approx ψ n) (approx φ₁ n + approx φ₂ n)) =
          fun n ↦ b x (approx ψ n) (approx φ₁ n) + b x (approx ψ n) (approx φ₂ n) := by
        ext n
        exact hx.2.2.1 ⟨approx ψ n, happrox_mem ψ n⟩ ⟨approx φ₁ n, happrox_mem φ₁ n⟩
          ⟨approx φ₂ n, happrox_mem φ₂ n⟩
      rw [heq] at hL
      exact tendsto_nhds_unique hL hR
    have hB_smulR : ∀ {x : Ω}, x ∈ G → ∀ (c : ℂ) (ψ φ : H), B x ψ (c • φ) = c * B x ψ φ := by
      intro x hxG c ψ φ
      have hx := hG_sub x hxG
      have hq : ∃ q : ℕ → ℚ × ℚ, Tendsto (fun n ↦ ratComplex (q n).1 (q n).2) atTop (𝓝 c) := by
        have hc : c ∈ closure (Set.range fun p : ℚ × ℚ ↦ ratComplex p.1 p.2) := by
          rw [dense_range_ratComplex.closure_eq]; trivial
        obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hc
        exact ⟨fun n ↦ Classical.choose (hs_mem n), by
          simpa [fun n ↦ Classical.choose_spec (hs_mem n)] using hs_lim⟩
      obtain ⟨q, hq_lim⟩ := hq
      have hL := hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ)
        (fun n ↦ smul_mem_ratComplexSpan (q n).1 (q n).2 (happrox_mem φ n))
        (hq_lim.smul (happrox_lim φ))
      have hR := hq_lim.mul (hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ)
        (happrox_mem φ) (happrox_lim φ))
      have heq : (fun n ↦ b x (approx ψ n) (ratComplex (q n).1 (q n).2 • approx φ n)) =
          fun n ↦ ratComplex (q n).1 (q n).2 * b x (approx ψ n) (approx φ n) := by
        ext n
        exact hx.2.2.2.2.1 (q n) ⟨approx ψ n, happrox_mem ψ n⟩ ⟨approx φ n, happrox_mem φ n⟩
      rw [heq] at hL
      exact tendsto_nhds_unique hL hR
    have hB_herm : ∀ {x : Ω}, x ∈ G → ∀ ψ φ : H, B x ψ φ = star (B x φ ψ) := by
      intro x hxG ψ φ
      have hx := hG_sub x hxG
      have hL := hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ) (happrox_lim φ)
      have hR := (hB_tendsto hxG (happrox_mem φ) (happrox_lim φ) (happrox_mem ψ)
        (happrox_lim ψ)).star
      have heq : (fun n ↦ b x (approx ψ n) (approx φ n)) =
          fun n ↦ star (b x (approx φ n) (approx ψ n)) := by
        ext n
        exact hx.2.2.2.2.2 ⟨approx ψ n, happrox_mem ψ n⟩ ⟨approx φ n, happrox_mem φ n⟩
      rw [heq] at hL
      exact tendsto_nhds_unique hL hR
    have hB_diag : ∀ {x : Ω}, x ∈ G → ∀ ψ : H, 0 ≤ (B x ψ ψ).re ∧ (B x ψ ψ).re ≤ ‖ψ‖ ^ 2 := by
      intro x hxG ψ
      have hx := hG_sub x hxG
      have ht := (hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem ψ) (happrox_lim ψ))
      have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
      have h1 : 0 ≤ (B x ψ ψ).re :=
        ge_of_tendsto hre (Eventually.of_forall fun n ↦ by
          obtain ⟨hd1, hd2, _⟩ := hx.1 ⟨approx ψ n, happrox_mem ψ n⟩
          simpa [Function.comp_apply, hd1] using hd2)
      have h2 : (B x ψ ψ).re ≤ ‖ψ‖ ^ 2 :=
        le_of_tendsto_of_tendsto hre ((happrox_lim ψ).norm.pow 2) (Eventually.of_forall fun n ↦ by
          obtain ⟨hd1, _, hd3⟩ := hx.1 ⟨approx ψ n, happrox_mem ψ n⟩
          simpa [Function.comp_apply, hd1] using hd3)
      exact ⟨h1, h2⟩
    -- Step 6: Build `Q x : H →L[ℂ] H` via Riesz representation `InnerProductSpace.toDual ℂ H`.
    let Q : Ω → (H →L[ℂ] H) := fun x ↦
      if hxG : x ∈ G then
        LinearMap.mkContinuous
          { toFun := fun φ ↦
              (InnerProductSpace.toDual ℂ H).symm
                (LinearMap.mkContinuous
                  { toFun := fun ψ ↦ B x φ ψ
                    map_add' := fun ψ₁ ψ₂ ↦ hB_addR hxG φ ψ₁ ψ₂
                    map_smul' := fun c ψ ↦ by simpa using hB_smulR hxG c φ ψ }
                  ‖φ‖ fun ψ ↦ by simpa using hB_norm hxG φ ψ)
            map_add' := fun φ₁ φ₂ ↦ by
              apply (InnerProductSpace.toDual ℂ H).injective
              ext ψ
              simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply,
                LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
              rw [hB_herm hxG (φ₁ + φ₂) ψ, hB_addR hxG ψ φ₁ φ₂, star_add,
                ← hB_herm hxG φ₁ ψ, ← hB_herm hxG φ₂ ψ]
            map_smul' := fun c φ ↦ by
              apply (InnerProductSpace.toDual ℂ H).injective
              ext ψ
              simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.mkContinuous_apply,
                LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              rw [hB_herm hxG (c • φ) ψ, hB_smulR hxG c ψ φ, star_mul', ← hB_herm hxG φ ψ]
              change star c * B x φ ψ = ⟪c • (InnerProductSpace.toDual ℂ H).symm _, ψ⟫_ℂ
              rw [inner_smul_left, ← Complex.star_def]
              congr 1
              change B x φ ψ =
                InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm _) ψ
              rw [LinearIsometryEquiv.apply_symm_apply]
              rfl }
          1 fun φ ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
            exact LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _
      else 0
    have hQ_inner : ∀ {x : Ω}, x ∈ G → ∀ ψ φ : H, ⟪ψ, Q x φ⟫_ℂ = B x ψ φ := by
      intro x hxG ψ φ
      have h1 : ⟪Q x φ, ψ⟫_ℂ = B x φ ψ := by
        simp only [Q, hxG, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        change InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm _) ψ = _
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      rw [← inner_conj_symm, h1, ← Complex.star_def, ← hB_herm hxG ψ φ]
    refine ⟨Q, ?_, ?_, ?_⟩
    · -- Weak measurability: `⟪ψ, Q x φ⟫_ℂ = lim_n G.indicator (b · (approx ψ n) (approx φ n)) x`.
      intro ψ φ
      refine measurable_of_tendsto_metrizable
        (f := fun n x ↦ G.indicator (fun y ↦ b y (approx ψ n) (approx φ n)) x)
        (fun n ↦ (hb_meas (approx ψ n) (approx φ n)).indicator hG_meas) ?_
      rw [tendsto_pi_nhds]
      intro x
      by_cases hxG : x ∈ G
      · simp only [Set.indicator_of_mem hxG, hQ_inner hxG ψ φ]
        exact hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ) (happrox_lim φ)
      · simp only [Set.indicator_of_notMem hxG, Q, hxG, ↓reduceDIte, zero_apply, inner_zero_right]
        exact tendsto_const_nhds
    · -- Positivity and `Q x ≤ 1` for `λ`-a.e. `x` (in fact all `x ∈ G`).
      filter_upwards [hG_ae] with x hxG
      have hQ_sym : (Q x).IsSymmetric := by
        intro ψ φ
        change ⟪Q x ψ, φ⟫_ℂ = ⟪ψ, Q x φ⟫_ℂ
        rw [← inner_conj_symm, hQ_inner hxG φ ψ, hQ_inner hxG ψ φ, ← Complex.star_def,
          ← hB_herm hxG ψ φ]
      have hQ_pos : (Q x).IsPositive := by
        refine ⟨hQ_sym, fun ψ ↦ ?_⟩
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        have hsymψ : ⟪Q x ψ, ψ⟫_ℂ = ⟪ψ, Q x ψ⟫_ℂ := hQ_sym ψ ψ
        rw [hsymψ, hQ_inner hxG ψ ψ]
        exact (hB_diag hxG ψ).1
      have hQ_le1 : Q x ≤ 1 := by
        rw [ContinuousLinearMap.le_def]
        refine ⟨ContinuousLinearMap.isPositive_one.isSymmetric.sub hQ_sym, fun ψ ↦ ?_⟩
        rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
          inner_sub_left, RCLike.re_to_complex, Complex.sub_re]
        have hψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
        have hsymψ : ⟪Q x ψ, ψ⟫_ℂ = ⟪ψ, Q x ψ⟫_ℂ := hQ_sym ψ ψ
        rw [hψ, hsymψ, hQ_inner hxG ψ ψ]
        linarith [(hB_diag hxG ψ).2]
      exact ⟨hQ_pos, hQ_le1⟩
    · -- Integral representation `∫_X ⟪ψ, Q x φ⟫_ℂ dλ = ⟪ψ, M(X) φ⟫_ℂ` for all measurable `X`.
      -- First prove it on finite-measure sets via Dominated Convergence!
      have hint_fin : ∀ (X : Set Ω), MeasurableSet X → lam X < ∞ → ∀ ψ φ : H,
          IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam ∧
          ⟪ψ, M.effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂lam := by
        intro X hX hXfin ψ φ
        have hQ_meas : ∀ ψ' φ' : H, Measurable fun x ↦ ⟪ψ', Q x φ'⟫_ℂ := by
          intro ψ' φ'
          refine measurable_of_tendsto_metrizable
            (f := fun n x ↦ G.indicator (fun y ↦ b y (approx ψ' n) (approx φ' n)) x)
            (fun n ↦ (hb_meas (approx ψ' n) (approx φ' n)).indicator hG_meas) ?_
          rw [tendsto_pi_nhds]
          intro x
          by_cases hxG : x ∈ G
          · simp only [Set.indicator_of_mem hxG, hQ_inner hxG ψ' φ']
            exact hB_tendsto hxG (happrox_mem ψ') (happrox_lim ψ') (happrox_mem φ') (happrox_lim φ')
          · simp only [Set.indicator_of_notMem hxG, Q, hxG, ↓reduceDIte, zero_apply,
              inner_zero_right]
            exact tendsto_const_nhds
        have hbound_Q : ∀ x : Ω, ‖⟪ψ, Q x φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖φ‖ := by
          intro x
          by_cases hxG : x ∈ G
          · rw [hQ_inner hxG]; exact hB_norm hxG ψ φ
          · simp only [Q, hxG, ↓reduceDIte, zero_apply, inner_zero_right, norm_zero]
            exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hintQ : IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam :=
          Integrable.mono' (integrableOn_const hXfin.ne)
            (hQ_meas ψ φ).aestronglyMeasurable (ae_of_all _ hbound_Q)
        refine ⟨hintQ, ?_⟩
        -- Use Dominated Convergence along `approx ψ n → ψ`, `approx φ n → φ`.
        obtain ⟨Cu, hCu⟩ := (happrox_lim ψ).norm.isBoundedUnder_le
        obtain ⟨Cv, hCv⟩ := (happrox_lim φ).norm.isBoundedUnder_le
        rw [Filter.eventually_map, Filter.eventually_atTop] at hCu hCv
        obtain ⟨N1, hN1⟩ := hCu
        obtain ⟨N2, hN2⟩ := hCv
        let K : ℝ := (max 0 Cu + (Finset.range (max N1 N2 + 1)).sup' (by simp)
          (fun n ↦ ‖approx ψ n‖)) *
          (max 0 Cv + (Finset.range (max N1 N2 + 1)).sup' (by simp)
          (fun n ↦ ‖approx φ n‖))
        have hK_bound : ∀ n : ℕ, ‖approx ψ n‖ * ‖approx φ n‖ ≤ K := by
          intro n
          have hu_le : ‖approx ψ n‖ ≤ max 0 Cu +
              (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx ψ m‖) := by
            by_cases hn : n ≤ max N1 N2
            · have hsup : ‖approx ψ n‖ ≤
                  (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx ψ m‖) :=
                Finset.le_sup' (f := fun m ↦ ‖approx ψ m‖) (Finset.mem_range.mpr (by omega))
              linarith [le_max_left (0 : ℝ) Cu]
            · have h1 : ‖approx ψ n‖ ≤ Cu := hN1 n (by omega)
              have h2 : 0 ≤ (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx ψ m‖) :=
                le_trans (norm_nonneg (approx ψ 0))
                  (Finset.le_sup' (f := fun m ↦ ‖approx ψ m‖) (Finset.mem_range.mpr (by omega)))
              linarith [le_max_right (0 : ℝ) Cu]
          have hv_le : ‖approx φ n‖ ≤ max 0 Cv +
              (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx φ m‖) := by
            by_cases hn : n ≤ max N1 N2
            · have hsup : ‖approx φ n‖ ≤
                  (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx φ m‖) :=
                Finset.le_sup' (f := fun m ↦ ‖approx φ m‖) (Finset.mem_range.mpr (by omega))
              linarith [le_max_left (0 : ℝ) Cv]
            · have h1 : ‖approx φ n‖ ≤ Cv := hN2 n (by omega)
              have h2 : 0 ≤ (Finset.range (max N1 N2 + 1)).sup' (by simp) (fun m ↦ ‖approx φ m‖) :=
                le_trans (norm_nonneg (approx φ 0))
                  (Finset.le_sup' (f := fun m ↦ ‖approx φ m‖) (Finset.mem_range.mpr (by omega)))
              linarith [le_max_right (0 : ℝ) Cv]
          exact mul_le_mul hu_le hv_le (norm_nonneg _)
            (le_trans (norm_nonneg _) hu_le)
        have hdom_conv :
            Tendsto (fun n ↦ ∫ x in X, ⟪approx ψ n, Q x (approx φ n)⟫_ℂ ∂lam) atTop
              (𝓝 (∫ x in X, ⟪ψ, Q x φ⟫_ℂ ∂lam)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
            (fun n ↦ (hQ_meas (approx ψ n) (approx φ n)).aestronglyMeasurable)
            (integrableOn_const hXfin.ne)
            (fun n ↦ ae_of_all _ fun x ↦ ?_)
            (ae_of_all _ fun x ↦ ?_)
          · by_cases hxG : x ∈ G
            · rw [hQ_inner hxG]
              exact (hB_norm hxG _ _).trans (hK_bound n)
            · simp only [Q, hxG, ↓reduceDIte, zero_apply, inner_zero_right, norm_zero]
              exact le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hK_bound n)
          · by_cases hxG : x ∈ G
            · simp only [hQ_inner hxG, hB_on_D hxG (happrox_mem ψ _) (happrox_mem φ _)]
              exact hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem φ) (happrox_lim φ)
            · simp only [Q, hxG, ↓reduceDIte, zero_apply, inner_zero_right]
              exact tendsto_const_nhds
        have hterm_eq : ∀ n : ℕ,
            ∫ x in X, ⟪approx ψ n, Q x (approx φ n)⟫_ℂ ∂lam =
              ⟪approx ψ n, M.effect X (approx φ n)⟫_ℂ := by
          intro n
          have hae_eq : (fun x ↦ ⟪approx ψ n, Q x (approx φ n)⟫_ℂ) =ᵐ[lam.restrict X]
              fun x ↦ b x (approx ψ n) (approx φ n) := by
            refine ae_restrict_of_ae (hG_ae.mono fun x hxG ↦ ?_)
            dsimp only
            rw [hQ_inner hxG, hB_on_D hxG (happrox_mem ψ n) (happrox_mem φ n)]
          rw [integral_congr_ae hae_eq, (hb_int (approx ψ n) (approx φ n) hX).2]
        simp_rw [hterm_eq] at hdom_conv
        have hinner_lim :
            Tendsto (fun n ↦ ⟪approx ψ n, M.effect X (approx φ n)⟫_ℂ) atTop
              (𝓝 ⟪ψ, M.effect X φ⟫_ℂ) :=
          (happrox_lim ψ).inner ((M.effect X).continuous.continuousAt.tendsto.comp (happrox_lim φ))
        exact tendsto_nhds_unique hinner_lim hdom_conv
      -- Now extend to arbitrary measurable `X` using `SigmaFinite.spanningSets lam`!
      have hdiag_all : ∀ (X : Set Ω), MeasurableSet X → ∀ ψ : H,
          IntegrableOn (fun x ↦ ⟪ψ, Q x ψ⟫_ℂ) X lam ∧
          ⟪ψ, M.effect X ψ⟫_ℂ = ∫ x in X, ⟪ψ, Q x ψ⟫_ℂ ∂lam := by
        intro X hX ψ
        have hmeas_re : Measurable fun x ↦ (⟪ψ, Q x ψ⟫_ℂ).re := by
          refine Complex.continuous_re.measurable.comp ?_
          refine measurable_of_tendsto_metrizable
            (f := fun n x ↦ G.indicator (fun y ↦ b y (approx ψ n) (approx ψ n)) x)
            (fun n ↦ (hb_meas (approx ψ n) (approx ψ n)).indicator hG_meas) ?_
          rw [tendsto_pi_nhds]
          intro x
          by_cases hxG : x ∈ G
          · simp only [Set.indicator_of_mem hxG, hQ_inner hxG ψ ψ]
            exact hB_tendsto hxG (happrox_mem ψ) (happrox_lim ψ) (happrox_mem ψ) (happrox_lim ψ)
          · simp only [Set.indicator_of_notMem hxG, Q, hxG, ↓reduceDIte, zero_apply,
              inner_zero_right]
            exact tendsto_const_nhds
        have hnn : ∀ x, 0 ≤ (⟪ψ, Q x ψ⟫_ℂ).re := fun x ↦ by
          by_cases hxG : x ∈ G
          · rw [hQ_inner hxG]; exact (hB_diag hxG ψ).1
          · simp [Q, hxG]
        have him : ∀ x, ((⟪ψ, Q x ψ⟫_ℂ).re : ℂ) = ⟪ψ, Q x ψ⟫_ℂ := fun x ↦ by
          by_cases hxG : x ∈ G
          · rw [hQ_inner hxG]
            have hh := hB_herm hxG ψ ψ
            rw [Complex.star_def] at hh
            exact Complex.conj_eq_iff_re.mp hh.symm
          · simp [Q, hxG]
        -- Monotone convergence along `spanningSets lam`.
        let A : ℕ → Set Ω := fun m ↦ X ∩ spanningSets lam m
        have hA_meas : ∀ m, MeasurableSet (A m) :=
          fun m ↦ hX.inter (measurableSet_spanningSets lam m)
        have hA_mono : Monotone A := fun i j hij ↦
          Set.inter_subset_inter_right X (monotone_spanningSets lam hij)
        have hA_union : (⋃ m, A m) = X := by
          rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
        have hA_fin : ∀ m, lam (A m) < ∞ := fun m ↦
          lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top lam m)
        have hlint_eq : ∫⁻ x in X, ENNReal.ofReal (⟪ψ, Q x ψ⟫_ℂ).re ∂lam =
            M.outcomeMeasure ψ X := by
          have h1 : ∀ m, ∫⁻ x in A m, ENNReal.ofReal (⟪ψ, Q x ψ⟫_ℂ).re ∂lam =
              M.outcomeMeasure ψ (A m) := by
            intro m
            obtain ⟨hintm, heqm⟩ := hint_fin (A m) (hA_meas m) (hA_fin m) ψ ψ
            have hre_int : IntegrableOn (fun x ↦ (⟪ψ, Q x ψ⟫_ℂ).re) (A m) lam :=
              Complex.reCLM.integrable_comp hintm
            have hre_eq : ∫ x in A m, (⟪ψ, Q x ψ⟫_ℂ).re ∂lam =
                (⟪ψ, M.effect (A m) ψ⟫_ℂ).re := by
              simpa [heqm] using Complex.reCLM.integral_comp_comm hintm
            rw [← ofReal_integral_eq_lintegral_ofReal hre_int (ae_of_all _ hnn), hre_eq,
              M.outcomeMeasure_apply ψ (hA_meas m)]
          rw [← hA_union, setLIntegral_iUnion_of_directed _ hA_mono.directed_le]
          simp_rw [h1]
          have hlim_l : Tendsto (fun m ↦ M.outcomeMeasure ψ (A m)) atTop
              (𝓝 (⨆ m, M.outcomeMeasure ψ (A m))) :=
            tendsto_atTop_iSup fun _ _ hij ↦ measure_mono (hA_mono hij)
          have hlim_r : Tendsto (fun m ↦ M.outcomeMeasure ψ (A m)) atTop
              (𝓝 (M.outcomeMeasure ψ (⋃ m, A m))) :=
            tendsto_measure_iUnion_atTop hA_mono
          exact tendsto_nhds_unique hlim_l hlim_r
        have hint_re : IntegrableOn (fun x ↦ (⟪ψ, Q x ψ⟫_ℂ).re) X lam := by
          refine ⟨hmeas_re.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint_eq]
          exact measure_lt_top _ _
        have hint_c : IntegrableOn (fun x ↦ ⟪ψ, Q x ψ⟫_ℂ) X lam :=
          (Complex.ofRealCLM.integrable_comp hint_re).congr (ae_of_all _ fun x ↦ him x)
        refine ⟨hint_c, ?_⟩
        have hofReal : ENNReal.ofReal (∫ x in X, (⟪ψ, Q x ψ⟫_ℂ).re ∂lam) =
            ENNReal.ofReal (⟪ψ, M.effect X ψ⟫_ℂ).re := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_re (ae_of_all _ hnn), hlint_eq,
            M.outcomeMeasure_apply ψ hX]
        have hre_eq : ∫ x in X, (⟪ψ, Q x ψ⟫_ℂ).re ∂lam = (⟪ψ, M.effect X ψ⟫_ℂ).re :=
          (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
            (M.inner_effect_nonneg hX ψ)).mp hofReal
        have hc_eq : ∫ x in X, ⟪ψ, Q x ψ⟫_ℂ ∂lam = ((⟪ψ, M.effect X ψ⟫_ℂ).re : ℂ) := by
          have := Complex.ofRealCLM.integral_comp_comm hint_re
          simpa [him, hre_eq] using this
        rw [hc_eq, M.ofReal_re_inner_effect hX ψ]
      -- Polarization finishes general `(ψ, φ)` on arbitrary measurable `X`!
      intro X hX ψ φ
      have h1 := hdiag_all X hX (ψ + φ)
      have h2 := hdiag_all X hX (ψ - φ)
      have h3 := hdiag_all X hX (ψ + Complex.I • φ)
      have h4 := hdiag_all X hX (ψ - Complex.I • φ)
      have hpol_Q : ∀ x : Ω, ⟪ψ, Q x φ⟫_ℂ =
          (⟪ψ + φ, Q x (ψ + φ)⟫_ℂ - ⟪ψ - φ, Q x (ψ - φ)⟫_ℂ -
            Complex.I * ⟪ψ + Complex.I • φ, Q x (ψ + Complex.I • φ)⟫_ℂ +
            Complex.I * ⟪ψ - Complex.I • φ, Q x (ψ - Complex.I • φ)⟫_ℂ) / 4 := by
        intro x
        by_cases hxG : x ∈ G
        · have hsym : ∀ u v : H, ⟪Q x u, v⟫_ℂ = ⟪u, Q x v⟫_ℂ := fun u v ↦ by
            rw [← inner_conj_symm, hQ_inner hxG v u, hQ_inner hxG u v, ← Complex.star_def,
              ← hB_herm hxG u v]
          have hpol := inner_map_polarization' (Q x).toLinearMap ψ φ
          simp only [ContinuousLinearMap.coe_coe] at hpol
          rw [← hsym ψ φ, hpol]
          simp_rw [hsym]
        · simp [Q, hxG]
      have hi12 : IntegrableOn
          (fun x ↦ ⟪ψ + φ, Q x (ψ + φ)⟫_ℂ - ⟪ψ - φ, Q x (ψ - φ)⟫_ℂ) X lam :=
        h1.1.sub h2.1
      have hi123 : IntegrableOn
          (fun x ↦ ⟪ψ + φ, Q x (ψ + φ)⟫_ℂ - ⟪ψ - φ, Q x (ψ - φ)⟫_ℂ -
            Complex.I * ⟪ψ + Complex.I • φ, Q x (ψ + Complex.I • φ)⟫_ℂ) X lam :=
        hi12.sub (h3.1.const_mul Complex.I)
      have hint : IntegrableOn (fun x ↦ ⟪ψ, Q x φ⟫_ℂ) X lam := by
        simp_rw [hpol_Q]
        exact (hi123.add (h4.1.const_mul Complex.I)).div_const 4
      refine ⟨hint, ?_⟩
      simp_rw [hpol_Q]
      rw [integral_div, integral_add hi123 (h4.1.const_mul Complex.I),
        integral_sub hi12 (h3.1.const_mul Complex.I),
        integral_sub h1.1 h2.1, integral_const_mul, integral_const_mul,
        ← h1.2, ← h2.2, ← h3.2, ← h4.2]
      have hsym := (M.effect_isPositive X hX).inner_left_eq_inner_right
      have hpol := inner_map_polarization' (M.effect X).toLinearMap ψ φ
      simp only [ContinuousLinearMap.coe_coe] at hpol
      rw [← hsym ψ φ, hpol]
      simp_rw [hsym]
  · rintro ⟨Q, _, hQ_bound, hQ_int⟩ X hX
    exact norm_effect_le_of_density_le_one M Q hQ_bound hQ_int hX

/-- Appendix A special case (`main.tex:355-356`): every POVM on `Ω = ℕ` is decomposable with
respect to counting measure `Measure.count` with density `Q(j) = M({j})`. -/
noncomputable def decomposablePOVMOfNat (M : POVM H ℕ) :
    DecomposablePOVM H ℕ Measure.count where
  toPOVM := M
  density j := M.effect {j}
  density_isPositive j := M.effect_isPositive {j} (measurableSet_singleton j)
  density_weaklyMeasurable _ _ := measurable_of_countable _
  effect_eq_integral X _ ψ φ := by
    classical
    let f : ℕ → Set ℕ := fun n ↦ if n ∈ X then {n} else ∅
    have hf_meas : ∀ n, MeasurableSet (f n) := fun n ↦ by
      dsimp [f]; split_ifs <;> simp
    have hf_disj : Pairwise (Function.onFun Disjoint f) := by
      intro i j hij
      dsimp [Function.onFun, f]
      split_ifs <;> simp [hij]
    have hf_union : (⋃ n, f n) = X := by
      ext n
      simp only [Set.mem_iUnion, f]
      constructor
      · rintro ⟨m, hm⟩
        by_cases h : m ∈ X
        · simp only [h, ↓reduceIte, Set.mem_singleton_iff] at hm
          rwa [hm]
        · simp only [h, ↓reduceIte, Set.mem_empty_iff_false] at hm
      · intro hn
        exact ⟨n, by simp [hn]⟩
    have hsum := M.effect_iUnion f hf_meas hf_disj ψ φ
    rw [hf_union] at hsum
    have hterm : ∀ n, ⟪ψ, M.effect (f n) φ⟫_ℂ = X.indicator (fun j ↦ ⟪ψ, M.effect {j} φ⟫_ℂ) n := by
      intro n
      by_cases hn : n ∈ X
      · simp [f, hn]
      · simp [f, hn, M.effect_empty]
    simp_rw [hterm] at hsum
    -- Show summability of `‖X.indicator (fun j ↦ ⟪ψ, M.effect {j} φ⟫_ℂ) j‖` via Cauchy-Schwarz.
    have hdiag_summable : ∀ u : H, Summable fun n : ℕ ↦ (⟪u, M.effect {n} u⟫_ℂ).re := by
      intro u
      have hsu := M.effect_iUnion (fun n ↦ {n}) (fun n ↦ measurableSet_singleton n)
        (fun i j hij ↦ by simp [Function.onFun, hij]) u u
      exact (Complex.reCLM.hasSum hsu).summable
    have hnorm_le : ∀ n : ℕ, ‖⟪ψ, M.effect {n} φ⟫_ℂ‖ ≤
        ((⟪ψ, M.effect {n} ψ⟫_ℂ).re + (⟪φ, M.effect {n} φ⟫_ℂ).re) / 2 := by
      intro n
      have hpos := M.effect_isPositive {n} (measurableSet_singleton n)
      set A := M.effect {n}
      have hquad : ∀ z : ℂ, 0 ≤ (⟪ψ + z • φ, A (ψ + z • φ)⟫_ℂ).re :=
        fun z ↦ hpos.re_inner_nonneg_right _
      have hcs : ∀ t : ℝ,
          0 ≤ (⟪ψ, A ψ⟫_ℂ).re + 2 * t * ‖⟪ψ, A φ⟫_ℂ‖ + t ^ 2 * (⟪φ, A φ⟫_ℂ).re := by
        intro t
        by_cases h0 : ⟪ψ, A φ⟫_ℂ = 0
        · rw [h0, norm_zero, mul_zero, add_zero]
          exact add_nonneg (hpos.re_inner_nonneg_right ψ)
            (mul_nonneg (sq_nonneg t) (hpos.re_inner_nonneg_right φ))
        · set w : ℂ := ⟪ψ, A φ⟫_ℂ
          set u : ℂ := (t : ℂ) * (starRingEnd ℂ w / (‖w‖ : ℂ))
          have h := hquad u
          rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right] at h
          have hsym := hpos.inner_left_eq_inner_right φ ψ
          have hconj : ⟪φ, A ψ⟫_ℂ = starRingEnd ℂ w := by
            rw [← hsym, ← inner_conj_symm]
          have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hprod : u * w = ((t * ‖w‖ : ℝ) : ℂ) := by
            simp only [u]
            rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul',
              ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hw_ne,
              ← Complex.ofReal_mul]
          have hprod2 : starRingEnd ℂ u * ⟪φ, A ψ⟫_ℂ = ((t * ‖w‖ : ℝ) : ℂ) := by
            rw [hconj, ← map_mul, hprod, Complex.conj_ofReal]
          have hnorm_u : starRingEnd ℂ u * u = ((t ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow]
            congr 1
            simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
              RCLike.norm_conj, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr h0), mul_one, sq_abs]
          change 0 ≤ ((⟪ψ, A ψ⟫_ℂ + u * w) +
            (starRingEnd ℂ u * ⟪φ, A ψ⟫_ℂ + starRingEnd ℂ u * (u * ⟪φ, A φ⟫_ℂ))).re at h
          rw [hprod, hprod2, ← mul_assoc, hnorm_u] at h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h
          linarith
      have h1 := hcs (-1)
      linarith
    have hsum_norm : Summable fun n : ℕ ↦ ‖X.indicator (fun j ↦ ⟪ψ, M.effect {j} φ⟫_ℂ) n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((hdiag_summable ψ).add (hdiag_summable φ)).div_const 2)
      by_cases hn : n ∈ X
      · rw [Set.indicator_of_mem hn]; exact hnorm_le n
      · rw [Set.indicator_of_notMem hn, norm_zero]
        exact div_nonneg (add_nonneg (M.inner_effect_nonneg (measurableSet_singleton n) ψ)
          (M.inner_effect_nonneg (measurableSet_singleton n) φ)) (by norm_num)
    have hint_ind : Integrable (X.indicator fun j ↦ ⟪ψ, M.effect {j} φ⟫_ℂ) Measure.count :=
      integrable_count_iff.mpr hsum_norm
    have hint : IntegrableOn (fun j ↦ ⟪ψ, M.effect {j} φ⟫_ℂ) X Measure.count :=
      (integrable_indicator_iff MeasurableSet.of_discrete).mp hint_ind
    refine ⟨hint, ?_⟩
    rw [← integral_indicator MeasurableSet.of_discrete, integral_countable hint_ind]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, hsum.tsum_eq]

end RobinsonTheorem

end Papers.arxiv_2501_17071
