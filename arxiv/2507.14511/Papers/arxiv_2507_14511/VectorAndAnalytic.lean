module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import Papers.arxiv_2507_14511.MainTheorem

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Vector-Valued and Complex-Analytic Generalizations and Intended-Domain Witness

This module generalizes the main theorem of Markovi\'c (`arXiv:2507.14511v1`) to harmonic maps
valued in arbitrary real normed spaces (and complete real normed spaces for continuous boundary
extensions) via Hahn--Banach, specializes to complex-analytic maps on planar Lipschitz epigraph
preimages in `ℂ`, and constructs a concrete $2$-dimensional intended-domain non-vacuity witness
instantiating `Papers.arxiv_2507_14511.main_theorem`.

## Main declarations

* `Papers.arxiv_2507_14511.main_theorem_normed`,
  `Papers.arxiv_2507_14511.main_theorem_normed_complete`,
  `Papers.arxiv_2507_14511.holder_iff_vertical_holder_normed`: vector-valued harmonic
  generalizations over arbitrary real normed spaces via Hahn--Banach.
* `Papers.arxiv_2507_14511.main_theorem_analytic`,
  `Papers.arxiv_2507_14511.main_theorem_analytic_complex`,
  `Papers.arxiv_2507_14511.holder_iff_vertical_holder_analytic`: complex-analytic
  specializations on planar epigraph preimages `complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ`.
* `Papers.arxiv_2507_14511.exists_main_theorem_intended_domain_witness`: concrete non-constant
  $2$-dimensional harmonic witness $\Psi(t) = |t_0| / 2$ and
  $U(x) = \mathrm{Re}(i / (x_0 + i x_1 + i))$ instantiating
  `Papers.arxiv_2507_14511.main_theorem` for $\alpha = 1/2$.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`), Abstract remark on vector-valued
and complex-analytic extensions (line 54): `Papers.arxiv_2507_14511.main_theorem_normed`,
`Papers.arxiv_2507_14511.main_theorem_normed_complete`,
`Papers.arxiv_2507_14511.holder_iff_vertical_holder_normed`,
`Papers.arxiv_2507_14511.main_theorem_analytic`,
`Papers.arxiv_2507_14511.main_theorem_analytic_complex`, and
`Papers.arxiv_2507_14511.holder_iff_vertical_holder_analytic`.

## Formalization Notes

None (uses the repaired constants `Papers.arxiv_2507_14511.partOneConst`,
`Papers.arxiv_2507_14511.partTwoConst`, and `Papers.arxiv_2507_14511.partThreeConst` from the
upstream modules).
-/

public section

namespace Papers.arxiv_2507_14511

open Filter MeasureTheory Metric Real Set InnerProductSpace
open scoped Gradient NNReal Topology

/-! ### 1. Vector-Valued and Analytic Generalizations -/

section VectorValuedAndAnalytic

private lemma nonneg_of_vertical_holder_normed {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin (n + 1)) → F} {C α : ℝ}
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) :
    0 ≤ C := by
  have h0 := hvert 0 (Ψ 0 + 1) (Ψ 0 + 2) (by linarith) (by linarith)
  have hdiff : |(Ψ 0 + 1) - (Ψ 0 + 2)| = 1 := by norm_num
  rw [hdiff, Real.one_rpow, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma dual_comp_main_theorem {n : ℕ} {L : ℝ≥0} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α)
    (φ : StrongDual ℝ F) (hφ : ‖φ‖ ≤ 1) :
    (∀ x ∈ strictEpigraph Ψ,
      |fderiv ℝ (φ ∘ U) x (verticalUnitVec n)| ≤
        (partOneConst n * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ,
      ‖∇ (φ ∘ U) x‖ ≤
        (partTwoConst n L α * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      |(φ ∘ U) x - (φ ∘ U) y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α) := by
  have hu_harm : HarmonicOnNhd (φ ∘ U) (strictEpigraph Ψ) := hU.comp_CLM φ
  have hu_bound : ∀ y ∈ strictEpigraph Ψ, |(φ ∘ U) y| ≤ M := fun y hy ↦ by
    calc
      |φ (U y)| = ‖φ (U y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖U y‖ := φ.le_opNorm (U y)
      _ ≤ 1 * M := mul_le_mul hφ (hbound y hy) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hu_vert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |(φ ∘ U) (epigraphPoint n x' xN) - (φ ∘ U) (epigraphPoint n x' yN)| ≤
          C * |xN - yN| ^ α := fun x' xN yN hxN hyN ↦ by
    calc
      |φ (U (epigraphPoint n x' xN)) - φ (U (epigraphPoint n x' yN))|
          = ‖φ (U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN))‖ := by
            rw [← map_sub, Real.norm_eq_abs]
      _ ≤ ‖φ‖ * ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ := φ.le_opNorm _
      _ ≤ 1 * (C * |xN - yN| ^ α) :=
            mul_le_mul hφ (hvert x' xN yN hxN hyN) (norm_nonneg _) zero_le_one
      _ = C * |xN - yN| ^ α := one_mul _
  obtain ⟨h1, h2, ⟨_, h3⟩, _⟩ := main_theorem_of_le hΨ hu_harm hu_bound hα₀ hα₁ hu_vert
  exact ⟨h1, h2, h3⟩

private lemma fderiv_comp_dual_apply {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hU : HarmonicOnNhd U (strictEpigraph Ψ)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ strictEpigraph Ψ) (φ : StrongDual ℝ F) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (φ ∘ U) x v = φ (fderiv ℝ U x v) := by
  have hdiff : DifferentiableAt ℝ U x := (hU x hx).1.differentiableAt two_ne_zero
  have hf : fderiv ℝ (φ ∘ U) x = φ.comp (fderiv ℝ U x) :=
    (φ.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hf, ContinuousLinearMap.comp_apply]

private lemma main_theorem_normed_bounds {n : ℕ} {L : ℝ≥0} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) :
    (∀ x ∈ strictEpigraph Ψ,
      ‖fderiv ℝ U x (verticalUnitVec n)‖ ≤
        (partOneConst n * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ,
      ‖fderiv ℝ U x‖ ≤
        (partTwoConst n L α * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      ‖U x - U y‖ ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α) := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder_normed hvert
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (fderiv ℝ U x (verticalUnitVec n))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_eq
    have h1 := (dual_comp_main_theorem hΨ hU hbound hα₀ hα₁ hvert φ hφ_norm).1 x hx
    rw [fderiv_comp_dual_apply hU hx φ (verticalUnitVec n), hφ_eq,
      abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  · intro x hx
    have hrpow : 0 ≤ Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
      Real.rpow_nonneg Metric.infDist_nonneg (α - 1)
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (partTwoConst_nonneg hα₁) hC) hrpow) fun v ↦ ?_
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (fderiv ℝ U x v)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_eq
    have h2 := (dual_comp_main_theorem hΨ hU hbound hα₀ hα₁ hvert φ hφ_norm).2.1 x hx
    have hle_op : |fderiv ℝ (φ ∘ U) x v| ≤ ‖fderiv ℝ (φ ∘ U) x‖ * ‖v‖ :=
      (fderiv ℝ (φ ∘ U) x).le_opNorm v
    rw [fderiv_comp_dual_apply hU hx φ v, hφ_eq, abs_of_nonneg (norm_nonneg _)] at hle_op
    have hnorm_eq : ‖fderiv ℝ (φ ∘ U) x‖ = ‖∇ (φ ∘ U) x‖ := by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    rw [← hnorm_eq] at h2
    exact hle_op.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  · intro x hx y hy
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (U x - U y)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_eq
    have h3 := (dual_comp_main_theorem hΨ hU hbound hα₀ hα₁ hvert φ hφ_norm).2.2 x hx y hy
    have hsub : (φ ∘ U) x - (φ ∘ U) y = ‖U x - U y‖ := by
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, hφ_eq]
    rwa [hsub, abs_of_nonneg (norm_nonneg _)] at h3

/-- **Vector-valued main theorem on arbitrary real normed spaces**: given $n \in \mathbb{N}$,
$L \ge 0$, $\alpha \in (0, 1)$, and any real normed space $F$ (without finite-dimensionality),
there exist universal constants $A_1, A_2, A_3 \ge 0$ (independent of $\Psi$, $U$, $M$, and $C$)
such that every bounded harmonic map $U : \mathbb{R}^{n+1} \to F$ on `strictEpigraph Ψ`
satisfying the vertical $\alpha$-H\"older condition with constant $C$ obeys the vertical derivative,
operator-norm derivative, and global $\alpha$-H\"older bounds with constants $A_1 C$, $A_2 C$,
and $A_3 C$. -/
theorem main_theorem_normed {n : ℕ} (L : ℝ≥0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ A₁ ≥ 0, ∃ A₂ ≥ 0, ∃ A₃ ≥ 0,
      ∀ {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith L Ψ →
        ∀ (U : EuclideanSpace ℝ (Fin (n + 1)) → F),
          HarmonicOnNhd U (strictEpigraph Ψ) →
          ∀ (M : ℝ), (∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M) →
          ∀ (C : ℝ),
            (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
              Ψ x' < xN → Ψ x' < yN →
                ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) →
            (∀ x ∈ strictEpigraph Ψ,
              ‖fderiv ℝ U x (verticalUnitVec n)‖ ≤
                (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ x ∈ strictEpigraph Ψ,
              ‖fderiv ℝ U x‖ ≤
                (A₂ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
              ‖U x - U y‖ ≤ (A₃ * C) * ‖x - y‖ ^ α) := by
  refine ⟨partOneConst n, partOneConst_nonneg n, partTwoConst n L α, partTwoConst_nonneg hα₁,
    partThreeConst n L α, partThreeConst_nonneg hα₁, ?_⟩
  intro Ψ hΨ U hU M hbound C hvert
  exact main_theorem_normed_bounds hΨ hU hbound hα₀ hα₁ hvert

/-- **Complete vector-valued main theorem**: adding `[CompleteSpace F]` to `main_theorem_normed`
also yields a continuous $(A_3 C)$-$\alpha$-H\"older extension of $U$ to `closedEpigraph Ψ`. -/
theorem main_theorem_normed_complete {n : ℕ} (L : ℝ≥0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∃ A₁ ≥ 0, ∃ A₂ ≥ 0, ∃ A₃ ≥ 0,
      ∀ {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith L Ψ →
        ∀ (U : EuclideanSpace ℝ (Fin (n + 1)) → F),
          HarmonicOnNhd U (strictEpigraph Ψ) →
          ∀ (M : ℝ), (∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M) →
          ∀ (C : ℝ),
            (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
              Ψ x' < xN → Ψ x' < yN →
                ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) →
            (∀ x ∈ strictEpigraph Ψ,
              ‖fderiv ℝ U x (verticalUnitVec n)‖ ≤
                (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ x ∈ strictEpigraph Ψ,
              ‖fderiv ℝ U x‖ ≤
                (A₂ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
              ‖U x - U y‖ ≤ (A₃ * C) * ‖x - y‖ ^ α) ∧
            (∃ Utilde : EuclideanSpace ℝ (Fin (n + 1)) → F,
              ContinuousOn Utilde (closedEpigraph Ψ) ∧
              (∀ x ∈ strictEpigraph Ψ, Utilde x = U x) ∧
              ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
                ‖Utilde x - Utilde y‖ ≤ (A₃ * C) * ‖x - y‖ ^ α) := by
  refine ⟨partOneConst n, partOneConst_nonneg n, partTwoConst n L α, partTwoConst_nonneg hα₁,
    partThreeConst n L α, partThreeConst_nonneg hα₁, ?_⟩
  intro Ψ hΨ U hU M hbound C hvert
  obtain ⟨h1, h2, h3⟩ := main_theorem_normed_bounds hΨ hU hbound hα₀ hα₁ hvert
  exact ⟨h1, h2, h3, extendFrom (strictEpigraph Ψ) U,
    continuousOn_extendFrom_closedEpigraph_of_holder hΨ.continuous hα₀ h3⟩

/-- **Vector-valued equivalence `(a) ↔ (b)`**: for a bounded harmonic map $U$ on `strictEpigraph Ψ`
into an arbitrary real normed space $F$ and $\alpha \in (0, 1)$, uniform vertical $\alpha$-H\"older
continuity is equivalent to global $\alpha$-H\"older continuity on `strictEpigraph Ψ`, with
explicit linear dependence $\tilde{C} = \mathrm{partThreeConst}\ n\ L\ \alpha \cdot C$. -/
theorem holder_iff_vertical_holder_normed {n : ℕ} {L : ℝ≥0}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : ∃ M : ℝ, ∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ((∃ C : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
        Ψ x' < xN → Ψ x' < yN →
          ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) ↔
      (∃ Ctilde : ℝ, ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        ‖U x - U y‖ ≤ Ctilde * ‖x - y‖ ^ α)) ∧
      ∀ C : ℝ,
        (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
          Ψ x' < xN → Ψ x' < yN →
            ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) →
        ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
          ‖U x - U y‖ ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := by
  obtain ⟨M, hbound⟩ := hbdd
  have hlin : ∀ C : ℝ,
      (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
        Ψ x' < xN → Ψ x' < yN →
          ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) →
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        ‖U x - U y‖ ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := fun C hvert ↦
    (main_theorem_normed_bounds hΨ hU hbound hα₀ hα₁ hvert).2.2
  refine ⟨⟨?_, ?_⟩, hlin⟩
  · rintro ⟨C, hvert⟩
    exact ⟨partThreeConst n L α * C, hlin C hvert⟩
  · rintro ⟨Ctilde, hglob⟩
    exact ⟨Ctilde, vertical_holder_of_global_holder_normed hglob⟩

private lemma complex_symm_epigraphPoint_eq (x' : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    complexEquivEuclideanTwo.symm (epigraphPoint 1 x' y) = ⟨x' 0, y⟩ := by
  apply Complex.ext
  · rw [complexEquivEuclideanTwo_symm_re, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      epigraphPoint_castSucc]
  · rw [complexEquivEuclideanTwo_symm_im]
    exact epigraphPoint_last 1 x' y

private lemma mem_preimage_strictEpigraph_mk_iff (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (t y : ℝ) :
    (⟨t, y⟩ : ℂ) ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ ↔ Ψ (!₂[t]) < y := by
  rw [Set.mem_preimage, mem_strictEpigraph_iff, complexEquivEuclideanTwo_epigraphProj,
    complexEquivEuclideanTwo_epigraphLast]

private lemma harmonicOnNhd_comp_symm_of_analytic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {f : ℂ → F}
    (hf : AnalyticOnNhd ℂ f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ)) :
    HarmonicOnNhd (f ∘ complexEquivEuclideanTwo.symm) (strictEpigraph Ψ) := by
  have hf_harm : HarmonicOnNhd f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) :=
    fun z hz ↦ (hf z hz).harmonicAt
  have hpre :
      complexEquivEuclideanTwo.symm ⁻¹' (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) =
        strictEpigraph Ψ := by
    ext x
    simp
  rw [← hpre]
  exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
    complexEquivEuclideanTwo.symm).mpr hf_harm

private lemma infDist_frontier_preimage_complex {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (z : ℂ) :
    Metric.infDist z (frontier (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ)) =
      Metric.infDist (complexEquivEuclideanTwo z) (frontier (strictEpigraph Ψ)) := by
  let D : Set ℂ := complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ
  have himg : complexEquivEuclideanTwo '' D = strictEpigraph Ψ := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      refine ⟨complexEquivEuclideanTwo.symm x, ?_, complexEquivEuclideanTwo.apply_symm_apply x⟩
      simpa [D] using hx
  have hfront :
      complexEquivEuclideanTwo '' frontier D = frontier (strictEpigraph Ψ) := by
    rw [← himg]
    exact complexEquivEuclideanTwo.toHomeomorph.image_frontier D
  rw [← hfront]
  exact (Metric.infDist_image complexEquivEuclideanTwo.isometry).symm

private lemma norm_fderiv_complex_eq_comp_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℂ → F} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    ‖fderiv ℂ f z‖ =
      ‖fderiv ℝ (f ∘ complexEquivEuclideanTwo.symm) (complexEquivEuclideanTwo z)‖ := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
    ← hf.fderiv_restrictScalars ℝ]
  let U : EuclideanSpace ℝ (Fin 2) → F := f ∘ complexEquivEuclideanTwo.symm
  have hfU : f = U ∘ complexEquivEuclideanTwo := by
    funext w
    simp [U]
  have hcomp :
      fderiv ℝ f z =
        (fderiv ℝ U (complexEquivEuclideanTwo z)).comp
          (complexEquivEuclideanTwo.toContinuousLinearEquiv :
            ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [hfU]
    exact (complexEquivEuclideanTwo.toContinuousLinearEquiv).comp_right_fderiv
  rw [hcomp]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    calc
      ‖((fderiv ℝ U (complexEquivEuclideanTwo z)).comp
          (complexEquivEuclideanTwo.toContinuousLinearEquiv :
            ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) w‖
          ≤ ‖fderiv ℝ U (complexEquivEuclideanTwo z)‖ * ‖complexEquivEuclideanTwo w‖ :=
            (fderiv ℝ U (complexEquivEuclideanTwo z)).le_opNorm _
      _ = ‖fderiv ℝ U (complexEquivEuclideanTwo z)‖ * ‖w‖ := by
            rw [complexEquivEuclideanTwo.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hval :=
      (((fderiv ℝ U (complexEquivEuclideanTwo z)).comp
          (complexEquivEuclideanTwo.toContinuousLinearEquiv :
            ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))).le_opNorm
        (complexEquivEuclideanTwo.symm x)
    simpa using hval

private lemma vertical_holder_comp_symm_of_complex {F : Type*} [NormedAddCommGroup F]
    {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {f : ℂ → F} {C α : ℝ}
    (hvert : ∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
      ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) :
    ∀ (x' : EuclideanSpace ℝ (Fin 1)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖(f ∘ complexEquivEuclideanTwo.symm) (epigraphPoint 1 x' xN) -
            (f ∘ complexEquivEuclideanTwo.symm) (epigraphPoint 1 x' yN)‖ ≤
          C * |xN - yN| ^ α := by
  intro x' xN yN hxN hyN
  have hx'_eq : x' = !₂[x' 0] := by
    ext i
    fin_cases i
    rfl
  rw [hx'_eq] at hxN hyN
  simpa only [Function.comp_apply, complex_symm_epigraphPoint_eq] using
    hvert (x' 0) xN yN hxN hyN

private lemma main_theorem_analytic_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {L : ℝ≥0} {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΨ : LipschitzWith L Ψ)
    {f : ℂ → F} (hf : AnalyticOnNhd ℂ f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ‖f z‖ ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
      ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) :
    (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
      ‖fderiv ℂ f z‖ ≤
        (partTwoConst 1 L α * C) *
          Metric.infDist z (frontier (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ)) ^
            (α - 1)) ∧
    (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
      ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
        ‖f z - f w‖ ≤ (partThreeConst 1 L α * C) * ‖z - w‖ ^ α) ∧
    (∃ ftilde : ℂ → F,
      ContinuousOn ftilde (complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ) ∧
      (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ftilde z = f z) ∧
      ∀ z ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
        ∀ w ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
          ‖ftilde z - ftilde w‖ ≤ (partThreeConst 1 L α * C) * ‖z - w‖ ^ α) := by
  let U : EuclideanSpace ℝ (Fin 2) → F := f ∘ complexEquivEuclideanTwo.symm
  have hU : HarmonicOnNhd U (strictEpigraph Ψ) := harmonicOnNhd_comp_symm_of_analytic hf
  have hU_bound : ∀ y ∈ strictEpigraph Ψ, ‖U y‖ ≤ M := fun y hy ↦
    hbound (complexEquivEuclideanTwo.symm y) (by simpa using hy)
  have hU_vert : ∀ (x' : EuclideanSpace ℝ (Fin 1)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint 1 x' xN) - U (epigraphPoint 1 x' yN)‖ ≤ C * |xN - yN| ^ α :=
    vertical_holder_comp_symm_of_complex hvert
  obtain ⟨_, h2, h3⟩ := main_theorem_normed_bounds hΨ hU hU_bound hα₀ hα₁ hU_vert
  obtain ⟨hcont, hext, hcl_hold⟩ :=
    continuousOn_extendFrom_closedEpigraph_of_holder hΨ.continuous hα₀ h3
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hdiff_c : DifferentiableAt ℂ f z := (hf z hz).differentiableAt
    rw [norm_fderiv_complex_eq_comp_symm hdiff_c, infDist_frontier_preimage_complex z]
    exact h2 (complexEquivEuclideanTwo z) hz
  · intro z hz w hw
    have hzw : ‖f z - f w‖ =
        ‖U (complexEquivEuclideanTwo z) - U (complexEquivEuclideanTwo w)‖ := by
      simp [U]
    rw [hzw, ← complexEquivEuclideanTwo.norm_map (z - w), map_sub]
    exact h3 (complexEquivEuclideanTwo z) hz (complexEquivEuclideanTwo w) hw
  · refine ⟨extendFrom (strictEpigraph Ψ) U ∘ complexEquivEuclideanTwo, ?_, ?_, ?_⟩
    · exact hcont.comp complexEquivEuclideanTwo.continuous.continuousOn
        (fun z hz ↦ hz)
    · intro z hz
      simp [hext (complexEquivEuclideanTwo z) hz, U]
    · intro z hz w hw
      rw [Function.comp_apply, Function.comp_apply,
        ← complexEquivEuclideanTwo.norm_map (z - w), map_sub]
      exact hcl_hold (complexEquivEuclideanTwo z) hz (complexEquivEuclideanTwo w) hw

/-- **Main theorem for complex-analytic maps**: for any $L \ge 0$, $\alpha \in (0, 1)$, and
complete complex normed space $F$, there exist universal constants $A_2, A_3 \ge 0$ (independent of
$\Psi$, $f$, its uniform bound, and $C$) such that for every $L$-Lipschitz
$\Psi : \mathbb{R} \to \mathbb{R}$ and every bounded analytic map $f : \mathbb{C} \to F$ on
`complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ` satisfying the vertical $\alpha$-H\"older
condition with constant $C$, $f$ obeys the complex-derivative boundary-distance bound
$\|D_{\mathbb{C}} f(z)\| \le (A_2 C)\,\mathrm{dist}(z, \partial D)^{\alpha - 1}$, the global
$\alpha$-H\"older bound $\|f(z) - f(w)\| \le (A_3 C)\|z - w\|^\alpha$ on $D$, and admits a
continuous $(A_3 C)$-$\alpha$-H\"older extension to `complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ`.
-/
theorem main_theorem_analytic (L : ℝ≥0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    ∃ A₂ ≥ 0, ∃ A₃ ≥ 0,
      ∀ {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ}, LipschitzWith L Ψ →
        ∀ (f : ℂ → F),
          AnalyticOnNhd ℂ f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) →
          (∃ M : ℝ, ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ‖f z‖ ≤ M) →
          ∀ (C : ℝ),
            (∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
              ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) →
            (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
              ‖fderiv ℂ f z‖ ≤
                (A₂ * C) *
                  Metric.infDist z
                    (frontier (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
              ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
                ‖f z - f w‖ ≤ (A₃ * C) * ‖z - w‖ ^ α) ∧
            (∃ ftilde : ℂ → F,
              ContinuousOn ftilde (complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ) ∧
              (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ftilde z = f z) ∧
              ∀ z ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
                ∀ w ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
                  ‖ftilde z - ftilde w‖ ≤ (A₃ * C) * ‖z - w‖ ^ α) := by
  refine ⟨partTwoConst 1 L α, partTwoConst_nonneg hα₁,
    partThreeConst 1 L α, partThreeConst_nonneg hα₁, ?_⟩
  rintro Ψ hΨ f hf ⟨M, hbound⟩ C hvert
  exact main_theorem_analytic_bounds hΨ hf hbound hα₀ hα₁ hvert

/-- **Main theorem for scalar complex-analytic functions ($F = \mathbb{C}$)**: specialization of
`main_theorem_analytic` phrasing the complex-derivative bound directly in terms of
`‖deriv f z‖`. -/
theorem main_theorem_analytic_complex (L : ℝ≥0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ A₂ ≥ 0, ∃ A₃ ≥ 0,
      ∀ {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ}, LipschitzWith L Ψ →
        ∀ (f : ℂ → ℂ),
          AnalyticOnNhd ℂ f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) →
          (∃ M : ℝ, ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ‖f z‖ ≤ M) →
          ∀ (C : ℝ),
            (∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
              ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) →
            (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
              ‖deriv f z‖ ≤
                (A₂ * C) *
                  Metric.infDist z
                    (frontier (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
              ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
                ‖f z - f w‖ ≤ (A₃ * C) * ‖z - w‖ ^ α) ∧
            (∃ ftilde : ℂ → ℂ,
              ContinuousOn ftilde (complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ) ∧
              (∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ftilde z = f z) ∧
              ∀ z ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
                ∀ w ∈ complexEquivEuclideanTwo ⁻¹' closedEpigraph Ψ,
                  ‖ftilde z - ftilde w‖ ≤ (A₃ * C) * ‖z - w‖ ^ α) := by
  obtain ⟨A₂, hA₂, A₃, hA₃, hmain⟩ := main_theorem_analytic L hα₀ hα₁ (F := ℂ)
  refine ⟨A₂, hA₂, A₃, hA₃, fun hΨ f hf hbdd C hvert ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmain hΨ f hf hbdd C hvert
  refine ⟨fun z hz ↦ ?_, h2, h3⟩
  have hnorm_deriv : ‖deriv f z‖ ≤ ‖fderiv ℂ f z‖ := by
    rw [← fderiv_apply_one_eq_deriv]
    simpa only [norm_one, mul_one] using (fderiv ℂ f z).le_opNorm (1 : ℂ)
  exact hnorm_deriv.trans (h1 z hz)

/-- **Analytic equivalence `(a) ↔ (b)`**: for a bounded complex-analytic map $f : \mathbb{C} \to F$
on $D = \mathrm{complexEquivEuclideanTwo}^{-1}(E_\Psi)$ and $\alpha \in (0, 1)$, uniform vertical
$\alpha$-H\"older continuity is equivalent to global $\alpha$-H\"older continuity on $D$, with
explicit linear constant $\tilde{C} = \mathrm{partThreeConst}\ 1\ L\ \alpha \cdot C$. -/
theorem holder_iff_vertical_holder_analytic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hΨ : LipschitzWith L Ψ)
    {f : ℂ → F} (hf : AnalyticOnNhd ℂ f (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ))
    (hbdd : ∃ M : ℝ, ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ, ‖f z‖ ≤ M)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ((∃ C : ℝ, ∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
        ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) ↔
      (∃ Ctilde : ℝ,
        ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
          ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
            ‖f z - f w‖ ≤ Ctilde * ‖z - w‖ ^ α)) ∧
      ∀ C : ℝ,
        (∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
          ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) →
        ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
          ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
            ‖f z - f w‖ ≤ (partThreeConst 1 L α * C) * ‖z - w‖ ^ α := by
  obtain ⟨M, hbound⟩ := hbdd
  have hlin : ∀ C : ℝ,
      (∀ (t y₁ y₂ : ℝ), Ψ (!₂[t]) < y₁ → Ψ (!₂[t]) < y₂ →
        ‖f ⟨t, y₁⟩ - f ⟨t, y₂⟩‖ ≤ C * |y₁ - y₂| ^ α) →
      ∀ z ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
        ∀ w ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ,
          ‖f z - f w‖ ≤ (partThreeConst 1 L α * C) * ‖z - w‖ ^ α := fun C hvert ↦
    (main_theorem_analytic_bounds hΨ hf hbound hα₀ hα₁ hvert).2.1
  refine ⟨⟨?_, ?_⟩, hlin⟩
  · rintro ⟨C, hvert⟩
    exact ⟨partThreeConst 1 L α * C, hlin C hvert⟩
  · rintro ⟨Ctilde, hglob⟩
    refine ⟨Ctilde, fun t y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    have hz₁ : (⟨t, y₁⟩ : ℂ) ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ :=
      (mem_preimage_strictEpigraph_mk_iff Ψ t y₁).mpr hy₁
    have hz₂ : (⟨t, y₂⟩ : ℂ) ∈ complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ :=
      (mem_preimage_strictEpigraph_mk_iff Ψ t y₂).mpr hy₂
    have hdiff : ‖(⟨t, y₁⟩ : ℂ) - ⟨t, y₂⟩‖ = |y₁ - y₂| := by
      have hsub : (⟨t, y₁⟩ : ℂ) - ⟨t, y₂⟩ = ((y₁ - y₂ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simpa only [hdiff] using hglob ⟨t, y₁⟩ hz₁ ⟨t, y₂⟩ hz₂

end VectorValuedAndAnalytic

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete $2$-dimensional intended-domain non-vacuity witness for `main_theorem`**: for
$\Psi(t) = |t_0| / 2$ ($1/2$-Lipschitz, non-constant) and
$U(x) = (x_1 + 1) / (x_0^2 + (x_1 + 1)^2) = \mathrm{Re}(i / (x_0 + i x_1 + i))$, $U$ is harmonic
and uniformly bounded by $1$ on `strictEpigraph Ψ`, non-constant, and vertically $(1/2)$-H\"older
with $C = 2$, instantiating all four conclusions of `main_theorem` non-vacuously. -/
theorem exists_main_theorem_intended_domain_witness :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ)
      (A₁ A₂ A₃ : ℝ),
      LipschitzWith (1 / 2) Ψ ∧
      (∃ t : EuclideanSpace ℝ (Fin 1), Ψ t ≠ Ψ 0) ∧
      HarmonicOnNhd U (strictEpigraph Ψ) ∧
      (∀ y ∈ strictEpigraph Ψ, |U y| ≤ 1) ∧
      0 < C ∧
      (∀ (x' : EuclideanSpace ℝ (Fin 1)) (xN yN : ℝ),
        Ψ x' < xN → Ψ x' < yN →
          |U (epigraphPoint 1 x' xN) - U (epigraphPoint 1 x' yN)| ≤
            C * |xN - yN| ^ (1 / 2 : ℝ)) ∧
      (∃ x ∈ strictEpigraph Ψ, ∃ y ∈ strictEpigraph Ψ, U x ≠ U y) ∧
      0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      (∀ x ∈ strictEpigraph Ψ,
        |fderiv ℝ U x (verticalUnitVec 1)| ≤
          (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ)) ∧
      (∀ x ∈ strictEpigraph Ψ,
        ‖∇ U x‖ ≤
          (A₂ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ)) ∧
      PaperLib.Metric.IsGlobalHolderOn (1 / 2 : ℝ) U (strictEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (A₃ * C) * ‖x - y‖ ^ (1 / 2 : ℝ)) ∧
      (∃ Utilde : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn Utilde (closedEpigraph Ψ) ∧
        (∀ x ∈ strictEpigraph Ψ, Utilde x = U x) ∧
        ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
          |Utilde x - Utilde y| ≤ (A₃ * C) * ‖x - y‖ ^ (1 / 2 : ℝ)) := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ |t 0| / 2
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1 + 1) / (x 0 ^ 2 + (x 1 + 1) ^ 2)
  have hΨ_lip : LipschitzWith (1 / 2) Ψ := by
    refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
    have h0 : |t 0 - s 0| ≤ dist t s := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (t - s) 0
    have h1 : |Ψ t - Ψ s| = |(|t 0| - |s 0|)| / 2 := by
      dsimp only [Ψ]
      rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [Real.dist_eq, h1]
    calc
      |(|t 0| - |s 0|)| / 2 ≤ |t 0 - s 0| / 2 :=
        div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) zero_le_two
      _ ≤ dist t s / 2 := div_le_div_of_nonneg_right h0 zero_le_two
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist t s := by norm_num [div_eq_mul_inv, mul_comm]
  have hΨ_nonconst : ∃ t : EuclideanSpace ℝ (Fin 1), Ψ t ≠ Ψ 0 := by
    refine ⟨EuclideanSpace.single 0 2, ?_⟩
    simp [Ψ]
  have hz_pos : ∀ z ∈ strictEpigraph Ψ, 0 < z 1 := by
    intro z hz
    rw [mem_strictEpigraph_iff, epigraphLast_apply] at hz
    have hψ_nn : 0 ≤ Ψ (epigraphProj 1 z) := by
      dsimp only [Ψ]
      positivity
    change 0 < z (Fin.last 1)
    exact hψ_nn.trans_lt hz
  let f : ℂ → ℂ := fun z ↦ Complex.I / (z + Complex.I)
  have hf_re : ∀ z : ℂ, (f z).re = (z.im + 1) / (z.re ^ 2 + (z.im + 1) ^ 2) := by
    intro z
    have hden : (z + Complex.I).re ^ 2 + (z + Complex.I).im ^ 2 =
        z.re ^ 2 + (z.im + 1) ^ 2 := by
      simp
    have hns : Complex.normSq (z + Complex.I) = z.re ^ 2 + (z.im + 1) ^ 2 := by
      rw [Complex.normSq_apply]
      simp [sq]
    dsimp only [f]
    rw [Complex.div_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_div, zero_add,
      Complex.add_im, Complex.I_im, hns]
  have hU_eq : U = (fun z : ℂ ↦ (f z).re) ∘ complexEquivEuclideanTwo.symm := by
    ext x
    rw [Function.comp_apply, hf_re, complexEquivEuclideanTwo_symm_re,
      complexEquivEuclideanTwo_symm_im]
  have hU_harm : HarmonicOnNhd U (strictEpigraph Ψ) := by
    have hf_harm : HarmonicOnNhd (fun z : ℂ ↦ (f z).re)
        (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) := by
      intro z hz
      have hzim : 0 < z.im := by
        have hx : complexEquivEuclideanTwo z ∈ strictEpigraph Ψ := hz
        have hpos := hz_pos (complexEquivEuclideanTwo z) hx
        simpa only [complexEquivEuclideanTwo_apply_one] using hpos
      have hne : z + Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
        linarith
      have h_ana : AnalyticAt ℂ f z :=
        analyticAt_const.div (analyticAt_id.add analyticAt_const) hne
      exact h_ana.harmonicAt_re
    have hpre :
        complexEquivEuclideanTwo.symm ⁻¹' (complexEquivEuclideanTwo ⁻¹' strictEpigraph Ψ) =
          strictEpigraph Ψ := by
      ext x
      simp
    rw [hU_eq, ← hpre]
    exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
      complexEquivEuclideanTwo.symm).mpr hf_harm
  have hU_bound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ 1 := by
    intro y hy
    have hy1 : 1 < y 1 + 1 := by linarith [hz_pos y hy]
    have hden_ge : y 1 + 1 ≤ y 0 ^ 2 + (y 1 + 1) ^ 2 := by nlinarith [sq_nonneg (y 0)]
    have hden_pos : 0 < y 0 ^ 2 + (y 1 + 1) ^ 2 := by positivity
    have hU_nn : 0 ≤ U y := div_nonneg (by linarith) hden_pos.le
    rw [abs_of_nonneg hU_nn]
    exact (div_le_one hden_pos).mpr hden_ge
  have hU_vert : ∀ (x' : EuclideanSpace ℝ (Fin 1)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint 1 x' xN) - U (epigraphPoint 1 x' yN)| ≤
          2 * |xN - yN| ^ (1 / 2 : ℝ) := by
    intro x' xN yN hxN hyN
    have hx_mem : epigraphPoint 1 x' xN ∈ strictEpigraph Ψ :=
      (epigraphPoint_mem_strictEpigraph_iff Ψ x' xN).mpr hxN
    have hy_mem : epigraphPoint 1 x' yN ∈ strictEpigraph Ψ :=
      (epigraphPoint_mem_strictEpigraph_iff Ψ x' yN).mpr hyN
    by_cases hdist1 : |xN - yN| ≤ 1
    · let a : ℝ := x' 0
      let b₁ : ℝ := xN + 1
      let b₂ : ℝ := yN + 1
      have hb₁ : 1 < b₁ := by
        have h1 : 0 ≤ Ψ x' := by dsimp only [Ψ]; positivity
        dsimp only [b₁]
        linarith
      have hb₂ : 1 < b₂ := by
        have h1 : 0 ≤ Ψ x' := by dsimp only [Ψ]; positivity
        dsimp only [b₂]
        linarith
      have hd₁ : 0 < a ^ 2 + b₁ ^ 2 := by positivity
      have hd₂ : 0 < a ^ 2 + b₂ ^ 2 := by positivity
      have hb₁_le : b₁ ≤ a ^ 2 + b₁ ^ 2 := by nlinarith [sq_nonneg a]
      have hb₂_le : b₂ ≤ a ^ 2 + b₂ ^ 2 := by nlinarith [sq_nonneg a]
      have hU₁ : U (epigraphPoint 1 x' xN) = b₁ / (a ^ 2 + b₁ ^ 2) := by
        dsimp only [U, a, b₁]
        rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
          show (1 : Fin 2) = Fin.last 1 from rfl, epigraphPoint_castSucc, epigraphPoint_last]
      have hU₂ : U (epigraphPoint 1 x' yN) = b₂ / (a ^ 2 + b₂ ^ 2) := by
        dsimp only [U, a, b₂]
        rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
          show (1 : Fin 2) = Fin.last 1 from rfl, epigraphPoint_castSucc, epigraphPoint_last]
      have hdiff_id :
          b₁ / (a ^ 2 + b₁ ^ 2) - b₂ / (a ^ 2 + b₂ ^ 2) =
            (b₁ - b₂) * (a ^ 2 - b₁ * b₂) / ((a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2)) := by
        field_simp [hd₁.ne', hd₂.ne']
        ring
      have hnum_le : |a ^ 2 - b₁ * b₂| ≤ 2 * ((a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2)) := by
        have h1 : a ^ 2 ≤ (a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2) := by
          have ha_le : a ^ 2 ≤ a ^ 2 + b₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg b₁)
          have hb_ge : 1 ≤ a ^ 2 + b₂ ^ 2 := by nlinarith
          nlinarith
        have h2 : b₁ * b₂ ≤ (a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2) := by
          exact mul_le_mul hb₁_le hb₂_le (by linarith) hd₁.le
        have htri : |a ^ 2 - b₁ * b₂| ≤ a ^ 2 + b₁ * b₂ := by
          calc
            |a ^ 2 - b₁ * b₂| ≤ |a ^ 2| + |b₁ * b₂| := abs_sub _ _
            _ = a ^ 2 + b₁ * b₂ := by
                rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (by positivity)]
        linarith
      have hfrac_le :
          |a ^ 2 - b₁ * b₂| / ((a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2)) ≤ 2 :=
        (div_le_iff₀ (mul_pos hd₁ hd₂)).mpr hnum_le
      have hlip_vert : |U (epigraphPoint 1 x' xN) - U (epigraphPoint 1 x' yN)| ≤ 2 * |xN - yN| := by
        rw [hU₁, hU₂, hdiff_id, mul_div_assoc, abs_mul, abs_div,
          abs_of_pos (mul_pos hd₁ hd₂), show b₁ - b₂ = xN - yN by dsimp [b₁, b₂]; ring]
        calc
          |xN - yN| * (|a ^ 2 - b₁ * b₂| / ((a ^ 2 + b₁ ^ 2) * (a ^ 2 + b₂ ^ 2)))
              ≤ |xN - yN| * 2 := mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
          _ = 2 * |xN - yN| := mul_comm _ _
      have hrpow_le : |xN - yN| ≤ |xN - yN| ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le (abs_nonneg (xN - yN)) with h0 | hpos
        · rw [← h0]
          norm_num
        · simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpos hdist1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact hlip_vert.trans (mul_le_mul_of_nonneg_left hrpow_le zero_le_two)
    · have hgt : 1 < |xN - yN| := lt_of_not_ge hdist1
      have hrpow_ge : 1 ≤ |xN - yN| ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hgt.le (by norm_num)
      calc
        |U (epigraphPoint 1 x' xN) - U (epigraphPoint 1 x' yN)|
            ≤ |U (epigraphPoint 1 x' xN)| + |U (epigraphPoint 1 x' yN)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hU_bound _ hx_mem) (hU_bound _ hy_mem)
        _ = 2 * 1 := by norm_num
        _ ≤ 2 * |xN - yN| ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_ge zero_le_two
  have hU_nonconst : ∃ x ∈ strictEpigraph Ψ, ∃ y ∈ strictEpigraph Ψ, U x ≠ U y := by
    let x : EuclideanSpace ℝ (Fin 2) := epigraphPoint 1 0 1
    let y : EuclideanSpace ℝ (Fin 2) := epigraphPoint 1 0 3
    have hxE : x ∈ strictEpigraph Ψ := by
      rw [epigraphPoint_mem_strictEpigraph_iff]
      simp [Ψ]
    have hyE : y ∈ strictEpigraph Ψ := by
      rw [epigraphPoint_mem_strictEpigraph_iff]
      simp [Ψ]
    have hx0 : x 0 = 0 := by
      dsimp only [x]
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, epigraphPoint_castSucc]
      rfl
    have hx1 : x 1 = 1 := epigraphPoint_last 1 0 1
    have hy0 : y 0 = 0 := by
      dsimp only [y]
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, epigraphPoint_castSucc]
      rfl
    have hy1 : y 1 = 3 := epigraphPoint_last 1 0 3
    refine ⟨x, hxE, y, hyE, ?_⟩
    simp only [U, hx0, hx1, hy0, hy1]
    norm_num
  obtain ⟨A₁, hA₁, A₂, hA₂, A₃, hA₃, hmain⟩ :=
    main_theorem (n := 1) (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ) :=
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hU_bound y hy⟩
  obtain ⟨h1, h2, ⟨hglob, h3⟩, h4⟩ := hmain hΨ_lip U hU_harm hbdd 2 hU_vert
  exact ⟨Ψ, U, 2, A₁, A₂, A₃, hΨ_lip, hΨ_nonconst, hU_harm, hU_bound, by norm_num, hU_vert,
    hU_nonconst, hA₁, hA₂, hA₃, h1, h2, hglob, h3, h4⟩

end NonVacuityWitness

end Papers.arxiv_2507_14511

end
