module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06857.Defs

/-!
# Confluent, Biconfluent, and Doubly Confluent $q$-Heun Variants (`arXiv:2505.06857v1`)

Formalization of Sections 5.1 and 5.2 of Chihiro Sato and Kouichi Takemura,
*Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11;
`main.tex`, lines 1164–1530); Sections 5.3 and 6 are formalized in
`Papers/arxiv-2505.06857/ClassicalAndIndicialLimits.lean`:

1. **Section 5.1 (Variant equivalences)**: inversion symmetries $x \mapsto x^{-1}$, infinite
   $q$-Pochhammer gauge transformations, and Jacobi $q$-theta gauge transformations relating the
   four confluent $q$-Heun variants, six biconfluent $q$-Heun variants, and four doubly confluent
   $q$-Heun variants to their canonical forms.
2. **Section 5.2 (Newton polygons)**: exact convex-hull Newton polygons for all non-reduced and
   reduced confluent, biconfluent, and doubly confluent $q$-Heun equations.

## Main declarations

* **Section 5.1**: `isQuadQShiftEqOn_cqHE2_invSubst_iff`,
  `exists_isQuadQShiftEqOn_cqHE2_to_cqHE_qPochhammerInf_iff`,
  `isQuadQShiftEqOn_cqHE3_invSubst_iff`, `isQuadQShiftEqOn_cqHE4_invSubst_iff`,
  `exists_isQuadQShiftEqOn_cqHE4_to_cqHE_iff`, `isQuadQShiftEqOn_bqHE3_invSubst_iff`,
  `isQuadQShiftEqOn_bqHE4_invSubst_iff`, `isQuadQShiftEqOn_bqHE6_invSubst_iff`,
  `isQuadQShiftEqOn_bqHE5_to_bqHE_qPochhammerInf_iff`,
  `exists_isQuadQShiftEqOn_bqHE2_to_bqHE_iff`, `isQuadQShiftEqOn_bqHE6_thetaQ_gauge_iff`,
  `isQuadQShiftEqOn_dqHE2_invSubst_iff`, `isQuadQShiftEqOn_dqHE3_invSubst_iff`,
  `isQuadQShiftEqOn_dqHE3_to_dqHE2_qPochhammerInf_iff`, `isQuadQShiftEqOn_dqHE3_to_dqHE_iff`.
* **Section 5.2**: `quadNewtonPolygon_nonReduced_cqHE1`..`4`,
  `quadNewtonPolygon_reduced_cqHE1`..`4`, `quadNewtonPolygon_bqHE1`..`6`,
  `quadNewtonPolygon_nonReduced_dqHE1`..`4`, `quadNewtonPolygon_singlyReduced_beta2_dqHE1`,
  `quadNewtonPolygon_singlyReduced_beta0_dqHE1`, `quadNewtonPolygon_doublyReduced_dqHE1`,
  `quadNewtonPolygon_singlyReduced_beta2_dqHE4`, `quadNewtonPolygon_singlyReduced_beta0_dqHE4`,
  `quadNewtonPolygon_doublyReduced_dqHE4`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus ODE Filter Asymptotics
open scoped Topology

/-! ### Section 5.1: Variant Equivalences for Confluent, Biconfluent, and Doubly Confluent
$q$-Heun Equations -/

section VariantEquivalences

/-! #### Confluent $q$-Heun Variant Equivalences -/

/-- Inversion $x \mapsto x^{-1}$ preserves the confluent $q$-Heun parameter condition from the
second variant to the canonical variant. -/
theorem isConfluentQHeun1_invSubst_of_isConfluentQHeun2 {R : Type*} [CommRing R]
    {α₂ α₀ γ₂ γ₁ γ₀ : R} (h : IsConfluentQHeun2 α₂ α₀ γ₂ γ₁ γ₀) :
    IsConfluentQHeun1 γ₂ γ₁ γ₀ α₀ α₂ := by
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  ring

/-- The second confluent $q$-Heun variant transforms to the canonical confluent $q$-Heun equation
under inversion $x \mapsto x^{-1}$ on any inversion-invariant subset of $K^\times$. -/
theorem isQuadQShiftEqOn_cqHE2_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ q f S ↔
      IsQuadQShiftEqOn γ₀ γ₁ 0 β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff (α₂ := α₂) (α₁ := α₁) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁)
    (β₀ := β₀) (γ₂ := 0) (γ₁ := γ₁) (γ₀ := γ₀) hq hS).symm

/-- Over $\mathbb{C}$, the second confluent $q$-Heun variant transforms to the canonical confluent
$q$-Heun equation via an infinite $q$-Pochhammer gauge $u(x) = (q r x; q)_\infty y(x)$. -/
theorem exists_isQuadQShiftEqOn_cqHE2_to_cqHE_qPochhammerInf_iff
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ q : ℂ} (hc : IsConfluentQHeun2 α₂ α₀ 0 γ₁ γ₀)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∃ r α₁' γ₂' γ₁' : ℂ,
      IsConfluentQHeun1 0 α₁' α₀ γ₂' γ₀ ∧
      ∀ (y : ℂ → ℂ) (S : Set ℂ),
        (∀ x ∈ S, TauCeti.qPochhammerInf (q * r * x) q ≠ 0) →
        (IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ q
            (fun x ↦ TauCeti.qPochhammerInf (q * r * x) q * y x) S ↔
          IsQuadQShiftEqOn 0 α₁' α₀ β₂ β₁ β₀ γ₂' γ₁' γ₀ q y S) := by
  obtain ⟨_, hne⟩ := hc
  have hα₂ : α₂ ≠ 0 := by intro h; simp [h] at hne
  have hα₀ : α₀ ≠ 0 := by intro h; simp [h] at hne
  have hγ₁ : γ₁ ≠ 0 := by intro h; simp [h] at hne
  have hγ₀ : γ₀ ≠ 0 := by intro h; simp [h] at hne
  obtain ⟨s, hs⟩ := Complex.isSquare (α₁ ^ 2 - 4 * α₀ * α₂)
  let w : ℂ := (-α₁ + s) / (2 * α₀)
  let r : ℂ := w / q
  let α₁' : ℂ := α₁ + q * r * α₀
  have hquad : α₀ * (q * r) ^ 2 + α₁ * (q * r) + α₂ = 0 := by
    have hqr : q * r = w := mul_div_cancel₀ w hq0
    rw [hqr]
    dsimp [w]
    field_simp [hα₀]
    linear_combination -hs
  have hα₂_eq : -q * r * α₁' = α₂ := by dsimp [α₁']; linear_combination -hquad
  have hα₁_eq : α₁' - q * r * α₀ = α₁ := by dsimp [α₁']; ring
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hα₂_eq; exact hα₂ hα₂_eq.symm
  have hα₁'0 : α₁' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hα₂_eq; exact hα₂ hα₂_eq.symm
  refine ⟨r, α₁', -r * γ₁, γ₁ - r * γ₀, ⟨rfl, ?_⟩, fun y S hpoch ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα₁'0 hα₀)
      (mul_ne_zero (neg_ne_zero.mpr hr0) hγ₁)) hγ₀
  · have hiff := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
      (α₁ := α₁') (α₀ := α₀) (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
      (γ₁ := γ₁) (γ₀ := γ₀) (r := r) (q := q) hq0 hq1 (y := y) (S := S) hpoch
    rwa [hα₂_eq, hα₁_eq] at hiff

/-- Inversion $x \mapsto x^{-1}$ sends the third confluent $q$-Heun parameter condition to the
canonical confluent $q$-Heun parameter condition. -/
theorem isConfluentQHeun1_invSubst_of_isConfluentQHeun3 {R : Type*} [CommRing R]
    {α₂ α₀ γ₂ γ₁ γ₀ : R} (h : IsConfluentQHeun3 α₂ α₀ γ₂ γ₁ γ₀) :
    IsConfluentQHeun1 γ₀ γ₁ γ₂ α₀ α₂ := by
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  ring

/-- The third confluent $q$-Heun variant transforms to the canonical confluent $q$-Heun equation
under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_cqHE3_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 q f S ↔
      IsQuadQShiftEqOn 0 γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff hq hS).symm

/-- Inversion $x \mapsto x^{-1}$ sends the fourth confluent $q$-Heun parameter condition to the
second confluent $q$-Heun parameter condition. -/
theorem isConfluentQHeun2_invSubst_of_isConfluentQHeun4 {R : Type*} [CommRing R]
    {α₂ α₁ α₀ γ₂ γ₀ : R} (h : IsConfluentQHeun4 α₂ α₁ α₀ γ₂ γ₀) :
    IsConfluentQHeun2 γ₀ γ₂ α₀ α₁ α₂ := by
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  ring

/-- The fourth confluent $q$-Heun variant transforms to the second confluent $q$-Heun variant
under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_cqHE4_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S ↔
      IsQuadQShiftEqOn γ₀ γ₁ γ₂ β₀ β₁ β₂ 0 α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff hq hS).symm

/-- Over $\mathbb{C}$, combining inversion $x \mapsto x^{-1}$ with an infinite $q$-Pochhammer
gauge transforms the fourth confluent $q$-Heun variant into the canonical confluent $q$-Heun
equation. -/
theorem exists_isQuadQShiftEqOn_cqHE4_to_cqHE_iff
    {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : ℂ} (hc : IsConfluentQHeun4 α₂ α₁ 0 γ₂ γ₀)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∃ r α₁' γ₂' γ₁' : ℂ,
      IsConfluentQHeun1 0 α₁' γ₂ γ₂' α₂ ∧
      ∀ (y : ℂ → ℂ) (S : Set ℂ),
        (∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) →
        (∀ x ∈ S, TauCeti.qPochhammerInf (q * r * x) q ≠ 0) →
        (IsQuadQShiftEqOn α₂ α₁ 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ q
            (fun x ↦ TauCeti.qPochhammerInf (q * r * x⁻¹) q * y x⁻¹) S ↔
          IsQuadQShiftEqOn 0 α₁' γ₂ β₀ β₁ β₂ γ₂' γ₁' α₂ q y S) := by
  obtain ⟨r, α₁', γ₂', γ₁', hc1, hgauge⟩ :=
    exists_isQuadQShiftEqOn_cqHE2_to_cqHE_qPochhammerInf_iff
      (β₂ := β₀) (β₁ := β₁) (β₀ := β₂)
      (isConfluentQHeun2_invSubst_of_isConfluentQHeun4 hc) hq0 hq1
  refine ⟨r, α₁', γ₂', γ₁', hc1, fun y S hS hpoch ↦ ?_⟩
  rw [isQuadQShiftEqOn_cqHE4_invSubst_iff hq0 hS]
  simpa only [inv_inv] using hgauge y S hpoch

/-! #### Biconfluent $q$-Heun Variant Equivalences -/

/-- Inversion $x \mapsto x^{-1}$ sends the third biconfluent $q$-Heun parameter condition to the
canonical biconfluent $q$-Heun parameter condition. -/
theorem isBiconfluentQHeun1_invSubst_of_isBiconfluentQHeun3 {R : Type*} [CommRing R]
    {α₂ α₀ β₀ γ₂ γ₁ γ₀ : R} (h : IsBiconfluentQHeun3 α₂ α₀ β₀ γ₂ γ₁ γ₀) :
    IsBiconfluentQHeun1 γ₀ γ₁ γ₂ β₀ α₀ α₂ := by
  refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
  convert h.2.2.2 using 1
  ring

/-- The third biconfluent $q$-Heun variant transforms to the canonical biconfluent $q$-Heun
equation under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_bqHE3_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ α₀ β₂ β₁ β₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ 1 0 0 q f S ↔
      IsQuadQShiftEqOn 0 0 1 β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff hq hS).symm

/-- Inversion $x \mapsto x^{-1}$ sends the fourth biconfluent $q$-Heun parameter condition to the
second biconfluent $q$-Heun parameter condition. -/
theorem isBiconfluentQHeun2_invSubst_of_isBiconfluentQHeun4 {R : Type*} [CommRing R]
    {α₂ α₁ α₀ β₀ γ₂ γ₀ : R} (h : IsBiconfluentQHeun4 α₂ α₁ α₀ β₀ γ₂ γ₀) :
    IsBiconfluentQHeun2 γ₀ γ₂ β₀ α₀ α₁ α₂ := by
  refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
  convert h.2.2.2 using 1
  ring

/-- The fourth biconfluent $q$-Heun variant transforms to the second biconfluent $q$-Heun variant
under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_bqHE4_invSubst_iff {K : Type*} [Field K]
    {β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn 1 0 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S ↔
      IsQuadQShiftEqOn γ₀ γ₁ γ₂ β₀ β₁ β₂ 0 0 1 q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff hq hS).symm

/-- Inversion $x \mapsto x^{-1}$ sends the sixth biconfluent $q$-Heun parameter condition to the
fifth biconfluent $q$-Heun parameter condition. -/
theorem isBiconfluentQHeun5_invSubst_of_isBiconfluentQHeun6 {R : Type*} [CommRing R]
    {α₂ α₁ α₀ β₀ γ₂ γ₁ γ₀ : R} (h : IsBiconfluentQHeun6 α₂ α₁ α₀ β₀ γ₂ γ₁ γ₀) :
    IsBiconfluentQHeun5 γ₀ γ₁ γ₂ β₀ α₀ α₁ α₂ := by
  refine ⟨h.2.1, h.1, ?_⟩
  convert h.2.2 using 1
  ring

/-- The sixth biconfluent $q$-Heun variant transforms to the fifth biconfluent $q$-Heun variant
under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_bqHE6_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ 0 β₂ β₁ β₀ γ₂ γ₁ 0 q f S ↔
      IsQuadQShiftEqOn 0 γ₁ γ₂ β₀ β₁ β₂ 0 α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff hq hS).symm

/-- Over any complete normed field, the fifth biconfluent $q$-Heun variant transforms to the
canonical biconfluent $q$-Heun equation via the infinite $q$-Pochhammer gauge with
$r = -\alpha_1 / (q \alpha_0)$ and rescaling by $\alpha_0^{-1}$. -/
theorem isQuadQShiftEqOn_bqHE5_to_bqHE_qPochhammerInf_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ q : 𝕜} (hc : IsBiconfluentQHeun5 0 α₁ α₀ β₂ 0 γ₁ γ₀)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hpoch : ∀ x ∈ S, TauCeti.qPochhammerInf (q * (-(α₁ / (q * α₀))) * x) q ≠ 0) :
    IsBiconfluentQHeun1 0 0 1 (β₂ / α₀)
        (-(-(α₁ / (q * α₀)) * γ₁) / α₀) (γ₀ / α₀) ∧
      (IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ q
          (fun x ↦ TauCeti.qPochhammerInf (q * (-(α₁ / (q * α₀))) * x) q * y x) S ↔
        IsQuadQShiftEqOn 0 0 1 (β₂ / α₀) (β₁ / α₀) (β₀ / α₀)
          (-(-(α₁ / (q * α₀)) * γ₁) / α₀) ((γ₁ - (-(α₁ / (q * α₀))) * γ₀) / α₀)
          (γ₀ / α₀) q y S) := by
  obtain ⟨_, _, hne⟩ := hc
  have hα₁ : α₁ ≠ 0 := by intro h; simp [h] at hne
  have hα₀ : α₀ ≠ 0 := by intro h; simp [h] at hne
  have hβ₂ : β₂ ≠ 0 := by intro h; simp [h] at hne
  have hγ₁ : γ₁ ≠ 0 := by intro h; simp [h] at hne
  have hγ₀ : γ₀ ≠ 0 := by intro h; simp [h] at hne
  let r : 𝕜 := -(α₁ / (q * α₀))
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα₁ (mul_ne_zero hq0 hα₀))
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (div_ne_zero hβ₂ hα₀)
      (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr0 hγ₁)) hα₀)) (div_ne_zero hγ₀ hα₀)
  · have hiff := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
      (α₁ := (0 : 𝕜)) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
      (γ₁ := γ₁) (γ₀ := γ₀) (r := r) (q := q) hq0 hq1 (y := y) (S := S) hpoch
    have h01 : -q * r * 0 = 0 := by ring
    have h02 : 0 - q * r * α₀ = α₁ := by dsimp [r]; field_simp [hq0, hα₀]; ring
    rw [h01, h02] at hiff
    rw [hiff]
    symm
    rw [← isQuadQShiftEqOn_const_mul_iff hα₀]
    refine iff_of_eq ?_
    dsimp [r]
    congr 1 <;> field_simp [hα₀] <;> ring

/-- Over $\mathbb{C}$, the second biconfluent $q$-Heun variant transforms to the canonical
biconfluent $q$-Heun equation via two infinite $q$-Pochhammer gauges (passing through the fifth
variant). -/
theorem exists_isQuadQShiftEqOn_bqHE2_to_bqHE_iff
    {α₂ α₁ α₀ β₂ β₁ β₀ q : ℂ} (hc : IsBiconfluentQHeun2 α₂ α₀ β₂ 0 0 1)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∃ r₁ r₂ β₂' β₁' β₀' γ₂' γ₁' γ₀' : ℂ,
      IsBiconfluentQHeun1 0 0 1 β₂' γ₂' γ₀' ∧
      ∀ (y : ℂ → ℂ) (S : Set ℂ),
        (∀ x ∈ S, TauCeti.qPochhammerInf (q * r₁ * x) q ≠ 0) →
        (∀ x ∈ S, TauCeti.qPochhammerInf (q * r₂ * x) q ≠ 0) →
        (IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ 0 0 1 q
            (fun x ↦ TauCeti.qPochhammerInf (q * r₁ * x) q *
              (TauCeti.qPochhammerInf (q * r₂ * x) q * y x)) S ↔
          IsQuadQShiftEqOn 0 0 1 β₂' β₁' β₀' γ₂' γ₁' γ₀' q y S) := by
  obtain ⟨_, _, _, hne⟩ := hc
  have hα₂ : α₂ ≠ 0 := by intro h; simp [h] at hne
  have hα₀ : α₀ ≠ 0 := by intro h; simp [h] at hne
  have hβ₂ : β₂ ≠ 0 := by intro h; simp [h] at hne
  obtain ⟨s, hs⟩ := Complex.isSquare (α₁ ^ 2 - 4 * α₀ * α₂)
  let r₁ : ℂ := ((-α₁ + s) / (2 * α₀)) / q
  let α₁' : ℂ := α₁ + q * r₁ * α₀
  have hquad : α₀ * (q * r₁) ^ 2 + α₁ * (q * r₁) + α₂ = 0 := by
    have hqr : q * r₁ = (-α₁ + s) / (2 * α₀) := mul_div_cancel₀ _ hq0
    rw [hqr]; field_simp [hα₀]; linear_combination -hs
  have hα₂_eq : -q * r₁ * α₁' = α₂ := by dsimp [α₁']; linear_combination -hquad
  have hα₁_eq : α₁' - q * r₁ * α₀ = α₁ := by dsimp [α₁']; ring
  have hr₁0 : r₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hα₂_eq; exact hα₂ hα₂_eq.symm
  have hα₁'0 : α₁' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hα₂_eq; exact hα₂ hα₂_eq.symm
  have hc5 : IsBiconfluentQHeun5 0 α₁' α₀ β₂ 0 (-r₁) 1 :=
    ⟨rfl, rfl, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα₁'0 hα₀) hβ₂)
      (neg_ne_zero.mpr hr₁0)) one_ne_zero⟩
  let r₂ : ℂ := -(α₁' / (q * α₀))
  refine ⟨r₁, r₂, β₂ / α₀, β₁ / α₀, β₀ / α₀,
    (-(r₂ * (-r₁))) / α₀, ((-r₁ - r₂ * 1) / α₀), 1 / α₀, ?_, fun y S hp1 hp2 ↦ ?_⟩
  · exact (isQuadQShiftEqOn_bqHE5_to_bqHE_qPochhammerInf_iff (β₁ := 0) (β₀ := 0) hc5 hq0 hq1
      (y := fun _ ↦ 0) (S := ∅) (by simp)).1
  · have h1 := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
      (α₁ := α₁') (α₀ := α₀) (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
      (γ₁ := (0 : ℂ)) (γ₀ := (1 : ℂ)) (r := r₁) (q := q) hq0 hq1
      (y := fun x ↦ TauCeti.qPochhammerInf (q * r₂ * x) q * y x) (S := S) hp1
    have hg0 : (0 : ℂ) - r₁ * 1 = -r₁ := by ring
    have hg2 : -r₁ * (0 : ℂ) = 0 := by ring
    rw [hα₂_eq, hα₁_eq, hg2, hg0] at h1
    exact h1.trans (isQuadQShiftEqOn_bqHE5_to_bqHE_qPochhammerInf_iff hc5 hq0 hq1 (y := y) hp2).2

/-- Jacobi $q$-theta gauge equivalence on the sixth biconfluent $q$-Heun variant: setting
$w(x) = \theta_q(q \alpha x) y(x)$ shifts the $x$ factor from $y(x/q)$ to $q \alpha x$ on
$w(q x)$. -/
theorem isQuadQShiftEqOn_bqHE6_thetaQ_gauge_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ α q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hα : α ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ x ∈ S, x ≠ 0)
    (hne : ∀ x ∈ S, thetaQ q (q * α * x) ≠ 0) :
    IsQuadQShiftEqOn (q * α * α₁) (q * α * α₀) 0 β₂ β₁ β₀ 0 γ₂ γ₁ q
        (fun x ↦ thetaQ q (q * α * x) * y x) S ↔
      IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ (α * γ₂) (α * γ₁) 0 q y S :=
  isQuadQShiftEqOn_thetaQ_gauge_iff hq0 hq1 hα hS hne

/-! #### Doubly Confluent $q$-Heun Variant Equivalences -/

/-- Inversion $x \mapsto x^{-1}$ sends the second doubly confluent $q$-Heun parameter condition to
the canonical doubly confluent $q$-Heun parameter condition. -/
theorem isDoublyConfluentQHeun1_invSubst_of_isDoublyConfluentQHeun2 {R : Type*} [CommRing R]
    {α₂ α₀ γ₂ γ₁ γ₀ : R} (h : IsDoublyConfluentQHeun2 α₂ α₀ γ₂ γ₁ γ₀) :
    IsDoublyConfluentQHeun1 γ₀ γ₁ γ₂ α₀ α₂ := by
  refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
  convert h.2.2.2 using 1
  ring

/-- The second doubly confluent $q$-Heun variant transforms to the canonical doubly confluent
$q$-Heun equation under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_dqHE2_invSubst_iff {K : Type*} [Field K]
    {α₂ α₁ α₀ β₂ β₁ β₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ 0 1 0 q f S ↔
      IsQuadQShiftEqOn 0 1 0 β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff (α₂ := α₂) (α₁ := α₁) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁)
    (β₀ := β₀) (γ₂ := 0) (γ₁ := 1) (γ₀ := 0) hq hS).symm

/-- Inversion $x \mapsto x^{-1}$ preserves the third doubly confluent $q$-Heun parameter
condition ($\alpha_2 = \gamma_0 = 0$). -/
theorem isDoublyConfluentQHeun3_invSubst_of_isDoublyConfluentQHeun3 {R : Type*} [CommRing R]
    {α₂ α₁ α₀ γ₂ γ₁ γ₀ : R} (h : IsDoublyConfluentQHeun3 α₂ α₁ α₀ γ₂ γ₁ γ₀) :
    IsDoublyConfluentQHeun3 γ₀ γ₁ γ₂ α₀ α₁ α₂ := by
  refine ⟨h.2.1, h.1, ?_⟩
  convert h.2.2 using 1
  ring

/-- The third doubly confluent $q$-Heun variant transforms to the fourth doubly confluent
$q$-Heun variant under inversion $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_dqHE3_invSubst_iff {K : Type*} [Field K]
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 q f S ↔
      IsQuadQShiftEqOn 0 γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ 0 q (fun x ↦ f x⁻¹) S :=
  (isQuadQShiftEqOn_invSubst_iff (α₂ := 0) (α₁ := α₁) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁)
    (β₀ := β₀) (γ₂ := γ₂) (γ₁ := γ₁) (γ₀ := 0) hq hS).symm

/-- Over any complete normed field, the third doubly confluent $q$-Heun variant transforms to
the second doubly confluent $q$-Heun variant via the infinite $q$-Pochhammer gauge with
$r = -\gamma_2 / \gamma_1$ and rescaling by $\gamma_1^{-1}$. -/
theorem isQuadQShiftEqOn_dqHE3_to_dqHE2_qPochhammerInf_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ q : 𝕜} (hc : IsDoublyConfluentQHeun3 0 α₁ α₀ γ₂ γ₁ 0)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hpoch : ∀ x ∈ S, TauCeti.qPochhammerInf (q * (-(γ₂ / γ₁)) * x) q ≠ 0) :
    IsDoublyConfluentQHeun2 (q * γ₂ * α₁ / γ₁ ^ 2) (α₀ / γ₁) 0 1 0 ∧
      (IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 q y S ↔
        IsQuadQShiftEqOn (q * γ₂ * α₁ / γ₁ ^ 2) ((α₁ + q * γ₂ * α₀ / γ₁) / γ₁) (α₀ / γ₁)
          (β₂ / γ₁) (β₁ / γ₁) (β₀ / γ₁) 0 1 0 q
          (fun x ↦ TauCeti.qPochhammerInf (q * (-(γ₂ / γ₁)) * x) q * y x) S) := by
  obtain ⟨_, _, hne⟩ := hc
  have hα₁ : α₁ ≠ 0 := by intro h; simp [h] at hne
  have hα₀ : α₀ ≠ 0 := by intro h; simp [h] at hne
  have hγ₂ : γ₂ ≠ 0 := by intro h; simp [h] at hne
  have hγ₁ : γ₁ ≠ 0 := by intro h; simp [h] at hne
  let r : 𝕜 := -(γ₂ / γ₁)
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hq0 hγ₂) hα₁) (pow_ne_zero 2 hγ₁))
      (div_ne_zero hα₀ hγ₁)
  · have hiff := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
      (α₁ := α₁) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
      (γ₁ := γ₁) (γ₀ := (0 : 𝕜)) (r := r) (q := q) hq0 hq1 (y := y) (S := S) hpoch
    have hg2 : -r * γ₁ = γ₂ := by dsimp [r]; field_simp [hγ₁]
    have hg1 : γ₁ - r * 0 = γ₁ := by ring
    rw [hg2, hg1] at hiff
    rw [← hiff]
    symm
    rw [← isQuadQShiftEqOn_const_mul_iff hγ₁]
    refine iff_of_eq ?_
    dsimp [r]
    congr 1 <;> field_simp [hγ₁] <;> ring

/-- Over any complete normed field, composing the infinite $q$-Pochhammer gauge with inversion
$x \mapsto x^{-1}$ transforms the third doubly confluent $q$-Heun variant into the canonical
doubly confluent $q$-Heun equation. -/
theorem isQuadQShiftEqOn_dqHE3_to_dqHE_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ q : 𝕜} (hc : IsDoublyConfluentQHeun3 0 α₁ α₀ γ₂ γ₁ 0)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S)
    (hpoch : ∀ x ∈ S, TauCeti.qPochhammerInf (q * (-(γ₂ / γ₁)) * x) q ≠ 0) :
    IsDoublyConfluentQHeun1 0 1 0 (α₀ / γ₁) (q * γ₂ * α₁ / γ₁ ^ 2) ∧
      (IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 q y S ↔
        IsQuadQShiftEqOn 0 1 0 (β₀ / γ₁) (β₁ / γ₁) (β₂ / γ₁)
          (α₀ / γ₁) ((α₁ + q * γ₂ * α₀ / γ₁) / γ₁) (q * γ₂ * α₁ / γ₁ ^ 2) q
          (fun x ↦ TauCeti.qPochhammerInf (q * (-(γ₂ / γ₁)) * x⁻¹) q * y x⁻¹) S) := by
  obtain ⟨hc2, hiff⟩ := isQuadQShiftEqOn_dqHE3_to_dqHE2_qPochhammerInf_iff hc hq0 hq1 hpoch
  refine ⟨isDoublyConfluentQHeun1_invSubst_of_isDoublyConfluentQHeun2 hc2, ?_⟩
  rw [hiff, isQuadQShiftEqOn_dqHE2_invSubst_iff hq0 hS]

end VariantEquivalences

/-! ### Section 5.2: Newton Polygons of Confluent, Biconfluent, and Doubly Confluent Families -/

section NewtonPolygons

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma mem_hull_mid {V : Set (ℝ × ℝ)} {a b p : ℝ × ℝ}
    (ha : a ∈ V) (hb : b ∈ V) (hp : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) = p) :
    p ∈ convexHull ℝ V := by
  rw [← hp]
  convert convex_convexHull ℝ V (subset_convexHull ℝ V ha) (subset_convexHull ℝ V hb)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) using 1
  ext <;> dsimp <;> ring

private lemma mem_hull_qqh {V : Set (ℝ × ℝ)} {a b c p : ℝ × ℝ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hp : ((a.1 + b.1) / 4 + c.1 / 2, (a.2 + b.2) / 4 + c.2 / 2) = p) :
    p ∈ convexHull ℝ V := by
  have hab : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ convexHull ℝ V :=
    mem_hull_mid ha hb rfl
  rw [← hp]
  convert convex_convexHull ℝ V hab (subset_convexHull ℝ V hc)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) using 1
  ext <;> dsimp <;> ring

private lemma mem_hull_mid_pt (V : Set (ℝ × ℝ)) (a b p : ℝ × ℝ)
    (ha : a ∈ V) (hb : b ∈ V) (hp : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) = p) :
    p ∈ convexHull ℝ V :=
  mem_hull_mid ha hb hp

private lemma mem_hull_qqh_pt (V : Set (ℝ × ℝ)) (a b c p : ℝ × ℝ)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hp : ((a.1 + b.1) / 4 + c.1 / 2, (a.2 + b.2) / 4 + c.2 / 2) = p) :
    p ∈ convexHull ℝ V :=
  mem_hull_qqh ha hb hc hp

omit [IsDomain R] in
private lemma quadNewtonPolygon_eq_of_grid {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (S : Finset (ℤ × ℤ)) {V : Set (ℝ × ℝ)}
    (hSV : ∀ p ∈ S, ((p.1 : ℝ), (p.2 : ℝ)) ∈ V)
    (hV : ∀ v ∈ V, ∃ i j : ℤ, (i = -1 ∨ i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1 ∨ j = 2) ∧
      quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0 ∧ v = ((i : ℝ), (j : ℝ)))
    (hgrid : ∀ i j : ℤ, (i = -1 ∨ i = 0 ∨ i = 1) → (j = 0 ∨ j = 1 ∨ j = 2) → (i, j) ∉ S →
      quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0 → ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ = convexHull ℝ V :=
  quadNewtonPolygon_eq_convexHull_of_subset
    (fun v hv ↦ by
      obtain ⟨i, j, hi, hj, hnz, rfl⟩ := hV v hv
      exact ⟨(i, j), (mem_quadNewtonSupport_iff ..).mpr ⟨hi, hj, hnz⟩, rfl⟩)
    (fun ⟨i, j⟩ hp ↦ by
      obtain ⟨hi, hj, hnz⟩ := (mem_quadNewtonSupport_iff ..).mp hp
      by_cases hij : (i, j) ∈ S
      · exact subset_convexHull ℝ V (hSV (i, j) hij)
      · exact hgrid i j hi hj hij hnz)

private lemma ne_zero_of_mul3 {a b c : R} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  rw [mul_ne_zero_iff, mul_ne_zero_iff] at h; tauto

private lemma ne_zero_of_mul4 {a b c d : R} (h : a * b * c * d ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  rw [mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h; tauto

private lemma ne_zero_of_mul5 {a b c d e : R} (h : a * b * c * d * e ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
  rw [mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h; tauto

omit [IsDomain R] in
private lemma grid9_hull {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R} (V : Set (ℝ × ℝ))
    (h12 : α₂ ≠ 0 → ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (h11 : α₁ ≠ 0 → ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h10 : α₀ ≠ 0 → ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (h01 : β₁ ≠ 0 → ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (hm2 : γ₂ ≠ 0 → ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (hm1 : γ₁ ≠ 0 → ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (hm0 : γ₀ ≠ 0 → ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [quadCoeffAt_one_two, quadCoeffAt_one_one, quadCoeffAt_one_zero,
      quadCoeffAt_zero_two, quadCoeffAt_zero_one, quadCoeffAt_zero_zero,
      quadCoeffAt_neg_one_two, quadCoeffAt_neg_one_one, quadCoeffAt_neg_one_zero,
      Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at hnz ⊢
  · exact hm0 hnz
  · exact hm1 hnz
  · exact hm2 hnz
  · exact h00 hnz
  · exact h01 hnz
  · exact h02 hnz
  · exact h10 hnz
  · exact h11 hnz
  · exact h12 hnz

omit [IsDomain R] in
private lemma hull_leftTri {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R} (V : Set (ℝ × ℝ))
    (hm2 : ((-1 : ℝ), (2 : ℝ)) ∈ V) (hm0 : ((-1 : ℝ), (0 : ℝ)) ∈ V)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ V)
    (h11 : α₁ ≠ 0 → ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt 0 α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun h ↦ absurd rfl h) h11 (fun _ ↦ subset_convexHull ℝ V h10) h02
    (fun _ ↦ mem_hull_mid_pt V (-1, 2) (1, 0) (0, 1) hm2 h10 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (1, 0) (0, 0) hm0 h10 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V hm2)
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (-1, 2) (-1, 1) hm0 hm2 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V hm0) hi hj hnz

omit [IsDomain R] in
private lemma hull_rightTri {α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ : R} (V : Set (ℝ × ℝ))
    (hm0 : ((-1 : ℝ), (0 : ℝ)) ∈ V) (h12 : ((1 : ℝ), (2 : ℝ)) ∈ V)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ V)
    (hm1 : γ₁ ≠ 0 → ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun _ ↦ subset_convexHull ℝ V h12)
    (fun _ ↦ mem_hull_mid_pt V (1, 0) (1, 2) (1, 1) h10 h12 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V h10) h02
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (1, 2) (0, 1) hm0 h12 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (1, 0) (0, 0) hm0 h10 (by norm_num))
    (fun h ↦ absurd rfl h) hm1 (fun _ ↦ subset_convexHull ℝ V hm0) hi hj hnz

omit [IsDomain R] in
private lemma hull_upperRightTri {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ : R} (V : Set (ℝ × ℝ))
    (hm2 : ((-1 : ℝ), (2 : ℝ)) ∈ V) (h12 : ((1 : ℝ), (2 : ℝ)) ∈ V)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ V)
    (hm1 : γ₁ ≠ 0 → ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun _ ↦ subset_convexHull ℝ V h12)
    (fun _ ↦ mem_hull_mid_pt V (1, 0) (1, 2) (1, 1) h10 h12 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V h10)
    (fun _ ↦ mem_hull_mid_pt V (-1, 2) (1, 2) (0, 2) hm2 h12 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 2) (1, 0) (0, 1) hm2 h10 (by norm_num))
    h00 (fun _ ↦ subset_convexHull ℝ V hm2) hm1 (fun h ↦ absurd rfl h) hi hj hnz

omit [IsDomain R] in
private lemma hull_upperLeftTri {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R} (V : Set (ℝ × ℝ))
    (hm2 : ((-1 : ℝ), (2 : ℝ)) ∈ V) (hm0 : ((-1 : ℝ), (0 : ℝ)) ∈ V)
    (h12 : ((1 : ℝ), (2 : ℝ)) ∈ V)
    (h11 : α₁ ≠ 0 → ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt α₂ α₁ 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun _ ↦ subset_convexHull ℝ V h12) h11 (fun h ↦ absurd rfl h)
    (fun _ ↦ mem_hull_mid_pt V (-1, 2) (1, 2) (0, 2) hm2 h12 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (1, 2) (0, 1) hm0 h12 (by norm_num))
    h00 (fun _ ↦ subset_convexHull ℝ V hm2)
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (-1, 2) (-1, 1) hm0 hm2 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V hm0) hi hj hnz

omit [IsDomain R] in
private lemma hull_qqhTri {β₂ β₀ : R} (β₁ γ₂ γ₁ γ₀ : R) (V : Set (ℝ × ℝ))
    (hm2 : ((-1 : ℝ), (2 : ℝ)) ∈ V) (hm0 : ((-1 : ℝ), (0 : ℝ)) ∈ V)
    (h11 : ((1 : ℝ), (1 : ℝ)) ∈ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt 0 1 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull ℝ V h11)
    (fun h ↦ absurd rfl h) h02
    (fun _ ↦ mem_hull_qqh_pt V (-1, 2) (-1, 0) (1, 1) (0, 1) hm2 hm0 h11 (by norm_num))
    h00 (fun _ ↦ subset_convexHull ℝ V hm2)
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (-1, 2) (-1, 1) hm0 hm2 (by norm_num))
    (fun _ ↦ subset_convexHull ℝ V hm0) hi hj hnz

/-! #### Non-Reduced and Reduced Confluent $q$-Heun Newton Polygons -/

/-- Newton polygon of the non-reduced canonical confluent $q$-Heun equation ($\alpha_2 = 0$,
$\beta_2 \neq 0$, $\alpha_1 \alpha_0 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_cqHE1 {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsNonReducedConfluentQHeun1 0 α₁ α₀ β₂ γ₂ γ₀) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 2), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, hβ₂⟩ := h
  obtain ⟨hα₁, hα₀, hγ₂, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 2), (1, 1), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_leftTri {(-1, 2), (-1, 0), (0, 2), (1, 1), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the non-reduced second confluent $q$-Heun variant ($\gamma_2 = 0$,
$\beta_2 \neq 0$, $\alpha_2 \alpha_0 \gamma_1 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_cqHE2 {α₂ α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ : R}
    (h : IsConfluentQHeun2 α₂ α₀ 0 γ₁ γ₀ ∧ β₂ ≠ 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ (0 : R) γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, hβ₂⟩ := h
  obtain ⟨hα₂, hα₀, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_rightTri {(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the non-reduced third confluent $q$-Heun variant ($\gamma_0 = 0$,
$\beta_0 \neq 0$, $\alpha_2 \alpha_0 \gamma_2 \gamma_1 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_cqHE3 {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ : R}
    (h : IsConfluentQHeun3 α₂ α₀ γ₂ γ₁ 0 ∧ β₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ (0 : R) =
      convexHull ℝ ({(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, hβ₀⟩ := h
  obtain ⟨hα₂, hα₀, hγ₂, hγ₁⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperRightTri {(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the non-reduced fourth confluent $q$-Heun variant ($\alpha_0 = 0$,
$\beta_0 \neq 0$, $\alpha_2 \alpha_1 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_cqHE4 {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsConfluentQHeun4 α₂ α₁ 0 γ₂ γ₀ ∧ β₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ (0 : R) β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, hβ₀⟩ := h
  obtain ⟨hα₂, hα₁, hγ₂, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperLeftTri {(-1, 2), (-1, 0), (0, 0), (1, 2), (1, 1)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-- Newton polygon of the reduced canonical confluent $q$-Heun equation ($\alpha_2 = \beta_2 = 0$,
$\alpha_1 \alpha_0 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_reduced_cqHE1 {α₁ α₀ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsReducedConfluentQHeun1 0 α₁ α₀ 0 γ₂ γ₀) :
    quadNewtonPolygon (0 : R) α₁ α₀ 0 β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, _⟩ := h
  obtain ⟨hα₁, hα₀, hγ₂, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (1, 1), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_leftTri {(-1, 2), (-1, 0), (1, 1), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the reduced second confluent $q$-Heun variant ($\gamma_2 = \beta_2 = 0$,
$\alpha_2 \alpha_0 \gamma_1 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_reduced_cqHE2 {α₂ α₁ α₀ β₁ β₀ γ₁ γ₀ : R}
    (h : IsReducedConfluentQHeun2 α₂ α₀ 0 0 γ₁ γ₀) :
    quadNewtonPolygon α₂ α₁ α₀ (0 : R) β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, _⟩ := h
  obtain ⟨hα₂, hα₀, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_rightTri {(-1, 1), (-1, 0), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the reduced third confluent $q$-Heun variant ($\gamma_0 = \beta_0 = 0$,
$\alpha_2 \alpha_0 \gamma_2 \gamma_1 \neq 0$). -/
theorem quadNewtonPolygon_reduced_cqHE3 {α₂ α₁ α₀ β₂ β₁ γ₂ γ₁ : R}
    (h : IsReducedConfluentQHeun3 α₂ α₀ 0 γ₂ γ₁ 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ (0 : R) γ₂ γ₁ 0 =
      convexHull ℝ ({(-1, 2), (-1, 1), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, _⟩ := h
  obtain ⟨hα₂, hα₀, hγ₂, hγ₁⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 1), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperRightTri {(-1, 2), (-1, 1), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the reduced fourth confluent $q$-Heun variant ($\alpha_0 = \beta_0 = 0$,
$\alpha_2 \alpha_1 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_reduced_cqHE4 {α₂ α₁ β₂ β₁ γ₂ γ₁ γ₀ : R}
    (h : IsReducedConfluentQHeun4 α₂ α₁ 0 0 γ₂ γ₀) :
    quadNewtonPolygon α₂ α₁ (0 : R) β₂ β₁ 0 γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, hne⟩, _⟩ := h
  obtain ⟨hα₂, hα₁, hγ₂, hγ₀⟩ := ne_zero_of_mul4 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperLeftTri {(-1, 2), (-1, 0), (1, 2), (1, 1)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-! #### Biconfluent $q$-Heun Newton Polygons -/

/-- Newton polygon of the canonical biconfluent $q$-Heun equation ($\alpha_2 = \alpha_1 = 0$,
$\alpha_0 = 1$, $\beta_2 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_bqHE1 {β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsBiconfluentQHeun1 (0 : R) 0 1 β₂ γ₂ γ₀) :
    quadNewtonPolygon (0 : R) 0 1 β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, _, hne⟩ := h
  obtain ⟨hβ₂, hγ₂, hγ₀⟩ := ne_zero_of_mul3 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_leftTri {(-1, 2), (-1, 0), (0, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simp, by simp⟩

/-- Newton polygon of the second biconfluent $q$-Heun variant ($\gamma_2 = \gamma_1 = 0$,
$\gamma_0 = 1$, $\alpha_2 \alpha_0 \beta_2 \neq 0$). -/
theorem quadNewtonPolygon_bqHE2 {α₂ α₁ α₀ β₂ β₁ β₀ : R}
    (h : IsBiconfluentQHeun2 α₂ α₀ β₂ (0 : R) 0 1) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ (0 : R) 0 1 =
      convexHull ℝ ({(-1, 0), (0, 2), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, _, hne⟩ := h
  obtain ⟨hα₂, hα₀, hβ₂⟩ := ne_zero_of_mul3 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 0), (0, 2), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_rightTri {(-1, 0), (0, 2), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simp, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the third biconfluent $q$-Heun variant ($\gamma_2 = 1$,
$\gamma_1 = \gamma_0 = 0$, $\alpha_2 \alpha_0 \beta_0 \neq 0$). -/
theorem quadNewtonPolygon_bqHE3 {α₂ α₁ α₀ β₂ β₁ β₀ : R}
    (h : IsBiconfluentQHeun3 α₂ α₀ β₀ (1 : R) 0 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ (1 : R) 0 0 =
      convexHull ℝ ({(-1, 2), (0, 0), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, _, hne⟩ := h
  obtain ⟨hα₂, hα₀, hβ₀⟩ := ne_zero_of_mul3 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (0, 0), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperRightTri {(-1, 2), (0, 0), (1, 2), (1, 0)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simp, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the fourth biconfluent $q$-Heun variant ($\alpha_2 = 1$,
$\alpha_1 = \alpha_0 = 0$, $\beta_0 \gamma_2 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_bqHE4 {β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsBiconfluentQHeun4 (1 : R) 0 0 β₀ γ₂ γ₀) :
    quadNewtonPolygon (1 : R) 0 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, _, hne⟩ := h
  obtain ⟨hβ₀, hγ₂, hγ₀⟩ := ne_zero_of_mul3 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 0), (1, 2)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperLeftTri {(-1, 2), (-1, 0), (0, 0), (1, 2)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simp, by simp⟩

omit [IsDomain R] in
private lemma hull_midStrip {α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ : R} (V : Set (ℝ × ℝ))
    (hm1 : ((-1 : ℝ), (1 : ℝ)) ∈ V) (hm0 : ((-1 : ℝ), (0 : ℝ)) ∈ V)
    (h11 : ((1 : ℝ), (1 : ℝ)) ∈ V) (h10 : ((1 : ℝ), (0 : ℝ)) ∈ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt 0 α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull ℝ V h11)
    (fun _ ↦ subset_convexHull ℝ V h10) h02
    (fun _ ↦ mem_hull_mid_pt V (-1, 1) (1, 1) (0, 1) hm1 h11 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 0) (1, 0) (0, 0) hm0 h10 (by norm_num))
    (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull ℝ V hm1)
    (fun _ ↦ subset_convexHull ℝ V hm0) hi hj hnz

omit [IsDomain R] in
private lemma hull_upperStrip {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ : R} (V : Set (ℝ × ℝ))
    (hm2 : ((-1 : ℝ), (2 : ℝ)) ∈ V) (hm1 : ((-1 : ℝ), (1 : ℝ)) ∈ V)
    (h12 : ((1 : ℝ), (2 : ℝ)) ∈ V) (h11 : ((1 : ℝ), (1 : ℝ)) ∈ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    {i j : ℤ} (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hnz : quadCoeffAt α₂ α₁ 0 β₂ β₁ β₀ γ₂ γ₁ 0 i j ≠ 0) :
    ((i : ℝ), (j : ℝ)) ∈ convexHull ℝ V :=
  grid9_hull V (fun _ ↦ subset_convexHull ℝ V h12) (fun _ ↦ subset_convexHull ℝ V h11)
    (fun h ↦ absurd rfl h)
    (fun _ ↦ mem_hull_mid_pt V (-1, 2) (1, 2) (0, 2) hm2 h12 (by norm_num))
    (fun _ ↦ mem_hull_mid_pt V (-1, 1) (1, 1) (0, 1) hm1 h11 (by norm_num))
    h00 (fun _ ↦ subset_convexHull ℝ V hm2) (fun _ ↦ subset_convexHull ℝ V hm1)
    (fun h ↦ absurd rfl h) hi hj hnz

/-- Newton polygon of the fifth biconfluent $q$-Heun variant ($\alpha_2 = \gamma_2 = 0$,
$\alpha_1 \alpha_0 \beta_2 \gamma_1 \gamma_0 \neq 0$). -/
theorem quadNewtonPolygon_bqHE5 {α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ : R}
    (h : IsBiconfluentQHeun5 (0 : R) α₁ α₀ β₂ 0 γ₁ γ₀) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (0, 2), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, hne⟩ := h
  obtain ⟨hα₁, hα₀, hβ₂, hγ₁, hγ₀⟩ := ne_zero_of_mul5 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (0, 2), (1, 1), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_midStrip {(-1, 1), (-1, 0), (0, 2), (1, 1), (1, 0)}
        (by simp) (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the sixth biconfluent $q$-Heun variant ($\alpha_0 = \gamma_0 = 0$,
$\alpha_2 \alpha_1 \beta_0 \gamma_2 \gamma_1 \neq 0$). -/
theorem quadNewtonPolygon_bqHE6 {α₂ α₁ β₂ β₁ β₀ γ₂ γ₁ : R}
    (h : IsBiconfluentQHeun6 α₂ α₁ (0 : R) β₀ γ₂ γ₁ 0) :
    quadNewtonPolygon α₂ α₁ (0 : R) β₂ β₁ β₀ γ₂ γ₁ 0 =
      convexHull ℝ ({(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, hne⟩ := h
  obtain ⟨hα₂, hα₁, hβ₀, hγ₂, hγ₁⟩ := ne_zero_of_mul5 hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_upperStrip {(-1, 2), (-1, 1), (0, 0), (1, 2), (1, 1)}
        (by simp) (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-! #### Doubly Confluent $q$-Heun Newton Polygons -/

/-- Newton polygon of the non-reduced canonical doubly confluent $q$-Heun equation
($\alpha_2 = \alpha_0 = 0$, $\alpha_1 = 1$, $\gamma_2 \gamma_0 \neq 0$, $\beta_2 \neq 0$,
$\beta_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_dqHE1 {β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsNonReducedDoublyConfluentQHeun1 (0 : R) 1 0 β₂ β₀ γ₂ γ₀) :
    quadNewtonPolygon (0 : R) 1 0 β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 2), (0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, _, hne⟩, hβ₂, hβ₀⟩ := h
  obtain ⟨hγ₂, hγ₀⟩ := mul_ne_zero_iff.mp hne
  let V : Set (ℝ × ℝ) := {(-1, 2), (-1, 0), (0, 2), (0, 0), (1, 1)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 2), (0, 0), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (0, 0) (0, 2) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (-1, 0) (-1, 2) (-1, 1)
          (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp, by simp⟩

/-- Newton polygon of the non-reduced second doubly confluent $q$-Heun variant
($\gamma_2 = \gamma_0 = 0$, $\gamma_1 = 1$, $\alpha_2 \alpha_0 \neq 0$, $\beta_2 \neq 0$,
$\beta_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_dqHE2 {α₂ α₁ α₀ β₂ β₁ β₀ : R}
    (h : IsDoublyConfluentQHeun2 α₂ α₀ (0 : R) 1 0 ∧ β₂ ≠ 0 ∧ β₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ (0 : R) 1 0 =
      convexHull ℝ ({(-1, 1), (0, 2), (0, 0), (1, 2), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, _, hne⟩, hβ₂, hβ₀⟩ := h
  obtain ⟨hα₂, hα₀⟩ := mul_ne_zero_iff.mp hne
  let V : Set (ℝ × ℝ) := {(-1, 1), (0, 2), (0, 0), (1, 2), (1, 0)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (0, 2), (0, 0), (1, 2), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (1, 0) (1, 2) (1, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (0, 0) (0, 2) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simp, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the non-reduced third doubly confluent $q$-Heun variant
($\alpha_2 = \gamma_0 = 0$, $\alpha_1 \alpha_0 \gamma_2 \gamma_1 \neq 0$, $\beta_2 \neq 0$,
$\beta_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_dqHE3 {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ : R}
    (h : IsDoublyConfluentQHeun3 (0 : R) α₁ α₀ γ₂ γ₁ 0 ∧ β₂ ≠ 0 ∧ β₀ ≠ 0) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ (0 : R) =
      convexHull ℝ ({(-1, 2), (-1, 1), (0, 2), (0, 0), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, hne⟩, hβ₂, hβ₀⟩ := h
  obtain ⟨hα₁, hα₀, hγ₂, hγ₁⟩ := ne_zero_of_mul4 hne
  let V : Set (ℝ × ℝ) := {(-1, 2), (-1, 1), (0, 2), (0, 0), (1, 1), (1, 0)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 1), (0, 2), (0, 0), (1, 1), (1, 0)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (0, 0) (0, 2) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨1, 0, Or.inr (Or.inr rfl), Or.inl rfl, by simpa, by simp⟩

/-- Newton polygon of the non-reduced fourth doubly confluent $q$-Heun variant
($\alpha_0 = \gamma_2 = 0$, $\alpha_2 \alpha_1 \gamma_1 \gamma_0 \neq 0$, $\beta_2 \neq 0$,
$\beta_0 \neq 0$). -/
theorem quadNewtonPolygon_nonReduced_dqHE4 {α₂ α₁ β₂ β₁ β₀ γ₁ γ₀ : R}
    (h : IsDoublyConfluentQHeun4 α₂ α₁ (0 : R) 0 γ₁ γ₀ ∧ β₂ ≠ 0 ∧ β₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ (0 : R) β₂ β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (0, 2), (0, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, hne⟩, hβ₂, hβ₀⟩ := h
  obtain ⟨hα₂, hα₁, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  let V : Set (ℝ × ℝ) := {(-1, 1), (-1, 0), (0, 2), (0, 0), (1, 2), (1, 1)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (0, 2), (0, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (0, 0) (0, 2) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-- Newton polygon of the singly-reduced canonical doubly confluent $q$-Heun equation with
$\beta_2 = 0$ and $\beta_0 \neq 0$. -/
theorem quadNewtonPolygon_singlyReduced_beta2_dqHE1 {β₁ β₀ γ₂ γ₁ γ₀ : R}
    (h : IsReducedDoublyConfluentQHeun1 (0 : R) 1 0 0 β₀ γ₂ γ₀) (hβ₀ : β₀ ≠ 0) :
    quadNewtonPolygon (0 : R) 1 0 0 β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, _, hne⟩, _⟩ := h
  obtain ⟨hγ₂, hγ₀⟩ := mul_ne_zero_iff.mp hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 0), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_qqhTri β₁ γ₂ γ₁ γ₀ {(-1, 2), (-1, 0), (0, 0), (1, 1)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun _ ↦ subset_convexHull _ _ (by simp)) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp, by simp⟩

/-- Newton polygon of the singly-reduced canonical doubly confluent $q$-Heun equation with
$\beta_2 \neq 0$ and $\beta_0 = 0$. -/
theorem quadNewtonPolygon_singlyReduced_beta0_dqHE1 {β₂ β₁ γ₂ γ₁ γ₀ : R}
    (h : IsReducedDoublyConfluentQHeun1 (0 : R) 1 0 β₂ 0 γ₂ γ₀) (hβ₂ : β₂ ≠ 0) :
    quadNewtonPolygon (0 : R) 1 0 β₂ β₁ (0 : R) γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (0, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, _, hne⟩, _⟩ := h
  obtain ⟨hγ₂, hγ₀⟩ := mul_ne_zero_iff.mp hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (0, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_qqhTri β₁ γ₂ γ₁ γ₀ {(-1, 2), (-1, 0), (0, 2), (1, 1)} (by simp) (by simp) (by simp)
        (fun _ ↦ subset_convexHull _ _ (by simp)) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp, by simp⟩

/-- Newton polygon of the doubly-reduced canonical doubly confluent $q$-Heun equation
($\beta_2 = \beta_0 = 0$). -/
theorem quadNewtonPolygon_doublyReduced_dqHE1 {β₁ γ₂ γ₁ γ₀ : R}
    (h : IsDoublyReducedDoublyConfluentQHeun1 (0 : R) 1 0 0 0 γ₂ γ₀) :
    quadNewtonPolygon (0 : R) 1 0 0 β₁ (0 : R) γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 2), (-1, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨⟨_, _, _, hne⟩, _, _⟩ := h
  obtain ⟨hγ₂, hγ₀⟩ := mul_ne_zero_iff.mp hne
  refine quadNewtonPolygon_eq_of_grid {(-1, 2), (-1, 0), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      hull_qqhTri β₁ γ₂ γ₁ γ₀ {(-1, 2), (-1, 0), (1, 1)} (by simp) (by simp) (by simp)
        (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) hi hj
  rintro v (rfl | rfl | rfl)
  · exact ⟨-1, 2, Or.inl rfl, Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp, by simp⟩

/-- Newton polygon of the singly-reduced fourth doubly confluent $q$-Heun variant with
$\beta_2 = 0$ and $\beta_0 \neq 0$. -/
theorem quadNewtonPolygon_singlyReduced_beta2_dqHE4 {α₂ α₁ β₁ β₀ γ₁ γ₀ : R}
    (h : IsDoublyConfluentQHeun4 α₂ α₁ (0 : R) 0 γ₁ γ₀) (hβ₀ : β₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ (0 : R) 0 β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (0, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, hne⟩ := h
  obtain ⟨hα₂, hα₁, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  let V : Set (ℝ × ℝ) := {(-1, 1), (-1, 0), (0, 0), (1, 2), (1, 1)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (0, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
        (fun _ ↦ mem_hull_mid_pt V (-1, 1) (1, 1) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl), Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-- Newton polygon of the singly-reduced fourth doubly confluent $q$-Heun variant with
$\beta_2 \neq 0$ and $\beta_0 = 0$. -/
theorem quadNewtonPolygon_singlyReduced_beta0_dqHE4 {α₂ α₁ β₂ β₁ γ₁ γ₀ : R}
    (h : IsDoublyConfluentQHeun4 α₂ α₁ (0 : R) 0 γ₁ γ₀) (hβ₂ : β₂ ≠ 0) :
    quadNewtonPolygon α₂ α₁ (0 : R) β₂ β₁ (0 : R) 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, hne⟩ := h
  obtain ⟨hα₂, hα₁, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  let V : Set (ℝ × ℝ) := {(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 1)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (0, 2), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ mem_hull_mid_pt V (-1, 1) (1, 1) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) hi hj
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨0, 2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

/-- Newton polygon of the doubly-reduced fourth doubly confluent $q$-Heun variant
($\beta_2 = \beta_0 = 0$). -/
theorem quadNewtonPolygon_doublyReduced_dqHE4 {α₂ α₁ β₁ γ₁ γ₀ : R}
    (h : IsDoublyConfluentQHeun4 α₂ α₁ (0 : R) 0 γ₁ γ₀) :
    quadNewtonPolygon α₂ α₁ (0 : R) 0 β₁ (0 : R) 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 1), (-1, 0), (1, 2), (1, 1)} : Set (ℝ × ℝ)) := by
  obtain ⟨_, _, hne⟩ := h
  obtain ⟨hα₂, hα₁, hγ₁, hγ₀⟩ := ne_zero_of_mul4 hne
  let V : Set (ℝ × ℝ) := {(-1, 1), (-1, 0), (1, 2), (1, 1)}
  refine quadNewtonPolygon_eq_of_grid {(-1, 1), (-1, 0), (1, 2), (1, 1)}
    (fun p hp ↦ by fin_cases hp <;> simp) ?_ fun i j hi hj _ ↦
      grid9_hull V
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
        (fun _ ↦ mem_hull_mid_pt V (-1, 1) (1, 1) (0, 1) (by simp [V]) (by simp [V]) (by norm_num))
        (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
        (fun _ ↦ subset_convexHull _ _ (by simp [V]))
        (fun _ ↦ subset_convexHull _ _ (by simp [V])) hi hj
  rintro v (rfl | rfl | rfl | rfl)
  · exact ⟨-1, 1, Or.inl rfl, Or.inr (Or.inl rfl), by simpa, by simp⟩
  · exact ⟨-1, 0, Or.inl rfl, Or.inl rfl, by simpa, by simp⟩
  · exact ⟨1, 2, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa, by simp⟩
  · exact ⟨1, 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa, by simp⟩

end NewtonPolygons


end Papers.arxiv_2505_06857
