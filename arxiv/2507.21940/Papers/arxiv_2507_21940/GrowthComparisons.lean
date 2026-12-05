module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.GrowthRates


/-!
# Growth Rate Comparisons and Strong Dichotomies

Discrete and continuous faster/slower growth rate comparison relations ($\mu \gg \omega$ and
$\omega \ll \mu$), verification of the canonical growth rate hierarchy
$p \ll \exp \ll q \ll c$, general irreflexivity/asymmetry of $\ll$, Barreira–Valls strong
$\mu$-dichotomy equivalences, and connected-resolvent projector constancy.

## Main declarations

- Faster/slower growth rate comparisons (`IsDiscreteFaster`, `IsDiscreteSlower`, `IsContFaster`,
  `IsContSlower`), positive-exponent characterizations (`isDiscreteFaster_iff_pos`,
  `isContFaster_iff_pos`), transitivity (`IsDiscreteFaster.trans`, `IsContFaster.trans`),
  irreflexivity (`IsTwoSidedDiscreteGrowthRate.not_isDiscreteFaster_self`,
  `IsContGrowthRate.not_isContFaster_self`), and asymmetry (`IsDiscreteFaster.asymm`,
  `IsContFaster.asymm`).
- Canonical growth rate hierarchy (`isContFaster_quad_exp`, `isContFaster_cube_quad`,
  `isContFaster_exp_poly`, `isContFaster_chain`, `isDiscreteFaster_quad_exp`,
  `isDiscreteFaster_cube_quad`, `isDiscreteFaster_exp_poly`, `isDiscreteFaster_chain`).
- Discrete and continuous uniform strong $\mu$-dichotomy (`HasDiscreteZStrongMuDichotomyWith`,
  `HasDiscreteZStrongMuDichotomy`, `HasContUniformStrongMuDichotomyWith`,
  `HasContUniformStrongMuDichotomy`), equivalence with dichotomy plus bounded growth
  (`hasDiscreteZStrongMuDichotomy_iff_of_diag`, `hasDiscreteZStrongMuDichotomy_iff_evol`,
  `hasContUniformStrongMuDichotomy_iff_of_diag`, `hasContUniformStrongMuDichotomy_iff_evol`),
  and benchmark witness `scalarRateEvol_hasContUniformStrongMuDichotomy`.
- Connected-resolvent constancy helper `discreteZResolventProj_eq_on_connected` on arbitrary real
  normed spaces.

## Source correspondence

Corresponds to Section 3 (`manuscript.tex`, lines 420–611 and Remark `\ref{907}` at
lines 735–742) of `arXiv:2507.21940` (`manuscript.tex`):

- Def. `\ref{901}` (`manuscript.tex:424-431`): `IsDiscreteFaster`, `IsDiscreteSlower`,
  `IsContFaster`, `IsContSlower`.
- Lem. `\ref{4}` (`manuscript.tex:435-445`): `isDiscreteFaster_iff_pos`, `isContFaster_iff_pos`.
- Ex. `\ref{quadratic}`, `\ref{cubic}`, `\ref{poli}`, Rem. `\ref{807}`
  (`manuscript.tex:449-611`): `isDiscreteFaster_quad_exp`, `isDiscreteFaster_cube_quad`,
  `isDiscreteFaster_exp_poly`, `isDiscreteFaster_chain`, `isContFaster_quad_exp`,
  `isContFaster_cube_quad`, `isContFaster_exp_poly`, `isContFaster_chain`,
  `IsDiscreteFaster.trans`, `IsContFaster.trans`.
- Rem. `\ref{907}` (`manuscript.tex:735-742`): `HasDiscreteZStrongMuDichotomyWith`,
  `HasDiscreteZStrongMuDichotomy`, `HasContUniformStrongMuDichotomyWith`,
  `HasContUniformStrongMuDichotomy`, `hasDiscreteZStrongMuDichotomy_iff_of_diag`,
  `hasDiscreteZStrongMuDichotomy_iff_evol`, `hasContUniformStrongMuDichotomy_iff_of_diag`,
  `hasContUniformStrongMuDichotomy_iff_evol`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Faster and slower comparison relations -/

section GrowthComparisonsDef

/-- Discrete faster comparison `μ ≫ ω`: for all `α, α' < 0`, there exists `M ≥ 1` such that
`(μ k / μ n)^α ≤ M * (ω k / ω n)^α'` for all `n ≤ k`. -/
def IsDiscreteFaster (μ ω : ℤ → ℝ) : Prop :=
  ∀ α α' : ℝ, α < 0 → α' < 0 →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
      (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α'

lemma isDiscreteFaster_def (μ ω : ℤ → ℝ) :
    IsDiscreteFaster μ ω =
      (∀ α α' : ℝ, α < 0 → α' < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
          (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α') := rfl

@[simp, grind =]
lemma isDiscreteFaster_iff {μ ω : ℤ → ℝ} :
    IsDiscreteFaster μ ω ↔
      ∀ α α' : ℝ, α < 0 → α' < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
          (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α' := Iff.rfl

/-- Discrete slower comparison `ω ≪ μ`, defined as `IsDiscreteFaster μ ω`. -/
def IsDiscreteSlower (ω μ : ℤ → ℝ) : Prop :=
  IsDiscreteFaster μ ω

lemma isDiscreteSlower_def (ω μ : ℤ → ℝ) :
    IsDiscreteSlower ω μ = IsDiscreteFaster μ ω := rfl

@[simp, grind =]
lemma isDiscreteSlower_iff {ω μ : ℤ → ℝ} :
    IsDiscreteSlower ω μ ↔ IsDiscreteFaster μ ω := Iff.rfl

/-- Continuous faster comparison `μ ≫ ω`: for all `α, α' < 0`, there exists `M ≥ 1` such that
`(μ t / μ s)^α ≤ M * (ω t / ω s)^α'` for all `s ≤ t`. -/
def IsContFaster (μ ω : ℝ → ℝ) : Prop :=
  ∀ α α' : ℝ, α < 0 → α' < 0 →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
      (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α'

lemma isContFaster_def (μ ω : ℝ → ℝ) :
    IsContFaster μ ω =
      (∀ α α' : ℝ, α < 0 → α' < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
          (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α') := rfl

@[simp, grind =]
lemma isContFaster_iff {μ ω : ℝ → ℝ} :
    IsContFaster μ ω ↔
      ∀ α α' : ℝ, α < 0 → α' < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
          (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α' := Iff.rfl

/-- Continuous slower comparison `ω ≪ μ`, defined as `IsContFaster μ ω`. -/
def IsContSlower (ω μ : ℝ → ℝ) : Prop :=
  IsContFaster μ ω

lemma isContSlower_def (ω μ : ℝ → ℝ) :
    IsContSlower ω μ = IsContFaster μ ω := rfl

@[simp, grind =]
lemma isContSlower_iff {ω μ : ℝ → ℝ} :
    IsContSlower ω μ ↔ IsContFaster μ ω := Iff.rfl

private lemma div_rpow_eq_symm_neg {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p = (b / a) ^ (-p) := by
  have hba : 0 ≤ b / a := (_root_.div_pos hb ha).le
  rw [← inv_div b a, Real.inv_rpow hba, ← Real.rpow_neg hba]

/-- Positive-exponent characterization of `IsDiscreteFaster` on `k ≤ n` for two-sided discrete
growth rates. -/
theorem isDiscreteFaster_iff_pos {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteFaster μ ω ↔
      ∀ β β' : ℝ, 0 < β → 0 < β' →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, k ≤ n →
          (μ k / μ n) ^ β ≤ M * (ω k / ω n) ^ β' := by
  constructor
  · intro h β β' hβ hβ'
    obtain ⟨M, hM, hbd⟩ := h (-β) (-β') (neg_lt_zero.mpr hβ) (neg_lt_zero.mpr hβ')
    refine ⟨M, hM, fun k n hkn ↦ ?_⟩
    rw [div_rpow_eq_symm_neg (hμ.pos k) (hμ.pos n),
      div_rpow_eq_symm_neg (hω.pos k) (hω.pos n)]
    exact hbd n k hkn
  · intro h α α' hα hα'
    obtain ⟨M, hM, hbd⟩ := h (-α) (-α') (neg_pos.mpr hα) (neg_pos.mpr hα')
    refine ⟨M, hM, fun k n hnk ↦ ?_⟩
    rw [div_rpow_eq_symm_neg (hμ.pos k) (hμ.pos n),
      div_rpow_eq_symm_neg (hω.pos k) (hω.pos n)]
    exact hbd n k hnk

/-- Positive-exponent characterization of `IsContFaster` on `t ≤ s` for continuous growth
rates. -/
theorem isContFaster_iff_pos {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContFaster μ ω ↔
      ∀ β β' : ℝ, 0 < β → 0 < β' →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, t ≤ s →
          (μ t / μ s) ^ β ≤ M * (ω t / ω s) ^ β' := by
  constructor
  · intro h β β' hβ hβ'
    obtain ⟨M, hM, hbd⟩ := h (-β) (-β') (neg_lt_zero.mpr hβ) (neg_lt_zero.mpr hβ')
    refine ⟨M, hM, fun t s hts ↦ ?_⟩
    rw [div_rpow_eq_symm_neg (hμ.pos t) (hμ.pos s),
      div_rpow_eq_symm_neg (hω.pos t) (hω.pos s)]
    exact hbd s t hts
  · intro h α α' hα hα'
    obtain ⟨M, hM, hbd⟩ := h (-α) (-α') (neg_pos.mpr hα) (neg_pos.mpr hα')
    refine ⟨M, hM, fun t s hst ↦ ?_⟩
    rw [div_rpow_eq_symm_neg (hμ.pos t) (hμ.pos s),
      div_rpow_eq_symm_neg (hω.pos t) (hω.pos s)]
    exact hbd s t hst

/-- Transitivity of `IsDiscreteFaster`. -/
theorem IsDiscreteFaster.trans {μ η ω : ℤ → ℝ}
    (h₁ : IsDiscreteFaster μ η) (h₂ : IsDiscreteFaster η ω) :
    IsDiscreteFaster μ ω := by
  intro α α' hα hα'
  obtain ⟨M₁, hM₁, hbd₁⟩ := h₁ α (-1) hα (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ := h₂ (-1) α' (by norm_num) hα'
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun k n hnk ↦ ?_⟩
  calc
    (μ k / μ n) ^ α ≤ M₁ * (η k / η n) ^ (-1 : ℝ) := hbd₁ k n hnk
    _ ≤ M₁ * (M₂ * (ω k / ω n) ^ α') :=
      mul_le_mul_of_nonneg_left (hbd₂ k n hnk) (by linarith)
    _ = (M₁ * M₂) * (ω k / ω n) ^ α' := by ring

/-- Transitivity of `IsContFaster`. -/
theorem IsContFaster.trans {μ η ω : ℝ → ℝ}
    (h₁ : IsContFaster μ η) (h₂ : IsContFaster η ω) :
    IsContFaster μ ω := by
  intro α α' hα hα'
  obtain ⟨M₁, hM₁, hbd₁⟩ := h₁ α (-1) hα (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ := h₂ (-1) α' (by norm_num) hα'
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun t s hst ↦ ?_⟩
  calc
    (μ t / μ s) ^ α ≤ M₁ * (η t / η s) ^ (-1 : ℝ) := hbd₁ t s hst
    _ ≤ M₁ * (M₂ * (ω t / ω s) ^ α') :=
      mul_le_mul_of_nonneg_left (hbd₂ t s hst) (by linarith)
    _ = (M₁ * M₂) * (ω t / ω s) ^ α' := by ring

/-- Irreflexivity of `IsDiscreteFaster` on all two-sided discrete growth rates. -/
theorem IsTwoSidedDiscreteGrowthRate.not_isDiscreteFaster_self {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) : ¬ IsDiscreteFaster μ μ := by
  intro h
  obtain ⟨M, _, hbd⟩ := h (-1) (-2) (by norm_num) (by norm_num)
  have hle : ∀ k : ℤ, 0 ≤ k → μ k ≤ M := fun k hk ↦ by
    have h1 := hbd k 0 hk
    have hpos : 0 < μ k := hμ.pos k
    rw [hμ.apply_zero, div_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 : ℝ))
    rw [← Real.rpow_add hpos, show (-1 : ℝ) + 2 = 1 by ring, Real.rpow_one,
      mul_assoc M, ← Real.rpow_add hpos, show (-2 : ℝ) + 2 = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    exact h2
  obtain ⟨k, hkM, hk0⟩ := ((hμ.tendsto_atTop.eventually_gt_atTop M).and
    (eventually_ge_atTop (0 : ℤ))).exists
  linarith [hle k hk0]

/-- Irreflexivity of `IsContFaster` on all continuous growth rates. -/
theorem IsContGrowthRate.not_isContFaster_self {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) : ¬ IsContFaster μ μ := by
  intro h
  obtain ⟨M, _, hbd⟩ := h (-1) (-2) (by norm_num) (by norm_num)
  have hle : ∀ t : ℝ, 0 ≤ t → μ t ≤ M := fun t ht ↦ by
    have h1 := hbd t 0 ht
    have hpos : 0 < μ t := hμ.pos t
    rw [hμ.apply_zero, div_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 : ℝ))
    rw [← Real.rpow_add hpos, show (-1 : ℝ) + 2 = 1 by ring, Real.rpow_one,
      mul_assoc M, ← Real.rpow_add hpos, show (-2 : ℝ) + 2 = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    exact h2
  obtain ⟨t, htM, ht0⟩ := ((hμ.tendsto_atTop.eventually_gt_atTop M).and
    (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hle t ht0]

/-- Asymmetry of `IsDiscreteFaster` on two-sided discrete growth rates. -/
theorem IsDiscreteFaster.asymm {μ ω : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    (h1 : IsDiscreteFaster μ ω) : ¬ IsDiscreteFaster ω μ :=
  fun h2 ↦ IsTwoSidedDiscreteGrowthRate.not_isDiscreteFaster_self hμ (h1.trans h2)

/-- Asymmetry of `IsContFaster` on continuous growth rates. -/
theorem IsContFaster.asymm {μ ω : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    (h1 : IsContFaster μ ω) : ¬ IsContFaster ω μ :=
  fun h2 ↦ hμ.not_isContFaster_self (h1.trans h2)

end GrowthComparisonsDef

/-! ### 2. Canonical growth rate comparisons (`p ≪ exp ≪ q ≪ c`) -/

section CanonicalComparisons

private lemma isContFaster_of_symm_nonneg {μ ω : ℝ → ℝ}
    (hμ_pos : ∀ t : ℝ, 0 < μ t) (hω_pos : ∀ t : ℝ, 0 < ω t)
    (hμ_neg : ∀ t : ℝ, μ (-t) = (μ t)⁻¹) (hω_neg : ∀ t : ℝ, ω (-t) = (ω t)⁻¹)
    (hbd : ∀ α α' : ℝ, α < 0 → α' < 0 →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, 0 ≤ s → s ≤ t →
        (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α') :
    IsContFaster μ ω := by
  intro α α' hα hα'
  obtain ⟨M, hM, hpos⟩ := hbd α α' hα hα'
  have hneg : ∀ t s : ℝ, s ≤ t → t ≤ 0 → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α' := by
    intro t s hst ht0
    have heq_μ : μ t / μ s = μ (-s) / μ (-t) := by
      have h1 : μ t = (μ (-t))⁻¹ := by
        calc μ t = μ (-(-t)) := by rw [neg_neg]
        _ = (μ (-t))⁻¹ := hμ_neg (-t)
      have h2 : μ s = (μ (-s))⁻¹ := by
        calc μ s = μ (-(-s)) := by rw [neg_neg]
        _ = (μ (-s))⁻¹ := hμ_neg (-s)
      rw [h1, h2, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    have heq_ω : ω t / ω s = ω (-s) / ω (-t) := by
      have h1 : ω t = (ω (-t))⁻¹ := by
        calc ω t = ω (-(-t)) := by rw [neg_neg]
        _ = (ω (-t))⁻¹ := hω_neg (-t)
      have h2 : ω s = (ω (-s))⁻¹ := by
        calc ω s = ω (-(-s)) := by rw [neg_neg]
        _ = (ω (-s))⁻¹ := hω_neg (-s)
      rw [h1, h2, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    rw [heq_μ, heq_ω]
    exact hpos (-s) (-t) (neg_nonneg.mpr ht0) (neg_le_neg hst)
  refine ⟨M ^ 2, one_le_pow₀ hM, fun t s hst ↦ ?_⟩
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have h_ω_nn : ∀ u v : ℝ, 0 ≤ (ω u / ω v) ^ α' := fun u v ↦
    Real.rpow_nonneg (_root_.div_pos (hω_pos u) (hω_pos v)).le _
  by_cases hs : 0 ≤ s
  · exact (hpos t s hs hst).trans (mul_le_mul_of_nonneg_right hM2 (h_ω_nn t s))
  · have hs_le : s ≤ 0 := (not_le.mp hs).le
    by_cases ht : 0 ≤ t
    · have h1 := hpos t 0 le_rfl ht
      have h2 := hneg 0 s hs_le le_rfl
      have hsplit_μ : μ t / μ s = (μ t / μ 0) * (μ 0 / μ s) := by
        field_simp [(hμ_pos 0).ne', (hμ_pos s).ne']
      have hsplit_ω : ω t / ω s = (ω t / ω 0) * (ω 0 / ω s) := by
        field_simp [(hω_pos 0).ne', (hω_pos s).ne']
      rw [hsplit_μ, hsplit_ω,
        Real.mul_rpow (_root_.div_pos (hμ_pos t) (hμ_pos 0)).le
          (_root_.div_pos (hμ_pos 0) (hμ_pos s)).le,
        Real.mul_rpow (_root_.div_pos (hω_pos t) (hω_pos 0)).le
          (_root_.div_pos (hω_pos 0) (hω_pos s)).le]
      calc
        (μ t / μ 0) ^ α * (μ 0 / μ s) ^ α
            ≤ (M * (ω t / ω 0) ^ α') * (M * (ω 0 / ω s) ^ α') :=
              mul_le_mul h1 h2
                (Real.rpow_nonneg (_root_.div_pos (hμ_pos 0) (hμ_pos s)).le _)
                (mul_nonneg (by linarith) (h_ω_nn t 0))
        _ = M ^ 2 * ((ω t / ω 0) ^ α' * (ω 0 / ω s) ^ α') := by ring
    · exact (hneg t s hst (not_le.mp ht).le).trans (mul_le_mul_of_nonneg_right hM2 (h_ω_nn t s))

private lemma contPolyRate_neg (t : ℝ) : contPolyRate (-t) = (contPolyRate t)⁻¹ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [contPolyRate_of_neg ht, contPolyRate_of_nonneg (neg_pos.mpr ht).le, inv_inv]
    ring
  · simp
  · rw [contPolyRate_of_nonneg ht.le, contPolyRate_of_neg (neg_lt_zero.mpr ht), sub_neg_eq_add]

private lemma contQuadExpRate_neg (t : ℝ) : contQuadExpRate (-t) = (contQuadExpRate t)⁻¹ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [contQuadExpRate_of_neg ht, contQuadExpRate_of_nonneg (neg_pos.mpr ht).le, neg_sq,
      ← Real.exp_neg, neg_neg]
  · simp
  · rw [contQuadExpRate_of_nonneg ht.le, contQuadExpRate_of_neg (neg_lt_zero.mpr ht), neg_sq,
      ← Real.exp_neg]

private lemma contCubeExpRate_neg (t : ℝ) : contCubeExpRate (-t) = (contCubeExpRate t)⁻¹ := by
  rw [contCubeExpRate_def, contCubeExpRate_def, ← Real.exp_neg]
  congr 1; ring

private lemma discretePolyZRate_neg (k : ℤ) :
    discretePolyZRate (-k) = (discretePolyZRate k)⁻¹ := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [discretePolyZRate_of_neg hk, discretePolyZRate_of_pos (neg_pos.mpr hk), inv_inv,
      Int.cast_neg]
  · simp
  · rw [discretePolyZRate_of_pos hk, discretePolyZRate_of_neg (neg_lt_zero.mpr hk), Int.cast_neg,
      neg_neg]

private lemma one_add_rpow_mul_exp_neg_le {p q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ p * Real.exp (-q * u) ≤ M := by
  set n : ℕ := Nat.ceil p
  have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
  set M₀ : ℝ := Real.exp q * ((n.factorial : ℝ) / q ^ n)
  refine ⟨max 1 M₀, le_max_left _ _, fun u hu ↦ le_trans ?_ (le_max_right _ _)⟩
  have hpow_le : (1 + u) ^ p ≤ (1 + u) ^ n := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by linarith) hpn
  have hsum : (q * (1 + u)) ^ n / (n.factorial : ℝ) ≤ Real.exp (q * (1 + u)) :=
    Real.pow_div_factorial_le_exp (q * (1 + u)) (by positivity) n
  have hexp_eq : Real.exp (q * (1 + u)) = Real.exp q * Real.exp (q * u) := by
    rw [mul_add, mul_one, Real.exp_add]
  have hqn : (0 : ℝ) < q ^ n := pow_pos hq n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_pos : (0 : ℝ) < Real.exp (q * u) := Real.exp_pos _
  have hmain : (1 + u) ^ n * Real.exp (-q * u) ≤ M₀ := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hmul : (q ^ n * (1 + u) ^ n) / (n.factorial : ℝ) ≤ Real.exp q * Real.exp (q * u) := by
      simpa only [mul_pow, hexp_eq] using hsum
    have hdiv : (1 + u) ^ n ≤ ((n.factorial : ℝ) / q ^ n) * (Real.exp q * Real.exp (q * u)) := by
      have h1 := (div_le_iff₀ hfac).mp hmul
      calc
        (1 + u) ^ n = ((1 + u) ^ n * q ^ n) / q ^ n := by field_simp [hq.ne']
        _ = (q ^ n * (1 + u) ^ n) / q ^ n := by ring
        _ ≤ ((Real.exp q * Real.exp (q * u)) * (n.factorial : ℝ)) / q ^ n :=
          div_le_div_of_nonneg_right h1 hqn.le
        _ = ((n.factorial : ℝ) / q ^ n) * (Real.exp q * Real.exp (q * u)) := by ring
    exact hdiv.trans_eq (by ring)
  calc
    (1 + u) ^ p * Real.exp (-q * u) ≤ (1 + u) ^ n * Real.exp (-q * u) :=
      mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ ≤ M₀ := hmain

/-- Continuous quadratic exponential rate is faster than exponential (`exp ≪ q`). -/
theorem isContFaster_quad_exp : IsContFaster contQuadExpRate Real.exp := by
  refine isContFaster_of_symm_nonneg isContGrowthRate_contQuadExpRate.pos Real.exp_pos
    contQuadExpRate_neg (fun t ↦ Real.exp_neg t) fun α α' hα hα' ↦ ?_
  set c : ℝ := -α' * (α' / α)
  have hc : 0 ≤ c := mul_nonneg (by linarith) (div_nonneg_of_nonpos hα'.le hα.le)
  refine ⟨Real.exp c, Real.one_le_exp hc, fun t s hs hst ↦ ?_⟩
  have ht : 0 ≤ t := hs.trans hst
  rw [contQuadExpRate_of_nonneg ht, contQuadExpRate_of_nonneg hs,
    ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hexp_le : (t ^ 2 - s ^ 2) * α ≤ c + (t - s) * α' := by
    have hfactor : (t ^ 2 - s ^ 2) * α - (t - s) * α' = (t - s) * (α * (t + s) - α') := by ring
    suffices h : (t - s) * (α * (t + s) - α') ≤ c by linarith
    by_cases hsum : α' / α ≤ t + s
    · have h1 : α * (t + s) ≤ α * (α' / α) := mul_le_mul_of_nonpos_left hsum hα.le
      rw [mul_div_cancel₀ _ hα.ne] at h1
      exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hc
    · have hsum_lt : t + s ≤ α' / α := (not_le.mp hsum).le
      have hts_le : t - s ≤ α' / α := by linarith
      have hquad : α * (t ^ 2 - s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hα.le (by nlinarith)
      have hlin : -(t - s) * α' ≤ c := by
        have h1 : (t - s) * (-α') ≤ (α' / α) * (-α') :=
          mul_le_mul_of_nonneg_right hts_le (by linarith)
        linarith
      linarith
  linarith

/-- Continuous cubic exponential rate is faster than quadratic exponential (`q ≪ c`). -/
theorem isContFaster_cube_quad : IsContFaster contCubeExpRate contQuadExpRate := by
  refine isContFaster_of_symm_nonneg isContGrowthRate_contCubeExpRate.pos
    isContGrowthRate_contQuadExpRate.pos contCubeExpRate_neg contQuadExpRate_neg
    fun α α' hα hα' ↦ ?_
  set u₀ : ℝ := 2 * α' / α
  have hu₀ : 0 ≤ u₀ := div_nonneg_of_nonpos (by linarith) hα.le
  set c : ℝ := -α' * u₀ ^ 2
  have hc : 0 ≤ c := mul_nonneg (by linarith) (sq_nonneg u₀)
  refine ⟨Real.exp c, Real.one_le_exp hc, fun t s hs hst ↦ ?_⟩
  have ht : 0 ≤ t := hs.trans hst
  rw [contCubeExpRate_apply, contCubeExpRate_apply,
    contQuadExpRate_of_nonneg ht, contQuadExpRate_of_nonneg hs,
    ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  suffices h : (t ^ 3 - s ^ 3) * α - (t ^ 2 - s ^ 2) * α' ≤ c by linarith
  by_cases hsum : u₀ ≤ t + s
  · have h2 : (t + s) ^ 2 ≤ 2 * (t ^ 2 + t * s + s ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg s]
    have hα_bd : (t ^ 2 + t * s + s ^ 2) * α ≤ ((t + s) ^ 2 / 2) * α :=
      mul_le_mul_of_nonpos_right (by linarith) hα.le
    have hu_bd : ((t + s) / 2) * α ≤ α' := by
      have h1 : (t + s) * α ≤ u₀ * α := mul_le_mul_of_nonpos_right hsum hα.le
      have h2' : u₀ * α = 2 * α' := by simp only [u₀]; field_simp [hα.ne]
      linarith
    have hquad_nonpos : (t + s) * (((t + s) / 2) * α - α') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hmid : (t ^ 2 + t * s + s ^ 2) * α - (t + s) * α' ≤ 0 := by linarith
    have hfac : (t ^ 3 - s ^ 3) * α - (t ^ 2 - s ^ 2) * α' =
        (t - s) * ((t ^ 2 + t * s + s ^ 2) * α - (t + s) * α') := by ring
    rw [hfac]
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hmid).trans hc
  · have hsum_le : t + s ≤ u₀ := (not_le.mp hsum).le
    have hcube : (t ^ 3 - s ^ 3) * α ≤ 0 := by
      have hdiff : 0 ≤ t ^ 3 - s ^ 3 := by
        rw [show t ^ 3 - s ^ 3 = (t - s) * (t ^ 2 + t * s + s ^ 2) by ring]
        exact mul_nonneg (by linarith) (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hdiff hα.le
    have hsq : t ^ 2 - s ^ 2 ≤ u₀ ^ 2 := by
      have h1 : t - s ≤ t + s := by linarith
      have h2 : t ^ 2 - s ^ 2 = (t - s) * (t + s) := by ring
      nlinarith
    have hlin : -(t ^ 2 - s ^ 2) * α' ≤ c := by
      have h1 : (t ^ 2 - s ^ 2) * (-α') ≤ u₀ ^ 2 * (-α') :=
        mul_le_mul_of_nonneg_right hsq (by linarith)
      linarith
    linarith

/-- Continuous exponential rate is faster than polynomial (`p ≪ exp`). -/
theorem isContFaster_exp_poly : IsContFaster Real.exp contPolyRate := by
  refine isContFaster_of_symm_nonneg Real.exp_pos isContGrowthRate_contPolyRate.pos
    (fun t ↦ Real.exp_neg t) contPolyRate_neg fun α α' hα hα' ↦ ?_
  obtain ⟨M, hM, hbd⟩ := one_add_rpow_mul_exp_neg_le (p := -α') (neg_pos.mpr hα)
  refine ⟨M, hM, fun t s hs hst ↦ ?_⟩
  rw [contPolyRate_of_nonneg (hs.trans hst), contPolyRate_of_nonneg hs,
    ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have hratio_pos : 0 < (1 + t) / (1 + s) := _root_.div_pos (by linarith) h1s
  have hratio_le : (1 + t) / (1 + s) ≤ 1 + (t - s) := by
    rw [div_le_iff₀ h1s]
    nlinarith
  have hpow : ((1 + t) / (1 + s)) ^ (-α') ≤ (1 + (t - s)) ^ (-α') :=
    Real.rpow_le_rpow hratio_pos.le hratio_le (by linarith)
  have hpos_p : 0 < ((1 + t) / (1 + s)) ^ (-α') := Real.rpow_pos_of_pos hratio_pos _
  have hmul : ((1 + t) / (1 + s)) ^ (-α') * Real.exp (α * (t - s)) ≤ M := by
    have h1 := hbd (t - s) (sub_nonneg.mpr hst)
    simp only [neg_neg] at h1
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans h1
  have hinv : (((1 + t) / (1 + s)) ^ (-α'))⁻¹ = ((1 + t) / (1 + s)) ^ α' := by
    rw [← Real.rpow_neg hratio_pos.le, neg_neg]
  have hmul' : Real.exp ((t - s) * α) * ((1 + t) / (1 + s)) ^ (-α') ≤ M := by
    simpa only [mul_comm] using hmul
  have hle : Real.exp ((t - s) * α) ≤ M / ((1 + t) / (1 + s)) ^ (-α') :=
    (le_div_iff₀ hpos_p).mpr hmul'
  rwa [div_eq_mul_inv, hinv] at hle

/-- Complete pairwise continuous growth rate chain `p ≪ exp ≪ q ≪ c`. -/
theorem isContFaster_chain :
    IsContFaster Real.exp contPolyRate ∧
    IsContFaster contQuadExpRate Real.exp ∧
    IsContFaster contCubeExpRate contQuadExpRate ∧
    IsContFaster contQuadExpRate contPolyRate ∧
    IsContFaster contCubeExpRate Real.exp ∧
    IsContFaster contCubeExpRate contPolyRate :=
  ⟨isContFaster_exp_poly,
   isContFaster_quad_exp,
   isContFaster_cube_quad,
   isContFaster_quad_exp.trans isContFaster_exp_poly,
   isContFaster_cube_quad.trans isContFaster_quad_exp,
   (isContFaster_cube_quad.trans isContFaster_quad_exp).trans isContFaster_exp_poly⟩

/-- Discrete quadratic exponential rate is faster than exponential (`exp ≪ q`). -/
theorem isDiscreteFaster_quad_exp : IsDiscreteFaster discreteQuadExpZRate discreteExpZRate := by
  intro α α' hα hα'
  obtain ⟨M, hM, hbd⟩ := isContFaster_quad_exp α α' hα hα'
  refine ⟨M, hM, fun k n hnk ↦ ?_⟩
  have hq : ∀ m : ℤ, discreteQuadExpZRate m = contQuadExpRate (m : ℝ) := fun m ↦ by
    rw [discreteQuadExpZRate_def, contQuadExpRate_def]
  rw [hq k, hq n, discreteExpZRate_apply, discreteExpZRate_apply]
  exact hbd (k : ℝ) (n : ℝ) (Int.cast_le.mpr hnk)

/-- Discrete cubic exponential rate is faster than quadratic exponential (`q ≪ c`). -/
theorem isDiscreteFaster_cube_quad :
    IsDiscreteFaster discreteCubeExpZRate discreteQuadExpZRate := by
  intro α α' hα hα'
  obtain ⟨M, hM, hbd⟩ := isContFaster_cube_quad α α' hα hα'
  refine ⟨M, hM, fun k n hnk ↦ ?_⟩
  have hq : ∀ m : ℤ, discreteQuadExpZRate m = contQuadExpRate (m : ℝ) := fun m ↦ by
    rw [discreteQuadExpZRate_def, contQuadExpRate_def]
  rw [discreteCubeExpZRate_apply, discreteCubeExpZRate_apply, hq k, hq n,
    ← contCubeExpRate_apply (k : ℝ), ← contCubeExpRate_apply (n : ℝ)]
  exact hbd (k : ℝ) (n : ℝ) (Int.cast_le.mpr hnk)

/-- Discrete exponential rate is faster than polynomial (`p ≪ exp`). -/
theorem isDiscreteFaster_exp_poly : IsDiscreteFaster discreteExpZRate discretePolyZRate := by
  intro α α' hα hα'
  have hpos_e := isTwoSidedDiscreteGrowthRate_discreteExpZRate.pos
  have hpos_p := isTwoSidedDiscreteGrowthRate_discretePolyZRate.pos
  have hneg_e : ∀ k : ℤ, discreteExpZRate (-k) = (discreteExpZRate k)⁻¹ := fun k ↦ by
    simp only [discreteExpZRate_apply, Int.cast_neg, Real.exp_neg]
  obtain ⟨M, hM, hbd⟩ := one_add_rpow_mul_exp_neg_le (p := -α') (neg_pos.mpr hα)
  have hnonneg : ∀ k n : ℤ, 0 ≤ n → n ≤ k →
      (discreteExpZRate k / discreteExpZRate n) ^ α ≤
        M * (discretePolyZRate k / discretePolyZRate n) ^ α' := by
    intro k n hn hnk
    have hratio_pos : 0 < discretePolyZRate k / discretePolyZRate n :=
      _root_.div_pos (hpos_p k) (hpos_p n)
    have hratio_le : discretePolyZRate k / discretePolyZRate n ≤ 1 + ((k : ℝ) - (n : ℝ)) := by
      rcases hn.eq_or_lt with rfl | hn_pos
      · rcases hnk.eq_or_lt with rfl | hk_pos
        · simp [discretePolyZRate_zero]
        · rw [discretePolyZRate_zero, div_one, discretePolyZRate_of_pos hk_pos]
          simp only [Int.cast_zero, sub_zero]
          linarith
      · have hk_pos : 0 < k := hn_pos.trans_le hnk
        rw [discretePolyZRate_of_pos hk_pos, discretePolyZRate_of_pos hn_pos]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hnk_r : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    have hpow : (discretePolyZRate k / discretePolyZRate n) ^ (-α') ≤
        (1 + ((k : ℝ) - (n : ℝ))) ^ (-α') :=
      Real.rpow_le_rpow hratio_pos.le hratio_le (by linarith)
    have hpos_pow : 0 < (discretePolyZRate k / discretePolyZRate n) ^ (-α') :=
      Real.rpow_pos_of_pos hratio_pos _
    have hexp_eq : (discreteExpZRate k / discreteExpZRate n) ^ α =
        Real.exp (α * ((k : ℝ) - (n : ℝ))) := by
      rw [discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    have hmul : (discretePolyZRate k / discretePolyZRate n) ^ (-α') *
        Real.exp (α * ((k : ℝ) - (n : ℝ))) ≤ M := by
      have h1 := hbd ((k : ℝ) - (n : ℝ)) (sub_nonneg.mpr (Int.cast_le.mpr hnk))
      simp only [neg_neg] at h1
      exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans h1
    have hinv : ((discretePolyZRate k / discretePolyZRate n) ^ (-α'))⁻¹ =
        (discretePolyZRate k / discretePolyZRate n) ^ α' := by
      rw [← Real.rpow_neg hratio_pos.le, neg_neg]
    have hmul' : Real.exp (α * ((k : ℝ) - (n : ℝ))) *
        (discretePolyZRate k / discretePolyZRate n) ^ (-α') ≤ M := by
      simpa only [mul_comm] using hmul
    have hle : Real.exp (α * ((k : ℝ) - (n : ℝ))) ≤
        M / (discretePolyZRate k / discretePolyZRate n) ^ (-α') :=
      (le_div_iff₀ hpos_pow).mpr hmul'
    rw [hexp_eq]
    rwa [div_eq_mul_inv, hinv] at hle
  have hnonpos : ∀ k n : ℤ, n ≤ k → k ≤ 0 →
      (discreteExpZRate k / discreteExpZRate n) ^ α ≤
        M * (discretePolyZRate k / discretePolyZRate n) ^ α' := by
    intro k n hnk hk0
    have heq_e : discreteExpZRate k / discreteExpZRate n =
        discreteExpZRate (-n) / discreteExpZRate (-k) := by
      have h1 : discreteExpZRate k = (discreteExpZRate (-k))⁻¹ := by
        calc discreteExpZRate k = discreteExpZRate (-(-k)) := by rw [neg_neg]
        _ = (discreteExpZRate (-k))⁻¹ := hneg_e (-k)
      have h2 : discreteExpZRate n = (discreteExpZRate (-n))⁻¹ := by
        calc discreteExpZRate n = discreteExpZRate (-(-n)) := by rw [neg_neg]
        _ = (discreteExpZRate (-n))⁻¹ := hneg_e (-n)
      rw [h1, h2, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    have heq_p : discretePolyZRate k / discretePolyZRate n =
        discretePolyZRate (-n) / discretePolyZRate (-k) := by
      have h1 : discretePolyZRate k = (discretePolyZRate (-k))⁻¹ := by
        calc discretePolyZRate k = discretePolyZRate (-(-k)) := by rw [neg_neg]
        _ = (discretePolyZRate (-k))⁻¹ := discretePolyZRate_neg (-k)
      have h2 : discretePolyZRate n = (discretePolyZRate (-n))⁻¹ := by
        calc discretePolyZRate n = discretePolyZRate (-(-n)) := by rw [neg_neg]
        _ = (discretePolyZRate (-n))⁻¹ := discretePolyZRate_neg (-n)
      rw [h1, h2, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    rw [heq_e, heq_p]
    exact hnonneg (-n) (-k) (neg_nonneg.mpr hk0) (neg_le_neg hnk)
  refine ⟨M ^ 2, one_le_pow₀ hM, fun k n hnk ↦ ?_⟩
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hp_nn : ∀ u v : ℤ, 0 ≤ (discretePolyZRate u / discretePolyZRate v) ^ α' := fun u v ↦
    Real.rpow_nonneg (_root_.div_pos (hpos_p u) (hpos_p v)).le _
  by_cases hn : 0 ≤ n
  · exact (hnonneg k n hn hnk).trans (mul_le_mul_of_nonneg_right hM2 (hp_nn k n))
  · have hn_le : n ≤ 0 := (not_le.mp hn).le
    by_cases hk : 0 ≤ k
    · have h1 := hnonneg k 0 le_rfl hk
      have h2 := hnonpos 0 n hn_le le_rfl
      have hsplit_e : discreteExpZRate k / discreteExpZRate n =
          (discreteExpZRate k / discreteExpZRate 0) *
            (discreteExpZRate 0 / discreteExpZRate n) := by
        field_simp [(hpos_e 0).ne', (hpos_e n).ne']
      have hsplit_p : discretePolyZRate k / discretePolyZRate n =
          (discretePolyZRate k / discretePolyZRate 0) *
            (discretePolyZRate 0 / discretePolyZRate n) := by
        field_simp [(hpos_p 0).ne', (hpos_p n).ne']
      rw [hsplit_e, hsplit_p,
        Real.mul_rpow (_root_.div_pos (hpos_e k) (hpos_e 0)).le
          (_root_.div_pos (hpos_e 0) (hpos_e n)).le,
        Real.mul_rpow (_root_.div_pos (hpos_p k) (hpos_p 0)).le
          (_root_.div_pos (hpos_p 0) (hpos_p n)).le]
      calc
        (discreteExpZRate k / discreteExpZRate 0) ^ α *
            (discreteExpZRate 0 / discreteExpZRate n) ^ α
            ≤ (M * (discretePolyZRate k / discretePolyZRate 0) ^ α') *
                (M * (discretePolyZRate 0 / discretePolyZRate n) ^ α') :=
              mul_le_mul h1 h2
                (Real.rpow_nonneg (_root_.div_pos (hpos_e 0) (hpos_e n)).le _)
                (mul_nonneg (by linarith) (hp_nn k 0))
        _ = M ^ 2 * ((discretePolyZRate k / discretePolyZRate 0) ^ α' *
            (discretePolyZRate 0 / discretePolyZRate n) ^ α') := by ring
    · exact (hnonpos k n hnk (not_le.mp hk).le).trans
        (mul_le_mul_of_nonneg_right hM2 (hp_nn k n))

/-- Complete pairwise discrete growth rate chain `p ≪ exp ≪ q ≪ c`. -/
theorem isDiscreteFaster_chain :
    IsDiscreteFaster discreteExpZRate discretePolyZRate ∧
    IsDiscreteFaster discreteQuadExpZRate discreteExpZRate ∧
    IsDiscreteFaster discreteCubeExpZRate discreteQuadExpZRate ∧
    IsDiscreteFaster discreteQuadExpZRate discretePolyZRate ∧
    IsDiscreteFaster discreteCubeExpZRate discreteExpZRate ∧
    IsDiscreteFaster discreteCubeExpZRate discretePolyZRate :=
  ⟨isDiscreteFaster_exp_poly,
   isDiscreteFaster_quad_exp,
   isDiscreteFaster_cube_quad,
   isDiscreteFaster_quad_exp.trans isDiscreteFaster_exp_poly,
   isDiscreteFaster_cube_quad.trans isDiscreteFaster_quad_exp,
   (isDiscreteFaster_cube_quad.trans isDiscreteFaster_quad_exp).trans isDiscreteFaster_exp_poly⟩

/-- Sanity check: `discreteExpZRate` is not faster than itself. -/
theorem not_isDiscreteFaster_self_exp : ¬ IsDiscreteFaster discreteExpZRate discreteExpZRate :=
  IsTwoSidedDiscreteGrowthRate.not_isDiscreteFaster_self
    isTwoSidedDiscreteGrowthRate_discreteExpZRate

/-- Sanity check: `Real.exp` is not faster than itself. -/
theorem not_isContFaster_self_exp : ¬ IsContFaster Real.exp Real.exp :=
  isContGrowthRate_exp.not_isContFaster_self

end CanonicalComparisons

/-! ### 3. Connected-resolvent constancy helper (discrete time) -/

section ConnectedResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_ball_discreteZResolventProj_eq_helper {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {γ₀ : ℝ} (hγ₀ : γ₀ ∈ discreteZFiniteResolvent Φ μ) :
    ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ → γ ∈ discreteZFiniteResolvent Φ μ ∧
      discreteZResolventProj Φ μ (γ : EReal) = discreteZResolventProj Φ μ (γ₀ : EReal) := by
  obtain ⟨K, α, β, hd₀⟩ := discreteZResolventProj_coe_spec hγ₀
  have hα : α < 0 := hd₀.2.1
  have hβ : 0 < β := hd₀.2.2.1
  refine ⟨min (-α) β, lt_min (neg_pos.mpr hα) hβ, fun γ hdist ↦ ?_⟩
  have hd := hd₀.weighted_of_abs_sub_lt hμ hdist
  exact ⟨mem_discreteZFiniteResolvent_iff.mpr ⟨_, _, _, _, hd⟩,
    discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ hd⟩

/-- Constancy of `discreteZResolventProj` on any preconnected subset of
`discreteZFiniteResolvent Φ μ`, without finite-dimensionality assumptions. -/
theorem discreteZResolventProj_eq_on_connected {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ discreteZFiniteResolvent Φ μ)
    {γ₁ γ₂ : ℝ} (h₁ : γ₁ ∈ S) (h₂ : γ₂ ∈ S) :
    discreteZResolventProj Φ μ (γ₁ : EReal) = discreteZResolventProj Φ μ (γ₂ : EReal) := by
  set ρ := discreteZFiniteResolvent Φ μ
  set P₀ := discreteZResolventProj Φ μ (γ₁ : EReal)
  have hA : IsOpen {γ ∈ ρ | discreteZResolventProj Φ μ (γ : EReal) = P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, heq₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_discreteZResolventProj_eq_helper hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.trans heq₀⟩⟩
  have hB : IsOpen {γ ∈ ρ | discreteZResolventProj Φ μ (γ : EReal) ≠ P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, hne₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_discreteZResolventProj_eq_helper hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.symm ▸ hne₀⟩⟩
  by_contra hne
  obtain ⟨_, -, hA', hB'⟩ := hS _ _ hA hB
    (fun γ hγ ↦ (em _).imp (fun h ↦ ⟨hsub hγ, h⟩) (fun h ↦ ⟨hsub hγ, h⟩))
    ⟨γ₁, h₁, hsub h₁, rfl⟩ ⟨γ₂, h₂, hsub h₂, Ne.symm hne⟩
  exact hB'.2 hA'.2

end ConnectedResolvent

/-! ### 4. Strong `μ`-dichotomy and equivalence with dichotomy plus bounded growth -/

section StrongDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform two-sided discrete strong `μ`-dichotomy on `ℤ` with invariant projections `P`,
constant `K ≥ 1`, decay exponents `α < 0 < β`, and growth exponent `a ≥ 0`. -/
def HasDiscreteZStrongMuDichotomyWith (Φ : ℤ → ℤ → E →L[ℝ] E) (P : ℤ → E →L[ℝ] E)
    (μ : ℤ → ℝ) (K α β a : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
  (∀ k : ℤ, IsIdempotentElem (P k)) ∧
  (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
  (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
  (∀ k n : ℤ, k ≤ n →
    ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β) ∧
  (∀ k n : ℤ, k ≤ n → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ (-a)) ∧
  (∀ k n : ℤ, n ≤ k →
    ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ a)

lemma hasDiscreteZStrongMuDichotomyWith_def (Φ : ℤ → ℤ → E →L[ℝ] E) (P : ℤ → E →L[ℝ] E)
    (μ : ℤ → ℝ) (K α β a : ℝ) :
    HasDiscreteZStrongMuDichotomyWith Φ P μ K α β a =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
       (∀ k : ℤ, IsIdempotentElem (P k)) ∧
       (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
       (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
       (∀ k n : ℤ, k ≤ n →
         ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β) ∧
       (∀ k n : ℤ, k ≤ n → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ (-a)) ∧
       (∀ k n : ℤ, n ≤ k →
         ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ a)) := rfl

@[simp, grind =]
lemma hasDiscreteZStrongMuDichotomyWith_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {P : ℤ → E →L[ℝ] E}
    {μ : ℤ → ℝ} {K α β a : ℝ} :
    HasDiscreteZStrongMuDichotomyWith Φ P μ K α β a ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
      (∀ k : ℤ, IsIdempotentElem (P k)) ∧
      (∀ k n : ℤ, (P k).comp (Φ k n) = (Φ k n).comp (P n)) ∧
      (∀ k n : ℤ, n ≤ k → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α) ∧
      (∀ k n : ℤ, k ≤ n →
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ β) ∧
      (∀ k n : ℤ, k ≤ n → ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ (-a)) ∧
      (∀ k n : ℤ, n ≤ k →
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ ≤ K * (μ k / μ n) ^ a) := Iff.rfl

/-- Existence of a uniform two-sided discrete strong `μ`-dichotomy on `ℤ`. -/
def HasDiscreteZStrongMuDichotomy (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Prop :=
  ∃ (P : ℤ → E →L[ℝ] E) (K α β a : ℝ), HasDiscreteZStrongMuDichotomyWith Φ P μ K α β a

lemma hasDiscreteZStrongMuDichotomy_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    HasDiscreteZStrongMuDichotomy Φ μ =
      ∃ (P : ℤ → E →L[ℝ] E) (K α β a : ℝ),
        HasDiscreteZStrongMuDichotomyWith Φ P μ K α β a := rfl

@[simp, grind =]
lemma hasDiscreteZStrongMuDichotomy_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} :
    HasDiscreteZStrongMuDichotomy Φ μ ↔
      ∃ (P : ℤ → E →L[ℝ] E) (K α β a : ℝ),
        HasDiscreteZStrongMuDichotomyWith Φ P μ K α β a := Iff.rfl

/-- Continuous-time uniform strong `μ`-dichotomy on `ℝ` with invariant projections `P`,
constant `K ≥ 1`, decay exponents `α < 0 < β`, and growth exponent `a ≥ 0`. -/
def HasContUniformStrongMuDichotomyWith (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) (K α β a : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
  (∀ t : ℝ, IsIdempotentElem (P t)) ∧
  (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
  (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
  (∀ t s : ℝ, t ≤ s →
    ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β) ∧
  (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ (-a)) ∧
  (∀ t s : ℝ, s ≤ t →
    ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ a)

lemma hasContUniformStrongMuDichotomyWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) (K α β a : ℝ) :
    HasContUniformStrongMuDichotomyWith Φ P μ K α β a =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
       (∀ t : ℝ, IsIdempotentElem (P t)) ∧
       (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
       (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
       (∀ t s : ℝ, t ≤ s →
         ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β) ∧
       (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ (-a)) ∧
       (∀ t s : ℝ, s ≤ t →
         ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ a)) := rfl

@[simp, grind =]
lemma hasContUniformStrongMuDichotomyWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} {K α β a : ℝ} :
    HasContUniformStrongMuDichotomyWith Φ P μ K α β a ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ a ∧
      (∀ t : ℝ, IsIdempotentElem (P t)) ∧
      (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
      (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β) ∧
      (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ (-a)) ∧
      (∀ t s : ℝ, s ≤ t →
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ a) := Iff.rfl

/-- Existence of a continuous-time uniform strong `μ`-dichotomy on `ℝ`. -/
def HasContUniformStrongMuDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → E →L[ℝ] E) (K α β a : ℝ), HasContUniformStrongMuDichotomyWith Φ P μ K α β a

lemma hasContUniformStrongMuDichotomy_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasContUniformStrongMuDichotomy Φ μ =
      ∃ (P : ℝ → E →L[ℝ] E) (K α β a : ℝ),
        HasContUniformStrongMuDichotomyWith Φ P μ K α β a := rfl

@[simp, grind =]
lemma hasContUniformStrongMuDichotomy_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContUniformStrongMuDichotomy Φ μ ↔
      ∃ (P : ℝ → E →L[ℝ] E) (K α β a : ℝ),
        HasContUniformStrongMuDichotomyWith Φ P μ K α β a := Iff.rfl

/-- Discrete strong `μ`-dichotomy holds if and only if both `μ`-dichotomy and `μ`-bounded growth
hold, assuming `Φ k k = id` for all `k : ℤ`. -/
theorem hasDiscreteZStrongMuDichotomy_iff_of_diag {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : ∀ k : ℤ, Φ k k = ContinuousLinearMap.id ℝ E)
    {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    HasDiscreteZStrongMuDichotomy Φ μ ↔
      HasDiscreteZMuDichotomy Φ μ ∧ HasDiscreteZMuGrowth Φ μ := by
  constructor
  · rintro ⟨P, K, α, β, a, hK, hα, hβ, ha, hidem, hcomm, hfwdP, hbwdQ, hbwdP, hfwdQ⟩
    refine ⟨⟨P, K, α, β, hK, hα, hβ, hidem, hcomm, hfwdP, hbwdQ⟩,
      2 * K, a, by linarith, ha, fun k n ↦ ?_⟩
    have hsplit : Φ k n = (Φ k n).comp (P n) +
        (Φ k n).comp (ContinuousLinearMap.id ℝ E - P n) := by
      ext v; simp
    have htri : ‖Φ k n‖ ≤ ‖(Φ k n).comp (P n)‖ +
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le ((Φ k n).comp (P n))
        ((Φ k n).comp (ContinuousLinearMap.id ℝ E - P n))
    have hdiv := hμ.div_pos k n
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hsign : Real.sign (k - n : ℝ) = -1 :=
        Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hkn))
      rw [hsign, neg_one_mul]
      have hQ := (hbwdQ k n hkn.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hdiv (hμ.div_le_one hkn.le)
          (show (-a : ℝ) ≤ β by linarith))
        (by linarith))
      linarith [hbwdP k n hkn.le]
    · simp only [sub_self, Real.sign_zero, zero_mul, Real.rpow_zero, mul_one]
      have hP0 : ‖(Φ k k).comp (P k)‖ ≤ K := by
        simpa [hμ.ne_zero k] using hfwdP k k le_rfl
      have hQ0 : ‖(Φ k k).comp (ContinuousLinearMap.id ℝ E - P k)‖ ≤ K := by
        simpa [hμ.ne_zero k] using hbwdQ k k le_rfl
      linarith
    · have hsign : Real.sign (k - n : ℝ) = 1 :=
        Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hnk))
      rw [hsign, one_mul]
      have hP := (hfwdP k n hnk.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hnk.le)
          (show α ≤ (a : ℝ) by linarith))
        (by linarith))
      linarith [hfwdQ k n hnk.le]
  · rintro ⟨⟨P, K₁, α, β, hK₁, hα, hβ, hidem, hcomm, hfwdP, hbwdQ⟩, K₂, a, hg⟩
    have hP_bd : ∀ n : ℤ, ‖P n‖ ≤ K₁ := fun n ↦ by
      have h1 := hfwdP n n le_rfl
      simpa [hΦ n, div_self (hμ.ne_zero n)] using h1
    have hQ_bd : ∀ n : ℤ, ‖ContinuousLinearMap.id ℝ E - P n‖ ≤ K₁ := fun n ↦ by
      have h1 := hbwdQ n n le_rfl
      simpa [hΦ n, div_self (hμ.ne_zero n)] using h1
    have hK₂ : 1 ≤ K₂ := hg.1
    have ha : 0 ≤ a := hg.2.1
    have hK₁₂ : K₁ ≤ K₁ * K₂ := le_mul_of_one_le_right (by linarith) hK₂
    refine ⟨P, K₁ * K₂, α, β, a, one_le_mul_of_one_le_of_one_le hK₁ hK₂, hα, hβ, ha,
      hidem, hcomm, ?_, ?_, ?_, ?_⟩
    · intro k n hnk
      exact (hfwdP k n hnk).trans
        (mul_le_mul_of_nonneg_right hK₁₂ (Real.rpow_nonneg (hμ.div_pos k n).le _))
    · intro k n hkn
      exact (hbwdQ k n hkn).trans
        (mul_le_mul_of_nonneg_right hK₁₂ (Real.rpow_nonneg (hμ.div_pos k n).le _))
    · intro k n hkn
      calc
        ‖(Φ k n).comp (P n)‖ ≤ ‖Φ k n‖ * ‖P n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₂ * (μ k / μ n) ^ (-a)) * K₁ :=
          mul_le_mul (hg.bound_of_ge hμ hkn) (hP_bd n) (norm_nonneg _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
        _ = (K₁ * K₂) * (μ k / μ n) ^ (-a) := by ring
    · intro k n hnk
      calc
        ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
            ≤ ‖Φ k n‖ * ‖ContinuousLinearMap.id ℝ E - P n‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₂ * (μ k / μ n) ^ a) * K₁ :=
          mul_le_mul (hg.bound_of_le hμ hnk) (hQ_bd n) (norm_nonneg _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
        _ = (K₁ * K₂) * (μ k / μ n) ^ a := by ring

/-- Discrete strong `μ`-dichotomy holds if and only if both `μ`-dichotomy and `μ`-bounded growth
hold for an invertible two-sided discrete evolution family. -/
theorem hasDiscreteZStrongMuDichotomy_iff_evol {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    HasDiscreteZStrongMuDichotomy Φ μ ↔
      HasDiscreteZMuDichotomy Φ μ ∧ HasDiscreteZMuGrowth Φ μ :=
  hasDiscreteZStrongMuDichotomy_iff_of_diag hΦ.diag hμ

/-- Continuous-time uniform strong `μ`-dichotomy holds if and only if both uniform
`μ`-dichotomy and uniform `μ`-bounded growth hold, assuming `Φ t t = id` for all `t : ℝ`. -/
theorem hasContUniformStrongMuDichotomy_iff_of_diag {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : ∀ t : ℝ, Φ t t = ContinuousLinearMap.id ℝ E)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) :
    HasContUniformStrongMuDichotomy Φ μ ↔
      HasContUniformZMuDichotomy Φ μ ∧ HasContUniformMuGrowth Φ μ := by
  constructor
  · rintro ⟨P, K, α, β, a, hK, hα, hβ, ha, hidem, hcomm, hfwdP, hbwdQ, hbwdP, hfwdQ⟩
    refine ⟨⟨P, K, α, β, hK, hα, hβ, hidem, hcomm, hfwdP, hbwdQ⟩,
      2 * K, a, by linarith, ha, fun t s ↦ ?_⟩
    have hsplit : Φ t s = (Φ t s).comp (P s) +
        (Φ t s).comp (ContinuousLinearMap.id ℝ E - P s) := by
      ext v; simp
    have htri : ‖Φ t s‖ ≤ ‖(Φ t s).comp (P s)‖ +
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le ((Φ t s).comp (P s))
        ((Φ t s).comp (ContinuousLinearMap.id ℝ E - P s))
    have hdiv := hμ.div_pos t s
    rw [growthRatioPower_def]
    rcases lt_trichotomy t s with hts | rfl | hst
    · rw [Real.sign_of_neg (sub_neg.mpr hts), neg_one_mul]
      have hQ := (hbwdQ t s hts.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hdiv (hμ.div_le_one hts.le)
          (show (-a : ℝ) ≤ β by linarith))
        (by linarith))
      linarith [hbwdP t s hts.le]
    · simp only [sub_self, Real.sign_zero, zero_mul, Real.rpow_zero, mul_one]
      have hP0 : ‖(Φ t t).comp (P t)‖ ≤ K := by
        simpa [hμ.ne_zero t] using hfwdP t t le_rfl
      have hQ0 : ‖(Φ t t).comp (ContinuousLinearMap.id ℝ E - P t)‖ ≤ K := by
        simpa [hμ.ne_zero t] using hbwdQ t t le_rfl
      linarith
    · rw [Real.sign_of_pos (sub_pos.mpr hst), one_mul]
      have hP := (hfwdP t s hst.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hst.le)
          (show α ≤ (a : ℝ) by linarith))
        (by linarith))
      linarith [hfwdQ t s hst.le]
  · rintro ⟨⟨P, K₁, α, β, hK₁, hα, hβ, hidem, hcomm, hfwdP, hbwdQ⟩, K₂, a, hg⟩
    have hP_bd : ∀ s : ℝ, ‖P s‖ ≤ K₁ := fun s ↦ by
      have h1 := hfwdP s s le_rfl
      simpa [hΦ s, div_self (hμ.ne_zero s)] using h1
    have hQ_bd : ∀ s : ℝ, ‖ContinuousLinearMap.id ℝ E - P s‖ ≤ K₁ := fun s ↦ by
      have h1 := hbwdQ s s le_rfl
      simpa [hΦ s, div_self (hμ.ne_zero s)] using h1
    have hK₂ : 1 ≤ K₂ := hg.1
    have ha : 0 ≤ a := hg.2.1
    have hK₁₂ : K₁ ≤ K₁ * K₂ := le_mul_of_one_le_right (by linarith) hK₂
    refine ⟨P, K₁ * K₂, α, β, a, one_le_mul_of_one_le_of_one_le hK₁ hK₂, hα, hβ, ha,
      hidem, hcomm, ?_, ?_, ?_, ?_⟩
    · intro t s hst
      exact (hfwdP t s hst).trans
        (mul_le_mul_of_nonneg_right hK₁₂ (Real.rpow_nonneg (hμ.div_pos t s).le _))
    · intro t s hts
      exact (hbwdQ t s hts).trans
        (mul_le_mul_of_nonneg_right hK₁₂ (Real.rpow_nonneg (hμ.div_pos t s).le _))
    · intro t s hts
      calc
        ‖(Φ t s).comp (P s)‖ ≤ ‖Φ t s‖ * ‖P s‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₂ * (μ t / μ s) ^ (-a)) * K₁ :=
          mul_le_mul (hg.bound_of_ge hμ hts) (hP_bd s) (norm_nonneg _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _))
        _ = (K₁ * K₂) * (μ t / μ s) ^ (-a) := by ring
    · intro t s hst
      calc
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
            ≤ ‖Φ t s‖ * ‖ContinuousLinearMap.id ℝ E - P s‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K₂ * (μ t / μ s) ^ a) * K₁ :=
          mul_le_mul (hg.bound_of_le hμ hst) (hQ_bd s) (norm_nonneg _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _))
        _ = (K₁ * K₂) * (μ t / μ s) ^ a := by ring

/-- Continuous-time uniform strong `μ`-dichotomy holds if and only if both uniform
`μ`-dichotomy and uniform `μ`-bounded growth hold for an invertible whole-line evolution
family. -/
theorem hasContUniformStrongMuDichotomy_iff_evol {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) :
    HasContUniformStrongMuDichotomy Φ μ ↔
      HasContUniformZMuDichotomy Φ μ ∧ HasContUniformMuGrowth Φ μ :=
  hasContUniformStrongMuDichotomy_iff_of_diag hΦ.diag hμ

/-- Continuous-time benchmark witness: the scalar evolution `scalarRateEvol μ` admits a uniform
strong `μ`-dichotomy for any continuous growth rate `μ`. -/
theorem scalarRateEvol_hasContUniformStrongMuDichotomy {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) :
    HasContUniformStrongMuDichotomy (scalarRateEvol μ) μ := by
  have hdiag : ∀ t : ℝ, scalarRateEvol μ t t = ContinuousLinearMap.id ℝ ℝ := fun t ↦ by
    refine ContinuousLinearMap.ext_ring ?_
    simp [scalarRateEvol_apply, hμ.ne_zero t]
  refine (hasContUniformStrongMuDichotomy_iff_of_diag hdiag hμ).mpr ⟨?_, 1, 1,
    scalarRateEvol_hasGrowth_self hμ⟩
  have h0_spec : (0 : EReal) ∉ contExtendedSpectrum (scalarRateEvol μ) μ := by
    rw [scalarRateEvol_spectrum_self hμ, mem_singleton_iff]
    exact EReal.coe_ne_coe_iff.mpr zero_ne_one
  have h0_res : (0 : EReal) ∈ contExtendedResolvent (scalarRateEvol μ) μ :=
    not_not.mp h0_spec
  rw [mem_contExtendedResolvent_iff, ← EReal.coe_zero, hasContExtendedDichotomy_coe_iff,
    shiftedEvol_zero] at h0_res
  exact h0_res

end StrongDichotomy

end Papers.arxiv_2507_21940
