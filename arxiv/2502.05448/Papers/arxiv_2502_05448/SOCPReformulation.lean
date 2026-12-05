module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05448.MomentDuality

import Mathlib.Topology.Sion

/-!
# Second-Order Cone Reformulation of DR-CVaR Constraints (Theorem 1)

This module formalizes Theorem 1 of Section IV.C ("Tractable MPC Formulation") of Jingyi Wu and
Chao Ning, *Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **SOCP program and feasibility**: `IsSOCPFeasible`, `socpTighteningMargin`, unconditional
   feasibility `socpFeasibleSet_nonempty`, equivalence with componentwise `LocalMomentDualFeasible`
   multipliers (`exists_socp_multipliers_iff_localMomentDualFeasible`), and weighted-mean lower
   bound `socpTighteningMargin_ge_weighted_mean`.
2. **Exact DR-CVaR to SOCP reformulation (Theorem 1)**: Slater attainment
   `isLeast_socpFeasibleSet_of_slater`, exact scalar equivalence
   `satisfiesDRCVaRConstraint_iff_socpTighteningMargin` via Sion's minimax theorem, stacked vector
   box reformulation `forall_satisfiesDRCVaRConstraint_iff_mem_boxSet`, worst-case support
   sufficiency (`satisfiesDRCVaRConstraint_of_forall_mem_support`,
   `mem_socpTightenedBox_of_forall_add_mem_boxSet`), and a concrete non-degenerate two-mode
   witness (`exists_nondegenerate_socp_margin_witness`).

## Main declarations

- `Papers.arxiv_2502_05448.IsSOCPFeasible`,
  `Papers.arxiv_2502_05448.isSOCPFeasible_def`,
  `Papers.arxiv_2502_05448.isSOCPFeasible_iff`,
  `Papers.arxiv_2502_05448.socpTighteningMargin`,
  `Papers.arxiv_2502_05448.socpTighteningMargin_def`,
  `Papers.arxiv_2502_05448.socpFeasibleSet_nonempty`,
  `Papers.arxiv_2502_05448.exists_socp_multipliers_iff_localMomentDualFeasible`,
  `Papers.arxiv_2502_05448.weighted_mean_le_of_isSOCPFeasible`,
  `Papers.arxiv_2502_05448.bddBelow_socpFeasibleSet`,
  `Papers.arxiv_2502_05448.socpTighteningMargin_ge_weighted_mean`.
- `Papers.arxiv_2502_05448.isLeast_socpFeasibleSet_of_slater`,
  `Papers.arxiv_2502_05448.satisfiesDRCVaRConstraint_iff_socpTighteningMargin`,
  `Papers.arxiv_2502_05448.forall_satisfiesDRCVaRConstraint_iff_mem_boxSet`,
  `Papers.arxiv_2502_05448.satisfiesDRCVaRConstraint_of_forall_mem_support`,
  `Papers.arxiv_2502_05448.mem_socpTightenedBox_of_forall_add_mem_boxSet`,
  `Papers.arxiv_2502_05448.exists_nondegenerate_socp_margin_witness`.

## Source correspondence

Corresponds to Theorem 1 (`\label{cons_reformulation}`, stacked box form, lines 294–342) of
`main.tex` (`arXiv:2502.05448v1`):

- SOCP program (`\label{theorem1's optimization probelm}`, lines 305–338): `IsSOCPFeasible`,
  `socpTighteningMargin`, `socpFeasibleSet_nonempty`, `socpTighteningMargin_ge_weighted_mean`,
  `isLeast_socpFeasibleSet_of_slater`.
- Scalar equivalence (`\label{ith inequality}`, lines 294–303):
  `satisfiesDRCVaRConstraint_iff_socpTighteningMargin`.
- Stacked vector box form (lines 340–342): `forall_satisfiesDRCVaRConstraint_iff_mem_boxSet`,
  `satisfiesDRCVaRConstraint_of_forall_mem_support`,
  `mem_socpTightenedBox_of_forall_add_mem_boxSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. SOCP Program and Exact DR-CVaR Reformulation -/

section SOCPReformulation

private lemma integrable_max_affine' {c₀ c₁ : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hint : Integrable (fun ξ : ℝ ↦ ξ) ρ) :
    Integrable (fun ξ : ℝ ↦ max (c₀ + c₁ * ξ) 0) ρ :=
  ((integrable_const c₀).add (hint.const_mul c₁)).sup (integrable_const 0)

private lemma integral_ennreal_smul_add' {ν₁ ν₂ : Measure ℝ} {g : ℝ → ℝ}
    (h₁ : Integrable g ν₁) (h₂ : Integrable g ν₂) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    (∫ ξ : ℝ, g ξ ∂(ENNReal.ofReal θ₁ • ν₁ + ENNReal.ofReal θ₂ • ν₂)) =
      θ₁ * (∫ ξ : ℝ, g ξ ∂ν₁) + θ₂ * (∫ ξ : ℝ, g ξ ∂ν₂) := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hθ₁,
    ENNReal.toReal_ofReal hθ₂, smul_eq_mul, smul_eq_mul]

private lemma integral_finsetSum_smul_max_affine {M : ℕ} {γ : Fin M → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    {ρ : Fin M → Measure ℝ} (hprob : ∀ j, IsProbabilityMeasure (ρ j))
    (hint : ∀ j, Integrable (fun ξ : ℝ ↦ ξ) (ρ j)) (c₀ c₁ : ℝ) :
    (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂(∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j)) =
      ∑ j : Fin M, γ j * (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂(ρ j)) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ j), smul_eq_mul]
  · intro j _
    have _ : IsProbabilityMeasure (ρ j) := hprob j
    exact (integrable_max_affine' (hint j)).smul_measure ENNReal.ofReal_ne_top

/-- Joint feasibility predicate for the second-order cone program computing the scalar constraint
tightening margin `\eta` for bound index `i : Fin 2` and risk tolerance `\varepsilon`. -/
def IsSOCPFeasible {M : ℕ} (a b ε : ℝ) (i : Fin 2) (γ μ sigma : Fin M → ℝ) (η β : ℝ)
    (t ω Ω φ₁ φ₂ ψ₁ ψ₂ : Fin M → ℝ) : Prop :=
  ε * β + ∑ j : Fin M, γ j * (t j + μ j * ω j + (sigma j + μ j ^ 2) * Ω j) ≤ 0 ∧
    ∀ j : Fin M,
      IsSOCQuadraticNonneg a b (Ω j) (ω j) (t j) (φ₁ j) (φ₂ j) ∧
      IsSOCQuadraticNonneg a b (Ω j) (ω j - boundSign i) (t j + β + η) (ψ₁ j) (ψ₂ j)

/-- Definitional unfolding of `IsSOCPFeasible`. -/
theorem isSOCPFeasible_def {M : ℕ} (a b ε : ℝ) (i : Fin 2) (γ μ sigma : Fin M → ℝ) (η β : ℝ)
    (t ω Ω φ₁ φ₂ ψ₁ ψ₂ : Fin M → ℝ) :
    IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂ =
      (ε * β + ∑ j : Fin M, γ j * (t j + μ j * ω j + (sigma j + μ j ^ 2) * Ω j) ≤ 0 ∧
        ∀ j : Fin M,
          IsSOCQuadraticNonneg a b (Ω j) (ω j) (t j) (φ₁ j) (φ₂ j) ∧
          IsSOCQuadraticNonneg a b (Ω j) (ω j - boundSign i) (t j + β + η) (ψ₁ j) (ψ₂ j)) :=
  rfl

/-- Characterization of `IsSOCPFeasible`. -/
@[simp, grind =]
theorem isSOCPFeasible_iff {M : ℕ} {a b ε : ℝ} {i : Fin 2} {γ μ sigma : Fin M → ℝ} {η β : ℝ}
    {t ω Ω φ₁ φ₂ ψ₁ ψ₂ : Fin M → ℝ} :
    IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂ ↔
      ε * β + ∑ j : Fin M, γ j * (t j + μ j * ω j + (sigma j + μ j ^ 2) * Ω j) ≤ 0 ∧
        ∀ j : Fin M,
          IsSOCQuadraticNonneg a b (Ω j) (ω j) (t j) (φ₁ j) (φ₂ j) ∧
          IsSOCQuadraticNonneg a b (Ω j) (ω j - boundSign i) (t j + β + η) (ψ₁ j) (ψ₂ j) :=
  Iff.rfl

/-- Optimal scalar SOCP tightening margin `\eta_{i,t}^{(\tau)}` defined as the infimum of all
SOCP-feasible tightening values `\eta`. -/
noncomputable def socpTighteningMargin {M : ℕ} (a b ε : ℝ) (i : Fin 2)
    (γ μ sigma : Fin M → ℝ) : ℝ :=
  sInf {η : ℝ | ∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂, IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂}

/-- Definitional unfolding of `socpTighteningMargin`. -/
theorem socpTighteningMargin_def {M : ℕ} (a b ε : ℝ) (i : Fin 2)
    (γ μ sigma : Fin M → ℝ) :
    socpTighteningMargin a b ε i γ μ sigma =
      sInf {η : ℝ | ∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂,
        IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂} :=
  rfl

/-- Unconditional nonemptiness of the SOCP feasible set via an explicit worst-case linear
upper-envelope witness. -/
theorem socpFeasibleSet_nonempty {M : ℕ} (a b ε : ℝ) (i : Fin 2) (γ μ sigma : Fin M → ℝ) :
    {η : ℝ | ∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂,
      IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂}.Nonempty := by
  let s : ℝ := boundSign i; let η : ℝ := |s| * max |a| |b|
  refine ⟨η, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ max s 0, fun _ ↦ max (-s) 0, isSOCPFeasible_iff.mpr ⟨by simp, fun _ ↦ ⟨?_, ?_⟩⟩⟩
  · rw [isSOCQuadraticNonneg_iff]; exact ⟨le_rfl, le_rfl, le_rfl, by simp, by simp⟩
  · rw [isSOCQuadraticNonneg_iff]
    have hs_decomp : max s 0 - max (-s) 0 = s := by
      rcases le_total 0 s with hs | hs <;> simp [hs]
    have hs_abs : max s 0 + max (-s) 0 = |s| := by
      rcases le_total 0 s with hs | hs <;> simp [hs, abs_of_nonneg, abs_of_nonpos]
    have hb_le : b * max s 0 ≤ max |a| |b| * max s 0 :=
      mul_le_mul_of_nonneg_right ((le_abs_self b).trans (le_max_right |a| |b|)) (le_max_right s 0)
    have ha_le : (-a) * max (-s) 0 ≤ max |a| |b| * max (-s) 0 :=
      mul_le_mul_of_nonneg_right ((neg_le_abs a).trans (le_max_left |a| |b|)) (le_max_right (-s) 0)
    refine ⟨le_rfl, le_max_right s 0, le_max_right (-s) 0, ?_, ?_⟩
    · dsimp [η]
      calc 0 ≤ max |a| |b| * (max s 0 + max (-s) 0) -
              (b * max s 0 + (-a) * max (-s) 0) := by linarith
        _ = 0 + (0 + 0 + |s| * max |a| |b|) - b * max s 0 + a * max (-s) 0 := by
            rw [hs_abs]; ring
    · change ((0 : ℝ) - s + max s 0 - max (-s) 0) ^ 2 ≤
        4 * 0 * (0 + 0 + η - b * max s 0 + a * max (-s) 0)
      rw [(by linarith : (0 : ℝ) - s + max s 0 - max (-s) 0 = 0)]; simp

/-- Equivalence between existence of SOCP multipliers `(φ₁, φ₂, ψ₁, ψ₂)` and componentwise
`LocalMomentDualFeasible` constraints on `[a, b]` (`a ≤ b`). -/
theorem exists_socp_multipliers_iff_localMomentDualFeasible {M : ℕ} {a b ε : ℝ} (hab : a ≤ b)
    (i : Fin 2) (γ μ sigma : Fin M → ℝ) (η : ℝ) :
    (∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂, IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂) ↔
      ∃ (β : ℝ) (t ω Ω : Fin M → ℝ),
        ε * β + ∑ j : Fin M, γ j * (t j + μ j * ω j + (sigma j + μ j ^ 2) * Ω j) ≤ 0 ∧
          ∀ j : Fin M, LocalMomentDualFeasible a b (-η - β) (boundSign i) (t j) (ω j) (Ω j) := by
  constructor
  · rintro ⟨β, t, ω, Ω, φ₁, φ₂, ψ₁, ψ₂, hlin, hsoc⟩
    refine ⟨β, t, ω, Ω, hlin, fun j ↦ ?_⟩
    rw [localMomentDualFeasible_iff_exists_isSOCQuadraticNonneg hab]
    refine ⟨⟨φ₁ j, φ₂ j, (hsoc j).1⟩, ⟨ψ₁ j, ψ₂ j, ?_⟩⟩
    have h2 := (hsoc j).2
    rwa [(by ring : t j - (-η - β) = t j + β + η)]
  · rintro ⟨β, t, ω, Ω, hlin, hdual⟩
    have h1 : ∀ j : Fin M, ∃ p : ℝ × ℝ, IsSOCQuadraticNonneg a b (Ω j) (ω j) (t j) p.1 p.2 :=
      fun j ↦
        let ⟨p₁, p₂, hp⟩ :=
          ((localMomentDualFeasible_iff_exists_isSOCQuadraticNonneg hab).mp (hdual j)).1
        ⟨(p₁, p₂), hp⟩
    have h2 : ∀ j : Fin M, ∃ p : ℝ × ℝ,
        IsSOCQuadraticNonneg a b (Ω j) (ω j - boundSign i) (t j + β + η) p.1 p.2 := fun j ↦ by
      obtain ⟨p₁, p₂, hp⟩ :=
        ((localMomentDualFeasible_iff_exists_isSOCQuadraticNonneg hab).mp (hdual j)).2
      rw [(by ring : t j - (-η - β) = t j + β + η)] at hp
      exact ⟨(p₁, p₂), hp⟩
    exact ⟨β, t, ω, Ω, fun j ↦ (h1 j).choose.1, fun j ↦ (h1 j).choose.2,
      fun j ↦ (h2 j).choose.1, fun j ↦ (h2 j).choose.2,
      hlin, fun j ↦ ⟨(h1 j).choose_spec, (h2 j).choose_spec⟩⟩

/-- Every SOCP-feasible value `η` is bounded below by the weighted signed mean
`∑ j, γ j * (boundSign i * μ j)`. -/
theorem weighted_mean_le_of_isSOCPFeasible {M : ℕ} {a b ε : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ} {η β : ℝ} {t ω Ω φ₁ φ₂ ψ₁ ψ₂ : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b)
    (hsigma : ∀ j : Fin M, 0 ≤ sigma j)
    (hfeas : IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂) :
    ∑ j : Fin M, γ j * (boundSign i * μ j) ≤ η := by
  by_cases hM : M = 0
  · subst hM; simp at hγ_sum
  have hab : a ≤ b := (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).1.trans (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).2
  obtain ⟨β', t', ω', Ω', hlin, hdual⟩ :=
    (exists_socp_multipliers_iff_localMomentDualFeasible hab i γ μ sigma η).mp
      ⟨β, t, ω, Ω, φ₁, φ₂, ψ₁, ψ₂, hfeas⟩
  have hterm : ∀ j : Fin M,
      ε * (boundSign i * μ j - β' - η) ≤ t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j := by
    intro j
    rcases localMomentDualFeasible_iff.mp (hdual j) with ⟨hΩ, hq⟩
    rcases hq (μ j) (hμ j) with ⟨hq₁, hq₂⟩
    have hsigΩ : 0 ≤ sigma j * Ω' j := mul_nonneg (hsigma j) hΩ
    set A : ℝ := t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j
    have hA_nonneg : 0 ≤ A := hq₁.trans (by dsimp [A]; linarith)
    have hA_affine : boundSign i * μ j - β' - η ≤ A := by dsimp [A]; linarith
    calc ε * (boundSign i * μ j - β' - η)
        = (1 - ε) * 0 + ε * (boundSign i * μ j - β' - η) := by ring
      _ ≤ (1 - ε) * A + ε * A :=
          add_le_add (mul_le_mul_of_nonneg_left hA_nonneg (sub_nonneg.mpr hε.2.le))
            (mul_le_mul_of_nonneg_left hA_affine hε.1.le)
      _ = A := by ring
  have hsum_le : ∑ j : Fin M, γ j * (ε * (boundSign i * μ j - β' - η)) ≤
      ∑ j : Fin M, γ j * (t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hγ j)
  have hsum_expand : ∑ j : Fin M, γ j * (ε * (boundSign i * μ j - β' - η)) =
      ε * (∑ j : Fin M, γ j * (boundSign i * μ j)) - ε * β' - ε * η := by
    have hterm_eq : ∀ j : Fin M, γ j * (ε * (boundSign i * μ j - β' - η)) =
        ε * (γ j * (boundSign i * μ j)) - (ε * β' + ε * η) * γ j := fun j ↦ by ring
    simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hγ_sum]; ring
  exact le_of_mul_le_mul_left
    (by linarith : ε * (∑ j : Fin M, γ j * (boundSign i * μ j)) ≤ ε * η) hε.1

/-- Boundedness below of the SOCP feasible set under simplex weights and interval means. -/
theorem bddBelow_socpFeasibleSet {M : ℕ} {a b ε : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b)
    (hsigma : ∀ j : Fin M, 0 ≤ sigma j) :
    BddBelow {η : ℝ | ∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂,
      IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂} :=
  ⟨∑ j : Fin M, γ j * (boundSign i * μ j), fun _ ⟨_, _, _, _, _, _, _, _, hfeas⟩ ↦
    weighted_mean_le_of_isSOCPFeasible hε hγ hγ_sum hμ hsigma hfeas⟩

/-- Lower bound on `socpTighteningMargin` by the mixture-weighted signed mean. -/
theorem socpTighteningMargin_ge_weighted_mean {M : ℕ} {a b ε : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b)
    (hsigma : ∀ j : Fin M, 0 ≤ sigma j) :
    ∑ j : Fin M, γ j * (boundSign i * μ j) ≤ socpTighteningMargin a b ε i γ μ sigma :=
  le_csInf (socpFeasibleSet_nonempty a b ε i γ μ sigma) fun _ ⟨_, _, _, _, _, _, _, _, hfeas⟩ ↦
    weighted_mean_le_of_isSOCPFeasible hε hγ hγ_sum hμ hsigma hfeas

private lemma abs_max_zero_sub_max_zero_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv]
    exact (by linarith : v ≤ v - u).trans ((le_abs_self (v - u)).trans_eq (abs_sub_comm v u))
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu]
    exact (by linarith : u ≤ u - v).trans (le_abs_self (u - v))
  · rw [max_eq_left hu, max_eq_left hv]

private lemma continuous_integral_max_sub (C s : ℝ) (ρ₀ : Measure ℝ) [IsProbabilityMeasure ρ₀]
    (hint : Integrable (fun ξ : ℝ ↦ ξ) ρ₀) :
    Continuous (fun x : ℝ ↦ ∫ ξ : ℝ, max (C + s * ξ - x) 0 ∂ρ₀) := by
  rw [Metric.continuous_iff]
  intro x₁ δ₀ hδ₀
  refine ⟨δ₀, hδ₀, fun {x₂} hx₂ ↦ ?_⟩
  have hint₁ : Integrable (fun ξ : ℝ ↦ max ((C - x₁) + s * ξ) 0) ρ₀ := integrable_max_affine' hint
  have hint₂ : Integrable (fun ξ : ℝ ↦ max ((C - x₂) + s * ξ) 0) ρ₀ := integrable_max_affine' hint
  have heq : ∀ z : ℝ, (fun ξ : ℝ ↦ max (C + s * ξ - z) 0) =
      fun ξ : ℝ ↦ max ((C - z) + s * ξ) 0 := fun z ↦ by ext ξ; ring_nf
  rw [heq x₁, heq x₂, Real.dist_eq, ← integral_sub hint₂ hint₁]
  have habs_int : |∫ ξ : ℝ, (max ((C - x₂) + s * ξ) 0 - max ((C - x₁) + s * ξ) 0) ∂ρ₀| ≤
      ∫ ξ : ℝ, |max ((C - x₂) + s * ξ) 0 - max ((C - x₁) + s * ξ) 0| ∂ρ₀ :=
    abs_integral_le_integral_abs
  have hpoint : ∀ ξ : ℝ, |max ((C - x₂) + s * ξ) 0 - max ((C - x₁) + s * ξ) 0| ≤ |x₂ - x₁| :=
    fun ξ ↦ (abs_max_zero_sub_max_zero_le _ _).trans_eq
      ((by ring : ((C - x₂) + s * ξ) - ((C - x₁) + s * ξ) = x₁ - x₂) ▸ abs_sub_comm x₁ x₂)
  have hmono : (∫ ξ : ℝ, |max ((C - x₂) + s * ξ) 0 - max ((C - x₁) + s * ξ) 0| ∂ρ₀) ≤
      ∫ _ : ℝ, |x₂ - x₁| ∂ρ₀ :=
    integral_mono (hint₂.sub hint₁).abs (integrable_const _) hpoint
  rw [integral_const, probReal_univ, one_smul] at hmono
  rw [Real.dist_eq] at hx₂; linarith

private lemma clamp_cvar_obj_le {a b ε C s β : ℝ} {P : Measure ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hP_prob : IsProbabilityMeasure P)
    (hP_supp : P (Set.Icc a b)ᶜ = 0) (hP_int : Integrable (fun ξ : ℝ ↦ ξ) P) :
    let β_min : ℝ := C + min (s * a) (s * b)
    let β_max : ℝ := C + max (s * a) (s * b)
    let β' : ℝ := max β_min (min β β_max)
    β' + ε⁻¹ * (∫ ξ : ℝ, max (C + s * ξ - β') 0 ∂P) ≤
      β + ε⁻¹ * (∫ ξ : ℝ, max (C + s * ξ - β) 0 ∂P) := by
  intro β_min β_max β'
  have hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc a b := ae_iff.mpr hP_supp
  have hs_bounds : ∀ ξ ∈ Set.Icc a b, β_min ≤ C + s * ξ ∧ C + s * ξ ≤ β_max := by
    intro ξ hξ
    rcases le_total 0 s with hs | hs
    · have h1 := mul_le_mul_of_nonneg_left hξ.1 hs; have h2 := mul_le_mul_of_nonneg_left hξ.2 hs
      exact ⟨by dsimp [β_min]; linarith [min_le_left (s * a) (s * b)],
        by dsimp [β_max]; linarith [le_max_right (s * a) (s * b)]⟩
    · have h1 := mul_le_mul_of_nonpos_left hξ.2 hs; have h2 := mul_le_mul_of_nonpos_left hξ.1 hs
      exact ⟨by dsimp [β_min]; linarith [min_le_right (s * a) (s * b)],
        by dsimp [β_max]; linarith [le_max_left (s * a) (s * b)]⟩
  have hβ_minmax : β_min ≤ β_max := by
    dsimp [β_min, β_max]; linarith [min_le_max (a := s * a) (b := s * b)]
  by_cases hlow : β < β_min
  · rw [show β' = β_min from max_eq_left ((min_le_left β β_max).trans hlow.le)]
    have hint_β : Integrable (fun ξ : ℝ ↦ max ((C - β) + s * ξ) 0) P :=
      integrable_max_affine' hP_int
    rw [(by ext ξ; ring_nf : (fun ξ : ℝ ↦ max (C + s * ξ - β) 0) = fun ξ ↦ max ((C - β) + s * ξ) 0)]
    have hae_eq : (fun ξ : ℝ ↦ max (C + s * ξ - β_min) 0) =ᵐ[P]
        fun ξ : ℝ ↦ max ((C - β) + s * ξ) 0 - (β_min - β) :=
      hae.mono fun ξ hξ ↦ by
        dsimp only
        rw [max_eq_left (sub_nonneg.mpr (hs_bounds ξ hξ).1),
          max_eq_left (by linarith [(hs_bounds ξ hξ).1])]
        ring
    rw [integral_congr_ae hae_eq, integral_sub hint_β (integrable_const (β_min - β)),
      integral_const, probReal_univ, one_smul]
    have hmul : (β_min - β) * 1 ≤ (β_min - β) * ε⁻¹ :=
      mul_le_mul_of_nonneg_left (one_lt_inv₀ hε.1 |>.mpr hε.2).le (sub_pos.mpr hlow).le
    nlinarith
  · push Not at hlow
    by_cases hhigh : β_max < β
    · rw [show β' = β_max by dsimp [β']; rw [min_eq_right hhigh.le, max_eq_right hβ_minmax]]
      have hz₁ : (fun ξ : ℝ ↦ max (C + s * ξ - β_max) 0) =ᵐ[P] 0 :=
        hae.mono fun ξ hξ ↦ by
          simp only [Pi.zero_apply, max_eq_right_iff]; linarith [(hs_bounds ξ hξ).2]
      have hz₂ : (fun ξ : ℝ ↦ max (C + s * ξ - β) 0) =ᵐ[P] 0 :=
        hae.mono fun ξ hξ ↦ by
          simp only [Pi.zero_apply, max_eq_right_iff]; linarith [(hs_bounds ξ hξ).2]
      rw [integral_congr_ae hz₁, integral_congr_ae hz₂]; simp [hhigh.le]
    · push Not at hhigh
      rw [show β' = β by dsimp [β']; rw [min_eq_left hhigh, max_eq_right hlow]]

private lemma integral_max_sub_convex_ineq (C s : ℝ) {ρ₀ : Measure ℝ}
    [IsProbabilityMeasure ρ₀] (hint : Integrable (fun ξ : ℝ ↦ ξ) ρ₀)
    (x₁ x₂ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (∫ ξ : ℝ, max (C + s * ξ - (u * x₁ + v * x₂)) 0 ∂ρ₀) ≤
      u * (∫ ξ : ℝ, max (C + s * ξ - x₁) 0 ∂ρ₀) + v * (∫ ξ : ℝ, max (C + s * ξ - x₂) 0 ∂ρ₀) := by
  have heq : ∀ z : ℝ, (fun ξ : ℝ ↦ max (C + s * ξ - z) 0) =
      fun ξ : ℝ ↦ max ((C - z) + s * ξ) 0 := fun z ↦ by ext ξ; ring_nf
  rw [heq x₁, heq x₂, heq (u * x₁ + v * x₂)]
  have hint₁ : Integrable (fun ξ : ℝ ↦ max ((C - x₁) + s * ξ) 0) ρ₀ := integrable_max_affine' hint
  have hint₂ : Integrable (fun ξ : ℝ ↦ max ((C - x₂) + s * ξ) 0) ρ₀ := integrable_max_affine' hint
  have hpt : ∀ ξ : ℝ, max ((C - (u * x₁ + v * x₂)) + s * ξ) 0 ≤
      u * max ((C - x₁) + s * ξ) 0 + v * max ((C - x₂) + s * ξ) 0 := fun ξ ↦ by
    refine max_le ?_ (add_nonneg (mul_nonneg hu (le_max_right _ _))
      (mul_nonneg hv (le_max_right _ _)))
    have hid : (C - (u * x₁ + v * x₂)) + s * ξ =
        u * ((C - x₁) + s * ξ) + v * ((C - x₂) + s * ξ) := by
      calc (C - (u * x₁ + v * x₂)) + s * ξ =
            (u + v) * (C + s * ξ) - (u * x₁ + v * x₂) := by rw [huv, one_mul]; ring
        _ = u * ((C - x₁) + s * ξ) + v * ((C - x₂) + s * ξ) := by ring
    rw [hid]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
  have hm := integral_mono (integrable_max_affine' hint)
    ((hint₁.const_mul u).add (hint₂.const_mul v)) hpt
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (hint₁.const_mul u) (hint₂.const_mul v),
    integral_const_mul, integral_const_mul] at hm
  exact hm

private lemma continuous_sum_univ {M : ℕ} {f : Fin M → ℝ → ℝ}
    (hf : ∀ j : Fin M, Continuous (f j)) : Continuous (fun x : ℝ ↦ ∑ j : Fin M, f j x) := by
  suffices h : ∀ s : Finset (Fin M), Continuous (fun x : ℝ ↦ ∑ j ∈ s, f j x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [(by ext x; exact Finset.sum_insert ha :
      (fun x : ℝ ↦ ∑ j ∈ insert a s, f j x) = (f a + fun x : ℝ ↦ ∑ j ∈ s, f j x))]
    exact (hf a).add ih

private lemma exists_uniform_beta_of_drcvar {M : ℕ} {a b ε C : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j) (hγ_sum : ∑ j : Fin M, γ j = 1)
    (h_drcvar : ∀ P ∈ mixtureAmbiguitySet γ (Set.Icc a b) μ sigma,
      ∃ β : ℝ, β + ε⁻¹ * (∫ ξ : ℝ, max (C + boundSign i * ξ - β) 0 ∂P) ≤ 0) :
    ∃ βStar : ℝ, ∀ ρ : Fin M → Measure ℝ,
      (∀ j : Fin M, ρ j ∈ localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)) →
      βStar + ε⁻¹ *
        (∑ j : Fin M, γ j * (∫ ξ : ℝ, max (C + boundSign i * ξ - βStar) 0 ∂(ρ j))) ≤ 0 := by
  let s : ℝ := boundSign i
  let β_min : ℝ := C + min (s * a) (s * b); let β_max : ℝ := C + max (s * a) (s * b)
  let X : Set ℝ := Set.Icc β_min β_max
  have hβ_minmax : β_min ≤ β_max := by
    dsimp [β_min, β_max]; linarith [min_le_max (a := s * a) (b := s * b)]
  have ne_X : X.Nonempty := Set.nonempty_Icc.mpr hβ_minmax
  have cX : Convex ℝ X := convex_Icc β_min β_max; have kX : IsCompact X := isCompact_Icc
  let evalTuple (ρ : Fin M → Measure ℝ) (x : ℝ) : ℝ :=
    ∑ j : Fin M, γ j * (∫ ξ : ℝ, max (C + s * ξ - x) 0 ∂(ρ j))
  let Y : Set (ℝ → ℝ) := {y : ℝ → ℝ | ∃ ρ : Fin M → Measure ℝ,
    (∀ j : Fin M, ρ j ∈ localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)) ∧ y = evalTuple ρ}
  have cY : Convex ℝ Y := by
    rintro _ ⟨ρ₁, hρ₁, rfl⟩ _ ⟨ρ₂, hρ₂, rfl⟩ u v hu hv huv
    refine ⟨fun j ↦ ENNReal.ofReal u • ρ₁ j + ENNReal.ofReal v • ρ₂ j,
      fun j ↦ ennreal_smul_add_mem_localAmbiguitySet (hρ₁ j) (hρ₂ j) hu hv huv, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [evalTuple]
    have hterm : ∀ j : Fin M,
        γ j *
            (∫ ξ : ℝ, max (C + s * ξ - x) 0
              ∂(ENNReal.ofReal u • ρ₁ j + ENNReal.ofReal v • ρ₂ j)) =
          u * (γ j * (∫ ξ : ℝ, max (C + s * ξ - x) 0 ∂(ρ₁ j))) +
            v * (γ j * (∫ ξ : ℝ, max (C + s * ξ - x) 0 ∂(ρ₂ j))) := fun j ↦ by
      have _ : IsProbabilityMeasure (ρ₁ j) := (hρ₁ j).1
      have _ : IsProbabilityMeasure (ρ₂ j) := (hρ₂ j).1
      rw [(by ext ξ; ring_nf :
          (fun ξ : ℝ ↦ max (C + s * ξ - x) 0) = fun ξ ↦ max ((C - x) + s * ξ) 0),
        integral_ennreal_smul_add' (integrable_max_affine' (hρ₁ j).2.2.1)
          (integrable_max_affine' (hρ₂ j).2.2.1) hu hv]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  let f : ℝ → (ℝ → ℝ) → EReal := fun x y ↦ ((x + ε⁻¹ * y x : ℝ) : EReal)
  have hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun x : ℝ ↦ f x y) X := by
    rintro y ⟨ρ, hρ, rfl⟩
    have hy_cont : Continuous (evalTuple ρ) := continuous_sum_univ fun j ↦ by
      have _ : IsProbabilityMeasure (ρ j) := (hρ j).1
      exact continuous_const.mul (continuous_integral_max_sub C s (ρ j) (hρ j).2.2.1)
    exact (continuous_coe_real_ereal.comp
      (continuous_id.add (continuous_const.mul hy_cont))).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x : ℝ ↦ f x y) := by
    rintro y ⟨ρ, hρ, rfl⟩
    have hconv_real : ConvexOn ℝ X (fun x : ℝ ↦ x + ε⁻¹ * evalTuple ρ x) := by
      refine ⟨cX, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
      have heval_le : evalTuple ρ (u * x₁ + v * x₂) ≤ u * evalTuple ρ x₁ + v * evalTuple ρ x₂ := by
        dsimp [evalTuple]
        calc ∑ j : Fin M, γ j * (∫ ξ : ℝ, max (C + s * ξ - (u * x₁ + v * x₂)) 0 ∂(ρ j)) ≤
              ∑ j : Fin M, (u * (γ j * (∫ ξ : ℝ, max (C + s * ξ - x₁) 0 ∂(ρ j))) +
                v * (γ j * (∫ ξ : ℝ, max (C + s * ξ - x₂) 0 ∂(ρ j)))) :=
            Finset.sum_le_sum fun j _ ↦ by
              have _ : IsProbabilityMeasure (ρ j) := (hρ j).1
              have hmul := mul_le_mul_of_nonneg_left
                (integral_max_sub_convex_ineq C s (hρ j).2.2.1 x₁ x₂ u v hu hv huv) (hγ j)
              linarith
          _ = u * (∑ j : Fin M, γ j * (∫ ξ : ℝ, max (C + s * ξ - x₁) 0 ∂(ρ j))) +
                v * (∑ j : Fin M, γ j * (∫ ξ : ℝ, max (C + s * ξ - x₂) 0 ∂(ρ j))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left heval_le (inv_nonneg.mpr hε.1.le)]
    exact hconv_real.quasiconvexOn.monotone_comp
      (g := fun r : ℝ ↦ (r : EReal)) (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)
  have hfx : ∀ x ∈ X, UpperSemicontinuousOn (fun y : ℝ → ℝ ↦ f x y) Y := fun x _ ↦
    (continuous_coe_real_ereal.comp
      (continuous_const.add (continuous_const.mul (continuous_apply x))))
      |>.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y : ℝ → ℝ ↦ f x y) := by
    intro x _
    have hconc_real : ConcaveOn ℝ Y (fun y : ℝ → ℝ ↦ x + ε⁻¹ * y x) := by
      refine ⟨cY, fun y₁ _ y₂ _ u v hu hv huv ↦ le_of_eq ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc u * (x + ε⁻¹ * y₁ x) + v * (x + ε⁻¹ * y₂ x) =
            (u + v) * x + ε⁻¹ * (u * y₁ x + v * y₂ x) := by ring
        _ = x + ε⁻¹ * (u * y₁ x + v * y₂ x) := by rw [huv, one_mul]
    exact hconc_real.quasiconcaveOn.monotone_comp
      (g := fun r : ℝ ↦ (r : EReal)) (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)
  have hminimax := Sion.minimax' ne_X cX kX hfy hfy' cY hfx hfx'
  have hrhs_le : (⨆ y ∈ Y, ⨅ x ∈ X, f x y) ≤ (0 : EReal) := by
    refine iSup₂_le fun y ⟨ρ, hρ, hy⟩ ↦ ?_; subst hy
    let P : Measure ℝ := ∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j
    have hP_mem : P ∈ mixtureAmbiguitySet γ (Set.Icc a b) μ sigma := ⟨ρ, hρ, rfl⟩
    have hP_eval : ∀ x : ℝ, (∫ ξ : ℝ, max (C + s * ξ - x) 0 ∂P) = evalTuple ρ x := fun x ↦ by
      dsimp [P, evalTuple]
      simp_rw [(by ext ξ; ring_nf :
        (fun ξ : ℝ ↦ max (C + s * ξ - x) 0) = fun ξ ↦ max ((C - x) + s * ξ) 0)]
      exact integral_finsetSum_smul_max_affine hγ
        (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2.2.1) (C - x) s
    obtain ⟨β₀, hβ₀⟩ := h_drcvar P hP_mem
    let β' : ℝ := max β_min (min β₀ β_max)
    have hclamp := clamp_cvar_obj_le (C := C) (s := s) (β := β₀) hε
      (isProbabilityMeasure_of_mem_mixtureAmbiguitySet hγ hγ_sum hP_mem)
      (compl_null_of_mem_mixtureAmbiguitySet hP_mem)
      (integrable_id_of_mem_mixtureAmbiguitySet hP_mem)
    dsimp only at hclamp
    have hβ'_le : β' + ε⁻¹ * evalTuple ρ β' ≤ 0 := by
      rw [← hP_eval β']; exact hclamp.trans (by simpa [hP_eval β₀, s] using hβ₀)
    exact (iInf₂_le β' ⟨le_max_left _ _, max_le hβ_minmax (min_le_right _ _)⟩).trans
      (EReal.coe_le_coe_iff.mpr hβ'_le)
  have hlsc : LowerSemicontinuousOn (fun x : ℝ ↦ ⨆ y ∈ Y, f x y) X := fun x hx ↦
    lowerSemicontinuousWithinAt_iSup fun y ↦ lowerSemicontinuousWithinAt_iSup fun hy ↦ hfy y hy x hx
  obtain ⟨βStar, _, hβStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn ne_X kX hlsc
  have hsup_le : (⨆ y ∈ Y, f βStar y) ≤ (0 : EReal) :=
    (le_iInf₂ fun x hx ↦ hβStar_min hx).trans (hminimax ▸ hrhs_le)
  refine ⟨βStar, fun ρ hρ ↦ EReal.coe_le_coe_iff.mp ?_⟩
  exact (le_iSup₂ (f := fun y _ ↦ f βStar y) (evalTuple ρ) ⟨ρ, hρ, rfl⟩).trans hsup_le

private lemma weighted_sSup_le_of_forall_tuple {M : ℕ} {a b c₀ c₁ B : ℝ}
    {γ μ sigma : Fin M → ℝ}
    (hγ : ∀ j : Fin M, 0 ≤ γ j) (hγ_sum : ∑ j : Fin M, γ j = 1)
    (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b) (hsigma : ∀ j : Fin M, 0 ≤ sigma j)
    (h : ∀ ρ : Fin M → Measure ℝ,
      (∀ j : Fin M, ρ j ∈ localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)) →
      ∑ j : Fin M, γ j * (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂(ρ j)) ≤ B) :
    ∑ j : Fin M, γ j * sSup ((fun ρ₀ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ₀) ''
      localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)) ≤ B := by
  let S : Fin M → Set ℝ := fun j ↦
    (fun ρ₀ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ₀) ''
      localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)
  have hS_ne : ∀ j : Fin M, (S j).Nonempty := fun j ↦
    ⟨_, Measure.dirac (μ j), dirac_mem_localAmbiguitySet (hμ j) (hsigma j), rfl⟩
  refine le_of_forall_pos_le_add fun r hr ↦ ?_
  have hden_pos : (0 : ℝ) < ∑ j : Fin M, (γ j + 1) := by
    by_cases hM : M = 0
    · subst hM; simp at hγ_sum
    · have h0 : Fin M := ⟨0, Nat.pos_of_ne_zero hM⟩
      linarith [Finset.sum_lt_sum (f := γ) (g := fun j ↦ γ j + 1)
        (fun j _ ↦ by linarith) ⟨h0, Finset.mem_univ h0, by linarith⟩]
  let r' : ℝ := r / (∑ j : Fin M, (γ j + 1))
  have hr' : 0 < r' := div_pos hr hden_pos
  have hex : ∀ j : Fin M, ∃ ρ₀ ∈ localAmbiguitySet (Set.Icc a b) (μ j) (sigma j),
      sSup (S j) - r' < ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ₀ := fun j ↦ by
    obtain ⟨v, ⟨ρ₀, hρ₀, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hS_ne j) (sub_lt_self (sSup (S j)) hr')
    exact ⟨ρ₀, hρ₀, hv⟩
  let ρ : Fin M → Measure ℝ := fun j ↦ (hex j).choose
  have hsum_gt : ∑ j : Fin M, γ j * (sSup (S j) - r') ≤
      ∑ j : Fin M, γ j * (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂(ρ j)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hex j).choose_spec.2.le (hγ j)
  have hsum_expand : ∑ j : Fin M, γ j * (sSup (S j) - r') =
      (∑ j : Fin M, γ j * sSup (S j)) - (∑ j : Fin M, γ j) * r' := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hr'_le : (∑ j : Fin M, γ j) * r' ≤ r := by
    calc (∑ j : Fin M, γ j) * r' ≤ (∑ j : Fin M, (γ j + 1)) * r' :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ by linarith) hr'.le
      _ = r := by have hden_ne : ∑ j : Fin M, (γ j + 1) ≠ 0 := hden_pos.ne'; dsimp [r']; field_simp
  linarith [h ρ fun j ↦ (hex j).choose_spec.1]

private lemma exists_beta_weighted_sSup_le_of_drcvar {M : ℕ} {a b ε C : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b)
    (hsigma : ∀ j : Fin M, 0 ≤ sigma j)
    (h_drcvar : ∀ P ∈ mixtureAmbiguitySet γ (Set.Icc a b) μ sigma,
      ∃ β : ℝ, β + ε⁻¹ * (∫ ξ : ℝ, max (C + boundSign i * ξ - β) 0 ∂P) ≤ 0) :
    ∃ βStar : ℝ, ∑ j : Fin M, γ j *
      sSup ((fun ρ₀ : Measure ℝ ↦ ∫ ξ : ℝ, max ((C - βStar) + boundSign i * ξ) 0 ∂ρ₀) ''
        localAmbiguitySet (Set.Icc a b) (μ j) (sigma j)) ≤ -ε * βStar := by
  obtain ⟨βStar, hβStar⟩ := exists_uniform_beta_of_drcvar (C := C) hε hγ hγ_sum h_drcvar
  refine ⟨βStar, weighted_sSup_le_of_forall_tuple hγ hγ_sum hμ hsigma fun ρ hρ ↦ ?_⟩
  have h1 := hβStar ρ hρ
  simp_rw [(fun j ↦ by congr 1 with ξ; ring_nf : ∀ j : Fin M,
    (∫ ξ : ℝ, max ((C - βStar) + boundSign i * ξ) 0 ∂(ρ j)) =
      ∫ ξ : ℝ, max (C + boundSign i * ξ - βStar) 0 ∂(ρ j))]
  have hmul := mul_le_mul_of_nonneg_left h1 hε.1.le
  rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul] at hmul
  linarith

private lemma mem_socpFeasibleSet_of_dual_bound {M : ℕ} {a b ε η β : ℝ} (hab : a ≤ b)
    {i : Fin 2} {γ μ sigma B : Fin M → ℝ}
    (hγ : ∀ j : Fin M, 0 ≤ γ j) (hlin_B : ε * β + ∑ j : Fin M, γ j * B j ≤ 0)
    (hdual_ex : ∀ j : Fin M, ∃ p : ℝ × ℝ × ℝ,
      LocalMomentDualFeasible a b (-η - β) (boundSign i) p.1 p.2.1 p.2.2 ∧
        p.1 + μ j * p.2.1 + (sigma j + μ j ^ 2) * p.2.2 ≤ B j) :
    η ∈ {η' : ℝ | ∃ β' t' ω' Ω' φ₁ φ₂ ψ₁ ψ₂,
      IsSOCPFeasible a b ε i γ μ sigma η' β' t' ω' Ω' φ₁ φ₂ ψ₁ ψ₂} := by
  rw [Set.mem_ofPred_eq, exists_socp_multipliers_iff_localMomentDualFeasible hab]
  refine ⟨β, fun j ↦ (hdual_ex j).choose.1, fun j ↦ (hdual_ex j).choose.2.1,
    fun j ↦ (hdual_ex j).choose.2.2, ?_, fun j ↦ (hdual_ex j).choose_spec.1⟩
  have hsum_le : ∑ j : Fin M, γ j *
      ((hdual_ex j).choose.1 + μ j * (hdual_ex j).choose.2.1 +
        (sigma j + μ j ^ 2) * (hdual_ex j).choose.2.2) ≤ ∑ j : Fin M, γ j * B j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdual_ex j).choose_spec.2 (hγ j)
  linarith

/-- **Theorem 1 (Scalar DR-CVaR to SOCP reformulation)**: under simplex weights `γ`, risk
tolerance `ε ∈ (0, 1)`, interval component means `μ j ∈ [a, b]`, and nonnegative variance bounds
`0 ≤ sigma j`, the distributionally robust CVaR constraint holds if and only if
`boundSign i * zτ ≤ boundSign i * xBoundτ - socpTighteningMargin a b ε i γ μ sigma`. -/
theorem satisfiesDRCVaRConstraint_iff_socpTighteningMargin {M : ℕ} {zτ xBoundτ ε a b : ℝ}
    {i : Fin 2} {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) (hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b)
    (hsigma : ∀ j : Fin M, 0 ≤ sigma j) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ (Set.Icc a b) μ sigma ↔
      boundSign i * zτ ≤ boundSign i * xBoundτ - socpTighteningMargin a b ε i γ μ sigma := by
  by_cases hM : M = 0
  · subst hM; simp at hγ_sum
  have hab : a ≤ b := (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).1.trans (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).2
  set C : ℝ := boundSign i * (zτ - xBoundτ)
  have hmargin_iff :
      boundSign i * zτ ≤ boundSign i * xBoundτ - socpTighteningMargin a b ε i γ μ sigma ↔
        socpTighteningMargin a b ε i γ μ sigma ≤ -C := by
    dsimp [C]; constructor <;> intro h <;> linarith
  rw [hmargin_iff]
  constructor
  · intro hdrcvar
    obtain ⟨βStar, hweighted_sup⟩ := exists_beta_weighted_sSup_le_of_drcvar (C := C)
      hε hγ hγ_sum hμ hsigma ((satisfiesDRCVaRConstraint_iff_cvarShiftObj hε hγ hγ_sum).mp hdrcvar)
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    let δ : ℝ := ε * r; have hδ : 0 < δ := mul_pos hε.1 hr
    let S_j : Fin M → ℝ := fun j ↦
      sSup ((fun ρ₀ : Measure ℝ ↦ ∫ ξ : ℝ, max ((C - βStar) + boundSign i * ξ) 0 ∂ρ₀) ''
        localAmbiguitySet (Set.Icc a b) (μ j) (sigma j))
    have hsum_B : ∑ j : Fin M, γ j * (S_j j + δ) = (∑ j : Fin M, γ j * S_j j) + δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ_sum, one_mul]
    have hlin_B : ε * (βStar - r) + ∑ j : Fin M, γ j * (S_j j + δ) ≤ 0 := by
      have hβ_eq : ε * (βStar - r) = ε * βStar - δ := by dsimp [δ]; ring
      linarith
    exact csInf_le (bddBelow_socpFeasibleSet hε hγ hγ_sum hμ hsigma)
      (mem_socpFeasibleSet_of_dual_bound hab hγ hlin_B (η := -C + r) (β := βStar - r)
        (B := fun j ↦ S_j j + δ) fun j ↦ by
          obtain ⟨t₀, ω₀, Ω₀, hdual₀, hle₀⟩ := exists_localMomentDual_le_sSup_add_pos
            (c₀ := C - βStar) (c₁ := boundSign i) (hμ j) (hsigma j) hδ
          exact ⟨(t₀, ω₀, Ω₀), (by ring : -(-C + r) - (βStar - r) = C - βStar) ▸ hdual₀, hle₀⟩)
  · intro hmargin
    rw [satisfiesDRCVaRConstraint_iff_forall_pos_exists_beta hε hγ hγ_sum]
    rintro P ⟨ρ, hρ, rfl⟩ δ hδ
    obtain ⟨η, ⟨β, t, ω, Ω, φ₁, φ₂, ψ₁, ψ₂, hfeas⟩, hη_lt⟩ :=
      (csInf_lt_iff (bddBelow_socpFeasibleSet hε hγ hγ_sum hμ hsigma)
        (socpFeasibleSet_nonempty a b ε i γ μ sigma)).mp (lt_add_of_pos_right _ (mul_pos hε.1 hδ))
    rw [← socpTighteningMargin_def] at hη_lt
    obtain ⟨β', t', ω', Ω', hlin, hdual⟩ :=
      (exists_socp_multipliers_iff_localMomentDualFeasible hab i γ μ sigma η).mp
        ⟨β, t, ω, Ω, φ₁, φ₂, ψ₁, ψ₂, hfeas⟩
    have hc_le : C - (β' + δ) ≤ -η - β' := by
      have hεδ : ε * δ ≤ δ := mul_le_of_le_one_left hδ.le hε.2.le; linarith
    have hdual_shift : ∀ j : Fin M,
        LocalMomentDualFeasible a b (C - (β' + δ)) (boundSign i) (t' j) (ω' j) (Ω' j) := fun j ↦ by
      rcases localMomentDualFeasible_iff.mp (hdual j) with ⟨hΩ, hq⟩
      exact localMomentDualFeasible_iff.mpr ⟨hΩ, fun ξ hξ ↦
        ⟨(hq ξ hξ).1, le_trans (by linarith) (hq ξ hξ).2⟩⟩
    have hint_sum : (∫ ξ : ℝ, max (C + boundSign i * ξ - (β' + δ)) 0
          ∂(∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j)) =
        ∑ j : Fin M, γ j * (∫ ξ : ℝ, max ((C - (β' + δ)) + boundSign i * ξ) 0 ∂(ρ j)) := by
      rw [(by ext ξ; ring_nf : (fun ξ : ℝ ↦ max (C + boundSign i * ξ - (β' + δ)) 0) =
        fun ξ ↦ max ((C - (β' + δ)) + boundSign i * ξ) 0)]
      exact integral_finsetSum_smul_max_affine hγ (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2.2.1)
        (C - (β' + δ)) (boundSign i)
    have hint_le : ∑ j : Fin M, γ j * (∫ ξ : ℝ, max ((C - (β' + δ)) + boundSign i * ξ) 0 ∂(ρ j)) ≤
        ∑ j : Fin M, γ j * (t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j) :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (integral_max_affine_le_dual (hρ j) (hdual_shift j)) (hγ j)
    refine ⟨β' + δ, ?_⟩
    rw [hint_sum]
    have hmul :
        ε⁻¹ * (∑ j : Fin M, γ j * (t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j)) ≤ -β' := by
      have h1 := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hε.1.le)
      rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul] at h1; linarith
    have hmul2 :
        ε⁻¹ * (∑ j : Fin M, γ j * (∫ ξ : ℝ, max ((C - (β' + δ)) + boundSign i * ξ) 0 ∂(ρ j))) ≤
          ε⁻¹ * (∑ j : Fin M, γ j * (t' j + μ j * ω' j + (sigma j + μ j ^ 2) * Ω' j)) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hε.1.le)
    linarith

/-- **Exact Slater attainment of the SOCP tightening margin**: under `ε ∈ (0, 1)`, simplex
weights `γ`, and strict interior Slater conditions `a < μ j`, `μ j < b`, `0 < sigma j` for every
mode `j`, the infimum `socpTighteningMargin a b ε i γ μ sigma` is attained by a feasible SOCP
solution. -/
theorem isLeast_socpFeasibleSet_of_slater {M : ℕ} {a b ε : ℝ} {i : Fin 2}
    {γ μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1)
    (hslater : ∀ j : Fin M, a < μ j ∧ μ j < b ∧ 0 < sigma j) :
    IsLeast {η : ℝ | ∃ β t ω Ω φ₁ φ₂ ψ₁ ψ₂,
        IsSOCPFeasible a b ε i γ μ sigma η β t ω Ω φ₁ φ₂ ψ₁ ψ₂}
      (socpTighteningMargin a b ε i γ μ sigma) := by
  have hμ : ∀ j : Fin M, μ j ∈ Set.Icc a b := fun j ↦ ⟨(hslater j).1.le, (hslater j).2.1.le⟩
  have hsigma : ∀ j : Fin M, 0 ≤ sigma j := fun j ↦ (hslater j).2.2.le
  by_cases hM : M = 0
  · subst hM; simp at hγ_sum
  have hab : a ≤ b := (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).1.trans (hμ ⟨0, Nat.pos_of_ne_zero hM⟩).2
  let ηStar : ℝ := socpTighteningMargin a b ε i γ μ sigma
  let zτ : ℝ := -(boundSign i * ηStar)
  have hC_eq : boundSign i * (zτ - 0) = -ηStar := by
    dsimp [zτ]
    calc boundSign i * (-(boundSign i * ηStar) - 0) = -(boundSign i ^ 2 * ηStar) := by ring
      _ = -ηStar := by rw [boundSign_sq i, one_mul]
  have hdrcvar : SatisfiesDRCVaRConstraint zτ 0 ε i γ (Set.Icc a b) μ sigma := by
    rw [satisfiesDRCVaRConstraint_iff_socpTighteningMargin hε hγ hγ_sum hμ hsigma]
    rw [(by simpa using hC_eq : boundSign i * zτ = -ηStar)]; simp [ηStar]
  have hdrcvar_ru' : ∀ P ∈ mixtureAmbiguitySet γ (Set.Icc a b) μ sigma,
      ∃ β : ℝ, β + ε⁻¹ * (∫ ξ : ℝ, max (-ηStar + boundSign i * ξ - β) 0 ∂P) ≤ 0 := fun P hP ↦ by
    obtain ⟨β, hβ⟩ := (satisfiesDRCVaRConstraint_iff_cvarShiftObj hε hγ hγ_sum).mp hdrcvar P hP
    exact ⟨β, by rwa [← hC_eq]⟩
  obtain ⟨βStar, hweighted_sup⟩ :=
    exists_beta_weighted_sSup_le_of_drcvar (C := -ηStar) hε hγ hγ_sum hμ hsigma hdrcvar_ru'
  let S_j : Fin M → ℝ := fun j ↦
    sSup ((fun ρ₀ : Measure ℝ ↦ ∫ ξ : ℝ, max ((-ηStar - βStar) + boundSign i * ξ) 0 ∂ρ₀) ''
      localAmbiguitySet (Set.Icc a b) (μ j) (sigma j))
  have hηStar_mem := mem_socpFeasibleSet_of_dual_bound hab hγ
    (by linarith : ε * βStar + ∑ j : Fin M, γ j * S_j j ≤ 0)
    (η := ηStar) (β := βStar) (B := S_j) fun j ↦ by
      obtain ⟨t₀, ω₀, Ω₀, hdual₀, heq₀⟩ := exists_localMomentDual_eq_sSup_integral_of_slater
        (c₀ := -ηStar - βStar) (c₁ := boundSign i) (hslater j).1 (hslater j).2.1 (hslater j).2.2
      exact ⟨(t₀, ω₀, Ω₀), hdual₀, heq₀.le⟩
  exact ⟨hηStar_mem, fun η hη ↦ csInf_le (bddBelow_socpFeasibleSet hε hγ hγ_sum hμ hsigma) hη⟩

/-- **Stacked vector box reformulation**: imposing the coordinatewise lower and upper `DR-CVaR`
constraints across all `i : Fin 2` and `τ : Fin n` is equivalent to membership of the
nominal-plus-error one-step state prediction `z` in the tightened box
`boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin)`. -/
theorem forall_satisfiesDRCVaRConstraint_iff_mem_boxSet {n : ℕ} {M : Fin n → ℕ}
    {z x₁ x₂ w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {γ : ∀ τ : Fin n, Fin (M τ) → ℝ} {μ sigma : ∀ τ : Fin n, Fin (M τ) → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ (τ : Fin n) (j : Fin (M τ)), 0 ≤ γ τ j)
    (hγ_sum : ∀ τ : Fin n, ∑ j : Fin (M τ), γ τ j = 1)
    (hμ : ∀ (τ : Fin n) (j : Fin (M τ)), μ τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (τ : Fin n) (j : Fin (M τ)), 0 ≤ sigma τ j) :
    let socpLowerMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 0 (γ τ) (μ τ) (sigma τ)
    let socpUpperMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 1 (γ τ) (μ τ) (sigma τ)
    (∀ (i : Fin 2) (τ : Fin n),
      SatisfiesDRCVaRConstraint (z.ofLp τ) (if i = 0 then x₁.ofLp τ else x₂.ofLp τ) ε i
        (γ τ) (coordInterval w₁ w₂ τ) (μ τ) (sigma τ)) ↔
      z ∈ boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin) := by
  intro socpLowerMargin socpUpperMargin
  rw [forall_comm, mem_boxSet_iff]
  refine forall_congr' fun τ ↦ ?_
  rw [Fin.forall_fin_two]
  change (SatisfiesDRCVaRConstraint (z.ofLp τ) (x₁.ofLp τ) ε 0 (γ τ) (coordInterval w₁ w₂ τ)
        (μ τ) (sigma τ) ∧
      SatisfiesDRCVaRConstraint (z.ofLp τ) (x₂.ofLp τ) ε 1 (γ τ) (coordInterval w₁ w₂ τ)
        (μ τ) (sigma τ)) ↔
    x₁.ofLp τ + socpLowerMargin τ ≤ z.ofLp τ ∧ z.ofLp τ ≤ x₂.ofLp τ - socpUpperMargin τ
  rw [coordInterval_def,
    satisfiesDRCVaRConstraint_iff_socpTighteningMargin hε (hγ τ) (hγ_sum τ) (hμ τ) (hsigma τ),
    satisfiesDRCVaRConstraint_iff_socpTighteningMargin hε (hγ τ) (hγ_sum τ) (hμ τ) (hsigma τ),
    boundSign_zero, boundSign_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, by linarith⟩

/-- If `boundSign i * (zτ + ξ - xBoundτ) ≤ 0` holds for every disturbance realization `ξ ∈ Wτ`,
then `SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma` holds for any simplex weights `γ`
and risk tolerance `ε ∈ (0, 1)`. -/
theorem satisfiesDRCVaRConstraint_of_forall_mem_support {M : ℕ} {zτ xBoundτ ε : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1)
    (hsupp : ∀ ξ ∈ Wτ, boundSign i * (zτ + ξ - xBoundτ) ≤ 0) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma := by
  rw [satisfiesDRCVaRConstraint_iff_cvarShiftObj hε hγ hγ_sum]
  intro P hP
  refine ⟨0, ?_⟩
  have hae : ∀ᵐ ξ ∂P, ξ ∈ Wτ := ae_mem_of_mem_mixtureAmbiguitySet hP
  have hzero : (fun ξ : ℝ ↦
      max (boundSign i * (zτ - xBoundτ) + boundSign i * ξ - 0) 0) =ᵐ[P] 0 := by
    refine hae.mono fun ξ hξ ↦ ?_
    simp only [Pi.zero_apply, max_eq_right_iff]
    have hle := hsupp ξ hξ
    have hring : boundSign i * (zτ - xBoundτ) + boundSign i * ξ - 0 =
        boundSign i * (zτ + ξ - xBoundτ) := by ring
    linarith
  rw [integral_congr_ae hzero]
  simp

/-- **Worst-case support containment implies SOCP-tightened box membership**: if
`z + w ∈ boxSet x₁ x₂` for every `w ∈ boxSet w₁ w₂` (with `boxSet w₁ w₂` nonempty), then `z`
belongs to the SOCP-tightened one-step state box `boxSet (x₁ + WithLp.toLp 2 socpLowerMargin)
(x₂ - WithLp.toLp 2 socpUpperMargin)` for any valid MoGP parameters `(γ, μ, sigma)` with
`μ τ j ∈ coordInterval w₁ w₂ τ` and `0 ≤ sigma τ j`. -/
theorem mem_socpTightenedBox_of_forall_add_mem_boxSet {n : ℕ} {M : Fin n → ℕ}
    {z x₁ x₂ w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {γ : ∀ τ : Fin n, Fin (M τ) → ℝ} {μ sigma : ∀ τ : Fin n, Fin (M τ) → ℝ}
    (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ (τ : Fin n) (j : Fin (M τ)), 0 ≤ γ τ j)
    (hγ_sum : ∀ τ : Fin n, ∑ j : Fin (M τ), γ τ j = 1)
    (hμ : ∀ (τ : Fin n) (j : Fin (M τ)), μ τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (τ : Fin n) (j : Fin (M τ)), 0 ≤ sigma τ j)
    (hrobust : ∀ w ∈ boxSet w₁ w₂, z + w ∈ boxSet x₁ x₂) :
    let socpLowerMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 0 (γ τ) (μ τ) (sigma τ)
    let socpUpperMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 1 (γ τ) (μ τ) (sigma τ)
    z ∈ boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin) := by
  classical
  intro socpLowerMargin socpUpperMargin
  refine (forall_satisfiesDRCVaRConstraint_iff_mem_boxSet hε hγ hγ_sum hμ hsigma).mp ?_
  obtain ⟨w₀, hw₀⟩ := hw_ne
  intro i τ
  refine satisfiesDRCVaRConstraint_of_forall_mem_support hε (hγ τ) (hγ_sum τ) fun ξ hξ ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update w₀.ofLp τ ξ)
  have hw_mem : w ∈ boxSet w₁ w₂ := by
    rw [mem_boxSet_iff]
    intro j
    by_cases hj : j = τ
    · subst hj
      simpa [w] using hξ
    · simpa [w, hj] using mem_boxSet_iff.mp hw₀ j
  have hzw := mem_boxSet_iff.mp (hrobust w hw_mem) τ
  have hwτ : w.ofLp τ = ξ := by simp [w]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [boundSign_zero, ↓reduceIte]
    have hlow : x₁.ofLp τ ≤ z.ofLp τ + ξ := by simpa [hwτ] using hzw.1
    linarith
  · simp only [boundSign_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    have hhigh : z.ofLp τ + ξ ≤ x₂.ofLp τ := by simpa [hwτ] using hzw.2
    linarith

/-- Concrete non-degenerate two-mode SOCP benchmark witness: for `M = 2`, support `[-1, 1]`,
equal weights `(1/2, 1/2)`, distinct mode means `(-1/2, 1/2)`, positive mode variances
`(1/16, 1/16)`, risk tolerance `ε = 1/2`, and upper bound index `i = 1`, the SOCP tightening margin
satisfies `0 ≤ socpTighteningMargin (-1) 1 (1/2) 1 γ μ sigma ≤ 53/64 < 1` and the tightened state
`zτ = 11/64` satisfies `SatisfiesDRCVaRConstraint (11/64) 1 (1/2) 1 γ (Set.Icc (-1) 1) μ sigma`. -/
theorem exists_nondegenerate_socp_margin_witness :
    let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let sigma : Fin 2 → ℝ := ![1 / 16, 1 / 16]
    0 ≤ socpTighteningMargin (-1) 1 (1 / 2) 1 γ μ sigma ∧
      socpTighteningMargin (-1) 1 (1 / 2) 1 γ μ sigma ≤ 53 / 64 ∧
      (53 / 64 : ℝ) < 1 ∧
      SatisfiesDRCVaRConstraint (11 / 64) 1 (1 / 2) 1 γ (Set.Icc (-1) 1) μ sigma := by
  intro γ μ sigma
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : ∀ j : Fin 2, 0 ≤ γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hγ_sum : ∑ j : Fin 2, γ j = 1 := by
    simp only [Fin.sum_univ_two, γ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hμ : ∀ j : Fin 2, μ j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> constructor <;> norm_num [μ]
  have hsigma : ∀ j : Fin 2, 0 ≤ sigma j := fun j ↦ by fin_cases j <;> norm_num [sigma]
  have hmean_zero : ∑ j : Fin 2, γ j * (boundSign 1 * μ j) = 0 := by
    simp only [Fin.sum_univ_two, boundSign_one, γ, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hge : 0 ≤ socpTighteningMargin (-1) 1 (1 / 2) 1 γ μ sigma :=
    hmean_zero.symm.trans_le
      (socpTighteningMargin_ge_weighted_mean (i := 1) hε hγ hγ_sum hμ hsigma)
  have hfeas53 : IsSOCPFeasible (-1) 1 (1 / 2) 1 γ μ sigma (53 / 64) (-21 / 64)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1 / 2)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isSOCPFeasible_iff]
    refine ⟨?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · simp only [Fin.sum_univ_two, γ, μ, sigma, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [isSOCQuadraticNonneg_iff]; norm_num
    · rw [isSOCQuadraticNonneg_iff, boundSign_one]; norm_num
  have hle : socpTighteningMargin (-1) 1 (1 / 2) 1 γ μ sigma ≤ 53 / 64 :=
    csInf_le (bddBelow_socpFeasibleSet hε hγ hγ_sum hμ hsigma)
      ⟨-21 / 64, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / 2,
        fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, hfeas53⟩
  have hdrcvar : SatisfiesDRCVaRConstraint (11 / 64) 1 (1 / 2) 1 γ (Set.Icc (-1) 1) μ sigma := by
    rw [satisfiesDRCVaRConstraint_iff_socpTighteningMargin hε hγ hγ_sum hμ hsigma, boundSign_one]
    linarith
  exact ⟨hge, hle, by norm_num, hdrcvar⟩

end SOCPReformulation

end Papers.arxiv_2502_05448
