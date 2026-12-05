module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler,
   "Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata",
   arXiv:2512.13185, https://arxiv.org/abs/2512.13185. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2512_13185.PathSemantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Automata-Theoretic Constructions for Probability Generating Automata

This module formalizes the automata-theoretic operations and primitive distribution automata
presented in Sections 2 and 3 of Geißler and Winkler (`arXiv:2512.13185`,
`main.tex:596-608, 614, 630-680, 719`):

- Power-series exponent pushforward `mapExpHom` along any additive monoid homomorphism
  `φ : (V →₀ ℕ) →+ (V →₀ ℕ)`, specializing to transition label substitution `substOne`
  (`A[X/1]`, `main.tex:634`), variable renaming `substVar` (`A[X/Y]`), and two-step variable
  copying `copyVar` / `assignVarPGA` (`X := Y`, `main.tex:678`).
- Primitive distribution PGAs: `onePGA`, `diracPGA` (`main.tex:635`), `bernoulliPGA`
  (`main.tex:687, 691`), and `geomPGA` (`main.tex:596-608`), with bridges to Mathlib's
  `ProbabilityTheory.bernoulliMeasure` and `ProbabilityTheory.geometricMeasure`.
- Automata-theoretic combinators: scalar scaling `scalePGA`, disjoint union `disjointUnion`
  (`A₁ ⊕ A₂`), probabilistic choice `probChoice`, sequential concatenation `concat`
  (`A₁ • A₂`, `main.tex:632-636`), and constant assignment `assignConstPGA` (`Eq. (2)`).
  Commutative guard DFA product (`guardProd`) and posterior normalization (`normalizePGA`)
  live in `Papers.arxiv_2512_13185.GuardProduct`. -/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal NNReal

universe u v w

/-! ### Exponent-Homomorphism Pushforward and Transition Label Substitution -/

section MapExp

variable {V : Type u}

/-- Pushforward of a formal power series in `MvPowerSeries V ℝ≥0∞` along an additive monoid
homomorphism `φ : (V →₀ ℕ) →+ (V →₀ ℕ)`. -/
noncomputable def mapExpFun (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f : MvPowerSeries V ℝ≥0∞) : MvPowerSeries V ℝ≥0∞ := by
  classical
  exact fun σ ↦ ∑' τ : V →₀ ℕ, if φ τ = σ then MvPowerSeries.coeff τ f else 0

/-- Coefficient formula for `mapExpFun`. -/
theorem coeff_mapExpFun [DecidableEq V] (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (mapExpFun φ f) =
      ∑' τ : V →₀ ℕ, if φ τ = σ then MvPowerSeries.coeff τ f else 0 := by
  unfold mapExpFun
  refine tsum_congr fun τ ↦ ?_
  by_cases h : φ τ = σ <;> simp only [h, ↓reduceIte]

/-- `mapExpFun` maps a monomial `monomial τ r` to `monomial (φ τ) r`. -/
theorem mapExpFun_monomial (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) (τ : V →₀ ℕ) (r : ℝ≥0∞) :
    mapExpFun φ (MvPowerSeries.monomial τ r) = MvPowerSeries.monomial (φ τ) r := by
  classical
  ext σ
  rw [coeff_mapExpFun, MvPowerSeries.coeff_monomial]
  trans ∑' τ' : V →₀ ℕ, if τ' = τ then (if φ τ = σ then r else 0) else 0
  · refine tsum_congr fun τ' ↦ ?_
    rw [MvPowerSeries.coeff_monomial]
    by_cases hτ : τ' = τ
    · subst hτ
      simp only [↓reduceIte]
    · simp only [hτ, ↓reduceIte, ite_self]
  · rw [tsum_ite_eq τ (fun _ ↦ if φ τ = σ then r else 0)]
    by_cases h : φ τ = σ
    · simp only [h, ↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte]

/-- `mapExpFun` preserves constants `C r`. -/
@[simp]
theorem mapExpFun_C (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) (r : ℝ≥0∞) :
    mapExpFun φ (MvPowerSeries.C r) = MvPowerSeries.C r := by
  rw [mvPowerSeries_C_eq_monomial, mapExpFun_monomial, map_zero, ← mvPowerSeries_C_eq_monomial]

/-- `mapExpFun` preserves `0`. -/
theorem mapExpFun_zero (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) :
    mapExpFun φ (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  classical
  ext σ
  simp only [coeff_mapExpFun, map_zero, ite_self, tsum_zero]

/-- `mapExpFun` preserves `1`. -/
theorem mapExpFun_one (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) :
    mapExpFun φ (1 : MvPowerSeries V ℝ≥0∞) = 1 := by
  rw [← MvPowerSeries.monomial_zero_one, mapExpFun_monomial, map_zero,
    MvPowerSeries.monomial_zero_one]

/-- `mapExpFun` preserves addition. -/
theorem mapExpFun_add (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f g : MvPowerSeries V ℝ≥0∞) :
    mapExpFun φ (f + g) = mapExpFun φ f + mapExpFun φ g := by
  classical
  ext σ
  rw [map_add, coeff_mapExpFun, coeff_mapExpFun, coeff_mapExpFun, ← tsum_add]
  refine tsum_congr fun τ ↦ ?_
  rw [map_add]
  split_ifs <;> simp only [add_zero]

/-- `mapExpFun` preserves multiplication (Cauchy product). -/
theorem mapExpFun_mul (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f g : MvPowerSeries V ℝ≥0∞) :
    mapExpFun φ (f * g) = mapExpFun φ f * mapExpFun φ g := by
  classical
  ext σ
  rw [coeff_mapExpFun, MvPowerSeries.coeff_mul]
  trans ∑' a : V →₀ ℕ, ∑' b : V →₀ ℕ,
      if φ a + φ b = σ then MvPowerSeries.coeff a f * MvPowerSeries.coeff b g else 0
  · have hstep : ∀ τ : V →₀ ℕ,
        (if φ τ = σ then MvPowerSeries.coeff τ (f * g) else 0) =
          ∑' a : V →₀ ℕ, ∑' b : V →₀ ℕ,
            if a + b = τ ∧ φ τ = σ then
              MvPowerSeries.coeff a f * MvPowerSeries.coeff b g
            else 0 := by
      intro τ
      rw [MvPowerSeries.coeff_mul]
      by_cases hφ : φ τ = σ
      · simp only [hφ, ↓reduceIte]
        trans ∑' p : (V →₀ ℕ) × (V →₀ ℕ),
            if p.1 + p.2 = τ then
              MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g
            else 0
        · symm
          rw [tsum_eq_sum (s := Finset.antidiagonal τ)]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [Finset.mem_antidiagonal] at hp
            simp only [hp, ↓reduceIte]
          · intro p hp
            rw [Finset.mem_antidiagonal] at hp
            simp only [hp, ↓reduceIte]
        · rw [tsum_prod']
          refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
          simp only [and_true]
      · simp only [hφ, ↓reduceIte]
        symm
        trans ∑' _ : V →₀ ℕ, ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
        · refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
          simp only [and_false, ↓reduceIte]
        · simp only [tsum_zero]
    simp_rw [hstep]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [tsum_comm]
    refine tsum_congr fun b ↦ ?_
    trans ∑' τ : V →₀ ℕ,
        if τ = a + b then
          (if φ a + φ b = σ then MvPowerSeries.coeff a f * MvPowerSeries.coeff b g else 0)
        else 0
    · refine tsum_congr fun τ ↦ ?_
      by_cases hτ : τ = a + b
      · subst hτ
        simp only [map_add, true_and, ↓reduceIte]
      · have hne : a + b ≠ τ := Ne.symm hτ
        simp only [hτ, hne, false_and, ↓reduceIte]
    · exact tsum_ite_eq (a + b)
        (fun _ ↦ if φ a + φ b = σ then MvPowerSeries.coeff a f * MvPowerSeries.coeff b g else 0)
  · symm
    have hmul : ∀ p ∈ Finset.antidiagonal σ,
        MvPowerSeries.coeff p.1 (mapExpFun φ f) * MvPowerSeries.coeff p.2 (mapExpFun φ g) =
          ∑' a : V →₀ ℕ, ∑' b : V →₀ ℕ,
            if φ a = p.1 ∧ φ b = p.2 then
              MvPowerSeries.coeff a f * MvPowerSeries.coeff b g
            else 0 := by
      intro p _
      rw [coeff_mapExpFun, coeff_mapExpFun, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun b ↦ ?_
      by_cases ha : φ a = p.1 <;> by_cases hb : φ b = p.2 <;>
        simp only [ha, hb, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hmul, ← ennreal_tsum_finset_sum]
    refine tsum_congr fun a ↦ ?_
    rw [← ennreal_tsum_finset_sum]
    refine tsum_congr fun b ↦ ?_
    by_cases hab : φ a + φ b = σ
    · simp only [hab, ↓reduceIte]
      have hmem : (φ a, φ b) ∈ Finset.antidiagonal σ := Finset.mem_antidiagonal.mpr hab
      rw [Finset.sum_eq_single (φ a, φ b)]
      · simp only [and_self, ↓reduceIte]
      · intro p _ hpne
        have hne : ¬ (φ a = p.1 ∧ φ b = p.2) := by
          rintro ⟨h1, h2⟩
          exact hpne (Prod.ext h1.symm h2.symm)
        simp only [hne, ↓reduceIte]
      · intro hnot
        exact absurd hmem hnot
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hne : ¬ (φ a = p.1 ∧ φ b = p.2) := by
        rintro ⟨h1, h2⟩
        exact hab (by rw [h1, h2, hp])
      simp only [hne, ↓reduceIte]

/-- `mapExpFun` commutes with countable sums `omegaSum`. -/
theorem mapExpFun_omegaSum (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f : ℕ → MvPowerSeries V ℝ≥0∞) :
    mapExpFun φ (OmegaContinuousSemiring.omegaSum f) =
      OmegaContinuousSemiring.omegaSum (fun n ↦ mapExpFun φ (f n)) := by
  classical
  ext σ
  rw [coeff_mapExpFun, coeff_omegaSum]
  simp_rw [coeff_omegaSum, coeff_mapExpFun]
  trans ∑' τ : V →₀ ℕ, ∑' n : ℕ, if φ τ = σ then MvPowerSeries.coeff τ (f n) else 0
  · refine tsum_congr fun τ ↦ ?_
    split_ifs
    · rfl
    · exact tsum_zero.symm
  · exact tsum_comm

/-- `mapExpFun` preserves total probability mass. -/
theorem totalMass_mapExpFun (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    (f : MvPowerSeries V ℝ≥0∞) :
    totalMass (mapExpFun φ f) = totalMass f := by
  classical
  simp only [totalMass_eq_tsum, coeff_mapExpFun]
  rw [tsum_comm]
  refine tsum_congr fun τ ↦ tsum_ite_eq' (φ τ) (fun _ ↦ MvPowerSeries.coeff τ f)

/-- `mapExpFun` preserves `IsPGF`. -/
theorem IsPGF.mapExpFun (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    {f : MvPowerSeries V ℝ≥0∞} (hf : IsPGF f) :
    IsPGF (mapExpFun φ f) := by
  rw [isPGF_iff, totalMass_mapExpFun]
  exact isPGF_iff.mp hf

/-- `mapExpFun` preserves `IsNormalizedPGF`. -/
theorem IsNormalizedPGF.mapExpFun (φ : (V →₀ ℕ) →+ (V →₀ ℕ))
    {f : MvPowerSeries V ℝ≥0∞} (hf : IsNormalizedPGF f) :
    IsNormalizedPGF (mapExpFun φ f) := by
  rw [isNormalizedPGF_iff, totalMass_mapExpFun]
  exact isNormalizedPGF_iff.mp hf

/-- `mapExpFun` packaged as an `ω`-continuous semiring homomorphism. -/
noncomputable def mapExpHom (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) :
    OmegaContinuousSemiring.Hom (MvPowerSeries V ℝ≥0∞) (MvPowerSeries V ℝ≥0∞) where
  toFun := mapExpFun φ
  map_one' := mapExpFun_one φ
  map_mul' := mapExpFun_mul φ
  map_zero' := mapExpFun_zero φ
  map_add' := mapExpFun_add φ
  map_omegaSum' := mapExpFun_omegaSum φ

/-- Evaluation of `mapExpHom` agrees with `mapExpFun`. -/
@[simp]
theorem mapExpHom_apply (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) (f : MvPowerSeries V ℝ≥0∞) :
    (mapExpHom φ).toRingHom f = mapExpFun φ f := by
  rw [mapExpHom]; rfl

/-- Action of `mapExpHom` on `X x`. -/
theorem mapExpHom_X (φ : (V →₀ ℕ) →+ (V →₀ ℕ)) (x : V) :
    (mapExpHom φ).toRingHom (MvPowerSeries.X x) =
      MvPowerSeries.monomial (φ (Finsupp.single x 1)) 1 := by
  have hX : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
      MvPowerSeries.monomial (Finsupp.single x 1) 1 := by
    simpa only [map_one, one_mul] using
      mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 x
  change mapExpFun φ (MvPowerSeries.X x) = _
  rw [hX, mapExpFun_monomial]

/-- Additive monoid homomorphism erasing variable `x` (`X ↦ 1`, `main.tex:634`). -/
noncomputable def eraseVarHom (x : V) : (V →₀ ℕ) →+ (V →₀ ℕ) where
  toFun σ := σ.erase x
  map_zero' := Finsupp.erase_zero x
  map_add' σ₁ σ₂ := Finsupp.erase_add x σ₁ σ₂

/-- Evaluation of `eraseVarHom x` on a valuation equals `Finsupp.erase x`. -/
theorem eraseVarHom_apply (x : V) (σ : V →₀ ℕ) :
    eraseVarHom x σ = σ.erase x := by
  rw [eraseVarHom]; rfl

/-- Power-series substitution `f[x/1]` replacing variable `x` with `1` (`main.tex:634`). -/
noncomputable def substOneSeries (x : V) :
    OmegaContinuousSemiring.Hom (MvPowerSeries V ℝ≥0∞) (MvPowerSeries V ℝ≥0∞) :=
  mapExpHom (eraseVarHom x)

/-- Evaluation of `substOneSeries` agrees with `mapExpFun (eraseVarHom x)`. -/
theorem substOneSeries_apply (x : V) (f : MvPowerSeries V ℝ≥0∞) :
    (substOneSeries x).toRingHom f = mapExpFun (eraseVarHom x) f := by
  rw [substOneSeries, mapExpHom_apply]

/-- `substOneSeries x` maps `X x` to `1`. -/
@[simp]
theorem substOneSeries_X_same (x : V) :
    (substOneSeries x).toRingHom (MvPowerSeries.X x) = 1 := by
  rw [substOneSeries, mapExpHom_X]
  simp only [eraseVarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.erase_single,
    MvPowerSeries.monomial_zero_one]

/-- `substOneSeries x` fixes `X y` for `y ≠ x`. -/
theorem substOneSeries_X_ne {x y : V} (hy : y ≠ x) :
    (substOneSeries x).toRingHom (MvPowerSeries.X y) = MvPowerSeries.X y := by
  rw [substOneSeries, mapExpHom_X]
  have her : (eraseVarHom x) (Finsupp.single y 1) = Finsupp.single y 1 := by
    simp only [eraseVarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.erase_single_ne hy.symm]
  rw [her]
  simpa only [map_one, one_mul] using
    (mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 y).symm

/-- `substOneSeries x` preserves admissible labels (`r ↦ r`, `r·x ↦ r`, `r·y ↦ r·y`). -/
theorem substOneSeries_mem_admissibleLabels (x : V) {w : MvPowerSeries V ℝ≥0∞}
    (hw : w ∈ admissibleLabels V) :
    (substOneSeries x).toRingHom w ∈ admissibleLabels V := by
  classical
  rcases mem_admissibleLabels_iff.mp hw with ⟨r, rfl⟩ | ⟨r, y, rfl⟩
  · change mapExpFun (eraseVarHom x) (MvPowerSeries.C (r : ℝ≥0∞)) ∈ admissibleLabels V
    rw [mapExpFun_C]
    exact const_mem_admissibleLabels r
  · rw [map_mul]
    have hC : (substOneSeries x).toRingHom (MvPowerSeries.C (r : ℝ≥0∞)) =
        MvPowerSeries.C (r : ℝ≥0∞) := mapExpFun_C (eraseVarHom x) (r : ℝ≥0∞)
    rw [hC]
    by_cases hy : y = x
    · subst hy
      rw [substOneSeries_X_same, mul_one]
      exact const_mem_admissibleLabels r
    · rw [substOneSeries_X_ne hy]
      exact var_mul_mem_admissibleLabels r y

/-- Explicit coefficient formula for `f[x/1]`: marginalizes out `x` and sets `x` to `0`. -/
theorem coeff_substOneSeries (x : V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ ((substOneSeries x).toRingHom f) =
      if σ x = 0 then ∑' k : ℕ, MvPowerSeries.coeff (σ + Finsupp.single x k) f else 0 := by
  classical
  change (∑' τ : V →₀ ℕ, if τ.erase x = σ then MvPowerSeries.coeff τ f else 0) = _
  by_cases hσ : σ x = 0
  · simp only [hσ, ↓reduceIte]
    have hbij : ∀ τ : V →₀ ℕ,
        (if τ.erase x = σ then MvPowerSeries.coeff τ f else 0) =
          ∑' k : ℕ, if τ = σ + Finsupp.single x k then MvPowerSeries.coeff τ f else 0 := by
      intro τ
      by_cases her : τ.erase x = σ
      · simp only [her, ↓reduceIte]
        have hdecomp : τ = σ + Finsupp.single x (τ x) := by
          rw [← her]
          exact (Finsupp.erase_add_single x τ).symm
        symm
        trans ∑' k : ℕ, if k = τ x then MvPowerSeries.coeff τ f else 0
        · refine tsum_congr fun k ↦ ?_
          by_cases hk : k = τ x
          · subst hk
            split_ifs with h1
            · rfl
            · exact absurd rfl h1
          · have hne : τ ≠ σ + Finsupp.single x k := by
              intro hEq
              have hv := congr_arg (fun g : V →₀ ℕ ↦ g x) hEq
              simp only [Finsupp.add_apply, hσ, zero_add, Finsupp.single_eq_same] at hv
              exact hk hv.symm
            split_ifs with h1
            · exact absurd h1 hne
            · rfl
        · exact tsum_ite_eq (τ x) (fun _ ↦ MvPowerSeries.coeff τ f)
      · simp only [her, ↓reduceIte]
        symm
        trans ∑' _ : ℕ, (0 : ℝ≥0∞)
        · refine tsum_congr fun k ↦ ?_
          have hne : τ ≠ σ + Finsupp.single x k := by
            intro hEq
            apply her
            rw [hEq, Finsupp.erase_add, Finsupp.erase_single, add_zero]
            exact Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hσ)
          simp only [hne, ↓reduceIte]
        · exact tsum_zero
    simp_rw [hbij]
    rw [tsum_comm]
    refine tsum_congr fun k ↦
      tsum_ite_eq (σ + Finsupp.single x k) (fun τ ↦ MvPowerSeries.coeff τ f)
  · simp only [hσ, ↓reduceIte]
    trans ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
    · refine tsum_congr fun τ ↦ ?_
      have hne : τ.erase x ≠ σ := by
        intro hEq
        have hv := congr_arg (fun g : V →₀ ℕ ↦ g x) hEq
        simp only [Finsupp.erase_same] at hv
        exact hσ hv.symm
      simp only [hne, ↓reduceIte]
    · exact tsum_zero

/-- Transition label substitution `A[x/1]` replacing every occurrence of `x` by `1`
(`main.tex:634`). -/
noncomputable def substOne {Q : Type v} (x : V)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q :=
  A.map (substOneSeries x).toRingHom

/-- Semantics of `A[x/1]` equals `‖A‖[x/1]` (`main.tex:634`). -/
theorem substOne_semantics {Q : Type v} [Fintype Q] [DecidableEq Q] (x : V)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    (substOne x A).semantics = (substOneSeries x).toRingHom A.semantics :=
  A.map_semantics (substOneSeries x)

/-- `substOne` preserves `IsPGA`. -/
theorem substOne_isPGA {Q : Type v} [Fintype Q] [DecidableEq Q] (x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hA : IsPGA A) :
    IsPGA (substOne x A) := by
  rw [isPGA_iff] at hA ⊢
  refine ⟨hA.1, WeightedAutomaton.IsAdmissible.mk
    (fun p q ↦ by
      rw [substOne, WeightedAutomaton.map_trans]
      exact substOneSeries_mem_admissibleLabels x (hA.2.1.trans_mem p q))
    (fun q ↦ by
      rw [substOne, WeightedAutomaton.map_init]
      exact substOneSeries_mem_admissibleLabels x (hA.2.1.init_mem q))
    (fun q ↦ by
      rw [substOne, WeightedAutomaton.map_final]
      exact substOneSeries_mem_admissibleLabels x (hA.2.1.final_mem q)), ?_⟩
  rw [substOne_semantics]
  exact hA.2.2.mapExpFun (eraseVarHom x)

/-- `substOne` preserves `HasScalarBoundary`. -/
theorem substOne_hasScalarBoundary {Q : Type v} (x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hB : HasScalarBoundary A) :
    HasScalarBoundary (substOne x A) := by
  rw [hasScalarBoundary_iff] at hB ⊢
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hB.1 q
    exact ⟨r, by
      simp only [substOne, WeightedAutomaton.map_init, hr]
      exact mapExpFun_C (eraseVarHom x) (r : ℝ≥0∞)⟩
  · obtain ⟨r, hr⟩ := hB.2 q
    exact ⟨r, by
      simp only [substOne, WeightedAutomaton.map_final, hr]
      exact mapExpFun_C (eraseVarHom x) (r : ℝ≥0∞)⟩

/-- Additive monoid homomorphism renaming `x ↦ y` (moving `x`'s count into `y`). -/
noncomputable def renameVarHom (x y : V) : (V →₀ ℕ) →+ (V →₀ ℕ) where
  toFun σ := σ.erase x + Finsupp.single y (σ x)
  map_zero' := by simp only [Finsupp.erase_zero, Finsupp.zero_apply, Finsupp.single_zero, add_zero]
  map_add' σ₁ σ₂ := by
    simp only [Finsupp.erase_add, Finsupp.add_apply, Finsupp.single_add]
    abel

/-- Transition label substitution `A[x/y]` replacing every occurrence of `x` by `y`. -/
noncomputable def substVar {Q : Type v} (x y : V)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q :=
  A.map (mapExpHom (renameVarHom x y)).toRingHom

/-- Semantics of `substVar x y A`. -/
theorem substVar_semantics {Q : Type v} [Fintype Q] [DecidableEq Q] (x y : V)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    (substVar x y A).semantics = (mapExpHom (renameVarHom x y)).toRingHom A.semantics :=
  A.map_semantics (mapExpHom (renameVarHom x y))

/-- Additive monoid homomorphism copying `y` into `x` (`σ ↦ σ + single x (σ y)`). -/
noncomputable def copyVarHom (y x : V) : (V →₀ ℕ) →+ (V →₀ ℕ) where
  toFun σ := σ + Finsupp.single x (σ y)
  map_zero' := by simp only [Finsupp.zero_apply, Finsupp.single_zero, add_zero]
  map_add' σ₁ σ₂ := by
    simp only [Finsupp.add_apply, Finsupp.single_add]
    abel

/-- Evaluation of `copyVarHom y x` on a valuation equals `σ + Finsupp.single x (σ y)`. -/
theorem copyVarHom_apply (y x : V) (σ : V →₀ ℕ) :
    copyVarHom y x σ = σ + Finsupp.single x (σ y) := by
  rw [copyVarHom]; rfl

/-- Additive monoid homomorphism implementing variable-to-variable assignment `x := y`
(`σ ↦ σ.erase x + single x (σ y)`, i.e. `σ.update x (σ y)`). -/
noncomputable def assignVarHom (x y : V) : (V →₀ ℕ) →+ (V →₀ ℕ) where
  toFun σ := σ.erase x + Finsupp.single x (σ y)
  map_zero' := by simp only [Finsupp.erase_zero, Finsupp.zero_apply, Finsupp.single_zero, add_zero]
  map_add' σ₁ σ₂ := by
    simp only [Finsupp.erase_add, Finsupp.add_apply, Finsupp.single_add]
    abel

/-- Action of `assignVarHom x y` on a valuation equals `Finsupp.update σ x (σ y)`. -/
theorem assignVarHom_apply (x y : V) (σ : V →₀ ℕ) :
    assignVarHom x y σ = σ.update x (σ y) := by
  classical
  ext z
  simp only [assignVarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.add_apply,
    Finsupp.coe_update]
  by_cases hz : z = x
  · subst hz
    simp only [Finsupp.erase_same, zero_add, Finsupp.single_eq_same, Function.update_self]
  · simp only [Finsupp.erase_ne hz, Function.update_of_ne hz,
      Finsupp.single_eq_of_ne hz, add_zero]

/-- When `x ≠ y`, `assignVarHom x y` factors as `eraseVarHom x` followed by `copyVarHom y x`. -/
theorem assignVarHom_eq_comp {x y : V} (hxy : x ≠ y) :
    assignVarHom x y = (copyVarHom y x).comp (eraseVarHom x) := by
  ext σ z
  simp only [assignVarHom, copyVarHom, eraseVarHom, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.add_apply, Finsupp.erase_ne (Ne.symm hxy)]

/-- Two-step transition splitting `copyVar y x A` on `Q ⊕ (Q × Q)`: replaces every `y`-transition
`p →^{r·y} q` with a two-step admissible chain `p →^{r·y} (p, q) →^{x} q` (`main.tex:678`). -/
noncomputable def copyVar {Q : Type v} (y x : V)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Q ⊕ (Q × Q)) := by
  classical
  let nonY : Matrix Q Q (MvPowerSeries V ℝ≥0∞) :=
    fun p q ↦ if labelInc (A.trans p q) = Finsupp.single y 1 then 0 else A.trans p q
  let onlyY : Matrix Q Q (MvPowerSeries V ℝ≥0∞) :=
    fun p q ↦ if labelInc (A.trans p q) = Finsupp.single y 1 then A.trans p q else 0
  let eIn : Matrix Q (Q × Q) (MvPowerSeries V ℝ≥0∞) :=
    fun p pq ↦ if p = pq.1 then onlyY p pq.2 else 0
  let eOut : Matrix (Q × Q) Q (MvPowerSeries V ℝ≥0∞) :=
    fun pq q ↦ if q = pq.2 then MvPowerSeries.X x else 0
  exact
    { trans := Matrix.fromBlocks nonY eIn eOut 0
      init := Sum.elim A.init (fun _ ↦ 0)
      final := Sum.elim A.final (fun _ ↦ 0) }

/-- `copyVar` preserves admissibility in `admissibleLabels V`. -/
theorem copyVar_isAdmissible {Q : Type v} (y x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) :
    (copyVar y x A).IsAdmissible (admissibleLabels V) := by
  classical
  refine WeightedAutomaton.IsAdmissible.mk (fun u v ↦ ?_) (fun u ↦ ?_) (fun v ↦ ?_)
  · cases u with
    | inl p =>
      cases v with
      | inl q =>
        simp only [copyVar, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl]
        split_ifs
        · exact zero_mem_admissibleLabels V
        · exact hA.trans_mem p q
      | inr pq =>
        simp only [copyVar, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
        split_ifs
        · exact hA.trans_mem p pq.2
        · exact zero_mem_admissibleLabels V
        · exact zero_mem_admissibleLabels V
    | inr pq =>
      cases v with
      | inl q =>
        simp only [copyVar, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
        split_ifs
        · exact X_mem_admissibleLabels x
        · exact zero_mem_admissibleLabels V
      | inr pq' =>
        simp only [copyVar, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
        exact zero_mem_admissibleLabels V
  · cases u with
    | inl p => exact hA.init_mem p
    | inr _ => exact zero_mem_admissibleLabels V
  · cases v with
    | inl q => exact hA.final_mem q
    | inr _ => exact zero_mem_admissibleLabels V

/-- `copyVar` preserves `HasScalarBoundary`. -/
theorem copyVar_hasScalarBoundary {Q : Type v} (y x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hB : HasScalarBoundary A) :
    HasScalarBoundary (copyVar y x A) := by
  rw [hasScalarBoundary_iff] at hB ⊢
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · cases u with
    | inl p => exact hB.1 p
    | inr _ => exact ⟨0, by simp only [copyVar, Sum.elim_inr, ENNReal.coe_zero, map_zero]⟩
  · cases v with
    | inl q => exact hB.2 q
    | inr _ => exact ⟨0, by simp only [copyVar, Sum.elim_inr, ENNReal.coe_zero, map_zero]⟩

/-- Semantics of `copyVar y x A` for an admissible automaton with scalar boundary weights:
`‖copyVar y x A‖ = mapExpHom (copyVarHom y x) ‖A‖`. -/
theorem copyVar_semantics {Q : Type v} [Fintype Q] [DecidableEq Q] (y x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) (hB : HasScalarBoundary A) :
    (copyVar y x A).semantics = (mapExpHom (copyVarHom y x)).toRingHom A.semantics := by
  classical
  rw [hasScalarBoundary_iff] at hB
  let nonY : Matrix Q Q (MvPowerSeries V ℝ≥0∞) :=
    fun p q ↦ if labelInc (A.trans p q) = Finsupp.single y 1 then 0 else A.trans p q
  let onlyY : Matrix Q Q (MvPowerSeries V ℝ≥0∞) :=
    fun p q ↦ if labelInc (A.trans p q) = Finsupp.single y 1 then A.trans p q else 0
  let eIn : Matrix Q (Q × Q) (MvPowerSeries V ℝ≥0∞) :=
    fun p pq ↦ if p = pq.1 then onlyY p pq.2 else 0
  let eOut : Matrix (Q × Q) Q (MvPowerSeries V ℝ≥0∞) :=
    fun pq q ↦ if q = pq.2 then MvPowerSeries.X x else 0
  have hsem : (copyVar y x A).semantics =
      ∑ p : Q, ∑ q : Q,
        A.init p * OmegaContinuousSemiring.kleeneStar (nonY + eIn * eOut) p q * A.final q := by
    rw [WeightedAutomaton.semantics_eq_sum]
    simp only [Fintype.sum_sum_type, copyVar, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hblk := kleeneStar_fromBlocks_zero_lowerRight_toBlocks₁₁ nonY eIn eOut
    have hentry : OmegaContinuousSemiring.kleeneStar (Matrix.fromBlocks nonY eIn eOut 0)
        (Sum.inl p) (Sum.inl q) =
      OmegaContinuousSemiring.kleeneStar (nonY + eIn * eOut) p q := by
      have h := congr_fun (congr_fun hblk p) q
      exact h
    congr 2
    convert hentry using 2
    apply Matrix.ext
    intro u v
    cases u <;> cases v <;>
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, nonY, onlyY,
        eIn, eOut]
    split_ifs <;> rfl
  have hmat : nonY + eIn * eOut = A.trans.map (mapExpHom (copyVarHom y x)).toRingHom := by
    apply Matrix.ext
    intro p q
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    simp only [nonY, eIn, eOut]
    have hprod : (∑ pq : Q × Q, (if p = pq.1 then onlyY p pq.2 else 0) *
        (if q = pq.2 then MvPowerSeries.X x else 0)) = onlyY p q * MvPowerSeries.X x := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte]
        · intro q' _ hq'
          simp only [Ne.symm hq', ↓reduceIte, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ q) h
      · intro p' _ hp'
        apply Finset.sum_eq_zero
        intro q' _
        simp only [Ne.symm hp', ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ p) h
    rw [hprod]
    simp only [onlyY]
    have hw := hA.trans_mem p q
    set m := labelInc (A.trans p q) with hm_def
    set c := labelScalar (A.trans p q) with hc_def
    have hmon : A.trans p q = MvPowerSeries.monomial m c :=
      admissible_eq_monomial_labelInc hw
    rw [hmon]
    change (if m = Finsupp.single y 1 then 0 else MvPowerSeries.monomial m c) +
      (if m = Finsupp.single y 1 then MvPowerSeries.monomial m c else 0) * MvPowerSeries.X x =
      mapExpFun (copyVarHom y x) (MvPowerSeries.monomial m c)
    rw [mapExpFun_monomial]
    have hX : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
        MvPowerSeries.monomial (Finsupp.single x 1) 1 := by
      simpa only [map_one, one_mul] using
        mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 x
    rcases labelInc_eq_zero_or_single hw with h0 | ⟨z, hz⟩
    · rw [← hm_def] at h0
      have hne0 : (0 : V →₀ ℕ) ≠ Finsupp.single y 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [h0, hne0, ↓reduceIte, zero_mul, add_zero, map_zero]
    · rw [← hm_def] at hz
      by_cases hzy : z = y
      · subst hzy
        simp only [hz, ↓reduceIte, zero_add]
        rw [hX, mvPowerSeries_monomial_mul_monomial, mul_one]
        congr 1
        simp only [copyVarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_eq_same]
      · have hne : Finsupp.single z 1 ≠ Finsupp.single y 1 := by
          intro hEq
          have hv := congr_arg (fun g : V →₀ ℕ ↦ g z) hEq
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hzy] at hv
          exact one_ne_zero hv
        simp only [hz, hne, ↓reduceIte, zero_mul, add_zero]
        congr 1
        simp only [copyVarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Finsupp.single_eq_of_ne (Ne.symm hzy), Finsupp.single_zero, add_zero]
  have hinit : A.init = (A.map (mapExpHom (copyVarHom y x)).toRingHom).init := by
    funext p
    obtain ⟨r, hr⟩ := hB.1 p
    simp only [WeightedAutomaton.map_init, hr]
    exact (mapExpFun_C (copyVarHom y x) (r : ℝ≥0∞)).symm
  have hfinal : A.final = (A.map (mapExpHom (copyVarHom y x)).toRingHom).final := by
    funext q
    obtain ⟨r, hr⟩ := hB.2 q
    simp only [WeightedAutomaton.map_final, hr]
    exact (mapExpFun_C (copyVarHom y x) (r : ℝ≥0∞)).symm
  rw [hsem, hmat, ← A.map_semantics (mapExpHom (copyVarHom y x)),
    WeightedAutomaton.semantics_eq_sum, WeightedAutomaton.map_trans_eq]
  simp only [← hinit, ← hfinal]

/-- `copyVar` preserves `IsPGA` when `A` has scalar boundary weights. -/
theorem copyVar_isPGA {Q : Type v} [Fintype Q] [DecidableEq Q] (y x : V)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : IsPGA A) (hB : HasScalarBoundary A) :
    IsPGA (copyVar y x A) := by
  rw [isPGA_iff] at hA ⊢
  refine ⟨⟨Sum.inl hA.1.some⟩, copyVar_isAdmissible y x hA.2.1, ?_⟩
  rw [copyVar_semantics y x hA.2.1 hB]
  exact hA.2.2.mapExpFun (copyVarHom y x)

end MapExp

/-! ### Primitive Distribution PGAs -/

section PrimitivePGAs

variable {V : Type u}

/-- The 1-state unit PGA encoding the point mass at the zero valuation (PGF `1`). -/
noncomputable def onePGA : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Unit where
  trans := 0
  init _ := 1
  final _ := 1

/-- Semantics of `onePGA` is `1`. -/
@[simp]
theorem onePGA_semantics : (onePGA (V := V)).semantics = 1 := by
  rw [WeightedAutomaton.semantics_eq_sum]
  simp only [onePGA, OmegaContinuousSemiring.kleeneStar_zero, Matrix.one_apply_eq,
    mul_one, Finset.univ_unique, Finset.sum_singleton]

/-- `onePGA` is a PGA. -/
theorem onePGA_isPGA : IsPGA (onePGA (V := V)) :=
  isPGA_iff.mpr ⟨⟨()⟩, WeightedAutomaton.IsAdmissible.mk
    (fun _ _ ↦ zero_mem_admissibleLabels V)
    (fun _ ↦ one_mem_admissibleLabels V)
    (fun _ ↦ one_mem_admissibleLabels V),
    by rw [isPGF_iff, onePGA_semantics, totalMass_one]⟩

/-- `onePGA` has scalar boundary weights. -/
theorem onePGA_hasScalarBoundary : HasScalarBoundary (onePGA (V := V)) :=
  hasScalarBoundary_iff.mpr
    ⟨fun _ ↦ ⟨1, by simp only [onePGA, ENNReal.coe_one, map_one]⟩,
      fun _ ↦ ⟨1, by simp only [onePGA, ENNReal.coe_one, map_one]⟩⟩

/-- The `(n + 1)`-state Dirac PGA `A_{Dirac_x(n)}` encoding `x = n` with PGF `X^n`
(`main.tex:635`). -/
noncomputable def diracPGA (x : V) (n : ℕ) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Fin (n + 1)) where
  trans i j := if i.val + 1 = j.val then MvPowerSeries.X x else 0
  init i := if i.val = 0 then 1 else 0
  final i := if i.val = n then 1 else 0

private lemma diracPGA_trans_pow (x : V) (n k : ℕ) (i j : Fin (n + 1)) :
    (((diracPGA x n).trans ^ k) i j) =
      if i.val + k = j.val then (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ^ k else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    by_cases hlt : i.val + 1 < n + 1
    · let i' : Fin (n + 1) := ⟨i.val + 1, hlt⟩
      rw [Finset.sum_eq_single i']
      · simp only [diracPGA, i', ↓reduceIte]
        by_cases hEq : i.val + 1 + k = j.val
        · have hEq' : i.val + (k + 1) = j.val := by omega
          simp only [hEq, hEq', ↓reduceIte, pow_succ']
        · have hEq' : i.val + (k + 1) ≠ j.val := by omega
          simp only [hEq, hEq', ↓reduceIte, mul_zero]
      · intro r _ hr
        have hne : i.val + 1 ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
        simp only [diracPGA, hne, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i') h
    · have hne : i.val + (k + 1) ≠ j.val := by omega
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro r _
      have hne' : i.val + 1 ≠ r.val := by omega
      simp only [diracPGA, hne', ↓reduceIte, zero_mul]

/-- Semantics of `diracPGA x n` is `X^n` (`main.tex:635`). -/
theorem diracPGA_semantics (x : V) (n : ℕ) :
    (diracPGA x n).semantics = (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ^ n := by
  rw [WeightedAutomaton.semantics_eq_omegaSum_pow]
  have hterm : ∀ k : ℕ,
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (diracPGA x n).init p * ((diracPGA x n).trans ^ k) p q * (diracPGA x n).final q) =
      if k = n then (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ^ n else 0 := by
    intro k
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single (Fin.last n)]
      · rw [diracPGA_trans_pow]
        simp only [diracPGA, Fin.val_zero, ↓reduceIte, Fin.val_last, one_mul, mul_one, zero_add]
        split_ifs with h
        · subst h; rfl
        · rfl
      · intro q _ hq
        have hne : q.val ≠ n := fun h ↦ hq (Fin.ext h)
        simp only [diracPGA, hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      apply Finset.sum_eq_zero
      intro q _
      have hne : p.val ≠ 0 := fun h ↦ hp (Fin.ext h)
      simp only [diracPGA, hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [OmegaContinuousSemiring.omegaSum_eq_sum_range (N := n + 1)
    (fun i hi ↦ by simp only [show i ≠ n by omega, ↓reduceIte])]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n]
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]

/-- `diracPGA x n` has normalized PGF semantics `X^n`. -/
theorem diracPGA_isNormalizedPGF (x : V) (n : ℕ) :
    IsNormalizedPGF (diracPGA x n).semantics := by
  rw [isNormalizedPGF_iff, diracPGA_semantics]
  induction n with
  | zero => rw [pow_zero, totalMass_one]
  | succ k ih =>
    rw [pow_succ, totalMass_mul, ih, totalMass_X, one_mul]

/-- `diracPGA x n` is a PGA. -/
theorem diracPGA_isPGA (x : V) (n : ℕ) : IsPGA (diracPGA x n) := by
  refine isPGA_iff.mpr ⟨⟨0⟩, WeightedAutomaton.IsAdmissible.mk (fun i j ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_), (diracPGA_isNormalizedPGF x n).isPGF⟩
  · simp only [diracPGA]
    split_ifs
    · exact X_mem_admissibleLabels x
    · exact zero_mem_admissibleLabels V
  · simp only [diracPGA]
    split_ifs
    · exact one_mem_admissibleLabels V
    · exact zero_mem_admissibleLabels V
  · simp only [diracPGA]
    split_ifs
    · exact one_mem_admissibleLabels V
    · exact zero_mem_admissibleLabels V

/-- `diracPGA x n` has scalar boundary weights. -/
theorem diracPGA_hasScalarBoundary (x : V) (n : ℕ) : HasScalarBoundary (diracPGA x n) := by
  refine hasScalarBoundary_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [diracPGA]
    split_ifs
    · exact ⟨1, by simp only [ENNReal.coe_one, map_one]⟩
    · exact ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩
  · simp only [diracPGA]
    split_ifs
    · exact ⟨1, by simp only [ENNReal.coe_one, map_one]⟩
    · exact ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩

/-- The 2-state Bernoulli PGA `A_{Bern_x(p)}` encoding `Bern(p)` over variable `x`
(`main.tex:687, 691`). -/
noncomputable def bernoulliPGA (x : V) (p : ℝ≥0) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Fin 2) where
  trans i j :=
    if i = 0 ∧ j = 1 then MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X x else 0
  init i := if i = 0 then 1 else 0
  final i := if i = 0 then MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) else 1

/-- Semantics of `bernoulliPGA x p` is `(1 - p) + p · X`. -/
theorem bernoulliPGA_semantics (x : V) (p : ℝ≥0) :
    (bernoulliPGA x p).semantics =
      MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) +
        MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X x := by
  have hsq : (bernoulliPGA x p).trans ^ 2 = 0 := by
    apply Matrix.ext
    intro i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [bernoulliPGA]
  have hpow : ∀ k : ℕ, 2 ≤ k → (bernoulliPGA x p).trans ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hsq, Matrix.zero_mul]
  have hstar : OmegaContinuousSemiring.kleeneStar (bernoulliPGA x p).trans =
      1 + (bernoulliPGA x p).trans := by
    rw [OmegaContinuousSemiring.kleeneStar_eq_omegaSum,
      OmegaContinuousSemiring.omegaSum_eq_sum_range (N := 2) hpow]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
  rw [WeightedAutomaton.semantics_eq_sum, hstar]
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply]
  simp only [bernoulliPGA, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true,
    add_zero, zero_add, one_mul, mul_one, zero_mul]

/-- `bernoulliPGA x p` has normalized PGF semantics for `p ≤ 1`. -/
theorem bernoulliPGA_isNormalizedPGF (x : V) {p : ℝ≥0} (hp : p ≤ 1) :
    IsNormalizedPGF (bernoulliPGA x p).semantics := by
  rw [isNormalizedPGF_iff, bernoulliPGA_semantics, totalMass_add, totalMass_C,
    totalMass_C_mul, totalMass_X, mul_one, ← ENNReal.coe_add, tsub_add_cancel_of_le hp,
    ENNReal.coe_one]

/-- `bernoulliPGA x p` is a PGA for `p ≤ 1`. -/
theorem bernoulliPGA_isPGA (x : V) {p : ℝ≥0} (hp : p ≤ 1) :
    IsPGA (bernoulliPGA x p) := by
  refine isPGA_iff.mpr ⟨⟨0⟩, WeightedAutomaton.IsAdmissible.mk (fun i j ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_), (bernoulliPGA_isNormalizedPGF x hp).isPGF⟩
  · simp only [bernoulliPGA]
    split_ifs
    · exact var_mul_mem_admissibleLabels p x
    · exact zero_mem_admissibleLabels V
  · simp only [bernoulliPGA]
    split_ifs
    · exact one_mem_admissibleLabels V
    · exact zero_mem_admissibleLabels V
  · simp only [bernoulliPGA]
    split_ifs
    · exact const_mem_admissibleLabels (1 - p)
    · exact one_mem_admissibleLabels V

/-- `bernoulliPGA x p` has scalar boundary weights. -/
theorem bernoulliPGA_hasScalarBoundary (x : V) (p : ℝ≥0) :
    HasScalarBoundary (bernoulliPGA x p) := by
  refine hasScalarBoundary_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [bernoulliPGA]
    split_ifs
    · exact ⟨1, by simp only [ENNReal.coe_one, map_one]⟩
    · exact ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩
  · simp only [bernoulliPGA]
    split_ifs
    · exact ⟨1 - p, rfl⟩
    · exact ⟨1, by simp only [ENNReal.coe_one, map_one]⟩

/-- Coefficients of `bernoulliPGA x (unitInterval.toNNReal p)` match Mathlib's
`ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p`. -/
theorem coeff_bernoulliPGA_eq_bernoulliMeasure (x : V) (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    MvPowerSeries.coeff (Finsupp.single x (if b then 1 else 0))
        (bernoulliPGA x (unitInterval.toNNReal p)).semantics =
      ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p {if b then 1 else 0} := by
  classical
  rw [bernoulliPGA_semantics, map_add, mvPowerSeries_C_eq_monomial,
    mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial,
    ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton _)]
  have hne1 : Finsupp.single x 1 ≠ (0 : V →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.single_zero, hne1.symm, add_zero,
      Set.mem_singleton_iff, one_ne_zero]
    congr 1
    apply NNReal.eq
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, NNReal.coe_sub
      (show unitInterval.toNNReal p ≤ 1 from p.2.2), NNReal.coe_one]
  | true =>
    simp only [↓reduceIte, hne1, zero_add, Set.mem_singleton_iff, zero_ne_one]

/-- The 1-state geometric PGA `A_{Geom_x(p)}` with self-loop `(1 - p) · X` and final weight `p`
(`main.tex:596-608`). -/
noncomputable def geomPGA (x : V) (p : ℝ≥0) : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Unit where
  trans _ _ := MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X x
  init _ := 1
  final _ := MvPowerSeries.C (p : ℝ≥0∞)

/-- Series semantics of `geomPGA x p` is `∑_{n ∈ ℕ} ((1 - p)^n · p) · X^n`. -/
theorem geomPGA_semantics (x : V) (p : ℝ≥0) :
    (geomPGA x p).semantics =
      OmegaContinuousSemiring.omegaSum (fun n : ℕ ↦
        MvPowerSeries.monomial (Finsupp.single x n)
          (((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞))) := by
  rw [WeightedAutomaton.semantics_eq_omegaSum_pow]
  congr 1
  funext n
  have hpow : ∀ k : ℕ,
      (((geomPGA x p).trans ^ k) default default) =
        MvPowerSeries.monomial (Finsupp.single x k) (((1 - p : ℝ≥0) : ℝ≥0∞) ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.one_apply_eq, Finsupp.single_zero,
        MvPowerSeries.monomial_zero_one]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih]
      change MvPowerSeries.monomial (Finsupp.single x m) (((1 - p : ℝ≥0) : ℝ≥0∞) ^ m) *
        (MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X x) = _
      rw [mvPowerSeries_C_mul_X_eq_monomial, mvPowerSeries_monomial_mul_monomial,
        ← Finsupp.single_add, pow_succ]
  simp only [Finset.univ_unique, Finset.sum_singleton, hpow n]
  change 1 * MvPowerSeries.monomial (Finsupp.single x n) (((1 - p : ℝ≥0) : ℝ≥0∞) ^ n) *
    MvPowerSeries.C (p : ℝ≥0∞) = _
  rw [one_mul, mvPowerSeries_C_eq_monomial, mvPowerSeries_monomial_mul_monomial, add_zero]

/-- Exact coefficient formula for `geomPGA x p` (`main.tex:605-608`). -/
theorem coeff_geomPGA [DecidableEq V] (x : V) (p : ℝ≥0) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (geomPGA x p).semantics =
      if σ = Finsupp.single x (σ x) then
        ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ x) * (p : ℝ≥0∞)
      else 0 := by
  rw [geomPGA_semantics, coeff_omegaSum]
  split_ifs with hσ
  · trans ∑' n : ℕ, if n = σ x then ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ x) * (p : ℝ≥0∞) else 0
    · refine tsum_congr fun n ↦ ?_
      rw [MvPowerSeries.coeff_monomial]
      by_cases hn : n = σ x
      · subst hn
        split_ifs with h1
        · rfl
        · exact absurd rfl h1
      · have hne : σ ≠ Finsupp.single x n := by
          intro hEq
          have hv := congr_arg (fun g : V →₀ ℕ ↦ g x) hEq
          simp only [Finsupp.single_eq_same] at hv
          exact hn hv.symm
        split_ifs with h1
        · exact absurd h1 hne
        · rfl
    · exact tsum_ite_eq (σ x) (fun _ ↦ ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (σ x) * (p : ℝ≥0∞))
  · trans ∑' _ : ℕ, (0 : ℝ≥0∞)
    · refine tsum_congr fun n ↦ ?_
      rw [MvPowerSeries.coeff_monomial]
      have hne : σ ≠ Finsupp.single x n := by
        intro hEq
        apply hσ
        have hv : σ x = n := by
          have h := congr_arg (fun g : V →₀ ℕ ↦ g x) hEq
          simpa only [Finsupp.single_eq_same] using h
        rw [hv]
        exact hEq
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
    · exact tsum_zero

/-- Single-variable coefficient of `geomPGA x p` at `X^n`. -/
theorem coeff_geomPGA_single (x : V) (p : ℝ≥0) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single x n) (geomPGA x p).semantics =
      ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞) := by
  classical
  rw [coeff_geomPGA]
  simp only [Finsupp.single_eq_same, ↓reduceIte]

/-- Bridge to Mathlib's `ProbabilityTheory.geometricMeasure`: for `p ∈ (0, 1]`, the `n`-th
coefficient of `geomPGA x (unitInterval.toNNReal p)` equals
`ProbabilityTheory.geometricMeasure p {n}`. -/
theorem coeff_geomPGA_eq_geometricMeasure (x : V) (p : Set.Icc (0 : ℝ) 1) (hp : p ≠ 0) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single x n) (geomPGA x (unitInterval.toNNReal p)).semantics =
      ProbabilityTheory.geometricMeasure p {n} := by
  rw [coeff_geomPGA_single, ProbabilityTheory.geometricMeasure_singleton hp n]
  rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.2.2) n),
    ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  have h1 : ENNReal.ofReal (1 - (p : ℝ)) =
      ((1 - unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, NNReal.coe_sub (show unitInterval.toNNReal p ≤ 1 from p.2.2),
      NNReal.coe_one, unitInterval.coe_toNNReal]
  have h2 : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
    congr 1
  rw [h1, h2]

/-- `geomPGA x p` has normalized PGF semantics for `0 < p ≤ 1`. -/
theorem geomPGA_isNormalizedPGF (x : V) {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsNormalizedPGF (geomPGA x p).semantics := by
  rw [isNormalizedPGF_iff, geomPGA_semantics, totalMass_omegaSum]
  simp_rw [totalMass_monomial]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ((1 - p : ℝ≥0) : ℝ≥0∞) = (p : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, tsub_tsub_cancel_of_le hp1]
  rw [hsub]
  exact ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (ne_of_gt hp0)) ENNReal.coe_ne_top

/-- `geomPGA x p` is a PGA for `0 < p ≤ 1`. -/
theorem geomPGA_isPGA (x : V) {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPGA (geomPGA x p) :=
  isPGA_iff.mpr ⟨⟨()⟩, WeightedAutomaton.IsAdmissible.mk
    (fun _ _ ↦ var_mul_mem_admissibleLabels (1 - p) x)
    (fun _ ↦ one_mem_admissibleLabels V)
    (fun _ ↦ const_mem_admissibleLabels p),
    (geomPGA_isNormalizedPGF x hp0 hp1).isPGF⟩

/-- `geomPGA x p` has scalar boundary weights. -/
theorem geomPGA_hasScalarBoundary (x : V) (p : ℝ≥0) :
    HasScalarBoundary (geomPGA x p) :=
  hasScalarBoundary_iff.mpr
    ⟨fun _ ↦ ⟨1, by simp only [geomPGA, ENNReal.coe_one, map_one]⟩,
      fun _ ↦ ⟨p, rfl⟩⟩

/-- For `0 < p < 1`, `geomPGA x p` encodes an infinite-support distribution
(`main.tex:594, 604`). -/
theorem geomPGA_infinite_support (x : V) {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) :
    (seriesSupport (geomPGA x p).semantics).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single x n) :=
    Finsupp.single_injective x
  apply Set.infinite_of_injective_forall_mem hinj
  intro n
  simp only [mem_seriesSupport_iff, coeff_geomPGA_single]
  have h1p : (1 - p : ℝ≥0) ≠ 0 := ne_of_gt (tsub_pos_of_lt hp1)
  exact mul_ne_zero (pow_ne_zero n (ENNReal.coe_ne_zero.mpr h1p))
    (ENNReal.coe_ne_zero.mpr (ne_of_gt hp0))

end PrimitivePGAs

/-! ### Automata-Theoretic Combinators: Scale, Union, Choice, Concatenation, Assignment -/

section Combinators

variable {V : Type u}

/-- Scale the initial weights of a PGA by a finite nonnegative constant `c ∈ ℝ≥0`. -/
noncomputable def scalePGA {Q : Type v} (c : ℝ≥0)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q where
  trans := A.trans
  init q := MvPowerSeries.C (c : ℝ≥0∞) * A.init q
  final := A.final

/-- Scaling initial weights multiplies the automaton semantics by `C c`. -/
theorem scalePGA_semantics {Q : Type v} [Fintype Q] [DecidableEq Q] (c : ℝ≥0)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    (scalePGA c A).semantics = MvPowerSeries.C (c : ℝ≥0∞) * A.semantics := by
  rw [WeightedAutomaton.semantics_eq_sum, WeightedAutomaton.semantics_eq_sum]
  simp only [scalePGA, Finset.mul_sum, mul_assoc]

/-- `scalePGA` preserves admissibility in `admissibleLabels V`. -/
theorem scalePGA_isAdmissible {Q : Type v} (c : ℝ≥0)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) :
    (scalePGA c A).IsAdmissible (admissibleLabels V) :=
  WeightedAutomaton.IsAdmissible.mk hA.trans_mem
    (fun q ↦ scale_mem_admissibleLabels c (hA.init_mem q)) hA.final_mem

/-- `scalePGA` preserves `HasScalarBoundary`. -/
theorem scalePGA_hasScalarBoundary {Q : Type v} (c : ℝ≥0)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hB : HasScalarBoundary A) :
    HasScalarBoundary (scalePGA c A) := by
  rw [hasScalarBoundary_iff] at hB ⊢
  refine ⟨fun q ↦ ?_, hB.2⟩
  obtain ⟨r, hr⟩ := hB.1 q
  exact ⟨c * r, by simp only [scalePGA, hr, ← map_mul, ENNReal.coe_mul]⟩

/-- Weighted disjoint union `A₁ ⊕ A₂` of two weighted automata (`main.tex:333, 678`). -/
def disjointUnion {S : Type*} [Zero S] {Q₁ : Type v} {Q₂ : Type w}
    (A₁ : WeightedAutomaton S Q₁) (A₂ : WeightedAutomaton S Q₂) :
    WeightedAutomaton S (Q₁ ⊕ Q₂) where
  trans := Matrix.fromBlocks A₁.trans 0 0 A₂.trans
  init := Sum.elim A₁.init A₂.init
  final := Sum.elim A₁.final A₂.final

/-- Semantics of disjoint union is addition: `‖A₁ ⊕ A₂‖ = ‖A₁‖ + ‖A₂‖`. -/
theorem disjointUnion_semantics {S : Type*} [Semiring S] [OmegaContinuousSemiring S]
    {Q₁ : Type v} {Q₂ : Type w} [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (A₁ : WeightedAutomaton S Q₁) (A₂ : WeightedAutomaton S Q₂) :
    (disjointUnion A₁ A₂).semantics = A₁.semantics + A₂.semantics := by
  rw [WeightedAutomaton.semantics_eq_sum, WeightedAutomaton.semantics_eq_sum,
    WeightedAutomaton.semantics_eq_sum]
  simp only [disjointUnion, kleeneStar_fromBlocks_diag,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- Disjoint union preserves admissibility whenever `0 ∈ S'`. -/
theorem disjointUnion_isAdmissible {S : Type*} [Zero S] {S' : Set S} (h0 : (0 : S) ∈ S')
    {Q₁ : Type v} {Q₂ : Type w} {A₁ : WeightedAutomaton S Q₁} {A₂ : WeightedAutomaton S Q₂}
    (h₁ : A₁.IsAdmissible S') (h₂ : A₂.IsAdmissible S') :
    (disjointUnion A₁ A₂).IsAdmissible S' := by
  refine WeightedAutomaton.IsAdmissible.mk (fun u v ↦ ?_) (fun u ↦ ?_) (fun v ↦ ?_)
  · cases u <;> cases v
    · exact h₁.trans_mem _ _
    · exact h0
    · exact h0
    · exact h₂.trans_mem _ _
  · cases u
    · exact h₁.init_mem _
    · exact h₂.init_mem _
  · cases v
    · exact h₁.final_mem _
    · exact h₂.final_mem _

/-- Disjoint union preserves `HasScalarBoundary`. -/
theorem disjointUnion_hasScalarBoundary {Q₁ : Type v} {Q₂ : Type w}
    {A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁}
    {A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂}
    (h₁ : HasScalarBoundary A₁) (h₂ : HasScalarBoundary A₂) :
    HasScalarBoundary (disjointUnion A₁ A₂) := by
  rw [hasScalarBoundary_iff] at h₁ h₂ ⊢
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · cases u with
    | inl p => exact h₁.1 p
    | inr p => exact h₂.1 p
  · cases v with
    | inl q => exact h₁.2 q
    | inr q => exact h₂.2 q

/-- Probabilistic choice (coin flip) `A₁ ^p⊕^{1-p} A₂` (`main.tex:346, 678`). -/
noncomputable def probChoice {Q₁ : Type v} {Q₂ : Type w} (p : ℝ≥0)
    (A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁)
    (A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Q₁ ⊕ Q₂) :=
  disjointUnion (scalePGA p A₁) (scalePGA (1 - p) A₂)

/-- Semantics of probabilistic choice is `p · ‖A₁‖ + (1 - p) · ‖A₂‖`. -/
theorem probChoice_semantics {Q₁ : Type v} {Q₂ : Type w}
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (p : ℝ≥0) (A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁)
    (A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂) :
    (probChoice p A₁ A₂).semantics =
      MvPowerSeries.C (p : ℝ≥0∞) * A₁.semantics +
        MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * A₂.semantics := by
  rw [probChoice, disjointUnion_semantics, scalePGA_semantics, scalePGA_semantics]

/-- Probabilistic choice preserves `IsPGA` for `p ≤ 1`. -/
theorem probChoice_isPGA {Q₁ : Type v} {Q₂ : Type w}
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    {p : ℝ≥0} (hp : p ≤ 1)
    {A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁}
    {A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂}
    (h₁ : IsPGA A₁) (h₂ : IsPGA A₂) :
    IsPGA (probChoice p A₁ A₂) := by
  rw [isPGA_iff] at h₁ h₂ ⊢
  refine ⟨⟨Sum.inl h₁.1.some⟩,
    disjointUnion_isAdmissible (zero_mem_admissibleLabels V)
      (scalePGA_isAdmissible p h₁.2.1) (scalePGA_isAdmissible (1 - p) h₂.2.1), ?_⟩
  rw [probChoice_semantics]
  exact h₁.2.2.convex_add hp h₂.2.2

/-- Probabilistic choice preserves `HasScalarBoundary`. -/
theorem probChoice_hasScalarBoundary {Q₁ : Type v} {Q₂ : Type w} (p : ℝ≥0)
    {A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁}
    {A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂}
    (h₁ : HasScalarBoundary A₁) (h₂ : HasScalarBoundary A₂) :
    HasScalarBoundary (probChoice p A₁ A₂) :=
  disjointUnion_hasScalarBoundary (scalePGA_hasScalarBoundary p h₁)
    (scalePGA_hasScalarBoundary (1 - p) h₂)

/-- Direct entry-level bridge matrix used inside `concat`. -/
private def concatBridge {S : Type*} [Zero S] {Q₁ : Type v} {Q₂ : Type w}
    (F₁ : Q₁ → S) : Matrix Q₁ (Unit ⊕ Q₂) S :=
  fun q₁ y ↦ match y with
    | Sum.inl () => F₁ q₁
    | Sum.inr _ => 0

/-- Automata-theoretic concatenation (sequential composition) `A₁ • A₂` on `Q₁ ⊕ (Unit ⊕ Q₂)`
using a single bridge state so every matrix entry stays inside any admissible subset containing `0`
(`main.tex:632-636`). -/
def concat {S : Type*} [Zero S] {Q₁ : Type v} {Q₂ : Type w}
    (A₁ : WeightedAutomaton S Q₁) (A₂ : WeightedAutomaton S Q₂) :
    WeightedAutomaton S (Q₁ ⊕ (Unit ⊕ Q₂)) where
  trans :=
    Matrix.fromBlocks A₁.trans
      (concatBridge A₁.final)
      0
      (Matrix.fromBlocks (0 : Matrix Unit Unit S)
        (Matrix.of fun (_ : Unit) (q₂ : Q₂) ↦ A₂.init q₂)
        (0 : Matrix Q₂ Unit S) A₂.trans)
  init := Sum.elim A₁.init (fun _ ↦ 0)
  final := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) A₂.final)

/-- Semantics of automata-theoretic concatenation is multiplication of semantics:
`‖A₁ • A₂‖ = ‖A₁‖ * ‖A₂‖` (`main.tex:636`). -/
theorem concat_semantics {S : Type*} [Semiring S] [OmegaContinuousSemiring S]
    {Q₁ : Type v} {Q₂ : Type w} [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (A₁ : WeightedAutomaton S Q₁) (A₂ : WeightedAutomaton S Q₂) :
    (concat A₁ A₂).semantics = A₁.semantics * A₂.semantics := by
  let C : Matrix Q₁ (Unit ⊕ Q₂) S := concatBridge A₁.final
  let I₂ : Matrix Unit Q₂ S := Matrix.of fun (_ : Unit) (q₂ : Q₂) ↦ A₂.init q₂
  let B : Matrix (Unit ⊕ Q₂) (Unit ⊕ Q₂) S :=
    Matrix.fromBlocks (0 : Matrix Unit Unit S) I₂ (0 : Matrix Q₂ Unit S) A₂.trans
  have htrans : (concat A₁ A₂).trans = Matrix.fromBlocks A₁.trans C 0 B := rfl
  have hBstar : OmegaContinuousSemiring.kleeneStar B =
      Matrix.fromBlocks (1 : Matrix Unit Unit S)
        (I₂ * OmegaContinuousSemiring.kleeneStar A₂.trans)
        0 (OmegaContinuousSemiring.kleeneStar A₂.trans) := by
    have h := kleeneStar_fromBlocks_upper (0 : Matrix Unit Unit S) I₂ A₂.trans
    simpa only [B, OmegaContinuousSemiring.kleeneStar_zero, Matrix.one_mul] using h
  have hstar : OmegaContinuousSemiring.kleeneStar (concat A₁ A₂).trans =
      Matrix.fromBlocks
        (OmegaContinuousSemiring.kleeneStar A₁.trans)
        (OmegaContinuousSemiring.kleeneStar A₁.trans * C *
          OmegaContinuousSemiring.kleeneStar B)
        0
        (OmegaContinuousSemiring.kleeneStar B) := by
    rw [htrans]
    exact kleeneStar_fromBlocks_upper A₁.trans C B
  rw [WeightedAutomaton.semantics_eq_sum, WeightedAutomaton.semantics_eq_sum,
    WeightedAutomaton.semantics_eq_sum, hstar]
  simp only [concat, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.fromBlocks_apply₁₂]
  have hentry : ∀ (p : Q₁) (q₂ : Q₂),
      (OmegaContinuousSemiring.kleeneStar A₁.trans * C *
        OmegaContinuousSemiring.kleeneStar B) p (Sum.inr q₂) =
      (∑ r₁ : Q₁, OmegaContinuousSemiring.kleeneStar A₁.trans p r₁ * A₁.final r₁) *
        (∑ p₂ : Q₂, A₂.init p₂ * OmegaContinuousSemiring.kleeneStar A₂.trans p₂ q₂) := by
    intro p q₂
    rw [hBstar, Matrix.mul_apply, Fintype.sum_sum_type]
    have hCmulR : ∀ r₂ : Q₂,
        (OmegaContinuousSemiring.kleeneStar A₁.trans * C) p (Sum.inr r₂) = 0 := by
      intro r₂
      simp only [Matrix.mul_apply, C, concatBridge, mul_zero, Finset.sum_const_zero]
    simp only [Finset.univ_unique, Finset.sum_singleton, hCmulR, zero_mul, Finset.sum_const_zero,
      add_zero, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, I₂, Matrix.of_apply, C, concatBridge]
  simp_rw [hentry]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    ∑ q₂ : Q₂,
        A₁.init p *
            ((∑ r₁ : Q₁, OmegaContinuousSemiring.kleeneStar A₁.trans p r₁ * A₁.final r₁) *
              (∑ p₂ : Q₂, A₂.init p₂ * OmegaContinuousSemiring.kleeneStar A₂.trans p₂ q₂)) *
            A₂.final q₂
        = ∑ q₂ : Q₂,
            (A₁.init p *
              ∑ r₁ : Q₁, OmegaContinuousSemiring.kleeneStar A₁.trans p r₁ * A₁.final r₁) *
            (∑ p₂ : Q₂, A₂.init p₂ * OmegaContinuousSemiring.kleeneStar A₂.trans p₂ q₂ *
              A₂.final q₂) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [← mul_assoc (A₁.init p), mul_assoc (A₁.init p * _), Finset.sum_mul]
    _ = (A₁.init p *
          ∑ r₁ : Q₁, OmegaContinuousSemiring.kleeneStar A₁.trans p r₁ * A₁.final r₁) *
        (∑ q₂ : Q₂, ∑ p₂ : Q₂,
          A₂.init p₂ * OmegaContinuousSemiring.kleeneStar A₂.trans p₂ q₂ * A₂.final q₂) :=
          (Finset.mul_sum _ _ _).symm
    _ = (∑ r₁ : Q₁, A₁.init p * OmegaContinuousSemiring.kleeneStar A₁.trans p r₁ * A₁.final r₁) *
        (∑ p₂ : Q₂, ∑ q₂ : Q₂,
          A₂.init p₂ * OmegaContinuousSemiring.kleeneStar A₂.trans p₂ q₂ * A₂.final q₂) := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ ↦ (mul_assoc _ _ _).symm
          · exact Finset.sum_comm

/-- Concatenation preserves admissibility for any subset `S'` containing `0`. -/
theorem concat_isAdmissible {S : Type*} [Zero S] {S' : Set S} (h0 : (0 : S) ∈ S')
    {Q₁ : Type v} {Q₂ : Type w} {A₁ : WeightedAutomaton S Q₁} {A₂ : WeightedAutomaton S Q₂}
    (h₁ : A₁.IsAdmissible S') (h₂ : A₂.IsAdmissible S') :
    (concat A₁ A₂).IsAdmissible S' := by
  refine WeightedAutomaton.IsAdmissible.mk (fun u v ↦ ?_) (fun u ↦ ?_) (fun v ↦ ?_)
  · cases u with
    | inl p =>
      cases v with
      | inl q => exact h₁.trans_mem p q
      | inr z =>
        cases z with
        | inl _ => exact h₁.final_mem p
        | inr _ => exact h0
    | inr z =>
      cases v with
      | inl _ => exact h0
      | inr z' =>
        cases z with
        | inl _ =>
          cases z' with
          | inl _ => exact h0
          | inr q₂ => exact h₂.init_mem q₂
        | inr p₂ =>
          cases z' with
          | inl _ => exact h0
          | inr q₂ => exact h₂.trans_mem p₂ q₂
  · cases u with
    | inl p => exact h₁.init_mem p
    | inr _ => exact h0
  · cases v with
    | inl _ => exact h0
    | inr z =>
      cases z with
      | inl _ => exact h0
      | inr q₂ => exact h₂.final_mem q₂

/-- Concatenation preserves `IsPGA`. -/
theorem concat_isPGA {Q₁ : Type v} {Q₂ : Type w}
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    {A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁}
    {A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂}
    (h₁ : IsPGA A₁) (h₂ : IsPGA A₂) :
    IsPGA (concat A₁ A₂) := by
  rw [isPGA_iff] at h₁ h₂ ⊢
  refine ⟨⟨Sum.inl h₁.1.some⟩,
    concat_isAdmissible (zero_mem_admissibleLabels V) h₁.2.1 h₂.2.1, ?_⟩
  rw [concat_semantics]
  exact h₁.2.2.mul h₂.2.2

/-- Concatenation preserves `HasScalarBoundary`. -/
theorem concat_hasScalarBoundary {Q₁ : Type v} {Q₂ : Type w}
    {A₁ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₁}
    {A₂ : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q₂}
    (h₁ : HasScalarBoundary A₁) (h₂ : HasScalarBoundary A₂) :
    HasScalarBoundary (concat A₁ A₂) := by
  rw [hasScalarBoundary_iff] at h₁ h₂ ⊢
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · cases u with
    | inl p => exact h₁.1 p
    | inr _ => exact ⟨0, by simp only [concat, Sum.elim_inr, ENNReal.coe_zero, map_zero]⟩
  · cases v with
    | inl _ => exact ⟨0, by simp only [concat, Sum.elim_inl, ENNReal.coe_zero, map_zero]⟩
    | inr z =>
      cases z with
      | inl _ =>
        exact ⟨0, by simp only [concat, Sum.elim_inr, Sum.elim_inl, ENNReal.coe_zero, map_zero]⟩
      | inr q₂ => exact h₂.2 q₂

/-- Constant assignment PGA transformer `⟦x := n⟧(A) = A[x/1] • A_{Dirac_x(n)}`
(`Eq. (2)`, `main.tex:630-633`). -/
noncomputable def assignConstPGA {Q : Type v} (x : V) (n : ℕ)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Q ⊕ (Unit ⊕ Fin (n + 1))) :=
  concat (substOne x A) (diracPGA x n)

/-- Semantics of constant assignment `⟦x := n⟧(A)`: `‖A‖[x/1] * X^n` (`main.tex:632-636`). -/
theorem assignConstPGA_semantics {Q : Type v} [Fintype Q] [DecidableEq Q] (x : V) (n : ℕ)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    (assignConstPGA x n A).semantics =
      (substOneSeries x).toRingHom A.semantics * (MvPowerSeries.X x) ^ n := by
  rw [assignConstPGA, concat_semantics, substOne_semantics, diracPGA_semantics]

/-- Exact coefficient formula for constant assignment `⟦x := n⟧(A)`. -/
theorem coeff_assignConstPGA {Q : Type v} [Fintype Q] [DecidableEq Q] (x : V) (n : ℕ)
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (assignConstPGA x n A).semantics =
      if σ x = n then ∑' k : ℕ, MvPowerSeries.coeff (σ.erase x + Finsupp.single x k) A.semantics
      else 0 := by
  classical
  rw [assignConstPGA_semantics]
  have hXn : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ^ n =
      MvPowerSeries.monomial (Finsupp.single x n) 1 := by
    induction n with
    | zero => simp only [pow_zero, Finsupp.single_zero, MvPowerSeries.monomial_zero_one]
    | succ m ih =>
      rw [pow_succ, ih]
      have h1 : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
          MvPowerSeries.monomial (Finsupp.single x 1) 1 := by
        simpa only [map_one, one_mul] using mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 x
      rw [h1, mvPowerSeries_monomial_mul_monomial, ← Finsupp.single_add, mul_one]
  rw [hXn, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hσ : σ x = n
  · have hle : Finsupp.single x n ≤ σ := by
      intro z
      by_cases hz : z = x
      · subst hz
        simp only [Finsupp.single_eq_same, hσ, le_refl]
      · simp only [Finsupp.single_eq_of_ne hz, Nat.zero_le]
    simp only [hle, hσ, ↓reduceIte, coeff_substOneSeries]
    have hsub : σ - Finsupp.single x n = σ.erase x := by
      ext z
      simp only [Finsupp.tsub_apply]
      by_cases hz : z = x
      · subst hz
        simp only [hσ, Finsupp.single_eq_same, tsub_self, Finsupp.erase_same]
      · simp only [Finsupp.single_eq_of_ne hz, tsub_zero, Finsupp.erase_ne hz]
    rw [hsub]
    simp only [Finsupp.erase_same, ↓reduceIte]
  · simp only [hσ, ↓reduceIte]
    by_cases hle : Finsupp.single x n ≤ σ
    · simp only [hle, ↓reduceIte, coeff_substOneSeries]
      have hne0 : (σ - Finsupp.single x n) x ≠ 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hge : n ≤ σ x := by
          have h := hle x
          simpa only [Finsupp.single_eq_same] using h
        omega
      simp only [hne0, ↓reduceIte]
    · simp only [hle, ↓reduceIte]

/-- Constant assignment preserves `IsPGA`. -/
theorem assignConstPGA_isPGA {Q : Type v} [Fintype Q] [DecidableEq Q] (x : V) (n : ℕ)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hA : IsPGA A) :
    IsPGA (assignConstPGA x n A) :=
  concat_isPGA (substOne_isPGA x hA) (diracPGA_isPGA x n)

/-- Constant assignment preserves `HasScalarBoundary`. -/
theorem assignConstPGA_hasScalarBoundary {Q : Type v} (x : V) (n : ℕ)
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hB : HasScalarBoundary A) :
    HasScalarBoundary (assignConstPGA x n A) :=
  concat_hasScalarBoundary (substOne_hasScalarBoundary x hB) (diracPGA_hasScalarBoundary x n)

end Combinators

end Papers.arxiv_2512_13185
