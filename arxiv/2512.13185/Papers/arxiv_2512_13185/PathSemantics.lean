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

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2512_13185.Semiring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Probability Generating Automata and Multi-Counter Path Semantics

This module formalizes the formal-power-series instantiation of weighted automata from Section 2
of Geißler and Winkler (`arXiv:2512.13185`, `main.tex:591-594, 609-610`):

- `admissibleLabels V` consists of constant terms `r` and single-variable linear terms `r · X`
  with `r ∈ ℝ≥0` and `X ∈ V` (`main.tex:592`).
- `totalMass f`, `IsPGF f` (`totalMass f ≤ 1`), `IsNormalizedPGF f` (`totalMass f = 1`), and
  `IsPGA A` (`main.tex:593`), together with a canonical bridge `IsNormalizedPGF.toPMF` to
  Mathlib's `PMF (V →₀ ℕ)`.
- The multi-counter path-weight characterization (`main.tex:609-610`): for every admissible
  weighted automaton `A`, the coefficient of `X^σ` in `‖A‖` equals the sum of weights of all
  finite paths whose cumulative variable increments equal `σ`, and the marginal probability that
  variable `X` takes value `n` equals the sum of weights of all paths with exactly `n` many
  `X`-transitions.
-/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal NNReal

universe u v w

/-! ### Helper Lemma for Finite Sums inside `ℝ≥0∞` Countable Sums -/

/-- Finite sums commute with `tsum` in `ℝ≥0∞`. -/
theorem ennreal_tsum_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tsum_zero]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [tsum_add, ih]

/-! ### Admissible Transition Labels -/

/-- The admissible transition labels `S' ⊆ ℝ₊∞⟨⟨V⟩⟩` (`main.tex:592`): terms of the form `r`
or `r · X` where `r ∈ ℝ≥0` and `X ∈ V`. -/
def admissibleLabels (V : Type u) : Set (MvPowerSeries V ℝ≥0∞) :=
  { w | (∃ r : ℝ≥0, w = MvPowerSeries.C (r : ℝ≥0∞)) ∨
    (∃ (r : ℝ≥0) (x : V), w = MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x) }

/-- Characterization of membership in `admissibleLabels V`. -/
theorem mem_admissibleLabels_iff {V : Type u} {w : MvPowerSeries V ℝ≥0∞} :
    w ∈ admissibleLabels V ↔
      (∃ r : ℝ≥0, w = MvPowerSeries.C (r : ℝ≥0∞)) ∨
        (∃ (r : ℝ≥0) (x : V), w = MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x) :=
  Iff.rfl

/-- Constant series `C r` is identical to `monomial 0 r`. -/
theorem mvPowerSeries_C_eq_monomial {V : Type u} (r : ℝ≥0∞) :
    (MvPowerSeries.C r : MvPowerSeries V ℝ≥0∞) = MvPowerSeries.monomial 0 r := by
  classical
  ext m
  rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_monomial]

/-- Linear monomial `C r * X x` equals `monomial (Finsupp.single x 1) r`. -/
theorem mvPowerSeries_C_mul_X_eq_monomial {V : Type u} (r : ℝ≥0∞) (x : V) :
    (MvPowerSeries.C r * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
      MvPowerSeries.monomial (Finsupp.single x 1) r := by
  classical
  ext m
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]
  split_ifs <;> simp only [mul_one, mul_zero]

/-- Product of two `MvPowerSeries` monomials. -/
theorem mvPowerSeries_monomial_mul_monomial {V : Type u} (m₁ m₂ : V →₀ ℕ) (a b : ℝ≥0∞) :
    (MvPowerSeries.monomial m₁ a * MvPowerSeries.monomial m₂ b : MvPowerSeries V ℝ≥0∞) =
      MvPowerSeries.monomial (m₁ + m₂) (a * b) := by
  classical
  ext m
  rw [MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  by_cases h : m = m₁ + m₂
  · subst h
    simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
  · simp only [h, ↓reduceIte]
    split_ifs with hle hsub
    · exfalso
      apply h
      exact (add_tsub_cancel_of_le hle).symm.trans (by rw [hsub])
    · exact mul_zero a
    · rfl

/-- Zero is an admissible label. -/
theorem zero_mem_admissibleLabels (V : Type u) :
    (0 : MvPowerSeries V ℝ≥0∞) ∈ admissibleLabels V :=
  Or.inl ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩

/-- One is an admissible label. -/
theorem one_mem_admissibleLabels (V : Type u) :
    (1 : MvPowerSeries V ℝ≥0∞) ∈ admissibleLabels V :=
  Or.inl ⟨1, by simp only [ENNReal.coe_one, map_one]⟩

/-- Every finite nonnegative scalar `r ∈ ℝ≥0` yields an admissible constant label. -/
theorem const_mem_admissibleLabels {V : Type u} (r : ℝ≥0) :
    (MvPowerSeries.C (r : ℝ≥0∞) : MvPowerSeries V ℝ≥0∞) ∈ admissibleLabels V :=
  Or.inl ⟨r, rfl⟩

/-- Every term `r · X` with `r ∈ ℝ≥0` and `x ∈ V` is an admissible label. -/
theorem var_mul_mem_admissibleLabels {V : Type u} (r : ℝ≥0) (x : V) :
    (MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ∈
      admissibleLabels V :=
  Or.inr ⟨r, x, rfl⟩

/-- A bare indeterminate `X x` is an admissible label (with weight `1`). -/
theorem X_mem_admissibleLabels {V : Type u} (x : V) :
    (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ∈ admissibleLabels V :=
  Or.inr ⟨1, x, by simp only [ENNReal.coe_one, map_one, one_mul]⟩

/-- The set of admissible labels is nonempty (`main.tex:587`). -/
theorem admissibleLabels_nonempty (V : Type u) : (admissibleLabels V).Nonempty :=
  ⟨0, zero_mem_admissibleLabels V⟩

/-- Scaling an admissible label by a finite nonnegative constant `c ∈ ℝ≥0` preserves
admissibility. -/
theorem scale_mem_admissibleLabels {V : Type u} (c : ℝ≥0) {w : MvPowerSeries V ℝ≥0∞}
    (hw : w ∈ admissibleLabels V) :
    MvPowerSeries.C (c : ℝ≥0∞) * w ∈ admissibleLabels V := by
  rcases hw with ⟨r, rfl⟩ | ⟨r, x, rfl⟩
  · refine Or.inl ⟨c * r, ?_⟩
    rw [← map_mul, ENNReal.coe_mul]
  · refine Or.inr ⟨c * r, x, ?_⟩
    rw [← mul_assoc, ← map_mul, ENNReal.coe_mul]

/-- The variable-increment vector associated with an admissible label (`0` for constants,
`Finsupp.single x 1` for a nonzero `r · X` transition). -/
noncomputable def labelInc {V : Type u} (w : MvPowerSeries V ℝ≥0∞) : V →₀ ℕ := by
  classical
  exact if h : ∃ x : V, MvPowerSeries.coeff (Finsupp.single x 1) w ≠ 0
    then Finsupp.single h.choose 1
    else 0

/-- The scalar weight associated with an admissible label. -/
noncomputable def labelScalar {V : Type u} (w : MvPowerSeries V ℝ≥0∞) : ℝ≥0∞ :=
  MvPowerSeries.coeff (labelInc w) w

/-- Zero has zero variable increment. -/
@[simp]
theorem labelInc_zero {V : Type u} : labelInc (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  classical
  simp only [labelInc, map_zero, ne_eq, not_true_eq_false, exists_false, ↓reduceDIte]

/-- Zero has zero scalar weight. -/
@[simp]
theorem labelScalar_zero {V : Type u} : labelScalar (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  simp only [labelScalar, map_zero]

/-- Constant labels have zero variable increment. -/
@[simp]
theorem labelInc_const {V : Type u} (r : ℝ≥0) :
    labelInc (MvPowerSeries.C (r : ℝ≥0∞) : MvPowerSeries V ℝ≥0∞) = 0 := by
  classical
  have hne : ¬ ∃ x : V, MvPowerSeries.coeff (Finsupp.single x 1)
      (MvPowerSeries.C (r : ℝ≥0∞) : MvPowerSeries V ℝ≥0∞) ≠ 0 := by
    rintro ⟨x, hx⟩
    rw [MvPowerSeries.coeff_C] at hx
    simp only [Finsupp.single_ne_zero.mpr one_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false] at hx
  simp only [labelInc, hne, ↓reduceDIte]

/-- Constant labels have scalar weight `r`. -/
@[simp]
theorem labelScalar_const {V : Type u} (r : ℝ≥0) :
    labelScalar (MvPowerSeries.C (r : ℝ≥0∞) : MvPowerSeries V ℝ≥0∞) = (r : ℝ≥0∞) := by
  classical
  simp only [labelScalar, labelInc_const, MvPowerSeries.coeff_C, ↓reduceIte]

/-- Nonzero linear labels `r · X` increment `x` by `1`. -/
theorem labelInc_var_mul {V : Type u} {r : ℝ≥0} (hr : r ≠ 0) (x : V) :
    labelInc (MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
      Finsupp.single x 1 := by
  classical
  have hex : ∃ y : V, MvPowerSeries.coeff (Finsupp.single y 1)
      (MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ≠ 0 := by
    refine ⟨x, ?_⟩
    rw [mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial_same]
    exact ENNReal.coe_ne_zero.mpr hr
  simp only [labelInc, hex, ↓reduceDIte]
  let y := hex.choose
  have hspec : MvPowerSeries.coeff (Finsupp.single y 1)
      (MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ≠ 0 :=
    hex.choose_spec
  rw [mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial] at hspec
  by_cases heq : Finsupp.single y 1 = Finsupp.single x 1
  · exact heq
  · simp only [heq, ↓reduceIte, ne_eq, not_true_eq_false] at hspec

/-- Linear labels `r · X` have scalar weight `r`. -/
@[simp]
theorem labelScalar_var_mul {V : Type u} (r : ℝ≥0) (x : V) :
    labelScalar (MvPowerSeries.C (r : ℝ≥0∞) * MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
      (r : ℝ≥0∞) := by
  classical
  by_cases hr : r = 0
  · subst hr
    simp only [ENNReal.coe_zero, map_zero, zero_mul, labelScalar_zero]
  · rw [labelScalar, labelInc_var_mul hr x, mvPowerSeries_C_mul_X_eq_monomial,
      MvPowerSeries.coeff_monomial_same]

/-- Every admissible label equals `monomial (labelInc w) (labelScalar w)`. -/
theorem admissible_eq_monomial_labelInc {V : Type u} {w : MvPowerSeries V ℝ≥0∞}
    (hw : w ∈ admissibleLabels V) :
    w = MvPowerSeries.monomial (labelInc w) (labelScalar w) := by
  rcases hw with ⟨r, rfl⟩ | ⟨r, x, rfl⟩
  · rw [labelInc_const, labelScalar_const, mvPowerSeries_C_eq_monomial]
  · by_cases hr : r = 0
    · subst hr
      simp only [ENNReal.coe_zero, map_zero, zero_mul, labelInc_zero, labelScalar_zero]
    · rw [labelInc_var_mul hr x, labelScalar_var_mul, mvPowerSeries_C_mul_X_eq_monomial]

/-- Every admissible label has increment either `0` or a unit vector `Finsupp.single x 1`. -/
theorem labelInc_eq_zero_or_single {V : Type u} {w : MvPowerSeries V ℝ≥0∞}
    (hw : w ∈ admissibleLabels V) :
    labelInc w = 0 ∨ ∃ x : V, labelInc w = Finsupp.single x 1 := by
  rcases hw with ⟨r, rfl⟩ | ⟨r, x, rfl⟩
  · exact Or.inl (labelInc_const r)
  · by_cases hr : r = 0
    · subst hr
      exact Or.inl (by simp only [ENNReal.coe_zero, map_zero, zero_mul, labelInc_zero])
    · exact Or.inr ⟨x, labelInc_var_mul hr x⟩

/-! ### Total Probability Mass, PGFs, PGAs, and PMF Bridge -/

/-- Total probability mass `∑_{σ ∈ ℕ^V} coeff σ f` of a formal power series
(`main.tex:413, 593`). -/
noncomputable def totalMass {V : Type u} (f : MvPowerSeries V ℝ≥0∞) : ℝ≥0∞ :=
  ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ f

/-- Expansion of `totalMass` as an infinite sum over valuations. -/
theorem totalMass_eq_tsum {V : Type u} (f : MvPowerSeries V ℝ≥0∞) :
    totalMass f = ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ f := by
  rw [totalMass]

/-- Total mass of `0` is `0`. -/
@[simp]
theorem totalMass_zero {V : Type u} : totalMass (0 : MvPowerSeries V ℝ≥0∞) = 0 := by
  simp only [totalMass, map_zero, tsum_zero]

/-- Total mass of a monomial equals its coefficient. -/
@[simp]
theorem totalMass_monomial {V : Type u} (σ : V →₀ ℕ) (r : ℝ≥0∞) :
    totalMass (MvPowerSeries.monomial σ r) = r := by
  classical
  rw [totalMass]
  simp_rw [MvPowerSeries.coeff_monomial]
  exact tsum_ite_eq σ (fun _ ↦ r)

/-- Total mass of a constant power series equals the constant. -/
@[simp]
theorem totalMass_C {V : Type u} (r : ℝ≥0∞) :
    totalMass (MvPowerSeries.C r : MvPowerSeries V ℝ≥0∞) = r := by
  rw [mvPowerSeries_C_eq_monomial, totalMass_monomial]

/-- Total mass of `1` is `1`. -/
@[simp]
theorem totalMass_one {V : Type u} : totalMass (1 : MvPowerSeries V ℝ≥0∞) = 1 := by
  rw [← map_one MvPowerSeries.C, totalMass_C]

/-- Total mass of a variable `X x` is `1`. -/
@[simp]
theorem totalMass_X {V : Type u} (x : V) :
    totalMass (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) = 1 := by
  have h : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
      MvPowerSeries.monomial (Finsupp.single x 1) 1 := by
    simpa only [map_one, one_mul] using
      mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 x
  rw [h, totalMass_monomial]

/-- Total mass is additive. -/
theorem totalMass_add {V : Type u} (f g : MvPowerSeries V ℝ≥0∞) :
    totalMass (f + g) = totalMass f + totalMass g := by
  simp only [totalMass, map_add]
  exact tsum_add

/-- Total mass scales homogeneously under scalar multiplication by `C r`. -/
theorem totalMass_C_mul {V : Type u} (r : ℝ≥0∞) (f : MvPowerSeries V ℝ≥0∞) :
    totalMass (MvPowerSeries.C r * f) = r * totalMass f := by
  simp only [totalMass, MvPowerSeries.coeff_C_mul]
  exact ENNReal.tsum_mul_left

/-- Total mass is multiplicative under Cauchy product of power series:
`totalMass (f * g) = totalMass f * totalMass g`. -/
theorem totalMass_mul {V : Type u} (f g : MvPowerSeries V ℝ≥0∞) :
    totalMass (f * g) = totalMass f * totalMass g := by
  classical
  simp only [totalMass, MvPowerSeries.coeff_mul]
  have hprod :
      (∑' a : V →₀ ℕ, MvPowerSeries.coeff a f) * (∑' b : V →₀ ℕ, MvPowerSeries.coeff b g) =
        ∑' a : V →₀ ℕ, ∑' b : V →₀ ℕ,
          MvPowerSeries.coeff a f * MvPowerSeries.coeff b g := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    exact ENNReal.tsum_mul_left.symm
  rw [hprod]
  have hfiber : ∀ (a b : V →₀ ℕ),
      MvPowerSeries.coeff a f * MvPowerSeries.coeff b g =
        ∑' σ : V →₀ ℕ,
          if a + b = σ then MvPowerSeries.coeff a f * MvPowerSeries.coeff b g else 0 :=
    fun a b ↦
      (tsum_ite_eq' (a + b)
        (fun _ ↦ MvPowerSeries.coeff a f * MvPowerSeries.coeff b g)).symm
  trans ∑' σ : V →₀ ℕ, ∑' a : V →₀ ℕ, ∑' b : V →₀ ℕ,
      if a + b = σ then MvPowerSeries.coeff a f * MvPowerSeries.coeff b g else 0
  · refine tsum_congr fun σ ↦ ?_
    trans ∑' p : (V →₀ ℕ) × (V →₀ ℕ),
        if p.1 + p.2 = σ then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0
    · symm
      rw [tsum_eq_sum (s := Finset.antidiagonal σ)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        simp only [hp, ↓reduceIte]
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        simp only [hp, ↓reduceIte]
    · exact tsum_prod'
  · rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [tsum_comm]
    refine tsum_congr fun b ↦ ?_
    exact (hfiber a b).symm

/-- Total mass commutes with countable sums `omegaSum`. -/
theorem totalMass_omegaSum {V : Type u} (f : ℕ → MvPowerSeries V ℝ≥0∞) :
    totalMass (OmegaContinuousSemiring.omegaSum f) = ∑' n : ℕ, totalMass (f n) := by
  simp only [totalMass, coeff_omegaSum]
  exact tsum_comm

/-- Total mass is monotone in the `ω`-CPO order on `MvPowerSeries V ℝ≥0∞`. -/
theorem totalMass_mono {V : Type u} {f g : MvPowerSeries V ℝ≥0∞}
    (h : OmegaContinuousSemiring.ordLe f g) :
    totalMass f ≤ totalMass g :=
  tsum_le_tsum ((ordLe_mvPowerSeries_iff f g).mp h)

/-- A formal power series is a probability generating function (PGF) if its coefficients sum up
to at most `1` (`main.tex:593`). -/
def IsPGF {V : Type u} (f : MvPowerSeries V ℝ≥0∞) : Prop :=
  totalMass f ≤ 1

/-- Characterization of `IsPGF`. -/
theorem isPGF_iff {V : Type u} {f : MvPowerSeries V ℝ≥0∞} :
    IsPGF f ↔ totalMass f ≤ 1 :=
  Iff.rfl

/-- A formal power series is a normalized PGF if its coefficients sum to `1` (`main.tex:625`). -/
def IsNormalizedPGF {V : Type u} (f : MvPowerSeries V ℝ≥0∞) : Prop :=
  totalMass f = 1

/-- Characterization of `IsNormalizedPGF`. -/
theorem isNormalizedPGF_iff {V : Type u} {f : MvPowerSeries V ℝ≥0∞} :
    IsNormalizedPGF f ↔ totalMass f = 1 :=
  Iff.rfl

/-- Every normalized PGF is a PGF. -/
theorem IsNormalizedPGF.isPGF {V : Type u} {f : MvPowerSeries V ℝ≥0∞}
    (hf : IsNormalizedPGF f) : IsPGF f :=
  le_of_eq hf

/-- Every coefficient of a PGF is at most `1` (hence finite). -/
theorem IsPGF.coeff_le_one {V : Type u} {f : MvPowerSeries V ℝ≥0∞}
    (hf : IsPGF f) (σ : V →₀ ℕ) : MvPowerSeries.coeff σ f ≤ 1 :=
  le_trans (le_tsum (fun m ↦ MvPowerSeries.coeff m f) σ) hf

/-- Every coefficient of a PGF is finite (not `⊤`). -/
theorem IsPGF.coeff_ne_top {V : Type u} {f : MvPowerSeries V ℝ≥0∞}
    (hf : IsPGF f) (σ : V →₀ ℕ) : MvPowerSeries.coeff σ f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hf.coeff_le_one σ)

/-- The product of two PGFs is a PGF. -/
theorem IsPGF.mul {V : Type u} {f g : MvPowerSeries V ℝ≥0∞}
    (hf : IsPGF f) (hg : IsPGF g) : IsPGF (f * g) := by
  rw [IsPGF, totalMass_mul]
  calc
    totalMass f * totalMass g ≤ 1 * 1 := mul_le_mul' hf hg
    _ = 1 := one_mul 1

/-- The product of two normalized PGFs is a normalized PGF. -/
theorem IsNormalizedPGF.mul {V : Type u} {f g : MvPowerSeries V ℝ≥0∞}
    (hf : IsNormalizedPGF f) (hg : IsNormalizedPGF g) : IsNormalizedPGF (f * g) := by
  rw [IsNormalizedPGF, totalMass_mul, hf, hg, one_mul]

/-- A convex combination of PGFs is a PGF. -/
theorem IsPGF.convex_add {V : Type u} {p : ℝ≥0} (hp : p ≤ 1)
    {f g : MvPowerSeries V ℝ≥0∞} (hf : IsPGF f) (hg : IsPGF g) :
    IsPGF (MvPowerSeries.C (p : ℝ≥0∞) * f + MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * g) := by
  rw [IsPGF, totalMass_add, totalMass_C_mul, totalMass_C_mul]
  calc
    (p : ℝ≥0∞) * totalMass f + ((1 - p : ℝ≥0) : ℝ≥0∞) * totalMass g
        ≤ (p : ℝ≥0∞) * 1 + ((1 - p : ℝ≥0) : ℝ≥0∞) * 1 :=
          add_le_add (mul_le_mul' le_rfl hf) (mul_le_mul' le_rfl hg)
    _ = ((p + (1 - p) : ℝ≥0) : ℝ≥0∞) := by
          simp only [mul_one, ENNReal.coe_add]
    _ = 1 := by
          rw [add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- Every normalized PGF induces a canonical Mathlib `PMF (V →₀ ℕ)`. -/
noncomputable def IsNormalizedPGF.toPMF {V : Type u} {f : MvPowerSeries V ℝ≥0∞}
    (hf : IsNormalizedPGF f) : PMF (V →₀ ℕ) :=
  ⟨fun σ ↦ MvPowerSeries.coeff σ f, by
    rw [← hf]
    exact CompleteLattice.summable.hasSum⟩

/-- Evaluation of `IsNormalizedPGF.toPMF`. -/
@[simp]
theorem IsNormalizedPGF.toPMF_apply {V : Type u} {f : MvPowerSeries V ℝ≥0∞}
    (hf : IsNormalizedPGF f) (σ : V →₀ ℕ) :
    hf.toPMF σ = MvPowerSeries.coeff σ f := by
  rw [toPMF]
  rfl

/-- Support of a formal power series: valuations with nonzero coefficient (`main.tex:215, 594`). -/
def seriesSupport {V : Type u} (f : MvPowerSeries V ℝ≥0∞) : Set (V →₀ ℕ) :=
  { σ | MvPowerSeries.coeff σ f ≠ 0 }

/-- Membership characterization for `seriesSupport`. -/
theorem mem_seriesSupport_iff {V : Type u} {f : MvPowerSeries V ℝ≥0∞} {σ : V →₀ ℕ} :
    σ ∈ seriesSupport f ↔ MvPowerSeries.coeff σ f ≠ 0 :=
  Iff.rfl

/-- A weighted automaton over `MvPowerSeries V ℝ≥0∞` is a probability generating automaton (PGA)
if its state space is nonempty, all weights are admissible labels (`r` or `r · X`), and its
semantics `‖A‖` is a PGF (`main.tex:592-593`). -/
def IsPGA {V : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) : Prop :=
  Nonempty Q ∧ A.IsAdmissible (admissibleLabels V) ∧ IsPGF A.semantics

/-- Characterization of `IsPGA`. -/
theorem isPGA_iff {V : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} :
    IsPGA A ↔ Nonempty Q ∧ A.IsAdmissible (admissibleLabels V) ∧ IsPGF A.semantics :=
  Iff.rfl

/-- Boundary-scalar condition: all initial and final weights are scalar constants `r ∈ ℝ≥0`
(automatically a subset of `admissibleLabels V`). -/
def HasScalarBoundary {V : Type u} {Q : Type v}
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) : Prop :=
  (∀ q : Q, ∃ r : ℝ≥0, A.init q = MvPowerSeries.C (r : ℝ≥0∞)) ∧
    (∀ q : Q, ∃ r : ℝ≥0, A.final q = MvPowerSeries.C (r : ℝ≥0∞))

/-- Characterization of `HasScalarBoundary`. -/
theorem hasScalarBoundary_iff {V : Type u} {Q : Type v}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} :
    HasScalarBoundary A ↔
      (∀ q : Q, ∃ r : ℝ≥0, A.init q = MvPowerSeries.C (r : ℝ≥0∞)) ∧
        (∀ q : Q, ∃ r : ℝ≥0, A.final q = MvPowerSeries.C (r : ℝ≥0∞)) :=
  Iff.rfl

/-- Scalar initial weights are automatically admissible labels. -/
theorem HasScalarBoundary.init_admissible {V : Type u} {Q : Type v}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (h : HasScalarBoundary A) (q : Q) :
    A.init q ∈ admissibleLabels V := by
  obtain ⟨r, hr⟩ := h.1 q
  exact Or.inl ⟨r, hr⟩

/-- Scalar final weights are automatically admissible labels. -/
theorem HasScalarBoundary.final_admissible {V : Type u} {Q : Type v}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (h : HasScalarBoundary A) (q : Q) :
    A.final q ∈ admissibleLabels V := by
  obtain ⟨r, hr⟩ := h.2 q
  exact Or.inl ⟨r, hr⟩

/-- Reindexing preserves `IsPGA`. -/
theorem IsPGA.reindex {V : Type u} {Q : Type v} {Q' : Type w}
    [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (e : Q ≃ Q') (hA : IsPGA A) :
    IsPGA (A.reindex e) :=
  ⟨⟨e hA.1.some⟩, A.reindex_isAdmissible e hA.2.1, by
    rw [IsPGF, A.reindex_semantics e]
    exact hA.2.2⟩

/-- Reindexing preserves `HasScalarBoundary`. -/
theorem HasScalarBoundary.reindex {V : Type u} {Q : Type v} {Q' : Type w}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (e : Q ≃ Q') (h : HasScalarBoundary A) :
    HasScalarBoundary (A.reindex e) :=
  ⟨fun q' ↦ by simpa only [WeightedAutomaton.reindex_init] using h.1 (e.symm q'),
    fun q' ↦ by simpa only [WeightedAutomaton.reindex_final] using h.2 (e.symm q')⟩

/-! ### Multi-Counter Path-Weight Characterization (`main.tex:609-610`) -/

/-- Series weight of a finite state path `π : Fin (k + 1) → Q` in a weighted automaton `A`
over a commutative semiring `S`. -/
def pathSeries {S : Type*} [CommSemiring S] {Q : Type v} (A : WeightedAutomaton S Q)
    (k : ℕ) (π : Fin (k + 1) → Q) : S :=
  A.init (π 0) * (∏ i : Fin k, A.trans (π i.castSucc) (π i.succ)) * A.final (π (Fin.last k))

private lemma sum_pow_mul_final_eq_paths {S : Type*} [CommSemiring S] {Q : Type v}
    [Fintype Q] [DecidableEq Q] (M : Matrix Q Q S) (F : Q → S) (k : ℕ) :
    ∀ p : Q,
      (∑ q : Q, (M ^ k) p q * F q) =
        ∑ π : Fin k → Q,
          (∏ i : Fin k, M ((Fin.cons (α := fun _ ↦ Q) p π) i.castSucc)
            ((Fin.cons (α := fun _ ↦ Q) p π) i.succ)) *
            F ((Fin.cons (α := fun _ ↦ Q) p π) (Fin.last k)) := by
  induction k with
  | zero =>
    intro p
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    intro p
    rw [pow_succ']
    calc
      ∑ q : Q, (M * M ^ k) p q * F q
          = ∑ q : Q, (∑ r : Q, M p r * (M ^ k) r q) * F q := by
            simp only [Matrix.mul_apply]
      _ = ∑ q : Q, ∑ r : Q, M p r * ((M ^ k) r q * F q) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
      _ = ∑ r : Q, M p r * (∑ q : Q, (M ^ k) r q * F q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Q, M p r *
            ∑ τ : Fin k → Q,
              (∏ i : Fin k, M ((Fin.cons (α := fun _ ↦ Q) r τ) i.castSucc)
                ((Fin.cons (α := fun _ ↦ Q) r τ) i.succ)) *
                F ((Fin.cons (α := fun _ ↦ Q) r τ) (Fin.last k)) := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [ih r]
      _ = ∑ r : Q, ∑ τ : Fin k → Q,
            M p r * ((∏ i : Fin k, M ((Fin.cons (α := fun _ ↦ Q) r τ) i.castSucc)
              ((Fin.cons (α := fun _ ↦ Q) r τ) i.succ)) *
              F ((Fin.cons (α := fun _ ↦ Q) r τ) (Fin.last k))) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x : Q × (Fin k → Q),
            (M p x.1 * ∏ i : Fin k, M ((Fin.cons (α := fun _ ↦ Q) x.1 x.2) i.castSucc)
              ((Fin.cons (α := fun _ ↦ Q) x.1 x.2) i.succ)) *
              F ((Fin.cons (α := fun _ ↦ Q) x.1 x.2) (Fin.last k)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun τ _ ↦
              (mul_assoc _ _ _).symm
      _ = ∑ π : Fin (k + 1) → Q,
            (∏ i : Fin (k + 1), M ((Fin.cons (α := fun _ ↦ Q) p π) i.castSucc)
              ((Fin.cons (α := fun _ ↦ Q) p π) i.succ)) *
              F ((Fin.cons (α := fun _ ↦ Q) p π) (Fin.last (k + 1))) := by
            refine Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ Q)) _ _ fun x ↦ ?_
            have hcons : (Fin.consEquiv (fun _ ↦ Q)) x = Fin.cons (α := fun _ ↦ Q) x.1 x.2 := rfl
            rw [hcons, Fin.prod_univ_succ]
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
              Fin.cons_succ, Fin.castSucc_succ]
            rfl

/-- Level-`k` matrix-power sum equals the sum of `pathSeries` over all length-`k` paths. -/
theorem sum_init_pow_final_eq_sum_paths {S : Type*} [CommSemiring S] {Q : Type v}
    [Fintype Q] [DecidableEq Q] (A : WeightedAutomaton S Q) (k : ℕ) :
    (∑ p : Q, ∑ q : Q, A.init p * (A.trans ^ k) p q * A.final q) =
      ∑ π : Fin (k + 1) → Q, pathSeries A k π := by
  calc
    ∑ p : Q, ∑ q : Q, A.init p * (A.trans ^ k) p q * A.final q
        = ∑ p : Q, A.init p * ∑ q : Q, (A.trans ^ k) p q * A.final q := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ mul_assoc _ _ _
    _ = ∑ p : Q, ∑ τ : Fin k → Q,
          A.init p * ((∏ i : Fin k, A.trans ((Fin.cons (α := fun _ ↦ Q) p τ) i.castSucc)
            ((Fin.cons (α := fun _ ↦ Q) p τ) i.succ)) *
            A.final ((Fin.cons (α := fun _ ↦ Q) p τ) (Fin.last k))) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [sum_pow_mul_final_eq_paths, Finset.mul_sum]
    _ = ∑ x : Q × (Fin k → Q), pathSeries A k (Fin.cons (α := fun _ ↦ Q) x.1 x.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          simp only [pathSeries, Fin.cons_zero, mul_assoc]
    _ = ∑ π : Fin (k + 1) → Q, pathSeries A k π := by
          refine Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ Q)) _ _ fun _ ↦ rfl

/-- Total variable-increment vector accumulated along a path `π : Fin (k + 1) → Q`. -/
noncomputable def pathInc {V : Type u} {Q : Type v}
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (k : ℕ) (π : Fin (k + 1) → Q) : V →₀ ℕ :=
  labelInc (A.init (π 0)) +
    (∑ i : Fin k, labelInc (A.trans (π i.castSucc) (π i.succ))) +
    labelInc (A.final (π (Fin.last k)))

/-- Total scalar weight accumulated along a path `π : Fin (k + 1) → Q`. -/
noncomputable def pathWeight {V : Type u} {Q : Type v}
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (k : ℕ) (π : Fin (k + 1) → Q) : ℝ≥0∞ :=
  labelScalar (A.init (π 0)) *
    (∏ i : Fin k, labelScalar (A.trans (π i.castSucc) (π i.succ))) *
    labelScalar (A.final (π (Fin.last k)))

/-- Every path series in an admissible automaton is a single monomial with exponent `pathInc`
and scalar coefficient `pathWeight`. -/
theorem pathSeries_eq_monomial {V : Type u} {Q : Type v}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) (k : ℕ) (π : Fin (k + 1) → Q) :
    pathSeries A k π = MvPowerSeries.monomial (pathInc A k π) (pathWeight A k π) := by
  have hprod : ∀ (s : Finset (Fin k)) (f : Fin k → MvPowerSeries V ℝ≥0∞),
      (∀ i ∈ s, f i ∈ admissibleLabels V) →
      (∏ i ∈ s, f i) = MvPowerSeries.monomial (∑ i ∈ s, labelInc (f i))
        (∏ i ∈ s, labelScalar (f i)) := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, MvPowerSeries.monomial_zero_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
      conv_lhs => rw [admissible_eq_monomial_labelInc (hf a (Finset.mem_insert_self a s))]
      exact mvPowerSeries_monomial_mul_monomial _ _ _ _
  simp only [pathSeries, pathInc, pathWeight]
  rw [hprod Finset.univ (fun i ↦ A.trans (π i.castSucc) (π i.succ))
    (fun i _ ↦ hA.trans_mem (π i.castSucc) (π i.succ))]
  conv_lhs =>
    rw [admissible_eq_monomial_labelInc (hA.init_mem (π 0)),
      admissible_eq_monomial_labelInc (hA.final_mem (π (Fin.last k)))]
  rw [mvPowerSeries_monomial_mul_monomial, mvPowerSeries_monomial_mul_monomial]

/-- General path-sum semantics for admissible weighted automata over `MvPowerSeries V ℝ≥0∞`:
the coefficient of `X^σ` in `‖A‖` is the sum of `pathWeight` over all paths whose cumulative
variable-increment vector equals `σ` (`main.tex:609-610`). -/
theorem coeff_semantics_eq_path_sum {V : Type u} {Q : Type v}
    [DecidableEq V] [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ A.semantics =
      ∑' k : ℕ, ∑ π : Fin (k + 1) → Q,
        if pathInc A k π = σ then pathWeight A k π else 0 := by
  rw [WeightedAutomaton.semantics_eq_omegaSum_pow, coeff_omegaSum]
  refine tsum_congr fun k ↦ ?_
  rw [sum_init_pow_final_eq_sum_paths, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [pathSeries_eq_monomial hA k π, MvPowerSeries.coeff_monomial]
  by_cases h : pathInc A k π = σ
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- Marginal multi-counter path theorem (`main.tex:609-610`): the probability that variable `x`
takes value `n` equals the sum of weights of all paths whose total `x`-increment is `n`. -/
theorem marginal_prob_eq_path_sum {V : Type u} {Q : Type v}
    [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) (x : V) (n : ℕ) :
    (∑' σ : V →₀ ℕ, if σ x = n then MvPowerSeries.coeff σ A.semantics else 0) =
      ∑' k : ℕ, ∑ π : Fin (k + 1) → Q,
        if pathInc A k π x = n then pathWeight A k π else 0 := by
  classical
  have h1 : ∀ σ : V →₀ ℕ,
      (if σ x = n then MvPowerSeries.coeff σ A.semantics else 0) =
        ∑' k : ℕ, ∑ π : Fin (k + 1) → Q,
          if σ x = n ∧ pathInc A k π = σ then pathWeight A k π else 0 := by
    intro σ
    rw [coeff_semantics_eq_path_sum hA σ]
    by_cases hσ : σ x = n
    · simp only [hσ, ↓reduceIte, true_and]
    · simp only [hσ, ↓reduceIte, false_and, Finset.sum_const_zero, tsum_zero]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  rw [ennreal_tsum_finset_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : pathInc A k π x = n
  · simp only [hπ, ↓reduceIte]
    trans ∑' σ : V →₀ ℕ, if pathInc A k π = σ then pathWeight A k π else 0
    · refine tsum_congr fun σ ↦ ?_
      by_cases heq : pathInc A k π = σ
      · subst heq
        simp only [hπ, and_self, ↓reduceIte]
      · simp only [heq, and_false, ↓reduceIte]
    · exact tsum_ite_eq' (pathInc A k π) (fun _ ↦ pathWeight A k π)
  · simp only [hπ, ↓reduceIte]
    trans ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
    · refine tsum_congr fun σ ↦ ?_
      split_ifs with h
      · exfalso
        exact hπ (h.2.symm ▸ h.1)
      · rfl
    · exact tsum_zero

private lemma finsupp_finset_sum_apply {V ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finsupp.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- For any admissible automaton with scalar initial and final weights, `pathInc A k π x` is
literally the number of `x`-transitions taken along the path `π` (`main.tex:609-610`). -/
theorem pathInc_eq_card_var_transitions {V : Type u} {Q : Type v} [DecidableEq V]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : A.IsAdmissible (admissibleLabels V)) (hB : HasScalarBoundary A)
    (k : ℕ) (π : Fin (k + 1) → Q) (x : V) :
    pathInc A k π x =
      (Finset.univ.filter fun i : Fin k ↦
        labelInc (A.trans (π i.castSucc) (π i.succ)) = Finsupp.single x 1).card := by
  obtain ⟨r₀, hr₀⟩ := hB.1 (π 0)
  obtain ⟨r₁, hr₁⟩ := hB.2 (π (Fin.last k))
  simp only [pathInc, hr₀, hr₁, labelInc_const, zero_add, add_zero]
  rw [finsupp_finset_sum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases labelInc_eq_zero_or_single (hA.trans_mem (π i.castSucc) (π i.succ)) with h0 | ⟨y, hy⟩
  · rw [h0]
    have hne : (0 : V →₀ ℕ) ≠ Finsupp.single x 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp only [Finsupp.zero_apply, hne, ↓reduceIte]
  · rw [hy]
    by_cases hyx : y = x
    · subst hyx
      simp only [Finsupp.single_eq_same, ↓reduceIte]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hyx)]
      have hne : Finsupp.single y 1 ≠ Finsupp.single x 1 := by
        intro heq
        have h := congr_arg (fun f : V →₀ ℕ ↦ f y) heq
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hyx] at h
        exact one_ne_zero h
      simp only [hne, ↓reduceIte]

end Papers.arxiv_2512_13185
