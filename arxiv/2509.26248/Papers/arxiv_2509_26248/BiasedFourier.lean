module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-Biased Boolean Fourier Analysis, Influences, and Noise Operator

This module defines the `p`-biased Fourier-analytic objects and proves the foundational identities
of §1.3 and §4 of `arXiv:2509.26248`:

- `p`-biased inner product, `L²(μ_p)` norm, Fourier characters `χ_S`, coefficients `f̂(S)`,
  low/high-degree truncations, coordinate/total influences, pull-back distribution `ν_p`,
  noise operator `T_{δ, p}`, and noise sensitivity `NS_{δ, p}` (§1, §4, `s.influence.tex`).
- Orthonormality of `p`-biased Fourier characters, Fourier inversion, and the
  Parseval–Plancherel identity (`s.influence.tex:7-20`).
- **Example 1.18** (`example:minors_destroy_significance`, `s.introduction.tex:233-242`):
  influence collapse under a minor map.
- **Proposition 4.2** (`proposition:influence:alternative_definitions_of_inf`,
  `s.influence.tex:29-34`): spectral, variance-difference, and pivot-probability formulas
  for `p`-biased coordinate influence.
- **Corollary 4.3** (`corollary:influence:total_influence_formula`, `s.influence.tex:59-64`):
  spectral formula for total influence `I^{(p)}[f] = ∑_S |S| · f̂(S)²`.
- **Proposition 4.12** (`proposition:noise:coefficients_of_noise_operator`,
  `s.influence.tex:340-345`): Fourier decomposition of the `p`-biased noise operator `T_{δ, p}`.
- Exact bridges at `p = 1/2` connecting `biasedInfluence`, `biasedNoiseSensitivity`, and
  `IsPTFDeg` to `Cslib.BitString` (`influence`, `noiseSensitivity`, `IsPTF`).
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib.BitString
open scoped BigOperators

/-! ### Definitions: `p`-biased Fourier space, pull-back distribution, and noise (§4) -/

/-- Inner product `⟨f, g⟩_p = E_p[f · g]` in `L²({0, 1}ⁿ, μ_p)`. -/
def biasedInner {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p (fun x ↦ f x * g x)

/-- Squared `L²(μ_p)` norm `‖f‖_p² = E_p[f²]`. -/
def biasedNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  biasedInner p f f

/-- Singleton `p`-biased Fourier character `χ_i(x) = (x_i - p) / √(p(1-p))`
(Definition 4.1, `s.influence.tex:7-14`). -/
noncomputable def biasedChiSingle {ι : Type*} (p : ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  (bitVal ℝ (x i) - p) / Real.sqrt (p * (1 - p))

/-- `p`-biased Fourier character `χ_S = ∏_{i ∈ S} χ_i` (Definition 4.1). -/
noncomputable def biasedChi {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedChiSingle p i x

/-- `p`-biased Fourier coefficient `f̂(S) = ⟨f, χ_S⟩_p`. -/
noncomputable def biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  biasedInner p f (biasedChi p S)

/-- Low-degree truncation `f^{≤ d} = ∑_{|S| ≤ d} f̂(S) χ_S` (`s.influence.tex:21`). -/
noncomputable def lowDegTrunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
    biasedFourierCoeff p f S * biasedChi p S x

/-- High-degree truncation `f^{> d} = ∑_{|S| > d} f̂(S) χ_S` (`s.influence.tex:21`). -/
noncomputable def highDegTrunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ d < S.card),
    biasedFourierCoeff p f S * biasedChi p S x

/-- `p`-biased coordinate influence `Inf^{(p)}_i[f]` (Definition 1.17,
`s.introduction.tex:223-229`). -/
def biasedInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  bernoulliAverage p (fun x ↦
    (f x - ((1 - p) * f (update x i false) + p * f (update x i true))) ^ 2)

/-- `p`-biased total influence `I^{(p)}[f] = ∑_i Inf^{(p)}_i[f]`. -/
def biasedTotalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, biasedInfluence p f i

/-- Pull-back distribution weight `ν_p(z)` on `{0, 1}^{2n}` (Definition 4.5,
`s.influence.tex:92-94`): probability of drawing a uniform 2-to-1 map `π` and `x ~ μ_{p, n}`
such that `x ∘ π = z`. -/
noncomputable def pullbackWeight {n : ℕ} (p : ℝ) (z : Fin (2 * n) → Bool) : ℝ :=
  (∑ π ∈ twoToOneMaps n,
    ∑ x : Fin n → Bool, if x ∘ π = z then bernoulliWeight p x else 0) /
    ((twoToOneMaps n).card : ℝ)

/-- Expectation under the pull-back distribution `ν_p`. -/
noncomputable def pullbackAverage {n : ℕ} (p : ℝ) (f : (Fin (2 * n) → Bool) → ℝ) : ℝ :=
  ∑ z : Fin (2 * n) → Bool, pullbackWeight p z * f z

/-- Weight of `y` under the `(p, δ)`-noisy distribution `N_{δ, p}(x)` (Definition 4.11,
`s.influence.tex:322-336`). -/
def biasedNoiseWeight {ι : Type*} [Fintype ι] (δ p : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, ((if y i = x i then δ else 0) + (1 - δ) * (if y i then p else 1 - p))

/-- `p`-biased noise operator `T_{δ, p}[f](x) = E_{y ~ N_{δ, p}(x)}[f(y)]`
(Definition 4.11, `s.influence.tex:332-335`). -/
def biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] (δ p : ℝ)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, biasedNoiseWeight δ p x y * f y

/-- `p`-biased noise sensitivity `NS_{δ, p}[f] = Pr_{x ~ μ_p, y ~ N_{δ, p}(x)}[f(x) ≠ f(y)]`
(Definition 4.13, `s.influence.tex:356-361`). -/
def biasedNoiseSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] (δ p : ℝ)
    (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p (fun x ↦
    ∑ y : ι → Bool, biasedNoiseWeight δ p x y * (if f x ≠ f y then 1 else 0))

/-- Evaluation of `biasedInner`. -/
theorem biasedInner_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedInner p f g = bernoulliAverage p (fun x ↦ f x * g x) := by
  unfold biasedInner; rfl

/-- Evaluation of `biasedNormSq`. -/
theorem biasedNormSq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) :
    biasedNormSq p f = bernoulliAverage p (fun x ↦ f x * f x) := by
  unfold biasedNormSq biasedInner; rfl

/-- Evaluation of `biasedTotalInfluence`. -/
theorem biasedTotalInfluence_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) :
    biasedTotalInfluence p f = ∑ i : ι, biasedInfluence p f i := by
  unfold biasedTotalInfluence; rfl

/-- Evaluation of `pullbackWeight`. -/
theorem pullbackWeight_eq {n : ℕ} (p : ℝ) (z : Fin (2 * n) → Bool) :
    pullbackWeight p z =
      (∑ π ∈ twoToOneMaps n,
        ∑ x : Fin n → Bool, if x ∘ π = z then bernoulliWeight p x else 0) /
        ((twoToOneMaps n).card : ℝ) := by
  unfold pullbackWeight; rfl

/-- Evaluation of `pullbackAverage`. -/
theorem pullbackAverage_eq {n : ℕ} (p : ℝ) (f : (Fin (2 * n) → Bool) → ℝ) :
    pullbackAverage p f = ∑ z : Fin (2 * n) → Bool, pullbackWeight p z * f z := by
  unfold pullbackAverage; rfl

/-- Evaluation of `biasedNoiseOp`. -/
theorem biasedNoiseOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (δ p : ℝ)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp δ p f x = ∑ y : ι → Bool, biasedNoiseWeight δ p x y * f y := by
  unfold biasedNoiseOp; rfl

/-- Evaluation of `biasedNoiseSensitivity`. -/
theorem biasedNoiseSensitivity_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (δ p : ℝ)
    (f : (ι → Bool) → Bool) :
    biasedNoiseSensitivity δ p f =
      bernoulliAverage p (fun x ↦
        ∑ y : ι → Bool, biasedNoiseWeight δ p x y * (if f x ≠ f y then 1 else 0)) := by
  unfold biasedNoiseSensitivity; rfl

/-- Nonnegativity of `biasedNoiseWeight` for `δ, p ∈ [0, 1]`. -/
theorem biasedNoiseWeight_nonneg {ι : Type*} [Fintype ι] {δ p : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ι → Bool) :
    0 ≤ biasedNoiseWeight δ p x y := by
  refine Finset.prod_nonneg fun i _ ↦ add_nonneg (by split_ifs <;> linarith) ?_
  refine mul_nonneg (by linarith) (by split_ifs <;> linarith)

/-- `biasedNoiseWeight δ p x` sums to `1` over all `y`. -/
theorem sum_biasedNoiseWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ p : ℝ) (x : ι → Bool) :
    ∑ y : ι → Bool, biasedNoiseWeight δ p x y = 1 := by
  have h1 : ∀ y : ι → Bool, biasedNoiseWeight δ p x y =
      ∏ i : ι, ((if y i = x i then δ else 0) + (1 - δ) * (if y i then p else 1 - p)) :=
    fun _ ↦ rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b ↦ (if b = x i then δ else 0) +
    (1 - δ) * (if b then p else 1 - p))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### `p`-biased Fourier characters, inversion, and Parseval–Plancherel -/

/-- Single-coordinate first moment of `biasedChiSingle`. -/
theorem biasedChiSingle_expect_zero (p : ℝ) :
    (1 - p) * ((bitVal ℝ false - p) / Real.sqrt (p * (1 - p))) +
      p * ((bitVal ℝ true - p) / Real.sqrt (p * (1 - p))) = 0 := by
  simp only [bitVal_false, bitVal_true]
  ring

/-- Single-coordinate second moment of `biasedChiSingle`. -/
theorem biasedChiSingle_expect_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * ((bitVal ℝ false - p) / Real.sqrt (p * (1 - p))) ^ 2 +
      p * ((bitVal ℝ true - p) / Real.sqrt (p * (1 - p))) ^ 2 = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  simp only [bitVal_false, bitVal_true, div_pow, hsq]
  field_simp [hpos.ne']
  ring

/-- Product form of `biasedChi` over all coordinates. -/
theorem biasedChi_eq_prod_univ (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedChi p S x = ∏ i : ι, if i ∈ S then biasedChiSingle p i x else 1 := by
  rw [biasedChi, Finset.prod_ite_mem, Finset.univ_inter]

/-- **Orthonormality of `p`-biased Fourier characters** (`s.influence.tex:16`). -/
theorem biasedInner_biasedChi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    biasedInner p (biasedChi p S) (biasedChi p T) = if S = T then 1 else 0 := by
  unfold biasedInner
  have hfun : (fun x : ι → Bool ↦ biasedChi p S x * biasedChi p T x) =
      fun x ↦ ∏ i : ι, (if i ∈ S then biasedChiSingle p i x else 1) *
        (if i ∈ T then biasedChiSingle p i x else 1) := by
    funext x
    rw [biasedChi_eq_prod_univ, biasedChi_eq_prod_univ, ← Finset.prod_mul_distrib]
  rw [hfun]
  simp only [biasedChiSingle]
  rw [bernoulliAverage_prod (g := fun i b ↦
    (if i ∈ S then (bitVal ℝ b - p) / Real.sqrt (p * (1 - p)) else 1) *
      (if i ∈ T then (bitVal ℝ b - p) / Real.sqrt (p * (1 - p)) else 1))]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, ← sq]
      simpa only [sq] using biasedChiSingle_expect_sq hp0 hp1
    · simp only [hi, ite_false, mul_one]; ring
  · rw [ite_eq_right hST]
    have hex : ∃ i : ι, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact ⟨fun hi ↦ (hall i).1 hi, fun hi ↦ by_contra fun hni ↦ (hall i).2 hni hi⟩
    obtain ⟨i, hi | hi⟩ := hex
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hi.1, hi.2, ite_true, ite_false, mul_one, bitVal_false, bitVal_true]
      ring
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hi.1, hi.2, ite_true, ite_false, one_mul, bitVal_false, bitVal_true]
      ring

omit [DecidableEq ι] in
/-- Kernel identity `∑_S χ_S(x) χ_S(y) = 1 / μ_p(x)` if `x = y` and `0` otherwise. -/
theorem sum_biasedChi_mul_biasedChi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : ι → Bool) :
    ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      if x = y then (bernoulliWeight p x)⁻¹ else 0 := by
  classical
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have hprod : ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      ∏ i : ι, (biasedChiSingle p i x * biasedChiSingle p i y + 1) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset ι).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, biasedChi, Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, bernoulliWeight, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [biasedChiSingle, ← sq, div_pow, hsq]
    cases x i
    · simp only [bitVal_false, Bool.false_eq_true, ite_false]
      field_simp [hp0.ne', (sub_pos.2 hp1).ne']
      ring
    · simp only [bitVal_true, ite_true]
      field_simp [hp0.ne', (sub_pos.2 hp1).ne']
      ring
  · rw [ite_eq_right hxy]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [biasedChiSingle]
    have hmul : ((bitVal ℝ (x i) - p) / Real.sqrt (p * (1 - p))) *
        ((bitVal ℝ (y i) - p) / Real.sqrt (p * (1 - p))) =
        ((bitVal ℝ (x i) - p) * (bitVal ℝ (y i) - p)) / (p * (1 - p)) := by
      rw [div_mul_div_comm, ← sq, hsq]
    rw [hmul]
    cases hx : x i <;> cases hy : y i
    · exact (hi (hx.trans hy.symm)).elim
    · simp only [bitVal_false, bitVal_true]
      field_simp [hp0.ne', (sub_pos.2 hp1).ne']; ring
    · simp only [bitVal_false, bitVal_true]
      field_simp [hp0.ne', (sub_pos.2 hp1).ne']; ring
    · exact (hi (hx.trans hy.symm)).elim

/-- **Fourier inversion** on `L²({0, 1}ⁿ, μ_p)` (`s.influence.tex:16`). -/
theorem sum_biasedFourierCoeff_mul_biasedChi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S x = f x := by
  simp only [biasedFourierCoeff, biasedInner, bernoulliAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : ι → Bool,
      ∑ S : Finset ι, bernoulliWeight p y * (f y * biasedChi p S y) * biasedChi p S x =
        if y = x then f x else 0 := by
    intro y
    have hfac : ∑ S : Finset ι,
        bernoulliWeight p y * (f y * biasedChi p S y) * biasedChi p S x =
        bernoulliWeight p y * f y * ∑ S : Finset ι, biasedChi p S y * biasedChi p S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hfac, sum_biasedChi_mul_biasedChi hp0 hp1 y x]
    split_ifs with hyx
    · subst hyx
      have hw : bernoulliWeight p y ≠ 0 := (bernoulliWeight_pos hp0 hp1 y).ne'
      field_simp [hw]
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Uniqueness of `p`-biased Fourier coefficients**. -/
theorem biasedFourierCoeff_sum_mul_biasedChi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Finset ι → ℝ) (T : Finset ι) :
    biasedFourierCoeff p (fun x ↦ ∑ S : Finset ι, c S * biasedChi p S x) T = c T := by
  simp only [biasedFourierCoeff, biasedInner, bernoulliAverage, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S : Finset ι,
      ∑ x : ι → Bool, bernoulliWeight p x * (c S * biasedChi p S x * biasedChi p T x) =
        c S * if S = T then 1 else 0 := by
    intro S
    rw [← biasedInner_biasedChi hp0 hp1 S T, biasedInner, bernoulliAverage, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Plancherel identity** (`s.influence.tex:18`): `⟨f, g⟩_p = ∑_S f̂(S) ĝ(S)`. -/
theorem biasedInner_eq_sum_biasedFourierCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : (ι → Bool) → ℝ) :
    biasedInner p f g = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedFourierCoeff p g S := by
  conv_lhs =>
    rw [show f = fun x ↦ ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S x from
      funext fun x ↦ (sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f x).symm]
  simp only [biasedInner, bernoulliAverage, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hRHS : biasedFourierCoeff p f S * biasedFourierCoeff p g S =
      ∑ x : ι → Bool,
        biasedFourierCoeff p f S * (bernoulliWeight p x * (g x * biasedChi p S x)) := by
    conv_lhs => rhs; unfold biasedFourierCoeff biasedInner bernoulliAverage
    rw [Finset.mul_sum]
  rw [hRHS]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Parseval identity** (`s.influence.tex:19`): `‖f‖_p² = ∑_S f̂(S)²`. -/
theorem biasedNormSq_eq_sum_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    biasedNormSq p f = ∑ S : Finset ι, biasedFourierCoeff p f S ^ 2 := by
  simpa only [biasedNormSq, sq] using biasedInner_eq_sum_biasedFourierCoeff hp0 hp1 f f

/-- The empty-set Fourier coefficient equals the `p`-biased expectation. -/
theorem biasedFourierCoeff_empty (p : ℝ) (f : (ι → Bool) → ℝ) :
    biasedFourierCoeff p f ∅ = bernoulliAverage p f := by
  simp [biasedFourierCoeff, biasedInner, biasedChi]

/-- Squared `L²(μ_p)` norm of the high-degree truncation `f^{> d}`. -/
theorem biasedNormSq_highDegTrunc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ) (f : (ι → Bool) → ℝ) :
    biasedNormSq p (highDegTrunc p d f) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ d < S.card),
        biasedFourierCoeff p f S ^ 2 := by
  rw [biasedNormSq_eq_sum_sq hp0 hp1]
  have hrew : highDegTrunc p d f =
      fun x ↦ ∑ S : Finset ι, (if d < S.card then biasedFourierCoeff p f S else 0) *
        biasedChi p S x := by
    funext x
    simp [highDegTrunc, Finset.sum_filter]
  rw [hrew, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [biasedFourierCoeff_sum_mul_biasedChi hp0 hp1]
  split_ifs <;> simp

/-- Squared `L²(μ_p)` norm of the low-degree truncation `f^{≤ d}`. -/
theorem biasedNormSq_lowDegTrunc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (d : ℕ) (f : (ι → Bool) → ℝ) :
    biasedNormSq p (lowDegTrunc p d f) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        biasedFourierCoeff p f S ^ 2 := by
  rw [biasedNormSq_eq_sum_sq hp0 hp1]
  have hrew : lowDegTrunc p d f =
      fun x ↦ ∑ S : Finset ι, (if S.card ≤ d then biasedFourierCoeff p f S else 0) *
        biasedChi p S x := by
    funext x
    simp [lowDegTrunc, Finset.sum_filter]
  rw [hrew, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [biasedFourierCoeff_sum_mul_biasedChi hp0 hp1]
  split_ifs <;> simp

/-! ### Coordinate conditioning and Proposition 4.2 / Corollary 4.3 (`s.influence.tex:29-64`) -/

/-- Factoring out coordinate `i` from `bernoulliWeight p x`. -/
theorem bernoulliWeight_split (p : ℝ) (i : ι) (x : ι → Bool) :
    bernoulliWeight p x =
      (if x i then p else 1 - p) *
        ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) := by
  unfold bernoulliWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]

/-- Updating coordinate `i` preserves the product of weights over all other coordinates. -/
private theorem prod_erase_update (p : ℝ) (i : ι) (x : ι → Bool) (b : Bool) :
    ∏ j ∈ Finset.univ.erase i, (if update x i b j then p else 1 - p) =
      ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Flipping coordinate `i` inside a sum over `{0, 1}ⁿ` weighted by the remaining coordinates. -/
private theorem sum_restWeight_update (p : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (b : Bool) :
    ∑ x : ι → Bool, bernoulliWeight p x * h (update x i b) =
      ∑ x : ι → Bool, (∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) *
        (if x i = b then h x else 0) := by
  have h1 : ∀ x : ι → Bool,
      bernoulliWeight p x * h (update x i b) =
        (if x i then p else 1 - p) *
          ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h (update x i b)) := by
    intro x
    rw [bernoulliWeight_split p i x, mul_assoc]
  simp_rw [h1]
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ι → Bool)))
    (p := fun x ↦ x i = b) (f := fun x ↦
      (if x i then p else 1 - p) *
        ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h (update x i b)))).symm
  rw [hpart]
  have hflip : ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ ¬ x i = b),
      (if x i then p else 1 - p) *
        ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h (update x i b)) =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i = b),
        (if !b then p else 1 - p) *
          ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h x) := by
    refine Finset.sum_nbij (fun x ↦ update x i b) ?_ ?_ ?_ ?_
    · intro x _
      simp
    · intro x hx y hy hxy
      have hx' : x i = !b := by
        have := (Finset.mem_filter.1 hx).2
        cases hxi : x i <;> cases b <;> simp_all
      have hy' : y i = !b := by
        have := (Finset.mem_filter.1 hy).2
        cases hyi : y i <;> cases b <;> simp_all
      funext j
      by_cases hji : j = i
      · subst hji; rw [hx', hy']
      · have hval := congrFun hxy j
        dsimp only at hval
        rwa [update_of_ne hji, update_of_ne hji] at hval
    · intro y hy
      refine ⟨update y i (!b), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have hy' : y i = b := (Finset.mem_filter.1 hy).2
      funext j
      by_cases hji : j = i
      · subst hji; simp [hy']
      · simp [update_of_ne hji]
    · intro x hx
      have hx' : x i = !b := by
        have := (Finset.mem_filter.1 hx).2
        cases hxi : x i <;> cases b <;> simp_all
      rw [hx', prod_erase_update]
  have hsame : ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i = b),
      (if x i then p else 1 - p) *
        ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h (update x i b)) =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i = b),
        (if b then p else 1 - p) *
          ((∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p)) * h x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxb : x i = b := (Finset.mem_filter.1 hx).2
    rw [hxb, show update x i b = x from by rw [← hxb, update_eq_self]]
  rw [hsame, hflip, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxb : x i = b
  · cases b <;> simp [hxb] <;> ring
  · simp [hxb]

/-- Conditioning a `p`-biased expectation on coordinate `i`. -/
theorem bernoulliAverage_split_coord (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ) :
    bernoulliAverage p g =
      bernoulliAverage p (fun x ↦
        (1 - p) * g (update x i false) + p * g (update x i true)) := by
  rw [bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const_mul]
  unfold bernoulliAverage
  rw [sum_restWeight_update p i g false, sum_restWeight_update p i g true,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bernoulliWeight_split p i x]
  cases hx : x i <;> simp <;> ring

/-- `p`-biased expectation of a function depending only on coordinates other than `i` times a
function of coordinate `i`. -/
theorem bernoulliAverage_coord_mul (p : ℝ) (i : ι) (a b : ℝ) (h : (ι → Bool) → ℝ)
    (hh : ∀ x, h (update x i false) = h x ∧ h (update x i true) = h x) :
    bernoulliAverage p (fun x ↦ (if x i then a else b) * h x) =
      ((1 - p) * b + p * a) * bernoulliAverage p h := by
  rw [bernoulliAverage_split_coord p i]
  have heq : (fun x : ι → Bool ↦
      (1 - p) * ((if update x i false i then a else b) * h (update x i false)) +
      p * ((if update x i true i then a else b) * h (update x i true))) =
      fun x ↦ ((1 - p) * b + p * a) * h x := by
    funext x
    simp only [update_self, Bool.false_eq_true, ite_false, ite_true, (hh x).1, (hh x).2]
    ring
  rw [heq, bernoulliAverage_const_mul]

omit [Fintype ι] in
/-- Flipping coordinate `i` in `biasedChi p S`. -/
theorem biasedChi_update_notMem (p : ℝ) {i : ι} {S : Finset ι} (hi : i ∉ S)
    (x : ι → Bool) (b : Bool) :
    biasedChi p S (update x i b) = biasedChi p S x := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  simp [biasedChiSingle, update_of_ne hji]

omit [Fintype ι] in
/-- Conditioning out coordinate `i` kills every character `χ_S` with `i ∈ S`. -/
theorem biasedChi_avg_coord (p : ℝ) (i : ι) (S : Finset ι) (x : ι → Bool) :
    (1 - p) * biasedChi p S (update x i false) + p * biasedChi p S (update x i true) =
      if i ∈ S then 0 else biasedChi p S x := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hsplit : ∀ b : Bool, biasedChi p S (update x i b) =
        biasedChiSingle p i (update x i b) * biasedChi p (S.erase i) x := by
      intro b
      unfold biasedChi
      rw [← Finset.mul_prod_erase S _ hi]
      congr 1
      exact biasedChi_update_notMem p (Finset.notMem_erase i S) x b
    rw [hsplit false, hsplit true]
    have hfac : (1 - p) * (biasedChiSingle p i (update x i false) * biasedChi p (S.erase i) x) +
        p * (biasedChiSingle p i (update x i true) * biasedChi p (S.erase i) x) =
        ((1 - p) * biasedChiSingle p i (update x i false) +
          p * biasedChiSingle p i (update x i true)) * biasedChi p (S.erase i) x := by ring
    rw [hfac]
    have hzero : (1 - p) * biasedChiSingle p i (update x i false) +
        p * biasedChiSingle p i (update x i true) = 0 := by
      simpa only [biasedChiSingle, update_self] using biasedChiSingle_expect_zero p
    rw [hzero, zero_mul]
  · rw [ite_eq_right hi, biasedChi_update_notMem p hi x false, biasedChi_update_notMem p hi x true]
    ring

/-- **Proposition 4.2 (1)** (`proposition:influence:alternative_definitions_of_inf`,
`s.influence.tex:29-34`): `Inf^{(p)}_i[f] = ∑_{S ∋ i} f̂(S)²`. -/
theorem biasedInfluence_eq_sum_fourierCoeff_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
        biasedFourierCoeff p f S ^ 2 := by
  set g : (ι → Bool) → ℝ := fun x ↦
    f x - ((1 - p) * f (update x i false) + p * f (update x i true))
  have hg_norm : biasedInfluence p f i = biasedNormSq p g := by
    simp [biasedInfluence, biasedNormSq, biasedInner, g, sq]
  rw [hg_norm, biasedNormSq_eq_sum_sq hp0 hp1 g, Finset.sum_filter]
  have havg : ∀ x : ι → Bool,
      (1 - p) * f (update x i false) + p * f (update x i true) =
        ∑ S : Finset ι, (if i ∈ S then 0 else biasedFourierCoeff p f S) * biasedChi p S x := by
    intro x
    conv_lhs =>
      rw [← sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f (update x i false),
        ← sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f (update x i true)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hfac : (1 - p) * (biasedFourierCoeff p f S * biasedChi p S (update x i false)) +
        p * (biasedFourierCoeff p f S * biasedChi p S (update x i true)) =
        biasedFourierCoeff p f S *
          ((1 - p) * biasedChi p S (update x i false) +
            p * biasedChi p S (update x i true)) := by ring
    rw [hfac, biasedChi_avg_coord]
    split_ifs <;> ring
  have hg_exp : g = fun x ↦
      ∑ S : Finset ι, (if i ∈ S then biasedFourierCoeff p f S else 0) * biasedChi p S x := by
    funext x
    dsimp [g]
    rw [havg x]
    conv_lhs => rw [← sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f x]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> ring
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hg_exp, biasedFourierCoeff_sum_mul_biasedChi hp0 hp1]
  split_ifs <;> simp

/-- **Proposition 4.2 (2)** (`proposition:influence:alternative_definitions_of_inf`,
`s.influence.tex:29-34`): `Inf^{(p)}_i[f] = p (1 - p) · E_p[(f(x) - f(x ⊕ i))²]`. -/
theorem biasedInfluence_eq_mul_expect_sq_flip (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i =
      p * (1 - p) * bernoulliAverage p (fun x ↦ (f x - f (update x i (!x i))) ^ 2) := by
  unfold biasedInfluence
  rw [bernoulliAverage_split_coord p i]
  have h1 : ∀ x : ι → Bool,
      (1 - p) * (f (update x i false) -
          ((1 - p) * f (update (update x i false) i false) +
            p * f (update (update x i false) i true))) ^ 2 +
      p * (f (update x i true) -
          ((1 - p) * f (update (update x i true) i false) +
            p * f (update (update x i true) i true))) ^ 2 =
      p * (1 - p) * (f (update x i true) - f (update x i false)) ^ 2 := by
    intro x
    simp only [update_idem]
    ring
  simp_rw [h1, bernoulliAverage_const_mul]
  congr 1
  congr 1
  funext x
  cases hx : x i
  · have h0 : update x i false = x := by rw [← hx, update_eq_self]
    simp only [Bool.not_false, h0]
    ring
  · have h1 : update x i true = x := by rw [← hx, update_eq_self]
    simp only [Bool.not_true, h1]

/-- **Proposition 4.2 (3)** (`proposition:influence:alternative_definitions_of_inf`,
`s.influence.tex:29-34`): for a Boolean function `f`,
`Inf^{(p)}_i[f] = p (1 - p) · Pr_p[f(x) ≠ f(x ⊕ i)]`. -/
theorem biasedInfluence_bool_eq_mul_prob_flip (p : ℝ) (f : (ι → Bool) → Bool) (i : ι) :
    biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i =
      p * (1 - p) *
        bernoulliAverage p (fun x ↦ if f x ≠ f (update x i (!x i)) then (1 : ℝ) else 0) := by
  rw [biasedInfluence_eq_mul_expect_sq_flip]
  congr 1
  congr 1
  funext x
  cases f x <;> cases f (update x i (!x i)) <;> simp [bitVal]

/-- **Corollary 4.3** (`corollary:influence:total_influence_formula`,
`s.influence.tex:59-64`): `I^{(p)}[f] = ∑_S |S| · f̂(S)²`. -/
theorem biasedTotalInfluence_eq_sum_card_mul_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    biasedTotalInfluence p f =
      ∑ S : Finset ι, (S.card : ℝ) * biasedFourierCoeff p f S ^ 2 := by
  unfold biasedTotalInfluence
  simp_rw [biasedInfluence_eq_sum_fourierCoeff_sq hp0 hp1, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Coordinate influence is nonnegative for `p ∈ [0, 1]`. -/
theorem biasedInfluence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) (i : ι) : 0 ≤ biasedInfluence p f i := by
  unfold biasedInfluence bernoulliAverage
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ by cases x j <;> simp <;> linarith) (sq_nonneg _)

/-- Coordinate influence of a Boolean function is at most `p * (1 - p) ≤ 1/4 ≤ 1`. -/
theorem biasedInfluence_bool_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → Bool) (i : ι) :
    biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i ≤ p * (1 - p) := by
  rw [biasedInfluence_bool_eq_mul_prob_flip]
  have hle : bernoulliAverage p
      (fun x ↦ if f x ≠ f (update x i (!x i)) then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ bernoulliAverage p (fun _ ↦ (1 : ℝ)) :=
          bernoulliAverage_mono hp0 hp1 (fun x ↦ by split_ifs <;> norm_num)
      _ = 1 := bernoulliAverage_const p 1
  nlinarith [mul_nonneg hp0 (sub_nonneg.2 hp1)]

/-- Coordinate influence of a Boolean function is at most `1`. -/
theorem biasedInfluence_bool_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → Bool) (i : ι) :
    biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i ≤ 1 := by
  have h := biasedInfluence_bool_le_mul hp0 hp1 f i
  nlinarith

/-! ### Example 1.18: Influence collapse under a minor map (`s.introduction.tex:233-242`) -/

/-- The 4-ary Boolean function of Example 1.18 (`example:minors_destroy_significance`). -/
def exampleInfluenceCollapseFn (x : Fin 4 → Bool) : Bool :=
  if x 1 = x 2 ∧ x 2 = x 3 then false else x 0

/-- The minor map identifying coordinates `1, 2, 3` in Example 1.18. -/
def exampleInfluenceCollapseMap : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1

/-- **Example 1.18** (`example:minors_destroy_significance`, `s.introduction.tex:233-242`):
in `exampleInfluenceCollapseFn`, coordinate `0` has `1/2`-biased influence `3/16` (the
`{0, 1}`-valued convention of Definition 1.17 and Proposition 4.2, differing from `3/4` under the
`{-1, 1}`-valued convention by the factor `p(1 - p) = 1/4`), while after identifying coordinates
`1, 2, 3`, coordinate `0` has influence `0`. -/
theorem example_influence_collapse :
    biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (exampleInfluenceCollapseFn x)) 0 = 3 / 16 ∧
    biasedInfluence (1 / 2)
      (fun x ↦ bitVal ℝ
        (minor exampleInfluenceCollapseFn exampleInfluenceCollapseMap x)) 0 = 0 := by
  constructor
  · rw [biasedInfluence_bool_eq_mul_prob_flip, bernoulliAverage_one_half]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hsum : (∑ x : Fin 4 → Bool,
        if exampleInfluenceCollapseFn x ≠ exampleInfluenceCollapseFn (update x 0 (!x 0))
        then (1 : ℝ) else 0) = 12 := by
      have hcard : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
          exampleInfluenceCollapseFn x ≠ exampleInfluenceCollapseFn (update x 0 (!x 0)))).card =
          12 := by decide
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      norm_num
    rw [hsum]
    norm_num
  · rw [biasedInfluence_bool_eq_mul_prob_flip]
    have h0 : ∀ x : Fin 2 → Bool,
        minor exampleInfluenceCollapseFn exampleInfluenceCollapseMap x = false := by
      intro x
      simp [minor, exampleInfluenceCollapseFn, exampleInfluenceCollapseMap]
    simp [h0, bernoulliAverage]

/-! ### Proposition 4.12: Fourier decomposition of `T_{δ, p}` (`s.influence.tex:340-345`) -/

/-- Product expectation under the `(p, δ)`-noisy distribution factorizes over coordinates. -/
theorem sum_biasedNoiseWeight_prod (δ p : ℝ) (x : ι → Bool) (g : ι → Bool → ℝ) :
    ∑ y : ι → Bool, biasedNoiseWeight δ p x y * ∏ i : ι, g i (y i) =
      ∏ i : ι, ((((if false = x i then δ else 0) + (1 - δ) * (1 - p)) * g i false) +
        (((if true = x i then δ else 0) + (1 - δ) * p) * g i true)) := by
  have hterm : ∀ y : ι → Bool,
      biasedNoiseWeight δ p x y * ∏ i : ι, g i (y i) =
        ∏ i : ι, (((if y i = x i then δ else 0) + (1 - δ) * (if y i then p else 1 - p)) *
          g i (y i)) := by
    intro y
    unfold biasedNoiseWeight
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b ↦
    ((if b = x i then δ else 0) + (1 - δ) * (if b then p else 1 - p)) * g i b)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  simp

/-- Characters are eigenfunctions of the `p`-biased noise operator `T_{δ, p}`:
`T_{δ, p}[χ_S] = δ^{|S|} · χ_S`. -/
theorem biasedNoiseOp_biasedChi (δ p : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedNoiseOp δ p (biasedChi p S) x = δ ^ S.card * biasedChi p S x := by
  classical
  unfold biasedNoiseOp
  have hfun : ∀ y : ι → Bool, biasedChi p S y =
      ∏ i : ι, (if i ∈ S then (bitVal ℝ (y i) - p) / Real.sqrt (p * (1 - p)) else 1) := by
    intro y
    exact biasedChi_eq_prod_univ p S y
  simp_rw [hfun]
  rw [sum_biasedNoiseWeight_prod
    (g := fun i b ↦ if i ∈ S then (bitVal ℝ b - p) / Real.sqrt (p * (1 - p)) else 1)]
  have hpow : δ ^ S.card = ∏ i : ι, if i ∈ S then δ else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ite_true]
    cases hx : x i <;> simp [bitVal] <;> ring
  · simp only [hi, ite_false, mul_one]
    cases hx : x i <;> simp <;> ring

/-- Linearity of `T_{δ, p}` over finite sums. -/
theorem biasedNoiseOp_sum {α : Type*} (s : Finset α) (δ p : ℝ)
    (c : α → ℝ) (f : α → (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp δ p (fun y ↦ ∑ a ∈ s, c a * f a y) x =
      ∑ a ∈ s, c a * biasedNoiseOp δ p (f a) x := by
  simp only [biasedNoiseOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Proposition 4.12** (`proposition:noise:coefficients_of_noise_operator`,
`s.influence.tex:340-345`): `T_{δ, p}[f] = ∑_S δ^{|S|} f̂(S) χ_S`. -/
theorem biasedNoiseOp_eq_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp δ p f x =
      ∑ S : Finset ι, δ ^ S.card * biasedFourierCoeff p f S * biasedChi p S x := by
  conv_lhs =>
    rw [show f = fun y ↦ ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S y from
      funext fun y ↦ (sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f y).symm]
  rw [biasedNoiseOp_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [biasedNoiseOp_biasedChi]
  ring

/-- Fourier coefficients of `T_{δ, p}[f]`. -/
theorem biasedFourierCoeff_biasedNoiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp δ p f) S = δ ^ S.card * biasedFourierCoeff p f S := by
  rw [show biasedNoiseOp δ p f =
      fun x ↦ ∑ T : Finset ι, (δ ^ T.card * biasedFourierCoeff p f T) * biasedChi p T x from
    funext fun x ↦ biasedNoiseOp_eq_sum hp0 hp1 δ f x]
  exact biasedFourierCoeff_sum_mul_biasedChi hp0 hp1 _ S

/-! ### Exact bridges at `p = 1/2` to `Cslib.BitString` -/

omit [DecidableEq ι] in
/-- At `p = 1/2`, `biasedNoiseWeight δ (1/2) x y` equals `bernoulliWeight ((1 - δ) / 2) (x + y)`. -/
theorem biasedNoiseWeight_one_half (δ : ℝ) (x y : ι → Bool) :
    biasedNoiseWeight δ (1 / 2) x y = bernoulliWeight ((1 - δ) / 2) (x + y) := by
  unfold biasedNoiseWeight bernoulliWeight
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Bool.add_eq_xor]
  rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
    simp [hx, hy] <;> ring

/-- At `p = 1/2`, `biasedNoiseSensitivity δ (1/2) f` coincides with
`Cslib.BitString.noiseSensitivity ((1 - δ) / 2) f`. -/
theorem biasedNoiseSensitivity_one_half (δ : ℝ) (f : (ι → Bool) → Bool) :
    biasedNoiseSensitivity δ (1 / 2) f = noiseSensitivity ((1 - δ) / 2) f := by
  unfold biasedNoiseSensitivity noiseSensitivity
  rw [bernoulliAverage_one_half]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  unfold bernoulliAverage
  refine Equiv.sum_comp (Equiv.addLeft x)
    (fun y ↦ biasedNoiseWeight δ (1 / 2) x y * (if f x ≠ f y then (1 : ℝ) else 0)) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [biasedNoiseWeight_one_half]
  have hadd : x + (x + P) = P := by
    funext i; change x i + (x i + P i) = P i; cases x i <;> cases P i <;> rfl
  by_cases hfx : f x = f (x + P) <;> simp [hadd, hfx]

/-- At `p = 1/2`, `biasedInfluence (1/2) (bitVal ∘ f) i` equals
`(1/4) * Cslib.BitString.influence i (signVal ∘ f)`. -/
theorem biasedInfluence_one_half_eq (f : (ι → Bool) → Bool) (i : ι) :
    biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i =
      (1 / 4 : ℝ) * Cslib.BitString.influence i (fun x ↦ signVal (f x)) := by
  rw [biasedInfluence_bool_eq_mul_prob_flip, bernoulliAverage_one_half, influence_signVal]
  have h4 : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [h4]
  congr 1
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  by_cases h : f x = f (update x i (!x i))
  · simp [h]
  · have h' : f (update x i (!x i)) ≠ f x := Ne.symm h
    simp [h, h']

/-- Equivalence between paper PTFs `IsPTFDeg k f` (`s.introduction.tex:246-255`) and
`Cslib.BitString.IsPTF k f`. -/
theorem isPTFDeg_iff_cslib_isPTF {k n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsPTFDeg k f ↔ Cslib.BitString.IsPTF k f := by
  rw [isPTFDeg_iff]
  constructor
  · rintro ⟨Q, hdeg, rfl⟩
    rw [polyDegreeLE_iff] at hdeg
    let negVals : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun x ↦ polyEval Q x < 0)
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → Bool, polyEval Q x < 0 → polyEval Q x + ε < 0 := by
      by_cases hne : negVals.Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image negVals (polyEval Q) hne
        have hx0_lt : polyEval Q x₀ < 0 := (Finset.mem_filter.1 hx₀).2
        refine ⟨-polyEval Q x₀ / 2, by linarith, fun x hx ↦ ?_⟩
        have hle := hmax x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
        exact (hne ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩).elim
    obtain ⟨ε, hε_pos, hε_neg⟩ := hε
    let p : (Fin n → Bool) → ℝ := fun x ↦ -(polyEval Q x + ε)
    refine isPTF_iff.2 ⟨p, fun S hS ↦ ?_, fun x ↦ ?_⟩
    · -- Expand `p` directly in the `chi ℝ U` basis; every term has `U.card ≤ k < S.card`.
      have hmon_exp : ∀ (T : Finset (Fin n)) (x : Fin n → Bool),
          ∏ i ∈ T, bitVal ℝ (x i) =
            ∑ U ∈ T.powerset, ((1 / 2 : ℝ) ^ T.card * (-1 : ℝ) ^ U.card) * chi ℝ U x := by
        intro T x
        have hbit : ∀ i : Fin n, bitVal ℝ (x i) = (1 / 2 : ℝ) * ((-1 : ℝ) * signVal (x i) + 1) := by
          intro i; cases x i <;> simp [bitVal, signVal]; ring
        simp_rw [hbit, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [chi_eq_prod_signVal]
        simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      have hp_eq : p = fun x ↦
          (-(ε) * chi ℝ ∅ x) +
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ k),
              ∑ U ∈ T.powerset,
                (-Q T * ((1 / 2 : ℝ) ^ T.card * (-1 : ℝ) ^ U.card)) * chi ℝ U x := by
        funext x
        dsimp only [p]
        rw [polyEval_eq_sum]
        have hfilt : ∑ T : Finset (Fin n), Q T * ∏ i ∈ T, bitVal ℝ (x i) =
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ k),
              Q T * ∏ i ∈ T, bitVal ℝ (x i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hT : T.card ≤ k
          · simp [hT]
          · simp [hT, hdeg T (not_le.1 hT)]
        rw [hfilt]
        simp_rw [hmon_exp, Finset.mul_sum]
        simp only [chi_empty, mul_one, neg_add, Finset.sum_neg_distrib, neg_mul, mul_assoc]
        ring
      rw [hp_eq]
      have hfc_sum : ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → (Fin n → Bool) → ℝ),
          fourierCoeff (fun x ↦ ∑ a ∈ s, F a x) S = ∑ a ∈ s, fourierCoeff (F a) S := by
        intro s F
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp [fourierCoeff]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [fourierCoeff_add, ih]
      have hne_empty : (∅ : Finset (Fin n)) ≠ S := by intro h; subst h; simp at hS
      rw [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi,
        ite_eq_right hne_empty, mul_zero, zero_add]
      rw [hfc_sum]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [hfc_sum]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      rw [fourierCoeff_const_mul, fourierCoeff_chi]
      have hne : U ≠ S := by
        intro h; subst h
        have hUT : U ⊆ T := Finset.mem_powerset.1 hU
        have hTle : T.card ≤ k := (Finset.mem_filter.1 hT).2
        have := Finset.card_le_card hUT
        omega
      rw [ite_eq_right hne, mul_zero]
    · dsimp only [p]
      rw [polyThreshold_apply]
      by_cases h0 : 0 ≤ polyEval Q x
      · simp only [h0, decide_true, signVal_true]
        linarith
      · simp only [h0, decide_false, signVal_false]
        have hlt := hε_neg x (not_le.1 h0)
        linarith
  · intro hf
    obtain ⟨p, hpdeg, hpos⟩ := isPTF_iff.1 hf
    -- Expand `-p` as a multilinear polynomial in `{0, 1}` variables.
    let Q : MultilinearPoly n := fun T ↦
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ T ⊆ S),
        (-fourierCoeff p S) * (-2 : ℝ) ^ T.card
    refine ⟨Q, polyDegreeLE_iff.2 fun T hT ↦ ?_, ?_⟩
    · refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hTS : T ⊆ S := (Finset.mem_filter.1 hS).2
      have hkS : k < S.card := lt_of_lt_of_le hT (Finset.card_le_card hTS)
      rw [hpdeg S hkS, neg_zero, zero_mul]
    · have heval : ∀ x : Fin n → Bool, polyEval Q x = -p x := by
        intro x
        have hchi : ∀ S : Finset (Fin n),
            chi ℝ S x = ∑ T ∈ S.powerset, (-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i) := by
          intro S
          rw [chi_eq_prod_signVal]
          have h1 : ∀ i : Fin n,
              signVal (x i) = (-2 : ℝ) * bitVal ℝ (x i) + 1 := fun i ↦ by
            cases x i <;> simp [signVal, bitVal]; ring
          simp_rw [h1]
          rw [Finset.prod_add]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
        calc polyEval Q x
            = ∑ T : Finset (Fin n),
                (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ T ⊆ S),
                  (-fourierCoeff p S) * (-2 : ℝ) ^ T.card) *
                ∏ i ∈ T, bitVal ℝ (x i) := polyEval_eq_sum Q x
          _ = ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
                if T ⊆ S then (-fourierCoeff p S) *
                  ((-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i)) else 0 := by
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                rw [Finset.sum_filter, Finset.sum_mul]
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                split_ifs <;> ring
          _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
                if T ⊆ S then (-fourierCoeff p S) *
                  ((-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i)) else 0 := Finset.sum_comm
          _ = ∑ S : Finset (Fin n), (-fourierCoeff p S) * chi ℝ S x := by
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [hchi S, Finset.mul_sum, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun T _ ↦ rfl
                ext T; simp
          _ = -(∑ S : Finset (Fin n), fourierCoeff p S * chi ℝ S x) := by
                simp only [neg_mul, Finset.sum_neg_distrib]
          _ = -p x := by rw [sum_fourierCoeff_mul_chi]
      funext x
      rw [polyThreshold_apply, heval]
      have hx := hpos x
      cases hfx : f x
      · rw [hfx, signVal_false, one_mul] at hx
        simp [show ¬ (0 ≤ -p x) by linarith]
      · rw [hfx, signVal_true, neg_one_mul] at hx
        simp [show 0 ≤ -p x by linarith]

end Papers.arxiv_2509_26248
