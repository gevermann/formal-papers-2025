module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16656.BallsBinsBasic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Poissonization Trick and Tail Bounds for Balls and Bins (`v2`)

This module formalizes the Poissonization argument for the balls-and-bins lower bound
(`lem:ballsunified` in `v2` of `arXiv:2511.16656`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2511_16656.pi_poissonMeasure_sum_eq` and
  `Papers.arxiv_2511_16656.map_sum_pi_poissonMeasure`: the sum of independent Poisson
  variables `Po(lam i)` has total law `Po(∑ i, lam i)`.
* `Papers.arxiv_2511_16656.normalizedStdSimplex`: simplex obtained by normalizing a positive
  family of Poisson rates.
* `Papers.arxiv_2511_16656.fact_poisson_multinomial`: conditional on `∑ i, P_i = d`,
  independent `P_i ~ Po(lam i)` are distributed as `Mult(d; lam_1/Λ, ..., lam_q/Λ)`.
* `Papers.arxiv_2511_16656.ballsBinsMax_prob_ge_mono`: tail monotonicity
  `ℙ(M_{q, n} ≥ t) ≤ ℙ(M_{q, d} ≥ t)` for `n ≤ d`.
* `Papers.arxiv_2511_16656.poisson_coupling_le_prob_maxBinLoad_ge`: Poissonization coupling
  lower bound comparing `ℙ(N ≤ d, Z ≥ t)` to `ℙ(M_{q, d} ≥ t)` for rate `d / (2q)`.
* `Papers.arxiv_2511_16656.poisson_tail_ge_div_pow` and
  `Papers.arxiv_2511_16656.pi_poisson_sup_ge_prob`: single-bin Poisson tail lower bound and
  product-space maximum lower bound.
* `Papers.arxiv_2511_16656.poisson_half_gt_le_two_div`: Chebyshev bound
  `ℙ(Po(d / 2) > d) ≤ 2 / d` for `1 ≤ d`.
-/

namespace Papers.arxiv_2511_16656

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Nat ENNReal

/-! ### Poissonization: conditional law of independent Poissons is multinomial -/

/-- Normalizing a family of nonnegative rates `lam : Fin q → ℝ≥0` with positive total sum
produces a point in `StdSimplex ℝ≥0 (Fin q)`. -/
noncomputable def normalizedStdSimplex {q : ℕ} (lam : Fin q → ℝ≥0)
    (hlam : 0 < ∑ i : Fin q, lam i) : Convexity.StdSimplex NNReal (Fin q) where
  weights := Finsupp.onFinset Finset.univ (fun i : Fin q ↦ lam i / ∑ j : Fin q, lam j)
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg := zero_le
  total := by
    have hne : ∑ j : Fin q, lam j ≠ 0 := hlam.ne'
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [Finsupp.onFinset_apply, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hne]

/-- Every coordinate of `normalizedStdSimplex lam hlam` equals `lam i / ∑ j, lam j`. -/
@[simp]
theorem normalizedStdSimplex_weights {q : ℕ} (lam : Fin q → ℝ≥0)
    (hlam : 0 < ∑ i : Fin q, lam i) (i : Fin q) :
    (normalizedStdSimplex lam hlam).weights i = lam i / ∑ j : Fin q, lam j := (rfl)

private lemma pi_poissonMeasure_singleton_eq {q : ℕ} (lam : Fin q → ℝ≥0) (ω : Fin q → ℕ) :
    Measure.pi (fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i)) {ω} =
      ENNReal.ofReal
        (Real.exp (-((∑ i : Fin q, lam i : ℝ≥0) : ℝ)) *
          (∏ i : Fin q, (lam i : ℝ) ^ ω i) / (∏ i : Fin q, ((ω i)! : ℝ))) := by
  rw [Measure.pi_singleton]
  simp_rw [ProbabilityTheory.poissonMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
  congr 1
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib, NNReal.coe_sum]

private lemma pi_poissonMeasure_singleton_antidiag {q d : ℕ} (lam : Fin q → ℝ≥0)
    {ω : Fin q → ℕ} (hω : ∑ i : Fin q, ω i = d) :
    Measure.pi (fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i)) {ω} =
      ENNReal.ofReal
        ((Real.exp (-((∑ i : Fin q, lam i : ℝ≥0) : ℝ)) / (d ! : ℝ)) *
          ((Nat.multinomial Finset.univ ω : ℝ) * ∏ i : Fin q, (lam i : ℝ) ^ ω i)) := by
  rw [pi_poissonMeasure_singleton_eq]
  congr 1
  have hspec : (∏ i : Fin q, ((ω i)! : ℝ)) * (Nat.multinomial Finset.univ ω : ℝ) =
      (d ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ ω).trans (by rw [hω])
  have hprod_pos : (0 : ℝ) < ∏ i : Fin q, ((ω i)! : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d ! : ℝ) := by positivity
  field_simp [hprod_pos.ne', hd_pos.ne']
  rw [mul_assoc, hspec]

/-- The sum of independent Poisson distributions `Po(lam i)` assigns the `Po(∑ i, lam i)`
mass to each level set `{ω | ∑ i, ω i = d}`. -/
theorem pi_poissonMeasure_sum_eq {q : ℕ} (lam : Fin q → ℝ≥0) (d : ℕ) :
    Measure.pi (fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i))
        {ω : Fin q → ℕ | ∑ i, ω i = d} =
      ProbabilityTheory.poissonMeasure (∑ i : Fin q, lam i) {d} := by
  set μ := Measure.pi (fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i))
  set Λ : ℝ≥0 := ∑ i : Fin q, lam i
  have hset : {ω : Fin q → ℕ | ∑ i, ω i = d} =
      ⋃ ω ∈ Finset.piAntidiag Finset.univ d, ({ω} : Set (Fin q → ℕ)) := by
    ext ω
    simp [Finset.mem_piAntidiag]
  rw [hset, measure_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ measurableSet_singleton _)]
  have hterm : ∀ ω ∈ Finset.piAntidiag Finset.univ d, μ {ω} =
      ENNReal.ofReal
        ((Real.exp (-(Λ : ℝ)) / (d ! : ℝ)) *
          ((Nat.multinomial Finset.univ ω : ℝ) * ∏ i : Fin q, (lam i : ℝ) ^ ω i)) :=
    fun ω hω ↦ pi_poissonMeasure_singleton_antidiag lam (Finset.mem_piAntidiag.mp hω).1
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← Finset.mul_sum,
    ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin q ↦ (lam i : ℝ)) d,
    ProbabilityTheory.poissonMeasure_singleton, NNReal.coe_sum]
  congr 1
  rw [div_mul_eq_mul_div]

/-- The pushforward of the product measure `∏ i, Po(lam i)` along the sum map `ω ↦ ∑ i, ω i`
is `Po(∑ i, lam i)`. -/
theorem map_sum_pi_poissonMeasure {q : ℕ} (lam : Fin q → ℝ≥0) :
    (Measure.pi fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i)).map
        (fun ω : Fin q → ℕ ↦ ∑ i, ω i) =
      ProbabilityTheory.poissonMeasure (∑ i : Fin q, lam i) := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton d)]
  exact pi_poissonMeasure_sum_eq lam d

/-- The sum `ω ↦ ∑ i, ω i` has law `Po(∑ i, lam i)` under the product measure
`Measure.pi fun i ↦ Po(lam i)`. -/
theorem hasLaw_sum_pi_poissonMeasure {q : ℕ} (lam : Fin q → ℝ≥0) :
    ProbabilityTheory.HasLaw (fun ω : Fin q → ℕ ↦ ∑ i, ω i)
      (ProbabilityTheory.poissonMeasure (∑ i : Fin q, lam i))
      (Measure.pi fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i)) where
  aemeasurable := Measurable.aemeasurable (by fun_prop)
  map_eq := map_sum_pi_poissonMeasure lam

-- Source correspondence: `fact` (`main.tex:654-656`, Steel 1953)
/-- Poissonization identity (`main.tex:654-656`): for independent Poisson random variables
with rates `lam : Fin q → ℝ≥0` of positive total sum `Λ = ∑ i, lam i > 0`, conditioning on
`∑ i, ω i = d` yields the multinomial distribution `Mult(d; p)` with `p.weights i = lam i / Λ`. -/
theorem fact_poisson_multinomial {q d : ℕ} (lam : Fin q → ℝ≥0)
    (hlam : 0 < ∑ i : Fin q, lam i) (p : Convexity.StdSimplex NNReal (Fin q))
    (hp : ∀ i : Fin q, p.weights i = lam i / ∑ j : Fin q, lam j) :
    ProbabilityTheory.cond
        (Measure.pi fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i))
        {ω : Fin q → ℕ | ∑ i, ω i = d} =
      TauCeti.Probability.multinomialMeasure d p := by
  set μ := Measure.pi (fun i : Fin q ↦ ProbabilityTheory.poissonMeasure (lam i))
  set Λ : ℝ≥0 := ∑ i : Fin q, lam i
  set s : Set (Fin q → ℕ) := {ω : Fin q → ℕ | ∑ i, ω i = d}
  have hΛ_ne : Λ ≠ 0 := hlam.ne'
  have hΛ_real_ne : (Λ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hΛ_ne
  have hμs : μ s = ProbabilityTheory.poissonMeasure Λ {d} := pi_poissonMeasure_sum_eq lam d
  have hpo_ne0 : ProbabilityTheory.poissonMeasure Λ {d} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff Λ d).mpr (Or.inl hΛ_ne)
  have hpo_netop : ProbabilityTheory.poissonMeasure Λ {d} ≠ ∞ := measure_ne_top _ _
  apply Measure.ext_of_singleton
  intro k
  rw [ProbabilityTheory.cond_apply' (measurableSet_singleton k) μ, hμs]
  by_cases hk : ∑ i : Fin q, k i = d
  · have hinter : s ∩ {k} = {k} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hk)
    rw [hinter, pi_poissonMeasure_singleton_antidiag lam hk]
    have hlam_eq : ∀ i : Fin q, (lam i : ℝ) = (Λ : ℝ) * (p.weights i : ℝ) := fun i ↦ by
      have hi : (p.weights i : ℝ) = (lam i : ℝ) / (Λ : ℝ) := by
        exact_mod_cast hp i
      rw [hi]
      field_simp [hΛ_real_ne]
    have hprod_lam : ∏ i : Fin q, (lam i : ℝ) ^ k i =
        (Λ : ℝ) ^ d * ∏ i : Fin q, (p.weights i : ℝ) ^ k i := by
      simp_rw [hlam_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
    have hfactor :
        (Real.exp (-(Λ : ℝ)) / (d ! : ℝ)) *
            ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin q, (lam i : ℝ) ^ k i) =
          (Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ d / (d ! : ℝ)) *
            TauCeti.Probability.multinomialWeightReal p.weights k := by
      rw [hprod_lam, TauCeti.Probability.multinomialWeightReal_def]
      ring
    rw [hfactor, ENNReal.ofReal_mul (by positivity),
      ← ProbabilityTheory.poissonMeasure_singleton Λ d,
      ← TauCeti.Probability.multinomialWeight_toReal p.weights k,
      ENNReal.ofReal_toReal (TauCeti.Probability.multinomialWeight_ne_top p.weights k),
      ENNReal.inv_mul_cancel_left hpo_ne0 hpo_netop,
      TauCeti.Probability.multinomialMeasure_singleton, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  · have hinter : s ∩ {k} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hk)
    rw [hinter, measure_empty, mul_zero,
      TauCeti.Probability.multinomialMeasure_singleton, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

/-! ### Multinomial-combinatorial bridge and tail monotonicity (`main.tex:680`) -/

private lemma binLoad_cons {q n : ℕ} (a : Fin q) (f : Fin n → Fin q) (i : Fin q) :
    binLoad (Fin.cons a f) i = binLoad f i + if a = i then 1 else 0 := by
  simp only [binLoad_def, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

private lemma maxBinLoad_le_cons {q n : ℕ} (a : Fin q) (f : Fin n → Fin q) :
    maxBinLoad f ≤ maxBinLoad (Fin.cons a f) := by
  rw [maxBinLoad_def, maxBinLoad_def]
  refine Finset.sup_le fun i _ ↦ ?_
  have h := binLoad_cons a f i
  have hle : binLoad (Fin.cons a f) i ≤ Finset.univ.sup (binLoad (Fin.cons a f)) :=
    Finset.le_sup (Finset.mem_univ i)
  exact (Nat.le_add_right _ _).trans (h ▸ hle)

-- Source correspondence: `lem:ballsunified` proof step (`main.tex:680`)
/-- Tail monotonicity in the number of balls `n`: for `1 ≤ q` and `n ≤ d`,
`ℙ(M_{q, n} ≥ t) ≤ ℙ(M_{q, d} ≥ t)`. -/
theorem ballsBinsMax_prob_ge_mono {q n d t : ℕ} (hq : 1 ≤ q) (hnd : n ≤ d) :
    ((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) / (q : ℝ) ^ n ≤
      ((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) /
        (q : ℝ) ^ d := by
  have hq_pos : (0 : ℝ) < q := by positivity
  let prob : ℕ → ℝ := fun m ↦
    ((Finset.univ.filter fun f : Fin m → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) / (q : ℝ) ^ m
  change prob n ≤ prob d
  have hmono : Monotone prob := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    let S_m := Finset.univ.filter fun f : Fin m → Fin q ↦ t ≤ maxBinLoad f
    let S_succ := Finset.univ.filter fun g : Fin (m + 1) → Fin q ↦ t ≤ maxBinLoad g
    have hcard : q * S_m.card ≤ S_succ.card := by
      have hprod : ((Finset.univ : Finset (Fin q)) ×ˢ S_m).card ≤ S_succ.card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.1 p.2) ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨_, hpm⟩
          have hfm : t ≤ maxBinLoad p.2 := (Finset.mem_filter.mp hpm).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfm.trans (maxBinLoad_le_cons p.1 p.2)⟩
        · intro p₁ _ p₂ _ heq
          have h0 : p₁.1 = p₂.1 := by
            simpa [Fin.cons_zero] using congr_fun heq 0
          have htail : p₁.2 = p₂.2 := funext fun j ↦ by
            simpa [Fin.cons_succ] using congr_fun heq j.succ
          exact Prod.ext h0 htail
      simpa [Finset.card_product, Finset.card_univ, Fintype.card_fin] using hprod
    have hcard_r : (q : ℝ) * (S_m.card : ℝ) ≤ (S_succ.card : ℝ) := by
      exact_mod_cast hcard
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    dsimp [prob]
    calc
      (S_m.card : ℝ) / (q : ℝ) ^ m
        = ((q : ℝ) * (S_m.card : ℝ)) / ((q : ℝ) ^ m * (q : ℝ)) := by
          field_simp [hq_pos.ne', hqm_pos.ne']
      _ ≤ (S_succ.card : ℝ) / ((q : ℝ) ^ m * (q : ℝ)) :=
          div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = (S_succ.card : ℝ) / (q : ℝ) ^ (m + 1) := by rw [pow_succ]
  exact hmono hnd

private lemma card_filter_binLoad_eq {q n : ℕ} (k : Fin q → ℕ) (hk : ∑ i : Fin q, k i = n) :
    (Finset.univ.filter fun f : Fin n → Fin q ↦ binLoad f = k).card =
      Nat.multinomial Finset.univ k := by
  let d : Fin q →₀ ℕ := Finsupp.indicator Finset.univ fun i _ ↦ k i
  have hpoly :
      (∑ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ)) ^ n =
        ∑ f : Fin n → Fin q,
          ∏ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ) ^ binLoad f i := by
    calc
      (∑ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ)) ^ n
        = ∏ _j : Fin n, ∑ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ) := by
          simp [Finset.prod_const]
      _ = ∑ f : Fin n → Fin q, ∏ j : Fin n, (MvPolynomial.X (f j) : MvPolynomial (Fin q) ℕ) :=
          Fintype.prod_sum _
      _ = ∑ f : Fin n → Fin q,
            ∏ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ) ^ binLoad f i := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hcongr :
              ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = i),
                  (MvPolynomial.X (f _j) : MvPolynomial (Fin q) ℕ) =
                ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = i),
                  (MvPolynomial.X i : MvPolynomial (Fin q) ℕ) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
          rw [hcongr, Finset.prod_const, binLoad_def]
  have hpoly_anti :
      (∑ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ)) ^ n =
        ∑ l ∈ Finset.piAntidiag Finset.univ n,
          MvPolynomial.C (Nat.multinomial Finset.univ l) *
            ∏ i : Fin q, (MvPolynomial.X i : MvPolynomial (Fin q) ℕ) ^ l i := by
    simpa [MvPolynomial.C_eq_natCast] using
      Finset.sum_pow_eq_sum_piAntidiag Finset.univ
        (fun i : Fin q ↦ (MvPolynomial.X i : MvPolynomial (Fin q) ℕ)) n
  have hcoeff := congr_arg (fun p : MvPolynomial (Fin q) ℕ ↦ p.coeff d)
    (hpoly.symm.trans hpoly_anti)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_prod_X_pow] at hcoeff
  have hind_eq : ∀ g : Fin q → ℕ,
      (d = Finsupp.indicator Finset.univ fun i _ ↦ g i) ↔ g = k := fun g ↦ by
    constructor
    · intro h
      ext i
      have hi := DFunLike.congr_fun h i
      simpa [d] using hi.symm
    · intro h
      subst h
      rfl
  have hlhs :
      (∑ f : Fin n → Fin q,
          if d = Finsupp.indicator Finset.univ (fun i _ ↦ binLoad f i) then 1 else 0) =
        (Finset.univ.filter fun f : Fin n → Fin q ↦ binLoad f = k).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [hind_eq (binLoad f)]
  have hk_mem : k ∈ Finset.piAntidiag Finset.univ n :=
    Finset.mem_piAntidiag.mpr ⟨hk, fun i _ ↦ Finset.mem_univ i⟩
  have hrhs :
      (∑ l ∈ Finset.piAntidiag Finset.univ n,
          Nat.multinomial Finset.univ l *
            if d = Finsupp.indicator Finset.univ (fun i _ ↦ l i) then 1 else 0) =
        Nat.multinomial Finset.univ k := by
    rw [Finset.sum_eq_single k]
    · simp [d]
    · intro l _ hne
      have hne' : ¬ d = Finsupp.indicator Finset.univ (fun i _ ↦ l i) := by
        rw [hind_eq l]
        exact hne
      simp [hne']
    · intro hnot
      exact (hnot hk_mem).elim
  exact hlhs.symm.trans (hcoeff.trans hrhs)

private lemma prob_maxBinLoad_ge_eq_multinomialMeasure {q n t : ℕ} (hq : 1 ≤ q) :
    ((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) / (q : ℝ) ^ n =
      (TauCeti.Probability.multinomialMeasure n (uniformStdSimplex q hq)).real
        {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω} := by
  let p := uniformStdSimplex q hq
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f),
      binLoad f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin q)) n := fun f _ ↦
    Finset.mem_piAntidiag.mpr ⟨sum_binLoad f, fun i _ ↦ Finset.mem_univ i⟩
  have hcard :
      ((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin q)) n,
          if t ≤ Finset.univ.sup k then (Nat.multinomial Finset.univ k : ℝ) else 0 := by
    have hnat :
        (Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card =
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin q)) n,
            (Finset.univ.filter fun f : Fin n → Fin q ↦
              t ≤ maxBinLoad f ∧ binLoad f = k).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      ext f
      simp
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hksum : ∑ i : Fin q, k i = n := (Finset.mem_piAntidiag.mp hk).1
    by_cases htk : t ≤ Finset.univ.sup k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h htk).elim]
      have hfilt :
          (Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f ∧ binLoad f = k) =
            Finset.univ.filter fun f : Fin n → Fin q ↦ binLoad f = k := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hfk
        rw [maxBinLoad_def, hfk]
        exact htk
      rw [hfilt, card_filter_binLoad_eq k hksum]
    · rw [ite_eq_right_iff.mpr fun h ↦ (htk h).elim]
      have hfilt :
          (Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f ∧ binLoad f = k) = ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro htf hfk
        rw [maxBinLoad_def, hfk] at htf
        exact htk htf
      simp [hfilt]
  have hmeas :
      (TauCeti.Probability.multinomialMeasure n p).real
          {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω} =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin q)) n,
          if t ≤ Finset.univ.sup k then
            TauCeti.Probability.multinomialWeightReal p.weights k
          else 0 := by
    rw [measureReal_def, TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_apply, Pi.one_apply]
    rw [ENNReal.toReal_sum (fun k _ ↦ by
      refine ENNReal.mul_ne_top (TauCeti.Probability.multinomialWeight_ne_top _ _) ?_
      split_ifs <;> simp)]
    refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun k _ ↦ ?_
    by_cases htk : t ≤ Finset.univ.sup k
    · simp [htk, TauCeti.Probability.multinomialWeight_toReal]
    · simp [htk]
  rw [hcard, Finset.sum_div, hmeas]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hksum : ∑ i : Fin q, k i = n := (Finset.mem_piAntidiag.mp hk).1
  by_cases htk : t ≤ Finset.univ.sup k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h htk).elim, ite_eq_left_iff.mpr fun h ↦ (h htk).elim,
      TauCeti.Probability.multinomialWeightReal_def]
    have hprod : ∏ i : Fin q, ((p.weights i : NNReal) : ℝ) ^ k i = ((q : ℝ) ^ n)⁻¹ := by
      simp_rw [p, uniformStdSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast,
        Finset.prod_pow_eq_pow_sum, hksum, inv_pow]
    rw [hprod, div_eq_mul_inv]
  · simp [htk]

/-! ### Poissonization coupling bound (`main.tex:681-683`) -/

-- Source correspondence: `lem:ballsunified` coupling (`main.tex:681-683`)
/-- Poissonization coupling inequality (`main.tex:681-683`): for `1 ≤ q` and `1 ≤ d`,
under independent `Po(d / (2q))` bin loads `ω`,
`ℙ(sup ω ≥ t) - ℙ(Po(d / 2) > d) ≤ ℙ(M_{q, d} ≥ t)`. -/
theorem poisson_coupling_le_prob_maxBinLoad_ge {q d t : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    let μ := Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.poissonMeasure ((d : NNReal) / (2 * q)))
    (μ {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω}).toReal -
        (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2) {n : ℕ | d < n}).toReal ≤
      ((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) /
        (q : ℝ) ^ d := by
  intro μ
  set r : NNReal := (d : NNReal) / (2 * q)
  set lam : Fin q → NNReal := fun _ ↦ r
  have hd_ne : (d : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hsum_lam : ∑ i : Fin q, lam i = (d : NNReal) / 2 := by
    simp only [lam, r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ext
    push_cast
    have hqr : (q : ℝ) ≠ 0 := by positivity
    field_simp [hqr]
  have hsum_pos : 0 < ∑ i : Fin q, lam i := by
    rw [hsum_lam]
    exact div_pos (Nat.cast_pos.mpr hd) two_pos
  have hp_w : ∀ i : Fin q, (uniformStdSimplex q hq).weights i = lam i / ∑ j : Fin q, lam j := by
    intro i
    rw [uniformStdSimplex_weights, hsum_lam]
    dsimp [lam, r]
    ext
    push_cast
    have hqr : (q : ℝ) ≠ 0 := by positivity
    have hdr : (d : ℝ) ≠ 0 := by positivity
    field_simp [hqr, hdr]
  let A : Set (Fin q → ℕ) := {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω}
  let B : Set (Fin q → ℕ) := {ω : Fin q → ℕ | ∑ i, ω i ≤ d}
  have hBc_eq : Bᶜ = (fun ω : Fin q → ℕ ↦ ∑ i, ω i) ⁻¹' {n : ℕ | d < n} := by
    ext ω
    simp [B]
  have hμBc : μ Bᶜ = ProbabilityTheory.poissonMeasure ((d : NNReal) / 2) {n : ℕ | d < n} := by
    rw [hBc_eq, ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
      map_sum_pi_poissonMeasure lam, hsum_lam]
  have hA_sub : A ⊆ (B ∩ A) ∪ Bᶜ := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inl ⟨hB, hω⟩
    · exact Or.inr hB
  have hsub_real : (μ A).toReal - (μ Bᶜ).toReal ≤ (μ (B ∩ A)).toReal := by
    have hle : μ A ≤ μ (B ∩ A) + μ Bᶜ := (measure_mono hA_sub).trans (measure_union_le _ _)
    have hle_real : (μ A).toReal ≤ (μ (B ∩ A)).toReal + (μ Bᶜ).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle).trans_eq
        (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _))
    linarith
  have hBA_split : B ∩ A =
      ⋃ n ∈ Finset.range (d + 1), ({ω : Fin q → ℕ | ∑ i, ω i = n} ∩ A) := by
    ext ω
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨hle, hA⟩
      exact ⟨∑ i, ω i, hle, rfl, hA⟩
    · rintro ⟨n, hn, rfl, hA⟩
      exact ⟨hn, hA⟩
  have hdisj :
      Set.Pairwise ↑(Finset.range (d + 1)) fun m n ↦
        Disjoint ({ω : Fin q → ℕ | ∑ i, ω i = m} ∩ A)
          ({ω : Fin q → ℕ | ∑ i, ω i = n} ∩ A) := by
    intro m _ n _ hmn
    rw [Set.disjoint_left]
    rintro ω ⟨hm, _⟩ ⟨hn, _⟩
    exact hmn (hm.symm.trans hn)
  have hBA_meas :
      μ (B ∩ A) = ∑ n ∈ Finset.range (d + 1), μ ({ω : Fin q → ℕ | ∑ i, ω i = n} ∩ A) := by
    rw [hBA_split]
    exact measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)
  have hterm_eq : ∀ n ∈ Finset.range (d + 1),
      (μ ({ω : Fin q → ℕ | ∑ i, ω i = n} ∩ A)).toReal =
        (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n} *
          (((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) /
            (q : ℝ) ^ n) := by
    intro n _
    let Sₙ : Set (Fin q → ℕ) := {ω : Fin q → ℕ | ∑ i, ω i = n}
    have hSₙ : μ Sₙ = ProbabilityTheory.poissonMeasure ((d : NNReal) / 2) {n} := by
      simpa [Sₙ, hsum_lam] using pi_poissonMeasure_sum_eq lam n
    have hSₙ_ne0 : μ Sₙ ≠ 0 := by
      rw [hSₙ]
      exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ n).mpr
        (Or.inl (div_ne_zero hd_ne two_ne_zero))
    have hcond : ProbabilityTheory.cond μ Sₙ =
        TauCeti.Probability.multinomialMeasure n (uniformStdSimplex q hq) :=
      fact_poisson_multinomial lam hsum_pos (uniformStdSimplex q hq) hp_w
    have hmul_enn : μ (Sₙ ∩ A) =
        μ Sₙ * TauCeti.Probability.multinomialMeasure n (uniformStdSimplex q hq) A := by
      rw [← hcond, ProbabilityTheory.cond_apply MeasurableSet.of_discrete μ A,
        ENNReal.mul_inv_cancel_left hSₙ_ne0 (measure_ne_top μ Sₙ)]
    rw [show ({ω : Fin q → ℕ | ∑ i, ω i = n} ∩ A) = Sₙ ∩ A from rfl, hmul_enn,
      ENNReal.toReal_mul, hSₙ, ← measureReal_def, ← measureReal_def,
      prob_maxBinLoad_ge_eq_multinomialMeasure hq]
  have hBA_real :
      (μ (B ∩ A)).toReal ≤
        ((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) /
          (q : ℝ) ^ d := by
    rw [hBA_meas, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), Finset.sum_congr rfl hterm_eq]
    set P_d : ℝ :=
      ((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) / (q : ℝ) ^ d
    have hle_sum :
        ∑ n ∈ Finset.range (d + 1),
            (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n} *
              (((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) /
                (q : ℝ) ^ n) ≤
          ∑ n ∈ Finset.range (d + 1),
            (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n} * P_d := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (ballsBinsMax_prob_ge_mono hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
        measureReal_nonneg
    have hsum_po :
        ∑ n ∈ Finset.range (d + 1),
            (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n} ≤ 1 := by
      rw [sum_measureReal_singleton]
      exact measureReal_le_one
    have hPd_nonneg : 0 ≤ P_d := by positivity
    calc
      ∑ n ∈ Finset.range (d + 1),
          (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n} *
            (((Finset.univ.filter fun f : Fin n → Fin q ↦ t ≤ maxBinLoad f).card : ℝ) /
              (q : ℝ) ^ n)
        ≤ (∑ n ∈ Finset.range (d + 1),
            (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n}) * P_d := by
          rw [Finset.sum_mul]
          exact hle_sum
      _ ≤ 1 * P_d := mul_le_mul_of_nonneg_right hsum_po hPd_nonneg
      _ = P_d := one_mul P_d
  rw [← hμBc]
  exact hsub_real.trans hBA_real

/-! ### Single-bin Poisson lower bound, max-bin bound, and Chebyshev bound -/

private lemma nat_factorial_le_pow (t : ℕ) : t ! ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (t + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ t) t))

-- Source correspondence: `lem:ballsunified` Poisson tail step (`main.tex:686`)
/-- Single-bin Poisson tail lower bound (`main.tex:686`): for `1 ≤ t`,
`exp(-r) * (r / t)^t ≤ (Po(r)).real {n | t ≤ n}`. -/
theorem poisson_tail_ge_div_pow (r : ℝ≥0) {t : ℕ} (ht : 1 ≤ t) :
    Real.exp (-(r : ℝ)) * ((r : ℝ) / t) ^ t ≤
      (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n} := by
  have hmono : (ProbabilityTheory.poissonMeasure r).real {t} ≤
      (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n} :=
    measureReal_mono (Set.singleton_subset_iff.mpr (le_refl t))
  rw [ProbabilityTheory.poissonMeasure_real_singleton] at hmono
  have hfac : (t ! : ℝ) ≤ (t : ℝ) ^ t := by exact_mod_cast nat_factorial_le_pow t
  have hfac_pos : (0 : ℝ) < (t ! : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ t := by
    have : (0 : ℝ) < (t : ℝ) := by positivity
    positivity
  have hdiv : ((r : ℝ) / t) ^ t ≤ (r : ℝ) ^ t / (t ! : ℝ) := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg r.coe_nonneg t) hfac_pos hfac
  calc
    Real.exp (-(r : ℝ)) * ((r : ℝ) / t) ^ t
      ≤ Real.exp (-(r : ℝ)) * ((r : ℝ) ^ t / (t ! : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
    _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ t / (t ! : ℝ) := by ring
    _ ≤ (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n} := hmono

-- Source correspondence: `lem:ballsunified` independent-bins maximum step (`main.tex:685-686`)
/-- Product-space maximum tail lower bound (`main.tex:685-686`): for `1 ≤ q`,
`1 - exp(-q * p) ≤ ℙ(sup ω ≥ t)` where `p = (Po(r)).real {n | t ≤ n}`. -/
theorem pi_poisson_sup_ge_prob (q : ℕ) (hq : 1 ≤ q) (r : ℝ≥0) (t : ℕ) :
    1 - Real.exp (-(q : ℝ) * (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n}) ≤
      (Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.poissonMeasure r)
        {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω}).toReal := by
  let μ := Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.poissonMeasure r)
  let A : Set (Fin q → ℕ) := {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω}
  let p : ℝ := (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n}
  have hcompl_eq : Aᶜ = Set.univ.pi (fun _ : Fin q ↦ {n : ℕ | n < t}) := by
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      constructor
      · intro h
        exact absurd h (Nat.not_lt_zero _)
      · intro h
        obtain ⟨i⟩ := ‹Nonempty (Fin q)›
        exact absurd (h i) (Nat.not_lt_zero _)
    · rw [Finset.sup_lt_iff (by simpa using ht)]
      simp
  have hpi_compl : μ Aᶜ = (ProbabilityTheory.poissonMeasure r {n : ℕ | n < t}) ^ q := by
    rw [hcompl_eq, Measure.pi_pi]
    simp
  have hp_compl : (ProbabilityTheory.poissonMeasure r).real {n : ℕ | n < t} = 1 - p := by
    have hset : {n : ℕ | n < t} = ({n : ℕ | t ≤ n})ᶜ := by
      ext n
      simp [not_le]
    rw [hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hA_real : (μ A).toReal = 1 - (1 - p) ^ q := by
    have hadd := measureReal_add_measureReal_compl (μ := μ) (s := A) MeasurableSet.of_discrete
    have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
    have hμAc : μ.real Aᶜ = (1 - p) ^ q := by
      rw [measureReal_def, hpi_compl, ENNReal.toReal_pow, ← measureReal_def, hp_compl]
    rw [← measureReal_def]
    linarith
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr measureReal_le_one
  have hexp : (1 - p) ^ q ≤ Real.exp (-(q : ℝ) * p) := by
    calc
      (1 - p) ^ q ≤ (Real.exp (-p)) ^ q :=
        pow_le_pow_left₀ h1mp_nn (Real.one_sub_le_exp_neg p) q
      _ = Real.exp ((q : ℝ) * (-p)) := (Real.exp_nat_mul (-p) q).symm
      _ = Real.exp (-(q : ℝ) * p) := by ring_nf
  rw [hA_real]
  linarith

-- Source correspondence: `lem:ballsunified` Chebyshev bound (`main.tex:690-692`)
/-- Chebyshev upper bound (`main.tex:690-692`): for `1 ≤ d`,
`(Po(d / 2)).real {n | d < n} ≤ 2 / d`. -/
theorem poisson_half_gt_le_two_div {d : ℕ} (hd : 1 ≤ d) :
    (ProbabilityTheory.poissonMeasure ((d : NNReal) / 2)).real {n : ℕ | d < n} ≤ 2 / (d : ℝ) := by
  set r : NNReal := (d : NNReal) / 2
  set μ := ProbabilityTheory.poissonMeasure r
  let X : ℕ → ℝ := fun n : ℕ ↦ (n : ℝ)
  have hmemLp : MemLp X 2 μ := by
    have hmap : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
        (μ.map (Nat.cast : ℕ → ℝ)) :=
      TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    have hcomp : MemLp ((id : ℝ → ℝ) ∘ (Nat.cast : ℕ → ℝ)) ((2 : ℝ≥0) : ℝ≥0∞) μ :=
      (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mp hmap
    exact hcomp
  have hmean : μ[X] = (d : ℝ) / 2 := by
    change ∫ n : ℕ, (n : ℝ) ∂μ = (d : ℝ) / 2
    rw [TauCeti.Probability.integral_natCast_poissonMeasure r]
    simp [r]
  have hvar : variance X μ = (d : ℝ) / 2 := by
    change variance (fun n : ℕ ↦ (n : ℝ)) μ = (d : ℝ) / 2
    rw [TauCeti.Probability.variance_natCast_poissonMeasure r]
    simp [r]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hc_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hsub : {n : ℕ | d < n} ⊆ {n : ℕ | (d : ℝ) / 2 ≤ |X n - μ[X]|} := by
    intro n hn
    have hdn : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    rw [Set.mem_ofPred_eq, hmean]
    have hdiff : (d : ℝ) / 2 < X n - (d : ℝ) / 2 := by
      dsimp [X]
      linarith
    exact hdiff.le.trans (le_abs_self _)
  have hcheb : μ {n : ℕ | d < n} ≤ ENNReal.ofReal (variance X μ / ((d : ℝ) / 2) ^ 2) :=
    (measure_mono hsub).trans (ProbabilityTheory.meas_ge_le_variance_div_sq hmemLp hc_pos)
  have hcheb_real : μ.real {n : ℕ | d < n} ≤ variance X μ / ((d : ℝ) / 2) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  have hcalc : variance X μ / ((d : ℝ) / 2) ^ 2 = 2 / (d : ℝ) := by
    rw [hvar]
    field_simp [hd_pos.ne']
  exact hcheb_real.trans_eq hcalc

end

end Papers.arxiv_2511_16656
