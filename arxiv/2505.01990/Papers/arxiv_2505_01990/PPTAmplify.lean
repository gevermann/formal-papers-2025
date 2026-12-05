module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.PPTBasics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Resampling Uniform Strict PPT Planted Clique Amplification

This module constructs the uniform strict PPT hardness amplifier `amplifyPlantedCliqueTest` and
proves that if any uniform strict PPT distinguisher achieves constant advantage $\gamma > 0$
infinitely often against $G(n, 1/2, n^{1/2 - \alpha})$ for some real $\alpha \in (0, 1/2)$, then
the Planted Clique Hypothesis (`PlantedCliqueConjecture`) is false.

## Main definitions

* `Papers.arxiv_2505_01990.runSubgraphTests`: evaluate a distinguisher on $m_0$ disjoint blocks.
* `Papers.arxiv_2505_01990.runFreshErdosRenyiTests`: evaluate a distinguisher on $m_0$ fresh
  $G(n, 1/2)$ graphs.
* `Papers.arxiv_2505_01990.amplifyPlantedCliqueTest`: uniform strict PPT constant-advantage
  amplifier for Planted Clique.

## Main results

* `Papers.arxiv_2505_01990.chebyshev_binomial_diff`: Chebyshev tail bound for the difference of
  two independent Binomial counts.
* `Papers.arxiv_2505_01990.isPPT_amplifyPlantedCliqueTest`: uniform strict PPT certificate.
* `Papers.arxiv_2505_01990.not_plantedCliqueConjecture_of_infinitely_often_const_adv`:
  constant advantage infinitely often for any real $\alpha \in (0, 1/2)$ refutes
  `PlantedCliqueConjecture`.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Chebyshev Binomial-Difference Bound and Uniform PPT Amplifier -/

section Amplification

/-- Chebyshev bound for the difference of two independent Binomial sums `Bin(m, p) - Bin(m, r)`:
for any `t > 0`, `Pr[|(X - Y) - m (p - r)| ≥ t] ≤ m / (2 t^2)`. -/
theorem chebyshev_binomial_diff (m : ℕ) {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {t : ℝ} (ht : 0 < t) :
    ((PMF.bind (iidPMF m (bernoulliPMF p hp0 hp1)) fun x ↦
        (iidPMF m (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).toOuterMeasure
        {xy | t ≤ |((∑ i : Fin m, if xy.1 i then (1 : ℝ) else 0) -
          (∑ i : Fin m, if xy.2 i then (1 : ℝ) else 0)) - (m : ℝ) * (p - r)|}).toReal ≤
      (m : ℝ) / (2 * t ^ 2) := by
  let μ : PMF ((Fin m → Bool) × (Fin m → Bool)) :=
    (iidPMF m (bernoulliPMF p hp0 hp1)).bind fun x ↦
      (iidPMF m (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)
  let Z : (Fin m → Bool) × (Fin m → Bool) → ℝ := fun xy ↦
    ∑ i : Fin m, ((if xy.1 i then (1 : ℝ) else 0) - p - ((if xy.2 i then (1 : ℝ) else 0) - r))
  have hZ_eq (xy : (Fin m → Bool) × (Fin m → Bool)) :
      Z xy = ((∑ i : Fin m, if xy.1 i then (1 : ℝ) else 0) -
        (∑ i : Fin m, if xy.2 i then (1 : ℝ) else 0)) - (m : ℝ) * (p - r) := by
    simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hset : {xy | t ≤ |((∑ i : Fin m, if xy.1 i then (1 : ℝ) else 0) -
        (∑ i : Fin m, if xy.2 i then (1 : ℝ) else 0)) - (m : ℝ) * (p - r)|} =
      {xy | t ^ 2 ≤ Z xy ^ 2} := by
    ext xy
    simp only [Set.mem_ofPred_eq, ← hZ_eq xy, ← sq_abs (Z xy)]
    exact ⟨fun h ↦ pow_le_pow_left₀ ht.le h 2, fun h ↦ le_of_sq_le_sq h (abs_nonneg _)⟩
  rw [show ((PMF.bind (iidPMF m (bernoulliPMF p hp0 hp1)) fun x ↦
        (iidPMF m (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).toOuterMeasure _) =
      μ.toOuterMeasure {xy | t ^ 2 ≤ Z xy ^ 2} by rw [← hset]]
  have hm := markov_pmf μ (f := fun xy ↦ Z xy ^ 2) (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)
  have hE_prod (f : (Fin m → Bool) → ℝ) (g : (Fin m → Bool) → ℝ) :
      expectPMF μ (fun xy ↦ f xy.1 * g xy.2) =
        expectPMF (iidPMF m (bernoulliPMF p hp0 hp1)) f *
          expectPMF (iidPMF m (bernoulliPMF r hr0 hr1)) g := by
    rw [expectPMF_bind]
    have h1 (x : Fin m → Bool) :
        expectPMF ((iidPMF m (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y))
          (fun xy ↦ f xy.1 * g xy.2) =
        f x * expectPMF (iidPMF m (bernoulliPMF r hr0 hr1)) g := by
      rw [expectPMF_map]
      dsimp only
      exact expectPMF_const_mul _ (f x) g
    simp_rw [h1, expectPMF_mul_const]
  have hE_coord {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin m) (h : Bool → ℝ) :
      expectPMF (iidPMF m (bernoulliPMF s hs0 hs1)) (fun x ↦ h (x i)) =
        (1 - s) * h false + s * h true := by
    have hprod (x : Fin m → Bool) : h (x i) = ∏ j : Fin m, if j = i then h (x j) else 1 := by
      rw [prod_ite_eq' univ i fun j ↦ h (x j)]; simp
    rw [show (fun x : Fin m → Bool ↦ h (x i)) =
        fun x ↦ ∏ j : Fin m, if j = i then h (x j) else 1 from funext hprod,
      expectPMF_iidPMF_prod (f := fun j b ↦ if j = i then h b else 1)]
    rw [prod_eq_single i]
    · simp only [↓reduceIte, expectPMF_eq_sum, Fintype.sum_bool]
      have ht' : (bernoulliPMF s hs0 hs1 true).toReal = s := ENNReal.toReal_ofReal hs0
      have hf' : (bernoulliPMF s hs0 hs1 false).toReal = 1 - s :=
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)
      rw [ht', hf']; ring
    · intro j _ hji
      simp only [hji, ↓reduceIte, expectPMF_const]
    · intro h'; exact False.elim (h' (mem_univ i))
  have hE_pair {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {i j : Fin m} (hij : i ≠ j) (h : Bool → ℝ) :
      expectPMF (iidPMF m (bernoulliPMF s hs0 hs1)) (fun x ↦ h (x i) * h (x j)) =
        ((1 - s) * h false + s * h true) ^ 2 := by
    have hprod (x : Fin m → Bool) :
        h (x i) * h (x j) = ∏ k : Fin m, if k = i ∨ k = j then h (x k) else 1 := by
      have hsub : ({i, j} : Finset (Fin m)) ⊆ univ := subset_univ _
      rw [← prod_subset hsub (fun k _ hk ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hk
        simp [hk.1, hk.2])]
      rw [prod_pair hij]
      simp
    rw [show (fun x : Fin m → Bool ↦ h (x i) * h (x j)) =
        fun x ↦ ∏ k : Fin m, if k = i ∨ k = j then h (x k) else 1 from funext hprod,
      expectPMF_iidPMF_prod (f := fun k b ↦ if k = i ∨ k = j then h b else 1)]
    have hsub : ({i, j} : Finset (Fin m)) ⊆ univ := subset_univ _
    rw [← prod_subset hsub (fun k _ hk ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2, expectPMF_const])]
    rw [prod_pair hij]
    simp only [true_or, or_true, ↓reduceIte, expectPMF_eq_sum, Fintype.sum_bool]
    have ht' : (bernoulliPMF s hs0 hs1 true).toReal = s := ENNReal.toReal_ofReal hs0
    have hf' : (bernoulliPMF s hs0 hs1 false).toReal = 1 - s :=
      ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)
    rw [ht', hf']; ring
  let dX : Fin m → (Fin m → Bool) → ℝ := fun i x ↦ (if x i then (1 : ℝ) else 0) - p
  let dY : Fin m → (Fin m → Bool) → ℝ := fun i y ↦ (if y i then (1 : ℝ) else 0) - r
  have hEZ2 : expectPMF μ (fun xy ↦ Z xy ^ 2) = (m : ℝ) * (p * (1 - p) + r * (1 - r)) := by
    have hexp (xy : (Fin m → Bool) × (Fin m → Bool)) :
        Z xy ^ 2 = ∑ i : Fin m, ∑ j : Fin m,
          (dX i xy.1 * dX j xy.1 - dX i xy.1 * dY j xy.2 -
            dY i xy.2 * dX j xy.1 + dY i xy.2 * dY j xy.2) := by
      have h1 : Z xy = ∑ i : Fin m, (dX i xy.1 - dY i xy.2) := rfl
      rw [h1, sq, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp, expectPMF_sum, expectPMF_add, expectPMF_sub]
    have hcross (i j : Fin m) :
        expectPMF μ (fun xy ↦ dX i xy.1 * dY j xy.2) = 0 := by
      rw [hE_prod]
      have hx0 : expectPMF (iidPMF m (bernoulliPMF p hp0 hp1)) (dX i) = 0 := by
        simpa [dX] using by
          rw [hE_coord hp0 hp1 i (fun b ↦ (if b then (1 : ℝ) else 0) - p)]
          simp; ring
      rw [hx0, zero_mul]
    have hcross' (i j : Fin m) :
        expectPMF μ (fun xy ↦ dY i xy.2 * dX j xy.1) = 0 := by
      have hcomm : (fun xy : (Fin m → Bool) × (Fin m → Bool) ↦ dY i xy.2 * dX j xy.1) =
          fun xy ↦ dX j xy.1 * dY i xy.2 := funext fun _ ↦ mul_comm _ _
      rw [hcomm, hcross]
    have hXX (i j : Fin m) :
        expectPMF μ (fun xy ↦ dX i xy.1 * dX j xy.1) = if i = j then p * (1 - p) else 0 := by
      have h1 := hE_prod (fun x ↦ dX i x * dX j x) (fun _ ↦ 1)
      simp only [mul_one, expectPMF_const] at h1
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsq := hE_coord hp0 hp1 i (fun b ↦ ((if b then (1 : ℝ) else 0) - p) *
          ((if b then (1 : ℝ) else 0) - p))
        simpa [dX] using hsq.trans (by simp; ring)
      · simp only [hij, ↓reduceIte]
        have hp' := hE_pair hp0 hp1 hij (fun b ↦ (if b then (1 : ℝ) else 0) - p)
        simpa [dX] using hp'.trans (by simp; ring)
    have hYY (i j : Fin m) :
        expectPMF μ (fun xy ↦ dY i xy.2 * dY j xy.2) = if i = j then r * (1 - r) else 0 := by
      have h1 := hE_prod (fun _ ↦ 1) (fun y ↦ dY i y * dY j y)
      simp only [one_mul, expectPMF_const] at h1
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsq := hE_coord hr0 hr1 i (fun b ↦ ((if b then (1 : ℝ) else 0) - r) *
          ((if b then (1 : ℝ) else 0) - r))
        simpa [dY] using hsq.trans (by simp; ring)
      · simp only [hij, ↓reduceIte]
        have hp' := hE_pair hr0 hr1 hij (fun b ↦ (if b then (1 : ℝ) else 0) - r)
        simpa [dY] using hp'.trans (by simp; ring)
    simp_rw [hcross, hcross', hXX, hYY]
    simp only [sub_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar_le : p * (1 - p) + r * (1 - r) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (r - 1 / 2)]
  refine hm.trans ?_
  rw [hEZ2, div_le_div_iff₀ (sq_pos_of_pos ht) (by positivity)]
  have hmt : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
  nlinarith

/-- Run distinguisher `B₀` on the first `m₀` disjoint `n`-vertex induced subgraphs of `bits`. -/
@[expose] noncomputable def runSubgraphTests (B₀ : Cslib.Crypto.Distinguisher) (s : ℕ) :
    ℕ → ℕ → List Bool → ProbComp (List Bool)
  | 0, _, _ => pure []
  | m + 1, N, bits => do
    let n := iroot (s + 1) (N ^ s)
    let b ← B₀ n (extractBlockBits N n m bits)
    let rest ← runSubgraphTests B₀ s m N bits
    return b :: rest

/-- Run distinguisher `B₀` on `m₀` fresh independent `G(n, 1/2)` graphs. -/
@[expose] noncomputable def runFreshErdosRenyiTests (B₀ : Cslib.Crypto.Distinguisher) :
    ℕ → ℕ → ProbComp (List Bool)
  | 0, _ => pure []
  | m + 1, n => do
    let g ← sampleErdosRenyiBits n
    let b ← B₀ n g
    let rest ← runFreshErdosRenyiTests B₀ m n
    return b :: rest

/-- Uniform strict PPT constant-advantage amplifier for Planted Clique: given base distinguisher
`B₀`, integer scaling parameter `s`, repetition count `m₀`, and integer threshold `τ`, it runs
`B₀` on `m₀` disjoint `n`-vertex subgraphs (`n = iroot (s + 1) (N ^ s)`) and `m₀` fresh
`G(n, 1/2)` graphs, outputting `true` iff `4 * |#true(input) - #true(fresh)| ≥ τ`. -/
@[expose] noncomputable def amplifyPlantedCliqueTest (B₀ : Cslib.Crypto.Distinguisher)
    (s m₀ τ : ℕ) : Cslib.Crypto.Distinguisher :=
  fun N bits ↦ do
    let n := iroot (s + 1) (N ^ s)
    let votesIn ← runSubgraphTests B₀ s m₀ N bits
    let votesNull ← runFreshErdosRenyiTests B₀ m₀ n
    let x := votesIn.count true
    let y := votesNull.count true
    return decide (τ ≤ 4 * ((x - y) + (y - x)))

/-- `runSubgraphTests B₀ s m₀` is uniformly strict PPT whenever `B₀` is. -/
theorem isPPTOn_runSubgraphTests {B₀ : Cslib.Crypto.Distinguisher} (hB₀ : IsPPT encBool B₀)
    (s m₀ : ℕ) :
    IsPPTOn (encPair encUnary encBits) encBits (fun p ↦ runSubgraphTests B₀ s m₀ p.1 p.2) := by
  induction m₀ with
  | zero =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  | succ m ih =>
    let inp := encPair encUnary encBits
    have hN : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) inp encUnary :=
      ComputableInPolyTime.fst _ _
    have hbits : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2) inp encBits :=
      ComputableInPolyTime.snd _ _
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ iroot (s + 1) (p.1 ^ s)) inp encUnary :=
      (iroot_pow_polyTime_unary s).comp hN
    have hextr := extractBlockBits_polyTime m hN hn hbits
    have hfirst : IsPPTOn inp encBool
        (fun p ↦ B₀ (iroot (s + 1) (p.1 ^ s))
          (extractBlockBits p.1 (iroot (s + 1) (p.1 ^ s)) m p.2)) :=
      hB₀.preprocess hn hextr
    have hsecond : IsPPTOn (encPair inp encBool) encBits
        (fun q ↦ (fun rest ↦ q.2 :: rest) <$> runSubgraphTests B₀ s m q.1.1 q.1.2) := by
      have hrest : IsPPTOn (encPair inp encBool) encBits
          (fun q ↦ runSubgraphTests B₀ s m q.1.1 q.1.2) :=
        ih.preprocess (ComputableInPolyTime.fst inp encBool)
      have hcons : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × Bool) × List Bool ↦ r.1.2 :: r.2)
          (encPair (encPair inp encBool) encBits) encBits :=
        ComputableInPolyTime.bitsCons
          ((ComputableInPolyTime.snd inp encBool).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact hrest.map_with hcons
    simpa [runSubgraphTests, bind_pure_comp] using hfirst.bind_with hsecond

/-- `runFreshErdosRenyiTests B₀ m₀` is uniformly strict PPT whenever `B₀` is. -/
theorem isPPTOn_runFreshErdosRenyiTests {B₀ : Cslib.Crypto.Distinguisher} (hB₀ : IsPPT encBool B₀)
    (m₀ : ℕ) :
    IsPPTOn encUnary encBits (fun n ↦ runFreshErdosRenyiTests B₀ m₀ n) := by
  induction m₀ with
  | zero =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  | succ m ih =>
    have hfirst : IsPPTOn encUnary encBool (fun n ↦ do
        let g ← sampleErdosRenyiBits n
        B₀ n g) :=
      isPPTOn_sampleErdosRenyiBits.bind_with
        (hB₀.preprocess (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    have hsecond : IsPPTOn (encPair encUnary encBool) encBits
        (fun q ↦ (fun rest ↦ q.2 :: rest) <$> runFreshErdosRenyiTests B₀ m q.1) := by
      have hrest : IsPPTOn (encPair encUnary encBool) encBits
          (fun q ↦ runFreshErdosRenyiTests B₀ m q.1) :=
        ih.preprocess (ComputableInPolyTime.fst encUnary encBool)
      have hcons : ComputableInPolyTime
          (fun r : (ℕ × Bool) × List Bool ↦ r.1.2 :: r.2)
          (encPair (encPair encUnary encBool) encBits) encBits :=
        ComputableInPolyTime.bitsCons
          ((ComputableInPolyTime.snd encUnary encBool).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact hrest.map_with hcons
    simpa [runFreshErdosRenyiTests, bind_assoc, bind_pure_comp] using hfirst.bind_with hsecond

/-- `amplifyPlantedCliqueTest` is uniformly strict PPT whenever `B₀` is. -/
theorem isPPT_amplifyPlantedCliqueTest {B₀ : Cslib.Crypto.Distinguisher} (hB₀ : IsPPT encBool B₀)
    (s m₀ τ : ℕ) :
    IsPPT encBool (amplifyPlantedCliqueTest B₀ s m₀ τ) := by
  rw [IsPPT]
  let inp := encPair encUnary encBits
  have h1 := isPPTOn_runSubgraphTests hB₀ s m₀
  have h2 : IsPPTOn (encPair inp encBits) encBits
      (fun q ↦ runFreshErdosRenyiTests B₀ m₀ (iroot (s + 1) (q.1.1 ^ s))) :=
    (isPPTOn_runFreshErdosRenyiTests hB₀ m₀).preprocess
      ((iroot_pow_polyTime_unary s).comp
        ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst inp encBits)))
  have hcb : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦
        let x := r.1.2.count true
        let y := r.2.count true
        decide (τ ≤ 4 * ((x - y) + (y - x))))
      (encPair (encPair inp encBits) encBits) encBool := by
    let inp2 := encPair (encPair inp encBits) encBits
    have hvIn : ComputableInPolyTime (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦ r.1.2)
        inp2 encBits :=
      (ComputableInPolyTime.snd inp encBits).comp (ComputableInPolyTime.fst _ _)
    have hvNull : ComputableInPolyTime (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦ r.2)
        inp2 encBits :=
      ComputableInPolyTime.snd _ _
    have hx : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦ r.1.2.count true) inp2 encUnary :=
      ComputableInPolyTime.bitsCountWithInput hvIn (ComputableInPolyTime.const true)
    have hy : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦ r.2.count true) inp2 encUnary :=
      ComputableInPolyTime.bitsCountWithInput hvNull (ComputableInPolyTime.const true)
    have hdiff : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool ↦
          4 * ((r.1.2.count true - r.2.count true) + (r.2.count true - r.1.2.count true)))
        inp2 encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_sub' hx hy)
          (ComputableInPolyTime.unary_sub' hy hx))
    exact ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const τ).prod hdiff)
  simpa [amplifyPlantedCliqueTest, bind_pure_comp] using h1.bind_with (h2.map_with hcb)

/-- Helper: bind of a finite PMF with a Bool kernel equals `bernoulliPMF` of its acceptance mean. -/
private theorem bind_bool_eq_bernoulliPMF {α : Type} [Fintype α] (D : PMF α) (K : α → PMF Bool) :
    let p : ℝ := expectPMF D fun a ↦ (K a true).toReal
    ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1), D.bind K = bernoulliPMF p hp0 hp1 := by
  intro p
  have hp0 : 0 ≤ p := expectPMF_nonneg _ fun _ ↦ ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 :=
    (expectPMF_mono _ fun _ ↦ Cslib.Probability.PMF.toReal_apply_le_one _ true).trans_eq
      (expectPMF_const _ 1)
  refine ⟨hp0, hp1, ?_⟩
  ext b
  rw [PMF.bind_apply, tsum_fintype]
  have htrue : (∑ a : α, D a * K a true) = ENNReal.ofReal p := by
    have hsum_eq : p = ∑ a : α, (D a * K a true).toReal := by
      simp only [p, expectPMF_eq_sum, ENNReal.toReal_mul]
    rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine sum_congr rfl fun a _ ↦ ?_
    exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))).symm
  cases b
  · have hsum1 : (∑ a : α, D a * K a false) + (∑ a : α, D a * K a true) = 1 := by
      rw [← sum_add_distrib]
      have ha (a : α) : D a * K a false + D a * K a true = D a := by
        have hK1 : K a true + K a false = 1 := by
          have ht := (K a).tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at ht
          exact ht
        rw [← mul_add, add_comm (K a false), hK1, mul_one]
      simp_rw [ha]
      have hD1 := D.tsum_coe
      rwa [tsum_fintype] at hD1
    change (∑ a : α, D a * K a false) = ENNReal.ofReal (1 - p)
    have h1 : (∑ a : α, D a * K a false) + ENNReal.ofReal p =
        ENNReal.ofReal (1 - p) + ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one,
        ← htrue, hsum1]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp h1
  · exact htrue

/-- Recursive count distribution of running `B₀ n` on a `k`-tuple of `n`-vertex graphs. -/
private noncomputable def runOnTupleCount (B₀ : Cslib.Crypto.Distinguisher) (n : ℕ) :
    ∀ k : ℕ, (Fin k → GraphBits n) → PMF ℕ
  | 0, _ => PMF.pure 0
  | k + 1, H => (runDistinguisher B₀ n (H ⟨k, Nat.lt_succ_self k⟩)).bind fun b ↦
      (runOnTupleCount B₀ n k (fun j ↦ H ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).map
        (fun c ↦ (if b = true then 1 else 0) + c)

/-- Exact count distribution of `runFreshErdosRenyiTests B₀ m₀ n`: the `m₀` output bits are
independent `bernoulliPMF r` where `r = Pr_{G ~ erdosRenyi n}[B₀(G) = true]`. -/
private theorem eval_runFreshErdosRenyiTests_count (B₀ : Cslib.Crypto.Distinguisher) (m₀ n : ℕ) :
    let r : ℝ := expectPMF (erdosRenyi n) fun G ↦ (runDistinguisher B₀ n G true).toReal
    ∃ (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      (ProbComp.eval (runFreshErdosRenyiTests B₀ m₀ n)).map (fun l ↦ l.count true) =
        (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map
          (fun x ↦ (Finset.univ.filter fun i : Fin m₀ ↦ x i = true).card) := by
  intro r
  obtain ⟨hr0, hr1, hbind⟩ := bind_bool_eq_bernoulliPMF (erdosRenyi n) (runDistinguisher B₀ n)
  refine ⟨hr0, hr1, ?_⟩
  have hsingle : ProbComp.eval (do let g ← sampleErdosRenyiBits n; B₀ n g) =
      bernoulliPMF r hr0 hr1 := by
    rw [ProbComp.eval_bind, eval_sampleErdosRenyiBits, PMF.bind_map]
    exact hbind
  induction m₀ with
  | zero =>
    ext c
    simp only [runFreshErdosRenyiTests, ProbComp.eval_pure, PMF.pure_map, PMF.map_apply,
      tsum_fintype, Fintype.sum_unique, List.count_nil]
    have hcard0 (x : Fin 0 → Bool) : (univ.filter fun i : Fin 0 ↦ x i = true).card = 0 := by simp
    rw [hcard0, PMF.pure_apply]
    by_cases hc : c = 0 <;> simp [hc, iidPMF_apply_eq_prod]
  | succ m ih =>
    have hstep : ProbComp.eval (runFreshErdosRenyiTests B₀ (m + 1) n) =
        (bernoulliPMF r hr0 hr1).bind fun b ↦
          (ProbComp.eval (runFreshErdosRenyiTests B₀ m n)).map (List.cons b) := by
      have hdef : runFreshErdosRenyiTests B₀ (m + 1) n =
          (do let g ← sampleErdosRenyiBits n; B₀ n g) >>= fun b ↦
            (List.cons b) <$> runFreshErdosRenyiTests B₀ m n := by
        simp [runFreshErdosRenyiTests, bind_assoc, bind_pure_comp]
      rw [hdef, ProbComp.eval_bind, hsingle]
      congr 1; funext b; exact ProbComp.eval_map _ _
    rw [hstep, PMF.map_bind]
    have hcnt (b : Bool) : ((ProbComp.eval (runFreshErdosRenyiTests B₀ m n)).map
          (List.cons b)).map (fun l ↦ l.count true) =
        ((iidPMF m (bernoulliPMF r hr0 hr1)).map
          (fun x ↦ (Finset.univ.filter fun i : Fin m ↦ x i = true).card)).map
          (fun c ↦ (if b = true then 1 else 0) + c) := by
      rw [PMF.map_comp, ← ih, PMF.map_comp]
      congr 1; funext l
      cases b <;> simp [add_comm]
    simp_rw [hcnt, PMF.map_comp]
    have hiid_succ : iidPMF (m + 1) (bernoulliPMF r hr0 hr1) =
        (bernoulliPMF r hr0 hr1).bind fun b ↦
          (iidPMF m (bernoulliPMF r hr0 hr1)).map fun x ↦
            (Fin.cons b x : Fin (m + 1) → Bool) := by
      ext v
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (v 0)]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i : Fin m ↦ v i.succ)]
        · have heq : v = (Fin.cons (v 0) (fun i : Fin m ↦ v i.succ) : Fin (m + 1) → Bool) := by
            funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          split_ifs
          change _ = bernoulliPMF r hr0 hr1 (v 0) * ∏ i : Fin m, bernoulliPMF r hr0 hr1 (v i.succ)
          exact Fin.prod_univ_succ fun i ↦ bernoulliPMF r hr0 hr1 (v i)
        · intro x _ hx
          have hne : v ≠ (Fin.cons (v 0) x : Fin (m + 1) → Bool) := fun heq ↦ hx (funext fun i ↦ by
            have := congrFun heq i.succ; simpa using this.symm)
          simp [hne]
        · intro h'; exact False.elim (h' (mem_univ _))
      · intro b _ hb
        have h0 : ((iidPMF m (bernoulliPMF r hr0 hr1)).map
            fun x ↦ (Fin.cons b x : Fin (m + 1) → Bool)) v = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine sum_eq_zero fun x _ ↦ ?_
          have hne : v ≠ (Fin.cons b x : Fin (m + 1) → Bool) := fun heq ↦ hb (by
            have := congrFun heq 0; simpa using this.symm)
          simp [hne]
        rw [h0, mul_zero]
      · intro h'; exact False.elim (h' (mem_univ _))
    rw [hiid_succ, PMF.map_bind]
    congr 1; funext b
    rw [PMF.map_comp]
    congr 1; funext x
    simp only [Function.comp_apply]
    have hcard : (univ.filter fun i : Fin (m + 1) ↦
          (Fin.cons b x : Fin (m + 1) → Bool) i = true).card =
        (if b = true then 1 else 0) + (univ.filter fun i : Fin m ↦ x i = true).card := by
      have h1 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦
        if (Fin.cons b x : Fin (m + 1) → Bool) i = true then (1 : ℕ) else 0)
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.card_filter] at h1 ⊢
      exact h1
    exact hcard.symm

/-- Exact count distribution of `runSubgraphTests B₀ s m₀ N` when fed `G ~ D` whose `m₀`
disjoint `n`-vertex blocks are i.i.d. `D₀` (with `iroot (s + 1) (N ^ s) = n` and `m₀ * n ≤ N`). -/
private theorem eval_runSubgraphTests_count (B₀ : Cslib.Crypto.Distinguisher)
    {s m₀ N n : ℕ} (hn : iroot (s + 1) (N ^ s) = n) (hle : m₀ * n ≤ N)
    (D : PMF (GraphBits N)) (D₀ : PMF (GraphBits n))
    (hblocks : D.map (fun (G : GraphBits N) (j : Fin m₀) ↦
        extractBlockGraph (N := N) (n := n) (j := j.val)
          (by have := j.isLt; nlinarith) G) = iidPMF m₀ D₀) :
    let p : ℝ := expectPMF D₀ fun G ↦ (runDistinguisher B₀ n G true).toReal
    ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      (D.bind fun G ↦ (ProbComp.eval (runSubgraphTests B₀ s m₀ N (encodeGraphBits N G))).map
          (fun l ↦ l.count true)) =
        (iidPMF m₀ (bernoulliPMF p hp0 hp1)).map
          (fun x ↦ (Finset.univ.filter fun i : Fin m₀ ↦ x i = true).card) := by
  intro p
  obtain ⟨hp0, hp1, hsingle⟩ := bind_bool_eq_bernoulliPMF D₀ (runDistinguisher B₀ n)
  refine ⟨hp0, hp1, ?_⟩
  have hrun_eq : ∀ (k : ℕ) (hk : k * n ≤ N) (G : GraphBits N),
      (ProbComp.eval (runSubgraphTests B₀ s k N (encodeGraphBits N G))).map
          (fun l ↦ l.count true) =
        runOnTupleCount B₀ n k (fun j ↦ extractBlockGraph (N := N) (n := n) (j := j.val)
          (by have := j.isLt; nlinarith) G) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      simp [runSubgraphTests, runOnTupleCount, ProbComp.eval_pure, PMF.pure_map]
    | succ k ih =>
      intro hk G
      have hstep : runSubgraphTests B₀ s (k + 1) N (encodeGraphBits N G) =
          B₀ n (extractBlockBits N n k (encodeGraphBits N G)) >>= fun b ↦
            (List.cons b) <$> runSubgraphTests B₀ s k N (encodeGraphBits N G) := by
        simp [runSubgraphTests, hn, bind_pure_comp]
      rw [hstep, ProbComp.eval_bind, PMF.map_bind, extractBlockBits_encodeGraphBits hk G]
      change (runDistinguisher B₀ n (extractBlockGraph hk G)).bind _ = _
      congr 1; funext b
      rw [ProbComp.eval_map, PMF.map_comp]
      have hih := ih (by nlinarith) G
      rw [show ((fun l : List Bool ↦ l.count true) ∘ List.cons b) =
          (fun c ↦ (if b = true then 1 else 0) + c) ∘ (fun l : List Bool ↦ l.count true) by
        funext l; cases b <;> simp [add_comm],
        ← PMF.map_comp, hih]
  have hiid_run : ∀ k : ℕ, (iidPMF k D₀).bind (runOnTupleCount B₀ n k) =
      (iidPMF k (bernoulliPMF p hp0 hp1)).map
        (fun x ↦ (Finset.univ.filter fun i : Fin k ↦ x i = true).card) := by
    intro k
    induction k with
    | zero =>
      ext c
      have h1 : (iidPMF 0 D₀).bind (runOnTupleCount B₀ n 0) = PMF.pure 0 := by
        simp [runOnTupleCount, PMF.bind_const]
      rw [h1, PMF.pure_apply, PMF.map_apply, tsum_fintype, Fintype.sum_unique]
      have hcard0 (x : Fin 0 → Bool) : (univ.filter fun i : Fin 0 ↦ x i = true).card = 0 := by simp
      rw [hcard0]
      by_cases hc : c = 0 <;> simp [hc, iidPMF_apply_eq_prod]
    | succ k ih =>
      have hsplit {α : Type} [Fintype α] (Q : PMF α) :
          iidPMF (k + 1) Q =
            Q.bind fun a ↦ (iidPMF k Q).map fun x ↦ (Fin.snoc x a : Fin (k + 1) → α) := by
        ext v
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (v (Fin.last k))]
        · rw [PMF.map_apply, tsum_fintype,
            Finset.sum_eq_single (fun i : Fin k ↦ v i.castSucc)]
          · have heq : v = (Fin.snoc (fun i : Fin k ↦ v i.castSucc) (v (Fin.last k)) :
                Fin (k + 1) → α) := by
              funext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [Fin.snoc_last]
              · simp only [Fin.snoc_castSucc]
            split_ifs
            change (∏ i : Fin (k + 1), Q (v i)) = Q (v (Fin.last k)) * ∏ i : Fin k, Q (v i.castSucc)
            rw [Fin.prod_univ_castSucc, mul_comm]
          · intro x _ hx
            have hne : v ≠ (Fin.snoc x (v (Fin.last k)) : Fin (k + 1) → α) := fun heq ↦
              hx (funext fun i ↦ by
                have := congrFun heq i.castSucc
                simp only [Fin.snoc_castSucc] at this
                exact this.symm)
            simp [hne]
          · intro h'; exact False.elim (h' (mem_univ _))
        · intro a _ ha
          have h0 : ((iidPMF k Q).map fun x ↦ (Fin.snoc x a : Fin (k + 1) → α)) v = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine sum_eq_zero fun x _ ↦ ?_
            have hne : v ≠ (Fin.snoc x a : Fin (k + 1) → α) := fun heq ↦ ha (by
              have := congrFun heq (Fin.last k); simp only [Fin.snoc_last] at this; exact this.symm)
            simp [hne]
          rw [h0, mul_zero]
        · intro h'; exact False.elim (h' (mem_univ _))
      rw [hsplit D₀, PMF.bind_bind]
      have hstep (Glast : GraphBits n) :
          ((iidPMF k D₀).map fun H ↦ (Fin.snoc H Glast : Fin (k + 1) → GraphBits n)).bind
              (runOnTupleCount B₀ n (k + 1)) =
            (runDistinguisher B₀ n Glast).bind fun b ↦
              ((iidPMF k D₀).bind (runOnTupleCount B₀ n k)).map fun c ↦
                (if b = true then 1 else 0) + c := by
        rw [PMF.bind_map]
        have hbody (H : Fin k → GraphBits n) :
            runOnTupleCount B₀ n (k + 1) (Fin.snoc H Glast : Fin (k + 1) → GraphBits n) =
              (runDistinguisher B₀ n Glast).bind fun b ↦
                (runOnTupleCount B₀ n k H).map fun c ↦ (if b = true then 1 else 0) + c := by
          simp only [runOnTupleCount]
          have hlast : (Fin.snoc H Glast : Fin (k + 1) → GraphBits n) ⟨k, Nat.lt_succ_self k⟩ =
              Glast := by
            simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ GraphBits n) Glast H
          have hinit : (fun j : Fin k ↦
              (Fin.snoc H Glast : Fin (k + 1) → GraphBits n) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
              H := by
            funext j; exact Fin.snoc_castSucc (α := fun _ ↦ GraphBits n) Glast H j
          rw [hlast, hinit]
        have hfun : (runOnTupleCount B₀ n (k + 1) ∘
              fun H ↦ (Fin.snoc H Glast : Fin (k + 1) → GraphBits n)) =
            fun H ↦ (runDistinguisher B₀ n Glast).bind fun b ↦
              (runOnTupleCount B₀ n k H).map fun c ↦ (if b = true then 1 else 0) + c :=
          funext hbody
        rw [hfun, PMF.bind_comm]
        congr 1; funext b
        rw [PMF.map_bind]
      simp_rw [hstep, ih]
      rw [← PMF.bind_bind, hsingle, hsplit (bernoulliPMF p hp0 hp1), PMF.map_bind]
      congr 1; funext b
      rw [PMF.map_comp, PMF.map_comp]
      congr 1; funext x
      simp only [Function.comp_apply]
      have hcard : (univ.filter fun i : Fin (k + 1) ↦
            (Fin.snoc x b : Fin (k + 1) → Bool) i = true).card =
          (if b = true then 1 else 0) + (univ.filter fun i : Fin k ↦ x i = true).card := by
        have h1 := Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦
          if (Fin.snoc x b : Fin (k + 1) → Bool) i = true then (1 : ℕ) else 0)
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.card_filter] at h1 ⊢
        omega
      exact hcard.symm
  simp_rw [hrun_eq m₀ hle]
  change D.bind (runOnTupleCount B₀ n m₀ ∘ fun (G : GraphBits N) (j : Fin m₀) ↦
      extractBlockGraph (N := N) (n := n) (j := j.val) (by have := j.isLt; nlinarith) G) = _
  rw [← PMF.bind_map, hblocks]
  exact hiid_run m₀

/-- Helper: express acceptance probability of `amplifyPlantedCliqueTest` in terms of the two
independent Binomial counts. -/
private theorem accept_prob_amplifyPlantedCliqueTest (B₀ : Cslib.Crypto.Distinguisher)
    {s m₀ τ N n : ℕ} (hn : iroot (s + 1) (N ^ s) = n) (hle : m₀ * n ≤ N)
    (D : PMF (GraphBits N)) (D₀ : PMF (GraphBits n))
    (hblocks : D.map (fun (G : GraphBits N) (j : Fin m₀) ↦
        extractBlockGraph (N := N) (n := n) (j := j.val)
          (by have := j.isLt; nlinarith) G) = iidPMF m₀ D₀) :
    let p : ℝ := expectPMF D₀ fun G ↦ (runDistinguisher B₀ n G true).toReal
    let r : ℝ := expectPMF (erdosRenyi n) fun G ↦ (runDistinguisher B₀ n G true).toReal
    ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      expectPMF D
          (fun G ↦ (runDistinguisher (amplifyPlantedCliqueTest B₀ s m₀ τ) N G true).toReal) =
        ((PMF.bind (iidPMF m₀ (bernoulliPMF p hp0 hp1)) fun x ↦
            (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).toOuterMeasure
          {xy | (τ : ℝ) ≤ 4 * |(∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
            (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)|}).toReal := by
  intro p r
  obtain ⟨hp0, hp1, hcntIn⟩ := eval_runSubgraphTests_count B₀ hn hle D D₀ hblocks
  obtain ⟨hr0, hr1, hcntNull⟩ := eval_runFreshErdosRenyiTests_count B₀ m₀ n
  refine ⟨hp0, hp1, hr0, hr1, ?_⟩
  let A := amplifyPlantedCliqueTest B₀ s m₀ τ
  have hLHS : expectPMF D (fun G ↦ (runDistinguisher A N G true).toReal) =
      ((D.bind (runDistinguisher A N)) true).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun G _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine sum_congr rfl fun G _ ↦ ?_
    rw [ENNReal.toReal_mul]
  rw [hLHS]
  have hA_bind : D.bind (runDistinguisher A N) =
      ((iidPMF m₀ (bernoulliPMF p hp0 hp1)).bind fun x ↦
        (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).map
        (fun xy ↦
          let cx := (univ.filter fun i : Fin m₀ ↦ xy.1 i = true).card
          let cy := (univ.filter fun i : Fin m₀ ↦ xy.2 i = true).card
          decide (τ ≤ 4 * ((cx - cy) + (cy - cx)))) := by
    have hG (G : GraphBits N) :
        runDistinguisher A N G =
          ((ProbComp.eval (runSubgraphTests B₀ s m₀ N (encodeGraphBits N G))).map
              (fun l ↦ l.count true)).bind fun cx ↦
            ((ProbComp.eval (runFreshErdosRenyiTests B₀ m₀ n)).map
              (fun l ↦ l.count true)).map fun cy ↦
              decide (τ ≤ 4 * ((cx - cy) + (cy - cx))) := by
      simp only [runDistinguisher_eq_eval, A, amplifyPlantedCliqueTest, hn,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map]
      congr 1; funext vIn
      rw [Function.comp_apply, PMF.map_comp, PMF.map]
      rfl
    change (D.bind fun G ↦ runDistinguisher A N G) = _
    simp_rw [hG]
    rw [← PMF.bind_bind, hcntIn, hcntNull, PMF.bind_map, PMF.map_bind]
    congr 1; funext x
    simp only [Function.comp_apply, PMF.map_comp]
    rfl
  rw [hA_bind, PMF.map_apply, tsum_fintype]
  have hset_eq : ({xy : (Fin m₀ → Bool) × (Fin m₀ → Bool) | (τ : ℝ) ≤
        4 * |(∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
          (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)|}) =
      {xy | decide (τ ≤ 4 * ((((univ.filter fun i : Fin m₀ ↦ xy.1 i = true).card) -
        ((univ.filter fun i : Fin m₀ ↦ xy.2 i = true).card)) +
        (((univ.filter fun i : Fin m₀ ↦ xy.2 i = true).card) -
          ((univ.filter fun i : Fin m₀ ↦ xy.1 i = true).card)))) = true} := by
    ext xy
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    set cx := (univ.filter fun i : Fin m₀ ↦ xy.1 i = true).card
    set cy := (univ.filter fun i : Fin m₀ ↦ xy.2 i = true).card
    have hcx : (∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) = (cx : ℝ) := by
      simp [cx, Finset.sum_boole]
    have hcy : (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0) = (cy : ℝ) := by
      simp [cy, Finset.sum_boole]
    rw [hcx, hcy]
    have habs : |(cx : ℝ) - (cy : ℝ)| = (((cx - cy) + (cy - cx) : ℕ) : ℝ) := by
      rcases le_total cx cy with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),
          Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
          Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
    rw [habs]
    exact_mod_cast Iff.rfl
  set μ := (iidPMF m₀ (bernoulliPMF p hp0 hp1)).bind fun x ↦
    (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)
  rw [hset_eq, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun xy _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top μ xy
      · exact ENNReal.zero_ne_top),
    ENNReal.toReal_sum (fun xy _ ↦ by
      simp only [Set.indicator]
      split_ifs
      · exact PMF.apply_ne_top μ xy
      · exact ENNReal.zero_ne_top)]
  refine sum_congr rfl fun xy _ ↦ ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, eq_comm]

/-- Scalar Chebyshev tail bounds for the binomial-difference threshold test. -/
private theorem binomial_diff_threshold_bounds {m₀ τ : ℕ} {γ p' r : ℝ}
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hm₀_ge : 256 / γ ^ 2 ≤ (m₀ : ℝ))
    (hτ_ge : (m₀ : ℝ) * γ ≤ (τ : ℝ)) (hτ_lt : (τ : ℝ) < (m₀ : ℝ) * γ + 1)
    (hp'r : 7 * γ / 16 ≤ |p' - r|) :
    let Egood : Set ((Fin m₀ → Bool) × (Fin m₀ → Bool)) :=
      {xy | (τ : ℝ) ≤ 4 * |(∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
        (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)|}
    (((iidPMF m₀ (bernoulliPMF r hr0 hr1)).bind fun x ↦
        (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).toOuterMeasure Egood).toReal ≤
        1 / 8 ∧
      7 / 8 ≤ (((iidPMF m₀ (bernoulliPMF p' hp'0 hp'1)).bind fun x ↦
        (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)).toOuterMeasure Egood).toReal := by
  intro Egood
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hm₀_ge
  have h256 : 256 ≤ (m₀ : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ)).mp hm₀_ge
  constructor
  · have hcheb := chebyshev_binomial_diff m₀ hr0 hr1 hr0 hr1 (t := (m₀ : ℝ) * γ / 4) (by positivity)
    have hsub : Egood ⊆
        {xy | (m₀ : ℝ) * γ / 4 ≤ |((∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
          (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)) - (m₀ : ℝ) * (r - r)|} := by
      intro xy hxy
      change (τ : ℝ) ≤ _ at hxy
      change (m₀ : ℝ) * γ / 4 ≤ _
      simp only [sub_self, mul_zero, sub_zero]
      linarith
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hcheb.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · let μ := (iidPMF m₀ (bernoulliPMF p' hp'0 hp'1)).bind fun x ↦
      (iidPMF m₀ (bernoulliPMF r hr0 hr1)).map fun y ↦ (x, y)
    let Ebad : Set ((Fin m₀ → Bool) × (Fin m₀ → Bool)) :=
      {xy | (m₀ : ℝ) * γ / 8 ≤ |((∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
        (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)) - (m₀ : ℝ) * (p' - r)|}
    have hcompl : Egoodᶜ ⊆ Ebad := by
      intro xy hxy
      set dxy : ℝ := (∑ i : Fin m₀, if xy.1 i then (1 : ℝ) else 0) -
        (∑ i : Fin m₀, if xy.2 i then (1 : ℝ) else 0)
      have hlt : 4 * |dxy| < (τ : ℝ) := lt_of_not_ge hxy
      have hm₀γ_ge : 16 ≤ (m₀ : ℝ) * γ := by nlinarith
      have hdiff_lt : |dxy| < 5 * (m₀ : ℝ) * γ / 16 := by linarith
      have hmean_ge : 7 * (m₀ : ℝ) * γ / 16 ≤ |(m₀ : ℝ) * (p' - r)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m₀)]
        nlinarith
      have htri := abs_sub_abs_le_abs_sub ((m₀ : ℝ) * (p' - r)) dxy
      rw [abs_sub_comm ((m₀ : ℝ) * (p' - r)) dxy] at htri
      change (m₀ : ℝ) * γ / 8 ≤ |dxy - (m₀ : ℝ) * (p' - r)|
      linarith
    have hbad_le : (μ.toOuterMeasure Ebad).toReal ≤ 1 / 8 := by
      have hcheb := chebyshev_binomial_diff m₀ hp'0 hp'1 hr0 hr1 (t := (m₀ : ℝ) * γ / 8)
        (by positivity)
      refine hcheb.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsum1 : (μ.toOuterMeasure Egood).toReal + (μ.toOuterMeasure Egoodᶜ).toReal = 1 := by
      rw [← expectPMF_indicator_one, ← expectPMF_indicator_one, ← expectPMF_add]
      have h1 (xy : (Fin m₀ → Bool) × (Fin m₀ → Bool)) :
          (if xy ∈ Egood then (1 : ℝ) else 0) + (if xy ∈ Egoodᶜ then (1 : ℝ) else 0) = 1 := by
        by_cases h : xy ∈ Egood <;> simp [h]
      simp_rw [h1, expectPMF_const]
    have hcompl_le := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hcompl).trans hbad_le
    change 7 / 8 ≤ (μ.toOuterMeasure Egood).toReal
    linarith

/-- **Zero-resampling Planted Clique amplification**: if a uniform strict PPT distinguisher `B₀`
achieves constant advantage `≥ γ > 0` infinitely often against `G(n, 1/2, n^{1/2-α})` for some
real `α ∈ (0, 1/2)`, then `PlantedCliqueConjecture` is false. -/
theorem not_plantedCliqueConjecture_of_infinitely_often_const_adv {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hγ : 0 < γ)
    {B₀ : Cslib.Crypto.Distinguisher} (hB₀ : IsPPT encBool B₀)
    (hinf : ∃ᶠ n : ℕ in atTop,
      γ ≤ algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher B₀ n)) :
    ¬ PlantedCliqueConjecture := by
  intro hPC
  let s : ℕ := Nat.ceil (1 / α) + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hsR : (1 : ℝ) / α < (s : ℝ) := by
    have : (1 : ℝ) / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have hs_eq : (s : ℝ) = (Nat.ceil (1 / α) : ℝ) + 1 := by push_cast [s]; ring
    linarith
  let α' : ℝ := ((1 : ℝ) / 2 + α) * ((s : ℝ) / ((s : ℝ) + 1)) - 1 / 2
  have hα'0 : 0 < α' := by
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have h1 : ((1 : ℝ) / 2 + α) / ((s : ℝ) + 1) < α := by
      rw [div_lt_iff₀ hs1]
      have hαs : 1 < α * (s : ℝ) := by
        have := mul_lt_mul_of_pos_left hsR hα0
        rwa [mul_one_div_cancel hα0.ne'] at this
      nlinarith
    have hrew : α' = α - ((1 : ℝ) / 2 + α) / ((s : ℝ) + 1) := by
      simp only [α']; field_simp [hs1.ne']; ring
    linarith
  have hα'1 : α' < 1 / 2 := by
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hfrac : (s : ℝ) / ((s : ℝ) + 1) < 1 := (div_lt_one hs1).mpr (by linarith)
    have : ((1 : ℝ) / 2 + α) * ((s : ℝ) / ((s : ℝ) + 1)) < (1 : ℝ) / 2 + α := by
      nlinarith
    simp only [α']; linarith
  let m₀ : ℕ := Nat.ceil (256 / γ ^ 2) + 1
  have hm₀_ge : 256 / γ ^ 2 ≤ (m₀ : ℝ) :=
    (Nat.le_ceil _).trans (by push_cast [m₀]; linarith)
  let τ : ℕ := Nat.ceil ((m₀ : ℝ) * γ)
  have hτ_ge : (m₀ : ℝ) * γ ≤ (τ : ℝ) := Nat.le_ceil _
  have hτ_lt : (τ : ℝ) < (m₀ : ℝ) * γ + 1 := Nat.ceil_lt_add_one (by positivity)
  let A := amplifyPlantedCliqueTest B₀ s m₀ τ
  have hEv := hPC α' hα'0 hα'1 A (isPPT_amplifyPlantedCliqueTest hB₀ s m₀ τ)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  let nMin : ℕ := max (max N₀ (m₀ ^ s + 1)) (Nat.ceil ((16 / γ) ^ 2) + 4)
  rw [Filter.frequently_atTop] at hinf
  obtain ⟨n, hn_ge, hB₀_adv⟩ := hinf nMin
  have hn1 : 1 ≤ n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_N0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn_ge_ms : m₀ ^ s + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hn_ge_γ : (16 / γ) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((16 / γ) ^ 2) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let N : ℕ := iroot s (n ^ (s + 1)) + 1
  have hN_scale : iroot (s + 1) (N ^ s) = n := iroot_scale_exact hs_pos hn1
  have hMhi : n ^ (s + 1) < N ^ s := (iroot_spec hs_pos (n ^ (s + 1))).2
  have hN_gt_n : n < N := by
    by_contra hle
    push Not at hle
    have hpow : N ^ s ≤ n ^ s := Nat.pow_le_pow_left hle s
    have hns : n ^ s ≤ n ^ (s + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ s)
    omega
  have hN_ge_N0 : N₀ ≤ N := le_trans hn_ge_N0 hN_gt_n.le
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hmn_le_N : m₀ * n ≤ N := by
    have h1 : (m₀ * n) ^ s < N ^ s := by
      calc (m₀ * n) ^ s = m₀ ^ s * n ^ s := mul_pow m₀ n s
        _ < n * n ^ s := Nat.mul_lt_mul_of_pos_right (by omega)
            (Nat.pos_of_ne_zero (pow_ne_zero s (by omega)))
        _ = n ^ (s + 1) := (pow_succ' n s).symm
        _ < N ^ s := hMhi
    exact le_of_lt (lt_of_pow_lt_pow_left₀ s (Nat.zero_le N) h1)
  let θ : ℝ := 1 / 2 + α
  let θ' : ℝ := 1 / 2 + α'
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have hθ'0 : 0 < θ' := by positivity
  let qn : ℝ := (n : ℝ) ^ (-θ)
  let qN : ℝ := (N : ℝ) ^ (-θ')
  have hqn0 : 0 ≤ qn := by positivity
  have hqn1 : qn ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
  have hqN0 : 0 ≤ qN := by positivity
  have hqN1 : qN ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  have hPCn : plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) = plantedClique n qn hqn0 hqn1 := by
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) = qn := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hnR_pos]
      congr 1; simp only [θ]; ring
    have hkn : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) := by
      rw [← div_le_one hnR_pos, hdiv]; exact hqn1
    have h1 := plantedCliqueK_eq (by omega) (by positivity) hkn
    simp_rw [hdiv] at h1
    exact h1
  have hPCN : plantedCliqueK N ((N : ℝ) ^ ((1 : ℝ) / 2 - α')) = plantedClique N qN hqN0 hqN1 := by
    have hdiv : (N : ℝ) ^ ((1 : ℝ) / 2 - α') / (N : ℝ) = qN := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hNR_pos]
      congr 1; simp only [θ']; ring
    have hkN : (N : ℝ) ^ ((1 : ℝ) / 2 - α') ≤ (N : ℝ) := by
      rw [← div_le_one hNR_pos, hdiv]; exact hqN1
    have h1 := plantedCliqueK_eq hN_pos (by positivity) hkN
    simp_rw [hdiv] at h1
    exact h1
  -- Show `n * |qN - qn| ≤ γ / 16`.
  have hq_diff : (n : ℝ) * |qN - qn| ≤ γ / 16 := by
    have hN_pow_gt : (n : ℝ) ^ (s + 1) < (N : ℝ) ^ s := by exact_mod_cast hMhi
    have hN_pow_lt : (N : ℝ) ^ s < ((n : ℝ) + 1) ^ (s + 1) := by
      have hsc := (iroot_spec (Nat.succ_pos s) (N ^ s)).2
      rw [hN_scale] at hsc
      exact_mod_cast hsc
    have hθ'_eq : θ' = θ * ((s : ℝ) / ((s : ℝ) + 1)) := by simp only [θ, θ', α']; ring
    have hqN_lt_qn : qN < qn := by
      have h1 : (n : ℝ) ^ ((s + 1 : ℝ) / (s : ℝ)) < (N : ℝ) := by
        have hsp : ((n : ℝ) ^ ((s + 1 : ℝ) / (s : ℝ))) ^ s = (n : ℝ) ^ (s + 1) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR_pos.le,
            div_mul_cancel₀ _ (Nat.cast_pos.mpr hs_pos).ne',
            show (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ hNR_pos.le hge s
        linarith
      have h2 := Real.rpow_lt_rpow_of_neg (by positivity) h1 (neg_lt_zero.mpr hθ'0)
      rw [← Real.rpow_mul hnR_pos.le] at h2
      have hexp : (s + 1 : ℝ) / (s : ℝ) * -θ' = -θ := by
        rw [hθ'_eq]; field_simp [(Nat.cast_pos.mpr hs_pos).ne',
          (by positivity : (0 : ℝ) < (s : ℝ) + 1).ne']
      rwa [hexp] at h2
    have hqn1_lt_qN : ((n : ℝ) + 1) ^ (-θ) < qN := by
      have h1 : (N : ℝ) < ((n : ℝ) + 1) ^ ((s + 1 : ℝ) / (s : ℝ)) := by
        have hsp : (((n : ℝ) + 1) ^ ((s + 1 : ℝ) / (s : ℝ))) ^ s = ((n : ℝ) + 1) ^ (s + 1) := by
          rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ _), ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ (Nat.cast_pos.mpr hs_pos).ne',
            show (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by positivity) hge s
        linarith
      have h2 := Real.rpow_lt_rpow_of_neg hNR_pos h1 (neg_lt_zero.mpr hθ'0)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (s + 1 : ℝ) / (s : ℝ) * -θ' = -θ := by
        rw [hθ'_eq]; field_simp [(Nat.cast_pos.mpr hs_pos).ne',
          (by positivity : (0 : ℝ) < (s : ℝ) + 1).ne']
      rwa [hexp] at h2
    have habs_le : |qN - qn| ≤ qn - ((n : ℝ) + 1) ^ (-θ) := by
      rw [abs_of_neg (sub_neg.mpr hqN_lt_qn)]; linarith
    have hfrac_le : (n : ℝ) / ((n : ℝ) + 1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ θ := by
      have h01 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) h01 hθ1.le
    have hrat_eq : ((n : ℝ) + 1) ^ (-θ) = qn * ((n : ℝ) / ((n : ℝ) + 1)) ^ θ := by
      simp only [qn]
      rw [Real.div_rpow hnR_pos.le (by positivity), Real.rpow_neg hnR_pos.le,
        Real.rpow_neg (by positivity)]
      field_simp [(Real.rpow_pos_of_pos hnR_pos θ).ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) θ).ne']
    have hdiff_le : qn - ((n : ℝ) + 1) ^ (-θ) ≤ qn / (n : ℝ) := by
      rw [hrat_eq]
      have h1 : 1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ θ ≤ 1 / ((n : ℝ) + 1) := by
        have : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
          field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']; ring
        linarith
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hnR_pos (by linarith)
      have h3 : qn * (1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ θ) ≤ qn * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hqn0
      linarith [show qn * (1 / (n : ℝ)) = qn / (n : ℝ) by ring]
    have hqn_le_sqrt : qn ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hnR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by simp only [θ]; linarith)
    have hsqrt_le : 1 / Real.sqrt (n : ℝ) ≤ γ / 16 := by
      have h1 : 16 / γ ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / γ)]
        exact Real.sqrt_le_sqrt hn_ge_γ
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hnR_pos)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ / 16)
      have h3 : γ / 16 * (16 / γ) = 1 := by field_simp [hγ.ne']
      linarith
    calc (n : ℝ) * |qN - qn| ≤ (n : ℝ) * (qn - ((n : ℝ) + 1) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left habs_le hnR_pos.le
      _ ≤ (n : ℝ) * (qn / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff_le hnR_pos.le
      _ = qn := mul_div_cancel₀ qn hnR_pos.ne'
      _ ≤ 1 / Real.sqrt (n : ℝ) := hqn_le_sqrt
      _ ≤ γ / 16 := hsqrt_le
  -- Compute acceptance probabilities of `A` on `erdosRenyi N` and `plantedClique N qN`.
  obtain ⟨hr0, hr1, hr0', hr1', hAccNull⟩ := accept_prob_amplifyPlantedCliqueTest B₀ (τ := τ)
    hN_scale hmn_le_N (erdosRenyi N) (erdosRenyi n) (erdosRenyi_map_extractBlocks hmn_le_N)
  obtain ⟨hp'0, hp'1, hr0'', hr1'', hAccPlanted⟩ := accept_prob_amplifyPlantedCliqueTest B₀ (τ := τ)
    hN_scale hmn_le_N (plantedClique N qN hqN0 hqN1) (plantedClique n qN hqN0 hqN1)
    (plantedClique_map_extractBlocks hmn_le_N hqN0 hqN1)
  set r := expectPMF (erdosRenyi n) fun G ↦ (runDistinguisher B₀ n G true).toReal
  set p := expectPMF (plantedClique n qn hqn0 hqn1) fun G ↦ (runDistinguisher B₀ n G true).toReal
  set p' := expectPMF (plantedClique n qN hqN0 hqN1) fun G ↦ (runDistinguisher B₀ n G true).toReal
  have hpr : γ / 2 ≤ |p - r| := by
    rw [hPCn, algAdv_eq_two_mul_abs_sub, Cslib.Probability.PMF.bind_apply_toReal,
      Cslib.Probability.PMF.bind_apply_toReal] at hB₀_adv
    change γ ≤ 2 * |p - r| at hB₀_adv
    linarith
  have hγ_le2 : γ ≤ 2 := by
    have hp0' : 0 ≤ p := expectPMF_nonneg _ fun _ ↦ ENNReal.toReal_nonneg
    have hp1' : p ≤ 1 := (expectPMF_mono _ fun _ ↦
      Cslib.Probability.PMF.toReal_apply_le_one _ true).trans_eq (expectPMF_const _ 1)
    have h1 : |p - r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hpp' : |p' - p| ≤ γ / 16 := by
    have htv := dist_plantedClique_le n hqN0 hqN1 hqn0 hqn1
    have hdiff : |p' - p| ≤ dist (plantedClique n qN hqN0 hqN1) (plantedClique n qn hqn0 hqn1) := by
      let g : GraphBits n → ℝ := fun G ↦ (runDistinguisher B₀ n G true).toReal - 1 / 2
      have hg : ∀ G, |g G| ≤ 1 / 2 := fun G ↦ by
        have h0 : 0 ≤ (runDistinguisher B₀ n G true).toReal := ENNReal.toReal_nonneg
        have h1 : (runDistinguisher B₀ n G true).toReal ≤ 1 :=
          Cslib.Probability.PMF.toReal_apply_le_one _ true
        rw [abs_le]; constructor <;> simp only [g] <;> linarith
      have hsub := abs_expectPMF_sub_le_dist (plantedClique n qN hqN0 hqN1)
        (plantedClique n qn hqn0 hqn1) g hg
      have heq : expectPMF (plantedClique n qN hqN0 hqN1) g -
          expectPMF (plantedClique n qn hqn0 hqn1) g = p' - p := by
        simp only [g, expectPMF_sub, expectPMF_const]; ring
      rw [heq] at hsub
      linarith
    exact hdiff.trans (htv.trans hq_diff)
  have hp'r : 7 * γ / 16 ≤ |p' - r| := by
    have htri := abs_sub_abs_le_abs_sub (p - r) (p - p')
    rw [show (p - r) - (p - p') = p' - r by ring, abs_sub_comm p p'] at htri
    linarith
  obtain ⟨hNull_b, hPlanted_b⟩ := binomial_diff_threshold_bounds hγ hγ_le2 hp'0 hp'1 hr0 hr1
    hm₀_ge hτ_ge hτ_lt hp'r
  have hNull_le : expectPMF (erdosRenyi N) (fun G ↦ (runDistinguisher A N G true).toReal) ≤
      1 / 8 := hAccNull.le.trans hNull_b
  have hPlanted_ge : 7 / 8 ≤
      expectPMF (plantedClique N qN hqN0 hqN1) (fun G ↦ (runDistinguisher A N G true).toReal) :=
    hPlanted_b.trans hAccPlanted.symm.le
  have hcontra := hN₀ N hN_ge_N0
  rw [hPCN, algAdv_eq_two_mul_abs_sub, Cslib.Probability.PMF.bind_apply_toReal,
    Cslib.Probability.PMF.bind_apply_toReal] at hcontra
  change 2 * |expectPMF (plantedClique N qN hqN0 hqN1)
      (fun G ↦ (runDistinguisher A N G true).toReal) -
    expectPMF (erdosRenyi N) (fun G ↦ (runDistinguisher A N G true).toReal)| ≤ 1 / 4 at hcontra
  have hpos : 3 / 4 ≤ expectPMF (plantedClique N qN hqN0 hqN1)
      (fun G ↦ (runDistinguisher A N G true).toReal) -
    expectPMF (erdosRenyi N) (fun G ↦ (runDistinguisher A N G true).toReal) := by linarith
  have habs : 3 / 4 ≤ |expectPMF (plantedClique N qN hqN0 hqN1)
      (fun G ↦ (runDistinguisher A N G true).toReal) -
    expectPMF (erdosRenyi N) (fun G ↦ (runDistinguisher A N G true).toReal)| :=
    hpos.trans (le_abs_self _)
  linarith

end Amplification

end Papers.arxiv_2505_01990
