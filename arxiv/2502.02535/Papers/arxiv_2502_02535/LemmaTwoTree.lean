module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Papers.arxiv_2502_02535.Model
public import Papers.arxiv_2502_02535.PgfMoments

import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Tree-Coupled Derrida–Retaux Evaluation, Tail Counts, and Uniform Exponential Moment Bounds

This module formalizes the Galton–Watson tree coupling, deterministic generation-$k$ tail count
lower bound, tail-probability decay, and uniform exponential first-moment bound for the
Derrida–Retaux model (`arXiv:2502.02535v1`, Section 3.2, Lemma 2).

1. **Bottom-up Derrida–Retaux tree evaluation**:
   `Papers.arxiv_2502_02535.derridaRetauxTreeEval` evaluates the Derrida–Retaux recurrence
   bottom-up
   over $k$ steps on a pair $(\omega, x)$ of Ulam–Harris configurations (`List ℕ → ℕ`), with shift
   equivariance and product measurability.
2. **Generation-$k$ tail counts and deterministic inequality**:
   `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount` counts alive depth-$k$ vertices
   $u \in L_k(\omega)$ whose initial energy $x(u)$ meets a threshold $t$, satisfying a
   deterministic lower bound on `Papers.arxiv_2502_02535.derridaRetauxTreeEval` at threshold $a k
   + 1$.
3. **Product tree measure bridge**:
   Under `(gwTreeMeasure ν).prod (gwTreeMeasure (derridaRetauxLaw a μ₀ ν n))`, the root evaluation
   has law `Papers.arxiv_2502_02535.derridaRetauxLaw` $a\;\mu_0\;\nu\;(n + k)$, while the tail
   count has
   expectation $(\mathbb{E}[N])^k\,\mathbb{P}(X_n \ge t)$.
4. **Tail decay and uniform exponential first-moment bound**:
   When $Q = 0$, $\mathbb{P}(X_n \ge a k + 1) \le a / ((\mathbb{E}[N] - 1)(\mathbb{E}[N])^k)$
   for all $n, k \in \mathbb{N}$; consequently, for $0 < s < (\mathbb{E}[N])^{1/a}$,
   $j \mapsto j s^j$ is integrable and `Papers.arxiv_2502_02535.pgfFirstMoment` $s\;\mu_n$ is
   uniformly
   bounded in $n$.

## Main declarations

- `Papers.arxiv_2502_02535.derridaRetauxTreeEval`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeEval_zero`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeEval_succ`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeEval_shift`,
  `Papers.arxiv_2502_02535.measurable_derridaRetauxTreeEval`: bottom-up tree evaluation.
- `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_def`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_zero`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_succ`,
  `Papers.arxiv_2502_02535.measurable_derridaRetauxTreeTailCount`,
  `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_le_derridaRetauxTreeEval`: generation-$k$
  tail
  indicator count and deterministic lower bound.
- `Papers.arxiv_2502_02535.gwTreeMeasure_prod_map_root_shift`,
  `Papers.arxiv_2502_02535.hasLaw_derridaRetauxTreeEval`,
  `Papers.arxiv_2502_02535.integral_derridaRetauxTreeTailCount`: product Galton–Watson tree
  bridge.
- `Papers.arxiv_2502_02535.offspringMean_pow_mul_measureReal_Ici_le`,
  `Papers.arxiv_2502_02535.derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero`,
  `integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero`,
  `bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero`:
  tail decay and uniform exponential first-moment bound for $Q = 0$.

## Source correspondence

- `main.tex` (`arXiv:2502.02535v1`), Section 3.2 (Proof of Lemma 2):
  - Unnumbered tree-coupling lower-bound display (line 224):
    `Papers.arxiv_2502_02535.derridaRetauxTreeEval`,
    `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount`,
    `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_le_derridaRetauxTreeEval`.
  - Unnumbered tail-expectation inequality display (line 230):
    `Papers.arxiv_2502_02535.offspringMean_pow_mul_measureReal_Ici_le`.
  - Unnumbered tail-probability bound display (line 235):
    `Papers.arxiv_2502_02535.derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero`.
  - Lemma 2:
    `integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero`,
    `bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. Bottom-up Derrida–Retaux tree evaluation -/

section TreeEval

/-- Bottom-up $k$-step Derrida–Retaux evaluation at Ulam–Harris node $u$ for branching
configuration $\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$, leaf-energy configuration
$x : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$, and tax $a \in \mathbb{N}$. -/
def derridaRetauxTreeEval (a : ℕ) (ω x : List ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, u => x u
  | k + 1, u => (∑ i ∈ Finset.range (ω u), derridaRetauxTreeEval a ω x k (u ++ [i])) - a

/-- At depth $0$, `Papers.arxiv_2502_02535.derridaRetauxTreeEval` evaluates to the leaf energy
$x(u)$. -/
@[simp, grind =]
theorem derridaRetauxTreeEval_zero (a : ℕ) (ω x : List ℕ → ℕ) (u : List ℕ) :
    derridaRetauxTreeEval a ω x 0 u = x u := rfl

/-- Recursive step of `Papers.arxiv_2502_02535.derridaRetauxTreeEval` at depth $k + 1$. -/
@[simp, grind =]
theorem derridaRetauxTreeEval_succ (a : ℕ) (ω x : List ℕ → ℕ) (k : ℕ) (u : List ℕ) :
    derridaRetauxTreeEval a ω x (k + 1) u =
      (∑ i ∈ Finset.range (ω u), derridaRetauxTreeEval a ω x k (u ++ [i])) - a := rfl

/-- Subtree shift equivariance of `Papers.arxiv_2502_02535.derridaRetauxTreeEval`. -/
theorem derridaRetauxTreeEval_shift (a : ℕ) (ω x : List ℕ → ℕ) (k : ℕ) (v u : List ℕ) :
    derridaRetauxTreeEval a ω x k (v ++ u) =
      derridaRetauxTreeEval a (ulamHarrisShift v ω) (ulamHarrisShift v x) k u := by
  induction k generalizing u with
  | zero =>
    rw [derridaRetauxTreeEval_zero, derridaRetauxTreeEval_zero, ulamHarrisShift_apply]
  | succ k ih =>
    rw [derridaRetauxTreeEval_succ, derridaRetauxTreeEval_succ, ulamHarrisShift_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.append_assoc]
    exact ih (u ++ [i])

/-- Product measurability of `Papers.arxiv_2502_02535.derridaRetauxTreeEval` on
$(\mathrm{List}\;\mathbb{N} \to \mathbb{N}) \times (\mathrm{List}\;\mathbb{N} \to \mathbb{N})$. -/
@[fun_prop]
theorem measurable_derridaRetauxTreeEval (a k : ℕ) (u : List ℕ) :
    Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      derridaRetauxTreeEval a p.1 p.2 k u) := by
  induction k generalizing u with
  | zero =>
    change Measurable fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ p.2 u
    exact (measurable_pi_apply u).comp measurable_snd
  | succ k ih =>
    have hsum : Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        ∑ i ∈ Finset.range (p.1 u), derridaRetauxTreeEval a p.1 p.2 k (u ++ [i])) := by
      have h1 : Measurable (fun q : ((List ℕ → ℕ) × (List ℕ → ℕ)) × ℕ ↦
          ∑ i ∈ Finset.range q.2,
            derridaRetauxTreeEval a q.1.1 q.1.2 k (u ++ [i])) :=
        measurable_from_prod_countable_left fun m ↦
          Finset.measurable_sum (Finset.range m) fun i _ ↦ ih (u ++ [i])
      exact h1.comp (measurable_id.prodMk ((measurable_pi_apply u).comp measurable_fst))
    have hsub : Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        (∑ i ∈ Finset.range (p.1 u), derridaRetauxTreeEval a p.1 p.2 k (u ++ [i])) - a) :=
      (measurable_of_countable (fun n : ℕ ↦ n - a)).comp hsum
    simpa only [derridaRetauxTreeEval_succ] using hsub

end TreeEval

/-! ### 2. Generation-k tail count and deterministic inequality -/

section TailCount

/-- Number of alive generation-$k$ Ulam–Harris vertices $u \in L_k(\omega)$ whose leaf energy
satisfies $t \le x(u)$. -/
def derridaRetauxTreeTailCount (t : ℕ) (ω x : List ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ u ∈ ulamHarrisGenFinset ω k, if t ≤ x u then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount`. -/
theorem derridaRetauxTreeTailCount_def (t : ℕ) (ω x : List ℕ → ℕ) (k : ℕ) :
    derridaRetauxTreeTailCount t ω x k =
      ∑ u ∈ ulamHarrisGenFinset ω k, if t ≤ x u then 1 else 0 := rfl

/-- At depth $0$, `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount` is the root indicator
$\mathbf{1}_{\{t \le x([])\}}$. -/
@[simp, grind =]
theorem derridaRetauxTreeTailCount_zero (t : ℕ) (ω x : List ℕ → ℕ) :
    derridaRetauxTreeTailCount t ω x 0 = if t ≤ x [] then 1 else 0 := by
  rw [derridaRetauxTreeTailCount_def, ulamHarrisGenFinset_zero, Finset.sum_singleton]

/-- Top-down decomposition of `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount` across children
of
the root. -/
theorem derridaRetauxTreeTailCount_succ (t : ℕ) (ω x : List ℕ → ℕ) (k : ℕ) :
    derridaRetauxTreeTailCount t ω x (k + 1) =
      ∑ i ∈ Finset.range (ω []),
        derridaRetauxTreeTailCount t (ulamHarrisShift [i] ω) (ulamHarrisShift [i] x) k := by
  rw [derridaRetauxTreeTailCount_def, ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift,
    Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map, derridaRetauxTreeTailCount_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hwi hwj
    rcases hwi with ⟨u, _, rfl⟩
    rcases hwj with ⟨v, _, heq⟩
    exact (List.cons.inj heq).1.symm

/-- Product measurability of `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount` on
$(\mathrm{List}\;\mathbb{N} \to \mathbb{N}) \times (\mathrm{List}\;\mathbb{N} \to \mathbb{N})$. -/
@[fun_prop]
theorem measurable_derridaRetauxTreeTailCount (t k : ℕ) :
    Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      derridaRetauxTreeTailCount t p.1 p.2 k) := by
  induction k with
  | zero =>
    simp_rw [derridaRetauxTreeTailCount_zero]
    exact (measurable_of_countable (fun m : ℕ ↦ if t ≤ m then 1 else 0)).comp
      ((measurable_pi_apply []).comp measurable_snd)
  | succ k ih =>
    simp_rw [derridaRetauxTreeTailCount_succ]
    have h1 : Measurable (fun q : ((List ℕ → ℕ) × (List ℕ → ℕ)) × ℕ ↦
        ∑ i ∈ Finset.range q.2,
          derridaRetauxTreeTailCount t (ulamHarrisShift [i] q.1.1)
            (ulamHarrisShift [i] q.1.2) k) :=
      measurable_from_prod_countable_left fun m ↦
        Finset.measurable_sum (Finset.range m) fun i _ ↦
          ih.comp ((measurable_ulamHarrisShift [i]).prodMap (measurable_ulamHarrisShift [i]))
    exact h1.comp (measurable_id.prodMk ((measurable_pi_apply []).comp measurable_fst))

private lemma add_mul_add_derridaRetauxTreeTailCount_le_derridaRetauxTreeEval
    {a k c : ℕ} {ω x : List ℕ → ℕ}
    (hpos : 1 ≤ derridaRetauxTreeTailCount (a * (k + c) + 1) ω x k) :
    a * c + derridaRetauxTreeTailCount (a * (k + c) + 1) ω x k ≤
      derridaRetauxTreeEval a ω x k [] := by
  induction k generalizing c ω x with
  | zero =>
    rw [Nat.zero_add] at hpos ⊢
    rw [derridaRetauxTreeTailCount_zero] at hpos ⊢
    rw [derridaRetauxTreeEval_zero]
    by_cases hx : a * c + 1 ≤ x []
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte] at hpos
      exact absurd hpos (by decide)
  | succ k ih =>
    let S : ℕ := derridaRetauxTreeTailCount (a * (k + 1 + c) + 1) ω x (k + 1)
    let Si : ℕ → ℕ := fun i ↦
      derridaRetauxTreeTailCount (a * (k + (c + 1)) + 1)
        (ulamHarrisShift [i] ω) (ulamHarrisShift [i] x) k
    have hS : S = ∑ i ∈ Finset.range (ω []), Si i := by
      dsimp [S, Si]
      rw [derridaRetauxTreeTailCount_succ, show k + 1 + c = k + (c + 1) from by omega]
    have hpos' : 1 ≤ ∑ i ∈ Finset.range (ω []), Si i := by
      change 1 ≤ S at hpos
      rwa [← hS]
    have hex : ∃ i₀ ∈ Finset.range (ω []), 1 ≤ Si i₀ := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ i ∈ Finset.range (ω []), Si i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.lt_one_iff.mp (hnone i hi)
      omega
    obtain ⟨i₀, hi₀, hSi₀⟩ := hex
    have hterm : ∀ i ∈ Finset.range (ω []),
        Si i ≤ derridaRetauxTreeEval a ω x k [i] := fun i _ ↦ by
      by_cases hi : 1 ≤ Si i
      · have hih := ih (c := c + 1) (ω := ulamHarrisShift [i] ω) (x := ulamHarrisShift [i] x) hi
        have hshift := derridaRetauxTreeEval_shift a ω x k [i] []
        simp only [List.append_nil] at hshift
        rw [hshift]
        exact le_trans (Nat.le_add_left _ _) hih
      · have h0 : Si i = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hi)
        rw [h0]
        exact Nat.zero_le _
    have hi₀_bound : a * (c + 1) + Si i₀ ≤ derridaRetauxTreeEval a ω x k [i₀] := by
      have hih := ih (c := c + 1) (ω := ulamHarrisShift [i₀] ω) (x := ulamHarrisShift [i₀] x) hSi₀
      have hshift := derridaRetauxTreeEval_shift a ω x k [i₀] []
      simp only [List.append_nil] at hshift
      rwa [hshift]
    have hsum_bound : a * (c + 1) + S ≤
        ∑ i ∈ Finset.range (ω []), derridaRetauxTreeEval a ω x k [i] := by
      rw [hS, ← Finset.add_sum_erase _ Si hi₀, ← Finset.add_sum_erase _ _ hi₀]
      have hrest : ∑ i ∈ (Finset.range (ω [])).erase i₀, Si i ≤
          ∑ i ∈ (Finset.range (ω [])).erase i₀, derridaRetauxTreeEval a ω x k [i] :=
        Finset.sum_le_sum fun i hi ↦ hterm i (Finset.mem_of_mem_erase hi)
      omega
    change a * c + S ≤ derridaRetauxTreeEval a ω x (k + 1) []
    rw [derridaRetauxTreeEval_succ]
    simp only [List.nil_append]
    have hmul : a * (c + 1) = a * c + a := by ring
    omega

/-- Deterministic lower bound on `Papers.arxiv_2502_02535.derridaRetauxTreeEval` in terms of the
generation-$k$ tail count at threshold $a k + 1$. -/
theorem derridaRetauxTreeTailCount_le_derridaRetauxTreeEval (a k : ℕ) (ω x : List ℕ → ℕ) :
    derridaRetauxTreeTailCount (a * k + 1) ω x k ≤ derridaRetauxTreeEval a ω x k [] := by
  by_cases hpos : 1 ≤ derridaRetauxTreeTailCount (a * k + 1) ω x k
  · have h := add_mul_add_derridaRetauxTreeTailCount_le_derridaRetauxTreeEval
      (a := a) (k := k) (c := 0) (ω := ω) (x := x) (by simpa using hpos)
    simpa using h
  · have h0 : derridaRetauxTreeTailCount (a * k + 1) ω x k = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_not_ge hpos)
    rw [h0]
    exact Nat.zero_le _

end TailCount

/-! ### 3. Product Galton–Watson tree measure bridge -/

section ProductTreeBridge

private lemma prod_infinitePi_map_zip {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (A : ℕ → Measure α) (B : ℕ → Measure β)
    [∀ i, IsProbabilityMeasure (A i)] [∀ i, IsProbabilityMeasure (B i)] :
    ((Measure.infinitePi A).prod (Measure.infinitePi B)).map
        (fun fg : (ℕ → α) × (ℕ → β) ↦ fun i : ℕ ↦ (fg.1 i, fg.2 i)) =
      Measure.infinitePi (fun i : ℕ ↦ (A i).prod (B i)) := by
  let ψ : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun fg i ↦ (fg.1 i, fg.2 i)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpre : Set.pi (s : Set ℕ) t =
      s.restrict ⁻¹' (Set.univ.pi fun i : s ↦ t i.1) := by
    ext g
    simp [Set.mem_pi]
  have hcomp : s.restrict ∘ ψ =
      (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘ Prod.map s.restrict s.restrict := by
    ext fg i <;> rfl
  have hm_prod : Measurable (Prod.map (s.restrict : (ℕ → α) → (s → α))
      (s.restrict : (ℕ → β) → (s → β))) :=
    (Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)
  have hmp : ((Measure.pi fun i : s ↦ A i.1).prod (Measure.pi fun i : s ↦ B i.1)).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm =
      Measure.pi (fun i : s ↦ (A i.1).prod (B i.1)) :=
    (measurePreserving_arrowProdEquivProdArrow α β s
      (fun i : s ↦ A i.1) (fun i : s ↦ B i.1)).symm.map_eq
  rw [Measure.map_apply hψ (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _), hpre,
    ← Set.preimage_comp,
    ← Measure.map_apply ((Finset.measurable_restrict s).comp hψ)
      (MeasurableSet.univ_pi fun i ↦ ht i.1),
    hcomp,
    ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable hm_prod,
    ← Measure.map_prod_map (Measure.infinitePi A) (Measure.infinitePi B)
      (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, hmp, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i ↦ ((A i).prod (B i)) (t i)

/-- Root–subtree disintegration of the product Galton–Watson tree measure
$\mathrm{GW}(\nu) \otimes \mathrm{GW}(\mu)$. -/
theorem gwTreeMeasure_prod_map_root_shift (ν μ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ((gwTreeMeasure ν).prod (gwTreeMeasure μ)).map
        (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
          (p.1 [], fun i : ℕ ↦ (ulamHarrisShift [i] p.1, ulamHarrisShift [i] p.2))) =
      ν.prod (Measure.infinitePi (fun _ : ℕ ↦ (gwTreeMeasure ν).prod (gwTreeMeasure μ))) := by
  let φ₁ : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) := fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)
  let φ₂ : (List ℕ → ℕ) → (ℕ → List ℕ → ℕ) := fun x i ↦ ulamHarrisShift [i] x
  let zip : (ℕ → List ℕ → ℕ) × (ℕ → List ℕ → ℕ) → ℕ → (List ℕ → ℕ) × (List ℕ → ℕ) :=
    fun fg i ↦ (fg.1 i, fg.2 i)
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i]
  have hzip : Measurable zip :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hmap_φ₂ : (gwTreeMeasure μ).map φ₂ = Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) := by
    have hcomp : φ₂ = Prod.snd ∘ (fun x : List ℕ → ℕ ↦ (x [], fun i ↦ ulamHarrisShift [i] x)) :=
      rfl
    have hm : Measurable (fun x : List ℕ → ℕ ↦ (x [], fun i ↦ ulamHarrisShift [i] x)) :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
    rw [hcomp, ← Measure.map_map measurable_snd hm, gwTreeMeasure_map_root_shift μ,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hfactor :
      (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        (p.1 [], fun i : ℕ ↦ (ulamHarrisShift [i] p.1, ulamHarrisShift [i] p.2))) =
      (Prod.map id zip) ∘ (MeasurableEquiv.prodAssoc ∘ Prod.map φ₁ φ₂) := by
    ext p <;> rfl
  rw [hfactor, ← Measure.map_map (measurable_id.prodMap hzip)
      (MeasurableEquiv.prodAssoc.measurable.comp (hφ₁.prodMap hφ₂)),
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hφ₁.prodMap hφ₂),
    ← Measure.map_prod_map (gwTreeMeasure ν) (gwTreeMeasure μ) hφ₁ hφ₂,
    gwTreeMeasure_map_root_shift ν, hmap_φ₂, Measure.prodAssoc_prod,
    ← Measure.map_prod_map ν _ measurable_id hzip, Measure.map_id,
    prod_infinitePi_map_zip]

/-- Tree-coupled distributional identity: under $\mathrm{GW}(\nu) \otimes \mathrm{GW}(\mu_n)$, the
root value of `Papers.arxiv_2502_02535.derridaRetauxTreeEval` at depth $k$ has law
`Papers.arxiv_2502_02535.derridaRetauxLaw` $a\;\mu_0\;\nu\;(n + k)$. -/
theorem hasLaw_derridaRetauxTreeEval (a n k : ℕ) (μ₀ ν : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ₀] :
    HasLaw (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ derridaRetauxTreeEval a p.1 p.2 k [])
      (derridaRetauxLaw a μ₀ ν (n + k))
      ((gwTreeMeasure ν).prod (gwTreeMeasure (derridaRetauxLaw a μ₀ ν n))) := by
  refine ⟨(measurable_derridaRetauxTreeEval a k []).aemeasurable, ?_⟩
  induction k with
  | zero =>
    rw [Nat.add_zero]
    have hfn : (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ derridaRetauxTreeEval a p.1 p.2 0 []) =
        (fun x : List ℕ → ℕ ↦ x []) ∘ Prod.snd := rfl
    rw [hfn, ← Measure.map_map (measurable_pi_apply []) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, gwTreeMeasure_map_eval]
  | succ k ih =>
    have h1 : Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        (p.1 [], fun i : ℕ ↦ (ulamHarrisShift [i] p.1, ulamHarrisShift [i] p.2))) :=
      (measurable_pi_apply []).comp measurable_fst |>.prodMk
        (measurable_pi_iff.mpr fun i ↦
          ((measurable_ulamHarrisShift [i]).comp measurable_fst).prodMk
            ((measurable_ulamHarrisShift [i]).comp measurable_snd))
    let evalK : ((List ℕ → ℕ) × (List ℕ → ℕ)) → ℕ :=
      fun q ↦ derridaRetauxTreeEval a q.1 q.2 k []
    have hevalK : Measurable evalK := measurable_derridaRetauxTreeEval a k []
    have h2 : Measurable (fun (g : ℕ → (List ℕ → ℕ) × (List ℕ → ℕ)) (i : ℕ) ↦ evalK (g i)) :=
      measurable_pi_iff.mpr fun i ↦ hevalK.comp (measurable_pi_apply i)
    have h3 : Measurable (fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) :=
      measurable_from_prod_countable_right fun m ↦
        Finset.measurable_sum (Finset.range m) fun i _ ↦ measurable_pi_apply i
    have h4 : Measurable (fun m : ℕ ↦ m - a) := measurable_of_countable _
    have hcomp : (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
          derridaRetauxTreeEval a p.1 p.2 (k + 1) []) =
        (fun m : ℕ ↦ m - a) ∘ ((fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) ∘
          (Prod.map id (fun g i ↦ evalK (g i)) ∘
            fun p ↦ (p.1 [], fun i : ℕ ↦ (ulamHarrisShift [i] p.1, ulamHarrisShift [i] p.2)))) := by
      funext p
      simp only [Function.comp_apply, Prod.map_apply, id_eq, evalK]
      rw [derridaRetauxTreeEval_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsh := derridaRetauxTreeEval_shift a p.1 p.2 k [i] []
      simpa only [List.nil_append, List.append_nil] using hsh
    rw [hcomp, ← Measure.map_map h4 (h3.comp ((measurable_id.prodMap h2).comp h1)),
      ← Measure.map_map h3 ((measurable_id.prodMap h2).comp h1),
      ← Measure.map_map (measurable_id.prodMap h2) h1,
      gwTreeMeasure_prod_map_root_shift ν (derridaRetauxLaw a μ₀ ν n),
      ← Measure.map_prod_map ν _ measurable_id h2, Measure.map_id,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ (gwTreeMeasure ν).prod
        (gwTreeMeasure (derridaRetauxLaw a μ₀ ν n))) (f := fun _ q ↦ evalK q) (fun _ ↦ hevalK),
      ih, Measure.map_sum_range_prod_infinitePi, ← compoundRandomSumMeasure_def,
      ← derridaRetauxStep_def, ← derridaRetauxLaw_succ, Nat.add_assoc]

private lemma lintegral_derridaRetauxTreeTailCount (t k : ℕ) (ν μ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ∫⁻ p : (List ℕ → ℕ) × (List ℕ → ℕ), (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ≥0∞)
        ∂((gwTreeMeasure ν).prod (gwTreeMeasure μ)) =
      (∫⁻ z : ℕ, (z : ℝ≥0∞) ∂(gwDescendantMeasure ν k)) * μ (Set.Ici t) := by
  have hm_count : Measurable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
      (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_derridaRetauxTreeTailCount t k)
  rw [lintegral_prod _ hm_count.aemeasurable]
  have hinner : ∀ ω : List ℕ → ℕ,
      (∫⁻ x : List ℕ → ℕ, (derridaRetauxTreeTailCount t ω x k : ℝ≥0∞) ∂(gwTreeMeasure μ)) =
        (ulamHarrisGenSize ω k : ℝ≥0∞) * μ (Set.Ici t) := fun ω ↦ by
    let g : List ℕ → (List ℕ → ℕ) → ℝ≥0∞ :=
      fun u x ↦ (Set.Ici t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x u)
    have hsum : (fun x : List ℕ → ℕ ↦ (derridaRetauxTreeTailCount t ω x k : ℝ≥0∞)) =
        fun x ↦ ∑ u ∈ ulamHarrisGenFinset ω k, g u x := by
      funext x
      rw [derridaRetauxTreeTailCount_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hxu : t ≤ x u
      · simp [g, hxu]
      · simp [g, hxu]
    rw [hsum, lintegral_finsetSum (f := g) _ fun u _ ↦
        (measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply u)]
    have hterm : ∀ u : List ℕ,
        ∫⁻ x : List ℕ → ℕ, g u x ∂(gwTreeMeasure μ) = μ (Set.Ici t) := fun u ↦ by
      rw [← lintegral_map (measurable_const.indicator measurableSet_Ici) (measurable_pi_apply u),
        gwTreeMeasure_map_eval μ u, lintegral_indicator measurableSet_Ici, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, ← ulamHarrisGenSize_apply]
  simp_rw [hinner]
  have hmeas_gen : Measurable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_ulamHarrisGenSize k)
  rw [lintegral_mul_const _ hmeas_gen,
    ← lintegral_map (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
      (measurable_ulamHarrisGenSize k),
    gwTreeMeasure_map_ulamHarrisGenSize ν k]

private lemma integrable_derridaRetauxTreeTailCount (t k : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] :
    Integrable (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ))
      ((gwTreeMeasure ν).prod (gwTreeMeasure μ)) := by
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_derridaRetauxTreeTailCount t k)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦
        ‖(derridaRetauxTreeTailCount t p.1 p.2 k : ℝ)‖ₑ) =
      fun p ↦ (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ≥0∞) := by
    funext p
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [heq, lintegral_derridaRetauxTreeTailCount]
  have hdesc : HasFiniteOffspringMean (gwDescendantMeasure ν k) := inferInstance
  have hlt1 : (∫⁻ z : ℕ, (z : ℝ≥0∞) ∂(gwDescendantMeasure ν k)) < ⊤ := by
    have hfi := hdesc.integrable_natCast.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfi
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_natCast] using hfi
  exact ENNReal.mul_lt_top hlt1 (measure_lt_top μ (Set.Ici t))

/-- Expectation of `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount` under the product
Galton–Watson
tree measure: $\mathbb{E}[S_k] = (\mathbb{E}[N])^k\,\mu([t, \infty))$. -/
theorem integral_derridaRetauxTreeTailCount (t k : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] :
    ∫ p : (List ℕ → ℕ) × (List ℕ → ℕ), (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ)
        ∂((gwTreeMeasure ν).prod (gwTreeMeasure μ)) =
      (offspringMean ν) ^ k * μ.real (Set.Ici t) := by
  have hnn : 0 ≤ᵐ[(gwTreeMeasure ν).prod (gwTreeMeasure μ)]
      fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ (derridaRetauxTreeTailCount t p.1 p.2 k : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_derridaRetauxTreeTailCount t k)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [lintegral_derridaRetauxTreeTailCount, ENNReal.toReal_mul]
  have hdesc : HasFiniteOffspringMean (gwDescendantMeasure ν k) := inferInstance
  have hmean : (∫⁻ z : ℕ, (z : ℝ≥0∞) ∂(gwDescendantMeasure ν k)).toReal =
      offspringMean (gwDescendantMeasure ν k) := by
    rw [offspringMean_def, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
  rw [hmean, offspringMean_gwDescendantMeasure ν k, measureReal_def]

end ProductTreeBridge

/-! ### 4. Tail decay and uniform exponential first-moment bound for Q = 0 -/

section LemmaTwo

/-- Branching tail-expectation inequality: for all $n, k \in \mathbb{N}$,
$(\mathbb{E}[N])^k\,\mathbb{P}(X_n \ge a k + 1) \le \mathbb{E}[X_{n+k}]$. -/
theorem offspringMean_pow_mul_measureReal_Ici_le (a n k : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ₀] :
    (offspringMean ν) ^ k * (derridaRetauxLaw a μ₀ ν n).real (Set.Ici (a * k + 1)) ≤
      offspringMean (derridaRetauxLaw a μ₀ ν (n + k)) := by
  let P : Measure ((List ℕ → ℕ) × (List ℕ → ℕ)) :=
    (gwTreeMeasure ν).prod (gwTreeMeasure (derridaRetauxLaw a μ₀ ν n))
  have hlaw := hasLaw_derridaRetauxTreeEval a n k μ₀ ν
  have hint_eval : Integrable
      (fun p : (List ℕ → ℕ) × (List ℕ → ℕ) ↦ (derridaRetauxTreeEval a p.1 p.2 k [] : ℝ)) P := by
    have hmean : HasFiniteOffspringMean (derridaRetauxLaw a μ₀ ν (n + k)) := inferInstance
    rw [← hlaw.map_eq] at hmean
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hlaw.aemeasurable).mp hmean.integrable_natCast
  have hmean_eq : offspringMean (derridaRetauxLaw a μ₀ ν (n + k)) =
      ∫ p : (List ℕ → ℕ) × (List ℕ → ℕ), (derridaRetauxTreeEval a p.1 p.2 k [] : ℝ) ∂P := by
    rw [offspringMean_def, ← hlaw.map_eq,
      integral_map hlaw.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rw [← integral_derridaRetauxTreeTailCount (a * k + 1) k ν (derridaRetauxLaw a μ₀ ν n),
    hmean_eq]
  refine integral_mono
    (integrable_derridaRetauxTreeTailCount (a * k + 1) k ν (derridaRetauxLaw a μ₀ ν n))
    hint_eval fun p ↦ ?_
  exact Nat.cast_le.mpr (derridaRetauxTreeTailCount_le_derridaRetauxTreeEval a k p.1 p.2)

/-- When $Q = 0$, every step $n \in \mathbb{N}$ and $k \in \mathbb{N}$ satisfies
$\mathbb{P}(X_n \ge a k + 1) \le a / ((\mathbb{E}[N] - 1)(\mathbb{E}[N])^k)$. -/
theorem derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0) (n k : ℕ) :
    (derridaRetauxLaw a μ₀ ν n).real (Set.Ici (a * k + 1)) ≤
      (a : ℝ) / ((offspringMean ν - 1) * (offspringMean ν) ^ k) := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm_pos : 0 < offspringMean ν := by linarith
  have hpow_pos : 0 < (offspringMean ν) ^ k := pow_pos hm_pos k
  have htail := offspringMean_pow_mul_measureReal_Ici_le a n k μ₀ ν
  have hmean := offspringMean_derridaRetauxLaw_le_of_derridaRetauxFreeEnergy_eq_zero
    a μ₀ ν hν0 hν1 hQ (n + k)
  have hle : (offspringMean ν) ^ k * (derridaRetauxLaw a μ₀ ν n).real (Set.Ici (a * k + 1)) ≤
      (a : ℝ) / (offspringMean ν - 1) := htail.trans hmean
  calc
    (derridaRetauxLaw a μ₀ ν n).real (Set.Ici (a * k + 1))
        ≤ ((a : ℝ) / (offspringMean ν - 1)) / (offspringMean ν) ^ k :=
          (le_div_iff₀' hpow_pos).mpr hle
    _ = (a : ℝ) / ((offspringMean ν - 1) * (offspringMean ν) ^ k) := by
          rw [div_div]

private lemma measureReal_finset_eq_sum_singleton (ρ : Measure ℕ) [IsFiniteMeasure ρ]
    (I : Finset ℕ) :
    ρ.real (I : Set ℕ) = ∑ j ∈ I, ρ.real {j} := by
  have hset : (I : Set ℕ) = ⋃ j ∈ I, ({j} : Set ℕ) := by
    ext j
    simp
  have hdisj : (I : Set ℕ).PairwiseDisjoint fun j : ℕ ↦ ({j} : Set ℕ) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
  rw [measureReal_def, hset, measure_biUnion_finset hdisj (fun j _ ↦ measurableSet_singleton j),
    ENNReal.toReal_sum fun j _ ↦ measure_ne_top ρ {j}]
  rfl

private lemma finset_sum_derridaRetauxLaw_le_of_one_le (a : ℕ) (ha : 0 < a) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0) {s : ℝ} (hs1 : 1 ≤ s)
    (hs : s < (offspringMean ν) ^ (1 / (a : ℝ))) (n : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, (derridaRetauxLaw a μ₀ ν n).real {j} * ((j : ℝ) * s ^ j) ≤
      ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) *
        ∑' m : ℕ, ((m : ℝ) + 1) * (s ^ a / offspringMean ν) ^ m := by
  let ρ : Measure ℕ := derridaRetauxLaw a μ₀ ν n
  let r : ℝ := s ^ a / offspringMean ν
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm_pos : 0 < offspringMean ν := by linarith
  have hm1_pos : 0 < offspringMean ν - 1 := sub_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hs_pow_lt : s ^ a < offspringMean ν := by
    calc
      s ^ a = s ^ (a : ℝ) := (Real.rpow_natCast s a).symm
      _ < ((offspringMean ν) ^ (1 / (a : ℝ))) ^ (a : ℝ) :=
          Real.rpow_lt_rpow hs0 hs ha_pos
      _ = offspringMean ν := by
          rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel ha_pos.ne', Real.rpow_one]
  have hr_nn : 0 ≤ r := div_nonneg (pow_nonneg hs0 a) hm_pos.le
  have hr_lt : r < 1 := (div_lt_one hm_pos).mpr hs_pow_lt
  have hnorm_r : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr_nn] using hr_lt
  have hsum_m : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_r
    have h2 : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_nn hr_lt
    have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) =
        fun m : ℕ ↦ (m : ℝ) * r ^ m + r ^ m := by
      funext m
      ring
    rw [heq]
    exact h1.add h2
  let M : ℕ := S.sup id + 1
  have hS_sub : S ⊆ insert 0 (Finset.Icc 1 (a * M)) := fun j hj ↦ by
    cases j with
    | zero => exact Finset.mem_insert_self 0 _
    | succ k =>
      refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, ?_⟩)
      have hleM : k + 1 ≤ M := (Finset.le_sup (f := id) hj).trans (Nat.le_succ _)
      calc
        k + 1 ≤ 1 * M := by simpa using hleM
        _ ≤ a * M := Nat.mul_le_mul_right M ha
  have hpart_sub : Finset.Icc 1 (a * M) ⊆
      (Finset.range M).biUnion fun m ↦ Finset.Icc (a * m + 1) (a * (m + 1)) := fun j hj ↦ by
    obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    let m : ℕ := (j - 1) / a
    have hm_mul : a * m ≤ j - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (j - 1) a
    have hm_succ : j - 1 < a * (m + 1) := by
      exact Nat.lt_mul_div_succ (j - 1) ha
    have hm_lt : m < M := by
      refine Nat.lt_of_mul_lt_mul_left (a := a) ?_
      omega
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint
      fun m ↦ Finset.Icc (a * m + 1) (a * (m + 1)) := fun m₁ _ m₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    obtain ⟨hm1_lo, hm1_hi⟩ := Finset.mem_Icc.mp hj₁
    obtain ⟨hm2_lo, hm2_hi⟩ := Finset.mem_Icc.mp hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a * (m₁ + 1) ≤ a * m₂ := Nat.mul_le_mul_left a hlt
      omega
    · have : a * (m₂ + 1) ≤ a * m₁ := Nat.mul_le_mul_left a hgt
      omega
  have hterm_nn : ∀ j : ℕ, 0 ≤ ρ.real {j} * ((j : ℝ) * s ^ j) := fun j ↦
    mul_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hs0 j))
  have hblock : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc (a * m + 1) (a * (m + 1)), ρ.real {j} * ((j : ℝ) * s ^ j) ≤
        ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) * (((m : ℝ) + 1) * r ^ m) := fun m ↦ by
    have hle1 : ∑ j ∈ Finset.Icc (a * m + 1) (a * (m + 1)), ρ.real {j} * ((j : ℝ) * s ^ j) ≤
        ∑ j ∈ Finset.Icc (a * m + 1) (a * (m + 1)),
          ρ.real {j} * ((a : ℝ) * ((m : ℝ) + 1) * s ^ (a * (m + 1))) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_hi : j ≤ a * (m + 1) := (Finset.mem_Icc.mp hj).2
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hcast : (j : ℝ) ≤ (a : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hj_hi
      have hpow : s ^ j ≤ s ^ (a * (m + 1)) := pow_le_pow_right₀ hs1 hj_hi
      exact mul_le_mul hcast hpow (pow_nonneg hs0 j) (by positivity)
    rw [← Finset.sum_mul, ← measureReal_finset_eq_sum_singleton] at hle1
    have hsub_set : (Finset.Icc (a * m + 1) (a * (m + 1)) : Set ℕ) ⊆ Set.Ici (a * m + 1) :=
      fun j hj ↦ (Finset.mem_Icc.mp hj).1
    have htail := (measureReal_mono hsub_set (measure_ne_top ρ _)).trans
      (derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero
        a μ₀ ν hν0 hν1 hQ n m)
    have hmul := mul_le_mul_of_nonneg_right htail (by positivity :
      0 ≤ (a : ℝ) * ((m : ℝ) + 1) * s ^ (a * (m + 1)))
    have halg : (a : ℝ) / ((offspringMean ν - 1) * (offspringMean ν) ^ m) *
          ((a : ℝ) * ((m : ℝ) + 1) * s ^ (a * (m + 1))) =
        ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) * (((m : ℝ) + 1) * r ^ m) := by
      have hm_pow_ne : (offspringMean ν) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
      rw [show a * (m + 1) = a * m + a from by ring, pow_add, pow_mul]
      dsimp [r]
      rw [div_pow]
      field_simp [hm1_pos.ne', hm_pow_ne]
    exact hle1.trans (hmul.trans_eq halg)
  calc
    ∑ j ∈ S, ρ.real {j} * ((j : ℝ) * s ^ j)
        ≤ ∑ j ∈ insert 0 (Finset.Icc 1 (a * M)), ρ.real {j} * ((j : ℝ) * s ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦ hterm_nn j
    _ = ∑ j ∈ Finset.Icc 1 (a * M), ρ.real {j} * ((j : ℝ) * s ^ j) := by
          rw [Finset.sum_insert (by simp)]
          simp
    _ ≤ ∑ j ∈ (Finset.range M).biUnion (fun m ↦ Finset.Icc (a * m + 1) (a * (m + 1))),
          ρ.real {j} * ((j : ℝ) * s ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart_sub fun j _ _ ↦ hterm_nn j
    _ = ∑ m ∈ Finset.range M,
          ∑ j ∈ Finset.Icc (a * m + 1) (a * (m + 1)), ρ.real {j} * ((j : ℝ) * s ^ j) :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.range M,
          ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) * (((m : ℝ) + 1) * r ^ m) :=
          Finset.sum_le_sum fun m _ ↦ hblock m
    _ = ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) *
          ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * r ^ m :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) *
          ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by
          refine mul_le_mul_of_nonneg_left
            (hsum_m.sum_le_tsum (Finset.range M) fun m _ ↦ by positivity) (by positivity)

/-- When $Q = 0$ and $0 < s < (\mathbb{E}[N])^{1/a}$, the weighted exponential function
$j \mapsto j s^j$ is integrable with respect to `Papers.arxiv_2502_02535.derridaRetauxLaw`
$a\;\mu_0\;\nu\;n$ for every $n \in \mathbb{N}$. -/
theorem integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0) {s : ℝ} (hs0 : 0 < s)
    (hs : s < (offspringMean ν) ^ (1 / (a : ℝ))) (n : ℕ) :
    Integrable (fun j : ℕ ↦ (j : ℝ) * s ^ j) (derridaRetauxLaw a μ₀ ν n) := by
  have hs_nn : 0 ≤ s := hs0.le
  rcases le_or_gt s 1 with hs1 | hs1
  · have hmean : HasFiniteOffspringMean (derridaRetauxLaw a μ₀ ν n) := inferInstance
    refine hmean.integrable_natCast.mono' (by fun_prop) (Eventually.of_forall fun j ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hs_nn j))]
    exact mul_le_of_le_one_right (Nat.cast_nonneg j) (pow_le_one₀ hs_nn hs1)
  · let ρ : Measure ℕ := derridaRetauxLaw a μ₀ ν n
    have hsumm : Summable (fun j : ℕ ↦
        (ρ {j}).toReal * ‖(j : ℝ) * s ^ j‖) := by
      refine summable_of_sum_le
        (c := ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) *
          ∑' m : ℕ, ((m : ℝ) + 1) * (s ^ a / offspringMean ν) ^ m)
        (fun j ↦ by positivity) fun S ↦ ?_
      have hnorm : ∀ j : ℕ, (ρ {j}).toReal * ‖(j : ℝ) * s ^ j‖ =
          ρ.real {j} * ((j : ℝ) * s ^ j) := fun j ↦ by
        rw [measureReal_def, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j)
          (pow_nonneg hs_nn j))]
      simp_rw [hnorm]
      exact finset_sum_derridaRetauxLaw_le_of_one_le a ha μ₀ ν hν0 hν1 hQ hs1.le hs n S
    rw [← Measure.sum_smul_dirac (derridaRetauxLaw a μ₀ ν n)]
    exact integrable_sum_dirac (fun j ↦ measure_ne_top ρ {j}) hsumm

/-- When $Q = 0$ and $0 < s < (\mathbb{E}[N])^{1/a}$, the exponential first moment
$n \mapsto \mathbb{E}[X_n s^{X_n}]$ is uniformly bounded above in $n$. -/
theorem bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ)
    (ha : 0 < a) (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0) {s : ℝ} (hs0 : 0 < s)
    (hs : s < (offspringMean ν) ^ (1 / (a : ℝ))) :
    BddAbove (Set.range fun n : ℕ ↦ pgfFirstMoment s (derridaRetauxLaw a μ₀ ν n)) := by
  have hs_nn : 0 ≤ s := hs0.le
  rcases le_or_gt s 1 with hs1 | hs1
  · refine ⟨(a : ℝ) / (offspringMean ν - 1), Set.forall_mem_range.mpr fun n ↦ ?_⟩
    have hint := integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero
      a ha μ₀ ν hν0 hν1 hQ hs0 hs n
    have hmean : HasFiniteOffspringMean (derridaRetauxLaw a μ₀ ν n) := inferInstance
    rw [pgfFirstMoment_def]
    calc
      ∫ j : ℕ, (j : ℝ) * s ^ j ∂(derridaRetauxLaw a μ₀ ν n)
          ≤ ∫ j : ℕ, (j : ℝ) ∂(derridaRetauxLaw a μ₀ ν n) :=
            integral_mono hint hmean.integrable_natCast fun j ↦
              mul_le_of_le_one_right (Nat.cast_nonneg j) (pow_le_one₀ hs_nn hs1)
      _ = offspringMean (derridaRetauxLaw a μ₀ ν n) := (offspringMean_def _).symm
      _ ≤ (a : ℝ) / (offspringMean ν - 1) :=
            offspringMean_derridaRetauxLaw_le_of_derridaRetauxFreeEnergy_eq_zero
              a μ₀ ν hν0 hν1 hQ n
  · let C : ℝ := ((a : ℝ) ^ 2 * s ^ a / (offspringMean ν - 1)) *
      ∑' m : ℕ, ((m : ℝ) + 1) * (s ^ a / offspringMean ν) ^ m
    refine ⟨C, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    have hint := integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero
      a ha μ₀ ν hν0 hν1 hQ hs0 hs n
    have hsumm : Summable (fun j : ℕ ↦
        (derridaRetauxLaw a μ₀ ν n).real {j} * ((j : ℝ) * s ^ j)) := by
      simpa [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs_nn _))] using
        summable_measureReal_mul_norm_of_integrable hint
    rw [pgfFirstMoment_def, integral_countable hint]
    simp only [smul_eq_mul]
    exact hsumm.tsum_le_of_sum_le fun S ↦
      finset_sum_derridaRetauxLaw_le_of_one_le a ha μ₀ ν hν0 hν1 hQ hs1.le hs n S

end LemmaTwo

end Papers.arxiv_2502_02535
