module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Random Acyclic Digraph Model $G_{n,p}$ and the Simon–Crippa–Collenberg Distribution

This module formalizes the $G_{n,p}$ random acyclic digraph model on `Fin n` studied by Simon,
Crippa, and Collenberg (1993) and its exact distribution, moments, generating functions, and
cumulant shift-reflection laws used in Agarwal--Bhoria--Eyyunni--Maji--Wakhare (`ABEMW1.tex`):

1. **Random acyclic digraph model $G_{n,p}$**: `Digraph.UpperPair n`, the universally acyclic
   realization `Digraph.upperToDigraph`, the adjacency-comap measurable space on `Digraph`, and
   `Digraph.acyclicBinomialDigraph n p` pushing forward independent `Bernoulli(p)` edge indicators,
   with almost-sure acyclicity and singleton point-mass formulas.
2. **Reachable vertex set and $\gamma_n^*(1)$**: `Digraph.reachableFinset`,
   `Digraph.reachableCard`, `Digraph.gammaStarNat` ($\gamma_n^*(1)$), `Digraph.gammaStar`,
   `Digraph.shiftedGammaStar` ($Z_n = n - \gamma_n^*(1)$), bounds $1 \le \gamma_n^*(1) \le n$, and
   entire exponential-integrability domains.
3. **Simon–Crippa–Collenberg distribution**: `Digraph.sccProb n q h` for $q = 1 - p$, its
   recurrence (`Digraph.sccProb_recurrence`), and
   `Digraph.acyclicBinomialDigraph_real_gammaStarNat_eq` via
   `MeasureTheory.measurePreserving_piEquivPiSubtypeProd`.
4. **Moment, MGF, and cumulant formulas**: finite-sum formulas for `ProbabilityTheory.moment`,
   `ProbabilityTheory.mgf`, and `ProbabilityTheory.complexMGF` of $\gamma_n^*(1)$ and $Z_n$ over
   $1 \le h \le n$, plus `Digraph.cumulant_shiftedGammaStar_of_two_le` and
   `Digraph.cumulant_shiftedGammaStar_one`.

## Main declarations

* `Digraph.UpperPair`, `Digraph.upperToDigraph`, `Digraph.upperToDigraph_def`,
  `Digraph.upperToDigraph_adj`, `Digraph.upperToDigraph_injective`,
  `Digraph.isAcyclic_upperToDigraph`, `Digraph.card_upperPair`.
* `Digraph.instMeasurableSpaceDigraph`, `Digraph.instMeasurableSingletonClassDigraph`,
  `Digraph.measurable_adj`, `Digraph.measurable_iff_adj`, `Digraph.measurable_upperToDigraph`.
* `Digraph.acyclicBinomialDigraph`, `Digraph.acyclicBinomialDigraph_def`,
  `Digraph.instIsProbabilityMeasureAcyclicBinomialDigraph`,
  `Digraph.ae_isAcyclic_acyclicBinomialDigraph`,
  `Digraph.acyclicBinomialDigraph_singleton_upperToDigraph`,
  `Digraph.acyclicBinomialDigraph_singleton`, `Digraph.acyclicBinomialDigraph_real_singleton`,
  `Digraph.acyclicBinomialDigraph_singleton_of_not_upper`.
* `Digraph.reachableFinset`, `Digraph.reachableFinset_def`, `Digraph.mem_reachableFinset_iff`,
  `Digraph.self_mem_reachableFinset`, `Digraph.reachableCard`, `Digraph.reachableCard_def`,
  `Digraph.gammaStarNat`, `Digraph.gammaStarNat_def`, `Digraph.gammaStar`,
  `Digraph.gammaStar_def`, `Digraph.shiftedGammaStar`, `Digraph.shiftedGammaStar_def`,
  `Digraph.one_le_gammaStarNat`, `Digraph.gammaStarNat_le`,
  `Digraph.integrableExpSet_gammaStar_eq_univ`,
  `Digraph.zero_mem_interior_integrableExpSet_gammaStar`,
  `Digraph.integrableExpSet_shiftedGammaStar_eq_univ`,
  `Digraph.zero_mem_interior_integrableExpSet_shiftedGammaStar`.
* `Digraph.sccProb`, `Digraph.sccProb_def`, `Digraph.sccProb_zero_left`,
  `Digraph.sccProb_zero_right`, `Digraph.sccProb_eq_zero_of_lt`,
  `Digraph.sccProb_eq_zero_of_gt`, `Digraph.sccProb_one_one`, `Digraph.sccProb_recurrence`,
  `Digraph.acyclicBinomialDigraph_real_gammaStarNat_eq`.
* `Digraph.moment_gammaStar_eq_sum`, `Digraph.mgf_gammaStar_eq_sum`,
  `Digraph.moment_shiftedGammaStar_eq_sum`, `Digraph.mgf_shiftedGammaStar_eq_sum`,
  `Digraph.complexMGF_shiftedGammaStar_eq_sum`, `Digraph.cumulant_shiftedGammaStar_of_two_le`,
  `Digraph.cumulant_shiftedGammaStar_one`, `Digraph.acyclicBinomialDigraph_two_witness`.

## Source correspondence

* `ABEMW1.tex`:
  - Introduction $G_{n,p}$ model &
    `\label{probability function define by Simon, Crippa, and Collenberg}`:
    `Digraph.UpperPair`, `Digraph.upperToDigraph`, `Digraph.isAcyclic_upperToDigraph`,
    `Digraph.acyclicBinomialDigraph`, `Digraph.gammaStarNat`, `Digraph.sccProb`,
    `Digraph.acyclicBinomialDigraph_real_gammaStarNat_eq`.
  - Section `\label{general case}` shifted $Z_n = n - \gamma_n^*(1)$, moments, MGF, cumulants:
    `Digraph.shiftedGammaStar`, `Digraph.moment_gammaStar_eq_sum`, `Digraph.mgf_gammaStar_eq_sum`,
    `Digraph.moment_shiftedGammaStar_eq_sum`, `Digraph.complexMGF_shiftedGammaStar_eq_sum`,
    `Digraph.cumulant_shiftedGammaStar_of_two_le`, `Digraph.cumulant_shiftedGammaStar_one`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Relation
open scoped ENNReal Finset unitInterval

namespace Papers.arxiv_2501_15869

namespace Digraph

/-! ### Part 1: Upper-triangular $G_{n,p}$ random acyclic digraph model -/

section Model

/-- Strictly ordered vertex pairs `(i, j)` in `Fin n` with `i < j`. -/
abbrev UpperPair (n : ℕ) : Type := {e : Fin n × Fin n // e.1 < e.2}

/-- Cardinality of `Digraph.UpperPair n`: there are $\binom{n}{2}$ strictly ordered pairs. -/
theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  let eEquiv : UpperPair n ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun e ↦ ⟨e.1.2, ⟨e.1.1.val, e.2⟩⟩
      invFun := fun p ↦ ⟨(⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩, p.1), p.2.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id, Nat.choose_two_right]

/-- The digraph on `Fin n` determined by edge indicators on `UpperPair n`, having an arc `i → j`
precisely when `i < j` and the indicator at `(i, j)` is `true`. -/
def upperToDigraph {n : ℕ} (ω : UpperPair n → Bool) : Digraph (Fin n) where
  Adj i j := ∃ h : i < j, ω ⟨(i, j), h⟩ = true

/-- Definitional unfolding of `Digraph.upperToDigraph`. -/
theorem upperToDigraph_def {n : ℕ} (ω : UpperPair n → Bool) :
    upperToDigraph ω = ⟨fun i j ↦ ∃ h : i < j, ω ⟨(i, j), h⟩ = true⟩ := rfl

/-- Adjacency characterization for `Digraph.upperToDigraph`. -/
@[simp, grind =]
theorem upperToDigraph_adj {n : ℕ} (ω : UpperPair n → Bool) (i j : Fin n) :
    (upperToDigraph ω).Adj i j ↔ ∃ h : i < j, ω ⟨(i, j), h⟩ = true := .rfl

/-- `Digraph.upperToDigraph` is injective on `UpperPair n → Bool`. -/
theorem upperToDigraph_injective {n : ℕ} : Function.Injective (upperToDigraph (n := n)) := by
  intro ω₁ ω₂ h; funext ⟨⟨i, j⟩, hij⟩
  have hadj : (upperToDigraph ω₁).Adj i j ↔ (upperToDigraph ω₂).Adj i j := by rw [h]
  simp only [upperToDigraph_adj, hij, exists_true_left] at hadj
  exact Bool.eq_iff_iff.mpr hadj

/-- Every digraph `Digraph.upperToDigraph ω` is acyclic. -/
theorem isAcyclic_upperToDigraph {n : ℕ} (ω : UpperPair n → Bool) :
    (upperToDigraph ω).IsAcyclic := by
  rw [_root_.Digraph.isAcyclic_iff]
  have hlt : ∀ {u v : Fin n}, TransGen (upperToDigraph ω).Adj u v → u < v := by
    intro u v huv; induction huv with
    | single hadj => exact hadj.1
    | tail _ hadj ih => exact ih.trans hadj.1
  exact fun v hv ↦ lt_irrefl v (hlt hv)

/-- Canonical measurable space on `Digraph V`, pulled back along `Digraph.Adj`. -/
scoped instance instMeasurableSpaceDigraph {V : Type*} : MeasurableSpace (Digraph V) :=
  .comap Digraph.Adj inferInstance

/-- Adjacency at a fixed vertex pair is measurable on `Digraph V`. -/
@[fun_prop] theorem measurable_adj {V : Type*} :
    Measurable (Digraph.Adj : Digraph V → V → V → Prop) := comap_measurable _

/-- A map into `Digraph V` is measurable iff each coordinate adjacency predicate is measurable. -/
theorem measurable_iff_adj {V Ω : Type*} [MeasurableSpace Ω] {f : Ω → Digraph V} :
    Measurable f ↔ ∀ u v, Measurable fun ω ↦ (f ω).Adj u v := by
  simp [measurable_comap_iff, measurable_pi_iff]

/-- On any countable vertex type `V`, singletons in `Digraph V` are measurable. -/
scoped instance instMeasurableSingletonClassDigraph {V : Type*} [Countable V] :
    MeasurableSingletonClass (Digraph V) where
  measurableSet_singleton D₀ := by
    have hset : {D : Digraph V | ∀ p : V × V, D.Adj p.1 p.2 = D₀.Adj p.1 p.2} =
        ⋂ p : V × V, (fun D : Digraph V ↦ D.Adj p.1 p.2) ⁻¹' {D₀.Adj p.1 p.2} := by ext D; simp
    have hmeas : MeasurableSet {D : Digraph V | ∀ p : V × V, D.Adj p.1 p.2 = D₀.Adj p.1 p.2} := by
      rw [hset]
      exact MeasurableSet.iInter fun p ↦ ((measurable_pi_apply p.2).comp
        ((measurable_pi_apply p.1).comp measurable_adj)) MeasurableSet.of_discrete
    convert hmeas using 1; ext D; simp [Digraph.ext_iff, funext_iff, Prod.forall]

/-- The realization map `Digraph.upperToDigraph` is measurable. -/
@[fun_prop] theorem measurable_upperToDigraph {n : ℕ} : Measurable (upperToDigraph (n := n)) := by
  rw [measurable_iff_adj]; intro u v; by_cases huv : u < v
  · rw [show (fun ω : UpperPair n → Bool ↦ (upperToDigraph ω).Adj u v) =
        fun ω ↦ ω ⟨(u, v), huv⟩ = true by ext ω; simp [huv]]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp (measurable_pi_apply _)
  · rw [show (fun ω : UpperPair n → Bool ↦ (upperToDigraph ω).Adj u v) = fun _ ↦ False by
        ext ω; simp [huv]]; exact measurable_const

/-- The $G_{n,p}$ random acyclic digraph probability measure on `Digraph (Fin n)`. -/
noncomputable def acyclicBinomialDigraph (n : ℕ) (p : unitInterval) : Measure (Digraph (Fin n)) :=
  (Measure.pi fun _ : UpperPair n ↦ bernoulliMeasure true false p).map upperToDigraph

/-- Definitional unfolding of `Digraph.acyclicBinomialDigraph`. -/
theorem acyclicBinomialDigraph_def (n : ℕ) (p : unitInterval) :
    acyclicBinomialDigraph n p =
      (Measure.pi fun _ : UpperPair n ↦ bernoulliMeasure true false p).map upperToDigraph := rfl

/-- `Digraph.acyclicBinomialDigraph n p` is a probability measure on `Digraph (Fin n)`. -/
instance instIsProbabilityMeasureAcyclicBinomialDigraph (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (acyclicBinomialDigraph n p) :=
  (Measure.isProbabilityMeasure_map_iff measurable_upperToDigraph.aemeasurable).mpr inferInstance

/-- Almost every digraph sampled from `Digraph.acyclicBinomialDigraph n p` is acyclic. -/
theorem ae_isAcyclic_acyclicBinomialDigraph (n : ℕ) (p : unitInterval) :
    ∀ᵐ D ∂(acyclicBinomialDigraph n p), D.IsAcyclic := by
  rw [acyclicBinomialDigraph_def, ae_map_iff measurable_upperToDigraph.aemeasurable
    MeasurableSet.of_discrete]
  exact ae_of_all _ isAcyclic_upperToDigraph

/-- Point mass of `upperToDigraph ω` under `Digraph.acyclicBinomialDigraph n p`. -/
theorem acyclicBinomialDigraph_singleton_upperToDigraph {n : ℕ} (p : unitInterval)
    (ω : UpperPair n → Bool) :
    acyclicBinomialDigraph n p {upperToDigraph ω} =
      ∏ e : UpperPair n,
        if ω e then (unitInterval.toNNReal p : ℝ≥0∞)
        else (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
  have hpre : upperToDigraph ⁻¹' {upperToDigraph ω} = {ω} := by
    ext ω'; simp [upperToDigraph_injective.eq_iff]
  rw [acyclicBinomialDigraph_def,
    Measure.map_apply measurable_upperToDigraph (measurableSet_singleton _), hpre,
    Measure.pi_singleton]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases he : ω e <;> simp

private lemma upperPair_filter_card_eq_arcCount {n : ℕ} {D : Digraph (Fin n)}
    [DecidableRel D.Adj] (hD : ∀ ⦃i j : Fin n⦄, D.Adj i j → i < j) :
    (Finset.univ.filter fun e : UpperPair n ↦ D.Adj e.1.1 e.1.2).card = D.arcCount := by
  rw [_root_.Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨⟨a, hD ha⟩, by simp [ha], rfl⟩

/-- Point mass of an upper-triangular digraph `D` under `Digraph.acyclicBinomialDigraph n p`
(`ENNReal` form). -/
theorem acyclicBinomialDigraph_singleton {n : ℕ} (p : unitInterval) {D : Digraph (Fin n)}
    (hD : ∀ ⦃i j : Fin n⦄, D.Adj i j → i < j) :
    acyclicBinomialDigraph n p {D} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ D.arcCount *
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (n.choose 2 - D.arcCount) := by
  classical
  let ω : UpperPair n → Bool := fun e ↦ decide (D.Adj e.1.1 e.1.2)
  have hω : upperToDigraph ω = D := by
    ext i j; simp only [upperToDigraph_adj, ω, decide_eq_true_eq]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hD hadj, hadj⟩⟩
  conv_lhs => rw [← hω]
  rw [acyclicBinomialDigraph_singleton_upperToDigraph]
  have hS : (Finset.univ.filter fun e : UpperPair n ↦ ω e = true).card = D.arcCount := by
    convert upperPair_filter_card_eq_arcCount hD using 2; ext e; simp [ω]
  have hSc : (Finset.univ.filter fun e : UpperPair n ↦ ¬ ω e = true).card =
      n.choose 2 - D.arcCount := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (UpperPair n)))
      (p := fun e ↦ ω e = true)
    rw [Finset.card_univ, card_upperPair, hS] at hsum; omega
  rw [Finset.prod_ite (f := fun _ ↦ (unitInterval.toNNReal p : ℝ≥0∞))
    (g := fun _ ↦ (unitInterval.toNNReal (σ p) : ℝ≥0∞)),
    Finset.prod_const, Finset.prod_const, hS, hSc]

/-- Point mass of an upper-triangular digraph `D` under `Digraph.acyclicBinomialDigraph n p`
(real-valued form). -/
theorem acyclicBinomialDigraph_real_singleton {n : ℕ} (p : unitInterval) {D : Digraph (Fin n)}
    (hD : ∀ ⦃i j : Fin n⦄, D.Adj i j → i < j) :
    (acyclicBinomialDigraph n p).real {D} =
      (p : ℝ) ^ D.arcCount * (1 - (p : ℝ)) ^ (n.choose 2 - D.arcCount) := by
  rw [measureReal_def, acyclicBinomialDigraph_singleton p hD, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Any digraph `D` containing an arc `(i, j)` with `¬ i < j` has zero mass under
`Digraph.acyclicBinomialDigraph n p`. -/
theorem acyclicBinomialDigraph_singleton_of_not_upper {n : ℕ} (p : unitInterval)
    {D : Digraph (Fin n)} (hD : ¬ ∀ ⦃i j : Fin n⦄, D.Adj i j → i < j) :
    acyclicBinomialDigraph n p {D} = 0 := by
  have hpre : upperToDigraph ⁻¹' {D} = (∅ : Set (UpperPair n → Bool)) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h; apply hD; intro i j hij; rw [← h] at hij; exact hij.1
  rw [acyclicBinomialDigraph_def,
    Measure.map_apply measurable_upperToDigraph (measurableSet_singleton D), hpre, measure_empty]

end Model

/-! ### Part 2: Reachable vertex set and $\gamma_n^*(1)$ -/

section ReachableAndGammaStar

/-- The finite set of vertices reachable from `v` by directed walks in `D`. -/
noncomputable def reachableFinset {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ ReflTransGen D.Adj v w

/-- Set-conversion characterization of `Digraph.reachableFinset`. -/
theorem reachableFinset_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    reachableFinset D v = (Set.toFinite {w : V | ReflTransGen D.Adj v w}).toFinset := by
  classical ext w; simp [reachableFinset]

/-- Membership characterization for `Digraph.reachableFinset`. -/
@[simp, grind =] theorem mem_reachableFinset_iff {V : Type*} [Fintype V] {D : Digraph V}
    {v w : V} : w ∈ reachableFinset D v ↔ ReflTransGen D.Adj v w := by
  classical simp [reachableFinset]

/-- Every vertex belongs to its own reachable finset. -/
theorem self_mem_reachableFinset {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    v ∈ reachableFinset D v := mem_reachableFinset_iff.mpr .refl

/-- The number of vertices reachable from `v` (including `v` itself) in a finite digraph `D`. -/
noncomputable def reachableCard {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (reachableFinset D v).card

/-- Definitional unfolding of `Digraph.reachableCard`. -/
theorem reachableCard_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    reachableCard D v = (reachableFinset D v).card := rfl

/-- Natural-number statistic $\gamma_n^*(1)$ counting vertices reachable from vertex `0` in `Fin n`.
-/
noncomputable def gammaStarNat (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) : ℕ :=
  reachableCard D ⟨0, hn⟩

/-- Definitional unfolding of `Digraph.gammaStarNat`. -/
theorem gammaStarNat_def (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) :
    gammaStarNat n hn D = reachableCard D ⟨0, hn⟩ := rfl

/-- Real-valued version of $\gamma_n^*(1)$. -/
noncomputable def gammaStar (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) : ℝ :=
  (gammaStarNat n hn D : ℝ)

/-- Definitional unfolding of `Digraph.gammaStar`. -/
theorem gammaStar_def (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) :
    gammaStar n hn D = (gammaStarNat n hn D : ℝ) := rfl

/-- Shifted statistic $Z_n = n - \gamma_n^*(1)$. -/
noncomputable def shiftedGammaStar (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) : ℝ :=
  (n : ℝ) - gammaStar n hn D

/-- Definitional unfolding of `Digraph.shiftedGammaStar`. -/
theorem shiftedGammaStar_def (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) :
    shiftedGammaStar n hn D = (n : ℝ) - gammaStar n hn D := rfl

/-- Every digraph on `Fin n` ($n > 0$) has $1 \le \gamma_n^*(1)$. -/
theorem one_le_gammaStarNat (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) :
    1 ≤ gammaStarNat n hn D := by
  rw [gammaStarNat_def, reachableCard_def]
  exact Finset.card_pos.mpr ⟨⟨0, hn⟩, self_mem_reachableFinset D ⟨0, hn⟩⟩

/-- Every digraph on `Fin n` ($n > 0$) has $\gamma_n^*(1) \le n$. -/
theorem gammaStarNat_le (n : ℕ) (hn : 0 < n) (D : Digraph (Fin n)) :
    gammaStarNat n hn D ≤ n := by
  rw [gammaStarNat_def, reachableCard_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- On any finite measure space over `Digraph (Fin n)`, `integrableExpSet (gammaStar n hn) μ`
equals `Set.univ`. -/
@[simp] theorem integrableExpSet_gammaStar_eq_univ (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsFiniteMeasure μ] :
    integrableExpSet (gammaStar n hn) μ = Set.univ := by
  ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- On any finite measure space over `Digraph (Fin n)`, `0` lies in the interior of
`integrableExpSet (gammaStar n hn) μ`. -/
theorem zero_mem_interior_integrableExpSet_gammaStar (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsFiniteMeasure μ] :
    (0 : ℝ) ∈ interior (integrableExpSet (gammaStar n hn) μ) := by
  rw [integrableExpSet_gammaStar_eq_univ, interior_univ]; exact Set.mem_univ _

/-- On any finite measure space over `Digraph (Fin n)`,
`integrableExpSet (shiftedGammaStar n hn) μ` equals `Set.univ`. -/
@[simp] theorem integrableExpSet_shiftedGammaStar_eq_univ (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsFiniteMeasure μ] :
    integrableExpSet (shiftedGammaStar n hn) μ = Set.univ := by
  ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- On any finite measure space over `Digraph (Fin n)`, `0` lies in the interior of
`integrableExpSet (shiftedGammaStar n hn) μ`. -/
theorem zero_mem_interior_integrableExpSet_shiftedGammaStar (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsFiniteMeasure μ] :
    (0 : ℝ) ∈ interior (integrableExpSet (shiftedGammaStar n hn) μ) := by
  rw [integrableExpSet_shiftedGammaStar_eq_univ, interior_univ]; exact Set.mem_univ _

end ReachableAndGammaStar

/-! ### Part 3: Simon–Crippa–Collenberg distribution and recurrence -/

section SCCDistribution

/-- The Simon–Crippa–Collenberg PMF $q^{n-h} \prod_{j=1}^{h-1} (1 - q^{n-j})$ for $1 \le h \le n$,
and $0$ otherwise. -/
noncomputable def sccProb (n : ℕ) (q : ℝ) (h : ℕ) : ℝ :=
  if 1 ≤ h ∧ h ≤ n then q ^ (n - h) * ∏ j ∈ Finset.Icc 1 (h - 1), (1 - q ^ (n - j)) else 0

/-- Definitional unfolding of `Digraph.sccProb`. -/
theorem sccProb_def (n : ℕ) (q : ℝ) (h : ℕ) :
    sccProb n q h =
      if 1 ≤ h ∧ h ≤ n then q ^ (n - h) * ∏ j ∈ Finset.Icc 1 (h - 1), (1 - q ^ (n - j))
      else 0 := rfl

/-- Boundary value of `Digraph.sccProb` at `n = 0`. -/
@[simp] theorem sccProb_zero_left (q : ℝ) (h : ℕ) : sccProb 0 q h = 0 := by
  simp [sccProb_def]; omega

/-- Boundary value of `Digraph.sccProb` at `h = 0`. -/
@[simp] theorem sccProb_zero_right (n : ℕ) (q : ℝ) : sccProb n q 0 = 0 := by simp [sccProb_def]

/-- Vanishing of `Digraph.sccProb n q h` when `h < 1`. -/
theorem sccProb_eq_zero_of_lt {n : ℕ} (q : ℝ) {h : ℕ} (hh : h < 1) : sccProb n q h = 0 := by
  rw [Nat.lt_one_iff.mp hh]; exact sccProb_zero_right n q

/-- Vanishing of `Digraph.sccProb n q h` when `n < h`. -/
theorem sccProb_eq_zero_of_gt {n : ℕ} (q : ℝ) {h : ℕ} (hh : n < h) : sccProb n q h = 0 := by
  simp [sccProb_def, show ¬ h ≤ n by omega]

/-- Base value `Digraph.sccProb 1 q 1 = 1`. -/
@[simp] theorem sccProb_one_one (q : ℝ) : sccProb 1 q 1 = 1 := by simp [sccProb_def]

private lemma prod_Icc_succ_shift (n k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    ∏ j ∈ Finset.Icc 1 k, (1 - q ^ (n + 1 - j)) =
      (1 - q ^ n) * ∏ j ∈ Finset.Icc 1 (k - 1), (1 - q ^ (n - j)) := by
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Nat.add_sub_cancel]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_Icc] at hj ⊢; omega
  · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · simp only [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hj; rw [show n + 1 - j = n - (j - 1) by omega]

private lemma prod_Icc_split_top (n k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    ∏ j ∈ Finset.Icc 1 k, (1 - q ^ (n - j)) =
      (∏ j ∈ Finset.Icc 1 (k - 1), (1 - q ^ (n - j))) * (1 - q ^ (n - k)) := by
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

/-- Pascal-type recurrence for `Digraph.sccProb`: for every `n ≥ 1` and `h : ℕ`,
`sccProb (n + 1) q h = q ^ h * sccProb n q h + (1 - q ^ (h - 1)) * sccProb n q (h - 1)`. -/
theorem sccProb_recurrence {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (h : ℕ) :
    sccProb (n + 1) q h =
      q ^ h * sccProb n q h + (1 - q ^ (h - 1)) * sccProb n q (h - 1) := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  rcases eq_or_ne h 1 with rfl | hne1
  · simp only [sccProb_def, le_refl, Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel,
      tsub_self, Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty, mul_one, hn,
      Nat.not_le.mpr (by omega), false_and, mul_zero, add_zero, pow_one]
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : 2 ≤ h := by omega
  have h1h : 1 ≤ h := hpos
  rcases lt_trichotomy h (n + 1) with hlt | rfl | hgt
  · have hle : h ≤ n := by omega
    have h1 : sccProb (n + 1) q h =
        q ^ (n + 1 - h) * ((1 - q ^ n) * ∏ j ∈ Finset.Icc 1 (h - 2), (1 - q ^ (n - j))) := by
      simp only [sccProb_def, h1h, hlt.le, and_self, ↓reduceIte,
        prod_Icc_succ_shift n (h - 1) (by omega) q, show h - 1 - 1 = h - 2 by omega]
    have h2' : sccProb n q h =
        q ^ (n - h) * ((∏ j ∈ Finset.Icc 1 (h - 2), (1 - q ^ (n - j))) *
          (1 - q ^ (n - (h - 1)))) := by
      simp only [sccProb_def, h1h, hle, and_self, ↓reduceIte,
        prod_Icc_split_top n (h - 1) (by omega) q, show h - 1 - 1 = h - 2 by omega]
    have h3 : sccProb n q (h - 1) =
        q ^ (n - (h - 1)) * ∏ j ∈ Finset.Icc 1 (h - 2), (1 - q ^ (n - j)) := by
      simp only [sccProb_def, show 1 ≤ h - 1 by omega, show h - 1 ≤ n by omega, and_self,
        ↓reduceIte, show h - 1 - 1 = h - 2 by omega]
    rw [h1, h2', h3, show n + 1 - h = n - (h - 1) by omega]
    set P : ℝ := ∏ j ∈ Finset.Icc 1 (h - 2), (1 - q ^ (n - j))
    have hb1 : q ^ h * q ^ (n - h) = q ^ n := by rw [← pow_add, Nat.add_sub_cancel' hle]
    have hb2 : q ^ (h - 1) * q ^ (n - (h - 1)) = q ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc q ^ (n - (h - 1)) * ((1 - q ^ n) * P)
        = (q ^ (n - (h - 1)) - q ^ n * q ^ (n - (h - 1))) * P := by ring
      _ = ((q ^ h * q ^ (n - h)) * (1 - q ^ (n - (h - 1))) +
            (q ^ (n - (h - 1)) - q ^ (h - 1) * q ^ (n - (h - 1)))) * P := by rw [hb1, hb2]; ring
      _ = q ^ h * (q ^ (n - h) * (P * (1 - q ^ (n - (h - 1))))) +
            (1 - q ^ (h - 1)) * (q ^ (n - (h - 1)) * P) := by ring
  · simp only [sccProb_def, h1h, le_rfl, and_self, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
      Nat.add_sub_cancel, hn, show ¬ n + 1 ≤ n by omega, and_false, mul_zero, zero_add]
    exact prod_Icc_succ_shift n n hn q
  · rw [sccProb_eq_zero_of_gt q hgt, sccProb_eq_zero_of_gt q (by omega),
      sccProb_eq_zero_of_gt q (by omega), mul_zero, mul_zero, add_zero]

private def upperPairLeftEquiv (n : ℕ) :
    UpperPair n ≃ {e : UpperPair (n + 1) // e.1.2.val < n} where
  toFun e := ⟨⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩, e.1.2.isLt⟩
  invFun e := ⟨(⟨e.1.1.1.val, lt_trans e.1.2 e.2⟩, ⟨e.1.1.2.val, e.2⟩), e.1.2⟩
  left_inv e := by rcases e with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  right_inv e := by rcases e with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _⟩; rfl

private def upperPairRightEquiv (n : ℕ) :
    Fin n ≃ {e : UpperPair (n + 1) // ¬ e.1.2.val < n} where
  toFun i := ⟨⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩, by simp⟩
  invFun e := ⟨e.1.1.1.val, by have := e.1.2; have := e.1.1.2.isLt; have := e.2; omega⟩
  left_inv i := by rcases i with ⟨_, _⟩; rfl
  right_inv e := by
    rcases e with ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩, hnot⟩
    have hj_eq : j = n := by have : j < n + 1 := hj; have : ¬ j < n := hnot; omega
    have hij_lt : i < n := Nat.lt_of_lt_of_eq hij hj_eq
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> [exact Fin.ext rfl;
      exact Fin.ext hj_eq.symm]

private noncomputable def upperPairSuccMeasurableEquiv (n : ℕ) :
    (UpperPair (n + 1) → Bool) ≃ᵐ (UpperPair n → Bool) × (Fin n → Bool) :=
  let P : UpperPair (n + 1) → Prop := fun e ↦ e.1.2.val < n
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperPair (n + 1) ↦ Bool) P).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (upperPairLeftEquiv n)).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (upperPairRightEquiv n)).symm)

private lemma measurePreserving_upperPairSuccMeasurableEquiv (n : ℕ) (p : unitInterval) :
    MeasurePreserving (upperPairSuccMeasurableEquiv n)
      (Measure.pi fun _ : UpperPair (n + 1) ↦ bernoulliMeasure true false p)
      ((Measure.pi fun _ : UpperPair n ↦ bernoulliMeasure true false p).prod
        (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p)) := by
  let ber := bernoulliMeasure (true : Bool) false p
  let P : UpperPair (n + 1) → Prop := fun e ↦ e.1.2.val < n
  exact ((measurePreserving_piCongrLeft (fun _ ↦ ber) (upperPairLeftEquiv n)).symm.prod
    (measurePreserving_piCongrLeft (fun _ ↦ ber) (upperPairRightEquiv n)).symm).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : UpperPair (n + 1) ↦ ber) P)

private lemma upperPairSuccMeasurableEquiv_symm_left {n : ℕ}
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) (e : UpperPair n) :
    (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂) (upperPairLeftEquiv n e).1 = ω₁ e := by
  have hf : (upperPairSuccMeasurableEquiv n
      ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).1 e =
      (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂) (upperPairLeftEquiv n e).1 :=
    Equiv.piCongrLeft_symm_apply (P := fun _ ↦ Bool) (e := upperPairLeftEquiv n) _ e
  rw [← hf, (upperPairSuccMeasurableEquiv n).apply_symm_apply]

private lemma upperPairSuccMeasurableEquiv_symm_right {n : ℕ}
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) (i : Fin n) :
    (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂) (upperPairRightEquiv n i).1 = ω₂ i := by
  have hf : (upperPairSuccMeasurableEquiv n
      ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).2 i =
      (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂) (upperPairRightEquiv n i).1 :=
    Equiv.piCongrLeft_symm_apply (P := fun _ ↦ Bool) (e := upperPairRightEquiv n) _ i
  rw [← hf, (upperPairSuccMeasurableEquiv n).apply_symm_apply]

private lemma upperToDigraph_symm_adj_castSucc {n : ℕ}
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) (i j : Fin n) :
    (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).Adj
      i.castSucc j.castSucc ↔ (upperToDigraph ω₁).Adj i j := by
  simp only [upperToDigraph_adj, Fin.castSucc_lt_castSucc_iff]
  refine ⟨fun ⟨hij, hω⟩ ↦ ⟨hij, ?_⟩, fun ⟨hij, hω⟩ ↦ ⟨hij, ?_⟩⟩
  · rwa [← upperPairSuccMeasurableEquiv_symm_left ω₁ ω₂ ⟨(i, j), hij⟩]
  · change (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂)
      (upperPairLeftEquiv n ⟨(i, j), hij⟩).1 = true
    rwa [upperPairSuccMeasurableEquiv_symm_left]

private lemma upperToDigraph_symm_adj_last {n : ℕ}
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) (i : Fin n) :
    (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).Adj
      i.castSucc (Fin.last n) ↔ ω₂ i = true := by
  simp only [upperToDigraph_adj, Fin.castSucc_lt_last, exists_true_left]
  change (upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂) (upperPairRightEquiv n i).1 = true ↔
    ω₂ i = true
  rw [upperPairSuccMeasurableEquiv_symm_right]

private lemma reflTransGen_upperToDigraph_castSucc_iff {n : ℕ}
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) (i j : Fin n) :
    ReflTransGen (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).Adj
        i.castSucc j.castSucc ↔ ReflTransGen (upperToDigraph ω₁).Adj i j := by
  let D := upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))
  let D₁ := upperToDigraph ω₁
  constructor
  · suffices h : ∀ {u v : Fin (n + 1)}, ReflTransGen D.Adj u v →
        ∀ {a b : Fin n}, u = a.castSucc → v = b.castSucc → ReflTransGen D₁.Adj a b from
      fun huv ↦ h huv rfl rfl
    intro u v huv; induction huv with
    | refl =>
      intro a b ha hb
      have hab : a = b := Fin.castSucc_injective n (ha.symm.trans hb); subst hab; exact .refl
    | @tail x y hux hxy ih =>
      intro a b ha hb; subst hb
      let x' : Fin n := ⟨x.val, lt_trans (Fin.lt_def.mp hxy.1) b.isLt⟩
      have hx_eq : x = x'.castSucc := Fin.ext rfl
      refine (ih ha hx_eq).tail ?_
      rw [hx_eq] at hxy; exact (upperToDigraph_symm_adj_castSucc ω₁ ω₂ x' b).mp hxy
  · intro hij; induction hij with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail ((upperToDigraph_symm_adj_castSucc ω₁ ω₂ _ _).mpr hxy)

private lemma reflTransGen_upperToDigraph_last_iff {n : ℕ} (hn : 0 < n)
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) :
    ReflTransGen (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))).Adj
        ⟨0, Nat.succ_pos n⟩ (Fin.last n) ↔
      ∃ i ∈ reachableFinset (upperToDigraph ω₁) ⟨0, hn⟩, ω₂ i = true := by
  have h0eq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
  constructor
  · intro h; rcases ReflTransGen.cases_tail h with heq | ⟨x, h0x, hxn⟩
    · have hne : n = 0 := congrArg Fin.val heq; omega
    · let i : Fin n := ⟨x.val, hxn.1⟩; have hix : i.castSucc = x := Fin.ext rfl
      rw [← hix, h0eq] at h0x; rw [← hix] at hxn
      exact ⟨i, mem_reachableFinset_iff.mpr
        ((reflTransGen_upperToDigraph_castSucc_iff ω₁ ω₂ ⟨0, hn⟩ i).mp h0x),
        (upperToDigraph_symm_adj_last ω₁ ω₂ i).mp hxn⟩
  · rintro ⟨i, hi, hω₂⟩; rw [mem_reachableFinset_iff] at hi; rw [h0eq]
    exact ((reflTransGen_upperToDigraph_castSucc_iff ω₁ ω₂ ⟨0, hn⟩ i).mpr hi).tail
      ((upperToDigraph_symm_adj_last ω₁ ω₂ i).mpr hω₂)

private lemma gammaStarNat_upperToDigraph_succ {n : ℕ} (hn : 0 < n)
    (ω₁ : UpperPair n → Bool) (ω₂ : Fin n → Bool) :
    gammaStarNat (n + 1) (Nat.succ_pos n)
        (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))) =
      let S₁ := reachableFinset (upperToDigraph ω₁) ⟨0, hn⟩
      if ∃ i ∈ S₁, ω₂ i = true then gammaStarNat n hn (upperToDigraph ω₁) + 1
      else gammaStarNat n hn (upperToDigraph ω₁) := by
  classical
  let D := upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))
  let D₁ := upperToDigraph ω₁; let S₁ := reachableFinset D₁ ⟨0, hn⟩
  let S := S₁.map Fin.castSuccEmb
  have hlast_not : Fin.last n ∉ S := by
    simp only [S, Finset.mem_map, Fin.castSuccEmb_apply]
    rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
  have hmem_cast : ∀ j : Fin n, j.castSucc ∈ reachableFinset D ⟨0, Nat.succ_pos n⟩ ↔ j ∈ S₁ := by
    intro j; have h0eq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
    simp only [D, D₁, S₁, mem_reachableFinset_iff, h0eq]
    exact reflTransGen_upperToDigraph_castSucc_iff ω₁ ω₂ ⟨0, hn⟩ j
  have hcardS : S.card = gammaStarNat n hn D₁ := by
    simp [S, gammaStarNat_def, reachableCard_def, S₁]
  change (reachableFinset D ⟨0, Nat.succ_pos n⟩).card =
    if ∃ i ∈ S₁, ω₂ i = true then gammaStarNat n hn D₁ + 1 else gammaStarNat n hn D₁
  by_cases hex : ∃ i ∈ S₁, ω₂ i = true
  · split_ifs
    have hset : reachableFinset D ⟨0, Nat.succ_pos n⟩ = insert (Fin.last n) S := by
      ext v; simp only [Finset.mem_insert, S, Finset.mem_map, Fin.castSuccEmb_apply]
      rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
      · rw [hmem_cast j]
        exact ⟨fun hj ↦ Or.inr ⟨j, hj, rfl⟩, fun h ↦ h.elim
          (fun hbad ↦ ((Fin.castSucc_lt_last j).ne hbad).elim)
          fun ⟨k, hk, hkj⟩ ↦ Fin.castSucc_injective n hkj ▸ hk⟩
      · rw [mem_reachableFinset_iff, reflTransGen_upperToDigraph_last_iff hn ω₁ ω₂]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hex⟩
    rw [hset, Finset.card_insert_of_notMem hlast_not, hcardS]
  · split_ifs
    have hset : reachableFinset D ⟨0, Nat.succ_pos n⟩ = S := by
      ext v; simp only [S, Finset.mem_map, Fin.castSuccEmb_apply]
      rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
      · rw [hmem_cast j]
        exact ⟨fun hj ↦ ⟨j, hj, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ Fin.castSucc_injective n hkj ▸ hk⟩
      · rw [mem_reachableFinset_iff, reflTransGen_upperToDigraph_last_iff hn ω₁ ω₂]
        exact ⟨fun h ↦ (hex h).elim, fun ⟨k, _, hk⟩ ↦ ((Fin.castSucc_lt_last k).ne hk).elim⟩
    rw [hset, hcardS]

private lemma measure_pi_bernoulli_all_false {n : ℕ} (p : unitInterval) (S₁ : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p)
        {ω₂ : Fin n → Bool | ∀ i ∈ S₁, ω₂ i = false} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ S₁.card) := by
  rw [show {ω₂ : Fin n → Bool | ∀ i ∈ S₁, ω₂ i = false} = (S₁ : Set (Fin n)).pi (fun _ ↦ {false})
    by ext ω₂; simp, Measure.pi_pi_finset]
  have hterm : ∀ _ : Fin n, bernoulliMeasure (true : Bool) false p {false} =
      ENNReal.ofReal (1 - (p : ℝ)) := fun _ ↦ by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton (false : Bool))
      (by simp) rfl, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    congr 1
  rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_const,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]

private lemma lintegral_ite_const {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) (P : α → Prop) [DecidablePred P] (c : ℝ≥0∞) :
    (∫⁻ a, (if P a then c else 0) ∂μ) = c * μ {a | P a} := by
  rw [show (fun a : α ↦ if P a then c else 0) = Set.indicator {a | P a} (fun _ ↦ c) by
    ext a; simp [Set.indicator], lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const,
    mul_comm]

private lemma measure_gammaStarNat_slice {n : ℕ} (hn : 0 < n) (p : unitInterval) (h : ℕ)
    (ω₁ : UpperPair n → Bool) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p)
        {ω₂ : Fin n → Bool | gammaStarNat (n + 1) (Nat.succ_pos n)
          (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))) = h} =
      (if gammaStarNat n hn (upperToDigraph ω₁) = h
        then ENNReal.ofReal ((1 - (p : ℝ)) ^ h) else 0) +
      (if gammaStarNat n hn (upperToDigraph ω₁) = h - 1
        then ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ (h - 1)) else 0) := by
  classical
  let μ₂ := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  let S₁ := reachableFinset (upperToDigraph ω₁) ⟨0, hn⟩
  let k₁ := gammaStarNat n hn (upperToDigraph ω₁)
  have hk₁_ge : 1 ≤ k₁ := one_le_gammaStarNat n hn (upperToDigraph ω₁)
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [show {ω₂ : Fin n → Bool | gammaStarNat (n + 1) (Nat.succ_pos n)
        (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm (ω₁, ω₂))) = h} =
      {ω₂ : Fin n → Bool | (if ∃ i ∈ S₁, ω₂ i = true then k₁ + 1 else k₁) = h} by
    ext ω₂; simp only [Set.mem_ofPred_eq, gammaStarNat_upperToDigraph_succ hn ω₁ ω₂]; rfl]
  have hfalse : ∀ ω₂ : Fin n → Bool,
      (¬ ∃ i ∈ S₁, ω₂ i = true) ↔ ∀ i ∈ S₁, ω₂ i = false := fun ω₂ ↦ by
    simp only [not_exists, not_and, Bool.not_eq_true]
  change _ = (if k₁ = h then ENNReal.ofReal ((1 - (p : ℝ)) ^ h) else 0) +
    (if k₁ = h - 1 then ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ (h - 1)) else 0)
  by_cases hk₁h : k₁ = h
  · have hnot : h ≠ h - 1 := by omega
    have hset : {ω₂ : Fin n → Bool | (if ∃ i ∈ S₁, ω₂ i = true then k₁ + 1 else k₁) = h} =
        {ω₂ : Fin n → Bool | ∀ i ∈ S₁, ω₂ i = false} := by
      ext ω₂; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hfalse]
      by_cases hex : ∃ i ∈ S₁, ω₂ i = true <;> simp [hex, hk₁h]
    rw [hset, measure_pi_bernoulli_all_false p S₁, show S₁.card = k₁ from rfl, hk₁h]
    simp [hnot]
  · by_cases hk₁h1 : k₁ + 1 = h
    · have hh1 : k₁ = h - 1 := by omega
      have hne : h - 1 ≠ h := by omega
      have hset : {ω₂ : Fin n → Bool | (if ∃ i ∈ S₁, ω₂ i = true then k₁ + 1 else k₁) = h} =
          ({ω₂ : Fin n → Bool | ∀ i ∈ S₁, ω₂ i = false})ᶜ := by
        ext ω₂; rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_ofPred_eq, ← hfalse]
        by_cases hex : ∃ i ∈ S₁, ω₂ i = true <;> simp [hex, hk₁h, hk₁h1]
      rw [hset, measure_compl MeasurableSet.of_discrete (measure_ne_top μ₂ _), measure_univ,
        measure_pi_bernoulli_all_false p S₁, show S₁.card = k₁ from rfl, hh1,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hq0 _)]
      simp [hne]
    · have hnot : k₁ ≠ h - 1 := by omega
      have hset : {ω₂ : Fin n → Bool | (if ∃ i ∈ S₁, ω₂ i = true then k₁ + 1 else k₁) = h} =
          ∅ := by
        ext ω₂; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
      rw [hset, measure_empty]
      simp [hk₁h, hnot]

private lemma acyclicBinomialDigraph_real_gammaStarNat_succ {n : ℕ} (hn : 0 < n)
    (p : unitInterval) (h : ℕ) :
    (acyclicBinomialDigraph (n + 1) p).real
        {D | gammaStarNat (n + 1) (Nat.succ_pos n) D = h} =
      (1 - (p : ℝ)) ^ h * (acyclicBinomialDigraph n p).real {D | gammaStarNat n hn D = h} +
        (1 - (1 - (p : ℝ)) ^ (h - 1)) *
          (acyclicBinomialDigraph n p).real {D | gammaStarNat n hn D = h - 1} := by
  classical
  let μ₁ := Measure.pi fun _ : UpperPair n ↦ bernoulliMeasure true false p
  let μ₂ := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  let E : Set ((UpperPair n → Bool) × (Fin n → Bool)) :=
    {x | gammaStarNat (n + 1) (Nat.succ_pos n)
      (upperToDigraph ((upperPairSuccMeasurableEquiv n).symm x)) = h}
  have hmp := (measurePreserving_upperPairSuccMeasurableEquiv n p).symm
  have hpush : (acyclicBinomialDigraph (n + 1) p)
      {D | gammaStarNat (n + 1) (Nat.succ_pos n) D = h} = (μ₁.prod μ₂) E := by
    rw [acyclicBinomialDigraph_def, Measure.map_apply measurable_upperToDigraph
      MeasurableSet.of_discrete, ← hmp.map_eq, Measure.map_apply hmp.measurable
      (measurable_upperToDigraph MeasurableSet.of_discrete)]; rfl
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
  have hint : (∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁) = ∫⁻ ω₁,
      ((if gammaStarNat n hn (upperToDigraph ω₁) = h then ENNReal.ofReal ((1 - (p : ℝ)) ^ h)
          else 0) +
        (if gammaStarNat n hn (upperToDigraph ω₁) = h - 1
          then ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ (h - 1)) else 0)) ∂μ₁ :=
    lintegral_congr fun ω₁ ↦ measure_gammaStarNat_slice hn p h ω₁
  have hprod : (μ₁.prod μ₂) E =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ h) *
          μ₁ {ω₁ | gammaStarNat n hn (upperToDigraph ω₁) = h} +
        ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ (h - 1)) *
          μ₁ {ω₁ | gammaStarNat n hn (upperToDigraph ω₁) = h - 1} := by
    rw [Measure.prod_apply MeasurableSet.of_discrete, hint,
      lintegral_add_left (Measurable.of_discrete (α := UpperPair n → Bool)),
      lintegral_ite_const, lintegral_ite_const]
  have hmap_eq : ∀ m : ℕ, μ₁ {ω₁ | gammaStarNat n hn (upperToDigraph ω₁) = m} =
      acyclicBinomialDigraph n p {D | gammaStarNat n hn D = m} := fun m ↦ by
    rw [acyclicBinomialDigraph_def, Measure.map_apply measurable_upperToDigraph
      MeasurableSet.of_discrete]; rfl
  rw [measureReal_def, hpush, hprod, hmap_eq h, hmap_eq (h - 1),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq0 _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ hq0 hq1))]
  rfl

/-- **Simon–Crippa–Collenberg PMF theorem**: for all `n ≥ 1`, `p : unitInterval`, and `h : ℕ`,
the probability that $\gamma_n^*(1) = h$ under `Digraph.acyclicBinomialDigraph n p` equals
`Digraph.sccProb n (1 - (p : ℝ)) h`. -/
theorem acyclicBinomialDigraph_real_gammaStarNat_eq (n : ℕ) (hn : 0 < n) (p : unitInterval)
    (h : ℕ) :
    (acyclicBinomialDigraph n p).real {D | gammaStarNat n hn D = h} =
      sccProb n (1 - (p : ℝ)) h := by
  induction n, hn using Nat.le_induction generalizing h with
  | base =>
    have hconst : ∀ D : Digraph (Fin 1), gammaStarNat 1 one_pos D = 1 := fun D ↦
      le_antisymm (gammaStarNat_le 1 one_pos D) (one_le_gammaStarNat 1 one_pos D)
    rcases eq_or_ne h 1 with rfl | hne
    · have huniv : {D : Digraph (Fin 1) | gammaStarNat 1 one_pos D = 1} = Set.univ := by
        ext D; simp [hconst D]
      rw [huniv, probReal_univ, sccProb_one_one]
    · have hempty : {D : Digraph (Fin 1) | gammaStarNat 1 one_pos D = h} = ∅ := by
        ext D; simp [hconst D, hne.symm]
      rw [hempty, measureReal_empty]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (sccProb_eq_zero_of_lt _ hlt).symm
      · exact (sccProb_eq_zero_of_gt _ hgt).symm
  | succ n hn ih =>
    rw [acyclicBinomialDigraph_real_gammaStarNat_succ hn p h, ih h, ih (h - 1),
      sccProb_recurrence hn (1 - (p : ℝ)) h]

end SCCDistribution

/-! ### Part 4: Moment, MGF, and cumulant formulas -/

section MomentsAndCumulants

private lemma integral_comp_gammaStarNat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (hn : 0 < n) (p : unitInterval) (φ : ℕ → E) :
    (∫ D, φ (gammaStarNat n hn D) ∂acyclicBinomialDigraph n p) =
      ∑ h ∈ Finset.Icc 1 n, sccProb n (1 - (p : ℝ)) h • φ h := by
  have hpt : ∀ D : Digraph (Fin n), φ (gammaStarNat n hn D) =
      ∑ h ∈ Finset.Icc 1 n,
        {D' : Digraph (Fin n) | gammaStarNat n hn D' = h}.indicator (fun _ ↦ φ h) D := by
    intro D
    have hmem : gammaStarNat n hn D ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨one_le_gammaStarNat n hn D, gammaStarNat_le n hn D⟩
    rw [Finset.sum_eq_single (gammaStarNat n hn D)]
    · simp
    · intro h _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact (hnot hmem).elim
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const,
    acyclicBinomialDigraph_real_gammaStarNat_eq n hn p h]

/-- Exact finite-sum formula for the $k$-th raw moment of `Digraph.gammaStar`. -/
theorem moment_gammaStar_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (k : ℕ) :
    moment (gammaStar n hn) k (acyclicBinomialDigraph n p) =
      ∑ h ∈ Finset.Icc 1 n, (h : ℝ) ^ k * sccProb n (1 - (p : ℝ)) h := by
  rw [moment_def, show (gammaStar n hn ^ k : Digraph (Fin n) → ℝ) =
      fun D ↦ ((gammaStarNat n hn D : ℝ) ^ k) by ext D; simp [gammaStar_def],
    integral_comp_gammaStarNat n hn p (fun h : ℕ ↦ (h : ℝ) ^ k)]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Exact finite-sum formula for the real moment-generating function of `Digraph.gammaStar`. -/
theorem mgf_gammaStar_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (t : ℝ) :
    mgf (gammaStar n hn) (acyclicBinomialDigraph n p) t =
      ∑ h ∈ Finset.Icc 1 n, Real.exp (t * (h : ℝ)) * sccProb n (1 - (p : ℝ)) h := by
  change (∫ D, Real.exp (t * gammaStar n hn D) ∂acyclicBinomialDigraph n p) = _
  rw [show (fun D : Digraph (Fin n) ↦ Real.exp (t * gammaStar n hn D)) =
      fun D ↦ Real.exp (t * (gammaStarNat n hn D : ℝ)) by ext D; simp [gammaStar_def],
    integral_comp_gammaStarNat n hn p (fun h : ℕ ↦ Real.exp (t * (h : ℝ)))]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Exact finite-sum formula for the $k$-th raw moment of `Digraph.shiftedGammaStar`. -/
theorem moment_shiftedGammaStar_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (k : ℕ) :
    moment (shiftedGammaStar n hn) k (acyclicBinomialDigraph n p) =
      ∑ h ∈ Finset.Icc 1 n, ((n : ℝ) - (h : ℝ)) ^ k * sccProb n (1 - (p : ℝ)) h := by
  rw [moment_def, show (shiftedGammaStar n hn ^ k : Digraph (Fin n) → ℝ) =
      fun D ↦ (((n : ℝ) - (gammaStarNat n hn D : ℝ)) ^ k) by
        ext D; simp [shiftedGammaStar_def, gammaStar_def],
    integral_comp_gammaStarNat n hn p (fun h : ℕ ↦ ((n : ℝ) - (h : ℝ)) ^ k)]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Exact finite-sum formula for the real MGF of `Digraph.shiftedGammaStar`. -/
theorem mgf_shiftedGammaStar_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (t : ℝ) :
    mgf (shiftedGammaStar n hn) (acyclicBinomialDigraph n p) t =
      ∑ h ∈ Finset.Icc 1 n, Real.exp (t * ((n : ℝ) - (h : ℝ))) * sccProb n (1 - (p : ℝ)) h := by
  change (∫ D, Real.exp (t * shiftedGammaStar n hn D) ∂acyclicBinomialDigraph n p) = _
  rw [show (fun D : Digraph (Fin n) ↦ Real.exp (t * shiftedGammaStar n hn D)) =
      fun D ↦ Real.exp (t * ((n : ℝ) - (gammaStarNat n hn D : ℝ))) by
        ext D; simp [shiftedGammaStar_def, gammaStar_def],
    integral_comp_gammaStarNat n hn p (fun h : ℕ ↦ Real.exp (t * ((n : ℝ) - (h : ℝ))))]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Exact finite-sum formula for the complex MGF of `Digraph.shiftedGammaStar`. -/
theorem complexMGF_shiftedGammaStar_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (z : ℂ) :
    complexMGF (shiftedGammaStar n hn) (acyclicBinomialDigraph n p) z =
      ∑ h ∈ Finset.Icc 1 n,
        Complex.exp (z * ((n : ℂ) - (h : ℂ))) * (sccProb n (1 - (p : ℝ)) h : ℂ) := by
  change (∫ D, Complex.exp (z * (shiftedGammaStar n hn D : ℂ)) ∂acyclicBinomialDigraph n p) = _
  rw [show (fun D : Digraph (Fin n) ↦ Complex.exp (z * (shiftedGammaStar n hn D : ℂ))) =
      fun D ↦ Complex.exp (z * ((n : ℂ) - (gammaStarNat n hn D : ℂ))) by
        ext D; simp [shiftedGammaStar_def, gammaStar_def],
    integral_comp_gammaStarNat n hn p (fun h : ℕ ↦ Complex.exp (z * ((n : ℂ) - (h : ℂ))))]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [Complex.real_smul, mul_comm]

private lemma zero_mem_interior_integrableExpSet_neg_gammaStar (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsFiniteMeasure μ] :
    (0 : ℝ) ∈ interior (integrableExpSet (-gammaStar n hn) μ) := by
  rw [show (-gammaStar n hn) = fun D ↦ (-1 : ℝ) * gammaStar n hn D by ext D; simp]
  exact zero_mem_interior_integrableExpSet_const_mul
    (zero_mem_interior_integrableExpSet_gammaStar n hn μ) (-1)

/-- Shift-reflection invariance of higher cumulants ($t \ge 2$):
$\kappa_t(n - \gamma_n^*(1); \mu) = (-1)^t \kappa_t(\gamma_n^*(1); \mu)$. -/
theorem cumulant_shiftedGammaStar_of_two_le (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsProbabilityMeasure μ] {t : ℕ} (ht : 2 ≤ t) :
    cumulant (shiftedGammaStar n hn) t μ = (-1 : ℝ) ^ t * cumulant (gammaStar n hn) t μ := by
  rw [show shiftedGammaStar n hn = fun D ↦ (-gammaStar n hn) D + (n : ℝ) by
      ext D; simp [shiftedGammaStar_def, sub_eq_neg_add],
    cumulant_add_const_of_two_le (zero_mem_interior_integrableExpSet_neg_gammaStar n hn μ)
      (n : ℝ) ht,
    cumulant_neg (zero_mem_interior_integrableExpSet_gammaStar n hn μ) t]

/-- First-cumulant shift-reflection identity:
$\kappa_1(n - \gamma_n^*(1); \mu) = n - \kappa_1(\gamma_n^*(1); \mu)$. -/
theorem cumulant_shiftedGammaStar_one (n : ℕ) (hn : 0 < n)
    (μ : Measure (Digraph (Fin n))) [IsProbabilityMeasure μ] :
    cumulant (shiftedGammaStar n hn) 1 μ = (n : ℝ) - cumulant (gammaStar n hn) 1 μ := by
  rw [show shiftedGammaStar n hn = fun D ↦ (-gammaStar n hn) D + (n : ℝ) by
      ext D; simp [shiftedGammaStar_def, sub_eq_neg_add],
    cumulant_add_const_one (zero_mem_interior_integrableExpSet_neg_gammaStar n hn μ) (n : ℝ),
    cumulant_neg (zero_mem_interior_integrableExpSet_gammaStar n hn μ) 1]
  ring

/-- Non-vacuity witness at `n = 2`, `p = 1 / 2`: $\gamma_2^*(1)$ takes values $1$ and $2$ with
probability $1 / 2$ each, raw mean $3 / 2$, and shifted mean $1 / 2$. -/
theorem acyclicBinomialDigraph_two_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    (acyclicBinomialDigraph 2 p).real {D | gammaStarNat 2 (by omega) D = 1} = 1 / 2 ∧
      (acyclicBinomialDigraph 2 p).real {D | gammaStarNat 2 (by omega) D = 2} = 1 / 2 ∧
      moment (gammaStar 2 (by omega)) 1 (acyclicBinomialDigraph 2 p) = 3 / 2 ∧
      moment (shiftedGammaStar 2 (by omega)) 1 (acyclicBinomialDigraph 2 p) = 1 / 2 := by
  intro p
  have h1 : sccProb 2 (1 - (p : ℝ)) 1 = 1 / 2 := by simp [p, sccProb_def]; norm_num
  have h2 : sccProb 2 (1 - (p : ℝ)) 2 = 1 / 2 := by simp [p, sccProb_def]
  exact ⟨by rw [acyclicBinomialDigraph_real_gammaStarNat_eq 2 (by omega) p 1, h1],
    by rw [acyclicBinomialDigraph_real_gammaStarNat_eq 2 (by omega) p 2, h2],
    by rw [moment_gammaStar_eq_sum 2 (by omega) p 1, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide), h1, h2]; norm_num,
    by rw [moment_shiftedGammaStar_eq_sum 2 (by omega) p 1,
      show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), h1, h2]; norm_num⟩

end MomentsAndCumulants

end Digraph

end Papers.arxiv_2501_15869
