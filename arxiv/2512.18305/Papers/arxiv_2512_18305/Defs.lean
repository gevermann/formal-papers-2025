module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remo Marini, Riccardo Arpe, "Cyber Risk
   Scoring with QUBO: A Quantum and Hybrid Benchmark Study", arXiv:2512.18305,
   https://arxiv.org/abs/2512.18305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Cyber Risk Scoring with QUBO

This module defines the mathematical objects of Section 2 ("Methods") of Remo Marini and
Riccardo Arpe, *Cyber Risk Scoring with QUBO: A Quantum and Hybrid Benchmark Study*
(`arXiv:2512.18305`, `main.tex`):

- The general QUBO energy `quboEnergy` (`main.tex:138`) and equivalent Ising spin Hamiltonian
  `IsingHamiltonian` / `isingEnergy` (`main.tex:217`).
- The cyber infrastructure model `Infrastructure` (`main.tex:86-105`) and five Hamiltonian
  weights `HamiltonianWeights` (`main.tex:148`).
- The five Hamiltonian components `hamiltonianH1` through `hamiltonianH5` (Eqs. (2)–(6),
  `main.tex:161-199`) and total weighted Hamiltonian `totalHamiltonian` (Eq. (1), `main.tex:148`).
- The random-walk graph Laplacian `rwLaplacian` built directly on `SimpleGraph.lapMatrix`,
  discrete risk-score profiles `scoreVal` / `scoreProfile` on `{1, …, 10}`, the continuous box
  `riskBox`, and basic abstraction-preserving evaluation lemmas.
-/

public section

namespace Papers.arxiv_2512_18305

open Matrix

/-- Real indicator embedding of a binary decision variable `false ↦ 0`, `true ↦ 1`
(`main.tex:135`). -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by rfl

/-- Real spin embedding `false ↦ -1`, `true ↦ 1` corresponding to `s_i = 2 x_i - 1`
(`main.tex:217`). -/
def spinVal (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem spinVal_false : spinVal false = -1 := by rfl

@[simp]
theorem spinVal_true : spinVal true = 1 := by rfl

/-- Idempotence of binary variables `x_i ^ 2 = x_i` (`main.tex:135`). -/
@[simp]
theorem boolToReal_sq (b : Bool) : boolToReal b ^ 2 = boolToReal b := by
  cases b <;> norm_num

/-- Multiplicative idempotence `x_i * x_i = x_i` for binary variables. -/
@[simp]
theorem boolToReal_mul_self (b : Bool) : boolToReal b * boolToReal b = boolToReal b := by
  cases b <;> norm_num

/-- Nonnegativity of `boolToReal b`. -/
theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

/-- Upper bound `boolToReal b ≤ 1`. -/
theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

/-- Linear bijection `s_i = 2 x_i - 1` between spin and binary encodings (`main.tex:217`). -/
theorem spinVal_eq_two_mul_boolToReal_sub_one (b : Bool) :
    spinVal b = 2 * boolToReal b - 1 := by
  cases b <;> norm_num

/-- Inverse linear bijection `x_i = (s_i + 1) / 2` from spin to binary encoding. -/
theorem boolToReal_eq_spinVal_add_one_div_two (b : Bool) :
    boolToReal b = (spinVal b + 1) / 2 := by
  cases b <;> norm_num

/-- Unit-square identity `s_i ^ 2 = 1` for Ising spins. -/
@[simp]
theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Real vector representation `x : V → ℝ` of a binary configuration `b : V → Bool`. -/
def boolVec {V : Type*} (x : V → Bool) : V → ℝ :=
  fun i ↦ boolToReal (x i)

@[simp]
theorem boolVec_apply {V : Type*} (x : V → Bool) (i : V) :
    boolVec x i = boolToReal (x i) := by rfl

/-- General QUBO objective function `H(x) = ∑ i, Q_{ii} x_i + ∑_{i < j} Q_{ij} x_i x_j`
for binary variables `x_i ∈ {0, 1}` (`main.tex:138`). -/
def quboEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) : ℝ :=
  ∑ i : V, Q i i * boolToReal (x i) +
    ∑ i : V, ∑ j : V, if i < j then Q i j * boolToReal (x i) * boolToReal (x j) else 0

/-- Evaluation formula for `quboEnergy`. -/
theorem quboEnergy_eq {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) :
    quboEnergy Q x =
      ∑ i : V, Q i i * boolToReal (x i) +
        ∑ i : V, ∑ j : V, if i < j then Q i j * boolToReal (x i) * boolToReal (x j) else 0 := by
  rfl

/-- Ising spin Hamiltonian on a finite index set `V` with local fields `field`, pairwise
couplings `coupling`, and constant energy offset `offset` (`main.tex:217`). -/
@[ext]
structure IsingHamiltonian (V : Type*) where
  /-- Local field coefficients `h_i`. -/
  field : V → ℝ
  /-- Pairwise spin coupling matrix `J_{ij}`. -/
  coupling : Matrix V V ℝ
  /-- Constant energy offset. -/
  offset : ℝ

/-- Ising spin energy `offset + ∑ i, h_i s_i + ∑_{i < j} J_{ij} s_i s_j` for spin
configurations `s_i ∈ {-1, +1}` (`main.tex:217`). -/
def isingEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) (s : V → Bool) : ℝ :=
  H.offset + ∑ i : V, H.field i * spinVal (s i) +
    ∑ i : V, ∑ j : V, if i < j then H.coupling i j * spinVal (s i) * spinVal (s j) else 0

/-- Evaluation formula for `isingEnergy`. -/
theorem isingEnergy_eq {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) (s : V → Bool) :
    isingEnergy H s =
      H.offset + ∑ i : V, H.field i * spinVal (s i) +
        ∑ i : V, ∑ j : V,
          if i < j then H.coupling i j * spinVal (s i) * spinVal (s j) else 0 := by
  rfl

/-- Cyber infrastructure network (`main.tex:86-105`): an undirected communication graph
`graph`, initial isolated node risk scores `initScore` (`IS_i`), pairwise connection strengths
`connStrength` (`S_{ij}`), binary missing-update flags `noUpdate` (`f_i^{no_update}`), and
binary internet-exposure flags `internetExposed` (`f_i^{internet}`). -/
@[ext]
structure Infrastructure (V : Type*) where
  /-- Undirected bilateral communication graph (`main.tex:89`). -/
  graph : SimpleGraph V
  /-- Initial isolated risk score `IS_i` for each node (`main.tex:91`). -/
  initScore : V → ℝ
  /-- Connection strength matrix `S_{ij}` between nodes (`main.tex:170-173`). -/
  connStrength : Matrix V V ℝ
  /-- Binary update-status flag `f_i^{no_update}` (`main.tex:95, 191`). -/
  noUpdate : V → Bool
  /-- Binary internet-exposure flag `f_i^{internet}` (`main.tex:95, 191`). -/
  internetExposed : V → Bool

/-- Relative weighting coefficients `(λ₁, λ₂, λ₃, λ₄, λ₅)` in the composite cyber-risk
Hamiltonian `H = λ₁ H₁ + λ₂ H₂ + λ₃ H₃ + λ₄ H₄ + λ₅ H₅` (Eq. (1), `main.tex:148`). -/
@[ext]
structure HamiltonianWeights where
  /-- Weight `λ₁` on initial-score retention term `H₁`. -/
  lam1 : ℝ
  /-- Weight `λ₂` on connectivity risk term `H₂`. -/
  lam2 : ℝ
  /-- Weight `λ₃` on neighbor-influence term `H₃`. -/
  lam3 : ℝ
  /-- Weight `λ₄` on exposure and update-flag term `H₄`. -/
  lam4 : ℝ
  /-- Weight `λ₅` on critical-node preservation term `H₅`. -/
  lam5 : ℝ

/-- Combined binary exposure/update flag weight `f_i^{no_update} + f_i^{internet}` of node `i`
(`main.tex:188-191`). -/
def flagWeight {V : Type*} (infra : Infrastructure V) (i : V) : ℝ :=
  boolToReal (infra.noUpdate i) + boolToReal (infra.internetExposed i)

/-- Evaluation formula for `flagWeight`. -/
theorem flagWeight_eq {V : Type*} (infra : Infrastructure V) (i : V) :
    flagWeight infra i =
      boolToReal (infra.noUpdate i) + boolToReal (infra.internetExposed i) := by
  rfl

/-- Nonnegativity of `flagWeight infra i`. -/
theorem flagWeight_nonneg {V : Type*} (infra : Infrastructure V) (i : V) :
    0 ≤ flagWeight infra i :=
  add_nonneg (boolToReal_nonneg _) (boolToReal_nonneg _)

/-- Upper bound `flagWeight infra i ≤ 2`. -/
theorem flagWeight_le_two {V : Type*} (infra : Infrastructure V) (i : V) :
    flagWeight infra i ≤ 2 := by
  have h1 := boolToReal_le_one (infra.noUpdate i)
  have h2 := boolToReal_le_one (infra.internetExposed i)
  rw [flagWeight_eq]
  linarith

/-- Total flag weight `∑ i, (f_i^{no_update} + f_i^{internet})` across the network. -/
def totalFlagWeight {V : Type*} [Fintype V] (infra : Infrastructure V) : ℝ :=
  ∑ i : V, flagWeight infra i

/-- Evaluation formula for `totalFlagWeight`. -/
theorem totalFlagWeight_eq {V : Type*} [Fintype V] (infra : Infrastructure V) :
    totalFlagWeight infra = ∑ i : V, flagWeight infra i := by
  rfl

/-- Nonnegativity of `totalFlagWeight infra`. -/
theorem totalFlagWeight_nonneg {V : Type*} [Fintype V] (infra : Infrastructure V) :
    0 ≤ totalFlagWeight infra :=
  Finset.sum_nonneg fun i _ ↦ flagWeight_nonneg infra i

/-- First Hamiltonian component `H₁(FS) = ∑ i, IS_i * (IS_i - FS_i)^2` favoring proximity to
initial scores with stiffness proportional to `IS_i` (Eq. (2), `main.tex:161`). -/
def hamiltonianH1 {V : Type*} [Fintype V] (infra : Infrastructure V) (fs : V → ℝ) : ℝ :=
  ∑ i : V, infra.initScore i * (infra.initScore i - fs i) ^ 2

/-- Evaluation formula for `hamiltonianH1`. -/
theorem hamiltonianH1_eq {V : Type*} [Fintype V] (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH1 infra fs = ∑ i : V, infra.initScore i * (infra.initScore i - fs i) ^ 2 := by
  rfl

/-- Second Hamiltonian component `H₂(FS) = -∑_{i < j} S_{ij} * FS_i * FS_j` amplifying final
risk on strongly interconnected nodes (Eq. (3), `main.tex:170`). -/
def hamiltonianH2 {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) (fs : V → ℝ) : ℝ :=
  -(∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * fs i * fs j else 0)

/-- Evaluation formula for `hamiltonianH2`. -/
theorem hamiltonianH2_eq {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH2 infra fs =
      -(∑ i : V, ∑ j : V, if i < j then infra.connStrength i j * fs i * fs j else 0) := by
  rfl

/-- Third Hamiltonian component `H₃(FS) = ∑ i, (FS_i - (∑_{j ∈ N(i)} FS_j) / |N(i)|)^2`
encoding local neighbor-average influence (Eq. (4), `main.tex:179`). -/
noncomputable def hamiltonianH3 {V : Type*} [Fintype V]
    (infra : Infrastructure V) [DecidableRel infra.graph.Adj] (fs : V → ℝ) : ℝ :=
  ∑ i : V,
    (fs i - (∑ j ∈ infra.graph.neighborFinset i, fs j) / (infra.graph.degree i : ℝ)) ^ 2

/-- Evaluation formula for `hamiltonianH3`. -/
theorem hamiltonianH3_eq {V : Type*} [Fintype V]
    (infra : Infrastructure V) [DecidableRel infra.graph.Adj] (fs : V → ℝ) :
    hamiltonianH3 infra fs =
      ∑ i : V,
        (fs i -
          (∑ j ∈ infra.graph.neighborFinset i, fs j) / (infra.graph.degree i : ℝ)) ^ 2 := by
  rfl

/-- Fourth Hamiltonian component
`H₄(FS) = -∑_{i < j} (f_i^{no_update} + f_i^{internet} + f_j^{no_update} + f_j^{internet}) *`
`(FS_i + FS_j)` encoding exposure and unpatched-system risk amplification (Eq. (5),
`main.tex:188`). -/
def hamiltonianH4 {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) (fs : V → ℝ) : ℝ :=
  -(∑ i : V, ∑ j : V,
      if i < j then (flagWeight infra i + flagWeight infra j) * (fs i + fs j) else 0)

/-- Evaluation formula for `hamiltonianH4`. -/
theorem hamiltonianH4_eq {V : Type*} [Fintype V] [LinearOrder V]
    (infra : Infrastructure V) (fs : V → ℝ) :
    hamiltonianH4 infra fs =
      -(∑ i : V, ∑ j : V,
          if i < j then (flagWeight infra i + flagWeight infra j) * (fs i + fs j) else 0) := by
  rfl

/-- Fifth Hamiltonian component `H₅(FS) = -∑_{i : IS_i ≥ 7} FS_i` penalizing score reductions on
critical nodes with initial score at least `7` (Eq. (6), `main.tex:198`). -/
noncomputable def hamiltonianH5 {V : Type*} [Fintype V]
    (infra : Infrastructure V) (fs : V → ℝ) : ℝ := by
  classical
  exact -(∑ i : V, if (7 : ℝ) ≤ infra.initScore i then fs i else 0)

/-- Evaluation formula for `hamiltonianH5` with any decidability instance for `7 ≤ IS_i`. -/
theorem hamiltonianH5_eq_neg_sum_ite {V : Type*} [Fintype V]
    (infra : Infrastructure V) (fs : V → ℝ)
    [∀ i : V, Decidable ((7 : ℝ) ≤ infra.initScore i)] :
    hamiltonianH5 infra fs =
      -(∑ i : V, if (7 : ℝ) ≤ infra.initScore i then fs i else 0) := by
  unfold hamiltonianH5
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (7 : ℝ) ≤ infra.initScore i <;> simp [h]

/-- Filtered-sum evaluation formula for `hamiltonianH5`. -/
theorem hamiltonianH5_eq_neg_sum_filter {V : Type*} [Fintype V]
    (infra : Infrastructure V) (fs : V → ℝ)
    [DecidablePred fun i : V ↦ (7 : ℝ) ≤ infra.initScore i] :
    hamiltonianH5 infra fs =
      -(∑ i ∈ Finset.univ.filter (fun i : V ↦ (7 : ℝ) ≤ infra.initScore i), fs i) := by
  rw [hamiltonianH5_eq_neg_sum_ite, Finset.sum_filter]

/-- Number of critical nodes satisfying `IS_i ≥ 7` (`main.tex:195-198`). -/
noncomputable def criticalNodeCount {V : Type*} [Fintype V] (infra : Infrastructure V) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : V ↦ (7 : ℝ) ≤ infra.initScore i).card

/-- Filtered-cardinality formula for `criticalNodeCount`. -/
theorem criticalNodeCount_eq_card_filter {V : Type*} [Fintype V] (infra : Infrastructure V)
    [DecidablePred fun i : V ↦ (7 : ℝ) ≤ infra.initScore i] :
    criticalNodeCount infra =
      (Finset.univ.filter fun i : V ↦ (7 : ℝ) ≤ infra.initScore i).card := by
  unfold criticalNodeCount
  congr 1
  ext i
  simp

/-- Composite cyber-risk Hamiltonian `H = λ₁ H₁ + λ₂ H₂ + λ₃ H₃ + λ₄ H₄ + λ₅ H₅`
(Eq. (1), `main.tex:148`). -/
noncomputable def totalHamiltonian {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) (infra : Infrastructure V)
    [DecidableRel infra.graph.Adj] (fs : V → ℝ) : ℝ :=
  w.lam1 * hamiltonianH1 infra fs + w.lam2 * hamiltonianH2 infra fs +
    w.lam3 * hamiltonianH3 infra fs + w.lam4 * hamiltonianH4 infra fs +
    w.lam5 * hamiltonianH5 infra fs

/-- Evaluation formula for `totalHamiltonian`. -/
theorem totalHamiltonian_eq {V : Type*} [Fintype V] [LinearOrder V]
    (w : HamiltonianWeights) (infra : Infrastructure V)
    [DecidableRel infra.graph.Adj] (fs : V → ℝ) :
    totalHamiltonian w infra fs =
      w.lam1 * hamiltonianH1 infra fs + w.lam2 * hamiltonianH2 infra fs +
        w.lam3 * hamiltonianH3 infra fs + w.lam4 * hamiltonianH4 infra fs +
        w.lam5 * hamiltonianH5 infra fs := by
  rfl

/-- Random-walk graph Laplacian `L_rw = D⁻¹ L_G` built from Mathlib's `SimpleGraph.lapMatrix`. -/
noncomputable def rwLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ G.lapMatrix ℝ i j / (G.degree i : ℝ)

/-- Entrywise formula for `rwLaplacian`. -/
theorem rwLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    rwLaplacian G i j = G.lapMatrix ℝ i j / (G.degree i : ℝ) := by
  rfl

/-- Action of `rwLaplacian G` on a risk vector `fs` equals `((G.lapMatrix ℝ *ᵥ fs) i) / d_i`. -/
theorem rwLaplacian_mulVec_apply_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (fs : V → ℝ) (i : V) :
    (rwLaplacian G *ᵥ fs) i = (G.lapMatrix ℝ *ᵥ fs) i / (G.degree i : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, rwLaplacian_apply, div_eq_mul_inv, mul_right_comm,
    ← Finset.sum_mul]

/-- For every non-isolated vertex `i` (`0 < G.degree i`), `(rwLaplacian G *ᵥ fs) i` equals the
deviation `fs i - (∑ j ∈ N(i), fs j) / |N(i)|` appearing in Eq. (4) (`main.tex:179`). -/
theorem rwLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (fs : V → ℝ) {i : V} (hdeg : 0 < G.degree i) :
    (rwLaplacian G *ᵥ fs) i =
      fs i - (∑ j ∈ G.neighborFinset i, fs j) / (G.degree i : ℝ) := by
  rw [rwLaplacian_mulVec_apply_div, SimpleGraph.lapMatrix_mulVec_apply, sub_div]
  have hdegR : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdeg)
  rw [mul_div_cancel_left₀ _ hdegR]

/-- Real risk score in `{1, …, 10}` corresponding to `r : Fin 10` (`main.tex:91`). -/
def scoreVal (r : Fin 10) : ℝ :=
  (r.val + 1 : ℕ)

@[simp]
theorem scoreVal_mk (k : ℕ) (hk : k < 10) : scoreVal ⟨k, hk⟩ = ((k + 1 : ℕ) : ℝ) := by rfl

/-- Evaluation formula for `scoreVal`. -/
theorem scoreVal_eq (r : Fin 10) : scoreVal r = (r.val + 1 : ℕ) := by rfl

/-- Lower bound `1 ≤ scoreVal r`. -/
theorem one_le_scoreVal (r : Fin 10) : 1 ≤ scoreVal r := by
  rw [scoreVal_eq]
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le r.val)

/-- Upper bound `scoreVal r ≤ 10`. -/
theorem scoreVal_le_ten (r : Fin 10) : scoreVal r ≤ 10 := by
  rw [scoreVal_eq]
  exact_mod_cast Nat.succ_le_of_lt r.isLt

/-- Positivity `0 < scoreVal r`. -/
theorem scoreVal_pos (r : Fin 10) : 0 < scoreVal r :=
  lt_of_lt_of_le zero_lt_one (one_le_scoreVal r)

/-- Real-valued risk profile `V → ℝ` decoded from discrete scores `r : V → Fin 10`. -/
def scoreProfile {V : Type*} (r : V → Fin 10) : V → ℝ :=
  fun i ↦ scoreVal (r i)

@[simp]
theorem scoreProfile_apply {V : Type*} (r : V → Fin 10) (i : V) :
    scoreProfile r i = scoreVal (r i) := by rfl

/-- Injectivity of `scoreVal : Fin 10 → ℝ`. -/
theorem scoreVal_injective : Function.Injective scoreVal := by
  intro a b hab
  rw [scoreVal_eq, scoreVal_eq] at hab
  have hnat : a.val + 1 = b.val + 1 := by exact_mod_cast hab
  exact Fin.ext (Nat.succ.inj hnat)

/-- Injectivity of `scoreProfile : (V → Fin 10) → (V → ℝ)`. -/
theorem scoreProfile_injective {V : Type*} : Function.Injective (@scoreProfile V) := by
  intro r₁ r₂ h
  ext i
  exact congrArg Fin.val (scoreVal_injective (congrFun h i))

/-- Continuous risk-score box `[1, 10]^V` (`main.tex:91`). -/
def riskBox (V : Type*) : Set (V → ℝ) :=
  {fs | ∀ i, 1 ≤ fs i ∧ fs i ≤ 10}

/-- Membership characterization for `riskBox`. -/
theorem mem_riskBox_iff {V : Type*} {fs : V → ℝ} :
    fs ∈ riskBox V ↔ ∀ i, 1 ≤ fs i ∧ fs i ≤ 10 := by
  rfl

/-- Every discrete score profile lies in `riskBox V`. -/
theorem scoreProfile_mem_riskBox {V : Type*} (r : V → Fin 10) :
    scoreProfile r ∈ riskBox V :=
  fun i ↦ ⟨one_le_scoreVal (r i), scoreVal_le_ten (r i)⟩

/-- Replacing initial scores by `newInit` in an infrastructure network, used in the recursive
QUBO minimization procedure (`main.tex:318`). -/
@[expose]
def Infrastructure.withInitScore {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) : Infrastructure V where
  graph := infra.graph
  initScore := newInit
  connStrength := infra.connStrength
  noUpdate := infra.noUpdate
  internetExposed := infra.internetExposed

@[simp]
theorem Infrastructure.withInitScore_graph {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) : (infra.withInitScore newInit).graph = infra.graph := by rfl

@[simp]
theorem Infrastructure.withInitScore_initScore {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) : (infra.withInitScore newInit).initScore = newInit := by rfl

@[simp]
theorem Infrastructure.withInitScore_connStrength {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) : (infra.withInitScore newInit).connStrength = infra.connStrength := by rfl

@[simp]
theorem Infrastructure.withInitScore_noUpdate {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) : (infra.withInitScore newInit).noUpdate = infra.noUpdate := by rfl

@[simp]
theorem Infrastructure.withInitScore_internetExposed {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) :
    (infra.withInitScore newInit).internetExposed = infra.internetExposed := by rfl

/-- Replacing initial scores preserves decidability of graph adjacency. -/
instance Infrastructure.instDecidableRelWithInitScoreAdj {V : Type*} (infra : Infrastructure V)
    (newInit : V → ℝ) [h : DecidableRel infra.graph.Adj] :
    DecidableRel (infra.withInitScore newInit).graph.Adj :=
  h

/-- Helper identity converting an ordered strict pair sum `2 * ∑_{i < j} f i j` into the full
double sum `∑ i, ∑ j, f i j` whenever `f` is symmetric and vanishes on the diagonal. -/
theorem two_mul_sum_lt_eq_sum_sum {V : Type*} [Fintype V] [LinearOrder V]
    (f : V → V → ℝ) (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ i : V, ∑ j : V, if i < j then f i j else 0) = ∑ i : V, ∑ j : V, f i j := by
  have hswap :
      (∑ i : V, ∑ j : V, if j < i then f i j else 0) =
        ∑ i : V, ∑ j : V, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hsymm]
  have hsplit : ∀ i j : V,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hdiag]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  calc
    2 * (∑ i : V, ∑ j : V, if i < j then f i j else 0)
        = (∑ i : V, ∑ j : V, if i < j then f i j else 0) +
            (∑ i : V, ∑ j : V, if j < i then f i j else 0) := by
          rw [hswap, two_mul]
    _ = ∑ i : V, ∑ j : V, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ i : V, ∑ j : V, f i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hsplit i j).symm

end Papers.arxiv_2512_18305

end
