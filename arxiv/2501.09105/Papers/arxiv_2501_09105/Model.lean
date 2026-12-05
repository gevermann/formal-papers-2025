module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmoumene Boulahia, Soheir Belaloui,
   "Reliability of three-state k-out-of-n:G system with non-homogeneous Markov dependent
   components", arXiv:2501.09105 (v1), https://arxiv.org/abs/2501.09105v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Probability.Kernel.Matrix.Basic

import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-!
# Three-State $k$-out-of-$n:G$ Systems with Non-Homogeneous Markov Components

This module formalizes the probabilistic model of a three-state $k$-out-of-$n:G$ reliability
system with non-homogeneous Markov-dependent components from Sections 1 and 2 of Boulahia and
Belaloui (`arXiv:2501.09105v1`):

1. **Component state counts and generalized system state (`aboveStateCount`, `systemState`)**:
   each component $u \in \{1, \dots, n\}$ occupies a state $X_u \in \{0, 1, 2\}$ (`Fin 3`, where
   `0` denotes complete failure, `1` partial working, and `2` perfect functioning). Given
   thresholds $k_1, k_2 \in \mathbb{N}$ (Huang et al. 2000), the system is in state `2` iff at
   least $k_2$ components are in state `2`, and in state `1` or above iff at least $k_1$
   components are in state `1` or above or at least $k_2$ components are in state `2`.
2. **Non-homogeneous Markov chain trajectory law (`chainLaw`, `stdChainLaw`)**: given a
   sequence of $3 \times 3$ row-stochastic transition matrices
   `P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)` and initial distribution `μ₀ : Measure (Fin 3)`
   (specializing to `Measure.dirac 0` when $\Pr\{X_0 = 0\} = 1$), the component trajectory law on
   `ℕ → Fin 3` is realized via `ProbabilityTheory.inhomMarkovChainLaw` and
   `Matrix.rowStochastic.toKernel`, satisfying the finite-path product formula
   `chainLaw_prefix_prob` and finite-cylinder sum formula `chainLaw_prefix_event_prob`.
3. **System reliability and state distribution probabilities (`systemAboveProb`,
   `systemStateProb`)**: exact partition identities `systemStateProb_zero_add_one_add_two` and
   simplifications for increasing ($k_1 \le k_2$) and decreasing ($k_1 \ge k_2$) systems,
   together with duality to three-state $k$-out-of-$n:F$ systems (Zuo and Tian 2006).

## Main declarations

* `aboveStateCount`, `aboveStateCount_zero`, `aboveStateCount_succ`, `aboveStateCount_le`,
  `aboveStateCount_anti`, `aboveStateCount_eq_zero_of_gt_two`.
* `systemState`, `systemState_eq_two_iff`, `systemState_eq_one_iff`, `systemState_eq_zero_iff`,
  `one_le_systemState_iff`, `two_le_systemState_iff`, `one_le_systemState_iff_of_le`,
  `dualFSystemState`, `dualFSystemState_eq_systemState`.
* `chainLaw`, `stdChainLaw`, `chainLaw_prefix_prob`, `stdChainLaw_prefix_prob`,
  `chainLaw_prefix_event_prob`, `initDistVec`, `stdInitRowVec`, `onesColVec`.
* `systemAboveProb`, `systemStateProb`, `systemStateProb_two_eq`, `systemStateProb_one_eq`,
  `systemStateProb_zero_eq`, `systemStateProb_zero_add_one_add_two`,
  `systemAboveProb_one_eq_of_le`, `systemAboveProb_two_eq`, `systemStateProb_one_eq_sub_of_le`.

## Source correspondence

* `arXiv:2501.09105v1`, Section 1 (Eq. (1)) and Section 2 (Eqs. (2), (8)–(10), (11)–(12)):
  `aboveStateCount`, `systemState`, `chainLaw`, `stdChainLaw`, `chainLaw_prefix_prob`,
  `systemAboveProb`, `systemStateProb`.
* `arXiv:2501.09105v1`, Section 4 (Conclusion, three-state $k$-out-of-$n:F$ duality):
  `dualFSystemState`, `dualFSystemState_eq_systemState`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for numerical evaluation
discrepancies in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2501_09105

open Finset MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Component Counts and Three-State $k$-out-of-$n:G$ System State -/

/-- The number `N_{n,j}` of components among `1, ..., n` whose state in `x : ℕ → Fin 3` is at
least `j : ℕ`. -/
def aboveStateCount (x : ℕ → Fin 3) (n j : ℕ) : ℕ :=
  #{c ∈ Finset.range n | j ≤ (x (c + 1)).1}

/-- Definitional unfolding lemma for `aboveStateCount`. -/
theorem aboveStateCount_def (x : ℕ → Fin 3) (n j : ℕ) :
    aboveStateCount x n j = #{c ∈ Finset.range n | j ≤ (x (c + 1)).1} :=
  rfl

/-- When `n = 0`, the count of components at or above level `j` is `0`. -/
@[simp]
theorem aboveStateCount_zero (x : ℕ → Fin 3) (j : ℕ) : aboveStateCount x 0 j = 0 := by
  simp [aboveStateCount]

/-- One-step recursion adding component `n + 1` to `aboveStateCount`. -/
theorem aboveStateCount_succ (x : ℕ → Fin 3) (n j : ℕ) :
    aboveStateCount x (n + 1) j =
      aboveStateCount x n j + if j ≤ (x (n + 1)).1 then 1 else 0 := by
  simp only [aboveStateCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · rw [add_zero]

/-- At most `n` components out of `n` can be in state `j` or above. -/
theorem aboveStateCount_le (x : ℕ → Fin 3) (n j : ℕ) : aboveStateCount x n j ≤ n := by
  calc
    aboveStateCount x n j ≤ #(Finset.range n) := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

/-- Every component in state `2` is also in state `1` or above, so `N_{n,2} ≤ N_{n,1}`. -/
theorem aboveStateCount_anti (x : ℕ → Fin 3) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    aboveStateCount x n j ≤ aboveStateCount x n i := by
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
  exact ⟨hc.1, hij.trans hc.2⟩

/-- Since component states lie in `{0, 1, 2}`, no component has state `≥ j` when `2 < j`. -/
theorem aboveStateCount_eq_zero_of_gt_two (x : ℕ → Fin 3) (n : ℕ) {j : ℕ} (hj : 2 < j) :
    aboveStateCount x n j = 0 := by
  rw [aboveStateCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hle
  have hlt : (x (c + 1)).1 < 3 := (x (c + 1)).2
  omega

/-- State of a generalized three-state $k$-out-of-$n:G$ system with thresholds `(k₁, k₂)`
(Huang et al. 2000; Section 1, p. 2):
- state `2` (perfect functioning) iff `k₂ ≤ N_{n,2}`,
- state `1` (partial working) iff `k₁ ≤ N_{n,1}` and `N_{n,2} < k₂`,
- state `0` (complete failure) otherwise. -/
def systemState (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) : Fin 3 :=
  if k₂ ≤ aboveStateCount x n 2 then 2
  else if k₁ ≤ aboveStateCount x n 1 then 1
  else 0

/-- Characterization of system state `2` (`R²(n)` event). -/
@[simp]
theorem systemState_eq_two_iff (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) :
    systemState k₁ k₂ x n = 2 ↔ k₂ ≤ aboveStateCount x n 2 := by
  unfold systemState
  split_ifs <;> simp_all

/-- Characterization of system state `1` (`r¹(n)` event). -/
@[simp]
theorem systemState_eq_one_iff (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) :
    systemState k₁ k₂ x n = 1 ↔ k₁ ≤ aboveStateCount x n 1 ∧ aboveStateCount x n 2 < k₂ := by
  unfold systemState
  split_ifs <;> simp_all

/-- Characterization of system state `0` (`r⁰(n)` event). -/
@[simp]
theorem systemState_eq_zero_iff (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) :
    systemState k₁ k₂ x n = 0 ↔ aboveStateCount x n 1 < k₁ ∧ aboveStateCount x n 2 < k₂ := by
  unfold systemState
  split_ifs <;> simp_all

/-- The system is in state `2` or above iff `k₂ ≤ N_{n,2}`. -/
@[simp]
theorem two_le_systemState_iff (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) :
    (2 : Fin 3) ≤ systemState k₁ k₂ x n ↔ k₂ ≤ aboveStateCount x n 2 := by
  unfold systemState
  split_ifs with h2 h1
  · simp [h2]
  · simp only [Fin.reduceLE, false_iff, not_le]
    omega
  · simp only [Fin.reduceLE, false_iff, not_le]
    omega

/-- The system is in state `1` or above iff `k₁ ≤ N_{n,1}` or `k₂ ≤ N_{n,2}`. -/
@[simp]
theorem one_le_systemState_iff (k₁ k₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) :
    (1 : Fin 3) ≤ systemState k₁ k₂ x n ↔
      k₁ ≤ aboveStateCount x n 1 ∨ k₂ ≤ aboveStateCount x n 2 := by
  unfold systemState
  split_ifs <;> simp_all

/-- For an increasing three-state $k$-out-of-$n:G$ system (`k₁ ≤ k₂`), the system is in state `1`
or above iff `k₁ ≤ N_{n,1}` (Section 2.1, Eq. (2)). -/
theorem one_le_systemState_iff_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℕ → Fin 3) (n : ℕ) :
    (1 : Fin 3) ≤ systemState k₁ k₂ x n ↔ k₁ ≤ aboveStateCount x n 1 := by
  rw [one_le_systemState_iff]
  refine ⟨fun h ↦ h.elim id fun h2 ↦ ?_, Or.inl⟩
  exact hk.trans (h2.trans (aboveStateCount_anti x n (by norm_num)))

/-- Dual three-state $k$-out-of-$n:F$ system state (Zuo and Tian 2006; Section 4 Conclusion):
for failure thresholds `(f₁, f₂)` with `f₁ ≤ n` and `f₂ ≤ n`, the system fails to reach state `j`
iff at least `f_j` components have state `< j`. -/
def dualFSystemState (f₁ f₂ : ℕ) (x : ℕ → Fin 3) (n : ℕ) : Fin 3 :=
  if f₂ ≤ n - aboveStateCount x n 2 then
    if f₁ ≤ n - aboveStateCount x n 1 then 0 else 1
  else 2

/-- Every three-state $k$-out-of-$n:F$ system with thresholds `(f₁, f₂)` (`f₁ ≤ n`, `f₂ ≤ n`)
coincides with the three-state $k$-out-of-$n:G$ system with thresholds
`(n + 1 - f₁, n + 1 - f₂)`. -/
theorem dualFSystemState_eq_systemState {f₁ f₂ n : ℕ} (hfn₁ : f₁ ≤ n) (hfn₂ : f₂ ≤ n)
    (x : ℕ → Fin 3) :
    dualFSystemState f₁ f₂ x n = systemState (n + 1 - f₁) (n + 1 - f₂) x n := by
  have hle1 : aboveStateCount x n 1 ≤ n := aboveStateCount_le x n 1
  have hle2 : aboveStateCount x n 2 ≤ n := aboveStateCount_le x n 2
  unfold dualFSystemState systemState
  split_ifs with h2 h1 g2 g1 <;> omega

/-! ### 2. Non-Homogeneous Markov Chain Trajectory Law -/

/-- Canonical Ionescu–Tulcea path law on `ℕ → Fin 3` for a non-homogeneous Markov chain with
initial distribution `μ₀ : Measure (Fin 3)` and step transition matrices
`P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)`. -/
noncomputable def chainLaw (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) : Measure (ℕ → Fin 3) :=
  ProbabilityTheory.inhomMarkovChainLaw μ₀ (fun c ↦ Matrix.rowStochastic.toKernel (P c))

/-- Standard trajectory law started deterministically in state `0` (`Pr{X₀ = 0} = 1`), matching
Theorems 1 and 2 of Boulahia and Belaloui (`arXiv:2501.09105v1`). -/
noncomputable def stdChainLaw (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) : Measure (ℕ → Fin 3) :=
  chainLaw (Measure.dirac 0) P

instance instIsProbabilityMeasureChainLaw (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) : IsProbabilityMeasure (chainLaw μ₀ P) := by
  unfold chainLaw
  infer_instance

instance instIsProbabilityMeasureStdChainLaw (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) :
    IsProbabilityMeasure (stdChainLaw P) :=
  instIsProbabilityMeasureChainLaw (Measure.dirac 0) P

/-- Initial probability row vector `(μ₀ {0}, μ₀ {1}, μ₀ {2})` in `Fin 3 → ℝ`. -/
noncomputable def initDistVec (μ₀ : Measure (Fin 3)) : Fin 3 → ℝ :=
  fun a ↦ (μ₀ {a}).toReal

theorem initDistVec_apply (μ₀ : Measure (Fin 3)) (a : Fin 3) :
    initDistVec μ₀ a = (μ₀ {a}).toReal :=
  rfl

/-- Standard initial row vector `bar(1) = (1, 0, 0)` corresponding to `Pr{X₀ = 0} = 1`. -/
def stdInitRowVec : Fin 3 → ℝ := ![1, 0, 0]

@[simp]
theorem stdInitRowVec_zero : stdInitRowVec 0 = 1 :=
  rfl

@[simp]
theorem stdInitRowVec_one : stdInitRowVec 1 = 0 :=
  rfl

@[simp]
theorem stdInitRowVec_two : stdInitRowVec 2 = 0 :=
  rfl

/-- All-ones column vector `1 = (1, 1, 1)^T`. -/
def onesColVec : Fin 3 → ℝ := fun _ ↦ 1

@[simp]
theorem onesColVec_apply (a : Fin 3) : onesColVec a = 1 :=
  rfl

/-- Ordered left-to-right product `M 0 * M 1 * ... * M (n - 1)` in an arbitrary monoid
(such as non-commutative matrix rings). -/
def matProd {α : Type*} [Monoid α] (M : ℕ → α) : ℕ → α
  | 0 => 1
  | n + 1 => matProd M n * M n

@[simp]
theorem matProd_zero {α : Type*} [Monoid α] (M : ℕ → α) : matProd M 0 = 1 :=
  rfl

@[simp]
theorem matProd_succ {α : Type*} [Monoid α] (M : ℕ → α) (n : ℕ) :
    matProd M (n + 1) = matProd M n * M n :=
  rfl

theorem matProd_congr {α : Type*} [Monoid α] {M N : ℕ → α} {n : ℕ}
    (h : ∀ c < n, M c = N c) : matProd M n = matProd N n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matProd_succ, matProd_succ, ih (fun c hc ↦ h c (Nat.lt_succ_of_lt hc)),
      h n (Nat.lt_succ_self n)]

theorem matProd_const {α : Type*} [Monoid α] (A : α) (n : ℕ) :
    matProd (fun _ ↦ A) n = A ^ n := by
  induction n with
  | zero => exact (pow_zero A).symm
  | succ n ih => rw [matProd_succ, ih, pow_succ]

@[simp]
theorem initDistVec_dirac_zero : initDistVec (Measure.dirac (0 : Fin 3)) = stdInitRowVec := by
  ext i
  fin_cases i <;> simp [initDistVec, stdInitRowVec]

private lemma measurable_of_prefix {α : Type*} [MeasurableSpace α]
    (n : ℕ) (f : (Fin (n + 1) → Fin 3) → α) :
    Measurable fun ω : ℕ → Fin 3 ↦ f fun i ↦ ω i.1 :=
  Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)

private lemma chainLaw_prefix_measure (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) (w : Fin (n + 1) → Fin 3) :
    chainLaw μ₀ P {ω | ∀ i : Fin (n + 1), ω i.1 = w i} =
      μ₀ {w 0} * ∏ c : Fin n, (((P c.1).val (w c.castSucc) (w c.succ) : ℝ≥0) : ℝ≥0∞) := by
  let κ : ℕ → Kernel (Fin 3) (Fin 3) := fun c ↦ Matrix.rowStochastic.toKernel (P c)
  have hprefix : ∀ (m : ℕ) (v : Fin (m + 1) → Fin 3),
      ((inhomMarkovChainLaw μ₀ κ).map fun ω (i : Fin (m + 1)) ↦ ω i.1) {v} =
        μ₀ {v 0} * ∏ c : Fin m, κ c.1 (v c.castSucc) {v c.succ} := by
    intro m
    induction m with
    | zero =>
      intro v
      have hc : (fun (ω : ℕ → Fin 3) (i : Fin 1) ↦ ω i.1) =
          (fun (a : Fin 3) (_ : Fin 1) ↦ a) ∘ (fun ω : ℕ → Fin 3 ↦ ω 0) := by
        funext ω i
        simp
      have hpre : (fun (a : Fin 3) (_ : Fin 1) ↦ a) ⁻¹' {v} = {v 0} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        exact ⟨fun h ↦ h 0, fun h i ↦ by rw [h, Subsingleton.elim (0 : Fin 1) i]⟩
      rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), inhomMarkovChainLaw_map_eval_zero,
        Measure.map_apply (by fun_prop) (measurableSet_singleton v), hpre]
      simp
    | succ m ih =>
      intro v
      let e : ((_ : ↥(Finset.Iic m)) → Fin 3) ≃ᵐ (Fin (m + 1) → Fin 3) :=
        (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.Iic m) ↦ Fin 3)
          ((Finset.Iic m).orderIsoOfFin (k := m + 1) (by simp))).symm
      have he_apply : ∀ (u : (_ : ↥(Finset.Iic m)) → Fin 3) (i : Fin (m + 1)),
          e u i = u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩ := by
        intro u i
        change u ((Finset.Iic m).orderIsoOfFin (k := m + 1) (by simp) i) = _
        congr 1
        ext
        rw [Finset.coe_orderIsoOfFin_apply]
        symm
        exact congrFun (Finset.orderEmbOfFin_unique (by simp)
          (fun j ↦ Finset.mem_Iic.2 (Nat.le_of_lt_succ j.2)) Fin.val_strictMono) i
      have hmap : Measurable (Prod.map e (id : Fin 3 → Fin 3)) := e.measurable.prodMap measurable_id
      have hcomp_prefix : (fun (ω : ℕ → Fin 3) (i : Fin (m + 1)) ↦ ω i.1) =
          e ∘ Preorder.frestrictLe m := by
        funext ω i
        exact (he_apply (Preorder.frestrictLe m ω) i).symm
      have hstep : inhomMarkovStep κ m =
          ((κ m).comap (fun y : Fin (m + 1) → Fin 3 ↦ y (Fin.last m))
            (measurable_pi_apply (Fin.last m))).comap e e.measurable := by
        ext u s _
        simp [inhomMarkovStep_def, Kernel.comap_apply, he_apply]
      have hjoint : (inhomMarkovChainLaw μ₀ κ).map
          (fun ω ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1))) =
            ((inhomMarkovChainLaw μ₀ κ).map fun ω (i : Fin (m + 1)) ↦ ω i.1) ⊗ₘ
              (κ m).comap (fun y : Fin (m + 1) → Fin 3 ↦ y (Fin.last m))
                (measurable_pi_apply (Fin.last m)) := by
        calc (inhomMarkovChainLaw μ₀ κ).map
              (fun ω ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1)))
          _ = ((inhomMarkovChainLaw μ₀ κ).map
                (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1)))).map
                (Prod.map e (id : Fin 3 → Fin 3)) := by
              rw [Measure.map_map hmap (by fun_prop)]
              congr 1
              funext ω
              apply Prod.ext
              · exact congrFun hcomp_prefix ω
              · rfl
          _ = (((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe m)) ⊗ₘ
                inhomMarkovStep κ m).map (Prod.map e (id : Fin 3 → Fin 3)) := by
              rw [inhomMarkovChainLaw_def,
                Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
          _ = ((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe m)).map e ⊗ₘ
                (κ m).comap (fun y : Fin (m + 1) → Fin 3 ↦ y (Fin.last m))
                  (measurable_pi_apply (Fin.last m)) := by
              rw [hstep]
              exact Measure.map_prodMap_compProd_comap _ _ e.measurable
          _ = _ := by
              rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe m), ← hcomp_prefix]
      have hpre : (fun (ω : ℕ → Fin 3) (i : Fin (m + 2)) ↦ ω i.1) ⁻¹' {v} =
          (fun ω ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1))) ⁻¹'
            {(Fin.init v, v (Fin.last (m + 1)))} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
        refine ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (m + 1))⟩, fun h i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact h.2
        · exact h.1 j
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton v), hpre,
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        hjoint, Measure.compProd_apply (measurableSet_singleton _)]
      have hint : ∀ y : Fin (m + 1) → Fin 3,
          ((κ m).comap (fun z : Fin (m + 1) → Fin 3 ↦ z (Fin.last m))
            (measurable_pi_apply (Fin.last m))) y
              (Prod.mk y ⁻¹' ({(Fin.init v, v (Fin.last (m + 1)))} :
                Set ((Fin (m + 1) → Fin 3) × Fin 3))) =
            Set.indicator {Fin.init v}
              (fun _ ↦ κ m (v (Fin.last m).castSucc) {v (Fin.last (m + 1))}) y := by
        intro y
        by_cases hy : y = Fin.init v
        · subst hy
          have hfibre : (Prod.mk (Fin.init v) ⁻¹'
              ({(Fin.init v, v (Fin.last (m + 1)))} :
                Set ((Fin (m + 1) → Fin 3) × Fin 3))) = {v (Fin.last (m + 1))} := by
            ext c; simp
          rw [hfibre, Kernel.comap_apply]
          simp [Fin.init]
        · have hfibre : (Prod.mk y ⁻¹'
              ({(Fin.init v, v (Fin.last (m + 1)))} :
                Set ((Fin (m + 1) → Fin 3) × Fin 3))) = ∅ := by
            ext c; simp [hy]
          rw [hfibre]
          simp [hy]
      rw [lintegral_congr hint, lintegral_indicator (measurableSet_singleton _),
        setLIntegral_const, ih (Fin.init v), Fin.prod_univ_castSucc]
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [Fin.init, Fin.castSucc_zero, hsucc, Fin.succ_castSucc, Fin.val_last]
      ac_rfl
  have hmeas_pre : (fun (ω : ℕ → Fin 3) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w} =
      {ω | ∀ i : Fin (n + 1), ω i.1 = w i} := by
    ext ω
    simp [funext_iff]
  have h := hprefix n w
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w), hmeas_pre] at h
  rw [chainLaw, h]
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp [κ, Matrix.rowStochastic.toKernel_apply_singleton]

/-- **Finite-path product probability formula** (Eq. (1)): the real probability that the
non-homogeneous Markov chain `chainLaw μ₀ P` follows finite path `(w 0, w 1, ..., w n)` is
`μ₀ {w 0} * ∏_{c=0}^{n-1} P_c(w_c, w_{c+1})`. -/
theorem chainLaw_prefix_prob (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) (w : Fin (n + 1) → Fin 3) :
    (chainLaw μ₀ P).real {ω | ∀ i : Fin (n + 1), ω i.1 = w i} =
      (μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ) := by
  rw [Measure.real, chainLaw_prefix_measure μ₀ P n w, ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  simp

/-- Finite-path product probability for `stdChainLaw P` (`Pr{X₀ = 0} = 1`): paths with `w 0 ≠ 0`
have probability `0`, and paths with `w 0 = 0` have probability `∏ c, P_c(w_c, w_{c+1})`. -/
theorem stdChainLaw_prefix_prob (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n : ℕ) (w : Fin (n + 1) → Fin 3) :
    (stdChainLaw P).real {ω | ∀ i : Fin (n + 1), ω i.1 = w i} =
      if w 0 = 0 then ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ) else 0 := by
  rw [stdChainLaw, chainLaw_prefix_prob]
  by_cases h0 : w 0 = 0
  · simp [h0]
  · simp [h0, Ne.symm h0]

/-- **Finite-cylinder probability sum formula**: for any predicate `Q` depending only on the
finite trajectory `(ω 0, ..., ω n)`, its real probability under `chainLaw μ₀ P` equals the finite
sum of path probabilities over all `w : Fin (n + 1) → Fin 3` satisfying `Q w`. -/
theorem chainLaw_prefix_event_prob (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ)
    (Q : (Fin (n + 1) → Fin 3) → Prop) [DecidablePred Q] :
    (chainLaw μ₀ P).real {ω | Q fun i : Fin (n + 1) ↦ ω i.1} =
      ∑ w : Fin (n + 1) → Fin 3,
        if Q w then (μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ)
        else 0 := by
  classical
  let E : (Fin (n + 1) → Fin 3) → Set (ℕ → Fin 3) :=
    fun w ↦ {ω | ∀ i : Fin (n + 1), ω i.1 = w i}
  have hmeas : ∀ w ∈ Finset.univ.filter Q, MeasurableSet (E w) := by
    intro w _
    have hm : Measurable (fun ω : ℕ → Fin 3 ↦ (fun i : Fin (n + 1) ↦ ω i.1) = w) :=
      measurable_of_prefix n (fun v ↦ v = w)
    convert hm (measurableSet_singleton True) using 1
    ext ω
    simp [E, funext_iff]
  have hdisj : ((Finset.univ.filter Q : Finset (Fin (n + 1) → Fin 3)) :
      Set (Fin (n + 1) → Fin 3)).PairwiseDisjoint E :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne (funext fun i ↦ (hw₁ i).symm.trans (hw₂ i))
  have hunion : (⋃ w ∈ Finset.univ.filter Q, E w) =
      {ω : ℕ → Fin 3 | Q fun i : Fin (n + 1) ↦ ω i.1} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨w, hQw, hw⟩ ↦ (funext hw) ▸ hQw, fun hQ ↦ ⟨fun i ↦ ω i.1, hQ, fun _ ↦ rfl⟩⟩
  rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · exact chainLaw_prefix_prob μ₀ P n w
  · rfl

/-! ### 3. System Reliability `Rʲ(n)` and State Distribution `rʲ(n)` -/

/-- Probability `Rʲ(n)` that the three-state $k$-out-of-$n:G$ system is in state `j` or above
(`j = 1, 2`). -/
noncomputable def systemAboveProb (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) (j : Fin 3) : ℝ :=
  (chainLaw μ₀ P).real {ω | j ≤ systemState k₁ k₂ ω n}

/-- Probability `rʲ(n)` that the three-state $k$-out-of-$n:G$ system is in exact state `j`
(`j = 0, 1, 2`). -/
noncomputable def systemStateProb (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) (j : Fin 3) : ℝ :=
  (chainLaw μ₀ P).real {ω | systemState k₁ k₂ ω n = j}

private lemma aboveStateCount_eq_prefix (x : ℕ → Fin 3) (n j : ℕ) :
    aboveStateCount x n j =
      aboveStateCount (fun i ↦ if h : i < n + 1 then (fun m : Fin (n + 1) ↦ x m.1) ⟨i, h⟩ else 0)
        n j := by
  simp only [aboveStateCount]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hc
  have hc1 : c + 1 < n + 1 := Nat.succ_lt_succ hc
  simp [hc1]

private lemma measurableSet_systemState_eq (k₁ k₂ n : ℕ) (j : Fin 3) :
    MeasurableSet {ω : ℕ → Fin 3 | systemState k₁ k₂ ω n = j} := by
  let g : (Fin (n + 1) → Fin 3) → Bool := fun v ↦
    decide (systemState k₁ k₂ (fun i ↦ if h : i < n + 1 then v ⟨i, h⟩ else 0) n = j)
  have hm := measurable_of_prefix n g
  convert hm (measurableSet_singleton true) using 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq, g,
    systemState, aboveStateCount_eq_prefix ω n 1, aboveStateCount_eq_prefix ω n 2]

/-- Exact state-2 probability `r²(n) = R²(n) = Pr{N_{n,2} ≥ k₂}` (Eqs. (8), (12)). -/
theorem systemStateProb_two_eq (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 2 = (chainLaw μ₀ P).real {ω | k₂ ≤ aboveStateCount ω n 2} := by
  simp only [systemStateProb, systemState_eq_two_iff]

/-- Exact state-1 probability `r¹(n) = Pr{N_{n,1} ≥ k₁, N_{n,2} < k₂}` (Eq. (11)). -/
theorem systemStateProb_one_eq (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 1 =
      (chainLaw μ₀ P).real {ω | k₁ ≤ aboveStateCount ω n 1 ∧ aboveStateCount ω n 2 < k₂} := by
  simp only [systemStateProb, systemState_eq_one_iff]

/-- Exact state-0 probability `r⁰(n) = Pr{N_{n,1} < k₁, N_{n,2} < k₂}`. -/
theorem systemStateProb_zero_eq (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 0 =
      (chainLaw μ₀ P).real {ω | aboveStateCount ω n 1 < k₁ ∧ aboveStateCount ω n 2 < k₂} := by
  simp only [systemStateProb, systemState_eq_zero_iff]

/-- The three state probabilities sum to `1`: `r⁰(n) + r¹(n) + r²(n) = 1` (Eqs. (10), (15)). -/
theorem systemStateProb_zero_add_one_add_two (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 0 + systemStateProb μ₀ P k₁ k₂ n 1 +
      systemStateProb μ₀ P k₁ k₂ n 2 = 1 := by
  let S : Fin 3 → Set (ℕ → Fin 3) := fun j ↦ {ω | systemState k₁ k₂ ω n = j}
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (S j) :=
    fun j _ ↦ measurableSet_systemState_eq k₁ k₂ n j
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin 3)), S j) = Set.univ := by
    ext ω
    simp [S]
  have hsum := MeasureTheory.measureReal_biUnion_finset (μ := chainLaw μ₀ P)
    (s := Finset.univ) hdisj hmeas
  rw [huniv, probReal_univ] at hsum
  have hfin : ∑ j : Fin 3, (chainLaw μ₀ P).real (S j) =
      systemStateProb μ₀ P k₁ k₂ n 0 + systemStateProb μ₀ P k₁ k₂ n 1 +
        systemStateProb μ₀ P k₁ k₂ n 2 := by
    rw [Fin.sum_univ_three]
    rfl
  linarith

/-- For an increasing system (`k₁ ≤ k₂`), `R¹(n) = Pr{N_{n,1} ≥ k₁}` (Eq. (2)). -/
theorem systemAboveProb_one_eq_of_le (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    systemAboveProb μ₀ P k₁ k₂ n 1 = (chainLaw μ₀ P).real {ω | k₁ ≤ aboveStateCount ω n 1} := by
  simp only [systemAboveProb, one_le_systemState_iff_of_le hk]

/-- For every system, `R²(n) = Pr{N_{n,2} ≥ k₂}` (Eq. (2)). -/
theorem systemAboveProb_two_eq (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemAboveProb μ₀ P k₁ k₂ n 2 = (chainLaw μ₀ P).real {ω | k₂ ≤ aboveStateCount ω n 2} := by
  simp only [systemAboveProb, two_le_systemState_iff]

/-- For an increasing system (`k₁ ≤ k₂`), `r¹(n) = R¹(n) - R²(n)` (Eq. (9)). -/
theorem systemStateProb_one_eq_sub_of_le (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 1 =
      systemAboveProb μ₀ P k₁ k₂ n 1 - systemAboveProb μ₀ P k₁ k₂ n 2 := by
  have hsum := systemStateProb_zero_add_one_add_two μ₀ P k₁ k₂ n
  have hr2 : systemStateProb μ₀ P k₁ k₂ n 2 = systemAboveProb μ₀ P k₁ k₂ n 2 := by
    rw [systemStateProb_two_eq, systemAboveProb_two_eq]
  have hr0 : systemStateProb μ₀ P k₁ k₂ n 0 = 1 - systemAboveProb μ₀ P k₁ k₂ n 1 := by
    rw [systemStateProb_zero_eq, systemAboveProb_one_eq_of_le μ₀ P hk]
    have h1 : {ω : ℕ → Fin 3 | aboveStateCount ω n 1 < k₁ ∧ aboveStateCount ω n 2 < k₂} =
        {ω : ℕ → Fin 3 | k₁ ≤ aboveStateCount ω n 1}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, and_iff_left_iff_imp]
      intro hlt1
      have hle : aboveStateCount ω n 2 ≤ aboveStateCount ω n 1 :=
        aboveStateCount_anti ω n (by norm_num)
      omega
    have hmeas : MeasurableSet {ω : ℕ → Fin 3 | k₁ ≤ aboveStateCount ω n 1} := by
      let g : (Fin (n + 1) → Fin 3) → Bool := fun v ↦
        decide (k₁ ≤ aboveStateCount (fun i ↦ if h : i < n + 1 then v ⟨i, h⟩ else 0) n 1)
      have hm := measurable_of_prefix n g
      convert hm (measurableSet_singleton true) using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq, g,
        aboveStateCount_eq_prefix ω n 1]
    rw [h1, MeasureTheory.measureReal_compl hmeas, probReal_univ]
  linarith

end Papers.arxiv_2501_09105
