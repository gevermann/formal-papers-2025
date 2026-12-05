module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2506_18195.GraphSetup
public import TauCeti.Probability.MarkovChain.FiniteEntrance

import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Social Network Setup, Centrality, and French–DeGroot Opinion Convergence

Formalization of Section 2 (French–DeGroot opinion dynamics, centrality vector, asymptotic
influence matrix, Markov-chain absorption remarks, and asymptotic estimation variance) and
Appendix A of Como, Fagnani, and Proskurnikov, *Wisdom of Crowds Through Myopic Self-Confidence
Adaptation* (`arXiv:2506.18195`, `centrality-game-main.tex`).

## Main declarations

* `Papers.arxiv_2506_18195.selfConfCube`, `Papers.arxiv_2506_18195.interiorCube`,
  `Papers.arxiv_2506_18195.stubbornSet`, `Papers.arxiv_2506_18195.regularSet`,
  `Papers.arxiv_2506_18195.otherStubbornSet`, `Papers.arxiv_2506_18195.selfConfMatrix`:
  self-confidence profiles, stubborn/regular agent partitions, and `W(z) = (1 - [z]) P + [z]`.
* `Papers.arxiv_2506_18195.centralityVec`, `Papers.arxiv_2506_18195.gammaScale`,
  `Papers.arxiv_2506_18195.socialPowerVec`:
  eigenvector centrality `π`, scaling `γ(z)`, and interior social power vector `p(z)`.
* `Papers.arxiv_2506_18195.stubbornLimitBlock`, `Papers.arxiv_2506_18195.limitMatrix`,
  `Papers.arxiv_2506_18195.tendsto_pow_selfConfMatrix`,
  `Papers.arxiv_2506_18195.limitMatrix_linear_system`,
  `Papers.arxiv_2506_18195.limitMatrix_eq_of_linear_system`,
  `Papers.arxiv_2506_18195.limitMatrix_eq_of_stubbornSet_eq`,
  `Papers.arxiv_2506_18195.limitMatrix_apply_pos_iff_reaches`:
  asymptotic limit `H(z) = lim_{t → ∞} W(z)^t` (Lemma 1), Remark 1, Remark 2, and reachability.
* `Papers.arxiv_2506_18195.selfConfKernel`,
  `Papers.arxiv_2506_18195.ae_hittingAfter_stubbornSet_ne_top`,
  `Papers.arxiv_2506_18195.tendsto_selfConfKernel_pow_apply_singleton`,
  `Papers.arxiv_2506_18195.measureReal_absorbed_eq_limitMatrix`:
  Markov-chain hitting/absorption interpretation (Remark 3).
* `Papers.arxiv_2506_18195.frenchDeGroot`, `Papers.arxiv_2506_18195.tendsto_frenchDeGroot`:
  French–DeGroot convergence and variance formula (Proposition 1).

## Source correspondence

* Section 2.1 (`\label{sec:start}`, lines 211–316) & Appendix A (`\label{sec:proof-lemma:limit}`,
  lines 949–1019):
  `selfConfMatrix` (`\eqref{eq:W(z)}`), `centralityVec` (`\eqref{pi}`–`\eqref{pi>0}`),
  `tendsto_pow_selfConfMatrix`, `socialPowerVec` (`\eqref{def:p(z)}`),
  `gammaScale` (`\eqref{def:gamma(z)}`), `limitMatrix_linear_system` (`\eqref{lin-sys}`),
  `limitMatrix_eq_of_stubbornSet_eq`,
  `ae_hittingAfter_stubbornSet_ne_top` / `tendsto_selfConfKernel_pow_apply_singleton` /
  `measureReal_absorbed_eq_limitMatrix`,
  `tendsto_frenchDeGroot`.

## Formalization Notes

In `centrality-game-main.tex` (line 264, `\eqref{lin-sys}`), the harmonic equation in Lemma 1(ii)
is printed as $H_{ij}(z) = \sum_{k \in \mathcal{V}} P_{ik} H_{ik}(z)$ instead of
$\sum_{k \in \mathcal{V}} P_{ik} H_{kj}(z)$ (derived correctly in Appendix A, line 1015). Here
`limitMatrix_linear_system` formalizes the repaired $H_{kj}(z)$ equation; a counterexample to
the printed $H_{ik}(z)$ formula appears in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Relation
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_18195

/-! ### 1. Hypercube, stubborn agents, `W(z)`, centrality, and social powers -/

section ModelDefinitions

variable {V : Type*}

/-- The hypercube `[0, 1]^V` of self-confidence profiles. -/
def selfConfCube (V : Type*) : Set (V → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

theorem selfConfCube_def (V : Type*) :
    selfConfCube V = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_selfConfCube_iff {z : V → ℝ} :
    z ∈ selfConfCube V ↔ ∀ i : V, 0 ≤ z i ∧ z i ≤ 1 := by
  rw [selfConfCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

/-- The half-open interior `[0, 1)^V` of self-confidence profiles with no stubborn agents. -/
def interiorCube (V : Type*) : Set (V → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

theorem interiorCube_def (V : Type*) :
    interiorCube V = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_interiorCube_iff {z : V → ℝ} :
    z ∈ interiorCube V ↔ ∀ i : V, 0 ≤ z i ∧ z i < 1 := by
  rw [interiorCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Ico]

theorem interiorCube_subset_selfConfCube : interiorCube V ⊆ selfConfCube V :=
  fun _ hz i _ ↦ ⟨(mem_interiorCube_iff.mp hz i).1, (mem_interiorCube_iff.mp hz i).2.le⟩

/-- The set `S(z) = {i | z_i = 1}` of stubborn agents under self-confidence profile `z`. -/
def stubbornSet (z : V → ℝ) : Set V := {i | z i = 1}

theorem stubbornSet_def (z : V → ℝ) : stubbornSet z = {i | z i = 1} := rfl

@[simp, grind =] theorem mem_stubbornSet_iff {z : V → ℝ} {i : V} :
    i ∈ stubbornSet z ↔ z i = 1 := Iff.rfl

/-- The set `R(z) = S(z)ᶜ` of regular (non-stubborn) agents under `z`. -/
def regularSet (z : V → ℝ) : Set V := (stubbornSet z)ᶜ

theorem regularSet_def (z : V → ℝ) : regularSet z = (stubbornSet z)ᶜ := rfl

@[simp, grind =] theorem mem_regularSet_iff {z : V → ℝ} {i : V} :
    i ∈ regularSet z ↔ z i ≠ 1 := Iff.rfl

/-- The set `S(z_{-i}) = {j ≠ i | z_j = 1}` of stubborn agents other than `i`. -/
def otherStubbornSet (z : V → ℝ) (i : V) : Set V := {j | j ≠ i ∧ z j = 1}

theorem otherStubbornSet_def (z : V → ℝ) (i : V) :
    otherStubbornSet z i = {j | j ≠ i ∧ z j = 1} := rfl

@[simp, grind =] theorem mem_otherStubbornSet_iff {z : V → ℝ} {i j : V} :
    j ∈ otherStubbornSet z i ↔ j ≠ i ∧ z j = 1 := Iff.rfl

theorem mem_interiorCube_iff_selfConf_and_stubbornSet_empty {z : V → ℝ} :
    z ∈ interiorCube V ↔ z ∈ selfConfCube V ∧ stubbornSet z = ∅ := by
  simp only [mem_interiorCube_iff, mem_selfConfCube_iff, Set.eq_empty_iff_forall_notMem,
    mem_stubbornSet_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.le⟩, fun i ↦ (h i).2.ne⟩, ?_⟩
  rintro ⟨hc, he⟩ i
  exact ⟨(hc i).1, lt_of_le_of_ne (hc i).2 (he i)⟩

/-- French–DeGroot stochastic transition matrix `W(z) = (1 - [z]) * P + [z]`. -/
def selfConfMatrix [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) : Matrix V V ℝ :=
  (1 - Matrix.diagonal z) * P + Matrix.diagonal z

theorem selfConfMatrix_def [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) :
    selfConfMatrix P z = (1 - Matrix.diagonal z) * P + Matrix.diagonal z := rfl

@[simp, grind =] theorem selfConfMatrix_apply [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    (z : V → ℝ) (i j : V) :
    selfConfMatrix P z i j = (1 - z i) * P i j + if i = j then z i else 0 := by
  simp [selfConfMatrix, Matrix.sub_mul, Matrix.diagonal_apply]; ring

theorem selfConfMatrix_apply_of_ne [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ)
    {i j : V} (hne : i ≠ j) : selfConfMatrix P z i j = (1 - z i) * P i j := by
  simp [hne]

theorem selfConfMatrix_apply_self [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ)
    (i : V) : selfConfMatrix P z i i = (1 - z i) * P i i + z i := by
  simp

@[simp] theorem selfConfMatrix_zero [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    selfConfMatrix P 0 = P := by
  ext i j; simp

theorem selfConfMatrix_apply_of_mem_stubbornSet [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    {z : V → ℝ} {i : V} (hi : i ∈ stubbornSet z) (j : V) :
    selfConfMatrix P z i j = if i = j then 1 else 0 := by
  rw [mem_stubbornSet_iff] at hi
  simp [hi]

theorem selfConfMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    selfConfMatrix P z ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hzi := (mem_selfConfCube_iff.mp hz) i
    rw [selfConfMatrix_apply]
    have h1 : 0 ≤ (1 - z i) * P i j :=
      mul_nonneg (sub_nonneg.mpr hzi.2) (Matrix.nonneg_of_mem_rowStochastic hP)
    split_ifs <;> linarith
  · simp_rw [selfConfMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP i, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

theorem selfConfMatrix_isIrreducible [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P.IsIrreducible) {z : V → ℝ} (hz : z ∈ interiorCube V) :
    (selfConfMatrix P z).IsIrreducible := by
  have hW_nn : ∀ p q : V, 0 ≤ selfConfMatrix P z p q := fun p q ↦ by
    rw [selfConfMatrix_apply]
    have h1 : 0 ≤ (1 - z p) * P p q :=
      mul_nonneg (by linarith [(mem_interiorCube_iff.mp hz p).2]) (hP.nonneg p q)
    split_ifs <;> linarith [(mem_interiorCube_iff.mp hz p).1]
  rw [Matrix.isIrreducible_iff_forall_hasAccess hW_nn]
  intro i j
  obtain ⟨m, hm1, hmpos⟩ := hP.hasAccess i j
  refine ⟨m, hm1, ?_⟩
  have hE : Nonempty V := ⟨i⟩
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : V ↦ 1 - z x
  have hc : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro x _
    linarith [(mem_interiorCube_iff.mp hz x).2]
  have hcle : ∀ x : V, c ≤ 1 - z x := fun x ↦ Finset.inf'_le (fun y ↦ 1 - z y) (Finset.mem_univ x)
  have hstep : ∀ x y : V, c * P x y ≤ selfConfMatrix P z x y := fun x y ↦ by
    rw [selfConfMatrix_apply]
    have h1 : c * P x y ≤ (1 - z x) * P x y :=
      mul_le_mul_of_nonneg_right (hcle x) (hP.nonneg x y)
    split_ifs <;> linarith [(mem_interiorCube_iff.mp hz x).1]
  have hpow_le : ∀ r : ℕ, ∀ u v : V,
      c ^ r * (P ^ r) u v ≤ ((selfConfMatrix P z) ^ r) u v := fun r ↦ by
    induction r with
    | zero =>
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    | succ r ihr =>
      intro u v
      rw [pow_succ P r, pow_succ (selfConfMatrix P z) r, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      calc c ^ (r + 1) * ((P ^ r) u w * P w v)
          = (c ^ r * (P ^ r) u w) * (c * P w v) := by rw [pow_succ]; ring
        _ ≤ ((selfConfMatrix P z) ^ r) u w * selfConfMatrix P z w v :=
            mul_le_mul (ihr u w) (hstep w v) (mul_nonneg hc.le (hP.nonneg w v))
              (Matrix.pow_apply_nonneg hW_nn r u w)
  exact lt_of_lt_of_le (mul_pos (pow_pos hc m) hmpos) (hpow_le m i j)

theorem selfConfMatrix_matrixPeriod_eq_one [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ interiorCube V) :
    Matrix.matrixPeriod (selfConfMatrix P z) = 1 := by
  by_cases h0 : z = 0
  · subst h0; rw [selfConfMatrix_zero]
    exact (Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr).mp hAp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    have hpos : 0 < selfConfMatrix P z i i := by
      rw [selfConfMatrix_apply_self]
      have hzi := mem_interiorCube_iff.mp hz i
      have hzipos : 0 < z i := lt_of_le_of_ne hzi.1 (Ne.symm hi)
      have h1 : 0 ≤ (1 - z i) * P i i := mul_nonneg (by linarith) (hIrr.nonneg i i)
      linarith
    exact Matrix.matrixPeriod_eq_one_of_pos_diag (selfConfMatrix_isIrreducible hIrr hz) ⟨i, hpos⟩

/-- The unique stationary distribution (eigenvector centrality vector) `π` of an irreducible
row-stochastic influence matrix `P`, satisfying `π > 0`, `∑ i, π i = 1`, and `π ᵥ* P = π`. -/
noncomputable def centralityVec [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) : V → ℝ := by
  classical
  exact if h : P ∈ Matrix.rowStochastic ℝ V ∧ P.IsIrreducible then
    (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic h.1 h.2).exists.choose
  else 0

theorem centralityVec_def [Fintype V] [DecidableEq V] [Nonempty V] (P : Matrix V V ℝ) :
    centralityVec P = by
      classical
      exact if h : P ∈ Matrix.rowStochastic ℝ V ∧ P.IsIrreducible then
        (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic h.1 h.2).exists.choose
      else 0 := rfl

section CentralityProps

variable [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
  (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)

private lemma centralityVec_spec (hSto' : P ∈ Matrix.rowStochastic ℝ V) (hIrr' : P.IsIrreducible) :
    (∀ i, 0 < centralityVec P i) ∧ ∑ i, centralityVec P i = 1 ∧
      centralityVec P ᵥ* P = centralityVec P := by
  classical
  have h : P ∈ Matrix.rowStochastic ℝ V ∧ P.IsIrreducible := ⟨hSto', hIrr'⟩
  rw [centralityVec_def, dite_eq_left h]
  exact (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    h.1 h.2).exists.choose_spec

include hSto hIrr

theorem centralityVec_pos (i : V) : 0 < centralityVec P i :=
  (centralityVec_spec hSto hIrr).1 i

theorem sum_centralityVec : ∑ i, centralityVec P i = 1 :=
  (centralityVec_spec hSto hIrr).2.1

theorem vecMul_centralityVec : centralityVec P ᵥ* P = centralityVec P :=
  (centralityVec_spec hSto hIrr).2.2

theorem centralityVec_unique {π' : V → ℝ} (hpos : ∀ i, 0 < π' i) (hsum : ∑ i, π' i = 1)
    (hvec : π' ᵥ* P = π') : π' = centralityVec P := by
  have hu := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hSto hIrr
  exact hu.unique ⟨hpos, hsum, hvec⟩ (centralityVec_spec hSto hIrr)

end CentralityProps

/-- Normalization factor `γ(z) = ∑ i, π_i / (1 - z_i)` (`\eqref{def:gamma(z)}`). -/
noncomputable def gammaScale [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) : ℝ :=
  ∑ i, centralityVec P i / (1 - z i)

theorem gammaScale_def [Fintype V] [DecidableEq V] [Nonempty V] (P : Matrix V V ℝ) (z : V → ℝ) :
    gammaScale P z = ∑ i, centralityVec P i / (1 - z i) := rfl

theorem gammaScale_pos [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {z : V → ℝ} (hz : z ∈ interiorCube V) : 0 < gammaScale P z := by
  rw [gammaScale_def]
  exact Finset.sum_pos (fun i _ ↦ div_pos (centralityVec_pos hSto hIrr i)
    (sub_pos.mpr (mem_interiorCube_iff.mp hz i).2)) Finset.univ_nonempty

@[simp] theorem gammaScale_zero [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) :
    gammaScale P 0 = 1 := by
  simp [gammaScale_def, sum_centralityVec hSto hIrr]

/-- Social power vector `p(z)_i = γ(z)⁻¹ * (π_i / (1 - z_i))` (`\eqref{def:p(z)}`). -/
noncomputable def socialPowerVec [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) : ℝ :=
  (gammaScale P z)⁻¹ * (centralityVec P i / (1 - z i))

theorem socialPowerVec_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) (i : V) :
    socialPowerVec P z i = (gammaScale P z)⁻¹ * (centralityVec P i / (1 - z i)) := rfl

section SocialPowerProps

variable [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
  (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)

include hSto hIrr

theorem socialPowerVec_pos {z : V → ℝ} (hz : z ∈ interiorCube V) (i : V) :
    0 < socialPowerVec P z i :=
  mul_pos (inv_pos.mpr (gammaScale_pos hSto hIrr hz))
    (div_pos (centralityVec_pos hSto hIrr i) (sub_pos.mpr (mem_interiorCube_iff.mp hz i).2))

theorem sum_socialPowerVec {z : V → ℝ} (hz : z ∈ interiorCube V) :
    ∑ i, socialPowerVec P z i = 1 := by
  simp_rw [socialPowerVec_def, ← Finset.mul_sum, ← gammaScale_def]
  exact inv_mul_cancel₀ (gammaScale_pos hSto hIrr hz).ne'

theorem socialPowerVec_zero : socialPowerVec P 0 = centralityVec P := by
  ext i; simp [socialPowerVec_def, gammaScale_zero hSto hIrr]

theorem vecMul_selfConfMatrix_socialPowerVec {z : V → ℝ} (hz : z ∈ interiorCube V) :
    socialPowerVec P z ᵥ* selfConfMatrix P z = socialPowerVec P z := by
  let ν : V → ℝ := fun i ↦ centralityVec P i / (1 - z i)
  have hν : ν ᵥ* selfConfMatrix P z = ν := by
    ext j
    simp only [Matrix.vecMul, dotProduct, selfConfMatrix_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i, ν i * ((1 - z i) * P i j) = centralityVec P j := by
      have hterm : ∀ i : V, ν i * ((1 - z i) * P i j) = centralityVec P i * P i j := by
        intro i
        have hne : 1 - z i ≠ 0 := sub_ne_zero.mpr (mem_interiorCube_iff.mp hz i).2.ne'
        dsimp [ν]
        field_simp [hne]
      simp_rw [hterm]
      simpa [Matrix.vecMul, dotProduct] using congrFun (vecMul_centralityVec hSto hIrr) j
    have h2 : ∑ i, ν i * (if i = j then z i else 0) = ν j * z j := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2]
    have hne : 1 - z j ≠ 0 := sub_ne_zero.mpr (mem_interiorCube_iff.mp hz j).2.ne'
    dsimp [ν]
    field_simp [hne]
    ring
  have hsp : socialPowerVec P z = (gammaScale P z)⁻¹ • ν := rfl
  rw [hsp, Matrix.smul_vecMul, hν]

end SocialPowerProps

end ModelDefinitions

/-! ### 2. Asymptotic influence matrix `H(z)` and Lemma 1 -/

section LimitMatrix

variable {V : Type*}

/-- The principal submatrix `Q` of `W(z)` on the regular agents `R(z)` (`\eqref{Wz-dec}`). -/
def transientSubmatrix [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) :
    Matrix (regularSet z) (regularSet z) ℝ :=
  Matrix.submatrixClass (selfConfMatrix P z) (regularSet z)

theorem transientSubmatrix_def [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) :
    transientSubmatrix P z = Matrix.submatrixClass (selfConfMatrix P z) (regularSet z) := rfl

/-- The transition submatrix `B` from regular agents `R(z)` to stubborn agents `S(z)`. -/
def stubbornBlock [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) :
    Matrix (regularSet z) (stubbornSet z) ℝ :=
  (selfConfMatrix P z).submatrix Subtype.val Subtype.val

theorem stubbornBlock_def [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ) :
    stubbornBlock P z = (selfConfMatrix P z).submatrix Subtype.val Subtype.val := rfl

theorem perronRoot_transientSubmatrix_lt_one [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (hS : (stubbornSet z).Nonempty)
    [Fintype (regularSet z)] :
    Matrix.perronRoot (transientSubmatrix P z) < 1 := by
  have hSub : (selfConfMatrix P z).IsRowSubstochastic :=
    Matrix.IsRowSubstochastic.of_mem_rowStochastic (selfConfMatrix_mem_rowStochastic hSto hz)
  refine Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hSub (regularSet z) ?_
  intro i hi
  obtain ⟨s, hs⟩ := hS
  have hrt : Relation.ReflTransGen P.supportDigraph.Adj i s :=
    hIrr.isStronglyConnected_supportDigraph i s
  have hreach : ∀ {a b : V}, Relation.ReflTransGen P.supportDigraph.Adj a b →
      a ∈ regularSet z → b ∉ regularSet z →
      ∃ j ∉ regularSet z, Relation.ReflTransGen (selfConfMatrix P z).supportDigraph.Adj a j := by
    intro a b hab ha hb
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd ha hb
    | @head x y hxy hyb ih =>
      have hWx : 0 < selfConfMatrix P z x y := by
        by_cases hne : x = y
        · subst hne
          rw [selfConfMatrix_apply_self]
          have hzx := mem_selfConfCube_iff.mp hz x
          have hlt : z x < 1 := lt_of_le_of_ne hzx.2 (mem_regularSet_iff.mp ha)
          have h1 : 0 < (1 - z x) * P x x := mul_pos (sub_pos.mpr hlt) hxy
          linarith [hzx.1]
        · rw [selfConfMatrix_apply_of_ne _ _ hne]
          have hlt : z x < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz x).2
            (mem_regularSet_iff.mp ha)
          exact mul_pos (sub_pos.mpr hlt) hxy
      by_cases hy : y ∈ regularSet z
      · obtain ⟨j, hj, hyj⟩ := ih hy
        exact ⟨j, hj, .head hWx hyj⟩
      · exact ⟨y, hy, .single hWx⟩
  exact hreach hrt hi (by simpa [regularSet] using hs)

/-- Absorption probability matrix `(I - Q)⁻¹ * B` from regular agents `R(z)` to stubborn agents
`S(z)` (`\eqref{Hz-dec}`). -/
noncomputable def stubbornLimitBlock [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (z : V → ℝ) [Fintype (regularSet z)] :
    Matrix (regularSet z) (stubbornSet z) ℝ :=
  ((1 : Matrix (regularSet z) (regularSet z) ℝ) - transientSubmatrix P z)⁻¹ *
    stubbornBlock P z

theorem stubbornLimitBlock_def [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (z : V → ℝ) [Fintype (regularSet z)] :
    stubbornLimitBlock P z =
      ((1 : Matrix (regularSet z) (regularSet z) ℝ) - transientSubmatrix P z)⁻¹ *
        stubbornBlock P z := rfl

private lemma stubbornLimitBlock_congr [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (z : V → ℝ) (f₁ f₂ : Fintype (regularSet z))
    (i : regularSet z) (j : stubbornSet z) :
    @stubbornLimitBlock V _ _ P z f₁ i j = @stubbornLimitBlock V _ _ P z f₂ i j := by
  cases Subsingleton.elim f₁ f₂
  rfl

/-- Asymptotic opinion aggregation matrix `H(z) = \lim_{t → ∞} W(z)^t`. -/
noncomputable def limitMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (z : V → ℝ) : Matrix V V ℝ :=
  let _ : Decidable (stubbornSet z).Nonempty := Classical.propDecidable _
  let _ : DecidablePred (· ∈ stubbornSet z) := Classical.decPred _
  let _ : Fintype (regularSet z) := Fintype.ofFinite _
  fun i j ↦
    if _ : (stubbornSet z).Nonempty then
      if hi : i ∈ stubbornSet z then
        if i = j then 1 else 0
      else if hj : j ∈ stubbornSet z then
        stubbornLimitBlock P z ⟨i, hi⟩ ⟨j, hj⟩
      else 0
    else
      Matrix.vecMulVec (fun _ ↦ 1) (socialPowerVec P z) i j

theorem limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z : V → ℝ} (hS : stubbornSet z = ∅) :
    limitMatrix P z = Matrix.vecMulVec (fun _ ↦ 1) (socialPowerVec P z) := by
  have hnot : ¬ (stubbornSet z).Nonempty := by rw [Set.not_nonempty_iff_eq_empty]; exact hS
  ext i j
  dsimp only [limitMatrix]
  rw [dite_eq_right hnot]

theorem limitMatrix_apply_of_mem_stubbornSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z : V → ℝ} {i : V} (hi : i ∈ stubbornSet z) (j : V) :
    limitMatrix P z i j = if i = j then 1 else 0 := by
  have hS : (stubbornSet z).Nonempty := ⟨i, hi⟩
  dsimp only [limitMatrix]
  rw [dite_eq_left hS, dite_eq_left hi]

theorem limitMatrix_apply_of_notMem_of_mem [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z : V → ℝ} [Fintype (regularSet z)]
    {i j : V} (hi : i ∉ stubbornSet z) (hj : j ∈ stubbornSet z) :
    limitMatrix P z i j =
      (((1 : Matrix (regularSet z) (regularSet z) ℝ) - transientSubmatrix P z)⁻¹ *
        stubbornBlock P z) ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hS : (stubbornSet z).Nonempty := ⟨j, hj⟩
  dsimp only [limitMatrix]
  rw [dite_eq_left hS, dite_eq_right hi, dite_eq_left hj,
    stubbornLimitBlock_congr P z (Fintype.ofFinite (regularSet z)) ‹_› ⟨i, hi⟩ ⟨j, hj⟩]
  rfl

theorem limitMatrix_apply_notMem_stubbornSet_right [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z : V → ℝ} (hS : (stubbornSet z).Nonempty) (i : V)
    {j : V} (hj : j ∉ stubbornSet z) :
    limitMatrix P z i j = 0 := by
  dsimp only [limitMatrix]
  rw [dite_eq_left hS]
  by_cases hi : i ∈ stubbornSet z
  · rw [dite_eq_left hi, ite_eq_right (fun (hij : i = j) ↦ hj (hij ▸ hi))]
  · rw [dite_eq_right hi, dite_eq_right hj]

/-! #### Block decomposition of `W(z)^t` and proof of Lemma 1 -/

private lemma block_pow_formula [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (z : V → ℝ)
    [Fintype (regularSet z)] :
    let Q := transientSubmatrix P z
    let B := stubbornBlock P z
    ∀ t : ℕ,
      (∀ i j : regularSet z, ((selfConfMatrix P z) ^ t) i.1 j.1 = (Q ^ t) i j) ∧
      (∀ (i : regularSet z) (j : stubbornSet z), ((selfConfMatrix P z) ^ t) i.1 j.1 =
        (∑ s ∈ Finset.range t, (Q ^ s) * B) i j) ∧
      (∀ (i : stubbornSet z) (j : regularSet z), ((selfConfMatrix P z) ^ t) i.1 j.1 = 0) ∧
      (∀ (i j : stubbornSet z), ((selfConfMatrix P z) ^ t) i.1 j.1 = if i = j then 1 else 0) := by
  classical
  let _ : Fintype (stubbornSet z) := Fintype.ofFinite _
  intro Q B t
  induction t with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · by_cases h : i = j
      · subst h; simp
      · have h' : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
        simp [h, h']
    · have h' : i.1 ≠ j.1 := fun heq ↦ i.2 (heq ▸ j.2)
      simp [h']
    · have h' : i.1 ≠ j.1 := fun heq ↦ j.2 (heq ▸ i.2)
      simp [h']
    · by_cases h : i = j
      · subst h; simp
      · have h' : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
        simp [h, h']
  | succ t ih =>
    rcases ih with ⟨ihRR, ihRS, ihSR, ihSS⟩
    have hsplit (a b : V) : ((selfConfMatrix P z) ^ (t + 1)) a b =
        (∑ k : regularSet z, ((selfConfMatrix P z) ^ t) a k.1 * selfConfMatrix P z k.1 b) +
          (∑ k : stubbornSet z,
            ((selfConfMatrix P z) ^ t) a k.1 * selfConfMatrix P z k.1 b) := by
      rw [pow_succ, Matrix.mul_apply]
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : V ↦ k ∈ stubbornSet z)
        (fun k ↦ ((selfConfMatrix P z) ^ t) a k * selfConfMatrix P z k b)
      rw [← hpart, add_comm]
      have hR : ∑ k ∈ Finset.univ.filter (fun k : V ↦ k ∉ stubbornSet z),
          ((selfConfMatrix P z) ^ t) a k * selfConfMatrix P z k b =
          ∑ k : regularSet z, ((selfConfMatrix P z) ^ t) a k.1 * selfConfMatrix P z k.1 b :=
        Finset.sum_subtype (p := fun k ↦ k ∈ regularSet z)
          (Finset.univ.filter (fun k : V ↦ k ∉ stubbornSet z))
          (fun k ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
          (fun k ↦ ((selfConfMatrix P z) ^ t) a k * selfConfMatrix P z k b)
      have hS : ∑ k ∈ Finset.univ.filter (fun k : V ↦ k ∈ stubbornSet z),
          ((selfConfMatrix P z) ^ t) a k * selfConfMatrix P z k b =
          ∑ k : stubbornSet z, ((selfConfMatrix P z) ^ t) a k.1 * selfConfMatrix P z k.1 b :=
        Finset.sum_subtype (p := fun k ↦ k ∈ stubbornSet z)
          (Finset.univ.filter (fun k : V ↦ k ∈ stubbornSet z))
          (fun k ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun k ↦ ((selfConfMatrix P z) ^ t) a k * selfConfMatrix P z k b)
      rw [hR, hS]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hsplit i.1 j.1]
      have h0 : ∑ k : stubbornSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [selfConfMatrix_apply_of_mem_stubbornSet P k.2,
            ite_eq_right (fun (heq : k.1 = j.1) ↦ j.2 (heq ▸ k.2)), mul_zero]
      rw [h0, add_zero, pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ihRR i k]; rfl
    · rw [hsplit i.1 j.1, Finset.sum_range_succ]
      simp only [Matrix.add_apply, Matrix.mul_apply]
      have h1 : ∑ k : regularSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 =
          ∑ k : regularSet z, (Q ^ t) i k * B k j :=
        Finset.sum_congr rfl fun k _ ↦ by rw [ihRR i k]; rfl
      have h2 : ∑ k : stubbornSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 =
          (∑ s ∈ Finset.range t, Q ^ s * B) i j := by
        have ht : ∀ k : stubbornSet z,
            selfConfMatrix P z k.1 j.1 = if k = j then 1 else 0 := fun k ↦ by
          rw [selfConfMatrix_apply_of_mem_stubbornSet P k.2]
          by_cases hk : k = j
          · simp [hk]
          · have hkne : k.1 ≠ j.1 := fun h ↦ hk (Subtype.ext h)
            simp [hk, hkne]
        simp_rw [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact ihRS i j
      rw [h1, h2, add_comm]
    · rw [hsplit i.1 j.1]
      have h1 : ∑ k : regularSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [ihSR i k, zero_mul]
      have h2 : ∑ k : stubbornSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [selfConfMatrix_apply_of_mem_stubbornSet P k.2,
            ite_eq_right (fun (heq : k.1 = j.1) ↦ j.2 (heq ▸ k.2)), mul_zero]
      rw [h1, h2, zero_add]
    · rw [hsplit i.1 j.1]
      have h1 : ∑ k : regularSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [ihSR i k, zero_mul]
      have h2 : ∑ k : stubbornSet z,
          ((selfConfMatrix P z) ^ t) i.1 k.1 * selfConfMatrix P z k.1 j.1 =
          if i = j then 1 else 0 := by
        have ht : ∀ k : stubbornSet z,
            selfConfMatrix P z k.1 j.1 = if k = j then 1 else 0 := fun k ↦ by
          rw [selfConfMatrix_apply_of_mem_stubbornSet P k.2]
          by_cases hk : k = j
          · simp [hk]
          · have hkne : k.1 ≠ j.1 := fun h ↦ hk (Subtype.ext h)
            simp [hk, hkne]
        simp_rw [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact ihSS i j
      rw [h1, h2, zero_add]

/-- **Lemma 1**: For any irreducible aperiodic row-stochastic `P` and
self-confidence profile `z ∈ [0, 1]^V`, `W(z)^t → H(z)` as `t → ∞`. -/
theorem tendsto_pow_selfConfMatrix [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    Tendsto (fun t : ℕ ↦ (selfConfMatrix P z) ^ t) atTop (𝓝 (limitMatrix P z)) := by
  classical
  by_cases hS : (stubbornSet z).Nonempty
  · let _ : Fintype (regularSet z) := Fintype.ofFinite _
    set Q := transientSubmatrix P z
    set B := stubbornBlock P z
    have hρ : Matrix.perronRoot Q < 1 := perronRoot_transientSubmatrix_lt_one hSto hIrr hz hS
    have hQ0 : Tendsto (fun t : ℕ ↦ Q ^ t) atTop (𝓝 0) :=
      Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
    have hQsum : Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t, Q ^ s) atTop (𝓝 ((1 - Q)⁻¹)) :=
      (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).tendsto_sum_nat
    have hBsum : ∀ (i : regularSet z) (j : stubbornSet z),
        Tendsto (fun t : ℕ ↦ ((∑ s ∈ Finset.range t, Q ^ s) * B) i j) atTop
          (𝓝 (((1 - Q)⁻¹ * B) i j)) := fun i j ↦ by
      simp_rw [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun k _ ↦
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQsum i)) k).mul_const (B k j)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hbf := fun t ↦ block_pow_formula P z t
    by_cases hi : i ∈ stubbornSet z <;> by_cases hj : j ∈ stubbornSet z
    · simp_rw [limitMatrix_apply_of_mem_stubbornSet P hi]
      have hev : ∀ t, ((selfConfMatrix P z) ^ t) i j = if i = j then 1 else 0 := fun t ↦ by
        have h4 := (hbf t).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩
        by_cases hij : i = j
        · subst hij; simpa using h4
        · simpa [hij, Subtype.ext_iff] using h4
      simpa only [hev] using tendsto_const_nhds
    · have hjR : j ∈ regularSet z := hj
      simp_rw [limitMatrix_apply_of_mem_stubbornSet P hi,
        ite_eq_right (fun (heq : i = j) ↦ hj (heq ▸ hi))]
      have hev : ∀ t, ((selfConfMatrix P z) ^ t) i j = 0 := fun t ↦
        (hbf t).2.2.1 ⟨i, hi⟩ ⟨j, hjR⟩
      simpa only [hev] using tendsto_const_nhds
    · have hiR : i ∈ regularSet z := hi
      rw [limitMatrix_apply_of_notMem_of_mem P hi hj]
      have hsum_mul : ∀ t : ℕ, ∑ s ∈ Finset.range t, Q ^ s * B =
          (∑ s ∈ Finset.range t, Q ^ s) * B := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih => simp only [Finset.sum_range_succ, ih, Matrix.add_mul]
      have hev : ∀ t, ((selfConfMatrix P z) ^ t) i j =
          ((∑ s ∈ Finset.range t, Q ^ s) * B) ⟨i, hiR⟩ ⟨j, hj⟩ :=
        fun t ↦ by
          dsimp only [Q, B] at hsum_mul
          rw [(hbf t).2.1 ⟨i, hiR⟩ ⟨j, hj⟩, hsum_mul t]
      simp_rw [hev]
      exact hBsum ⟨i, hiR⟩ ⟨j, hj⟩
    · have hiR : i ∈ regularSet z := hi
      have hjR : j ∈ regularSet z := hj
      rw [limitMatrix_apply_notMem_stubbornSet_right P hS i hj]
      have hev : ∀ t, ((selfConfMatrix P z) ^ t) i j =
          (Q ^ t) ⟨i, hiR⟩ ⟨j, hjR⟩ := fun t ↦
        (hbf t).1 ⟨i, hiR⟩ ⟨j, hjR⟩
      simp_rw [hev]
      exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ0 ⟨i, hiR⟩)) ⟨j, hjR⟩
  · have hSe : stubbornSet z = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hzint : z ∈ interiorCube V :=
      mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mpr ⟨hz, hSe⟩
    rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe]
    exact Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      (selfConfMatrix_mem_rowStochastic hSto hz) (selfConfMatrix_isIrreducible hIrr hzint)
      (selfConfMatrix_matrixPeriod_eq_one hIrr hAp hzint)
      (socialPowerVec_pos hSto hIrr hzint) (sum_socialPowerVec hSto hIrr hzint)
      (vecMul_selfConfMatrix_socialPowerVec hSto hIrr hzint)

theorem limitMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    limitMatrix P z ∈ Matrix.rowStochastic ℝ V := by
  have htend := tendsto_pow_selfConfMatrix hSto hIrr hAp hz
  have hpowSto : ∀ t : ℕ, (selfConfMatrix P z) ^ t ∈ Matrix.rowStochastic ℝ V := fun t ↦
    Submonoid.pow_mem (Matrix.rowStochastic ℝ V) (selfConfMatrix_mem_rowStochastic hSto hz) t
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact ge_of_tendsto ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i)) j)
      (Eventually.of_forall fun t ↦ Matrix.nonneg_of_mem_rowStochastic (hpowSto t))
  · have hrow : Tendsto (fun t ↦ ∑ j, ((selfConfMatrix P z) ^ t) i j) atTop
        (𝓝 (∑ j, limitMatrix P z i j)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i)) j
    have hconst : (fun t ↦ ∑ j, ((selfConfMatrix P z) ^ t) i j) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ Matrix.sum_row_of_mem_rowStochastic (hpowSto t) i
    rw [hconst] at hrow
    exact tendsto_nhds_unique hrow tendsto_const_nhds

/-- **Remark 1**: When `S(z) = ∅`, multiplying any initial vector `x₀` by
`H(z)` produces the uniform consensus value `p(z)' x₀` on every coordinate. -/
theorem limitMatrix_mulVec_of_stubbornSet_eq_empty [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) {z : V → ℝ} (hS : stubbornSet z = ∅) (x₀ : V → ℝ) (i : V) :
    (limitMatrix P z *ᵥ x₀) i = ∑ j : V, socialPowerVec P z j * x₀ j := by
  rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hS]
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]

/-- **Lemma 1(ii) (`\label{lin-sys}`, repaired)**: When `S(z) ≠ ∅`, `H(z)` satisfies the
harmonic boundary-value system `H_{ij}(z) = ∑ k, P_{ik} H_{kj}(z)` for `i ∉ S(z)` and
`H_{ij}(z) = δ^i_j` for `i ∈ S(z)`. -/
theorem limitMatrix_linear_system [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    (∀ i ∉ stubbornSet z, ∀ j : V, limitMatrix P z i j = ∑ k : V, P i k * limitMatrix P z k j) ∧
      (∀ i ∈ stubbornSet z, ∀ j : V, limitMatrix P z i j = if i = j then 1 else 0) := by
  have htend := tendsto_pow_selfConfMatrix hSto hIrr hAp hz
  have hmul : selfConfMatrix P z * limitMatrix P z = limitMatrix P z := by
    have h1 : Tendsto (fun t ↦ selfConfMatrix P z * (selfConfMatrix P z) ^ t) atTop
        (𝓝 (selfConfMatrix P z * limitMatrix P z)) :=
      (continuous_const.matrix_mul continuous_id).tendsto _ |>.comp htend
    have h2 : Tendsto (fun t ↦ (selfConfMatrix P z) ^ (t + 1)) atTop (𝓝 (limitMatrix P z)) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have heq : (fun t ↦ selfConfMatrix P z * (selfConfMatrix P z) ^ t) =
        fun t ↦ (selfConfMatrix P z) ^ (t + 1) := funext fun t ↦ (pow_succ' _ t).symm
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun i hi j ↦ ?_, fun i hi j ↦ limitMatrix_apply_of_mem_stubbornSet P hi j⟩
  have hij := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply] at hij
  have hexp : ∑ k : V, selfConfMatrix P z i k * limitMatrix P z k j =
      (1 - z i) * (∑ k : V, P i k * limitMatrix P z k j) + z i * limitMatrix P z i j := by
    simp_rw [selfConfMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  rw [hexp] at hij
  have hne : 1 - z i ≠ 0 := sub_ne_zero.mpr (mem_regularSet_iff.mp hi).symm
  have hdiff : (1 - z i) * (∑ k : V, P i k * limitMatrix P z k j - limitMatrix P z i j) = 0 := by
    linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)).symm

/-- Uniqueness for Lemma 1(ii): any matrix solving the harmonic system with boundary values on
`S(z)` equals `limitMatrix P z`. -/
theorem limitMatrix_eq_of_linear_system [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (hS : (stubbornSet z).Nonempty)
    {H : Matrix V V ℝ}
    (hReg : ∀ i ∉ stubbornSet z, ∀ j : V, H i j = ∑ k : V, P i k * H k j)
    (hStub : ∀ i ∈ stubbornSet z, ∀ j : V, H i j = if i = j then 1 else 0) :
    H = limitMatrix P z := by
  have hlin := limitMatrix_linear_system hSto hIrr hAp hz
  let D : Matrix V V ℝ := H - limitMatrix P z
  have hDS : ∀ i ∈ stubbornSet z, ∀ j : V, D i j = 0 := fun i hi j ↦ by
    simp [D, hStub i hi j, hlin.2 i hi j]
  have hDR : ∀ i ∉ stubbornSet z, ∀ j : V, D i j = ∑ k : V, P i k * D k j := fun i hi j ↦ by
    simp [D, hReg i hi j, hlin.1 i hi j, mul_sub, Finset.sum_sub_distrib]
  have hDW : selfConfMatrix P z * D = D := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ stubbornSet z
    · rw [hDS i hi j]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [selfConfMatrix_apply_of_mem_stubbornSet P hi]
        split_ifs with hik
        · subst hik; rw [hDS i hi j, mul_zero]
        · rw [zero_mul]
    · have hexp : ∑ k : V, selfConfMatrix P z i k * D k j =
          (1 - z i) * (∑ k : V, P i k * D k j) + z i * D i j := by
        simp_rw [selfConfMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
      rw [hexp, ← hDR i hi j]
      ring
  have hDpow : ∀ t : ℕ, ((selfConfMatrix P z) ^ t) * D = D := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Matrix.mul_assoc, hDW, ih]
  have hlim : Tendsto (fun t : ℕ ↦ ((selfConfMatrix P z) ^ t) * D) atTop
      (𝓝 (limitMatrix P z * D)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun k _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (tendsto_pow_selfConfMatrix hSto hIrr hAp hz) i)) k).mul_const (D k j)
  have hDeq : D = limitMatrix P z * D := tendsto_nhds_unique (by simp [hDpow]) hlim
  ext i j
  have hij := congrFun (congrFun hDeq i) j
  rw [Matrix.mul_apply] at hij
  have hzero : ∑ k : V, limitMatrix P z i k * D k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k ∈ stubbornSet z
      · rw [hDS k hk j, mul_zero]
      · rw [limitMatrix_apply_notMem_stubbornSet_right P hS i hk, zero_mul]
  rw [hzero] at hij
  exact sub_eq_zero.mp hij

/-- **Remark 2**: When `S(z₁) = S(z₂) ≠ ∅`, `H(z₁) = H(z₂)`. -/
theorem limitMatrix_eq_of_stubbornSet_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {z₁ z₂ : V → ℝ} (hz₁ : z₁ ∈ selfConfCube V)
    (hz₂ : z₂ ∈ selfConfCube V) (heq : stubbornSet z₁ = stubbornSet z₂)
    (hS : (stubbornSet z₁).Nonempty) :
    limitMatrix P z₁ = limitMatrix P z₂ := by
  have hlin := limitMatrix_linear_system hSto hIrr hAp hz₂
  exact (limitMatrix_eq_of_linear_system hSto hIrr hAp hz₁ hS
    (fun i hi j ↦ hlin.1 i (heq ▸ hi) j) (fun i hi j ↦ hlin.2 i (heq ▸ hi) j)).symm

/-- **Remark 2 (singleton case)**: If `S(z) = {i}`, then `H(z) = 1 (δ^i)'`. -/
theorem limitMatrix_eq_singleton_stubborn [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {z : V → ℝ} (hz : z ∈ selfConfCube V)
    {i : V} (hi : stubbornSet z = {i}) :
    limitMatrix P z = Matrix.vecMulVec (fun _ ↦ 1) (Pi.single i (1 : ℝ)) := by
  have hS : (stubbornSet z).Nonempty := ⟨i, hi ▸ Set.mem_singleton i⟩
  have hH_apply : ∀ a b : V,
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Pi.single i (1 : ℝ)) a b = if b = i then 1 else 0 :=
    fun a b ↦ by simp [Matrix.vecMulVec_apply, Pi.single_apply]
  refine (limitMatrix_eq_of_linear_system hSto hIrr hAp hz hS ?_ ?_).symm
  · intro r _ b
    rw [hH_apply r b]
    have hsum : ∑ k : V, P r k * Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Pi.single i (1 : ℝ)) k b =
        if b = i then ∑ k : V, P r k else 0 := by
      split_ifs with hbi
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_apply k b, ite_eq_left hbi, mul_one]
      · exact Finset.sum_eq_zero fun k _ ↦ by rw [hH_apply k b, ite_eq_right hbi, mul_zero]
    rw [hsum]
    split_ifs with hbi
    · exact (Matrix.sum_row_of_mem_rowStochastic hSto r).symm
    · rfl
  · intro s hs b
    have hsi : s = i := by simpa [hi] using hs
    subst hsi
    rw [hH_apply s b]
    simp [eq_comm]

private lemma chain_head_mem_stubborn_const [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    (z : V → ℝ) :
    ∀ (r : List V) (b j : V), r.IsChain (selfConfMatrix P z).supportDigraph.Adj →
      r.head? = some b → r.getLast? = some j → b ∈ stubbornSet z → b = j := by
  intro r
  induction r with
  | nil => intro _ _ _ hr _ _; simp at hr
  | cons p ps ihr =>
    intro b j hrc hr1 hr2 hb
    simp only [List.head?_cons, Option.some.injEq] at hr1
    subst hr1
    cases ps with
    | nil => simpa using Option.some.inj hr2
    | cons q qs =>
      simp only [List.isChain_cons_cons] at hrc
      have hpq : p = q := by
        have hpos' : 0 < selfConfMatrix P z p q := hrc.1
        rw [selfConfMatrix_apply_of_mem_stubbornSet P hb] at hpos'
        by_contra hne
        simp [hne] at hpos'
      subst hpq
      exact ihr p j hrc.2 rfl (by simpa using hr2) hb

/-- **Reachability vs positive absorption mass**: for `S(z) ≠ ∅`, `i ∉ S(z)`, and `j ∈ S(z)`,
`H_{ij}(z) > 0` iff `j` is reachable from `i` in `G_{W(z)}`. -/
theorem limitMatrix_apply_pos_iff_reaches [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (hS : (stubbornSet z).Nonempty)
    {i j : V} (hi : i ∉ stubbornSet z) (hj : j ∈ stubbornSet z) :
    0 < limitMatrix P z i j ↔
      Relation.ReflTransGen (selfConfMatrix P z).supportDigraph.Adj i j := by
  classical
  let _ : Fintype (regularSet z) := Fintype.ofFinite _
  let _ : Fintype (stubbornSet z) := Fintype.ofFinite _
  set Q := transientSubmatrix P z
  set B := stubbornBlock P z
  have hW_nn : ∀ a b : V, 0 ≤ selfConfMatrix P z a b := fun a b ↦
    Matrix.nonneg_of_mem_rowStochastic (selfConfMatrix_mem_rowStochastic hSto hz)
  have hQ_nn : ∀ a b : regularSet z, 0 ≤ Q a b := fun a b ↦ hW_nn a.1 b.1
  have hB_nn : ∀ (a : regularSet z) (b : stubbornSet z), 0 ≤ B a b := fun a b ↦ hW_nn a.1 b.1
  have hρ : Matrix.perronRoot Q < 1 := perronRoot_transientSubmatrix_lt_one hSto hIrr hz hS
  have hH_eq : limitMatrix P z i j = ((1 - Q)⁻¹ * B) ⟨i, hi⟩ ⟨j, hj⟩ :=
    limitMatrix_apply_of_notMem_of_mem P hi hj
  have hsum_inv : ∀ (a b : regularSet z),
      HasSum (fun t : ℕ ↦ (Q ^ t) a b) ((1 - Q)⁻¹ a b) := fun a b ↦ by
    simpa [one_smul, inv_one, one_pow] using Matrix.hasSum_inv_smul_one_sub_apply hρ a b
  have hsum_prod : HasSum (fun t : ℕ ↦ ((Q ^ t) * B) ⟨i, hi⟩ ⟨j, hj⟩)
      (((1 - Q)⁻¹ * B) ⟨i, hi⟩ ⟨j, hj⟩) := by
    simp only [Matrix.mul_apply]
    exact hasSum_sum fun k _ ↦ (hsum_inv ⟨i, hi⟩ k).mul_right (B k ⟨j, hj⟩)
  constructor
  · intro hpos
    rw [hH_eq, ← hsum_prod.tsum_eq] at hpos
    have hex : ∃ t : ℕ, 0 < ((Q ^ t) * B) ⟨i, hi⟩ ⟨j, hj⟩ := by
      by_contra hno
      push Not at hno
      have hzero : (fun t : ℕ ↦ ((Q ^ t) * B) ⟨i, hi⟩ ⟨j, hj⟩) = fun _ ↦ 0 := funext fun t ↦
        le_antisymm (hno t) (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hQ_nn t ⟨i, hi⟩ k) (hB_nn k ⟨j, hj⟩))
      rw [hzero, tsum_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨t, ht⟩ := hex
    rw [Matrix.mul_apply] at ht
    obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun m _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hQ_nn t ⟨i, hi⟩ m) (hB_nn m ⟨j, hj⟩)).mp ht
    have hQt : 0 < (Q ^ t) ⟨i, hi⟩ k := lt_of_le_of_ne (Matrix.pow_apply_nonneg hQ_nn t _ _)
      fun h0 ↦ by simp [← h0] at hk
    have hB : 0 < B k ⟨j, hj⟩ := lt_of_le_of_ne (hB_nn k ⟨j, hj⟩)
      fun h0 ↦ by simp [← h0] at hk
    have hQk : 0 < ((selfConfMatrix P z) ^ t) i k.1 :=
      lt_of_lt_of_le hQt (Matrix.pow_submatrixClass_le_of_nonneg hW_nn _ t ⟨i, hi⟩ k)
    have hrt1 : Relation.ReflTransGen (selfConfMatrix P z).supportDigraph.Adj i k.1 :=
      (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hW_nn i k.1).mpr ⟨t, hQk⟩
    exact hrt1.tail hB
  · intro hrt
    obtain ⟨γ, hw, hd, hl⟩ :=
      (exists_isWalk_iff_reflTransGen (selfConfMatrix P z).supportDigraph i j).mpr hrt
    have hsub_walk : ∀ (l : List V) (a : V), l.IsChain (selfConfMatrix P z).supportDigraph.Adj →
        l.head? = some a → l.getLast? = some j → (ha : a ∈ regularSet z) →
        ∃ t : ℕ, 0 < ((Q ^ t) * B) ⟨a, ha⟩ ⟨j, hj⟩ := by
      intro l
      induction l with
      | nil => intro _ _ h1 _ _; simp at h1
      | cons x xs ih =>
        intro a hc hhd hgl ha
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hgl
          exact absurd (hgl ▸ hj) ha
        | cons y ys =>
          simp only [List.isChain_cons_cons] at hc
          by_cases hy : y ∈ stubbornSet z
          · have hyj : y = j :=
              chain_head_mem_stubborn_const P z (y :: ys) y j hc.2 rfl (by simpa using hgl) hy
            subst hyj
            refine ⟨0, ?_⟩
            simp only [pow_zero, Matrix.one_mul]
            exact hc.1
          · obtain ⟨t, ht⟩ := ih y hc.2 rfl (by simpa using hgl) hy
            refine ⟨t + 1, ?_⟩
            rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
            refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (hQ_nn ⟨x, ha⟩ m)
              (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hQ_nn t m r)
                (hB_nn r ⟨j, hj⟩))) ⟨⟨y, hy⟩, Finset.mem_univ _, mul_pos hc.1 ht⟩
    obtain ⟨t, ht⟩ := hsub_walk γ i hw.2 hd hl hi
    rw [hH_eq, ← hsum_prod.tsum_eq]
    exact lt_of_lt_of_le ht (hsum_prod.summable.le_tsum t fun s _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hQ_nn s _ _)
        (hB_nn k ⟨j, hj⟩))

end LimitMatrix

/-! ### 3. Probabilistic absorption remark and Proposition 1 -/

section ProbabilisticRemarkAndProp1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `W(z)` bundled as an `NNReal` row-stochastic matrix. -/
noncomputable def selfConfRowStochastic {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    Matrix.rowStochastic ℝ≥0 V :=
  let M : Matrix V V ℝ≥0 := fun i j ↦ ⟨selfConfMatrix P z i j,
    Matrix.nonneg_of_mem_rowStochastic (selfConfMatrix_mem_rowStochastic hSto hz)⟩
  ⟨M, Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ (M i j).2, fun i ↦ NNReal.coe_injective (by
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact Matrix.sum_row_of_mem_rowStochastic (selfConfMatrix_mem_rowStochastic hSto hz) i)⟩⟩

/-- Transition Markov kernel associated with `W(z)` on the finite agent space `V`. -/
noncomputable def selfConfKernel [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) : Kernel V V :=
  Matrix.rowStochastic.toKernel (selfConfRowStochastic hSto hz)

instance [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    IsMarkovKernel (selfConfKernel hSto hz) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

private lemma selfConfKernel_pow_apply_singleton [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (n : ℕ) (i j : V) :
    ((selfConfKernel hSto hz ^ n) i {j}).toReal = ((selfConfMatrix P z) ^ n) i j := by
  have hpow : ∀ m : ℕ, ∀ a b : V,
      (((selfConfRowStochastic hSto hz ^ m).val a b : ℝ)) = ((selfConfMatrix P z) ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    | succ m ihm =>
      intro a b
      rw [pow_succ, Submonoid.coe_mul, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [NNReal.coe_mul, ihm a c]
      rfl
  rw [selfConfKernel, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
  exact hpow n i j

/-- **Remark 3**: When `S(z) ≠ ∅`, the Markov chain with transition
matrix `W(z)` reaches `S(z)` in finite time almost surely from every starting state. -/
theorem ae_hittingAfter_stubbornSet_ne_top [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (hS : (stubbornSet z).Nonempty)
    (ν : Measure V) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (selfConfKernel hSto hz),
      hittingAfter (fun n (w : ℕ → V) ↦ w n) (stubbornSet z) 0 ω ≠ ⊤ := by
  let κ := selfConfKernel hSto hz
  have hStoW := selfConfMatrix_mem_rowStochastic hSto hz
  have hreach : ∀ i : V, ∃ n : ℕ, 0 < (κ ^ n) i (stubbornSet z) := by
    intro i
    obtain ⟨s, hs⟩ := hS
    by_cases hi : i ∈ stubbornSet z
    · refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
        Set.indicator_of_mem hi, Pi.one_apply]
      exact zero_lt_one
    · have _ : Nonempty V := ⟨i⟩
      have hrt : Relation.ReflTransGen P.supportDigraph.Adj i s :=
        hIrr.isStronglyConnected_supportDigraph i s
      have hre : ∃ j ∈ stubbornSet z,
          Relation.ReflTransGen (selfConfMatrix P z).supportDigraph.Adj i j := by
        have hgo : ∀ {a b : V}, Relation.ReflTransGen P.supportDigraph.Adj a b →
            a ∉ stubbornSet z → b ∈ stubbornSet z →
            ∃ j ∈ stubbornSet z,
              Relation.ReflTransGen (selfConfMatrix P z).supportDigraph.Adj a j := by
          intro a b hab ha hb
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd hb ha
          | @head x y hxy hyb ih =>
            have hW : (selfConfMatrix P z).supportDigraph.Adj x y := by
              rw [Matrix.supportDigraph_adj]
              by_cases hne : x = y
              · subst hne
                rw [selfConfMatrix_apply_self]
                have hlt : z x < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz x).2 ha
                linarith [mul_pos (sub_pos.mpr hlt) hxy, (mem_selfConfCube_iff.mp hz x).1]
              · rw [selfConfMatrix_apply_of_ne _ _ hne]
                have hlt : z x < 1 := lt_of_le_of_ne (mem_selfConfCube_iff.mp hz x).2 ha
                exact mul_pos (sub_pos.mpr hlt) hxy
            by_cases hy : y ∈ stubbornSet z
            · exact ⟨y, hy, .single hW⟩
            · obtain ⟨j, hj, hyj⟩ := ih hy
              exact ⟨j, hj, .head hW hyj⟩
        exact hgo hrt hi hs
      obtain ⟨j, hj, hrtW⟩ := hre
      obtain ⟨n, hn⟩ := (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos
        (fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hStoW) i j).mp hrtW
      refine ⟨n, lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hj))⟩
      have hne0 : (κ ^ n) i {j} ≠ 0 := fun h0 ↦ by
        have hreal := selfConfKernel_pow_apply_singleton hSto hz n i j
        rw [h0, ENNReal.toReal_zero] at hreal
        exact hn.ne hreal
      exact pos_iff_ne_zero.mpr hne0
  exact Kernel.ae_hittingAfter_ne_top_of_finite κ (Set.toFinite _).measurableSet hreach ν

/-- **Remark 3 (transition limit & absorption probability)**: For every initial state `i` and
target state `j`, the `t`-step transition probability `(κ^t) i {j}` converges to `H_{ij}(z)`.
When `S(z) ≠ ∅`, `H_{ij}(z)` equals the asymptotic probability of absorption in state `j`. -/
theorem tendsto_selfConfKernel_pow_apply_singleton [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {z : V → ℝ} (hz : z ∈ selfConfCube V)
    (i j : V) :
    Tendsto (fun t : ℕ ↦ ((selfConfKernel hSto hz ^ t) i {j}).toReal) atTop
      (𝓝 (limitMatrix P z i j)) := by
  simp_rw [selfConfKernel_pow_apply_singleton hSto hz]
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_pow_selfConfMatrix hSto hIrr hAp hz) i)) j

/-- **Remark 3 (absorption probability)**: When `S(z) ≠ ∅`, `H_{ij}(z)` coincides with the
probability that the Markov chain with transition matrix `W(z)` started at `i` is absorbed in
state `j`. -/
theorem measureReal_absorbed_eq_limitMatrix [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {z : V → ℝ} (hz : z ∈ selfConfCube V)
    (hS : (stubbornSet z).Nonempty) (i j : V) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac i) (selfConfKernel hSto hz)).real
      {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j} = limitMatrix P z i j := by
  let κ := selfConfKernel hSto hz
  let law := TauCeti.Probability.markovChainLaw (Measure.dirac i) κ
  have hκ_self : ∀ s ∈ stubbornSet z, κ s {s}ᶜ = 0 := by
    intro s hs
    have h1 : (κ s {s}).toReal = 1 := by
      have h := selfConfKernel_pow_apply_singleton hSto hz 1 s s
      rw [pow_one, pow_one, selfConfMatrix_apply_of_mem_stubbornSet P hs] at h
      simpa [κ] using h
    have hEq1 : κ s {s} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff (measurableSet_singleton s)).mpr hEq1
  have hstep : ∀ (t : ℕ) (s : V), s ∈ stubbornSet z →
      law {w : ℕ → V | w t = s ∧ w (t + 1) ≠ s} = 0 := by
    intro t s hs
    let B : Set (ℕ → V) := (fun w : ℕ → V ↦ w t) ⁻¹' {s}
    have hB : MeasurableSet[MeasureTheory.Filtration.piLE t] B :=
      MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ ↦ V) t (measurableSet_singleton s)
    have hBm : MeasurableSet B := MeasureTheory.Filtration.le _ t B hB
    have hinter : {w : ℕ → V | w t = s ∧ w (t + 1) ≠ s} =
        B ∩ (fun w : ℕ → V ↦ w (t + 1)) ⁻¹' {s}ᶜ := rfl
    rw [hinter, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac i) κ t hB
      (measurableSet_singleton s).compl]
    have hzero : ∫⁻ w in B, κ (w t) {s}ᶜ ∂law = ∫⁻ _ in B, (0 : ℝ≥0∞) ∂law := by
      refine setLIntegral_congr_fun hBm fun w hw ↦ ?_
      have hwt : w t = s := by simpa [B] using hw
      rw [hwt, hκ_self s hs]
    rw [hzero, lintegral_zero]
  have hstay : ∀ᵐ w ∂law, ∀ t : ℕ, w t ∈ stubbornSet z → w (t + 1) = w t := by
    have hnull : law {w : ℕ → V | ∃ t : ℕ, w t ∈ stubbornSet z ∧ w (t + 1) ≠ w t} = 0 := by
      have hunion : {w : ℕ → V | ∃ t : ℕ, w t ∈ stubbornSet z ∧ w (t + 1) ≠ w t} =
          ⋃ t : ℕ, ⋃ s : stubbornSet z, {w : ℕ → V | w t = s.1 ∧ w (t + 1) ≠ s.1} := by
        ext w
        simp [exists_and_left]
      rw [hunion]
      exact measure_iUnion_null fun t ↦ measure_iUnion_null fun s ↦ hstep t s.1 s.2
    rw [ae_iff]
    convert hnull using 2
    ext w
    simp
  have hconst_after : ∀ {w : ℕ → V}, (∀ t, w t ∈ stubbornSet z → w (t + 1) = w t) →
      ∀ t₀, w t₀ ∈ stubbornSet z → ∀ t ≥ t₀, w t = w t₀ := by
    intro w hw t₀ ht₀ t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : w (t₀ + k) = w t₀ := ih (by omega)
      have hmem : w (t₀ + k) ∈ stubbornSet z := hk ▸ ht₀
      rw [← add_assoc, hw _ hmem, hk]
  by_cases hj : j ∈ stubbornSet z
  · let E : ℕ → Set (ℕ → V) := fun t ↦ {w | ∀ u ≥ t, w u = j}
    have hE_mono : Monotone E := fun a b hab w hw u hu ↦ hw u (hab.trans hu)
    have hE_union : (⋃ t, E t) = {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j} := by
      ext w; simp [E]
    have hE_meas : ∀ t : ℕ, law (E t) = (κ ^ t) i {j} := fun t ↦ by
      have hsub1 : E t ⊆ (fun w : ℕ → V ↦ w t) ⁻¹' {j} := fun w hw ↦ hw t le_rfl
      have hsub2 : ((fun w : ℕ → V ↦ w t) ⁻¹' {j}) \ E t ⊆
          {w : ℕ → V | ∃ u : ℕ, w u ∈ stubbornSet z ∧ w (u + 1) ≠ w u} := by
        intro w ⟨hwt, hnotE⟩
        by_contra hnone
        rw [Set.mem_ofPred_eq] at hnone
        push Not at hnone
        apply hnotE
        intro u hu
        have hwt' : w t = j := by simpa using hwt
        have htS : w t ∈ stubbornSet z := hwt' ▸ hj
        exact (hconst_after hnone t htS u hu).trans hwt'
      have hnull_diff : law (((fun w : ℕ → V ↦ w t) ⁻¹' {j}) \ E t) = 0 :=
        measure_mono_null hsub2 (by simpa [ae_iff] using hstay)
      have hEq_meas : law (E t) = law ((fun w : ℕ → V ↦ w t) ⁻¹' {j}) := by
        refine le_antisymm (measure_mono hsub1) ?_
        have hunion : (fun w : ℕ → V ↦ w t) ⁻¹' {j} ⊆
            E t ∪ (((fun w : ℕ → V ↦ w t) ⁻¹' {j}) \ E t) := fun w hw ↦ by
          by_cases hmem : w ∈ E t <;> [exact Or.inl hmem; exact Or.inr ⟨hw, hmem⟩]
        calc law ((fun w : ℕ → V ↦ w t) ⁻¹' {j})
            ≤ law (E t ∪ (((fun w : ℕ → V ↦ w t) ⁻¹' {j}) \ E t)) := measure_mono hunion
          _ ≤ law (E t) + law (((fun w : ℕ → V ↦ w t) ⁻¹' {j}) \ E t) := measure_union_le _ _
          _ = law (E t) := by rw [hnull_diff, add_zero]
      rw [hEq_meas, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton j),
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    have htend_meas : Tendsto (fun t : ℕ ↦ law (E t)) atTop
        (𝓝 (law {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j})) := by
      rw [← hE_union]
      exact MeasureTheory.tendsto_measure_iUnion_atTop hE_mono
    have htend_real : Tendsto (fun t : ℕ ↦ ((κ ^ t) i {j}).toReal) atTop
        (𝓝 (law.real {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j})) := by
      have htop : law {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j} ≠ ⊤ := measure_ne_top _ _
      simpa only [hE_meas, Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal htop).comp htend_meas
    exact tendsto_nhds_unique htend_real
      (tendsto_selfConfKernel_pow_apply_singleton hSto hIrr hAp hz i j)
  · have hhit := ae_hittingAfter_stubbornSet_ne_top hSto hIrr hz hS (Measure.dirac i)
    have hboth : ∀ᵐ w ∂law, hittingAfter (fun n (w : ℕ → V) ↦ w n) (stubbornSet z) 0 w ≠ ⊤ ∧
        ∀ t : ℕ, w t ∈ stubbornSet z → w (t + 1) = w t := hhit.and hstay
    have hzero : law {w : ℕ → V | ∃ N : ℕ, ∀ t ≥ N, w t = j} = 0 := by
      refine measure_mono_null (t := {w : ℕ → V | ¬ (hittingAfter (fun n (w : ℕ → V) ↦ w n)
        (stubbornSet z) 0 w ≠ ⊤ ∧ ∀ t : ℕ, w t ∈ stubbornSet z → w (t + 1) = w t)}) ?_
        (ae_iff.mp hboth)
      rintro w ⟨N, hN⟩ ⟨hhitw, hwstay⟩
      have hex : ∃ t₀ : ℕ, w t₀ ∈ stubbornSet z := by
        simpa [hittingAfter_eq_top_iff] using hhitw
      obtain ⟨t₀, ht₀⟩ := hex
      have hw_mem : w (max t₀ N) ∈ stubbornSet z :=
        (hconst_after hwstay t₀ ht₀ (max t₀ N) (le_max_left _ _)) ▸ ht₀
      have hw_eq : w (max t₀ N) = j := hN (max t₀ N) (le_max_right _ _)
      exact hj (hw_eq ▸ hw_mem)
    rw [Measure.real, hzero, ENNReal.toReal_zero,
      limitMatrix_apply_notMem_stubbornSet_right P hS i hj]

/-- The French–DeGroot discrete-time opinion evolution `x(t) = W(z)^t x(0)` (`\eqref{eq.degroot}`).
-/
def frenchDeGroot (P : Matrix V V ℝ) (z : V → ℝ) {Ω : Type*} (x0 : V → Ω → ℝ)
    (t : ℕ) (ω : Ω) : V → ℝ :=
  ((selfConfMatrix P z) ^ t) *ᵥ fun i ↦ x0 i ω

theorem frenchDeGroot_def (P : Matrix V V ℝ) (z : V → ℝ) {Ω : Type*} (x0 : V → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    frenchDeGroot P z x0 t ω = ((selfConfMatrix P z) ^ t) *ᵥ fun i ↦ x0 i ω := rfl

@[simp] theorem frenchDeGroot_zero (P : Matrix V V ℝ) (z : V → ℝ) {Ω : Type*} (x0 : V → Ω → ℝ)
    (ω : Ω) : frenchDeGroot P z x0 0 ω = fun i ↦ x0 i ω := by
  simp [frenchDeGroot]

theorem frenchDeGroot_succ (P : Matrix V V ℝ) (z : V → ℝ) {Ω : Type*} (x0 : V → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    frenchDeGroot P z x0 (t + 1) ω = selfConfMatrix P z *ᵥ frenchDeGroot P z x0 t ω := by
  simp only [frenchDeGroot, pow_succ', Matrix.mulVec_mulVec]

/-- **Proposition 1**: Under initial opinions `x_i(0) = θ + ξ_i` with
zero-mean uncorrelated finite-variance noise `E[ξ] = 0`, `E[ξ ξ'] = [σ^2]`, the French–DeGroot
opinions converge pointwise to `θ + ζ_i` where `E[ζ_i] = 0` and
`E[ζ_i^2] = ∑ j, H_{ij}(z)^2 σ_j^2`. -/
theorem tendsto_frenchDeGroot [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ : ℝ) (σSq : V → ℝ) (ξ : V → Ω → ℝ)
    (hInt : ∀ i, Integrable (ξ i) μ)
    (hIntMul : ∀ i j, Integrable (fun ω ↦ ξ i ω * ξ j ω) μ)
    (hMean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    (hCov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then σSq i else 0) :
    let ζ : V → Ω → ℝ := fun i ω ↦ ∑ j : V, limitMatrix P z i j * ξ j ω
    (∀ i ω, Tendsto (fun t ↦ frenchDeGroot P z (fun j ω' ↦ θ + ξ j ω') t ω i)
      atTop (𝓝 (θ + ζ i ω))) ∧
    (∀ i, Integrable (ζ i) μ) ∧
    (∀ i, ∫ ω, ζ i ω ∂μ = 0) ∧
    (∀ i, ∫ ω, (ζ i ω) ^ 2 ∂μ = ∑ j : V, (limitMatrix P z i j) ^ 2 * σSq j) := by
  intro ζ
  have htend := tendsto_pow_selfConfMatrix hSto hIrr hAp hz
  have hHsto := limitMatrix_mem_rowStochastic hSto hIrr hAp hz
  refine ⟨fun i ω ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlim : Tendsto (fun t ↦ ∑ j : V, ((selfConfMatrix P z) ^ t) i j * (θ + ξ j ω)) atTop
        (𝓝 (∑ j : V, limitMatrix P z i j * (θ + ξ j ω))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i)) j).mul_const (θ + ξ j ω)
    have hrhs : ∑ j : V, limitMatrix P z i j * (θ + ξ j ω) = θ + ζ i ω := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Matrix.sum_row_of_mem_rowStochastic hHsto i, one_mul, ζ]
    simpa [frenchDeGroot, Matrix.mulVec, dotProduct, hrhs] using hlim
  · exact integrable_finsetSum Finset.univ fun j _ ↦ (hInt j).const_mul _
  · rw [integral_finsetSum _ fun j _ ↦ (hInt j).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hMean j, mul_zero]
  · have hsq : ∀ ω, (ζ i ω) ^ 2 =
        ∑ j : V, ∑ k : V, (limitMatrix P z i j * limitMatrix P z i k) * (ξ j ω * ξ k ω) := by
      intro ω
      simp_rw [ζ, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsq]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum Finset.univ
      fun k _ ↦ (hIntMul j k).const_mul _]
    have hterm : ∀ j : V, ∫ ω, ∑ k : V,
        (limitMatrix P z i j * limitMatrix P z i k) * (ξ j ω * ξ k ω) ∂μ =
        (limitMatrix P z i j) ^ 2 * σSq j := by
      intro j
      rw [integral_finsetSum _ fun k _ ↦ (hIntMul j k).const_mul _]
      simp_rw [integral_const_mul, hCov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, sq]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j

end ProbabilisticRemarkAndProp1

end Papers.arxiv_2506_18195
