module

/- Source paper attribution (adapted work):
Title: Eigenvalue bounds for the quantum chromatic number of graph powers
Authors: Aida Abiad, Benjamin Jany
Source: arXiv:2503.02367 (v1), https://arxiv.org/abs/2503.02367
Copyright: Copyright (c) 2025 Aida Abiad, Benjamin Jany
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2503_02367.SecondInertialBound
public import Papers.arxiv_2503_02367.TracialFirstInertialBound

/-!
# MILP and LP Formulations for Optimizing the Quantum Eigenvalue Bounds

This module formalizes the mixed-integer linear programming (MILP) and linear programming (LP)
formulations from the Appendix (Section 7) of `arXiv:2503.02367v1` (Abiad and Jany) together with
their soundness guarantees for $\chi_{kq}(G)$ and worked examples on the $6$-cycle $C_6$:

1. **Polynomial coefficient encoding (`coeffPoly`)**:
   maps a coefficient vector $a = (a_0, \dots, a_k) \in \mathbb{R}^{k+1}$ to the real polynomial
   $p(x) = \sum_{i=0}^k a_i x^i \in \mathbb{R}_k[X]$ of degree at most $k$.
2. **MILP formulations for the first inertial-type bound (Section 7.1, and Example 13
`\label{ex:ind1:inertia1}`)**:
   - `IsFirstInertialMILPFeasible`: encodes $w(p) = (p(A))_{uu} = 0$ and the big-$M$ indicator
     constraints $p(\theta_r) - M b_r + \varepsilon \le 0$ ($b_r \in \{0, 1\}$), proving that any
     feasible solution yields $|V| / \sum_{r : b_r = 1} m_r \le \chi_{kq}(G)$.
    - `IsFirstInertialWalkRegMILPFeasible`: simplifies the diagonal constraints to the single trace
      equation $\sum_{r=0}^d m_r p(\theta_r) = 0$ for $k$-partially walk-regular graphs, proved
      equivalent to vertex-by-vertex feasibility and instantiated on $C_6$ ($k = 2$,
      $p_2(x) = \frac{1}{2}(M - \varepsilon)(x^2 - 2)$, objective $2$, giving
      $6/2 = 3 = \chi_{2q}(C_6)$).
3. **MILP formulation for the second inertial-type bound (Section 7.2,
   and Example 14)**:
   - `IsSecondInertialMILPFeasible`: encodes $\sum_{r=0}^d m_r p(\theta_r) = 0$ together with
     dual big-$M$ indicators $b, c \in \{0, 1\}^{d+1}$ tracking $\{p(\theta_r) \ge 0\}$ and
     $\{p(\theta_r) > 0\}$ with $\sum_{r : c_r = 1} m_r = \ell$, proving that any feasible solution
     satisfies $|\{j : p(\lambda_j) > 0\}| = \ell$,
     $|\{j : p(\lambda_j) < 0\}| \ge |V| - \sum_{r : b_r = 1} m_r$, and
     $1 + (|V| - \sum_{r : b_r = 1} m_r) / \ell \le \chi_{kq}(G)$.
   - Instantiated on $C_6$ ($k = 2$, $\ell = 3$, $p(x) = \varepsilon x$, objective $2$).
4. **LP formulation for the Hoffman ratio-type bound (Section 7.3)**:
   - `IsHoffmanRatioLPFeasible`: fixes $W(p) = (p(A))_{uu}$, $\lambda(p) = p(\theta_\ell)$,
     normalization $W(p) - \lambda(p) = 1$, and strict dominance $p(\theta_0) > p(\theta_r)$ for
     $r \ne 0$, proving $p(\theta_0) - p(\theta_\ell) \le \chi_{kq}(G)$ and instantiated on $C_6$
     ($k = 2$, $p(x) = \frac{1}{2}(x^2 + x)$, objective $3 = \chi_{2q}(C_6)$).

## Main declarations

- **Polynomial coefficient encoding**:
  `Papers.arxiv_2503_02367.coeffPoly`, `Papers.arxiv_2503_02367.coeffPoly_def`,
  `Papers.arxiv_2503_02367.coeffPoly_natDegree_le`, `Papers.arxiv_2503_02367.coeffPoly_eval`,
  `Papers.arxiv_2503_02367.aeval_adjMatrix_coeffPoly_apply`.
- **First inertial-type MILPs**:
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible`,
  `Papers.arxiv_2503_02367.isFirstInertialMILPFeasible_iff`,
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible.inertialMinDiag_eq_zero`,
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible.inertialUpperCount_le`,
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible.bound_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.IsFirstInertialWalkRegMILPFeasible`,
  `Papers.arxiv_2503_02367.isFirstInertialWalkRegMILPFeasible_iff_forall_vertex`,
  `Papers.arxiv_2503_02367.example_firstInertialWalkRegMILP_cycleGraph_six`.
- **Second inertial-type MILP**:
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible`,
  `Papers.arxiv_2503_02367.isSecondInertialMILPFeasible_iff`,
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible.polyPosEvalCount_eq`,
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible.sub_le_polyNegEvalCount`,
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible.bound_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.example_secondInertialMILP_cycleGraph_six`.
- **Hoffman ratio-type LP**:
  `Papers.arxiv_2503_02367.IsHoffmanRatioLPFeasible`,
  `Papers.arxiv_2503_02367.isHoffmanRatioLPFeasible_iff`,
  `Papers.arxiv_2503_02367.IsHoffmanRatioLPFeasible.bound_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.example_hoffmanRatioLP_cycleGraph_six`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`, Section 7):
- Section 7.1, MILP `(8)` (`\label{MILP:ind1:inertia}`, L806–816):
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible`,
  `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible.bound_le_quantumDistChromaticNumber`.
- Section 7.1, MILP `(9)` (`\label{MILP:ind1:inertiaWR}`, L895–904):
  `Papers.arxiv_2503_02367.IsFirstInertialWalkRegMILPFeasible`,
  `Papers.arxiv_2503_02367.isFirstInertialWalkRegMILPFeasible_iff_forall_vertex`.
- Section 7.1, Example 13 (`\label{ex:ind1:inertia1}`, L906–924):
  `Papers.arxiv_2503_02367.example_firstInertialWalkRegMILP_cycleGraph_six`.
- Section 7.2, MILP `(10)` (`\label{MILP:ind1:inertia2}`, L940–953):
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible`,
  `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible.bound_le_quantumDistChromaticNumber`.
- Section 7.2, Example 14 (L968–995):
  `Papers.arxiv_2503_02367.example_secondInertialMILP_cycleGraph_six`.
- Section 7.3, LP `(13)` (`\label{eq:ratio_chi_LP}`, L1091–1104):
  `Papers.arxiv_2503_02367.IsHoffmanRatioLPFeasible`,
  `Papers.arxiv_2503_02367.IsHoffmanRatioLPFeasible.bound_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.example_hoffmanRatioLP_cycleGraph_six`.

## Formalization Notes

See `README.md#formalization-notes` (Section 7.1, Example 13, L922: feasible quadratic
polynomial $\mathbf{a} = (-(M - \varepsilon), 0, \frac{1}{2}(M - \varepsilon))$; Section 7.2,
MILP `(10)`, L949: index domain of `c` is `{0, 1}^{d+1}`, matching `j = 0, ..., d` and
`m = (m_0, ..., m_d)`, rather than `{0, 1}^n`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2503_02367

/-! ### 1. Polynomial Coefficient Vector Encoding -/

section CoeffPoly

/-- The real polynomial $p(x) = \sum_{i=0}^k a_i x^i \in \mathbb{R}_k[X]$ associated to a
coefficient vector `a : Fin (k + 1) → ℝ`. -/
noncomputable def coeffPoly {k : ℕ} (a : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (k + 1), Polynomial.monomial i.1 (a i)

/-- Definitional unfolding of `Papers.arxiv_2503_02367.coeffPoly`. -/
theorem coeffPoly_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    coeffPoly a = ∑ i : Fin (k + 1), Polynomial.monomial i.1 (a i) :=
  rfl

/-- `coeffPoly a` has degree at most `k`. -/
theorem coeffPoly_natDegree_le {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (coeffPoly a).natDegree ≤ k := by
  rw [coeffPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun i _ ↦ ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.2)

/-- Evaluation of `coeffPoly a` at `x : ℝ`. -/
@[simp, grind =]
theorem coeffPoly_eval {k : ℕ} (a : Fin (k + 1) → ℝ) (x : ℝ) :
    (coeffPoly a).eval x = ∑ i : Fin (k + 1), a i * x ^ i.1 := by
  rw [coeffPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Entrywise evaluation of `Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)`. -/
theorem aeval_adjMatrix_coeffPoly_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (a : Fin (k + 1) → ℝ) (u v : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) u v =
      ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u v := by
  rw [coeffPoly_def, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul]

end CoeffPoly

/-! ### 2. Spectral Partition Helpers for Distinct Eigenvalues -/

section SpectralPartition

private lemma card_filter_adjEigenvalues_le_sum_indicator
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ}
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r)
    (P : ℝ → Prop) [DecidablePred P] (ind : Fin (d + 1) → Bool)
    (hind : ∀ r : Fin (d + 1), P (θ r) → ind r = true) :
    #{j : Fin (Fintype.card V) | P (G.adjEigenvalues j)} ≤
      ∑ r : Fin (d + 1), if ind r then m r else 0 := by
  let f : Fin (Fintype.card V) → Fin (d + 1) := fun j ↦ Classical.choose (hcover j)
  have hf : ∀ j : Fin (Fintype.card V), G.adjEigenvalues j = θ (f j) :=
    fun j ↦ Classical.choose_spec (hcover j)
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun j : Fin (Fintype.card V) ↦ P (G.adjEigenvalues j)
  let T : Finset (Fin (d + 1)) := Finset.univ.filter fun r : Fin (d + 1) ↦ ind r = true
  have hmaps : ∀ j ∈ S, f j ∈ T := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hf j] at hj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hind (f j) hj
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ r ∈ T, #{j ∈ S | f j = r}
      ≤ ∑ r ∈ T, m r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [← hmult r]
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hf j, hj.2]
    _ = ∑ r : Fin (d + 1), if ind r then m r else 0 := by
        rw [Finset.sum_filter]

private lemma card_filter_adjEigenvalues_eq_sum_indicator
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ}
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r)
    (P : ℝ → Prop) [DecidablePred P] (ind : Fin (d + 1) → Bool)
    (hind : ∀ r : Fin (d + 1), P (θ r) ↔ ind r = true) :
    #{j : Fin (Fintype.card V) | P (G.adjEigenvalues j)} =
      ∑ r : Fin (d + 1), if ind r then m r else 0 := by
  let f : Fin (Fintype.card V) → Fin (d + 1) := fun j ↦ Classical.choose (hcover j)
  have hf : ∀ j : Fin (Fintype.card V), G.adjEigenvalues j = θ (f j) :=
    fun j ↦ Classical.choose_spec (hcover j)
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun j : Fin (Fintype.card V) ↦ P (G.adjEigenvalues j)
  let T : Finset (Fin (d + 1)) := Finset.univ.filter fun r : Fin (d + 1) ↦ ind r = true
  have hmaps : ∀ j ∈ S, f j ∈ T := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hf j] at hj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hind (f j)).mp hj
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ r ∈ T, #{j ∈ S | f j = r} = m r := by
    intro r hr
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [← hmult r]
    congr 1
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hfr⟩; rw [hf j, hfr]
    · intro hθ
      have hfr : f j = r := hinj ((hf j).symm.trans hθ)
      exact ⟨by rw [hf j, hfr]; exact (hind r).mpr hr, hfr⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_filter]

private lemma sum_eval_adjEigenvalues_eq_sum_mul
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ}
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r)
    (p : ℝ[X]) :
    ∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j) =
      ∑ r : Fin (d + 1), (m r : ℝ) * p.eval (θ r) := by
  let f : Fin (Fintype.card V) → Fin (d + 1) := fun j ↦ Classical.choose (hcover j)
  have hf : ∀ j : Fin (Fintype.card V), G.adjEigenvalues j = θ (f j) :=
    fun j ↦ Classical.choose_spec (hcover j)
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (f j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib_eq : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ f j = r) =
      Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j = θ r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hfr ↦ by rw [hf j, hfr], fun hθ ↦ hinj ((hf j).symm.trans hθ)⟩
  have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ f j = r),
      p.eval (G.adjEigenvalues j) = p.eval (θ r) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hf j, hj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_eq, hmult r, nsmul_eq_mul]

private lemma sum_mult_eq_card
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ}
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    ∑ r : Fin (d + 1), m r = Fintype.card V := by
  have h := sum_eval_adjEigenvalues_eq_sum_mul G hcover hinj hmult 1
  simp only [Polynomial.eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

end SpectralPartition

/-! ### 3. MILP Formulations for the First Inertial-Type Bound (Section 7.1) -/

section FirstInertialMILP

/-- Feasibility predicate for MILP `(8)` (`\label{MILP:ind1:inertia}`, Section 7.1) optimizing the
first inertial-type bound at a fixed reference vertex `u : V`:
- `0 < ε` and `0 ≤ M` (big-`M` constants);
- `(p(A))_{vv} ≥ 0` for all `v ≠ u` and `(p(A))_{uu} = 0` (so `w(p) = 0`);
- `p(θ_r) - M * b_r + ε ≤ 0` for all `r : Fin (d + 1)` (`b_r ∈ {0, 1}`). -/
def IsFirstInertialMILPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (_m : Fin (d + 1) → ℕ) (u : V) (M ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b : Fin (d + 1) → Bool) : Prop :=
  0 < ε ∧ 0 ≤ M ∧
    (∀ v : V, v ≠ u → 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
    (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u u = 0) ∧
    ∀ r : Fin (d + 1),
      (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0

/-- Unfolding characterization of `Papers.arxiv_2503_02367.IsFirstInertialMILPFeasible`. -/
theorem isFirstInertialMILPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (m : Fin (d + 1) → ℕ) (u : V) (M ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b : Fin (d + 1) → Bool) :
    IsFirstInertialMILPFeasible G k θ m u M ε a b ↔
      0 < ε ∧ 0 ≤ M ∧
        (∀ v : V, v ≠ u → 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
        (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u u = 0) ∧
        ∀ r : Fin (d + 1),
          (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0 :=
  Iff.rfl

/-- Any feasible solution of MILP `(8)` at vertex `u` realizes `w(coeffPoly a) = 0`. -/
theorem IsFirstInertialMILPFeasible.inertialMinDiag_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {u : V} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b : Fin (d + 1) → Bool}
    (h : IsFirstInertialMILPFeasible G k θ m u M ε a b) :
    inertialMinDiag G (coeffPoly a) = 0 := by
  rcases h with ⟨_, _, hne, heq, _⟩
  refine le_antisymm ?_ ?_
  · have hle := inertialMinDiag_le_aeval_adjMatrix_diag G (coeffPoly a) u
    rwa [aeval_adjMatrix_coeffPoly_apply, heq] at hle
  · rw [le_inertialMinDiag_iff]
    intro v
    rw [aeval_adjMatrix_coeffPoly_apply]
    by_cases hvu : v = u
    · subst hvu; exact heq.ge
    · exact hne v hvu

/-- Any feasible solution of MILP `(8)` bounds `inertialUpperCount G (coeffPoly a)` from above by
the objective `∑ r : Fin (d + 1), if b r then m r else 0`. -/
theorem IsFirstInertialMILPFeasible.inertialUpperCount_le {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {u : V} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b : Fin (d + 1) → Bool}
    (h : IsFirstInertialMILPFeasible G k θ m u M ε a b)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    inertialUpperCount G (coeffPoly a) ≤ ∑ r : Fin (d + 1), if b r then m r else 0 := by
  rw [inertialUpperCount_def, h.inertialMinDiag_eq_zero]
  refine card_filter_adjEigenvalues_le_sum_indicator G hcover hmult
    (fun x ↦ 0 ≤ (coeffPoly a).eval x) b fun r hr ↦ ?_
  rcases h with ⟨hε, _, _, _, hbigM⟩
  have hcon := hbigM r
  rw [coeffPoly_eval] at hr
  cases hbr : b r
  · simp [hbr] at hcon
    linarith
  · rfl

/-- **Soundness of MILP `(8)`**: every feasible solution `(a, b)`
produces a valid lower bound `|V| / ∑_{r : b_r = 1} m_r ≤ χ_{kq}(G)` on the quantum
`k`-distance chromatic number. -/
theorem IsFirstInertialMILPFeasible.bound_le_quantumDistChromaticNumber {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {u : V} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b : Fin (d + 1) → Bool}
    (h : IsFirstInertialMILPFeasible G k θ m u M ε a b)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    (Fintype.card V : ℝ) / ((∑ r : Fin (d + 1), if b r then m r else 0 : ℕ) : ℝ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  have hup_le := h.inertialUpperCount_le hcover hmult
  have hup_pos : 0 < inertialUpperCount G (coeffPoly a) :=
    inertialUpperCount_pos G (coeffPoly a)
  have hmin_le :
      min (inertialUpperCount G (coeffPoly a) : ℝ) (inertialLowerCount G (coeffPoly a) : ℝ) ≤
        ((∑ r : Fin (d + 1), if b r then m r else 0 : ℕ) : ℝ) :=
    min_le_of_left_le (Nat.cast_le.mpr hup_le)
  have hmin_pos : (0 : ℝ) <
      min (inertialUpperCount G (coeffPoly a) : ℝ) (inertialLowerCount G (coeffPoly a) : ℝ) :=
    lt_min (Nat.cast_pos.mpr hup_pos) (Nat.cast_pos.mpr (inertialLowerCount_pos G (coeffPoly a)))
  have hdiv : (Fintype.card V : ℝ) / ((∑ r : Fin (d + 1), if b r then m r else 0 : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) /
        min (inertialUpperCount G (coeffPoly a) : ℝ) (inertialLowerCount G (coeffPoly a) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmin_pos hmin_le
  exact hdiv.trans
    (firstInertial_le_quantumDistChromaticNumber G (coeffPoly_natDegree_le a))

/-- Feasibility predicate for the walk-regular first inertial MILP `(9)`
(`\label{MILP:ind1:inertiaWR}`, Section 7.1), replacing the vertex diagonal constraints with the
single trace constraint `∑_{r=0}^d m_r p(θ_r) = 0`. -/
def IsFirstInertialWalkRegMILPFeasible {V : Type*}
    (_G : SimpleGraph V) (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (m : Fin (d + 1) → ℕ) (M ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b : Fin (d + 1) → Bool) : Prop :=
  0 < ε ∧ 0 ≤ M ∧
    (∑ r : Fin (d + 1), (m r : ℝ) * (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) = 0) ∧
    ∀ r : Fin (d + 1),
      (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0

/-- **Equivalence of MILP `(8)` and MILP `(9)` for `k`-partially walk-regular graphs**:
when `G.IsWalkRegularUpTo k`, every polynomial `p` of degree at most `k` has constant
diagonal `(p(A))_{uu} = |V|⁻¹ ∑_r m_r p(θ_r)`, so walk-regular MILP feasibility holds if and only
if vertex-by-vertex MILP feasibility holds for every vertex `u : V`. -/
theorem isFirstInertialWalkRegMILPFeasible_iff_forall_vertex {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    (hG : G.IsWalkRegularUpTo k) {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ}
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r)
    (M ε : ℝ) (a : Fin (k + 1) → ℝ) (b : Fin (d + 1) → Bool) :
    IsFirstInertialWalkRegMILPFeasible G k θ m M ε a b ↔
      ∀ u : V, IsFirstInertialMILPFeasible G k θ m u M ε a b := by
  have hdiag_val : ∀ u : V,
      (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u u) =
        (∑ r : Fin (d + 1), (m r : ℝ) * (∑ i : Fin (k + 1), a i * (θ r) ^ i.1)) /
          (Fintype.card V : ℝ) := by
    intro u
    rw [← aeval_adjMatrix_coeffPoly_apply,
      hG.aeval_adjMatrix_diag_eq_sum_adjEigenvalues_div (coeffPoly_natDegree_le a) u,
      sum_eval_adjEigenvalues_eq_sum_mul G hcover hinj hmult]
    simp only [coeffPoly_eval]
  constructor
  · rintro ⟨hε, hM, htr, hbigM⟩ u
    have hdiag_zero : ∀ v : V,
        (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) = 0 := by
      intro v
      rw [hdiag_val v, htr, zero_div]
    exact ⟨hε, hM, fun v _ ↦ (hdiag_zero v).ge, hdiag_zero u, hbigM⟩
  · intro hall
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨hε, hM, _, hu₀, hbigM⟩ := hall u₀
    rw [hdiag_val u₀, div_eq_zero_iff] at hu₀
    exact ⟨hε, hM, hu₀.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), hbigM⟩

/-- **Worked Example 13 (`\label{ex:ind1:inertia1}`, Section 7.1)**: on `G = cycleGraph 6` with
spectrum `{2^1, 1^2, (-1)^2, (-2)^1}` and `k = 2`, the quadratic polynomial
`p_2(x) = \frac{1}{2}(M - \varepsilon)(x^2 - 2)` (`a = ![-(M - ε), 0, (M - ε) / 2]`) and
indicator vector `b = ![true, false, false, true]` are feasible for MILP `(9)` whenever
`0 < ε` and `3 * ε ≤ M`, achieving objective value `2` and the exact lower bound
`6 / 2 = 3 = χ_{2q}(C_6)`. -/
theorem example_firstInertialWalkRegMILP_cycleGraph_six {M ε : ℝ} (hε : 0 < ε) (h3εM : 3 * ε ≤ M) :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let θ : Fin 4 → ℝ := ![2, 1, -1, -2]
    let m : Fin 4 → ℕ := ![1, 2, 2, 1]
    let a : Fin 3 → ℝ := ![-(M - ε), 0, (M - ε) / 2]
    let b : Fin 4 → Bool := ![true, false, false, true]
    IsFirstInertialWalkRegMILPFeasible G 2 θ m M ε a b ∧
      (∑ r : Fin 4, if b r then m r else 0) = 2 ∧
      (Fintype.card (Fin 6) : ℝ) / ((∑ r : Fin 4, if b r then m r else 0 : ℕ) : ℝ) =
        (G.quantumDistChromaticNumber 2 : ℝ) := by
  intro G θ m a b
  have htr : ∑ r : Fin 4, (m r : ℝ) * (∑ i : Fin 3, a i * (θ r) ^ i.1) = 0 := by
    simp [Fin.sum_univ_four, Fin.sum_univ_three, θ, m, a]
    ring
  have hbigM : ∀ r : Fin 4,
      (∑ i : Fin 3, a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0 := by
    intro r
    fin_cases r <;> simp [Fin.sum_univ_three, θ, a, b] <;> ring_nf at * <;> linarith
  have hobj : (∑ r : Fin 4, if b r then m r else 0) = 2 := by
    simp [Fin.sum_univ_four, m, b]
  have hval : (Fintype.card (Fin 6) : ℝ) / ((∑ r : Fin 4, if b r then m r else 0 : ℕ) : ℝ) =
      (G.quantumDistChromaticNumber 2 : ℝ) := by
    rw [hobj, Fintype.card_fin, hoffmanRatio_sharp_cycleGraph_six_two.2.2.2.2.2.1]
    norm_num
  exact ⟨⟨hε, by linarith, htr, hbigM⟩, hobj, hval⟩

end FirstInertialMILP

/-! ### 4. MILP Formulation for the Second Inertial-Type Bound (Section 7.2) -/

section SecondInertialMILP

/-- Feasibility predicate for MILP `(10)` (`\label{MILP:ind1:inertia2}`, Section 7.2) optimizing the
second inertial-type bound for a target positive-eigenvalue multiplicity sum `ℓ`:
- `0 < ε` and `0 ≤ M`;
- `∑_{r=0}^d m_r p(θ_r) = 0`;
- `p(θ_r) - M * b_r + ε ≤ 0` (`b_r = 1` whenever `p(θ_r) ≥ 0`);
- `p(θ_r) - M * c_r ≤ 0` (`c_r = 1` whenever `p(θ_r) > 0`);
- `p(θ_r) + M * (1 - c_r) - ε ≥ 0` (`p(θ_r) > 0` whenever `c_r = 1`);
- `∑_{r : c_r = 1} m_r = ℓ`. -/
def IsSecondInertialMILPFeasible {V : Type*}
    (_G : SimpleGraph V) (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (m : Fin (d + 1) → ℕ) (ℓ : ℕ) (M ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b c : Fin (d + 1) → Bool) : Prop :=
  0 < ε ∧ 0 ≤ M ∧
    (∑ r : Fin (d + 1), (m r : ℝ) * (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) = 0) ∧
    (∀ r : Fin (d + 1),
      (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0) ∧
    (∀ r : Fin (d + 1),
      (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if c r then 1 else 0) ≤ 0) ∧
    (∀ r : Fin (d + 1),
      0 ≤ (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) + M * (if c r then 0 else 1) - ε) ∧
    (∑ r : Fin (d + 1), if c r then m r else 0) = ℓ

/-- Unfolding characterization of `Papers.arxiv_2503_02367.IsSecondInertialMILPFeasible`. -/
theorem isSecondInertialMILPFeasible_iff {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (m : Fin (d + 1) → ℕ) (ℓ : ℕ) (M ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b c : Fin (d + 1) → Bool) :
    IsSecondInertialMILPFeasible G k θ m ℓ M ε a b c ↔
      0 < ε ∧ 0 ≤ M ∧
        (∑ r : Fin (d + 1), (m r : ℝ) * (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) = 0) ∧
        (∀ r : Fin (d + 1),
          (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0) ∧
        (∀ r : Fin (d + 1),
          (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) - M * (if c r then 1 else 0) ≤ 0) ∧
        (∀ r : Fin (d + 1),
          0 ≤ (∑ i : Fin (k + 1), a i * (θ r) ^ i.1) + M * (if c r then 0 else 1) - ε) ∧
        (∑ r : Fin (d + 1), if c r then m r else 0) = ℓ :=
  Iff.rfl

/-- Any feasible solution of MILP `(10)` has `polyPosEvalCount G (coeffPoly a) = ℓ`. -/
theorem IsSecondInertialMILPFeasible.polyPosEvalCount_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d ℓ : ℕ}
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b c : Fin (d + 1) → Bool}
    (h : IsSecondInertialMILPFeasible G k θ m ℓ M ε a b c)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    polyPosEvalCount G (coeffPoly a) = ℓ := by
  rcases h with ⟨hε, _, _, _, hc_upper, hc_lower, hsum_c⟩
  rw [polyPosEvalCount_def,
    card_filter_adjEigenvalues_eq_sum_indicator G hcover hinj hmult
      (fun x ↦ 0 < (coeffPoly a).eval x) c, hsum_c]
  intro r
  have hu := hc_upper r
  have hl := hc_lower r
  rw [coeffPoly_eval]
  cases hcr : c r
  · simp only [Bool.false_eq_true, iff_false, not_lt]
    simpa [hcr] using hu
  · simp only [iff_true]
    have hε_le : ε ≤ ∑ i : Fin (k + 1), a i * (θ r) ^ i.1 := by simpa [hcr] using hl
    linarith

/-- Any feasible solution of MILP `(10)` satisfies
`|V| - ∑_{r : b_r = 1} m_r ≤ polyNegEvalCount G (coeffPoly a)`. -/
theorem IsSecondInertialMILPFeasible.sub_le_polyNegEvalCount {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d ℓ : ℕ}
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b c : Fin (d + 1) → Bool}
    (h : IsSecondInertialMILPFeasible G k θ m ℓ M ε a b c)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (_hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    Fintype.card V - (∑ r : Fin (d + 1), if b r then m r else 0) ≤
      polyNegEvalCount G (coeffPoly a) := by
  rcases h with ⟨hε, _, _, hb_upper, _, _, _⟩
  have hnonneg_le :
      #{j : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues j)} ≤
        ∑ r : Fin (d + 1), if b r then m r else 0 := by
    refine card_filter_adjEigenvalues_le_sum_indicator G hcover hmult
      (fun x ↦ 0 ≤ (coeffPoly a).eval x) b fun r hr ↦ ?_
    have hu := hb_upper r
    rw [coeffPoly_eval] at hr
    cases hbr : b r
    · simp [hbr] at hu
      linarith
    · rfl
  have hpart :
      #{j : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues j)} +
        polyNegEvalCount G (coeffPoly a) = Fintype.card V := by
    rw [polyNegEvalCount_def]
    have hcomp :
        (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
          (coeffPoly a).eval (G.adjEigenvalues j) < 0) =
          (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
            0 ≤ (coeffPoly a).eval (G.adjEigenvalues j))ᶜ := by
      ext j
      simp [not_le]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    have hle_univ :
        #{j : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues j)} ≤
          Fintype.card V := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le Finset.univ
          (fun j : Fin (Fintype.card V) ↦ 0 ≤ (coeffPoly a).eval (G.adjEigenvalues j)))
    exact Nat.add_sub_of_le hle_univ
  omega

/-- **Soundness of MILP `(10)`**: when `G` is `k`-partially
walk-regular and `0 < ℓ`, every feasible solution `(a, b, c)` yields a valid lower bound
`1 + (|V| - ∑_{r : b_r = 1} m_r) / ℓ ≤ χ_{kq}(G)`. -/
theorem IsSecondInertialMILPFeasible.bound_le_quantumDistChromaticNumber {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d ℓ : ℕ}
    (hG : G.IsWalkRegularUpTo k) (hℓ : 0 < ℓ)
    {θ : Fin (d + 1) → ℝ} {m : Fin (d + 1) → ℕ} {M ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b c : Fin (d + 1) → Bool}
    (h : IsSecondInertialMILPFeasible G k θ m ℓ M ε a b c)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hinj : Function.Injective θ)
    (hmult : ∀ r : Fin (d + 1), #{j : Fin (Fintype.card V) | G.adjEigenvalues j = θ r} = m r) :
    1 + ((Fintype.card V - (∑ r : Fin (d + 1), if b r then m r else 0) : ℕ) : ℝ) / (ℓ : ℝ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  have hsum_eval : ∑ j : Fin (Fintype.card V), (coeffPoly a).eval (G.adjEigenvalues j) = 0 := by
    rw [sum_eval_adjEigenvalues_eq_sum_mul G hcover hinj hmult]
    simpa [coeffPoly_eval] using h.2.2.1
  have hpos_eq : polyPosEvalCount G (coeffPoly a) = ℓ :=
    h.polyPosEvalCount_eq hcover hinj hmult
  have hneg_ge : Fintype.card V - (∑ r : Fin (d + 1), if b r then m r else 0) ≤
      polyNegEvalCount G (coeffPoly a) :=
    h.sub_le_polyNegEvalCount hcover hinj hmult
  have hpos_pos : 0 < polyPosEvalCount G (coeffPoly a) := hpos_eq ▸ hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hdiv :
      ((Fintype.card V - (∑ r : Fin (d + 1), if b r then m r else 0) : ℕ) : ℝ) / (ℓ : ℝ) ≤
        (polyNegEvalCount G (coeffPoly a) : ℝ) / (polyPosEvalCount G (coeffPoly a) : ℝ) := by
    rw [hpos_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hneg_ge) hℓ_pos.le
  have hbound :=
    secondInertial_neg_div_pos_le_quantumDistChromaticNumber hG (coeffPoly_natDegree_le a)
      hsum_eval.ge hpos_pos
  linarith

/-- **Worked Example 14 (Section 7.2)**: on `G = cycleGraph 6` with spectrum
`{2^1, 1^2, (-1)^2, (-2)^1}`, `k = 2`, and `ℓ = 3`, the linear polynomial `p(x) = ε x`
(`a = ![0, ε, 0]`) and indicators `b = c = ![true, true, false, false]` are feasible for
MILP `(10)` whenever `0 < ε` and `3 * ε ≤ M`, giving objective value `1 + (6 - 3) / 3 = 2`. -/
theorem example_secondInertialMILP_cycleGraph_six {M ε : ℝ} (hε : 0 < ε) (h3εM : 3 * ε ≤ M) :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let θ : Fin 4 → ℝ := ![2, 1, -1, -2]
    let m : Fin 4 → ℕ := ![1, 2, 2, 1]
    let a : Fin 3 → ℝ := ![0, ε, 0]
    let b : Fin 4 → Bool := ![true, true, false, false]
    let c : Fin 4 → Bool := ![true, true, false, false]
    IsSecondInertialMILPFeasible G 2 θ m 3 M ε a b c ∧
      1 + ((Fintype.card (Fin 6) - (∑ r : Fin 4, if b r then m r else 0) : ℕ) : ℝ) / 3 = 2 := by
  intro G θ m a b c
  have htr : ∑ r : Fin 4, (m r : ℝ) * (∑ i : Fin 3, a i * (θ r) ^ i.1) = 0 := by
    simp [Fin.sum_univ_four, Fin.sum_univ_three, θ, m, a]
  have hb : ∀ r : Fin 4,
      (∑ i : Fin 3, a i * (θ r) ^ i.1) - M * (if b r then 1 else 0) + ε ≤ 0 := by
    intro r
    fin_cases r <;> simp [Fin.sum_univ_three, θ, a, b] <;> linarith
  have hcu : ∀ r : Fin 4,
      (∑ i : Fin 3, a i * (θ r) ^ i.1) - M * (if c r then 1 else 0) ≤ 0 := by
    intro r
    fin_cases r <;> simp [Fin.sum_univ_three, θ, a, c] <;> linarith
  have hcl : ∀ r : Fin 4,
      0 ≤ (∑ i : Fin 3, a i * (θ r) ^ i.1) + M * (if c r then 0 else 1) - ε := by
    intro r
    fin_cases r <;> simp [Fin.sum_univ_three, θ, a, c] <;> linarith
  have hc_sum : (∑ r : Fin 4, if c r then m r else 0) = 3 := by
    simp [Fin.sum_univ_four, m, c]
  have hb_sum : (∑ r : Fin 4, if b r then m r else 0) = 3 := by
    simp [Fin.sum_univ_four, m, b]
  have hobj :
      1 + ((Fintype.card (Fin 6) - (∑ r : Fin 4, if b r then m r else 0) : ℕ) : ℝ) / 3 = 2 := by
    rw [hb_sum, Fintype.card_fin]
    norm_num
  exact ⟨⟨hε, by linarith, htr, hb, hcu, hcl, hc_sum⟩, hobj⟩

end SecondInertialMILP

/-! ### 5. LP Formulation for the Hoffman Ratio-Type Bound (Section 7.3) -/

section HoffmanRatioLP

/-- Feasibility predicate for LP `(13)` (`\label{eq:ratio_chi_LP}`, Section 7.3) optimizing the
Hoffman ratio-type bound at vertex `u : V` and minimum-eigenvalue index `ℓ : Fin (d + 1)`:
- `(p(A))_{vv} ≤ (p(A))_{uu}` for all `v ≠ u` (`W(p) = (p(A))_{uu}`);
- `(p(A))_{uu} - p(θ_ℓ) = 1` (`W(p) - λ(p) = 1`);
- `p(θ_0) > p(θ_r)` for all `r ≠ 0`;
- `p(θ_r) ≥ p(θ_ℓ)` for all `r ≠ 0` (`λ(p) = p(θ_ℓ)`). -/
def IsHoffmanRatioLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (u : V) (ℓ : Fin (d + 1)) (a : Fin (k + 1) → ℝ) : Prop :=
  (∀ v : V, v ≠ u →
    ∑ i : Fin (k + 1), a i * (((G.adjMatrix ℝ) ^ i.1) v v - ((G.adjMatrix ℝ) ^ i.1) u u) ≤ 0) ∧
  (∑ i : Fin (k + 1), a i * (((G.adjMatrix ℝ) ^ i.1) u u - (θ ℓ) ^ i.1) = 1) ∧
  (∀ r : Fin (d + 1), r ≠ 0 → 0 < ∑ i : Fin (k + 1), a i * ((θ 0) ^ i.1 - (θ r) ^ i.1)) ∧
  (∀ r : Fin (d + 1), r ≠ 0 → 0 ≤ ∑ i : Fin (k + 1), a i * ((θ r) ^ i.1 - (θ ℓ) ^ i.1))

/-- Unfolding characterization of `Papers.arxiv_2503_02367.IsHoffmanRatioLPFeasible`. -/
theorem isHoffmanRatioLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {d : ℕ}
    (θ : Fin (d + 1) → ℝ) (u : V) (ℓ : Fin (d + 1)) (a : Fin (k + 1) → ℝ) :
    IsHoffmanRatioLPFeasible G k θ u ℓ a ↔
      (∀ v : V, v ≠ u →
        ∑ i : Fin (k + 1),
          a i * (((G.adjMatrix ℝ) ^ i.1) v v - ((G.adjMatrix ℝ) ^ i.1) u u) ≤ 0) ∧
      (∑ i : Fin (k + 1), a i * (((G.adjMatrix ℝ) ^ i.1) u u - (θ ℓ) ^ i.1) = 1) ∧
      (∀ r : Fin (d + 1), r ≠ 0 → 0 < ∑ i : Fin (k + 1), a i * ((θ 0) ^ i.1 - (θ r) ^ i.1)) ∧
      (∀ r : Fin (d + 1), r ≠ 0 → 0 ≤ ∑ i : Fin (k + 1), a i * ((θ r) ^ i.1 - (θ ℓ) ^ i.1)) :=
  Iff.rfl

/-- **Soundness of LP `(13)`**: when `θ 0` is the simple top adjacency
eigenvalue `G.adjEigenvalues ⟨0, _⟩`, `ℓ ≠ 0`, and `θ ℓ` is attained in the spectrum of `G`,
every feasible coefficient vector `a` satisfies `W(coeffPoly a) - λ(coeffPoly a) = 1` and
`p(θ_0) - p(θ_ℓ) ≤ χ_{kq}(G)`. -/
theorem IsHoffmanRatioLPFeasible.bound_le_quantumDistChromaticNumber {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {θ : Fin (d + 1) → ℝ} {u : V} {ℓ : Fin (d + 1)} (hℓ : ℓ ≠ 0)
    {a : Fin (k + 1) → ℝ} (h : IsHoffmanRatioLPFeasible G k θ u ℓ a)
    (htop : θ 0 = G.adjEigenvalues ⟨0, Fintype.card_pos⟩)
    (hsimple : ∀ j : Fin (Fintype.card V), G.adjEigenvalues j = θ 0 → j = ⟨0, Fintype.card_pos⟩)
    (hcover : ∀ j : Fin (Fintype.card V), ∃ r : Fin (d + 1), G.adjEigenvalues j = θ r)
    (hatt : ∃ j : Fin (Fintype.card V), G.adjEigenvalues j = θ ℓ) :
    (coeffPoly a).eval (θ 0) - (coeffPoly a).eval (θ ℓ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  rcases h with ⟨hdiag_le, hnorm, hdom, hmin⟩
  have hW : hoffmanMaxDiag G (coeffPoly a) =
      (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) u u := by
    refine le_antisymm ?_ (aeval_adjMatrix_diag_le_hoffmanMaxDiag G (coeffPoly a) u)
    rw [hoffmanMaxDiag_le_iff]
    intro v
    by_cases hvu : v = u
    · subst hvu; exact le_rfl
    · have hv := hdiag_le v hvu
      simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] at hv
      rwa [aeval_adjMatrix_coeffPoly_apply, aeval_adjMatrix_coeffPoly_apply]
  have hgt : ∀ j : Fin (Fintype.card V), j ≠ ⟨0, Fintype.card_pos⟩ →
      (coeffPoly a).eval (G.adjEigenvalues j) <
        (coeffPoly a).eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) := by
    intro j hj
    obtain ⟨r, hr⟩ := hcover j
    have hr0 : r ≠ 0 := fun h0 ↦ hj (hsimple j (hr.trans (h0 ▸ rfl)))
    have hdom_r := hdom r hr0
    simp only [mul_sub, Finset.sum_sub_distrib, sub_pos, ← coeffPoly_eval] at hdom_r
    rwa [hr, ← htop]
  obtain ⟨jℓ, hjℓ⟩ := hatt
  have hjℓ_ne : jℓ ≠ ⟨0, Fintype.card_pos⟩ := fun h0 ↦
    hℓ (by
      have h0_eq : θ ℓ = θ 0 := hjℓ.symm.trans (congrArg G.adjEigenvalues h0 |>.trans htop.symm)
      have hjℓ' : G.adjEigenvalues jℓ = θ 0 := hjℓ.trans h0_eq
      exact absurd (hsimple jℓ hjℓ') (by
        intro _
        have hdom_ℓ := hdom ℓ hℓ
        simp only [mul_sub, Finset.sum_sub_distrib, sub_pos, ← coeffPoly_eval] at hdom_ℓ
        rw [h0_eq] at hdom_ℓ
        exact lt_irrefl _ hdom_ℓ))
  have hlam : hoffmanMinEval G (coeffPoly a) = (coeffPoly a).eval (θ ℓ) := by
    refine le_antisymm ?_ ?_
    · exact hjℓ ▸ hoffmanMinEval_le_eval_adjEigenvalues G (coeffPoly a) hjℓ_ne
    · rw [le_hoffmanMinEval_iff]
      intro j hj
      obtain ⟨r, hr⟩ := hcover j
      have hr0 : r ≠ 0 := fun h0 ↦ hj (hsimple j (hr.trans (h0 ▸ rfl)))
      have hmin_r := hmin r hr0
      simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg, ← coeffPoly_eval] at hmin_r
      rwa [hr]
  have hdenom : hoffmanMaxDiag G (coeffPoly a) - hoffmanMinEval G (coeffPoly a) = 1 := by
    rw [hW, hlam, aeval_adjMatrix_coeffPoly_apply, coeffPoly_eval, ← Finset.sum_sub_distrib]
    simpa [mul_sub] using hnorm
  have hbound := hoffmanRatio_le_quantumDistChromaticNumber G (coeffPoly_natDegree_le a) hgt
  rw [hlam] at hdenom
  rw [← htop, hlam, hdenom, div_one] at hbound
  exact hbound

/-- **Worked witness for LP `(13)` (`\label{eq:ratio_chi_LP}`, Section 7.3)**: on `G = cycleGraph 6`
with distinct eigenvalues `θ = ![2, 1, -1, -2]`, `k = 2`, `u = 0`, and `ℓ = 2` (`θ 2 = -1`), the
normalized quadratic polynomial `p(x) = \frac{1}{2}(x^2 + x)` (`a = ![0, 1 / 2, 1 / 2]`) is
feasible for LP `(13)` and attains the exact bound `p(2) - p(-1) = 3 = χ_{2q}(C_6)`. -/
theorem example_hoffmanRatioLP_cycleGraph_six :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let θ : Fin 4 → ℝ := ![2, 1, -1, -2]
    let a : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    IsHoffmanRatioLPFeasible G 2 θ 0 2 a ∧
      (coeffPoly a).eval (θ 0) - (coeffPoly a).eval (θ 2) =
        (G.quantumDistChromaticNumber 2 : ℝ) := by
  intro G θ a
  have hdiag : ∀ v : Fin 6,
      (∑ i : Fin 3, a i * ((G.adjMatrix ℝ) ^ i.1) v v) = 1 := by
    intro v
    have hsq : (G.adjMatrix ℝ ^ 2) v v = 2 := by
      have hreg : G.IsRegularOfDegree 2 := fun w ↦ by revert w; decide
      rw [sq, Matrix.mul_apply]
      have hsum : (∑ w : Fin 6, G.adjMatrix ℝ v w * G.adjMatrix ℝ w v) =
          (G.degree v : ℝ) := by
        rw [SimpleGraph.degree]
        have hsym : ∀ w : Fin 6, G.adjMatrix ℝ v w * G.adjMatrix ℝ w v =
            if w ∈ G.neighborFinset v then (1 : ℝ) else 0 := fun w ↦ by
          by_cases h : G.Adj v w
          · have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr h
            simp [SimpleGraph.adjMatrix_apply, h, h.symm, hw]
          · have hw : w ∉ G.neighborFinset v := fun hm ↦ h ((G.mem_neighborFinset v w).mp hm)
            simp [SimpleGraph.adjMatrix_apply, h, hw]
        simp_rw [hsym, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum, hreg v]
      norm_num
    have hlin : (G.adjMatrix ℝ) v v = 0 := by simp
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, Matrix.one_apply_eq, Fin.val_one,
      pow_one, Fin.val_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      hlin, hsq]
    norm_num
  have h1 : ∀ v : Fin 6, v ≠ 0 →
      ∑ i : Fin 3, a i * (((G.adjMatrix ℝ) ^ i.1) v v - ((G.adjMatrix ℝ) ^ i.1) 0 0) ≤ 0 := by
    intro v _
    simp only [mul_sub, Finset.sum_sub_distrib, hdiag v, hdiag 0, sub_self, le_rfl]
  have h2 : ∑ i : Fin 3, a i * (((G.adjMatrix ℝ) ^ i.1) 0 0 - (θ 2) ^ i.1) = 1 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hdiag 0]
    simp [Fin.sum_univ_three, θ, a]
  have h3 : ∀ r : Fin 4, r ≠ 0 →
      0 < ∑ i : Fin 3, a i * ((θ 0) ^ i.1 - (θ r) ^ i.1) := by
    intro r hr
    fin_cases r
    · exact absurd rfl hr
    · simp [Fin.sum_univ_three, θ, a]; norm_num
    · simp [Fin.sum_univ_three, θ, a]; norm_num
    · simp [Fin.sum_univ_three, θ, a]
  have h4 : ∀ r : Fin 4, r ≠ 0 →
      0 ≤ ∑ i : Fin 3, a i * ((θ r) ^ i.1 - (θ 2) ^ i.1) := by
    intro r hr
    fin_cases r
    · exact absurd rfl hr
    · simp [Fin.sum_univ_three, θ, a]
    · simp [θ, a]
    · simp [Fin.sum_univ_three, θ, a]; norm_num
  have hobj : (coeffPoly a).eval (θ 0) - (coeffPoly a).eval (θ 2) =
      (G.quantumDistChromaticNumber 2 : ℝ) := by
    rw [hoffmanRatio_sharp_cycleGraph_six_two.2.2.2.2.2.1]
    simp [θ, a]
    simp [Fin.sum_univ_three]
    norm_num
  exact ⟨⟨h1, h2, h3, h4⟩, hobj⟩

end HoffmanRatioLP

end Papers.arxiv_2503_02367
