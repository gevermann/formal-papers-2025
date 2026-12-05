module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2505_04546.Game

import PaperLib.Optimization.GameTheory.ZeroSum
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Shapley Operator, Minimax LP Duality, Perron Root, and Nonlinear Krein-Rutman Eigenpair

This module develops the nonlinear Shapley Bellman operator $\mathcal{L}$ on $E \to \mathbb{R}$
for finite zero-sum risk-sensitive average stochastic games, minimax selector and Primal/Dual LP
duality via von Neumann's minimax theorem, monotonicity, positive homogeneity, Lipschitz continuity,
existence of the Perron spectral root $\lambda_*$, and existence of nonnegative and strictly
positive Shapley eigenpairs via Brouwer's fixed-point theorem.

## Main declarations

* `Papers.arxiv_2505_04546.nonnegFuncs`, `Papers.arxiv_2505_04546.posFuncs`,
  `Papers.arxiv_2505_04546.oneVec`: positive cone $\mathcal{M}_+$, interior $\mathcal{M}_+^o$,
  and unit vector $\mathbf{1}$ on $E \to \mathbb{R}$.
* `Papers.arxiv_2505_04546.shapleyStageKernel`, `Papers.arxiv_2505_04546.shapleyStageOp`,
  `Papers.arxiv_2505_04546.shapleyOp`, `Papers.arxiv_2505_04546.shapleyOpIter`,
  `Papers.arxiv_2505_04546.IsShapleySolution`: Shapley Bellman operator $\mathcal{L}$, its
  iterates $\mathcal{L}^n$, and the Shapley eigenvalue equation $\lambda h = \mathcal{L} h$.
* `Papers.arxiv_2505_04546.IsMinimaxSelector`, `Papers.arxiv_2505_04546.IsPrimalLPFeasible`,
  `Papers.arxiv_2505_04546.IsPrimalLPOptimal`, `Papers.arxiv_2505_04546.IsDualLPFeasible`,
  `Papers.arxiv_2505_04546.IsDualLPOptimal`,
  `Papers.arxiv_2505_04546.exists_isMinimaxSelector_and_lpOptimal`: minimax selectors and
  Primal/Dual LP duality at every state.
* `Papers.arxiv_2505_04546.shapleyOp_mono`, `Papers.arxiv_2505_04546.shapleyOp_smul`,
  `Papers.arxiv_2505_04546.norm_shapleyOp_sub_le`,
  `Papers.arxiv_2505_04546.oneVec_le_shapleyOp_oneVec`: monotonicity, positive homogeneity,
  Lipschitz bound, and lower bound at $\mathbf{1}$.
* `Papers.arxiv_2505_04546.perronRoot`,
  `Papers.arxiv_2505_04546.tendsto_norm_shapleyOpIter_oneVec_rpow`,
  `Papers.arxiv_2505_04546.one_le_perronRoot`,
  `Papers.arxiv_2505_04546.perronRoot_eq_opNormSup_lim`: Perron spectral radius $\lambda_*$
  and operator-norm growth characterization.
* `Papers.arxiv_2505_04546.exists_nonneg_shapley_eigenpair`,
  `Papers.arxiv_2505_04546.isShapleySolution_exp_decay_bound`,
  `Papers.arxiv_2505_04546.exists_pos_shapley_eigenpair`: nonlinear Krein-Rutman eigenpair
  existence and strict positivity under irreducibility.

## Source correspondence

* Equation `\label{SE}` and cone notation `\label{M}` (Section 3): `nonnegFuncs`, `posFuncs`,
  `oneVec`, `shapleyStageKernel`, `shapleyStageOp`, `shapleyOp`, `shapleyOpIter`,
  `IsShapleySolution`.
* Definition `\label{max-min}` and Lemma `\label{lem-minimax}` / `\label{LP}` (Section 3):
  `IsMinimaxSelector`, `IsPrimalLPFeasible`, `IsPrimalLPOptimal`, `IsDualLPFeasible`,
  `IsDualLPOptimal`, `exists_isMinimaxSelector_and_lpOptimal`.
* Proposition `\label{pro-value}` parts (a)--(b) and equations `\label{L-mono}`--`\label{L-ineq2}`
  (Section 3): `shapleyOp_mono`, `shapleyOp_smul`, `perronRoot`,
  `tendsto_norm_shapleyOpIter_oneVec_rpow`, `perronRoot_eq_opNormSup_lim`,
  `oneVec_le_shapleyOpIter_oneVec`, `norm_shapleyOp_sub_le`, `exists_nonneg_shapley_eigenpair`,
  `isShapleySolution_exp_decay_bound`, `exists_pos_shapley_eigenpair`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function
open scoped BigOperators Topology

namespace Papers.arxiv_2505_04546

/-! ### Ordered cone and supremum norm on `E → ℝ` -/

section ConeNorm

variable {E : Type*}

/-- Nonnegative cone $\mathcal{M}_+ = \{h : E \to \mathbb{R} \mid \forall i,\, h(i) \ge 0\}$. -/
@[expose] def nonnegFuncs (E : Type*) : Set (E → ℝ) := {h | ∀ i, 0 ≤ h i}

/-- Strictly positive interior $\mathcal{M}_+^o = \{h : E \to \mathbb{R} \mid \forall i,\,
h(i) > 0\}$. -/
@[expose] def posFuncs (E : Type*) : Set (E → ℝ) := {h | ∀ i, 0 < h i}

/-- Constant unit vector $\mathbf{1} : E \to \mathbb{R}$. -/
@[expose] def oneVec (E : Type*) : E → ℝ := fun _ ↦ 1

lemma nonnegFuncs_def (E : Type*) : nonnegFuncs E = {h : E → ℝ | ∀ i, 0 ≤ h i} := rfl
lemma posFuncs_def (E : Type*) : posFuncs E = {h : E → ℝ | ∀ i, 0 < h i} := rfl
lemma oneVec_def (E : Type*) : oneVec E = fun _ : E ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma mem_nonnegFuncs_iff {h : E → ℝ} : h ∈ nonnegFuncs E ↔ ∀ i, 0 ≤ h i := Iff.rfl
@[simp, grind =] lemma mem_posFuncs_iff {h : E → ℝ} : h ∈ posFuncs E ↔ ∀ i, 0 < h i := Iff.rfl
@[simp, grind =] lemma oneVec_apply (E : Type*) (i : E) : oneVec E i = 1 := rfl

lemma posFuncs_subset_nonnegFuncs (E : Type*) : posFuncs E ⊆ nonnegFuncs E :=
  fun _ hh i ↦ (hh i).le
lemma oneVec_mem_posFuncs (E : Type*) : oneVec E ∈ posFuncs E := fun _ ↦ zero_lt_one
lemma oneVec_mem_nonnegFuncs (E : Type*) : oneVec E ∈ nonnegFuncs E := fun _ ↦ zero_le_one
lemma zero_mem_nonnegFuncs (E : Type*) : (0 : E → ℝ) ∈ nonnegFuncs E := fun _ ↦ le_rfl

lemma norm_oneVec (E : Type*) [Fintype E] [Nonempty E] : ‖oneVec E‖ = 1 :=
  (pi_norm_const (1 : ℝ)).trans norm_one

lemma norm_eq_sup'_abs [Fintype E] [Nonempty E] (h : E → ℝ) :
    ‖h‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |h i|) := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |h i|) :=
    (abs_nonneg (h i₀)).trans (Finset.le_sup' (fun i ↦ |h i|) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    exact fun i ↦ (Real.norm_eq_abs (h i)).symm.trans_le
      (Finset.le_sup' (fun j ↦ |h j|) (Finset.mem_univ i))
  · exact Finset.sup'_le _ _ fun i _ ↦ (Real.norm_eq_abs (h i)).symm.trans_le (norm_le_pi_norm h i)

lemma abs_apply_le_norm [Fintype E] (h : E → ℝ) (i : E) : |h i| ≤ ‖h‖ :=
  (Real.norm_eq_abs (h i)).symm.trans_le (norm_le_pi_norm h i)

lemma apply_le_norm [Fintype E] (h : E → ℝ) (i : E) : h i ≤ ‖h‖ :=
  (le_abs_self (h i)).trans (abs_apply_le_norm h i)

lemma le_norm_mul_oneVec [Fintype E] {h : E → ℝ} (hh : h ∈ nonnegFuncs E) (i : E) :
    h i ≤ (‖h‖ • oneVec E) i := by
  simpa [abs_of_nonneg (hh i)] using abs_apply_le_norm h i

end ConeNorm

/-! ### Shapley Bellman operator and iterates -/

section ShapleyBellman

variable {E A B : Type*} [Fintype E]

/-- One-step risk-sensitive kernel $e^{\theta c(i,a,b)} \sum_{j \in E} h(j) P(j \mid i,a,b)$. -/
@[expose] noncomputable def shapleyStageKernel (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (i : E) (a : A) (b : B) : ℝ :=
  Real.exp (G.theta * G.cost i a b) * ∑ j : E, h j * G.transProb i a b j

lemma shapleyStageKernel_def (G : RiskSensitiveGame E A B) (h : E → ℝ) :
    shapleyStageKernel G h = fun i a b ↦
      Real.exp (G.theta * G.cost i a b) * ∑ j : E, h j * G.transProb i a b j := rfl

@[simp, grind =]
lemma shapleyStageKernel_apply (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (i : E) (a : A) (b : B) :
    shapleyStageKernel G h i a b =
      Real.exp (G.theta * G.cost i a b) * ∑ j : E, h j * G.transProb i a b j := rfl

/-- Stage Bellman bilinear form $\mathcal{L}^{\mu,\nu} h(i) =
\sum_{a \in A(i)} \sum_{b \in B(i)} e^{\theta c(i,a,b)} (\sum_j h(j) P(j \mid i,a,b))
\mu(a)\nu(b)$. -/
@[expose] noncomputable def shapleyStageOp (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ)
    (h : E → ℝ) (i : E) : ℝ :=
  ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ν b

lemma shapleyStageOp_def (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ) (h : E → ℝ) :
    shapleyStageOp G μ ν h = fun i ↦
      ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ν b := rfl

@[simp, grind =]
lemma shapleyStageOp_apply (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ)
    (h : E → ℝ) (i : E) :
    shapleyStageOp G μ ν h i =
      ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ν b := rfl

/-- Nonlinear Shapley Bellman operator
$\mathcal{L}h(i) = \inf_{\mu \in \mathcal{P}(A(i))} \sup_{\nu \in \mathcal{P}(B(i))}
\mathcal{L}^{\mu,\nu} h(i)$. -/
@[expose] noncomputable def shapleyOp (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E) : ℝ :=
  sInf ((fun μ : A → ℝ ↦
    sSup ((fun ν : B → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admB i))) ''
      probDistSet (G.admA i))

lemma shapleyOp_def (G : RiskSensitiveGame E A B) (h : E → ℝ) :
    shapleyOp G h = fun i ↦
      sInf ((fun μ : A → ℝ ↦
        sSup ((fun ν : B → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admB i))) ''
          probDistSet (G.admA i)) := rfl

lemma shapleyOp_apply (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E) :
    shapleyOp G h i =
      sInf ((fun μ : A → ℝ ↦
        sSup ((fun ν : B → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admB i))) ''
          probDistSet (G.admA i)) := rfl

/-- $n$-fold iterate $\mathcal{L}^n h$ of the Shapley Bellman operator. -/
@[expose] noncomputable def shapleyOpIter (G : RiskSensitiveGame E A B) : ℕ → (E → ℝ) → (E → ℝ)
  | 0, h => h
  | n + 1, h => shapleyOp G (shapleyOpIter G n h)

@[simp] lemma shapleyOpIter_zero (G : RiskSensitiveGame E A B) (h : E → ℝ) :
    shapleyOpIter G 0 h = h := rfl

@[simp] lemma shapleyOpIter_succ (G : RiskSensitiveGame E A B) (n : ℕ) (h : E → ℝ) :
    shapleyOpIter G (n + 1) h = shapleyOp G (shapleyOpIter G n h) := rfl

lemma shapleyOpIter_succ' (G : RiskSensitiveGame E A B) (n : ℕ) (h : E → ℝ) :
    shapleyOpIter G (n + 1) h = shapleyOpIter G n (shapleyOp G h) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shapleyOpIter_succ, ih, ← shapleyOpIter_succ]

lemma shapleyOpIter_add (G : RiskSensitiveGame E A B) (m n : ℕ) (h : E → ℝ) :
    shapleyOpIter G (m + n) h = shapleyOpIter G m (shapleyOpIter G n h) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, shapleyOpIter_succ, ih, shapleyOpIter_succ]

/-- Solution predicate for the Shapley eigenvalue equation $\lambda h(i) = \mathcal{L}h(i)$
for all $i \in E$. -/
@[expose] def IsShapleySolution (G : RiskSensitiveGame E A B) (lam : ℝ) (h : E → ℝ) : Prop :=
  ∀ i : E, lam * h i = shapleyOp G h i

lemma isShapleySolution_def (G : RiskSensitiveGame E A B) (lam : ℝ) (h : E → ℝ) :
    IsShapleySolution G lam h = ∀ i : E, lam * h i = shapleyOp G h i := rfl

@[simp, grind =] lemma isShapleySolution_iff {G : RiskSensitiveGame E A B} {lam : ℝ} {h : E → ℝ} :
    IsShapleySolution G lam h ↔ ∀ i : E, lam * h i = shapleyOp G h i := Iff.rfl

lemma shapleyStageOp_diracDist_right [DecidableEq B] (G : RiskSensitiveGame E A B)
    (μ : A → ℝ) (h : E → ℝ) (i : E) {b : B} (hb : b ∈ G.admB i) :
    shapleyStageOp G μ (diracDist b) h i =
      ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * μ a := by
  rw [shapleyStageOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b] <;> simp_all

lemma shapleyStageOp_diracDist_left [DecidableEq A] (G : RiskSensitiveGame E A B)
    (ν : B → ℝ) (h : E → ℝ) (i : E) {a : A} (ha : a ∈ G.admA i) :
    shapleyStageOp G (diracDist a) ν h i =
      ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ν b := by
  rw [shapleyStageOp_apply, Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun b _ ↦ by simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
  · intro hnot; exact (hnot ha).elim

private lemma shapleyStageKernel_nonneg (G : RiskSensitiveGame E A B) {h : E → ℝ}
    (hh : h ∈ nonnegFuncs E) {i : E} {a : A} {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    0 ≤ shapleyStageKernel G h i a b :=
  mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hh j) (G.transProb_nonneg i a ha b hb j))

private lemma shapleyStageKernel_mono (G : RiskSensitiveGame E A B) {h₁ h₂ : E → ℝ}
    (hle : ∀ j, h₁ j ≤ h₂ j) {i : E} {a : A} {b : B} (ha : a ∈ G.admA i) (hb : b ∈ G.admB i) :
    shapleyStageKernel G h₁ i a b ≤ shapleyStageKernel G h₂ i a b :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hle j) (G.transProb_nonneg i a ha b hb j))
    (Real.exp_pos _).le

private lemma shapleyStageOp_nonneg (G : RiskSensitiveGame E A B) (i : E) {μ : A → ℝ} {ν : B → ℝ}
    {h : E → ℝ} (hμ : IsProbDistOn (G.admA i) μ) (hν : IsProbDistOn (G.admB i) ν)
    (hh : h ∈ nonnegFuncs E) :
    0 ≤ shapleyStageOp G μ ν h i :=
  Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦
    mul_nonneg (mul_nonneg (shapleyStageKernel_nonneg G hh ha hb) (hμ.nonneg a)) (hν.nonneg b)

private lemma shapleyStageOp_mono (G : RiskSensitiveGame E A B) (i : E) {μ : A → ℝ} {ν : B → ℝ}
    {h₁ h₂ : E → ℝ} (hμ : IsProbDistOn (G.admA i) μ) (hν : IsProbDistOn (G.admB i) ν)
    (hle : ∀ j, h₁ j ≤ h₂ j) :
    shapleyStageOp G μ ν h₁ i ≤ shapleyStageOp G μ ν h₂ i :=
  Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (shapleyStageKernel_mono G hle ha hb) (hμ.nonneg a)) (hν.nonneg b)

private lemma shapleyStageOp_smul (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ)
    (r : ℝ) (h : E → ℝ) (i : E) :
    shapleyStageOp G μ ν (r • h) i = r * shapleyStageOp G μ ν h i := by
  simp only [shapleyStageOp_apply, shapleyStageKernel_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  calc ∑ j : E, Real.exp (G.theta * G.cost i a b) * (r * h j * G.transProb i a b j) * μ a * ν b
      = ∑ j : E,
          r * (Real.exp (G.theta * G.cost i a b) * (h j * G.transProb i a b j) * μ a * ν b) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = r * ∑ j : E, Real.exp (G.theta * G.cost i a b) * (h j * G.transProb i a b j) * μ a * ν b :=
        (Finset.mul_sum _ _ _).symm

private lemma shapleyStageOp_sub (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ)
    (u v : E → ℝ) (i : E) :
    shapleyStageOp G μ ν u i - shapleyStageOp G μ ν v i = shapleyStageOp G μ ν (u - v) i := by
  simp only [shapleyStageOp_apply, shapleyStageKernel_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← sub_mul, ← sub_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (fun s ↦ (Real.exp (G.theta * G.cost i a b) * s) * μ a * ν b)
    (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma abs_shapleyStageOp_le [Nonempty E] (G : RiskSensitiveGame E A B) (i : E)
    {μ : A → ℝ} {ν : B → ℝ} (hμ : IsProbDistOn (G.admA i) μ) (hν : IsProbDistOn (G.admB i) ν)
    (w : E → ℝ) :
    |shapleyStageOp G μ ν w i| ≤ Real.exp (G.theta * maxCost G) * ‖w‖ := by
  have hterm : ∀ a ∈ G.admA i, ∀ b ∈ G.admB i,
      |shapleyStageKernel G w i a b * μ a * ν b| ≤
        (Real.exp (G.theta * maxCost G) * ‖w‖) * (μ a * ν b) := by
    intro a ha b hb
    rw [shapleyStageKernel_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (hμ.nonneg a), abs_of_nonneg (hν.nonneg b)]
    have hexp : Real.exp (G.theta * G.cost i a b) ≤ Real.exp (G.theta * maxCost G) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cost_le_maxCost G ha hb) G.theta_pos.le)
    have hsum : |∑ j : E, w j * G.transProb i a b j| ≤ ‖w‖ := by
      calc |∑ j : E, w j * G.transProb i a b j|
          ≤ ∑ j : E, |w j| * G.transProb i a b j :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (G.transProb_nonneg i a ha b hb j)])
        _ ≤ ∑ j : E, ‖w‖ * G.transProb i a b j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (abs_apply_le_norm w j)
              (G.transProb_nonneg i a ha b hb j)
        _ = ‖w‖ := by rw [← Finset.mul_sum, G.transProb_sum_eq_one i a ha b hb, mul_one]
    calc Real.exp (G.theta * G.cost i a b) * |∑ j : E, w j * G.transProb i a b j| * μ a * ν b
        ≤ (Real.exp (G.theta * maxCost G) * ‖w‖) * μ a * ν b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hexp hsum (abs_nonneg _) (Real.exp_pos _).le) (hμ.nonneg a)) (hν.nonneg b)
      _ = (Real.exp (G.theta * maxCost G) * ‖w‖) * (μ a * ν b) := by ring
  calc |shapleyStageOp G μ ν w i|
      ≤ ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G w i a b * μ a * ν b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, (Real.exp (G.theta * maxCost G) * ‖w‖) * (μ a * ν b) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb
    _ = (Real.exp (G.theta * maxCost G) * ‖w‖) *
          (∑ a ∈ G.admA i, μ a) * (∑ b ∈ G.admB i, ν b) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = Real.exp (G.theta * maxCost G) * ‖w‖ := by
        rw [hμ.sum_mem_eq_one, hν.sum_mem_eq_one, mul_one, mul_one]

end ShapleyBellman

/-! ### Minimax selectors, Primal/Dual LP duality, and operator properties -/

section MinimaxLP

variable {E A B : Type*} [Fintype E]

/-- Stationary policy pair $(\varphi, \psi) \in \Pi_1^s \times \Pi_2^s$ is a mini-max selector
of $h$ if $\mathcal{L}h(i) = \sup_\nu \mathcal{L}^{\varphi(\cdot\mid i),\nu} h(i) =
\inf_\mu \mathcal{L}^{\mu,\psi(\cdot\mid i)} h(i) =
\mathcal{L}^{\varphi(\cdot\mid i),\psi(\cdot\mid i)} h(i)$ for every $i \in E$. -/
@[expose] def IsMinimaxSelector (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) : Prop :=
  ∀ i : E,
    shapleyOp G h i =
      sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) ∧
    shapleyOp G h i =
      sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) ∧
    shapleyOp G h i = shapleyStageOp G (φ.kernel i) (ψ.kernel i) h i

lemma isMinimaxSelector_def (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) :
    IsMinimaxSelector G h φ ψ = ∀ i : E,
      shapleyOp G h i =
        sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) ∧
      shapleyOp G h i =
        sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) ∧
      shapleyOp G h i = shapleyStageOp G (φ.kernel i) (ψ.kernel i) h i := rfl

@[simp, grind =] lemma isMinimaxSelector_iff {G : RiskSensitiveGame E A B} {h : E → ℝ}
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G} :
    IsMinimaxSelector G h φ ψ ↔ ∀ i : E,
      shapleyOp G h i =
        sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) ∧
      shapleyOp G h i =
        sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) ∧
      shapleyOp G h i = shapleyStageOp G (φ.kernel i) (ψ.kernel i) h i := Iff.rfl

/-- Feasibility for the Primal LP at $(h, i)$: $\mu \in \mathcal{P}(A(i))$ and
$w \ge \mathcal{L}^{\mu, \delta_b} h(i)$ for all $b \in B(i)$. -/
@[expose] def IsPrimalLPFeasible (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (w : ℝ) (μ : A → ℝ) : Prop :=
  μ ∈ probDistSet (G.admA i) ∧
    ∀ b ∈ G.admB i, ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * μ a ≤ w

lemma isPrimalLPFeasible_def (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (w : ℝ) (μ : A → ℝ) :
    IsPrimalLPFeasible G h i w μ = (μ ∈ probDistSet (G.admA i) ∧
      ∀ b ∈ G.admB i, ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * μ a ≤ w) := rfl

@[simp, grind =] lemma isPrimalLPFeasible_iff {G : RiskSensitiveGame E A B} {h : E → ℝ} {i : E}
    {w : ℝ} {μ : A → ℝ} :
    IsPrimalLPFeasible G h i w μ ↔ μ ∈ probDistSet (G.admA i) ∧
      ∀ b ∈ G.admB i, ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * μ a ≤ w := Iff.rfl

/-- Optimality of $(w, \mu)$ for the Primal LP $\min_{w,\mu} w$ at $(h, i)$. -/
@[expose] def IsPrimalLPOptimal (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (w : ℝ) (μ : A → ℝ) : Prop :=
  IsPrimalLPFeasible G h i w μ ∧ ∀ w' μ', IsPrimalLPFeasible G h i w' μ' → w ≤ w'

lemma isPrimalLPOptimal_def (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (w : ℝ) (μ : A → ℝ) :
    IsPrimalLPOptimal G h i w μ =
      (IsPrimalLPFeasible G h i w μ ∧ ∀ w' μ', IsPrimalLPFeasible G h i w' μ' → w ≤ w') := rfl

@[simp, grind =] lemma isPrimalLPOptimal_iff {G : RiskSensitiveGame E A B} {h : E → ℝ} {i : E}
    {w : ℝ} {μ : A → ℝ} :
    IsPrimalLPOptimal G h i w μ ↔
      IsPrimalLPFeasible G h i w μ ∧ ∀ w' μ', IsPrimalLPFeasible G h i w' μ' → w ≤ w' := Iff.rfl

/-- Feasibility for the Dual LP at $(h, i)$: $\nu \in \mathcal{P}(B(i))$ and
$v \le \mathcal{L}^{\delta_a, \nu} h(i)$ for all $a \in A(i)$. -/
@[expose] def IsDualLPFeasible (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (v : ℝ) (ν : B → ℝ) : Prop :=
  ν ∈ probDistSet (G.admB i) ∧
    ∀ a ∈ G.admA i, v ≤ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ν b

lemma isDualLPFeasible_def (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (v : ℝ) (ν : B → ℝ) :
    IsDualLPFeasible G h i v ν = (ν ∈ probDistSet (G.admB i) ∧
      ∀ a ∈ G.admA i, v ≤ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ν b) := rfl

@[simp, grind =] lemma isDualLPFeasible_iff {G : RiskSensitiveGame E A B} {h : E → ℝ} {i : E}
    {v : ℝ} {ν : B → ℝ} :
    IsDualLPFeasible G h i v ν ↔ ν ∈ probDistSet (G.admB i) ∧
      ∀ a ∈ G.admA i, v ≤ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ν b := Iff.rfl

/-- Optimality of $(v, \nu)$ for the Dual LP $\max_{v,\nu} v$ at $(h, i)$. -/
@[expose] def IsDualLPOptimal (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (v : ℝ) (ν : B → ℝ) : Prop :=
  IsDualLPFeasible G h i v ν ∧ ∀ v' ν', IsDualLPFeasible G h i v' ν' → v' ≤ v

lemma isDualLPOptimal_def (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E)
    (v : ℝ) (ν : B → ℝ) :
    IsDualLPOptimal G h i v ν =
      (IsDualLPFeasible G h i v ν ∧ ∀ v' ν', IsDualLPFeasible G h i v' ν' → v' ≤ v) := rfl

@[simp, grind =] lemma isDualLPOptimal_iff {G : RiskSensitiveGame E A B} {h : E → ℝ} {i : E}
    {v : ℝ} {ν : B → ℝ} :
    IsDualLPOptimal G h i v ν ↔
      IsDualLPFeasible G h i v ν ∧ ∀ v' ν', IsDualLPFeasible G h i v' ν' → v' ≤ v := Iff.rfl

private noncomputable def embedAct {α : Type*} (s : Finset α)
    (p : Convexity.StdSimplex ℝ {x : α // x ∈ s}) : α → ℝ := by
  classical
  exact fun x ↦ if hx : x ∈ s then p.weights ⟨x, hx⟩ else 0

private lemma embedAct_apply_of_mem {α : Type*} (s : Finset α)
    (p : Convexity.StdSimplex ℝ {x : α // x ∈ s}) (x : {x : α // x ∈ s}) :
    embedAct s p x.1 = p.weights x := by
  classical
  simp only [embedAct]
  split_ifs with hx
  · rfl
  · exact (hx x.2).elim

private lemma embedAct_mem_probDistSet {α : Type*} (s : Finset α)
    (p : Convexity.StdSimplex ℝ {x : α // x ∈ s}) :
    embedAct s p ∈ probDistSet s := by
  classical
  refine ⟨fun x ↦ ?_, fun x hx ↦ dite_eq_right_iff.mpr fun h ↦ (hx h).elim, ?_⟩
  · simp only [embedAct]; split_ifs; exacts [p.weights_nonneg _, le_rfl]
  · rw [← Finset.sum_attach s (fun x ↦ embedAct s p x)]
    simpa [embedAct_apply_of_mem] using p.total_of_fintype

private noncomputable def projAct {α : Type*} (s : Finset α) {μ : α → ℝ}
    (hμ : μ ∈ probDistSet s) : Convexity.StdSimplex ℝ {x : α // x ∈ s} where
  weights := Finsupp.equivFunOnFinite.symm (fun x : {x : α // x ∈ s} ↦ μ x.1)
  nonneg x := hμ.nonneg x.1
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ x : {x : α // x ∈ s}, μ x.1 = 1
    rw [Finset.sum_coe_sort s μ]
    exact hμ.sum_mem_eq_one

private lemma projAct_weights_apply {α : Type*} (s : Finset α) {μ : α → ℝ}
    (hμ : μ ∈ probDistSet s) (x : {x : α // x ∈ s}) :
    (projAct s hμ).weights x = μ x.1 := rfl

private lemma embedAct_projAct {α : Type*} (s : Finset α) {μ : α → ℝ}
    (hμ : μ ∈ probDistSet s) : embedAct s (projAct s hμ) = μ := by
  classical
  funext x
  simp only [embedAct, projAct_weights_apply]
  split_ifs with hx
  · rfl
  · exact (hμ.eq_zero_of_notMem hx).symm

private lemma shapleyStageOp_embedAct_eq_matrixBilinearPayoff (G : RiskSensitiveGame E A B)
    (h : E → ℝ) (i : E)
    (p : Convexity.StdSimplex ℝ {a : A // a ∈ G.admA i})
    (q : Convexity.StdSimplex ℝ {b : B // b ∈ G.admB i}) :
    shapleyStageOp G (embedAct (G.admA i) p) (embedAct (G.admB i) q) h i =
      GameTheory.matrixBilinearPayoff
        (fun (a : {a : A // a ∈ G.admA i}) (b : {b : B // b ∈ G.admB i}) ↦
          shapleyStageKernel G h i a.1 b.1) p q := by
  rw [shapleyStageOp_apply, GameTheory.matrixBilinearPayoff_apply, ← Finset.sum_attach (G.admA i)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_attach (G.admB i)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [embedAct_apply_of_mem, embedAct_apply_of_mem]; ring

private lemma exists_local_saddle_lp (G : RiskSensitiveGame E A B) (h : E → ℝ) (i : E) :
    ∃ μ ∈ probDistSet (G.admA i), ∃ ν ∈ probDistSet (G.admB i),
      shapleyOp G h i =
        sSup ((fun ν' ↦ shapleyStageOp G μ ν' h i) '' probDistSet (G.admB i)) ∧
      shapleyOp G h i =
        sInf ((fun μ' ↦ shapleyStageOp G μ' ν h i) '' probDistSet (G.admA i)) ∧
      shapleyOp G h i = shapleyStageOp G μ ν h i ∧
      IsPrimalLPOptimal G h i (shapleyOp G h i) μ ∧
      IsDualLPOptimal G h i (shapleyOp G h i) ν := by
  let M := {a : A // a ∈ G.admA i}
  let N := {b : B // b ∈ G.admB i}
  have _ : Nonempty M := ⟨⟨(G.admA_nonempty i).choose, (G.admA_nonempty i).choose_spec⟩⟩
  have _ : Nonempty N := ⟨⟨(G.admB_nonempty i).choose, (G.admB_nonempty i).choose_spec⟩⟩
  let K : M → N → ℝ := fun a b ↦ shapleyStageKernel G h i a.1 b.1
  obtain ⟨p, q, hsaddle, _, hminimax⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff K
  let μ := embedAct (G.admA i) p
  let ν := embedAct (G.admB i) q
  have hμ_mem : μ ∈ probDistSet (G.admA i) := embedAct_mem_probDistSet (G.admA i) p
  have hν_mem : ν ∈ probDistSet (G.admB i) := embedAct_mem_probDistSet (G.admB i) q
  have himg_row : ∀ p' : Convexity.StdSimplex ℝ M,
      (fun ν' ↦ shapleyStageOp G (embedAct (G.admA i) p') ν' h i) '' probDistSet (G.admB i) =
        (fun q' ↦ GameTheory.matrixBilinearPayoff K p' q') '' Set.univ := by
    intro p'; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨ν', hν', hy⟩ ↦ ⟨projAct (G.admB i) hν',
        by rw [← shapleyStageOp_embedAct_eq_matrixBilinearPayoff, embedAct_projAct, hy]⟩,
      fun ⟨q', hy⟩ ↦ ⟨embedAct (G.admB i) q', embedAct_mem_probDistSet (G.admB i) q',
        hy ▸ shapleyStageOp_embedAct_eq_matrixBilinearPayoff G h i p' q'⟩⟩
  have himg_col : ∀ q' : Convexity.StdSimplex ℝ N,
      (fun μ' ↦ shapleyStageOp G μ' (embedAct (G.admB i) q') h i) '' probDistSet (G.admA i) =
        (fun p' ↦ GameTheory.matrixBilinearPayoff K p' q') '' Set.univ := by
    intro q'; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨μ', hμ', hy⟩ ↦ ⟨projAct (G.admA i) hμ',
        by rw [← shapleyStageOp_embedAct_eq_matrixBilinearPayoff, embedAct_projAct, hy]⟩,
      fun ⟨p', hy⟩ ↦ ⟨embedAct (G.admA i) p', embedAct_mem_probDistSet (G.admA i) p',
        hy ▸ shapleyStageOp_embedAct_eq_matrixBilinearPayoff G h i p' q'⟩⟩
  have himg_outer :
      (fun μ' : A → ℝ ↦
        sSup ((fun ν' : B → ℝ ↦ shapleyStageOp G μ' ν' h i) '' probDistSet (G.admB i))) ''
          probDistSet (G.admA i) =
      (fun p' : Convexity.StdSimplex ℝ M ↦
        sSup ((fun q' : Convexity.StdSimplex ℝ N ↦ GameTheory.matrixBilinearPayoff K p' q') ''
          Set.univ)) '' Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨μ', hμ', hy⟩ ↦ ⟨projAct (G.admA i) hμ', by rw [← himg_row, embedAct_projAct, hy]⟩,
      fun ⟨p', hy⟩ ↦ ⟨embedAct (G.admA i) p', embedAct_mem_probDistSet (G.admA i) p',
        by rw [himg_row, hy]⟩⟩
  have hop_eq : shapleyOp G h i = GameTheory.matrixBilinearPayoff K p q := by
    rw [shapleyOp_apply, himg_outer, ← GameTheory.minimaxValue_def, ← hminimax]
  have hsup_eq :
      sSup ((fun ν' ↦ shapleyStageOp G μ ν' h i) '' probDistSet (G.admB i)) = shapleyOp G h i := by
    rw [himg_row, GameTheory.sSup_matrixBilinearPayoff_eq_sup', hop_eq]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · rw [← GameTheory.matrixBilinearPayoff_single_right]
      exact hsaddle p (Set.mem_univ p) (Convexity.StdSimplex.single b) (Set.mem_univ _)
    · obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : N ↦ ∑ i_1 : M, p.weights i_1 * K i_1 j)
      have hmax : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * K i j) =
          ∑ i, p.weights i * K i b₀ := hb₀
      rw [hmax]
      calc GameTheory.matrixBilinearPayoff K p q
          = ∑ j : N, (∑ i_1 : M, p.weights i_1 * K i_1 j) * q.weights j := by
            rw [GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
        _ ≤ ∑ j : N, (∑ i_1 : M, p.weights i_1 * K i_1 b₀) * q.weights j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (hb₀ ▸ Finset.le_sup' (fun j_1 : N ↦ ∑ i_1 : M, p.weights i_1 * K i_1 j_1)
                (Finset.mem_univ j)) (q.weights_nonneg j)
        _ = ∑ i_1 : M, p.weights i_1 * K i_1 b₀ := by
            rw [← Finset.mul_sum, q.total_of_fintype, mul_one]
  have hinf_eq :
      sInf ((fun μ' ↦ shapleyStageOp G μ' ν h i) '' probDistSet (G.admA i)) = shapleyOp G h i := by
    rw [himg_col, GameTheory.sInf_matrixBilinearPayoff_eq_inf', hop_eq]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun a _ ↦ ?_)
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i_1 : M ↦ ∑ j : N, K i_1 j * q.weights j)
      have hmin : Finset.univ.inf' Finset.univ_nonempty (fun i_1 ↦ ∑ j, K i_1 j * q.weights j) =
          ∑ j, K a₀ j * q.weights j := ha₀
      rw [hmin]
      calc ∑ j : N, K a₀ j * q.weights j
          = ∑ i_1 : M, p.weights i_1 * (∑ j : N, K a₀ j * q.weights j) := by
            rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
        _ ≤ ∑ i_1 : M, p.weights i_1 * (∑ j : N, K i_1 j * q.weights j) :=
            Finset.sum_le_sum fun i_1 _ ↦ mul_le_mul_of_nonneg_left
              (ha₀ ▸ Finset.inf'_le (fun i_2 : M ↦ ∑ j : N, K i_2 j * q.weights j)
                (Finset.mem_univ i_1)) (p.weights_nonneg i_1)
        _ = GameTheory.matrixBilinearPayoff K p q := by
            rw [GameTheory.matrixBilinearPayoff_apply]
            exact Finset.sum_congr rfl fun i_1 _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [← GameTheory.matrixBilinearPayoff_single_left]
      exact hsaddle (Convexity.StdSimplex.single a) (Set.mem_univ _) q (Set.mem_univ q)
  have hprimal : IsPrimalLPOptimal G h i (shapleyOp G h i) μ := by
    refine ⟨⟨hμ_mem, fun b hb ↦ ?_⟩, fun w' μ' ⟨hμ', hw'⟩ ↦ ?_⟩
    · have hrow_b : ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * μ a =
          GameTheory.matrixBilinearPayoff K p (Convexity.StdSimplex.single ⟨b, hb⟩) := by
        rw [GameTheory.matrixBilinearPayoff_single_right, ← Finset.sum_attach (G.admA i)]
        exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [μ, K]; rw [embedAct_apply_of_mem]; ring
      rw [hrow_b, hop_eq]
      exact hsaddle p (Set.mem_univ p) (Convexity.StdSimplex.single ⟨b, hb⟩) (Set.mem_univ _)
    · rw [hop_eq]
      refine (hsaddle (projAct (G.admA i) hμ') (Set.mem_univ _) q (Set.mem_univ q)).trans ?_
      rw [GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
      calc ∑ b : N, ∑ a : M, (projAct (G.admA i) hμ').weights a * K a b * q.weights b
          = ∑ b : N, (∑ a : M, shapleyStageKernel G h i a.1 b.1 * μ' a.1) * q.weights b := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [projAct_weights_apply]; dsimp only [K]; ring
        _ ≤ ∑ b : N, w' * q.weights b := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (q.weights_nonneg b)
            exact (Finset.sum_attach (G.admA i)
              (fun a ↦ shapleyStageKernel G h i a b.1 * μ' a)).trans_le (hw' b.1 b.2)
        _ = w' := by rw [← Finset.mul_sum, q.total_of_fintype, mul_one]
  have hdual : IsDualLPOptimal G h i (shapleyOp G h i) ν := by
    refine ⟨⟨hν_mem, fun a ha ↦ ?_⟩, fun v' ν' ⟨hν', hv'⟩ ↦ ?_⟩
    · have hcol_a : ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ν b =
          GameTheory.matrixBilinearPayoff K (Convexity.StdSimplex.single ⟨a, ha⟩) q := by
        rw [GameTheory.matrixBilinearPayoff_single_left, ← Finset.sum_attach (G.admB i)]
        exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [ν, K]; rw [embedAct_apply_of_mem]
      rw [hcol_a, hop_eq]
      exact hsaddle (Convexity.StdSimplex.single ⟨a, ha⟩) (Set.mem_univ _) q (Set.mem_univ q)
    · rw [hop_eq]
      refine le_trans ?_ (hsaddle p (Set.mem_univ p) (projAct (G.admB i) hν') (Set.mem_univ _))
      rw [GameTheory.matrixBilinearPayoff_apply]
      calc v' = ∑ a : M, p.weights a * v' := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
        _ ≤ ∑ a : M, p.weights a * (∑ b : N, shapleyStageKernel G h i a.1 b.1 * ν' b.1) := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (p.weights_nonneg a)
            exact (hv' a.1 a.2).trans_eq (Finset.sum_attach (G.admB i)
              (fun b ↦ shapleyStageKernel G h i a.1 b * ν' b)).symm
        _ = ∑ a : M, ∑ b : N, p.weights a * K a b * (projAct (G.admB i) hν').weights b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [projAct_weights_apply]; dsimp only [K]; ring
  exact ⟨μ, hμ_mem, ν, hν_mem, hsup_eq.symm, hinf_eq.symm,
    hop_eq.trans (shapleyStageOp_embedAct_eq_matrixBilinearPayoff G h i p q).symm, hprimal, hdual⟩

/-- **Existence of minimax selectors and LP optimal solutions** (Lemma 3.1): for every
$h : E \to \mathbb{R}$, there exists a stationary policy pair $(\varphi, \psi)$ that is a
mini-max selector of $h$ and solves the Primal and Dual LPs at every state $i \in E$. -/
theorem exists_isMinimaxSelector_and_lpOptimal (G : RiskSensitiveGame E A B) (h : E → ℝ) :
    ∃ (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G),
      IsMinimaxSelector G h φ ψ ∧
      (∀ i : E, IsPrimalLPOptimal G h i (shapleyOp G h i) (φ.kernel i)) ∧
      (∀ i : E, IsDualLPOptimal G h i (shapleyOp G h i) (ψ.kernel i)) := by
  choose μ hμ ν hν hsup hinf hstage hprimal hdual using exists_local_saddle_lp G h
  exact ⟨⟨μ, hμ⟩, ⟨ν, hν⟩, fun i ↦ ⟨hsup i, hinf i, hstage i⟩, hprimal, hdual⟩

theorem exists_isMinimaxSelector (G : RiskSensitiveGame E A B) (h : E → ℝ) :
    ∃ (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G), IsMinimaxSelector G h φ ψ := by
  obtain ⟨φ, ψ, hsel, _, _⟩ := exists_isMinimaxSelector_and_lpOptimal G h
  exact ⟨φ, ψ, hsel⟩

private lemma abs_shapleyStageKernel_mul_le (G : RiskSensitiveGame E A B) (i : E)
    {μ : A → ℝ} {ν : B → ℝ} (hμ : IsProbDistOn (G.admA i) μ) (hν : IsProbDistOn (G.admB i) ν)
    (h : E → ℝ) (a : A) (b : B) :
    |shapleyStageKernel G h i a b * μ a * ν b| ≤ |shapleyStageKernel G h i a b| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg a), abs_of_nonneg (hν.nonneg b)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hμ.nonneg a)) (hν.le_one b)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hμ.le_one a))

private lemma bddAbove_shapleyStageOp_right (G : RiskSensitiveGame E A B) (i : E)
    {μ : A → ℝ} (hμ : IsProbDistOn (G.admA i) μ) (h : E → ℝ) :
    BddAbove ((fun ν : B → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admB i)) := by
  refine ⟨∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G h i a b|, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    (le_abs_self _).trans (abs_shapleyStageKernel_mul_le G i hμ hν h a b)

private lemma bddBelow_shapleyStageOp_left (G : RiskSensitiveGame E A B) (i : E)
    {ν : B → ℝ} (hν : IsProbDistOn (G.admB i) ν) (h : E → ℝ) :
    BddBelow ((fun μ : A → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admA i)) := by
  refine ⟨-(∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G h i a b|), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [neg_le]
  exact (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
      abs_shapleyStageKernel_mul_le G i hμ hν h a b)))

lemma IsMinimaxSelector.le_shapleyStageOp_right {G : RiskSensitiveGame E A B} {h : E → ℝ}
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G} (hsel : IsMinimaxSelector G h φ ψ)
    (i : E) {μ : A → ℝ} (hμ : μ ∈ probDistSet (G.admA i)) :
    shapleyOp G h i ≤ shapleyStageOp G μ (ψ.kernel i) h i := by
  rw [(hsel i).2.1]
  exact csInf_le (bddBelow_shapleyStageOp_left G i (ψ.isProbDistOn i) h) ⟨μ, hμ, rfl⟩

lemma IsMinimaxSelector.shapleyStageOp_le_left {G : RiskSensitiveGame E A B} {h : E → ℝ}
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G} (hsel : IsMinimaxSelector G h φ ψ)
    (i : E) {ν : B → ℝ} (hν : ν ∈ probDistSet (G.admB i)) :
    shapleyStageOp G (φ.kernel i) ν h i ≤ shapleyOp G h i := by
  rw [(hsel i).1]
  exact le_csSup (bddAbove_shapleyStageOp_right G i (φ.isProbDistOn i) h) ⟨ν, hν, rfl⟩

lemma IsMinimaxSelector.shapleyStageOp_eq {G : RiskSensitiveGame E A B} {h : E → ℝ}
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G} (hsel : IsMinimaxSelector G h φ ψ)
    (i : E) :
    shapleyStageOp G (φ.kernel i) (ψ.kernel i) h i = shapleyOp G h i :=
  (hsel i).2.2.symm

/-- Monotonicity of the Shapley Bellman operator. -/
theorem shapleyOp_mono (G : RiskSensitiveGame E A B) {h₁ h₂ : E → ℝ}
    (hle : ∀ i, h₁ i ≤ h₂ i) (i : E) :
    shapleyOp G h₁ i ≤ shapleyOp G h₂ i := by
  obtain ⟨_, ψ₁, hsel₁⟩ := exists_isMinimaxSelector G h₁
  obtain ⟨φ₂, _, hsel₂⟩ := exists_isMinimaxSelector G h₂
  exact (hsel₁.le_shapleyStageOp_right i (φ₂.isProbDistOn i)).trans
    ((shapleyStageOp_mono G i (φ₂.isProbDistOn i) (ψ₁.isProbDistOn i) hle).trans
      (hsel₂.shapleyStageOp_le_left i (ψ₁.isProbDistOn i)))

theorem shapleyOpIter_mono (G : RiskSensitiveGame E A B) (n : ℕ) {h₁ h₂ : E → ℝ}
    (hle : ∀ i, h₁ i ≤ h₂ i) (i : E) :
    shapleyOpIter G n h₁ i ≤ shapleyOpIter G n h₂ i := by
  induction n generalizing i with
  | zero => exact hle i
  | succ n ih => exact shapleyOp_mono G ih i

/-- Positive homogeneity of the Shapley Bellman operator. -/
theorem shapleyOp_smul (G : RiskSensitiveGame E A B) {r : ℝ} (hr : 0 ≤ r) (h : E → ℝ) :
    shapleyOp G (r • h) = r • shapleyOp G h := by
  funext i
  obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G h
  have hlower : ∀ μ ∈ probDistSet (G.admA i),
      r * shapleyOp G h i ≤
        sSup ((fun ν ↦ shapleyStageOp G μ ν (r • h) i) '' probDistSet (G.admB i)) := fun μ hμ ↦
    ((mul_le_mul_of_nonneg_left (hsel.le_shapleyStageOp_right i hμ) hr).trans_eq
      (shapleyStageOp_smul G μ (ψ.kernel i) r h i).symm).trans
        (le_csSup (bddAbove_shapleyStageOp_right G i hμ (r • h))
          ⟨ψ.kernel i, ψ.isProbDistOn i, rfl⟩)
  refine le_antisymm ?_ ?_
  · calc shapleyOp G (r • h) i
        ≤ sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν (r • h) i) '' probDistSet (G.admB i)) :=
          csInf_le ⟨r * shapleyOp G h i, by rintro _ ⟨μ, hμ, rfl⟩; exact hlower μ hμ⟩
            ⟨φ.kernel i, φ.isProbDistOn i, rfl⟩
      _ ≤ r * shapleyOp G h i := by
          obtain ⟨b₀, hb₀⟩ := G.admB_nonempty i
          classical
          refine csSup_le ⟨_, diracDist b₀, isProbDistOn_diracDist hb₀, rfl⟩ ?_
          rintro _ ⟨ν, hν, rfl⟩; dsimp only; rw [shapleyStageOp_smul]
          exact mul_le_mul_of_nonneg_left (hsel.shapleyStageOp_le_left i hν) hr
  · obtain ⟨a₀, ha₀⟩ := G.admA_nonempty i
    classical
    refine le_csInf ⟨_, diracDist a₀, isProbDistOn_diracDist ha₀, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩; exact hlower μ hμ

theorem shapleyOpIter_smul (G : RiskSensitiveGame E A B) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : E → ℝ) :
    shapleyOpIter G n (r • h) = r • shapleyOpIter G n h := by
  induction n with
  | zero => simp
  | succ n ih => rw [shapleyOpIter_succ, ih, shapleyOp_smul G hr, shapleyOpIter_succ]

theorem IsShapleySolution.smul {G : RiskSensitiveGame E A B} {lam : ℝ} {h : E → ℝ}
    (hsol : IsShapleySolution G lam h) {r : ℝ} (hr : 0 ≤ r) :
    IsShapleySolution G lam (r • h) := fun i ↦ by
  rw [shapleyOp_smul G hr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hsol i]; ring

theorem shapleyOp_mem_nonnegFuncs (G : RiskSensitiveGame E A B) {h : E → ℝ}
    (hh : h ∈ nonnegFuncs E) :
    shapleyOp G h ∈ nonnegFuncs E := fun i ↦ by
  obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G h
  rw [← hsel.shapleyStageOp_eq i]
  exact shapleyStageOp_nonneg G i (φ.isProbDistOn i) (ψ.isProbDistOn i) hh

theorem shapleyOpIter_mem_nonnegFuncs (G : RiskSensitiveGame E A B) (n : ℕ) {h : E → ℝ}
    (hh : h ∈ nonnegFuncs E) :
    shapleyOpIter G n h ∈ nonnegFuncs E := by
  induction n with
  | zero => exact hh
  | succ n ih => exact shapleyOp_mem_nonnegFuncs G ih

/-- Under nonnegative stage costs, $\mathbf{1} \le \mathcal{L} \mathbf{1}$. -/
theorem oneVec_le_shapleyOp_oneVec {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) (i : E) :
    1 ≤ shapleyOp G (oneVec E) i := by
  obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G (oneVec E)
  rw [← hsel.shapleyStageOp_eq i, shapleyStageOp_apply]
  calc (1 : ℝ) = (∑ a ∈ G.admA i, φ.kernel i a) * (∑ b ∈ G.admB i, ψ.kernel i b) := by
        rw [(φ.isProbDistOn i).sum_mem_eq_one, (ψ.isProbDistOn i).sum_mem_eq_one, mul_one]
    _ = ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, 1 * φ.kernel i a * ψ.kernel i b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, one_mul]
    _ ≤ ∑ a ∈ G.admA i, ∑ b ∈ G.admB i,
          shapleyStageKernel G (oneVec E) i a b * φ.kernel i a * ψ.kernel i b := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
        rw [shapleyStageKernel_apply]
        have hsum : ∑ j : E, oneVec E j * G.transProb i a b j = 1 := by
          simp [G.transProb_sum_eq_one i a ha b hb]
        rw [hsum, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.one_le_exp (mul_nonneg G.theta_pos.le (hc i a ha b hb)))
          ((φ.isProbDistOn i).nonneg a)) ((ψ.isProbDistOn i).nonneg b)

/-- Monotonicity of iterates at $\mathbf{1}$: $\mathcal{L}^{n+1}\mathbf{1} \ge
\mathcal{L}^n\mathbf{1} \ge \mathbf{1}$. -/
theorem shapleyOpIter_oneVec_mono {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G)
    (n : ℕ) (i : E) :
    shapleyOpIter G n (oneVec E) i ≤ shapleyOpIter G (n + 1) (oneVec E) i := by
  rw [shapleyOpIter_succ']
  exact shapleyOpIter_mono G n (oneVec_le_shapleyOp_oneVec hc) i

theorem oneVec_le_shapleyOpIter_oneVec {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G)
    (n : ℕ) (i : E) :
    1 ≤ shapleyOpIter G n (oneVec E) i := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (shapleyOpIter_oneVec_mono hc n i)

/-- Global Lipschitz bound $\|\mathcal{L}u - \mathcal{L}v\| \le e^{\theta \|c\|} \|u - v\|$. -/
theorem norm_shapleyOp_sub_le [Nonempty E] (G : RiskSensitiveGame E A B) (u v : E → ℝ) :
    ‖shapleyOp G u - shapleyOp G v‖ ≤ Real.exp (G.theta * maxCost G) * ‖u - v‖ := by
  obtain ⟨φ_u, ψ_u, hsel_u⟩ := exists_isMinimaxSelector G u
  obtain ⟨φ_v, ψ_v, hsel_v⟩ := exists_isMinimaxSelector G v
  have hstep : ∀ {w₁ w₂ : E → ℝ} {φ₂ : StationaryPolicy1 G} {ψ₁ : StationaryPolicy2 G},
      IsMinimaxSelector G w₁ φ₂ ψ₁ → ∀ φ' ψ', IsMinimaxSelector G w₂ φ' ψ' → ∀ i,
        shapleyOp G w₁ i - shapleyOp G w₂ i ≤ Real.exp (G.theta * maxCost G) * ‖w₁ - w₂‖ := by
    intro w₁ w₂ φ₂ ψ₁ hsel₁ φ' ψ' hsel₂ i
    exact (sub_le_sub (hsel₁.le_shapleyStageOp_right i (φ'.isProbDistOn i))
      (hsel₂.shapleyStageOp_le_left i (ψ₁.isProbDistOn i))).trans
      ((shapleyStageOp_sub G (φ'.kernel i) (ψ₁.kernel i) w₁ w₂ i).le.trans
        ((le_abs_self _).trans
          (abs_shapleyStageOp_le G i (φ'.isProbDistOn i) (ψ₁.isProbDistOn i) (w₁ - w₂))))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := hstep hsel_u φ_v ψ_v hsel_v i
  have h2 := hstep hsel_v φ_u ψ_u hsel_u i
  rw [norm_sub_rev] at h2
  exact ⟨by linarith, h1⟩

end MinimaxLP

/-! ### Perron spectral radius and Proposition 3.1(a) -/

section PerronRoot

variable {E A B : Type*} [Fintype E]

/-- Submultiplicativity of $n \mapsto \|\mathcal{L}^n \mathbf{1}\|$. -/
theorem submultiplicative_norm_shapleyOpIter_oneVec (G : RiskSensitiveGame E A B) :
    Submultiplicative (fun n : ℕ ↦ ‖shapleyOpIter G n (oneVec E)‖) := by
  intro m n
  have hn_nonneg := shapleyOpIter_mem_nonnegFuncs G n (oneVec_mem_nonnegFuncs E)
  have hmn_nonneg := shapleyOpIter_mem_nonnegFuncs G (m + n) (oneVec_mem_nonnegFuncs E)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hmn_nonneg i), shapleyOpIter_add]
  calc shapleyOpIter G m (shapleyOpIter G n (oneVec E)) i
      ≤ shapleyOpIter G m (‖shapleyOpIter G n (oneVec E)‖ • oneVec E) i :=
        shapleyOpIter_mono G m (le_norm_mul_oneVec hn_nonneg) i
    _ = ‖shapleyOpIter G n (oneVec E)‖ * shapleyOpIter G m (oneVec E) i := by
        rw [shapleyOpIter_smul G m (norm_nonneg _), Pi.smul_apply, smul_eq_mul]
    _ ≤ ‖shapleyOpIter G m (oneVec E)‖ * ‖shapleyOpIter G n (oneVec E)‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (apply_le_norm _ i) (norm_nonneg _)

/-- Perron spectral root $\lambda_* = \lim_{n \to \infty} \|\mathcal{L}^n \mathbf{1}\|^{1/n}$. -/
@[expose] noncomputable def perronRoot (G : RiskSensitiveGame E A B) : ℝ :=
  (submultiplicative_norm_shapleyOpIter_oneVec G).lim

lemma perronRoot_def (G : RiskSensitiveGame E A B) :
    perronRoot G = (submultiplicative_norm_shapleyOpIter_oneVec G).lim := rfl

/-- Convergence $\lim_{n \to \infty} \|\mathcal{L}^n \mathbf{1}\|^{1/n} = \lambda_*$
(Proposition 3.1(a)). -/
theorem tendsto_norm_shapleyOpIter_oneVec_rpow (G : RiskSensitiveGame E A B) :
    Tendsto (fun n : ℕ ↦ ‖shapleyOpIter G n (oneVec E)‖ ^ ((1 : ℝ) / n))
      atTop (𝓝 (perronRoot G)) := by
  rw [perronRoot_def]
  simpa only [one_div] using
    (submultiplicative_norm_shapleyOpIter_oneVec G).tendsto_lim (fun _ ↦ norm_nonneg _)

/-- Under nonnegative stage costs, $1 \le \lambda_*$. -/
theorem one_le_perronRoot [Nonempty E] {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) :
    1 ≤ perronRoot G := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  refine ge_of_tendsto' (tendsto_norm_shapleyOpIter_oneVec_rpow G) fun n ↦ ?_
  exact Real.one_le_rpow ((oneVec_le_shapleyOpIter_oneVec hc n i₀).trans (apply_le_norm _ i₀))
    (by positivity)

theorem perronRoot_le_exp_maxCost [Nonempty E] (G : RiskSensitiveGame E A B) :
    perronRoot G ≤ Real.exp (G.theta * maxCost G) := by
  rw [perronRoot_def]
  have hlim1 := (submultiplicative_norm_shapleyOpIter_oneVec G).lim_le_rpow
    (fun _ ↦ norm_nonneg _) one_ne_zero
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at hlim1
  change (submultiplicative_norm_shapleyOpIter_oneVec G).lim ≤ ‖shapleyOp G (oneVec E)‖ at hlim1
  refine hlim1.trans ?_
  rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (shapleyOp_mem_nonnegFuncs G (oneVec_mem_nonnegFuncs E) i)]
  obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G (oneVec E)
  rw [← hsel.shapleyStageOp_eq i]
  exact (le_abs_self _).trans ((abs_shapleyStageOp_le G i (φ.isProbDistOn i)
    (ψ.isProbDistOn i) (oneVec E)).trans_eq (by rw [norm_oneVec, mul_one]))

/-- Operator-norm growth characterization:
$\lambda_* = \lim_{n \to \infty} (\sup_{h \in \mathcal{M}_+, \|h\| \le 1}
\|\mathcal{L}^n h\|)^{1/n}$. -/
theorem perronRoot_eq_opNormSup_lim [Nonempty E] (G : RiskSensitiveGame E A B) :
    Tendsto
      (fun n : ℕ ↦
        (sSup ((fun h : E → ℝ ↦ ‖shapleyOpIter G n h‖) ''
          {h ∈ nonnegFuncs E | ‖h‖ ≤ 1})) ^ ((1 : ℝ) / n))
      atTop (𝓝 (perronRoot G)) := by
  have heq : ∀ n : ℕ,
      sSup ((fun h : E → ℝ ↦ ‖shapleyOpIter G n h‖) '' {h ∈ nonnegFuncs E | ‖h‖ ≤ 1}) =
        ‖shapleyOpIter G n (oneVec E)‖ := by
    intro n
    have hone_mem : oneVec E ∈ {h ∈ nonnegFuncs E | ‖h‖ ≤ 1} :=
      ⟨oneVec_mem_nonnegFuncs E, (norm_oneVec E).le⟩
    have hupper : ∀ h ∈ {h ∈ nonnegFuncs E | ‖h‖ ≤ 1},
        ‖shapleyOpIter G n h‖ ≤ ‖shapleyOpIter G n (oneVec E)‖ := by
      rintro h ⟨hh_nonneg, hh_norm⟩
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (shapleyOpIter_mem_nonnegFuncs G n hh_nonneg i)]
      exact (shapleyOpIter_mono G n (fun j ↦ (apply_le_norm h j).trans hh_norm) i).trans
        (apply_le_norm _ i)
    exact le_antisymm
      (csSup_le ⟨_, ⟨oneVec E, hone_mem, rfl⟩⟩ (by rintro _ ⟨h, hh, rfl⟩; exact hupper h hh))
      (le_csSup ⟨_, by rintro _ ⟨h, hh, rfl⟩; exact hupper h hh⟩ ⟨oneVec E, hone_mem, rfl⟩)
  simp_rw [heq]
  exact tendsto_norm_shapleyOpIter_oneVec_rpow G

end PerronRoot

/-! ### Nonlinear Krein-Rutman eigenpair (Proposition 3.1(b)) -/

section KreinRutman

variable {E A B : Type*} [Fintype E]

private noncomputable def perturbedNormOp (G : RiskSensitiveGame E A B) (m : ℕ)
    (h : E → ℝ) (i : E) : ℝ :=
  let eps : ℝ := 1 / ((m : ℝ) + 1)
  (shapleyOp G h i + eps) / ∑ j : E, (shapleyOp G h j + eps)

private lemma continuous_shapleyOp [Nonempty E] (G : RiskSensitiveGame E A B) :
    Continuous (shapleyOp G) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (G.theta * maxCost G), (Real.exp_pos _).le⟩)
    fun u v ↦ by rw [dist_eq_norm, dist_eq_norm]; exact norm_shapleyOp_sub_le G u v).continuous

/-- **Existence of a nonnegative Shapley eigenpair** (nonlinear Krein-Rutman step in
Proposition 3.1(b)): under nonnegative stage costs on a nonempty finite state space, there exist
$\lambda \ge 1$ and $h^* \in \mathcal{M}_+ \setminus \{0\}$ such that
$\lambda h^* = \mathcal{L} h^*$. -/
theorem exists_nonneg_shapley_eigenpair [Nonempty E] {G : RiskSensitiveGame E A B}
    (hc : IsNonnegCost G) :
    ∃ lam : ℝ, 1 ≤ lam ∧ ∃ h_star ∈ nonnegFuncs E,
      h_star ≠ 0 ∧ IsShapleySolution G lam h_star := by
  let Δ : Set (E → ℝ) := {h : E → ℝ | (∀ i, 0 ≤ h i) ∧ ∑ i : E, h i = 1}
  have hΔ_ne : Δ.Nonempty := by
    have hcard : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨fun _ ↦ 1 / (Fintype.card E : ℝ), fun _ ↦ by positivity, by simp⟩
  have hΔ_conv : Convex ℝ Δ := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx1, hy1, mul_one, hab]
  have hΔ_comp : IsCompact Δ := by
    have hclosed : IsClosed Δ := by
      have heq : Δ = (⋂ i : E, {h : E → ℝ | 0 ≤ h i}) ∩ {h : E → ℝ | ∑ i : E, h i = 1} := by
        ext h; simp [Δ]
      rw [heq]
      have hsum_cont : Continuous (fun h : E → ℝ ↦ ∑ i : E, h i) := by fun_prop
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq hsum_cont continuous_const)
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : E ↦ Set.Icc (0 : ℝ) 1) := by
      rintro h ⟨hh0, hh1⟩ i _
      exact ⟨hh0 i, hh1 ▸ Finset.single_le_sum (fun j _ ↦ hh0 j) (Finset.mem_univ i)⟩
    exact (isCompact_univ_pi fun _ : E ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hden_pos : ∀ m : ℕ, ∀ h ∈ Δ, 0 < ∑ j : E, (shapleyOp G h j + 1 / ((m : ℝ) + 1)) :=
    fun m h ⟨hh0, _⟩ ↦ Finset.sum_pos
      (fun j _ ↦ add_pos_of_nonneg_of_pos (shapleyOp_mem_nonnegFuncs G hh0 j) (by positivity))
      ⟨i₀, Finset.mem_univ i₀⟩
  have hcont_op : Continuous (shapleyOp G) := continuous_shapleyOp G
  have hfix : ∀ m : ℕ, ∃ h ∈ Δ, perturbedNormOp G m h = h := fun m ↦ by
    refine TauCeti.brouwerFixedPoint_compactConvex_continuousOn hΔ_comp hΔ_conv hΔ_ne ?_ ?_
    · rw [continuousOn_pi]; intro i
      have hnum : Continuous (fun h : E → ℝ ↦ shapleyOp G h i + 1 / ((m : ℝ) + 1)) := by fun_prop
      have hden : Continuous (fun h : E → ℝ ↦ ∑ j : E, (shapleyOp G h j + 1 / ((m : ℝ) + 1))) := by
        fun_prop
      exact hnum.continuousOn.div hden.continuousOn fun h hh ↦ (hden_pos m h hh).ne'
    · rintro h hh
      refine ⟨fun i ↦ div_nonneg
        (add_pos_of_nonneg_of_pos (shapleyOp_mem_nonnegFuncs G hh.1 i) (by positivity)).le
        (hden_pos m h hh).le, ?_⟩
      simp only [perturbedNormOp]; rw [← Finset.sum_div, div_self (hden_pos m h hh).ne']
  choose hm hm_mem hm_fix using hfix
  let lamm : ℕ → ℝ := fun m ↦ ∑ j : E, (shapleyOp G (hm m) j + 1 / ((m : ℝ) + 1))
  have hlamm_eq : ∀ m : ℕ, ∀ i : E,
      lamm m * hm m i = shapleyOp G (hm m) i + 1 / ((m : ℝ) + 1) := by
    intro m i
    have hi := congrFun (hm_fix m) i
    simp only [perturbedNormOp] at hi
    rw [← hi, mul_div_cancel₀ _ (hden_pos m (hm m) (hm_mem m)).ne']
  have hlamm_ge_one : ∀ m : ℕ, 1 ≤ lamm m := by
    intro m
    have hpos_i : ∀ i : E, 0 < hm m i := fun i ↦ pos_of_mul_pos_right (by
      rw [hlamm_eq m i]
      exact add_pos_of_nonneg_of_pos (shapleyOp_mem_nonnegFuncs G (hm_mem m).1 i) (by positivity))
      (hden_pos m (hm m) (hm_mem m)).le
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (hm m)
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (hm m)
    have hc_pos : 0 < c := by change 0 < Finset.univ.inf' _ _; rw [hi_min]; exact hpos_i i_min
    have hstep : c ≤ lamm m * c := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * shapleyOp G (oneVec E) i_min :=
            mul_le_mul_of_nonneg_left (oneVec_le_shapleyOp_oneVec hc i_min) hc_pos.le
        _ = shapleyOp G (c • oneVec E) i_min := by
            rw [shapleyOp_smul G hc_pos.le, Pi.smul_apply, smul_eq_mul]
        _ ≤ shapleyOp G (hm m) i_min := shapleyOp_mono G (fun j ↦ by
            simpa using Finset.inf'_le (hm m) (Finset.mem_univ j)) i_min
        _ ≤ shapleyOp G (hm m) i_min + 1 / ((m : ℝ) + 1) := by
            linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
        _ = lamm m * c := by
            have hmc : hm m i_min = c := hi_min.symm
            rw [← hmc, hlamm_eq m i_min]
    exact le_of_mul_le_mul_right (by simpa using hstep) hc_pos
  let Bnd : ℝ := (Fintype.card E : ℝ) * (Real.exp (G.theta * maxCost G) + 1)
  have hlamm_le_Bnd : ∀ m : ℕ, lamm m ≤ Bnd := by
    intro m
    have hle1 : ∀ j : E, hm m j ≤ oneVec E j := fun j ↦
      (Finset.single_le_sum (fun k _ ↦ (hm_mem m).1 k) (Finset.mem_univ j)).trans_eq (hm_mem m).2
    calc lamm m
        ≤ ∑ _j : E, (Real.exp (G.theta * maxCost G) + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
          · obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G (oneVec E)
            exact (shapleyOp_mono G hle1 j).trans ((hsel.shapleyStageOp_eq j).symm.trans_le
              ((le_abs_self _).trans ((abs_shapleyStageOp_le G j (φ.isProbDistOn j)
                (ψ.isProbDistOn j) (oneVec E)).trans_eq (by rw [norm_oneVec, mul_one]))))
          · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      _ = Bnd := by simp [Bnd]; ring
  let seq : ℕ → (E → ℝ) × ℝ := fun m ↦ (hm m, lamm m)
  have hseq_mem : ∀ m : ℕ, seq m ∈ Δ ×ˢ Set.Icc (1 : ℝ) Bnd :=
    fun m ↦ ⟨hm_mem m, ⟨hlamm_ge_one m, hlamm_le_Bnd m⟩⟩
  obtain ⟨⟨h_star, lam⟩, ⟨hh_simplex, hlam_icc⟩, subseq, hsub_mono, hsub_tendsto⟩ :=
    (hΔ_comp.prod isCompact_Icc).tendsto_subseq hseq_mem
  have h_tendsto : Tendsto (fun k ↦ hm (subseq k)) atTop (𝓝 h_star) :=
    (continuous_fst.tendsto (h_star, lam)).comp hsub_tendsto
  have lam_tendsto : Tendsto (fun k ↦ lamm (subseq k)) atTop (𝓝 lam) :=
    (continuous_snd.tendsto (h_star, lam)).comp hsub_tendsto
  have heps_tendsto : Tendsto (fun k : ℕ ↦ 1 / (((subseq k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop))
  have hsol : IsShapleySolution G lam h_star := by
    intro i
    have hlhs : Tendsto (fun k ↦ lamm (subseq k) * hm (subseq k) i) atTop (𝓝 (lam * h_star i)) :=
      lam_tendsto.mul ((continuous_apply i).continuousAt.tendsto.comp h_tendsto)
    have hrhs : Tendsto (fun k ↦ shapleyOp G (hm (subseq k)) i + 1 / (((subseq k : ℕ) : ℝ) + 1))
        atTop (𝓝 (shapleyOp G h_star i + 0)) :=
      (((continuous_apply i).comp hcont_op).continuousAt.tendsto.comp h_tendsto).add heps_tendsto
    simp_rw [hlamm_eq] at hlhs
    simpa using tendsto_nhds_unique hlhs hrhs
  have hne : h_star ≠ 0 := by
    intro hzero; have hsum := hh_simplex.2; rw [hzero] at hsum; simp at hsum
  exact ⟨lam, hlam_icc.1, h_star, hh_simplex.1, hne, hsol⟩

/-- Exponential decay bound along a minimax selector: if
$\lambda h = \mathcal{L} h$ with $\lambda > 0$ and $(\varphi, \psi)$ is a minimax selector of $h$,
then $\lambda^{-n} \mathbb{E}_i^{\varphi,\psi}[h(X_n)] \le h(i)$ for all $n \ge 0$ and $i \in E$.
-/
theorem isShapleySolution_exp_decay_bound [DecidableEq E] {G : RiskSensitiveGame E A B}
    (hc : IsNonnegCost G) {lam : ℝ} (hlam : 0 < lam) {h : E → ℝ}
    (hh : h ∈ nonnegFuncs E) (hsol : IsShapleySolution G lam h)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G} (hsel : IsMinimaxSelector G h φ ψ)
    (n : ℕ) (i : E) :
    lam ^ (-(n : ℝ)) * (∑ j : E, ((stationaryTransMatrix G φ ψ) ^ n) i j * h j) ≤ h i := by
  have hone_step : ∀ k : E, ∑ j : E, stationaryTransMatrix G φ ψ k j * h j ≤ lam * h k := by
    intro k
    rw [hsol k, ← hsel.shapleyStageOp_eq k, shapleyStageOp_apply]
    simp_rw [stationaryTransMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [shapleyStageKernel_apply]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp : 1 ≤ Real.exp (G.theta * G.cost k a b) :=
      Real.one_le_exp (mul_nonneg G.theta_pos.le (hc k a ha b hb))
    have hcoeff : 0 ≤ h j * G.transProb k a b j * φ.kernel k a * ψ.kernel k b :=
      mul_nonneg (mul_nonneg (mul_nonneg (hh j) (G.transProb_nonneg k a ha b hb j))
        ((φ.isProbDistOn k).nonneg a)) ((ψ.isProbDistOn k).nonneg b)
    calc φ.kernel k a * ψ.kernel k b * G.transProb k a b j * h j
        = 1 * (h j * G.transProb k a b j * φ.kernel k a * ψ.kernel k b) := by ring
      _ ≤ Real.exp (G.theta * G.cost k a b) *
            (h j * G.transProb k a b j * φ.kernel k a * ψ.kernel k b) :=
          mul_le_mul_of_nonneg_right hexp hcoeff
      _ = Real.exp (G.theta * G.cost k a b) * (h j * G.transProb k a b j) *
            φ.kernel k a * ψ.kernel k b := by ring
  have hpow_step : ∀ m : ℕ, ∀ k : E,
      ∑ j : E, ((stationaryTransMatrix G φ ψ) ^ m) k j * h j ≤ lam ^ m * h k := by
    intro m; induction m with
    | zero => intro k; simp [Matrix.one_apply]
    | succ m ih =>
      intro k; rw [pow_succ']; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      calc ∑ r : E, ∑ j : E,
              stationaryTransMatrix G φ ψ k r * ((stationaryTransMatrix G φ ψ) ^ m) r j * h j
          = ∑ r : E, stationaryTransMatrix G φ ψ k r *
              (∑ j : E, ((stationaryTransMatrix G φ ψ) ^ m) r j * h j) :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ r : E, stationaryTransMatrix G φ ψ k r * (lam ^ m * h r) :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (ih r) (stationaryTransMatrix_nonneg G φ ψ k r)
        _ = lam ^ m * (∑ r : E, stationaryTransMatrix G φ ψ k r * h r) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ lam ^ m * (lam * h k) := mul_le_mul_of_nonneg_left (hone_step k) (pow_nonneg hlam.le m)
        _ = lam ^ (m + 1) * h k := by rw [pow_succ']; ring
  rw [Real.rpow_neg hlam.le, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (hpow_step n i) (inv_nonneg.mpr (pow_nonneg hlam.le n))).trans_eq
    (inv_mul_cancel_left₀ (pow_ne_zero n hlam.ne') (h i))

private lemma stationaryTransMatrix_pow_nonneg [DecidableEq E] (G : RiskSensitiveGame E A B)
    (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (n : ℕ) (i j : E) :
    0 ≤ ((stationaryTransMatrix G φ ψ) ^ n) i j := by
  induction n generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (stationaryTransMatrix_nonneg G φ ψ i k) (ih k)

private lemma tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (Real.continuousAt_const_rpow hc.ne').tendsto.comp h0

/-- **Strictly positive Perron-Shapley eigenpair under irreducibility** (Proposition 3.1(b)):
under nonnegative stage costs and irreducibility of all stationary transition matrices, there
exists $h^* \in \mathcal{M}_+^o$ satisfying $\lambda_* h^* = \mathcal{L} h^*$. -/
theorem exists_pos_shapley_eigenpair [Nonempty E] [DecidableEq E] {G : RiskSensitiveGame E A B}
    (hc : IsNonnegCost G)
    (hirr : ∀ (φ : StationaryPolicy1 G) (ψ : StationaryPolicy2 G) (i j : E),
      ∃ N : ℕ, 0 < ((stationaryTransMatrix G φ ψ) ^ N) i j) :
    ∃ h_star ∈ posFuncs E, IsShapleySolution G (perronRoot G) h_star := by
  obtain ⟨lam, hlam_ge, h_star, hh_nonneg, hh_ne, hsol⟩ := exists_nonneg_shapley_eigenpair hc
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge
  obtain ⟨φ, ψ, hsel⟩ := exists_isMinimaxSelector G h_star
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hh_ne
  have hj₀_pos : 0 < h_star j₀ := lt_of_le_of_ne (hh_nonneg j₀) (Ne.symm hj₀_ne)
  have hh_pos : h_star ∈ posFuncs E := fun i ↦ by
    obtain ⟨N, hN⟩ := hirr φ ψ i j₀
    have hsum_ge := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (stationaryTransMatrix_pow_nonneg G φ ψ N i j) (hh_nonneg j))
      (Finset.mem_univ j₀)
    exact (mul_pos (Real.rpow_pos_of_pos hlam_pos _)
      ((mul_pos hN hj₀_pos).trans_le hsum_ge)).trans_le
      (isShapleySolution_exp_decay_bound hc hlam_pos hh_nonneg hsol hsel N i)
  let c₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty h_star
  let c₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty h_star
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h_star
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h_star
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; rw [hi₁]; exact hh_pos i₁
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; rw [hi₂]; exact hh_pos i₂
  have h_iter_eq : ∀ n : ℕ, shapleyOpIter G n h_star = (lam ^ n) • h_star := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [shapleyOpIter_succ, ih, shapleyOp_smul G (pow_nonneg hlam_pos.le n)]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, ← hsol i, pow_succ']; ring
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hnorm_pos : 0 < ‖h_star‖ := (hh_pos i₀).trans_le (apply_le_norm h_star i₀)
  have h_lower_norm : ∀ n : ℕ, c₁ * ‖shapleyOpIter G n (oneVec E)‖ ≤ lam ^ n * ‖h_star‖ := by
    intro n
    have hnonneg_n := shapleyOpIter_mem_nonnegFuncs G n (oneVec_mem_nonnegFuncs E)
    have h1 : ‖c₁ • shapleyOpIter G n (oneVec E)‖ ≤ lam ^ n * ‖h_star‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hlam_pos.le n) (norm_nonneg _))]
      intro i
      rw [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg hc₁_pos.le (hnonneg_n i))]
      calc c₁ * shapleyOpIter G n (oneVec E) i
          = shapleyOpIter G n (c₁ • oneVec E) i := by
            rw [shapleyOpIter_smul G n hc₁_pos.le, Pi.smul_apply, smul_eq_mul]
        _ ≤ shapleyOpIter G n h_star i := shapleyOpIter_mono G n
            (fun j ↦ by simpa using Finset.inf'_le h_star (Finset.mem_univ j)) i
        _ = lam ^ n * h_star i := by rw [h_iter_eq n, Pi.smul_apply, smul_eq_mul]
        _ ≤ lam ^ n * ‖h_star‖ :=
            mul_le_mul_of_nonneg_left (apply_le_norm h_star i) (pow_nonneg hlam_pos.le n)
    simpa [norm_smul, Real.norm_of_nonneg hc₁_pos.le] using h1
  have h_upper_norm : ∀ n : ℕ, lam ^ n * ‖h_star‖ ≤ c₂ * ‖shapleyOpIter G n (oneVec E)‖ := by
    intro n
    have h1 : ‖(lam ^ n) • h_star‖ ≤ ‖c₂ • shapleyOpIter G n (oneVec E)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hlam_pos.le n) (hh_nonneg i))]
      calc lam ^ n * h_star i
          = shapleyOpIter G n h_star i := by rw [h_iter_eq n, Pi.smul_apply, smul_eq_mul]
        _ ≤ shapleyOpIter G n (c₂ • oneVec E) i := shapleyOpIter_mono G n
            (fun j ↦ by simpa using Finset.le_sup' h_star (Finset.mem_univ j)) i
        _ = (c₂ • shapleyOpIter G n (oneVec E)) i := by rw [shapleyOpIter_smul G n hc₂_pos.le]
        _ ≤ ‖c₂ • shapleyOpIter G n (oneVec E)‖ := apply_le_norm _ i
    simpa [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam_pos.le n),
      Real.norm_of_nonneg hc₂_pos.le] using h1
  have hlam_le_perron : lam ≤ perronRoot G := by
    have htend : Tendsto (fun n : ℕ ↦ lam * (‖h_star‖ / c₂) ^ ((1 : ℝ) / n)) atTop (𝓝 lam) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_rpow_one_div (div_pos hnorm_pos hc₂_pos))
    refine le_of_tendsto_of_tendsto htend (tendsto_norm_shapleyOpIter_oneVec_rpow G)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : lam ^ n * (‖h_star‖ / c₂) ≤ ‖shapleyOpIter G n (oneVec E)‖ := by
      rw [mul_div_assoc', div_le_iff₀ hc₂_pos]; exact (h_upper_norm n).trans_eq (mul_comm _ _)
    calc lam * (‖h_star‖ / c₂) ^ ((1 : ℝ) / n)
        = (lam ^ n) ^ ((1 : ℝ) / n) * (‖h_star‖ / c₂) ^ ((1 : ℝ) / n) := by
          rw [← Real.rpow_natCast lam n, ← Real.rpow_mul hlam_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ = (lam ^ n * (‖h_star‖ / c₂)) ^ ((1 : ℝ) / n) :=
          (Real.mul_rpow (pow_nonneg hlam_pos.le n) (div_nonneg hnorm_pos.le hc₂_pos.le)).symm
      _ ≤ ‖shapleyOpIter G n (oneVec E)‖ ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (mul_nonneg (pow_nonneg hlam_pos.le n)
            (div_nonneg hnorm_pos.le hc₂_pos.le)) hdiv (by positivity)
  have hperron_le_lam : perronRoot G ≤ lam := by
    have htend : Tendsto (fun n : ℕ ↦ lam * (‖h_star‖ / c₁) ^ ((1 : ℝ) / n)) atTop (𝓝 lam) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_rpow_one_div (div_pos hnorm_pos hc₁_pos))
    refine le_of_tendsto_of_tendsto (tendsto_norm_shapleyOpIter_oneVec_rpow G) htend
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : ‖shapleyOpIter G n (oneVec E)‖ ≤ lam ^ n * (‖h_star‖ / c₁) := by
      rw [mul_div_assoc', le_div_iff₀ hc₁_pos, mul_comm]; exact h_lower_norm n
    calc ‖shapleyOpIter G n (oneVec E)‖ ^ ((1 : ℝ) / n)
        ≤ (lam ^ n * (‖h_star‖ / c₁)) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (norm_nonneg _) hdiv (by positivity)
      _ = (lam ^ n) ^ ((1 : ℝ) / n) * (‖h_star‖ / c₁) ^ ((1 : ℝ) / n) :=
          Real.mul_rpow (pow_nonneg hlam_pos.le n) (div_nonneg hnorm_pos.le hc₁_pos.le)
      _ = lam * (‖h_star‖ / c₁) ^ ((1 : ℝ) / n) := by
          rw [← Real.rpow_natCast lam n, ← Real.rpow_mul hlam_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  exact ⟨h_star, hh_pos, (le_antisymm hlam_le_perron hperron_le_lam) ▸ hsol⟩

end KreinRutman

end Papers.arxiv_2505_04546
