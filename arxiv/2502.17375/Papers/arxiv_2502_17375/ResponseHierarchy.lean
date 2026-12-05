module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Response Hierarchy and Generic Signal Response (Theorem 3.2)

Formalizes Section 3.2 (Theorem 3.2 / `\label{thm:reaction}`) of Franco and Velázquez
(`arXiv:2502.17375v1`), together with the general nonzero-slope version of the response hierarchy
needed when $E(0) \ge 0$ (see `SignalCompatibility.lean`).

## Main declarations

- `Papers.arxiv_2502_17375.KineticSystem.distLayer`, `layerReactions`, `disjoint_distLayer`,
  `disjoint_layerReactions`: graph-distance layers $S_n$ from signal `0` in $\mathcal{G}_\Omega$
  and pairwise disjointness of the inter-layer reduced reaction sets $\Gamma_{n, n+1}$.
- `Papers.arxiv_2502_17375.KineticSystem.linearizationMatrix`, `responseCoeff`, `layerPaths`,
  `responseCoeff_eq_sum_paths`: linearized drift matrix $A_{\ell j}$, recursive short-time Taylor
  coefficients $c_{n, \ell}(\mathcal{K}, E)$, and path-sum expansion over $X_n$.
- `Papers.arxiv_2502_17375.relDev`, `KineticSystem.reactionFlux_linear_approx_bound`,
  `relDev_isBigO_pow_of_slope`, `tendsto_relDev_div_pow_of_slope`,
  `exists_response_of_responseCoeff_ne_zero_of_slope`, `relDev_isBigO_pow`,
  `tendsto_relDev_div_pow`, `exists_response_of_responseCoeff_ne_zero`: direct nonlinear
  short-time Taylor bootstrap for $n(t) = e^{-E}(1 + u(t))$ at any initial slope $c$.
- `Papers.arxiv_2502_17375.exists_corner_ne_zero_of_multilinear`,
  `KineticSystem.thm_reaction_of_slope`, `KineticSystem.thm_reaction`: inclusion-exclusion
  multilinear nonvanishing principle and Theorem 3.2 on generic response of any reachable product
  $p \neq 0$ under arbitrarily small detailed-balance rate perturbations.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 3.2, Theorem `\label{thm:reaction}` (lines 610--852): Steps 1--3 formalized via
    `relDev`, `linearizationMatrix`, `reactionFlux_linear_approx_bound`, `distLayer`,
    `responseCoeff`, `responseCoeff_eq_sum_paths`, `relDev_isBigO_pow`, `tendsto_relDev_div_pow`,
    `layerReactions`, `disjoint_layerReactions`, `exists_corner_ne_zero_of_multilinear`,
    `thm_reaction_of_slope`, and `thm_reaction`.
-/

public section

open Asymptotics Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2502_17375

/-! ## Section 1: Graph Distance Hierarchy $S_n$ and Inter-Layer Reactions $\Gamma_{n, n+1}$ -/

namespace KineticSystem

variable {N : ℕ}

/-- Any two species participating in a common reaction $R \in \mathcal{R}$ have extended distances
from `u` differing by at most `1` in $\mathcal{G}_\Omega$. -/
theorem edist_le_add_one_of_reaction (S : KineticSystem N) (u : Fin N) {R : Fin N → ℤ}
    (hR : R ∈ S.reactions) {i j : Fin N} (hi : R i ≠ 0) (hj : R j ≠ 0) :
    S.networkGraph.edist u j ≤ S.networkGraph.edist u i + 1 := by
  by_cases hij : i = j
  · subst hij; exact le_self_add
  · have h1 : S.networkGraph.edist i j = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr
      ((S.networkGraph_adj_iff i j).mpr ⟨hij, R, hR, mul_ne_zero hi hj⟩)
    exact SimpleGraph.edist_triangle.trans (by rw [h1])

/-- The linearized ODE matrix $A_{\ell j} = -e^{E(\ell)} \sum_{R \in \mathcal{R}_s} R(j) R(\ell)
\mathcal{K}(R) \alpha_R(E)$ around the equilibrium $e^{-E}$. -/
noncomputable def linearizationMatrix (S : KineticSystem N) (E : Fin N → ℝ) (l j : Fin N) : ℝ :=
  -Real.exp (E l) * ∑ R ∈ S.reducedReactions, (R j : ℝ) * (R l : ℝ) * S.rate R * energyWeight R E

theorem linearizationMatrix_def (S : KineticSystem N) (E : Fin N → ℝ) (l j : Fin N) :
    S.linearizationMatrix E l j = -Real.exp (E l) * ∑ R ∈ S.reducedReactions,
      (R j : ℝ) * (R l : ℝ) * S.rate R * energyWeight R E := by rfl

section SignalHierarchy

variable [NeZero N] (S : KineticSystem N)

/-- Distance layer $S_n = \{i \in \Omega : \mathrm{edist}_{\mathcal{G}_\Omega}(0, i) = n\}$ at
graph distance $n$ from the signal species `0 : Fin N`. -/
noncomputable def distLayer (n : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ S.networkGraph.edist 0 i = (n : ℕ∞)

theorem distLayer_def (n : ℕ) :
    S.distLayer n = Finset.univ.filter (fun i ↦ S.networkGraph.edist 0 i = (n : ℕ∞)) := by rfl

@[simp] theorem mem_distLayer_iff {n : ℕ} {i : Fin N} :
    i ∈ S.distLayer n ↔ S.networkGraph.edist 0 i = (n : ℕ∞) := by simp [distLayer]

@[simp] theorem distLayer_withRate (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R)
    (n : ℕ) : (S.withRate K' hK').distLayer n = S.distLayer n := by ext i; simp [distLayer]

@[simp] theorem distLayer_zero : S.distLayer 0 = {0} := by
  ext i; rw [mem_distLayer_iff, Finset.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
    eq_comm]

/-- Distinct graph-distance layers $S_{n_1}$ and $S_{n_2}$ are disjoint. -/
theorem disjoint_distLayer {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) :
    Disjoint (S.distLayer n₁) (S.distLayer n₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; rw [mem_distLayer_iff] at h₁ h₂
  exact h (Nat.cast_injective (h₁.symm.trans h₂))

/-- The set $\Gamma_{n, n+1} \subset \mathcal{R}_s$ of reduced reactions coupling a species in
$S_{n+1}$ with a species in $S_n$. -/
noncomputable def layerReactions (n : ℕ) : Finset (Fin N → ℤ) :=
  S.reducedReactions.filter fun R ↦ ∃ k ∈ S.distLayer (n + 1), ∃ l ∈ S.distLayer n, R k * R l ≠ 0

theorem layerReactions_def (n : ℕ) : S.layerReactions n = S.reducedReactions.filter
    (fun R ↦ ∃ k ∈ S.distLayer (n + 1), ∃ l ∈ S.distLayer n, R k * R l ≠ 0) := by rfl

@[simp] theorem mem_layerReactions_iff {n : ℕ} {R : Fin N → ℤ} :
    R ∈ S.layerReactions n ↔ R ∈ S.reducedReactions ∧
      ∃ k ∈ S.distLayer (n + 1), ∃ l ∈ S.distLayer n, R k * R l ≠ 0 := by simp [layerReactions]

@[simp] theorem layerReactions_withRate (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R)
    (n : ℕ) : (S.withRate K' hK').layerReactions n = S.layerReactions n := by
  ext R; simp [layerReactions]

/-- Every inter-layer reaction set $\Gamma_{n, n+1}$ is a subset of $\mathcal{R}_s$. -/
theorem layerReactions_subset_reducedReactions (n : ℕ) :
    S.layerReactions n ⊆ S.reducedReactions := Finset.filter_subset _ _

/-- Inter-layer reaction sets $\Gamma_{n_1, n_1+1}$ and $\Gamma_{n_2, n_2+1}$ for $n_1 \neq n_2$
are disjoint: any reaction touching $S_{n_1}$ can only reach distance at most $n_1 + 1$. -/
theorem disjoint_layerReactions {n₁ n₂ : ℕ} (h : n₁ ≠ n₂) :
    Disjoint (S.layerReactions n₁) (S.layerReactions n₂) := by
  rw [Finset.disjoint_left]; intro R h₁ h₂; rw [mem_layerReactions_iff] at h₁ h₂
  rcases h₁ with ⟨hR, k₁, hk₁, l₁, hl₁, hmul₁⟩; rcases h₂ with ⟨_, k₂, hk₂, l₂, hl₂, hmul₂⟩
  have hle₁ := S.edist_le_add_one_of_reaction 0 (S.reducedReactions_subset hR)
    (right_ne_zero_of_mul hmul₁) (left_ne_zero_of_mul hmul₂)
  have hle₂ := S.edist_le_add_one_of_reaction 0 (S.reducedReactions_subset hR)
    (right_ne_zero_of_mul hmul₂) (left_ne_zero_of_mul hmul₁)
  rw [S.mem_distLayer_iff.mp hk₂, S.mem_distLayer_iff.mp hl₁] at hle₁
  rw [S.mem_distLayer_iff.mp hk₁, S.mem_distLayer_iff.mp hl₂] at hle₂
  have hn₂₁ : n₂ + 1 ≤ n₁ + 1 := by exact_mod_cast hle₁
  have hn₁₂ : n₁ + 1 ≤ n₂ + 1 := by exact_mod_cast hle₂
  omega

/-! ## Section 2: Linearization Matrix $A_{\ell j}$ and Response Coefficients $c_{n, \ell}$ -/

/-- When $j \in S_n$ and $\ell \in S_{n+1}$, the sum defining $A_{\ell j}$ restricts identically
to $R \in \Gamma_{n, n+1}$. -/
theorem linearizationMatrix_eq_layerReactions (E : Fin N → ℝ) {n : ℕ} {l j : Fin N}
    (hl : l ∈ S.distLayer (n + 1)) (hj : j ∈ S.distLayer n) :
    S.linearizationMatrix E l j = -Real.exp (E l) *
      ∑ R ∈ S.layerReactions n, (R j : ℝ) * (R l : ℝ) * S.rate R * energyWeight R E := by
  rw [linearizationMatrix_def]; congr 1
  refine (Finset.sum_subset (S.layerReactions_subset_reducedReactions n) fun R hR hnot ↦ ?_).symm
  rw [mem_layerReactions_iff] at hnot; push Not at hnot
  have hc : ((R l * R j : ℤ) : ℝ) = 0 := by exact_mod_cast hnot hR l hl j hj
  have hzeroR : (R j : ℝ) * (R l : ℝ) = 0 := by linarith [Int.cast_mul (α := ℝ) (R l) (R j)]
  rw [hzeroR, zero_mul, zero_mul]

private lemma edist_ge_of_succ_le_of_reaction {m : ℕ} {l k : Fin N}
    (hl : ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 l) {R : Fin N → ℤ} (hR : R ∈ S.reactions)
    (hRl : R l ≠ 0) (hRk : R k ≠ 0) : (m : ℕ∞) ≤ S.networkGraph.edist 0 k := by
  have hle := hl.trans (S.edist_le_add_one_of_reaction 0 hR hRk hRl)
  cases hk : S.networkGraph.edist 0 k with
  | top => exact le_top
  | coe d =>
    rw [hk] at hle; exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hle : m + 1 ≤ d + 1)

/-- If $\mathrm{edist}(0, \ell) \ge m + 1$ and $\mathrm{edist}(0, j) < m$, then no reaction links
$\ell$ and $j$, so $A_{\ell j} = 0$. -/
theorem linearizationMatrix_eq_zero_of_edist_lt (E : Fin N → ℝ) {m : ℕ} {l j : Fin N}
    (hl : ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 l)
    (hj : S.networkGraph.edist 0 j < (m : ℕ∞)) : S.linearizationMatrix E l j = 0 := by
  rw [linearizationMatrix_def, Finset.sum_eq_zero, mul_zero]; intro R hR
  by_cases hRl : R l = 0
  · simp [hRl]
  · by_cases hRj : R j = 0
    · simp [hRj]
    · exact absurd (S.edist_ge_of_succ_le_of_reaction hl (S.reducedReactions_subset hR) hRl hRj)
        (not_le_of_gt hj)

/-- Recursive short-time response Taylor coefficients $c_{n, \ell}(\mathcal{K}, E)$ such that for
$\ell \in S_n$, the relative deviation $e^{E(\ell)} n_\ell(t) - 1$ behaves as
$c_{n, \ell}(\mathcal{K}, E)\, t^{n+1} + o(t^{n+1})$ as $t \to 0^+$. -/
noncomputable def responseCoeff (E : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0, l => if l = 0 then Real.exp (E 0) else 0
  | n + 1, l => (1 / ((n + 2 : ℕ) : ℝ)) *
      ∑ j ∈ S.distLayer n, S.linearizationMatrix E l j * responseCoeff E n j

@[simp] theorem responseCoeff_zero (E : Fin N → ℝ) (l : Fin N) :
    S.responseCoeff E 0 l = if l = 0 then Real.exp (E 0) else 0 := by rfl

@[simp] theorem responseCoeff_succ (E : Fin N → ℝ) (n : ℕ) (l : Fin N) :
    S.responseCoeff E (n + 1) l = (1 / ((n + 2 : ℕ) : ℝ)) *
      ∑ j ∈ S.distLayer n, S.linearizationMatrix E l j * S.responseCoeff E n j := by rfl

/-- The set $X_n(\ell)$ of layer-adapted vertex sequences $(j_0, j_1, \dots, j_n)$ with $j_0 = 0$,
$j_n = \ell$, and $j_k \in S_k$ for all $0 \le k < n$. -/
noncomputable def layerPaths (n : ℕ) (l : Fin N) : Finset (Fin (n + 1) → Fin N) :=
  Finset.univ.filter fun seq ↦
    seq 0 = 0 ∧ seq (Fin.last n) = l ∧ ∀ k : Fin n, seq k.castSucc ∈ S.distLayer k.1

theorem layerPaths_def (n : ℕ) (l : Fin N) :
    S.layerPaths n l = Finset.univ.filter (fun seq ↦
      seq 0 = 0 ∧ seq (Fin.last n) = l ∧ ∀ k : Fin n, seq k.castSucc ∈ S.distLayer k.1) := by rfl

@[simp] theorem mem_layerPaths_iff {n : ℕ} {l : Fin N} {seq : Fin (n + 1) → Fin N} :
    seq ∈ S.layerPaths n l ↔
      seq 0 = 0 ∧ seq (Fin.last n) = l ∧ ∀ k : Fin n, seq k.castSucc ∈ S.distLayer k.1 := by
  simp [layerPaths]

@[simp] theorem layerPaths_withRate (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R)
    (n : ℕ) (l : Fin N) : (S.withRate K' hK').layerPaths n l = S.layerPaths n l := by
  ext seq; simp [layerPaths]

/-- Path-sum expansion of the response coefficient $c_{n, \ell}(\mathcal{K}, E)$:
$c_{n, \ell}(\mathcal{K}, E) = \frac{e^{E(0)}}{(n + 1)!} \sum_{j \in X_n(\ell)} \prod_{k=0}^{n-1}
A_{j_{k+1}, j_k}$. -/
theorem responseCoeff_eq_sum_paths (E : Fin N → ℝ) (n : ℕ) (l : Fin N) :
    S.responseCoeff E n l = Real.exp (E 0) / ((n + 1).factorial : ℝ) *
      ∑ seq ∈ S.layerPaths n l,
        ∏ k : Fin n, S.linearizationMatrix E (seq k.succ) (seq k.castSucc) := by
  induction n generalizing l with
  | zero =>
    rw [responseCoeff_zero]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, Fin.prod_univ_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hl : l = 0
    · subst hl
      have huniq : S.layerPaths 0 0 = {fun _ ↦ 0} := by
        ext seq; simp only [mem_layerPaths_iff, Fin.last_zero, IsEmpty.forall_iff, and_true,
          and_self, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ (Fin.eq_zero i).symm ▸ h, fun h ↦ congrFun h 0⟩
      simp [huniq]
    · have hemp : S.layerPaths 0 l = ∅ := by
        ext seq; simp only [mem_layerPaths_iff, Fin.last_zero, IsEmpty.forall_iff, and_true,
          Finset.notMem_empty, iff_false, not_and]
        exact fun h0 h1 ↦ hl (h1.symm.trans h0)
      simp [hl, hemp]
  | succ n ih =>
    rw [responseCoeff_succ]; simp_rw [ih]
    have hfac : (1 / ((n + 2 : ℕ) : ℝ)) * (Real.exp (E 0) / ((n + 1).factorial : ℝ)) =
        Real.exp (E 0) / ((n + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]; ring
    have hpull : (1 / ((n + 2 : ℕ) : ℝ)) * ∑ j ∈ S.distLayer n, S.linearizationMatrix E l j *
          (Real.exp (E 0) / ((n + 1).factorial : ℝ) * ∑ seq ∈ S.layerPaths n j,
            ∏ k : Fin n, S.linearizationMatrix E (seq k.succ) (seq k.castSucc)) =
        Real.exp (E 0) / ((n + 2).factorial : ℝ) * ∑ j ∈ S.distLayer n, ∑ seq ∈ S.layerPaths n j,
          (∏ k : Fin n, S.linearizationMatrix E (seq k.succ) (seq k.castSucc)) *
            S.linearizationMatrix E l j := by
      rw [← hfac, mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (S.linearizationMatrix E l j), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; congr 1
    rw [← Finset.sum_sigma (S.distLayer n) (fun j ↦ S.layerPaths n j)
      (fun p ↦ (∏ k : Fin n, S.linearizationMatrix E (p.2 k.succ) (p.2 k.castSucc)) *
        S.linearizationMatrix E l p.1)]
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 l) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun seq hseq ↦ ?_) (fun p hp ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hseq⟩; rw [mem_layerPaths_iff] at hseq ⊢
      refine ⟨by simpa [Fin.snoc_castSucc] using hseq.1, Fin.snoc_last _ _,
        Fin.lastCases (by rw [Fin.snoc_castSucc, hseq.2.1]; exact hj)
          (fun i ↦ by rw [Fin.snoc_castSucc]; exact hseq.2.2 i)⟩
    · rw [Finset.mem_sigma] at hp₁ hp₂
      have hinit : p₁.2 = p₂.2 := funext fun i ↦ by
        simpa [Fin.snoc_castSucc] using congrFun heq i.castSucc
      have hj : p₁.1 = p₂.1 := by
        rw [← (S.mem_layerPaths_iff.mp hp₁.2).2.1, ← (S.mem_layerPaths_iff.mp hp₂.2).2.1, hinit]
      exact Sigma.ext hj (by simpa [hj] using hinit)
    · rw [mem_layerPaths_iff] at hseq
      refine ⟨⟨seq (Fin.last n).castSucc, Fin.init seq⟩, Finset.mem_sigma.mpr
        ⟨hseq.2.2 (Fin.last n), S.mem_layerPaths_iff.mpr ⟨by simpa [Fin.init] using hseq.1, rfl,
          fun k ↦ hseq.2.2 k.castSucc⟩⟩, ?_⟩
      ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.init, hseq.2.1]
    · have hlast := (S.mem_layerPaths_iff.mp (Finset.mem_sigma.mp hp).2).2.1
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show k.castSucc.succ = k.succ.castSucc from by ext; rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast]

end SignalHierarchy
end KineticSystem

/-! ## Section 3: Direct Nonlinear Short-Time Taylor Bootstrap -/

/-- Relative deviation $u_i(t) = e^{E(i)} n_i(t) - 1$ from the reference equilibrium $e^{-E}$, so
that $n_i(t) = e^{-E(i)} (1 + u_i(t))$. -/
noncomputable def relDev {N : ℕ} (E : Fin N → ℝ) (n : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  Real.exp (E i) * n t i - 1

theorem relDev_def {N : ℕ} (E : Fin N → ℝ) (n : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    relDev E n t i = Real.exp (E i) * n t i - 1 := by rfl

/-- Inversion identity recovering $n_i(t) = e^{-E_i}(1 + u_i(t))$ from `relDev`. -/
theorem exp_neg_mul_one_add_relDev {N : ℕ} (E : Fin N → ℝ) (n : ℝ → Fin N → ℝ) (t : ℝ)
    (i : Fin N) : Real.exp (-E i) * (1 + relDev E n t i) = n t i := by
  rw [relDev_def]
  calc Real.exp (-E i) * (1 + (Real.exp (E i) * n t i - 1))
      = (Real.exp (-E i) * Real.exp (E i)) * n t i := by ring
    _ = n t i := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma list_prod_one_add_sub_linear : ∀ {L : List ℝ}, (∀ x ∈ L, |x| ≤ 1) →
    |(L.map (1 + ·)).prod - (1 + L.sum)| ≤ (2 : ℝ) ^ L.length * (L.map abs).sum ^ 2
  | [], _ => by simp
  | x :: L, hL => by
    have hx : |x| ≤ 1 := hL x List.mem_cons_self
    have ihR := list_prod_one_add_sub_linear fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    have h1x : |1 + x| ≤ 2 := by linarith [abs_add_le (1 : ℝ) x, abs_one (α := ℝ)]
    let P := (L.map (1 + ·)).prod; let S := L.sum; let A := (L.map abs).sum
    have hA_nn : 0 ≤ A := List.sum_nonneg fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; exact abs_nonneg y
    have hS_le : |S| ≤ A := by
      have : ∀ M : List ℝ, |M.sum| ≤ (M.map abs).sum := fun M ↦ by
        induction M with
        | nil => simp
        | cons z M ihM =>
          simp only [List.sum_cons, List.map_cons]; linarith [abs_add_le z M.sum]
      exact this L
    have hid : (1 + x) * P - (1 + (x + S)) = (1 + x) * (P - (1 + S)) + x * S := by ring
    have ht1 : |(1 + x) * (P - (1 + S))| ≤ (2 : ℝ) ^ (L.length + 1) * A ^ 2 := by
      rw [abs_mul, pow_succ', mul_assoc]
      exact mul_le_mul h1x ihR (abs_nonneg _) (by positivity)
    have ht2 : |x * S| ≤ |x| * A := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS_le (abs_nonneg x)
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L.length + 1) := one_le_pow₀ (by norm_num)
    calc |(1 + x) * P - (1 + (x + S))|
        ≤ |(1 + x) * (P - (1 + S))| + |x * S| := by rw [hid]; exact abs_add_le _ _
      _ ≤ (2 : ℝ) ^ (L.length + 1) * A ^ 2 + |x| * A := add_le_add ht1 ht2
      _ ≤ (2 : ℝ) ^ (L.length + 1) * (A ^ 2 + |x| * A) := by
          rw [mul_add]
          linarith [mul_le_mul_of_nonneg_right h2ge1 (mul_nonneg (abs_nonneg x) hA_nn)]
      _ ≤ (2 : ℝ) ^ (L.length + 1) * (|x| + A) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg x, hA_nn, sq_nonneg |x|])
            (by positivity)

private lemma prod_one_add_pow_sub_linear_abs_le {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) {u : ι → ℝ} (hu : ∀ i ∈ s, |u i| ≤ 1) :
    |(∏ i ∈ s, (1 + u i) ^ d i) - (1 + ∑ i ∈ s, (d i : ℝ) * u i)| ≤
      (8 : ℝ) ^ (∑ i ∈ s, d i) * (∑ i ∈ s, |u i|) ^ 2 := by
  classical
  have hbuild : ∀ s' : Finset ι, (∀ i ∈ s', |u i| ≤ 1) →
      ∃ L : List ℝ, (∀ x ∈ L, |x| ≤ 1) ∧ L.length = ∑ i ∈ s', d i ∧
        (L.map (1 + ·)).prod = ∏ i ∈ s', (1 + u i) ^ d i ∧
        L.sum = ∑ i ∈ s', (d i : ℝ) * u i ∧
        (L.map abs).sum = ∑ i ∈ s', (d i : ℝ) * |u i| := fun s' ↦ by
    induction s' using Finset.induction with
    | empty => exact fun _ ↦ ⟨[], by simp⟩
    | insert a s' ha ih =>
      intro hs'
      obtain ⟨L, hL1, hlen, hprod, hsum, habs⟩ :=
        ih fun i hi ↦ hs' i (Finset.mem_insert_of_mem hi)
      refine ⟨List.replicate (d a) (u a) ++ L, fun x hx ↦ ?_,
        by simp [hlen, Finset.sum_insert ha], by simp [hprod, Finset.prod_insert ha],
        by simp [hsum, Finset.sum_insert ha, nsmul_eq_mul],
        by simp [habs, Finset.sum_insert ha, nsmul_eq_mul]⟩
      rcases List.mem_append.mp hx with hrep | hmem
      · exact List.eq_of_mem_replicate hrep ▸ hs' a (Finset.mem_insert_self a s')
      · exact hL1 x hmem
  obtain ⟨L, hL1, hlen, hprod, hsum, habs⟩ := hbuild s hu
  have hbase := list_prod_one_add_sub_linear hL1
  rw [hlen, hprod, hsum, habs] at hbase
  set D := ∑ i ∈ s, d i
  have hd_le2 : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.lt_two_pow_self.le
  have hd_sum : ∑ i ∈ s, (d i : ℝ) * |u i| ≤ (2 : ℝ) ^ D * ∑ i ∈ s, |u i| := by
    calc ∑ i ∈ s, (d i : ℝ) * |u i| ≤ (D : ℝ) * ∑ i ∈ s, |u i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ D * ∑ i ∈ s, |u i| :=
          mul_le_mul_of_nonneg_right hd_le2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsq : (∑ i ∈ s, (d i : ℝ) * |u i|) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 * (∑ i ∈ s, |u i|) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hd_sum 2
  have hpow8 : (2 : ℝ) ^ D * ((2 : ℝ) ^ D) ^ 2 = (8 : ℝ) ^ D := by
    calc (2 : ℝ) ^ D * ((2 : ℝ) ^ D) ^ 2 = (2 : ℝ) ^ D * (2 ^ 2 : ℝ) ^ D := by
          rw [← pow_mul, mul_comm D 2, pow_mul]
      _ = (8 : ℝ) ^ D := by rw [← mul_pow]; norm_num
  exact hbase.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
    (by rw [← mul_assoc, hpow8]))

namespace KineticSystem

variable {N : ℕ} (S : KineticSystem N)

/-- Explicit quadratic Taylor remainder constant for the reaction flux $J_R(e^{-E}(1 + u))$. -/
noncomputable def fluxRemainderConst (E : Fin N → ℝ) (R : Fin N → ℤ) : ℝ :=
  S.rate R * energyWeight R E *
    ((8 : ℝ) ^ (∑ i ∈ initialSet R, (-R i).toNat) + (8 : ℝ) ^ (∑ i ∈ finalSet R, (R i).toNat))

/-- The flux Taylor remainder constant is nonnegative for every reduced reaction. -/
theorem fluxRemainderConst_nonneg (E : Fin N → ℝ) {R : Fin N → ℤ} (hR : R ∈ S.reducedReactions) :
    0 ≤ S.fluxRemainderConst E R := by
  unfold fluxRemainderConst
  have := (S.rate_pos R (S.reducedReactions_subset hR)).le
  have := (energyWeight_pos R E).le
  positivity

/-- Polynomial remainder bound for `reactionFlux` around a detailed-balance equilibrium $e^{-E}$:
for $|u_i| \le 1$ on $D(R)$, $|J_R(e^{-E}(1 + u)) + \mathcal{K}(R)\alpha_R(E)\sum_{k \in D(R)}
R(k) u_k| \le C_R (\sum_{k \in D(R)} |u_k|)^2$. -/
theorem reactionFlux_linear_approx_bound (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) {R : Fin N → ℤ} (hR : R ∈ S.reducedReactions) {u : Fin N → ℝ}
    (hu : ∀ i ∈ reactionDomain R, |u i| ≤ 1) :
    |S.reactionFlux R (fun i ↦ Real.exp (-E i) * (1 + u i)) +
        S.rate R * energyWeight R E * ∑ k ∈ reactionDomain R, (R k : ℝ) * u k| ≤
      S.fluxRemainderConst E R * (∑ k ∈ reactionDomain R, |u k|) ^ 2 := by
  have hflux := S.reactionFlux_eq_of_isEnergy hdb.isBidirectional hE hR
    (fun i ↦ Real.exp (-E i) * (1 + u i))
  have hsimp : (fun i ↦ Real.exp (-E i) * (1 + u i) * Real.exp (E i)) = fun i ↦ 1 + u i :=
    funext fun i ↦ by rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hsimp] at hflux
  have hIsub : initialSet R ⊆ reactionDomain R :=
    initialSet_union_finalSet R ▸ Finset.subset_union_left
  have hFsub : finalSet R ⊆ reactionDomain R :=
    initialSet_union_finalSet R ▸ Finset.subset_union_right
  have hIlin : ∑ i ∈ initialSet R, ((-R i).toNat : ℝ) * u i =
      -∑ i ∈ initialSet R, (R i : ℝ) * u i := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hc : ((-R i).toNat : ℤ) = -R i :=
      Int.toNat_of_nonneg (by have := mem_initialSet.mp hi; omega)
    rw [show ((-R i).toNat : ℝ) = -(R i : ℝ) by exact_mod_cast hc, neg_mul]
  have hFlin : ∑ i ∈ finalSet R, ((R i).toNat : ℝ) * u i =
      ∑ i ∈ finalSet R, (R i : ℝ) * u i := Finset.sum_congr rfl fun i hi ↦ by
    have hc : ((R i).toNat : ℤ) = R i :=
      Int.toNat_of_nonneg (by have := mem_finalSet.mp hi; omega)
    rw [show ((R i).toNat : ℝ) = (R i : ℝ) by exact_mod_cast hc]
  have hdom : ∑ i ∈ initialSet R, (R i : ℝ) * u i + ∑ i ∈ finalSet R, (R i : ℝ) * u i =
      ∑ k ∈ reactionDomain R, (R k : ℝ) * u k := by
    rw [← Finset.sum_union (disjoint_initialSet_finalSet R), initialSet_union_finalSet]
  have hbI := prod_one_add_pow_sub_linear_abs_le (initialSet R) (fun i ↦ (-R i).toNat)
    (fun i hi ↦ hu i (hIsub hi))
  have hbF := prod_one_add_pow_sub_linear_abs_le (finalSet R) (fun i ↦ (R i).toNat)
    (fun i hi ↦ hu i (hFsub hi))
  rw [← reactantMonomial_def R (fun i ↦ 1 + u i), hIlin] at hbI
  rw [← productMonomial_def R (fun i ↦ 1 + u i), hFlin] at hbF
  have hsqI : (∑ i ∈ initialSet R, |u i|) ^ 2 ≤ (∑ k ∈ reactionDomain R, |u k|) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg hIsub fun _ _ _ ↦ abs_nonneg _) 2
  have hsqF : (∑ i ∈ finalSet R, |u i|) ^ 2 ≤ (∑ k ∈ reactionDomain R, |u k|) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ abs_nonneg _) 2
  have hwpos : 0 ≤ S.rate R * energyWeight R E :=
    mul_nonneg (S.rate_pos R (S.reducedReactions_subset hR)).le (energyWeight_pos R E).le
  have halg : S.reactionFlux R (fun i ↦ Real.exp (-E i) * (1 + u i)) +
      S.rate R * energyWeight R E * ∑ k ∈ reactionDomain R, (R k : ℝ) * u k =
      (S.rate R * energyWeight R E) *
        ((reactantMonomial R (fun i ↦ 1 + u i) - (1 + -∑ i ∈ initialSet R, (R i : ℝ) * u i)) -
          (productMonomial R (fun i ↦ 1 + u i) - (1 + ∑ i ∈ finalSet R, (R i : ℝ) * u i))) := by
    rw [hflux, ← hdom]; ring
  rw [halg, abs_mul, abs_of_nonneg hwpos]; unfold fluxRemainderConst
  rw [mul_assoc (S.rate R * energyWeight R E)]
  refine mul_le_mul_of_nonneg_left ?_ hwpos
  have h1 := hbI.trans (mul_le_mul_of_nonneg_left hsqI (by positivity))
  have h2 := hbF.trans (mul_le_mul_of_nonneg_left hsqF (by positivity))
  have hsub := abs_sub
    (reactantMonomial R (fun i ↦ 1 + u i) - (1 + -∑ i ∈ initialSet R, (R i : ℝ) * u i))
    (productMonomial R (fun i ↦ 1 + u i) - (1 + ∑ i ∈ finalSet R, (R i : ℝ) * u i))
  linarith

end KineticSystem

private lemma hasDerivAt_const_mul_pow_div (c : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) (c * x ^ k) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_id x).fun_pow (k + 1)
  have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert hd.const_mul (c / ((k + 1 : ℕ) : ℝ)) using 1; field_simp [hkpos]

private lemma isBigO_pow_succ_of_hasDerivWithinAt {g g' : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hcont : ContinuousOn g (Set.Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hbig : g' =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ k) :
    g =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (k + 1) := by
  obtain ⟨M₀, hM₀⟩ := hbig.bound; let M : ℝ := max M₀ 0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM₀; rcases hM₀ with ⟨δ, hδ, hMδ⟩
  refine IsBigOWith.isBigO (c := M / ((k + 1 : ℕ) : ℝ)) ?_
  rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht htpos ↦ ?_⟩
  rw [Set.mem_Ioi] at htpos; rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at ht
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g') (a := 0)
    (b := t) (hcont.mono fun _ hx ↦ hx.1)
    (fun x hx ↦ (hderiv x hx.1).mono fun _ hy ↦ le_trans hx.1 hy) (by simp [hg0])
    (fun x ↦ hasDerivAt_const_mul_pow_div M k x) (fun x hx ↦ ?_) ⟨htpos.le, le_rfl⟩
  · simpa [Real.norm_eq_abs, abs_of_pos htpos] using hle
  · rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [hg'0, Nat.ne_of_gt hk]
    · have hxd : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]; exact hx.2.trans ht
      calc ‖g' x‖ ≤ M₀ * ‖x ^ k‖ := hMδ hxd hxpos
        _ ≤ M * ‖x ^ k‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ = M * x ^ k := by simp [Real.norm_eq_abs, abs_of_pos hxpos]

private lemma tendsto_div_pow_succ_of_hasDerivWithinAt {g g' : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hcont : ContinuousOn g (Set.Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (htend : Tendsto (fun t ↦ g' t / t ^ k) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (fun t ↦ g t / t ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (c / ((k + 1 : ℕ) : ℝ))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev := (Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδbound⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht htpos ↦ ?_⟩
  rw [Set.mem_Ioi] at htpos; rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at ht
  let h : ℝ → ℝ := fun x ↦ g x - c / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  let h' : ℝ → ℝ := fun x ↦ g' x - c * x ^ k
  have hh_cont : ContinuousOn h (Set.Icc 0 t) :=
    (hcont.mono fun x (hx : x ∈ Set.Icc 0 t) ↦ hx.1).sub
      (continuousOn_const.mul (continuousOn_pow (k + 1)))
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt h (h' x) (Set.Ici x) x := fun x hx ↦
    ((hderiv x hx.1).mono fun _ hy ↦ le_trans hx.1 hy).sub
      (hasDerivAt_const_mul_pow_div c k x).hasDerivWithinAt
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary hh_cont hh_deriv
    (by simp [h, hg0]) (fun x ↦ hasDerivAt_const_mul_pow_div (ε / 2) k x)
    (fun x hx ↦ ?_) ⟨htpos.le, le_rfl⟩
  · have htpow : 0 < t ^ (k + 1) := pow_pos htpos _
    rw [Real.dist_eq, show |g t / t ^ (k + 1) - c / ((k + 1 : ℕ) : ℝ)| = ‖h t‖ / t ^ (k + 1) from by
      rw [show g t / t ^ (k + 1) - c / ((k + 1 : ℕ) : ℝ) = h t / t ^ (k + 1) from by
        simp only [h]; field_simp [htpow.ne'], abs_div, abs_of_pos htpow, Real.norm_eq_abs]]
    have h1 : ‖h t‖ / t ^ (k + 1) ≤ (ε / 2) / ((k + 1 : ℕ) : ℝ) := (div_le_iff₀ htpow).mpr hle
    have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith [div_le_self (half_pos hε).le hk1_ge]
  · rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [h', hg'0, Nat.ne_of_gt hk]
    · have hb := hδbound (by rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]; exact hx.2.trans ht)
        hxpos
      rw [Real.dist_eq] at hb; have hxpow : 0 < x ^ k := pow_pos hxpos _
      rw [Real.norm_eq_abs]
      change |g' x - c * x ^ k| ≤ (ε / 2) * x ^ k
      rw [show g' x - c * x ^ k = (g' x / x ^ k - c) * x ^ k from by field_simp [hxpow.ne'],
        abs_mul, abs_of_pos hxpow]
      exact mul_le_mul_of_nonneg_right hb.le hxpow.le

private lemma isBigO_of_tendsto_div {g : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (ht : Tendsto (fun t ↦ g t / t ^ k) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    g =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ k := by
  refine IsBigOWith.isBigO (c := |c| + 1) ?_; rw [isBigOWith_iff]
  filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one, self_mem_nhdsWithin] with t ht1 htpos
  rw [Set.mem_Ioi] at htpos; rw [Real.dist_eq] at ht1
  have htpow : 0 < t ^ k := pow_pos htpos _
  have habs : |g t / t ^ k| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (g t / t ^ k) c]
  rw [abs_div, abs_of_pos htpow, div_le_iff₀ htpow] at habs
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htpow]

private lemma isBigO_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} (h : ∀ i ∈ s, f i =O[l] g) : (fun t ↦ ∑ i ∈ s, f i t) =O[l] g := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isBigO_zero g l)
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    {l : Filter ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    rw [show (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_div_pow_zero_of_isBigO {g : ℝ → ℝ} {k r : ℕ} (hr : 1 ≤ r)
    (hbig : g =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (k + r)) :
    Tendsto (fun t ↦ g t / t ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbig.bound; rw [Metric.tendsto_nhds]; intro ε hε
  have ht0 : Tendsto (fun t : ℝ ↦ |M| * t ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Nat.ne_of_gt hr] using
      ((continuousAt_pow 0 r).tendsto.mono_left nhdsWithin_le_nhds).const_mul |M|
  filter_upwards [hM, (Metric.tendsto_nhds.mp ht0) ε hε, self_mem_nhdsWithin] with t htM htε htpos
  rw [Set.mem_Ioi] at htpos
  have htk : 0 < t ^ k := pow_pos htpos k; have htr : 0 < t ^ r := pow_pos htpos r
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htk]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_add, abs_of_pos (mul_pos htk htr)] at htM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg M) htr.le)] at htε
  refine lt_of_le_of_lt ((div_le_iff₀ htk).mpr ?_) htε
  calc |g t| ≤ |M| * (t ^ k * t ^ r) :=
        htM.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
    _ = |M| * t ^ r * t ^ k := by ring

namespace KineticSystem

section Bootstrap

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

omit [NeZero N] in
private lemma exp_mul_drift_decomp (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    {n : ℝ → Fin N → ℝ} (t : ℝ) (l : Fin N) :
    Real.exp (E l) * S.drift (n t) l =
      (∑ j : Fin N, S.linearizationMatrix E l j * relDev E n t j) +
        Real.exp (E l) * ∑ R ∈ S.reducedReactions.filter (fun R ↦ R l ≠ 0),
          (R l : ℝ) * (S.reactionFlux R (fun i ↦ Real.exp (-E i) * (1 + relDev E n t i)) +
            S.rate R * energyWeight R E * ∑ k ∈ reactionDomain R, (R k : ℝ) * relDev E n t k) := by
  have hflux_eq := congrFun (S.fluxDrift_eq_drift hdb.isBidirectional (n t)).symm l
  have hn_eq : n t = fun i ↦ Real.exp (-E i) * (1 + relDev E n t i) :=
    funext fun i ↦ (exp_neg_mul_one_add_relDev E n t i).symm
  rw [hflux_eq, fluxDrift_apply]
  have hfilt : ∑ R ∈ S.reducedReactions, (R l : ℝ) * S.reactionFlux R (n t) =
      ∑ R ∈ S.reducedReactions.filter (fun R ↦ R l ≠ 0), (R l : ℝ) * S.reactionFlux R (n t) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun R hR hnot ↦ by
      rw [Finset.mem_filter] at hnot; push Not at hnot; simp [hnot hR]).symm
  have hlin : ∑ j : Fin N, S.linearizationMatrix E l j * relDev E n t j =
      -Real.exp (E l) * ∑ R ∈ S.reducedReactions.filter (fun R ↦ R l ≠ 0),
        (R l : ℝ) * (S.rate R * energyWeight R E *
          ∑ k ∈ reactionDomain R, (R k : ℝ) * relDev E n t k) := by
    simp only [linearizationMatrix_def]
    have h1 : ∑ j : Fin N, (-Real.exp (E l) * ∑ R ∈ S.reducedReactions,
          (R j : ℝ) * (R l : ℝ) * S.rate R * energyWeight R E) * relDev E n t j =
        -Real.exp (E l) * ∑ j : Fin N, ∑ R ∈ S.reducedReactions,
          (R j : ℝ) * (R l : ℝ) * S.rate R * energyWeight R E * relDev E n t j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, Finset.sum_mul]
    rw [h1, Finset.sum_comm]; congr 1
    rw [(Finset.sum_subset (s₁ := S.reducedReactions.filter fun R ↦ R l ≠ 0)
      (Finset.filter_subset _ _) fun R hR hnot ↦ by
        rw [Finset.mem_filter] at hnot; push Not at hnot; simp [hnot hR]).symm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hdom : ∑ y : Fin N, (R y : ℝ) * relDev E n t y =
        ∑ k ∈ reactionDomain R, (R k : ℝ) * relDev E n t k :=
      (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
        rw [mem_reactionDomain, not_not] at hy; simp [hy]).symm
    rw [← hdom, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfilt, hlin]; conv_lhs => rw [hn_eq]
  rw [neg_mul, ← mul_neg, ← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma relDev_eventually_abs_le_one {E : Fin N → ℝ} {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) (hn0 : n 0 = fun i ↦ Real.exp (-E i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin N, |relDev E n t i| ≤ 1 := by
  rw [isSignallingSolution_def] at hn; rw [eventually_all]; intro i
  have hcont : ContinuousWithinAt (fun t ↦ relDev E n t i) (Set.Ici 0) 0 :=
    (continuousWithinAt_const.mul
      (((continuous_apply i).comp_continuousOn hn.1) 0 (le_refl 0))).sub continuousWithinAt_const
  have h0 : relDev E n 0 i = 0 := by simp [relDev_def, hn0, ← Real.exp_add]
  have htend : Tendsto (fun t ↦ relDev E n t i) (𝓝[>] 0) (𝓝 0) := by
    have ht1 := hcont.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rwa [h0] at ht1
  filter_upwards [(Metric.tendsto_nhds.mp htend) 1 zero_lt_one] with t ht
  rw [Real.dist_eq, sub_zero] at ht; exact ht.le

private theorem relDev_bootstrap_of_slope (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) (c : ℝ) {f : ℝ → ℝ}
    (hf_slope : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) :
    ∀ m : ℕ, (∀ k : Fin N, (m : ℕ∞) ≤ S.networkGraph.edist 0 k →
        (fun t ↦ relDev E n t k) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1)) ∧
      (∀ l ∈ S.distLayer m, Tendsto (fun t ↦ relDev E n t l / t ^ (m + 1)) (𝓝[>] (0 : ℝ))
        (𝓝 (c * S.responseCoeff E m l))) := by
  have hle1 := S.relDev_eventually_abs_le_one hn hn0; rw [isSignallingSolution_def] at hn
  have hsig_lim :
      Tendsto (fun t ↦ relDev E n t 0 / t ^ 1) (𝓝[>] (0 : ℝ)) (𝓝 (c * Real.exp (E 0))) := by
    have hev : (fun t ↦ relDev E n t 0 / t ^ 1) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ ((f t - f 0) / t) * Real.exp (E 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht; rw [pow_one, relDev_def, hn.2.1 t ht.le, hf0]
      have h1 : Real.exp (E 0) * Real.exp (-E 0) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← h1]; ring
    exact (hf_slope.mul_const (Real.exp (E 0))).congr' hev.symm
  have hdrift0 : ∀ l : Fin N, S.drift (n 0) l = 0 := fun l ↦ by
    rw [← S.fluxDrift_eq_drift hdb.isBidirectional, hn0, fluxDrift_apply]
    exact Finset.sum_eq_zero fun R hR ↦ by
      rw [S.reactionFlux_exp_neg_eq_zero hdb.isBidirectional hE hR, mul_zero]
  have hu_cont : ∀ l : Fin N, ContinuousOn (fun t ↦ relDev E n t l) (Set.Ici 0) := fun l ↦
    (continuousOn_const.mul ((continuous_apply l).comp_continuousOn hn.1)).sub continuousOn_const
  have hu_zero : ∀ l : Fin N, relDev E n 0 l = 0 := fun l ↦ by
    simp [relDev_def, hn0, ← Real.exp_add]
  have hu_deriv : ∀ l : Fin N, l ≠ 0 → ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ relDev E n s l) (Real.exp (E l) * S.drift (n t) l) (Set.Ici 0) t :=
    fun l hl t ht ↦ ((hn.2.2 l hl t ht).const_mul (Real.exp (E l))).sub_const 1
  intro m; induction m with
  | zero =>
    refine ⟨fun k _ ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases hk : k = 0
      · subst hk; exact isBigO_of_tendsto_div hsig_lim
      · have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hu_deriv k hk 0 le_rfl)
        rw [hdrift0 k, mul_zero] at h1
        have hd0 : Tendsto (slope (fun s ↦ relDev E n s k) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
        have hev : (fun t ↦ relDev E n t k / t ^ 1) =ᶠ[𝓝[>] (0 : ℝ)]
            slope (fun s ↦ relDev E n s k) 0 := by
          filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, hu_zero k]
        exact isBigO_of_tendsto_div (hd0.congr' hev.symm)
    · rw [distLayer_zero, Finset.mem_singleton] at hl; subst hl
      simpa [responseCoeff_zero] using hsig_lim
  | succ m ih =>
    rcases ih with ⟨ihA, ihB⟩
    have hrem_bigO : ∀ {l : Fin N}, ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 l →
        (fun t ↦ Real.exp (E l) * ∑ R ∈ S.reducedReactions.filter (fun R ↦ R l ≠ 0),
          (R l : ℝ) * (S.reactionFlux R (fun i ↦ Real.exp (-E i) * (1 + relDev E n t i)) +
            S.rate R * energyWeight R E * ∑ k ∈ reactionDomain R, (R k : ℝ) * relDev E n t k))
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ ((m + 1) + (m + 1)) := fun hl ↦ by
      refine IsBigO.const_mul_left (isBigO_finset_sum fun R hR ↦ ?_) _
      rw [Finset.mem_filter] at hR; refine IsBigO.const_mul_left ?_ _
      have hdom_O : (fun t ↦ ∑ k ∈ reactionDomain R, |relDev E n t k|)
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1) :=
        isBigO_finset_sum fun k hk ↦ (ihA k (S.edist_ge_of_succ_le_of_reaction hl
          (S.reducedReactions_subset hR.1) hR.2 (mem_reactionDomain.mp hk))).abs_left
      have hsq_O : (fun t ↦ (∑ k ∈ reactionDomain R, |relDev E n t k|) ^ 2)
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ ((m + 1) + (m + 1)) := by
        convert hdom_O.pow 2 using 1; ext t; rw [pow_add]; ring
      refine (IsBigOWith.isBigO (c := S.fluxRemainderConst E R) ?_).trans hsq_O
      rw [isBigOWith_iff]; filter_upwards [hle1] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (∑ k ∈ reactionDomain R, |relDev E n t k|))]
      exact S.reactionFlux_linear_approx_bound hdb hE hR.1 fun i _ ↦ ht i
    have hA_succ : ∀ l : Fin N, ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 l →
        (fun t ↦ relDev E n t l) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 2) := fun l hl ↦ by
      have hl_ne : l ≠ 0 := by rintro rfl; simp at hl
      have hlin_O : (fun t ↦ ∑ j : Fin N, S.linearizationMatrix E l j * relDev E n t j)
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1) := isBigO_finset_sum fun j _ ↦ by
        rcases lt_or_ge (S.networkGraph.edist 0 j) (m : ℕ∞) with hjlt | hjge
        · rw [S.linearizationMatrix_eq_zero_of_edist_lt E hl hjlt]
          simpa using (isBigO_zero (fun t : ℝ ↦ t ^ (m + 1)) (𝓝[>] (0 : ℝ)))
        · exact (ihA j hjge).const_mul_left _
      have hg'_O : (fun t ↦ Real.exp (E l) * S.drift (n t) l)
          =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1) := by
        rw [show (fun t ↦ Real.exp (E l) * S.drift (n t) l) = _ from
          funext fun t ↦ S.exp_mul_drift_decomp hdb t l]
        exact hlin_O.add
          (isBigO_of_tendsto_div (tendsto_div_pow_zero_of_isBigO (by omega) (hrem_bigO hl)))
      exact isBigO_pow_succ_of_hasDerivWithinAt (by omega : 1 ≤ m + 1)
        (hu_zero l) (by rw [hdrift0 l, mul_zero]) (hu_cont l) (hu_deriv l hl_ne) hg'_O
    refine ⟨hA_succ, fun l hl ↦ ?_⟩
    have hled : ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 l := by rw [S.mem_distLayer_iff.mp hl]
    have hl_ne : l ≠ 0 := by rintro rfl; simp at hled
    have hrem_tend := tendsto_div_pow_zero_of_isBigO (by omega : 1 ≤ m + 1) (hrem_bigO hled)
    have hlin_tend : Tendsto (fun t ↦
        (∑ j : Fin N, S.linearizationMatrix E l j * relDev E n t j) / t ^ (m + 1)) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j ∈ S.distLayer m, S.linearizationMatrix E l j * (c * S.responseCoeff E m j))) := by
      rw [show ∑ j ∈ S.distLayer m, S.linearizationMatrix E l j * (c * S.responseCoeff E m j) =
          ∑ j : Fin N, if j ∈ S.distLayer m then
            S.linearizationMatrix E l j * (c * S.responseCoeff E m j) else 0 from by
        rw [Finset.sum_ite_mem, Finset.univ_inter]]
      rw [show (fun t ↦ (∑ j : Fin N, S.linearizationMatrix E l j * relDev E n t j) / t ^ (m + 1)) =
          fun t ↦ ∑ j : Fin N, S.linearizationMatrix E l j * (relDev E n t j / t ^ (m + 1)) from
        funext fun t ↦ by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
      by_cases hjm : j ∈ S.distLayer m
      · rw [ite_eq_left hjm]; exact (ihB j hjm).const_mul _
      · rw [ite_eq_right hjm]
        rcases lt_or_ge (S.networkGraph.edist 0 j) (m : ℕ∞) with hjlt | hjge
        · simp [S.linearizationMatrix_eq_zero_of_edist_lt E hled hjlt]
        · have hjge' : ((m + 1 : ℕ) : ℕ∞) ≤ S.networkGraph.edist 0 j := by
            have hne : S.networkGraph.edist 0 j ≠ (m : ℕ∞) := fun he ↦
              hjm (S.mem_distLayer_iff.mpr he)
            cases hjed : S.networkGraph.edist 0 j with
            | top => exact le_top
            | coe d =>
              rw [hjed] at hjge hne
              exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_ne
                (by exact_mod_cast hjge) (fun h ↦ hne (by exact_mod_cast h.symm)))
          simpa using (tendsto_div_pow_zero_of_isBigO (by omega : 1 ≤ 1)
            (hA_succ j hjge')).const_mul (S.linearizationMatrix E l j)
    have hg'_tend : Tendsto (fun t ↦ (Real.exp (E l) * S.drift (n t) l) / t ^ (m + 1))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j ∈ S.distLayer m,
          S.linearizationMatrix E l j * (c * S.responseCoeff E m j))) := by
      rw [show (fun t ↦ (Real.exp (E l) * S.drift (n t) l) / t ^ (m + 1)) = _ from
        funext fun t ↦ by rw [S.exp_mul_drift_decomp hdb t l, add_div]]
      simpa using hlin_tend.add hrem_tend
    have hfin := tendsto_div_pow_succ_of_hasDerivWithinAt (by omega : 1 ≤ m + 1)
      (hu_zero l) (by rw [hdrift0 l, mul_zero]) (hu_cont l) (hu_deriv l hl_ne) hg'_tend
    rwa [← show (∑ j ∈ S.distLayer m,
          S.linearizationMatrix E l j * (c * S.responseCoeff E m j)) / ((m + 2 : ℕ) : ℝ) =
        c * S.responseCoeff E (m + 1) l from by
      rw [responseCoeff_succ, one_div_mul_eq_div, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Short-time upper bound $(A_m)$ for general initial signal slope $c$. -/
theorem relDev_isBigO_pow_of_slope (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) (c : ℝ) {f : ℝ → ℝ}
    (hf_slope : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {m : ℕ} {k : Fin N}
    (hk : (m : ℕ∞) ≤ S.networkGraph.edist 0 k) :
    (fun t ↦ relDev E n t k) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1) :=
  (S.relDev_bootstrap_of_slope hdb hE c hf_slope hf0 hn hn0 m).1 k hk

/-- Short-time asymptotic formula $(B_m)$ for general initial signal slope $c$:
$(e^{E(\ell)} n_\ell(t) - 1) / t^{m+1} \to c \cdot c_{m, \ell}(\mathcal{K}, E)$ as $t \to 0^+$. -/
theorem tendsto_relDev_div_pow_of_slope (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) (c : ℝ) {f : ℝ → ℝ}
    (hf_slope : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {m : ℕ} {l : Fin N} (hl : l ∈ S.distLayer m) :
    Tendsto (fun t ↦ relDev E n t l / t ^ (m + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (c * S.responseCoeff E m l)) :=
  (S.relDev_bootstrap_of_slope hdb hE c hf_slope hf0 hn hn0 m).2 l hl

/-- Whenever $p \in S_L$ has $c_{L, p}(\mathcal{K}, E) \neq 0$ and the signal has nonzero initial
slope $c \neq 0$, $n_p(t)$ deviates from $e^{-E(p)}$ on $(0, T]$ for every $T > 0$. -/
theorem exists_response_of_responseCoeff_ne_zero_of_slope (hdb : S.SatisfiesDetailedBalance)
    {E : Fin N → ℝ} (hE : S.IsEnergy E) {c : ℝ} (hc0 : c ≠ 0) {f : ℝ → ℝ}
    (hf_slope : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {L : ℕ} {p : Fin N} (hp : p ∈ S.distLayer L)
    (hc : S.responseCoeff E L p ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Ioc 0 T, n t p ≠ Real.exp (-E p) := by
  have hev_ne := (S.tendsto_relDev_div_pow_of_slope hdb hE c hf_slope hf0 hn hn0 hp).eventually_ne
    (mul_ne_zero hc0 hc)
  have hev_Ioc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) T := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hT] with t ht htpos; exact ⟨htpos, ht.le⟩
  obtain ⟨t, htIoc, htne⟩ := (hev_Ioc.and hev_ne).exists
  exact ⟨t, htIoc, fun heq ↦ htne (by simp [relDev_def, heq, ← Real.exp_add])⟩

/-- Short-time upper bound $(A_m)$: every species at graph distance $\ge m$ from `0` has relative
deviation $O(t^{m+1})$ as $t \to 0^+$. -/
theorem relDev_isBigO_pow (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ} (hE : S.IsEnergy E)
    {f : ℝ → ℝ} (hf : IsAdmissibleSignal f) (hf0 : f 0 = Real.exp (-E 0))
    {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {m : ℕ} {k : Fin N}
    (hk : (m : ℕ∞) ≤ S.networkGraph.edist 0 k) :
    (fun t ↦ relDev E n t k) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (m + 1) :=
  S.relDev_isBigO_pow_of_slope hdb hE 1 ((isAdmissibleSignal_def f).mp hf).2 hf0 hn hn0 hk

/-- Short-time asymptotic formula $(B_m)$: every species $\ell \in S_m$ satisfies
$(e^{E(\ell)} n_\ell(t) - 1) / t^{m+1} \to c_{m, \ell}(\mathcal{K}, E)$ as $t \to 0^+$. -/
theorem tendsto_relDev_div_pow (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) {f : ℝ → ℝ} (hf : IsAdmissibleSignal f) (hf0 : f 0 = Real.exp (-E 0))
    {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {m : ℕ} {l : Fin N} (hl : l ∈ S.distLayer m) :
    Tendsto (fun t ↦ relDev E n t l / t ^ (m + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (S.responseCoeff E m l)) := by
  simpa using S.tendsto_relDev_div_pow_of_slope hdb hE 1
    ((isAdmissibleSignal_def f).mp hf).2 hf0 hn hn0 hl

/-- Whenever $p \in S_L$ has a nonzero leading Taylor coefficient $c_{L, p}(\mathcal{K}, E) \neq 0$,
the signalling trajectory $n_p(t)$ deviates from $e^{-E(p)}$ on $(0, T]$ for every $T > 0$. -/
theorem exists_response_of_responseCoeff_ne_zero (hdb : S.SatisfiesDetailedBalance)
    {E : Fin N → ℝ} (hE : S.IsEnergy E) {f : ℝ → ℝ} (hf : IsAdmissibleSignal f)
    (hf0 : f 0 = Real.exp (-E 0)) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E i)) {L : ℕ} {p : Fin N} (hp : p ∈ S.distLayer L)
    (hc : S.responseCoeff E L p ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Ioc 0 T, n t p ≠ Real.exp (-E p) :=
  S.exists_response_of_responseCoeff_ne_zero_of_slope hdb hE one_ne_zero
    ((isAdmissibleSignal_def f).mp hf).2 hf0 hn hn0 hp hc hT

end Bootstrap
end KineticSystem

/-! ## Section 4: Multilinear Nonvanishing and Theorem 3.2 -/

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  have h1 := Finset.prod_one_add (f := fun _ : α ↦ (-1 : ℝ)) A
  have h2 : ∑ U ∈ A.powerset, ∏ _i ∈ U, (-1 : ℝ) = ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.prod_const _
  rw [← h2, ← h1]
  by_cases hA : A = ∅
  · subst hA; simp
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    rw [ite_eq_right hA]; exact Finset.prod_eq_zero ha (by norm_num)

/-- Inclusion-exclusion multilinear nonvanishing principle: if a multilinear polynomial
$f(x) = \sum_{T \subseteq \{0, \dots, k-1\}} a_T \prod_{i \in T} x_i$ has nonzero top coefficient
$a_{\mathrm{univ}} \neq 0$, then for every $h > 0$, $f$ does not vanish identically on the corners
$\{0, h\}^k$. -/
theorem exists_corner_ne_zero_of_multilinear {k : ℕ} {a : Finset (Fin k) → ℝ}
    {f : (Fin k → ℝ) → ℝ} (hf : ∀ x, f x = ∑ T : Finset (Fin k), a T * ∏ i ∈ T, x i)
    (ha : a Finset.univ ≠ 0) {h : ℝ} (hh : 0 < h) :
    ∃ S : Finset (Fin k), f (fun i ↦ if i ∈ S then h else 0) ≠ 0 := by
  by_contra hall; push Not at hall
  have hsum_zero : ∑ S : Finset (Fin k),
      (-1 : ℝ) ^ S.card * f (fun i ↦ if i ∈ S then h else 0) = 0 :=
    Finset.sum_eq_zero fun S _ ↦ by rw [hall S, mul_zero]
  have hsum_eval : ∑ S : Finset (Fin k),
      (-1 : ℝ) ^ S.card * f (fun i ↦ if i ∈ S then h else 0) =
      (-1 : ℝ) ^ k * h ^ k * a Finset.univ := by
    simp_rw [hf, Finset.mul_sum]; rw [Finset.sum_comm]
    have hprod_eval : ∀ (T S : Finset (Fin k)),
        ∏ i ∈ T, (if i ∈ S then h else 0) = if T ⊆ S then h ^ T.card else 0 := fun T S ↦ by
      by_cases hTS : T ⊆ S
      · rw [ite_eq_left hTS, Finset.prod_congr rfl fun i hi ↦ ite_eq_left (hTS hi),
          Finset.prod_const]
      · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hTS
        rw [ite_eq_right hTS]; exact Finset.prod_eq_zero hiT (ite_eq_right hiS)
    have hinner : ∀ T : Finset (Fin k),
        (∑ S : Finset (Fin k), (-1 : ℝ) ^ S.card * (a T * ∏ i ∈ T, if i ∈ S then h else 0)) =
        if T = Finset.univ then (-1 : ℝ) ^ k * h ^ k * a Finset.univ else 0 := fun T ↦ by
      have hrew : (∑ S : Finset (Fin k), (-1 : ℝ) ^ S.card *
            (a T * ∏ i ∈ T, if i ∈ S then h else 0)) =
          a T * h ^ T.card * ∑ S ∈ Finset.univ.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ S.card := by
        simp_rw [hprod_eval]; rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun S _ ↦ by by_cases hTS : T ⊆ S <;> simp [hTS]; ring
      have hbij : ∑ S ∈ Finset.univ.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ S.card =
          (-1 : ℝ) ^ T.card * ∑ U ∈ (Finset.univ \ T).powerset, (-1 : ℝ) ^ U.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_bij (fun S _ ↦ S \ T)
          (fun _ _ ↦ Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl))
          (fun _ hS₁ _ hS₂ heq ↦ by
            rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
              ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq])
          (fun U hU ↦ ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
            Finset.union_sdiff_cancel_left
              (Disjoint.mono_left (Finset.mem_powerset.mp hU) Finset.sdiff_disjoint).symm⟩)
          (fun _ hS ↦ by
            rw [← pow_add, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2])
      rw [hrew, hbij, sum_powerset_neg_one_pow]
      by_cases hTu : T = Finset.univ
      · subst hTu; simp only [Finset.sdiff_self, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
        ring
      · have hne : Finset.univ \ T ≠ ∅ := fun hemp ↦ hTu
          (Finset.Subset.antisymm (Finset.subset_univ T) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        simp [hTu, hne]
    simp_rw [hinner]; simp
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero k hh.ne')) ha
    (hsum_eval.symm.trans hsum_zero)

namespace KineticSystem

section ReactionTheorem

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

private lemma exists_shortest_layer_chain (hbi : S.IsBidirectional) {p : Fin N}
    (hconn : S.networkGraph.Reachable 0 p) :
    let L := S.networkGraph.dist 0 p
    ∃ (jpi : Fin (L + 1) → Fin N) (Rbar : Fin L → Fin N → ℤ),
      jpi 0 = 0 ∧ jpi (Fin.last L) = p ∧
      (∀ k : Fin (L + 1), jpi k ∈ S.distLayer k.1) ∧
      (∀ k : Fin L, Rbar k ∈ S.layerReactions k.1 ∧
        Rbar k (jpi k.castSucc) * Rbar k (jpi k.succ) ≠ 0) := by
  classical
  dsimp only
  set L := S.networkGraph.dist 0 p with hLdef
  obtain ⟨w, _, hwlen⟩ := hconn.exists_path_of_dist; rw [← hLdef] at hwlen
  let jpi : Fin (L + 1) → Fin N := fun k ↦ w.getVert k.1
  have hadj : ∀ k : Fin L, S.networkGraph.Adj (jpi k.castSucc) (jpi k.succ) := fun k ↦
    w.adj_getVert_succ (hwlen.symm ▸ k.2)
  have hstep : ∀ d m : ℕ, m + d ≤ L →
      S.networkGraph.edist (w.getVert m) (w.getVert (m + d)) ≤ (d : ℕ∞) := fun d ↦ by
    induction d with
    | zero => intro m _; simp
    | succ d ih =>
      intro m hm
      have h1 : S.networkGraph.edist (w.getVert m) (w.getVert (m + 1)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (w.adj_getVert_succ (hwlen.symm ▸ (by omega)))
      calc S.networkGraph.edist (w.getVert m) (w.getVert (m + (d + 1)))
          ≤ S.networkGraph.edist (w.getVert m) (w.getVert (m + 1)) +
              S.networkGraph.edist (w.getVert (m + 1)) (w.getVert (m + 1 + d)) := by
            rw [show m + (d + 1) = m + 1 + d by omega]; exact SimpleGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := by rw [h1]; exact add_le_add_right (ih (m + 1) (by omega)) 1
        _ = ((d + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have htail_m : ∀ m : ℕ, m ≤ L → S.networkGraph.edist (w.getVert m) p ≤ ((L - m : ℕ) : ℕ∞) := by
    intro m hm
    have hweq : w.getVert (m + (L - m)) = p := by
      rw [Nat.add_sub_cancel' hm, ← hwlen, w.getVert_length]
    have h := hstep (L - m) m (by omega); rwa [hweq] at h
  have hjpi_layer : ∀ k : Fin (L + 1), jpi k ∈ S.distLayer k.1 := fun k ↦ by
    rw [mem_distLayer_iff]
    have hkL : k.1 ≤ L := Nat.le_of_lt_succ k.2
    have hup : S.networkGraph.edist 0 (jpi k) ≤ (k.1 : ℕ∞) := by
      simpa [jpi, w.getVert_zero] using hstep k.1 0 (by omega)
    have htri : (L : ℕ∞) ≤ S.networkGraph.edist 0 (jpi k) + ((L - k.1 : ℕ) : ℕ∞) :=
      hconn.coe_dist_eq_edist.trans_le
        (SimpleGraph.edist_triangle.trans (add_le_add_right (htail_m k.1 hkL) _))
    refine le_antisymm hup ?_
    cases hed : S.networkGraph.edist 0 (jpi k) with
    | top => exact le_top
    | coe d =>
      rw [hed] at htri
      have hnat : L ≤ d + (L - k.1) := by exact_mod_cast htri
      exact_mod_cast (by omega : k.1 ≤ d)
  have hexR : ∀ k : Fin L, ∃ R ∈ S.layerReactions k.1, R (jpi k.castSucc) * R (jpi k.succ) ≠ 0 := by
    intro k
    rcases (S.networkGraph_adj_iff _ _).mp (hadj k) with ⟨_, R, hR, hmul⟩
    rcases S.mem_reducedReactions_or_neg_mem hbi hR with hred | hneg
    · exact ⟨R, S.mem_layerReactions_iff.mpr ⟨hred, jpi k.succ,
        by simpa [Fin.val_succ] using hjpi_layer k.succ, jpi k.castSucc,
        hjpi_layer k.castSucc, by rwa [mul_comm]⟩, hmul⟩
    · exact ⟨-R, S.mem_layerReactions_iff.mpr ⟨hneg, jpi k.succ,
        by simpa [Fin.val_succ] using hjpi_layer k.succ, jpi k.castSucc,
        hjpi_layer k.castSucc, by simpa [Pi.neg_apply, neg_mul_neg, mul_comm] using hmul⟩,
        by simpa [Pi.neg_apply, neg_mul_neg] using hmul⟩
  choose Rbar hRbar_mem hRbar_mul using hexR
  refine ⟨jpi, Rbar, w.getVert_zero, ?_, hjpi_layer, fun k ↦ ⟨hRbar_mem k, hRbar_mul k⟩⟩
  change w.getVert L = p; rw [← hwlen]; exact w.getVert_length

private lemma exp_path_sum_ne_zero_perturb {L : ℕ} (hL : 0 < L) (E : Fin N → ℝ) {p : Fin N}
    {jpi : Fin (L + 1) → Fin N} {Rbar : Fin L → Fin N → ℤ}
    (hjpi_zero : jpi 0 = 0) (hjpi_last : jpi (Fin.last L) = p)
    (hjpi_layer : ∀ k : Fin (L + 1), jpi k ∈ S.distLayer k.1)
    (hRbar_mul : ∀ k : Fin L, Rbar k (jpi k.castSucc) * Rbar k (jpi k.succ) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ Ebar : Fin N → ℝ,
      Ebar 0 = E 0 ∧ Ebar p = E p ∧
      (∀ i : Fin N, E i ≤ Ebar i ∧ Ebar i ≤ E i + Real.log (1 + η)) ∧
      (∑ seq ∈ S.layerPaths L p,
        Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) *
          ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ))) ≠ 0 := by
  classical
  have hjpi_inj : Function.Injective jpi := fun a b hab ↦ by
    have ha := S.mem_distLayer_iff.mp (hjpi_layer a)
    have hb := S.mem_distLayer_iff.mp (hjpi_layer b)
    rw [hab] at ha; exact Fin.ext (Nat.cast_injective (ha.symm.trans hb))
  have hjpi_mem_paths : jpi ∈ S.layerPaths L p :=
    S.mem_layerPaths_iff.mpr ⟨hjpi_zero, hjpi_last, fun k ↦ hjpi_layer k.castSucc⟩
  let m : ℕ := L - 1
  let mid : Fin m → Fin N := fun r ↦ jpi ⟨r.1 + 1, by omega⟩
  have hmid_inj : Function.Injective mid := fun r₁ r₂ h ↦ by
    have hv : r₁.1 + 1 = r₂.1 + 1 := congrArg Fin.val (hjpi_inj h)
    exact Fin.ext (by omega)
  let hitSet : (Fin (L + 1) → Fin N) → Finset (Fin m) :=
    fun seq ↦ Finset.univ.filter fun r ↦ seq ⟨r.1 + 1, by omega⟩ = mid r
  let Epert : (Fin m → ℝ) → Fin N → ℝ := fun u i ↦
    E i + ∑ r : Fin m, if mid r = i then Real.log (1 + u r) else 0
  have hEpert_not : ∀ (u : Fin m → ℝ) (i : Fin N), (∀ r : Fin m, mid r ≠ i) →
      Epert u i = E i := fun u i h ↦ by
    simp [Epert, Finset.sum_eq_zero fun r _ ↦ ite_eq_right (h r)]
  have hmid_ne_zero : ∀ r : Fin m, mid r ≠ 0 := fun r h ↦ by
    have := congrArg Fin.val (hjpi_inj (h.trans hjpi_zero.symm)); simp at this
  have hmid_ne_p : ∀ r : Fin m, mid r ≠ p := fun r h ↦ by
    have := congrArg Fin.val (hjpi_inj (h.trans hjpi_last.symm)); simp at this; omega
  have hEpert_seq_exp : ∀ (u : Fin m → ℝ), (∀ r, -1 < u r) → ∀ seq ∈ S.layerPaths L p,
      Real.exp (∑ k : Fin (L + 1), Epert u (seq k)) =
        Real.exp (∑ k : Fin (L + 1), E (seq k)) * ∏ r ∈ hitSet seq, (1 + u r) := by
    intro u hu seq hseq; rw [S.mem_layerPaths_iff] at hseq
    have hdiff : ∑ k : Fin (L + 1), Epert u (seq k) =
        (∑ k : Fin (L + 1), E (seq k)) + ∑ r ∈ hitSet seq, Real.log (1 + u r) := by
      simp_rw [Epert, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hiff : ∀ k : Fin (L + 1),
          (mid r = seq k) ↔ (k = ⟨r.1 + 1, by omega⟩ ∧ seq ⟨r.1 + 1, by omega⟩ = mid r) := by
        intro k; refine ⟨fun hr ↦ ?_, fun ⟨hke, hse⟩ ↦ hke ▸ hse.symm⟩
        have hked : S.networkGraph.edist 0 (seq k) = (k.1 : ℕ∞) := by
          by_cases hkL : k.1 = L
          · rw [show k = Fin.last L from Fin.ext hkL, hseq.2.1]
            simpa [hjpi_last] using S.mem_distLayer_iff.mp (hjpi_layer (Fin.last L))
          · exact S.mem_distLayer_iff.mp (hseq.2.2 ⟨k.1, by omega⟩)
        have hred := S.mem_distLayer_iff.mp (hjpi_layer ⟨r.1 + 1, by omega⟩)
        have hkeq : k = ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (Nat.cast_injective (hked.symm.trans (hr ▸ hred)))
        exact ⟨hkeq, hkeq ▸ hr.symm⟩
      rw [Finset.sum_eq_single (⟨r.1 + 1, by omega⟩ : Fin (L + 1))
        (fun k _ hne ↦ ite_eq_right fun h ↦ hne ((hiff k).mp h).1)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hs : seq ⟨r.1 + 1, by omega⟩ = mid r
      · rw [ite_eq_left hs.symm, ite_eq_left hs]
      · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs]
    rw [hdiff, Real.exp_add]; congr 1; rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun r _ ↦ Real.exp_log (by linarith [hu r])
  let w0 : (Fin (L + 1) → Fin N) → ℝ := fun seq ↦
    Real.exp (∑ k : Fin (L + 1), E (seq k)) *
      ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ))
  let poly : (Fin m → ℝ) → ℝ := fun u ↦
    ∑ T : Finset (Fin m), (∑ seq ∈ S.layerPaths L p with T ⊆ hitSet seq, w0 seq) * ∏ r ∈ T, u r
  have hpoly_eq : ∀ u : Fin m → ℝ, (∀ r, -1 < u r) →
      (∑ seq ∈ S.layerPaths L p, Real.exp (∑ k : Fin (L + 1), Epert u (seq k)) *
        ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ))) = poly u := by
    intro u hu
    calc ∑ seq ∈ S.layerPaths L p, Real.exp (∑ k : Fin (L + 1), Epert u (seq k)) *
            ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ))
        = ∑ seq ∈ S.layerPaths L p, ∑ T : Finset (Fin m),
            (if T ⊆ hitSet seq then w0 seq * ∏ r ∈ T, u r else 0) :=
          Finset.sum_congr rfl fun seq hseq ↦ by
            rw [hEpert_seq_exp u hu seq hseq, show Real.exp (∑ k, E (seq k)) *
                (∏ r ∈ hitSet seq, (1 + u r)) * _ = w0 seq * ∏ r ∈ hitSet seq, (1 + u r) by ring,
              Finset.prod_one_add, Finset.mul_sum, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext T; simp [Finset.mem_powerset]) fun _ _ ↦ rfl
      _ = poly u := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
  have htop_set : (S.layerPaths L p).filter (fun seq ↦ Finset.univ ⊆ hitSet seq) = {jpi} := by
    ext seq; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hseq, huniv⟩ ↦ ?_, fun h ↦ h ▸ ⟨hjpi_mem_paths, fun r _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    rw [S.mem_layerPaths_iff] at hseq; funext k
    by_cases hk0 : k.1 = 0
    · rw [show k = 0 from Fin.ext hk0, hseq.1, hjpi_zero]
    · by_cases hkL : k.1 = L
      · rw [show k = Fin.last L from Fin.ext hkL, hseq.2.1, hjpi_last]
      · let r : Fin m := ⟨k.1 - 1, by omega⟩
        have hr := (Finset.mem_filter.mp (huniv (Finset.mem_univ r))).2
        have hke : (⟨r.1 + 1, by omega⟩ : Fin (L + 1)) = k := Fin.ext (by dsimp [r]; omega)
        simpa [hke, mid] using hr
  have htop_ne : (∑ seq ∈ S.layerPaths L p with Finset.univ ⊆ hitSet seq, w0 seq) ≠ 0 := by
    rw [htop_set, Finset.sum_singleton]
    refine mul_ne_zero (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    simpa [Int.cast_mul] using (Int.cast_ne_zero (α := ℝ)).mpr (hRbar_mul k)
  obtain ⟨U, hUne⟩ := exists_corner_ne_zero_of_multilinear (f := poly) (fun _ ↦ rfl) htop_ne hη
  let u : Fin m → ℝ := fun r ↦ if r ∈ U then η else 0
  have hu_nn : ∀ r, 0 ≤ u r := fun r ↦ by by_cases hr : r ∈ U <;> simp [u, hr, hη.le]
  have hu_le : ∀ r, u r ≤ η := fun r ↦ by by_cases hr : r ∈ U <;> simp [u, hr, hη.le]
  refine ⟨Epert u, hEpert_not u 0 hmid_ne_zero, hEpert_not u p hmid_ne_p, fun i ↦ ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ r : Fin m, if mid r = i then Real.log (1 + u r) else 0 :=
      Finset.sum_nonneg fun r _ ↦ by
        split_ifs <;> [exact Real.log_nonneg (by linarith [hu_nn r]); exact le_rfl]
    have hsum_le : (∑ r : Fin m, if mid r = i then Real.log (1 + u r) else 0) ≤
        Real.log (1 + η) := by
      by_cases hi : ∃ r : Fin m, mid r = i
      · rcases hi with ⟨r₀, rfl⟩
        rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ ite_eq_right fun h ↦ hne (hmid_inj h))
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
        exact Real.log_le_log (by linarith [hu_nn r₀]) (by linarith [hu_le r₀])
      · push Not at hi; rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hi r)]
        exact Real.log_nonneg (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rw [hpoly_eq u (fun r ↦ by linarith [hu_nn r])]; exact hUne

private lemma responseCoeff_multilinear_perturb {L : ℕ} (hbi : S.IsBidirectional)
    {Ebar : Fin N → ℝ} {p : Fin N} (hp_layer : p ∈ S.distLayer L)
    {Rbar : Fin L → Fin N → ℤ} (hRbar_mem : ∀ k : Fin L, Rbar k ∈ S.layerReactions k.1)
    (hDelta : (∑ seq ∈ S.layerPaths L p, Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) *
      ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ))) ≠ 0)
    {h : ℝ} (hh : 0 < h) :
    ∃ (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R),
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      (∀ R ∈ S.reducedReactions, S.rate R ≤ Kbar R ∧ Kbar R ≤ S.rate R + h) ∧
      (S.withRate Kbar hKbar).responseCoeff Ebar L p ≠ 0 := by
  classical
  have hRbar_inj : Function.Injective Rbar := fun a b hab ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (S.disjoint_layerReactions fun hv ↦ hne (Fin.ext hv))
      (hRbar_mem a) (hab ▸ hRbar_mem b)
  let Kred : (Fin L → ℝ) → (Fin N → ℤ) → ℝ := fun d R ↦
    S.rate R + ∑ k : Fin L, if Rbar k = R then d k else 0
  let Kfull : (Fin L → ℝ) → (Fin N → ℤ) → ℝ := fun d R ↦
    if R ∈ S.reducedReactions then Kred d R
    else Kred d (-R) * Real.exp (∑ i : Fin N, ((-R) i : ℝ) * Ebar i)
  have hKred_pos : ∀ (d : Fin L → ℝ), (∀ k, 0 ≤ d k) → ∀ R ∈ S.reducedReactions, 0 < Kred d R :=
    fun d hd R hR ↦ add_pos_of_pos_of_nonneg (S.rate_pos R (S.reducedReactions_subset hR))
      (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl])
  have hKfull_pos : ∀ (d : Fin L → ℝ), (∀ k, 0 ≤ d k) → ∀ R ∈ S.reactions, 0 < Kfull d R := by
    intro d hd R hR
    by_cases hred : R ∈ S.reducedReactions
    · simp only [Kfull, ite_eq_left hred]; exact hKred_pos d hd R hred
    · simp only [Kfull, ite_eq_right hred]
      exact mul_pos (hKred_pos d hd (-R) ((S.mem_reducedReactions_or_neg_mem hbi hR).resolve_left
        hred)) (Real.exp_pos _)
  have hKfull_energy : ∀ (d : Fin L → ℝ) (hd : ∀ k, 0 ≤ d k),
      (S.withRate (Kfull d) (hKfull_pos d hd)).IsEnergy Ebar := fun d hd ↦ by
    rw [KineticSystem.isEnergy_iff_rate_eq _ (by simpa using hbi)]; intro R hR
    simp only [KineticSystem.withRate_rate, KineticSystem.reducedReactions_withRate] at hR ⊢
    simp only [Kfull, ite_eq_right (S.neg_not_mem_reducedReactions_of_mem hR), ite_eq_left hR,
      neg_neg]
  have hlin_layer : ∀ (d : Fin L → ℝ) (hd : ∀ k, 0 ≤ d k) (k : Fin L) (seq : Fin (L + 1) → Fin N),
      seq ∈ S.layerPaths L p →
      (S.withRate (Kfull d) (hKfull_pos d hd)).linearizationMatrix Ebar (seq k.succ)
          (seq k.castSucc) =
        -Real.exp (Ebar (seq k.succ)) *
          ((∑ R ∈ S.layerReactions k.1,
              (R (seq k.castSucc) : ℝ) * (R (seq k.succ) : ℝ) * S.rate R * energyWeight R Ebar) +
            ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ) *
              energyWeight (Rbar k) Ebar) * d k) := by
    intro d hd k seq hseq; rw [S.mem_layerPaths_iff] at hseq
    have hsucc_layer : seq k.succ ∈ S.distLayer (k.1 + 1) := by
      by_cases hkl : k.1 + 1 = L
      · rw [show k.succ = Fin.last L from Fin.ext hkl, hseq.2.1, hkl]; exact hp_layer
      · rw [show k.succ = (⟨k.1 + 1, by omega⟩ : Fin L).castSucc from Fin.ext rfl]
        exact hseq.2.2 ⟨k.1 + 1, by omega⟩
    rw [(S.withRate (Kfull d) (hKfull_pos d hd)).linearizationMatrix_eq_layerReactions Ebar
      (by simpa using hsucc_layer) (by simpa using hseq.2.2 k)]
    simp only [KineticSystem.layerReactions_withRate, KineticSystem.withRate_rate]; congr 1
    have hterm : ∀ R ∈ S.layerReactions k.1,
        (R (seq k.castSucc) : ℝ) * (R (seq k.succ) : ℝ) * Kfull d R * energyWeight R Ebar =
        (R (seq k.castSucc) : ℝ) * (R (seq k.succ) : ℝ) * S.rate R * energyWeight R Ebar +
          if R = Rbar k then
            ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ) *
              energyWeight (Rbar k) Ebar) * d k else 0 := fun R hR ↦ by
      simp only [Kfull, ite_eq_left (S.layerReactions_subset_reducedReactions k.1 hR), Kred]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right fun (hjR : Rbar j = R) ↦
        Finset.disjoint_left.mp (S.disjoint_layerReactions fun hv ↦ hjk (Fin.ext hv))
          (hRbar_mem j) (hjR ▸ hR)) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      by_cases hEq : R = Rbar k <;> simp [hEq, eq_comm]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (hRbar_mem k)]
  let baseTerm : (Fin (L + 1) → Fin N) → Fin L → ℝ := fun seq k ↦
    ∑ R ∈ S.layerReactions k.1,
      (R (seq k.castSucc) : ℝ) * (R (seq k.succ) : ℝ) * S.rate R * energyWeight R Ebar
  let linTerm : (Fin (L + 1) → Fin N) → Fin L → ℝ := fun seq k ↦
    (Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ) * energyWeight (Rbar k) Ebar
  let coeff : Finset (Fin L) → ℝ := fun T ↦
    (-1 : ℝ) ^ L / ((L + 1).factorial : ℝ) * ∑ seq ∈ S.layerPaths L p,
      Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) *
        (∏ k ∈ T, linTerm seq k) * (∏ k ∈ Finset.univ \ T, baseTerm seq k)
  let poly : (Fin L → ℝ) → ℝ := fun d ↦ ∑ T : Finset (Fin L), coeff T * ∏ k ∈ T, d k
  have hpoly_eq : ∀ (d : Fin L → ℝ) (hd : ∀ k, 0 ≤ d k),
      (S.withRate (Kfull d) (hKfull_pos d hd)).responseCoeff Ebar L p = poly d := fun d hd ↦ by
    rw [(S.withRate (Kfull d) (hKfull_pos d hd)).responseCoeff_eq_sum_paths Ebar L p]
    simp only [KineticSystem.layerPaths_withRate]
    have hpath_term : ∀ seq ∈ S.layerPaths L p,
        Real.exp (Ebar 0) * ∏ k : Fin L,
          (S.withRate (Kfull d) (hKfull_pos d hd)).linearizationMatrix Ebar (seq k.succ)
            (seq k.castSucc) =
        (-1 : ℝ) ^ L * Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) * ∑ T : Finset (Fin L),
          (∏ k ∈ T, linTerm seq k) * (∏ k ∈ Finset.univ \ T, baseTerm seq k) *
            ∏ k ∈ T, d k := fun seq hseq ↦ by
      rw [Finset.prod_congr rfl fun k _ ↦ hlin_layer d hd k seq hseq, Finset.prod_mul_distrib,
        Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hexp_sum : Real.exp (Ebar 0) * ∏ k : Fin L, Real.exp (Ebar (seq k.succ)) =
          Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) := by
        rw [← Real.exp_sum, ← Real.exp_add, Fin.sum_univ_succ, (S.mem_layerPaths_iff.mp hseq).1]
      have hprod_add : ∏ k : Fin L, (baseTerm seq k + linTerm seq k * d k) =
          ∑ T : Finset (Fin L),
            (∏ k ∈ T, linTerm seq k) * (∏ k ∈ Finset.univ \ T, baseTerm seq k) * ∏ k ∈ T, d k := by
        rw [show (∏ k : Fin L, (baseTerm seq k + linTerm seq k * d k)) =
            ∏ k : Fin L, (linTerm seq k * d k + baseTerm seq k) from
            Finset.prod_congr rfl fun _ _ ↦ add_comm _ _,
          Finset.prod_add (fun k ↦ linTerm seq k * d k) (fun k ↦ baseTerm seq k) Finset.univ,
          Finset.powerset_univ]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring
      rw [hprod_add, ← hexp_sum]; ring
    calc Real.exp (Ebar 0) / ((L + 1).factorial : ℝ) * ∑ seq ∈ S.layerPaths L p, ∏ k : Fin L,
            (S.withRate (Kfull d) (hKfull_pos d hd)).linearizationMatrix Ebar (seq k.succ)
              (seq k.castSucc)
        = (1 / ((L + 1).factorial : ℝ)) * ∑ seq ∈ S.layerPaths L p, ∑ T : Finset (Fin L),
            (-1 : ℝ) ^ L * Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) *
              ((∏ k ∈ T, linTerm seq k) * (∏ k ∈ Finset.univ \ T, baseTerm seq k) *
                ∏ k ∈ T, d k) := by
          rw [div_eq_mul_inv, mul_comm (Real.exp (Ebar 0)), mul_assoc, Finset.mul_sum, one_div]
          congr 1; exact Finset.sum_congr rfl fun seq hseq ↦ by
            rw [hpath_term seq hseq, Finset.mul_sum]
      _ = poly d := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
          dsimp only [coeff]; rw [mul_assoc, Finset.mul_sum]
          simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcoeff_univ_ne : coeff Finset.univ ≠ 0 := by
    have hrew : coeff Finset.univ =
        ((-1 : ℝ) ^ L / ((L + 1).factorial : ℝ)) * (∏ k : Fin L, energyWeight (Rbar k) Ebar) *
          ∑ seq ∈ S.layerPaths L p, Real.exp (∑ k : Fin (L + 1), Ebar (seq k)) *
            ∏ k : Fin L, ((Rbar k (seq k.castSucc) : ℝ) * (Rbar k (seq k.succ) : ℝ)) := by
      dsimp only [coeff, linTerm]
      simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]; rw [mul_assoc]; congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring
    rw [hrew]
    exact mul_ne_zero (mul_ne_zero
      (div_ne_zero (pow_ne_zero L (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (energyWeight_pos (Rbar k) Ebar).ne')) hDelta
  obtain ⟨U, hUne⟩ := exists_corner_ne_zero_of_multilinear (f := poly) (fun _ ↦ rfl)
    hcoeff_univ_ne hh
  let d : Fin L → ℝ := fun k ↦ if k ∈ U then h else 0
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by by_cases hk : k ∈ U <;> simp [d, hk, hh.le]
  have hd_le : ∀ k, d k ≤ h := fun k ↦ by by_cases hk : k ∈ U <;> simp [d, hk, hh.le]
  refine ⟨Kfull d, hKfull_pos d hd_nn, hKfull_energy d hd_nn, fun R hR ↦ ?_, ?_⟩
  · simp only [Kfull, ite_eq_left hR, Kred]
    have hsum_nn : 0 ≤ ∑ k : Fin L, if Rbar k = R then d k else 0 :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd_nn k; exact le_rfl]
    have hsum_le : (∑ k : Fin L, if Rbar k = R then d k else 0) ≤ h := by
      by_cases hex : ∃ k : Fin L, Rbar k = R
      · rcases hex with ⟨k₀, rfl⟩
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ite_eq_right fun hk ↦ hne (hRbar_inj hk))
          (fun hk ↦ absurd (Finset.mem_univ _) hk), ite_eq_left rfl]
        exact hd_le k₀
      · push Not at hex; rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hex k)]; exact hh.le
    exact ⟨by linarith, by linarith⟩
  · rw [hpoly_eq d hd_nn]; exact hUne

/-- For any detailed-balanced kinetic system `S` with energy `E`, species `p ≠ 0` reachable from
`0` in `S.networkGraph`, and $\delta > 0$, produces a $\delta$-close detailed-balanced rate
perturbation `Kbar` and energy `Ebar` matching `E` at `0` and `p` such that every signalling
solution with nonzero initial right slope $c \neq 0$ and $f(0) = e^{-\overline{E}(0)}$ deviates
from $e^{-\overline{E}(p)}$ on $(0, T]$ for every $T > 0$. -/
theorem thm_reaction_of_slope (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ} (hE : S.IsEnergy E)
    {p : Fin N} (hconn : S.networkGraph.Reachable 0 p) (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R) (Ebar : Fin N → ℝ),
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E 0 ∧
      Ebar p = E p ∧
      ∀ (c : ℝ) (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
        c ≠ 0 →
        Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 c) →
        f 0 = Real.exp (-Ebar 0) →
        (S.withRate Kbar hKbar).IsSignallingSolution f n →
        n 0 = (fun i ↦ Real.exp (-Ebar i)) →
        ∀ T > 0, ∃ t ∈ Set.Ioc 0 T, n t p ≠ Real.exp (-Ebar p) := by
  classical
  have hbi := hdb.isBidirectional; set L : ℕ := S.networkGraph.dist 0 p with hLdef
  have hLpos : 0 < L := hconn.pos_dist_of_ne hp.symm
  have hp_layer : p ∈ S.distLayer L :=
    S.mem_distLayer_iff.mpr (hLdef ▸ hconn.coe_dist_eq_edist.symm)
  obtain ⟨jpi, Rbar, hjpi_zero, hjpi_last, hjpi_layer, hRbar⟩ :=
    S.exists_shortest_layer_chain hbi hconn
  have hcard_pos : (0 : ℝ) < S.reactions.card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos S.reactions_nonempty)
  let ε : ℝ := δ / (2 * (S.reactions.card : ℝ) + 1)
  have hε_pos : 0 < ε := div_pos hδ (by linarith)
  let Mexp : ℝ := 1 + ∑ R ∈ S.reducedReactions, Real.exp (∑ i : Fin N, (R i : ℝ) * E i)
  have hMexp_pos : 0 < Mexp :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  let Mrate : ℝ := 1 + ∑ R ∈ S.reactions, S.rate R
  have hMrate_pos : 0 < Mrate :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun R hR ↦ (S.rate_pos R hR).le)
  let L1max : ℝ := 1 + ∑ R ∈ S.reducedReactions, ∑ i : Fin N, |(R i : ℝ)|
  have hL1_pos : 0 < L1max := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let η : ℝ := min (1 / (2 * L1max)) (ε / (4 * Mrate * L1max))
  have hη_pos : 0 < η := lt_min (div_pos one_pos (by positivity)) (div_pos hε_pos (by positivity))
  obtain ⟨Ebar, hEbar0, hEbarp, hEbar_bound, hDelta⟩ := S.exp_path_sum_ne_zero_perturb hLpos E
    hjpi_zero hjpi_last hjpi_layer (fun k ↦ (hRbar k).2) hη_pos
  let h : ℝ := min (ε / 2) (ε / (4 * Mexp))
  have hh_pos : 0 < h := lt_min (half_pos hε_pos) (div_pos hε_pos (by positivity))
  obtain ⟨Kbar, hKbar, hEbar_en, hKred_bound, hc_ne⟩ :=
    S.responseCoeff_multilinear_perturb hbi hp_layer (fun k ↦ (hRbar k).1) hDelta hh_pos
  have hdb_bar : (S.withRate Kbar hKbar).SatisfiesDetailedBalance :=
    (S.withRate Kbar hKbar).satisfiesDetailedBalance_of_isEnergy (by simpa using hbi) hEbar_en
  have hrate_bound : ∀ R ∈ S.reactions, |S.rate R - Kbar R| ≤ ε := fun R hR ↦ by
    rcases S.mem_reducedReactions_or_neg_mem hbi hR with hred | hneg
    · have hb := hKred_bound R hred; have hhε : h ≤ ε := (min_le_left _ _).trans (by linarith)
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hEq_old := (S.isEnergy_iff_rate_eq hbi E).mp hE (-R) hneg
      have hEq_new := ((S.withRate Kbar hKbar).isEnergy_iff_rate_eq (by simpa using hbi) Ebar).mp
        hEbar_en (-R) (by simpa using hneg)
      rw [neg_neg] at hEq_old hEq_new; simp only [KineticSystem.withRate_rate] at hEq_new
      set R' := -R
      have hR'rate : S.rate R ≤ Mrate := le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (fun Q hQ ↦ (S.rate_pos Q hQ).le) hR)
      have hR'exp : Real.exp (∑ i : Fin N, (R' i : ℝ) * E i) ≤ Mexp :=
        le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
          (f := fun Q ↦ Real.exp (∑ i : Fin N, (Q i : ℝ) * E i))
          (fun _ _ ↦ (Real.exp_pos _).le) hneg)
      have hR'L1 : ∑ i : Fin N, |(R' i : ℝ)| ≤ L1max := le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (f := fun Q ↦ ∑ i : Fin N, |(Q i : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hneg)
      set Δ : ℝ := ∑ i : Fin N, (R' i : ℝ) * (Ebar i - E i)
      have hΔ_abs : |Δ| ≤ L1max * η := by
        have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
        calc |Δ| ≤ ∑ i : Fin N, |(R' i : ℝ)| * |Ebar i - E i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
          _ ≤ (∑ i : Fin N, |(R' i : ℝ)|) * η := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (abs_le.mpr ⟨by linarith [(hEbar_bound i).1], by linarith [(hEbar_bound i).2, hl]⟩)
                (abs_nonneg _)
          _ ≤ L1max * η := mul_le_mul_of_nonneg_right hR'L1 hη_pos.le
      have hΔ_half : |Δ| ≤ 1 / 2 :=
        (hΔ_abs.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hL1_pos.le)).trans_eq
          (by field_simp [hL1_pos.ne'])
      have hΔ_eps : |Δ| ≤ ε / (4 * Mrate) :=
        (hΔ_abs.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hL1_pos.le)).trans_eq
          (by field_simp [hL1_pos.ne'])
      have hexp_diff : |Real.exp Δ - 1| ≤ 2 * |Δ| := by
        have h1d : 0 < 1 - |Δ| := by linarith
        have hmul : (1 - |Δ|) * Real.exp |Δ| ≤ 1 := by
          have := mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (-|Δ|)] : 1 - |Δ| ≤ Real.exp (-|Δ|))
            (Real.exp_pos |Δ|).le
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        have hupp : Real.exp Δ ≤ 1 + 2 * |Δ| :=
          (Real.exp_le_exp.mpr (le_abs_self Δ)).trans
            ((show Real.exp |Δ| ≤ 1 / (1 - |Δ|) from (le_div_iff₀ h1d).mpr (by linarith)).trans
              (by rw [div_le_iff₀ h1d]; nlinarith [abs_nonneg Δ]))
        rw [abs_le]; exact ⟨by linarith [Real.add_one_le_exp Δ, neg_abs_le Δ], by linarith⟩
      have hEsum : ∑ i : Fin N, (R' i : ℝ) * Ebar i = (∑ i : Fin N, (R' i : ℝ) * E i) + Δ := by
        dsimp only [Δ]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdiff_id : Kbar R - S.rate R = S.rate R * (Real.exp Δ - 1) +
          (Kbar R' - S.rate R') * Real.exp (∑ i : Fin N, (R' i : ℝ) * E i) * Real.exp Δ := by
        rw [hEq_new, hEsum, Real.exp_add, hEq_old]; ring
      have hterm1 : |S.rate R * (Real.exp Δ - 1)| ≤ ε / 2 := by
        rw [abs_mul, abs_of_pos (S.rate_pos R hR)]
        calc S.rate R * |Real.exp Δ - 1| ≤ Mrate * (2 * |Δ|) :=
              mul_le_mul hR'rate hexp_diff (abs_nonneg _) hMrate_pos.le
          _ ≤ Mrate * (2 * (ε / (4 * Mrate))) :=
              mul_le_mul_of_nonneg_left (by linarith) hMrate_pos.le
          _ = ε / 2 := by field_simp [hMrate_pos.ne']; ring
      have hterm2 : |(Kbar R' - S.rate R') * Real.exp (∑ i : Fin N, (R' i : ℝ) * E i) *
          Real.exp Δ| ≤ ε / 2 := by
        have hb := hKred_bound R' hneg
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Kbar R' - S.rate R'),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hstep1 := mul_le_mul (by linarith : Kbar R' - S.rate R' ≤ h) hR'exp
          (Real.exp_pos _).le hh_pos.le
        have hstep2 : h * Mexp ≤ ε / 4 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hMexp_pos.le).trans_eq
            (by field_simp [hMexp_pos.ne'])
        linarith [mul_le_mul (hstep1.trans hstep2) (by linarith [abs_le.mp hexp_diff] :
          Real.exp Δ ≤ 2) (Real.exp_pos _).le (by positivity)]
      rw [abs_sub_comm, hdiff_id]
      linarith [abs_add_le (S.rate R * (Real.exp Δ - 1))
        ((Kbar R' - S.rate R') * Real.exp (∑ i : Fin N, (R' i : ℝ) * E i) * Real.exp Δ)]
  have hdist : S.rateDist S.rate Kbar < δ := by
    refine S.rateDist_lt_of_forall_abs_lt hδ hrate_bound ?_
    have hdenom : 0 < 2 * (S.reactions.card : ℝ) + 1 := by linarith
    rw [show (S.reactions.card : ℝ) * ε ^ 2 =
      δ ^ 2 * ((S.reactions.card : ℝ) / (2 * (S.reactions.card : ℝ) + 1) ^ 2) from by
      dsimp only [ε]; field_simp [hdenom.ne']]
    have hfrac : (S.reactions.card : ℝ) / (2 * (S.reactions.card : ℝ) + 1) ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hdenom)).mpr (by nlinarith)
    nlinarith [sq_pos_of_pos hδ]
  exact ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar_en, hEbar0, hEbarp,
    fun c f n hc0 hslope hf0 hn hn0 T hT ↦
      (S.withRate Kbar hKbar).exists_response_of_responseCoeff_ne_zero_of_slope hdb_bar hEbar_en hc0
        hslope hf0 hn hn0 (by simpa using hp_layer) hc_ne hT⟩

/-- If `S` satisfies detailed balance with energy `E` and species `p ≠ 0` is reachable from `0`
in $\mathcal{G}_\Omega$, then for every $\delta > 0$ there exists a positive rate function
$\overline{\mathcal{K}}$ within Euclidean distance $\delta$ of $\mathcal{K}$ and an energy
$\overline{E}$ of `S.withRate Kbar hKbar` with $\overline{E}(0) = E(0)$ and
$\overline{E}(p) = E(p)$ such that every signalling solution for an admissible signal with
$f(0) = e^{-\overline{E}(0)}$ deviates from $e^{-\overline{E}(p)}$ on $(0, T]$ for every
$T > 0$. -/
theorem thm_reaction (hdb : S.SatisfiesDetailedBalance) {E : Fin N → ℝ} (hE : S.IsEnergy E)
    {p : Fin N} (hconn : S.networkGraph.Reachable 0 p) (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R) (Ebar : Fin N → ℝ),
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E 0 ∧
      Ebar p = E p ∧
      ∀ (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ),
        IsAdmissibleSignal f →
        f 0 = Real.exp (-Ebar 0) →
        (S.withRate Kbar hKbar).IsSignallingSolution f n →
        n 0 = (fun i ↦ Real.exp (-Ebar i)) →
        ∀ T > 0, ∃ t ∈ Set.Ioc 0 T, n t p ≠ Real.exp (-Ebar p) := by
  obtain ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar_en, hEbar0, hEbarp, hresp⟩ :=
    S.thm_reaction_of_slope hdb hE hconn hp hδ
  exact ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar_en, hEbar0, hEbarp,
    fun f n hf hf0 hn hn0 T hT ↦
      hresp 1 f n one_ne_zero ((isAdmissibleSignal_def f).mp hf).2 hf0 hn hn0 T hT⟩

end ReactionTheorem
end KineticSystem

end Papers.arxiv_2502_17375
