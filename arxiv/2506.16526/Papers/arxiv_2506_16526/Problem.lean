module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch, "Upper and Lower Solution Method for Regular
Discrete Second-Order Single-Variable BVPs", arXiv:2506.16526, https://arxiv.org/abs/2506.16526
(DOI: 10.46787/pump.v9i.6129). Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_16526.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Discrete Second-Order Boundary Value Problem and Upper/Lower Solutions

This module formalizes the boundary value problem, positive solutions, and lower/upper solutions
from Section 3 of Bandyopadhyay–Byassee–Lynch (`arXiv:2506.16526`):
$$
  u^{\Delta\Delta}(t - 1) + h(t, u(t), u^\Delta(t - 1)) = 0, \quad t \in [1, T + 1],
  \qquad u^\Delta(0) = 0, \quad u(T + 2) = g(T + 2).
$$

## Main declarations

* `Papers.arxiv_2506_16526.IsBVPSolution`, `Papers.arxiv_2506_16526.IsPositiveBVPSolution`
* `Papers.arxiv_2506_16526.IsLowerSolution`, `Papers.arxiv_2506_16526.IsUpperSolution`
* `Papers.arxiv_2506_16526.lower_le_upper_on_domain`

## Source correspondence

* `arxiv_version.tex`, Section 3 (Problem):
  - Problem `\eqref{Problem}` and solution definition: `Papers.arxiv_2506_16526.IsBVPSolution`
  - Positive solution definition: `Papers.arxiv_2506_16526.IsPositiveBVPSolution`
  - Lower solution definition: `Papers.arxiv_2506_16526.IsLowerSolution`
  - Upper solution definition: `Papers.arxiv_2506_16526.IsUpperSolution`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

/-- A function $u : \mathbb{N} \to \mathbb{R}$ is a solution of the discrete second-order boundary
value problem on $[0, T + 2]$ if
$$
  u^{\Delta\Delta}(t - 1) + h(t, u(t), u^\Delta(t - 1)) = 0 \quad \text{for all } t \in [1, T + 1],
$$
together with the mixed boundary conditions $u^\Delta(0) = 0$ and $u(T + 2) = g(T + 2)$. -/
def IsBVPSolution (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g u : ℕ → ℝ) : Prop :=
  (∀ t ∈ discreteInterior T,
    secondDeltaDeriv u (t - 1) + h t (u t) (deltaDeriv u (t - 1)) = 0) ∧
    deltaDeriv u 0 = 0 ∧ u (T + 2) = g (T + 2)

/-- Definitional equality for `IsBVPSolution`. -/
lemma isBVPSolution_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g u : ℕ → ℝ) :
    IsBVPSolution T h g u =
      ((∀ t ∈ discreteInterior T,
        secondDeltaDeriv u (t - 1) + h t (u t) (deltaDeriv u (t - 1)) = 0) ∧
        deltaDeriv u 0 = 0 ∧ u (T + 2) = g (T + 2)) :=
  rfl

/-- Characterization of `IsBVPSolution`. -/
@[simp, grind =]
lemma isBVPSolution_iff {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g u : ℕ → ℝ} :
    IsBVPSolution T h g u ↔
      (∀ t ∈ discreteInterior T,
        secondDeltaDeriv u (t - 1) + h t (u t) (deltaDeriv u (t - 1)) = 0) ∧
        deltaDeriv u 0 = 0 ∧ u (T + 2) = g (T + 2) :=
  Iff.rfl

/-- A solution $u$ of the discrete BVP is a positive solution if $u(t) > 0$ for all
$t \in [1, T + 1]$. -/
def IsPositiveBVPSolution (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g u : ℕ → ℝ) : Prop :=
  IsBVPSolution T h g u ∧ ∀ t ∈ discreteInterior T, 0 < u t

/-- Definitional equality for `IsPositiveBVPSolution`. -/
lemma isPositiveBVPSolution_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g u : ℕ → ℝ) :
    IsPositiveBVPSolution T h g u =
      (IsBVPSolution T h g u ∧ ∀ t ∈ discreteInterior T, 0 < u t) :=
  rfl

/-- Characterization of `IsPositiveBVPSolution`. -/
@[simp, grind =]
lemma isPositiveBVPSolution_iff {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g u : ℕ → ℝ} :
    IsPositiveBVPSolution T h g u ↔
      IsBVPSolution T h g u ∧ ∀ t ∈ discreteInterior T, 0 < u t :=
  Iff.rfl

/-- A function $\alpha : \mathbb{N} \to \mathbb{R}$ is a lower solution of the discrete BVP on
$[0, T + 2]$ if $\alpha^{\Delta\Delta}(t - 1) + h(t, \alpha(t), \alpha^\Delta(t - 1)) \ge 0$ for
all $t \in [1, T + 1]$, $\alpha^\Delta(0) \ge 0$, and $\alpha(T + 2) \le g(T + 2)$. -/
def IsLowerSolution (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g α : ℕ → ℝ) : Prop :=
  (∀ t ∈ discreteInterior T,
    0 ≤ secondDeltaDeriv α (t - 1) + h t (α t) (deltaDeriv α (t - 1))) ∧
    0 ≤ deltaDeriv α 0 ∧ α (T + 2) ≤ g (T + 2)

/-- Definitional equality for `IsLowerSolution`. -/
lemma isLowerSolution_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g α : ℕ → ℝ) :
    IsLowerSolution T h g α =
      ((∀ t ∈ discreteInterior T,
        0 ≤ secondDeltaDeriv α (t - 1) + h t (α t) (deltaDeriv α (t - 1))) ∧
        0 ≤ deltaDeriv α 0 ∧ α (T + 2) ≤ g (T + 2)) :=
  rfl

/-- Characterization of `IsLowerSolution`. -/
@[simp, grind =]
lemma isLowerSolution_iff {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α : ℕ → ℝ} :
    IsLowerSolution T h g α ↔
      (∀ t ∈ discreteInterior T,
        0 ≤ secondDeltaDeriv α (t - 1) + h t (α t) (deltaDeriv α (t - 1))) ∧
        0 ≤ deltaDeriv α 0 ∧ α (T + 2) ≤ g (T + 2) :=
  Iff.rfl

/-- A function $\beta : \mathbb{N} \to \mathbb{R}$ is an upper solution of the discrete BVP on
$[0, T + 2]$ if $\beta^{\Delta\Delta}(t - 1) + h(t, \beta(t), \beta^\Delta(t - 1)) \le 0$ for
all $t \in [1, T + 1]$, $\beta^\Delta(0) \le 0$, and $\beta(T + 2) \ge g(T + 2)$. -/
def IsUpperSolution (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g β : ℕ → ℝ) : Prop :=
  (∀ t ∈ discreteInterior T,
    secondDeltaDeriv β (t - 1) + h t (β t) (deltaDeriv β (t - 1)) ≤ 0) ∧
    deltaDeriv β 0 ≤ 0 ∧ g (T + 2) ≤ β (T + 2)

/-- Definitional equality for `IsUpperSolution`. -/
lemma isUpperSolution_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (g β : ℕ → ℝ) :
    IsUpperSolution T h g β =
      ((∀ t ∈ discreteInterior T,
        secondDeltaDeriv β (t - 1) + h t (β t) (deltaDeriv β (t - 1)) ≤ 0) ∧
        deltaDeriv β 0 ≤ 0 ∧ g (T + 2) ≤ β (T + 2)) :=
  rfl

/-- Characterization of `IsUpperSolution`. -/
@[simp, grind =]
lemma isUpperSolution_iff {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g β : ℕ → ℝ} :
    IsUpperSolution T h g β ↔
      (∀ t ∈ discreteInterior T,
        secondDeltaDeriv β (t - 1) + h t (β t) (deltaDeriv β (t - 1)) ≤ 0) ∧
        deltaDeriv β 0 ≤ 0 ∧ g (T + 2) ≤ β (T + 2) :=
  Iff.rfl

/-- If $\alpha$ is a lower solution, $\beta$ is an upper solution, and $\alpha \le \beta$ on the
discrete interior $[1, T + 1]$, then automatically $\alpha(t) \le \beta(t)$ for all
$t \in [0, T + 2]$. -/
theorem lower_le_upper_on_domain {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β : ℕ → ℝ}
    (hα : IsLowerSolution T h g α) (hβ : IsUpperSolution T h g β)
    (hαβ : ∀ t ∈ discreteInterior T, α t ≤ β t) :
    ∀ t ∈ discreteDomain T, α t ≤ β t := by
  intro t ht
  rw [mem_discreteDomain_iff] at ht
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
  · have hα0 : α 0 ≤ α 1 := zero_le_deltaDeriv_iff.mp hα.2.1
    have hβ0 : β 1 ≤ β 0 := deltaDeriv_le_zero_iff.mp hβ.2.1
    have h1 : α 1 ≤ β 1 := hαβ 1 (one_mem_discreteInterior T)
    linarith
  · by_cases ht2 : t = T + 2
    · subst ht2
      exact hα.2.2.trans hβ.2.2
    · exact hαβ t (mem_discreteInterior_iff.mpr ⟨ht0, by omega⟩)

end Papers.arxiv_2506_16526
