module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch, "Upper and Lower Solution Method for Regular
Discrete Second-Order Single-Variable BVPs", arXiv:2506.16526, https://arxiv.org/abs/2506.16526
(DOI: 10.46787/pump.v9i.6129). Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Discrete Time-Scale Intervals and Forward Difference Operators

This module formalizes the discrete time-scale preliminaries for regular discrete second-order
boundary value problems on the discrete interval $[0, T + 2] \cap \mathbb{N}$:

- `Papers.arxiv_2506_16526.discreteDomain` ($\mathbb{T} = [0, T+2]$) and
  `Papers.arxiv_2506_16526.discreteInterior` ($\mathbb{T}^\circ = [1, T+1]$), together with the
  boundary decomposition `discreteInterior_eq_discreteDomain_sdiff`.
- `Papers.arxiv_2506_16526.deltaDeriv` ($u^\Delta(i) = u(i+1) - u(i)$) and
  `Papers.arxiv_2506_16526.secondDeltaDeriv` ($u^{\Delta\Delta}(i) = (u^\Delta)^\Delta(i)$),
  built directly on Mathlib's forward difference operator `fwdDiff`.

## Main declarations

* `Papers.arxiv_2506_16526.discreteDomain`, `Papers.arxiv_2506_16526.discreteInterior`
* `Papers.arxiv_2506_16526.discreteInterior_eq_discreteDomain_sdiff`
* `Papers.arxiv_2506_16526.deltaDeriv`, `Papers.arxiv_2506_16526.secondDeltaDeriv`
* `Papers.arxiv_2506_16526.deltaDeriv_sub`, `Papers.arxiv_2506_16526.secondDeltaDeriv_sub`

## Source correspondence

* `arxiv_version.tex`, Section 2 (Preliminaries):
  - Definition (discrete intervals $\mathbb{T}$ and $\mathbb{T}^\circ$):
    `Papers.arxiv_2506_16526.discreteDomain`, `Papers.arxiv_2506_16526.discreteInterior`
  - Remark ($\mathbb{T}^\circ = \mathbb{T} \setminus \{0, T+2\}$):
    `Papers.arxiv_2506_16526.discreteInterior_eq_discreteDomain_sdiff`
  - Definition: `Papers.arxiv_2506_16526.deltaDeriv`,
    `Papers.arxiv_2506_16526.secondDeltaDeriv`

## Formalization Notes

None for the mathematical definitions; the prose display on line 121 of `arxiv_version.tex` writes
`\{0, 2, \dots, T, T+2\}` as an informal ellipsis for `[0, T + 2] = \{0, 1, \dots, T + 2\}`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

/-- The discrete time-scale domain $\mathbb{T} := [0, T + 2] \cap \mathbb{N}$ for fixed
$T \in \mathbb{N}$. -/
def discreteDomain (T : ℕ) : Set ℕ :=
  Set.Icc 0 (T + 2)

/-- Definitional equality for `discreteDomain`. -/
lemma discreteDomain_def (T : ℕ) :
    discreteDomain T = Set.Icc 0 (T + 2) :=
  rfl

/-- Membership characterization for `discreteDomain`. -/
@[simp, grind =]
lemma mem_discreteDomain_iff {T t : ℕ} :
    t ∈ discreteDomain T ↔ t ≤ T + 2 := by
  simp [discreteDomain_def]

/-- The discrete interior $\mathbb{T}^\circ := [1, T + 1] \cap \mathbb{N}$ for fixed
$T \in \mathbb{N}$. -/
def discreteInterior (T : ℕ) : Set ℕ :=
  Set.Icc 1 (T + 1)

/-- Definitional equality for `discreteInterior`. -/
lemma discreteInterior_def (T : ℕ) :
    discreteInterior T = Set.Icc 1 (T + 1) :=
  rfl

/-- Membership characterization for `discreteInterior`. -/
@[simp, grind =]
lemma mem_discreteInterior_iff {T t : ℕ} :
    t ∈ discreteInterior T ↔ 1 ≤ t ∧ t ≤ T + 1 :=
  Iff.rfl

/-- Every point of the discrete interior lies in the discrete domain. -/
lemma discreteInterior_subset_discreteDomain (T : ℕ) :
    discreteInterior T ⊆ discreteDomain T := by
  intro t ht
  rw [mem_discreteInterior_iff] at ht
  rw [mem_discreteDomain_iff]
  omega

/-- The left endpoint $0$ lies in `discreteDomain T`. -/
lemma zero_mem_discreteDomain (T : ℕ) : 0 ∈ discreteDomain T := by
  simp

/-- The right endpoint $T + 2$ lies in `discreteDomain T`. -/
lemma add_two_mem_discreteDomain (T : ℕ) : T + 2 ∈ discreteDomain T := by
  simp

/-- The point $1$ always lies in `discreteInterior T` for every $T \in \mathbb{N}$. -/
lemma one_mem_discreteInterior (T : ℕ) : 1 ∈ discreteInterior T := by
  simp

/-- The discrete interior satisfies $\mathbb{T}^\circ = \mathbb{T} \setminus \{0, T + 2\}$. -/
theorem discreteInterior_eq_discreteDomain_sdiff (T : ℕ) :
    discreteInterior T = discreteDomain T \ ({0, T + 2} : Set ℕ) := by
  ext t
  simp only [mem_discreteInterior_iff, Set.mem_sdiff, mem_discreteDomain_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- First-order forward difference (delta derivative) $u^\Delta(i) = u(i + 1) - u(i)$ for
$u : \mathbb{N} \to \mathbb{R}$, matching `fwdDiff 1 u i`. -/
def deltaDeriv (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  fwdDiff (1 : ℕ) u i

/-- Function-level definitional equality for `deltaDeriv`. -/
lemma deltaDeriv_def (u : ℕ → ℝ) :
    deltaDeriv u = fwdDiff (1 : ℕ) u :=
  rfl

/-- Evaluation formula $u^\Delta(i) = u(i + 1) - u(i)$. -/
@[simp, grind =]
lemma deltaDeriv_apply (u : ℕ → ℝ) (i : ℕ) :
    deltaDeriv u i = u (i + 1) - u i :=
  rfl

/-- Second-order forward difference (second delta derivative) $u^{\Delta\Delta}(i) =
(u^\Delta)^\Delta(i)$. -/
def secondDeltaDeriv (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  deltaDeriv (deltaDeriv u) i

/-- Function-level definitional equality for `secondDeltaDeriv`. -/
lemma secondDeltaDeriv_def (u : ℕ → ℝ) :
    secondDeltaDeriv u = deltaDeriv (deltaDeriv u) :=
  rfl

/-- Evaluation formula $u^{\Delta\Delta}(i) = u^\Delta(i + 1) - u^\Delta(i)$. -/
@[simp, grind =]
lemma secondDeltaDeriv_apply (u : ℕ → ℝ) (i : ℕ) :
    secondDeltaDeriv u i = deltaDeriv u (i + 1) - deltaDeriv u i :=
  rfl

/-- Expansion of `secondDeltaDeriv` in terms of `u`. -/
lemma secondDeltaDeriv_eq (u : ℕ → ℝ) (i : ℕ) :
    secondDeltaDeriv u i = u (i + 2) - 2 * u (i + 1) + u i := by
  simp only [secondDeltaDeriv_apply, deltaDeriv_apply]
  ring

/-- Linearity of `deltaDeriv` with respect to subtraction. -/
lemma deltaDeriv_sub (u v : ℕ → ℝ) (i : ℕ) :
    deltaDeriv (fun t ↦ u t - v t) i = deltaDeriv u i - deltaDeriv v i := by
  simp only [deltaDeriv_apply]
  ring

/-- Linearity of `secondDeltaDeriv` with respect to subtraction. -/
lemma secondDeltaDeriv_sub (u v : ℕ → ℝ) (i : ℕ) :
    secondDeltaDeriv (fun t ↦ u t - v t) i = secondDeltaDeriv u i - secondDeltaDeriv v i := by
  simp only [secondDeltaDeriv_apply, deltaDeriv_sub]
  ring

/-- Nonnegativity of `deltaDeriv v i` is equivalent to `v i ≤ v (i + 1)`. -/
lemma zero_le_deltaDeriv_iff {v : ℕ → ℝ} {i : ℕ} :
    0 ≤ deltaDeriv v i ↔ v i ≤ v (i + 1) := by
  simp only [deltaDeriv_apply, sub_nonneg]

/-- Nonpositivity of `deltaDeriv v i` is equivalent to `v (i + 1) ≤ v i`. -/
lemma deltaDeriv_le_zero_iff {v : ℕ → ℝ} {i : ℕ} :
    deltaDeriv v i ≤ 0 ↔ v (i + 1) ≤ v i := by
  simp only [deltaDeriv_apply, sub_nonpos]

/-- If $v : \mathbb{N} \to \mathbb{R}$ attains a maximum on $\mathbb{T} = [0, T+2]$ at an
interior index $\ell \in [1, T+1]$, then $v^\Delta(\ell) \le 0 \le v^\Delta(\ell - 1)$ and
$v^{\Delta\Delta}(\ell - 1) \le 0$. -/
lemma secondDeltaDeriv_nonpos_of_isMaxOn {T l : ℕ} {v : ℕ → ℝ}
    (hl : l ∈ discreteInterior T)
    (hmax : ∀ t ∈ discreteDomain T, v t ≤ v l) :
    deltaDeriv v l ≤ 0 ∧ 0 ≤ deltaDeriv v (l - 1) ∧ secondDeltaDeriv v (l - 1) ≤ 0 := by
  rw [mem_discreteInterior_iff] at hl
  have hl_succ : l + 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    omega
  have hl_pred : l - 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    omega
  have h1 : deltaDeriv v l ≤ 0 :=
    deltaDeriv_le_zero_iff.mpr (hmax (l + 1) hl_succ)
  have h2 : 0 ≤ deltaDeriv v (l - 1) := by
    rw [zero_le_deltaDeriv_iff, Nat.sub_add_cancel hl.1]
    exact hmax (l - 1) hl_pred
  have h3 : secondDeltaDeriv v (l - 1) ≤ 0 := by
    rw [secondDeltaDeriv_apply, Nat.sub_add_cancel hl.1]
    linarith
  exact ⟨h1, h2, h3⟩

/-- If $w : \mathbb{N} \to \mathbb{R}$ attains a minimum on $\mathbb{T} = [0, T+2]$ at an
interior index $\ell \in [1, T+1]$, then $0 \le w^\Delta(\ell)$, $w^\Delta(\ell - 1) \le 0$, and
$0 \le w^{\Delta\Delta}(\ell - 1)$. -/
lemma secondDeltaDeriv_nonneg_of_isMinOn {T l : ℕ} {w : ℕ → ℝ}
    (hl : l ∈ discreteInterior T)
    (hmin : ∀ t ∈ discreteDomain T, w l ≤ w t) :
    0 ≤ deltaDeriv w l ∧ deltaDeriv w (l - 1) ≤ 0 ∧ 0 ≤ secondDeltaDeriv w (l - 1) := by
  rw [mem_discreteInterior_iff] at hl
  have hl_succ : l + 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    omega
  have hl_pred : l - 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    omega
  have h1 : 0 ≤ deltaDeriv w l :=
    zero_le_deltaDeriv_iff.mpr (hmin (l + 1) hl_succ)
  have h2 : deltaDeriv w (l - 1) ≤ 0 := by
    rw [deltaDeriv_le_zero_iff, Nat.sub_add_cancel hl.1]
    exact hmin (l - 1) hl_pred
  have h3 : 0 ≤ secondDeltaDeriv w (l - 1) := by
    rw [secondDeltaDeriv_apply, Nat.sub_add_cancel hl.1]
    linarith
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2506_16526
