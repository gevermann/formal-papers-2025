module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch, "Upper and Lower Solution Method for Regular
Discrete Second-Order Single-Variable BVPs", arXiv:2506.16526, https://arxiv.org/abs/2506.16526
(DOI: 10.46787/pump.v9i.6129). Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_16526.Operator

import Mathlib.Tactic.Linarith

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2506.16526`

This module provides compiling Lean counterexamples on genuine carriers satisfying all standing
assumptions **(A1)**–**(A3)** and lower/upper solution hypotheses of Bandyopadhyay–Byassee–Lynch
(`arXiv:2506.16526`), documenting the two mathematical discrepancies in Section 4 (Steps 2 and 3)
and linking them to their repaired counterparts in `Papers/arxiv_2506_16526/Operator.lean`:

1. `Papers.arxiv_2506_16526.erratum_space_not_linear`: under **(A3)** ($g > 0$) and $c > 0$,
   the space $E = \{u : [0, T + 2] \to \mathbb{R} \mid u^\Delta(0) = 0,\, u(T + 2) = c\,g(T + 2)\}$
   does not contain $0$ and is not closed under addition or scalar multiplication.
2. `Papers.arxiv_2506_16526.erratum_unsigned_max_not_norm`: the unsigned functional
   $\max_{t \in [1, T + 1]} u(t)$ can be strictly negative on $E$ (and vanishes on nonzero
   elements of the linear direction $E_0$), so it is not a norm.
3. `Papers.arxiv_2506_16526.erratum_radius_bound_insufficient`: for $T = 0$, $g \equiv 10$,
   $c = 1$, $h \equiv 1$, $\alpha \equiv 0$, $\beta = (20, 20, 10)$, and global bound $M = 2$ on
   $|\tilde{h}|$, taking $r = \sum_{s=1}^{T+1} s\,M = 2$ gives $u = (0, 0, 10) \in E$ with
   $\max_{t \in [1, T+1]} |u(t)| = 0 \le r$ while $|(\mathcal{T} u)(1)| = 11 > r$, showing that
   the boundary term $c\,g(T + 2)$ must be included in the radius lower bound
   $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$.

## Main declarations

* `Papers.arxiv_2506_16526.erratum_space_not_linear`
* `Papers.arxiv_2506_16526.erratum_unsigned_max_not_norm`
* `Papers.arxiv_2506_16526.erratum_radius_bound_insufficient`

## Source correspondence

* `arxiv_version.tex`, Section 4:
  - Step 2 (Definition and Lemma on $\langle E, \|u\| \rangle$, lines 304–321):
    `Papers.arxiv_2506_16526.erratum_space_not_linear`,
    `Papers.arxiv_2506_16526.erratum_unsigned_max_not_norm`
  - Step 3 (Ball invariance radius bound $r \ge \sum_{s=1}^{T+1} s\,M$, lines 332–336):
    `Papers.arxiv_2506_16526.erratum_radius_bound_insufficient`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

/-- Counterexample witness for linear-space closure: under $g \equiv 1 > 0$ and $c = 1 > 0$ at
$T = 0$, the zero function does not lie in
$E = \{u \mid u^\Delta(0) = 0,\, u(T + 2) = c\,g(T + 2)\}$, and $E$ is not closed under addition. -/
theorem erratum_space_not_linear :
    let T : ℕ := 0
    let c : ℝ := 1
    let g : ℕ → ℝ := fun _ ↦ 1
    (∀ t ∈ discreteDomain T, 0 < g t) ∧ 0 < c ∧
      (0 : Fin (T + 3) → ℝ) ∉ solutionAffineSet T c g ∧
      ∃ u ∈ solutionAffineSet T c g, u + u ∉ solutionAffineSet T c g := by
  refine ⟨fun _ _ ↦ zero_lt_one, zero_lt_one, ?_, fun _ ↦ 1, ?_, ?_⟩
  · simp
  · simp
  · simp [Fin.last]

/-- Counterexample witness for the unsigned maximum functional: under $g \equiv 1 > 0$ and
$c = 1 > 0$, $\max_{t \in [1, T + 1]} u(t)$ can take strictly negative values on $E$ at $T = 0$
(and vanishes on nonzero elements of $E_0$ at $T = 1$), so it is not a norm. -/
theorem erratum_unsigned_max_not_norm :
    let T : ℕ := 0
    let c : ℝ := 1
    let g : ℕ → ℝ := fun _ ↦ 1
    (∀ t ∈ discreteDomain T, 0 < g t) ∧ 0 < c ∧
      (∃ u ∈ solutionAffineSet T c g,
        (Finset.Icc 1 (T + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun t ↦ toDiscreteFun u t) < 0) ∧
      (∃ u₀ ∈ solutionDirSubmodule 1, u₀ ≠ 0 ∧
        (Finset.Icc 1 2).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun t ↦ toDiscreteFun u₀ t) = 0) := by
  refine ⟨fun _ _ ↦ zero_lt_one, zero_lt_one, ?_, ?_⟩
  · let u : Fin 3 → ℝ := fun i ↦ if i.val = 2 then 1 else -1
    refine ⟨u, ?_, ?_⟩
    · simp [u, Fin.last]
    · simp [u, Finset.Icc_self]
  · let u₀ : Fin 4 → ℝ := fun i ↦ if i.val = 2 then -1 else 0
    refine ⟨u₀, ?_, ?_, ?_⟩
    · simp [u₀, Fin.last]
    · intro h0
      have h2 := congrFun h0 ⟨2, by omega⟩
      simp [u₀] at h2
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun t ht ↦ ?_
        have ht_le := Finset.mem_Icc.mp ht
        have ht_cases : t = 1 ∨ t = 2 := by omega
        rcases ht_cases with rfl | rfl <;> simp [u₀]
      · have h1 : toDiscreteFun u₀ 1 ≤ (Finset.Icc 1 2).sup'
            (Finset.nonempty_Icc.mpr (by omega)) (fun t ↦ toDiscreteFun u₀ t) :=
          Finset.le_sup' (fun t ↦ toDiscreteFun u₀ t) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        simpa [u₀] using h1

/-- Counterexample witness for the ball invariance radius bound: under all standing and local
assumptions of the discrete BVP existence theorem ($T = 0$, $g \equiv 10$, $c = 1$, $h \equiv 1$,
$\alpha \equiv 0$, $\beta = (20, 20, 10)$), we have $|\tilde{h}(t, x, y)| \le M = 2$ globally on
$[1, T + 1] \times \mathbb{R}^2$, yet for $r = \sum_{s=1}^{T+1} s\,M = 2$ there exists $u \in E$
with $\max_{t \in [1, T+1]} |u(t)| \le r$ such that $|(\mathcal{T} u)(1)| = 11 > r$. -/
theorem erratum_radius_bound_insufficient :
    let T : ℕ := 0
    let c : ℝ := 1
    let h : ℕ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 10
    let α : ℕ → ℝ := fun _ ↦ 0
    let β : ℕ → ℝ := fun t ↦ if t ≤ 1 then 20 else 10
    let M : ℝ := 2
    let r : ℝ := ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M
    (∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2) ∧
      (∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x)) ∧
      (∀ t ∈ discreteDomain T, 0 < g t) ∧
      IsLowerSolution T h g α ∧ IsUpperSolution T h g β ∧
      (∀ t ∈ discreteInterior T, α t ≤ β t) ∧
      (∀ t ∈ discreteInterior T, ∀ x y : ℝ, |auxNonlinearity h α β t x y| ≤ M) ∧
      ∃ u ∈ solutionAffineSet T c g,
        ((Finset.Icc 1 (T + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun t ↦ |toDiscreteFun u t|) ≤ r) ∧
        r < |(solutionOp T c h α β g u) ⟨1, by omega⟩| := by
  dsimp only
  have hT_cont : ∀ t ∈ discreteInterior 0, Continuous fun _ : ℝ × ℝ ↦ (1 : ℝ) :=
    fun _ _ ↦ continuous_const
  have hT_anti : ∀ t ∈ discreteInterior 0, ∀ _ : ℝ, Antitone fun _ : ℝ ↦ (1 : ℝ) :=
    fun _ _ _ _ _ _ ↦ le_rfl
  have hg_pos : ∀ t ∈ discreteDomain 0, (0 : ℝ) < 10 := fun _ _ ↦ by norm_num
  have hα : IsLowerSolution 0 (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ ?_, ?_, ?_⟩
    · simp only [secondDeltaDeriv_eq]
      norm_num
    · simp only [deltaDeriv_apply]
      norm_num
    · norm_num
  have hβ : IsUpperSolution 0 (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun t ↦ if t ≤ 1 then 20 else 10) := by
    refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
    · rw [mem_discreteInterior_iff] at ht
      have ht1 : t = 1 := by omega
      subst ht1
      simp only [secondDeltaDeriv_eq]
      norm_num
    · simp only [deltaDeriv_apply]
      norm_num
    · norm_num
  have hαβ : ∀ t ∈ discreteInterior 0, (0 : ℝ) ≤ if t ≤ 1 then 20 else 10 := by
    intro _ _
    split_ifs <;> norm_num
  have hM : ∀ t ∈ discreteInterior 0, ∀ x y : ℝ,
      |auxNonlinearity (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun t ↦ if t ≤ 1 then 20 else 10) t x y| ≤
        (2 : ℝ) := by
    intro t ht x y
    rw [mem_discreteInterior_iff] at ht
    have ht1 : t = 1 := by omega
    subst ht1
    rw [auxNonlinearity_apply]
    simp only [le_refl, ↓reduceIte]
    split_ifs with h1 h2
    · have hgt : (0 : ℝ) < x - 20 := by linarith
      have hdiv_nonneg : 0 ≤ (x - 20) / (x - 20 + 1) := div_nonneg hgt.le (by linarith)
      have hdiv_le : (x - 20) / (x - 20 + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      rw [abs_le]
      constructor <;> linarith
    · norm_num
    · have hlt : (0 : ℝ) < 0 - x := by linarith
      have hdiv_nonneg : 0 ≤ (0 - x) / (0 - x + 1) := div_nonneg hlt.le (by linarith)
      have hdiv_le : (0 - x) / (0 - x + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      rw [abs_le]
      constructor <;> linarith
  refine ⟨hT_cont, hT_anti, hg_pos, hα, hβ, hαβ, hM, ?_⟩
  let u : Fin 3 → ℝ := fun i ↦ if i.val = 2 then 10 else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · simp [u, Fin.last]
  · simp [u, Finset.Icc_self]
  · have haux0 :
        auxNonlinearity (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun t ↦ if t ≤ 1 then 20 else 10) 1
          (toDiscreteFun u 1) (deltaDeriv (toDiscreteFun u) 0) = 1 := by
      have hu1 : toDiscreteFun u 1 = 0 := by simp [u]
      have hdu0 : deltaDeriv (toDiscreteFun u) 0 = 0 := by simp [u, deltaDeriv_apply]
      rw [hu1, hdu0, auxNonlinearity_of_mem_Icc] <;> norm_num
    simp only [solutionOp_apply, Finset.Icc_self, Finset.sum_singleton, haux0]
    norm_num

end Papers.arxiv_2506_16526
