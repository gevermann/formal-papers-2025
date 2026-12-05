module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Box Minimization for the Two-Road Dynamic Problem

Formalization of the local single-step quadratic minimization problem over a compact rectangle
$[j_1^+, j_1^-] \times [j_2^+, j_2^-]$ for the two-road dynamic congestion model
(`arXiv:2503.21039`, Section 5.2.1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_21039.twoRoadLocalK`, `Papers.arxiv_2503_21039.twoRoadLocalI`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy`, `Papers.arxiv_2503_21039.twoRoadBox`,
  `Papers.arxiv_2503_21039.continuous_twoRoadLocalEnergy`,
  `Papers.arxiv_2503_21039.isCompact_twoRoadBox`,
  `Papers.arxiv_2503_21039.nonempty_twoRoadBox`,
  `Papers.arxiv_2503_21039.exists_isMinOn_twoRoadLocalEnergy`.
- `Papers.arxiv_2503_21039.twoRoadCenter`, `Papers.arxiv_2503_21039.twoRoadHalfLen`,
  `Papers.arxiv_2503_21039.twoRoadCritCoord`, `Papers.arxiv_2503_21039.twoRoadCritPoint`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_center_add`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_crit_add`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_center_swap`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_reflect_crit`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_center_sub`.
- `Papers.arxiv_2503_21039.isMinOn_twoRoadLocalEnergy_mem_bottom_or_right`,
  `Papers.arxiv_2503_21039.existsUnique_isMinOn_twoRoadLocalEnergy`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_case1_counterexample`.
- `Papers.arxiv_2503_21039.twoRoadCritPoint_mem_Ioo_iff`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_two_minimizers_of_eq_len`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_two_minimizers_of_eps_zero`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_gamma_one_eq`,
  `Papers.arxiv_2503_21039.twoRoadLocalEnergy_minimizers_of_gamma_one`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.21039v1`, Section 5.2.1):
- Lines 2670–2679, 2690–2736: `twoRoadLocalK`, `twoRoadLocalI`, `twoRoadLocalEnergy`, `twoRoadBox`,
  `twoRoadCenter`, `twoRoadCritCoord`, `twoRoadCritPoint`, `twoRoadLocalEnergy_center_add`,
  `twoRoadLocalEnergy_crit_add`, `twoRoadLocalEnergy_reflect_crit`, `twoRoadLocalEnergy_center_sub`.
- Lines 2682–2738 and line 2781: `existsUnique_isMinOn_twoRoadLocalEnergy`,
  `isMinOn_twoRoadLocalEnergy_mem_bottom_or_right`.
- Lines 2740–2746 (Remark on $\ell_1 = \ell_2$, $\varepsilon = 0$, and $\gamma = 1$):
  `twoRoadLocalEnergy_two_minimizers_of_eq_len`, `twoRoadLocalEnergy_two_minimizers_of_eps_zero`,
  `twoRoadLocalEnergy_minimizers_of_gamma_one`.

## Formalization Notes

- Lines 2704 and 2726 of `arXiv:2503.21039v1` omit an overall factor of $2$ on the quadratic form
  when expanding $E$ and $Q$ around $(j_1^*, j_2^*)$ and $(j_1^0, j_2^0)$, writing
  $\frac{1}{2} j_1^2 + \frac{1}{2} j_2^2 + \gamma j_1 j_2$ instead of
  $j_1^2 + j_2^2 + 2 \gamma j_1 j_2$ (`twoRoadLocalEnergy_center_add`,
  `twoRoadLocalEnergy_crit_add`); the critical point
  $j_k^* = j_k^0 - \frac{\varepsilon}{2(\gamma+1)}$ and the eigenspaces $j_1 \pm j_2 = 0$ are
  unchanged.
- In Case 1 of the proof of Lemma `\label{lem:2roads}` (line 2708 of `arXiv:2503.21039v1`),
  $(j_1^*, j_2^*) \notin (j_1^+, j_1^-) \times (j_2^+, j_2^-)$ does not force the bottom-left
  corner $(j_1^+, j_2^+)$ to minimize $E$ over $[j_1^+, j_1^-] \times [j_2^+, j_2^-]$ when
  $\gamma > 1$ (`twoRoadLocalEnergy_case1_counterexample`). The theorem statement itself holds
  without modification (`existsUnique_isMinOn_twoRoadLocalEnergy`).
- In line 2743 of `arXiv:2503.21039v1` ($\varepsilon = 0$), when $\ell_1 < \ell_2$ the two
  minimizers are related by central inversion through $(j_1^0, j_2^0) = (j_1^*, j_2^*)$ rather than
  reflection across $j_1 - j_2 = j_1^* - j_2^*$ (`twoRoadLocalEnergy_two_minimizers_of_eps_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

/-! ### 1. Local Minimization Energy, Feasible Box, and Symmetries -/

/-- Single-road local energy $K_k(j) = \frac{1}{2}(j - j_k^-)^2 + \frac{1}{2}(j - j_k^+)^2 +
\varepsilon j$. -/
noncomputable def twoRoadLocalK (ε jMinus jPlus j : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (j - jMinus) ^ 2 + (1 / 2 : ℝ) * (j - jPlus) ^ 2 + ε * j

lemma twoRoadLocalK_def (ε jMinus jPlus : ℝ) :
    twoRoadLocalK ε jMinus jPlus =
      fun j ↦ (1 / 2 : ℝ) * (j - jMinus) ^ 2 + (1 / 2 : ℝ) * (j - jPlus) ^ 2 + ε * j := rfl

@[simp, grind =] lemma twoRoadLocalK_apply (ε jMinus jPlus j : ℝ) :
    twoRoadLocalK ε jMinus jPlus j =
      (1 / 2 : ℝ) * (j - jMinus) ^ 2 + (1 / 2 : ℝ) * (j - jPlus) ^ 2 + ε * j := rfl

/-- Two-road local interaction energy
$I(j_1, j_2) = \gamma(j_1 - j_1^-)(j_2 - j_2^-) + \gamma(j_1 - j_1^+)(j_2 - j_2^+)$. -/
noncomputable def twoRoadLocalI (γ j₁Minus j₁Plus j₂Minus j₂Plus j₁ j₂ : ℝ) : ℝ :=
  γ * (j₁ - j₁Minus) * (j₂ - j₂Minus) + γ * (j₁ - j₁Plus) * (j₂ - j₂Plus)

lemma twoRoadLocalI_def (γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    twoRoadLocalI γ j₁Minus j₁Plus j₂Minus j₂Plus =
      fun j₁ j₂ ↦ γ * (j₁ - j₁Minus) * (j₂ - j₂Minus) + γ * (j₁ - j₁Plus) * (j₂ - j₂Plus) := rfl

@[simp, grind =] lemma twoRoadLocalI_apply (γ j₁Minus j₁Plus j₂Minus j₂Plus j₁ j₂ : ℝ) :
    twoRoadLocalI γ j₁Minus j₁Plus j₂Minus j₂Plus j₁ j₂ =
      γ * (j₁ - j₁Minus) * (j₂ - j₂Minus) + γ * (j₁ - j₁Plus) * (j₂ - j₂Plus) := rfl

/-- Total two-road local minimization objective $E(j_1, j_2) = K_1(j_1) + K_2(j_2) + I(j_1, j_2)$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def twoRoadLocalEnergy (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) (p : ℝ × ℝ) : ℝ :=
  twoRoadLocalK ε j₁Minus j₁Plus p.1 + twoRoadLocalK ε j₂Minus j₂Plus p.2 +
    twoRoadLocalI γ j₁Minus j₁Plus j₂Minus j₂Plus p.1 p.2

lemma twoRoadLocalEnergy_def (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus = fun p ↦
      twoRoadLocalK ε j₁Minus j₁Plus p.1 + twoRoadLocalK ε j₂Minus j₂Plus p.2 +
        twoRoadLocalI γ j₁Minus j₁Plus j₂Minus j₂Plus p.1 p.2 := rfl

@[simp, grind =] lemma twoRoadLocalEnergy_apply
    (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) (p : ℝ × ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus p =
      twoRoadLocalK ε j₁Minus j₁Plus p.1 + twoRoadLocalK ε j₂Minus j₂Plus p.2 +
        twoRoadLocalI γ j₁Minus j₁Plus j₂Minus j₂Plus p.1 p.2 := rfl

/-- Feasible rectangle $[j_1^+, j_1^-] \times [j_2^+, j_2^-]$ for single-step local updates. -/
def twoRoadBox (j₁Plus j₁Minus j₂Plus j₂Minus : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc j₁Plus j₁Minus ×ˢ Set.Icc j₂Plus j₂Minus

lemma twoRoadBox_def (j₁Plus j₁Minus j₂Plus j₂Minus : ℝ) :
    twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus =
      Set.Icc j₁Plus j₁Minus ×ˢ Set.Icc j₂Plus j₂Minus := rfl

@[simp, grind =] lemma mem_twoRoadBox
    {j₁Plus j₁Minus j₂Plus j₂Minus : ℝ} {p : ℝ × ℝ} :
    p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus ↔
      (j₁Plus ≤ p.1 ∧ p.1 ≤ j₁Minus) ∧ (j₂Plus ≤ p.2 ∧ p.2 ≤ j₂Minus) := by
  simp only [twoRoadBox_def, Set.mem_prod, Set.mem_Icc]

/-- Continuity of the quadratic objective `twoRoadLocalEnergy`. -/
theorem continuous_twoRoadLocalEnergy (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    Continuous (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus) := by
  simp only [twoRoadLocalEnergy_def, twoRoadLocalK_apply, twoRoadLocalI_apply]
  fun_prop

/-- Compactness of the feasible rectangle `twoRoadBox`. -/
theorem isCompact_twoRoadBox (j₁Plus j₁Minus j₂Plus j₂Minus : ℝ) :
    IsCompact (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) :=
  isCompact_Icc.prod isCompact_Icc

/-- Nonemptiness of `twoRoadBox` when $j_1^+ \le j_1^-$ and $j_2^+ \le j_2^-$. -/
theorem nonempty_twoRoadBox {j₁Plus j₁Minus j₂Plus j₂Minus : ℝ}
    (h₁ : j₁Plus ≤ j₁Minus) (h₂ : j₂Plus ≤ j₂Minus) :
    (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus).Nonempty :=
  ⟨(j₁Plus, j₂Plus), by simp [h₁, h₂]⟩

/-- Existence of at least one minimizer of `twoRoadLocalEnergy` on `twoRoadBox` when the intervals
are nonempty. -/
theorem exists_isMinOn_twoRoadLocalEnergy {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (h₁ : j₁Plus ≤ j₁Minus) (h₂ : j₂Plus ≤ j₂Minus) :
    ∃ p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus,
      IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
        (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p :=
  (isCompact_twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus).exists_isMinOn
    (nonempty_twoRoadBox h₁ h₂)
    (continuous_twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus).continuousOn

/-- Midpoint $j_k^0 = \frac{j_k^+ + j_k^-}{2}$ of $[j_k^+, j_k^-]$. -/
noncomputable def twoRoadCenter (jPlus jMinus : ℝ) : ℝ := (jPlus + jMinus) / 2

lemma twoRoadCenter_def : twoRoadCenter = fun jPlus jMinus ↦ (jPlus + jMinus) / 2 := rfl

@[simp, grind =] lemma twoRoadCenter_apply (jPlus jMinus : ℝ) :
    twoRoadCenter jPlus jMinus = (jPlus + jMinus) / 2 := rfl

/-- Half-width $h_k = \frac{j_k^- - j_k^+}{2}$ of $[j_k^+, j_k^-]$. -/
noncomputable def twoRoadHalfLen (jPlus jMinus : ℝ) : ℝ := (jMinus - jPlus) / 2

lemma twoRoadHalfLen_def : twoRoadHalfLen = fun jPlus jMinus ↦ (jMinus - jPlus) / 2 := rfl

@[simp, grind =] lemma twoRoadHalfLen_apply (jPlus jMinus : ℝ) :
    twoRoadHalfLen jPlus jMinus = (jMinus - jPlus) / 2 := rfl

/-- Critical coordinate $j_k^* = j_k^0 - \frac{\varepsilon}{2(\gamma + 1)}$. -/
noncomputable def twoRoadCritCoord (ε γ jPlus jMinus : ℝ) : ℝ :=
  twoRoadCenter jPlus jMinus - ε / (2 * (γ + 1))

lemma twoRoadCritCoord_def (ε γ : ℝ) :
    twoRoadCritCoord ε γ = fun jPlus jMinus ↦ twoRoadCenter jPlus jMinus - ε / (2 * (γ + 1)) := rfl

@[simp, grind =] lemma twoRoadCritCoord_apply (ε γ jPlus jMinus : ℝ) :
    twoRoadCritCoord ε γ jPlus jMinus = (jPlus + jMinus) / 2 - ε / (2 * (γ + 1)) := rfl

/-- Unconstrained critical point $(j_1^*, j_2^*)$ of `twoRoadLocalEnergy`. -/
noncomputable def twoRoadCritPoint (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) : ℝ × ℝ :=
  (twoRoadCritCoord ε γ j₁Plus j₁Minus, twoRoadCritCoord ε γ j₂Plus j₂Minus)

lemma twoRoadCritPoint_def (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus =
      (twoRoadCritCoord ε γ j₁Plus j₁Minus, twoRoadCritCoord ε γ j₂Plus j₂Minus) := rfl

@[simp, grind =] lemma twoRoadCritPoint_fst (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    (twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus).1 =
      (j₁Plus + j₁Minus) / 2 - ε / (2 * (γ + 1)) := rfl

@[simp, grind =] lemma twoRoadCritPoint_snd (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) :
    (twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus).2 =
      (j₂Plus + j₂Minus) / 2 - ε / (2 * (γ + 1)) := rfl

/-- Exact Taylor expansion of `twoRoadLocalEnergy` around the box center $(j_1^0, j_2^0)$. -/
theorem twoRoadLocalEnergy_center_add (ε γ j₁Minus j₁Plus j₂Minus j₂Plus x y : ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCenter j₁Plus j₁Minus + x, twoRoadCenter j₂Plus j₂Minus + y) =
      x ^ 2 + y ^ 2 + 2 * γ * x * y + ε * (x + y) +
        twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
          (twoRoadCenter j₁Plus j₁Minus, twoRoadCenter j₂Plus j₂Minus) := by
  simp only [twoRoadLocalEnergy_apply, twoRoadLocalK_apply, twoRoadLocalI_apply,
    twoRoadCenter_apply]
  ring

/-- Exact quadratic expansion of `twoRoadLocalEnergy` around the critical point $(j_1^*, j_2^*)$
when $\gamma \ne -1$. -/
theorem twoRoadLocalEnergy_crit_add {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (hγ : γ ≠ -1) (x y : ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCritCoord ε γ j₁Plus j₁Minus + x, twoRoadCritCoord ε γ j₂Plus j₂Minus + y) =
      x ^ 2 + y ^ 2 + 2 * γ * x * y +
        twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
          (twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus) := by
  have h2 : 2 * (γ + 1) ≠ 0 := mul_ne_zero two_ne_zero (fun h ↦ hγ (by linarith))
  generalize hd : ε / (2 * (γ + 1)) = d
  have hε_eq : ε = 2 * (γ + 1) * d := by rw [← hd]; exact (mul_div_cancel₀ ε h2).symm
  have hsub₁ : twoRoadCritCoord ε γ j₁Plus j₁Minus + x =
      twoRoadCenter j₁Plus j₁Minus + (x - d) := by simp [hd]; ring
  have hsub₂ : twoRoadCritCoord ε γ j₂Plus j₂Minus + y =
      twoRoadCenter j₂Plus j₂Minus + (y - d) := by simp [hd]; ring
  have hsub₀ : twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus =
      (twoRoadCenter j₁Plus j₁Minus + (-d), twoRoadCenter j₂Plus j₂Minus + (-d)) := by
    ext <;> simp [hd] <;> ring
  rw [hsub₁, hsub₂, twoRoadLocalEnergy_center_add, hsub₀, twoRoadLocalEnergy_center_add]
  suffices (x - d) ^ 2 + (y - d) ^ 2 + 2 * γ * (x - d) * (y - d) + ε * (x - d + (y - d)) -
      (x ^ 2 + y ^ 2 + 2 * γ * x * y +
        ((-d) ^ 2 + (-d) ^ 2 + 2 * γ * (-d) * (-d) + ε * (-d + -d))) = 0 by linarith
  rw [hε_eq]
  ring

/-- Reflection symmetry of `twoRoadLocalEnergy` exchanging centered displacements $(x, y) \mapsto
(y, x)$. -/
theorem twoRoadLocalEnergy_center_swap (ε γ j₁Minus j₁Plus j₂Minus j₂Plus x y : ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCenter j₁Plus j₁Minus + y, twoRoadCenter j₂Plus j₂Minus + x) =
      twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCenter j₁Plus j₁Minus + x, twoRoadCenter j₂Plus j₂Minus + y) := by
  rw [twoRoadLocalEnergy_center_add, twoRoadLocalEnergy_center_add]
  ring

/-- Even reflection symmetry of `twoRoadLocalEnergy` across the line
$j_1 - j_2 = j_1^* - j_2^*$ (equivalently $j_1 - j_2 = j_1^0 - j_2^0$). -/
theorem twoRoadLocalEnergy_reflect_crit
    (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) (p : ℝ × ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (p.2 + twoRoadCritCoord ε γ j₁Plus j₁Minus - twoRoadCritCoord ε γ j₂Plus j₂Minus,
         p.1 + twoRoadCritCoord ε γ j₂Plus j₂Minus - twoRoadCritCoord ε γ j₁Plus j₁Minus) =
      twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus p := by
  have h₁ : p.2 + twoRoadCritCoord ε γ j₁Plus j₁Minus - twoRoadCritCoord ε γ j₂Plus j₂Minus =
      twoRoadCenter j₁Plus j₁Minus + (p.2 - twoRoadCenter j₂Plus j₂Minus) := by simp; ring
  have h₂ : p.1 + twoRoadCritCoord ε γ j₂Plus j₂Minus - twoRoadCritCoord ε γ j₁Plus j₁Minus =
      twoRoadCenter j₂Plus j₂Minus + (p.1 - twoRoadCenter j₁Plus j₁Minus) := by simp; ring
  have hp : p = (twoRoadCenter j₁Plus j₁Minus + (p.1 - twoRoadCenter j₁Plus j₁Minus),
      twoRoadCenter j₂Plus j₂Minus + (p.2 - twoRoadCenter j₂Plus j₂Minus)) := by
    ext <;> ring
  rw [h₁, h₂, twoRoadLocalEnergy_center_swap, ← hp]

/-- Central inversion identity around $(j_1^0, j_2^0)$:
$E(j_1^0 - x, j_2^0 - y) = E(j_1^0 + x, j_2^0 + y) - 2 \varepsilon (x + y)$. -/
theorem twoRoadLocalEnergy_center_sub (ε γ j₁Minus j₁Plus j₂Minus j₂Plus x y : ℝ) :
    twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCenter j₁Plus j₁Minus - x, twoRoadCenter j₂Plus j₂Minus - y) =
      twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus
        (twoRoadCenter j₁Plus j₁Minus + x, twoRoadCenter j₂Plus j₂Minus + y) -
        2 * ε * (x + y) := by
  have hx : twoRoadCenter j₁Plus j₁Minus - x = twoRoadCenter j₁Plus j₁Minus + (-x) := by ring
  have hy : twoRoadCenter j₂Plus j₂Minus - y = twoRoadCenter j₂Plus j₂Minus + (-y) := by ring
  rw [hx, hy, twoRoadLocalEnergy_center_add, twoRoadLocalEnergy_center_add]
  ring

/-! ### 2. Existence and Uniqueness of the Local Minimizer -/

private def redE (ε γ : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ 2 + q.2 ^ 2 + 2 * γ * q.1 * q.2 + ε * (q.1 + q.2)

private def symBox (h₁ h₂ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-h₁) h₁ ×ˢ Set.Icc (-h₂) h₂

private lemma mem_symBox {h₁ h₂ : ℝ} {q : ℝ × ℝ} :
    q ∈ symBox h₁ h₂ ↔ (-h₁ ≤ q.1 ∧ q.1 ≤ h₁) ∧ (-h₂ ≤ q.2 ∧ q.2 ≤ h₂) := by
  simp only [symBox, Set.mem_prod, Set.mem_Icc]

private lemma center_add_mem_box_iff
    {j₁Plus j₁Minus j₂Plus j₂Minus : ℝ} {q : ℝ × ℝ} :
    (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) ∈
        twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus ↔
      q ∈ symBox (twoRoadHalfLen j₁Plus j₁Minus) (twoRoadHalfLen j₂Plus j₂Minus) := by
  simp only [mem_twoRoadBox, mem_symBox, twoRoadCenter_apply, twoRoadHalfLen_apply]
  constructor <;> intro h <;> constructor <;> constructor <;> linarith

private lemma isMinOn_center_add_iff
    {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ} {q : ℝ × ℝ} :
    IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
        (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus)
        (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) ↔
      IsMinOn (redE ε γ)
        (symBox (twoRoadHalfLen j₁Plus j₁Minus) (twoRoadHalfLen j₂Plus j₂Minus)) q := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h r hr
    have hle := h _ (center_add_mem_box_iff.mpr hr)
    rw [twoRoadLocalEnergy_center_add, twoRoadLocalEnergy_center_add] at hle
    dsimp only [redE]; linarith
  · intro h p hp
    let r : ℝ × ℝ := (p.1 - twoRoadCenter j₁Plus j₁Minus, p.2 - twoRoadCenter j₂Plus j₂Minus)
    have hp_eq : p = (twoRoadCenter j₁Plus j₁Minus + r.1, twoRoadCenter j₂Plus j₂Minus + r.2) := by
      ext <;> simp [r]
    rw [hp_eq] at hp ⊢
    have hle := h r (center_add_mem_box_iff.mp hp)
    rw [twoRoadLocalEnergy_center_add, twoRoadLocalEnergy_center_add]
    dsimp only [redE] at hle; linarith

/-- One-dimensional clamped quadratic lower bound on $[a, b]$:
$(x - c)^2 - (x^* - c)^2 \ge (x - x^*)^2$ for $x^* = \min(b, \max(a, c))$. -/
private lemma sq_sub_clamped_ge {a b c x : ℝ} (hab : a ≤ b) (hx : a ≤ x ∧ x ≤ b) :
    min b (max a c) ∈ Set.Icc a b ∧
      (x - min b (max a c)) ^ 2 ≤ (x - c) ^ 2 - (min b (max a c) - c) ^ 2 := by
  set x₀ := min b (max a c)
  refine ⟨⟨le_min hab (le_max_left a c), min_le_left b (max a c)⟩, ?_⟩
  have hid : (x - c) ^ 2 - (x₀ - c) ^ 2 - (x - x₀) ^ 2 = 2 * (x - x₀) * (x₀ - c) := by ring
  have hprod : 0 ≤ (x - x₀) * (x₀ - c) := by
    rcases lt_or_ge c a with hca | hac
    · have hx₀ : x₀ = a := by simp [x₀, max_eq_left hca.le, min_eq_right hab]
      rw [hx₀]; exact mul_nonneg (by linarith) (by linarith)
    · rcases le_or_gt c b with hcb | hbc
      · have hx₀ : x₀ = c := by simp [x₀, max_eq_right hac, min_eq_right hcb]
        rw [hx₀]; simp
      · have hx₀ : x₀ = b := by simp [x₀, max_eq_right hac, min_eq_left hbc.le]
        rw [hx₀]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

private lemma redE_eq_of_isMinOn_of_gamma_lt_one {ε γ h₁ h₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q₁ q₂ : ℝ × ℝ}
    (hq₁ : q₁ ∈ symBox h₁ h₂) (hq₂ : q₂ ∈ symBox h₁ h₂)
    (hm₁ : IsMinOn (redE ε γ) (symBox h₁ h₂) q₁)
    (hm₂ : IsMinOn (redE ε γ) (symBox h₁ h₂) q₂) : q₁ = q₂ := by
  rw [mem_symBox] at hq₁ hq₂
  let m : ℝ × ℝ := ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)
  have hm_mem : m ∈ symBox h₁ h₂ := by
    rw [mem_symBox]; constructor <;> constructor <;> dsimp [m] <;> linarith
  have hle₁ := isMinOn_iff.mp hm₁ m hm_mem
  have hle₂ := isMinOn_iff.mp hm₂ m hm_mem
  have hid : (redE ε γ q₁ + redE ε γ q₂) / 2 - redE ε γ m =
      ((q₁.1 - q₂.1 + γ * (q₁.2 - q₂.2)) ^ 2 + (1 - γ ^ 2) * (q₁.2 - q₂.2) ^ 2) / 4 := by
    dsimp [redE, m]; ring
  have h1γ : 0 < 1 - γ ^ 2 := by nlinarith
  have hdy0 : (q₁.2 - q₂.2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (q₁.1 - q₂.1 + γ * (q₁.2 - q₂.2)), sq_nonneg (q₁.2 - q₂.2)]
  have hdy : q₁.2 = q₂.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdy0)
  have hdx0 : (q₁.1 - q₂.1) ^ 2 = 0 := by
    rw [hdy, sub_self, mul_zero, add_zero] at hid; nlinarith
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hdx0)) hdy

private lemma redE_eq_of_isMinOn_of_h₁_zero {ε γ h₂ : ℝ}
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ symBox 0 h₂) (hq₂ : q₂ ∈ symBox 0 h₂)
    (hm₁ : IsMinOn (redE ε γ) (symBox 0 h₂) q₁)
    (hm₂ : IsMinOn (redE ε γ) (symBox 0 h₂) q₂) : q₁ = q₂ := by
  rw [mem_symBox] at hq₁ hq₂
  have hx₁ : q₁.1 = 0 := by linarith
  have hx₂ : q₂.1 = 0 := by linarith
  let m : ℝ × ℝ := (0, (q₁.2 + q₂.2) / 2)
  have hm_mem : m ∈ symBox 0 h₂ := by
    rw [mem_symBox]; dsimp [m]; refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  have hle₁ := isMinOn_iff.mp hm₁ m hm_mem
  have hle₂ := isMinOn_iff.mp hm₂ m hm_mem
  have hid : (redE ε γ q₁ + redE ε γ q₂) / 2 - redE ε γ m = (q₁.2 - q₂.2) ^ 2 / 4 := by
    dsimp [redE, m]; rw [hx₁, hx₂]; ring
  have hdy0 : (q₁.2 - q₂.2) ^ 2 = 0 := by linarith [sq_nonneg (q₁.2 - q₂.2)]
  exact Prod.ext (hx₁.trans hx₂.symm) (sub_eq_zero.mp (sq_eq_zero_iff.mp hdy0))

private lemma not_isMinOn_symBox_interior {ε γ h₁ h₂ : ℝ}
    (hγ : 1 < γ) {q : ℝ × ℝ}
    (hq₁ : -h₁ < q.1 ∧ q.1 < h₁) (hq₂ : -h₂ < q.2 ∧ q.2 < h₂) :
    ¬ IsMinOn (redE ε γ) (symBox h₁ h₂) q := by
  intro hmin
  let δ := min (min (h₁ - q.1) (q.1 + h₁)) (min (h₂ - q.2) (q.2 + h₂)) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith)))
  have h1 := min_le_left (min (h₁ - q.1) (q.1 + h₁)) (min (h₂ - q.2) (q.2 + h₂))
  have h2 := min_le_right (min (h₁ - q.1) (q.1 + h₁)) (min (h₂ - q.2) (q.2 + h₂))
  have hδ1 : 2 * δ ≤ h₁ - q.1 := by dsimp [δ]; linarith [min_le_left (h₁ - q.1) (q.1 + h₁)]
  have hδ2 : 2 * δ ≤ q.1 + h₁ := by dsimp [δ]; linarith [min_le_right (h₁ - q.1) (q.1 + h₁)]
  have hδ3 : 2 * δ ≤ h₂ - q.2 := by dsimp [δ]; linarith [min_le_left (h₂ - q.2) (q.2 + h₂)]
  have hδ4 : 2 * δ ≤ q.2 + h₂ := by dsimp [δ]; linarith [min_le_right (h₂ - q.2) (q.2 + h₂)]
  have hp_mem : (q.1 + δ, q.2 - δ) ∈ symBox h₁ h₂ := by
    rw [mem_symBox]; constructor <;> constructor <;> linarith
  have hm_mem : (q.1 - δ, q.2 + δ) ∈ symBox h₁ h₂ := by
    rw [mem_symBox]; constructor <;> constructor <;> linarith
  have hle₁ := isMinOn_iff.mp hmin _ hp_mem
  have hle₂ := isMinOn_iff.mp hmin _ hm_mem
  have hid : redE ε γ (q.1 + δ, q.2 - δ) + redE ε γ (q.1 - δ, q.2 + δ) - 2 * redE ε γ q =
      -4 * (γ - 1) * δ ^ 2 := by dsimp [redE]; ring
  nlinarith [sq_pos_of_pos hδ_pos]

private lemma not_isMinOn_symBox_of_add_pos {ε γ h₁ h₂ : ℝ}
    (hε : 0 < ε) {q : ℝ × ℝ} (hq : q ∈ symBox h₁ h₂) (hsum : 0 < q.1 + q.2) :
    ¬ IsMinOn (redE ε γ) (symBox h₁ h₂) q := by
  intro hmin
  rw [mem_symBox] at hq
  have hneg_mem : (-q.1, -q.2) ∈ symBox h₁ h₂ := by
    rw [mem_symBox]; constructor <;> constructor <;> linarith
  have hle := isMinOn_iff.mp hmin _ hneg_mem
  have hid : redE ε γ (-q.1, -q.2) = redE ε γ q - 2 * ε * (q.1 + q.2) := by dsimp [redE]; ring
  nlinarith

private lemma quad_neg_on_Ioo {α β a b t : ℝ}
    (hat : a < t) (htb : t < b)
    (ha : a ^ 2 + α * a + β ≤ 0) (hb : b ^ 2 + α * b + β ≤ 0) :
    t ^ 2 + α * t + β < 0 := by
  have hba : 0 < b - a := by linarith
  have hid : (b - a) * (t ^ 2 + α * t + β) =
      (b - t) * (a ^ 2 + α * a + β) + (t - a) * (b ^ 2 + α * b + β) -
        (b - a) * (b - t) * (t - a) := by ring
  have hterm₁ : (b - t) * (a ^ 2 + α * a + β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
  have hterm₂ : (t - a) * (b ^ 2 + α * b + β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
  have hterm₃ : 0 < (b - a) * (b - t) * (t - a) :=
    mul_pos (mul_pos hba (by linarith)) (by linarith)
  nlinarith

private lemma not_isMinOn_symBox_left_lower {ε γ h₁ h₂ y : ℝ}
    (hh₁ : 0 < h₁) (hlen : h₁ < h₂) (hγ : 1 < γ) (hε : 0 < ε)
    (hy₁ : -h₂ < y) (hy₂ : y ≤ -h₁) :
    ¬ IsMinOn (redE ε γ) (symBox h₁ h₂) (-h₁, y) := by
  intro hmin
  let yL := γ * h₁ - ε / 2
  let ML := (1 - γ ^ 2) * h₁ ^ 2 + (γ - 1) * ε * h₁ - ε ^ 2 / 4
  have hleft_sq : ∀ z : ℝ, redE ε γ (-h₁, z) = (z - yL) ^ 2 + ML := fun z ↦ by
    dsimp [redE, yL, ML]; ring
  have hy_ge : ML ≤ redE ε γ (-h₁, y) := by rw [hleft_sq]; linarith [sq_nonneg (y - yL)]
  rcases le_or_gt yL (-h₂) with hyL_low | hyL_gt
  · have hmem : (-h₁, -h₂) ∈ symBox h₁ h₂ := by
      rw [mem_symBox]; refine ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hle := isMinOn_iff.mp hmin _ hmem
    have hdiff : redE ε γ (-h₁, y) - redE ε γ (-h₁, -h₂) = (y + h₂) * (y - h₂ - 2 * yL) := by
      rw [hleft_sq, hleft_sq]; ring
    linarith [mul_pos (by linarith : 0 < y + h₂) (by linarith : 0 < y - h₂ - 2 * yL)]
  · rcases le_or_gt h₂ yL with hyL_high | hyL_lt
    · have hmem : (-h₁, h₂) ∈ symBox h₁ h₂ := by
        rw [mem_symBox]; refine ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
      have hle := isMinOn_iff.mp hmin _ hmem
      have hdiff : redE ε γ (-h₁, y) - redE ε γ (-h₁, h₂) = (y - h₂) * (y + h₂ - 2 * yL) := by
        rw [hleft_sq, hleft_sq]; ring
      linarith [mul_pos_of_neg_of_neg (by linarith : y - h₂ < 0)
        (by linarith : y + h₂ - 2 * yL < 0)]
    · let yR := -γ * h₁ - ε / 2
      let xB := γ * h₂ - ε / 2
      rcases le_or_gt (-h₂) yR with hyR_ge | hyR_lt
      · have hmem : (h₁, yR) ∈ symBox h₁ h₂ := by
          rw [mem_symBox]; refine ⟨⟨by linarith, le_rfl⟩, ⟨hyR_ge, by dsimp [yR]; nlinarith⟩⟩
        have hle := isMinOn_iff.mp hmin _ hmem
        have hval : redE ε γ (h₁, yR) = ML - 2 * (γ - 1) * ε * h₁ := by
          dsimp [redE, yR, ML]; ring
        have hpos : 0 < 2 * (γ - 1) * ε * h₁ := by positivity
        linarith
      · rcases le_or_gt xB h₁ with hxB_le | hxB_gt
        · have hxB_gt_neg : -h₁ < xB := by dsimp [xB, yL] at hyL_gt ⊢; nlinarith
          have hmem : (xB, -h₂) ∈ symBox h₁ h₂ := by
            rw [mem_symBox]; refine ⟨⟨hxB_gt_neg.le, hxB_le⟩, ⟨le_rfl, by linarith⟩⟩
          have hle := isMinOn_iff.mp hmin _ hmem
          have hval : redE ε γ (xB, -h₂) - ML =
              (γ - 1) * (h₂ - h₁) * (ε - (γ + 1) * (h₁ + h₂)) := by dsimp [redE, xB, ML]; ring
          have hε_lt : ε < (γ + 1) * (h₁ + h₂) := by dsimp [yL] at hyL_gt; nlinarith
          have hneg : redE ε γ (xB, -h₂) - ML < 0 := by
            rw [hval]
            exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
          linarith
        · have hmem : (h₁, -h₂) ∈ symBox h₁ h₂ := by
            rw [mem_symBox]; refine ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
          have hle := isMinOn_iff.mp hmin _ hmem
          let t := γ * h₁ + ε / 2 - h₂
          let α := -4 * (γ - 1) * h₁
          let β := -4 * (γ - 1) * h₁ * (h₂ - γ * h₁)
          have hval : redE ε γ (h₁, -h₂) - ML = t ^ 2 + α * t + β := by
            dsimp [redE, ML, t, α, β]; ring
          let a := max 0 (2 * (γ * h₁ - h₂))
          let b := min (2 * γ * h₁) ((γ - 1) * (h₁ + h₂))
          have hat : a < t := by
            dsimp [a, t]; dsimp [yR, yL] at hyR_lt hyL_lt
            exact max_lt (by linarith) (by linarith)
          have htb : t < b := by
            dsimp [b, t]; dsimp [yL, xB] at hyL_gt hxB_gt
            exact lt_min (by linarith) (by linarith)
          have ha : a ^ 2 + α * a + β ≤ 0 := by
            rcases le_or_gt (2 * (γ * h₁ - h₂)) 0 with ha0 | hapos
            · rw [show a = 0 from max_eq_left ha0]; dsimp [α, β]
              have hβ_nonneg : 0 ≤ 4 * (γ - 1) * h₁ * (h₂ - γ * h₁) :=
                mul_nonneg (mul_nonneg (by linarith) hh₁.le) (by linarith)
              linarith
            · rw [show a = 2 * (γ * h₁ - h₂) from max_eq_right hapos.le]
              have hid : (2 * (γ * h₁ - h₂)) ^ 2 + α * (2 * (γ * h₁ - h₂)) + β =
                  4 * (γ * h₁ - h₂) * (h₁ - h₂) := by dsimp [α, β]; ring
              rw [hid]; nlinarith
          have hb : b ^ 2 + α * b + β ≤ 0 := by
            rcases le_or_gt (2 * γ * h₁) ((γ - 1) * (h₁ + h₂)) with hb1 | hb2
            · rw [show b = 2 * γ * h₁ from min_eq_left hb1]
              have hid : (2 * γ * h₁) ^ 2 + α * (2 * γ * h₁) + β =
                  4 * h₁ * (γ * h₁ - (γ - 1) * h₂) := by dsimp [α, β]; ring
              rw [hid]; nlinarith
            · rw [show b = (γ - 1) * (h₁ + h₂) from min_eq_right hb2.le]
              have hid : ((γ - 1) * (h₁ + h₂)) ^ 2 + α * ((γ - 1) * (h₁ + h₂)) + β =
                  (γ - 1) * (h₂ - h₁) * ((γ - 1) * h₂ - (γ + 3) * h₁) := by
                dsimp [α, β]; ring
              rw [hid]
              exact (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
                (by linarith)).le
          linarith [quad_neg_on_Ioo hat htb ha hb]

private lemma not_isMinOn_symBox_left {ε γ h₁ h₂ y : ℝ}
    (hh₁ : 0 < h₁) (hlen : h₁ < h₂) (hγ : 1 < γ) (hε : 0 < ε)
    (hy₁ : -h₂ < y) (hy₂ : y ≤ h₂) :
    ¬ IsMinOn (redE ε γ) (symBox h₁ h₂) (-h₁, y) := by
  rcases lt_or_ge h₁ y with hy_gt | hy_le
  · have hmem : (-h₁, y) ∈ symBox h₁ h₂ := by
      rw [mem_symBox]; refine ⟨⟨le_rfl, by linarith⟩, ⟨hy₁.le, hy₂⟩⟩
    exact not_isMinOn_symBox_of_add_pos hε hmem (by linarith)
  · rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt_h₁
    · rw [hy_eq]
      intro hmin
      let δ := min (h₂ - h₁) ((γ - 1) * h₁ + ε / 2) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min (by linarith) (by nlinarith))
      have hδ1 : 2 * δ ≤ h₂ - h₁ := by
        dsimp [δ]; linarith [min_le_left (h₂ - h₁) ((γ - 1) * h₁ + ε / 2)]
      have hδ2 : 2 * δ ≤ (γ - 1) * h₁ + ε / 2 := by
        dsimp [δ]; linarith [min_le_right (h₂ - h₁) ((γ - 1) * h₁ + ε / 2)]
      have hmem : (h₁, -h₁ - δ) ∈ symBox h₁ h₂ := by
        rw [mem_symBox]; refine ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
      have hle := isMinOn_iff.mp hmin _ hmem
      have hid : redE ε γ (h₁, -h₁ - δ) - redE ε γ (-h₁, h₁) =
          δ * (δ - 2 * (γ - 1) * h₁ - ε) := by dsimp [redE]; ring
      nlinarith
    · rcases lt_or_ge (-h₁) y with hy_gt_neg | hy_le_neg
      · intro hmin
        have hswap_min : IsMinOn (redE ε γ) (symBox h₁ h₂) (y, -h₁) := by
          rw [isMinOn_iff] at hmin ⊢
          intro r hr
          have heq : redE ε γ (y, -h₁) = redE ε γ (-h₁, y) := by dsimp [redE]; ring
          exact heq ▸ hmin r hr
        exact not_isMinOn_symBox_interior hγ ⟨hy_gt_neg, hy_lt_h₁⟩
          ⟨by linarith, by linarith⟩ hswap_min
      · exact not_isMinOn_symBox_left_lower hh₁ hlen hγ hε hy₁ hy_le_neg

private lemma isMinOn_symBox_mem_bottom_or_right {ε γ h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hlen : h₁ < h₂) (hγ : 1 < γ) (hε : 0 < ε)
    {q : ℝ × ℝ} (hq : q ∈ symBox h₁ h₂) (hmin : IsMinOn (redE ε γ) (symBox h₁ h₂) q) :
    q.2 = -h₂ ∨ q.1 = h₁ := by
  rw [mem_symBox] at hq
  rcases eq_or_lt_of_le hh₁ with rfl | hh₁_pos
  · right; linarith
  · rcases eq_or_lt_of_le hq.2.1 with hy_bot | hy_gt_bot
    · exact Or.inl hy_bot.symm
    · rcases eq_or_lt_of_le hq.1.2 with hx_right | hx_lt_right
      · exact Or.inr hx_right
      · rcases eq_or_lt_of_le hq.2.2 with hy_top | hy_lt_top
        · exfalso
          exact not_isMinOn_symBox_of_add_pos hε (mem_symBox.mpr hq) (by linarith) hmin
        · rcases eq_or_lt_of_le hq.1.1 with hx_left | hx_gt_left
          · exfalso
            have hq_eq : q = (-h₁, q.2) := Prod.ext hx_left.symm rfl
            rw [hq_eq] at hmin
            exact not_isMinOn_symBox_left hh₁_pos hlen hγ hε hy_gt_bot hy_lt_top.le hmin
          · exfalso
            exact not_isMinOn_symBox_interior hγ ⟨hx_gt_left, hx_lt_right⟩
              ⟨hy_gt_bot, hy_lt_top⟩ hmin

private lemma redE_eq_of_isMinOn_of_one_lt_gamma {ε γ h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hlen : h₁ < h₂) (hγ : 1 < γ) (hε : 0 < ε)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ symBox h₁ h₂) (hq₂ : q₂ ∈ symBox h₁ h₂)
    (hm₁ : IsMinOn (redE ε γ) (symBox h₁ h₂) q₁)
    (hm₂ : IsMinOn (redE ε γ) (symBox h₁ h₂) q₂) : q₁ = q₂ := by
  let xB := γ * h₂ - ε / 2
  let yR := -γ * h₁ - ε / 2
  let pB : ℝ × ℝ := (min h₁ (max (-h₁) xB), -h₂)
  let pR : ℝ × ℝ := (h₁, min h₂ (max (-h₂) yR))
  have hh₁_2 : -h₁ ≤ h₁ := by linarith
  have hh₂_2 : -h₂ ≤ h₂ := by linarith
  have hpB_mem : pB ∈ symBox h₁ h₂ :=
    mem_symBox.mpr ⟨(sq_sub_clamped_ge hh₁_2 ⟨le_rfl, hh₁_2⟩).1, ⟨le_rfl, hh₂_2⟩⟩
  have hpR_mem : pR ∈ symBox h₁ h₂ :=
    mem_symBox.mpr ⟨⟨hh₁_2, le_rfl⟩, (sq_sub_clamped_ge hh₂_2 ⟨le_rfl, hh₂_2⟩).1⟩
  have hbot_eq : ∀ q : ℝ × ℝ, q ∈ symBox h₁ h₂ → IsMinOn (redE ε γ) (symBox h₁ h₂) q →
      q.2 = -h₂ → q = pB := by
    intro q hq hmin hq2
    have hcl := (sq_sub_clamped_ge (c := xB) hh₁_2 (mem_symBox.mp hq).1).2
    have hle := isMinOn_iff.mp hmin pB hpB_mem
    have hid : redE ε γ q - redE ε γ pB = (q.1 - xB) ^ 2 - (pB.1 - xB) ^ 2 := by
      dsimp [redE, pB, xB]; rw [hq2]; ring
    have hx : q.1 = pB.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _)))
    exact Prod.ext hx hq2
  have hright_eq : ∀ q : ℝ × ℝ, q ∈ symBox h₁ h₂ → IsMinOn (redE ε γ) (symBox h₁ h₂) q →
      q.1 = h₁ → q = pR := by
    intro q hq hmin hq1
    have hcl := (sq_sub_clamped_ge (c := yR) hh₂_2 (mem_symBox.mp hq).2).2
    have hle := isMinOn_iff.mp hmin pR hpR_mem
    have hid : redE ε γ q - redE ε γ pR = (q.2 - yR) ^ 2 - (pR.2 - yR) ^ 2 := by
      dsimp [redE, pR, yR]; rw [hq1]; ring
    have hy : q.2 = pR.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _)))
    exact Prod.ext hq1 hy
  have hcompat : h₁ ≤ xB ∨ yR ≤ -h₂ := by
    by_contra! hboth; dsimp [xB, yR] at hboth; nlinarith
  rcases hcompat with hxB_ge | hyR_le
  · have hpB_eq : pB = (h₁, -h₂) :=
      Prod.ext (by dsimp [pB]; simp [max_eq_right (by linarith : -h₁ ≤ xB), min_eq_left hxB_ge]) rfl
    have h_all : ∀ q : ℝ × ℝ, q ∈ symBox h₁ h₂ → IsMinOn (redE ε γ) (symBox h₁ h₂) q →
        q = pR := fun q hq hmin ↦ by
      rcases isMinOn_symBox_mem_bottom_or_right hh₁.le hlen hγ hε hq hmin with hbot | hright
      · exact hright_eq q hq hmin (by rw [hbot_eq q hq hmin hbot, hpB_eq])
      · exact hright_eq q hq hmin hright
    exact (h_all q₁ hq₁ hm₁).trans (h_all q₂ hq₂ hm₂).symm
  · have hpR_eq : pR = (h₁, -h₂) :=
      Prod.ext rfl (by dsimp [pR]; simp [max_eq_left hyR_le, min_eq_right hh₂_2])
    have h_all : ∀ q : ℝ × ℝ, q ∈ symBox h₁ h₂ → IsMinOn (redE ε γ) (symBox h₁ h₂) q →
        q = pB := fun q hq hmin ↦ by
      rcases isMinOn_symBox_mem_bottom_or_right hh₁.le hlen hγ hε hq hmin with hbot | hright
      · exact hbot_eq q hq hmin hbot
      · exact hbot_eq q hq hmin (by rw [hright_eq q hq hmin hright, hpR_eq])
    exact (h_all q₁ hq₁ hm₁).trans (h_all q₂ hq₂ hm₂).symm

/-- When $\gamma > 1$, $\varepsilon > 0$, $j_1^+ \le j_1^-$, and
$j_1^- - j_1^+ < j_2^- - j_2^+$, every minimizer of `twoRoadLocalEnergy` on `twoRoadBox` lies on
either the bottom side ($j_2 = j_2^+$) or the right side ($j_1 = j_1^-$). -/
theorem isMinOn_twoRoadLocalEnergy_mem_bottom_or_right
    {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ} {p : ℝ × ℝ}
    (hj₁ : j₁Plus ≤ j₁Minus) (hlen : j₁Minus - j₁Plus < j₂Minus - j₂Plus)
    (hγ : 1 < γ) (hε : 0 < ε)
    (hp : p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus)
    (hmin : IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
      (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p) :
    p.2 = j₂Plus ∨ p.1 = j₁Minus := by
  let q : ℝ × ℝ := (p.1 - twoRoadCenter j₁Plus j₁Minus, p.2 - twoRoadCenter j₂Plus j₂Minus)
  have hp_eq : p = (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) := by
    ext <;> simp [q]
  rw [hp_eq] at hp hmin
  have hq := center_add_mem_box_iff.mp hp
  have hq_min := isMinOn_center_add_iff.mp hmin
  have hh₁ : 0 ≤ twoRoadHalfLen j₁Plus j₁Minus := by simp; linarith
  have hhlen : twoRoadHalfLen j₁Plus j₁Minus < twoRoadHalfLen j₂Plus j₂Minus := by simp; linarith
  rcases isMinOn_symBox_mem_bottom_or_right hh₁ hhlen hγ hε hq hq_min with hbot | hright
  · left; dsimp [q, twoRoadCenter, twoRoadHalfLen] at hbot; linarith
  · right; dsimp [q, twoRoadCenter, twoRoadHalfLen] at hright; linarith

/-- Existence and uniqueness of the constrained minimizer of `twoRoadLocalEnergy` on `twoRoadBox`
for $j_k^+ \le j_k^-$, $j_1^- - j_1^+ < j_2^- - j_2^+$, $\gamma \in [0, 1) \cup (1, \infty)$, and
$\varepsilon > 0$. -/
theorem existsUnique_isMinOn_twoRoadLocalEnergy
    {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (hj₁ : j₁Plus ≤ j₁Minus) (hj₂ : j₂Plus ≤ j₂Minus)
    (hlen : j₁Minus - j₁Plus < j₂Minus - j₂Plus)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≠ 1) (hε : 0 < ε) :
    ∃! p, p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus ∧
      IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
        (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p := by
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := exists_isMinOn_twoRoadLocalEnergy hj₁ hj₂
  refine ⟨p₀, ⟨hp₀_mem, hp₀_min⟩, fun p ⟨hp_mem, hp_min⟩ ↦ ?_⟩
  let q : ℝ × ℝ := (p.1 - twoRoadCenter j₁Plus j₁Minus, p.2 - twoRoadCenter j₂Plus j₂Minus)
  let q₀ : ℝ × ℝ := (p₀.1 - twoRoadCenter j₁Plus j₁Minus, p₀.2 - twoRoadCenter j₂Plus j₂Minus)
  have hp_eq : p = (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) := by
    ext <;> simp [q]
  have hp₀_eq : p₀ =
      (twoRoadCenter j₁Plus j₁Minus + q₀.1, twoRoadCenter j₂Plus j₂Minus + q₀.2) := by
    ext <;> simp [q₀]
  have hq := center_add_mem_box_iff.mp (hp_eq ▸ hp_mem)
  have hq₀ := center_add_mem_box_iff.mp (hp₀_eq ▸ hp₀_mem)
  have hm := isMinOn_center_add_iff.mp (hp_eq ▸ hp_min)
  have hm₀ := isMinOn_center_add_iff.mp (hp₀_eq ▸ hp₀_min)
  have hqq₀ : q = q₀ := by
    rcases lt_or_gt_of_ne hγ₁ with hγ_lt | hγ_gt
    · exact redE_eq_of_isMinOn_of_gamma_lt_one hγ₀ hγ_lt hq hq₀ hm hm₀
    · have hh₁ : 0 ≤ twoRoadHalfLen j₁Plus j₁Minus := by simp; linarith
      have hhlen : twoRoadHalfLen j₁Plus j₁Minus < twoRoadHalfLen j₂Plus j₂Minus := by
        simp; linarith
      rcases eq_or_lt_of_le hh₁ with hh₁_zero | hh₁_pos
      · rw [← hh₁_zero] at hq hq₀ hm hm₀
        exact redE_eq_of_isMinOn_of_h₁_zero hq hq₀ hm hm₀
      · exact redE_eq_of_isMinOn_of_one_lt_gamma hh₁_pos hhlen hγ_gt hε hq hq₀ hm hm₀
  rw [hp_eq, hp₀_eq, hqq₀]

/-- Counterexample to the intermediate claim that $(j_1^*, j_2^*) \notin (j_1^+, j_1^-) \times
(j_2^+, j_2^-)$ forces the bottom-left corner $(j_1^+, j_2^+)$ to minimize `twoRoadLocalEnergy`
when $\gamma > 1$: for $\varepsilon = 6$, $\gamma = 2$, $[j_1^+, j_1^-] = [-1, 1]$, and
$[j_2^+, j_2^-] = [-4, 4]$, the critical point $(-1, -1)$ lies outside $(-1, 1) \times (-4, 4)$,
yet $E(1, -4) < E(-1, -4)$. -/
theorem twoRoadLocalEnergy_case1_counterexample :
    ∃ (ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ),
      j₁Plus ≤ j₁Minus ∧ j₂Plus ≤ j₂Minus ∧
      j₁Minus - j₁Plus < j₂Minus - j₂Plus ∧ 1 < γ ∧ 0 < ε ∧
      twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus ∉
        Set.Ioo j₁Plus j₁Minus ×ˢ Set.Ioo j₂Plus j₂Minus ∧
      ¬ IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
        (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) (j₁Plus, j₂Plus) := by
  refine ⟨6, 2, 1, -1, 4, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · norm_num [twoRoadCritPoint_def, Set.mem_prod, Set.mem_Ioo]
  · intro hmin
    have hmem : ((1 : ℝ), (-4 : ℝ)) ∈ twoRoadBox (-1) 1 (-4) 4 := by
      rw [mem_twoRoadBox]; norm_num
    have hle := isMinOn_iff.mp hmin (1, -4) hmem
    norm_num [twoRoadLocalEnergy_apply, twoRoadLocalK_apply, twoRoadLocalI_apply] at hle

/-! ### 3. Exceptional Cases ($\ell_1 = \ell_2$, $\varepsilon = 0$, and $\gamma = 1$) -/

private lemma twoRoadCritCoord_mem_Ioo_iff {ε γ jPlus jMinus : ℝ} (hε : 0 < ε) (hγ : -1 < γ) :
    twoRoadCritCoord ε γ jPlus jMinus ∈ Set.Ioo jPlus jMinus ↔
      ε < (γ + 1) * (jMinus - jPlus) := by
  have h2γ : 0 < 2 * (γ + 1) := by linarith
  simp only [Set.mem_Ioo, twoRoadCritCoord_apply]
  have hleft : jPlus < (jPlus + jMinus) / 2 - ε / (2 * (γ + 1)) ↔
      ε < (γ + 1) * (jMinus - jPlus) := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h2γ]
    constructor <;> intro h <;> linarith
  have hright : (jPlus + jMinus) / 2 - ε / (2 * (γ + 1)) < jMinus ↔
      -ε < (γ + 1) * (jMinus - jPlus) := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ h2γ]
    constructor <;> intro h <;> linarith
  rw [hleft, hright]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

/-- When $\varepsilon > 0$ and $\gamma > -1$, the critical point $(j_1^*, j_2^*)$ belongs to the
open rectangle $(j_1^+, j_1^-) \times (j_2^+, j_2^-)$ if and only if
$\varepsilon < (\gamma + 1)(j_1^- - j_1^+)$ and $\varepsilon < (\gamma + 1)(j_2^- - j_2^+)$. -/
theorem twoRoadCritPoint_mem_Ioo_iff
    {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ} (hε : 0 < ε) (hγ : -1 < γ) :
    twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus ∈
        Set.Ioo j₁Plus j₁Minus ×ˢ Set.Ioo j₂Plus j₂Minus ↔
      ε < (γ + 1) * (j₁Minus - j₁Plus) ∧ ε < (γ + 1) * (j₂Minus - j₂Plus) := by
  rw [twoRoadCritPoint_def, Set.mem_prod, twoRoadCritCoord_mem_Ioo_iff hε hγ,
    twoRoadCritCoord_mem_Ioo_iff hε hγ]

private lemma isMinOn_symBox_eq_len_iff {ε γ h : ℝ}
    (hh : 0 < h) (hγ : 1 < γ) (hε : 0 < ε) (hε_h : ε < 2 * (γ + 1) * h) (q : ℝ × ℝ) :
    (q ∈ symBox h h ∧ IsMinOn (redE ε γ) (symBox h h) q) ↔
      q = (min h (γ * h - ε / 2), -h) ∨ q = (-h, min h (γ * h - ε / 2)) := by
  have hhh : -h ≤ h := by linarith
  have hx₀_gt : -h < γ * h - ε / 2 := by nlinarith
  generalize hu_def : min h (γ * h - ε / 2) = u
  have hu_gt : -h < u := by rw [← hu_def]; exact lt_min (by linarith) hx₀_gt
  have hu_le : u ≤ h := by rw [← hu_def]; exact min_le_left _ _
  have hu_cl : min h (max (-h) (γ * h - ε / 2)) = u := by
    rw [max_eq_right hx₀_gt.le, hu_def]
  have hu_mem : (u, -h) ∈ symBox h h := mem_symBox.mpr ⟨⟨hu_gt.le, hu_le⟩, ⟨le_rfl, hhh⟩⟩
  have hv_mem : (-h, u) ∈ symBox h h := mem_symBox.mpr ⟨⟨le_rfl, hhh⟩, ⟨hu_gt.le, hu_le⟩⟩
  have hside_bound : ∀ z : ℝ, -h ≤ z ∧ z ≤ h →
      (z - u) ^ 2 ≤ redE ε γ (z, -h) - redE ε γ (u, -h) := fun z hz ↦ by
    have hcl := (sq_sub_clamped_ge (c := γ * h - ε / 2) hhh hz).2
    rw [hu_cl] at hcl
    have hid : redE ε γ (z, -h) - redE ε γ (u, -h) =
        (z - (γ * h - ε / 2)) ^ 2 - (u - (γ * h - ε / 2)) ^ 2 := by dsimp [redE]; ring
    linarith
  have hbot_left : ∀ r : ℝ × ℝ, r ∈ symBox h h → r.2 = -h ∨ r.1 = -h →
      redE ε γ (u, -h) ≤ redE ε γ r ∧
        (redE ε γ r ≤ redE ε γ (u, -h) → r = (u, -h) ∨ r = (-h, u)) := by
    intro r hr hbl
    rw [mem_symBox] at hr
    rcases hbl with hbot | hleft
    · have hbd := hside_bound r.1 hr.1
      have hr_eq : redE ε γ r = redE ε γ (r.1, -h) := by rw [← hbot]
      rw [← hr_eq] at hbd
      refine ⟨by linarith [sq_nonneg (r.1 - u)], fun hle ↦ Or.inl ?_⟩
      have h0 : (r.1 - u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)) hbot
    · have hbd := hside_bound r.2 hr.2
      have hr_eq : redE ε γ r = redE ε γ (r.2, -h) := by
        rcases r with ⟨rx, ry⟩
        rw [show rx = -h from hleft]; dsimp [redE]; ring
      rw [← hr_eq] at hbd
      refine ⟨by linarith [sq_nonneg (r.2 - u)], fun hle ↦ Or.inr ?_⟩
      have h0 : (r.2 - u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact Prod.ext hleft (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hbl_of_min : ∀ r : ℝ × ℝ, r ∈ symBox h h → IsMinOn (redE ε γ) (symBox h h) r →
      r.2 = -h ∨ r.1 = -h := by
    intro r hr_mem hr_min
    have hr_bounds := mem_symBox.mp hr_mem
    by_contra! hnot
    have hy_gt : -h < r.2 := lt_of_le_of_ne hr_bounds.2.1 hnot.1.symm
    have hx_gt : -h < r.1 := lt_of_le_of_ne hr_bounds.1.1 hnot.2.symm
    rcases eq_or_lt_of_le hr_bounds.1.2 with hx_top | hx_lt
    · exact not_isMinOn_symBox_of_add_pos hε hr_mem (by linarith) hr_min
    · rcases eq_or_lt_of_le hr_bounds.2.2 with hy_top | hy_lt
      · exact not_isMinOn_symBox_of_add_pos hε hr_mem (by linarith) hr_min
      · exact not_isMinOn_symBox_interior hγ ⟨hx_gt, hx_lt⟩ ⟨hy_gt, hy_lt⟩ hr_min
  have hcomp : IsCompact (symBox h h) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (redE ε γ) (symBox h h) :=
    (show Continuous (redE ε γ) by
      change Continuous fun q : ℝ × ℝ ↦
        q.1 ^ 2 + q.2 ^ 2 + 2 * γ * q.1 * q.2 + ε * (q.1 + q.2)
      fun_prop).continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hcomp.exists_isMinOn ⟨(u, -h), hu_mem⟩ hcont
  have hle_u := (hbot_left q₀ hq₀_mem (hbl_of_min q₀ hq₀_mem hq₀_min)).1
  have hu_min : IsMinOn (redE ε γ) (symBox h h) (u, -h) :=
    isMinOn_iff.mpr fun r hr ↦ le_trans hle_u (isMinOn_iff.mp hq₀_min r hr)
  have hv_val : redE ε γ (-h, u) = redE ε γ (u, -h) := by dsimp [redE]; ring
  have hv_min : IsMinOn (redE ε γ) (symBox h h) (-h, u) :=
    isMinOn_iff.mpr fun r hr ↦ hv_val ▸ isMinOn_iff.mp hu_min r hr
  exact ⟨fun ⟨hqm, hqmin⟩ ↦
      (hbot_left q hqm (hbl_of_min q hqm hqmin)).2 (isMinOn_iff.mp hqmin (u, -h) hu_mem),
    fun hor ↦ hor.elim (fun h ↦ h ▸ ⟨hu_mem, hu_min⟩) (fun h ↦ h ▸ ⟨hv_mem, hv_min⟩)⟩

/-- Equal-length exceptional case ($\ell_1 = \ell_2 > 0$, $\gamma > 1$, $\varepsilon > 0$): when
the critical point $(j_1^*, j_2^*)$ belongs to $(j_1^+, j_1^-) \times (j_2^+, j_2^-)$, the set of
minimizers of `twoRoadLocalEnergy` on `twoRoadBox` consists of exactly two distinct points,
related by reflection across the line $j_1 - j_2 = j_1^* - j_2^*$. -/
theorem twoRoadLocalEnergy_two_minimizers_of_eq_len
    {ε γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (hj₁ : j₁Plus < j₁Minus) (hlen : j₁Minus - j₁Plus = j₂Minus - j₂Plus)
    (hγ : 1 < γ) (hε : 0 < ε)
    (hcrit : twoRoadCritPoint ε γ j₁Minus j₁Plus j₂Minus j₂Plus ∈
      Set.Ioo j₁Plus j₁Minus ×ˢ Set.Ioo j₂Plus j₂Minus) :
    let h := twoRoadHalfLen j₁Plus j₁Minus
    let p₁ : ℝ × ℝ := (min j₁Minus (twoRoadCenter j₁Plus j₁Minus + γ * h - ε / 2), j₂Plus)
    let p₂ : ℝ × ℝ := (j₁Plus, min j₂Minus (twoRoadCenter j₂Plus j₂Minus + γ * h - ε / 2))
    p₁ ≠ p₂ ∧
      p₂ = (p₁.2 + twoRoadCritCoord ε γ j₁Plus j₁Minus - twoRoadCritCoord ε γ j₂Plus j₂Minus,
            p₁.1 + twoRoadCritCoord ε γ j₂Plus j₂Minus - twoRoadCritCoord ε γ j₁Plus j₁Minus) ∧
      {p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus |
        IsMinOn (twoRoadLocalEnergy ε γ j₁Minus j₁Plus j₂Minus j₂Plus)
          (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p} = {p₁, p₂} := by
  intro h p₁ p₂
  have hh_pos : 0 < h := by simp [h]; linarith
  have hh₂_eq : twoRoadHalfLen j₂Plus j₂Minus = h := by simp [h]; linarith
  have hε_bound : ε < (γ + 1) * (j₁Minus - j₁Plus) :=
    ((twoRoadCritPoint_mem_Ioo_iff hε (by linarith)).mp hcrit).1
  have hε_h : ε < 2 * (γ + 1) * h := by simp [h]; linarith
  let u := min h (γ * h - ε / 2)
  have hu_gt : -h < u := lt_min (by linarith) (by nlinarith)
  have hp₁_shift : p₁ =
      (twoRoadCenter j₁Plus j₁Minus + u, twoRoadCenter j₂Plus j₂Minus + (-h)) := by
    refine Prod.ext ?_ ?_
    · change min j₁Minus (twoRoadCenter j₁Plus j₁Minus + γ * h - ε / 2) =
        twoRoadCenter j₁Plus j₁Minus + min h (γ * h - ε / 2)
      have hc₁ : j₁Minus = twoRoadCenter j₁Plus j₁Minus + h := by
        simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h]; ring
      rcases le_total h (γ * h - ε / 2) with hle | hge
      · rw [min_eq_left hle, min_eq_left (by linarith)]; exact hc₁
      · rw [min_eq_right hge, min_eq_right (by linarith)]; ring
    · change j₂Plus = twoRoadCenter j₂Plus j₂Minus + (-h)
      simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h]; linarith
  have hp₂_shift : p₂ =
      (twoRoadCenter j₁Plus j₁Minus + (-h), twoRoadCenter j₂Plus j₂Minus + u) := by
    refine Prod.ext ?_ ?_
    · change j₁Plus = twoRoadCenter j₁Plus j₁Minus + (-h)
      simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h]; ring
    · change min j₂Minus (twoRoadCenter j₂Plus j₂Minus + γ * h - ε / 2) =
        twoRoadCenter j₂Plus j₂Minus + min h (γ * h - ε / 2)
      have hc₂ : j₂Minus = twoRoadCenter j₂Plus j₂Minus + h := by
        simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h]; linarith
      rcases le_total h (γ * h - ε / 2) with hle | hge
      · rw [min_eq_left hle, min_eq_left (by linarith)]; exact hc₂
      · rw [min_eq_right hge, min_eq_right (by linarith)]; ring
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq ↦ by
    have hfst := congrArg Prod.fst heq
    rw [hp₁_shift, hp₂_shift] at hfst; dsimp at hfst; linarith
  have hrefl : p₂ =
      (p₁.2 + twoRoadCritCoord ε γ j₁Plus j₁Minus - twoRoadCritCoord ε γ j₂Plus j₂Minus,
       p₁.1 + twoRoadCritCoord ε γ j₂Plus j₂Minus - twoRoadCritCoord ε γ j₁Plus j₁Minus) := by
    rw [hp₁_shift, hp₂_shift]
    ext <;> simp [twoRoadCritCoord_apply, twoRoadCenter_apply] <;> ring
  refine ⟨hp₁_ne_p₂, hrefl, ?_⟩
  ext p
  simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  let q : ℝ × ℝ := (p.1 - twoRoadCenter j₁Plus j₁Minus, p.2 - twoRoadCenter j₂Plus j₂Minus)
  have hp_eq : p = (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) := by
    ext <;> simp [q]
  rw [hp_eq, center_add_mem_box_iff, isMinOn_center_add_iff]
  change (q ∈ symBox h (twoRoadHalfLen j₂Plus j₂Minus) ∧
      IsMinOn (redE ε γ) (symBox h (twoRoadHalfLen j₂Plus j₂Minus)) q) ↔ _
  rw [hh₂_eq, isMinOn_symBox_eq_len_iff hh_pos hγ hε hε_h, hp₁_shift, hp₂_shift]
  change (q = (u, -h) ∨ q = (-h, u)) ↔ _
  constructor
  · rintro (hq_eq | hq_eq) <;> rw [hq_eq] <;> simp
  · rintro (h1 | h2)
    · left; refine Prod.ext ?_ ?_
      · have hfst := congrArg Prod.fst h1; dsimp at hfst; linarith
      · have hsnd := congrArg Prod.snd h1; dsimp at hsnd; linarith
    · right; refine Prod.ext ?_ ?_
      · have hfst := congrArg Prod.fst h2; dsimp at hfst; linarith
      · have hsnd := congrArg Prod.snd h2; dsimp at hsnd; linarith

private lemma isMinOn_symBox_eps_zero_iff {γ h₁ h₂ : ℝ}
    (hh₁_pos : 0 < h₁) (hhlen : h₁ ≤ h₂) (hγ : 1 < γ) (q : ℝ × ℝ) :
    (q ∈ symBox h₁ h₂ ∧ IsMinOn (redE 0 γ) (symBox h₁ h₂) q) ↔
      q = (h₁, -min h₂ (γ * h₁)) ∨ q = (-h₁, min h₂ (γ * h₁)) := by
  have hh₂_pos : 0 < h₂ := lt_of_lt_of_le hh₁_pos hhlen
  generalize hv_def : min h₂ (γ * h₁) = v
  have hv_le : v ≤ h₂ := by rw [← hv_def]; exact min_le_left _ _
  have hv_pos : 0 < v := by rw [← hv_def]; exact lt_min hh₂_pos (mul_pos (by linarith) hh₁_pos)
  have hmem₁ : (h₁, -v) ∈ symBox h₁ h₂ :=
    mem_symBox.mpr ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
  have hmem₂ : (-h₁, v) ∈ symBox h₁ h₂ :=
    mem_symBox.mpr ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, hv_le⟩⟩
  have hpointwise : ∀ r : ℝ × ℝ, r ∈ symBox h₁ h₂ →
      redE 0 γ (h₁, -v) ≤ redE 0 γ r ∧
        (redE 0 γ r ≤ redE 0 γ (h₁, -v) → r = (h₁, -v) ∨ r = (-h₁, v)) := by
    intro r hr
    rw [mem_symBox] at hr
    have hxr_sq : r.1 ^ 2 ≤ h₁ ^ 2 := by nlinarith
    rcases le_or_gt (γ * h₁) h₂ with hγh₁_le | hγh₁_gt
    · have hv_eq : v = γ * h₁ := by rw [← hv_def, min_eq_right hγh₁_le]
      have hid : redE 0 γ r - redE 0 γ (h₁, -v) =
          (r.2 + γ * r.1) ^ 2 + (γ ^ 2 - 1) * (h₁ ^ 2 - r.1 ^ 2) := by
        dsimp [redE]; rw [hv_eq]; ring
      have hγ2 : 0 < γ ^ 2 - 1 := by nlinarith
      have hnonneg : 0 ≤ (r.2 + γ * r.1) ^ 2 + (γ ^ 2 - 1) * (h₁ ^ 2 - r.1 ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hγ2.le (by linarith))
      refine ⟨by linarith, fun hle ↦ ?_⟩
      have h1 : (r.2 + γ * r.1) ^ 2 = 0 := by nlinarith [sq_nonneg (r.2 + γ * r.1)]
      have h2 : h₁ ^ 2 - r.1 ^ 2 = 0 :=
        (mul_eq_zero.mp (le_antisymm (by linarith)
          (mul_nonneg hγ2.le (by linarith)))).resolve_left hγ2.ne'
      have hy : r.2 = -γ * r.1 := by linarith [sq_eq_zero_iff.mp h1]
      have hfac : (r.1 - h₁) * (r.1 + h₁) = 0 := by
        have : (r.1 - h₁) * (r.1 + h₁) = -(h₁ ^ 2 - r.1 ^ 2) := by ring
        linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · have hx : r.1 = h₁ := by linarith
        exact Or.inl (Prod.ext hx (by rw [hy, hx, hv_eq]; ring))
      · have hx : r.1 = -h₁ := by linarith
        exact Or.inr (Prod.ext hx (by rw [hy, hx, hv_eq]; ring))
    · have hv_eq : v = h₂ := by rw [← hv_def, min_eq_left hγh₁_gt.le]
      rcases le_or_gt ((γ * r.1) ^ 2) (h₂ ^ 2) with hγx_le | hγx_gt
      · have hid : γ ^ 2 * (redE 0 γ r - redE 0 γ (h₁, -v)) =
            γ ^ 2 * (r.2 + γ * r.1) ^ 2 + (γ ^ 2 - 1) * (h₂ ^ 2 - (γ * r.1) ^ 2) +
              (γ * h₁ - h₂) * ((2 * γ ^ 2 - 1) * h₂ - γ * h₁) := by
          dsimp [redE]; rw [hv_eq]; ring
        have hfac_pos : 0 < (2 * γ ^ 2 - 1) * h₂ - γ * h₁ := by
          have hstep : (2 * γ ^ 2 - 1) * h₁ - γ * h₁ = (γ - 1) * (2 * γ + 1) * h₁ := by ring
          have hpos1 : 0 < (γ - 1) * (2 * γ + 1) * h₁ :=
            mul_pos (mul_pos (by linarith) (by linarith)) hh₁_pos
          have h2γ_pos : 0 < 2 * γ ^ 2 - 1 := by nlinarith
          have hmon : (2 * γ ^ 2 - 1) * h₁ ≤ (2 * γ ^ 2 - 1) * h₂ :=
            mul_le_mul_of_nonneg_left hhlen h2γ_pos.le
          linarith
        have hlast_pos : 0 < (γ * h₁ - h₂) * ((2 * γ ^ 2 - 1) * h₂ - γ * h₁) :=
          mul_pos (by linarith) hfac_pos
        have hstrict : 0 < γ ^ 2 * (redE 0 γ r - redE 0 γ (h₁, -v)) := by
          rw [hid]
          have h1 : 0 ≤ γ ^ 2 * (r.2 + γ * r.1) ^ 2 := by positivity
          have h2 : 0 ≤ (γ ^ 2 - 1) * (h₂ ^ 2 - (γ * r.1) ^ 2) :=
            mul_nonneg (by nlinarith) (by linarith)
          linarith
        have hdiff_pos : 0 < redE 0 γ r - redE 0 γ (h₁, -v) :=
          pos_of_mul_pos_right hstrict (by positivity)
        exact ⟨by linarith, fun hle ↦ absurd hle (by linarith)⟩
      · have hγx_cases : h₂ < γ * r.1 ∨ γ * r.1 < -h₂ := by
          by_contra! hmid; nlinarith
        rcases hγx_cases with hpos_x | hneg_x
        · have hid : redE 0 γ r - redE 0 γ (h₁, -v) =
              (r.2 + h₂) * (r.2 - h₂ + 2 * γ * r.1) +
                (h₁ - r.1) * (2 * γ * h₂ - r.1 - h₁) := by
            dsimp [redE]; rw [hv_eq]; ring
          have hf1 : 0 < r.2 - h₂ + 2 * γ * r.1 := by linarith
          have hf2 : 0 < 2 * γ * h₂ - r.1 - h₁ := by
            have : h₂ < γ * h₂ := lt_mul_of_one_lt_left hh₂_pos hγ
            linarith
          have ht1 : 0 ≤ (r.2 + h₂) * (r.2 - h₂ + 2 * γ * r.1) :=
            mul_nonneg (by linarith) hf1.le
          have ht2 : 0 ≤ (h₁ - r.1) * (2 * γ * h₂ - r.1 - h₁) :=
            mul_nonneg (by linarith) hf2.le
          refine ⟨by linarith, fun hle ↦ Or.inl ?_⟩
          have hz1 : r.2 + h₂ = 0 :=
            (mul_eq_zero.mp (by linarith : (r.2 + h₂) * (r.2 - h₂ + 2 * γ * r.1) = 0)).resolve_right
              hf1.ne'
          have hz2 : h₁ - r.1 = 0 :=
            (mul_eq_zero.mp (by linarith : (h₁ - r.1) * (2 * γ * h₂ - r.1 - h₁) = 0)).resolve_right
              hf2.ne'
          exact Prod.ext (by linarith) (by rw [hv_eq]; linarith)
        · have hid : redE 0 γ r - redE 0 γ (h₁, -v) =
              (h₂ - r.2) * (-2 * γ * r.1 - h₂ - r.2) +
                (h₁ + r.1) * (2 * γ * h₂ + r.1 - h₁) := by
            dsimp [redE]; rw [hv_eq]; ring
          have hf1 : 0 < -2 * γ * r.1 - h₂ - r.2 := by linarith
          have hf2 : 0 < 2 * γ * h₂ + r.1 - h₁ := by
            have : h₂ < γ * h₂ := lt_mul_of_one_lt_left hh₂_pos hγ
            linarith
          have ht1 : 0 ≤ (h₂ - r.2) * (-2 * γ * r.1 - h₂ - r.2) :=
            mul_nonneg (by linarith) hf1.le
          have ht2 : 0 ≤ (h₁ + r.1) * (2 * γ * h₂ + r.1 - h₁) :=
            mul_nonneg (by linarith) hf2.le
          refine ⟨by linarith, fun hle ↦ Or.inr ?_⟩
          have hz1 : h₂ - r.2 = 0 :=
            (mul_eq_zero.mp
              (by linarith : (h₂ - r.2) * (-2 * γ * r.1 - h₂ - r.2) = 0)).resolve_right hf1.ne'
          have hz2 : h₁ + r.1 = 0 :=
            (mul_eq_zero.mp (by linarith : (h₁ + r.1) * (2 * γ * h₂ + r.1 - h₁) = 0)).resolve_right
              hf2.ne'
          exact Prod.ext (by linarith) (by rw [hv_eq]; linarith)
  have hm₁ : IsMinOn (redE 0 γ) (symBox h₁ h₂) (h₁, -v) :=
    isMinOn_iff.mpr fun r hr ↦ (hpointwise r hr).1
  have heq_val : redE 0 γ (-h₁, v) = redE 0 γ (h₁, -v) := by dsimp [redE]; ring
  have hm₂ : IsMinOn (redE 0 γ) (symBox h₁ h₂) (-h₁, v) :=
    isMinOn_iff.mpr fun r hr ↦ heq_val ▸ (hpointwise r hr).1
  exact ⟨fun ⟨hqm, hqmin⟩ ↦ (hpointwise q hqm).2 (isMinOn_iff.mp hqmin _ hmem₁),
    fun hor ↦ hor.elim (fun h ↦ h ▸ ⟨hmem₁, hm₁⟩) (fun h ↦ h ▸ ⟨hmem₂, hm₂⟩)⟩

/-- Zero-drift exceptional case ($\varepsilon = 0$, $\gamma > 1$, $0 < \ell_1 \le \ell_2$): the
critical point of $E$ is the center $(j_1^0, j_2^0)$ of `twoRoadBox`, and the set of minimizers on
`twoRoadBox` consists of exactly two distinct points symmetric around $(j_1^0, j_2^0)$. -/
theorem twoRoadLocalEnergy_two_minimizers_of_eps_zero
    {γ j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (hj₁ : j₁Plus < j₁Minus) (hlen : j₁Minus - j₁Plus ≤ j₂Minus - j₂Plus) (hγ : 1 < γ) :
    let h₁ := twoRoadHalfLen j₁Plus j₁Minus
    let p₁ : ℝ × ℝ := (j₁Minus, max j₂Plus (twoRoadCenter j₂Plus j₂Minus - γ * h₁))
    let p₂ : ℝ × ℝ := (j₁Plus, min j₂Minus (twoRoadCenter j₂Plus j₂Minus + γ * h₁))
    twoRoadCritPoint 0 γ j₁Minus j₁Plus j₂Minus j₂Plus =
        (twoRoadCenter j₁Plus j₁Minus, twoRoadCenter j₂Plus j₂Minus) ∧
      p₁ ≠ p₂ ∧
      (p₁.1 + p₂.1) / 2 = twoRoadCenter j₁Plus j₁Minus ∧
      (p₁.2 + p₂.2) / 2 = twoRoadCenter j₂Plus j₂Minus ∧
      {p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus |
        IsMinOn (twoRoadLocalEnergy 0 γ j₁Minus j₁Plus j₂Minus j₂Plus)
          (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p} = {p₁, p₂} := by
  intro h₁ p₁ p₂
  let h₂ := twoRoadHalfLen j₂Plus j₂Minus
  have hh₁_pos : 0 < h₁ := by simp [h₁]; linarith
  have hhlen : h₁ ≤ h₂ := by simp [h₁, h₂]; linarith
  let v := min h₂ (γ * h₁)
  have hp₁_shift : p₁ =
      (twoRoadCenter j₁Plus j₁Minus + h₁, twoRoadCenter j₂Plus j₂Minus + (-v)) := by
    refine Prod.ext ?_ ?_
    · change j₁Minus = twoRoadCenter j₁Plus j₁Minus + h₁
      simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h₁]; ring
    · change max j₂Plus (twoRoadCenter j₂Plus j₂Minus - γ * h₁) =
        twoRoadCenter j₂Plus j₂Minus + (-min h₂ (γ * h₁))
      have hc₂ : j₂Plus = twoRoadCenter j₂Plus j₂Minus - h₂ := by
        simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h₂]; ring
      rcases le_total h₂ (γ * h₁) with hle | hge
      · rw [min_eq_left hle, max_eq_left (by linarith)]; linarith
      · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
  have hp₂_shift : p₂ =
      (twoRoadCenter j₁Plus j₁Minus + (-h₁), twoRoadCenter j₂Plus j₂Minus + v) := by
    refine Prod.ext ?_ ?_
    · change j₁Plus = twoRoadCenter j₁Plus j₁Minus + (-h₁)
      simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h₁]; ring
    · change min j₂Minus (twoRoadCenter j₂Plus j₂Minus + γ * h₁) =
        twoRoadCenter j₂Plus j₂Minus + min h₂ (γ * h₁)
      have hc₂ : j₂Minus = twoRoadCenter j₂Plus j₂Minus + h₂ := by
        simp [twoRoadCenter_apply, twoRoadHalfLen_apply, h₂]; ring
      rcases le_total h₂ (γ * h₁) with hle | hge
      · rw [min_eq_left hle, min_eq_left (by linarith)]; exact hc₂
      · rw [min_eq_right hge, min_eq_right (by linarith)]
  have hcrit : twoRoadCritPoint 0 γ j₁Minus j₁Plus j₂Minus j₂Plus =
      (twoRoadCenter j₁Plus j₁Minus, twoRoadCenter j₂Plus j₂Minus) := by ext <;> simp
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have hfst := congrArg Prod.fst heq; dsimp [p₁, p₂] at hfst; linarith
  have hmid₁ : (p₁.1 + p₂.1) / 2 = twoRoadCenter j₁Plus j₁Minus := by
    dsimp [p₁, p₂, twoRoadCenter]; ring
  have hmid₂ : (p₁.2 + p₂.2) / 2 = twoRoadCenter j₂Plus j₂Minus := by
    rw [hp₁_shift, hp₂_shift]; dsimp; ring
  refine ⟨hcrit, hne, hmid₁, hmid₂, ?_⟩
  ext p
  simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  let q : ℝ × ℝ := (p.1 - twoRoadCenter j₁Plus j₁Minus, p.2 - twoRoadCenter j₂Plus j₂Minus)
  have hp_eq : p = (twoRoadCenter j₁Plus j₁Minus + q.1, twoRoadCenter j₂Plus j₂Minus + q.2) := by
    ext <;> simp [q]
  rw [hp_eq, center_add_mem_box_iff, isMinOn_center_add_iff]
  change (q ∈ symBox h₁ h₂ ∧ IsMinOn (redE 0 γ) (symBox h₁ h₂) q) ↔ _
  rw [isMinOn_symBox_eps_zero_iff hh₁_pos hhlen hγ, hp₁_shift, hp₂_shift]
  change (q = (h₁, -v) ∨ q = (-h₁, v)) ↔ _
  constructor
  · rintro (hq_eq | hq_eq) <;> rw [hq_eq] <;> simp
  · rintro (h0 | h0)
    · left; refine Prod.ext ?_ ?_
      · have hfst := congrArg Prod.fst h0; dsimp at hfst; linarith
      · have hsnd := congrArg Prod.snd h0; dsimp at hsnd; linarith
    · right; refine Prod.ext ?_ ?_
      · have hfst := congrArg Prod.fst h0; dsimp at hfst; linarith
      · have hsnd := congrArg Prod.snd h0; dsimp at hsnd; linarith

/-- At $\gamma = 1$, `twoRoadLocalEnergy` reduces to a squared distance from the line
$j_1 + j_2 = j_1^* + j_2^*$. -/
theorem twoRoadLocalEnergy_gamma_one_eq
    (ε j₁Minus j₁Plus j₂Minus j₂Plus : ℝ) (p : ℝ × ℝ) :
    twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus p =
      (p.1 + p.2 -
          (twoRoadCritCoord ε 1 j₁Plus j₁Minus + twoRoadCritCoord ε 1 j₂Plus j₂Minus)) ^ 2 +
        twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus
          (twoRoadCritPoint ε 1 j₁Minus j₁Plus j₂Minus j₂Plus) := by
  have hp : p =
      (twoRoadCritCoord ε 1 j₁Plus j₁Minus + (p.1 - twoRoadCritCoord ε 1 j₁Plus j₁Minus),
       twoRoadCritCoord ε 1 j₂Plus j₂Minus + (p.2 - twoRoadCritCoord ε 1 j₂Plus j₂Minus)) := by
    ext <;> ring
  conv_lhs => rw [hp, twoRoadLocalEnergy_crit_add (by norm_num)]
  ring

/-- Degenerate coupling case ($\gamma = 1$, $\varepsilon \ge 0$, $j_1^+ < j_1^-$,
$j_2^+ < j_2^-$):
1. Over $\mathbb{R} \times \mathbb{R}$, the minimizers of $E$ form the line
   $j_1 + j_2 = j_1^* + j_2^*$.
2. If this line intersects $(j_1^+, j_1^-) \times (j_2^+, j_2^-)$, the set of minimizers of $E$ on
   `twoRoadBox` is infinite.
3. Otherwise, the bottom-left corner $(j_1^+, j_2^+)$ is the unique minimizer of $E$ on
   `twoRoadBox`. -/
theorem twoRoadLocalEnergy_minimizers_of_gamma_one
    {ε j₁Minus j₁Plus j₂Minus j₂Plus : ℝ}
    (hε : 0 ≤ ε) (hj₁ : j₁Plus < j₁Minus) (hj₂ : j₂Plus < j₂Minus) :
    let sStar := twoRoadCritCoord ε 1 j₁Plus j₁Minus + twoRoadCritCoord ε 1 j₂Plus j₂Minus
    {p : ℝ × ℝ | IsMinOn (twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus) Set.univ p} =
        {p : ℝ × ℝ | p.1 + p.2 = sStar} ∧
      ((∃ p ∈ Set.Ioo j₁Plus j₁Minus ×ˢ Set.Ioo j₂Plus j₂Minus, p.1 + p.2 = sStar) →
        {p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus |
          IsMinOn (twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus)
            (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p}.Infinite) ∧
      ((¬ ∃ p ∈ Set.Ioo j₁Plus j₁Minus ×ˢ Set.Ioo j₂Plus j₂Minus, p.1 + p.2 = sStar) →
        {p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus |
          IsMinOn (twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus)
            (twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus) p} = {(j₁Plus, j₂Plus)}) := by
  intro sStar
  let cStar := twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus
    (twoRoadCritPoint ε 1 j₁Minus j₁Plus j₂Minus j₂Plus)
  have hE : ∀ p : ℝ × ℝ,
      twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus p =
        (p.1 + p.2 - sStar) ^ 2 + cStar :=
    twoRoadLocalEnergy_gamma_one_eq ε j₁Minus j₁Plus j₂Minus j₂Plus
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_ofPred_eq, isMinOn_iff]
    constructor
    · intro hmin
      have hle := hmin (twoRoadCritPoint ε 1 j₁Minus j₁Plus j₂Minus j₂Plus) (Set.mem_univ _)
      rw [hE p] at hle
      have h0 : (p.1 + p.2 - sStar) ^ 2 = 0 := le_antisymm (by dsimp [cStar] at hle; linarith)
        (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    · intro hp q _
      rw [hE p, hE q, hp, sub_self]
      linarith [sq_nonneg (q.1 + q.2 - sStar)]
  · rintro ⟨q, hq, hq_sum⟩
    simp only [Set.mem_prod, Set.mem_Ioo] at hq
    let m₁ := min (q.1 - j₁Plus) (j₁Minus - q.1)
    let m₂ := min (q.2 - j₂Plus) (j₂Minus - q.2)
    let δ := min m₁ m₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith)))
    have h1 : min m₁ m₂ ≤ m₁ := min_le_left m₁ m₂
    have h2 : min m₁ m₂ ≤ m₂ := min_le_right m₁ m₂
    have hm₁_r : m₁ ≤ j₁Minus - q.1 := min_le_right _ _
    have hm₂_l : m₂ ≤ q.2 - j₂Plus := min_le_left _ _
    have hδ1 : 2 * δ ≤ j₁Minus - q.1 := by dsimp [δ]; linarith
    have hδ2 : 2 * δ ≤ q.2 - j₂Plus := by dsimp [δ]; linarith
    let f : ℕ → ℝ × ℝ := fun n ↦ (q.1 + δ / ((n : ℝ) + 1), q.2 - δ / ((n : ℝ) + 1))
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hfst := congrArg Prod.fst hmn; dsimp [f] at hfst
      have hdiv : δ / ((m : ℝ) + 1) = δ / ((n : ℝ) + 1) := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_eq_div_iff hm1.ne' hn1.ne'] at hdiv
      exact Nat.cast_injective (by nlinarith : (m : ℝ) = (n : ℝ))
    refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ ?_
    have hn_pos : 0 < δ / ((n : ℝ) + 1) := div_pos hδ_pos (by positivity)
    have hn_le : δ / ((n : ℝ) + 1) ≤ δ :=
      div_le_self hδ_pos.le (by exact_mod_cast Nat.le_add_left 1 n)
    refine ⟨?_, isMinOn_iff.mpr fun r _ ↦ ?_⟩
    · rw [mem_twoRoadBox]; dsimp [f]; constructor <;> constructor <;> linarith
    · rw [hE (f n), hE r]
      have hfn_sum : (f n).1 + (f n).2 - sStar = 0 := by dsimp [f]; linarith
      rw [hfn_sum]
      linarith [sq_nonneg (r.1 + r.2 - sStar)]
  · intro hno
    have hs_lt_upper : sStar < j₁Minus + j₂Minus := by
      dsimp [sStar, twoRoadCritCoord, twoRoadCenter]; linarith
    have hs_le_lower : sStar ≤ j₁Plus + j₂Plus := by
      by_contra! hgt
      apply hno
      have hdenom : 0 < (j₁Minus + j₂Minus) - (j₁Plus + j₂Plus) := by linarith
      let t := (sStar - (j₁Plus + j₂Plus)) / ((j₁Minus + j₂Minus) - (j₁Plus + j₂Plus))
      have ht0 : 0 < t := div_pos (by linarith) hdenom
      have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
      refine ⟨((1 - t) * j₁Plus + t * j₁Minus, (1 - t) * j₂Plus + t * j₂Minus), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Ioo]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · dsimp [t]
        have hne : (j₁Minus + j₂Minus) - (j₁Plus + j₂Plus) ≠ 0 := hdenom.ne'
        field_simp [hne]; ring
    have hcorner_mem : (j₁Plus, j₂Plus) ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus :=
      mem_twoRoadBox.mpr ⟨⟨le_rfl, hj₁.le⟩, ⟨le_rfl, hj₂.le⟩⟩
    have hcorner_min : ∀ p ∈ twoRoadBox j₁Plus j₁Minus j₂Plus j₂Minus,
        twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus (j₁Plus, j₂Plus) ≤
          twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus p ∧
        (twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus p ≤
          twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus (j₁Plus, j₂Plus) →
            p = (j₁Plus, j₂Plus)) := by
      intro p hp
      rw [mem_twoRoadBox] at hp
      have hdiff : twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus p -
          twoRoadLocalEnergy ε 1 j₁Minus j₁Plus j₂Minus j₂Plus (j₁Plus, j₂Plus) =
          (p.1 - j₁Plus + (p.2 - j₂Plus)) *
            ((p.1 + p.2 - sStar) + (j₁Plus + j₂Plus - sStar)) := by
        rw [hE p, hE (j₁Plus, j₂Plus)]; ring
      have hf1 : 0 ≤ p.1 - j₁Plus + (p.2 - j₂Plus) := by linarith
      have hf2 : 0 ≤ (p.1 + p.2 - sStar) + (j₁Plus + j₂Plus - sStar) := by linarith
      refine ⟨by nlinarith, fun hle ↦ ?_⟩
      rcases eq_or_lt_of_le hf1 with hf1_zero | hf1_pos
      · exact Prod.ext (by linarith) (by linarith)
      · have hf2_pos : 0 < (p.1 + p.2 - sStar) + (j₁Plus + j₂Plus - sStar) := by linarith
        nlinarith [mul_pos hf1_pos hf2_pos]
    ext p
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp_mem, hp_min⟩ ↦ (hcorner_min p hp_mem).2 (isMinOn_iff.mp hp_min _ hcorner_mem),
      fun hp_eq ↦ hp_eq ▸ ⟨hcorner_mem, isMinOn_iff.mpr fun r hr ↦ (hcorner_min r hr).1⟩⟩

end Papers.arxiv_2503_21039
