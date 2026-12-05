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
# Existence of Solutions Between Lower and Upper Solutions

This module completes Step 5 and proves the main existence theorem (Theorem `\ref{Theorem}`) of
Bandyopadhyay–Byassee–Lynch (`arXiv:2506.16526`):
every solution $u$ of the auxiliary problem `\eqref{regular_problem}` satisfies
$\alpha(t) \le u(t) \le \beta(t)$ on $[0, T + 2]$ (`lower_le_auxSolution`,
`auxSolution_le_upper`), and therefore the original discrete second-order boundary value problem
`\eqref{Problem}` admits a solution $u$ between $\alpha$ and $\beta$
(`exists_solution_between_lower_and_upper`). When $\alpha > 0$ on $[1, T + 1]$, this yields a
positive solution (`exists_positive_solution_between_lower_and_upper`), verified on a concrete
non-degenerate example (`exists_positive_bvp_witness`).

## Main declarations

* `Papers.arxiv_2506_16526.auxSolution_le_upper`,
  `Papers.arxiv_2506_16526.lower_le_auxSolution`
* `Papers.arxiv_2506_16526.exists_solution_between_lower_and_upper`
* `Papers.arxiv_2506_16526.exists_positive_solution_between_lower_and_upper`
* `Papers.arxiv_2506_16526.exists_positive_bvp_witness`

## Source correspondence

* `arxiv_version.tex`:
  - Section 4, Step 5: `Papers.arxiv_2506_16526.auxSolution_le_upper`,
    `Papers.arxiv_2506_16526.lower_le_auxSolution`
  - Section 3, Theorem `\ref{Theorem}`:
    `Papers.arxiv_2506_16526.exists_solution_between_lower_and_upper`
  - Positive solution goal (Abstract / Section 3):
    `Papers.arxiv_2506_16526.exists_positive_solution_between_lower_and_upper`

## Formalization Notes

None for Theorem `\ref{Theorem}`; in Step 5 (line 412 of `arxiv_version.tex`), the boundary
conditions allow a maximizer of $u - \beta$ (or minimizer of $u - \alpha$) at $0$ when
$v(0) = v(1)$, in which case $1 \in [1, T + 1]$ also attains the extremum and serves as the
interior witness $\ell \in [1, T + 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

/-- Upper bound on auxiliary solutions: if `u` solves the auxiliary problem for $\tilde{h}$,
`β` is an upper solution of the discrete BVP for $h$, $h(t, x, \cdot)$ is non-increasing for all
$t \in [1, T + 1]$ and $x \in \mathbb{R}$, and $\alpha \le \beta$ on $[0, T + 2]$, then
$u(t) \le \beta(t)$ for all $t \in [0, T + 2]$. -/
theorem auxSolution_le_upper {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β u : ℕ → ℝ}
    (hh_anti : ∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x))
    (hβ : IsUpperSolution T h g β)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t)
    (hu : IsAuxSolution T h α β g u) :
    ∀ t ∈ discreteDomain T, u t ≤ β t := by
  classical
  by_contra! hnot
  rcases hnot with ⟨t₀, ht₀_dom, ht₀_gt⟩
  let v : ℕ → ℝ := fun t ↦ u t - β t
  let S : Finset ℕ := Finset.Icc 0 (T + 2)
  have hS_ne : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image S v hS_ne
  have ht₀_S : t₀ ∈ S := Finset.mem_Icc.mpr ⟨Nat.zero_le t₀, mem_discreteDomain_iff.mp ht₀_dom⟩
  have hvl₀_pos : 0 < v l₀ := lt_of_lt_of_le (sub_pos.mpr ht₀_gt) (hl₀_max t₀ ht₀_S)
  have hl₀_le : l₀ ≤ T + 2 := (Finset.mem_Icc.mp hl₀_mem).2
  have hl₀_ne_last : l₀ ≠ T + 2 := by
    intro heq
    rw [heq] at hvl₀_pos
    have hlast : v (T + 2) ≤ 0 := by
      simp only [v]
      linarith [hu.2.2, hβ.2.2]
    linarith
  let l : ℕ := if l₀ = 0 then 1 else l₀
  have hl_int : l ∈ discreteInterior T := by
    rw [mem_discreteInterior_iff]
    dsimp only [l]
    split_ifs with h0 <;> omega
  have hvl_eq : v l = v l₀ := by
    dsimp only [l]
    split_ifs with h0
    · have hv0_le_1 : v 0 ≤ v 1 := by
        have hdv0 : 0 ≤ deltaDeriv v 0 := by
          simp only [v, deltaDeriv_sub]
          linarith [hu.2.1, hβ.2.1]
        exact zero_le_deltaDeriv_iff.mp hdv0
      have h1_le_0 : v 1 ≤ v 0 := by
        simpa only [h0] using hl₀_max 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [h0]
      linarith
    · rfl
  have hmax : ∀ t ∈ discreteDomain T, v t ≤ v l := by
    intro t ht
    rw [hvl_eq]
    exact hl₀_max t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, mem_discreteDomain_iff.mp ht⟩)
  have hvl_pos : 0 < v l := by linarith
  have hsec := (secondDeltaDeriv_nonpos_of_isMaxOn hl_int hmax).2.2
  have hsec_le : secondDeltaDeriv u (l - 1) ≤ secondDeltaDeriv β (l - 1) := by
    simp only [v, secondDeltaDeriv_sub] at hsec
    linarith
  have hl_ge1 : 1 ≤ l := (mem_discreteInterior_iff.mp hl_int).1
  have hl_prev_dom : l - 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    have hl_le := (mem_discreteInterior_iff.mp hl_int).2
    omega
  have hu_gt : β l < u l := sub_pos.mp hvl_pos
  have hu_eq := hu.1 l hl_int
  have haux_eq : auxNonlinearity h α β l (u l) (deltaDeriv u (l - 1)) =
      h l (β l) (β l - sigmaTrunc α β l (u (l - 1))) -
        (u l - β l) / (u l - β l + 1) := by
    rw [auxNonlinearity_of_gt _ hu_gt]
    have harg : u l - deltaDeriv u (l - 1) = u (l - 1) := by
      rw [deltaDeriv_apply, Nat.sub_add_cancel hl_ge1]
      ring
    rw [harg]
  have hsig_le : sigmaTrunc α β l (u (l - 1)) ≤ β (l - 1) :=
    (sigmaTrunc_mem_Icc (hαβ (l - 1) hl_prev_dom) _).2
  have hthird_le : deltaDeriv β (l - 1) ≤ β l - sigmaTrunc α β l (u (l - 1)) := by
    rw [deltaDeriv_apply, Nat.sub_add_cancel hl_ge1]
    linarith
  have hh_le : h l (β l) (β l - sigmaTrunc α β l (u (l - 1))) ≤
      h l (β l) (deltaDeriv β (l - 1)) :=
    hh_anti l hl_int (β l) hthird_le
  have hfrac_pos : 0 < (u l - β l) / (u l - β l + 1) :=
    div_pos (sub_pos.mpr hu_gt) (by linarith)
  have hβ_ineq := hβ.1 l hl_int
  linarith

/-- Lower bound on auxiliary solutions: if `u` solves the auxiliary problem for $\tilde{h}$,
`α` is a lower solution of the discrete BVP for $h$, $h(t, x, \cdot)$ is non-increasing for all
$t \in [1, T + 1]$ and $x \in \mathbb{R}$, and $\alpha \le \beta$ on $[0, T + 2]$, then
$\alpha(t) \le u(t)$ for all $t \in [0, T + 2]$. -/
theorem lower_le_auxSolution {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β u : ℕ → ℝ}
    (hh_anti : ∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x))
    (hα : IsLowerSolution T h g α)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t)
    (hu : IsAuxSolution T h α β g u) :
    ∀ t ∈ discreteDomain T, α t ≤ u t := by
  classical
  by_contra! hnot
  rcases hnot with ⟨t₀, ht₀_dom, ht₀_lt⟩
  let w : ℕ → ℝ := fun t ↦ u t - α t
  let S : Finset ℕ := Finset.Icc 0 (T + 2)
  have hS_ne : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨l₀, hl₀_mem, hl₀_min⟩ := Finset.exists_min_image S w hS_ne
  have ht₀_S : t₀ ∈ S := Finset.mem_Icc.mpr ⟨Nat.zero_le t₀, mem_discreteDomain_iff.mp ht₀_dom⟩
  have hwl₀_neg : w l₀ < 0 := lt_of_le_of_lt (hl₀_min t₀ ht₀_S) (sub_neg.mpr ht₀_lt)
  have hl₀_le : l₀ ≤ T + 2 := (Finset.mem_Icc.mp hl₀_mem).2
  have hl₀_ne_last : l₀ ≠ T + 2 := by
    intro heq
    rw [heq] at hwl₀_neg
    have hlast : 0 ≤ w (T + 2) := by
      simp only [w]
      linarith [hu.2.2, hα.2.2]
    linarith
  let l : ℕ := if l₀ = 0 then 1 else l₀
  have hl_int : l ∈ discreteInterior T := by
    rw [mem_discreteInterior_iff]
    dsimp only [l]
    split_ifs with h0 <;> omega
  have hwl_eq : w l = w l₀ := by
    dsimp only [l]
    split_ifs with h0
    · have hw1_le_0 : w 1 ≤ w 0 := by
        have hdw0 : deltaDeriv w 0 ≤ 0 := by
          simp only [w, deltaDeriv_sub]
          linarith [hu.2.1, hα.2.1]
        exact deltaDeriv_le_zero_iff.mp hdw0
      have hw0_le_1 : w 0 ≤ w 1 := by
        simpa only [h0] using hl₀_min 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [h0]
      linarith
    · rfl
  have hmin : ∀ t ∈ discreteDomain T, w l ≤ w t := by
    intro t ht
    rw [hwl_eq]
    exact hl₀_min t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, mem_discreteDomain_iff.mp ht⟩)
  have hwl_neg : w l < 0 := by linarith
  have hsec := (secondDeltaDeriv_nonneg_of_isMinOn hl_int hmin).2.2
  have hsec_le : secondDeltaDeriv α (l - 1) ≤ secondDeltaDeriv u (l - 1) := by
    simp only [w, secondDeltaDeriv_sub] at hsec
    linarith
  have hl_ge1 : 1 ≤ l := (mem_discreteInterior_iff.mp hl_int).1
  have hl_dom : l ∈ discreteDomain T := discreteInterior_subset_discreteDomain T hl_int
  have hl_prev_dom : l - 1 ∈ discreteDomain T := by
    rw [mem_discreteDomain_iff]
    have hl_le := (mem_discreteInterior_iff.mp hl_int).2
    omega
  have hu_lt : u l < α l := sub_neg.mp hwl_neg
  have hu_eq := hu.1 l hl_int
  have haux_eq : auxNonlinearity h α β l (u l) (deltaDeriv u (l - 1)) =
      h l (α l) (α l - sigmaTrunc α β l (u (l - 1))) +
        (α l - u l) / (α l - u l + 1) := by
    rw [auxNonlinearity_of_lt (hαβ l hl_dom) _ hu_lt]
    have harg : u l - deltaDeriv u (l - 1) = u (l - 1) := by
      rw [deltaDeriv_apply, Nat.sub_add_cancel hl_ge1]
      ring
    rw [harg]
  have hsig_ge : α (l - 1) ≤ sigmaTrunc α β l (u (l - 1)) :=
    (sigmaTrunc_mem_Icc (hαβ (l - 1) hl_prev_dom) _).1
  have hthird_le : α l - sigmaTrunc α β l (u (l - 1)) ≤ deltaDeriv α (l - 1) := by
    rw [deltaDeriv_apply, Nat.sub_add_cancel hl_ge1]
    linarith
  have hh_le : h l (α l) (deltaDeriv α (l - 1)) ≤
      h l (α l) (α l - sigmaTrunc α β l (u (l - 1))) :=
    hh_anti l hl_int (α l) hthird_le
  have hfrac_pos : 0 < (α l - u l) / (α l - u l + 1) :=
    div_pos (sub_pos.mpr hu_lt) (by linarith)
  have hα_ineq := hα.1 l hl_int
  linarith

/-- Existence of a solution between lower and upper solutions: if $\alpha$ is a lower solution
and $\beta$ is an upper solution of the discrete second-order BVP on $[0, T + 2]$ with
$\alpha \le \beta$ on $[1, T + 1]$, $h(t, \cdot, \cdot)$ is continuous on $\mathbb{R}^2$ and
non-increasing in its third variable for every $t \in [1, T + 1]$, and $g > 0$ on $[0, T + 2]$,
then there exists a solution $u : \mathbb{N} \to \mathbb{R}$ satisfying
$\alpha(t) \le u(t) \le \beta(t)$ for all $t \in [0, T + 2]$. -/
theorem exists_solution_between_lower_and_upper
    {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β : ℕ → ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hh_anti : ∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x))
    (hg_pos : ∀ t ∈ discreteDomain T, 0 < g t)
    (hα : IsLowerSolution T h g α) (hβ : IsUpperSolution T h g β)
    (hαβ : ∀ t ∈ discreteInterior T, α t ≤ β t) :
    ∃ u : ℕ → ℝ, IsBVPSolution T h g u ∧ ∀ t ∈ discreteDomain T, α t ≤ u t ∧ u t ≤ β t := by
  have hαβ_dom : ∀ t ∈ discreteDomain T, α t ≤ β t :=
    lower_le_upper_on_domain hα hβ hαβ
  obtain ⟨u, hu_aux⟩ := exists_isAuxSolution hh_cont hg_pos hαβ_dom
  have hu_between : ∀ t ∈ discreteDomain T, α t ≤ u t ∧ u t ≤ β t := fun t ht ↦
    ⟨lower_le_auxSolution hh_anti hα hαβ_dom hu_aux t ht,
      auxSolution_le_upper hh_anti hβ hαβ_dom hu_aux t ht⟩
  exact ⟨u, (isBVPSolution_iff_isAuxSolution_of_between hu_between).mpr hu_aux, hu_between⟩

/-- Positive-solution corollary: under the hypotheses of `exists_solution_between_lower_and_upper`,
if additionally $\alpha(t) > 0$ for all $t \in [1, T + 1]$, then the discrete BVP admits a positive
solution $u$ satisfying $\alpha(t) \le u(t) \le \beta(t)$ on $[0, T + 2]$. -/
theorem exists_positive_solution_between_lower_and_upper
    {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β : ℕ → ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hh_anti : ∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x))
    (hg_pos : ∀ t ∈ discreteDomain T, 0 < g t)
    (hα : IsLowerSolution T h g α) (hβ : IsUpperSolution T h g β)
    (hαβ : ∀ t ∈ discreteInterior T, α t ≤ β t)
    (hα_pos : ∀ t ∈ discreteInterior T, 0 < α t) :
    ∃ u : ℕ → ℝ, IsPositiveBVPSolution T h g u ∧
      ∀ t ∈ discreteDomain T, α t ≤ u t ∧ u t ≤ β t := by
  obtain ⟨u, hu_sol, hu_between⟩ :=
    exists_solution_between_lower_and_upper hh_cont hh_anti hg_pos hα hβ hαβ
  refine ⟨u, ⟨hu_sol, fun t ht ↦ ?_⟩, hu_between⟩
  exact (hα_pos t ht).trans_le (hu_between t (discreteInterior_subset_discreteDomain T ht)).1

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of all
hypotheses of `exists_solution_between_lower_and_upper` and
`exists_positive_solution_between_lower_and_upper` for $T = 2$ with non-constant $h$, $g$,
$\alpha$, and $\beta$. -/
theorem exists_positive_bvp_witness :
    let T : ℕ := 2
    let h : ℕ → ℝ → ℝ → ℝ := fun t x y ↦ (t : ℝ) + 1 - x - y / 2
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 2
    let α : ℕ → ℝ := fun t ↦ (t : ℝ) / 2 + 1
    let β : ℕ → ℝ := fun t ↦ 10 - (t : ℝ) / 2
    (∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2) ∧
      (∀ t ∈ discreteInterior T, ∀ x : ℝ, Antitone (h t x)) ∧
      (∀ t ∈ discreteDomain T, 0 < g t) ∧
      IsLowerSolution T h g α ∧ IsUpperSolution T h g β ∧
      (∀ t ∈ discreteInterior T, α t ≤ β t) ∧
      (∀ t ∈ discreteInterior T, 0 < α t) ∧
      ∃ u : ℕ → ℝ, IsPositiveBVPSolution T h g u ∧
        ∀ t ∈ discreteDomain T, α t ≤ u t ∧ u t ≤ β t := by
  dsimp only
  have hh_cont : ∀ t ∈ discreteInterior 2,
      Continuous fun p : ℝ × ℝ ↦ ((t : ℝ) + 1 - p.1 - p.2 / 2) := by
    intro _ _
    exact ((continuous_const.sub continuous_fst).sub (continuous_snd.div_const 2))
  have hh_anti : ∀ t ∈ discreteInterior 2,
      ∀ x : ℝ, Antitone fun y : ℝ ↦ (t : ℝ) + 1 - x - y / 2 := by
    intro _ _ _ _ _ hy
    linarith
  have hg_pos : ∀ t ∈ discreteDomain 2, 0 < (t : ℝ) + 2 := by
    intro _ _
    positivity
  have hα : IsLowerSolution 2 (fun t x y ↦ (t : ℝ) + 1 - x - y / 2)
      (fun t ↦ (t : ℝ) + 2) (fun t ↦ (t : ℝ) / 2 + 1) := by
    refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
    · rw [mem_discreteInterior_iff] at ht
      simp only [secondDeltaDeriv_eq, deltaDeriv_apply]
      have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht.1, Nat.cast_one]
      have hcast1 : ((t - 1 + 1 : ℕ) : ℝ) = (t : ℝ) := by
        rw [Nat.sub_add_cancel ht.1]
      have hcast2 : ((t - 1 + 2 : ℕ) : ℝ) = (t : ℝ) + 1 := by
        rw [show t - 1 + 2 = t + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hcast, hcast1, hcast2]
      linarith
    · simp only [deltaDeriv_apply]
      norm_num
    · norm_num
  have hβ : IsUpperSolution 2 (fun t x y ↦ (t : ℝ) + 1 - x - y / 2)
      (fun t ↦ (t : ℝ) + 2) (fun t ↦ 10 - (t : ℝ) / 2) := by
    refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
    · rw [mem_discreteInterior_iff] at ht
      simp only [secondDeltaDeriv_eq, deltaDeriv_apply]
      have ht_le : (t : ℝ) ≤ 3 := by exact_mod_cast ht.2
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht.1, Nat.cast_one]
      have hcast1 : ((t - 1 + 1 : ℕ) : ℝ) = (t : ℝ) := by
        rw [Nat.sub_add_cancel ht.1]
      have hcast2 : ((t - 1 + 2 : ℕ) : ℝ) = (t : ℝ) + 1 := by
        rw [show t - 1 + 2 = t + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hcast, hcast1, hcast2]
      linarith
    · simp only [deltaDeriv_apply]
      norm_num
    · norm_num
  have hαβ : ∀ t ∈ discreteInterior 2, (t : ℝ) / 2 + 1 ≤ 10 - (t : ℝ) / 2 := by
    intro t ht
    rw [mem_discreteInterior_iff] at ht
    have ht_le : (t : ℝ) ≤ 3 := by exact_mod_cast ht.2
    linarith
  have hα_pos : ∀ t ∈ discreteInterior 2, 0 < (t : ℝ) / 2 + 1 := by
    intro _ _
    positivity
  exact ⟨hh_cont, hh_anti, hg_pos, hα, hβ, hαβ, hα_pos,
    exists_positive_solution_between_lower_and_upper hh_cont hh_anti hg_pos hα hβ hαβ hα_pos⟩

end Papers.arxiv_2506_16526
