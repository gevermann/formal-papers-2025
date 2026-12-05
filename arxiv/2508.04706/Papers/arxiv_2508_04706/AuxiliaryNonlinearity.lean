module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, Kimser Lor,
   "Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution
   Method", arXiv:2508.04706 (v1), https://arxiv.org/abs/2508.04706. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04706.GridCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
# Auxiliary Modified Nonlinearity and Clamped Boundary Value Problem

This module formalizes the clamping modification of the nonlinearity and the auxiliary boundary
value problem for second-order difference equations on non-uniform time grids
(`arXiv:2508.04706v1`).

## Main declarations

- `Papers.arxiv_2508_04706.sigma`, `Papers.arxiv_2508_04706.sigma_def`,
  `Papers.arxiv_2508_04706.sigma_eq_max_min`, `Papers.arxiv_2508_04706.lower_le_sigma`,
  `Papers.arxiv_2508_04706.sigma_le_upper`, `Papers.arxiv_2508_04706.sigma_eq_self`,
  `Papers.arxiv_2508_04706.continuous_sigma`: clamping function `σ` onto `[α(t_j), β(t_j)]`.
- `Papers.arxiv_2508_04706.tildeF`, `Papers.arxiv_2508_04706.tildeF_def`,
  `Papers.arxiv_2508_04706.tildeF_of_gt_upper`, `Papers.arxiv_2508_04706.tildeF_of_lt_lower`,
  `Papers.arxiv_2508_04706.tildeF_of_between`, `Papers.arxiv_2508_04706.tildeF_eq_clamp`:
  modified nonlinearity `f̃` clamped between lower and upper solutions.
- `Papers.arxiv_2508_04706.continuous_tildeF`,
  `Papers.arxiv_2508_04706.continuous_tildeF_prod`,
  `Papers.arxiv_2508_04706.exists_bound_tildeF`:
  joint continuity and uniform global boundedness of `f̃`.
- `Papers.arxiv_2508_04706.IsAuxSolution`, `Papers.arxiv_2508_04706.isAuxSolution_def`,
  `Papers.arxiv_2508_04706.isAuxSolution_iff`,
  `Papers.arxiv_2508_04706.isAuxSolution_iff_isSolution_of_between`: auxiliary BVP predicate
  and its equivalence with `IsSolution` when `α ≤ u ≤ β`.

## Source correspondence

- `FirstDraft.tex` (Section 3.1, Proposition 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2508_04706

/-- Clamping function `σ(t_{j+1}, z)` projecting `z` onto `[α(t_j), β(t_j)]`. -/
noncomputable def sigma {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ) : ℝ :=
  if β j.castSucc.castSucc < z then β j.castSucc.castSucc
  else if z < α j.castSucc.castSucc then α j.castSucc.castSucc
  else z

/-- Definitional unfolding of `sigma`. -/
lemma sigma_def {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ) :
    sigma α β j z =
      if β j.castSucc.castSucc < z then β j.castSucc.castSucc
      else if z < α j.castSucc.castSucc then α j.castSucc.castSucc
      else z :=
  rfl

/-- Representation of `sigma` as `max (α t_j) (min z (β t_j))` when `α t_j ≤ β t_j`. -/
lemma sigma_eq_max_min {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ)
    (hαβ : α j.castSucc.castSucc ≤ β j.castSucc.castSucc) :
    sigma α β j z = max (α j.castSucc.castSucc) (min z (β j.castSucc.castSucc)) := by
  rw [sigma_def]
  split_ifs with h1 h2
  · rw [min_eq_right h1.le, max_eq_right hαβ]
  · rw [min_eq_left (not_lt.mp h1), max_eq_left h2.le]
  · rw [min_eq_left (not_lt.mp h1), max_eq_right (not_lt.mp h2)]

/-- Lower bound `α(t_j) ≤ σ(t_{j+1}, z)` when `α(t_j) ≤ β(t_j)`. -/
lemma lower_le_sigma {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ)
    (hαβ : α j.castSucc.castSucc ≤ β j.castSucc.castSucc) :
    α j.castSucc.castSucc ≤ sigma α β j z := by
  rw [sigma_eq_max_min α β j z hαβ]
  exact le_max_left _ _

/-- Upper bound `σ(t_{j+1}, z) ≤ β(t_j)` when `α(t_j) ≤ β(t_j)`. -/
lemma sigma_le_upper {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ)
    (hαβ : α j.castSucc.castSucc ≤ β j.castSucc.castSucc) :
    sigma α β j z ≤ β j.castSucc.castSucc := by
  rw [sigma_eq_max_min α β j z hαβ]
  exact max_le hαβ (min_le_right _ _)

/-- On `[α(t_j), β(t_j)]`, the clamping function `sigma` acts as the identity. -/
lemma sigma_eq_self {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (z : ℝ)
    (hlo : α j.castSucc.castSucc ≤ z) (hhi : z ≤ β j.castSucc.castSucc) :
    sigma α β j z = z := by
  rw [sigma_def]
  split_ifs <;> linarith

/-- Continuity of `z ↦ sigma α β j z` when `α(t_j) ≤ β(t_j)`. -/
lemma continuous_sigma {n : ℕ} (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1))
    (hαβ : α j.castSucc.castSucc ≤ β j.castSucc.castSucc) :
    Continuous (sigma α β j) := by
  have hEq : sigma α β j = fun z ↦ max (α j.castSucc.castSucc) (min z (β j.castSucc.castSucc)) :=
    funext fun z ↦ sigma_eq_max_min α β j z hαβ
  rw [hEq]
  fun_prop

/-- Modified nonlinearity `f̃(t_{j+1}, x, y)` clamped between the lower and upper solutions `α`
and `β`. -/
noncomputable def tildeF {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ) : ℝ :=
  let h := grid.stepSize j.castSucc
  let z := x - h * y
  if β j.succ.castSucc < x then
    f (grid j.succ.castSucc) (β j.succ.castSucc)
      ((β j.succ.castSucc - sigma α β j z) / h) -
      (x - β j.succ.castSucc) / (x - β j.succ.castSucc + 1)
  else if x < α j.succ.castSucc then
    f (grid j.succ.castSucc) (α j.succ.castSucc)
      ((α j.succ.castSucc - sigma α β j z) / h) +
      (α j.succ.castSucc - x) / (α j.succ.castSucc - x + 1)
  else
    f (grid j.succ.castSucc) x ((x - sigma α β j z) / h)

/-- Definitional unfolding of `tildeF`. -/
lemma tildeF_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ) :
    tildeF grid f α β j x y =
      let h := grid.stepSize j.castSucc
      let z := x - h * y
      if β j.succ.castSucc < x then
        f (grid j.succ.castSucc) (β j.succ.castSucc)
          ((β j.succ.castSucc - sigma α β j z) / h) -
          (x - β j.succ.castSucc) / (x - β j.succ.castSucc + 1)
      else if x < α j.succ.castSucc then
        f (grid j.succ.castSucc) (α j.succ.castSucc)
          ((α j.succ.castSucc - sigma α β j z) / h) +
          (α j.succ.castSucc - x) / (α j.succ.castSucc - x + 1)
      else
        f (grid j.succ.castSucc) x ((x - sigma α β j z) / h) :=
  rfl

/-- Evaluation of `tildeF` in the upper region `β(t_{j+1}) < x`. -/
lemma tildeF_of_gt_upper {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ)
    (hx : β j.succ.castSucc < x) :
    tildeF grid f α β j x y =
      f (grid j.succ.castSucc) (β j.succ.castSucc)
        ((β j.succ.castSucc - sigma α β j (x - grid.stepSize j.castSucc * y)) /
          grid.stepSize j.castSucc) -
        (x - β j.succ.castSucc) / (x - β j.succ.castSucc + 1) := by
  rw [tildeF_def]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `tildeF` in the lower region `x < α(t_{j+1})` when
`α(t_{j+1}) ≤ β(t_{j+1})`. -/
lemma tildeF_of_lt_lower {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ)
    (hαβ : α j.succ.castSucc ≤ β j.succ.castSucc) (hx : x < α j.succ.castSucc) :
    tildeF grid f α β j x y =
      f (grid j.succ.castSucc) (α j.succ.castSucc)
        ((α j.succ.castSucc - sigma α β j (x - grid.stepSize j.castSucc * y)) /
          grid.stepSize j.castSucc) +
        (α j.succ.castSucc - x) / (α j.succ.castSucc - x + 1) := by
  rw [tildeF_def]
  dsimp only
  split_ifs <;> first | rfl | linarith

/-- Evaluation of `tildeF` in the middle region `α(t_{j+1}) ≤ x ≤ β(t_{j+1})`. -/
lemma tildeF_of_between {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ)
    (hlo : α j.succ.castSucc ≤ x) (hhi : x ≤ β j.succ.castSucc) :
    tildeF grid f α β j x y =
      f (grid j.succ.castSucc) x
        ((x - sigma α β j (x - grid.stepSize j.castSucc * y)) / grid.stepSize j.castSucc) := by
  rw [tildeF_def]
  dsimp only
  split_ifs <;> first | rfl | linarith

/-- Unified clamping representation of `tildeF` when `α(t_{j+1}) ≤ β(t_{j+1})`. -/
lemma tildeF_eq_clamp {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1)) (x y : ℝ)
    (hαβ : α j.succ.castSucc ≤ β j.succ.castSucc) :
    tildeF grid f α β j x y =
      f (grid j.succ.castSucc) (max (α j.succ.castSucc) (min x (β j.succ.castSucc)))
        ((max (α j.succ.castSucc) (min x (β j.succ.castSucc)) -
          sigma α β j (x - grid.stepSize j.castSucc * y)) / grid.stepSize j.castSucc) +
        (max (α j.succ.castSucc) (min x (β j.succ.castSucc)) - x) /
          (1 + |max (α j.succ.castSucc) (min x (β j.succ.castSucc)) - x|) := by
  set a := α j.succ.castSucc
  set b := β j.succ.castSucc
  rcases lt_trichotomy b x with hbx | rfl | hxb
  · rw [tildeF_of_gt_upper grid f α β j x y hbx]
    have hc : max a (min x b) = b := by rw [min_eq_right hbx.le, max_eq_right hαβ]
    rw [hc]
    have habs : |b - x| = x - b := by rw [abs_of_neg (sub_neg.mpr hbx)]; ring
    rw [habs]
    ring
  · rw [tildeF_of_between grid f α β j b y hαβ le_rfl]
    have hc : max a (min b b) = b := by rw [min_self, max_eq_right hαβ]
    rw [hc]
    ring
  · by_cases hxa : x < a
    · rw [tildeF_of_lt_lower grid f α β j x y hαβ hxa]
      have hc : max a (min x b) = a := by rw [min_eq_left hxb.le, max_eq_left hxa.le]
      rw [hc]
      have habs : |a - x| = a - x := abs_of_pos (sub_pos.mpr hxa)
      rw [habs]
      ring
    · have hax : a ≤ x := not_lt.mp hxa
      rw [tildeF_of_between grid f α β j x y hax hxb.le]
      have hc : max a (min x b) = x := by rw [min_eq_left hxb.le, max_eq_right hax]
      rw [hc]
      ring

/-- Joint continuity of `(x, y) ↦ tildeF grid f α β j x y` under continuity of `f` and
`α ≤ β`. -/
theorem continuous_tildeF {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ) (j : Fin (n + 1))
    (hf : Continuous (fun p : ℝ × ℝ ↦ f (grid j.succ.castSucc) p.1 p.2))
    (h0 : α j.castSucc.castSucc ≤ β j.castSucc.castSucc)
    (h1 : α j.succ.castSucc ≤ β j.succ.castSucc) :
    Continuous (fun p : ℝ × ℝ ↦ tildeF grid f α β j p.1 p.2) := by
  have hEq :
      (fun p : ℝ × ℝ ↦ tildeF grid f α β j p.1 p.2) =
        fun p : ℝ × ℝ ↦
          f (grid j.succ.castSucc) (max (α j.succ.castSucc) (min p.1 (β j.succ.castSucc)))
            ((max (α j.succ.castSucc) (min p.1 (β j.succ.castSucc)) -
              sigma α β j (p.1 - grid.stepSize j.castSucc * p.2)) / grid.stepSize j.castSucc) +
            (max (α j.succ.castSucc) (min p.1 (β j.succ.castSucc)) - p.1) /
              (1 + |max (α j.succ.castSucc) (min p.1 (β j.succ.castSucc)) - p.1|) :=
    funext fun p ↦ tildeF_eq_clamp grid f α β j p.1 p.2 h1
  rw [hEq]
  have hsig : Continuous (sigma α β j) := continuous_sigma α β j h0
  refine Continuous.add ?_ ?_
  · refine hf.comp (Continuous.prodMk ?_ ?_)
    · fun_prop
    · exact Continuous.div_const (Continuous.sub (by fun_prop) (hsig.comp (by fun_prop))) _
  · refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
    linarith [abs_nonneg (max (α j.succ.castSucc) (min p.1 (β j.succ.castSucc)) - p.1)]

/-- Joint continuity of `(j, x, y) ↦ tildeF grid f α β j x y` on `Fin (n + 1) × ℝ × ℝ` under
continuity of `f` and `α ≤ β`. -/
theorem continuous_tildeF_prod {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ)
    (hf : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) :
    Continuous (fun p : Fin (n + 1) × ℝ × ℝ ↦ tildeF grid f α β p.1 p.2.1 p.2.2) :=
  continuous_prod_of_discrete_left.mpr fun j ↦
    continuous_tildeF grid f α β j (hf j.succ.castSucc)
      (hαβ j.castSucc.castSucc) (hαβ j.succ.castSucc)

/-- Uniform global boundedness of `tildeF` across all interior indices `j` and all `(x, y) ∈ ℝ²`
under continuity of `f` and `α ≤ β`. -/
theorem exists_bound_tildeF {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β : Fin (n + 3) → ℝ)
    (hf : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) :
    ∃ M : ℝ, 0 < M ∧ ∀ (j : Fin (n + 1)) (x y : ℝ), |tildeF grid f α β j x y| ≤ M := by
  have hEach : ∀ j : Fin (n + 1), ∃ Mj : ℝ, ∀ x y : ℝ, |tildeF grid f α β j x y| ≤ Mj := by
    intro j
    set a₁ := α j.succ.castSucc
    set b₁ := β j.succ.castSucc
    set a₀ := α j.castSucc.castSucc
    set b₀ := β j.castSucc.castSucc
    set h := grid.stepSize j.castSucc
    set K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc ((a₁ - b₀) / h) ((b₁ - a₀) / h)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKne : K.Nonempty :=
      ⟨(a₁, (a₁ - b₀) / h), ⟨⟨le_rfl, hαβ j.succ.castSucc⟩,
        ⟨le_rfl, div_le_div_of_nonneg_right
          (sub_le_sub (hαβ j.succ.castSucc) (hαβ j.castSucc.castSucc))
          (grid.stepSize_pos j.castSucc).le⟩⟩⟩
    obtain ⟨p₀, _, hp₀⟩ :=
      hK.exists_isMaxOn hKne (continuous_abs.comp (hf j.succ.castSucc)).continuousOn
    refine ⟨|f (grid j.succ.castSucc) p₀.1 p₀.2| + 1, fun x y ↦ ?_⟩
    rw [tildeF_eq_clamp grid f α β j x y (hαβ j.succ.castSucc)]
    set c := max a₁ (min x b₁)
    set s := sigma α β j (x - h * y)
    have hc_mem : c ∈ Set.Icc a₁ b₁ :=
      ⟨le_max_left _ _, max_le (hαβ j.succ.castSucc) (min_le_right _ _)⟩
    have hs_lo : a₀ ≤ s := lower_le_sigma α β j (x - h * y) (hαβ j.castSucc.castSucc)
    have hs_hi : s ≤ b₀ := sigma_le_upper α β j (x - h * y) (hαβ j.castSucc.castSucc)
    have hq_mem : (c - s) / h ∈ Set.Icc ((a₁ - b₀) / h) ((b₁ - a₀) / h) := by
      have hh : 0 ≤ h := (grid.stepSize_pos j.castSucc).le
      exact ⟨div_le_div_of_nonneg_right (sub_le_sub hc_mem.1 hs_hi) hh,
        div_le_div_of_nonneg_right (sub_le_sub hc_mem.2 hs_lo) hh⟩
    have hf_le : |f (grid j.succ.castSucc) c ((c - s) / h)| ≤
        |f (grid j.succ.castSucc) p₀.1 p₀.2| :=
      hp₀ (show (c, (c - s) / h) ∈ K from ⟨hc_mem, hq_mem⟩)
    have htail_le : |(c - x) / (1 + |c - x|)| ≤ 1 := by
      have habs : 0 ≤ |c - x| := abs_nonneg (c - x)
      have hdenom : abs (1 + |c - x|) = 1 + |c - x| := abs_of_pos (by linarith)
      rw [abs_div, hdenom]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    exact le_trans (abs_add_le _ _) (add_le_add hf_le htail_le)
  choose Mfun hMfun using hEach
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty Mfun),
    lt_of_lt_of_le one_pos (le_max_left _ _), fun j x y ↦ ?_⟩
  exact le_trans (hMfun j x y)
    (le_trans (Finset.le_sup' Mfun (Finset.mem_univ j)) (le_max_right _ _))

/-- Predicate asserting that `u` is a solution of the auxiliary modified boundary value problem
with nonlinearity `tildeF`. -/
def IsAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) : Prop :=
  (∀ j : Fin (n + 1),
    secondDeltaDeriv grid u j +
      tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
    deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2))

/-- Definitional unfolding of `IsAuxSolution`. -/
lemma isAuxSolution_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) :
    IsAuxSolution grid f g α β u =
      ((∀ j : Fin (n + 1),
          secondDeltaDeriv grid u j +
            tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
        deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2))) :=
  rfl

/-- Characterization of `IsAuxSolution` by the auxiliary interior difference equation and boundary
conditions. -/
@[simp, grind =]
lemma isAuxSolution_iff {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) :
    IsAuxSolution grid f g α β u ↔
      (∀ j : Fin (n + 1),
          secondDeltaDeriv grid u j +
            tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
        deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2)) :=
  Iff.rfl

/-- When `α(t_i) ≤ u(t_i) ≤ β(t_i)` at every grid node, `u` solves the auxiliary BVP if and only
if `u` solves the original BVP. -/
theorem isAuxSolution_iff_isSolution_of_between {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin (n + 3) → ℝ)
    (h : ∀ i : Fin (n + 3), α i ≤ u i ∧ u i ≤ β i) :
    IsAuxSolution grid f g α β u ↔ IsSolution grid f g u := by
  have htilde :
      ∀ j : Fin (n + 1),
        tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) =
          f (grid j.succ.castSucc) (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) := by
    intro j
    rw [tildeF_of_between grid f α β j _ _ (h j.succ.castSucc).1 (h j.succ.castSucc).2]
    have hz :
        u j.succ.castSucc - grid.stepSize j.castSucc * deltaDeriv grid u j.castSucc =
          u j.castSucc.castSucc := by
      rw [deltaDeriv_def, Fin.succ_castSucc,
        mul_div_cancel₀ _ (grid.stepSize_ne_zero j.castSucc)]
      ring
    rw [hz, sigma_eq_self α β j _ (h j.castSucc.castSucc).1 (h j.castSucc.castSucc).2,
      ← Fin.succ_castSucc, ← deltaDeriv_def]
  simp only [isAuxSolution_iff, isSolution_iff, htilde]

end Papers.arxiv_2508_04706
