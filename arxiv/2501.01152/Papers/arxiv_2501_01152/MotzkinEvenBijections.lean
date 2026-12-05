module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even $k$-Motzkin Paths, Geometric Bijections, and Axis-Return Divisibility

Formalizes the even-$k$ path setup, geometric reversal-and-shear bijections, and axis-return
divisibility rule in Section `\label{sec:motzkin}` (leading into Subsection `\label{even}`) of
Jun Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_01152.evenMotzkinStepSet`,
  `Papers.arxiv_2501_01152.evenMotzkinPathFinset`: allowed step set
  $\{(1, 2k), (1, k - 1), (1, -2)\}$ and finite path collection $\mathcal{M}_n^{(k)}$.
- `Papers.arxiv_2501_01152.evenMotzkinDiagStepSet`,
  `Papers.arxiv_2501_01152.evenMotzkinDiagFinset`,
  `Papers.arxiv_2501_01152.evenMotzkinDiagEquiv`,
  `Papers.arxiv_2501_01152.card_evenMotzkin_eq_diag`: reversal-and-shear bijection with
  diagonal-step paths above $y = kx$.
- `Papers.arxiv_2501_01152.evenMotzkinLevelStepSet`,
  `Papers.arxiv_2501_01152.evenMotzkinLevelFinset`,
  `Papers.arxiv_2501_01152.evenMotzkinLevelEquiv`,
  `Papers.arxiv_2501_01152.card_evenMotzkin_eq_level`: reversal-and-shear bijection with
  classical Motzkin-step paths above $y = \frac{k - 1}{k + 1} x$.
- `Papers.arxiv_2501_01152.evenMotzkin_return_dvd_iff`: $(k + 1) \mid x$ characterization of
  $x$-axis returns for even $k$.

## Source correspondence

- `main.tex`, Section `\label{sec:motzkin}` (lines 442–448,
  introducing Subsection `\label{even}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset

section SetupAndBijections

/-- Allowed step set $\{(1, 2k), (1, k - 1), (1, -2)\}$ for even $k$-Motzkin paths. -/
def evenMotzkinStepSet (k : ℕ+) : Set (ℤ × ℤ) :=
  {((1 : ℤ), 2 * (k : ℤ)), ((1 : ℤ), (k : ℤ) - 1), ((1 : ℤ), -2)}

/-- Explicit unfolding of `evenMotzkinStepSet`. -/
theorem evenMotzkinStepSet_def (k : ℕ+) :
    evenMotzkinStepSet k = {((1 : ℤ), 2 * (k : ℤ)), ((1 : ℤ), (k : ℤ) - 1), ((1 : ℤ), -2)} := by
  rfl

@[simp, grind =]
theorem mem_evenMotzkinStepSet_iff (k : ℕ+) (s : ℤ × ℤ) :
    s ∈ evenMotzkinStepSet k ↔ s = (1, 2 * (k : ℤ)) ∨ s = (1, (k : ℤ) - 1) ∨ s = (1, -2) := by
  simp [evenMotzkinStepSet_def]

/-- Lower bounds `1 ≤ s.1` and `-2 ≤ s.2` for steps in `evenMotzkinStepSet k`. -/
theorem evenMotzkinStepSet_bounds (k : ℕ+) {s : ℤ × ℤ} (hs : s ∈ evenMotzkinStepSet k) :
    1 ≤ s.1 ∧ -(2 : ℤ) ≤ s.2 := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rcases (mem_evenMotzkinStepSet_iff k s).mp hs with rfl | rfl | rfl <;> exact ⟨le_rfl, by omega⟩

/-- Finiteness of nonnegative-altitude paths in `evenMotzkinStepSet k` to `((k + 1) * n, 0)`. -/
theorem finite_evenMotzkinPathSet (k : ℕ+) (n : ℕ) :
    (nonnegLatticePathSet (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0)).Finite :=
  finite_nonnegLatticePathSet_of_step_bounds 2 (fun _ hs ↦ evenMotzkinStepSet_bounds k hs)
    (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0)

/-- The finite set $\mathcal{M}_n^{(k)}$ of nonnegative paths from `(0, 0)` to
`(((k : ℕ) + 1) * n, 0)` with step set `evenMotzkinStepSet k`. -/
noncomputable def evenMotzkinPathFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset (finite_evenMotzkinPathSet k n)

/-- Explicit unfolding of `evenMotzkinPathFinset`. -/
theorem evenMotzkinPathFinset_def (k : ℕ+) (n : ℕ) :
    evenMotzkinPathFinset k n = nonnegLatticePathFinset (finite_evenMotzkinPathSet k n) := by rfl

@[simp, grind =]
theorem mem_evenMotzkinPathFinset_iff (k : ℕ+) (n : ℕ) {P : List (ℤ × ℤ)} :
    P ∈ evenMotzkinPathFinset k n ↔
      IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0) P := by
  simp [evenMotzkinPathFinset_def]

/-- Diagonal step set `{(0, 2), (1, 1), (2, 0)}` for the reversal bijection. -/
def evenMotzkinDiagStepSet : Set (ℤ × ℤ) := {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}

/-- Explicit unfolding of `evenMotzkinDiagStepSet`. -/
theorem evenMotzkinDiagStepSet_def :
    evenMotzkinDiagStepSet = {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)} := by rfl

@[simp, grind =]
theorem mem_evenMotzkinDiagStepSet_iff (t : ℤ × ℤ) :
    t ∈ evenMotzkinDiagStepSet ↔ t = (0, 2) ∨ t = (1, 1) ∨ t = (2, 0) := by
  simp [evenMotzkinDiagStepSet_def]

/-- Finiteness of diagonal-step paths from `(0, 0)` to `(2 * n, 2 * k * n)` above `y = k * x`. -/
theorem finite_evenMotzkinDiagSet (k : ℕ+) (n : ℕ) :
    (latticePathSet evenMotzkinDiagStepSet (0, 0) (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ))
      (-(k : ℤ)) 1 0).Finite :=
  finite_latticePathSet_of_finite_steps
    (by rw [evenMotzkinDiagStepSet_def]; exact (Set.finite_singleton _).insert _ |>.insert _)
    (wx := 1) (wy := 1)
    (fun t ht ↦ by
      rcases (mem_evenMotzkinDiagStepSet_iff t).mp ht with rfl | rfl | rfl <;> omega)
    (0, 0) (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0

/-- Finite set of diagonal-step paths from `(0, 0)` to `(2 * n, 2 * k * n)` never below
`y = k * x`. -/
noncomputable def evenMotzkinDiagFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  latticePathFinset (finite_evenMotzkinDiagSet k n)

/-- Explicit unfolding of `evenMotzkinDiagFinset`. -/
theorem evenMotzkinDiagFinset_def (k : ℕ+) (n : ℕ) :
    evenMotzkinDiagFinset k n = latticePathFinset (finite_evenMotzkinDiagSet k n) := by rfl

@[simp, grind =]
theorem mem_evenMotzkinDiagFinset_iff (k : ℕ+) (n : ℕ) {P' : List (ℤ × ℤ)} :
    P' ∈ evenMotzkinDiagFinset k n ↔
      IsLinearBoundedLatticePath evenMotzkinDiagStepSet (0, 0)
        (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P' := by
  simp [evenMotzkinDiagFinset_def]

private def diagFwd (k : ℕ+) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.2 = 2 * (k : ℤ) then (2, 0) else if s.2 = (k : ℤ) - 1 then (1, 1) else (0, 2)

private def diagBwd (k : ℕ+) (t : ℤ × ℤ) : ℤ × ℤ :=
  if t = (2, 0) then (1, 2 * (k : ℤ)) else if t = (1, 1) then (1, (k : ℤ) - 1) else (1, -2)

private lemma diagFwd_eq_cases (k : ℕ+) {s : ℤ × ℤ} (hs : s ∈ evenMotzkinStepSet k) :
    (s = (1, 2 * (k : ℤ)) ∧ diagFwd k s = (2, 0)) ∨
    (s = (1, (k : ℤ) - 1) ∧ diagFwd k s = (1, 1)) ∨
    (s = (1, -2) ∧ diagFwd k s = (0, 2)) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rcases (mem_evenMotzkinStepSet_iff k s).mp hs with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [diagFwd]⟩
  · exact Or.inr (Or.inl ⟨rfl, by simp [diagFwd, show (k : ℤ) - 1 ≠ 2 * (k : ℤ) by omega]⟩)
  · exact Or.inr (Or.inr ⟨rfl, by
      simp [diagFwd, show (-2 : ℤ) ≠ 2 * (k : ℤ) by omega,
        show (-2 : ℤ) ≠ (k : ℤ) - 1 by omega]⟩)

/-- Reversal-and-shear bijection between nonnegative `evenMotzkinStepSet k` paths from `(0, 0)`
to `((k + 1) * n, 0)` and paths from `(0, 0)` to `(2 * n, 2 * k * n)` using
`{(0, 2), (1, 1), (2, 0)}` never below `y = k * x`. -/
def evenMotzkinDiagEquiv (k : ℕ+) (n : ℕ) :
    {P // IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0) P} ≃
      {P' // IsLinearBoundedLatticePath evenMotzkinDiagStepSet (0, 0)
        (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'} :=
  let target : ℤ × ℤ := ((((k : ℕ) + 1) * n : ℕ), 0)
  let target' : ℤ × ℤ := (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ))
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hkc : (k : ℤ) + 1 ≠ 0 := by omega
  latticePathReversalEquiv (S := evenMotzkinStepSet k) (S' := evenMotzkinDiagStepSet)
    (target := target) (target' := target') (a := 0) (b := 1) (a' := -(k : ℤ)) (b' := 1)
    (m := 1) zero_lt_one (by simp [target]) (by dsimp [target']; ring)
    (diagFwd k) (diagBwd k)
    (fun _ hs ↦ by
      rcases diagFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h, diagBwd])
    (fun _ ht ↦ by
      rcases (mem_evenMotzkinDiagStepSet_iff _).mp ht with rfl | rfl | rfl <;>
        simp [diagFwd, diagBwd, show (k : ℤ) - 1 ≠ 2 * (k : ℤ) by omega,
          show (-2 : ℤ) ≠ 2 * (k : ℤ) by omega, show (-2 : ℤ) ≠ (k : ℤ) - 1 by omega])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear (diagFwd k) (c₁ := (k : ℤ) + 1)
      (c₂ := (k : ℤ) + 1) (α₁ := 2) (β₁ := 1) (α₂ := 2 * (k : ℤ)) (β₂ := -1) hkc hkc
      (fun _ hs ↦ by
        rcases diagFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)
      (fun _ hs ↦ by
        rcases diagFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)
      (by dsimp [target, target']; ring) (by dsimp [target, target']; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear (diagBwd k) (c₁ := 2) (c₂ := 1)
      (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1) (by decide) (by decide)
      (fun _ ht ↦ by
        rcases (mem_evenMotzkinDiagStepSet_iff _).mp ht with rfl | rfl | rfl <;> simp [diagBwd])
      (fun _ ht ↦ by
        rcases (mem_evenMotzkinDiagStepSet_iff _).mp ht with rfl | rfl | rfl <;>
          simp [diagBwd] <;> ring)
      (by dsimp [target, target']; ring) (by dsimp [target, target']; ring) hP' hend)
    (fun _ hs ↦ by
      rcases diagFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)

/-- Evaluation of `evenMotzkinDiagEquiv` on a path. -/
theorem evenMotzkinDiagEquiv_apply (k : ℕ+) (n : ℕ)
    (P : {P // IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0)
      ((((k : ℕ) + 1) * n : ℕ), 0) P}) :
    (evenMotzkinDiagEquiv k n P).1 =
      (P.1.map fun s ↦
        if s.2 = 2 * (k : ℤ) then (2, 0)
        else if s.2 = (k : ℤ) - 1 then (1, 1) else (0, 2)).reverse := by
  rfl

/-- Evaluation of `(evenMotzkinDiagEquiv k n).symm` on a path. -/
theorem evenMotzkinDiagEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath evenMotzkinDiagStepSet (0, 0)
      (2 * (n : ℤ), 2 * (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'}) :
    ((evenMotzkinDiagEquiv k n).symm P').1 =
      (P'.1.map fun t ↦
        if t = (2, 0) then (1, 2 * (k : ℤ))
        else if t = (1, 1) then (1, (k : ℤ) - 1) else (1, -2)).reverse := by
  rfl

/-- Classical Motzkin step set `{(1, 1), (1, 0), (1, -1)}` for the level-step bijection. -/
def evenMotzkinLevelStepSet : Set (ℤ × ℤ) := {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}

/-- Explicit unfolding of `evenMotzkinLevelStepSet`. -/
theorem evenMotzkinLevelStepSet_def :
    evenMotzkinLevelStepSet = {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)} := by rfl

@[simp, grind =]
theorem mem_evenMotzkinLevelStepSet_iff (t : ℤ × ℤ) :
    t ∈ evenMotzkinLevelStepSet ↔ t = (1, 1) ∨ t = (1, 0) ∨ t = (1, -1) := by
  simp [evenMotzkinLevelStepSet_def]

/-- Finiteness of level-step paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)` never below
`y = ((k - 1) / (k + 1)) * x`. -/
theorem finite_evenMotzkinLevelSet (k : ℕ+) (n : ℕ) :
    (latticePathSet evenMotzkinLevelStepSet (0, 0)
      ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0).Finite :=
  finite_latticePathSet_of_finite_steps
    (by rw [evenMotzkinLevelStepSet_def]; exact (Set.finite_singleton _).insert _ |>.insert _)
    (wx := 1) (wy := 0)
    (fun t ht ↦ by
      rcases (mem_evenMotzkinLevelStepSet_iff t).mp ht with rfl | rfl | rfl <;> omega)
    (0, 0) ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ))
    (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0

/-- Finite set of level-step paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)` never below
`y = ((k - 1) / (k + 1)) * x`. -/
noncomputable def evenMotzkinLevelFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  latticePathFinset (finite_evenMotzkinLevelSet k n)

/-- Explicit unfolding of `evenMotzkinLevelFinset`. -/
theorem evenMotzkinLevelFinset_def (k : ℕ+) (n : ℕ) :
    evenMotzkinLevelFinset k n = latticePathFinset (finite_evenMotzkinLevelSet k n) := by rfl

@[simp, grind =]
theorem mem_evenMotzkinLevelFinset_iff (k : ℕ+) (n : ℕ) {P' : List (ℤ × ℤ)} :
    P' ∈ evenMotzkinLevelFinset k n ↔
      IsLinearBoundedLatticePath evenMotzkinLevelStepSet (0, 0)
        ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ))
        (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P' := by
  simp [evenMotzkinLevelFinset_def]

private def levelFwd (k : ℕ+) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.2 = 2 * (k : ℤ) then (1, -1) else if s.2 = (k : ℤ) - 1 then (1, 0) else (1, 1)

private def levelBwd (k : ℕ+) (t : ℤ × ℤ) : ℤ × ℤ :=
  if t.2 = -1 then (1, 2 * (k : ℤ)) else if t.2 = 0 then (1, (k : ℤ) - 1) else (1, -2)

private lemma levelFwd_eq_cases (k : ℕ+) {s : ℤ × ℤ} (hs : s ∈ evenMotzkinStepSet k) :
    (s = (1, 2 * (k : ℤ)) ∧ levelFwd k s = (1, -1)) ∨
    (s = (1, (k : ℤ) - 1) ∧ levelFwd k s = (1, 0)) ∨
    (s = (1, -2) ∧ levelFwd k s = (1, 1)) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rcases (mem_evenMotzkinStepSet_iff k s).mp hs with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [levelFwd]⟩
  · exact Or.inr (Or.inl ⟨rfl, by simp [levelFwd, show (k : ℤ) - 1 ≠ 2 * (k : ℤ) by omega]⟩)
  · exact Or.inr (Or.inr ⟨rfl, by
      simp [levelFwd, show (-2 : ℤ) ≠ 2 * (k : ℤ) by omega,
        show (-2 : ℤ) ≠ (k : ℤ) - 1 by omega]⟩)

/-- Reversal-and-shear bijection between nonnegative `evenMotzkinStepSet k` paths from `(0, 0)`
to `((k + 1) * n, 0)` and paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)` using
`{(1, 1), (1, 0), (1, -1)}` never below `y = ((k - 1) / (k + 1)) * x`. -/
def evenMotzkinLevelEquiv (k : ℕ+) (n : ℕ) :
    {P // IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0) P} ≃
      {P' // IsLinearBoundedLatticePath evenMotzkinLevelStepSet (0, 0)
        ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ))
        (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'} :=
  let target : ℤ × ℤ := ((((k : ℕ) + 1) * n : ℕ), 0)
  let target' : ℤ × ℤ := ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ))
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hkc : (k : ℤ) + 1 ≠ 0 := by omega
  have hksub : ((((k : ℕ) - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by rw [Nat.cast_sub k.pos, Nat.cast_one]
  latticePathReversalEquiv (S := evenMotzkinStepSet k) (S' := evenMotzkinLevelStepSet)
    (target := target) (target' := target') (a := 0) (b := 1)
    (a' := -((k : ℤ) - 1)) (b' := (k : ℤ) + 1) (m := 1) zero_lt_one
    (by simp [target]) (by dsimp [target']; rw [hksub]; ring)
    (levelFwd k) (levelBwd k)
    (fun _ hs ↦ by
      rcases levelFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h, levelBwd])
    (fun _ ht ↦ by
      rcases (mem_evenMotzkinLevelStepSet_iff _).mp ht with rfl | rfl | rfl <;>
        simp [levelFwd, levelBwd, show (k : ℤ) - 1 ≠ 2 * (k : ℤ) by omega,
          show (-2 : ℤ) ≠ 2 * (k : ℤ) by omega, show (-2 : ℤ) ≠ (k : ℤ) - 1 by omega])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear (levelFwd k) (c₁ := 1) (c₂ := (k : ℤ) + 1)
      (α₁ := 1) (β₁ := 0) (α₂ := (k : ℤ) - 1) (β₂ := -1) (by decide) hkc
      (fun _ hs ↦ by
        rcases levelFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)
      (fun _ hs ↦ by
        rcases levelFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)
      (by dsimp [target, target']; ring)
      (by dsimp [target, target']; rw [hksub]; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear (levelBwd k) (c₁ := 1) (c₂ := 1)
      (α₁ := 1) (β₁ := 0) (α₂ := (k : ℤ) - 1) (β₂ := -((k : ℤ) + 1)) (by decide) (by decide)
      (fun _ ht ↦ by
        rcases (mem_evenMotzkinLevelStepSet_iff _).mp ht with rfl | rfl | rfl <;> simp [levelBwd])
      (fun _ ht ↦ by
        rcases (mem_evenMotzkinLevelStepSet_iff _).mp ht with rfl | rfl | rfl <;>
          simp [levelBwd] <;> ring)
      (by dsimp [target, target']; ring)
      (by dsimp [target, target']; rw [hksub]; ring) hP' hend)
    (fun _ hs ↦ by
      rcases levelFwd_eq_cases k hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> ring)

/-- Evaluation of `evenMotzkinLevelEquiv` on a path. -/
theorem evenMotzkinLevelEquiv_apply (k : ℕ+) (n : ℕ)
    (P : {P // IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0)
      ((((k : ℕ) + 1) * n : ℕ), 0) P}) :
    (evenMotzkinLevelEquiv k n P).1 =
      (P.1.map fun s ↦
        if s.2 = 2 * (k : ℤ) then (1, -1)
        else if s.2 = (k : ℤ) - 1 then (1, 0) else (1, 1)).reverse := by
  rfl

/-- Evaluation of `(evenMotzkinLevelEquiv k n).symm` on a path. -/
theorem evenMotzkinLevelEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath evenMotzkinLevelStepSet (0, 0)
      ((((k : ℕ) + 1) * n : ℕ), (((k : ℕ) - 1) * n : ℕ)) (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'}) :
    ((evenMotzkinLevelEquiv k n).symm P').1 =
      (P'.1.map fun t ↦
        if t.2 = -1 then (1, 2 * (k : ℤ))
        else if t.2 = 0 then (1, (k : ℤ) - 1) else (1, -2)).reverse := by
  rfl

private lemma card_finset_eq_of_subtype_equiv {A B : Finset (List (ℤ × ℤ))}
    {P : List (ℤ × ℤ) → Prop} {Q : List (ℤ × ℤ) → Prop}
    (hA : ∀ x, x ∈ A ↔ P x) (hB : ∀ y, y ∈ B ↔ Q y) (e : {x // P x} ≃ {y // Q y}) :
    A.card = B.card := by
  classical
  refine Finset.card_bij (fun x hx ↦ (e ⟨x, (hA x).mp hx⟩).1)
    (fun x hx ↦ (hB _).mpr (e ⟨x, (hA x).mp hx⟩).2)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun y hy ↦ ⟨(e.symm ⟨y, (hB y).mp hy⟩).1, (hA _).mpr (e.symm ⟨y, (hB y).mp hy⟩).2,
      congrArg Subtype.val (e.apply_symm_apply _)⟩)

/-- Cardinality equality induced by `evenMotzkinDiagEquiv`. -/
theorem card_evenMotzkin_eq_diag (k : ℕ+) (n : ℕ) :
    (evenMotzkinPathFinset k n).card = (evenMotzkinDiagFinset k n).card :=
  card_finset_eq_of_subtype_equiv (fun _ ↦ mem_evenMotzkinPathFinset_iff k n)
    (fun _ ↦ mem_evenMotzkinDiagFinset_iff k n) (evenMotzkinDiagEquiv k n)

/-- Cardinality equality induced by `evenMotzkinLevelEquiv`. -/
theorem card_evenMotzkin_eq_level (k : ℕ+) (n : ℕ) :
    (evenMotzkinPathFinset k n).card = (evenMotzkinLevelFinset k n).card :=
  card_finset_eq_of_subtype_equiv (fun _ ↦ mem_evenMotzkinPathFinset_iff k n)
    (fun _ ↦ mem_evenMotzkinLevelFinset_iff k n) (evenMotzkinLevelEquiv k n)

private lemma evenMotzkin_path_invariant (k : ℕ+) (start : ℤ × ℤ) {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s ∈ evenMotzkinStepSet k) :
    ((k : ℤ) + 1) ∣ ((pathEnd start P).2 - start.2 + 2 * ((pathEnd start P).1 - start.1)) := by
  induction P generalizing start with
  | nil => simp
  | cons s ss ih =>
    have hs : ((k : ℤ) + 1) ∣ (s.2 + 2 * s.1) := by
      rcases (mem_evenMotzkinStepSet_iff k s).mp (hP s (by simp)) with rfl | rfl | rfl
      · exact ⟨2, by ring⟩
      · exact ⟨1, by ring⟩
      · exact ⟨0, by ring⟩
    have hss := ih (start.1 + s.1, start.2 + s.2) fun t ht ↦ hP t (by simp [ht])
    simp only [pathEnd_cons]
    have heq : (pathEnd (start.1 + s.1, start.2 + s.2) ss).2 - start.2 +
        2 * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).1 - start.1) =
        ((pathEnd (start.1 + s.1, start.2 + s.2) ss).2 - (start.2 + s.2) +
          2 * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).1 - (start.1 + s.1))) +
          (s.2 + 2 * s.1) := by ring
    rw [heq]; exact dvd_add hss hs

private def unitReturnBlock (k : ℕ+) : List (ℤ × ℤ) :=
  [(1, (k : ℤ) - 1), (1, (k : ℤ) - 1)] ++ List.replicate ((k : ℕ) - 1) (1, -2)

private lemma pathEnd_replicate_down (m : ℕ) (start : ℤ × ℤ) :
    pathEnd start (List.replicate m (1, -2)) = (start.1 + m, start.2 - 2 * m) := by
  induction m generalizing start with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, pathEnd_cons, ih]; ext <;> dsimp <;> ring

private lemma isNonnegLatticePath_unitReturnBlock (k : ℕ+) :
    IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1 : ℕ) : ℤ), 0)
      (unitReturnBlock k) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hksub : (((k : ℕ) - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub k.pos, Nat.cast_one]
  rw [isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
  · simp only [unitReturnBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hs
    rcases hs with (rfl | rfl) | ⟨_, rfl⟩ <;> simp [mem_evenMotzkinStepSet_iff]
  · simp only [unitReturnBlock, pathEnd_append, pathEnd_cons, pathEnd_nil, zero_add,
      pathEnd_replicate_down, hksub]
    ext <;> dsimp only <;> push_cast <;> ring
  · obtain ⟨T, hT⟩ := hQ
    dsimp only [unitReturnBlock] at hT
    rcases List.append_eq_append_iff.mp hT with ⟨c, hQeq, _⟩ | ⟨c, hQeq, hc⟩
    · have hlen : Q.length ≤ 2 := by
        have := congrArg List.length hQeq
        simp only [List.length_cons, List.length_nil, List.length_append] at this; omega
      have htake : Q = [(1, (k : ℤ) - 1), (1, (k : ℤ) - 1)].take Q.length := by
        rw [hQeq, List.take_left]
      rcases (by omega : Q.length = 0 ∨ Q.length = 1 ∨ Q.length = 2) with h | h | h <;>
        rw [htake, h] <;> simp [pathEnd_cons] <;> omega
    · rw [hQeq, pathEnd_append, pathEnd_cons, pathEnd_cons, pathEnd_nil]
      have hclen : c.length ≤ (k : ℕ) - 1 := by
        have := congrArg List.length hc
        simp only [List.length_append, List.length_replicate] at this; omega
      have hceq : c = List.replicate c.length (1, (-2 : ℤ)) := by
        have := congrArg (List.take c.length) hc
        rw [List.take_left, List.take_replicate, Nat.min_eq_left hclen] at this; exact this.symm
      rw [hceq, pathEnd_replicate_down]; dsimp only
      have hclenZ : (c.length : ℤ) ≤ (k : ℤ) - 1 := by rw [← hksub]; exact_mod_cast hclen
      linarith

private lemma exists_evenMotzkin_path_of_mul (k : ℕ+) (n : ℕ) :
    ∃ P, IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((((k : ℕ) + 1) * n : ℕ), 0) P := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih; refine ⟨P ++ unitReturnBlock k, hP.append ?_⟩
    simpa [Nat.mul_succ, Nat.cast_add, add_comm, zero_add] using
      (isNonnegLatticePath_translate_fst (S := evenMotzkinStepSet k)
        (0, 0) ((((k : ℕ) + 1 : ℕ) : ℤ), 0) ((((k : ℕ) + 1) * n : ℕ) : ℤ)
        (unitReturnBlock k)).mpr (isNonnegLatticePath_unitReturnBlock k)

/-- Axis-return divisibility: for even $k \in \mathbb{Z}_+$, an even $k$-Motzkin path can return
to `(x, 0)` on the $x$-axis if and only if `(k + 1) ∣ x`. -/
theorem evenMotzkin_return_dvd_iff (k : ℕ+) (hk : Even (k : ℕ)) (x : ℕ) :
    ((k : ℕ) + 1) ∣ x ↔
      Nonempty {P // IsNonnegLatticePath (evenMotzkinStepSet k) (0, 0) ((x : ℤ), 0) P} := by
  constructor
  · rintro ⟨n, rfl⟩; obtain ⟨P, hP⟩ := exists_evenMotzkin_path_of_mul k n
    exact ⟨⟨P, by simpa using hP⟩⟩
  · rintro ⟨⟨P, hP⟩⟩
    have hinv := evenMotzkin_path_invariant k (0, 0) fun _ hs ↦ hP.step_mem hs
    rw [hP.pathEnd_eq] at hinv; simp only [sub_zero, zero_add] at hinv
    have hdvd : ((k : ℕ) + 1) ∣ 2 * x := by exact_mod_cast hinv
    have hcop : Nat.Coprime ((k : ℕ) + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; rcases hk with ⟨m, hm⟩; omega
    exact hcop.dvd_of_dvd_mul_left hdvd

end SetupAndBijections

end Papers.arxiv_2501_01152
