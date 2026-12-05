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

public import Papers.arxiv_2501_01152.UniquenessAndLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd $k$-Motzkin Paths, Geometric Bijections, and Axis-Return Divisibility

This module formalizes the Section 5 introduction and odd-$k$ setup of Jun Yan's *Lattice paths
enumerations weighted by ascent lengths* (`arXiv:2501.01152`) under standard Lean axioms:

- **Standard Motzkin bijection**: `motzkinStandardDiagEquiv` and `card_motzkinStandard_eq_diag`
  establish the bijection between nonnegative $\{(1, 1), (1, 0), (1, -1)\}$-paths from $(0, 0)$ to
  $(n, 0)$ and $\{(0, 2), (1, 1), (2, 0)\}$-paths from $(0, 0)$ to $(n, n)$ staying on or above
  $y = x$.
- **Odd $k$-Motzkin paths and generating series**: `oddMotzkinStepSet`, `oddMotzkinPathFinset`,
  `oddMotzkinPathFinset_eq_allowedPathFinset`, `oddMotzkinAllowedEquiv`, `oddMotzkinWeightedSum`,
  `oddMotzkinWeightedSum_eq_weightedPathSum`, and `oddMotzkinSeries` set up $\mathcal{M}_n^{(k)}$,
  $m_n$, and $M(x)$ and identify them with the general Section 1–2 framework at length
  $\frac{k + 1}{2} n$.
- **Geometric bijections and axis-return divisibility**: `oddMotzkinDiagEquiv`,
  `oddMotzkinLevelEquiv`, and `oddMotzkin_return_dvd_iff` prove the two reversal-and-shear
  bijections and the return criterion $\frac{k + 1}{2} \mid x$.

## Main declarations

- `Papers.arxiv_2501_01152.motzkinStandardDiagEquiv`,
  `Papers.arxiv_2501_01152.card_motzkinStandard_eq_diag`: standard Motzkin diagonal bijection.
- `Papers.arxiv_2501_01152.oddMotzkinStepSet`,
  `Papers.arxiv_2501_01152.oddMotzkinPathFinset`,
  `Papers.arxiv_2501_01152.oddMotzkinAllowedEquiv`,
  `Papers.arxiv_2501_01152.oddMotzkinWeightedSum`,
  `Papers.arxiv_2501_01152.oddMotzkinSeries`: odd $k$-Motzkin step set, path finset
  $\mathcal{M}_n^{(k)}$, ascent-weighted sum $m_n$, and generating series $M(x)$.
- `Papers.arxiv_2501_01152.oddMotzkinDiagEquiv`,
  `Papers.arxiv_2501_01152.card_oddMotzkin_eq_diag`,
  `Papers.arxiv_2501_01152.oddMotzkinLevelEquiv`,
  `Papers.arxiv_2501_01152.card_oddMotzkin_eq_level`: odd $k$-Motzkin geometric bijections.
- `Papers.arxiv_2501_01152.oddMotzkin_return_dvd_iff`: axis-return divisibility criterion.

## Source correspondence

- `main.tex`, Section 5, `\label{sec:motzkin}` (line 432):
  `motzkinStandardDiagEquiv`, `card_motzkinStandard_eq_diag`.
- `main.tex`, Section 5, `\label{sec:motzkin}` (lines 436–440):
  `oddMotzkinStepSet`, `oddMotzkinPathFinset`, `oddMotzkinDiagEquiv`, `card_oddMotzkin_eq_diag`,
  `oddMotzkinLevelEquiv`, `card_oddMotzkin_eq_level`.
- `main.tex`, Section 5, `\label{sec:motzkin}` (line 448):
  `oddMotzkin_return_dvd_iff`.
- `main.tex`, Section 5.1, `\label{odd}` (lines 451–458):
  `oddMotzkinPathFinset_eq_allowedPathFinset`, `oddMotzkinAllowedEquiv`, `oddMotzkinWeightedSum`,
  `oddMotzkinWeightedSum_eq_weightedPathSum`, `oddMotzkinSeries`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Standard Motzkin path bijection -/

section StandardBijection

private lemma card_latticePathFinset_eq_of_equiv {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' : ℤ} (hfin : (latticePathSet S (0, 0) target a b 0).Finite)
    (hfin' : (latticePathSet S' (0, 0) target' a' b' 0).Finite)
    (e : {P // IsLinearBoundedLatticePath S (0, 0) target a b 0 P} ≃
      {P' // IsLinearBoundedLatticePath S' (0, 0) target' a' b' 0 P'}) :
    (latticePathFinset hfin).card = (latticePathFinset hfin').card := by
  classical
  refine Finset.card_bij (fun P hP ↦ (e ⟨P, (mem_latticePathFinset_iff hfin).mp hP⟩).1)
    ?_ ?_ ?_
  · intro P hP
    exact (mem_latticePathFinset_iff hfin').mpr
      (e ⟨P, (mem_latticePathFinset_iff hfin).mp hP⟩).2
  · intro P₁ hP₁ P₂ hP₂ heq
    rw [mem_latticePathFinset_iff] at hP₁ hP₂
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · intro P' hP'
    rw [mem_latticePathFinset_iff] at hP'
    refine ⟨(e.symm ⟨P', hP'⟩).1, ?_, ?_⟩
    · exact (mem_latticePathFinset_iff hfin).mpr (e.symm ⟨P', hP'⟩).2
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨P', hP'⟩)

private lemma map_prefix_of_prefix_map {α β : Type*} {f : α → β} {P : List α} {Q' : List β}
    (h : Q' <+: P.map f) :
    ∃ Q, Q <+: P ∧ Q.map f = Q' := by
  obtain ⟨T', hT'⟩ := h
  refine ⟨P.take Q'.length, List.take_prefix _ _, ?_⟩
  rw [List.map_take, ← hT', List.take_left]

private lemma motzkin_diag_form_map_std (Q : List (ℤ × ℤ)) :
    -(pathEnd (0, 0) (Q.map fun s ↦ (s.1 - s.2, s.1 + s.2))).1 +
        (pathEnd (0, 0) (Q.map fun s ↦ (s.1 - s.2, s.1 + s.2))).2 =
      2 * (pathEnd (0, 0) Q).2 := by
  induction Q with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, pathEnd_eq_sum, zero_add, List.sum_cons] at ih ⊢
    linarith

private lemma motzkin_std_snd_map_diag (Q' : List (ℤ × ℤ))
    (hQ' : ∀ t ∈ Q', t ∈ ({((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)} : Set (ℤ × ℤ))) :
    2 * (pathEnd (0, 0) (Q'.map fun t ↦
        if t = (0, 2) then (1, 1) else if t = (1, 1) then (1, 0) else (1, -1))).2 =
      -(pathEnd (0, 0) Q').1 + (pathEnd (0, 0) Q').2 := by
  induction Q' with
  | nil => simp
  | cons t ts ih =>
    have ht := hQ' t (by simp)
    have hts := ih fun u hu ↦ hQ' u (by simp [hu])
    simp only [List.map_cons, pathEnd_eq_sum, zero_add, List.sum_cons] at hts ⊢
    rcases ht with rfl | rfl | rfl <;> simp at hts ⊢ <;> linarith

/-- Finiteness of the set of standard nonnegative Motzkin paths of size `n`. -/
theorem finite_motzkinStandardSet (n : ℕ) :
    (nonnegLatticePathSet {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) ((n : ℤ), 0)).Finite :=
  finite_nonnegLatticePathSet_of_finite_steps (by simp) (wx := 1) (wy := 0)
    (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> omega) (0, 0) ((n : ℤ), 0)

/-- Finiteness of the set of diagonal Motzkin paths from `(0, 0)` to `(n, n)` with steps
`{(0, 2), (1, 1), (2, 0)}` staying on or above `y = x`. -/
theorem finite_motzkinStandardDiagSet (n : ℕ) :
    (latticePathSet {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0).Finite :=
  finite_latticePathSet_of_finite_steps (by simp) (wx := 1) (wy := 1)
    (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> omega) (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0

/-- Bijection between standard nonnegative Motzkin paths from `(0, 0)` to `(n, 0)` with steps
`{(1, 1), (1, 0), (1, -1)}` and lattice paths from `(0, 0)` to `(n, n)` with steps
`{(0, 2), (1, 1), (2, 0)}` satisfying `-x + y ≥ 0` at every vertex. -/
def motzkinStandardDiagEquiv (n : ℕ) :
    {P // IsNonnegLatticePath {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) ((n : ℤ), 0) P} ≃
    {P' // IsLinearBoundedLatticePath {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0 P'} where
  toFun P :=
    ⟨P.1.map fun s ↦ (s.1 - s.2, s.1 + s.2), by
      rw [isLinearBoundedLatticePath_iff]
      refine ⟨fun t ht ↦ ?_, ?_, fun Q' hQ' ↦ ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        rcases P.2.step_mem hs with rfl | rfl | rfl <;> simp
      · exact pathEnd_map_eq_of_linear (fun s ↦ (s.1 - s.2, s.1 + s.2))
          (c₁ := 1) (c₂ := 1) (α₁ := 1) (β₁ := -1) (α₂ := 1) (β₂ := 1)
          one_ne_zero one_ne_zero (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
          (by ring) (by ring) P.2.1 P.2.pathEnd_eq
      · obtain ⟨Q, hQ, rfl⟩ := map_prefix_of_prefix_map hQ'
        have hlin := motzkin_diag_form_map_std Q
        have hnonneg := P.2.prefix_nonneg hQ
        linarith⟩
  invFun P' :=
    ⟨P'.1.map fun t ↦ if t = (0, 2) then (1, 1) else if t = (1, 1) then (1, 0) else (1, -1), by
      rw [isNonnegLatticePath_iff]
      refine ⟨fun s hs ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        rcases P'.2.step_mem ht with rfl | rfl | rfl <;> simp
      · exact pathEnd_map_eq_of_linear
          (fun t ↦ if t = (0, 2) then (1, 1) else if t = (1, 1) then (1, 0) else (1, -1))
          (c₁ := 2) (c₂ := 2) (α₁ := 1) (β₁ := 1) (α₂ := -1) (β₂ := 1)
          (by decide) (by decide)
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp)
          (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp)
          (by ring) (by ring) P'.2.1 P'.2.pathEnd_eq
      · obtain ⟨Q', hQ', rfl⟩ := map_prefix_of_prefix_map hQ
        have hlin := motzkin_std_snd_map_diag Q' fun t ht ↦ P'.2.step_mem (hQ'.mem ht)
        have hnonneg := P'.2.prefix_bound hQ'
        linarith⟩
  left_inv P := by
    ext1; dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun s hs ↦ ?_).trans (List.map_id P.1)
    rcases P.2.step_mem hs with rfl | rfl | rfl <;> simp
  right_inv P' := by
    ext1; dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun t ht ↦ ?_).trans (List.map_id P'.1)
    rcases P'.2.step_mem ht with rfl | rfl | rfl <;> simp

/-- Evaluation of `motzkinStandardDiagEquiv` on a path. -/
@[simp]
theorem motzkinStandardDiagEquiv_apply (n : ℕ)
    (P : {P // IsNonnegLatticePath {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) ((n : ℤ), 0) P}) :
    (motzkinStandardDiagEquiv n P).1 = P.1.map fun s ↦ (s.1 - s.2, s.1 + s.2) := by rfl

/-- Evaluation of `(motzkinStandardDiagEquiv n).symm` on a path. -/
@[simp]
theorem motzkinStandardDiagEquiv_symm_apply (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0 P'}) :
    ((motzkinStandardDiagEquiv n).symm P').1 =
      P'.1.map fun t ↦ if t = (0, 2) then (1, 1) else if t = (1, 1) then (1, 0) else (1, -1) := by
  rfl

/-- Cardinality equality between standard Motzkin paths of size `n` and diagonal
`{(0, 2), (1, 1), (2, 0)}`-paths from `(0, 0)` to `(n, n)` staying on or above `y = x`. -/
theorem card_motzkinStandard_eq_diag (n : ℕ) :
    (nonnegLatticePathFinset (finite_motzkinStandardSet n)).card =
      (latticePathFinset (finite_motzkinStandardDiagSet n)).card :=
  card_latticePathFinset_eq_of_equiv (finite_motzkinStandardSet n)
    (finite_motzkinStandardDiagSet n) (motzkinStandardDiagEquiv n)

end StandardBijection

/-! ### Odd `k`-Motzkin setup and geometric bijections -/

section OddMotzkinSetup

/-- The step set `{(1, k), (1, (k - 1) / 2), (1, -1)}` of odd `k`-Motzkin paths. -/
def oddMotzkinStepSet (k : ℕ+) : Set (ℤ × ℤ) :=
  {((1 : ℤ), (k : ℤ)), ((1 : ℤ), ((k : ℤ) - 1) / 2), ((1 : ℤ), -1)}

/-- Explicit unfolding of `oddMotzkinStepSet`. -/
theorem oddMotzkinStepSet_def (k : ℕ+) :
    oddMotzkinStepSet k =
      {((1 : ℤ), (k : ℤ)), ((1 : ℤ), ((k : ℤ) - 1) / 2), ((1 : ℤ), -1)} := by rfl

/-- Membership characterization for `oddMotzkinStepSet`. -/
@[simp, grind =]
theorem mem_oddMotzkinStepSet_iff {k : ℕ+} {s : ℤ × ℤ} :
    s ∈ oddMotzkinStepSet k ↔
      s = (1, (k : ℤ)) ∨ s = (1, ((k : ℤ) - 1) / 2) ∨ s = (1, -1) := by rfl

/-- At `k = 1`, `oddMotzkinStepSet 1` is the standard Motzkin step set
`{(1, 1), (1, 0), (1, -1)}`. -/
@[simp]
theorem oddMotzkinStepSet_one :
    oddMotzkinStepSet 1 = {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)} := by
  ext ⟨a, b⟩; simp

private lemma oddMotzkinStepSet_bounds {k : ℕ+} {s : ℤ × ℤ} (hs : s ∈ oddMotzkinStepSet k) :
    1 ≤ s.1 ∧ -(1 : ℤ) ≤ s.2 := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl <;> exact ⟨le_rfl, by omega⟩

/-- Finiteness of the set of nonnegative odd `k`-Motzkin paths of size `n`. -/
theorem finite_nonnegLatticePathSet_oddMotzkin (k : ℕ+) (n : ℕ) :
    (nonnegLatticePathSet (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0)).Finite :=
  finite_nonnegLatticePathSet_of_step_bounds 1 (fun _ hs ↦ oddMotzkinStepSet_bounds hs) _ _

/-- The finite set $\mathcal{M}_n^{(k)}$ of odd `k`-Motzkin paths of size `n`, i.e., nonnegative
lattice paths in `oddMotzkinStepSet k` from `(0, 0)` to `(((k + 1) / 2) * n, 0)`. -/
noncomputable def oddMotzkinPathFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset (finite_nonnegLatticePathSet_oddMotzkin k n)

/-- Explicit unfolding of `oddMotzkinPathFinset`. -/
theorem oddMotzkinPathFinset_def (k : ℕ+) (n : ℕ) :
    oddMotzkinPathFinset k n =
      nonnegLatticePathFinset (finite_nonnegLatticePathSet_oddMotzkin k n) := by rfl

/-- Membership characterization for `oddMotzkinPathFinset`. -/
@[simp, grind =]
theorem mem_oddMotzkinPathFinset_iff {k : ℕ+} {n : ℕ} {P : List (ℤ × ℤ)} :
    P ∈ oddMotzkinPathFinset k n ↔
      IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
        (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0) P :=
  mem_nonnegLatticePathFinset_iff _

/-- The only odd `k`-Motzkin path of size `0` is the empty path `[]`. -/
@[simp]
theorem oddMotzkinPathFinset_zero (k : ℕ+) : oddMotzkinPathFinset k 0 = {[]} := by
  ext P
  rw [Finset.mem_singleton, mem_oddMotzkinPathFinset_iff]
  constructor
  · intro hP
    cases P with
    | nil => rfl
    | cons s ss =>
      exfalso
      have hlen := length_le_weight_of_forall_pos 1 0
        (fun t ht ↦ by simpa using (oddMotzkinStepSet_bounds ht).1)
        hP.1 (start := (0, 0))
      rw [hP.pathEnd_eq] at hlen
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_zero, Nat.cast_zero,
        sub_zero, add_zero] at hlen
      omega
  · rintro rfl; simp

private lemma odd_relations {k : ℕ+} (hk : Odd (k : ℕ)) :
    2 * ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) = (k : ℤ) + 1 ∧
      2 * ((((k : ℕ) - 1) / 2 : ℕ) : ℤ) = (k : ℤ) - 1 ∧
      ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) - ((((k : ℕ) - 1) / 2 : ℕ) : ℤ) = 1 ∧
      ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) + ((((k : ℕ) - 1) / 2 : ℕ) : ℤ) = (k : ℤ) ∧
      ((((k : ℕ) - 1) / 2 : ℕ) : ℤ) = ((k : ℤ) - 1) / 2 ∧
      ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨r, hr⟩ := hk
  have h1 : ((k : ℕ) + 1) / 2 = r + 1 := by omega
  have h2 : ((k : ℕ) - 1) / 2 = r := by omega
  have hzk : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  rw [h1, h2, hzk]
  exact ⟨by push_cast; ring, by ring, by push_cast; ring, by push_cast; ring, by omega, by omega⟩

/-- When `Odd (k : ℕ)`, `allowedStepSet` for $\mathcal{U} = \{(1, k)\}$,
$\mathcal{V} = \{(1, (k - 1)/2)\}$, $\mathcal{W} = \{(1, -1)\}$ equals `oddMotzkinStepSet k`. -/
theorem allowedStepSet_oddMotzkin_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    allowedStepSet (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
      (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1) =
      oddMotzkinStepSet k := by
  ext ⟨a, b⟩
  simp only [mem_allowedStepSet_iff, mem_stepSetU_iff, mem_stepSetV_iff, mem_stepSetW_iff,
    mem_oddMotzkinStepSet_iff, PNat.val_ofNat, Nat.cast_one, exists_const, eq_comm,
    (odd_relations hk).2.2.2.2.1]

/-- When `Odd (k : ℕ)`, `oddMotzkinPathFinset k n` coincides with `allowedPathFinset` for
$\mathcal{U} = \{(1, k)\}$, $\mathcal{V} = \{(1, (k - 1)/2)\}$, $\mathcal{W} = \{(1, -1)\}$ at
length `((k + 1) / 2) * n`. -/
theorem oddMotzkinPathFinset_eq_allowedPathFinset {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    oddMotzkinPathFinset k n =
      allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1)
        (((k : ℕ) + 1) / 2 * n) := by
  ext P
  rw [mem_oddMotzkinPathFinset_iff, mem_allowedPathFinset_iff, allowedStepSet_oddMotzkin_eq hk]

/-- When `Odd (k : ℕ)`, `oddMotzkinPathFinset k n` is equivalent as a subtype to the
corresponding `allowedPathFinset`. -/
def oddMotzkinAllowedEquiv {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    {P // P ∈ oddMotzkinPathFinset k n} ≃
      {P // P ∈ allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1)
        (((k : ℕ) + 1) / 2 * n)} :=
  Equiv.subtypeEquivRight fun P ↦ by rw [oddMotzkinPathFinset_eq_allowedPathFinset hk n]

/-- Evaluation of `oddMotzkinAllowedEquiv` on a path. -/
@[simp]
theorem oddMotzkinAllowedEquiv_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P : {P // P ∈ oddMotzkinPathFinset k n}) :
    (oddMotzkinAllowedEquiv hk n P).1 = P.1 := by rfl

/-- Evaluation of `(oddMotzkinAllowedEquiv hk n).symm` on a path. -/
@[simp]
theorem oddMotzkinAllowedEquiv_symm_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P : {P // P ∈ allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
      (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1)
      (((k : ℕ) + 1) / 2 * n)}) :
    ((oddMotzkinAllowedEquiv hk n).symm P).1 = P.1 := by rfl

/-- Ascent-weighted path sum $m_n = \sum_{M \in \mathcal{M}_n^{(k)}} \prod_i f(\mathbf{u}(M)_i)$
for odd `k`-Motzkin paths, where ascents are maximal contiguous blocks of `(1, k)`-steps. -/
noncomputable def oddMotzkinWeightedSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  ∑ P ∈ oddMotzkinPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} P).map f).prod

/-- Explicit unfolding of `oddMotzkinWeightedSum`. -/
theorem oddMotzkinWeightedSum_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    oddMotzkinWeightedSum k f n =
      ∑ P ∈ oddMotzkinPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} P).map f).prod := by
  rfl

/-- At `n = 0`, `oddMotzkinWeightedSum` equals `1`. -/
@[simp, grind =]
theorem oddMotzkinWeightedSum_zero (k : ℕ+) (f : ℕ+ → ℂ) :
    oddMotzkinWeightedSum k f 0 = 1 := by
  simp [oddMotzkinWeightedSum_def]

/-- When the weight function is identically `1`, `oddMotzkinWeightedSum` equals the cardinality of
`oddMotzkinPathFinset k n`. -/
theorem oddMotzkinWeightedSum_const_one_eq_card (k : ℕ+) (n : ℕ) :
    oddMotzkinWeightedSum k (fun _ ↦ 1) n = ((oddMotzkinPathFinset k n).card : ℂ) := by
  rw [oddMotzkinWeightedSum_def]
  trans ∑ _P ∈ oddMotzkinPathFinset k n, (1 : ℂ)
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    exact List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  · simp

/-- When `Odd (k : ℕ)`, `oddMotzkinWeightedSum k f n` equals `weightedPathSum` at
`((k + 1) / 2) * n`. -/
theorem oddMotzkinWeightedSum_eq_weightedPathSum {k : ℕ+} (hk : Odd (k : ℕ)) (f : ℕ+ → ℂ)
    (n : ℕ) :
    oddMotzkinWeightedSum k f n =
      weightedPathSum (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 1) (fun _ ↦ ((k : ℕ) - 1) / 2) (fun _ : Fin 1 ↦ 1) f
        (((k : ℕ) + 1) / 2 * n) := by
  have hU : stepSetU (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ)) = {((1 : ℤ), (k : ℤ))} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [oddMotzkinWeightedSum_def, weightedPathSum_def, oddMotzkinPathFinset_eq_allowedPathFinset hk,
    hU]

/-- Formal generating function $M(x) = \sum_{n=0}^\infty m_n x^n$ of ascent-weighted odd
`k`-Motzkin paths. -/
noncomputable def oddMotzkinSeries (k : ℕ+) (f : ℕ+ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (oddMotzkinWeightedSum k f)

/-- Explicit unfolding of `oddMotzkinSeries`. -/
theorem oddMotzkinSeries_def (k : ℕ+) (f : ℕ+ → ℂ) :
    oddMotzkinSeries k f = PowerSeries.mk (oddMotzkinWeightedSum k f) := by rfl

/-- Coefficient extraction from `oddMotzkinSeries`. -/
@[simp, grind =]
theorem coeff_oddMotzkinSeries (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (oddMotzkinSeries k f) = oddMotzkinWeightedSum k f n := by
  simp [oddMotzkinSeries_def]

/-- The constant coefficient of `oddMotzkinSeries k f` is `1`. -/
@[simp, grind =]
theorem constantCoeff_oddMotzkinSeries (k : ℕ+) (f : ℕ+ → ℂ) :
    PowerSeries.constantCoeff (oddMotzkinSeries k f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oddMotzkinSeries,
    oddMotzkinWeightedSum_zero]

/-- Finiteness of the set of diagonal `{(0, 2), (1, 1), (2, 0)}`-paths from `(0, 0)` to
`(n, k * n)` staying on or above `y = k * x`. -/
theorem finite_oddMotzkinDiagSet (k : ℕ+) (n : ℕ) :
    (latticePathSet {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0).Finite :=
  finite_latticePathSet_of_finite_steps (by simp) (wx := 1) (wy := 1)
    (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> omega)
    (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0

/-- Finiteness of the set of level-bounded `{(1, 1), (1, 0), (1, -1)}`-paths from `(0, 0)` to
`(((k + 1) / 2) * n, ((k - 1) / 2) * n)` staying on or above `-(k - 1) * x + (k + 1) * y = 0`. -/
theorem finite_oddMotzkinLevelSet (k : ℕ+) (n : ℕ) :
    (latticePathSet {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), ((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0).Finite :=
  finite_latticePathSet_of_finite_steps (by simp) (wx := 1) (wy := 0)
    (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> omega)
    (0, 0) (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), ((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ))
    (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0

/-- First geometric bijection for odd `k`-Motzkin paths: when `Odd (k : ℕ)`, `oddMotzkinPathFinset`
is in bijection via reversal and shear with `{(0, 2), (1, 1), (2, 0)}`-paths from `(0, 0)` to
`(n, k * n)` staying on or above `y = k * x` (`-k * x + y ≥ 0`). -/
def oddMotzkinDiagEquiv {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    {P // IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0) P} ≃
    {P' // IsLinearBoundedLatticePath {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'} :=
  let f : ℤ × ℤ → ℤ × ℤ := fun s ↦
    if s.2 = (k : ℤ) then (2, 0) else if s.2 = -1 then (0, 2) else (1, 1)
  let g : ℤ × ℤ → ℤ × ℤ := fun t ↦
    if t = (2, 0) then (1, (k : ℤ))
    else if t = (0, 2) then (1, -1) else (1, ((k : ℤ) - 1) / 2)
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hr := odd_relations hk
  have hf_up : f (1, (k : ℤ)) = (2, 0) := by simp [f]
  have hf_mid : f (1, ((k : ℤ) - 1) / 2) = (1, 1) := by
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hf_dn : f (1, -1) = (0, 2) := by dsimp [f]
  have hg_20 : g (2, 0) = (1, (k : ℤ)) := by dsimp [g]
  have hg_02 : g (0, 2) = (1, -1) := by dsimp [g]
  have hg_11 : g (1, 1) = (1, ((k : ℤ) - 1) / 2) := by dsimp [g]
  latticePathReversalEquiv (S := oddMotzkinStepSet k)
    (S' := {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)})
    (target := (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0))
    (target' := ((n : ℤ), (k : ℤ) * (n : ℤ)))
    (a := 0) (b := 1) (a' := -(k : ℤ)) (b' := 1) (m := 2)
    (by decide) (by simp) (by ring) f g
    (fun s hs ↦ by
      rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl <;>
        simp [hf_up, hf_mid, hf_dn, hg_20, hg_11, hg_02])
    (fun t ht ↦ by
      rcases ht with rfl | rfl | rfl <;> simp [hf_up, hf_mid, hf_dn, hg_20, hg_11, hg_02])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear f
      (c₁ := ((((k : ℕ) + 1) / 2 : ℕ) : ℤ)) (c₂ := ((((k : ℕ) + 1) / 2 : ℕ) : ℤ))
      (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1) hr.2.2.2.2.2 hr.2.2.2.2.2
      (fun s hs ↦ by
        rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
        · rw [hf_up]; dsimp only; linarith [hr.1]
        · rw [hf_mid]; dsimp only; linarith [hr.2.2.2.2.1]
        · rw [hf_dn]; simp)
      (fun s hs ↦ by
        rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
        · rw [hf_up]; simp
        · rw [hf_mid]; dsimp only; linarith [hr.2.2.2.2.1]
        · rw [hf_dn]; dsimp only; linarith [hr.1])
      (by rw [Nat.cast_mul]; ring) (by rw [Nat.cast_mul]; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear g
      (c₁ := 2) (c₂ := 2) (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1)
      (by decide) (by decide)
      (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp [hg_02, hg_11, hg_20])
      (fun t ht ↦ by
        rcases ht with rfl | rfl | rfl
        · rw [hg_02]; simp
        · rw [hg_11]; dsimp only; omega
        · rw [hg_20]; dsimp only; ring)
      (by dsimp only; rw [Nat.cast_mul, ← mul_assoc, hr.1]; ring) (by ring) hP' hend)
    (fun s hs ↦ by
      rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
      · rw [hf_up]; dsimp only; ring
      · rw [hf_mid]; dsimp only; omega
      · rw [hf_dn]; dsimp only; ring)

/-- Evaluation of `oddMotzkinDiagEquiv` on a path. -/
theorem oddMotzkinDiagEquiv_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P : {P // IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0) P}) :
    (oddMotzkinDiagEquiv hk n P).1 =
      (P.1.map fun s ↦
        if s.2 = (k : ℤ) then (2, 0) else if s.2 = -1 then (0, 2) else (1, 1)).reverse := by rfl

/-- Evaluation of `(oddMotzkinDiagEquiv hk n).symm` on a path. -/
theorem oddMotzkinDiagEquiv_symm_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath {((0 : ℤ), 2), ((1 : ℤ), 1), ((2 : ℤ), 0)}
      (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'}) :
    ((oddMotzkinDiagEquiv hk n).symm P').1 =
      (P'.1.map fun t ↦
        if t = (2, 0) then (1, (k : ℤ))
        else if t = (0, 2) then (1, -1) else (1, ((k : ℤ) - 1) / 2)).reverse := by rfl

/-- Cardinality equality between `oddMotzkinPathFinset k n` and diagonal
`{(0, 2), (1, 1), (2, 0)}`-paths from `(0, 0)` to `(n, k * n)` staying on or above `y = k * x`. -/
theorem card_oddMotzkin_eq_diag {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    (oddMotzkinPathFinset k n).card =
      (latticePathFinset (finite_oddMotzkinDiagSet k n)).card :=
  card_latticePathFinset_eq_of_equiv (finite_nonnegLatticePathSet_oddMotzkin k n)
    (finite_oddMotzkinDiagSet k n) (oddMotzkinDiagEquiv hk n)

/-- Second geometric bijection for odd `k`-Motzkin paths: when `Odd (k : ℕ)`,
`oddMotzkinPathFinset` is in bijection via reversal and shear with
`{(1, 1), (1, 0), (1, -1)}`-paths from `(0, 0)` to `(((k + 1) / 2) * n, ((k - 1) / 2) * n)`
staying on or above `y = ((k - 1) / (k + 1)) * x` (`-(k - 1) * x + (k + 1) * y ≥ 0`). -/
def oddMotzkinLevelEquiv {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    {P // IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0) P} ≃
    {P' // IsLinearBoundedLatticePath {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), ((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'} :=
  let f : ℤ × ℤ → ℤ × ℤ := fun s ↦
    if s.2 = (k : ℤ) then (1, -1) else if s.2 = -1 then (1, 1) else (1, 0)
  let g : ℤ × ℤ → ℤ × ℤ := fun t ↦
    if t = (1, -1) then (1, (k : ℤ))
    else if t = (1, 1) then (1, -1) else (1, ((k : ℤ) - 1) / 2)
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hr := odd_relations hk
  have hf_up : f (1, (k : ℤ)) = (1, -1) := by simp [f]
  have hf_mid : f (1, ((k : ℤ) - 1) / 2) = (1, 0) := by
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hf_dn : f (1, -1) = (1, 1) := by dsimp [f]
  have hg_dn : g (1, -1) = (1, (k : ℤ)) := by dsimp [g]
  have hg_up : g (1, 1) = (1, -1) := by dsimp [g]
  have hg_mid : g (1, 0) = (1, ((k : ℤ) - 1) / 2) := by dsimp [g]
  have ht' : -((k : ℤ) - 1) * (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ)) +
      ((k : ℤ) + 1) * (((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_mul, ← hr.1, ← hr.2.1]; ring
  latticePathReversalEquiv (S := oddMotzkinStepSet k)
    (S' := {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)})
    (target := (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0))
    (target' := (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), ((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ)))
    (a := 0) (b := 1) (a' := -((k : ℤ) - 1)) (b' := (k : ℤ) + 1) (m := 2)
    (by decide) (by simp) ht' f g
    (fun s hs ↦ by
      rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl <;>
        simp [hf_up, hf_mid, hf_dn, hg_dn, hg_mid, hg_up])
    (fun t ht ↦ by
      rcases ht with rfl | rfl | rfl <;> simp [hf_up, hf_mid, hf_dn, hg_dn, hg_mid, hg_up])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear f
      (c₁ := 1) (c₂ := ((((k : ℕ) + 1) / 2 : ℕ) : ℤ))
      (α₁ := 1) (β₁ := 0) (α₂ := ((((k : ℕ) - 1) / 2 : ℕ) : ℤ)) (β₂ := -1)
      one_ne_zero hr.2.2.2.2.2
      (fun s hs ↦ by rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl <;>
        simp [hf_up, hf_mid, hf_dn])
      (fun s hs ↦ by
        rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
        · rw [hf_up]; dsimp only; linarith [hr.2.2.2.1]
        · rw [hf_mid]; dsimp only; linarith [hr.2.2.2.2.1]
        · rw [hf_dn]; dsimp only; linarith [hr.2.2.1])
      (by simp) (by dsimp only; rw [Nat.cast_mul, Nat.cast_mul]; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear g
      (c₁ := 1) (c₂ := 1) (α₁ := 1) (β₁ := 0)
      (α₂ := ((((k : ℕ) - 1) / 2 : ℕ) : ℤ)) (β₂ := -((((k : ℕ) + 1) / 2 : ℕ) : ℤ))
      one_ne_zero one_ne_zero
      (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp [hg_up, hg_mid, hg_dn])
      (fun t ht ↦ by
        rcases ht with rfl | rfl | rfl
        · rw [hg_up]; dsimp only; linarith [hr.2.2.1]
        · rw [hg_mid]; dsimp only; linarith [hr.2.2.2.2.1]
        · rw [hg_dn]; dsimp only; linarith [hr.2.2.2.1])
      (by simp) (by dsimp only; rw [Nat.cast_mul, Nat.cast_mul]; ring) hP' hend)
    (fun s hs ↦ by
      rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
      · rw [hf_up]; dsimp only; omega
      · rw [hf_mid]; dsimp only; omega
      · rw [hf_dn]; dsimp only; omega)

/-- Evaluation of `oddMotzkinLevelEquiv` on a path. -/
theorem oddMotzkinLevelEquiv_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P : {P // IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), 0) P}) :
    (oddMotzkinLevelEquiv hk n P).1 =
      (P.1.map fun s ↦
        if s.2 = (k : ℤ) then (1, -1) else if s.2 = -1 then (1, 1) else (1, 0)).reverse := by rfl

/-- Evaluation of `(oddMotzkinLevelEquiv hk n).symm` on a path. -/
theorem oddMotzkinLevelEquiv_symm_apply {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath {((1 : ℤ), 1), ((1 : ℤ), 0), ((1 : ℤ), -1)}
      (0, 0) (((((k : ℕ) + 1) / 2 * n : ℕ) : ℤ), ((((k : ℕ) - 1) / 2 * n : ℕ) : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'}) :
    ((oddMotzkinLevelEquiv hk n).symm P').1 =
      (P'.1.map fun t ↦
        if t = (1, -1) then (1, (k : ℤ))
        else if t = (1, 1) then (1, -1) else (1, ((k : ℤ) - 1) / 2)).reverse := by rfl

/-- Cardinality equality between `oddMotzkinPathFinset k n` and `{(1, 1), (1, 0), (1, -1)}`-paths
from `(0, 0)` to `(((k + 1) / 2) * n, ((k - 1) / 2) * n)` staying on or above
`-(k - 1) * x + (k + 1) * y = 0`. -/
theorem card_oddMotzkin_eq_level {k : ℕ+} (hk : Odd (k : ℕ)) (n : ℕ) :
    (oddMotzkinPathFinset k n).card =
      (latticePathFinset (finite_oddMotzkinLevelSet k n)).card :=
  card_latticePathFinset_eq_of_equiv (finite_nonnegLatticePathSet_oddMotzkin k n)
    (finite_oddMotzkinLevelSet k n) (oddMotzkinLevelEquiv hk n)

end OddMotzkinSetup

/-! ### Axis-return divisibility -/

section ReturnDivisibility

private lemma oddMotzkinStepSet_dvd_fst_add_snd {k : ℕ+} (hk : Odd (k : ℕ)) {s : ℤ × ℤ}
    (hs : s ∈ oddMotzkinStepSet k) :
    ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) ∣ (s.1 + s.2) := by
  obtain ⟨r, hr⟩ := hk
  have h1 : ((k : ℕ) + 1) / 2 = r + 1 := by omega
  have hzk : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  rw [h1]
  rcases mem_oddMotzkinStepSet_iff.mp hs with rfl | rfl | rfl
  · exact ⟨2, by rw [hzk]; push_cast; ring⟩
  · exact ⟨1, by rw [hzk]; push_cast; omega⟩
  · exact ⟨0, by simp⟩

private lemma oddMotzkin_pathEnd_dvd_fst_add_snd {k : ℕ+} (hk : Odd (k : ℕ)) {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s ∈ oddMotzkinStepSet k) :
    ((((k : ℕ) + 1) / 2 : ℕ) : ℤ) ∣ ((pathEnd (0, 0) P).1 + (pathEnd (0, 0) P).2) := by
  rw [pathEnd_eq_sum, zero_add, zero_add]
  induction P with
  | nil => simp
  | cons s ss ih =>
    have hs := oddMotzkinStepSet_dvd_fst_add_snd hk (hP s (by simp))
    have hih := ih fun t ht ↦ hP t (by simp [ht])
    simp only [List.map_cons, List.sum_cons]
    have heq : s.1 + (ss.map Prod.fst).sum + (s.2 + (ss.map Prod.snd).sum) =
        (s.1 + s.2) + ((ss.map Prod.fst).sum + (ss.map Prod.snd).sum) := by ring
    rw [heq]
    exact dvd_add hs hih

private lemma replicate_down_pathEnd (t : ℕ) :
    pathEnd (0, 0) (List.replicate t ((1 : ℤ), -1)) = ((t : ℤ), -(t : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, pathEnd_cons, zero_add, zero_add, pathEnd_eq_add_pathEnd_zero, ih]
    simp only [Prod.mk.injEq, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

private lemma prefix_replicate_eq {α : Type*} {a : α} {t : ℕ} {Q : List α}
    (hQ : Q <+: List.replicate t a) :
    ∃ s ≤ t, Q = List.replicate s a := by
  have hlen : Q.length ≤ t := by
    simpa [List.length_replicate] using List.IsPrefix.length_le hQ
  refine ⟨Q.length, hlen, ?_⟩
  obtain ⟨T, hT⟩ := hQ
  have htake := congrArg (List.take Q.length) hT
  rw [List.take_left, List.take_replicate, Nat.min_eq_left hlen] at htake
  exact htake

private lemma oddMotzkin_unit_block_path {k : ℕ+} (hk : Odd (k : ℕ)) :
    let r : ℕ := ((k : ℕ) - 1) / 2
    IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
      (((((k : ℕ) + 1) / 2 : ℕ) : ℤ), 0)
      (((1 : ℤ), ((k : ℤ) - 1) / 2) :: List.replicate r (1, -1)) := by
  intro r
  have hr_eq : (r : ℤ) = ((k : ℤ) - 1) / 2 := (odd_relations hk).2.2.2.2.1
  have hm : ((k : ℕ) + 1) / 2 = r + 1 := by obtain ⟨m, hm⟩ := hk; omega
  rw [isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs'
    · exact mem_oddMotzkinStepSet_iff.mpr (Or.inr (Or.inl rfl))
    · rw [(List.mem_replicate.mp hs').2]
      exact mem_oddMotzkinStepSet_iff.mpr (Or.inr (Or.inr rfl))
  · rw [pathEnd_cons, zero_add, zero_add, pathEnd_eq_add_pathEnd_zero, replicate_down_pathEnd, hm]
    ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
  · cases Q with
    | nil => simp
    | cons a Q' =>
      rw [List.cons_prefix_cons] at hQ
      obtain ⟨rfl, hQ'⟩ := hQ
      obtain ⟨s, hs_le, rfl⟩ := prefix_replicate_eq hQ'
      rw [pathEnd_cons, zero_add, zero_add, pathEnd_eq_add_pathEnd_zero, replicate_down_pathEnd]
      dsimp only
      omega

/-- Axis-return divisibility for odd `k`-Motzkin paths: when `Odd (k : ℕ)`, a nonnegative
path in `oddMotzkinStepSet k` from `(0, 0)` to `(x, 0)` exists if and only if
`(k + 1) / 2` divides `x`. -/
theorem oddMotzkin_return_dvd_iff {k : ℕ+} (hk : Odd (k : ℕ)) (x : ℕ) :
    ((k : ℕ) + 1) / 2 ∣ x ↔
      Nonempty {P // IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0) ((x : ℤ), 0) P} := by
  constructor
  · rintro ⟨n, rfl⟩
    suffices h : ∀ m : ℕ, ∃ P,
        IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
          (((((k : ℕ) + 1) / 2 * m : ℕ) : ℤ), 0) P by
      obtain ⟨P, hP⟩ := h n
      exact ⟨⟨P, hP⟩⟩
    intro m
    induction m with
    | zero => exact ⟨[], by simp⟩
    | succ m ih =>
      obtain ⟨P, hP⟩ := ih
      let B := ((1 : ℤ), ((k : ℤ) - 1) / 2) :: List.replicate (((k : ℕ) - 1) / 2) (1, -1)
      have hB : IsNonnegLatticePath (oddMotzkinStepSet k) (0, 0)
          (((((k : ℕ) + 1) / 2 : ℕ) : ℤ), 0) B := oddMotzkin_unit_block_path hk
      have hB_shift := (isNonnegLatticePath_translate_fst
        (S := oddMotzkinStepSet k) (0, 0) (((((k : ℕ) + 1) / 2 : ℕ) : ℤ), 0)
        (((((k : ℕ) + 1) / 2 * m : ℕ) : ℤ)) B).mpr hB
      simp only [zero_add] at hB_shift
      have hsum : (((((k : ℕ) + 1) / 2 : ℕ) : ℤ) +
          ((((k : ℕ) + 1) / 2 * m : ℕ) : ℤ)) =
          (((((k : ℕ) + 1) / 2 * (m + 1) : ℕ) : ℤ)) := by push_cast; ring
      rw [hsum] at hB_shift
      exact ⟨P ++ B, hP.append hB_shift⟩
  · rintro ⟨⟨P, hP⟩⟩
    have hdvd := oddMotzkin_pathEnd_dvd_fst_add_snd hk hP.1
    rw [hP.pathEnd_eq, add_zero] at hdvd
    exact Int.natCast_dvd_natCast.mp hdvd

end ReturnDivisibility

end Papers.arxiv_2501_01152
