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

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Schröder Paths, Generating Series, and Geometric Bijections

This module formalizes the $k$-Schröder path setup, generating series, axis-return divisibility,
and geometric reversal-and-shear bijections from Section 4 of Jun Yan's
*Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`) under standard Lean
axioms:

- **$k$-Schröder paths and generating series**: `schroderStepSet`, `schroderPathFinset`,
  `schroderPathEquivAllowed`, `schroderWeightedSum`, and `schroderSeries` define
  $\mathcal{S}_n^{(k)}$ with step set $\{(1, k), (2, k - 1), (1, -1)\}$, its ascent-weighted sums
  $s_n$, and $S(x) = \sum_{n \ge 0} s_n x^n$, bridged to `allowedPathFinset` and `weightedPathSum`
  at size $(k + 1) n$.
- **Geometric reversal-and-shear bijections**: `schroderEastNorthDiagEquiv`,
  `schroderStandardDiagEquiv`, and `schroderLevelEquiv` identify $\mathcal{S}_n^{(k)}$ with
  East--North--diagonal paths above $y = k x$ (specializing at $k = 1$ to classical Schröder paths
  above $y = x$) and with level-step paths $\{(1, 1), (2, 0), (1, -1)\}$ above
  $y = \frac{k - 1}{k + 1} x$.

## Main declarations

- `Papers.arxiv_2501_01152.schroderStepSet`, `Papers.arxiv_2501_01152.schroderPathFinset`,
  `Papers.arxiv_2501_01152.schroderPathEquivAllowed`,
  `Papers.arxiv_2501_01152.schroderWeightedSum`, `Papers.arxiv_2501_01152.schroderSeries`:
  $k$-Schröder step set, path finset $\mathcal{S}_n^{(k)}$, weighted sums, and generating series.
- `Papers.arxiv_2501_01152.schroderEastNorthDiagEquiv`,
  `Papers.arxiv_2501_01152.card_schroder_eq_eastNorthDiag`,
  `Papers.arxiv_2501_01152.schroderStandardDiagEquiv`,
  `Papers.arxiv_2501_01152.card_schroder_one_eq_standardDiag`,
  `Papers.arxiv_2501_01152.schroderLevelEquiv`,
  `Papers.arxiv_2501_01152.card_schroder_eq_level`: geometric reversal-and-shear bijections and
  cardinality equalities.
- `Papers.arxiv_2501_01152.schroderStepSet_bounds`,
  `Papers.arxiv_2501_01152.dvd_pathEnd_fst_of_schroder`: step-bound and $(k + 1)$-return
  divisibility invariants.

## Source correspondence

- `main.tex`, Section 4, `\label{sec:schroeder}` (lines 337–345):
  `schroderStepSet`, `schroderPathFinset`, `schroderPathEquivAllowed`, `schroderWeightedSum`,
  `schroderSeries`, `schroderEastNorthDiagEquiv`, `schroderStandardDiagEquiv`, `schroderLevelEquiv`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Generalized $k$-Schröder step sets, paths, and generating functions -/

section Setup

private abbrev schroderRU : Fin 1 → ℕ+ := fun _ ↦ 1
private abbrev schroderSU (k : ℕ+) : Fin 1 → ℕ := fun _ ↦ (k : ℕ)
private abbrev schroderRV : Fin 1 → ℕ+ := fun _ ↦ 2
private abbrev schroderSV (k : ℕ+) : Fin 1 → ℕ := fun _ ↦ (k : ℕ) - 1
private abbrev schroderRW : Fin 1 → ℕ+ := fun _ ↦ 1

/-- The $k$-Schröder allowed step set $\{(1, k), (2, k - 1), (1, -1)\} \subseteq \mathbb{Z}^2$. -/
def schroderStepSet (k : ℕ+) : Set (ℤ × ℤ) :=
  {((1 : ℤ), (k : ℤ)), ((2 : ℤ), (k : ℤ) - 1), ((1 : ℤ), -1)}

/-- Explicit unfolding of `schroderStepSet`. -/
theorem schroderStepSet_def (k : ℕ+) :
    schroderStepSet k = {((1 : ℤ), (k : ℤ)), ((2 : ℤ), (k : ℤ) - 1), ((1 : ℤ), -1)} := by
  rfl

@[simp, grind =]
theorem mem_schroderStepSet_iff {k : ℕ+} {s : ℤ × ℤ} :
    s ∈ schroderStepSet k ↔
      s = ((1 : ℤ), (k : ℤ)) ∨ s = ((2 : ℤ), (k : ℤ) - 1) ∨ s = ((1 : ℤ), -1) := by
  rw [schroderStepSet_def]
  rfl

/-- Identification of `schroderStepSet k` with the canonical `allowedStepSet` parametrization. -/
theorem schroderStepSet_eq_allowedStepSet (k : ℕ+) :
    schroderStepSet k =
      allowedStepSet (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 2) (fun _ ↦ (k : ℕ) - 1) (fun _ : Fin 1 ↦ 1) := by
  ext ⟨x, y⟩
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  simp only [mem_schroderStepSet_iff, mem_allowedStepSet_iff, mem_stepSetU_iff,
    mem_stepSetV_iff, mem_stepSetW_iff, PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat,
    Prod.mk.injEq, exists_const]
  constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩) <;>
    first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Every step in `schroderStepSet k` moves right by at least `1` and drops vertically by at most
`1`. -/
theorem schroderStepSet_bounds (k : ℕ+) {s : ℤ × ℤ} (hs : s ∈ schroderStepSet k) :
    1 ≤ s.1 ∧ -(1 : ℤ) ≤ s.2 := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- Any path using steps in `schroderStepSet k` has `(k + 1) ∣ x + y` and `0 ≤ x` at its
endpoint `(x, y)`. -/
theorem dvd_pathEnd_fst_of_schroder (k : ℕ+) {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s ∈ schroderStepSet k) :
    ((k : ℤ) + 1) ∣ ((pathEnd (0, 0) P).1 + (pathEnd (0, 0) P).2) ∧
      0 ≤ (pathEnd (0, 0) P).1 := by
  induction P with
  | nil => simp
  | cons s ss ih =>
    have hs := hP s (by simp)
    have hss := ih fun t ht ↦ hP t (by simp [ht])
    rw [pathEnd_eq_sum] at hss ⊢
    simp only [List.map_cons, List.sum_cons, zero_add] at hss ⊢
    have hdiv : ((k : ℤ) + 1) ∣ (s.1 + s.2) := by
      rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl
      · exact ⟨1, by ring⟩
      · exact ⟨1, by ring⟩
      · exact ⟨0, by ring⟩
    have h1 := (schroderStepSet_bounds k hs).1
    refine ⟨?_, by omega⟩
    rw [show s.1 + (ss.map Prod.fst).sum + (s.2 + (ss.map Prod.snd).sum) =
      (s.1 + s.2) + ((ss.map Prod.fst).sum + (ss.map Prod.snd).sum) by ring]
    exact dvd_add hdiv hss.1

/-- Finiteness of the set of nonnegative $k$-Schröder paths of size `n`. -/
theorem finite_nonnegLatticePathSet_schroder (k : ℕ+) (n : ℕ) :
    (nonnegLatticePathSet (schroderStepSet k) (0, 0)
      (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0)).Finite :=
  finite_nonnegLatticePathSet_of_step_bounds 1 (fun _ hs ↦ schroderStepSet_bounds k hs)
    (0, 0) (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0)

/-- The finite set $\mathcal{S}_n^{(k)}$ of nonnegative $k$-Schröder paths from $(0, 0)$ to
$((k + 1)n, 0)$ using steps in `schroderStepSet k`. -/
noncomputable def schroderPathFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset (finite_nonnegLatticePathSet_schroder k n)

/-- Explicit unfolding of `schroderPathFinset`. -/
theorem schroderPathFinset_def (k : ℕ+) (n : ℕ) :
    schroderPathFinset k n =
      nonnegLatticePathFinset (finite_nonnegLatticePathSet_schroder k n) := by
  rfl

@[simp, grind =]
theorem mem_schroderPathFinset_iff {k : ℕ+} {n : ℕ} {P : List (ℤ × ℤ)} :
    P ∈ schroderPathFinset k n ↔
      IsNonnegLatticePath (schroderStepSet k) (0, 0) (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0) P := by
  simp [schroderPathFinset_def]

/-- Equality between `schroderPathFinset k n` and `allowedPathFinset` at `(k + 1) * n`. -/
theorem schroderPathFinset_eq_allowedPathFinset (k : ℕ+) (n : ℕ) :
    schroderPathFinset k n =
      allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 2) (fun _ ↦ (k : ℕ) - 1) (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n) := by
  ext P
  rw [mem_schroderPathFinset_iff, mem_allowedPathFinset_iff, schroderStepSet_eq_allowedStepSet]

/-- Explicit equivalence between `{P // P ∈ schroderPathFinset k n}` and
`{P // P ∈ allowedPathFinset ... ((k + 1) * n)}`. -/
def schroderPathEquivAllowed (k : ℕ+) (n : ℕ) :
    {P // P ∈ schroderPathFinset k n} ≃
      {P // P ∈ allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 2) (fun _ ↦ (k : ℕ) - 1) (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n)} :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [schroderPathFinset_eq_allowedPathFinset]

@[simp, grind =]
theorem schroderPathEquivAllowed_apply (k : ℕ+) (n : ℕ)
    (P : {P // P ∈ schroderPathFinset k n}) :
    (schroderPathEquivAllowed k n P).1 = P.1 := by
  rfl

@[simp, grind =]
theorem schroderPathEquivAllowed_symm_apply (k : ℕ+) (n : ℕ)
    (P : {P // P ∈ allowedPathFinset (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
      (fun _ : Fin 1 ↦ 2) (fun _ ↦ (k : ℕ) - 1) (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n)}) :
    ((schroderPathEquivAllowed k n).symm P).1 = P.1 := by
  rfl

@[simp, grind =]
theorem schroderPathFinset_zero (k : ℕ+) : schroderPathFinset k 0 = {[]} := by
  rw [schroderPathFinset_eq_allowedPathFinset, mul_zero, allowedPathFinset_zero]

/-- The ascent-weighted sum $s_n = \sum_{S \in \mathcal{S}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(S)|}
f(\mathbf{u}(S)_i)$ over $k$-Schröder paths of size `n`. -/
noncomputable def schroderWeightedSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  ∑ P ∈ schroderPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} P).map f).prod

/-- Explicit unfolding of `schroderWeightedSum`. -/
theorem schroderWeightedSum_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    schroderWeightedSum k f n =
      ∑ P ∈ schroderPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} P).map f).prod := by
  rfl

@[simp, grind =]
theorem schroderWeightedSum_zero (k : ℕ+) (f : ℕ+ → ℂ) :
    schroderWeightedSum k f 0 = 1 := by
  simp [schroderWeightedSum_def]

private lemma schroder_stepSetU_eq_local (k : ℕ+) :
    stepSetU schroderRU (schroderSU k) = {((1 : ℤ), (k : ℤ))} := by
  ext s
  simp [mem_stepSetU_iff, eq_comm]

/-- Identification of `schroderWeightedSum k f n` with `weightedPathSum` at `(k + 1) * n`. -/
theorem schroderWeightedSum_eq_weightedPathSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    schroderWeightedSum k f n =
      weightedPathSum (fun _ : Fin 1 ↦ 1) (fun _ ↦ (k : ℕ))
        (fun _ : Fin 1 ↦ 2) (fun _ ↦ (k : ℕ) - 1) (fun _ : Fin 1 ↦ 1) f (((k : ℕ) + 1) * n) := by
  rw [schroderWeightedSum_def, weightedPathSum_def, schroderPathFinset_eq_allowedPathFinset,
    schroder_stepSetU_eq_local k]

/-- When `f ≡ 1`, `schroderWeightedSum` equals the cardinality of `schroderPathFinset k n`. -/
theorem schroderWeightedSum_const_one_eq_card (k : ℕ+) (n : ℕ) :
    schroderWeightedSum k (fun _ ↦ (1 : ℂ)) n = ((schroderPathFinset k n).card : ℂ) := by
  rw [schroderWeightedSum_eq_weightedPathSum, weightedPathSum_const_one_eq_card,
    schroderPathFinset_eq_allowedPathFinset]

/-- The formal generating function $S(x) = \sum_{n=0}^\infty s_n x^n$ of ascent-weighted
$k$-Schröder paths. -/
noncomputable def schroderSeries (k : ℕ+) (f : ℕ+ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (schroderWeightedSum k f)

/-- Explicit unfolding of `schroderSeries`. -/
theorem schroderSeries_def (k : ℕ+) (f : ℕ+ → ℂ) :
    schroderSeries k f = PowerSeries.mk (schroderWeightedSum k f) := by
  rfl

@[simp, grind =]
theorem coeff_schroderSeries (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (schroderSeries k f) = schroderWeightedSum k f n := by
  simp [schroderSeries_def]

@[simp, grind =]
theorem constantCoeff_schroderSeries (k : ℕ+) (f : ℕ+ → ℂ) :
    PowerSeries.constantCoeff (schroderSeries k f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_schroderSeries,
    schroderWeightedSum_zero]

end Setup

/-! ### Geometric bijections for $k$-Schröder paths -/

section Bijections

private lemma card_schroder_eq_of_equiv {k : ℕ+} {n : ℕ} {S' : Set (ℤ × ℤ)}
    {target' : ℤ × ℤ} {a' b' : ℤ}
    (e : {P // P ∈ schroderPathFinset k n} ≃
      {P' // IsLinearBoundedLatticePath S' (0, 0) target' a' b' 0 P'})
    (hfin : (latticePathSet S' (0, 0) target' a' b' 0).Finite) :
    (schroderPathFinset k n).card = (latticePathFinset hfin).card := by
  classical
  have e' : {P // P ∈ schroderPathFinset k n} ≃ {P' // P' ∈ latticePathFinset hfin} :=
    e.trans (Equiv.subtypeEquivRight fun _ ↦ (mem_latticePathFinset_iff hfin).symm)
  simpa only [Fintype.card_coe] using Fintype.card_congr e'

private def eastNorthMap (k : ℕ+) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s = (1, (k : ℤ)) then (1, 0) else if s = (2, (k : ℤ) - 1) then (1, 1) else (0, 1)

private def eastNorthInv (k : ℕ+) (t : ℤ × ℤ) : ℤ × ℤ := (t.1 + t.2, (k : ℤ) * t.1 - t.2)

private lemma eastNorthMap_up (k : ℕ+) : eastNorthMap k (1, (k : ℤ)) = (1, 0) := ite_eq_left rfl

private lemma eastNorthMap_diag (k : ℕ+) : eastNorthMap k (2, (k : ℤ) - 1) = (1, 1) := by
  simp [eastNorthMap]

private lemma eastNorthMap_down (k : ℕ+) : eastNorthMap k (1, -1) = (0, 1) := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rw [eastNorthMap, ite_eq_right (fun h ↦ by have := congrArg Prod.snd h; omega),
    ite_eq_right (fun h ↦ by have := congrArg Prod.fst h; omega)]

/-- Reversal-and-shear bijection between $k$-Schröder paths of size `n` and lattice paths from
`(0, 0)` to `(n, k * n)` with steps `{(0, 1), (1, 1), (1, 0)}` never below `y = k * x`
(`-k * x + y ≥ 0`). -/
def schroderEastNorthDiagEquiv (k : ℕ+) (n : ℕ) :
    {P // P ∈ schroderPathFinset k n} ≃
      {P' // IsLinearBoundedLatticePath
        ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
        (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'} :=
  (Equiv.subtypeEquivRight fun _ ↦ by
      rw [mem_schroderPathFinset_iff, IsNonnegLatticePath_def]).trans
    (latticePathReversalEquiv (hm := zero_lt_one) (ht := by simp) (ht' := by ring)
      (eastNorthMap k) (eastNorthInv k)
      (fun _ hs ↦ by
        rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
          simp [eastNorthMap_up, eastNorthMap_diag, eastNorthMap_down, eastNorthInv])
      (fun (t : ℤ × ℤ) ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · simp [eastNorthInv, eastNorthMap_down]
        · simp [eastNorthInv, show (1 : ℤ) + 1 = 2 by rfl, eastNorthMap_diag]
        · simp [eastNorthInv, eastNorthMap_up])
      (fun _ hP hend ↦ pathEnd_map_eq_of_linear (eastNorthMap k)
        (c₁ := (k : ℤ) + 1) (c₂ := (k : ℤ) + 1) (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1)
        (by positivity) (by positivity)
        (fun s hs ↦ by
          rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
            simp [eastNorthMap_up, eastNorthMap_diag, eastNorthMap_down] <;> ring)
        (fun s hs ↦ by
          rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
            simp [eastNorthMap_up, eastNorthMap_diag, eastNorthMap_down]; ring)
        (by push_cast; ring) (by push_cast; ring) hP hend)
      (fun _ hP' hend ↦ pathEnd_map_eq_of_linear (eastNorthInv k) (c₁ := 1) (c₂ := 1)
        (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1) one_ne_zero one_ne_zero
        (fun _ _ ↦ by simp [eastNorthInv]) (fun _ _ ↦ by simp [eastNorthInv]; ring)
        (by push_cast; ring) (by push_cast; ring) hP' hend)
      (fun _ hs ↦ by
        rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
          simp [eastNorthMap_up, eastNorthMap_diag, eastNorthMap_down]; ring))

@[simp, grind =]
theorem schroderEastNorthDiagEquiv_apply (k : ℕ+) (n : ℕ)
    (P : {P // P ∈ schroderPathFinset k n}) :
    (schroderEastNorthDiagEquiv k n P).1 = (P.1.map fun s ↦ if s = (1, (k : ℤ)) then (1, 0)
      else if s = (2, (k : ℤ) - 1) then (1, 1) else (0, 1)).reverse := by
  rfl

@[simp, grind =]
theorem schroderEastNorthDiagEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath
      ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
      (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0 P'}) :
    ((schroderEastNorthDiagEquiv k n).symm P').1 =
      (P'.1.map fun t ↦ (t.1 + t.2, (k : ℤ) * t.1 - t.2)).reverse := by
  rfl

/-- Finiteness of East--North--diagonal paths from `(0, 0)` to `(n, k * n)` never below
`y = k * x`. -/
theorem finite_eastNorthDiagLatticePathSet (k : ℕ+) (n : ℕ) :
    (latticePathSet ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
      (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ)) (-(k : ℤ)) 1 0).Finite :=
  finite_latticePathSet_of_finite_steps
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
    (wx := 1) (wy := 1) (by rintro s (rfl | rfl | rfl) <;> decide) _ _ _ _ _

/-- Cardinality equality between `schroderPathFinset k n` and East--North--diagonal lattice paths
never below `y = k * x`. -/
theorem card_schroder_eq_eastNorthDiag (k : ℕ+) (n : ℕ) :
    (schroderPathFinset k n).card =
      (latticePathFinset (finite_eastNorthDiagLatticePathSet k n)).card :=
  card_schroder_eq_of_equiv (schroderEastNorthDiagEquiv k n)
    (finite_eastNorthDiagLatticePathSet k n)

/-- Bijection between classical Schröder paths of size `n` (`k = 1`) and lattice paths from
`(0, 0)` to `(n, n)` with steps `{(0, 1), (1, 1), (1, 0)}` never below `y = x`. -/
def schroderStandardDiagEquiv (n : ℕ) :
    {P // P ∈ schroderPathFinset 1 n} ≃
      {P' // IsLinearBoundedLatticePath
        ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
        (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0 P'} :=
  (schroderEastNorthDiagEquiv 1 n).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)

@[simp, grind =]
theorem schroderStandardDiagEquiv_apply (n : ℕ) (P : {P // P ∈ schroderPathFinset 1 n}) :
    (schroderStandardDiagEquiv n P).1 = (P.1.map fun s ↦
      if s = (1, 1) then (1, 0) else if s = (2, 0) then (1, 1) else (0, 1)).reverse := by
  rfl

@[simp, grind =]
theorem schroderStandardDiagEquiv_symm_apply (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath
      ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
      (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0 P'}) :
    ((schroderStandardDiagEquiv n).symm P').1 =
      (P'.1.map fun t ↦ (t.1 + t.2, t.1 - t.2)).reverse := by
  dsimp only [schroderStandardDiagEquiv]
  rw [Equiv.symm_trans_apply, schroderEastNorthDiagEquiv_symm_apply]
  simp only [PNat.one_coe, Nat.cast_one, one_mul]
  rfl

/-- Finiteness of classical diagonal Schröder paths from `(0, 0)` to `(n, n)` never below
`y = x`. -/
theorem finite_standardDiagLatticePathSet (n : ℕ) :
    (latticePathSet ({((0 : ℤ), (1 : ℤ)), (1, 1), (1, 0)} : Set (ℤ × ℤ))
      (0, 0) ((n : ℤ), (n : ℤ)) (-1) 1 0).Finite := by
  simpa using finite_eastNorthDiagLatticePathSet 1 n

/-- Cardinality equality between classical Schröder paths `schroderPathFinset 1 n` and diagonal
paths from `(0, 0)` to `(n, n)` never below `y = x`. -/
theorem card_schroder_one_eq_standardDiag (n : ℕ) :
    (schroderPathFinset 1 n).card =
      (latticePathFinset (finite_standardDiagLatticePathSet n)).card :=
  card_schroder_eq_of_equiv (schroderStandardDiagEquiv n) (finite_standardDiagLatticePathSet n)

private def levelMap (k : ℕ+) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s = (1, (k : ℤ)) then (1, -1) else if s = (2, (k : ℤ) - 1) then (2, 0) else (1, 1)

private def levelInv (k : ℕ+) (t : ℤ × ℤ) : ℤ × ℤ :=
  if t = (1, -1) then (1, (k : ℤ)) else if t = (2, 0) then (2, (k : ℤ) - 1) else (1, -1)

private lemma levelMap_up (k : ℕ+) : levelMap k (1, (k : ℤ)) = (1, -1) := ite_eq_left rfl

private lemma levelMap_diag (k : ℕ+) : levelMap k (2, (k : ℤ) - 1) = (2, 0) := by
  simp [levelMap]

private lemma levelMap_down (k : ℕ+) : levelMap k (1, -1) = (1, 1) := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  rw [levelMap, ite_eq_right (fun h ↦ by have := congrArg Prod.snd h; omega),
    ite_eq_right (fun h ↦ by have := congrArg Prod.fst h; omega)]

/-- Reversal-and-shear bijection between $k$-Schröder paths of size `n` and lattice paths from
`(0, 0)` to `((k + 1) * n, (k - 1) * n)` with steps `{(1, 1), (2, 0), (1, -1)}` never below the
line `y = ((k - 1) / (k + 1)) * x` (`-(k - 1) * x + (k + 1) * y ≥ 0`). -/
def schroderLevelEquiv (k : ℕ+) (n : ℕ) :
    {P // P ∈ schroderPathFinset k n} ≃
      {P' // IsLinearBoundedLatticePath
        ({((1 : ℤ), (1 : ℤ)), (2, 0), (1, -1)} : Set (ℤ × ℤ))
        (0, 0) (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ))
        (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'} :=
  (Equiv.subtypeEquivRight fun _ ↦ by
      rw [mem_schroderPathFinset_iff, IsNonnegLatticePath_def]).trans
    (latticePathReversalEquiv (m := 2) (hm := by decide) (ht := by simp) (ht' := by ring)
      (levelMap k) (levelInv k)
      (fun (s : ℤ × ℤ) hs ↦ by
        rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
          simp [levelMap_up, levelMap_diag, levelMap_down, levelInv])
      (fun (t : ℤ × ℤ) ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl <;>
          simp [levelInv, levelMap_down, levelMap_diag, levelMap_up])
      (fun _ hP hend ↦ pathEnd_map_eq_of_linear (levelMap k) (c₁ := 1) (c₂ := (k : ℤ) + 1)
        (α₁ := 1) (β₁ := 0) (α₂ := (k : ℤ) - 1) (β₂ := -2) one_ne_zero (by positivity)
        (fun s hs ↦ by
          rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
            simp [levelMap_up, levelMap_diag, levelMap_down])
        (fun s hs ↦ by
          rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
            simp [levelMap_up, levelMap_diag, levelMap_down] <;> ring)
        (by push_cast; ring) (by push_cast; ring) hP hend)
      (fun _ hP' hend ↦ pathEnd_map_eq_of_linear (levelInv k) (c₁ := 1) (c₂ := 2)
        (α₁ := 1) (β₁ := 0) (α₂ := (k : ℤ) - 1) (β₂ := -((k : ℤ) + 1)) one_ne_zero two_ne_zero
        (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp [levelInv])
        (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp [levelInv] <;> ring)
        (by push_cast; ring) (by push_cast; ring) hP' hend)
      (fun _ hs ↦ by
        rcases mem_schroderStepSet_iff.mp hs with rfl | rfl | rfl <;>
          simp [levelMap_up, levelMap_diag, levelMap_down] <;> ring))

@[simp, grind =]
theorem schroderLevelEquiv_apply (k : ℕ+) (n : ℕ) (P : {P // P ∈ schroderPathFinset k n}) :
    (schroderLevelEquiv k n P).1 = (P.1.map fun s ↦ if s = (1, (k : ℤ)) then (1, -1)
      else if s = (2, (k : ℤ) - 1) then (2, 0) else (1, 1)).reverse := by
  rfl

@[simp, grind =]
theorem schroderLevelEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P' : {P' // IsLinearBoundedLatticePath
      ({((1 : ℤ), (1 : ℤ)), (2, 0), (1, -1)} : Set (ℤ × ℤ))
      (0, 0) (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P'}) :
    ((schroderLevelEquiv k n).symm P').1 = (P'.1.map fun t ↦ if t = (1, -1) then (1, (k : ℤ))
      else if t = (2, 0) then (2, (k : ℤ) - 1) else (1, -1)).reverse := by
  rfl

/-- Finiteness of level-step Schröder paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)` never
below `y = ((k - 1) / (k + 1)) * x`. -/
theorem finite_levelSchroderLatticePathSet (k : ℕ+) (n : ℕ) :
    (latticePathSet ({((1 : ℤ), (1 : ℤ)), (2, 0), (1, -1)} : Set (ℤ × ℤ))
      (0, 0) (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0).Finite :=
  finite_latticePathSet_of_finite_steps
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
    (wx := 1) (wy := 0) (by rintro s (rfl | rfl | rfl) <;> decide) _ _ _ _ _

/-- Cardinality equality between `schroderPathFinset k n` and level-step paths never below
`y = ((k - 1) / (k + 1)) * x`. -/
theorem card_schroder_eq_level (k : ℕ+) (n : ℕ) :
    (schroderPathFinset k n).card =
      (latticePathFinset (finite_levelSchroderLatticePathSet k n)).card :=
  card_schroder_eq_of_equiv (schroderLevelEquiv k n) (finite_levelSchroderLatticePathSet k n)

end Bijections

end Papers.arxiv_2501_01152
