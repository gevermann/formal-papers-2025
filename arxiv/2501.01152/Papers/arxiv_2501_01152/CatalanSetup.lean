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
# Generalized Catalan Paths and Reversal Bijections

This module formalizes the path definitions, generating series, concrete Dyck-path witness, and
geometric reversal-and-shear bijections from Section 1 and Section 3 of
Jun Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`) under
standard Lean axioms:

- **$k$-Catalan paths and generating series**: for $k \in \mathbb{Z}_+$ and
  $n \in \mathbb{Z}_{\ge 0}$, `catalanStepSet`, `catalanPathFinset`, `catalanWeightedSum`, and
  `catalanSeries` define $\mathcal{C}_n^{(k)}$, its ascent-length weighted sums $c_n$, and the
  generating series $C(x) = \sum_{n \ge 0} c_n x^n$, bridged to Section 2's `allowedPathFinset`
  and `weightedPathSum` at size $(k + 1) n$.
- **Concrete Dyck-path example**: `catalan_example_UUWUUUWWUWWW` verifies the path
  $P = UUWUUUWWUWWW \in \mathcal{C}_6^{(1)}$ with ascent-length vector $[2, 3, 1]$ and weight $6$
  under $f(\ell) = \ell$.
- **Geometric reversal-and-shear bijections**: `catalanEastNorthEquiv` and `catalanDyckSlopeEquiv`
  establish explicit equivalences between $\mathcal{C}_n^{(k)}$ and East--North paths above
  $y = k x$ as well as Dyck-slope $\{(1, 1), (1, -1)\}$ paths above $y = \frac{k - 1}{k + 1} x$.

## Main declarations

- `Papers.arxiv_2501_01152.catalanStepSet`, `Papers.arxiv_2501_01152.catalanPathFinset`,
  `Papers.arxiv_2501_01152.catalanPathAllowedEquiv`,
  `Papers.arxiv_2501_01152.catalanWeightedSum`, `Papers.arxiv_2501_01152.catalanSeries`:
  $k$-Catalan step set, finite path set $\mathcal{C}_n^{(k)}$, weighted sums, and generating
  series.
- `Papers.arxiv_2501_01152.catalan_example_UUWUUUWWUWWW`: worked Dyck-path example.
- `Papers.arxiv_2501_01152.eastNorthStepSet`, `Papers.arxiv_2501_01152.catalanEastNorthFinset`,
  `Papers.arxiv_2501_01152.catalanEastNorthEquiv`,
  `Papers.arxiv_2501_01152.card_catalan_eq_eastNorth`: reversal bijection to East--North paths
  staying above $y = k x$.
- `Papers.arxiv_2501_01152.dyckSlopeStepSet`, `Papers.arxiv_2501_01152.catalanDyckSlopeFinset`,
  `Papers.arxiv_2501_01152.catalanDyckSlopeEquiv`,
  `Papers.arxiv_2501_01152.card_catalan_eq_dyckSlope`: reversal bijection to $\{(1, 1), (1, -1)\}$
  paths staying above $y = \frac{k - 1}{k + 1} x$.

## Source correspondence

- `main.tex`, Section 1 (line 66): `catalan_example_UUWUUUWWUWWW`.
- `main.tex`, Section 3, `\label{sec:catalan}` (lines 242–251):
  `catalanStepSet`, `catalanPathFinset`, `catalanWeightedSum`, `catalanSeries`,
  `catalanEastNorthEquiv`, `catalanDyckSlopeEquiv`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset PowerSeries
open scoped PowerSeries

/-! ### Generalized Catalan paths and weighted sums -/

section Setup

/-- The step set $\{(1, k), (1, -1)\}$ of $k$-Catalan paths. -/
def catalanStepSet (k : ℕ+) : Set (ℤ × ℤ) :=
  {((1 : ℤ), (k : ℤ)), ((1 : ℤ), -1)}

/-- Explicit unfolding of `catalanStepSet`. -/
theorem catalanStepSet_def (k : ℕ+) :
    catalanStepSet k = {((1 : ℤ), (k : ℤ)), ((1 : ℤ), -1)} := by
  rfl

@[simp, grind =]
theorem mem_catalanStepSet_iff (k : ℕ+) (s : ℤ × ℤ) :
    s ∈ catalanStepSet k ↔ s = ((1 : ℤ), (k : ℤ)) ∨ s = ((1 : ℤ), -1) := by
  simp [catalanStepSet]

/-- Every step in `catalanStepSet k` moves right by `1` and drops by at most `1` vertically. -/
theorem catalanStepSet_bounds (k : ℕ+) {s : ℤ × ℤ} (hs : s ∈ catalanStepSet k) :
    1 ≤ s.1 ∧ -(1 : ℤ) ≤ s.2 := by
  rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl
  · have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
    exact ⟨le_rfl, by omega⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Finiteness of the set of nonnegative-altitude $k$-Catalan paths of size `n`. -/
theorem finite_nonnegLatticePathSet_catalan (k : ℕ+) (n : ℕ) :
    (nonnegLatticePathSet (catalanStepSet k) (0, 0)
      (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0)).Finite :=
  finite_nonnegLatticePathSet_of_step_bounds 1 (fun _ hs ↦ catalanStepSet_bounds k hs) _ _

/-- The finite set $\mathcal{C}_n^{(k)}$ of $k$-Catalan paths of size $n$. -/
noncomputable def catalanPathFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset (finite_nonnegLatticePathSet_catalan k n)

/-- Explicit unfolding of `catalanPathFinset`. -/
theorem catalanPathFinset_def (k : ℕ+) (n : ℕ) :
    catalanPathFinset k n = nonnegLatticePathFinset (finite_nonnegLatticePathSet_catalan k n) := by
  rfl

@[simp, grind =]
theorem mem_catalanPathFinset_iff (k : ℕ+) (n : ℕ) (C : List (ℤ × ℤ)) :
    C ∈ catalanPathFinset k n ↔
      IsNonnegLatticePath (catalanStepSet k) (0, 0) (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0) C := by
  simp [catalanPathFinset]

private lemma catalanStepSet_eq_allowedStepSet (k : ℕ+) :
    catalanStepSet k =
      allowedStepSet (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ))
        Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) := by
  ext s
  simp only [mem_catalanStepSet_iff, mem_allowedStepSet_iff, mem_stepSetU_iff,
    mem_stepSetV_iff, mem_stepSetW_iff, IsEmpty.exists_iff, PNat.val_ofNat, Nat.cast_one,
    exists_const, false_or, eq_comm]

/-- Equality between `catalanPathFinset k n` and `allowedPathFinset` at size `(k + 1) * n`. -/
theorem catalanPathFinset_eq_allowedPathFinset (k : ℕ+) (n : ℕ) :
    catalanPathFinset k n =
      allowedPathFinset (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ))
        Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n) := by
  ext C
  rw [mem_catalanPathFinset_iff, mem_allowedPathFinset_iff, catalanStepSet_eq_allowedStepSet]

/-- Bundled equivalence between `catalanPathFinset k n` and `allowedPathFinset`. -/
def catalanPathAllowedEquiv (k : ℕ+) (n : ℕ) :
    {C // C ∈ catalanPathFinset k n} ≃
      {C // C ∈ allowedPathFinset (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ))
        Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n)} where
  toFun C := ⟨C.1, by rw [← catalanPathFinset_eq_allowedPathFinset]; exact C.2⟩
  invFun C := ⟨C.1, by rw [catalanPathFinset_eq_allowedPathFinset]; exact C.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem catalanPathAllowedEquiv_apply (k : ℕ+) (n : ℕ)
    (C : {C // C ∈ catalanPathFinset k n}) :
    (catalanPathAllowedEquiv k n C).1 = C.1 := by
  rfl

@[simp]
theorem catalanPathAllowedEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (C : {C // C ∈ allowedPathFinset (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ))
      Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (((k : ℕ) + 1) * n)}) :
    ((catalanPathAllowedEquiv k n).symm C).1 = C.1 := by
  rfl

@[simp, grind =]
theorem catalanPathFinset_zero (k : ℕ+) : catalanPathFinset k 0 = {[]} := by
  rw [catalanPathFinset_eq_allowedPathFinset, mul_zero, allowedPathFinset_zero]

/-- Weighted sum $\sum_{C \in \mathcal{C}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(C)|}
f(\mathbf{u}(C)_i)$ over $k$-Catalan paths of size $n$. -/
noncomputable def catalanWeightedSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  ∑ C ∈ catalanPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} C).map f).prod

/-- Explicit unfolding of `catalanWeightedSum`. -/
theorem catalanWeightedSum_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    catalanWeightedSum k f n =
      ∑ C ∈ catalanPathFinset k n, ((ascentLengths {((1 : ℤ), (k : ℤ))} C).map f).prod := by
  rfl

/-- Compatibility between `catalanWeightedSum` and `weightedPathSum`. -/
theorem catalanWeightedSum_eq_weightedPathSum (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    catalanWeightedSum k f n =
      weightedPathSum (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ))
        Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) f (((k : ℕ) + 1) * n) := by
  rw [catalanWeightedSum_def, weightedPathSum_def, catalanPathFinset_eq_allowedPathFinset,
    show ({((1 : ℤ), (k : ℤ))} : Set (ℤ × ℤ)) =
      stepSetU (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ (k : ℕ)) by
      ext s; simp [mem_stepSetU_iff, eq_comm]]

@[simp, grind =]
theorem catalanWeightedSum_zero (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanWeightedSum k f 0 = 1 := by
  simp [catalanWeightedSum_def]

@[simp]
theorem catalanWeightedSum_const_one (k : ℕ+) (n : ℕ) :
    catalanWeightedSum k (fun _ ↦ 1) n = ((catalanPathFinset k n).card : ℂ) := by
  rw [catalanWeightedSum_eq_weightedPathSum, weightedPathSum_const_one_eq_card,
    catalanPathFinset_eq_allowedPathFinset]

/-- Formal generating series $C(x) = \sum_{n=0}^\infty c_n x^n$ of ascent-weighted
$k$-Catalan paths. -/
noncomputable def catalanSeries (k : ℕ+) (f : ℕ+ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (catalanWeightedSum k f)

/-- Explicit unfolding of `catalanSeries`. -/
theorem catalanSeries_def (k : ℕ+) (f : ℕ+ → ℂ) :
    catalanSeries k f = PowerSeries.mk (catalanWeightedSum k f) := by
  rfl

@[simp, grind =]
theorem coeff_catalanSeries (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ) :
    coeff n (catalanSeries k f) = catalanWeightedSum k f n := by
  simp [catalanSeries_def]

@[simp, grind =]
theorem constantCoeff_catalanSeries (k : ℕ+) (f : ℕ+ → ℂ) :
    constantCoeff (catalanSeries k f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_catalanSeries, catalanWeightedSum_zero]

/-- Concrete Dyck-path benchmark: $P = UUWUUUWWUWWW \in \mathcal{C}_6^{(1)}$ has ascent-length
vector `[2, 3, 1]` and weight `6` under `f ℓ = ℓ`. -/
theorem catalan_example_UUWUUUWWUWWW :
    let P : List (ℤ × ℤ) := [(1, 1), (1, 1), (1, -1), (1, 1), (1, 1), (1, 1),
        (1, -1), (1, -1), (1, 1), (1, -1), (1, -1), (1, -1)]
    P ∈ catalanPathFinset 1 6 ∧ ascentLengths {((1 : ℤ), (1 : ℤ))} P = [2, 3, 1] ∧
      ((ascentLengths {((1 : ℤ), (1 : ℤ))} P).map (fun ℓ : ℕ+ ↦ (ℓ : ℂ))).prod = 6 := by
  intro P
  have hmem : P ∈ catalanPathFinset 1 6 := by
    rw [mem_catalanPathFinset_iff, isNonnegLatticePath_iff]
    refine ⟨fun s hs ↦ ?_, by decide, fun Q hQ ↦ ?_⟩
    · simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mem_catalanStepSet_iff]
    · rw [← List.mem_inits] at hQ
      revert Q
      decide
  have hasc : ascentLengths {((1 : ℤ), (1 : ℤ))} P = [2, 3, 1] := by
    rw [ascentLengths_eq_runBlockLengths (fun s ↦ decide (s = ((1 : ℤ), (1 : ℤ))))
      (fun s ↦ by simp)]
    decide
  exact ⟨hmem, hasc, by rw [hasc]; norm_num⟩

end Setup

/-! ### Geometric reversal bijections -/

section Bijections

/-- The East--North step set `{(0, 1), (1, 0)}`. -/
def eastNorthStepSet : Set (ℤ × ℤ) :=
  {((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))}

/-- Explicit unfolding of `eastNorthStepSet`. -/
theorem eastNorthStepSet_def :
    eastNorthStepSet = {((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} := by
  rfl

@[simp, grind =]
theorem mem_eastNorthStepSet_iff (s : ℤ × ℤ) :
    s ∈ eastNorthStepSet ↔ s = ((0 : ℤ), (1 : ℤ)) ∨ s = ((1 : ℤ), (0 : ℤ)) := by
  simp [eastNorthStepSet]

/-- Finiteness of East--North lattice paths from `(0, 0)` to `(n, k * n)` above $y = k x$. -/
theorem finite_eastNorthPathSet (k : ℕ+) (n : ℕ) :
    (latticePathSet eastNorthStepSet (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ))
      (-(k : ℤ)) 1 0).Finite := by
  refine finite_latticePathSet_of_finite_steps
    ((Set.finite_singleton ((1 : ℤ), (0 : ℤ))).insert ((0 : ℤ), (1 : ℤ)))
    (wx := 1) (wy := 1) (fun s hs ↦ ?_) _ _ _ _ _
  rcases (mem_eastNorthStepSet_iff s).mp hs with rfl | rfl <;> decide

/-- Finite set of East--North paths from `(0, 0)` to `(n, k * n)` staying above $y = k x$. -/
noncomputable def catalanEastNorthFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  latticePathFinset (finite_eastNorthPathSet k n)

/-- Explicit unfolding of `catalanEastNorthFinset`. -/
theorem catalanEastNorthFinset_def (k : ℕ+) (n : ℕ) :
    catalanEastNorthFinset k n = latticePathFinset (finite_eastNorthPathSet k n) := by
  rfl

@[simp, grind =]
theorem mem_catalanEastNorthFinset_iff (k : ℕ+) (n : ℕ) (P : List (ℤ × ℤ)) :
    P ∈ catalanEastNorthFinset k n ↔
      IsLinearBoundedLatticePath eastNorthStepSet (0, 0) ((n : ℤ), (k : ℤ) * (n : ℤ))
        (-(k : ℤ)) 1 0 P := by
  simp [catalanEastNorthFinset]

/-- Bijection between `catalanPathFinset k n` and `catalanEastNorthFinset k n`. -/
def catalanEastNorthEquiv (k : ℕ+) (n : ℕ) :
    {C // C ∈ catalanPathFinset k n} ≃ {P // P ∈ catalanEastNorthFinset k n} :=
  let f : ℤ × ℤ → ℤ × ℤ := fun s ↦ if s.2 = -1 then (0, 1) else (1, 0)
  let g : ℤ × ℤ → ℤ × ℤ := fun t ↦ if t = (1, 0) then (1, (k : ℤ)) else (1, -1)
  have hk : (k : ℤ) ≠ -1 := by omega
  let raw := latticePathReversalEquiv (S := catalanStepSet k) (S' := eastNorthStepSet)
    (target := (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0)) (target' := ((n : ℤ), (k : ℤ) * (n : ℤ)))
    (a := 0) (b := 1) (a' := -(k : ℤ)) (b' := 1) (m := 1) zero_lt_one (by ring) (by ring) f g
    (fun s hs ↦ by rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, g, hk])
    (fun t ht ↦ by rcases (mem_eastNorthStepSet_iff t).mp ht with rfl | rfl <;> simp [f, g])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear f (c₁ := (k : ℤ) + 1) (c₂ := (k : ℤ) + 1)
      (α₁ := 1) (β₁ := 1) (α₂ := (k : ℤ)) (β₂ := -1) (by omega) (by omega)
      (fun s hs ↦ by
        rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl
        · simp [f, hk]; ring
        · simp [f])
      (fun s hs ↦ by rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, hk])
      (by simp) (by simp; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear g (c₁ := 1) (c₂ := 1) (α₁ := 1) (β₁ := 1)
      (α₂ := (k : ℤ)) (β₂ := -1) one_ne_zero one_ne_zero
      (fun t ht ↦ by rcases (mem_eastNorthStepSet_iff t).mp ht with rfl | rfl <;> simp [g])
      (fun t ht ↦ by rcases (mem_eastNorthStepSet_iff t).mp ht with rfl | rfl <;> simp [g])
      (by simp; ring) (by simp) hP' hend)
    (fun s hs ↦ by rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, hk])
  (Equiv.subtypeEquivRight fun C ↦ mem_catalanPathFinset_iff k n C).trans
    (raw.trans (Equiv.subtypeEquivRight fun P ↦ (mem_catalanEastNorthFinset_iff k n P).symm))

@[simp]
theorem catalanEastNorthEquiv_apply (k : ℕ+) (n : ℕ)
    (C : {C // C ∈ catalanPathFinset k n}) :
    (catalanEastNorthEquiv k n C).1 =
      (C.1.map fun s ↦ if s.2 = -1 then (0, 1) else (1, 0)).reverse := by
  rfl

@[simp]
theorem catalanEastNorthEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P : {P // P ∈ catalanEastNorthFinset k n}) :
    ((catalanEastNorthEquiv k n).symm P).1 =
      (P.1.map fun t ↦ if t = (1, 0) then (1, (k : ℤ)) else (1, -1)).reverse := by
  rfl

/-- Cardinality equality between `catalanPathFinset k n` and `catalanEastNorthFinset k n`. -/
theorem card_catalan_eq_eastNorth (k : ℕ+) (n : ℕ) :
    (catalanPathFinset k n).card = (catalanEastNorthFinset k n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (catalanEastNorthEquiv k n)

/-- The Dyck-slope step set `{(1, 1), (1, -1)}`. -/
def dyckSlopeStepSet : Set (ℤ × ℤ) :=
  {((1 : ℤ), (1 : ℤ)), ((1 : ℤ), -1)}

/-- Explicit unfolding of `dyckSlopeStepSet`. -/
theorem dyckSlopeStepSet_def :
    dyckSlopeStepSet = {((1 : ℤ), (1 : ℤ)), ((1 : ℤ), -1)} := by
  rfl

@[simp, grind =]
theorem mem_dyckSlopeStepSet_iff (s : ℤ × ℤ) :
    s ∈ dyckSlopeStepSet ↔ s = ((1 : ℤ), (1 : ℤ)) ∨ s = ((1 : ℤ), -1) := by
  simp [dyckSlopeStepSet]

/-- Finiteness of Dyck-slope paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)`. -/
theorem finite_dyckSlopePathSet (k : ℕ+) (n : ℕ) :
    (latticePathSet dyckSlopeStepSet (0, 0) (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ))
      (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0).Finite := by
  refine finite_latticePathSet_of_finite_steps
    ((Set.finite_singleton ((1 : ℤ), (-1 : ℤ))).insert ((1 : ℤ), (1 : ℤ)))
    (wx := 1) (wy := 0) (fun s hs ↦ ?_) _ _ _ _ _
  rcases (mem_dyckSlopeStepSet_iff s).mp hs with rfl | rfl <;> decide

/-- Finite set of Dyck-slope paths from `(0, 0)` to `((k + 1) * n, (k - 1) * n)` staying above
$y = \frac{k - 1}{k + 1} x$. -/
noncomputable def catalanDyckSlopeFinset (k : ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  latticePathFinset (finite_dyckSlopePathSet k n)

/-- Explicit unfolding of `catalanDyckSlopeFinset`. -/
theorem catalanDyckSlopeFinset_def (k : ℕ+) (n : ℕ) :
    catalanDyckSlopeFinset k n = latticePathFinset (finite_dyckSlopePathSet k n) := by
  rfl

@[simp, grind =]
theorem mem_catalanDyckSlopeFinset_iff (k : ℕ+) (n : ℕ) (P : List (ℤ × ℤ)) :
    P ∈ catalanDyckSlopeFinset k n ↔
      IsLinearBoundedLatticePath dyckSlopeStepSet (0, 0)
        (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ)) (-((k : ℤ) - 1)) ((k : ℤ) + 1) 0 P := by
  simp [catalanDyckSlopeFinset]

/-- Bijection between `catalanPathFinset k n` and `catalanDyckSlopeFinset k n`. -/
def catalanDyckSlopeEquiv (k : ℕ+) (n : ℕ) :
    {C // C ∈ catalanPathFinset k n} ≃ {P // P ∈ catalanDyckSlopeFinset k n} :=
  let f : ℤ × ℤ → ℤ × ℤ := fun s ↦ if s.2 = -1 then (1, 1) else (1, -1)
  let g : ℤ × ℤ → ℤ × ℤ := fun t ↦ if t = (1, 1) then (1, -1) else (1, (k : ℤ))
  have hk : (k : ℤ) ≠ -1 := by omega
  let raw := latticePathReversalEquiv (S := catalanStepSet k) (S' := dyckSlopeStepSet)
    (target := (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0))
    (target' := (((k : ℤ) + 1) * (n : ℤ), ((k : ℤ) - 1) * (n : ℤ)))
    (a := 0) (b := 1) (a' := -((k : ℤ) - 1)) (b' := (k : ℤ) + 1) (m := 2) (by decide)
    (by ring) (by ring) f g
    (fun s hs ↦ by rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, g, hk])
    (fun t ht ↦ by rcases (mem_dyckSlopeStepSet_iff t).mp ht with rfl | rfl <;> simp [f, g])
    (fun P hP hend ↦ pathEnd_map_eq_of_linear f (c₁ := 1) (c₂ := (k : ℤ) + 1)
      (α₁ := 1) (β₁ := 0) (α₂ := (k : ℤ) - 1) (β₂ := -2) one_ne_zero (by omega)
      (fun s hs ↦ by rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, hk])
      (fun s hs ↦ by
        rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, hk] <;> ring)
      (by push_cast; ring) (by push_cast; ring) hP hend)
    (fun P' hP' hend ↦ pathEnd_map_eq_of_linear g (c₁ := 1) (c₂ := 2) (α₁ := 1) (β₁ := 0)
      (α₂ := (k : ℤ) - 1) (β₂ := -((k : ℤ) + 1)) one_ne_zero (by decide)
      (fun t ht ↦ by rcases (mem_dyckSlopeStepSet_iff t).mp ht with rfl | rfl <;> simp [g])
      (fun t ht ↦ by rcases (mem_dyckSlopeStepSet_iff t).mp ht with rfl | rfl <;> simp [g] <;> ring)
      (by push_cast; ring) (by push_cast; ring) hP' hend)
    (fun s hs ↦ by
      rcases (mem_catalanStepSet_iff k s).mp hs with rfl | rfl <;> simp [f, hk] <;> ring)
  (Equiv.subtypeEquivRight fun C ↦ mem_catalanPathFinset_iff k n C).trans
    (raw.trans (Equiv.subtypeEquivRight fun P ↦ (mem_catalanDyckSlopeFinset_iff k n P).symm))

@[simp]
theorem catalanDyckSlopeEquiv_apply (k : ℕ+) (n : ℕ)
    (C : {C // C ∈ catalanPathFinset k n}) :
    (catalanDyckSlopeEquiv k n C).1 =
      (C.1.map fun s ↦ if s.2 = -1 then (1, 1) else (1, -1)).reverse := by
  rfl

@[simp]
theorem catalanDyckSlopeEquiv_symm_apply (k : ℕ+) (n : ℕ)
    (P : {P // P ∈ catalanDyckSlopeFinset k n}) :
    ((catalanDyckSlopeEquiv k n).symm P).1 =
      (P.1.map fun t ↦ if t = (1, 1) then (1, -1) else (1, (k : ℤ))).reverse := by
  rfl

/-- Cardinality equality between `catalanPathFinset k n` and `catalanDyckSlopeFinset k n`. -/
theorem card_catalan_eq_dyckSlope (k : ℕ+) (n : ℕ) :
    (catalanPathFinset k n).card = (catalanDyckSlopeFinset k n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (catalanDyckSlopeEquiv k n)

end Bijections

end Papers.arxiv_2501_01152
