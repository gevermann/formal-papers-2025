module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salim Rostam, "A window to the Bruhat order
   on the affine symmetric group", arXiv:2503.06975 (v1), https://arxiv.org/abs/2503.06975.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffinePermutation
public import TauCeti.GroupTheory.Coxeter.ExchangeCondition
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Symmetric Group as a Coxeter Group

This module formalizes Section 2.1 (`main.tex:514-556`) of Salim Rostam, *A window to the Bruhat
order on the affine symmetric group*, constructing the affine type-$\widetilde{A}_{e-1}$ Coxeter
system on the affine symmetric group `↥(AlgebraicGeometry.Parahoric.affineSymmSubgroup e)` for
every $e \ge 2$ under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2503.06975».affSimple`: the simple reflections $s_0, \dots, s_{e-1}$ inside
  `↥(affineSymmSubgroup e)`.
* `Papers.«arxiv-2503.06975».windowNotation`: the window $[w(1), \dots, w(e)]$ of an affine
  permutation in `↥(affineSymmSubgroup e)`.
* `Papers.«arxiv-2503.06975».affineCoxeterMatrix`: the affine type-$\widetilde{A}_{e-1}$ Coxeter
  matrix on `Fin e` (with cyclic adjacency for $e \ge 3$ and off-diagonal entry $0$ for $e = 2$).
* `Papers.«arxiv-2503.06975».affInvSet`, `Papers.«arxiv-2503.06975».affLength`: the affine
  inversion set and affine inversion length on `AffinePerm e`.
* `Papers.«arxiv-2503.06975».affCoxeterSystem`: the Coxeter system structure on
  `↥(affineSymmSubgroup e)` constructed via `CoxeterSystem.ofExchange`.

## Main results

* `Papers.«arxiv-2503.06975».window_zmod_injective`,
  `Papers.«arxiv-2503.06975».affinePerm_zmod_injective_shift`: distinct residues modulo $e$ on
  any window of length $e$ (`lemma:w(i)_congr`).
* `Papers.«arxiv-2503.06975».windowNotation_injective`: an element of the affine symmetric group
  is uniquely determined by its window notation.
* `Papers.«arxiv-2503.06975».orderOf_affSimple_mul`: exact orders of products of simple
  reflections matching `affineCoxeterMatrix`.
* `Papers.«arxiv-2503.06975».length_affCoxeterSystem`: the Coxeter length equals `affLength`.
* `Papers.«arxiv-2503.06975».isRightDescent_affCoxeterSystem_iff`,
  `Papers.«arxiv-2503.06975».isLeftDescent_affCoxeterSystem_iff`,
  `Papers.«arxiv-2503.06975».length_mul_simple_lt_iff`: right and left descent criteria
  (`lemma:length(ws_i)`).
* `Papers.«arxiv-2503.06975».coxeterPresentation_comm_counterexample`,
  `Papers.«arxiv-2503.06975».coxeterPresentation_braid_two_counterexample`: counterexamples to
  the stated non-cyclic commutation relation $|i - j| \ge 2$ for $e \ge 3$ and the braid relation
  for $e = 2$ in the presentation of Section 2.1 (`main.tex:516-522`).
-/

public section

namespace Papers.arxiv_2503_06975

open AlgebraicGeometry.Parahoric

section GeneratorsAndWindow

/-- The `i`-th simple reflection $s_i$ in the affine symmetric group `↥(affineSymmSubgroup e)`,
swapping $i + m e$ and $i + 1 + m e$ for all $m \in \mathbb{Z}$. -/
def affSimple (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) : ↥(affineSymmSubgroup e) :=
  ⟨AffinePerm.simpleRefl e (i : ℤ) (by omega),
    AffinePerm.simpleRefl_mem_affineSymmSubgroup (i : ℤ) (by omega)⟩

/-- Coercing `affSimple e he i` to `AffinePerm e` gives `AffinePerm.simpleRefl`. -/
@[simp]
theorem coe_affSimple (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    (affSimple e he i : AffinePerm e) = AffinePerm.simpleRefl e (i : ℤ) (by omega) := by
  rfl

/-- Every simple reflection `affSimple e he i` has square `1`. -/
@[simp]
theorem affSimple_sq (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    affSimple e he i ^ 2 = 1 := by
  apply Subtype.ext
  simp [AffinePerm.simpleRefl_sq]

/-- Multiplying a simple reflection by itself yields `1`. -/
@[simp]
theorem affSimple_mul_self (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    affSimple e he i * affSimple e he i = 1 := by
  rw [← sq, affSimple_sq]

/-- Every simple reflection is its own inverse. -/
@[simp]
theorem affSimple_inv (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    (affSimple e he i)⁻¹ = affSimple e he i := by
  apply Subtype.ext
  simp [AffinePerm.simpleRefl_inv]

/-- Distinct indices in `Fin e` produce distinct simple reflections. -/
theorem affSimple_injective (e : ℕ) [NeZero e] (he : 2 ≤ e) :
    Function.Injective (affSimple e he) := by
  intro i j h
  by_contra hij
  have hval := congrArg (fun w : ↥(affineSymmSubgroup e) ↦ (w : AffinePerm e) (i : ℤ)) h
  simp only [coe_affSimple, AffinePerm.simpleRefl_apply_self] at hval
  rw [AffinePerm.simpleRefl_def] at hval
  have hmod : (i : ℤ) % (e : ℤ) ≠ (j : ℤ) % (e : ℤ) := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt),
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)]
    intro heq
    exact hij (Fin.ext (Int.ofNat.inj heq))
  split_ifs at hval <;> omega

/-- For any extended affine permutation `w` and integer shift `c`, the values `w (c + i)` for
`i : Fin e` have pairwise distinct residues modulo `e`. -/
theorem affinePerm_zmod_injective_shift {e : ℕ} (w : AffinePerm e) (c : ℤ) :
    Function.Injective fun i : Fin e ↦ ((w (c + (i : ℤ)) : ℤ) : ZMod e) := by
  intro i j h
  have hdvd : (e : ℤ) ∣ w (c + (i : ℤ)) - w (c + (j : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  obtain ⟨k, hk⟩ := hdvd
  have heq : w (c + (i : ℤ)) = w (c + (j : ℤ) + k * (e : ℤ)) := by
    rw [w.apply_add_zsmul]
    linarith
  have hinj : c + (i : ℤ) = c + (j : ℤ) + k * (e : ℤ) :=
    (w : Equiv.Perm ℤ).injective heq
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hi : (i : ℤ) < (e : ℤ) := Nat.cast_lt.mpr i.isLt
  have hj : (j : ℤ) < (e : ℤ) := Nat.cast_lt.mpr j.isLt
  have hdiff : (i : ℤ) - (j : ℤ) = k * (e : ℤ) := by linarith
  have hk0 : k = 0 := by nlinarith
  have hij : (i : ℤ) = (j : ℤ) := by rw [hk0, zero_mul] at hdiff; linarith
  exact Fin.ext (Int.ofNat.inj hij)

/-- The values `w (i : ℤ)` for `i : Fin e` have pairwise distinct residues modulo `e`. -/
theorem affinePerm_zmod_injective {e : ℕ} (w : AffinePerm e) :
    Function.Injective fun i : Fin e ↦ ((w (i : ℤ) : ℤ) : ZMod e) := by
  simpa using affinePerm_zmod_injective_shift w 0

/-- Window notation `[w(1), ..., w(e)]` of an element `w` of the affine symmetric group. -/
def windowNotation (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) : Fin e → ℤ :=
  fun i ↦ (w : AffinePerm e) ((i : ℤ) + 1)

/-- Definitional unfolding of `windowNotation`. -/
theorem windowNotation_def (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    windowNotation e w = fun i : Fin e ↦ (w : AffinePerm e) ((i : ℤ) + 1) := by
  rfl

/-- Coordinate evaluation of `windowNotation`. -/
@[simp]
theorem windowNotation_apply (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    windowNotation e w i = (w : AffinePerm e) ((i : ℤ) + 1) := by
  rfl

/-- The window entries `w(1), ..., w(e)` of `w` have pairwise distinct residues modulo `e`. -/
theorem window_zmod_injective {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    Function.Injective fun i : Fin e ↦ ((windowNotation e w i : ℤ) : ZMod e) := by
  intro i j h
  apply affinePerm_zmod_injective_shift (w : AffinePerm e) 1
  simpa only [windowNotation_apply, add_comm (1 : ℤ)] using h

/-- For any integer shift `c`, the shifted window entries `w(c + i + 1)` for `i : Fin e` have
pairwise distinct residues modulo `e`. -/
theorem window_zmod_injective_shift {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) (c : ℤ) :
    Function.Injective fun i : Fin e ↦
      (((w : AffinePerm e) (c + (i : ℤ) + 1) : ℤ) : ZMod e) := by
  intro i j h
  apply affinePerm_zmod_injective_shift (w : AffinePerm e) (c + 1)
  have h1 : c + 1 + (i : ℤ) = c + (i : ℤ) + 1 := by ring
  have h2 : c + 1 + (j : ℤ) = c + (j : ℤ) + 1 := by ring
  simpa only [h1, h2] using h

/-- Two elements of `↥(affineSymmSubgroup e)` with the same window notation are equal. -/
theorem eq_of_windowNotation_eq {e : ℕ} [NeZero e] {u v : ↥(affineSymmSubgroup e)}
    (h : windowNotation e u = windowNotation e v) : u = v := by
  apply Subtype.ext
  apply AffinePerm.ext_fin
  intro j
  have hcoord :
      ∀ i : Fin e, (u : AffinePerm e) ((i : ℤ) + 1) = (v : AffinePerm e) ((i : ℤ) + 1) :=
    fun i ↦ congrFun h i
  by_cases hj : j.1 = 0
  · have hpos : 0 < e := NeZero.pos e
    let last : Fin e := ⟨e - 1, by omega⟩
    have hlast : (last : ℤ) + 1 = (e : ℤ) := by
      change ((e - 1 : ℕ) : ℤ) + 1 = (e : ℤ)
      omega
    have hu := (u : AffinePerm e).apply_add_nat 0
    have hv := (v : AffinePerm e).apply_add_nat 0
    rw [zero_add] at hu hv
    have hEq := hcoord last
    rw [hlast] at hEq
    have hj0 : (j : ℤ) = 0 := by exact_mod_cast hj
    rw [hj0]
    linarith
  · let prev : Fin e := ⟨j.1 - 1, by omega⟩
    have hprev : (prev : ℤ) + 1 = (j : ℤ) := by
      change ((j.1 - 1 : ℕ) : ℤ) + 1 = (j : ℤ)
      omega
    simpa only [hprev] using hcoord prev

/-- The window notation map is injective on `↥(affineSymmSubgroup e)`. -/
theorem windowNotation_injective (e : ℕ) [NeZero e] :
    Function.Injective (windowNotation e) :=
  fun _ _ h ↦ eq_of_windowNotation_eq h

end GeneratorsAndWindow

section AffineCoxeterMatrixAndOrders

/-- The affine type-$\widetilde{A}_{e-1}$ Coxeter matrix on `Fin e`: diagonal entries are `1`,
off-diagonal entries are `0` when `e = 2`, and for `e ≥ 3` cyclically adjacent indices have entry
`3` while all other distinct pairs have entry `2`. -/
def affineCoxeterMatrix (e : ℕ) : CoxeterMatrix (Fin e) where
  M i j :=
    if i = j then 1
    else if e = 2 then 0
    else if (i.1 + 1) % e = j.1 ∨ (j.1 + 1) % e = i.1 then 3
    else 2
  isSymm := by
    ext i j
    change (if j = i then 1 else if e = 2 then 0
      else if (j.1 + 1) % e = i.1 ∨ (i.1 + 1) % e = j.1 then 3 else 2) =
      if i = j then 1 else if e = 2 then 0
      else if (i.1 + 1) % e = j.1 ∨ (j.1 + 1) % e = i.1 then 3 else 2
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, or_comm]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [hij, ↓reduceIte]
    split_ifs <;> decide

/-- Definitional entry formula for `affineCoxeterMatrix`. -/
theorem affineCoxeterMatrix_apply (e : ℕ) (i j : Fin e) :
    affineCoxeterMatrix e i j =
      if i = j then 1
      else if e = 2 then 0
      else if (i.1 + 1) % e = j.1 ∨ (j.1 + 1) % e = i.1 then 3
      else 2 := by
  rfl

private theorem emod_add_ne_emod {e : ℕ} (a : ℤ) {d : ℤ} (hd0 : 0 < d) (hde : d < (e : ℤ)) :
    (a + d) % (e : ℤ) ≠ a % (e : ℤ) := by
  intro h
  have hsub : (a + d - a) % (e : ℤ) = 0 := by
    rw [Int.sub_emod, h, sub_self, Int.zero_emod]
  rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) hde] at hsub
  omega

private theorem emod_add_eq {e : ℕ} {x y : ℤ} (c : ℤ) (h : x % (e : ℤ) = y % (e : ℤ)) :
    (x + c) % (e : ℤ) = (y + c) % (e : ℤ) := by
  rw [Int.add_emod, h, ← Int.add_emod]

private theorem emod_sub_eq {e : ℕ} {x y : ℤ} (c : ℤ) (h : x % (e : ℤ) = y % (e : ℤ)) :
    (x - c) % (e : ℤ) = (y - c) % (e : ℤ) := by
  rw [Int.sub_emod, h, ← Int.sub_emod]

private theorem dvd_sub_of_emod_eq {e : ℕ} {x y : ℤ} (h : x % (e : ℤ) = y % (e : ℤ)) :
    (e : ℤ) ∣ x - y :=
  Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])

private theorem simpleRefl_apply_of_emod {e : ℕ} (hn : 1 < e) {k z : ℤ}
    (h : z % (e : ℤ) = k % (e : ℤ)) :
    AffinePerm.simpleRefl e k hn z = z + 1 := by
  rw [AffinePerm.simpleRefl_def]
  simp only [h, ↓reduceIte]

private theorem simpleRefl_apply_of_emod_add_one {e : ℕ} (hn : 1 < e) {k z : ℤ}
    (h : z % (e : ℤ) = (k + 1) % (e : ℤ)) :
    AffinePerm.simpleRefl e k hn z = z - 1 := by
  have hne : (k + 1) % (e : ℤ) ≠ k % (e : ℤ) := emod_add_ne_emod k (by omega) (by omega)
  rw [AffinePerm.simpleRefl_def]
  simp only [h, hne, ↓reduceIte]

private theorem simpleRefl_apply_of_emod_ne {e : ℕ} (hn : 1 < e) {k z : ℤ}
    (h1 : z % (e : ℤ) ≠ k % (e : ℤ)) (h2 : z % (e : ℤ) ≠ (k + 1) % (e : ℤ)) :
    AffinePerm.simpleRefl e k hn z = z := by
  rw [AffinePerm.simpleRefl_def]
  simp only [h1, h2, ↓reduceIte]

private theorem simpleRefl_congr_emod {e : ℕ} (hn : 1 < e) {k₁ k₂ : ℤ}
    (h : k₁ % (e : ℤ) = k₂ % (e : ℤ)) :
    AffinePerm.simpleRefl e k₁ hn = AffinePerm.simpleRefl e k₂ hn := by
  ext z
  simp only [AffinePerm.simpleRefl_def, h, emod_add_eq 1 h]

private theorem simpleRefl_pow_two_zero (m : ℕ) :
    ((AffinePerm.simpleRefl 2 0 (by omega) * AffinePerm.simpleRefl 2 1 (by omega)) ^ m) 0 =
      -2 * (m : ℤ) := by
  induction m with
  | zero =>
    rw [pow_zero, AffinePerm.one_apply]
    simp
  | succ m ih =>
    rw [pow_succ', AffinePerm.mul_apply, ih, AffinePerm.mul_apply]
    have h1 : AffinePerm.simpleRefl 2 1 (by omega) (-2 * (m : ℤ)) = -2 * (m : ℤ) - 1 := by
      have ha := AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by omega) (-(m : ℤ) - 1)
      have hl : (1 : ℤ) + 1 + (-(m : ℤ) - 1) * ((2 : ℕ) : ℤ) = -2 * (m : ℤ) := by
        push_cast; ring
      have hr : (1 : ℤ) + (-(m : ℤ) - 1) * ((2 : ℕ) : ℤ) = -2 * (m : ℤ) - 1 := by
        push_cast; ring
      rwa [hl, hr] at ha
    have h0 : AffinePerm.simpleRefl 2 0 (by omega) (-2 * (m : ℤ) - 1) =
        -2 * (m : ℤ) - 2 := by
      have ha := AffinePerm.simpleRefl_apply_add_one_add_mul 2 0 (by omega) (-(m : ℤ) - 1)
      have hl : (0 : ℤ) + 1 + (-(m : ℤ) - 1) * ((2 : ℕ) : ℤ) = -2 * (m : ℤ) - 1 := by
        push_cast; ring
      have hr : (0 : ℤ) + (-(m : ℤ) - 1) * ((2 : ℕ) : ℤ) = -2 * (m : ℤ) - 2 := by
        push_cast; ring
      rwa [hl, hr] at ha
    rw [h1, h0]
    push_cast
    ring

private theorem simpleRefl_braid {e : ℕ} (he : 3 ≤ e) (k : ℤ) :
    AffinePerm.simpleRefl e k (by omega) * AffinePerm.simpleRefl e (k + 1) (by omega) *
        AffinePerm.simpleRefl e k (by omega) =
      AffinePerm.simpleRefl e (k + 1) (by omega) * AffinePerm.simpleRefl e k (by omega) *
        AffinePerm.simpleRefl e (k + 1) (by omega) := by
  set sk := AffinePerm.simpleRefl e k (by omega)
  set sk1 := AffinePerm.simpleRefl e (k + 1) (by omega)
  have hne01 : (k + 1) % (e : ℤ) ≠ k % (e : ℤ) := emod_add_ne_emod k (by omega) (by omega)
  have hne02 : (k + 2) % (e : ℤ) ≠ k % (e : ℤ) := emod_add_ne_emod k (by omega) (by omega)
  have hne12 : (k + 2) % (e : ℤ) ≠ (k + 1) % (e : ℤ) := by
    simpa [add_assoc] using emod_add_ne_emod (e := e) (k + 1) (d := 1) (by omega) (by omega)
  have hk2 : (k + 1 + 1) % (e : ℤ) = (k + 2) % (e : ℤ) := by ring_nf
  ext z
  simp only [AffinePerm.mul_apply]
  by_cases hz0 : z % (e : ℤ) = k % (e : ℤ)
  · have hz1 : (z + 1) % (e : ℤ) = (k + 1) % (e : ℤ) := emod_add_eq 1 hz0
    have hz2 : (z + 1 + 1) % (e : ℤ) = (k + 2) % (e : ℤ) := by
      simpa [add_assoc] using emod_add_eq 1 hz1
    have l1 : sk z = z + 1 := simpleRefl_apply_of_emod (by omega) hz0
    have l2 : sk1 (z + 1) = z + 1 + 1 := simpleRefl_apply_of_emod (by omega) hz1
    have l3 : sk (z + 1 + 1) = z + 1 + 1 :=
      simpleRefl_apply_of_emod_ne (by omega) (by rw [hz2]; exact hne02) (by rw [hz2]; exact hne12)
    have r1 : sk1 z = z := simpleRefl_apply_of_emod_ne (by omega)
      (by rw [hz0]; exact hne01.symm) (by rw [hz0, hk2]; exact hne02.symm)
    rw [l1, l2, l3, r1, l1, l2]
  · by_cases hz1 : z % (e : ℤ) = (k + 1) % (e : ℤ)
    · have hzm : (z - 1) % (e : ℤ) = k % (e : ℤ) := by simpa using emod_sub_eq 1 hz1
      have hzp : (z + 1) % (e : ℤ) = (k + 2) % (e : ℤ) := by
        simpa [add_assoc] using emod_add_eq 1 hz1
      have l1 : sk z = z - 1 := simpleRefl_apply_of_emod_add_one (by omega) hz1
      have l2 : sk1 (z - 1) = z - 1 := simpleRefl_apply_of_emod_ne (by omega)
        (by rw [hzm]; exact hne01.symm) (by rw [hzm, hk2]; exact hne02.symm)
      have l3 : sk (z - 1) = z - 1 + 1 := simpleRefl_apply_of_emod (by omega) hzm
      have r1 : sk1 z = z + 1 := simpleRefl_apply_of_emod (by omega) hz1
      have r2 : sk (z + 1) = z + 1 := simpleRefl_apply_of_emod_ne (by omega)
        (by rw [hzp]; exact hne02) (by rw [hzp]; exact hne12)
      have r3 : sk1 (z + 1) = z + 1 - 1 :=
        simpleRefl_apply_of_emod_add_one (by omega) (by rw [hk2]; exact hzp)
      rw [l1, l2, l3, r1, r2, r3]; ring
    · by_cases hz2 : z % (e : ℤ) = (k + 2) % (e : ℤ)
      · have hzm1 : (z - 1) % (e : ℤ) = (k + 1) % (e : ℤ) := by
          simpa [show k + 2 - 1 = k + 1 by ring] using emod_sub_eq 1 hz2
        have hzm2 : (z - 1 - 1) % (e : ℤ) = k % (e : ℤ) := by simpa using emod_sub_eq 1 hzm1
        have l1 : sk z = z := simpleRefl_apply_of_emod_ne (by omega) hz0 hz1
        have l2 : sk1 z = z - 1 :=
          simpleRefl_apply_of_emod_add_one (by omega) (by rw [hk2]; exact hz2)
        have l3 : sk (z - 1) = z - 1 - 1 := simpleRefl_apply_of_emod_add_one (by omega) hzm1
        have r3 : sk1 (z - 1 - 1) = z - 1 - 1 := simpleRefl_apply_of_emod_ne (by omega)
          (by rw [hzm2]; exact hne01.symm) (by rw [hzm2, hk2]; exact hne02.symm)
        rw [l1, l2, l3, r3]
      · have h1 : sk z = z := simpleRefl_apply_of_emod_ne (by omega) hz0 hz1
        have h2 : sk1 z = z := simpleRefl_apply_of_emod_ne (by omega) hz1 (by rw [hk2]; exact hz2)
        rw [h1, h2, h1, h2]

private theorem simpleRefl_comm_of_nonadj {e : ℕ} (he : 3 ≤ e) {i j : Fin e} (hij : i ≠ j)
    (hnadj : ¬((i.1 + 1) % e = j.1 ∨ (j.1 + 1) % e = i.1)) :
    AffinePerm.simpleRefl e (i : ℤ) (by omega) * AffinePerm.simpleRefl e (j : ℤ) (by omega) =
      AffinePerm.simpleRefl e (j : ℤ) (by omega) *
        AffinePerm.simpleRefl e (i : ℤ) (by omega) := by
  set si := AffinePerm.simpleRefl e (i : ℤ) (by omega)
  set sj := AffinePerm.simpleRefl e (j : ℤ) (by omega)
  have hi_mod : (i : ℤ) % (e : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
  have hj_mod : (j : ℤ) % (e : ℤ) = (j : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)
  have hne_ij : (i : ℤ) % (e : ℤ) ≠ (j : ℤ) % (e : ℤ) := by
    rw [hi_mod, hj_mod]; intro h; exact hij (Fin.ext (Int.ofNat.inj h))
  have hne_i1_j : ((i : ℤ) + 1) % (e : ℤ) ≠ (j : ℤ) % (e : ℤ) := by
    intro h; apply hnadj; left
    rw [hj_mod] at h
    exact Int.ofNat.inj (by push_cast; exact h : (((i.1 + 1) % e : ℕ) : ℤ) = (j : ℤ))
  have hne_j1_i : ((j : ℤ) + 1) % (e : ℤ) ≠ (i : ℤ) % (e : ℤ) := by
    intro h; apply hnadj; right
    rw [hi_mod] at h
    exact Int.ofNat.inj (by push_cast; exact h : (((j.1 + 1) % e : ℕ) : ℤ) = (i : ℤ))
  have hne_i1_j1 : ((i : ℤ) + 1) % (e : ℤ) ≠ ((j : ℤ) + 1) % (e : ℤ) := by
    intro h; have hsub := emod_sub_eq 1 h; simp only [add_sub_cancel_right] at hsub
    exact hne_ij hsub
  ext z
  simp only [AffinePerm.mul_apply]
  by_cases hzi : z % (e : ℤ) = (i : ℤ) % (e : ℤ)
  · have hzp : (z + 1) % (e : ℤ) = ((i : ℤ) + 1) % (e : ℤ) := emod_add_eq 1 hzi
    have l1 : sj z = z := simpleRefl_apply_of_emod_ne (by omega)
      (by rw [hzi]; exact hne_ij) (by rw [hzi]; exact hne_j1_i.symm)
    have l2 : si z = z + 1 := simpleRefl_apply_of_emod (by omega) hzi
    have r2 : sj (z + 1) = z + 1 := simpleRefl_apply_of_emod_ne (by omega)
      (by rw [hzp]; exact hne_i1_j) (by rw [hzp]; exact hne_i1_j1)
    rw [l1, l2, r2]
  · by_cases hzi1 : z % (e : ℤ) = ((i : ℤ) + 1) % (e : ℤ)
    · have hzm : (z - 1) % (e : ℤ) = (i : ℤ) % (e : ℤ) := by simpa using emod_sub_eq 1 hzi1
      have l1 : sj z = z := simpleRefl_apply_of_emod_ne (by omega)
        (by rw [hzi1]; exact hne_i1_j) (by rw [hzi1]; exact hne_i1_j1)
      have l2 : si z = z - 1 := simpleRefl_apply_of_emod_add_one (by omega) hzi1
      have r2 : sj (z - 1) = z - 1 := simpleRefl_apply_of_emod_ne (by omega)
        (by rw [hzm]; exact hne_ij) (by rw [hzm]; exact hne_j1_i.symm)
      rw [l1, l2, r2]
    · by_cases hzj : z % (e : ℤ) = (j : ℤ) % (e : ℤ)
      · have hzp : (z + 1) % (e : ℤ) = ((j : ℤ) + 1) % (e : ℤ) := emod_add_eq 1 hzj
        have l1 : sj z = z + 1 := simpleRefl_apply_of_emod (by omega) hzj
        have l2 : si (z + 1) = z + 1 := simpleRefl_apply_of_emod_ne (by omega)
          (by rw [hzp]; exact hne_j1_i) (by rw [hzp]; exact hne_i1_j1.symm)
        have r1 : si z = z := simpleRefl_apply_of_emod_ne (by omega) hzi hzi1
        rw [l1, l2, r1, l1]
      · by_cases hzj1 : z % (e : ℤ) = ((j : ℤ) + 1) % (e : ℤ)
        · have hzm : (z - 1) % (e : ℤ) = (j : ℤ) % (e : ℤ) := by simpa using emod_sub_eq 1 hzj1
          have l1 : sj z = z - 1 := simpleRefl_apply_of_emod_add_one (by omega) hzj1
          have l2 : si (z - 1) = z - 1 := simpleRefl_apply_of_emod_ne (by omega)
            (by rw [hzm]; exact hne_ij.symm) (by rw [hzm]; exact hne_i1_j.symm)
          have r1 : si z = z := simpleRefl_apply_of_emod_ne (by omega) hzi hzi1
          rw [l1, l2, r1, l1]
        · have h1 : sj z = z := simpleRefl_apply_of_emod_ne (by omega) hzj hzj1
          have h2 : si z = z := simpleRefl_apply_of_emod_ne (by omega) hzi hzi1
          rw [h1, h2, h1]

private theorem orderOf_affSimple_mul_symm {e : ℕ} [NeZero e] (he : 2 ≤ e) (i j : Fin e) :
    orderOf (affSimple e he j * affSimple e he i) =
      orderOf (affSimple e he i * affSimple e he j) := by
  have hinv : (affSimple e he i * affSimple e he j)⁻¹ =
      affSimple e he j * affSimple e he i := by
    rw [mul_inv_rev, affSimple_inv, affSimple_inv]
  rw [← hinv, orderOf_inv]

/-- The product of two simple reflections `affSimple e he i * affSimple e he j` has order equal
to the `(i, j)` entry of `affineCoxeterMatrix e`. -/
theorem orderOf_affSimple_mul {e : ℕ} [NeZero e] (he : 2 ≤ e) (i j : Fin e) :
    orderOf (affSimple e he i * affSimple e he j) = affineCoxeterMatrix e i j := by
  rw [affineCoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  simp only [hij, ↓reduceIte]
  have hne : affSimple e he i * affSimple e he j ≠ 1 := by
    intro h
    have h1 : affSimple e he i = affSimple e he j := by
      have := mul_eq_one_iff_eq_inv.mp h
      rwa [affSimple_inv] at this
    exact hij (affSimple_injective e he h1)
  by_cases he2 : e = 2
  · simp only [he2, ↓reduceIte]
    subst he2
    have hord01 : orderOf (affSimple 2 (by omega) 0 * affSimple 2 (by omega) 1) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro m hm hpow
      have hcoe : ((AffinePerm.simpleRefl 2 0 (by omega) *
          AffinePerm.simpleRefl 2 1 (by omega)) ^ m) 0 = 0 := by
        have hval := congrArg (fun w : ↥(affineSymmSubgroup 2) ↦ (w : AffinePerm 2) 0) hpow
        simpa [coe_affSimple, AffinePerm.one_apply] using hval
      rw [simpleRefl_pow_two_zero] at hcoe
      omega
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hord01
    · rw [orderOf_affSimple_mul_symm]; exact hord01
    · exact absurd rfl hij
  · simp only [he2, ↓reduceIte]
    have he3 : 3 ≤ e := by omega
    by_cases hadj : (i.1 + 1) % e = j.1 ∨ (j.1 + 1) % e = i.1
    · simp only [hadj, ↓reduceIte]
      have hcube : ∀ a b : Fin e, (a.1 + 1) % e = b.1 →
          (affSimple e he a * affSimple e he b) ^ 3 = 1 := by
        intro a b hab
        apply Subtype.ext
        have hsb : AffinePerm.simpleRefl e (b : ℤ) (by omega) =
            AffinePerm.simpleRefl e ((a : ℤ) + 1) (by omega) := by
          apply simpleRefl_congr_emod
          have : ((a.1 + 1 : ℕ) : ℤ) % (e : ℤ) = (b : ℤ) % (e : ℤ) := by
            have hb : (b : ℤ) % (e : ℤ) = (b : ℤ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr b.isLt)
            rw [hb]; exact_mod_cast hab
          simpa [Nat.cast_add] using this.symm
        have hbr := simpleRefl_braid he3 (a : ℤ)
        rw [← hsb] at hbr
        set sa := AffinePerm.simpleRefl e (a : ℤ) (by omega)
        set sb := AffinePerm.simpleRefl e (b : ℤ) (by omega)
        have hsa : sa * sa = 1 := by rw [← sq, AffinePerm.simpleRefl_sq]
        have hsb2 : sb * sb = 1 := by rw [← sq, AffinePerm.simpleRefl_sq]
        have hpow : (sa * sb) ^ 3 = 1 := by
          calc (sa * sb) ^ 3
              = (sa * sb * sa) * (sb * sa * sb) := by
                simp only [pow_succ, pow_zero, one_mul, mul_assoc]
            _ = (sa * sb * sa) * (sa * sb * sa) := by rw [hbr]
            _ = sa * (sb * ((sa * sa) * sb)) * sa := by simp only [mul_assoc]
            _ = sa * (sb * sb) * sa := by rw [hsa, one_mul]
            _ = sa * sa := by rw [hsb2, mul_one]
            _ = 1 := hsa
        simpa [coe_affSimple, sa, sb] using hpow
      rcases hadj with h1 | h2
      · exact orderOf_eq_prime (hcube i j h1) hne
      · rw [← orderOf_affSimple_mul_symm]
        have hne' : affSimple e he j * affSimple e he i ≠ 1 := by
          intro h
          have : affSimple e he j = affSimple e he i := by
            have := mul_eq_one_iff_eq_inv.mp h
            rwa [affSimple_inv] at this
          exact hij (affSimple_injective e he this).symm
        exact orderOf_eq_prime (hcube j i h2) hne'
    · simp only [hadj, ↓reduceIte]
      have hsq : (affSimple e he i * affSimple e he j) ^ 2 = 1 := by
        apply Subtype.ext
        have hcomm := simpleRefl_comm_of_nonadj he3 hij hadj
        set sa := AffinePerm.simpleRefl e (i : ℤ) (by omega)
        set sb := AffinePerm.simpleRefl e (j : ℤ) (by omega)
        have hsa : sa * sa = 1 := by rw [← sq, AffinePerm.simpleRefl_sq]
        have hsb : sb * sb = 1 := by rw [← sq, AffinePerm.simpleRefl_sq]
        have hpow : (sa * sb) ^ 2 = 1 := by
          calc (sa * sb) ^ 2 = sa * sb * sa * sb := by rw [sq, ← mul_assoc]
            _ = sa * (sa * sb) * sb := by rw [mul_assoc sa sb sa, ← hcomm]
            _ = (sa * sa) * (sb * sb) := by simp only [mul_assoc]
            _ = 1 := by rw [hsa, hsb, mul_one]
        simpa [coe_affSimple, sa, sb] using hpow
      exact orderOf_eq_prime hsq hne

end AffineCoxeterMatrixAndOrders

section AffineInversionLength

/-- The affine inversion set of an extended affine permutation `w : AffinePerm e`, consisting of
pairs `(i, j) ∈ Fin e × ℤ` with `(i : ℤ) < j` and `w j < w (i : ℤ)`. -/
def affInvSet (e : ℕ) (w : AffinePerm e) : Set (Fin e × ℤ) :=
  {p | (p.1 : ℤ) < p.2 ∧ w p.2 < w (p.1 : ℤ)}

/-- Definitional unfolding of `affInvSet`. -/
theorem affInvSet_def (e : ℕ) (w : AffinePerm e) :
    affInvSet e w = {p | (p.1 : ℤ) < p.2 ∧ w p.2 < w (p.1 : ℤ)} := by
  rfl

/-- Membership characterization for `affInvSet`. -/
@[simp]
theorem mem_affInvSet_iff (e : ℕ) (w : AffinePerm e) (p : Fin e × ℤ) :
    p ∈ affInvSet e w ↔ (p.1 : ℤ) < p.2 ∧ w p.2 < w (p.1 : ℤ) := by
  rfl

/-- The affine inversion set of any extended affine permutation `w : AffinePerm e` is finite. -/
theorem affInvSet_finite {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) :
    (affInvSet e w).Finite := by
  have hepos : (0 : ℤ) < (e : ℤ) := by omega
  let M : ℤ := ∑ r : Fin e, |w (r : ℤ)|
  have hleM : ∀ r : Fin e, |w (r : ℤ)| ≤ M := fun r ↦
    Finset.single_le_sum (f := fun j : Fin e ↦ |w (j : ℤ)|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ r)
  refine ((Set.finite_univ : (Set.univ : Set (Fin e)).Finite).prod
    (Set.finite_Icc (0 : ℤ) ((e : ℤ) + 2 * M))).subset ?_
  intro p hp
  rw [mem_affInvSet_iff] at hp
  refine ⟨Set.mem_univ p.1, ?_, ?_⟩
  · have : (0 : ℤ) ≤ (p.1 : ℤ) := Nat.cast_nonneg _
    omega
  · have hr_lt : (p.2 % (e : ℤ)).toNat < e := by
      have h0 := Int.emod_nonneg p.2 hepos.ne'
      have h1 := Int.emod_lt_of_pos p.2 hepos
      omega
    let r : Fin e := ⟨(p.2 % (e : ℤ)).toNat, hr_lt⟩
    have hr_val : (r : ℤ) = p.2 % (e : ℤ) := by
      change ((p.2 % (e : ℤ)).toNat : ℤ) = p.2 % (e : ℤ)
      exact Int.toNat_of_nonneg (Int.emod_nonneg p.2 hepos.ne')
    have hp2 : p.2 = (r : ℤ) + (p.2 / (e : ℤ)) * (e : ℤ) := by
      rw [hr_val, mul_comm _ (e : ℤ), Int.emod_add_mul_ediv]
    have hwb : w p.2 = w (r : ℤ) + (p.2 / (e : ℤ)) * (e : ℤ) := by
      conv_lhs => rw [hp2]
      exact w.apply_add_zsmul (r : ℤ) (p.2 / (e : ℤ))
    have h1 := abs_le.mp (hleM r)
    have h2 := abs_le.mp (hleM p.1)
    have hr_bound : (r : ℤ) < (e : ℤ) := Nat.cast_lt.mpr r.isLt
    linarith

/-- The affine inversion length of `w : AffinePerm e`, defined as the cardinality of its affine
inversion set `affInvSet e w`. -/
noncomputable def affLength (e : ℕ) (w : AffinePerm e) : ℕ :=
  (affInvSet e w).ncard

/-- Definitional unfolding of `affLength`. -/
theorem affLength_def (e : ℕ) (w : AffinePerm e) :
    affLength e w = (affInvSet e w).ncard := by
  rfl

/-- The identity affine permutation has empty inversion set. -/
@[simp]
theorem affInvSet_one (e : ℕ) : affInvSet e 1 = ∅ := by
  ext p
  simp only [mem_affInvSet_iff, AffinePerm.one_apply, Set.mem_empty_iff_false, iff_false]
  omega

/-- The identity affine permutation has affine length `0`. -/
@[simp]
theorem affLength_one (e : ℕ) : affLength e 1 = 0 := by
  rw [affLength_def, affInvSet_one, Set.ncard_empty]

private theorem simpleRefl_lt_iff {e : ℕ} (he : 2 ≤ e) (k : Fin e) {x y : ℤ} (hxy : x < y) :
    AffinePerm.simpleRefl e (k : ℤ) (by omega) y <
        AffinePerm.simpleRefl e (k : ℤ) (by omega) x ↔
      ∃ m : ℤ, x = (k : ℤ) + m * (e : ℤ) ∧ y = (k : ℤ) + 1 + m * (e : ℤ) := by
  have hk_mod : (k : ℤ) % (e : ℤ) = (k : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr k.isLt)
  constructor
  · intro hlt
    have hx_le : AffinePerm.simpleRefl e (k : ℤ) (by omega) x ≤ x + 1 := by
      rw [AffinePerm.simpleRefl_def]; split_ifs <;> omega
    have hy_ge : y - 1 ≤ AffinePerm.simpleRefl e (k : ℤ) (by omega) y := by
      rw [AffinePerm.simpleRefl_def]; split_ifs <;> omega
    have hyx : y = x + 1 := by omega
    have hsx : AffinePerm.simpleRefl e (k : ℤ) (by omega) x = x + 1 := by omega
    rw [AffinePerm.simpleRefl_def] at hsx
    have hxmod : x % (e : ℤ) = (k : ℤ) % (e : ℤ) := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsx
      split_ifs at hsx <;> omega
    refine ⟨x / (e : ℤ), ?_, ?_⟩
    · rw [← hk_mod, ← hxmod, mul_comm _ (e : ℤ), Int.emod_add_mul_ediv]
    · rw [hyx, ← hk_mod, ← hxmod]
      have := Int.emod_add_mul_ediv x (e : ℤ)
      linarith
  · rintro ⟨m, rfl, rfl⟩
    rw [AffinePerm.simpleRefl_apply_add_mul, AffinePerm.simpleRefl_apply_add_one_add_mul]
    omega

private def shiftSwap (e : ℕ) (he : 2 ≤ e) (k : Fin e) (p : Fin e × ℤ) : Fin e × ℤ :=
  let s := AffinePerm.simpleRefl e (k : ℤ) (by omega)
  let x := s (p.1 : ℤ)
  (⟨(x % (e : ℤ)).toNat, by
      have hepos : (0 : ℤ) < (e : ℤ) := by omega
      have h0 := Int.emod_nonneg x hepos.ne'
      have h1 := Int.emod_lt_of_pos x hepos
      omega⟩,
    s p.2 - (x / (e : ℤ)) * (e : ℤ))

private theorem shiftSwap_fst_val (e : ℕ) (he : 2 ≤ e) (k : Fin e) (p : Fin e × ℤ) :
    ((shiftSwap e he k p).1 : ℤ) =
      AffinePerm.simpleRefl e (k : ℤ) (by omega) (p.1 : ℤ) -
        (AffinePerm.simpleRefl e (k : ℤ) (by omega) (p.1 : ℤ) / (e : ℤ)) * (e : ℤ) := by
  have hepos : (0 : ℤ) < (e : ℤ) := by omega
  set x := AffinePerm.simpleRefl e (k : ℤ) (by omega) (p.1 : ℤ)
  change ((x % (e : ℤ)).toNat : ℤ) = x - (x / (e : ℤ)) * (e : ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x hepos.ne')]
  have := Int.emod_add_mul_ediv x (e : ℤ)
  linarith

private theorem shiftSwap_snd (e : ℕ) (he : 2 ≤ e) (k : Fin e) (p : Fin e × ℤ) :
    (shiftSwap e he k p).2 =
      AffinePerm.simpleRefl e (k : ℤ) (by omega) p.2 -
        (AffinePerm.simpleRefl e (k : ℤ) (by omega) (p.1 : ℤ) / (e : ℤ)) * (e : ℤ) := by
  rfl

private theorem shiftSwap_involutive (e : ℕ) (he : 2 ≤ e) (k : Fin e) :
    Function.Involutive (shiftSwap e he k) := by
  intro p
  set s := AffinePerm.simpleRefl e (k : ℤ) (by omega)
  set q := s (p.1 : ℤ) / (e : ℤ)
  have hss : ∀ z : ℤ, s (s z) = z := fun z ↦ by
    have := congrArg (fun u : AffinePerm e ↦ u z) (AffinePerm.simpleRefl_sq e (k : ℤ) (by omega))
    simpa [sq, AffinePerm.mul_apply, AffinePerm.one_apply] using this
  have hfst : ((shiftSwap e he k p).1 : ℤ) = s (p.1 : ℤ) - q * (e : ℤ) :=
    shiftSwap_fst_val e he k p
  have hsnd : (shiftSwap e he k p).2 = s p.2 - q * (e : ℤ) :=
    shiftSwap_snd e he k p
  have hs_fst : s ((shiftSwap e he k p).1 : ℤ) = (p.1 : ℤ) - q * (e : ℤ) := by
    rw [hfst, sub_eq_add_neg, ← neg_mul, s.apply_add_zsmul, hss]
    ring
  have hs_snd : s (shiftSwap e he k p).2 = p.2 - q * (e : ℤ) := by
    rw [hsnd, sub_eq_add_neg, ← neg_mul, s.apply_add_zsmul, hss]
    ring
  have hq' : ((p.1 : ℤ) - q * (e : ℤ)) / (e : ℤ) = -q := by
    rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right _ _ (by omega : (e : ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr p.1.isLt), zero_add]
  apply Prod.ext
  · apply Fin.ext
    rw [← Int.ofNat_inj, shiftSwap_fst_val, hs_fst, hq']
    ring
  · rw [shiftSwap_snd, hs_snd, hs_fst, hq']
    ring

private theorem mem_affInvSet_shiftSwap_iff {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) (k : Fin e)
    (p : Fin e × ℤ) :
    shiftSwap e he k p ∈ affInvSet e (w * AffinePerm.simpleRefl e (k : ℤ) (by omega)) \
        {(k, (k : ℤ) + 1)} ↔
      p ∈ affInvSet e w \ {(k, (k : ℤ) + 1)} := by
  set s := AffinePerm.simpleRefl e (k : ℤ) (by omega)
  have hstep : ∀ (u : AffinePerm e) (r : Fin e × ℤ),
      r ∈ affInvSet e u \ {(k, (k : ℤ) + 1)} →
        shiftSwap e he k r ∈ affInvSet e (u * s) \ {(k, (k : ℤ) + 1)} := by
    intro u r hr
    rcases hr with ⟨⟨hrlt, hru⟩, hrne⟩
    set q := s (r.1 : ℤ) / (e : ℤ)
    have hss : ∀ z : ℤ, s (s z) = z := fun z ↦ by
      have := congrArg (fun v : AffinePerm e ↦ v z)
        (AffinePerm.simpleRefl_sq e (k : ℤ) (by omega))
      simpa [sq, AffinePerm.mul_apply, AffinePerm.one_apply] using this
    have hfst : ((shiftSwap e he k r).1 : ℤ) = s (r.1 : ℤ) - q * (e : ℤ) :=
      shiftSwap_fst_val e he k r
    have hsnd : (shiftSwap e he k r).2 = s r.2 - q * (e : ℤ) :=
      shiftSwap_snd e he k r
    have hlt_s : s (r.1 : ℤ) < s r.2 := by
      rcases lt_or_gt_of_ne ((s : Equiv.Perm ℤ).injective.ne (ne_of_lt hrlt)) with h | h
      · exact h
      · exfalso
        obtain ⟨m, hm1, hm2⟩ := (simpleRefl_lt_iff he k hrlt).mp h
        have hr1_0 : (0 : ℤ) ≤ (r.1 : ℤ) := Nat.cast_nonneg _
        have hk_0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg _
        have hr1_lt : (r.1 : ℤ) < (e : ℤ) := Nat.cast_lt.mpr r.1.isLt
        have hk_lt : (k : ℤ) < (e : ℤ) := Nat.cast_lt.mpr k.isLt
        have hm0 : m = 0 := by nlinarith
        subst hm0
        apply hrne
        rw [Set.mem_singleton_iff]
        apply Prod.ext
        · apply Fin.ext
          exact Int.ofNat.inj (by dsimp; linarith)
        · dsimp; linarith
    have hfst_lt : ((shiftSwap e he k r).1 : ℤ) < (shiftSwap e he k r).2 := by
      rw [hfst, hsnd]; linarith
    have hu_fst : (u * s) ((shiftSwap e he k r).1 : ℤ) = u (r.1 : ℤ) - q * (e : ℤ) := by
      rw [AffinePerm.mul_apply, hfst, sub_eq_add_neg, ← neg_mul, s.apply_add_zsmul, hss,
        u.apply_add_zsmul]
      ring
    have hu_snd : (u * s) (shiftSwap e he k r).2 = u r.2 - q * (e : ℤ) := by
      rw [AffinePerm.mul_apply, hsnd, sub_eq_add_neg, ← neg_mul, s.apply_add_zsmul, hss,
        u.apply_add_zsmul]
      ring
    refine ⟨⟨hfst_lt, by rw [hu_fst, hu_snd]; linarith⟩, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have hback := congrArg (shiftSwap e he k) heq
    rw [shiftSwap_involutive e he k r] at hback
    have hback_fst : ((shiftSwap e he k (k, (k : ℤ) + 1)).1 : ℤ) =
        (k : ℤ) + 1 - (((k : ℤ) + 1) / (e : ℤ)) * (e : ℤ) := by
      rw [shiftSwap_fst_val]; simp
    have hback_snd : (shiftSwap e he k (k, (k : ℤ) + 1)).2 =
        (k : ℤ) - (((k : ℤ) + 1) / (e : ℤ)) * (e : ℤ) := by
      rw [shiftSwap_snd]; simp
    rw [hback] at hrlt
    linarith
  constructor
  · intro h
    have hback := hstep (w * s) (shiftSwap e he k p) h
    have hws : (w * s) * s = w := by
      rw [mul_assoc, ← sq, AffinePerm.simpleRefl_sq, mul_one]
    rwa [hws, shiftSwap_involutive e he k p] at hback
  · exact hstep w p

private theorem ncard_affInvSet_sdiff_eq {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) (k : Fin e) :
    (affInvSet e (w * AffinePerm.simpleRefl e (k : ℤ) (by omega)) \ {(k, (k : ℤ) + 1)}).ncard =
      (affInvSet e w \ {(k, (k : ℤ) + 1)}).ncard := by
  refine Set.ncard_congr (fun p _ ↦ shiftSwap e he k p) ?_ ?_ ?_
  · intro p hp
    have h := (mem_affInvSet_shiftSwap_iff he w k (shiftSwap e he k p)).mp
    rw [shiftSwap_involutive e he k p] at h
    exact h hp
  · intro p₁ p₂ _ _ h
    exact (shiftSwap_involutive e he k).injective h
  · intro q hq
    exact ⟨shiftSwap e he k q, (mem_affInvSet_shiftSwap_iff he w k q).mpr hq,
      shiftSwap_involutive e he k q⟩

/-- Multiplying on the right by `simpleRefl e k` decreases `affLength` by `1` when
`w (k + 1) < w k`. -/
theorem affLength_mul_simpleRefl_lt {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) (k : Fin e)
    (h : w ((k : ℤ) + 1) < w (k : ℤ)) :
    affLength e (w * AffinePerm.simpleRefl e (k : ℤ) (by omega)) + 1 = affLength e w := by
  set s := AffinePerm.simpleRefl e (k : ℤ) (by omega)
  set p₀ : Fin e × ℤ := (k, (k : ℤ) + 1)
  have hmem : p₀ ∈ affInvSet e w := ⟨by dsimp [p₀]; omega, h⟩
  have hnotmem : p₀ ∉ affInvSet e (w * s) := by
    intro h'
    rw [mem_affInvSet_iff] at h'
    have hlt : (w * s) ((k : ℤ) + 1) < (w * s) (k : ℤ) := h'.2
    rw [AffinePerm.mul_apply, AffinePerm.mul_apply, AffinePerm.simpleRefl_apply_add_one,
      AffinePerm.simpleRefl_apply_self] at hlt
    omega
  have hsdiff_ws : affInvSet e (w * s) \ {p₀} = affInvSet e (w * s) :=
    Set.sdiff_singleton_eq_self hnotmem
  have hnc := ncard_affInvSet_sdiff_eq he w k
  rw [show ({(k, (k : ℤ) + 1)} : Set (Fin e × ℤ)) = {p₀} from rfl, hsdiff_ws] at hnc
  rw [affLength_def, affLength_def, hnc,
    Set.ncard_sdiff_singleton_add_one hmem (affInvSet_finite he w)]

/-- Multiplying on the right by `simpleRefl e k` increases `affLength` by `1` when
`w k < w (k + 1)`. -/
theorem affLength_mul_simpleRefl_gt {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) (k : Fin e)
    (h : w (k : ℤ) < w ((k : ℤ) + 1)) :
    affLength e (w * AffinePerm.simpleRefl e (k : ℤ) (by omega)) = affLength e w + 1 := by
  set s := AffinePerm.simpleRefl e (k : ℤ) (by omega)
  have hlt : (w * s) ((k : ℤ) + 1) < (w * s) (k : ℤ) := by
    rw [AffinePerm.mul_apply, AffinePerm.mul_apply, AffinePerm.simpleRefl_apply_add_one,
      AffinePerm.simpleRefl_apply_self]
    exact h
  have hdec := affLength_mul_simpleRefl_lt he (w * s) k hlt
  have hws : (w * s) * s = w := by
    rw [mul_assoc, ← sq, AffinePerm.simpleRefl_sq, mul_one]
  rw [hws] at hdec
  exact hdec.symm

/-- Right multiplication by a simple reflection increases `affLength` by at most `1`. -/
theorem affLength_mul_simpleRefl_le {e : ℕ} (he : 2 ≤ e) (w : AffinePerm e) (k : Fin e) :
    affLength e (w * AffinePerm.simpleRefl e (k : ℤ) (by omega)) ≤ affLength e w + 1 := by
  rcases lt_or_gt_of_ne ((w : Equiv.Perm ℤ).injective.ne (by omega : (k : ℤ) + 1 ≠ (k : ℤ))) with
    h | h
  · have := affLength_mul_simpleRefl_lt he w k h
    omega
  · rw [affLength_mul_simpleRefl_gt he w k h]

/-- The affine inversion length of a word product is bounded above by the word length. -/
theorem affLength_wordProd_le {e : ℕ} [NeZero e] (he : 2 ≤ e) (ω : List (Fin e)) :
    affLength e (((ω.map (affSimple e he)).prod : ↥(affineSymmSubgroup e)) : AffinePerm e) ≤
      ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω k ih =>
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Subgroup.coe_mul, coe_affSimple, List.length_append, List.length_singleton]
    exact (affLength_mul_simpleRefl_le he _ k).trans (Nat.add_le_add_right ih 1)

private theorem eq_one_of_forall_lt {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e))
    (h : ∀ k : Fin e, (w : AffinePerm e) (k : ℤ) < (w : AffinePerm e) ((k : ℤ) + 1)) :
    w = 1 := by
  have hinc : ∀ b : ℕ, b ≤ e → ∀ a : ℕ, a ≤ b →
      (w : AffinePerm e) (a : ℤ) + ((b - a : ℕ) : ℤ) ≤ (w : AffinePerm e) (b : ℤ) := by
    intro b
    induction b with
    | zero =>
      intro _ a ha
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      intro hb a ha
      by_cases hab : a = b + 1
      · subst hab; simp
      · have hab' : a ≤ b := by omega
        have hstep := h ⟨b, by omega⟩
        have hih := ih (by omega) a hab'
        have hcast : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; ring
        have hsub : ((b + 1 - a : ℕ) : ℤ) = ((b - a : ℕ) : ℤ) + 1 := by omega
        rw [hcast, hsub]
        linarith
  have hfin : ∀ j : Fin e, (w : AffinePerm e) (j : ℤ) = (w : AffinePerm e) 0 + (j : ℤ) := by
    intro j
    have h1 := hinc j.1 j.isLt.le 0 (Nat.zero_le _)
    have h2 := hinc e le_rfl j.1 j.isLt.le
    have hwe : (w : AffinePerm e) (e : ℤ) = (w : AffinePerm e) 0 + (e : ℤ) := by
      simpa using (w : AffinePerm e).apply_add_nat 0
    have hsub1 : ((j.1 - 0 : ℕ) : ℤ) = (j : ℤ) := by omega
    have hsub2 : ((e - j.1 : ℕ) : ℤ) = (e : ℤ) - (j : ℤ) := by omega
    rw [hsub1, Nat.cast_zero] at h1
    rw [hsub2, hwe] at h2
    linarith
  have hsum := (mem_affineSymmSubgroup_iff_sum_sub (w := (w : AffinePerm e))).mp w.2
  have hsum' : ∑ j : Fin e, ((w : AffinePerm e) (j : ℤ) - (j : ℤ)) =
      (e : ℤ) * (w : AffinePerm e) 0 := by
    have hterm : ∀ j : Fin e, (w : AffinePerm e) (j : ℤ) - (j : ℤ) = (w : AffinePerm e) 0 := by
      intro j; rw [hfin j]; ring
    simp [hterm]
  rw [hsum'] at hsum
  have hw0 : (w : AffinePerm e) 0 = 0 := by
    have he0 : (e : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
    exact (mul_eq_zero.mp hsum).resolve_left he0
  apply Subtype.ext
  apply AffinePerm.ext_fin
  intro j
  rw [hfin j, hw0, zero_add, Subgroup.coe_one, AffinePerm.one_apply]

/-- Every element `w` of `↥(affineSymmSubgroup e)` can be written as a product of
`affLength e (w : AffinePerm e)` simple reflections `affSimple e he`. -/
theorem exists_word_of_affLength {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) :
    ∃ ω : List (Fin e),
      (ω.map (affSimple e he)).prod = w ∧ ω.length = affLength e (w : AffinePerm e) := by
  suffices h : ∀ n : ℕ, ∀ u : ↥(affineSymmSubgroup e),
      affLength e (u : AffinePerm e) = n →
      ∃ ω : List (Fin e), (ω.map (affSimple e he)).prod = u ∧ ω.length = n from
    h (affLength e (w : AffinePerm e)) w rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hall : ∀ k : Fin e,
        (u : AffinePerm e) (k : ℤ) < (u : AffinePerm e) ((k : ℤ) + 1) := by
      intro k
      rcases lt_or_gt_of_ne
        (((u : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega : (k : ℤ) ≠ (k : ℤ) + 1))
        with hlt | hgt
      · exact hlt
      · exfalso
        have hdec := affLength_mul_simpleRefl_lt he (u : AffinePerm e) k hgt
        omega
    refine ⟨[], ?_, rfl⟩
    simp [eq_one_of_forall_lt u hall]
  | succ n ih =>
    intro u hu
    have hex : ∃ k : Fin e,
        (u : AffinePerm e) ((k : ℤ) + 1) < (u : AffinePerm e) (k : ℤ) := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ k : Fin e,
          (u : AffinePerm e) (k : ℤ) < (u : AffinePerm e) ((k : ℤ) + 1) := by
        intro k
        have hne : (u : AffinePerm e) (k : ℤ) ≠ (u : AffinePerm e) ((k : ℤ) + 1) :=
          ((u : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega)
        exact lt_of_le_of_ne (hall k) hne
      have hu1 := eq_one_of_forall_lt u hstrict
      rw [hu1, Subgroup.coe_one, affLength_one] at hu
      omega
    obtain ⟨k, hk⟩ := hex
    have hdec := affLength_mul_simpleRefl_lt he (u : AffinePerm e) k hk
    have hlen : affLength e ((u * affSimple e he k : ↥(affineSymmSubgroup e)) : AffinePerm e) =
        n := by
      rw [Subgroup.coe_mul, coe_affSimple]; omega
    obtain ⟨ω, hω, hωlen⟩ := ih (u * affSimple e he k) hlen
    refine ⟨ω ++ [k], ?_, ?_⟩
    · simp [hω, mul_assoc]
    · simp [hωlen]

end AffineInversionLength

section ExchangeAndCoxeterSystem

private theorem mul_simpleRefl_eq_simpleRefl_mul {e : ℕ} (he : 2 ≤ e) (τ : AffinePerm e)
    (a k : Fin e) (m : ℤ) (h1 : τ (k : ℤ) = (a : ℤ) + m * (e : ℤ))
    (h2 : τ ((k : ℤ) + 1) = (a : ℤ) + 1 + m * (e : ℤ)) :
    τ * AffinePerm.simpleRefl e (k : ℤ) (by omega) =
      AffinePerm.simpleRefl e (a : ℤ) (by omega) * τ := by
  have hk_mod : (k : ℤ) % (e : ℤ) = (k : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr k.isLt)
  have ha_mod : (a : ℤ) % (e : ℤ) = (a : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr a.isLt)
  ext z
  simp only [AffinePerm.mul_apply]
  by_cases hzk : z % (e : ℤ) = (k : ℤ) % (e : ℤ)
  · have hz : z = (k : ℤ) + (z / (e : ℤ)) * (e : ℤ) := by
      rw [← hk_mod, ← hzk, mul_comm _ (e : ℤ), Int.emod_add_mul_ediv]
    rw [hz, AffinePerm.simpleRefl_apply_add_mul, τ.apply_add_zsmul, τ.apply_add_zsmul, h1, h2]
    have hsum : (a : ℤ) + m * (e : ℤ) + (z / (e : ℤ)) * (e : ℤ) =
        (a : ℤ) + (m + z / (e : ℤ)) * (e : ℤ) := by ring
    rw [hsum, AffinePerm.simpleRefl_apply_add_mul]
    ring
  · by_cases hzk1 : z % (e : ℤ) = ((k : ℤ) + 1) % (e : ℤ)
    · have hdvd : (e : ℤ) ∣ z - ((k : ℤ) + 1) := dvd_sub_of_emod_eq hzk1
      set r := (z - ((k : ℤ) + 1)) / (e : ℤ)
      have hz : z = (k : ℤ) + 1 + r * (e : ℤ) := by
        have := Int.ediv_mul_cancel hdvd; linarith
      rw [hz, AffinePerm.simpleRefl_apply_add_one_add_mul, τ.apply_add_zsmul, τ.apply_add_zsmul,
        h1, h2]
      have hsum : (a : ℤ) + 1 + m * (e : ℤ) + r * (e : ℤ) =
          (a : ℤ) + 1 + (m + r) * (e : ℤ) := by ring
      rw [hsum, AffinePerm.simpleRefl_apply_add_one_add_mul]
      ring
    · have hsk : AffinePerm.simpleRefl e (k : ℤ) (by omega) z = z :=
        simpleRefl_apply_of_emod_ne (by omega) hzk hzk1
      have hza : τ z % (e : ℤ) ≠ (a : ℤ) % (e : ℤ) := by
        intro heq
        have htz : τ z = (a : ℤ) + (τ z / (e : ℤ)) * (e : ℤ) := by
          rw [← ha_mod, ← heq, mul_comm _ (e : ℤ), Int.emod_add_mul_ediv]
        have htz' : τ z = τ ((k : ℤ) + (τ z / (e : ℤ) - m) * (e : ℤ)) := by
          rw [τ.apply_add_zsmul, h1]; linarith
        have hzeq := (τ : Equiv.Perm ℤ).injective htz'
        apply hzk
        rw [hzeq, Int.add_mul_emod_self_right]
      have hza1 : τ z % (e : ℤ) ≠ ((a : ℤ) + 1) % (e : ℤ) := by
        intro heq
        have hdvd : (e : ℤ) ∣ τ z - ((a : ℤ) + 1) := dvd_sub_of_emod_eq heq
        set r := (τ z - ((a : ℤ) + 1)) / (e : ℤ)
        have htz : τ z = (a : ℤ) + 1 + r * (e : ℤ) := by
          have := Int.ediv_mul_cancel hdvd; linarith
        have htz' : τ z = τ ((k : ℤ) + 1 + (r - m) * (e : ℤ)) := by
          rw [τ.apply_add_zsmul, h2]; linarith
        have hzeq := (τ : Equiv.Perm ℤ).injective htz'
        apply hzk1
        rw [hzeq, Int.add_mul_emod_self_right]
      rw [hsk, simpleRefl_apply_of_emod_ne (by omega) hza hza1]

/-- **Exchange lemma for the affine symmetric group.** If the product of a word `ω` in the simple
reflections reverses the order of `k` and `k + 1`, then deleting some letter of `ω` spells the
product multiplied on the right by `affSimple e he k`. -/
theorem exists_prod_eraseIdx_eq_mul_affSimple {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (ω : List (Fin e)) {k : Fin e}
    (h : (((ω.map (affSimple e he)).prod : ↥(affineSymmSubgroup e)) : AffinePerm e)
        ((k : ℤ) + 1) <
      (((ω.map (affSimple e he)).prod : ↥(affineSymmSubgroup e)) : AffinePerm e) (k : ℤ)) :
    ∃ j < ω.length,
      ((ω.eraseIdx j).map (affSimple e he)).prod =
        (ω.map (affSimple e he)).prod * affSimple e he k := by
  induction ω with
  | nil =>
    rw [List.map_nil, List.prod_nil, Subgroup.coe_one, AffinePerm.one_apply,
      AffinePerm.one_apply] at h
    omega
  | cons a ω ih =>
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, coe_affSimple, AffinePerm.mul_apply,
      AffinePerm.mul_apply] at h
    set τ := (ω.map (affSimple e he)).prod
    rcases lt_or_gt_of_ne
      (((τ : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega : (k : ℤ) + 1 ≠ (k : ℤ)))
      with hτ | hlt
    · obtain ⟨j, hj, heq⟩ := ih hτ
      refine ⟨j + 1, by simpa using hj, ?_⟩
      simp [heq, τ, mul_assoc]
    · obtain ⟨m, hm1, hm2⟩ := (simpleRefl_lt_iff he a hlt).mp h
      have hcomm : τ * affSimple e he k = affSimple e he a * τ := by
        apply Subtype.ext
        exact mul_simpleRefl_eq_simpleRefl_mul he (τ : AffinePerm e) a k m hm1 hm2
      refine ⟨0, by simp, ?_⟩
      simp only [List.eraseIdx_cons_zero, List.map_cons, List.prod_cons]
      rw [mul_assoc, hcomm, ← mul_assoc, affSimple_mul_self, one_mul]

private noncomputable def toAffSymm (e : ℕ) [NeZero e] (he : 2 ≤ e) :
    (affineCoxeterMatrix e).Group →* ↥(affineSymmSubgroup e) :=
  (affineCoxeterMatrix e).toCoxeterSystem.lift
    ⟨affSimple e he, fun i j ↦ by
      rw [← orderOf_affSimple_mul he]
      exact pow_orderOf_eq_one _⟩

private theorem toAffSymm_simple {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    toAffSymm e he ((affineCoxeterMatrix e).toCoxeterSystem.simple i) = affSimple e he i :=
  CoxeterSystem.lift_apply_simple _ _ i

private theorem toAffSymm_wordProd {e : ℕ} [NeZero e] (he : 2 ≤ e) (ω : List (Fin e)) :
    toAffSymm e he ((affineCoxeterMatrix e).toCoxeterSystem.wordProd ω) =
      (ω.map (affSimple e he)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ toAffSymm_simple he i)

private theorem isLeast_affLength {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) :
    IsLeast {n | ∃ ω : List (Fin e),
      toAffSymm e he ((affineCoxeterMatrix e).toCoxeterSystem.wordProd ω) = w ∧ ω.length = n}
      (affLength e (w : AffinePerm e)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hω, hlen⟩ := exists_word_of_affLength he w
    exact ⟨ω, by rw [toAffSymm_wordProd, hω], hlen⟩
  · rintro n ⟨ω, rfl, rfl⟩
    rw [toAffSymm_wordProd]
    exact affLength_wordProd_le he ω

private theorem exchange_toAffSymm {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (ω : List (Fin e)) (i : Fin e)
    (hω : affLength e ((toAffSymm e he
        ((affineCoxeterMatrix e).toCoxeterSystem.wordProd ω) : ↥(affineSymmSubgroup e)) :
          AffinePerm e) = ω.length)
    (hi : affLength e ((toAffSymm e he
        ((affineCoxeterMatrix e).toCoxeterSystem.wordProd ω *
          (affineCoxeterMatrix e).toCoxeterSystem.simple i) : ↥(affineSymmSubgroup e)) :
            AffinePerm e) ≤ ω.length) :
    ∃ j < ω.length,
      toAffSymm e he ((affineCoxeterMatrix e).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
        toAffSymm e he ((affineCoxeterMatrix e).toCoxeterSystem.wordProd ω *
          (affineCoxeterMatrix e).toCoxeterSystem.simple i) := by
  simp only [map_mul, toAffSymm_simple, toAffSymm_wordProd] at hω hi ⊢
  set w := (ω.map (affSimple e he)).prod
  have hlt : (w : AffinePerm e) ((i : ℤ) + 1) < (w : AffinePerm e) (i : ℤ) := by
    rcases lt_or_gt_of_ne
      (((w : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega : (i : ℤ) + 1 ≠ (i : ℤ)))
      with hd | hgt
    · exact hd
    · exfalso
      have hinc := affLength_mul_simpleRefl_gt he (w : AffinePerm e) i hgt
      rw [Subgroup.coe_mul, coe_affSimple] at hi
      omega
  exact exists_prod_eraseIdx_eq_mul_affSimple he ω hlt

/-- The affine type-$\widetilde{A}_{e-1}$ Coxeter system on `↥(affineSymmSubgroup e)` for
`2 ≤ e`, constructed from the exchange condition via `CoxeterSystem.ofExchange`. -/
noncomputable def affCoxeterSystem (e : ℕ) [NeZero e] (he : 2 ≤ e) :
    CoxeterSystem (affineCoxeterMatrix e) ↥(affineSymmSubgroup e) :=
  (affineCoxeterMatrix e).toCoxeterSystem.ofExchange (toAffSymm e he)
    (fun w ↦ affLength e (w : AffinePerm e))
    (fun i j ↦ by
      rw [toAffSymm_simple, toAffSymm_simple]
      exact orderOf_affSimple_mul he i j)
    (isLeast_affLength he)
    (exchange_toAffSymm he)

/-- The simple reflections of `affCoxeterSystem e he` are `affSimple e he`. -/
@[simp]
theorem affCoxeterSystem_simple (e : ℕ) [NeZero e] (he : 2 ≤ e) (i : Fin e) :
    (affCoxeterSystem e he).simple i = affSimple e he i := by
  rw [affCoxeterSystem, CoxeterSystem.ofExchange_simple, toAffSymm_simple]

/-- Word products in `affCoxeterSystem e he` are products of the corresponding simple
reflections `affSimple e he`. -/
@[simp]
theorem affCoxeterSystem_wordProd (e : ℕ) [NeZero e] (he : 2 ≤ e) (ω : List (Fin e)) :
    (affCoxeterSystem e he).wordProd ω = (ω.map (affSimple e he)).prod := by
  rw [CoxeterSystem.wordProd, funext (affCoxeterSystem_simple e he)]

/-- The Coxeter length in `affCoxeterSystem e he` equals the affine inversion length
`affLength`. -/
@[simp]
theorem length_affCoxeterSystem (e : ℕ) [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) :
    (affCoxeterSystem e he).length w = affLength e (w : AffinePerm e) := by
  rw [affCoxeterSystem, CoxeterSystem.length_ofExchange]

/-- Right descent criterion for the affine symmetric group: `i` is a right descent of `w` if and
only if `w (i + 1) < w i`. -/
theorem isRightDescent_affCoxeterSystem_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).IsRightDescent w i ↔
      (w : AffinePerm e) ((i : ℤ) + 1) < (w : AffinePerm e) (i : ℤ) := by
  rw [CoxeterSystem.isRightDescent_iff, affCoxeterSystem_simple, length_affCoxeterSystem,
    length_affCoxeterSystem, Subgroup.coe_mul, coe_affSimple]
  constructor
  · intro h
    rcases lt_or_gt_of_ne
      (((w : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega : (i : ℤ) + 1 ≠ (i : ℤ)))
      with hlt | hgt
    · exact hlt
    · exfalso
      have := affLength_mul_simpleRefl_gt he (w : AffinePerm e) i hgt
      omega
  · intro h
    have := affLength_mul_simpleRefl_lt he (w : AffinePerm e) i h
    omega

/-- Left descent criterion for the affine symmetric group: `i` is a left descent of `w` if and
only if `w⁻¹ (i + 1) < w⁻¹ i`. -/
theorem isLeftDescent_affCoxeterSystem_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).IsLeftDescent w i ↔
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1) <
        ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ) := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, isRightDescent_affCoxeterSystem_iff]

/-- Length decrease under right multiplication by a simple reflection:
`ℓ(w * s_i) < ℓ(w) ↔ w (i + 1) < w i`. -/
theorem length_mul_simple_lt_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).length (w * (affCoxeterSystem e he).simple i) <
        (affCoxeterSystem e he).length w ↔
      (w : AffinePerm e) ((i : ℤ) + 1) < (w : AffinePerm e) (i : ℤ) :=
  isRightDescent_affCoxeterSystem_iff he w i

end ExchangeAndCoxeterSystem

section SourcePresentationErrata

/-- Counterexample showing that for every `e ≥ 3`, the naive non-cyclic commutation condition
`|i - j| ≥ 2` fails for the cyclically adjacent pair `i = 0` and `j = e - 1`, whose simple
reflections do not commute. -/
theorem coxeterPresentation_comm_counterexample {e : ℕ} [NeZero e] (he : 3 ≤ e) :
    ∃ i j : Fin e, 2 ≤ |(i : ℤ) - (j : ℤ)| ∧
      affSimple e (by omega) i * affSimple e (by omega) j ≠
        affSimple e (by omega) j * affSimple e (by omega) i := by
  refine ⟨⟨0, by omega⟩, ⟨e - 1, by omega⟩, ?_, ?_⟩
  · have hcast : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
    rw [Fin.val_mk, Fin.val_mk, Nat.cast_zero, hcast, zero_sub, abs_neg,
      abs_of_nonneg (by omega)]
    omega
  · intro h
    have heval :
        AffinePerm.simpleRefl e 0 (by omega)
            (AffinePerm.simpleRefl e ((e : ℤ) - 1) (by omega) 0) =
          AffinePerm.simpleRefl e ((e : ℤ) - 1) (by omega)
            (AffinePerm.simpleRefl e 0 (by omega) 0) := by
      have hsub := congrArg (fun w : ↥(affineSymmSubgroup e) ↦ (w : AffinePerm e) 0) h
      have h0v : ((⟨0, by omega⟩ : Fin e) : ℤ) = 0 := rfl
      have he1 : ((⟨e - 1, by omega⟩ : Fin e) : ℤ) = (e : ℤ) - 1 := by
        change ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1
        omega
      simpa only [Subgroup.coe_mul, coe_affSimple, h0v, he1, Equiv.Perm.mul_apply] using hsub
    have hL1 : AffinePerm.simpleRefl e ((e : ℤ) - 1) (by omega) 0 = -1 := by
      have ha := AffinePerm.simpleRefl_apply_add_one_add_mul e ((e : ℤ) - 1) (by omega) (-1)
      have hl : (e : ℤ) - 1 + 1 + -1 * (e : ℤ) = 0 := by ring
      have hr : (e : ℤ) - 1 + -1 * (e : ℤ) = -1 := by ring
      rwa [hl, hr] at ha
    have hm_neg1 : (-1 : ℤ) % (e : ℤ) = (e : ℤ) - 1 := by
      have hneg : (-1 : ℤ) = ((e : ℤ) - 1) + (-1) * (e : ℤ) := by ring
      rw [hneg, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hm0 : (0 : ℤ) % (e : ℤ) = 0 := Int.zero_emod _
    have hm1 : (1 : ℤ) % (e : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hme : ((e : ℤ) - 1) % (e : ℤ) = (e : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hL2 : AffinePerm.simpleRefl e 0 (by omega) (-1) = -1 := by
      apply simpleRefl_apply_of_emod_ne (by omega)
      · rw [hm_neg1, hm0]; omega
      · rw [hm_neg1, zero_add, hm1]; omega
    have hR1 : AffinePerm.simpleRefl e 0 (by omega) 0 = 1 :=
      AffinePerm.simpleRefl_apply_self e 0 (by omega)
    have hR2 : AffinePerm.simpleRefl e ((e : ℤ) - 1) (by omega) 1 = 1 := by
      apply simpleRefl_apply_of_emod_ne (by omega)
      · rw [hm1, hme]; omega
      · rw [hm1, show (e : ℤ) - 1 + 1 = (e : ℤ) by ring, Int.emod_self]; omega
    rw [hL1, hL2, hR1, hR2] at heval
    omega

/-- Counterexample showing that for `e = 2`, the simple reflections `s₀` and `s₁` do not satisfy
the braid relation `s₀ s₁ s₀ = s₁ s₀ s₁`. -/
theorem coxeterPresentation_braid_two_counterexample :
    let s0 := affSimple 2 (le_refl 2) 0
    let s1 := affSimple 2 (le_refl 2) 1
    s0 * s1 * s0 ≠ s1 * s0 * s1 := by
  intro s0 s1 h
  have heval :
      AffinePerm.simpleRefl 2 0 (by omega)
          (AffinePerm.simpleRefl 2 1 (by omega)
            (AffinePerm.simpleRefl 2 0 (by omega) 0)) =
        AffinePerm.simpleRefl 2 1 (by omega)
          (AffinePerm.simpleRefl 2 0 (by omega)
            (AffinePerm.simpleRefl 2 1 (by omega) 0)) := by
    have hsub := congrArg (fun w : ↥(affineSymmSubgroup 2) ↦ (w : AffinePerm 2) 0) h
    simpa only [s0, s1, Subgroup.coe_mul, coe_affSimple, Equiv.Perm.mul_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one] using hsub
  have h00 : AffinePerm.simpleRefl 2 0 (by omega) 0 = 1 :=
    AffinePerm.simpleRefl_apply_self 2 0 (by omega)
  have h11 : AffinePerm.simpleRefl 2 1 (by omega) 1 = 2 :=
    AffinePerm.simpleRefl_apply_self 2 1 (by omega)
  have h02 : AffinePerm.simpleRefl 2 0 (by omega) 2 = 3 := by
    have := AffinePerm.simpleRefl_apply_add_mul 2 0 (by omega) 1
    simpa using this
  have h10 : AffinePerm.simpleRefl 2 1 (by omega) 0 = -1 := by
    have := AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by omega) (-1)
    simpa using this
  have h0m1 : AffinePerm.simpleRefl 2 0 (by omega) (-1) = -2 := by
    have := AffinePerm.simpleRefl_apply_add_one_add_mul 2 0 (by omega) (-1)
    simpa using this
  have h1m2 : AffinePerm.simpleRefl 2 1 (by omega) (-2) = -3 := by
    have := AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by omega) (-2)
    simpa using this
  rw [h00, h11, h02, h10, h0m1, h1m2] at heval
  omega

/-- For `e = 2`, the product `s₀ * s₁` has infinite order: every positive power is nontrivial. -/
theorem coxeterPresentation_two_infinite_order :
    ∀ m : ℕ, 0 < m → (affSimple 2 (le_refl 2) 0 * affSimple 2 (le_refl 2) 1) ^ m ≠ 1 := by
  intro m hm hpow
  have hval := congrArg (fun w : ↥(affineSymmSubgroup 2) ↦ (w : AffinePerm 2) 0) hpow
  have hcoe : ((AffinePerm.simpleRefl 2 0 (by omega) *
      AffinePerm.simpleRefl 2 1 (by omega)) ^ m) 0 = 0 := by
    simpa [coe_affSimple, AffinePerm.one_apply] using hval
  rw [simpleRefl_pow_two_zero] at hcoe
  omega

end SourcePresentationErrata

end Papers.arxiv_2503_06975
