module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Mathlib.Algebra.AffineMonoid.Irreducible
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Integer Cones, Minimal Generating Sets, and $\mathcal{C}$-Semigroups

This module formalizes the integer-cone, minimal-generating-set, and $\mathcal{C}$-semigroup
foundations from Section 1 of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and
A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*
(`arXiv:2510.13612v1`), under standard Lean axioms.

All ambient lattice vectors in $\mathbb{N}^d$ are represented on Mathlib's canonical finitely
supported coordinate carrier `Fin d →₀ ℕ`, submonoids as `AddSubmonoid (Fin d →₀ ℕ)`, rational
cones via `PointedCone ℚ (Fin d → ℚ)` and `TauCeti`'s `PointedCone.latticePoints`, finite
generation of integer cones via Gordan's lemma in `PaperLib.Algebra.AffineMonoid.Gordan`, and
minimal generating sets via `AffineAddMonoid.hilbertBasis` in
`PaperLib.Algebra.AffineMonoid.HilbertBasis`.

## Main declarations

- `Papers.arxiv_2510_13612.natConeCast`, `Papers.arxiv_2510_13612.natToIntFinsupp`,
  `Papers.arxiv_2510_13612.integerCone`, `Papers.arxiv_2510_13612.fg_integerCone`,
  `Papers.arxiv_2510_13612.HasFullDimCone`: rational cone lattice-point submonoids in
  $\mathbb{N}^d$, finite generation by Gordan's lemma, and full-dimensionality.
- `Papers.arxiv_2510_13612.msg`, `Papers.arxiv_2510_13612.msgFinset`,
  `Papers.arxiv_2510_13612.closure_msg`, `Papers.arxiv_2510_13612.msg_unique`: unique minimal
  generating set $\mathrm{msg}(S)$ of an additive submonoid $S \le \mathbb{N}^d$, bridged to
  `AffineAddMonoid.hilbertBasis`.
- `Papers.arxiv_2510_13612.IsCSemigroup`, `Papers.arxiv_2510_13612.IsCSemigroup.fg`,
  `Papers.arxiv_2510_13612.gaps`, `Papers.arxiv_2510_13612.genus`,
  `Papers.arxiv_2510_13612.isCSemigroup_top_fin_one_iff`: $\mathcal{C}$-semigroups, proof that
  every $\mathcal{C}$-semigroup in a finitely generated cone is finitely generated, gaps
  $\mathcal{H}(S)$, genus $\mathrm{g}(S)$, and the 1D bridge to `AddSubmonoid.IsNumericalSemigroup`.

## Source correspondence

- Section 1 (`\label{Sec1}`, `Csemig_and_automata_arXiv.tex` lines 103–108): `integerCone`,
  `fg_integerCone`, `HasFullDimCone`, `IsCSemigroup`, `IsCSemigroup.fg`, `msg`, `msgFinset`,
  `closure_msg`, `msg_unique`, `gaps`, `genus`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

section LatticeEmbeddingsAndCones

/-- Canonical additive monoid embedding $\mathbb{N}^d \to \mathbb{Q}^d$ on `Fin d →₀ ℕ`. -/
def natConeCast (d : ℕ) : (Fin d →₀ ℕ) →+ (Fin d → ℚ) where
  toFun v i := (v i : ℚ)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

lemma natConeCast_def (d : ℕ) :
    (natConeCast d : (Fin d →₀ ℕ) → (Fin d → ℚ)) = fun v i ↦ (v i : ℚ) := by rfl

@[simp, grind =]
theorem natConeCast_apply {d : ℕ} (v : Fin d →₀ ℕ) (i : Fin d) :
    natConeCast d v i = (v i : ℚ) := by rfl

theorem natConeCast_injective (d : ℕ) : Function.Injective (natConeCast d) := by
  intro u v huv
  ext i
  exact Nat.cast_injective (congr_fun huv i)

/-- Canonical additive monoid embedding $\mathbb{N}^d \hookrightarrow \mathbb{Z}^d$ on
`Fin d →₀ ℕ`, used for exact lattice differences $a - p$. -/
def natToIntFinsupp (d : ℕ) : (Fin d →₀ ℕ) →+ (Fin d →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom Int.ofNatHom

@[simp, grind =]
theorem natToIntFinsupp_apply {d : ℕ} (v : Fin d →₀ ℕ) (i : Fin d) :
    natToIntFinsupp d v i = (v i : ℤ) := by
  simp [natToIntFinsupp]

theorem natToIntFinsupp_injective (d : ℕ) : Function.Injective (natToIntFinsupp d) := by
  intro u v huv
  ext i
  have hi := DFunLike.congr_fun huv i
  simpa using hi

theorem sub_mem_range_natToIntFinsupp_iff {d : ℕ} (S : Set (Fin d →₀ ℕ)) (a p : Fin d →₀ ℕ) :
    natToIntFinsupp d a - natToIntFinsupp d p ∈ natToIntFinsupp d '' S ↔
      ∃ s ∈ S, s + p = a := by
  constructor
  · rintro ⟨s, hs, hsp⟩
    refine ⟨s, hs, natToIntFinsupp_injective d ?_⟩
    rw [map_add, hsp, sub_add_cancel]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by rw [map_add, add_sub_cancel_right]⟩

/-- The non-negative integer cone $\mathcal{C} \subseteq \mathbb{N}^d$ generated over
$\mathbb{Q}_+$ by a finite set of rational rays `V : Finset (Fin d → ℚ)`, defined as the lattice
points of `PointedCone.hull ℚ V` in `Fin d →₀ ℕ`. -/
def integerCone {d : ℕ} (V : Finset (Fin d → ℚ)) : AddSubmonoid (Fin d →₀ ℕ) :=
  (PointedCone.hull ℚ (V : Set (Fin d → ℚ))).latticePoints (natConeCast d)

lemma integerCone_def {d : ℕ} (V : Finset (Fin d → ℚ)) :
    integerCone V = (PointedCone.hull ℚ (V : Set (Fin d → ℚ))).latticePoints (natConeCast d) := by
  rfl

@[simp, grind =]
theorem mem_integerCone_iff {d : ℕ} {V : Finset (Fin d → ℚ)} {x : Fin d →₀ ℕ} :
    x ∈ integerCone V ↔ natConeCast d x ∈ PointedCone.hull ℚ (V : Set (Fin d → ℚ)) :=
  PointedCone.mem_latticePoints

/-- By Gordan's lemma (`PointedCone.fg_latticePoints_hull_finset`), every rational-ray integer cone
`integerCone V` in $\mathbb{N}^d$ is a finitely generated additive submonoid. -/
theorem fg_integerCone {d : ℕ} (V : Finset (Fin d → ℚ)) : (integerCone V).FG :=
  PointedCone.fg_latticePoints_hull_finset V (natConeCast d)

/-- Every rational-ray integer cone `integerCone V` in $\mathbb{N}^d$ is an affine additive monoid
in Mathlib's `IsAffineAddMonoid` sense. -/
theorem isAffineAddMonoid_integerCone {d : ℕ} (V : Finset (Fin d → ℚ)) :
    IsAffineAddMonoid (integerCone V) :=
  PointedCone.isAffineAddMonoid_latticePoints_hull_finset V (natConeCast d)

/-- Standing full-dimensionality condition that a cone $\mathcal{C} \le \mathbb{N}^d$ spans a
$d$-dimensional $\mathbb{Q}$-subspace (equivalently, a pointed polyhedral cone in $\mathbb{Q}_+^d$
has at least $d$ extreme rays). -/
def HasFullDimCone {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))) = d

@[simp]
theorem hasFullDimCone_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} :
    HasFullDimCone C ↔
      Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))) = d := by
  rfl

end LatticeEmbeddingsAndCones

section MinimalGeneratingSet

/-- Total coordinate sum (degree) of a lattice vector $x \in \mathbb{N}^d$. -/
def totalDeg {d : ℕ} (x : Fin d →₀ ℕ) : ℕ :=
  x.sum fun _ n ↦ n

lemma totalDeg_def {d : ℕ} (x : Fin d →₀ ℕ) : totalDeg x = x.sum fun _ n ↦ n := by rfl

@[simp]
theorem totalDeg_zero (d : ℕ) : totalDeg (0 : Fin d →₀ ℕ) = 0 := by
  simp [totalDeg]

@[simp]
theorem totalDeg_add {d : ℕ} (x y : Fin d →₀ ℕ) :
    totalDeg (x + y) = totalDeg x + totalDeg y := by
  simp [totalDeg, Finsupp.sum_add_index']

theorem totalDeg_pos_of_ne_zero {d : ℕ} {x : Fin d →₀ ℕ} (hx : x ≠ 0) : 0 < totalDeg x := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hle : x i ≤ totalDeg x := by
    simpa [totalDeg, Finsupp.sum] using
      Finset.single_le_sum (f := fun j ↦ x j) (fun _ _ ↦ Nat.zero_le _) hi
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hle

@[simp]
theorem totalDeg_eq_zero_iff {d : ℕ} {x : Fin d →₀ ℕ} : totalDeg x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (totalDeg_pos_of_ne_zero hx).ne' h

theorem totalDeg_nsmul {d : ℕ} (n : ℕ) (x : Fin d →₀ ℕ) :
    totalDeg (n • x) = n * totalDeg x := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, totalDeg_add, ih]; ring

/-- The minimal generating set $\mathrm{msg}(S)$ of an additive submonoid
$S \le \mathbb{N}^d$, consisting of the nonzero elements of $S$ that cannot be decomposed as a sum
of two nonzero elements of $S$. -/
def msg {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  {x ∈ S | x ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ 0 → b ≠ 0 → a + b ≠ x}

lemma msg_def {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) :
    msg S = {x ∈ S | x ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ 0 → b ≠ 0 → a + b ≠ x} := by rfl

@[simp, grind =]
theorem mem_msg_iff {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} {x : Fin d →₀ ℕ} :
    x ∈ msg S ↔ x ∈ S ∧ x ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ 0 → b ≠ 0 → a + b ≠ x := by rfl

theorem msg_subset {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) : msg S ⊆ S :=
  fun _ hx ↦ hx.1

theorem zero_notMem_msg {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) : (0 : Fin d →₀ ℕ) ∉ msg S :=
  fun hx ↦ hx.2.1 rfl

/-- Characterization of `msg S` as the image of additively irreducible elements of the coerced
monoid `S`. -/
theorem mem_msg_iff_addIrreducible {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} {x : S} :
    (x : Fin d →₀ ℕ) ∈ msg S ↔ AddIrreducible x := by
  rw [mem_msg_iff, addIrreducible_iff]
  constructor
  · rintro ⟨_, hx0, hsum⟩
    refine ⟨fun hu ↦ hx0 ?_, fun {a b} hab ↦ ?_⟩
    · have h0 := (AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton x).mp hu
      exact congrArg Subtype.val h0
    · by_contra hnot
      push Not at hnot
      have ha0 : (a : Fin d →₀ ℕ) ≠ 0 := fun h ↦
        hnot.1 ((AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton a).mpr (Subtype.ext h))
      have hb0 : (b : Fin d →₀ ℕ) ≠ 0 := fun h ↦
        hnot.2 ((AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton b).mpr (Subtype.ext h))
      exact hsum a.1 a.2 b.1 b.2 ha0 hb0 (congrArg Subtype.val hab.symm)
  · rintro ⟨hunit, hprod⟩
    refine ⟨x.2, fun hx0 ↦ hunit ?_, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
    · exact (AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton x).mpr (Subtype.ext hx0)
    · rcases hprod (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab.symm) with hua | hub
      · exact ha0 (congrArg Subtype.val
          ((AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton ⟨a, ha⟩).mp hua))
      · exact hb0 (congrArg Subtype.val
          ((AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton ⟨b, hb⟩).mp hub))

/-- Every additive submonoid $S \le \mathbb{N}^d$ is generated by `msg S`. -/
@[simp]
theorem closure_msg {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) :
    AddSubmonoid.closure (msg S) = S := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr (msg_subset S)) fun x hx ↦ ?_
  suffices ∀ n : ℕ, ∀ y ∈ S, totalDeg y = n → y ∈ AddSubmonoid.closure (msg S) from
    this (totalDeg x) x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y hy hdeg
    by_cases hy0 : y = 0
    · subst hy0; exact zero_mem _
    · by_cases hmin : y ∈ msg S
      · exact AddSubmonoid.subset_closure hmin
      · rw [mem_msg_iff] at hmin
        push Not at hmin
        obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := hmin hy hy0
        have ha_lt : totalDeg a < n := by
          have hb_pos := totalDeg_pos_of_ne_zero hb0
          rw [totalDeg_add] at hdeg
          omega
        have hb_lt : totalDeg b < n := by
          have ha_pos := totalDeg_pos_of_ne_zero ha0
          rw [totalDeg_add] at hdeg
          omega
        exact add_mem (ih _ ha_lt a ha rfl) (ih _ hb_lt b hb rfl)

/-- For a finitely generated submonoid $S \le \mathbb{N}^d$ (an affine semigroup), its minimal
generating set as a `Finset`, built directly from `AffineAddMonoid.hilbertBasis`. -/
def msgFinset {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) (hS : S.FG) : Finset (Fin d →₀ ℕ) :=
  let _ : AddMonoid.FG S := hS
  (AffineAddMonoid.hilbertBasis S).map (Function.Embedding.subtype (· ∈ S))

@[simp]
theorem coe_msgFinset {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) (hS : S.FG) :
    (msgFinset S hS : Set (Fin d →₀ ℕ)) = msg S := by
  let _ : AddMonoid.FG S := hS
  ext x
  simp only [msgFinset, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
    Finset.mem_coe, AffineAddMonoid.mem_hilbertBasis_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (mem_msg_iff_addIrreducible (x := y)).mpr hy, fun hx ↦ ?_⟩
  exact ⟨⟨x, hx.1⟩, (mem_msg_iff_addIrreducible (x := ⟨x, hx.1⟩)).mp hx, rfl⟩

@[simp]
theorem mem_msgFinset_iff {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : S.FG)
    {x : Fin d →₀ ℕ} : x ∈ msgFinset S hS ↔ x ∈ msg S := by
  rw [← Finset.mem_coe, coe_msgFinset]

theorem finite_msg {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : S.FG) : (msg S).Finite := by
  rw [← coe_msgFinset S hS]
  exact Finset.finite_toSet _

/-- Every generating set of $S$ contains `msg S`. -/
theorem msg_subset_of_closure_eq {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)}
    {G : Set (Fin d →₀ ℕ)} (hG : AddSubmonoid.closure G = S) : msg S ⊆ G := by
  intro x hx
  have hxG : x ∈ AddSubmonoid.closure G := hG ▸ hx.1
  have hprop : ∀ z ∈ AddSubmonoid.closure G,
      z = 0 ∨ z ∈ G ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ 0 ∧ b ≠ 0 ∧ a + b = z := by
    intro z hz
    refine AddSubmonoid.closure_induction (fun g hg ↦ Or.inr (Or.inl hg)) (Or.inl rfl) ?_ hz
    intro a b ha hb ha_ih hb_ih
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb_ih
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha_ih
      · exact Or.inr (Or.inr ⟨a, hG ▸ ha, b, hG ▸ hb, ha0, hb0, rfl⟩)
  rcases hprop x hxG with h0 | hx_mem | ⟨a, ha, b, hb, ha0, hb0, hab⟩
  · exact False.elim (hx.2.1 h0)
  · exact hx_mem
  · exact False.elim (hx.2.2 a ha b hb ha0 hb0 hab)

/-- Uniqueness of the minimal generating set `msg S`: a subset $G \subseteq S$ is an
inclusion-minimal generating set of $S$ if and only if $G = \mathrm{msg}(S)$. -/
theorem msg_unique {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} {G : Set (Fin d →₀ ℕ)} :
    (AddSubmonoid.closure G = S ∧ ∀ T ⊆ G, AddSubmonoid.closure T = S → T = G) ↔
      G = msg S := by
  refine ⟨fun ⟨hG, hmin⟩ ↦ (hmin (msg S) (msg_subset_of_closure_eq hG) (closure_msg S)).symm, ?_⟩
  rintro rfl
  exact ⟨closure_msg S, fun T hT hTgen ↦
    Set.Subset.antisymm hT (msg_subset_of_closure_eq hTgen)⟩

end MinimalGeneratingSet

section CSemigroups

/-- A submonoid $S \le \mathbb{N}^d$ is a $\mathcal{C}$-semigroup with respect to a cone
$\mathcal{C} \le \mathbb{N}^d$ if $S \le \mathcal{C}$ and $\mathcal{C} \setminus S$ is finite. -/
def IsCSemigroup {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  S ≤ C ∧ ((C : Set (Fin d →₀ ℕ)) \ S).Finite

lemma isCSemigroup_def {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    IsCSemigroup C S = (S ≤ C ∧ ((C : Set (Fin d →₀ ℕ)) \ S).Finite) := by rfl

@[simp, grind =]
theorem isCSemigroup_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsCSemigroup C S ↔ S ≤ C ∧ ((C : Set (Fin d →₀ ℕ)) \ S).Finite := by rfl

theorem isCSemigroup_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) : IsCSemigroup C C :=
  ⟨le_rfl, by simp⟩

/-- The set of gaps $\mathcal{H}(S) = \mathcal{C} \setminus S$ of $S$ in $\mathcal{C}$. -/
def gaps {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  (C : Set (Fin d →₀ ℕ)) \ S

lemma gaps_def {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    gaps C S = (C : Set (Fin d →₀ ℕ)) \ S := by rfl

@[simp, grind =]
theorem mem_gaps_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {x : Fin d →₀ ℕ} :
    x ∈ gaps C S ↔ x ∈ C ∧ x ∉ S := by rfl

theorem zero_notMem_gaps {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    (0 : Fin d →₀ ℕ) ∉ gaps C S :=
  fun h ↦ h.2 (zero_mem S)

@[simp]
theorem gaps_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) : gaps C C = ∅ := by
  simp [gaps]

theorem IsCSemigroup.le {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) : S ≤ C := hS.1

theorem IsCSemigroup.finite_gaps {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) : (gaps C S).Finite := hS.2

theorem gaps_eq_empty_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} (hle : S ≤ C) :
    gaps C S = ∅ ↔ S = C := by
  rw [gaps_def, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h ▸ Set.Subset.rfl⟩

theorem gaps_nonempty_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} (hle : S ≤ C) :
    (gaps C S).Nonempty ↔ S ≠ C := by
  rw [Set.nonempty_iff_ne_empty, not_iff_not, gaps_eq_empty_iff hle]

/-- The genus $\mathrm{g}(S) = \sharp(\mathcal{H}(S))$ of $S$ with respect to $\mathcal{C}$. -/
def genus {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) : ℕ :=
  (gaps C S).ncard

lemma genus_def {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    genus C S = (gaps C S).ncard := by rfl

@[simp]
theorem genus_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) : genus C C = 0 := by
  simp [genus]

theorem IsCSemigroup.genus_eq_zero_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) : genus C S = 0 ↔ S = C := by
  rw [genus_def, Set.ncard_eq_zero hS.finite_gaps, gaps_eq_empty_iff hS.1]

/-- Every $\mathcal{C}$-semigroup inside a finitely generated cone $\mathcal{C} \le \mathbb{N}^d$ is
itself finitely generated (`Csemig_and_automata_arXiv.tex`, Section 1, line 106). -/
theorem IsCSemigroup.fg {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hC : C.FG) (hS : IsCSemigroup C S) : S.FG := by
  classical
  obtain ⟨Gset, hGset_cl, hGset_fin⟩ := (AddSubmonoid.fg_iff C).mp hC
  let G : Finset (Fin d →₀ ℕ) := hGset_fin.toFinset.erase 0
  have hG_closure : AddSubmonoid.closure (G : Set (Fin d →₀ ℕ)) = C := by
    rw [← hGset_cl]
    refine le_antisymm ?_ ?_
    · rw [AddSubmonoid.closure_le]
      intro g hg
      have hg_in : g ∈ hGset_fin.toFinset := Finset.erase_subset 0 _ hg
      exact AddSubmonoid.subset_closure (hGset_fin.mem_toFinset.mp hg_in)
    · rw [AddSubmonoid.closure_le]
      intro g hg
      by_cases hg0 : g = 0
      · subst hg0; exact zero_mem _
      · exact AddSubmonoid.subset_closure
          (Finset.mem_erase.mpr ⟨hg0, hGset_fin.mem_toFinset.mpr hg⟩)
  let H := hS.finite_gaps.toFinset
  let B : ℕ := (H.card + 2) * (H.card + 1)
  let box : Finset (G → ℕ) := Fintype.piFinset fun _ : G ↦ Finset.range B
  let cand : Finset (Fin d →₀ ℕ) := box.image fun c ↦ ∑ g : G, c g • g.1
  suffices msg S ⊆ (cand : Set (Fin d →₀ ℕ)) by
    exact (AddSubmonoid.fg_iff S).mpr ⟨msg S, closure_msg S, cand.finite_toSet.subset this⟩
  intro x hx
  have hxC : x ∈ AddSubmonoid.closure (G : Set (Fin d →₀ ℕ)) := hG_closure.symm ▸ hS.1 hx.1
  obtain ⟨f, _, hfx⟩ := AddSubmonoid.mem_closure_finset.mp (by simpa using hxC)
  let c0 : G → ℕ := fun g ↦ f g.1
  have hc0_sum : ∑ g : G, c0 g • g.1 = x := by
    rw [← hfx]
    simpa [c0] using (Finset.sum_attach G fun g ↦ f g • g)
  have hB_bound : ∀ g : G, c0 g < B := by
    intro g
    by_contra hge
    push Not at hge
    have hg0 : g.1 ≠ 0 := (Finset.mem_erase.mp g.2).1
    have hgC : g.1 ∈ C := hG_closure ▸ AddSubmonoid.subset_closure g.2
    have hk_exists : ∃ k : ℕ, 1 ≤ k ∧ k ≤ H.card + 1 ∧ k • g.1 ∈ S := by
      by_contra hno
      push Not at hno
      let f1 : Fin (H.card + 1) → Fin d →₀ ℕ := fun j ↦ (j.1 + 1) • g.1
      have hf1_inj : Function.Injective f1 := by
        intro j1 j2 hj
        have hdeg : totalDeg (f1 j1) = totalDeg (f1 j2) := congrArg totalDeg hj
        rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg
        ext
        exact Nat.add_right_cancel
          (Nat.eq_of_mul_eq_mul_right (totalDeg_pos_of_ne_zero hg0) hdeg)
      have hf1_mem : ∀ j, f1 j ∈ H := by
        intro j
        rw [Set.Finite.mem_toFinset, mem_gaps_iff]
        exact ⟨nsmul_mem hgC _, hno (j.1 + 1) (by omega) (by omega)⟩
      have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f1 (fun j _ ↦ hf1_mem j)
        (fun _ _ _ _ h ↦ hf1_inj h)
      simp at hcard
    obtain ⟨k, hk1, hk_le, hkS⟩ := hk_exists
    have hkg0 : k • g.1 ≠ 0 := by
      intro h0
      have hdeg := congrArg totalDeg h0
      rw [totalDeg_nsmul, totalDeg_zero] at hdeg
      rcases mul_eq_zero.mp hdeg with rfl | hdeg0
      · omega
      · exact hg0 (totalDeg_eq_zero_iff.mp hdeg0)
    have hcg_big : (H.card + 2) * k ≤ c0 g :=
      le_trans (Nat.mul_le_mul_left _ hk_le) hge
    let rem : ℕ → Fin d →₀ ℕ := fun m ↦
      (c0 g - m * k) • g.1 + ∑ g' ∈ Finset.univ.erase g, c0 g' • g'.1
    have hrem_add : ∀ m : ℕ, 1 ≤ m → m ≤ H.card + 1 → rem m + (m * k) • g.1 = x := by
      intro m _ hm_le
      have hmk : m * k ≤ c0 g :=
        le_trans (Nat.mul_le_mul_right k (by omega : m ≤ H.card + 2)) hcg_big
      calc rem m + (m * k) • g.1
          = ((c0 g - m * k) + m * k) • g.1 + ∑ g' ∈ Finset.univ.erase g, c0 g' • g'.1 := by
              dsimp only [rem]; rw [add_nsmul]; abel
        _ = c0 g • g.1 + ∑ g' ∈ Finset.univ.erase g, c0 g' • g'.1 := by rw [Nat.sub_add_cancel hmk]
        _ = ∑ g' : G, c0 g' • g'.1 := Finset.add_sum_erase _ _ (Finset.mem_univ g)
        _ = x := hc0_sum
    have hrem_C : ∀ m : ℕ, rem m ∈ C := fun m ↦
      add_mem (nsmul_mem hgC _) (sum_mem fun g' _ ↦
        nsmul_mem (hG_closure ▸ AddSubmonoid.subset_closure g'.2) _)
    have hrem_ne0 : ∀ m : ℕ, m ≤ H.card + 1 → rem m ≠ 0 := by
      intro m hm_le h0
      have hpos : 1 ≤ c0 g - m * k := by
        have : (m + 1) * k ≤ (H.card + 2) * k := Nat.mul_le_mul_right k (by omega)
        have : m * k + k ≤ c0 g := by simpa [add_mul] using le_trans this hcg_big
        omega
      have hdeg0 := congrArg totalDeg h0
      rw [totalDeg_add, totalDeg_nsmul, totalDeg_zero] at hdeg0
      have := totalDeg_pos_of_ne_zero hg0
      have : 0 < (c0 g - m * k) * totalDeg g.1 := Nat.mul_pos (by omega) this
      omega
    have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ m ≤ H.card + 1 ∧ rem m ∈ S := by
      by_contra hno
      push Not at hno
      let f2 : Fin (H.card + 1) → Fin d →₀ ℕ := fun j ↦ rem (j.1 + 1)
      have hf2_inj : Function.Injective f2 := by
        intro j1 j2 hj
        dsimp only [f2] at hj
        have h1 := hrem_add (j1.1 + 1) (by omega) (by omega)
        have h2 := hrem_add (j2.1 + 1) (by omega) (by omega)
        rw [hj] at h1
        have heq_smul : ((j1.1 + 1) * k) • g.1 = ((j2.1 + 1) * k) • g.1 :=
          add_left_cancel (h1.trans h2.symm)
        have hdeg_eq := congrArg totalDeg heq_smul
        rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg_eq
        have hmk_eq := Nat.eq_of_mul_eq_mul_right (totalDeg_pos_of_ne_zero hg0) hdeg_eq
        have hj_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmk_eq
        ext
        omega
      have hf2_mem : ∀ j, f2 j ∈ H := by
        intro j
        rw [Set.Finite.mem_toFinset, mem_gaps_iff]
        exact ⟨hrem_C _, hno (j.1 + 1) (by omega) (by omega)⟩
      have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f2 (fun j _ ↦ hf2_mem j)
        (fun _ _ _ _ h ↦ hf2_inj h)
      simp at hcard
    obtain ⟨m, hm1, hm_le, hmS⟩ := hm_exists
    have hmkS : (m * k) • g.1 ∈ S := by
      rw [mul_nsmul']
      exact nsmul_mem hkS m
    have hmk_ne0 : (m * k) • g.1 ≠ 0 := by
      intro hz
      have hdeg := congrArg totalDeg hz
      rw [totalDeg_nsmul, totalDeg_zero] at hdeg
      rcases mul_eq_zero.mp hdeg with hmk0 | hdeg0
      · rcases mul_eq_zero.mp hmk0 with rfl | rfl <;> omega
      · exact hg0 (totalDeg_eq_zero_iff.mp hdeg0)
    exact hx.2.2 (rem m) hmS ((m * k) • g.1) hmkS (hrem_ne0 m hm_le) hmk_ne0
      (hrem_add m hm1 hm_le)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨c0, Fintype.mem_piFinset.mpr fun g ↦ Finset.mem_range.mpr (hB_bound g), hc0_sum⟩)

/-- Canonical coordinate equivalence `(Fin 1 →₀ ℕ) ≃+ ℕ` identifying 1-dimensional cones with
`ℕ`. -/
def finOneFinsuppAddEquiv : (Fin 1 →₀ ℕ) ≃+ ℕ where
  toFun v := v 0
  invFun n := Finsupp.single 0 n
  left_inv v := by ext; simp
  right_inv n := by simp
  map_add' u v := by simp

@[simp]
theorem finOneFinsuppAddEquiv_apply (v : Fin 1 →₀ ℕ) : finOneFinsuppAddEquiv v = v 0 := by rfl

@[simp]
theorem finOneFinsuppAddEquiv_symm_apply (n : ℕ) :
    finOneFinsuppAddEquiv.symm n = Finsupp.single 0 n := by rfl

/-- In dimension $d = 1$ with $\mathcal{C} = \mathbb{N}$ (`⊤`), `IsCSemigroup` coincides with
`TauCeti`'s `AddSubmonoid.IsNumericalSemigroup`. -/
theorem isCSemigroup_top_fin_one_iff (S : AddSubmonoid (Fin 1 →₀ ℕ)) :
    IsCSemigroup ⊤ S ↔ (S.map finOneFinsuppAddEquiv.toAddMonoidHom).IsNumericalSemigroup := by
  rw [isCSemigroup_iff, AddSubmonoid.isNumericalSemigroup_def]
  simp only [le_top, true_and]
  have himg : ((S.map finOneFinsuppAddEquiv.toAddMonoidHom : AddSubmonoid ℕ) : Set ℕ)ᶜ =
      finOneFinsuppAddEquiv '' (((⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) : Set (Fin 1 →₀ ℕ)) \ S) := by
    ext n
    constructor
    · intro hn
      refine ⟨finOneFinsuppAddEquiv.symm n, ⟨trivial, fun hs ↦ hn ?_⟩, by simp⟩
      exact ⟨finOneFinsuppAddEquiv.symm n, hs, by simp⟩
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩ ⟨w, hw, hwv⟩
      exact hv (finOneFinsuppAddEquiv.injective hwv ▸ hw)
  rw [himg]
  exact (Set.finite_image_iff finOneFinsuppAddEquiv.injective.injOn).symm

end CSemigroups

end Papers.arxiv_2510_13612
