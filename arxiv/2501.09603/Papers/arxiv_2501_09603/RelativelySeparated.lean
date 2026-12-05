module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Relatively Separated Sets and Polynomial Off-Diagonal Decay Estimates in $\mathbb{R}^d$

This module formalizes the geometric and analytic lattice-summation estimates for relatively
separated subsets $X \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and polynomial weights
$\nu_s(x) = (1 + \|x\|)^s$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_09603`:

* **Unit cube, relative separation, and $\mathbb{Z}^d$ witness**:
  - `unitCube`: the closed unit hypercube $[0, 1]^d \subseteq \mathbb{R}^d$.
  - `IsRelativelySeparated`: relative separation
    $\sup_{x \in \mathbb{R}^d} |X \cap (x + [0, 1]^d)| < \infty$ expressed via `Set.encard` in
    `ℕ∞`, together with `isRelativelySeparated_iff_exists_ncard_le`,
    `IsRelativelySeparated.countable`, `IsRelativelySeparated.mono`,
    `isRelativelySeparated_empty`, and `isRelativelySeparated_singleton`.
  - `intLattice`: the standard integer lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$,
    with `nonempty_intLattice`, `isRelativelySeparated_intLattice`, and `infinite_intLattice`.
* **Polynomial weights and $\ell^\infty$ coordinate norm**:
  - `polyWeight`: the polynomial weight $\nu_s(x) = (1 + \|x\|)^s$, with positivity,
    symmetry, power/inverse identities, submultiplicativity `polyWeight_add_le`, and
    quasi-triangle bounds `polyWeight_sub_lt_two_rpow_mul_add` and
    `polyWeight_sub_le_two_rpow_mul_add`.
  - `linfNorm`: the coordinatewise $\ell^\infty$ norm $|x|_\infty = \|x\|_\infty$ on
    $\mathbb{R}^d$, with `linfNorm_le_iff` and `linfNorm_le_norm`.
* **Uniform series and convolution decay bounds**:
  - `IsRelativelySeparated.summable_one_add_norm_sub_rpow`,
    `IsRelativelySeparated.summable_inv_polyWeight_sub`,
    `IsRelativelySeparated.exists_tsum_one_add_norm_sub_rpow_le`,
    `IsRelativelySeparated.bddAbove_range_tsum_one_add_norm_sub_rpow`,
    `IsRelativelySeparated.exists_iSup_tsum_one_add_norm_sub_rpow_eq`: uniform
    summability and supremum bounds for $\sum_{k \in X} (1 + \|x - k\|)^{-s}$ when $s > d$
    (both as a positive upper bound over arbitrary $X$ and as an exact positive supremum when
    $X \ne \emptyset$).
  - `IsRelativelySeparated.summable_mul_one_add_norm_sub_rpow`,
    `IsRelativelySeparated.exists_tsum_mul_one_add_norm_sub_rpow_le`,
    `IsRelativelySeparated.exists_tsum_mul_inv_polyWeight_le`: off-diagonal convolution bound
    $\sum_{n \in X} \nu_s(k - n)^{-1} \nu_s(l - n)^{-1} \le C \nu_s(k - l)^{-1}$ for $s > d$.
* **Truncated near/far index sets and tail estimates**:
  - `nearIndexSet`, `farIndexSet`: near and far index sets
    $M_{1,k}^\tau$ and $M_{2,k}^\tau$ with respect to $|k - n|_\infty$ and $\lceil \tau \rceil$.
  - `IsRelativelySeparated.exists_nearIndexSet_ncard_and_tsum_farIndexSet_le` and
    `IsRelativelySeparated.exists_nearIndexSet_ncard_pow_and_tsum_farIndexSet_le`:
    simultaneous cardinality bound $|M_{1,k}^\tau| \le C \tau^d$ and tail series bound
    $\sum_{n \in M_{2,k}^\tau} \nu_s(k - n)^{-1} \le C \tau^{d - s}$ for $\tau > \tau_0 > 0$ and
    $s > d$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`, all declarations in
`namespace Papers.arxiv_2501_09603`):
- Section 2.1 (`lines 150–170`):
  `unitCube`, `IsRelativelySeparated`, `polyWeight`,
  `IsRelativelySeparated.exists_tsum_one_add_norm_sub_rpow_le`,
  `IsRelativelySeparated.exists_iSup_tsum_one_add_norm_sub_rpow_eq`,
  `IsRelativelySeparated.exists_tsum_mul_one_add_norm_sub_rpow_le`,
  `IsRelativelySeparated.exists_tsum_mul_inv_polyWeight_le`.
- Section 2.2 (`lines 258–285` and `line 346`):
  `linfNorm`, `linfNorm_le_norm`, `polyWeight_sub_lt_two_rpow_mul_add`, `nearIndexSet`,
  `farIndexSet`, `IsRelativelySeparated.exists_nearIndexSet_ncard_and_tsum_farIndexSet_le`,
  `IsRelativelySeparated.exists_nearIndexSet_ncard_pow_and_tsum_farIndexSet_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09603

open scoped Pointwise

/-! ### Unit cube, relative separation, and the integer lattice -/

section UnitCubeAndRelativelySeparated

/-- The closed unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (d : ℕ) :
    unitCube d = {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp, grind =]
lemma mem_unitCube_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ unitCube d ↔ ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private lemma mem_singleton_add_unitCube_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ ({x} : Set (EuclideanSpace ℝ (Fin d))) + unitCube d ↔
      ∀ i : Fin d, y i ∈ Set.Icc (x i) (x i + 1) := by
  rw [Set.singleton_add]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    obtain ⟨h0, h1⟩ := mem_unitCube_iff.mp hu i
    simp only [PiLp.add_apply, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨y - x, mem_unitCube_iff.mpr fun i ↦ ?_, add_sub_cancel x y⟩
    obtain ⟨h0, h1⟩ := h i
    simp only [PiLp.sub_apply, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- A subset `X ⊆ ℝ^d` is *relatively separated* if the supremum over all translates `x + [0, 1]^d`
of the extended cardinality `|X ∩ (x + [0, 1]^d)|` is finite:
`⨆ x : ℝ^d, (X ∩ ({x} + unitCube d)).encard < ⊤`. -/
def IsRelativelySeparated {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (⨆ x : EuclideanSpace ℝ (Fin d), (X ∩ ({x} + unitCube d)).encard) < ⊤

lemma isRelativelySeparated_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelySeparated X =
      ((⨆ x : EuclideanSpace ℝ (Fin d), (X ∩ ({x} + unitCube d)).encard) < ⊤) := by rfl

@[grind =]
lemma isRelativelySeparated_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} :
    IsRelativelySeparated X ↔
      (⨆ x : EuclideanSpace ℝ (Fin d), (X ∩ ({x} + unitCube d)).encard) < ⊤ := Iff.rfl

/-- Relative separation holds if and only if there is a uniform finite natural bound `M` on the
cardinality of `X ∩ (x + [0, 1]^d)` across all `x ∈ ℝ^d`. -/
theorem isRelativelySeparated_iff_exists_ncard_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} :
    IsRelativelySeparated X ↔
      ∃ M : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
        (X ∩ ({x} + unitCube d)).Finite ∧ (X ∩ ({x} + unitCube d)).ncard ≤ M := by
  rw [isRelativelySeparated_iff]
  constructor
  · intro h
    refine ⟨ENat.lift _ h, fun x ↦ ?_⟩
    have hx : (X ∩ ({x} + unitCube d)).encard ≤ (ENat.lift _ h : ℕ∞) := by
      rw [ENat.natCast_lift]
      exact le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦ (X ∩ ({y} + unitCube d)).encard) x
    exact Set.encard_le_coe_iff_finite_ncard_le.mp hx
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENat.natCast_lt_top M)
    exact Set.encard_le_coe_iff_finite_ncard_le.mpr (hM x)

/-- Monotonicity of relative separation under set inclusion. -/
theorem IsRelativelySeparated.mono {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : IsRelativelySeparated Y) (hXY : X ⊆ Y) : IsRelativelySeparated X := by
  rw [isRelativelySeparated_iff] at hY ⊢
  refine lt_of_le_of_lt (iSup_mono fun x ↦ ?_) hY
  exact Set.encard_le_encard (Set.inter_subset_inter_left _ hXY)

/-- The empty set in `ℝ^d` is relatively separated. -/
@[simp]
theorem isRelativelySeparated_empty (d : ℕ) :
    IsRelativelySeparated (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isRelativelySeparated_iff_exists_ncard_le]
  exact ⟨0, fun x ↦ by simp⟩

/-- Every singleton in `ℝ^d` is relatively separated. -/
@[simp]
theorem isRelativelySeparated_singleton {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    IsRelativelySeparated ({y} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isRelativelySeparated_iff_exists_ncard_le]
  refine ⟨1, fun x ↦ ?_⟩
  have hsub : ({y} ∩ ({x} + unitCube d)) ⊆ {y} := Set.inter_subset_left
  exact ⟨(Set.finite_singleton y).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_singleton y)).trans (by simp)⟩

/-- Canonical embedding of an integer vector `m : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
private def intVec {d : ℕ} (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))

private lemma intVec_apply {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    intVec m i = (m i : ℝ) := rfl

private lemma intVec_injective (d : ℕ) : Function.Injective (intVec (d := d)) := by
  intro m₁ m₂ h
  ext i
  have hi : (m₁ i : ℝ) = (m₂ i : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  exact Int.cast_injective hi

/-- Every relatively separated subset of `ℝ^d` is countable, as it is covered by the countable
family of integer-translated unit cubes `m + [0, 1]^d` (`m ∈ ℤ^d`), each meeting `X` in a finite
set. -/
theorem IsRelativelySeparated.countable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) : Countable X := by
  obtain ⟨M, hM⟩ := isRelativelySeparated_iff_exists_ncard_le.mp hX
  rw [Set.countable_coe_iff]
  have hcov : X ⊆ ⋃ m : Fin d → ℤ, X ∩ ({intVec m} + unitCube d) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨fun i ↦ ⌊y i⌋, hy, ?_⟩
    rw [mem_singleton_add_unitCube_iff]
    intro i
    exact ⟨Int.floor_le (y i), (Int.lt_floor_add_one (y i)).le⟩
  exact (Set.countable_iUnion fun m ↦ (hM (intVec m)).1.countable).mono hcov

/-- The standard integer lattice `ℤ^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def intLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun m : Fin d → ℤ ↦ WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))

lemma intLattice_def (d : ℕ) :
    intLattice d = Set.range fun m : Fin d → ℤ ↦ WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ)) := by
  rfl

/-- The integer lattice `ℤ^d ⊆ ℝ^d` is nonempty for every dimension `d : ℕ`. -/
theorem nonempty_intLattice (d : ℕ) : (intLattice d).Nonempty :=
  ⟨intVec 0, 0, rfl⟩

/-- The integer lattice `ℤ^d ⊆ ℝ^d` is relatively separated for every dimension `d : ℕ`, with at
most `2^d` lattice points in any translate of `[0, 1]^d`. -/
theorem isRelativelySeparated_intLattice (d : ℕ) :
    IsRelativelySeparated (intLattice d) := by
  classical
  rw [isRelativelySeparated_iff_exists_ncard_le]
  refine ⟨2 ^ d, fun x ↦ ?_⟩
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun i : Fin d ↦ ({⌊x i⌋, ⌊x i⌋ + 1} : Finset ℤ)
  have hsub : intLattice d ∩ ({x} + unitCube d) ⊆ intVec '' (B : Set (Fin d → ℤ)) := by
    rintro y ⟨⟨m, rfl⟩, hx⟩
    rw [mem_singleton_add_unitCube_iff] at hx
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    obtain ⟨hlo, hhi⟩ := hx i
    change x i ≤ (m i : ℝ) at hlo
    change (m i : ℝ) ≤ x i + 1 at hhi
    have h1 : ⌊x i⌋ ≤ m i := by
      by_contra! hlt
      have hle : m i + 1 ≤ ⌊x i⌋ := hlt
      have hle' : (m i : ℝ) + 1 ≤ (⌊x i⌋ : ℝ) := by exact_mod_cast hle
      have hfl := Int.floor_le (x i)
      linarith
    have h2 : m i ≤ ⌊x i⌋ + 1 := by
      by_contra! hlt
      have hle : ⌊x i⌋ + 2 ≤ m i := by omega
      have hle' : (⌊x i⌋ : ℝ) + 2 ≤ (m i : ℝ) := by exact_mod_cast hle
      have hfl := Int.lt_floor_add_one (x i)
      linarith
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hBfin : (intVec '' (B : Set (Fin d → ℤ))).Finite := B.finite_toSet.image intVec
  refine ⟨hBfin.subset hsub, ?_⟩
  calc
    (intLattice d ∩ ({x} + unitCube d)).ncard
      ≤ (intVec '' (B : Set (Fin d → ℤ))).ncard := Set.ncard_le_ncard hsub hBfin
    _ ≤ (B : Set (Fin d → ℤ)).ncard := Set.ncard_image_le B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ = ∏ i : Fin d, ({⌊x i⌋, ⌊x i⌋ + 1} : Finset ℤ).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin d, 2 := by gcongr with i; exact Finset.card_insert_le _ _
    _ = 2 ^ d := by simp

/-- For every positive dimension `d > 0`, the integer lattice `ℤ^d ⊆ ℝ^d` is infinite. -/
theorem infinite_intLattice {d : ℕ} (hd : 0 < d) : (intLattice d).Infinite := by
  let f : ℤ → EuclideanSpace ℝ (Fin d) := fun z ↦ intVec (fun _ ↦ z)
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    have hm := intVec_injective d h
    exact congr_fun hm ⟨0, hd⟩
  have hf_sub : Set.range f ⊆ intLattice d := by
    rintro _ ⟨z, rfl⟩
    exact ⟨fun _ ↦ z, rfl⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hf_sub

end UnitCubeAndRelativelySeparated

/-! ### Polynomial weight and coordinatewise $\ell^\infty$ norm -/

section PolyWeightAndLinfNorm

/-- The polynomial weight function `ν_s(x) = (1 + ‖x‖)^s` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def polyWeight {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖) ^ s

lemma polyWeight_def {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyWeight s x = (1 + ‖x‖) ^ s := by rfl

/-- The polynomial weight `ν_s(x) = (1 + ‖x‖)^s` is strictly positive for all `s : ℝ` and
`x : ℝ^d`. -/
theorem polyWeight_pos {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < polyWeight s x := by
  have h1 : 0 < 1 + ‖x‖ := by positivity
  exact Real.rpow_pos_of_pos h1 s

@[simp, grind =]
theorem polyWeight_zero {d : ℕ} (s : ℝ) :
    polyWeight s (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [polyWeight_def]

@[simp, grind =]
theorem polyWeight_neg {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyWeight s (-x) = polyWeight s x := by
  simp [polyWeight_def]

/-- Symmetry of the polynomial weight on differences: `ν_s(x - y) = ν_s(y - x)`. -/
theorem polyWeight_sub_comm {d : ℕ} (s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    polyWeight s (x - y) = polyWeight s (y - x) := by
  rw [polyWeight_def, polyWeight_def, norm_sub_rev]

/-- For `s ≥ 0`, the polynomial weight satisfies `1 ≤ ν_s(x)`. -/
theorem one_le_polyWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ polyWeight s x := by
  rw [polyWeight_def]
  exact Real.one_le_rpow (by linarith [norm_nonneg x]) hs

/-- Power law `(ν_s(x))^t = ν_{s t}(x)` for polynomial weights. -/
theorem polyWeight_rpow {d : ℕ} (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (polyWeight s x) ^ t = polyWeight (s * t) x := by
  rw [polyWeight_def, polyWeight_def, ← Real.rpow_mul (by positivity)]

/-- Multiplicative inverse of the polynomial weight: `(ν_s(x))⁻¹ = (1 + ‖x‖)^(-s)`. -/
theorem inv_polyWeight {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (polyWeight s x)⁻¹ = (1 + ‖x‖) ^ (-s) := by
  rw [polyWeight_def, Real.rpow_neg (by positivity)]

/-- Submultiplicativity of the polynomial weight for `s ≥ 0`:
`ν_s(x + y) ≤ ν_s(x) * ν_s(y)`. -/
theorem polyWeight_add_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x y : EuclideanSpace ℝ (Fin d)) :
    polyWeight s (x + y) ≤ polyWeight s x * polyWeight s y := by
  rw [polyWeight_def, polyWeight_def, polyWeight_def,
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  have htri := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith

/-- Strict quasi-triangle inequality for the polynomial weight when `s > 0`:
`ν_s(k - l) < 2^s * (ν_s(k - n) + ν_s(n - l))`. -/
theorem polyWeight_sub_lt_two_rpow_mul_add {d : ℕ} {s : ℝ} (hs : 0 < s)
    (k l n : EuclideanSpace ℝ (Fin d)) :
    polyWeight s (k - l) < (2 : ℝ) ^ s * (polyWeight s (k - n) + polyWeight s (n - l)) := by
  have htri : 1 + ‖k - l‖ < (1 + ‖k - n‖) + (1 + ‖n - l‖) := by
    have h' : ‖k - l‖ ≤ ‖k - n‖ + ‖n - l‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (k - n) (n - l)
    linarith
  have hstrict : (1 + ‖k - l‖) ^ s < ((1 + ‖k - n‖) + (1 + ‖n - l‖)) ^ s :=
    Real.rpow_lt_rpow (by positivity) htri hs
  have hmax : ((1 + ‖k - n‖) + (1 + ‖n - l‖)) ^ s ≤
      (2 : ℝ) ^ s * ((1 + ‖k - n‖) ^ s + (1 + ‖n - l‖) ^ s) := by
    let M := max (1 + ‖k - n‖) (1 + ‖n - l‖)
    have hM_pos : 0 ≤ M := by positivity
    calc
      ((1 + ‖k - n‖) + (1 + ‖n - l‖)) ^ s
        ≤ (2 * M) ^ s := by
          refine Real.rpow_le_rpow (by positivity) ?_ hs.le
          have h1 : 1 + ‖k - n‖ ≤ M := le_max_left _ _
          have h2 : 1 + ‖n - l‖ ≤ M := le_max_right _ _
          linarith
      _ = (2 : ℝ) ^ s * M ^ s := Real.mul_rpow zero_le_two hM_pos
      _ ≤ (2 : ℝ) ^ s * ((1 + ‖k - n‖) ^ s + (1 + ‖n - l‖) ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_choice (1 + ‖k - n‖) (1 + ‖n - l‖) with hM | hM
          · change M = 1 + ‖k - n‖ at hM
            rw [hM]
            linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖n - l‖) s]
          · change M = 1 + ‖n - l‖ at hM
            rw [hM]
            linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖k - n‖) s]
  exact hstrict.trans_le hmax

/-- Non-strict quasi-triangle inequality for the polynomial weight when `s ≥ 0`:
`ν_s(k - l) ≤ 2^s * (ν_s(k - n) + ν_s(n - l))`. -/
theorem polyWeight_sub_le_two_rpow_mul_add {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (k l n : EuclideanSpace ℝ (Fin d)) :
    polyWeight s (k - l) ≤ (2 : ℝ) ^ s * (polyWeight s (k - n) + polyWeight s (n - l)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [polyWeight_def]
  · exact (polyWeight_sub_lt_two_rpow_mul_add hs_pos k l n).le

/-- The coordinatewise `ℓ^∞` norm `|x|_∞ = ‖WithLp.ofLp x‖` on `EuclideanSpace ℝ (Fin d)`. -/
def linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.ofLp x‖

lemma linfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm x = ‖WithLp.ofLp x‖ := by rfl

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm x :=
  norm_nonneg (WithLp.ofLp x)

@[simp, grind =]
theorem linfNorm_zero {d : ℕ} : linfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linfNorm_def]

@[simp, grind =]
theorem linfNorm_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm (-x) = linfNorm x := by
  simp [linfNorm_def]

/-- Symmetry of `linfNorm` on differences: `|x - y|_∞ = |y - x|_∞`. -/
theorem linfNorm_sub_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    linfNorm (x - y) = linfNorm (y - x) := by
  rw [linfNorm_def, linfNorm_def, WithLp.ofLp_sub, WithLp.ofLp_sub, norm_sub_rev]

/-- Each coordinate's absolute value is bounded by `linfNorm x`. -/
theorem abs_apply_le_linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ linfNorm x := by
  simpa [linfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i

/-- For `r ≥ 0`, `linfNorm x ≤ r` holds if and only if `|x i| ≤ r` for every coordinate `i`. -/
theorem linfNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    linfNorm x ≤ r ↔ ∀ i : Fin d, |x i| ≤ r := by
  simpa [linfNorm_def, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := WithLp.ofLp x) hr)

/-- The `ℓ^∞` coordinate norm is bounded above by the Euclidean `L^2` norm:
`|z|_∞ ≤ ‖z‖` for all `z ∈ ℝ^d`. -/
theorem linfNorm_le_norm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    linfNorm z ≤ ‖z‖ := by
  rw [linfNorm_le_iff (norm_nonneg z)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

end PolyWeightAndLinfNorm

/-! ### Integer-shell lattice summation infrastructure -/

section LatticeShellBounds

private lemma real_cast_natAbs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have hcast : ((z.natAbs : ℕ) : ℝ) = ((z.natAbs : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    have hz' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [hcast, h1, abs_of_nonneg hz']
  · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    have hz' : (z : ℝ) < 0 := by exact_mod_cast hz
    rw [hcast, h1, Int.cast_neg, abs_of_neg hz']

/-- The coordinatewise `ℓ^∞` norm of an integer vector `m : Fin d → ℤ`, valued in `ℕ`. -/
private def intLinf {d : ℕ} (m : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (m i).natAbs

private lemma intLinf_zero (d : ℕ) : intLinf (0 : Fin d → ℤ) = 0 := by
  simp [intLinf]

private lemma natAbs_le_intLinf {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    (m i).natAbs ≤ intLinf m :=
  Finset.le_sup (f := fun j : Fin d ↦ (m j).natAbs) (Finset.mem_univ i)

private lemma intLinf_le_iff {d : ℕ} {m : Fin d → ℤ} {N : ℕ} :
    intLinf m ≤ N ↔ ∀ i : Fin d, (m i).natAbs ≤ N := by
  simp [intLinf]

private lemma intLinf_pos_of_ne_zero {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    1 ≤ intLinf m := by
  by_contra! hlt
  apply hm
  ext i
  have hi : (m i).natAbs ≤ 0 := (natAbs_le_intLinf m i).trans (by omega)
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)

/-- Finite box of integer vectors `m : Fin d → ℤ` with `intLinf m ≤ N`. -/
private def intBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma mem_intBox_iff {d N : ℕ} {m : Fin d → ℤ} :
    m ∈ intBox d N ↔ intLinf m ≤ N := by
  rw [intBox, Fintype.mem_piFinset, intLinf_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]
  omega

/-- Finite `ℓ^∞`-shell of integer vectors `m : Fin d → ℤ` with `intLinf m = N`. -/
private def intShell (d N : ℕ) : Finset (Fin d → ℤ) :=
  (intBox d N).filter fun m ↦ intLinf m = N

private lemma mem_intShell_iff {d N : ℕ} {m : Fin d → ℤ} :
    m ∈ intShell d N ↔ intLinf m = N := by
  rw [intShell, Finset.mem_filter, mem_intBox_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- For `N ≥ 1`, the `ℓ^∞` shell `{m ∈ ℤ^d | |m|_∞ = N}` has cardinality at most
`2 * d * (2 * N + 1) ^ (d - 1)`. -/
private lemma card_intShell_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (intShell d N).card ≤ 2 * d * (2 * N + 1) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : intShell 0 N = ∅ := by
      ext m
      simp only [mem_intShell_iff, Finset.notMem_empty, iff_false]
      have h0 : intLinf m = 0 := by simp [intLinf]
      omega
    simp [hemp]
  · classical
    let face (p : Fin d × Bool) : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun j : Fin d ↦
        if j = p.1 then {Bool.rec (-(N : ℤ)) (N : ℤ) p.2}
        else Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hsub : intShell d N ⊆ Finset.univ.biUnion face := by
      intro m hm
      rw [mem_intShell_iff] at hm
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin d ↦ (m i).natAbs)
      change intLinf m = (m i₀).natAbs at hi₀
      have hmi₀ : (m i₀).natAbs = N := hm ▸ hi₀.symm
      rcases Int.natAbs_eq_iff.mp hmi₀ with hpos | hneg
      · refine Finset.mem_biUnion.mpr ⟨(i₀, true), Finset.mem_univ _, ?_⟩
        rw [Fintype.mem_piFinset]
        intro j
        by_cases hj : j = i₀
        · subst hj; simp [hpos]
        · simp only [hj, ↓reduceIte, Finset.mem_Icc]
          have hle := (natAbs_le_intLinf m j).trans hm.le
          omega
      · refine Finset.mem_biUnion.mpr ⟨(i₀, false), Finset.mem_univ _, ?_⟩
        rw [Fintype.mem_piFinset]
        intro j
        by_cases hj : j = i₀
        · subst hj; simp [hneg]
        · simp only [hj, ↓reduceIte, Finset.mem_Icc]
          have hle := (natAbs_le_intLinf m j).trans hm.le
          omega
    have hface_card : ∀ p : Fin d × Bool, (face p).card = (2 * N + 1) ^ (d - 1) := by
      rintro ⟨i₀, b⟩
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        rw [Int.card_Icc]; omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      have herase : ∀ j ∈ Finset.univ.erase i₀,
          (if j = i₀ then ({Bool.rec (-(N : ℤ)) (N : ℤ) b} : Finset ℤ)
            else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        intro j hj
        have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [hjne, hIcc]
      rw [Finset.prod_congr rfl herase, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    calc
      (intShell d N).card
        ≤ (Finset.univ.biUnion face).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Bool)), (face p).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ (Finset.univ : Finset (Fin d × Bool)), (2 * N + 1) ^ (d - 1) :=
          Finset.sum_congr rfl fun p _ ↦ hface_card p
      _ = (Fintype.card (Fin d × Bool)) * (2 * N + 1) ^ (d - 1) := by simp
      _ = 2 * d * (2 * N + 1) ^ (d - 1) := by
          have hcard : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
          rw [hcard]

/-- Tail bound on `ℕ`: for `s > d` and any `K ≥ 1`,
`∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s) ≤ (1 + 1 / (s - d)) * (K : ℝ) ^ ((d : ℝ) - s)`. -/
private lemma summable_and_tsum_tail_rpow_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s)
    {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun j : ℕ ↦ ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s)) ∧
      (∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s)) ≤
        (1 + 1 / (s - (d : ℝ))) * (K : ℝ) ^ ((d : ℝ) - s) := by
  let a : ℝ := (d : ℝ) - 1 - s
  have ha : a < -1 := by dsimp [a]; linarith
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsum_full : Summable (fun n : ℕ ↦ (n : ℝ) ^ a) := Real.summable_nat_rpow.mpr ha
  have hsum_shift : Summable (fun j : ℕ ↦ ((j + K : ℕ) : ℝ) ^ a) :=
    (summable_nat_add_iff K).mpr hsum_full
  refine ⟨hsum_shift, ?_⟩
  let f : ℝ → ℝ := fun x ↦ x ^ a
  have hanti : AntitoneOn f (Set.Ici (K : ℝ)) := by
    intro x hx y _hy hxy
    dsimp [f]
    exact Real.rpow_le_rpow_of_nonpos (hK_pos.trans_le hx) hxy (by linarith)
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi (K : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha hK_pos
  have hnn : ∀ t ∈ Set.Ioi (K : ℝ), 0 ≤ f t := fun t ht ↦
    Real.rpow_nonneg (hK_pos.trans ht).le a
  have htail_le : (∑' n : ℕ, f ((n + K + 1 : ℕ) : ℝ)) ≤ ∫ x in Set.Ioi (K : ℝ), f x :=
    hanti.tsum_comp_add_le_integral K hint hnn
  have hint_eq : ∫ x in Set.Ioi (K : ℝ), f x = (K : ℝ) ^ ((d : ℝ) - s) / (s - (d : ℝ)) := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt ha hK_pos]
    have hexp : a + 1 = (d : ℝ) - s := by dsimp [a]; ring
    rw [hexp]
    have hne : (d : ℝ) - s ≠ 0 := by linarith
    have hne' : s - (d : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hsplit : (∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ a) =
      (K : ℝ) ^ a + ∑' n : ℕ, f ((n + K + 1 : ℕ) : ℝ) := by
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp [f]
    congr 2
    omega
  have hfirst : (K : ℝ) ^ a ≤ (K : ℝ) ^ ((d : ℝ) - s) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) ?_
    dsimp [a]
    linarith
  calc
    (∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ a)
      = (K : ℝ) ^ a + ∑' n : ℕ, f ((n + K + 1 : ℕ) : ℝ) := hsplit
    _ ≤ (K : ℝ) ^ ((d : ℝ) - s) + ∫ x in Set.Ioi (K : ℝ), f x := add_le_add hfirst htail_le
    _ = (K : ℝ) ^ ((d : ℝ) - s) + (K : ℝ) ^ ((d : ℝ) - s) / (s - (d : ℝ)) := by rw [hint_eq]
    _ = (1 + 1 / (s - (d : ℝ))) * (K : ℝ) ^ ((d : ℝ) - s) := by ring

/-- Tail series over `{m : Fin d → ℤ | K ≤ intLinf m}` of `(intLinf m : ℝ) ^ (-s)` for `K ≥ 1` and
`s > d`, bounded explicitly by `2 * d * 4 ^ (d - 1) * (1 + 1 / (s - d)) * K ^ (d - s)`. -/
private lemma summable_and_tsum_intLinf_tail_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s)
    {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun m : {m : Fin d → ℤ | K ≤ intLinf m} ↦ (intLinf m.1 : ℝ) ^ (-s)) ∧
      (∑' m : {m : Fin d → ℤ | K ≤ intLinf m}, (intLinf m.1 : ℝ) ^ (-s)) ≤
        (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) *
          (K : ℝ) ^ ((d : ℝ) - s) := by
  classical
  let Ctail : ℝ :=
    (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) * (K : ℝ) ^ ((d : ℝ) - s)
  obtain ⟨hsum_tail, hbound_tail⟩ := summable_and_tsum_tail_rpow_le hs hK
  have hfin_le : ∀ F : Finset {m : Fin d → ℤ | K ≤ intLinf m},
      (∑ m ∈ F, (intLinf m.1 : ℝ) ^ (-s)) ≤ Ctail := by
    intro F
    let Nmax : ℕ := F.sup (fun m ↦ intLinf m.1)
    let J : ℕ := Nmax + 1 - K
    let F' : Finset (Fin d → ℤ) := F.image Subtype.val
    have hF_eq : (∑ m ∈ F, (intLinf m.1 : ℝ) ^ (-s)) =
        ∑ m ∈ F', (intLinf m : ℝ) ^ (-s) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Subtype.ext hab
    have hF'_sub : F' ⊆ (Finset.range J).biUnion (fun j ↦ intShell d (j + K)) := by
      intro m hm
      obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hm
      have huK : K ≤ intLinf u.1 := u.2
      have hm_le : intLinf u.1 ≤ Nmax :=
        Finset.le_sup (f := fun v : {m : Fin d → ℤ | K ≤ intLinf m} ↦ intLinf v.1) huF
      refine Finset.mem_biUnion.mpr ⟨intLinf u.1 - K, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.sub_lt_sub_right huK (Nat.lt_succ_of_le hm_le)
      · rw [mem_intShell_iff]
        exact (Nat.sub_add_cancel huK).symm
    have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint (fun j ↦ intShell d (j + K)) := by
      intro j₁ _ j₂ _ hjne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have h1 := mem_intShell_iff.mp hm₁
      have h2 := mem_intShell_iff.mp hm₂
      exact hjne (Nat.add_right_cancel (h1.symm.trans h2))
    have hshell_bound : ∀ j : ℕ,
        (∑ m ∈ intShell d (j + K), (intLinf m : ℝ) ^ (-s)) ≤
          (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) * ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s) := by
      intro j
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hemp : intShell 0 (j + K) = ∅ := by
          ext m
          simp only [mem_intShell_iff, Finset.notMem_empty, iff_false]
          have h0 : intLinf m = 0 := by simp [intLinf]
          omega
        simp [hemp]
      · have hjK : 1 ≤ j + K := by omega
        have hjK_pos : 0 < ((j + K : ℕ) : ℝ) := by exact_mod_cast hjK
        have hcongr : ∀ m ∈ intShell d (j + K),
            (intLinf m : ℝ) ^ (-s) = ((j + K : ℕ) : ℝ) ^ (-s) := by
          intro m hm
          rw [mem_intShell_iff.mp hm]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((intShell d (j + K)).card : ℝ) ≤
            (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) * ((j + K : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
          have hc := card_intShell_le d hjK
          have h24 : 2 * (j + K) + 1 ≤ 4 * (j + K) := by omega
          have hpow : (2 * (j + K) + 1) ^ (d - 1) ≤ (4 * (j + K)) ^ (d - 1) :=
            Nat.pow_le_pow_left h24 (d - 1)
          have hnat : (intShell d (j + K)).card ≤
              2 * d * 4 ^ (d - 1) * (j + K) ^ (d - 1) := by
            calc
              (intShell d (j + K)).card
                ≤ 2 * d * (2 * (j + K) + 1) ^ (d - 1) := hc
              _ ≤ 2 * d * (4 * (j + K)) ^ (d - 1) := Nat.mul_le_mul_left _ hpow
              _ = 2 * d * 4 ^ (d - 1) * (j + K) ^ (d - 1) := by rw [Nat.mul_pow]; ring
          have hreal : ((intShell d (j + K)).card : ℝ) ≤
              ((2 * d * 4 ^ (d - 1) * (j + K) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          refine hreal.trans_eq ?_
          push_cast
          rw [Real.rpow_natCast]
        have hexp : ((d - 1 : ℕ) : ℝ) + (-s) = (d : ℝ) - 1 - s := by
          have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub hd, Nat.cast_one]
          rw [hd1]
          ring
        calc
          ((intShell d (j + K)).card : ℝ) * ((j + K : ℕ) : ℝ) ^ (-s)
            ≤ ((2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) * ((j + K : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ)) *
                ((j + K : ℕ) : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) *
                (((j + K : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ) * ((j + K : ℕ) : ℝ) ^ (-s)) := by ring
          _ = (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) * ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s) := by
              rw [← Real.rpow_add hjK_pos, hexp]
    calc
      (∑ m ∈ F, (intLinf m.1 : ℝ) ^ (-s))
        = ∑ m ∈ F', (intLinf m : ℝ) ^ (-s) := hF_eq
      _ ≤ ∑ m ∈ (Finset.range J).biUnion (fun j ↦ intShell d (j + K)),
            (intLinf m : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ ↦ by positivity
      _ = ∑ j ∈ Finset.range J, ∑ m ∈ intShell d (j + K), (intLinf m : ℝ) ^ (-s) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.range J,
            (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) * ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s) :=
          Finset.sum_le_sum fun j _ ↦ hshell_bound j
      _ = (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) *
            ∑ j ∈ Finset.range J, ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) *
            (∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ ((d : ℝ) - 1 - s)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_tail.sum_le_tsum (Finset.range J) fun j _ ↦ by positivity
      _ ≤ (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1)) *
            ((1 + 1 / (s - (d : ℝ))) * (K : ℝ) ^ ((d : ℝ) - s)) :=
          mul_le_mul_of_nonneg_left hbound_tail (by positivity)
      _ = Ctail := by dsimp [Ctail]; ring
  have hsum : Summable (fun m : {m : Fin d → ℤ | K ≤ intLinf m} ↦ (intLinf m.1 : ℝ) ^ (-s)) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

/-- Full lattice series over `Fin d → ℤ` of `(1 + intLinf m) ^ (-s)` for `s > d`. -/
private lemma summable_and_tsum_one_add_intLinf_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ Clat > 0,
      Summable (fun m : Fin d → ℤ ↦ (1 + (intLinf m : ℝ)) ^ (-s)) ∧
        (∑' m : Fin d → ℤ, (1 + (intLinf m : ℝ)) ^ (-s)) ≤ Clat := by
  classical
  obtain ⟨hsum1, hle1⟩ := summable_and_tsum_intLinf_tail_le hs (le_rfl : 1 ≤ 1)
  let C1 : ℝ :=
    (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) * ((1 : ℕ) : ℝ) ^ ((d : ℝ) - s)
  refine ⟨1 + C1, by positivity, ?_⟩
  have hfin_le : ∀ F : Finset (Fin d → ℤ),
      (∑ m ∈ F, (1 + (intLinf m : ℝ)) ^ (-s)) ≤ 1 + C1 := by
    intro F
    let Fne : Finset (Fin d → ℤ) := F.erase 0
    have hsub_ins : F ⊆ insert 0 Fne := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; exact Finset.mem_insert_self 0 Fne
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hm0, hm⟩)
    have h0_not_mem : (0 : Fin d → ℤ) ∉ Fne := Finset.notMem_erase 0 F
    have hsplit_le : (∑ m ∈ F, (1 + (intLinf m : ℝ)) ^ (-s)) ≤
        1 + ∑ m ∈ Fne, (1 + (intLinf m : ℝ)) ^ (-s) := by
      calc
        (∑ m ∈ F, (1 + (intLinf m : ℝ)) ^ (-s))
          ≤ ∑ m ∈ insert (0 : Fin d → ℤ) Fne, (1 + (intLinf m : ℝ)) ^ (-s) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ins fun _ _ _ ↦ by positivity
        _ = (1 + (intLinf (0 : Fin d → ℤ) : ℝ)) ^ (-s) +
              ∑ m ∈ Fne, (1 + (intLinf m : ℝ)) ^ (-s) :=
            Finset.sum_insert h0_not_mem
        _ = 1 + ∑ m ∈ Fne, (1 + (intLinf m : ℝ)) ^ (-s) := by
            rw [intLinf_zero]; simp
    have hpos : (∑ m ∈ Fne, (1 + (intLinf m : ℝ)) ^ (-s)) ≤ C1 := by
      let g : {m // m ∈ Fne} → {m : Fin d → ℤ | 1 ≤ intLinf m} :=
        fun u ↦ ⟨u.1, intLinf_pos_of_ne_zero (Finset.ne_of_mem_erase u.2)⟩
      have hg_inj : Function.Injective g := fun u₁ u₂ h ↦
        Subtype.ext (congr_arg (Subtype.val : {m : Fin d → ℤ | 1 ≤ intLinf m} → (Fin d → ℤ)) h)
      let Fpos : Finset {m : Fin d → ℤ | 1 ≤ intLinf m} := Fne.attach.image g
      have hle_dom : (∑ m ∈ Fne, (1 + (intLinf m : ℝ)) ^ (-s)) ≤
          ∑ u ∈ Fpos, (intLinf u.1 : ℝ) ^ (-s) := by
        rw [← Finset.sum_attach Fne]
        dsimp [Fpos]
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hg_inj h)]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hu1 : 1 ≤ intLinf u.1 := (g u).2
        have hu1' : (0 : ℝ) < (intLinf u.1 : ℝ) := by exact_mod_cast hu1
        exact Real.rpow_le_rpow_of_nonpos hu1' (by linarith) (by linarith)
      exact hle_dom.trans ((hsum1.sum_le_tsum Fpos fun _ _ ↦ by positivity).trans hle1)
    linarith
  have hsum : Summable (fun m : Fin d → ℤ ↦ (1 + (intLinf m : ℝ)) ^ (-s)) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

/-- Floor-cube assignment: for any anchor `x ∈ ℝ^d` and point `y ∈ ℝ^d`, let
`floorShift x y : Fin d → ℤ := fun i ↦ ⌊y i - x i⌋`. -/
private noncomputable def floorShift {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊y i - x i⌋

private lemma mem_shift_unitCube_floorShift {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ ({x + intVec (floorShift x y)} : Set (EuclideanSpace ℝ (Fin d))) + unitCube d := by
  rw [mem_singleton_add_unitCube_iff]
  intro i
  simp only [PiLp.add_apply, intVec_apply, floorShift, Set.mem_Icc]
  have h1 := Int.floor_le (y i - x i)
  have h2 := (Int.lt_floor_add_one (y i - x i)).le
  exact ⟨by linarith, by linarith⟩

private lemma intLinf_floorShift_le_one_add_linfNorm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (intLinf (floorShift x y) : ℝ) ≤ 1 + linfNorm (x - y) := by
  rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with hemp | hne
  · have h0 : intLinf (floorShift x y) = 0 := by rw [intLinf, hemp, Finset.sup_empty]; rfl
    rw [h0]; simp; linarith [linfNorm_nonneg (x - y)]
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne
        (fun i : Fin d ↦ (floorShift x y i).natAbs)
    change intLinf (floorShift x y) = (floorShift x y i₀).natAbs at hi₀
    rw [hi₀, real_cast_natAbs]
    have hfl1 := Int.floor_le (y i₀ - x i₀)
    have hfl2 := (Int.lt_floor_add_one (y i₀ - x i₀)).le
    have habs_coord : |y i₀ - x i₀| ≤ linfNorm (x - y) := by
      have h := abs_apply_le_linfNorm (x - y) i₀
      simpa [PiLp.sub_apply, abs_sub_comm] using h
    rw [abs_le] at habs_coord ⊢
    dsimp [floorShift]
    exact ⟨by linarith, by linarith⟩

private lemma half_one_add_intLinf_le_one_add_norm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (1 + (intLinf (floorShift x y) : ℝ)) / 2 ≤ 1 + ‖x - y‖ := by
  have h1 := intLinf_floorShift_le_one_add_linfNorm x y
  have h2 := linfNorm_le_norm (x - y)
  have h3 := linfNorm_nonneg (x - y)
  linarith

private lemma intLinf_floorShift_ge_of_linfNorm_gt {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (hgt : (K : ℝ) < linfNorm (x - y)) :
    K ≤ intLinf (floorShift x y) := by
  by_contra! hlt
  have hle : linfNorm (x - y) ≤ (K : ℝ) := by
    rw [linfNorm_le_iff (Nat.cast_nonneg K)]
    intro i
    have hm : (floorShift x y i).natAbs ≤ K - 1 := by
      have := natAbs_le_intLinf (floorShift x y) i
      omega
    have hm_real : |(floorShift x y i : ℝ)| ≤ ((K : ℝ) - 1) := by
      have h1 : ((floorShift x y i).natAbs : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hm
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        have hKpos : 1 ≤ K := by omega
        rw [Nat.cast_sub hKpos, Nat.cast_one]
      rwa [real_cast_natAbs, hK1] at h1
    rw [abs_le] at hm_real
    have hfl1 := Int.floor_le (y i - x i)
    have hfl2 := (Int.lt_floor_add_one (y i - x i)).le
    dsimp [floorShift] at hm_real
    simp only [PiLp.sub_apply]
    rw [abs_sub_comm, abs_le]
    exact ⟨by linarith, by linarith⟩
  linarith

private lemma intLinf_floorShift_le_one_add_norm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (intLinf (floorShift x y) : ℝ) ≤ 1 + ‖x - y‖ :=
  (intLinf_floorShift_le_one_add_linfNorm x y).trans (by linarith [linfNorm_le_norm (x - y)])

/-- Given a finite set `F` of elements projecting via `val : α → EuclideanSpace ℝ (Fin d)` into `X`
such that `val u ∈ {x + intVec (φ u)} + unitCube d`, each fiber `{u ∈ F | φ u = m}` has cardinality
at most `M` when `X` meets every unit-cube translate in at most `M` points. -/
private lemma fiber_card_le_of_unitCube_bound {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {M : ℕ} (hM : ∀ z : EuclideanSpace ℝ (Fin d),
      (X ∩ ({z} + unitCube d)).Finite ∧ (X ∩ ({z} + unitCube d)).ncard ≤ M)
    {α β : Type*} [DecidableEq β] (F : Finset α) (val : α → EuclideanSpace ℝ (Fin d))
    (hval_inj : Function.Injective val) (hval_mem : ∀ u ∈ F, val u ∈ X)
    (φ : α → β) (vec : β → Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d))
    (hshift : ∀ u ∈ F, val u ∈ ({x + intVec (vec (φ u))} : Set (EuclideanSpace ℝ (Fin d))) +
      unitCube d)
    (m : β) :
    ({u ∈ F | φ u = m}).card ≤ M := by
  let Sm : Set (EuclideanSpace ℝ (Fin d)) := X ∩ ({x + intVec (vec m)} + unitCube d)
  have hSm_fin : Sm.Finite := (hM (x + intVec (vec m))).1
  have hSm_card : Sm.ncard ≤ M := (hM (x + intVec (vec m))).2
  have hmap_sub : (val '' (({u ∈ F | φ u = m} : Finset α) : Set α)) ⊆ Sm := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    refine ⟨hval_mem u hu.1, ?_⟩
    simpa [hu.2] using hshift u hu.1
  calc
    ({u ∈ F | φ u = m}).card
      = (({u ∈ F | φ u = m} : Finset α) : Set α).ncard := (Set.ncard_coe_finset _).symm
    _ = (val '' (({u ∈ F | φ u = m} : Finset α) : Set α)).ncard :=
        (Set.ncard_image_of_injective _ hval_inj).symm
    _ ≤ Sm.ncard := Set.ncard_le_ncard hmap_sub hSm_fin
    _ ≤ M := hSm_card

end LatticeShellBounds

/-! ### Uniform series and off-diagonal convolution bounds -/

section UniformSeriesAndConvolution

/-- For a relatively separated subset `X ⊆ ℝ^d` and `s > d`, there is a constant `C > 0`
uniformly bounding all finite partial sums of `(1 + ‖x - k‖)^(-s)` over `k ∈ X` across all
`x ∈ ℝ^d`. -/
private lemma exists_finset_sum_one_add_norm_sub_rpow_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin d)) (F : Finset X),
      (∑ k ∈ F, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) ≤ C := by
  classical
  obtain ⟨M, hM⟩ := isRelativelySeparated_iff_exists_ncard_le.mp hX
  obtain ⟨Clat, hClat_pos, hsum_lat, hle_lat⟩ := summable_and_tsum_one_add_intLinf_le hs
  have hs_nonneg : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨((M : ℝ) + 1) * (2 : ℝ) ^ s * Clat, by positivity, fun x F ↦ ?_⟩
  let φ : X → (Fin d → ℤ) := fun k ↦ floorShift x k.1
  let Im : Finset (Fin d → ℤ) := F.image φ
  have hfiber_card : ∀ m ∈ Im, ({k ∈ F | φ k = m}).card ≤ M := fun m _ ↦
    fiber_card_le_of_unitCube_bound hM F Subtype.val Subtype.val_injective (fun k _ ↦ k.2)
      φ id x (fun k _ ↦ mem_shift_unitCube_floorShift x k.1) m
  have hterm_le : ∀ k : X,
      (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤
        (2 : ℝ) ^ s * (1 + (intLinf (φ k) : ℝ)) ^ (-s) := fun k ↦ by
    calc
      (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)
        ≤ ((1 + (intLinf (φ k) : ℝ)) / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (half_one_add_intLinf_le_one_add_norm x k.1) (by linarith)
      _ = (2 : ℝ) ^ s * (1 + (intLinf (φ k) : ℝ)) ^ (-s) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  calc
    (∑ k ∈ F, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s))
      ≤ ∑ k ∈ F, (2 : ℝ) ^ s * (1 + (intLinf (φ k) : ℝ)) ^ (-s) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = ∑ m ∈ Im, ∑ k ∈ F with φ k = m, (2 : ℝ) ^ s * (1 + (intLinf (φ k) : ℝ)) ^ (-s) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun k hk ↦ Finset.mem_image_of_mem φ hk)]
    _ ≤ ∑ m ∈ Im, (((M : ℝ) + 1) * (2 : ℝ) ^ s) * (1 + (intLinf m : ℝ)) ^ (-s) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hcongr : ∀ k ∈ ({k ∈ F | φ k = m} : Finset X),
            (2 : ℝ) ^ s * (1 + (intLinf (φ k) : ℝ)) ^ (-s) =
              (2 : ℝ) ^ s * (1 + (intLinf m : ℝ)) ^ (-s) :=
          fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have hc : (({k ∈ F | φ k = m}).card : ℝ) ≤ (M : ℝ) + 1 := by
          have hc' : (({k ∈ F | φ k = m}).card : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast hfiber_card m hm
          linarith
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((M : ℝ) + 1) * (2 : ℝ) ^ s * ∑ m ∈ Im, (1 + (intLinf m : ℝ)) ^ (-s) := by
        rw [← Finset.mul_sum]
    _ ≤ ((M : ℝ) + 1) * (2 : ℝ) ^ s * (∑' m : Fin d → ℤ, (1 + (intLinf m : ℝ)) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (hsum_lat.sum_le_tsum Im fun _ _ ↦ by positivity) (by positivity)
    _ ≤ ((M : ℝ) + 1) * (2 : ℝ) ^ s * Clat :=
        mul_le_mul_of_nonneg_left hle_lat (by positivity)

/-- If `X ⊆ ℝ^d` is relatively separated and `s > d`, then for every `x ∈ ℝ^d` the family
`k ↦ (1 + ‖x - k‖)^(-s)` on `X` is unconditionally summable. -/
theorem IsRelativelySeparated.summable_one_add_norm_sub_rpow {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : X ↦ (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
  obtain ⟨C, _, hC⟩ := exists_finset_sum_one_add_norm_sub_rpow_le hX hs
  exact summable_of_sum_le (fun _ ↦ by positivity) (hC x)

/-- Reformulation of `summable_one_add_norm_sub_rpow` in terms of `(polyWeight s (x - k))⁻¹`. -/
theorem IsRelativelySeparated.summable_inv_polyWeight_sub {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : X ↦ (polyWeight s (x - (k : EuclideanSpace ℝ (Fin d))))⁻¹ := by
  simpa only [inv_polyWeight] using hX.summable_one_add_norm_sub_rpow hs x

/-- If `X ⊆ ℝ^d` is relatively separated and `s > d`, there exists a constant `C > 0` uniformly
bounding `∑' k : X, (1 + ‖x - k‖)^(-s) ≤ C` for all `x ∈ ℝ^d` (including `X = ∅`). -/
theorem IsRelativelySeparated.exists_tsum_one_add_norm_sub_rpow_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      (∑' k : X, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_finset_sum_one_add_norm_sub_rpow_le hX hs
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  exact (hX.summable_one_add_norm_sub_rpow hs x).tsum_le_of_sum_le (hC x)

/-- The range of `x ↦ ∑' k : X, (1 + ‖x - k‖)^(-s)` over `ℝ^d` is bounded above whenever `X` is
relatively separated and `s > d`. -/
theorem IsRelativelySeparated.bddAbove_range_tsum_one_add_norm_sub_rpow {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑' k : X, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) := by
  obtain ⟨C, _, hC⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hs
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- For a nonempty relatively separated set `X ⊆ ℝ^d` and `s > d`, the supremum
`⨆ x : ℝ^d, ∑' k : X, (1 + ‖x - k‖)^(-s)` equals a strictly positive finite constant `C > 0`. -/
theorem IsRelativelySeparated.exists_iSup_tsum_one_add_norm_sub_rpow_eq {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X) (hXne : X.Nonempty)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0,
      (⨆ x : EuclideanSpace ℝ (Fin d),
        ∑' k : X, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) = C := by
  obtain ⟨k₀, hk₀⟩ := hXne
  let S : ℝ := ⨆ x : EuclideanSpace ℝ (Fin d),
    ∑' k : X, (1 + ‖x - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s)
  refine ⟨S, ?_, rfl⟩
  have h1 : (1 : ℝ) ≤ ∑' k : X, (1 + ‖k₀ - (k : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
    simpa using (hX.summable_one_add_norm_sub_rpow hs k₀).le_tsum ⟨k₀, hk₀⟩
      (fun _ _ ↦ by positivity)
  exact zero_lt_one.trans_le
    (h1.trans (le_ciSup (hX.bddAbove_range_tsum_one_add_norm_sub_rpow hs) k₀))

/-- For a relatively separated set `X ⊆ ℝ^d` and `s > d`, the off-diagonal convolution series
`n ↦ (1 + ‖k - n‖)^(-s) * (1 + ‖l - n‖)^(-s)` on `X` is summable for all `k, l ∈ X`. -/
theorem IsRelativelySeparated.summable_mul_one_add_norm_sub_rpow {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (k l : X) :
    Summable fun n : X ↦
      (1 + ‖(k : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) *
        (1 + ‖(l : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
  have hs_nonneg : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hX.summable_one_add_norm_sub_rpow hs k.1)
  have hle1 : (1 + ‖(l : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤
      1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [norm_nonneg (l.1 - n.1)]) hs_nonneg)
  exact mul_le_of_le_one_right (by positivity) hle1

private lemma rpow_neg_le_two_rpow_mul_of_half_le {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hab : a / 2 ≤ b) :
    (1 + b) ^ (-s) ≤ (2 : ℝ) ^ s * (1 + a) ^ (-s) := by
  calc
    (1 + b) ^ (-s) ≤ ((1 + a) / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (2 : ℝ) ^ s * (1 + a) ^ (-s) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]

/-- Off-diagonal convolution estimate for relatively separated sets: if `X ⊆ ℝ^d` is relatively
separated and `s > d`, there exists `C > 0` such that for all `k, l ∈ X`,
`∑' n : X, (1 + ‖k - n‖)^(-s) * (1 + ‖l - n‖)^(-s) ≤ C * (1 + ‖k - l‖)^(-s)`. -/
theorem IsRelativelySeparated.exists_tsum_mul_one_add_norm_sub_rpow_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ k l : X,
      (∑' n : X,
        (1 + ‖(k : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) *
          (1 + ‖(l : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s)) ≤
        C * (1 + ‖(k : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hs
  have hs_pos : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨2 * (2 : ℝ) ^ s * C₀, by positivity, fun k l ↦ ?_⟩
  let vk : EuclideanSpace ℝ (Fin d) := k.1
  let vl : EuclideanSpace ℝ (Fin d) := l.1
  have hpt : ∀ n : X,
      (1 + ‖vk - n.1‖) ^ (-s) * (1 + ‖vl - n.1‖) ^ (-s) ≤
        (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) *
          ((1 + ‖vk - n.1‖) ^ (-s) + (1 + ‖vl - n.1‖) ^ (-s)) := fun n ↦ by
    have htri : ‖vk - vl‖ ≤ ‖vk - n.1‖ + ‖vl - n.1‖ := by
      calc
        ‖vk - vl‖ = ‖(vk - n.1) + (n.1 - vl)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖vk - n.1‖ + ‖n.1 - vl‖ := norm_add_le _ _
        _ = ‖vk - n.1‖ + ‖vl - n.1‖ := by rw [norm_sub_rev n.1 vl]
    by_cases hkn : ‖vk - vl‖ / 2 ≤ ‖vk - n.1‖
    · have hrpow := rpow_neg_le_two_rpow_mul_of_half_le hs_pos (norm_nonneg _) hkn
      have hnn : 0 ≤ (1 + ‖vk - n.1‖) ^ (-s) := by positivity
      exact (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have hln : ‖vk - vl‖ / 2 ≤ ‖vl - n.1‖ := by linarith
      have hrpow := rpow_neg_le_two_rpow_mul_of_half_le hs_pos (norm_nonneg _) hln
      have hnn : 0 ≤ (1 + ‖vl - n.1‖) ^ (-s) := by positivity
      calc
        (1 + ‖vk - n.1‖) ^ (-s) * (1 + ‖vl - n.1‖) ^ (-s)
          ≤ (1 + ‖vk - n.1‖) ^ (-s) * ((2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) * (1 + ‖vk - n.1‖) ^ (-s) := by ring
        _ ≤ (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) *
              ((1 + ‖vk - n.1‖) ^ (-s) + (1 + ‖vl - n.1‖) ^ (-s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_k := hX.summable_one_add_norm_sub_rpow hs vk
  have hsum_l := hX.summable_one_add_norm_sub_rpow hs vl
  have hsum_rhs : Summable fun n : X ↦
      (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) *
        ((1 + ‖vk - n.1‖) ^ (-s) + (1 + ‖vl - n.1‖) ^ (-s)) :=
    (hsum_k.add hsum_l).mul_left _
  calc
    (∑' n : X, (1 + ‖vk - n.1‖) ^ (-s) * (1 + ‖vl - n.1‖) ^ (-s))
      ≤ ∑' n : X,
          (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) *
            ((1 + ‖vk - n.1‖) ^ (-s) + (1 + ‖vl - n.1‖) ^ (-s)) :=
        (hX.summable_mul_one_add_norm_sub_rpow hs k l).tsum_le_tsum hpt hsum_rhs
    _ = (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) *
          ((∑' n : X, (1 + ‖vk - n.1‖) ^ (-s)) + (∑' n : X, (1 + ‖vl - n.1‖) ^ (-s))) := by
        rw [tsum_mul_left, hsum_k.tsum_add hsum_l]
    _ ≤ (2 : ℝ) ^ s * (1 + ‖vk - vl‖) ^ (-s) * (C₀ + C₀) :=
        mul_le_mul_of_nonneg_left (add_le_add (hC₀ vk) (hC₀ vl)) (by positivity)
    _ = (2 * (2 : ℝ) ^ s * C₀) * (1 + ‖vk - vl‖) ^ (-s) := by ring

/-- Off-diagonal convolution estimate phrased with `polyWeight s`: for relatively separated
`X ⊆ ℝ^d` and `s > d`, there exists `C > 0` such that for all `k, l ∈ X`,
`∑' n : X, (polyWeight s (k - n))⁻¹ * (polyWeight s (n - l))⁻¹ ≤ C * (polyWeight s (k - l))⁻¹`. -/
theorem IsRelativelySeparated.exists_tsum_mul_inv_polyWeight_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ k l : X,
      (∑' n : X,
        (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))))⁻¹ *
          (polyWeight s ((n : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))))⁻¹) ≤
        C * (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))))⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := hX.exists_tsum_mul_one_add_norm_sub_rpow_le hs
  refine ⟨C, hC_pos, fun k l ↦ ?_⟩
  have hcongr : ∀ n : X,
      (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))))⁻¹ *
        (polyWeight s ((n : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))))⁻¹ =
      (1 + ‖(k : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) *
        (1 + ‖(l : EuclideanSpace ℝ (Fin d)) - (n : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := fun n ↦ by
    rw [polyWeight_sub_comm s (n : EuclideanSpace ℝ (Fin d)) (l : EuclideanSpace ℝ (Fin d)),
      inv_polyWeight, inv_polyWeight]
  rw [tsum_congr hcongr, inv_polyWeight]
  exact hC k l

end UniformSeriesAndConvolution

/-! ### Truncated near and far index sets and tail estimates -/

section NearAndFarIndexSets

/-- The near index set `M_{1, k}^τ := {n ∈ X : |k - n|_∞ ≤ ⌈τ⌉₊}` around `k` at threshold `τ`. -/
def nearIndexSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : Set X :=
  {n : X | linfNorm (k - (n : EuclideanSpace ℝ (Fin d))) ≤ (⌈τ⌉₊ : ℝ)}

lemma nearIndexSet_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    nearIndexSet X k τ =
      {n : X | linfNorm (k - (n : EuclideanSpace ℝ (Fin d))) ≤ (⌈τ⌉₊ : ℝ)} := by rfl

@[simp, grind =]
lemma mem_nearIndexSet_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {k : EuclideanSpace ℝ (Fin d)} {τ : ℝ} {n : X} :
    n ∈ nearIndexSet X k τ ↔ linfNorm (k - (n : EuclideanSpace ℝ (Fin d))) ≤ (⌈τ⌉₊ : ℝ) := Iff.rfl

/-- The far index set `M_{2, k}^τ := {n ∈ X : |k - n|_∞ > ⌈τ⌉₊}` around `k` at threshold `τ`. -/
def farIndexSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : Set X :=
  {n : X | (⌈τ⌉₊ : ℝ) < linfNorm (k - (n : EuclideanSpace ℝ (Fin d)))}

lemma farIndexSet_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    farIndexSet X k τ =
      {n : X | (⌈τ⌉₊ : ℝ) < linfNorm (k - (n : EuclideanSpace ℝ (Fin d)))} := by rfl

@[simp, grind =]
lemma mem_farIndexSet_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {k : EuclideanSpace ℝ (Fin d)} {τ : ℝ} {n : X} :
    n ∈ farIndexSet X k τ ↔ (⌈τ⌉₊ : ℝ) < linfNorm (k - (n : EuclideanSpace ℝ (Fin d))) := Iff.rfl

/-- `nearIndexSet X k τ` and `farIndexSet X k τ` are disjoint subsets of `X`. -/
theorem disjoint_nearIndexSet_farIndexSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Disjoint (nearIndexSet X k τ) (farIndexSet X k τ) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  linarith [mem_nearIndexSet_iff.mp h1, mem_farIndexSet_iff.mp h2]

/-- `nearIndexSet X k τ` and `farIndexSet X k τ` partition `X`. -/
@[simp]
theorem nearIndexSet_union_farIndexSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    nearIndexSet X k τ ∪ farIndexSet X k τ = Set.univ := by
  ext n
  simp only [Set.mem_union, mem_nearIndexSet_iff, mem_farIndexSet_iff, Set.mem_univ, iff_true]
  exact le_or_gt _ _

private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Covering of `nearIndexSet X k τ` by `(2 * ⌈τ⌉₊)^d` integer-shifted unit cubes when `⌈τ⌉₊ ≥ 1`
(and by `1` unit cube when `⌈τ⌉₊ = 0`), yielding finiteness and an explicit cardinality bound. -/
private lemma finite_and_ncard_nearIndexSet_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin d),
      (X ∩ ({x} + unitCube d)).Finite ∧ (X ∩ ({x} + unitCube d)).ncard ≤ M)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (nearIndexSet X k τ).Finite ∧
      (nearIndexSet X k τ).ncard ≤ (max 1 (2 * ⌈τ⌉₊)) ^ d * M := by
  classical
  let K : ℕ := ⌈τ⌉₊
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have hsub : Subtype.val '' nearIndexSet X k τ ⊆ X ∩ ({k} + unitCube d) := by
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : linfNorm (k - n.1) ≤ 0 := by simpa [K, hK0] using mem_nearIndexSet_iff.mp hn
      have heq : n.1 = k := by
        ext i
        have hi0 : k i - n.1 i = 0 :=
          abs_nonpos_iff.mp ((abs_apply_le_linfNorm (k - n.1) i).trans hn0)
        linarith
      refine ⟨n.2, ?_⟩
      rw [heq, mem_singleton_add_unitCube_iff]
      exact fun _ ↦ ⟨le_rfl, by linarith⟩
    have hfin_img : (Subtype.val '' nearIndexSet X k τ).Finite := (hM k).1.subset hsub
    refine ⟨hfin_img.of_finite_image Subtype.val_injective.injOn, ?_⟩
    calc
      (nearIndexSet X k τ).ncard
        = (Subtype.val '' nearIndexSet X k τ).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (X ∩ ({k} + unitCube d)).ncard := Set.ncard_le_ncard hsub (hM k).1
      _ ≤ M := (hM k).2
      _ = (max 1 (2 * K)) ^ d * M := by simp [hK0]
  · let B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(K : ℤ)) (K : ℤ)
    have hB_card : B.card = (2 * K) ^ d := by
      rw [Fintype.card_piFinset]
      have hIco : (Finset.Ico (-(K : ℤ)) (K : ℤ)).card = 2 * K := by rw [Int.card_Ico]; omega
      simp [hIco]
    let cube (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
      X ∩ ({k + intVec m} + unitCube d)
    have hsub : Subtype.val '' nearIndexSet X k τ ⊆ ⋃ m ∈ B, cube m := by
      rintro _ ⟨n, hn, rfl⟩
      have hcoord : ∀ i : Fin d, |(k - n.1 : EuclideanSpace ℝ (Fin d)) i| ≤ (K : ℝ) :=
        (linfNorm_le_iff (Nat.cast_nonneg K)).mp (mem_nearIndexSet_iff.mp hn)
      let m : Fin d → ℤ := fun i ↦ min ((K : ℤ) - 1) ⌊n.1 i - k i⌋
      refine Set.mem_biUnion (x := m) ?_ ⟨n.2, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hi := hcoord i
        simp only [PiLp.sub_apply, abs_le] at hi
        have hlo_nk : -(K : ℝ) ≤ n.1 i - k i := by linarith
        have hge : -(K : ℤ) ≤ ⌊n.1 i - k i⌋ := Int.le_floor.mpr (by exact_mod_cast hlo_nk)
        dsimp [m]; omega
      · rw [mem_singleton_add_unitCube_iff]
        intro i
        simp only [PiLp.add_apply, intVec_apply, Set.mem_Icc]
        have hi := hcoord i
        simp only [PiLp.sub_apply, abs_le] at hi
        have hfl1 := Int.floor_le (n.1 i - k i)
        have hfl2 := (Int.lt_floor_add_one (n.1 i - k i)).le
        rcases min_cases ((K : ℤ) - 1) ⌊n.1 i - k i⌋ with ⟨hm_eq, hm_le⟩ | ⟨hm_eq, _⟩
        · dsimp [m]; rw [hm_eq]
          have hm_real : (((K : ℤ) - 1 : ℤ) : ℝ) ≤ (⌊n.1 i - k i⌋ : ℝ) := by exact_mod_cast hm_le
          push_cast at hm_real ⊢
          exact ⟨by linarith, by linarith⟩
        · dsimp [m]; rw [hm_eq]
          exact ⟨by linarith, by linarith⟩
    have hfin_union : (⋃ m ∈ B, cube m).Finite :=
      B.finite_toSet.biUnion fun m _ ↦ (hM (k + intVec m)).1
    refine ⟨(hfin_union.subset hsub).of_finite_image Subtype.val_injective.injOn, ?_⟩
    rw [max_eq_right (by omega : 1 ≤ 2 * K)]
    calc
      (nearIndexSet X k τ).ncard
        = (Subtype.val '' nearIndexSet X k τ).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (⋃ m ∈ B, cube m).ncard := Set.ncard_le_ncard hsub hfin_union
      _ ≤ ∑ m ∈ B, (cube m).ncard := ncard_biUnion_finset_le B cube
      _ ≤ ∑ _m ∈ B, M := Finset.sum_le_sum fun m _ ↦ (hM (k + intVec m)).2
      _ = B.card * M := by simp
      _ = (2 * K) ^ d * M := by rw [hB_card]

/-- For every relatively separated set `X ⊆ ℝ^d`, `nearIndexSet X k τ` is finite. -/
theorem IsRelativelySeparated.finite_nearIndexSet {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (nearIndexSet X k τ).Finite := by
  obtain ⟨M, hM⟩ := isRelativelySeparated_iff_exists_ncard_le.mp hX
  exact (finite_and_ncard_nearIndexSet_le hM k τ).1

/-- Simultaneous near-cardinality and far-tail decay estimate: given a relatively separated set
`X ⊆ ℝ^d`, `s > d`, and `τ₀ > 0`, there exists a constant `C > 0` such that for all `k ∈ X` and
all `τ > τ₀`:
1. `((nearIndexSet X k τ).ncard : ℝ) ≤ C * τ ^ (d : ℝ)`, and
2. `∑' n : farIndexSet X k τ, (polyWeight s (k - n))⁻¹ ≤ C * τ ^ ((d : ℝ) - s)`. -/
theorem IsRelativelySeparated.exists_nearIndexSet_ncard_and_tsum_farIndexSet_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C > 0, ∀ k : X, ∀ τ > τ₀,
      ((nearIndexSet X (k : EuclideanSpace ℝ (Fin d)) τ).ncard : ℝ) ≤ C * τ ^ (d : ℝ) ∧
        (∑' n : farIndexSet X (k : EuclideanSpace ℝ (Fin d)) τ,
          (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
            (n.1 : EuclideanSpace ℝ (Fin d))))⁻¹) ≤
          C * τ ^ ((d : ℝ) - s) := by
  classical
  obtain ⟨M, hM⟩ := isRelativelySeparated_iff_exists_ncard_le.mp hX
  let C₁ : ℝ := (2 : ℝ) ^ d * ((M : ℝ) + 1) * (1 / τ₀ + 1) ^ d
  let C₂ : ℝ := ((M : ℝ) + 1) *
    (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) + 1
  refine ⟨max C₁ C₂, by positivity, fun k τ hτ ↦ ?_⟩
  let vk : EuclideanSpace ℝ (Fin d) := k.1
  have hτ_pos : 0 < τ := hτ₀.trans hτ
  let K : ℕ := ⌈τ⌉₊
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hτ_pos).ne'
  constructor
  · have hnear := (finite_and_ncard_nearIndexSet_le hM vk τ).2
    rw [max_eq_right (by omega : 1 ≤ 2 * K)] at hnear
    have hK_le : (K : ℝ) ≤ (1 / τ₀ + 1) * τ := by
      have hceil : (K : ℝ) < τ + 1 := Nat.ceil_lt_add_one hτ_pos.le
      have h1 : 1 ≤ (1 / τ₀) * τ := by
        rw [one_div, inv_mul_eq_div, one_le_div hτ₀]; exact hτ.le
      linarith
    have hnear_real : ((nearIndexSet X vk τ).ncard : ℝ) ≤
        ((2 : ℝ) * (K : ℝ)) ^ d * ((M : ℝ) + 1) := by
      have hnear' : ((nearIndexSet X vk τ).ncard : ℝ) ≤ (((2 * K) ^ d * M : ℕ) : ℝ) := by
        exact_mod_cast hnear
      refine hnear'.trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      ((nearIndexSet X vk τ).ncard : ℝ)
        ≤ ((2 : ℝ) * (K : ℝ)) ^ d * ((M : ℝ) + 1) := hnear_real
      _ ≤ ((2 : ℝ) * ((1 / τ₀ + 1) * τ)) ^ d * ((M : ℝ) + 1) := by gcongr
      _ = C₁ * τ ^ d := by dsimp [C₁]; rw [mul_pow, mul_pow]; ring
      _ = C₁ * τ ^ (d : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ max C₁ C₂ * τ ^ (d : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨hsum_tail, hle_tail⟩ := summable_and_tsum_intLinf_tail_le hs hK_pos
    have hfin_le : ∀ F : Finset (farIndexSet X vk τ),
        (∑ n ∈ F, (polyWeight s (vk - n.1.1))⁻¹) ≤ C₂ * τ ^ ((d : ℝ) - s) := fun F ↦ by
      let φ : farIndexSet X vk τ → {m : Fin d → ℤ | K ≤ intLinf m} := fun n ↦
        ⟨floorShift vk n.1.1,
          intLinf_floorShift_ge_of_linfNorm_gt vk n.1.1 (mem_farIndexSet_iff.mp n.2)⟩
      let Im : Finset {m : Fin d → ℤ | K ≤ intLinf m} := F.image φ
      have hfiber_card : ∀ m ∈ Im, ({n ∈ F | φ n = m}).card ≤ M := fun m _ ↦
        fiber_card_le_of_unitCube_bound hM F (fun n ↦ n.1.1)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun n _ ↦ n.1.2)
          φ Subtype.val vk (fun n _ ↦ mem_shift_unitCube_floorShift vk n.1.1) m
      have hterm_le : ∀ n : farIndexSet X vk τ,
          (polyWeight s (vk - n.1.1))⁻¹ ≤ (intLinf (φ n).1 : ℝ) ^ (-s) := fun n ↦ by
        rw [inv_polyWeight]
        have hm_pos : (0 : ℝ) < (intLinf (φ n).1 : ℝ) := by exact_mod_cast (hK_pos.trans (φ n).2)
        exact Real.rpow_le_rpow_of_nonpos hm_pos
          (intLinf_floorShift_le_one_add_norm vk n.1.1) (by linarith)
      have hK_rpow_le : (K : ℝ) ^ ((d : ℝ) - s) ≤ τ ^ ((d : ℝ) - s) :=
        Real.rpow_le_rpow_of_nonpos hτ_pos (Nat.le_ceil τ) (by linarith)
      calc
        (∑ n ∈ F, (polyWeight s (vk - n.1.1))⁻¹)
          ≤ ∑ n ∈ F, (intLinf (φ n).1 : ℝ) ^ (-s) := Finset.sum_le_sum fun n _ ↦ hterm_le n
        _ = ∑ m ∈ Im, ∑ n ∈ F with φ n = m, (intLinf (φ n).1 : ℝ) ^ (-s) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun n hn ↦ Finset.mem_image_of_mem φ hn)]
        _ ≤ ∑ m ∈ Im, ((M : ℝ) + 1) * (intLinf m.1 : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hcongr : ∀ n ∈ ({n ∈ F | φ n = m} : Finset (farIndexSet X vk τ)),
                (intLinf (φ n).1 : ℝ) ^ (-s) = (intLinf m.1 : ℝ) ^ (-s) :=
              fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
            have hc : (({n ∈ F | φ n = m}).card : ℝ) ≤ (M : ℝ) + 1 := by
              have hc' : (({n ∈ F | φ n = m}).card : ℝ) ≤ (M : ℝ) := by
                exact_mod_cast hfiber_card m hm
              linarith
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((M : ℝ) + 1) * ∑ m ∈ Im, (intLinf m.1 : ℝ) ^ (-s) := by rw [← Finset.mul_sum]
        _ ≤ ((M : ℝ) + 1) *
              (∑' m : {m : Fin d → ℤ | K ≤ intLinf m}, (intLinf m.1 : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left (hsum_tail.sum_le_tsum Im fun _ _ ↦ by positivity)
              (by positivity)
        _ ≤ ((M : ℝ) + 1) *
              ((2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) *
                (K : ℝ) ^ ((d : ℝ) - s)) :=
            mul_le_mul_of_nonneg_left hle_tail (by positivity)
        _ ≤ ((M : ℝ) + 1) *
              ((2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * (1 + 1 / (s - (d : ℝ)))) *
                τ ^ ((d : ℝ) - s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_rpow_le (by positivity))
              (by positivity)
        _ ≤ C₂ * τ ^ ((d : ℝ) - s) := by
            dsimp [C₂]
            linarith [Real.rpow_pos_of_pos hτ_pos ((d : ℝ) - s)]
    have hsum_far : Summable (fun n : farIndexSet X vk τ ↦ (polyWeight s (vk - n.1.1))⁻¹) :=
      summable_of_sum_le (fun _ ↦ inv_nonneg.mpr (polyWeight_pos s _).le) hfin_le
    exact (hsum_far.tsum_le_of_sum_le hfin_le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hτ_pos _).le)

/-- Companion formulation of `exists_nearIndexSet_ncard_and_tsum_farIndexSet_le` with natural-number
power `C * τ ^ d` for the near-set cardinality bound. -/
theorem IsRelativelySeparated.exists_nearIndexSet_ncard_pow_and_tsum_farIndexSet_le {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C > 0, ∀ k : X, ∀ τ > τ₀,
      ((nearIndexSet X (k : EuclideanSpace ℝ (Fin d)) τ).ncard : ℝ) ≤ C * τ ^ d ∧
        (∑' n : farIndexSet X (k : EuclideanSpace ℝ (Fin d)) τ,
          (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
            (n.1 : EuclideanSpace ℝ (Fin d))))⁻¹) ≤
          C * τ ^ ((d : ℝ) - s) := by
  obtain ⟨C, hC_pos, hC⟩ := hX.exists_nearIndexSet_ncard_and_tsum_farIndexSet_le hs hτ₀
  refine ⟨C, hC_pos, fun k τ hτ ↦ ?_⟩
  have hτ_nonneg : 0 ≤ τ := (hτ₀.trans hτ).le
  obtain ⟨h1, h2⟩ := hC k τ hτ
  rw [Real.rpow_natCast] at h1
  exact ⟨h1, h2⟩

end NearAndFarIndexSets

end Papers.arxiv_2501_09603
