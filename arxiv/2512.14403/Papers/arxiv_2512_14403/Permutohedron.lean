module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CoordCompression
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2512_14403.Defs
public import Papers.arxiv_2512_14403.OddModified

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_14403.MainTheorem
import Papers.arxiv_2512_14403.Parallelepiped

/-!
# Permutohedron Sumset Bounds, Lehmer-Code Compression, and Source Notes

This module formalizes Section 6 (*Concluding Remarks*) of *On exponential Freiman dimension*
(`arXiv:2512.14403`), together with concrete counterexamples documenting minor discrepancies in
Section 5.2 and Section 6:

1. **Permutohedron vertex set, polytope, and $C_{\lfloor d/2 \rfloor}$ bound**:
   `permutohedronVertices`, `permutohedronVerticesInt`, the polyhedral hull `permutohedron` and
   its extreme-point characterization `extremePoints_permutohedron`, vertex cardinality $d!$, the
   hyperplane identity $2 \sum_{i=1}^d x_i = d(d+1)$, containment of a $\lfloor d/2 \rfloor$-cube
   via disjoint adjacent transpositions, and the resulting sumset bound.
2. **Coordinate-compression monotonicity and Lehmer-code improvement**: monotonicity of
   `Finset.coordCompress`, `Finset.compressAlong`, and `Finset.fullCoordCompress`, identification
   of `Finset.fullCoordCompress d (permutohedronVertices d)` with `staircaseBox d`, the Section 6
   down-set reduction `exists_downSet_staircaseBox_of_permutohedronVertices`, and the improved
   $C_{d-1}$ bound for sets containing the permutohedron vertices ($d \ge 2$).
3. **Source discrepancy counterexamples**:
   * `redistribution_step_counterexample_15_8` and `redistribution_step_false`: show $f_1(15, 8)
     \le 0$ does not suffice for one-step redistribution in Subsection 5.2.
   * `permutohedron_three_contains_two_cube`, `permutohedron_four_contains_three_cube`,
     `permutohedron_dim_le_half_false`, `permutohedron_even_dim_le_half_false`, and
     `permutohedron_four_expFreimanDim`: refute the Section 6 claim that every affine cube in the
     vertex set of $P_d$ has dimension at most $d/2$ (even for $2 \le d$ and $d$ even).

## Main declarations

* `Papers.arxiv_2512_14403.permutohedronVertices`,
  `Papers.arxiv_2512_14403.permutohedronVerticesInt`,
  `Papers.arxiv_2512_14403.permutohedron`,
  `Papers.arxiv_2512_14403.permutohedron_def`,
  `Papers.arxiv_2512_14403.extremePoints_permutohedron`,
  `Papers.arxiv_2512_14403.permutohedronVertices_card`,
  `Papers.arxiv_2512_14403.permutohedronVertices_sum_eq`,
  `Papers.arxiv_2512_14403.permutohedronVertices_containsParallelepiped`,
  `Papers.arxiv_2512_14403.permutohedron_sumset_bound`,
  `Papers.arxiv_2512_14403.permutohedron_sumset_bound_int`.
* `Papers.arxiv_2512_14403.coordCompress_mono`,
  `Papers.arxiv_2512_14403.compressAlong_mono`,
  `Papers.arxiv_2512_14403.fullCoordCompress_mono`,
  `Papers.arxiv_2512_14403.staircaseBox`,
  `Papers.arxiv_2512_14403.fullCoordCompress_permutohedronVertices`,
  `Papers.arxiv_2512_14403.exists_downSet_staircaseBox_of_permutohedronVertices`,
  `Papers.arxiv_2512_14403.permutohedron_sumset_bound_improved`,
  `Papers.arxiv_2512_14403.permutohedron_sumset_bound_improved_int`.
* `Papers.arxiv_2512_14403.redistribution_step_counterexample_15_8`,
  `Papers.arxiv_2512_14403.redistribution_step_false`,
  `Papers.arxiv_2512_14403.permutohedron_three_contains_two_cube`,
  `Papers.arxiv_2512_14403.permutohedron_four_contains_three_cube`,
  `Papers.arxiv_2512_14403.permutohedron_dim_le_half_false`,
  `Papers.arxiv_2512_14403.permutohedron_even_dim_le_half_false`,
  `Papers.arxiv_2512_14403.permutohedron_four_expFreimanDim`.

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 5.2 (lines 734--745): `redistribution_step_counterexample_15_8`,
  `redistribution_step_false`.
* Section 6 (`\label{cubeinP}`, lines 936--967): `permutohedronVertices`,
  `permutohedronVerticesInt`, `permutohedron`, `permutohedron_def`, `extremePoints_permutohedron`,
  `permutohedronVertices_card`, `permutohedronVertices_sum_eq`,
  `permutohedronVertices_containsParallelepiped`, `permutohedron_sumset_bound`,
  `permutohedron_sumset_bound_int`.
* Section 6 (lines 969--970): `permutohedron_three_contains_two_cube`,
  `permutohedron_four_contains_three_cube`, `permutohedron_dim_le_half_false`,
  `permutohedron_even_dim_le_half_false`, `permutohedron_four_expFreimanDim`.
* Section 6 (lines 973--977): `staircaseBox`, `fullCoordCompress_permutohedronVertices`,
  `exists_downSet_staircaseBox_of_permutohedronVertices`, `permutohedron_sumset_bound_improved`,
  `permutohedron_sumset_bound_improved_int`.

## Source notes

1. In Subsection 5.2 (lines 734--745), the condition $f_1(k, m) \le 0$ is insufficient at
   $(k, m) = (15, 8)$ because the coefficient of $C_d - D_{k-m-1}$ is $(m+2)/(k-m-1)$ rather
   than $(m+1)/(k-m)$ (`redistribution_step_counterexample_15_8`, `redistribution_step_false`).
2. In Section 6 (lines 969--970), the claim that every affine cube in the vertex set of $P_d$
   has dimension at most $d/2$ fails for $d = 3$ (`permutohedron_three_contains_two_cube`) and
   $d = 4$ (`permutohedron_four_contains_three_cube`, `permutohedron_four_expFreimanDim`),
   refuting the universal bound (`permutohedron_dim_le_half_false`,
   `permutohedron_even_dim_le_half_false`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Permutohedron Vertices and the $\lfloor d/2 \rfloor$-Cube Bound -/

/-- The vertex set of the permutohedron $P_d \subset \mathbb{R}^d$, consisting of all
permutations of $(1, 2, \dots, d)$. -/
noncomputable def permutohedronVertices (d : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin d) ↦ fun i ↦ ((σ i).val + 1 : ℝ)

/-- Definitional unfolding of `permutohedronVertices`. -/
theorem permutohedronVertices_def (d : ℕ) :
    permutohedronVertices d =
      Finset.univ.image fun σ : Equiv.Perm (Fin d) ↦ fun i ↦ ((σ i).val + 1 : ℝ) := by
  rfl

/-- Membership characterization for `permutohedronVertices`. -/
@[simp]
theorem mem_permutohedronVertices {d : ℕ} {x : Fin d → ℝ} :
    x ∈ permutohedronVertices d ↔
      ∃ σ : Equiv.Perm (Fin d), (fun i ↦ ((σ i).val + 1 : ℝ)) = x := by
  simp [permutohedronVertices_def]

/-- The integral vertex set of the permutohedron $P_d \subset \mathbb{Z}^d$. -/
def permutohedronVerticesInt (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin d) ↦ fun i ↦ ((σ i).val + 1 : ℤ)

/-- Definitional unfolding of `permutohedronVerticesInt`. -/
theorem permutohedronVerticesInt_def (d : ℕ) :
    permutohedronVerticesInt d =
      Finset.univ.image fun σ : Equiv.Perm (Fin d) ↦ fun i ↦ ((σ i).val + 1 : ℤ) := by
  rfl

/-- Membership characterization for `permutohedronVerticesInt`. -/
@[simp]
theorem mem_permutohedronVerticesInt {d : ℕ} {x : Fin d → ℤ} :
    x ∈ permutohedronVerticesInt d ↔
      ∃ σ : Equiv.Perm (Fin d), (fun i ↦ ((σ i).val + 1 : ℤ)) = x := by
  simp [permutohedronVerticesInt_def]

/-- The permutohedron $P_d$ has $d!$ vertices. -/
theorem permutohedronVertices_card (d : ℕ) :
    (permutohedronVertices d).card = Nat.factorial d := by
  rw [permutohedronVertices_def, Finset.card_image_of_injective _ ?_, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  intro σ₁ σ₂ h
  ext i
  have hi : ((σ₁ i).val : ℝ) + 1 = ((σ₂ i).val : ℝ) + 1 := congr_fun h i
  exact Nat.cast_injective (add_right_cancel hi)

private lemma two_mul_sum_range_succ (d : ℕ) :
    2 * ∑ j ∈ Finset.range d, (j + 1) = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Every vertex of $P_d$ lies in the hyperplane
$\{x \in \mathbb{R}^d : 2 \sum_i x_i = d(d+1)\}$. -/
theorem permutohedronVertices_sum_eq (d : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ permutohedronVertices d) :
    2 * ∑ i : Fin d, x i = (d * (d + 1) : ℝ) := by
  obtain ⟨σ, rfl⟩ := mem_permutohedronVertices.mp hx
  have hcomp : (∑ i : Fin d, ((σ i).val + 1 : ℝ)) =
      ∑ j : Fin d, (((j.val + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Equiv.sum_comp σ (fun j : Fin d ↦ ((j.val : ℝ) + 1))
  rw [hcomp, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) d]
  have hnat := congr_arg (Nat.cast (R := ℝ)) (two_mul_sum_range_succ d)
  simpa [Nat.cast_mul, Nat.cast_add] using hnat

/-- The permutohedron $P_d \subset \mathbb{R}^d$, defined as the convex hull of
`permutohedronVertices d` (Section 6, line 938). -/
noncomputable def permutohedron (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (permutohedronVertices d : Set (Fin d → ℝ))

/-- Definitional unfolding of `permutohedron`. -/
theorem permutohedron_def (d : ℕ) :
    permutohedron d = convexHull ℝ (permutohedronVertices d : Set (Fin d → ℝ)) := by
  rfl

/-- The extreme points of the permutohedron $P_d$ are precisely its vertices
`permutohedronVertices d`. -/
theorem extremePoints_permutohedron (d : ℕ) :
    (permutohedron d).extremePoints ℝ = (permutohedronVertices d : Set (Fin d → ℝ)) := by
  apply Set.Subset.antisymm
  · rw [permutohedron_def]
    exact extremePoints_convexHull_subset
  · intro v hv
    rw [Finset.mem_coe, mem_permutohedronVertices] at hv
    obtain ⟨σ, rfl⟩ := hv
    rw [permutohedron_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _
      (Finset.mem_coe.mpr (mem_permutohedronVertices.mpr ⟨σ, rfl⟩)), ?_⟩
    intro x hx y hy hseg
    let vσ : Fin d → ℝ := fun i ↦ ((σ i).val + 1 : ℝ)
    let L : (Fin d → ℝ) → ℝ := fun z ↦ ∑ i : Fin d, vσ i * z i
    have hL_add : ∀ a b, L (a + b) = L a + L b := fun a b ↦ by
      simp [L, mul_add, Finset.sum_add_distrib]
    have hL_smul : ∀ (c : ℝ) a, L (c • a) = c * L a := fun c a ↦ by
      simp only [L, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hL_sum : ∀ (w : (Fin d → ℝ) → ℝ) (S : Finset (Fin d → ℝ)),
        L (∑ u ∈ S, w u • u) = ∑ u ∈ S, w u * L u := by
      intro w S
      simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq_eq : ∀ τ : Equiv.Perm (Fin d),
        ∑ i : Fin d, ((τ i).val + 1 : ℝ) ^ 2 = ∑ i : Fin d, vσ i ^ 2 := fun τ ↦ by
      have h1 : (∑ i : Fin d, ((τ i).val + 1 : ℝ) ^ 2) =
          ∑ j : Fin d, ((j.val + 1 : ℝ) ^ 2) :=
        Equiv.sum_comp τ (fun j : Fin d ↦ ((j.val + 1 : ℝ) ^ 2))
      have h2 : (∑ i : Fin d, vσ i ^ 2) = ∑ j : Fin d, ((j.val + 1 : ℝ) ^ 2) :=
        Equiv.sum_comp σ (fun j : Fin d ↦ ((j.val + 1 : ℝ) ^ 2))
      exact h1.trans h2.symm
    have hL_diff : ∀ τ : Equiv.Perm (Fin d),
        2 * (L vσ - L (fun i ↦ ((τ i).val + 1 : ℝ))) =
          ∑ i : Fin d, (vσ i - ((τ i).val + 1 : ℝ)) ^ 2 := fun τ ↦ by
      have hsq := hsq_eq τ
      have hLv : ∑ i : Fin d, vσ i * vσ i = ∑ i : Fin d, vσ i ^ 2 := by simp only [sq]
      simp only [L, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum] at hsq ⊢
      linarith [hsq, hLv]
    have hL_le : ∀ u ∈ permutohedronVertices d, L u ≤ L vσ := by
      intro u hu
      obtain ⟨τ, rfl⟩ := mem_permutohedronVertices.mp hu
      have hdiff : 0 ≤ ∑ i : Fin d, (vσ i - ((τ i).val + 1 : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith [hL_diff τ]
    have hL_eq : ∀ u ∈ permutohedronVertices d, L u = L vσ → u = vσ := by
      intro u hu hLu
      obtain ⟨τ, rfl⟩ := mem_permutohedronVertices.mp hu
      have hid : ∑ i : Fin d, (vσ i - ((τ i).val + 1 : ℝ)) ^ 2 = 0 := by
        linarith [hL_diff τ, hLu]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hid
      ext i
      have hi := sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
      linarith
    obtain ⟨wx, hwx0, hwx1, hwx_eq⟩ := Finset.mem_convexHull'.mp hx
    obtain ⟨wy, hwy0, hwy1, hwy_eq⟩ := Finset.mem_convexHull'.mp hy
    have hLx_le : L x ≤ L vσ := by
      rw [← hwx_eq, hL_sum]
      calc ∑ u ∈ permutohedronVertices d, wx u * L u
          ≤ ∑ u ∈ permutohedronVertices d, wx u * L vσ :=
            Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hL_le u hu) (hwx0 u hu)
        _ = (∑ u ∈ permutohedronVertices d, wx u) * L vσ := (Finset.sum_mul _ _ _).symm
        _ = L vσ := by rw [hwx1, one_mul]
    have hLy_le : L y ≤ L vσ := by
      rw [← hwy_eq, hL_sum]
      calc ∑ u ∈ permutohedronVertices d, wy u * L u
          ≤ ∑ u ∈ permutohedronVertices d, wy u * L vσ :=
            Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hL_le u hu) (hwy0 u hu)
        _ = (∑ u ∈ permutohedronVertices d, wy u) * L vσ := (Finset.sum_mul _ _ _).symm
        _ = L vσ := by rw [hwy1, one_mul]
    rw [openSegment_eq_image] at hseg
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩ := hseg
    have hL_seg : (1 - θ) * L x + θ * L y = L vσ := by
      have := congrArg L hθeq
      rwa [hL_add, hL_smul, hL_smul] at this
    have hLx_eq : L x = L vσ := by nlinarith
    have hsum_zero : ∑ u ∈ permutohedronVertices d, wx u * (L vσ - L u) = 0 := by
      have h1 : ∑ u ∈ permutohedronVertices d, wx u * (L vσ - L u) =
          (∑ u ∈ permutohedronVertices d, wx u) * L vσ -
            ∑ u ∈ permutohedronVertices d, wx u * L u := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hwx1, one_mul, ← hL_sum, hwx_eq, hLx_eq, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg (hwx0 u hu) (sub_nonneg.mpr (hL_le u hu))).mp hsum_zero
    have hterm_eq : ∀ u ∈ permutohedronVertices d, wx u • u = wx u • vσ := by
      intro u hu
      rcases mul_eq_zero.mp (hterm_zero u hu) with h0 | hdiff
      · simp [h0]
      · rw [hL_eq u hu (sub_eq_zero.mp hdiff).symm]
    calc x = ∑ u ∈ permutohedronVertices d, wx u • u := hwx_eq.symm
      _ = ∑ u ∈ permutohedronVertices d, wx u • vσ := Finset.sum_congr rfl hterm_eq
      _ = (∑ u ∈ permutohedronVertices d, wx u) • vσ := Finset.sum_smul.symm
      _ = vσ := by rw [hwx1, one_smul]

private def adjA (d : ℕ) (j : Fin (d / 2)) : Fin d := ⟨2 * j.1, by omega⟩
private def adjB (d : ℕ) (j : Fin (d / 2)) : Fin d := ⟨2 * j.1 + 1, by omega⟩

private lemma adjA_ne_adjA {d : ℕ} {j₁ j₂ : Fin (d / 2)} (h : j₁ ≠ j₂) :
    adjA d j₁ ≠ adjA d j₂ := fun heq ↦ h (Fin.ext (by
  have := congrArg Fin.val heq; simp only [adjA] at this; omega))

private lemma adjB_ne_adjB {d : ℕ} {j₁ j₂ : Fin (d / 2)} (h : j₁ ≠ j₂) :
    adjB d j₁ ≠ adjB d j₂ := fun heq ↦ h (Fin.ext (by
  have := congrArg Fin.val heq; simp only [adjB] at this; omega))

private lemma adjA_ne_adjB {d : ℕ} (j₁ j₂ : Fin (d / 2)) : adjA d j₁ ≠ adjB d j₂ := fun heq ↦ by
  have := congrArg Fin.val heq; simp only [adjA, adjB] at this; omega

private def permFromTranspositions (d : ℕ) (ε : Fin (d / 2) → Fin 2)
    (l : List (Fin (d / 2))) : Equiv.Perm (Fin d) :=
  l.foldr (fun j τ ↦ (if ε j = 1 then Equiv.swap (adjA d j) (adjB d j) else 1) * τ) 1

private lemma permFromTranspositions_spec (d : ℕ) (ε : Fin (d / 2) → Fin 2)
    (l : List (Fin (d / 2))) (hl : l.Nodup) :
    (∀ j ∈ l, ε j = 1 →
      permFromTranspositions d ε l (adjA d j) = adjB d j ∧
      permFromTranspositions d ε l (adjB d j) = adjA d j) ∧
    (∀ i : Fin d, (∀ j ∈ l, ε j = 1 → i ≠ adjA d j ∧ i ≠ adjB d j) →
      permFromTranspositions d ε l i = i) := by
  induction l with
  | nil => simp [permFromTranspositions]
  | cons j₀ rest ih =>
    obtain ⟨hj₀, hrest⟩ := List.nodup_cons.mp hl
    obtain ⟨ih1, ih2⟩ := ih hrest
    simp only [permFromTranspositions, List.foldr_cons]
    by_cases hε : ε j₀ = 1
    · have hA_fix : permFromTranspositions d ε rest (adjA d j₀) = adjA d j₀ :=
        ih2 (adjA d j₀) fun j hj _ ↦
          ⟨adjA_ne_adjA (fun h ↦ hj₀ (h ▸ hj)), adjA_ne_adjB j₀ j⟩
      have hB_fix : permFromTranspositions d ε rest (adjB d j₀) = adjB d j₀ :=
        ih2 (adjB d j₀) fun j hj _ ↦
          ⟨(adjA_ne_adjB j j₀).symm, adjB_ne_adjB (fun h ↦ hj₀ (h ▸ hj))⟩
      simp only [hε, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
      refine ⟨fun j hj hεj ↦ ?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hjr
        · rw [permFromTranspositions] at hA_fix hB_fix
          rw [hA_fix, hB_fix, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact ⟨rfl, rfl⟩
        · obtain ⟨hAB, hBA⟩ := ih1 j hjr hεj
          have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjr)
          rw [permFromTranspositions] at hAB hBA
          rw [hAB, hBA,
            Equiv.swap_apply_of_ne_of_ne (adjA_ne_adjB j₀ j).symm (adjB_ne_adjB hne),
            Equiv.swap_apply_of_ne_of_ne (adjA_ne_adjA hne) (adjA_ne_adjB j j₀)]
          exact ⟨rfl, rfl⟩
      · have hi_rest : permFromTranspositions d ε rest i = i :=
          ih2 i fun j hj hεj ↦ hi j (List.mem_cons_of_mem j₀ hj) hεj
        have hi0 := hi j₀ List.mem_cons_self hε
        rw [permFromTranspositions] at hi_rest
        rw [hi_rest, Equiv.swap_apply_of_ne_of_ne hi0.1 hi0.2]
    · simp only [hε, ↓reduceIte, one_mul]
      refine ⟨fun j hj hεj ↦ ?_,
        fun i hi ↦ ih2 i fun j hj hεj ↦ hi j (List.mem_cons_of_mem j₀ hj) hεj⟩
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact absurd hεj hε
      · exact ih1 j hjr hεj

/-- The vertex set of $P_d$ contains a $\lfloor d/2 \rfloor$-dimensional parallelepiped
via the disjoint adjacent transpositions $t_j = (2j-1 \;\; 2j)$ (non-degenerate for $d \ge 2$). -/
theorem permutohedronVertices_containsParallelepiped (d : ℕ) :
    ContainsParallelepiped (permutohedronVertices d) (d / 2) := by
  let v₀ : Fin d → ℝ := fun i ↦ (i.val + 1 : ℝ)
  let v : Fin (d / 2) → (Fin d → ℝ) := fun j i ↦
    if i = adjA d j then 1 else if i = adjB d j then -1 else 0
  have hsumA : ∀ (c : Fin (d / 2) → ℝ) (j : Fin (d / 2)),
      (∑ k : Fin (d / 2), c k • v k) (adjA d j) = c j := fun c j ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk; simp [v, adjA_ne_adjA hk.symm, adjA_ne_adjB j k]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsumB : ∀ (c : Fin (d / 2) → ℝ) (j : Fin (d / 2)),
      (∑ k : Fin (d / 2), c k • v k) (adjB d j) = -c j := fun c j ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [v, (adjA_ne_adjB j j).symm]
    · intro k _ hk; simp [v, (adjA_ne_adjB k j).symm, adjB_ne_adjB hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [containsParallelepiped_def]
  refine ⟨v₀, v, ?_, fun ε ↦ mem_permutohedronVertices.mpr
      ⟨permFromTranspositions d ε (List.finRange (d / 2)), ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    simpa [hsumA c j] using congr_fun hc (adjA d j)
  · have hspec := permFromTranspositions_spec d ε (List.finRange (d / 2)) (List.nodup_finRange _)
    ext i
    by_cases hiA : ∃ j : Fin (d / 2), i = adjA d j
    · obtain ⟨j, rfl⟩ := hiA
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε j) with h0 | h1
      · have hfix : permFromTranspositions d ε (List.finRange (d / 2)) (adjA d j) = adjA d j :=
          hspec.2 (adjA d j) fun k _ hk1 ↦ ⟨adjA_ne_adjA (fun h ↦ by subst h; simp [h0] at hk1),
            adjA_ne_adjB j k⟩
        simp [v₀, hfix, hsumA, h0]
      · have hswap := (hspec.1 j (List.mem_finRange j) h1).1
        rw [Pi.add_apply, hswap, hsumA, h1]
        simp only [v₀, adjA, adjB, Fin.val_one]; push_cast; ring
    · by_cases hiB : ∃ j : Fin (d / 2), i = adjB d j
      · obtain ⟨j, rfl⟩ := hiB
        rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε j) with h0 | h1
        · have hfix : permFromTranspositions d ε (List.finRange (d / 2)) (adjB d j) = adjB d j :=
            hspec.2 (adjB d j) fun k _ hk1 ↦ ⟨(adjA_ne_adjB k j).symm,
              adjB_ne_adjB (fun h ↦ by subst h; simp [h0] at hk1)⟩
          simp [v₀, hfix, hsumB, h0]
        · have hswap := (hspec.1 j (List.mem_finRange j) h1).2
          rw [Pi.add_apply, hswap, hsumB, h1]
          simp only [v₀, adjA, adjB, Fin.val_one]; push_cast; ring
      · have hfix : permFromTranspositions d ε (List.finRange (d / 2)) i = i :=
          hspec.2 i fun k _ _ ↦ ⟨fun h ↦ hiA ⟨k, h⟩, fun h ↦ hiB ⟨k, h⟩⟩
        have hsum : (∑ k : Fin (d / 2), (ε k : ℝ) • v k) i = 0 := by
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun k _ ↦ by
            have h1 : i ≠ adjA d k := fun h ↦ hiA ⟨k, h⟩
            have h2 : i ≠ adjB d k := fun h ↦ hiB ⟨k, h⟩
            simp [v, h1, h2]
        simp [v₀, hfix, hsum]

/-- Equation `\label{cubeinP}`: for $d \ge 2$ and any finite set $A \subset \mathbb{R}^d$
containing the vertices of $P_d$,
$|A + A| \ge C_{\lfloor d/2 \rfloor}(|A| - 2^{\lfloor d/2 \rfloor}) + 3^{\lfloor d/2 \rfloor}$. -/
theorem permutohedron_sumset_bound {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (Fin d → ℝ)} (hsub : permutohedronVertices d ⊆ A) :
    expFreimanConst (d / 2) * ((A.card : ℝ) - 2 ^ (d / 2)) + 3 ^ (d / 2) ≤
      ((A + A).card : ℝ) := by
  obtain ⟨v₀, v, hli, hmem⟩ :=
    (containsParallelepiped_def _ _).mp (permutohedronVertices_containsParallelepiped d)
  exact card_add_self_ge_of_containsParallelepiped (by omega)
    ((containsParallelepiped_def _ _).mpr ⟨v₀, v, hli, fun ε ↦ hsub (hmem ε)⟩)

private lemma sumset_bound_int_of_real {d k : ℕ} {A : Finset (Fin d → ℤ)}
    (hsub : permutohedronVerticesInt d ⊆ A)
    (hreal : ∀ B : Finset (Fin d → ℝ), permutohedronVertices d ⊆ B →
      expFreimanConst k * ((B.card : ℝ) - 2 ^ k) + 3 ^ k ≤ ((B + B).card : ℝ)) :
    expFreimanConst k * ((A.card : ℝ) - 2 ^ k) + 3 ^ k ≤ ((A + A).card : ℝ) := by
  let f : (Fin d → ℤ) → (Fin d → ℝ) := fun x i ↦ (x i : ℝ)
  have hinj : Function.Injective f := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congr_fun h i)
  have hpv : (permutohedronVerticesInt d).image f = permutohedronVertices d := by
    ext x; simp only [Finset.mem_image, mem_permutohedronVerticesInt, mem_permutohedronVertices]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, by ext i; simp [f]⟩
    · rintro ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, by ext i; simp [f]⟩
  have hadd_eq : A.image f + A.image f = (A + A).image f := by
    ext z; simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ext i; simp [f]⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, by ext i; simp [f]⟩
  have hbound := hreal (A.image f) (hpv ▸ Finset.image_subset_image hsub)
  rwa [Finset.card_image_of_injective A hinj, hadd_eq,
    Finset.card_image_of_injective (A + A) hinj] at hbound

/-- Integer version of `\label{cubeinP}`: for $d \ge 2$ and any finite set
$A \subset \mathbb{Z}^d$ containing the vertices of $P_d$,
$|A + A| \ge C_{\lfloor d/2 \rfloor}(|A| - 2^{\lfloor d/2 \rfloor}) + 3^{\lfloor d/2 \rfloor}$. -/
theorem permutohedron_sumset_bound_int {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hsub : permutohedronVerticesInt d ⊆ A) :
    expFreimanConst (d / 2) * ((A.card : ℝ) - 2 ^ (d / 2)) + 3 ^ (d / 2) ≤
      ((A + A).card : ℝ) :=
  sumset_bound_int_of_real hsub fun _ ↦ permutohedron_sumset_bound hd

/-! ### Section 2: Lehmer-Code Coordinate Compression and the $C_{d-1}$ Bound -/

/-- Single-coordinate compression `Finset.coordCompress i` is monotone under set inclusion. -/
theorem coordCompress_mono {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    {i : ι} {A B : Finset (ι → R)} (hAB : A ⊆ B) :
    Finset.coordCompress i A ⊆ Finset.coordCompress i B := by
  intro x hx
  obtain ⟨t, ht, hxi⟩ := Finset.mem_coordCompress.mp hx
  have hfib : Finset.coordFiber i x A ⊆ Finset.coordFiber i x B := by
    intro r hr
    rw [Finset.mem_coordFiber] at hr ⊢
    exact hAB hr
  exact Finset.mem_coordCompress.mpr
    ⟨t, lt_of_lt_of_le ht (Finset.card_le_card hfib), hxi⟩

/-- Iterated coordinate compression `Finset.compressAlong l` is monotone under set inclusion. -/
theorem compressAlong_mono {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (l : List ι) {A B : Finset (ι → R)} (hAB : A ⊆ B) :
    Finset.compressAlong l A ⊆ Finset.compressAlong l B := by
  induction l with
  | nil => simpa using hAB
  | cons i rest ih =>
    rw [Finset.compressAlong_cons, Finset.compressAlong_cons]
    exact coordCompress_mono ih

/-- Full coordinate compression `Finset.fullCoordCompress d` is monotone under set inclusion. -/
theorem fullCoordCompress_mono {R : Type*} [NatCast R] [DecidableEq R] (d : ℕ)
    {A B : Finset (Fin d → R)} (hAB : A ⊆ B) :
    Finset.fullCoordCompress d A ⊆ Finset.fullCoordCompress d B := by
  rw [Finset.fullCoordCompress_def, Finset.fullCoordCompress_def]
  exact compressAlong_mono (List.finRange d) hAB

/-- The $0$-indexed staircase box
$\{0, \dots, d-1\} \times \{0, \dots, d-2\} \times \cdots \times \{0\} \subset \mathbb{R}^d$. -/
noncomputable def staircaseBox (d : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun i : Fin d ↦ (Finset.range (d - i.1)).image (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `staircaseBox`. -/
theorem staircaseBox_def (d : ℕ) :
    staircaseBox d =
      Fintype.piFinset fun i : Fin d ↦ (Finset.range (d - i.1)).image (Nat.cast : ℕ → ℝ) := by
  rfl

/-- Membership characterization for `staircaseBox`. -/
@[simp]
theorem mem_staircaseBox {d : ℕ} {x : Fin d → ℝ} :
    x ∈ staircaseBox d ↔ ∀ i : Fin d, ∃ m : ℕ, m < d - i.1 ∧ (m : ℝ) = x i := by
  simp [staircaseBox_def, Fintype.mem_piFinset]

private def stageOff (d k : ℕ) (x : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, i.1 < k → ∃ m : ℕ, m < d ∧ x i = (m + 1 : ℝ)) ∧
  (∀ i j : Fin d, i.1 < k → j.1 < k → i ≠ j → x i ≠ x j) ∧
  (∀ i : Fin d, k + 1 ≤ i.1 → ∃ m : ℕ, m < d - i.1 ∧ x i = (m : ℝ))

private def stagePred (d k : ℕ) (x : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, i.1 < k → ∃ m : ℕ, m < d ∧ x i = (m + 1 : ℝ)) ∧
  (∀ i j : Fin d, i.1 < k → j.1 < k → i ≠ j → x i ≠ x j) ∧
  (∀ i : Fin d, k ≤ i.1 → ∃ m : ℕ, m < d - i.1 ∧ x i = (m : ℝ))

private lemma permutohedronVertices_iff_stagePred (d : ℕ) (x : Fin d → ℝ) :
    x ∈ permutohedronVertices d ↔ stagePred d d x := by
  classical
  constructor
  · intro hx
    obtain ⟨σ, rfl⟩ := mem_permutohedronVertices.mp hx
    refine ⟨fun i _ ↦ ⟨(σ i).val, (σ i).2, by simp⟩, fun i j _ _ hij ↦ ?_,
      fun i hi ↦ absurd i.2 (by omega)⟩
    intro heq
    apply hij
    apply σ.injective
    exact Fin.ext (Nat.cast_injective (add_right_cancel heq))
  · rintro ⟨h1, h2, _⟩
    let f : Fin d → Fin d := fun i ↦
      ⟨Classical.choose (h1 i i.2), (Classical.choose_spec (h1 i i.2)).1⟩
    have hf_val : ∀ i : Fin d, ((f i).val + 1 : ℝ) = x i := fun i ↦
      (Classical.choose_spec (h1 i i.2)).2.symm
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne_x := h2 i j i.2 j.2 hne
      rw [← hf_val i, ← hf_val j] at hne_x
      have hv : (f i).val = (f j).val := congrArg Fin.val hij
      exact hne_x (by rw [hv])
    let σ : Equiv.Perm (Fin d) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine mem_permutohedronVertices.mpr ⟨σ, funext fun i ↦ ?_⟩
    exact hf_val i

private lemma stagePred_succ_update_iff (d k : ℕ) (hk : k < d) (x : Fin d → ℝ) (r : ℝ) :
    stagePred d (k + 1) (Function.update x ⟨k, hk⟩ r) ↔
      stageOff d k x ∧ (∃ m : ℕ, m < d ∧ r = (m + 1 : ℝ)) ∧
        (∀ j : Fin d, j.1 < k → r ≠ x j) := by
  let i₀ : Fin d := ⟨k, hk⟩
  have hi₀ : i₀.1 = k := rfl
  have hne_lt : ∀ i : Fin d, i.1 < k → i ≠ i₀ := fun i hi h ↦ by subst h; omega
  have hne_ge : ∀ i : Fin d, k + 1 ≤ i.1 → i ≠ i₀ := fun i hi h ↦ by subst h; omega
  have hlt_ne : ∀ i : Fin d, i.1 < k + 1 → i ≠ i₀ → i.1 < k := fun i hi hni ↦ by
    have : i.1 ≠ k := fun h ↦ hni (Fin.ext h); omega
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i hi ↦ by simpa [i₀, Function.update_of_ne (hne_lt i hi)] using h1 i (by omega),
      fun i j hi hj hij ↦ by
        simpa [i₀, Function.update_of_ne (hne_lt i hi),
          Function.update_of_ne (hne_lt j hj)] using h2 i j (by omega) (by omega) hij,
      fun i hi ↦ by simpa [i₀, Function.update_of_ne (hne_ge i hi)] using h3 i hi⟩,
      by simpa [i₀] using h1 i₀ (by omega), fun j hj ↦ by
        simpa [i₀, Function.update_of_ne (hne_lt j hj)] using
          h2 i₀ j (by omega) (by omega) (hne_lt j hj).symm⟩
  · rintro ⟨⟨h1, h2, h3⟩, hr1, hr2⟩
    refine ⟨fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_,
      fun i hi ↦ by simpa [i₀, Function.update_of_ne (hne_ge i hi)] using h3 i hi⟩
    · by_cases hi0 : i = i₀
      · subst hi0; simpa [i₀] using hr1
      · simpa [i₀, Function.update_of_ne hi0] using h1 i (hlt_ne i hi hi0)
    · by_cases hi0 : i = i₀
      · subst hi0; simpa [i₀, Function.update_of_ne hij.symm] using hr2 j (hlt_ne j hj hij.symm)
      · by_cases hj0 : j = i₀
        · subst hj0; simpa [i₀, Function.update_of_ne hij] using (hr2 i (hlt_ne i hi hij)).symm
        · simpa [i₀, Function.update_of_ne hi0, Function.update_of_ne hj0] using
            h2 i j (hlt_ne i hi hi0) (hlt_ne j hj hj0) hij

private lemma card_filter_lt_eq (d k : ℕ) (hk : k ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ j.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_nbij (fun j ↦ j.1)
    (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_range] at hm
  exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hm⟩), rfl⟩

private lemma coordCompress_stage_step (d k : ℕ) (hk : k < d) (A : Finset (Fin d → ℝ))
    (hA : ∀ y : Fin d → ℝ, y ∈ A ↔ stagePred d (k + 1) y) (x : Fin d → ℝ) :
    x ∈ Finset.coordCompress ⟨k, hk⟩ A ↔ stagePred d k x := by
  let i₀ : Fin d := ⟨k, hk⟩
  rw [Finset.mem_coordCompress]
  by_cases hoff : stageOff d k x
  · let U : Finset ℝ := (Finset.range d).image fun m : ℕ ↦ (m + 1 : ℝ)
    let F : Finset ℝ := (Finset.univ.filter fun j : Fin d ↦ j.1 < k).image x
    have hfib : Finset.coordFiber i₀ x A = U \ F := by
      ext r
      rw [Finset.mem_coordFiber, hA, stagePred_succ_update_iff d k hk x r]
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
        Finset.mem_univ, true_and, hoff, U, F]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hne⟩
        exact ⟨⟨m, hm, rfl⟩, fun ⟨j, hj, hxj⟩ ↦ hne j hj hxj.symm⟩
      · rintro ⟨⟨m, hm, rfl⟩, hnot⟩
        exact ⟨⟨m, hm, rfl⟩, fun j hj hEq ↦ hnot ⟨j, hj, hEq.symm⟩⟩
    have hFU : F ⊆ U := fun r hr ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨m, hm, hxm⟩ := hoff.1 j (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, hxm.symm⟩
    have hUcard : U.card = d := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Nat.cast_injective (add_right_cancel h)),
        Finset.card_range]
    have hFcard : F.card = k := by
      rw [Finset.card_image_of_injOn ?_, card_filter_lt_eq d k hk.le]
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      exact hoff.2.1 j₁ j₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2 hne heq
    rw [hfib, Finset.card_sdiff_of_subset hFU, hUcard, hFcard]
    constructor
    · rintro ⟨t, ht, hxi⟩
      refine ⟨hoff.1, hoff.2.1, fun i hi ↦ ?_⟩
      rcases eq_or_lt_of_le hi with hik | hik
      · exact (Fin.ext hik.symm : i = i₀) ▸ ⟨t, ht, hxi⟩
      · exact hoff.2.2 i hik
    · rintro ⟨_, _, h3⟩
      exact h3 i₀ (le_refl k)
  · have hfib_empty : Finset.coordFiber i₀ x A = ∅ :=
        Finset.eq_empty_of_forall_notMem fun r hr ↦ by
      rw [Finset.mem_coordFiber, hA, stagePred_succ_update_iff d k hk x r] at hr
      exact hoff hr.1
    rw [hfib_empty, Finset.card_empty]
    simp only [Nat.not_lt_zero, false_and, exists_false, false_iff]
    exact fun hpred ↦ hoff ⟨hpred.1, hpred.2.1, fun i hi ↦ hpred.2.2 i (by omega)⟩

private lemma compressAlong_drop_permutohedronVertices (d m : ℕ) (hm : m ≤ d)
    (x : Fin d → ℝ) :
    x ∈ Finset.compressAlong ((List.finRange d).drop (d - m)) (permutohedronVertices d) ↔
      stagePred d (d - m) x := by
  induction m generalizing x with
  | zero =>
    have hdrop : (List.finRange d).drop (d - 0) = [] := by simp [List.drop_eq_nil_iff]
    rw [hdrop, Finset.compressAlong_nil]
    exact permutohedronVertices_iff_stagePred d x
  | succ m ih =>
    let k := d - (m + 1)
    have hk : k < d := by omega
    have hks : k + 1 = d - m := by omega
    have hlen : k < (List.finRange d).length := by simp [hk]
    have hdrop : (List.finRange d).drop k =
        (List.finRange d)[k] :: (List.finRange d).drop (k + 1) :=
      (List.cons_getElem_drop_succ (l := List.finRange d) (n := k)).symm
    rw [hdrop, List.getElem_finRange hlen, Finset.compressAlong_cons]
    have ih' := ih (by omega)
    simp_rw [← hks] at ih'
    exact coordCompress_stage_step d k hk _ ih' x

/-- Full coordinate compression sends the vertex set of the permutohedron $P_d$ to the
staircase box $\{0, \dots, d-1\} \times \{0, \dots, d-2\} \times \cdots \times \{0\}$. -/
theorem fullCoordCompress_permutohedronVertices (d : ℕ) :
    Finset.fullCoordCompress d (permutohedronVertices d) = staircaseBox d := by
  ext x
  rw [Finset.fullCoordCompress_def]
  have hstage := compressAlong_drop_permutohedronVertices d d (le_refl d) x
  rw [show (List.finRange d).drop (d - d) = List.finRange d by simp, Nat.sub_self] at hstage
  rw [hstage, mem_staircaseBox]
  exact ⟨fun ⟨_, _, h3⟩ i ↦ let ⟨m, hm, h⟩ := h3 i (Nat.zero_le i.1); ⟨m, hm, h.symm⟩,
    fun hx ↦ ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun i _ ↦ let ⟨m, hm, h⟩ := hx i; ⟨m, hm, h.symm⟩⟩⟩

private lemma staircaseBox_containsParallelepiped {d : ℕ} (hd : 2 ≤ d) :
    ContainsParallelepiped (staircaseBox d) (d - 1) := by
  let v : Fin (d - 1) → (Fin d → ℝ) := fun j ↦ Pi.single ⟨j.1, by omega⟩ (1 : ℝ)
  have heval_lt : ∀ (c : Fin (d - 1) → ℝ) (i : Fin d) (hi : i.1 < d - 1),
      (∑ j : Fin (d - 1), c j • v j) i = c ⟨i.1, hi⟩ := fun c i hi ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [v]
    · intro j _ hj
      have hne : (⟨j.1, by omega⟩ : Fin d) ≠ i := fun h ↦ hj (Fin.ext (Fin.mk.inj h))
      simp [v, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have heval_ge : ∀ (c : Fin (d - 1) → ℝ) (i : Fin d), ¬ i.1 < d - 1 →
      (∑ j : Fin (d - 1), c j • v j) i = 0 := fun c i hi ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : (⟨j.1, by omega⟩ : Fin d) ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [v, hne.symm]
  rw [containsParallelepiped_def]
  refine ⟨0, v, ?_, fun ε ↦ mem_staircaseBox.mpr fun i ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    simpa [heval_lt c ⟨j₀.1, by omega⟩ j₀.2] using congr_fun hc ⟨j₀.1, by omega⟩
  · by_cases hi : i.1 < d - 1
    · refine ⟨(ε ⟨i.1, hi⟩).val, by have := (ε ⟨i.1, hi⟩).2; omega, ?_⟩
      simp [heval_lt _ i hi]
    · exact ⟨0, by omega, by simp [heval_ge _ i hi]⟩

/-- Section 6 coordinate-compression reduction (lines 973--977): for any finite set
$A \subset \mathbb{R}^d$ containing the vertices of $P_d$, full coordinate compression yields a
downward-closed set $B \subset \mathbb{R}^d$ containing the staircase box
$\{0, \dots, d-1\} \times \cdots \times \{0\}$ with $|B| = |A|$ and $|B + B| \le |A + A|$. -/
theorem exists_downSet_staircaseBox_of_permutohedronVertices {d : ℕ}
    {A : Finset (Fin d → ℝ)} (hsub : permutohedronVertices d ⊆ A) :
    ∃ B : Finset (Fin d → ℝ),
      Finset.IsDownSet B ∧
      staircaseBox d ⊆ B ∧
      B.card = A.card ∧
      (B + B).card ≤ (A + A).card := by
  refine ⟨Finset.fullCoordCompress d A, Finset.isDownSet_fullCoordCompress d A, ?_,
    Finset.card_fullCoordCompress d A, Finset.card_add_self_fullCoordCompress_le d A⟩
  rw [← fullCoordCompress_permutohedronVertices d]
  exact fullCoordCompress_mono d hsub

/-- Improved sumset bound via Lehmer-code coordinate compression: for $d \ge 2$ and any finite
set $A \subset \mathbb{R}^d$ containing the vertices of $P_d$,
$|A + A| \ge C_{d-1}(|A| - 2^{d-1}) + 3^{d-1}$. -/
theorem permutohedron_sumset_bound_improved {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (Fin d → ℝ)} (hsub : permutohedronVertices d ⊆ A) :
    expFreimanConst (d - 1) * ((A.card : ℝ) - 2 ^ (d - 1)) + 3 ^ (d - 1) ≤
      ((A + A).card : ℝ) := by
  obtain ⟨B, _, hbox, hcard, hadd⟩ :=
    exists_downSet_staircaseBox_of_permutohedronVertices hsub
  obtain ⟨v₀, v, hli, hmem⟩ :=
    (containsParallelepiped_def _ _).mp (staircaseBox_containsParallelepiped hd)
  have hPB : ContainsParallelepiped B (d - 1) :=
    (containsParallelepiped_def _ _).mpr ⟨v₀, v, hli, fun ε ↦ hbox (hmem ε)⟩
  have hB := card_add_self_ge_of_containsParallelepiped (by omega) hPB
  rw [hcard] at hB
  exact hB.trans (Nat.cast_le.mpr hadd)

/-- Integer version of the improved sumset bound: for $d \ge 2$ and any finite set
$A \subset \mathbb{Z}^d$ containing the vertices of $P_d$,
$|A + A| \ge C_{d-1}(|A| - 2^{d-1}) + 3^{d-1}$. -/
theorem permutohedron_sumset_bound_improved_int {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hsub : permutohedronVerticesInt d ⊆ A) :
    expFreimanConst (d - 1) * ((A.card : ℝ) - 2 ^ (d - 1)) + 3 ^ (d - 1) ≤
      ((A + A).card : ℝ) :=
  sumset_bound_int_of_real hsub fun _ ↦ permutohedron_sumset_bound_improved hd

/-! ### Section 3: Source Discrepancy Counterexamples -/

private lemma card_slice_eq_choose (k s : ℕ) :
    (Finset.univ.filter fun u : Fin k → Fin 2 ↦ hammingWeight u = s).card = Nat.choose k s := by
  let supp : (Fin k → Fin 2) → Finset (Fin k) := fun u ↦ Finset.univ.filter fun i ↦ u i = 1
  let vec : Finset (Fin k) → Fin k → Fin 2 := fun S i ↦ if i ∈ S then 1 else 0
  have hwt : ∀ u, hammingWeight u = (supp u).card := fun u ↦ by
    rw [hammingWeight_eq_sum, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦
      (by decide : ∀ b : Fin 2, b.val = if b = 1 then 1 else 0) _
  have hvs : ∀ u, vec (supp u) = u := fun u ↦ funext fun i ↦ by
    simp only [vec, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ b : Fin 2, (if b = 1 then (1 : Fin 2) else 0) = b) (u i)
  have hsv : ∀ S, supp (vec S) = S := fun S ↦ Finset.ext fun i ↦ by
    simp only [supp, vec, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> simp [hi]
  conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
  rw [← Finset.card_powersetCard]
  refine Finset.card_nbij supp ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hwt u ▸ hu.2⟩)
  · intro u₁ _ u₂ _ h; simpa [hvs] using congrArg vec h
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    exact ⟨vec S, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hwt, hsv, hS.2]⟩), hsv S⟩

/-- Counterexample refuting the claimed sufficiency of $f_1(k, m) \le 0$ for one-step
redistribution in Subsection 5.2 (lines 738--745): at $(k, m) = (15, 8)$ ($d = 17$), taking
$x_u = \mathbf{1}_{|u| \le 7}$ and $y_w \equiv 2$ satisfies `ValidCubeSeq 15 x y` and
$f_1(15, 8) = -87 \le 0$, yet $\sum_{s \in \{5, 6, 7\}} (D_s - C_{17}) X_s = -65279.5 < 0$. -/
theorem redistribution_step_counterexample_15_8 :
    let x : (Fin 15 → Fin 2) → ℝ := fun u ↦ if hammingWeight u ≤ 7 then 1 else 0
    let y : (Fin 15 → Fin 3) → ℝ := fun _ ↦ 2
    ValidCubeSeq 15 x y ∧
      kefPoly 15 8 ≤ 0 ∧
      ∑ s ∈ ({5, 6, 7} : Finset ℕ),
        (strongCoeff 17 15 s - expFreimanConst 17) * sliceSum 15 (17 - 15) x s < 0 := by
  intro x y
  have hvalid : ValidCubeSeq 15 x y := by
    refine ⟨fun u ↦ by dsimp [x]; split_ifs <;> norm_num, fun _ ↦ by norm_num,
      fun u v ↦ by dsimp [x, y]; split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
    have hwt : hammingWeight u ≤ hammingWeight v := by
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ Fin.le_def.mp (huv i)
    dsimp [x]
    split_ifs with hv hu
    · norm_num
    · omega
    · norm_num
    · norm_num
  have hslice : ∀ s : ℕ, s ≤ 7 → sliceSum 15 (17 - 15) x s = (Nat.choose 15 s : ℝ) := by
    intro s hs
    rw [sliceSum_def]
    have hconst : ∑ u ∈ Finset.univ.filter (fun u : Fin 15 → Fin 2 ↦ hammingWeight u = s),
        (x u) ^ (17 - 15) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin 15 → Fin 2 ↦ hammingWeight u = s), (1 : ℝ) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hle : hammingWeight u ≤ 7 := (Finset.mem_filter.mp hu).2.symm ▸ hs
        simp [x, hle]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, card_slice_eq_choose]
  have hsum_neg : ∑ s ∈ ({5, 6, 7} : Finset ℕ),
      (strongCoeff 17 15 s - expFreimanConst 17) * sliceSum 15 (17 - 15) x s < 0 := by
    have hC : expFreimanConst 17 = 1533 / 2 := by
      rw [show (17 : ℕ) = 2 * 8 + 1 by rfl, expFreimanConst_two_mul_add_one (by omega)]; norm_num
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hC, hslice 5 (by omega), hslice 6 (by omega), hslice 7 (by omega)]
    norm_num [strongCoeff_def, Nat.choose]
  exact ⟨hvalid, by norm_num [kefPoly_def], hsum_neg⟩

/-- Refutation of the Subsection 5.2 (lines 734--745) claimed sufficiency of $f_1(k, m) \le 0$
for one-step redistribution, proved from `redistribution_step_counterexample_15_8`. -/
theorem redistribution_step_false :
    ¬ (∀ m k : ℕ, 3 ≤ m → m + 2 ≤ k → k ≤ 2 * m - 1 → kefPoly k m ≤ 0 →
        ∀ (x : (Fin k → Fin 2) → ℝ) (y : (Fin k → Fin 3) → ℝ),
          ValidCubeSeq k x y →
          0 ≤ ∑ s ∈ ({k - m - 2, k - m - 1, k - m} : Finset ℕ),
            (strongCoeff (2 * m + 1) k s - expFreimanConst (2 * m + 1)) *
              sliceSum k (2 * m + 1 - k) x s) := by
  intro h
  have hce := redistribution_step_counterexample_15_8
  dsimp only at hce
  obtain ⟨hvalid, hkef, hneg⟩ := hce
  have hnonneg := h 8 15 (by omega) (by omega) (by omega) hkef _ _ hvalid
  rw [show 15 - 8 - 2 = 5 by rfl, show 15 - 8 - 1 = 6 by rfl, show 15 - 8 = 7 by rfl,
    show 2 * 8 + 1 = 17 by rfl] at hnonneg
  linarith

/-- Counterexample to the Section 6 claim (lines 969--970) at $d = 3$: the vertex set of $P_3$
contains a non-degenerate $2$-dimensional parallelepiped ($2 > \lfloor 3/2 \rfloor = 1$). -/
theorem permutohedron_three_contains_two_cube :
    ContainsParallelepiped (permutohedronVertices 3) 2 := by
  let v₀ : Fin 3 → ℝ := ![1, 2, 3]
  let v : Fin 2 → (Fin 3 → ℝ) := ![ ![1, -1, 0], ![1, 1, -2] ]
  rw [containsParallelepiped_def]
  refine ⟨v₀, v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 : (∑ j : Fin 2, c j • v j) 2 = 0 := congr_fun hc 2
    have h0 : (∑ j : Fin 2, c j • v j) 0 = 0 := congr_fun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, v] at h2 h0
    norm_num at h2 h0
    intro j; fin_cases j <;> dsimp <;> linarith
  · intro ε
    refine mem_permutohedronVertices.mpr ?_
    rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε 0) with h0 | h0 <;>
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε 1) with h1 | h1
    · exact ⟨1, by ext i; fin_cases i <;> simp [v₀, v, h0, h1] <;> norm_num⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
        ext i; fin_cases i <;> simp [v₀, v, h0, h1, Equiv.swap_apply_def]; norm_num⟩
    · exact ⟨Equiv.swap 0 1, by
        ext i; fin_cases i <;> simp [v₀, v, h0, h1, Equiv.swap_apply_def] <;> norm_num⟩
    · exact ⟨Equiv.swap 0 2, by
        ext i; fin_cases i <;> simp [v₀, v, h0, h1, Equiv.swap_apply_def] <;> norm_num⟩

/-- Counterexample to the Section 6 claim (lines 969--970) at $d = 4$: the vertex set of $P_4$
contains a non-degenerate $3$-dimensional parallelepiped ($3 > 4/2 = 2$). -/
theorem permutohedron_four_contains_three_cube :
    ContainsParallelepiped (permutohedronVertices 4) 3 := by
  let v₀ : Fin 4 → ℝ := ![1, 2, 3, 4]
  let v : Fin 3 → (Fin 4 → ℝ) := ![ ![1, -1, 0, 0], ![0, 0, 1, -1], ![2, 2, -2, -2] ]
  rw [containsParallelepiped_def]
  refine ⟨v₀, v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (∑ j : Fin 3, c j • v j) 0 = 0 := congr_fun hc 0
    have h1 : (∑ j : Fin 3, c j • v j) 1 = 0 := congr_fun hc 1
    have h2 : (∑ j : Fin 3, c j • v j) 2 = 0 := congr_fun hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, v] at h0 h1 h2
    norm_num at h0 h1 h2
    intro j; fin_cases j <;> dsimp <;> linarith
  · intro ε
    let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let σ : Equiv.Perm (Fin 4) :=
      (if ε 2 = 1 then σ₂ else 1) * (if ε 0 = 1 then σ₀ else 1) * (if ε 1 = 1 then σ₁ else 1)
    refine mem_permutohedronVertices.mpr ⟨σ, ?_⟩
    rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε 0) with h0 | h0 <;>
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε 1) with h1 | h1 <;>
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (ε 2) with h2 | h2 <;>
      · ext i; fin_cases i <;>
          simp [σ, σ₀, σ₁, σ₂, v₀, v, h0, h1, h2, Fin.sum_univ_three, Equiv.swap_apply_def] <;>
          norm_num

/-- Refutation of the Section 6 claim (lines 969--970) that every affine hypercube inside the
vertex set of $P_d$ has dimension at most $d / 2$: at $d = 3$, $P_3$ contains a $2$-dimensional
parallelepiped (`permutohedron_three_contains_two_cube`) with $2 \cdot 2 > 3$. -/
theorem permutohedron_dim_le_half_false :
    ¬ (∀ d k : ℕ, ContainsParallelepiped (permutohedronVertices d) k → 2 * k ≤ d) := by
  intro h
  have hle := h 3 2 permutohedron_three_contains_two_cube
  omega

/-- Refutation of the Section 6 claim (lines 969--970) even when restricted to $d \ge 2$ and
even $d$: at $d = 4$, $P_4$ contains a $3$-dimensional parallelepiped
(`permutohedron_four_contains_three_cube`) with $2 \cdot 3 > 4$. -/
theorem permutohedron_even_dim_le_half_false :
    ¬ (∀ d k : ℕ, 2 ≤ d → Even d →
        ContainsParallelepiped (permutohedronVertices d) k → 2 * k ≤ d) := by
  intro h
  have hle := h 4 3 (by omega) ⟨2, rfl⟩ permutohedron_four_contains_three_cube
  omega

/-- The exponential Freiman dimension of the vertex set of $P_4$ is exactly $3$. -/
theorem permutohedron_four_expFreimanDim :
    expFreimanDim (permutohedronVertices 4) = 3 := by
  apply le_antisymm
  · by_contra hgt
    have h4 : 4 ≤ expFreimanDim (permutohedronVertices 4) := by omega
    obtain ⟨v₀, v, hli, hmem⟩ :=
      (containsParallelepiped_def _ _).mp
        (containsParallelepiped_of_le_expFreimanDim (by omega : 1 ≤ 4) h4)
    have hv_sum : ∀ j : Fin 4, ∑ i : Fin 4, v j i = 0 := fun j ↦ by
      have hv0_sum := permutohedronVertices_sum_eq 4 (hmem 0)
      have hvj_sum := permutohedronVertices_sum_eq 4 (hmem (basisVec j))
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, zero_smul,
        Finset.sum_const_zero, add_zero] at hv0_sum
      have hbasis : ∑ k : Fin 4, ((basisVec j k : ℕ) : ℝ) • v k = v j := by
        have hterm : ∀ k : Fin 4,
            ((basisVec j k : ℕ) : ℝ) • v k = if k = j then v j else 0 := fun k ↦ by
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        simp [hterm]
      rw [hbasis] at hvj_sum
      simp only [Pi.add_apply, Finset.sum_add_distrib] at hvj_sum
      linarith
    let π : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun w i ↦ w ⟨i.1, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hli_proj : LinearIndependent ℝ (fun j : Fin 4 ↦ π (v j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let w : Fin 4 → ℝ := ∑ j : Fin 4, c j • v j
      have hw_proj : π w = 0 := by simpa [w, map_sum, map_smul] using hc
      have hw0 : w 0 = 0 := congr_fun hw_proj 0
      have hw1 : w 1 = 0 := congr_fun hw_proj 1
      have hw2 : w 2 = 0 := congr_fun hw_proj 2
      have hw_sum : ∑ i : Fin 4, w i = 0 := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hv_sum]
      have hw3 : w 3 = 0 := by rw [Fin.sum_univ_four] at hw_sum; linarith
      exact Fintype.linearIndependent_iff.mp hli c (funext fun i ↦ by
        fin_cases i <;> dsimp <;> assumption)
    have hle := hli_proj.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  · exact le_expFreimanDim_of_containsParallelepiped permutohedron_four_contains_three_cube

end Papers.arxiv_2512_14403
