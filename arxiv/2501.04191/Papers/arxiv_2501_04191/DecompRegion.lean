module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Ji Hong, George D. Nasr, "IDP for
   2-Partition Maximal Symmetric Polytopes", arXiv:2501.04191v1, https://arxiv.org/abs/2501.04191.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04191.SameSizeDiff

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.2: Extreme Points and the Decomposition Triangle `conv(λ, μ, ι)`

Formalization of Lemma 4.2 (`lem:dec`) from Su Ji Hong and George D. Nasr, *IDP for 2-Partition
Maximal Symmetric Polytopes* (`arXiv:2501.04191v1`), including the extreme-point decomposition of
`Newt(s_λ + s_μ)`, the repaired inclusion in `conv(λ, μ, ι)` (`c ≥ 0` rather than `c > 0`),
the dilated lattice-point version used in Theorem 4.3, and a boundary-point counterexample on
the segment `[2λ, 2μ]`.

## Main declarations

- Two-partition Newton polytope identities: `newtonPolytope_add_schur_eq_convexHull`,
  `polytope_eq_newtonPolytope_add_schur`, `isSymmetric_newtonPolytope_add_schur`,
  `nsmul_newtonPolytope_add_schur_eq`, `MLP_symOrbit_pair_helper`.
- Lemma 4.2 (`lem:dec`): `extremePoints_newt_add_two_partitions`,
  `mem_dec_region_of_mem_poly_diff_newt`, `lem_dec_for_polytope`,
  `lem_dec_for_dilated_polytope`.
- Boundary-point counterexample: `lem_dec_interior_counterexample`.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.04191v1`).

- `lem:dec` (`main.tex:606-644`): `extremePoints_newt_add_two_partitions`,
  `mem_dec_region_of_mem_poly_diff_newt`, `lem_dec_for_polytope`,
  `lem_dec_for_dilated_polytope`.
- Boundary-point counterexample (`main.tex:607, 670, 686`): `lem_dec_interior_counterexample`.

## Formalization notes

Lemma 4.2 (`main.tex:607`) and the proof of Theorem 4.3 (`main.tex:670, 686`) assert that weakly
decreasing lattice points in `t P \ (N_{tλ} ∪ N_{tμ})` lie in the strict interior (`a, b, c > 0`)
and satisfy `x < α₁`. For `λ = (4, 1, 1)`, `μ = (3, 3, 0)`, and `t = 2`, the lattice point
`(7, 4, 1)` lies on the edge `[2λ, 2μ]` with `c = 0` and `x = α₁`, witnessed by
`lem_dec_interior_counterexample`. Repaired with `c ≥ 0` (and `P ⊆ ℝ_{\ge 0}^3` for `P = Newt(s)`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2501_04191

public section

open scoped Pointwise

/-! ### Part 1: Two-partition Schur Newton polytope helpers -/

section Helpers

private theorem coeff_diagramSchurPoly_nonneg {n : ℕ} (D : YoungDiagram) (u : Fin n →₀ ℕ) :
    0 ≤ (TauCeti.diagramSchurPoly n ℤ D).coeff u := by
  rw [TauCeti.coeff_diagramSchurPoly]
  exact Int.natCast_nonneg _

private theorem isPartitionVec_cast_antitone {n : ℕ} {v : Fin n → ℤ} (hv : IsPartitionVec v) :
    Antitone (LatticePolytope.intCast v) := fun _ _ h ↦
  Int.cast_le.mpr (hv.antitone h)

private theorem mem_convexHull_triple_of_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hrst : r + s + t = 1) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have hsum : r • a + s • b + t • c = ∑ j : Fin 3, ![r, s, t] j • ![a, b, c] j := by
    rw [Fin.sum_univ_three]; simp [add_assoc]
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ by fin_cases j <;> assumption)
    (by simpa [Fin.sum_univ_three, add_assoc] using hrst) fun j _ ↦ subset_convexHull ℝ _ ?_
  fin_cases j <;> simp

private theorem mem_symOrbitPolytope_of_mem {n : ℕ} {S : Finset (Fin n → ℤ)}
    {v : Fin n → ℤ} (hv : v ∈ S) :
    LatticePolytope.intCast v ∈ symOrbitPolytope S := by
  rw [symOrbitPolytope_def]
  refine subset_convexHull ℝ _ ?_
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  exact ⟨v, hv, Equiv.refl (Fin n), rfl⟩

private theorem newtonPolytope_diagramSchurPoly_eq_perm_hull {v : Fin 3 → ℤ}
    (hv : IsPartitionVec v) :
    (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram v)).newtonPolytope =
      convexHull ℝ
        (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast v) ∘ σ) := by
  rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le]
  congr 1; ext x; simp only [Set.mem_range]
  refine exists_congr fun σ ↦ ?_
  have hrow : (fun i : Fin 3 ↦ ((toYoungDiagram v).rowLen (σ i) : ℝ)) =
      (LatticePolytope.intCast v) ∘ σ := by
    ext i; rw [Function.comp_apply, rowLen_toYoungDiagram_cast hv (σ i),
      LatticePolytope.intCast_apply]
  rw [hrow]

/-- Newton polytope of `s_λ + s_μ` in `ℝ³` as the convex hull of the permutation orbits of `λ`
and `μ`. -/
theorem newtonPolytope_add_schur_eq_convexHull {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ) :
    (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope =
      convexHull ℝ
        ((Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
          (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ)) := by
  rw [MvPolynomial.newtonPolytope_add_eq_convexHull_union_of_nonneg
      (coeff_diagramSchurPoly_nonneg _) (coeff_diagramSchurPoly_nonneg _),
    newtonPolytope_diagramSchurPoly_eq_perm_hull hlam,
    newtonPolytope_diagramSchurPoly_eq_perm_hull hμ,
    convexHull_convexHull_union_left, convexHull_convexHull_union_right]

/-- Identification `P = Newt(s_λ + s_μ)` for a nonnegative symmetric lattice polytope `P` with
`MLP P = {lam, μ}`. -/
theorem polytope_eq_newtonPolytope_add_schur {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i) {lam μ : Fin n → ℤ} (hMLP : MLP P = {lam, μ})
    (hne : lam ≠ μ) :
    P = (TauCeti.diagramSchurPoly n ℤ (toYoungDiagram lam) +
      TauCeti.diagramSchurPoly n ℤ (toYoungDiagram μ)).newtonPolytope := by
  have hP' := newtonPolytope_mlpSchurSum_eq hP hsymm hnn
  have hsum_eq : mlpSchurSum P = TauCeti.diagramSchurPoly n ℤ (toYoungDiagram lam) +
      TauCeti.diagramSchurPoly n ℤ (toYoungDiagram μ) := by
    rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP),
      show (finite_MLP_of_isLatticePolytope hP).toFinset = {lam, μ} by ext v; simp [hMLP],
      Finset.sum_pair hne]
  rwa [hsum_eq] at hP'

/-- Coordinate-permutation symmetry of `Newt(s_λ + s_μ)` in `ℝ³`. -/
theorem isSymmetric_newtonPolytope_add_schur {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ) :
    LatticePolytope.IsSymmetric
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope := by
  rw [newtonPolytope_add_schur_eq_convexHull hlam hμ]
  refine LatticePolytope.IsSymmetric.convexHull ?_
  rw [LatticePolytope.isSymmetric_iff]
  rintro τ x (⟨σ, rfl⟩ | ⟨σ, rfl⟩)
  · exact Or.inl ⟨σ * τ, rfl⟩
  · exact Or.inr ⟨σ * τ, rfl⟩

/-- Scaling `t • Newt(s_λ + s_μ) = Newt(s_{tλ} + s_{tμ})` in `ℝ³`. -/
theorem nsmul_newtonPolytope_add_schur_eq {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ) {t : ℕ} :
    (t : ℝ) •
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
          TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope =
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • lam)) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • μ))).newtonPolytope := by
  rw [newtonPolytope_add_schur_eq_convexHull hlam hμ,
    newtonPolytope_add_schur_eq_convexHull (hlam.nsmul t) (hμ.nsmul t),
    ← convexHull_smul, Set.smul_set_union]
  congr 1; ext x
  simp only [Set.mem_union, Set.mem_smul_set, Set.mem_range]
  have hcomp_smul : ∀ (v : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)),
      (t : ℝ) • ((LatticePolytope.intCast v) ∘ σ) =
        (LatticePolytope.intCast ((t : ℤ) • v)) ∘ σ := fun v σ ↦ by
    ext i; simp [LatticePolytope.intCast_apply]
  constructor
  · rintro (⟨_, ⟨σ, rfl⟩, rfl⟩ | ⟨_, ⟨σ, rfl⟩, rfl⟩)
    · exact Or.inl ⟨σ, (hcomp_smul lam σ).symm⟩
    · exact Or.inr ⟨σ, (hcomp_smul μ σ).symm⟩
  · rintro (⟨σ, rfl⟩ | ⟨σ, rfl⟩)
    · exact Or.inl ⟨_, ⟨σ, rfl⟩, hcomp_smul lam σ⟩
    · exact Or.inr ⟨_, ⟨σ, rfl⟩, hcomp_smul μ σ⟩

/-- Criterion identifying `MLP (symOrbitPolytope {lam, μ}) = {lam, μ}` for two-partition
counterexample families in `ℝ³` with `lam 0 - μ 0 = 1`, `lam 1 = lam 2`, and `μ 2 = 0`. -/
theorem MLP_symOrbit_pair_helper {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ)
    (hsum : lam 0 + lam 1 + lam 2 = μ 0 + μ 1 + μ 2)
    (h01 : lam 0 - μ 0 = 1) (hlam12 : lam 1 = lam 2) (hμ2 : μ 2 = 0)
    (hμ0 : μ 0 < lam 0) (h2 : μ 2 < lam 2) :
    MLP (symOrbitPolytope {lam, μ}) = {lam, μ} := by
  let P : Set (Fin 3 → ℝ) := symOrbitPolytope {lam, μ}
  have hsum' : ∑ i, lam i = ∑ i, μ i := by simpa [Fin.sum_univ_three] using hsum
  have hP_eq : P = convexHull ℝ
      ((Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
        (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ)) := by
    dsimp only [P]; rw [symOrbitPolytope_def]
    congr 1; ext x
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_range,
      Set.mem_union, exists_prop]
    constructor
    · rintro ⟨v, rfl | rfl, σ, rfl⟩
      · exact Or.inl ⟨σ, rfl⟩
      · exact Or.inr ⟨σ, rfl⟩
    · rintro (⟨σ, rfl⟩ | ⟨σ, rfl⟩)
      · exact ⟨lam, Or.inl rfl, σ, rfl⟩
      · exact ⟨μ, Or.inr rfl, σ, rfl⟩
  have hmem_LP_cases : ∀ {v : Fin 3 → ℤ}, v ∈ LP P →
      DominatesVec v lam ∨ DominatesVec v μ := by
    intro v hv
    rw [mem_LP_iff, hP_eq] at hv
    obtain ⟨hv_sumR, hv0_leR, _, hv_facR⟩ :=
      perm_union_bounds hlam hμ hsum' hμ0 h2 hv.1
    simp only [LatticePolytope.intCast_apply] at hv_sumR hv0_leR hv_facR
    have hv_sum : v 0 + v 1 + v 2 = lam 0 + lam 1 + lam 2 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hv_sumR
      exact Int.cast_injective (by push_cast; exact hv_sumR)
    have hv0_le : v 0 ≤ lam 0 := by exact_mod_cast hv0_leR
    have hv_facet : (lam 2 - μ 2) * v 0 - (lam 0 - μ 0) * v 2 ≤
        μ 0 * lam 2 - μ 2 * lam 0 := by exact_mod_cast hv_facR
    have hv12 : v 2 ≤ v 1 := hv.2.antitone (by decide : (1 : Fin 3) ≤ 2)
    have hv2_nn : 0 ≤ v 2 := hv.2.nonneg 2
    rw [dominatesVec_fin3_iff, dominatesVec_fin3_iff]
    by_cases hv0_eq : v 0 = lam 0
    · left; rw [hv0_eq, h01, hμ2] at hv_facet
      have hle2 : lam 2 ≤ v 2 := by nlinarith
      exact ⟨hv_sum, hv0_eq.le, by omega⟩
    · right; exact ⟨hv_sum.trans hsum, by omega, by omega⟩
  have hlamLP : lam ∈ LP P := mem_LP_iff.mpr
    ⟨hP_eq ▸ subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩), hlam⟩
  have hμLP : μ ∈ LP P := mem_LP_iff.mpr
    ⟨hP_eq ▸ subset_convexHull ℝ _ (Or.inr ⟨1, rfl⟩), hμ⟩
  have h12 : ¬ DominatesVec lam μ := fun h ↦ by
    have := (dominatesVec_fin3_iff.mp h).2.1; omega
  have h21 : ¬ DominatesVec μ lam := fun h ↦ by
    have hdom := (dominatesVec_fin3_iff.mp h).2.2
    have h_sum := (dominatesVec_fin3_iff.mp h).1
    omega
  ext v
  simp only [mem_MLP_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hvLP, hvmax⟩
    rcases hmem_LP_cases hvLP with h | h
    · exact Or.inl (hvmax _ hlamLP h).symm
    · exact Or.inr (hvmax _ hμLP h).symm
  · rintro (rfl | rfl)
    · refine ⟨hlamLP, fun w hwLP hvw ↦ ?_⟩
      rcases hmem_LP_cases hwLP with h | h
      · exact (hvw.antisymm h).symm
      · exact absurd (hvw.trans h) h12
    · refine ⟨hμLP, fun w hwLP hvw ↦ ?_⟩
      rcases hmem_LP_cases hwLP with h | h
      · exact absurd (hvw.trans h) h21
      · exact (hvw.antisymm h).symm

end Helpers

/-! ### Part 2: Lemma 4.2 (`lem:dec`) and Boundary Counterexample -/

section Lemma42

private theorem extremePoints_newt_add_subset_left {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ) (h12 : ¬ DominatesVec lam μ) :
    (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)).newtonPolytope.extremePoints ℝ ⊆
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope.extremePoints ℝ := by
  let s_lam := TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)
  let s_μ := TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)
  let Q := (s_lam + s_μ).newtonPolytope
  have hQ_eq : Q = convexHull ℝ
      ((Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
        (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ)) :=
    newtonPolytope_add_schur_eq_convexHull hlam hμ
  have hQ_ext_sub : Q.extremePoints ℝ ⊆
      (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ) ∪
        (Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ) := by
    rw [hQ_eq]; exact extremePoints_convexHull_subset
  have hsymm_ext : LatticePolytope.IsSymmetric (Q.extremePoints ℝ) :=
    (isSymmetric_newtonPolytope_add_schur hlam hμ).extremePoints
  intro x hx
  rw [newtonPolytope_diagramSchurPoly_eq_perm_hull hlam] at hx
  rcases extremePoints_convexHull_subset hx with ⟨σ, rfl⟩
  dsimp only
  by_contra hnot
  have hnone : ∀ τ : Equiv.Perm (Fin 3),
      (LatticePolytope.intCast lam) ∘ τ ∉ Q.extremePoints ℝ := fun τ hτ ↦ by
    have heq : (LatticePolytope.intCast lam) ∘ σ =
        ((LatticePolytope.intCast lam) ∘ τ) ∘ (τ⁻¹ * σ) := by
      ext i; simp
    apply hnot; change (LatticePolytope.intCast lam) ∘ σ ∈ Q.extremePoints ℝ
    rw [heq]; exact hsymm_ext.comp_perm (τ⁻¹ * σ) hτ
  have hsub_Nμ : Q.extremePoints ℝ ⊆ s_μ.newtonPolytope := by
    intro y hy
    rcases hQ_ext_sub hy with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · exact absurd hy (hnone τ)
    · rw [newtonPolytope_diagramSchurPoly_eq_perm_hull hμ]
      exact subset_convexHull ℝ _ ⟨τ, rfl⟩
  have hQ_sub_Nμ : Q ⊆ s_μ.newtonPolytope := by
    have hcl : closure (convexHull ℝ (Q.extremePoints ℝ)) ⊆ s_μ.newtonPolytope :=
      closure_minimal (convexHull_min hsub_Nμ (MvPolynomial.convex_newtonPolytope _))
        (MvPolynomial.isClosed_newtonPolytope _)
    rwa [closure_convexHull_extremePoints (MvPolynomial.isCompact_newtonPolytope _)
      (MvPolynomial.convex_newtonPolytope _)] at hcl
  exact h12 ((dominatesVec_iff_mem_newtonPolytope_schur hlam hμ).mpr
    (hQ_sub_Nμ (hQ_eq ▸ subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩))))

/-- Extreme-point decomposition of `Newt(s_λ + s_μ)` for incomparable partitions `λ, μ`
(`main.tex:612`): `Ext(Newt(s_λ + s_μ)) = Ext(Newt(s_λ)) ∪ Ext(Newt(s_μ))`. -/
theorem extremePoints_newt_add_two_partitions {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ)
    (h12 : ¬ DominatesVec lam μ) (h21 : ¬ DominatesVec μ lam) :
    (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope.extremePoints ℝ =
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)).newtonPolytope.extremePoints ℝ ∪
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope.extremePoints ℝ := by
  let Slam : Set (Fin 3 → ℝ) :=
    Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast lam) ∘ σ
  let Sμ : Set (Fin 3 → ℝ) :=
    Set.range fun σ : Equiv.Perm (Fin 3) ↦ (LatticePolytope.intCast μ) ∘ σ
  let s_lam := TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)
  let s_μ := TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)
  let Q := (s_lam + s_μ).newtonPolytope
  have hQ_eq : Q = convexHull ℝ (Slam ∪ Sμ) := newtonPolytope_add_schur_eq_convexHull hlam hμ
  have hNlam_eq : s_lam.newtonPolytope = convexHull ℝ Slam :=
    newtonPolytope_diagramSchurPoly_eq_perm_hull hlam
  have hNμ_eq : s_μ.newtonPolytope = convexHull ℝ Sμ :=
    newtonPolytope_diagramSchurPoly_eq_perm_hull hμ
  have hNlam_sub : s_lam.newtonPolytope ⊆ Q := by
    rw [hNlam_eq, hQ_eq]; exact convexHull_mono Set.subset_union_left
  have hNμ_sub : s_μ.newtonPolytope ⊆ Q := by
    rw [hNμ_eq, hQ_eq]; exact convexHull_mono Set.subset_union_right
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    change x ∈ Q.extremePoints ℝ at hx
    have hx_range : x ∈ Slam ∪ Sμ := by
      rw [hQ_eq] at hx
      exact extremePoints_convexHull_subset hx
    rw [mem_extremePoints_iff_left] at hx
    rcases hx_range with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · left; rw [mem_extremePoints_iff_left]
      exact ⟨hNlam_eq ▸ subset_convexHull ℝ _ ⟨σ, rfl⟩,
        fun x₁ hx₁ x₂ hx₂ hseg ↦ hx.2 x₁ (hNlam_sub hx₁) x₂ (hNlam_sub hx₂) hseg⟩
    · right; rw [mem_extremePoints_iff_left]
      exact ⟨hNμ_eq ▸ subset_convexHull ℝ _ ⟨σ, rfl⟩,
        fun x₁ hx₁ x₂ hx₂ hseg ↦ hx.2 x₁ (hNμ_sub hx₁) x₂ (hNμ_sub hx₂) hseg⟩
  · refine Set.union_subset (extremePoints_newt_add_subset_left hlam hμ h12) ?_
    rw [add_comm s_lam s_μ]
    exact extremePoints_newt_add_subset_left hμ hlam h21

private theorem antitone_mem_newt_schur_iff {v : Fin 3 → ℤ} (hv : IsPartitionVec v)
    {x : Fin 3 → ℝ} (hx : Antitone x) :
    x ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram v)).newtonPolytope ↔
      ∑ i, x i = ∑ i, (v i : ℝ) ∧ x 0 ≤ (v 0 : ℝ) ∧ x 0 + x 1 ≤ (v 0 : ℝ) + (v 1 : ℝ) := by
  rw [MvPolynomial.mem_newtonPolytope_diagramSchurPoly_iff colLen_zero_toYoungDiagram_le]
  have hrow : (fun i : Fin 3 ↦ ((toYoungDiagram v).rowLen i : ℝ)) = LatticePolytope.intCast v :=
    funext fun i ↦ rowLen_toYoungDiagram_cast hv i
  rw [hrow, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hx,
    TauCeti.decSort_eq_self_of_antitone (isPartitionVec_cast_antitone hv)]
  simp only [LatticePolytope.intCast_apply]
  have hs0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
  have hs1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hs2 : (Finset.Iic (2 : Fin 3)) = Finset.univ := by decide
  constructor
  · rintro ⟨hk, hsum⟩
    exact ⟨hsum, by simpa [hs0] using hk 0,
      by simpa [hs1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hk 1⟩
  · rintro ⟨hsum, h0, h01⟩
    refine ⟨fun k ↦ ?_, hsum⟩
    fin_cases k
    · simpa [hs0] using h0
    · simpa [hs1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using h01
    · simpa [hs2] using hsum.le

/-- **Repaired Lemma 4.2** (`lem:dec`, `main.tex:606-644`, with boundary `c ≥ 0` instead of
strict interior `c > 0`): every weakly decreasing vector `x ∈ Newt(s_λ + s_μ) \ (N_λ ∪ N_μ)`
satisfies the three facet inequalities and lies in `conv(λ, μ, ι)` with `a, b > 0` and
`c ≥ 0`. -/
theorem mem_dec_region_of_mem_poly_diff_newt {lam μ : Fin 3 → ℤ}
    (hlam : IsPartitionVec lam) (hμ : IsPartitionVec μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h21 : ¬ DominatesVec μ lam) (h0 : μ 0 < lam 0)
    {x : Fin 3 → ℝ}
    (hxQ : x ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
      TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope)
    (hxNlam : x ∉ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)).newtonPolytope)
    (hxNμ : x ∉ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope)
    (hx_anti : Antitone x) :
    ((μ 0 : ℝ) < x 0 ∧ x 2 < (lam 2 : ℝ)) ∧
      ((lam 2 - μ 2 : ℤ) : ℝ) * x 0 - ((lam 0 - μ 0 : ℤ) : ℝ) * x 2 ≤
        ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) ∧
      x ∈ convexHull ℝ ({LatticePolytope.intCast lam, LatticePolytope.intCast μ,
        LatticePolytope.intCast (iotaVec lam μ)} : Set (Fin 3 → ℝ)) ∧
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • LatticePolytope.intCast lam + b • LatticePolytope.intCast μ +
          c • LatticePolytope.intCast (iotaVec lam μ) := by
  have h2 : μ 2 < lam 2 := (lt_two_of_incomp_lt_zero hsum h21 h0).1
  rw [newtonPolytope_add_schur_eq_convexHull hlam hμ] at hxQ
  obtain ⟨hx_sum, hx_le0, hx_ge2, hx_ineq⟩ := perm_union_bounds hlam hμ hsum h0 h2 hxQ
  have hsumR : (∑ i : Fin 3, (lam i : ℝ)) = ∑ i : Fin 3, (μ i : ℝ) := by exact_mod_cast hsum
  have hx0_gt : (μ 0 : ℝ) < x 0 := by
    by_contra hle
    apply hxNμ
    rw [antitone_mem_newt_schur_iff hμ hx_anti]
    rw [Fin.sum_univ_three] at hx_sum
    have hx_sum' : ∑ i : Fin 3, x i = ∑ i : Fin 3, (μ i : ℝ) := by
      rw [Fin.sum_univ_three, hx_sum, hsumR]
    refine ⟨hx_sum', le_of_not_gt hle, ?_⟩
    rw [hsumR, Fin.sum_univ_three] at hx_sum; linarith
  have hx2_lt : x 2 < (lam 2 : ℝ) := by
    by_contra hle
    apply hxNlam
    rw [antitone_mem_newt_schur_iff hlam hx_anti]
    refine ⟨hx_sum, hx_le0, ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hx_sum
    have hle' : (lam 2 : ℝ) ≤ x 2 := le_of_not_gt hle; linarith
  have hd0_pos : (0 : ℝ) < (lam 0 : ℝ) - (μ 0 : ℝ) := by
    exact_mod_cast (by omega : 0 < lam 0 - μ 0)
  have hd2_pos : (0 : ℝ) < (lam 2 : ℝ) - (μ 2 : ℝ) := by
    exact_mod_cast (by omega : 0 < lam 2 - μ 2)
  let a : ℝ := (x 0 - (μ 0 : ℝ)) / ((lam 0 : ℝ) - (μ 0 : ℝ))
  let b : ℝ := ((lam 2 : ℝ) - x 2) / ((lam 2 : ℝ) - (μ 2 : ℝ))
  let c : ℝ := 1 - a - b
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hx0_gt) hd0_pos
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hx2_lt) hd2_pos
  have habc_sum : a + b + c = 1 := by dsimp only [c]; ring
  have hc_nn : 0 ≤ c := by
    have hmul_le : (a + b) * (((lam 0 : ℝ) - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ))) ≤
        1 * (((lam 0 : ℝ) - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ))) := by
      have heq : (a + b) * (((lam 0 : ℝ) - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ))) =
          (x 0 - (μ 0 : ℝ)) * ((lam 2 : ℝ) - (μ 2 : ℝ)) +
            ((lam 2 : ℝ) - x 2) * ((lam 0 : ℝ) - (μ 0 : ℝ)) := by
        dsimp only [a, b]; field_simp [hd0_pos.ne', hd2_pos.ne']
      rw [heq, one_mul]; push_cast at hx_ineq; linarith
    have hle1 : a + b ≤ 1 := le_of_mul_le_mul_right hmul_le (mul_pos hd0_pos hd2_pos)
    dsimp only [c]; linarith
  have hx_comb :
      x = a • LatticePolytope.intCast lam + b • LatticePolytope.intCast μ +
        c • LatticePolytope.intCast (iotaVec lam μ) := by
    have hi0 : (iotaVec lam μ 0 : ℝ) = (μ 0 : ℝ) := by rw [iotaVec_apply]; rfl
    have hi2 : (iotaVec lam μ 2 : ℝ) = (lam 2 : ℝ) := by rw [iotaVec_apply]; rfl
    have hi1 : (iotaVec lam μ 1 : ℝ) = (lam 0 : ℝ) + (lam 1 : ℝ) - (μ 0 : ℝ) := by
      rw [iotaVec_one_eq]; push_cast; ring
    have h0_eq : x 0 = a * (lam 0 : ℝ) + b * (μ 0 : ℝ) + c * (μ 0 : ℝ) := by
      dsimp only [a, b, c]; field_simp [hd0_pos.ne', hd2_pos.ne']; ring
    have h2_eq : x 2 = a * (lam 2 : ℝ) + b * (μ 2 : ℝ) + c * (lam 2 : ℝ) := by
      dsimp only [a, b, c]; field_simp [hd0_pos.ne', hd2_pos.ne']; ring
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LatticePolytope.intCast_apply]
    fin_cases i
    · simpa [hi0] using h0_eq
    · change x 1 = a * (lam 1 : ℝ) + b * (μ 1 : ℝ) + c * (iotaVec lam μ 1 : ℝ)
      have hμ_sum : (μ 0 : ℝ) + (μ 1 : ℝ) + (μ 2 : ℝ) =
          (lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ) := by
        simpa [Fin.sum_univ_three] using hsumR.symm
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hx_sum
      rw [hi1]
      linear_combination hx_sum - h0_eq - h2_eq -
        ((lam 0 : ℝ) + (lam 1 : ℝ) + (lam 2 : ℝ)) * habc_sum - b * hμ_sum
    · simpa [hi2] using h2_eq
  exact ⟨⟨hx0_gt, hx2_lt⟩, hx_ineq,
    hx_comb ▸ mem_convexHull_triple_of_combo ha_pos.le hb_pos.le hc_nn habc_sum,
    ⟨a, b, c, ha_pos, hb_pos, hc_nn, habc_sum, hx_comb⟩⟩

/-- Specialization of **Lemma 4.2** to a nonnegative symmetric lattice polytope `P` with
`MLP P = {λ, μ}` (`main.tex:606-644`). -/
theorem lem_dec_for_polytope {P : Set (Fin 3 → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i) {lam μ : Fin 3 → ℤ}
    (hMLP : MLP P = {lam, μ}) (hne : lam ≠ μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0)
    {x : Fin 3 → ℝ} (hxP : x ∈ P)
    (hxNlam : x ∉ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam)).newtonPolytope)
    (hxNμ : x ∉ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ)).newtonPolytope)
    (hx_anti : Antitone x) :
    ((μ 0 : ℝ) < x 0 ∧ x 2 < (lam 2 : ℝ)) ∧
      ((lam 2 - μ 2 : ℤ) : ℝ) * x 0 - ((lam 0 - μ 0 : ℤ) : ℝ) * x 2 ≤
        ((μ 0 * lam 2 - μ 2 * lam 0 : ℤ) : ℝ) ∧
      x ∈ convexHull ℝ ({LatticePolytope.intCast lam, LatticePolytope.intCast μ,
        LatticePolytope.intCast (iotaVec lam μ)} : Set (Fin 3 → ℝ)) ∧
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • LatticePolytope.intCast lam + b • LatticePolytope.intCast μ +
          c • LatticePolytope.intCast (iotaVec lam μ) := by
  have hlamMLP : lam ∈ MLP P := by rw [hMLP]; simp
  have hμMLP : μ ∈ MLP P := by rw [hMLP]; simp
  have hlamPart : IsPartitionVec lam := (mem_LP_iff.mp (MLP_subset_LP P hlamMLP)).2
  have hμPart : IsPartitionVec μ := (mem_LP_iff.mp (MLP_subset_LP P hμMLP)).2
  have hxQ := (polytope_eq_newtonPolytope_add_schur hP hsymm hnn hMLP hne) ▸ hxP
  exact mem_dec_region_of_mem_poly_diff_newt hlamPart hμPart hsum
    (not_dominatesVec_of_mem_MLP hμMLP hlamMLP hne.symm) h0 hxQ hxNlam hxNμ hx_anti

/-- Dilated lattice-point specialization of **Lemma 4.2** for `z : Fin 3 → ℤ` with
`intCast z ∈ (t : ℝ) • P \ (N_{tλ} ∪ N_{tμ})`, as used in Theorem 4.3 (`main.tex:670`). -/
theorem lem_dec_for_dilated_polytope {P : Set (Fin 3 → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i) {lam μ : Fin 3 → ℤ}
    (hMLP : MLP P = {lam, μ}) (hne : lam ≠ μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0)
    {t : ℕ} (ht : 0 < t) {z : Fin 3 → ℤ}
    (hzP : LatticePolytope.intCast z ∈ (t : ℝ) • P)
    (hzNlam : LatticePolytope.intCast z ∉
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • lam))).newtonPolytope)
    (hzNμ : LatticePolytope.intCast z ∉
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • μ))).newtonPolytope)
    (hz_anti : Antitone z) :
    (((t : ℤ) • μ) 0 : ℝ) < (z 0 : ℝ) ∧ (z 2 : ℝ) < (((t : ℤ) • lam) 2 : ℝ) ∧
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        LatticePolytope.intCast z =
          a • LatticePolytope.intCast ((t : ℤ) • lam) +
            b • LatticePolytope.intCast ((t : ℤ) • μ) +
            c • LatticePolytope.intCast ((t : ℤ) • iotaVec lam μ) := by
  have hlamMLP : lam ∈ MLP P := by rw [hMLP]; simp
  have hμMLP : μ ∈ MLP P := by rw [hMLP]; simp
  have hlamPart : IsPartitionVec lam := (mem_LP_iff.mp (MLP_subset_LP P hlamMLP)).2
  have hμPart : IsPartitionVec μ := (mem_LP_iff.mp (MLP_subset_LP P hμMLP)).2
  have hP_eq := polytope_eq_newtonPolytope_add_schur hP hsymm hnn hMLP hne
  have hzQ : LatticePolytope.intCast z ∈
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • lam)) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((t : ℤ) • μ))).newtonPolytope := by
    rwa [hP_eq, nsmul_newtonPolytope_add_schur_eq hlamPart hμPart] at hzP
  have hsum_t : ∑ i, ((t : ℤ) • lam) i = ∑ i, ((t : ℤ) • μ) i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [hsum]
  have h0_t : ((t : ℤ) • μ) 0 < ((t : ℤ) • lam) 0 :=
    mul_lt_mul_of_pos_left h0 (Int.natCast_pos.mpr ht)
  have h21_t : ¬ DominatesVec ((t : ℤ) • μ) ((t : ℤ) • lam) :=
    mt (dominatesVec_nsmul_pos_iff ht).mp (not_dominatesVec_of_mem_MLP hμMLP hlamMLP hne.symm)
  have hres := mem_dec_region_of_mem_poly_diff_newt (hlamPart.nsmul t) (hμPart.nsmul t)
    hsum_t h21_t h0_t hzQ hzNlam hzNμ (fun _ _ hij ↦ Int.cast_le.mpr (hz_anti hij))
  rcases hres with ⟨⟨hgt, hlt⟩, _, _, a, b, c, ha, hb, hc, habc, hcomb⟩
  rw [iotaVec_nsmul] at hcomb
  exact ⟨by simpa [LatticePolytope.intCast_apply] using hgt,
    by simpa [LatticePolytope.intCast_apply] using hlt,
    ⟨a, b, c, ha, hb, hc, habc, hcomb⟩⟩

/-- **Boundary-point counterexample** (`lem:dec`, `main.tex:607, 670, 686`): for `λ = (4, 1, 1)`,
`μ = (3, 3, 0)`, and `P = symOrbitPolytope {λ, μ}`, the point `p = (7, 4, 1)` lies in
`2 P \ (N_{2λ} ∪ N_{2μ})` and is weakly decreasing, yet lies on the boundary segment
`[2λ, 2μ]` so every affine combination `a(2λ) + b(2μ) + c(2ι)` with `a + b + c = 1` forces
`c = 0` (refuting strict `a, b, c > 0` and strict `x < α₁`). -/
theorem lem_dec_interior_counterexample :
    let lam : Fin 3 → ℤ := ![4, 1, 1]
    let μ : Fin 3 → ℤ := ![3, 3, 0]
    let P : Set (Fin 3 → ℝ) := symOrbitPolytope {lam, μ}
    let p : Fin 3 → ℤ := ![7, 4, 1]
    IsTwoPartitionMaximal P ∧ MLP P = {lam, μ} ∧ ∑ i, lam i = ∑ i, μ i ∧
      (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧
      LatticePolytope.intCast p ∈ (2 : ℝ) • P ∧ Antitone p ∧
      LatticePolytope.intCast p ∉
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((2 : ℤ) • lam))).newtonPolytope ∧
      LatticePolytope.intCast p ∉
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((2 : ℤ) • μ))).newtonPolytope ∧
      (∀ a b c : ℝ, a + b + c = 1 →
        LatticePolytope.intCast p =
          a • LatticePolytope.intCast ((2 : ℤ) • lam) +
            b • LatticePolytope.intCast ((2 : ℤ) • μ) +
            c • LatticePolytope.intCast ((2 : ℤ) • iotaVec lam μ) → c = 0) ∧
      ¬ ((p 0 : ℝ) <
        ((2 - (2 * lam 2 - p 2) : ℤ) : ℝ) * (lam 0 : ℝ) +
          ((2 * lam 2 - p 2 : ℤ) : ℝ) * (μ 0 : ℝ)) := by
  dsimp only
  let lam : Fin 3 → ℤ := ![4, 1, 1]
  let μ : Fin 3 → ℤ := ![3, 3, 0]
  let P : Set (Fin 3 → ℝ) := symOrbitPolytope {lam, μ}
  let p : Fin 3 → ℤ := ![7, 4, 1]
  have hlamP : IsPartitionVec lam := isPartitionVec_fin3 (by decide) le_rfl (by decide)
  have hμP : IsPartitionVec μ := isPartitionVec_fin3 le_rfl (by decide) le_rfl
  have hpP : IsPartitionVec p := isPartitionVec_fin3 (by decide) (by decide) (by decide)
  have hMLP : MLP P = {lam, μ} :=
    MLP_symOrbit_pair_helper hlamP hμP (by decide) rfl rfl rfl (by decide) (by decide)
  have htwo : IsTwoPartitionMaximal P :=
    isTwoPartitionMaximal_iff.mpr ⟨isLatticePolytope_symOrbitPolytope _,
      isSymmetric_symOrbitPolytope _, lam, μ, by decide, hMLP⟩
  have hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i := fun x hx i ↦
    nonneg_of_mem_symOrbitPolytope (fun v hv j ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> fin_cases j <;> norm_num [lam, μ]) hx i
  have hp_mem : LatticePolytope.intCast p ∈ (2 : ℝ) • P := by
    have hlam_mem : LatticePolytope.intCast lam ∈ P := mem_symOrbitPolytope_of_mem (by simp)
    have hμ_mem : LatticePolytope.intCast μ ∈ P := mem_symOrbitPolytope_of_mem (by simp)
    have hmid : (1 / 2 : ℝ) • LatticePolytope.intCast lam +
        (1 / 2 : ℝ) • LatticePolytope.intCast μ ∈ P :=
      (isLatticePolytope_symOrbitPolytope _).convex hlam_mem hμ_mem
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨_, hmid, ?_⟩
    ext i; fin_cases i <;> norm_num [lam, μ, p, LatticePolytope.intCast_apply]
  have hlam2 : IsPartitionVec ((2 : ℤ) • lam) := by simpa using hlamP.nsmul 2
  have hμ2 : IsPartitionVec ((2 : ℤ) • μ) := by simpa using hμP.nsmul 2
  have hp_not_lam : LatticePolytope.intCast p ∉
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((2 : ℤ) • lam))).newtonPolytope := by
    rw [← dominatesVec_iff_mem_newtonPolytope_schur hpP hlam2, dominatesVec_fin3_iff]
    norm_num [lam, p]
  have hp_not_μ : LatticePolytope.intCast p ∉
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ((2 : ℤ) • μ))).newtonPolytope := by
    rw [← dominatesVec_iff_mem_newtonPolytope_schur hpP hμ2, dominatesVec_fin3_iff]
    norm_num [μ, p]
  refine ⟨htwo, hMLP, by decide, hnn, hp_mem, hpP.antitone, hp_not_lam, hp_not_μ, ?_, ?_⟩
  · intro a b c habc hcomb
    have h0 := congrFun hcomb 0
    have h2 := congrFun hcomb 2
    norm_num [lam, μ, p, iotaVec_apply, LatticePolytope.intCast_apply] at h0 h2
    linarith
  · norm_num [lam, μ, p]

end Lemma42

end

end Papers.arxiv_2501_04191
