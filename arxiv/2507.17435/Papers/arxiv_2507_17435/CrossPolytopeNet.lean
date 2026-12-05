module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.EdgewiseSubdivision.Basic
public import Papers.arxiv_2507_17435.CrossPolytopeFacets
public import Papers.arxiv_2507_17435.SphereEpsilonNet

import PaperLib.Geometry.Convex.EdgewiseSubdivision.Volume
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Regular-Simplex Edgewise Subdivision Diameters and Explicit Cross-Polytope Sphere Nets

Diameter bounds and sharp counterexamples for Edelsbrunner–Grayson edgewise subdivisions of
regular simplices (Proposition 13), explicit cross-polytope sphere `ε`-nets
(Appendix C.3 Example, Eqs. (C5)–(C7)), polynomial scaling comparison with Proposition 10, and an
explicit finite `k`-separable pure-state `ε`-net construction (`arXiv:2507.17435v3`), proved under
standard Lean axioms.

## Main declarations

- **Regular-simplex edgewise subdivision diameters**: `IsRegularSimplex`,
  `diam_edgewiseSubsimplex_closedSimplex_zero`, `diam_edgewiseSubsimplex_closedSimplex_le`,
  `diam_edgewiseSubsimplex_closedSimplex_eq_div`,
  `diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two`, and `exists_errata_propRegular_diam_gt`.
- **Cross-polytope vertices, facets, and explicit sphere `ε`-nets**: `crossVertices`,
  `homotheticDist_crossVertices`, `isInnerApprox_crossVertices`, `crossFacetSimplex`,
  `isRegularSimplex_crossFacetSimplex`, `crossPolytopeNet`, `ncard_crossPolytopeNet_le`,
  `ncard_crossPolytopeNet_lt`, `repaired_homotheticDist_crossPolytopeNet_ge`,
  `isSphereNet_crossPolytopeNet_repaired`,
  `homotheticDist_crossPolytopeNet_ge_of_le_five_or_le_two`,
  `isSphereNet_crossPolytopeNet_of_le_five_or_le_two`,
  `homotheticDist_crossPolytopeNet_le_sqrt_div`, and
  `exists_errata_crossPolytopeNet_homotheticDist_lt`.
- **Cardinality scaling and explicit separable pure-state `ε`-net**:
  `exists_crossPolytopeNet_isSphereNet_ncard_le`, `tendsto_crossPolytopeNet_card_div_implicit`,
  `tendsto_crossPolytopeNet_leading_const_of_le_five`, `explicitBlockSphereNet`,
  `explicitSeparablePureNet`, and `isSeparablePureNet_explicitSeparablePureNet`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`, Appendix C.3):
- Lines 1311–1322: `IsRegularSimplex`,
  `diam_edgewiseSubsimplex_closedSimplex_le`, `diam_edgewiseSubsimplex_closedSimplex_eq_div`,
  `diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two`, and `exists_errata_propRegular_diam_gt`.
- Lines 1324–1343 (Example, Eqs. (C5)–(C7)): `crossVertices`, `homotheticDist_crossVertices`,
  `isInnerApprox_crossVertices`, `crossFacetSimplex`, `crossPolytopeNet`,
  `ncard_crossPolytopeNet_le`, `ncard_crossPolytopeNet_lt`,
  `repaired_homotheticDist_crossPolytopeNet_ge`, `isSphereNet_crossPolytopeNet_repaired`,
  `homotheticDist_crossPolytopeNet_ge_of_le_five_or_le_two`,
  `isSphereNet_crossPolytopeNet_of_le_five_or_le_two`,
  `exists_errata_crossPolytopeNet_homotheticDist_lt`,
  `exists_crossPolytopeNet_isSphereNet_ncard_le`, `tendsto_crossPolytopeNet_card_div_implicit`,
  `tendsto_crossPolytopeNet_leading_const_of_le_five`, `explicitBlockSphereNet`,
  `explicitSeparablePureNet`, and `isSeparablePureNet_explicitSeparablePureNet`.

## Formalization notes

- Prop. 13 (`\label{prop:regular}`, lines 1311–1315) claims subsimplex diameters of a regular
  `(d - 1)`-simplex of edge length `s` are `≤ s √2 / n` for all `d, n`. This holds for
  `d ≤ 5 ∨ n ≤ 2` (`diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two`), with `= s / n` for
  `2 ≤ d ≤ 3 ∨ n = 1` (`diam_edgewiseSubsimplex_closedSimplex_eq_div`); the sharp general bound is
  `(s / n) √(min n ⌊d / 2⌋)` (`diam_edgewiseSubsimplex_closedSimplex_le`) and fails at
  `d = 6, n = 3` (`exists_errata_propRegular_diam_gt`).
- App. C.3 Example (line 1329) writes `\binom{n + d}{d}` for one `(d - 1)`-simplex facet vertex
  count; the exact count is `\binom{n + d - 1}{d - 1}` (`ncard_crossFacetSimplex_vertices`),
  strictly smaller than `\binom{n + d}{d}` (`ncard_crossPolytopeNet_lt`).
- Eq. (C5) (line 1332) inherits Prop. 13's `2(d - 1)` factor; every point of `X_n` has at most `n`
  nonzero coordinates, giving `homotheticDist ≤ √(n / d)`
  (`homotheticDist_crossPolytopeNet_le_sqrt_div`) and failing at `d = 8, n = 3`
  (`exists_errata_crossPolytopeNet_homotheticDist_lt`). Replacing `2(d - 1)` by
  `(d - 1) min n ⌊d / 2⌋` restores Eqs. (C5)–(C6) for all `d ≥ 2, n ≥ 1` while preserving
  `O(ε ^ (-(d - 1)))` scaling (`tendsto_crossPolytopeNet_card_div_implicit`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open Filter Metric Set
open scoped InnerProductSpace Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

/-! ### 1. Regular-simplex edgewise subdivision diameters (Proposition 13) -/

section RegularSimplex

/-- An `m`-simplex `σ` is regular with edge length `s` when `0 ≤ s` and every pair of distinct
vertices has distance `s`. -/
def IsRegularSimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (σ : Affine.Simplex ℝ E m) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ ⦃i j : Fin (m + 1)⦄, i ≠ j → ‖σ.points i - σ.points j‖ = s

/-- Definitional equation for `IsRegularSimplex`. -/
theorem isRegularSimplex_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (σ : Affine.Simplex ℝ E m) (s : ℝ) : IsRegularSimplex σ s =
      (0 ≤ s ∧ ∀ ⦃i j : Fin (m + 1)⦄, i ≠ j → ‖σ.points i - σ.points j‖ = s) := by rfl

/-- Characterization of `IsRegularSimplex`. -/
@[simp] theorem isRegularSimplex_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ} : IsRegularSimplex σ s ↔
      0 ≤ s ∧ ∀ ⦃i j : Fin (m + 1)⦄, i ≠ j → ‖σ.points i - σ.points j‖ = s := by rfl

/-- Nonnegativity of the edge length of a regular simplex. -/
theorem IsRegularSimplex.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {σ : Affine.Simplex ℝ E m} {s : ℝ} (hσ : IsRegularSimplex σ s) : 0 ≤ s := hσ.1

/-- Distance between distinct vertices of a regular simplex equals `s`. -/
theorem IsRegularSimplex.norm_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ} (hσ : IsRegularSimplex σ s)
    {i j : Fin (m + 1)} (hij : i ≠ j) : ‖σ.points i - σ.points j‖ = s := hσ.2 hij

private lemma norm_sum_smul_sq_of_isRegularSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ}
    (hσ : IsRegularSimplex σ s) {c : Fin (m + 1) → ℝ} (hc : ∑ i, c i = 0) :
    ‖∑ i, c i • σ.points i‖ ^ 2 = (s ^ 2 / 2) * ∑ i, c i ^ 2 := by
  have hinner (i j : Fin (m + 1)) :
      ⟪σ.points i, σ.points j⟫_ℝ =
        (‖σ.points i‖ ^ 2 + ‖σ.points j‖ ^ 2 - s ^ 2) / 2 +
          (if i = j then s ^ 2 / 2 else 0) := by
    by_cases hij : i = j
    · subst hij; simp only [real_inner_self_eq_norm_sq, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, add_zero]
      have hsub := norm_sub_sq_real (σ.points i) (σ.points j)
      rw [hσ.norm_sub_eq hij] at hsub
      linarith
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hinner, mul_add]
  simp_rw [Finset.sum_add_distrib]
  have hzero :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        c i * (c j * ((‖σ.points i‖ ^ 2 + ‖σ.points j‖ ^ 2 - s ^ 2) / 2))) = 0 := by
    have hsplit (i j : Fin (m + 1)) :
        c i * (c j * ((‖σ.points i‖ ^ 2 + ‖σ.points j‖ ^ 2 - s ^ 2) / 2)) =
          (c i * (‖σ.points i‖ ^ 2 / 2)) * c j + c i * (c j * (‖σ.points j‖ ^ 2 / 2)) -
            (s ^ 2 / 2) * (c i * c j) := by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [← Finset.mul_sum, ← Finset.sum_mul, hc]
  rw [hzero, zero_add]
  have hdiag (i : Fin (m + 1)) :
      ∑ j : Fin (m + 1), c i * (c j * (if i = j then s ^ 2 / 2 else 0)) =
        (s ^ 2 / 2) * c i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  simp_rw [hdiag, ← Finset.mul_sum]

private lemma edgewiseSubsimplex_point_sub_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n : ℕ} (σ : Affine.Simplex ℝ E m) (hn : 1 ≤ n)
    (χ : Fin m → Fin n) {a b : Fin (m + 1)} (hab : a ≤ b) :
    (σ.edgewiseSubsimplex hn χ).points b - (σ.edgewiseSubsimplex hn χ).points a =
      (n : ℝ)⁻¹ •
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦
            (a : ℕ) ≤ (Affine.Simplex.edgewiseSortPerm χ r : ℕ) ∧
              (Affine.Simplex.edgewiseSortPerm χ r : ℕ) < (b : ℕ)),
          (σ.points r.castSucc - σ.points r.succ) := by
  let q := (σ.edgewiseSubsimplex hn χ).points
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  have htele (d' : ℕ) : ∀ {b' : Fin (m + 1)}, a ≤ b' → (b' : ℕ) = (a : ℕ) + d' →
      q b' - q a =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (b' : ℕ)),
          (q k.succ - q k.castSucc) := by
    induction d' with
    | zero =>
      intro b' _ hb'
      have hba : b' = a := Fin.ext (by omega)
      rw [hba, sub_self]
      rw [Finset.filter_eq_empty_iff.mpr (fun k _ h ↦ by omega), Finset.sum_empty]
    | succ d' ih =>
      intro b' hab' hb'
      let b0 : Fin (m + 1) := ⟨(a : ℕ) + d', by have := b'.isLt; omega⟩
      let j : Fin m := ⟨(a : ℕ) + d', by have := b'.isLt; omega⟩
      have hfilt :
          (Finset.univ.filter fun k : Fin m ↦ (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (b' : ℕ)) =
            insert j (Finset.univ.filter fun k : Fin m ↦
              (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (b0 : ℕ)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        change (_ ≤ _ ∧ (k : ℕ) < (b' : ℕ)) ↔
          (k : ℕ) = (a : ℕ) + d' ∨ (_ ≤ _ ∧ (k : ℕ) < (a : ℕ) + d'); omega
      have hjnot : j ∉ Finset.univ.filter (fun k : Fin m ↦
          (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (b0 : ℕ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change ¬ (_ ∧ (a : ℕ) + d' < (a : ℕ) + d'); omega
      rw [hfilt, Finset.sum_insert hjnot, ← ih (Fin.le_def.mpr (Nat.le_add_right _ _)) rfl,
        show j.castSucc = b0 from rfl, show j.succ = b' from Fin.ext (by
          change (a : ℕ) + d' + 1 = (b' : ℕ); omega)]
      abel
  rw [htele d hab hd, Finset.sum_filter,
    ← Equiv.sum_comp (Affine.Simplex.edgewiseSortPerm χ) fun k : Fin m ↦
      if (a : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (b : ℕ) then q k.succ - q k.castSucc else 0]
  dsimp only [q]
  simp_rw [σ.edgewiseSubsimplex_points_succ_sub_castSucc hn χ]
  have hperm (r : Fin m) :
      Affine.Simplex.edgewisePerm χ (Affine.Simplex.edgewiseSortPerm χ r) = r := by
    rw [Affine.Simplex.edgewisePerm_def]; simp
  simp_rw [hperm, ← Finset.sum_filter]
  exact Finset.smul_sum.symm

private lemma norm_edgewiseSubsimplex_point_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m n : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ}
    (hσ : IsRegularSimplex σ s) (hn : 1 ≤ n) (χ : Fin m → Fin n) (a b : Fin (m + 1)) :
    ‖(σ.edgewiseSubsimplex hn χ).points b - (σ.edgewiseSubsimplex hn χ).points a‖ ≤
      (s / (n : ℝ)) * Real.sqrt ((min n ((m + 1) / 2) : ℕ) : ℝ) := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev]
    exact this b a (le_of_not_ge hab)
  let π := Affine.Simplex.edgewiseSortPerm χ
  let S : Finset (Fin m) :=
    Finset.univ.filter fun r : Fin m ↦ (a : ℕ) ≤ (π r : ℕ) ∧ (π r : ℕ) < (b : ℕ)
  let c : Fin (m + 1) → ℝ := fun i ↦
    ∑ r ∈ S, ((if r.castSucc = i then (1 : ℝ) else 0) - (if r.succ = i then 1 else 0))
  have hdiff : (σ.edgewiseSubsimplex hn χ).points b - (σ.edgewiseSubsimplex hn χ).points a =
      (n : ℝ)⁻¹ • ∑ i : Fin (m + 1), c i • σ.points i := by
    rw [edgewiseSubsimplex_point_sub_eq_sum σ hn χ hab]; congr 1
    have hpt (r : Fin m) : σ.points r.castSucc - σ.points r.succ = ∑ i : Fin (m + 1),
        ((if r.castSucc = i then (1 : ℝ) else 0) - (if r.succ = i then 1 else 0)) • σ.points i := by
      simp [sub_smul, ite_smul, Finset.sum_sub_distrib]
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_smul]
  have hc_sum : ∑ i : Fin (m + 1), c i = 0 := by
    simp_rw [c]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [Finset.sum_sub_distrib]
  let A (i : Fin (m + 1)) : ℝ := ∑ r ∈ S, (if r.castSucc = i then (1 : ℝ) else 0)
  let B (i : Fin (m + 1)) : ℝ := ∑ r ∈ S, (if r.succ = i then (1 : ℝ) else 0)
  have hA_eq (i : Fin (m + 1)) : A i = if ∃ r ∈ S, r.castSucc = i then 1 else 0 := by
    split_ifs with h
    · obtain ⟨r₀, hr₀, hr₀_eq⟩ := h
      rw [show A i = ∑ r ∈ S, (if r.castSucc = i then (1 : ℝ) else 0) from rfl,
        Finset.sum_eq_single_of_mem r₀ hr₀ fun r _ hne ↦ by
          have hneq : r.castSucc ≠ i := fun hreq ↦
            hne (Fin.castSucc_injective m (hreq.trans hr₀_eq.symm))
          simp [hneq]]
      simp [hr₀_eq]
    · rw [show A i = ∑ r ∈ S, (if r.castSucc = i then (1 : ℝ) else 0) from rfl]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hneq : r.castSucc ≠ i := fun hreq ↦ h ⟨r, hr, hreq⟩
        simp [hneq]
  have hB_eq (i : Fin (m + 1)) : B i = if ∃ r ∈ S, r.succ = i then 1 else 0 := by
    split_ifs with h
    · obtain ⟨r₀, hr₀, hr₀_eq⟩ := h
      rw [show B i = ∑ r ∈ S, (if r.succ = i then (1 : ℝ) else 0) from rfl,
        Finset.sum_eq_single_of_mem r₀ hr₀ fun r _ hne ↦ by
          have hneq : r.succ ≠ i := fun hreq ↦
            hne (Fin.succ_injective m (hreq.trans hr₀_eq.symm))
          simp [hneq]]
      simp [hr₀_eq]
    · rw [show B i = ∑ r ∈ S, (if r.succ = i then (1 : ℝ) else 0) from rfl]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hneq : r.succ ≠ i := fun hreq ↦ h ⟨r, hr, hreq⟩
        simp [hneq]
  have hc_eq (i : Fin (m + 1)) : c i = A i - B i := by
    dsimp [c, A, B]; exact Finset.sum_sub_distrib _ _
  let L : Finset (Fin m) :=
    S.filter fun r : Fin m ↦ ∀ h : 0 < (r : ℕ), (⟨(r : ℕ) - 1, by omega⟩ : Fin m) ∉ S
  have hc_one_iff (i : Fin (m + 1)) : c i = 1 ↔ ∃ r ∈ L, r.castSucc = i := by
    rw [hc_eq, hA_eq, hB_eq]
    constructor
    · intro hci
      have ⟨r, hr, hri⟩ : ∃ r ∈ S, r.castSucc = i := by
        by_contra hnone; simp only [hnone, ↓reduceIte] at hci; split_ifs at hci <;> norm_num at hci
      have hnot : ¬ ∃ r' ∈ S, r'.succ = i := by
        rintro ⟨r', hr', hr'i⟩
        have h1 : ∃ r ∈ S, r.castSucc = i := ⟨r, hr, hri⟩
        have h2 : ∃ r' ∈ S, r'.succ = i := ⟨r', hr', hr'i⟩
        simp [h1, h2] at hci
      refine ⟨r, Finset.mem_filter.mpr
        ⟨hr, fun hr0 hprev ↦ hnot ⟨⟨(r : ℕ) - 1, by omega⟩, hprev, Fin.ext ?_⟩⟩, hri⟩
      have hval := congrArg Fin.val hri
      change (r : ℕ) = (i : ℕ) at hval; change ((r : ℕ) - 1) + 1 = (i : ℕ); omega
    · rintro ⟨r, hr, hri⟩
      obtain ⟨hrS, hrL⟩ := Finset.mem_filter.mp hr
      have hnot : ¬ ∃ r' ∈ S, r'.succ = i := by
        rintro ⟨r', hr'S, hr'i⟩
        have hval : (r' : ℕ) + 1 = (r : ℕ) := by
          have h1 := congrArg Fin.val hr'i; have h2 := congrArg Fin.val hri
          change (r' : ℕ) + 1 = (i : ℕ) at h1; change (r : ℕ) = (i : ℕ) at h2; omega
        exact hrL (by omega) ((Fin.ext (by change (r : ℕ) - 1 = (r' : ℕ); omega) :
          (⟨(r : ℕ) - 1, by omega⟩ : Fin m) = r') ▸ hr'S)
      have hex : ∃ r ∈ S, r.castSucc = i := ⟨r, hrS, hri⟩
      simp [hex, hnot]
  let P1 : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ c i = 1
  let Pneg : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ c i = -1
  have hP1_eq : P1 = L.image Fin.castSucc := by
    ext i
    simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hc_one_iff]
  have hP1_card : P1.card = L.card := by
    rw [hP1_eq, Finset.card_image_of_injective L (Fin.castSucc_injective m)]
  have hc_cases (i : Fin (m + 1)) : c i = 1 ∨ c i = 0 ∨ c i = -1 := by
    rw [hc_eq, hA_eq, hB_eq]; split_ifs <;> norm_num
  have hsum_cards : (P1.card : ℝ) = (Pneg.card : ℝ) := by
    have hsplit (i : Fin (m + 1)) :
        c i = (if c i = 1 then (1 : ℝ) else 0) - (if c i = -1 then 1 else 0) := by
      rcases hc_cases i with h | h | h <;> simp [h] <;> norm_num
    have h0 : ∑ i : Fin (m + 1), c i = (P1.card : ℝ) - (Pneg.card : ℝ) := by
      calc ∑ i : Fin (m + 1), c i
          = ∑ i : Fin (m + 1),
              ((if c i = 1 then (1 : ℝ) else 0) - (if c i = -1 then 1 else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ hsplit i
        _ = (P1.card : ℝ) - (Pneg.card : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    linarith [hc_sum]
  have hPneg_card : Pneg.card = L.card := by exact_mod_cast (hP1_card ▸ hsum_cards).symm
  have hL_le_half : L.card ≤ (m + 1) / 2 := by
    have hdisj : Disjoint P1 Pneg := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith
    have hle : P1.card + Pneg.card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
      (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_univ _
    rw [Finset.card_fin, hP1_card, hPneg_card] at hle; omega
  have hL_le_n : L.card ≤ n := by
    let f : Fin m → Fin n := fun r ↦ χ (π r)
    have hf_inj : Set.InjOn f (L : Set (Fin m)) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      by_contra hne
      wlog hlt : r₁ < r₂ generalizing r₁ r₂
      · exact this hr₂ hr₁ hfeq.symm (Ne.symm hne)
          (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hr2S : r₂ ∈ S := (Finset.mem_filter.mp hr₂).1
      have hr1S : r₁ ∈ S := (Finset.mem_filter.mp hr₁).1
      let r' : Fin m := ⟨(r₂ : ℕ) - 1, by omega⟩
      have hr'_not : r' ∉ S := (Finset.mem_filter.mp hr₂).2 (lt_of_le_of_lt (Nat.zero_le _) hlt)
      have hr1_lt : r₁ < r' := lt_of_le_of_ne
        (Fin.le_def.mpr (by change (r₁ : ℕ) ≤ (r₂ : ℕ) - 1; exact Nat.le_sub_one_of_lt hlt))
        fun h ↦ hr'_not (h ▸ hr1S)
      have hr'_lt : r' < r₂ := Fin.lt_def.mpr (by change (r₂ : ℕ) - 1 < (r₂ : ℕ); omega)
      have hmono := Affine.Simplex.monotone_edgewiseBase χ
      have hb_eq : Affine.Simplex.edgewiseBase χ r₁ = Affine.Simplex.edgewiseBase χ r₂ := by
        simp only [Affine.Simplex.edgewiseBase_apply]
        exact congrArg (fun x : Fin n ↦ ((x : ℕ) : ℤ)) hfeq
      have hb1 : Affine.Simplex.edgewiseBase χ r₁ = Affine.Simplex.edgewiseBase χ r' :=
        le_antisymm (hmono hr1_lt.le) ((hmono hr'_lt.le).trans_eq hb_eq.symm)
      have hb2 : Affine.Simplex.edgewiseBase χ r' = Affine.Simplex.edgewiseBase χ r₂ :=
        hb1.symm.trans hb_eq
      have hties := (Affine.Simplex.isGridKuhnSimplex_iff_monotone_and_bounds.mp
        (Affine.Simplex.isGridKuhnSimplex_of_colorScheme χ)).2.2
      simp only [Affine.Simplex.edgewisePerm_symm] at hties
      have hp1 : π r' < π r₁ := hties hr1_lt hb1
      have hp2 : π r₂ < π r' := hties hr'_lt hb2
      have hS1 := (Finset.mem_filter.mp hr1S).2
      have hS2 := (Finset.mem_filter.mp hr2S).2
      exact hr'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r', by omega, by omega⟩)
    calc L.card = (L.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hsum_sq : ∑ i : Fin (m + 1), c i ^ 2 = 2 * (L.card : ℝ) := by
    have hsplit2 (i : Fin (m + 1)) :
        c i ^ 2 = (if c i = 1 then (1 : ℝ) else 0) + (if c i = -1 then 1 else 0) := by
      rcases hc_cases i with h | h | h <;> simp [h] <;> norm_num
    simp_rw [hsplit2]; rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    change (P1.card : ℝ) + (Pneg.card : ℝ) = 2 * (L.card : ℝ)
    rw [hP1_card, hPneg_card]; ring
  have hsq :
      ‖(σ.edgewiseSubsimplex hn χ).points b - (σ.edgewiseSubsimplex hn χ).points a‖ ^ 2 ≤
        ((s / (n : ℝ)) * Real.sqrt ((min n ((m + 1) / 2) : ℕ) : ℝ)) ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow,
      norm_sum_smul_sq_of_isRegularSimplex hσ hc_sum, hsum_sq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), div_pow]
    have hmin : (L.card : ℝ) ≤ ((min n ((m + 1) / 2) : ℕ) : ℝ) := by
      exact_mod_cast le_min hL_le_n hL_le_half
    calc (n : ℝ)⁻¹ ^ 2 * (s ^ 2 / 2 * (2 * (L.card : ℝ)))
        = ((n : ℝ)⁻¹ ^ 2 * s ^ 2) * (L.card : ℝ) := by ring
      _ ≤ ((n : ℝ)⁻¹ ^ 2 * s ^ 2) * ((min n ((m + 1) / 2) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = s ^ 2 / (n : ℝ) ^ 2 * ((min n ((m + 1) / 2) : ℕ) : ℝ) := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hσ.nonneg (Nat.cast_nonneg n))
    (Real.sqrt_nonneg _))).mp hsq

private lemma diam_convexHull_le_of_forall_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℝ} (hD : 0 ≤ D) {S : Set E}
    (hle : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) : Metric.diam (convexHull ℝ S) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD fun x hx y hy ↦ ?_
  have hy_sub : convexHull ℝ S ⊆ {z : E | ∀ a ∈ S, dist a z ≤ D} :=
    convexHull_min (fun b hb a ha ↦ hle a ha b hb) fun u hu v hv α β hα hβ hαβ a ha ↦ by
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hu hv ⊢
      rw [show a - (α • u + β • v) = α • (a - u) + β • (a - v) by
        calc a - (α • u + β • v) = (α + β) • a - (α • u + β • v) := by rw [hαβ, one_smul]
          _ = α • (a - u) + β • (a - v) := by module]
      calc ‖α • (a - u) + β • (a - v)‖ ≤ ‖α • (a - u)‖ + ‖β • (a - v)‖ := norm_add_le _ _
        _ = α * ‖a - u‖ + β * ‖a - v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * D + β * D := add_le_add
            (mul_le_mul_of_nonneg_left (hu a ha) hα) (mul_le_mul_of_nonneg_left (hv a ha) hβ)
        _ = D := by rw [← add_mul, hαβ, one_mul]
  exact Metric.mem_closedBall.mp ((convexHull_min (fun a ha ↦ Metric.mem_closedBall.mpr
    (hy_sub hy a ha)) (convex_closedBall y D)) hx)

/-- For a `0`-simplex (`d = 1`), every edgewise subsimplex has diameter `0`. -/
theorem diam_edgewiseSubsimplex_closedSimplex_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (σ : Affine.Simplex ℝ E 0) {n : ℕ} (hn : 1 ≤ n) (χ : Fin 0 → Fin n) :
    Metric.diam (σ.edgewiseSubsimplex hn χ).closedSimplex = 0 := by
  have hrng : Set.range (σ.edgewiseSubsimplex hn χ).points =
      {(σ.edgewiseSubsimplex hn χ).points 0} := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [Affine.Simplex.closedSimplex_def, hrng, convexHull_singleton, Metric.diam_singleton]

/-- General sharp bound for Proposition 13: for any regular `m`-simplex of edge length `s`
(`1 ≤ m`, `1 ≤ n`), every edgewise `n`-subsimplex has diameter at most
`(s / n) * √(min n ⌊(m + 1) / 2⌋)`. -/
theorem diam_edgewiseSubsimplex_closedSimplex_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m n : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ}
    (hσ : IsRegularSimplex σ s) (hn : 1 ≤ n) (χ : Fin m → Fin n) :
    Metric.diam (σ.edgewiseSubsimplex hn χ).closedSimplex ≤
      (s / (n : ℝ)) * Real.sqrt ((min n ((m + 1) / 2) : ℕ) : ℝ) := by
  rw [Affine.Simplex.closedSimplex_def]
  refine diam_convexHull_le_of_forall_dist_le
    (mul_nonneg (div_nonneg hσ.nonneg (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_edgewiseSubsimplex_point_sub_le hσ hn χ a b

/-- Exact Proposition 13 equality for `2 ≤ d ≤ 3` (`1 ≤ m ≤ 2`) or `n = 1` (`1 ≤ m`): every
edgewise `n`-subsimplex of a regular `m`-simplex of edge length `s` has diameter `s / n`. -/
theorem diam_edgewiseSubsimplex_closedSimplex_eq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m n : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ}
    (hσ : IsRegularSimplex σ s) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcase : m ≤ 2 ∨ n = 1)
    (χ : Fin m → Fin n) :
    Metric.diam (σ.edgewiseSubsimplex hn χ).closedSimplex = s / (n : ℝ) := by
  have hmin : min n ((m + 1) / 2) = 1 := by omega
  refine le_antisymm ?_ ?_
  · simpa [hmin] using diam_edgewiseSubsimplex_closedSimplex_le hσ hn χ
  · let q := σ.edgewiseSubsimplex hn χ
    have hdist : dist (q.points ⟨1, by omega⟩) (q.points 0) = s / (n : ℝ) := by
      have h0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
      have h1 : (⟨0, hm⟩ : Fin m).succ = (⟨1, by omega⟩ : Fin (m + 1)) := rfl
      rw [dist_eq_norm, ← h0, ← h1, σ.edgewiseSubsimplex_points_succ_sub_castSucc hn χ ⟨0, hm⟩,
        norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
        hσ.norm_sub_eq Fin.castSucc_lt_succ.ne, inv_mul_eq_div]
    have hbdd : Bornology.IsBounded q.closedSimplex := by
      rw [Affine.Simplex.closedSimplex_def]
      exact isBounded_convexHull.mpr (Set.finite_range _).isBounded
    exact hdist ▸ Metric.dist_le_diam_of_mem hbdd (q.point_mem_closedSimplex _)
      (q.point_mem_closedSimplex _)

/-- Corrected upper bound `s * √2 / n` for Proposition 13 when `m ≤ 4 ∨ n ≤ 2`
(`d ≤ 5 ∨ n ≤ 2`). -/
theorem diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m n : ℕ} {σ : Affine.Simplex ℝ E m} {s : ℝ}
    (hσ : IsRegularSimplex σ s) (hn : 1 ≤ n) (hcase : m ≤ 4 ∨ n ≤ 2) (χ : Fin m → Fin n) :
    Metric.diam (σ.edgewiseSubsimplex hn χ).closedSimplex ≤ s * Real.sqrt 2 / (n : ℝ) := by
  have hmin : ((min n ((m + 1) / 2) : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (by omega : min n ((m + 1) / 2) ≤ 2)
  calc
    Metric.diam (σ.edgewiseSubsimplex hn χ).closedSimplex
        ≤ (s / (n : ℝ)) * Real.sqrt ((min n ((m + 1) / 2) : ℕ) : ℝ) :=
          diam_edgewiseSubsimplex_closedSimplex_le hσ hn χ
    _ = s * Real.sqrt ((min n ((m + 1) / 2) : ℕ) : ℝ) / (n : ℝ) := by ring
    _ ≤ s * Real.sqrt 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin) hσ.nonneg) (Nat.cast_nonneg n)

private def stdRegularFiveSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 6)) 5 where
  points k := crossVertex k true
  independent := affineIndependent_crossFacet_vertices (fun _ ↦ true)

private lemma isRegularSimplex_stdRegularFiveSimplex :
    IsRegularSimplex stdRegularFiveSimplex (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg 2, fun i j hij ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      ‖(stdRegularFiveSimplex.points i - stdRegularFiveSimplex.points j) k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
      simp [stdRegularFiveSimplex, PiLp.sub_apply, hkj, (Finset.mem_erase.mp hki).1]
  rw [hrest, add_zero]
  simp [stdRegularFiveSimplex, PiLp.sub_apply, hij, hij.symm]
  norm_num

/-- Counterexample to Proposition 13 (`\label{prop:regular}`, lines 1311–1315): for
`d = 6` (`m = 5`) and `n = 3`, there exist a regular `5`-simplex of edge length `s = √2` and a
color scheme `χ : Fin 5 → Fin 3` whose edgewise subsimplex has diameter strictly greater than
`s * √2 / 3`. -/
theorem exists_errata_propRegular_diam_gt :
    ∃ (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 6)) 5) (s : ℝ) (χ : Fin 5 → Fin 3),
      IsRegularSimplex σ s ∧
        s * Real.sqrt 2 / (3 : ℝ) <
          Metric.diam (σ.edgewiseSubsimplex (by decide : 1 ≤ 3) χ).closedSimplex := by
  let b : Fin 5 → ℤ := ![0, 1, 1, 2, 2]
  let f : Fin 5 → Fin 5 := ![0, 2, 4, 1, 3]
  let g : Fin 5 → Fin 5 := ![0, 3, 1, 4, 2]
  let π : Equiv.Perm (Fin 5) := ⟨f, g, by decide, by decide⟩
  have hgk : IsGridKuhnSimplex 5 3 b π :=
    (Affine.Simplex.isGridKuhnSimplex_iff_monotone_and_bounds).mpr (by decide)
  let χ : Fin 5 → Fin 3 := Affine.Simplex.colorSchemeOfGridKuhnSimplex hgk
  have hperm : Affine.Simplex.edgewisePerm χ = π :=
    Affine.Simplex.edgewisePerm_colorSchemeOfGridKuhnSimplex hgk
  let q := stdRegularFiveSimplex.edgewiseSubsimplex (by decide : 1 ≤ 3) χ
  have hq30 : q.points 3 - q.points 0 =
      (3 : ℝ)⁻¹ • ((stdRegularFiveSimplex.points 0 - stdRegularFiveSimplex.points 1) +
        (stdRegularFiveSimplex.points 2 - stdRegularFiveSimplex.points 3) +
        (stdRegularFiveSimplex.points 4 - stdRegularFiveSimplex.points 5)) := by
    have htele : q.points 3 - q.points 0 = (q.points 1 - q.points 0) +
        (q.points 2 - q.points 1) + (q.points 3 - q.points 2) := by abel
    have hstep (k : Fin 5) : q.points k.succ - q.points k.castSucc =
        (3 : ℝ)⁻¹ • (stdRegularFiveSimplex.points (π k).castSucc -
          stdRegularFiveSimplex.points (π k).succ) := by
      simpa [q, hperm] using
        stdRegularFiveSimplex.edgewiseSubsimplex_points_succ_sub_castSucc (by decide : 1 ≤ 3) χ k
    exact htele.trans <|
      (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (hstep 0) (hstep 1)) (hstep 2)).trans <| by
        rw [← smul_add, ← smul_add]; rfl
  have hnorm_sq : ‖q.points 3 - q.points 0‖ ^ 2 = 2 / 3 := by
    rw [hq30, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 6, ‖((stdRegularFiveSimplex.points 0 - stdRegularFiveSimplex.points 1) +
        (stdRegularFiveSimplex.points 2 - stdRegularFiveSimplex.points 3) +
        (stdRegularFiveSimplex.points 4 - stdRegularFiveSimplex.points 5)) i‖ ^ 2 = 6 := by
      rw [Fin.sum_univ_six]
      simp [stdRegularFiveSimplex, PiLp.add_apply, PiLp.sub_apply]
      norm_num
    rw [hsum]; norm_num
  have hgt : Real.sqrt 2 * Real.sqrt 2 / 3 < dist (q.points 3) (q.points 0) := by
    rw [dist_eq_norm, Real.mul_self_sqrt (by norm_num)]
    refine (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
    rw [hnorm_sq]; norm_num
  have hbdd : Bornology.IsBounded q.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def]
    exact isBounded_convexHull.mpr (Set.finite_range _).isBounded
  exact ⟨stdRegularFiveSimplex, Real.sqrt 2, χ, isRegularSimplex_stdRegularFiveSimplex,
    hgt.trans_le (Metric.dist_le_diam_of_mem hbdd
      (q.point_mem_closedSimplex 3) (q.point_mem_closedSimplex 0))⟩

end RegularSimplex

/-! ### 2. Explicit cross-polytope sphere `ε`-nets (Appendix C.3 Example) -/

section CrossPolytopeExample

/-- The set `X` of `2d` vertices `{±eᵢ}` of the `d`-dimensional unit cross-polytope. -/
def crossVertices (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2

/-- Definitional equation for `crossVertices`. -/
theorem crossVertices_def (d : ℕ) :
    crossVertices d = Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2 := by rfl

/-- Membership characterization for `crossVertices`. -/
@[simp] theorem mem_crossVertices_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ crossVertices d ↔ ∃ i : Fin d, ∃ b : Bool, crossVertex i b = x := by
  simp [crossVertices_def]

/-- Every vertex of the unit cross-polytope lies on the Euclidean unit sphere. -/
theorem crossVertices_subset_sphere (d : ℕ) :
    crossVertices d ⊆ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rintro _ ⟨⟨i, b⟩, rfl⟩
  dsimp only
  rw [mem_sphere_zero_iff_norm, norm_crossVertex]

/-- For `1 ≤ d`, the convex hull of `crossVertices d` is `unitCrossPolytope d`. -/
theorem convexHull_crossVertices_eq {d : ℕ} (hd : 1 ≤ d) :
    convexHull ℝ (crossVertices d) = unitCrossPolytope d :=
  (unitCrossPolytope_eq_convexHull_crossVertices hd).symm

/-- For `1 ≤ d`, `homotheticDist (closedBall 0 1) (crossVertices d) = 1 / √d`. -/
theorem homotheticDist_crossVertices {d : ℕ} (hd : 1 ≤ d) :
    homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (crossVertices d) =
      1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_sq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hsub : (1 / Real.sqrt d : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      convexHull ℝ (crossVertices d) := by
    rw [convexHull_crossVertices_eq hd]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_unitCrossPolytope_iff, l1Norm_smul, abs_of_nonneg (by positivity)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin d ↦ |z i|) (fun _ : Fin d ↦ (1 : ℝ))
    have hz_norm : ∑ i : Fin d, |z i| ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs]
    have hball : ‖z‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) 2
    have hl1_sq : l1Norm z ^ 2 ≤ (d : ℝ) := by
      rw [l1Norm_def]
      calc (∑ i : Fin d, |z i|) ^ 2 = (∑ i : Fin d, |z i| * 1) ^ 2 := by simp
        _ ≤ (∑ i : Fin d, |z i| ^ 2) * (∑ _i : Fin d, (1 : ℝ) ^ 2) := hcs
        _ = ‖z‖ ^ 2 * (d : ℝ) := by
            rw [hz_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
        _ ≤ (d : ℝ) := by nlinarith
    have hl1 : l1Norm z ≤ Real.sqrt d :=
      (sq_le_sq₀ (l1Norm_nonneg z) hsqrt_pos.le).mp (by rwa [hsqrt_sq])
    calc (1 / Real.sqrt d) * l1Norm z ≤ (1 / Real.sqrt d) * Real.sqrt d :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 1 := by field_simp
  have hle : homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (crossVertices d) ≤
      1 / Real.sqrt d := by
    let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt d)
    have hv₀_mem : v₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      simp [v₀, Real.norm_eq_abs, hsqrt_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hd_pos.ne']
    have hv₀_l1 : l1Norm v₀ = Real.sqrt d := by
      rw [l1Norm_def]
      simp only [v₀, abs_of_pos (one_div_pos.mpr hsqrt_pos), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp; exact hsqrt_sq.symm
    rw [homotheticDist_def]
    refine Real.sSup_le (fun η ⟨hη, hs⟩ ↦ (le_div_iff₀ hsqrt_pos).mpr ?_) (by positivity)
    have hmem := hs (Set.smul_mem_smul_set hv₀_mem)
    rw [convexHull_crossVertices_eq hd, mem_unitCrossPolytope_iff, l1Norm_smul,
      abs_of_nonneg hη, hv₀_l1] at hmem
    exact hmem
  exact le_antisymm hle <| le_homotheticDist
    (isBounded_closedBall.subset ((crossVertices_subset_sphere d).trans sphere_subset_closedBall))
    ⟨crossVertex ⟨0, hd⟩ true,
      sphere_subset_closedBall (crossVertices_subset_sphere d ⟨(⟨0, hd⟩, true), rfl⟩), fun h ↦ by
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩)
          (Set.mem_singleton_iff.mp h)
        simp at this⟩
    (by positivity) hsub

/-- For `2 ≤ d`, `crossVertices d` is an inner `(√d - 1)`-approximation of `closedBall 0 1`. -/
theorem isInnerApprox_crossVertices {d : ℕ} (hd : 2 ≤ d) :
    IsInnerApprox (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (crossVertices d)
      (Real.sqrt d - 1) := by
  have h1 : 1 < Real.sqrt d :=
    (Real.lt_sqrt zero_le_one).mpr (by exact_mod_cast (by omega : 1 < d))
  have hdist := homotheticDist_crossVertices (by omega : 1 ≤ d)
  have hsub := homotheticDist_smul_subset
    (isBounded_closedBall.subset ((crossVertices_subset_sphere d).trans sphere_subset_closedBall))
    ⟨crossVertex ⟨0, by omega⟩ true,
      sphere_subset_closedBall (crossVertices_subset_sphere d ⟨(⟨0, by omega⟩, true), rfl⟩),
      fun h ↦ by
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩)
          (Set.mem_singleton_iff.mp h)
        simp at this⟩
    (by rw [convexHull_crossVertices_eq (by omega)]; exact isClosed_unitCrossPolytope d)
    (by rw [convexHull_crossVertices_eq (by omega)]; exact zero_mem_unitCrossPolytope d)
  rw [hdist, one_div] at hsub
  rw [isInnerApprox_iff]
  refine ⟨sub_pos.mpr h1, ?_⟩
  simpa only [add_sub_cancel] using hsub

/-- Canonical `(d - 1)`-simplex parametrization of the octant facet
`crossFacet σ` (`1 ≤ d`). -/
def crossFacetSimplex {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1) where
  points k :=
    crossVertex (Fin.cast (Nat.sub_add_cancel hd) k)
      (σ (Fin.cast (Nat.sub_add_cancel hd) k))
  independent :=
    (affineIndependent_crossFacet_vertices σ).comp_embedding
      (finCongr (Nat.sub_add_cancel hd)).toEmbedding

/-- Definitional vertex formula for `crossFacetSimplex`. -/
@[simp] theorem crossFacetSimplex_points {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool)
    (k : Fin ((d - 1) + 1)) :
    (crossFacetSimplex hd σ).points k =
      crossVertex (Fin.cast (Nat.sub_add_cancel hd) k)
        (σ (Fin.cast (Nat.sub_add_cancel hd) k)) := by rfl

/-- The closed simplex of `crossFacetSimplex hd σ` is `crossFacet σ`. -/
@[simp] theorem crossFacetSimplex_closedSimplex {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    (crossFacetSimplex hd σ).closedSimplex = crossFacet σ := by
  rw [Affine.Simplex.closedSimplex_def, crossFacet_eq_convexHull_vertices]
  congr 1; ext x; simp only [Set.mem_range, crossFacetSimplex_points]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.cast (Nat.sub_add_cancel hd) k, hk⟩,
    fun ⟨i, hi⟩ ↦ ⟨(finCongr (Nat.sub_add_cancel hd)).symm i, by
      simpa [finCongr_symm] using hi⟩⟩

/-- Distinct octant sign vectors produce distinct `crossFacetSimplex` facets. -/
theorem crossFacetSimplex_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (crossFacetSimplex hd) := fun σ₁ σ₂ h ↦
  crossFacet_injective (by
    simpa only [crossFacetSimplex_closedSimplex] using congrArg Affine.Simplex.closedSimplex h)

/-- Each `crossFacetSimplex hd σ` is a regular `(d - 1)`-simplex with edge length `√2`. -/
theorem isRegularSimplex_crossFacetSimplex {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    IsRegularSimplex (crossFacetSimplex hd σ) (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg 2, fun k₁ k₂ hk ↦ ?_⟩
  let i₁ := Fin.cast (Nat.sub_add_cancel hd) k₁
  let i₂ := Fin.cast (Nat.sub_add_cancel hd) k₂
  have hi : i₁ ≠ i₂ := fun h ↦ hk (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h))
  have hsub (j : Fin d) :
      ((crossFacetSimplex hd σ).points k₁ - (crossFacetSimplex hd σ).points k₂) j =
        (if j = i₁ then signVal (σ i₁) else 0) -
          (if j = i₂ then signVal (σ i₂) else 0) := by
    simp [PiLp.sub_apply, crossFacetSimplex_points, i₁, i₂]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
      ‖((crossFacetSimplex hd σ).points k₁ - (crossFacetSimplex hd σ).points k₂) j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj2, hj1⟩ := Finset.mem_erase.mp hj
      have hj1' : j ≠ i₁ := (Finset.mem_erase.mp hj1).1
      rw [hsub j]; simp [hj1', hj2]
  rw [hrest, add_zero, hsub i₁, hsub i₂]
  simp [hi, hi.symm, Real.norm_eq_abs, abs_signVal]
  norm_num

private def castSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Affine.Simplex ℝ E m₁) : Affine.Simplex ℝ E m₂ where
  points k := s.points (Fin.cast (by omega) k)
  independent := s.independent.comp_embedding (finCongr (by omega)).toEmbedding

private lemma castSimplex_closedSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Affine.Simplex ℝ E m₁) :
    (castSimplex h s).closedSimplex = s.closedSimplex := by
  subst h; cases s; rfl

private lemma castSimplex_castSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m₁ m₂ : ℕ} (h1 : m₁ = m₂) (h2 : m₂ = m₁) (s : Affine.Simplex ℝ E m₁) :
    castSimplex h2 (castSimplex h1 s) = s := by subst h1; cases s; rfl

private lemma diam_edgewiseSubsimplex_castSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m₁ m₂ n : ℕ} (h : m₁ = m₂) {s : Affine.Simplex ℝ E m₁} {len : ℝ}
    (hs : IsRegularSimplex s len) (hn : 1 ≤ n) (χ : Fin m₂ → Fin n) :
    Metric.diam ((castSimplex h s).edgewiseSubsimplex hn χ).closedSimplex ≤
      (len / (n : ℝ)) * Real.sqrt ((min n ((m₁ + 1) / 2) : ℕ) : ℝ) := by
  subst h
  have hcast : castSimplex rfl s = s := by cases s; rfl
  rw [hcast]
  exact diam_edgewiseSubsimplex_closedSimplex_le hs hn χ

private lemma edgewiseSubsimplex_castSimplex_point_exists {E : Type*} [AddCommGroup E]
    [Module ℝ E] {m₁ m₂ n : ℕ} (h : m₁ = m₂) (s : Affine.Simplex ℝ E m₁) (hn : 1 ≤ n)
    (χ : Fin m₂ → Fin n) (k : Fin (m₂ + 1)) :
    ∃ (χ' : Fin m₁ → Fin n) (k' : Fin (m₁ + 1)),
      ((castSimplex h s).edgewiseSubsimplex hn χ).points k =
        (s.edgewiseSubsimplex hn χ').points k' := by
  subst h; have hcast : castSimplex rfl s = s := by cases s; rfl
  exact ⟨χ, k, by rw [hcast]⟩

/-- Explicit projected cross-polytope sphere `ε`-net `X_n` obtained by applying edgewise
`n`-subdivision (`n ≥ 1`) to all `2^d` facets of `unitCrossPolytope d` and radially projecting
onto `sphere 0 1`. -/
def crossPolytopeNet (d : ℕ) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  edgewiseProjectedNet
    (Set.range fun σ : Fin d → Bool ↦
      castSimplex (by rw [finrank_euclideanSpace_fin]) (crossFacetSimplex hd σ)) hn

private lemma crossPolytopeNet_def (d : ℕ) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    crossPolytopeNet d hd hn = edgewiseProjectedNet
      (Set.range fun σ : Fin d → Bool ↦
        castSimplex (by rw [finrank_euclideanSpace_fin]) (crossFacetSimplex hd σ)) hn := by rfl

/-- Every `crossPolytopeNet d hd hn` is finite. -/
theorem finite_crossPolytopeNet {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (crossPolytopeNet d hd hn).Finite :=
  finite_edgewiseProjectedNet (Set.finite_range _) hn

/-- Every point of `crossPolytopeNet d hd hn` lies on `sphere 0 1`. -/
theorem crossPolytopeNet_subset_sphere {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    crossPolytopeNet d hd hn ⊆ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  edgewiseProjectedNet_subset_sphere (by
    rintro _ ⟨σ, rfl⟩ h0
    rw [castSimplex_closedSimplex, crossFacetSimplex_closedSimplex] at h0
    have hl1 := l1Norm_eq_one_of_mem_crossFacet h0
    rw [l1Norm_zero] at hl1
    norm_num at hl1) hn

/-- Exact vertex count `\binom{n + d - 1}{d - 1}` on each `(d - 1)`-simplex facet of `X_n`. -/
theorem ncard_crossFacetSimplex_vertices {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (σ : Fin d → Bool) :
    Set.ncard (⋃ χ : Fin (d - 1) → Fin n,
        Set.range ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ).points) =
      (n + (d - 1)).choose (d - 1) := by
  exact (crossFacetSimplex hd σ).ncard_iUnion_range_edgewiseSubsimplex_points hn

/-- Sharp cardinality bound `|X_n| ≤ 2^d * \binom{n + d - 1}{d - 1}` for all `d ≥ 1, n ≥ 1`. -/
theorem ncard_crossPolytopeNet_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Set.ncard (crossPolytopeNet d hd hn) ≤ 2 ^ d * (n + (d - 1)).choose (d - 1) := by
  classical
  have hdim : d - 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 := by
    rw [finrank_euclideanSpace_fin]
  have heq : crossPolytopeNet d hd hn =
      ⋃ σ : Fin d → Bool, (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ''
        (⋃ χ : Fin (d - 1) → Fin n,
          Set.range ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ).points) := by
    ext u
    simp only [crossPolytopeNet_def, mem_edgewiseProjectedNet_iff, Set.mem_range,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨s, ⟨σ, rfl⟩, χ, k, rfl⟩
      obtain ⟨χ', k', hpt⟩ :=
        edgewiseSubsimplex_castSimplex_point_exists hdim (crossFacetSimplex hd σ) hn χ k
      exact ⟨σ, _, ⟨χ', k', hpt.symm⟩, rfl⟩
    · rintro ⟨σ, _, ⟨χ, k, rfl⟩, rfl⟩
      obtain ⟨χ', k', hpt⟩ :=
        edgewiseSubsimplex_castSimplex_point_exists hdim.symm
          (castSimplex hdim (crossFacetSimplex hd σ)) hn χ k
      refine ⟨castSimplex hdim (crossFacetSimplex hd σ), ⟨σ, rfl⟩, χ', k', ?_⟩
      rw [castSimplex_castSimplex hdim hdim.symm (crossFacetSimplex hd σ)] at hpt
      rw [← hpt]
  rw [heq]
  calc
    Set.ncard (⋃ σ : Fin d → Bool, (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ''
        (⋃ χ : Fin (d - 1) → Fin n,
          Set.range ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ).points))
        ≤ ∑ σ : Fin d → Bool, Set.ncard ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ''
            (⋃ χ : Fin (d - 1) → Fin n,
              Set.range ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ).points)) :=
          Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ σ : Fin d → Bool, Set.ncard (⋃ χ : Fin (d - 1) → Fin n,
          Set.range ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ).points) :=
          Finset.sum_le_sum fun σ _ ↦
            Set.ncard_image_le (Set.finite_iUnion fun _ ↦ Set.finite_range _)
    _ = 2 ^ d * (n + (d - 1)).choose (d - 1) := by
          simp_rw [ncard_crossFacetSimplex_vertices hd hn, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]

/-- Strict confirmation of the paper's bound `|X_n| < 2^d * \binom{n + d}{d}` (valid with room to
spare because `\binom{n + d - 1}{d - 1} < \binom{n + d}{d}`). -/
theorem ncard_crossPolytopeNet_lt {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Set.ncard (crossPolytopeNet d hd hn) < 2 ^ d * (n + d).choose d := by
  have hlt : (n + (d - 1)).choose (d - 1) < (n + d).choose d := by
    have hp : (n + d).choose d = (n + (d - 1)).choose (d - 1) + (n + (d - 1)).choose d := by
      have heq1 : n + d = (n + (d - 1)) + 1 := by omega
      have heq2 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [heq1, heq2, Nat.choose_succ_succ]
      rw [Nat.succ_eq_add_one, ← heq2, add_comm]
    have hpos : 0 < (n + (d - 1)).choose d := Nat.choose_pos (by omega)
    linarith
  exact (ncard_crossPolytopeNet_le hd hn).trans_lt (Nat.mul_lt_mul_of_pos_left hlt (by positivity))

/-- Repaired Eqs. (C5)–(C6) for `crossPolytopeNet d hd hn`: exact inner approximation and
homothetic distance lower bound valid for all `2 ≤ d` and `1 ≤ n`. -/
theorem isInnerApprox_crossPolytopeNet {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    let m := ((d : ℝ) - 1) * (min n (d / 2) : ℕ)
    let ε_n := Real.sqrt (1 + m / (n : ℝ) ^ 2) - 1
    IsInnerApprox (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (crossPolytopeNet d (by omega) hn) ε_n ∧
      (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + m) ≤
        homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (crossPolytopeNet d (by omega) hn) := by
  intro m ε_n
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by
    have hmin_r : (1 : ℝ) ≤ (min n (d / 2) : ℕ) := Nat.one_le_cast.mpr (le_min hn (by omega))
    dsimp [m]; positivity
  have hε_pos : 0 < ε_n := by
    dsimp [ε_n]; rw [sub_pos, Real.lt_sqrt zero_le_one]
    linarith [div_pos hm_pos (sq_pos_of_pos hn_pos)]
  let D_n : ℝ := (Real.sqrt 2 / (n : ℝ)) * Real.sqrt (min n (d / 2) : ℕ)
  have hD_nn : 0 ≤ D_n := by positivity
  have hε_n_eq : (1 + ε_n) ^ 2 = 1 +
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - 1) /
        (2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)) * D_n ^ 2 *
          (1 + (Real.sqrt d - 1)) ^ 2 := by
    rw [finrank_euclideanSpace_fin]
    have h1 : 1 + ε_n = Real.sqrt (1 + m / (n : ℝ) ^ 2) := by dsimp [ε_n]; ring
    rw [h1, Real.sq_sqrt (by positivity), show 1 + (Real.sqrt d - 1) = Real.sqrt d by ring,
      Real.sq_sqrt hd_pos.le]
    dsimp [D_n, m]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [hd_pos.ne', hn_pos.ne']
  have hdim : d - 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hD_bound :
      ∀ s ∈ Set.range (fun σ : Fin d → Bool ↦ castSimplex hdim (crossFacetSimplex hd1 σ)),
      ∀ χ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) → Fin n,
      Metric.diam (s.edgewiseSubsimplex hn χ).closedSimplex ≤ D_n := by
    rintro _ ⟨σ, rfl⟩ χ
    have hmin_eq : min n (((d - 1) + 1) / 2) = min n (d / 2) := by congr 2; omega
    simpa [D_n, hmin_eq] using diam_edgewiseSubsimplex_castSimplex hdim
      (isRegularSimplex_crossFacetSimplex hd1 σ) hn χ
  have hres := isInnerApprox_edgewiseProjectedNet (H := EuclideanSpace ℝ (Fin d))
    (X := crossVertices d) (ε := Real.sqrt d - 1) (by rw [finrank_euclideanSpace_fin]; exact hd1)
    (crossVertices_subset_sphere d)
    (by rw [convexHull_crossVertices_eq hd1]; exact isClosed_unitCrossPolytope d)
    (isInnerApprox_crossVertices hd)
    (by
      rintro _ ⟨σ, rfl⟩
      rw [castSimplex_closedSimplex, crossFacetSimplex_closedSimplex,
        convexHull_crossVertices_eq hd1, frontier_unitCrossPolytope_eq hd1]
      intro x hx; exact l1Norm_eq_one_of_mem_crossFacet hx)
    (by
      rw [convexHull_crossVertices_eq hd1,
        frontier_unitCrossPolytope_eq_iUnion_crossFacet hd1]
      refine Set.iUnion_subset fun σ x hx ↦ Set.mem_biUnion (Set.mem_range_self σ) ?_
      rwa [castSimplex_closedSimplex, crossFacetSimplex_closedSimplex])
    hn hD_nn hD_bound hε_pos hε_n_eq
  rw [← crossPolytopeNet_def] at hres
  have hdist_le : (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + m) ≤ 1 / (1 + ε_n) := by
    have h1 : 1 + ε_n = Real.sqrt ((n : ℝ) ^ 2 + m) / (n : ℝ) := by
      dsimp [ε_n]
      rw [add_sub_cancel, show 1 + m / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 + m) / (n : ℝ) ^ 2 by
        field_simp [hn_pos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
    rw [h1, one_div_div]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨crossVertex ⟨0, hd1⟩ true, 0,
    fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd1⟩) h⟩⟩
  refine ⟨hres.1, hdist_le.trans (one_div_one_add_le_homotheticDist_closedBall hres.1
    (hres.2.trans sphere_subset_closedBall))⟩

/-- Repaired Eq. (C5) in pure `homotheticDist` form for all `2 ≤ d, 1 ≤ n`. -/
theorem repaired_homotheticDist_crossPolytopeNet_ge {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + ((d : ℝ) - 1) * (min n (d / 2) : ℕ)) ≤
      homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (crossPolytopeNet d (by omega) hn) :=
  (isInnerApprox_crossPolytopeNet hd hn).2

/-- Repaired Eq. (C6): `crossPolytopeNet d hd hn` is a sphere `ε`-net at radius
`√(2 / (1 + n² / ((d - 1) min n ⌊d / 2⌋)))` for all `2 ≤ d, 1 ≤ n`. -/
theorem isSphereNet_crossPolytopeNet_repaired {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    let m : ℝ := ((d : ℝ) - 1) * (min n (d / 2) : ℕ)
    IsSphereNet (crossPolytopeNet d (by omega) hn) (Real.sqrt (2 / (1 + (n : ℝ) ^ 2 / m))) := by
  intro m
  have hd1 : 1 ≤ d := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hm_pos : 0 < m := by
    have hmin_r : (1 : ℝ) ≤ (min n (d / 2) : ℕ) := Nat.one_le_cast.mpr (le_min hn (by omega))
    dsimp [m]; positivity
  have hia := (isInnerApprox_crossPolytopeNet hd hn).1
  have hsph := (isSphereNet_of_isInnerApprox (crossPolytopeNet_subset_sphere hd1 hn) hia).2
  have heq : 2 * (1 - (1 / (1 + (Real.sqrt (1 + m / (n : ℝ) ^ 2) - 1))) ^ 2) =
      2 / (1 + (n : ℝ) ^ 2 / m) := by
    rw [add_sub_cancel, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hm_pos.ne']; ring
  dsimp only [m] at heq; rw [← heq]; exact hsph

/-- Paper's Eq. (C5) holds verbatim whenever `d ≤ 5 ∨ n ≤ 2` (`2 ≤ d, 1 ≤ n`). -/
theorem homotheticDist_crossPolytopeNet_ge_of_le_five_or_le_two {d n : ℕ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) (hcase : d ≤ 5 ∨ n ≤ 2) :
    (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 2 * ((d : ℝ) - 1)) ≤
      homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (crossPolytopeNet d (by omega) hn) := by
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdsub : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hle : ((min n (d / 2) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : min n (d / 2) ≤ 2)
  have hm : ((d : ℝ) - 1) * (min n (d / 2) : ℕ) ≤ 2 * ((d : ℝ) - 1) := by nlinarith
  have hden : (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 2 * ((d : ℝ) - 1)) ≤
      (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + ((d : ℝ) - 1) * (min n (d / 2) : ℕ)) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) ?_ (Real.sqrt_le_sqrt (by linarith))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmin_pos : 1 ≤ min n (d / 2) := le_min hn (by omega)
    have hmin_r : (1 : ℝ) ≤ (min n (d / 2) : ℕ) := Nat.one_le_cast.mpr hmin_pos
    exact Real.sqrt_pos.mpr (by positivity)
  exact hden.trans (repaired_homotheticDist_crossPolytopeNet_ge hd hn)

/-- Paper's Eq. (C6) holds verbatim whenever `d ≤ 5 ∨ n ≤ 2` (`2 ≤ d, 1 ≤ n`). -/
theorem isSphereNet_crossPolytopeNet_of_le_five_or_le_two {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hcase : d ≤ 5 ∨ n ≤ 2) :
    IsSphereNet (crossPolytopeNet d (by omega) hn)
      (Real.sqrt (2 / (1 + (n : ℝ) ^ 2 / (2 * ((d : ℝ) - 1))))) := by
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let m : ℝ := ((d : ℝ) - 1) * (min n (d / 2) : ℕ)
  have hle : ((min n (d / 2) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : min n (d / 2) ≤ 2)
  have hm : m ≤ 2 * ((d : ℝ) - 1) := by dsimp [m]; nlinarith
  have hm_pos : 0 < m := by
    have hmin_pos : 1 ≤ min n (d / 2) := le_min hn (by omega)
    have hmin_r : (1 : ℝ) ≤ (min n (d / 2) : ℕ) := Nat.one_le_cast.mpr hmin_pos
    dsimp [m]; positivity
  have hrad : Real.sqrt (2 / (1 + (n : ℝ) ^ 2 / m)) ≤
      Real.sqrt (2 / (1 + (n : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)))) :=
    Real.sqrt_le_sqrt <| div_le_div_of_nonneg_left (by norm_num) (by positivity) <|
      add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hm) 1
  have hrep := isSphereNet_crossPolytopeNet_repaired hd hn
  rw [isSphereNet_iff]
  refine ⟨Real.sqrt_pos.mpr (by positivity), hrep.subset_sphere, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hrep.exists_dist_le hx
  exact ⟨y, hy, hxy.trans hrad⟩

/-- Every vertex in `crossPolytopeNet d hd hn` has at most `n` nonzero coordinates, giving the
universal upper bound `homotheticDist (closedBall 0 1) (crossPolytopeNet d hd hn) ≤ √(n / d)`. -/
theorem homotheticDist_crossPolytopeNet_le_sqrt_div {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (crossPolytopeNet d hd hn) ≤
      Real.sqrt ((n : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_d_sq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt d)
  have hv₀_norm : ‖v₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simp [v₀, Real.norm_eq_abs, hsqrt_d_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hd_pos.ne']
  have hv₀_mem : v₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_closedBall_zero_iff.mpr hv₀_norm.le
  have hdim : d - 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hvert : ∀ u ∈ crossPolytopeNet d hd hn, ⟪u, v₀⟫_ℝ ≤ Real.sqrt ((n : ℝ) / (d : ℝ)) := by
    intro u hu
    rw [crossPolytopeNet_def, mem_edgewiseProjectedNet_iff] at hu
    obtain ⟨_, ⟨σ, rfl⟩, χ, k, rfl⟩ := hu
    obtain ⟨χ', k', hp_eq_pt⟩ :=
      edgewiseSubsimplex_castSimplex_point_exists hdim (crossFacetSimplex hd σ) hn χ k
    let p := ((castSimplex hdim (crossFacetSimplex hd σ)).edgewiseSubsimplex hn χ).points k
    change ⟪‖p‖⁻¹ • p, v₀⟫_ℝ ≤ Real.sqrt ((n : ℝ) / (d : ℝ))
    have hu_sph : ‖‖p‖⁻¹ • p‖ = 1 := mem_sphere_zero_iff_norm.mp <|
      crossPolytopeNet_subset_sphere hd hn (by
        rw [crossPolytopeNet_def, mem_edgewiseProjectedNet_iff]; exact ⟨_, ⟨σ, rfl⟩, χ, k, rfl⟩)
    let z := gridKuhnVertex (Affine.Simplex.isGridKuhnSimplex_of_colorScheme χ') k'
    let w (i : Fin d) : ℤ :=
      kuhnBarycentricWeight (d - 1) n z.1 ((finCongr (Nat.sub_add_cancel hd)).symm i)
    have hp_eq : p = ∑ i : Fin d, ((w i : ℝ) / (n : ℝ)) • crossVertex i (σ i) := by
      rw [show p = ((crossFacetSimplex hd σ).edgewiseSubsimplex hn χ').points k' from hp_eq_pt,
        Affine.Simplex.edgewiseSubsimplex_points,
        (crossFacetSimplex hd σ).affineCombination_univ_eq_sum_smul (sum_kuhnToSimplex hn z),
        ← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hd)).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kuhnToSimplex_apply, crossFacetSimplex_points]; congr 2
    have hw_nn (i : Fin d) : 0 ≤ w i := kuhnBarycentricWeight_nonneg z _
    have hw_sum : ∑ i : Fin d, w i = (n : ℤ) := by
      rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hd))]
      exact sum_kuhnBarycentricWeight (d - 1) n z.1
    let T : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (‖p‖⁻¹ • p) i ≠ 0
    have hT_card : T.card ≤ n := by
      have hpos (i : Fin d) (hi : i ∈ T) : (1 : ℤ) ≤ w i := by
        have hnz : (‖p‖⁻¹ • p) i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hp_i : p i = ((w i : ℝ) / (n : ℝ)) * signVal (σ i) := by
          have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hp_eq
          simpa [Finset.sum_apply, PiLp.smul_apply, crossVertex_apply, smul_eq_mul] using
            this
        have hwi0 : w i ≠ 0 := fun h0 ↦ by
          apply hnz; rw [PiLp.smul_apply, hp_i, h0]; simp
        exact lt_of_le_of_ne (hw_nn i) hwi0.symm
      have hle_int : (T.card : ℤ) ≤ (n : ℤ) := calc
        (T.card : ℤ) = ∑ _i ∈ T, (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ T, w i := Finset.sum_le_sum hpos
        _ ≤ ∑ i : Fin d, w i := Finset.sum_le_univ_sum_of_nonneg hw_nn
        _ = (n : ℤ) := hw_sum
      exact_mod_cast hle_int
    have hinner : ⟪‖p‖⁻¹ • p, v₀⟫_ℝ = ∑ i ∈ T, (‖p‖⁻¹ • p) i * (1 / Real.sqrt d) := by
      rw [PiLp.inner_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin d ↦ (‖p‖⁻¹ • p) i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ (‖p‖⁻¹ • p) i ≠ 0),
          ⟪(‖p‖⁻¹ • p) i, v₀ i⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have heq := not_not.mp (Finset.mem_filter.mp hi).2
          simp [heq]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [v₀, mul_comm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
      (fun i ↦ (‖p‖⁻¹ • p) i) (fun _ ↦ (1 / Real.sqrt d : ℝ))
    have hnormT : ∑ i ∈ T, ((‖p‖⁻¹ • p) i) ^ 2 ≤ 1 := by
      calc ∑ i ∈ T, ((‖p‖⁻¹ • p) i) ^ 2
          ≤ ∑ i : Fin d, ((‖p‖⁻¹ • p) i) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = ‖‖p‖⁻¹ • p‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ = 1 := by rw [hu_sph, one_pow]
    have hsq : ⟪‖p‖⁻¹ • p, v₀⟫_ℝ ^ 2 ≤ (n : ℝ) / (d : ℝ) := by
      rw [hinner]
      calc (∑ i ∈ T, (‖p‖⁻¹ • p) i * (1 / Real.sqrt d)) ^ 2
          ≤ (∑ i ∈ T, ((‖p‖⁻¹ • p) i) ^ 2) * (∑ _i ∈ T, (1 / Real.sqrt d : ℝ) ^ 2) := hcs
        _ ≤ 1 * (∑ _i ∈ T, (1 / Real.sqrt d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hnormT (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (T.card : ℝ) / (d : ℝ) := by
            simp [hsqrt_d_sq, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (n : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hT_card) hd_pos.le
    exact Real.le_sqrt_of_sq_le hsq
  have hhull : ∀ z ∈ convexHull ℝ (crossPolytopeNet d hd hn),
      ⟪z, v₀⟫_ℝ ≤ Real.sqrt ((n : ℝ) / (d : ℝ)) :=
    convexHull_min (t := {z | ⟪z, v₀⟫_ℝ ≤ Real.sqrt ((n : ℝ) / (d : ℝ))}) hvert
      fun x hx y hy a b ha0 hb0 hab ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        calc a * ⟪x, v₀⟫_ℝ + b * ⟪y, v₀⟫_ℝ
            ≤ a * Real.sqrt ((n : ℝ) / (d : ℝ)) + b * Real.sqrt ((n : ℝ) / (d : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha0) (mul_le_mul_of_nonneg_left hy hb0)
          _ = (a + b) * Real.sqrt ((n : ℝ) / (d : ℝ)) := by ring
          _ = Real.sqrt ((n : ℝ) / (d : ℝ)) := by rw [hab, one_mul]
  rw [homotheticDist_def]
  refine Real.sSup_le (fun η ⟨_, hs⟩ ↦ ?_) (Real.sqrt_nonneg _)
  have hmem := hhull (η • v₀) (hs (Set.smul_mem_smul_set hv₀_mem))
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one] at hmem
  exact hmem

/-- Counterexample to Appendix C.3 Eq. (C5) (line 1332): at `d = 8, n = 3`,
`homotheticDist (closedBall 0 1) (crossPolytopeNet 8 _ 3) ≤ √(3 / 8) < 3 / √(3² + 2(8 - 1))`. -/
theorem exists_errata_crossPolytopeNet_homotheticDist_lt :
    homotheticDist (closedBall (0 : EuclideanSpace ℝ (Fin 8)) 1)
        (crossPolytopeNet 8 (by decide : 1 ≤ 8) (by decide : 1 ≤ 3)) <
      (3 : ℝ) / Real.sqrt ((3 : ℝ) ^ 2 + 2 * ((8 : ℝ) - 1)) := by
  refine (homotheticDist_crossPolytopeNet_le_sqrt_div (by decide) (by decide)).trans_lt ?_
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### 3. Polynomial scaling comparison (Eq. (C7)) and explicit separable pure-state `ε`-nets -/

private lemma choose_add_le_pow_div_factorial (N r : ℕ) :
    ((N + r).choose r : ℝ) ≤ ((N + r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < r.factorial)]
  exact_mod_cast (by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial _ _)]
    exact Nat.descFactorial_le_pow _ _)

private lemma crossPolytopeNet_rad_lt {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    let mMax : ℕ := if d ≤ 5 then 2 else d / 2
    let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
    let n : ℕ := Nat.floor (C / r) + 1
    Real.sqrt (2 / (1 + (n : ℝ) ^ 2 / (((d : ℝ) - 1) * (min n (d / 2) : ℕ)))) < r := by
  intro mMax C n
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmin_pos : (0 : ℝ) < (min n (d / 2) : ℕ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < ((d : ℝ) - 1) * (min n (d / 2) : ℕ) := by positivity
  have hm_le : ((d : ℝ) - 1) * (min n (d / 2) : ℕ) ≤ C ^ 2 / 2 := by
    have h2 : ((min n (d / 2) : ℕ) : ℝ) ≤ (mMax : ℝ) :=
      Nat.cast_le.mpr (by dsimp [mMax]; split_ifs <;> omega)
    dsimp [C]; rw [Real.sq_sqrt (by positivity)]; nlinarith
  have h1 : C / (n : ℝ) < r := (div_lt_iff₀ hn_pos).mpr <| by
    have hfl : C / r < (Nat.floor (C / r) : ℝ) + 1 := Nat.lt_floor_add_one (C / r)
    have hnc : (Nat.floor (C / r) : ℝ) + 1 = (n : ℝ) := by dsimp [n]; push_cast; rfl
    rw [hnc] at hfl
    linarith [(div_lt_iff₀ hr).mp hfl]
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt (y := C ^ 2 / (n : ℝ) ^ 2) ?_)
    (lt_of_eq_of_lt ?_ h1)
  · rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos)]
    calc 2 * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 / (((d : ℝ) - 1) * (min n (d / 2) : ℕ))) *
          (2 * (((d : ℝ) - 1) * (min n (d / 2) : ℕ))) := by
          field_simp [hdm1_pos.ne', hmin_pos.ne']
      _ ≤ ((n : ℝ) ^ 2 / (((d : ℝ) - 1) * (min n (d / 2) : ℕ))) * C ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (1 + (n : ℝ) ^ 2 / (((d : ℝ) - 1) * (min n (d / 2) : ℕ))) * C ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C)
      _ = C ^ 2 * (1 + (n : ℝ) ^ 2 / (((d : ℝ) - 1) * (min n (d / 2) : ℕ))) := by ring
  · rw [Real.sqrt_div (sq_nonneg C), Real.sqrt_sq hC_nn, Real.sqrt_sq hn_pos.le]

/-- Explicit polynomial cardinality bound `O(ε ^ (-(d - 1)))` matching Eq. (C7): for every `d ≥ 2`
and `0 < ε`, choosing `n = ⌊C_d / ε⌋ + 1` makes `crossPolytopeNet d hd hn` a sphere `ε`-net with
cardinality at most `2^d / (d - 1)! * (C_d / ε + d) ^ (d - 1)`. -/
theorem exists_crossPolytopeNet_isSphereNet_ncard_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    let mMax : ℕ := if d ≤ 5 then 2 else d / 2
    let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
    ∃ (n : ℕ) (hn : 1 ≤ n),
      IsSphereNet (crossPolytopeNet d (by omega) hn) ε ∧
        (Set.ncard (crossPolytopeNet d (by omega) hn) : ℝ) ≤
          (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * (C / ε + (d : ℝ)) ^ (d - 1) := by
  intro mMax C
  let n : ℕ := Nat.floor (C / ε) + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hrep := isSphereNet_crossPolytopeNet_repaired hd hn
  have hrad_le := crossPolytopeNet_rad_lt hd hε
  have hnet : IsSphereNet (crossPolytopeNet d (by omega) hn) ε :=
    isSphereNet_iff.mpr ⟨hε, hrep.subset_sphere, fun x hx ↦
      let ⟨y, hy, hxy⟩ := hrep.exists_dist_le hx
      ⟨y, hy, hxy.trans hrad_le.le⟩⟩
  have hnc_le : ((n + (d - 1) : ℕ) : ℝ) ≤ C / ε + (d : ℝ) := by
    have hfl : (Nat.floor (C / ε) : ℝ) ≤ C / ε :=
      Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hε.le)
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hcard : (Set.ncard (crossPolytopeNet d (by omega) hn) : ℝ) ≤
      (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * (C / ε + (d : ℝ)) ^ (d - 1) :=
    calc (Set.ncard (crossPolytopeNet d (by omega) hn) : ℝ)
        ≤ (2 : ℝ) ^ d * ((n + (d - 1)).choose (d - 1) : ℝ) := by
          exact_mod_cast ncard_crossPolytopeNet_le (by omega) hn
      _ ≤ (2 : ℝ) ^ d * (((n + (d - 1) : ℕ) : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (choose_add_le_pow_div_factorial n (d - 1)) (by positivity)
      _ = (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * ((n + (d - 1) : ℕ) : ℝ) ^ (d - 1) := by ring
      _ ≤ (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * (C / ε + (d : ℝ)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnc_le _) (by positivity)
  exact ⟨n, hn, hnet, hcard⟩

/-- Strict asymptotic superiority over Proposition 10: for every `d ≥ 2`, the explicit
cross-polytope sphere `ε`-net cardinality divided by `(1 + 2 / ε)^d` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_crossPolytopeNet_card_div_implicit {d : ℕ} (hd : 2 ≤ d) :
    let mMax : ℕ := if d ≤ 5 then 2 else d / 2
    let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
    Tendsto (fun ε : ℝ ↦
        (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) / (1 + 2 / ε) ^ d)
      (𝓝[>] 0) (𝓝 0) := by
  intro mMax C
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  let K : ℝ := (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * (C + (d : ℝ)) ^ (d - 1) / (2 : ℝ) ^ d
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) / (1 + 2 / ε) ^ d ∧
        (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) / (1 + 2 / ε) ^ d ≤
          K * ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε ⟨hε0, hε1⟩
    have hch := choose_add_le_pow_div_factorial (Nat.floor (C / ε) + 1) (d - 1)
    have hnum_le : ((Nat.floor (C / ε) + 1 + (d - 1) : ℕ) : ℝ) ≤ (C + (d : ℝ)) / ε := by
      have hfl : (Nat.floor (C / ε) : ℝ) ≤ C / ε := Nat.floor_le (div_nonneg hC_nn hε0.le)
      have hle_d : (d : ℝ) ≤ (d : ℝ) / ε := le_div_self (by positivity) hε0 hε1.le
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]
      linarith [show C / ε + (d : ℝ) / ε = (C + (d : ℝ)) / ε by ring]
    have hden_ge : (2 / ε) ^ d ≤ (1 + 2 / ε) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have htop : (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) ≤
        (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * ((C + (d : ℝ)) / ε) ^ (d - 1) := by
      calc (2 : ℝ) ^ d * ((Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ)
          ≤ (2 : ℝ) ^ d * (((Nat.floor (C / ε) + 1 + (d - 1) : ℕ) : ℝ) ^ (d - 1) /
              ((d - 1).factorial : ℝ)) := mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) *
              ((Nat.floor (C / ε) + 1 + (d - 1) : ℕ) : ℝ) ^ (d - 1) := by ring
        _ ≤ (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * ((C + (d : ℝ)) / ε) ^ (d - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnum_le _) (by positivity)
    refine ⟨by positivity, ?_⟩
    calc (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) / (1 + 2 / ε) ^ d
        ≤ ((2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * ((C + (d : ℝ)) / ε) ^ (d - 1)) /
            (2 / ε) ^ d := div_le_div₀ (by positivity) htop (by positivity) hden_ge
      _ = K * ε := by
          have hpow : (2 / ε) ^ d = (2 / ε) * (2 / ε) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          rw [hpow, div_pow, div_pow]; dsimp [K]; rw [h2pow]; field_simp [hε0.ne']
  have hlim : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Exact Eq. (C7) leading constant for `2 ≤ d ≤ 5`: as `ε → 0⁺`,
`2^d * \binom{n(ε) + d - 1}{d - 1} * ε ^ (d - 1) → (2 / (d - 1)!) * (4 * √(d - 1)) ^ (d - 1)`. -/
theorem tendsto_crossPolytopeNet_leading_const_of_le_five {d : ℕ} (hd : 2 ≤ d) (hd5 : d ≤ 5) :
    let mMax : ℕ := if d ≤ 5 then 2 else d / 2
    let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
    Tendsto (fun ε : ℝ ↦
        (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) * ε ^ (d - 1))
      (𝓝[>] 0)
      (𝓝 ((2 : ℝ) / ((d - 1).factorial : ℝ) * (4 * Real.sqrt ((d : ℝ) - 1)) ^ (d - 1))) := by
  intro mMax C
  have hd2_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hC_eq : C = 2 * Real.sqrt ((d : ℝ) - 1) := by
    dsimp [C, mMax]
    rw [ite_eq_left hd5, Nat.cast_ofNat,
      show 2 * ((d : ℝ) - 1) * 2 = 2 ^ 2 * ((d : ℝ) - 1) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hterm : ∀ j : ℕ,
      Tendsto (fun ε : ℝ ↦ ((Nat.floor (C / ε) + 1 + j : ℕ) : ℝ) * ε) (𝓝[>] 0) (𝓝 C) := by
    intro j
    have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C ≤ ((Nat.floor (C / ε) + 1 + j : ℕ) : ℝ) * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hc : C ≤ ((Nat.floor (C / ε) : ℝ) + 1) * ε :=
        le_of_lt ((div_lt_iff₀ hε').mp (Nat.lt_floor_add_one (C / ε)))
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hhigh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((Nat.floor (C / ε) + 1 + j : ℕ) : ℝ) * ε ≤ C + ((j : ℝ) + 1) * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hc : (Nat.floor (C / ε) : ℝ) * ε ≤ C :=
        (le_div_iff₀ hε').mp (Nat.floor_le (div_nonneg hC_pos.le hε'.le))
      push_cast; nlinarith
    have hlim_hi : Tendsto (fun ε : ℝ ↦ C + ((j : ℝ) + 1) * ε) (𝓝[>] 0) (𝓝 C) := by
      simpa using (tendsto_const_nhds (x := C)).add
        ((tendsto_const_nhds (x := (j : ℝ) + 1)).mul
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlow hhigh
  have hdesc_eq (N r : ℕ) : (N + r).descFactorial r = ∏ i ∈ Finset.range r, (N + (i + 1)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show N + (r + 1) = (N + r).succ by rfl, Nat.succ_descFactorial_succ, ih,
        Finset.prod_range_succ, mul_comm]; ring
  have hprod_aux (k : ℕ) : Tendsto (fun ε : ℝ ↦
      ∏ i ∈ Finset.range k, ((Nat.floor (C / ε) + 1 + (i + 1) : ℕ) : ℝ) * ε)
      (𝓝[>] 0) (𝓝 (C ^ k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa only [Finset.prod_range_succ, pow_succ] using ih.mul (hterm (k + 1))
  have hrew : (fun ε : ℝ ↦
      (2 ^ d * (Nat.floor (C / ε) + 1 + (d - 1)).choose (d - 1) : ℝ) * ε ^ (d - 1)) =
      fun ε : ℝ ↦ (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) *
        ∏ i ∈ Finset.range (d - 1), ((Nat.floor (C / ε) + 1 + (i + 1) : ℕ) : ℝ) * ε := by
    funext ε
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial _ _) (by positivity),
      hdesc_eq (Nat.floor (C / ε) + 1) (d - 1), Nat.cast_prod]
    ring
  rw [hrew]
  have hconst_lim :
      (2 : ℝ) ^ d / ((d - 1).factorial : ℝ) * C ^ (d - 1) =
        (2 : ℝ) / ((d - 1).factorial : ℝ) * (4 * Real.sqrt ((d : ℝ) - 1)) ^ (d - 1) := by
    rw [hC_eq, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, mul_pow, ← pow_mul, mul_comm 2 (d - 1),
      show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']]
    ring
  rw [← hconst_lim]
  exact tendsto_const_nhds.mul (hprod_aux (d - 1))

private def blockRealEquivFin (β : Type*) [Fintype β] :
    (β → ℂ) ≃ EuclideanSpace ℝ (Fin (2 * Fintype.card β)) :=
  let e : β × Bool ≃ Fin (2 * Fintype.card β) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, mul_comm])
  let toVec : (β → ℂ) ≃ (β × Bool → ℝ) :=
    ⟨fun φ p ↦ if p.2 then (φ p.1).im else (φ p.1).re,
      fun v y ↦ ⟨v (y, false), v (y, true)⟩,
      fun _ ↦ funext fun _ ↦ Complex.ext rfl rfl,
      fun _ ↦ funext fun ⟨_, b⟩ ↦ by cases b <;> rfl⟩
  toVec.trans ((Equiv.piCongrLeft' (fun _ ↦ ℝ) e).trans
    (WithLp.equiv 2 (Fin (2 * Fintype.card β) → ℝ)).symm)

private lemma norm_sq_blockRealEquivFin {β : Type*} [Fintype β] (φ : β → ℂ) :
    ‖blockRealEquivFin β φ‖ ^ 2 = ∑ y : β, ‖φ y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let e : β × Bool ≃ Fin (2 * Fintype.card β) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, mul_comm])
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (blockRealEquivFin β φ) (e (y, false)) = (φ y).re := by simp [blockRealEquivFin, e]
  have h2 : (blockRealEquivFin β φ) (e (y, true)) = (φ y).im := by simp [blockRealEquivFin, e]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h1, h2]; ring

private lemma blockRealEquivFin_symm_sub {β : Type*} [Fintype β]
    (v w : EuclideanSpace ℝ (Fin (2 * Fintype.card β))) :
    (blockRealEquivFin β).symm v - (blockRealEquivFin β).symm w =
      (blockRealEquivFin β).symm (v - w) := by
  funext y; apply Complex.ext <;> simp [blockRealEquivFin]

/-- Explicit finite sphere `r`-net on the complex unit sphere in `β → ℂ` (`[Nonempty β]`),
constructed deterministically by cross-polytope edgewise subdivision of resolution
`n = ⌊C_d / r⌋ + 1` lifted via `blockRealEquivFin β`. -/
def explicitBlockSphereNet (β : Type*) [Fintype β] [Nonempty β] (r : ℝ) : Finset (β → ℂ) :=
  let d : ℕ := 2 * Fintype.card β
  have hd1 : 1 ≤ d := by have := Fintype.card_pos (α := β); dsimp [d]; omega
  let mMax : ℕ := if d ≤ 5 then 2 else d / 2
  let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
  let n : ℕ := Nat.floor (C / r) + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  (finite_crossPolytopeNet hd1 hn).toFinset.image (blockRealEquivFin β).symm

/-- Explicit finite `k`-separable pure-state `ε`-net `S ⊆ kSeparablePureStates α k` built from
`explicitBlockSphereNet` on every subsystem block `B` of every `k`-partition `P`. -/
def explicitSeparablePureNet {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    [∀ i, Fintype (α i)] (k : ℕ) (ε : ℝ) : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  by
    classical
    exact if h : ∀ i : ι, Nonempty (α i) then
      let δ (P : Finpartition (Finset.univ : Finset ι)) : ℝ :=
        ε / (Real.sqrt 2 * max 1 (P.parts.card : ℝ))
      (Finset.univ.filter (k ≤ ·.parts.card)).biUnion fun P ↦
        (Fintype.piFinset fun B : P.parts ↦
          @explicitBlockSphereNet (∀ j : B.1, α j) _ ⟨fun j ↦ (h j.1).some⟩ (δ P)).image
          fun φ ↦ pureProjector fun x : ∀ i, α i ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1)
    else ∅

/-- Every vector in `explicitBlockSphereNet β r` (`r > 0`) is `ℓ²`-normalized and gives an
`r`-covering of the complex unit sphere in `β → ℂ`. -/
theorem explicitBlockSphereNet_spec {β : Type*} [Fintype β] [Nonempty β] {r : ℝ} (hr : 0 < r) :
    (∀ φ ∈ explicitBlockSphereNet β r, ∑ y : β, ‖φ y‖ ^ 2 = 1) ∧
      ∀ φ : β → ℂ, (∑ y : β, ‖φ y‖ ^ 2 = 1) →
        ∃ φ' ∈ explicitBlockSphereNet β r, Real.sqrt (∑ y : β, ‖φ y - φ' y‖ ^ 2) ≤ r := by
  let d : ℕ := 2 * Fintype.card β
  have hd2 : 2 ≤ d := by have := Fintype.card_pos (α := β); dsimp [d]; omega
  let mMax : ℕ := if d ≤ 5 then 2 else d / 2
  let C : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) * (mMax : ℝ))
  let n : ℕ := Nat.floor (C / r) + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hrep := isSphereNet_crossPolytopeNet_repaired hd2 hn
  have hrad_le := crossPolytopeNet_rad_lt hd2 hr
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hφ
    rw [← norm_sq_blockRealEquivFin, Equiv.apply_symm_apply,
      mem_sphere_zero_iff_norm.mp (crossPolytopeNet_subset_sphere (by omega) hn
        ((finite_crossPolytopeNet (by omega) hn).mem_toFinset.mp hv)), one_pow]
  · obtain ⟨w, hw, hdist⟩ := hrep.exists_dist_le <| mem_sphere_zero_iff_norm.mpr <| by
      nlinarith [norm_nonneg (blockRealEquivFin β φ), norm_sq_blockRealEquivFin φ, hφ]
    refine ⟨(blockRealEquivFin β).symm w,
      Finset.mem_image.mpr ⟨w, (finite_crossPolytopeNet (by omega) hn).mem_toFinset.mpr hw, rfl⟩,
      ?_⟩
    have hnorm_eq : Real.sqrt (∑ y : β, ‖φ y - (blockRealEquivFin β).symm w y‖ ^ 2) =
        ‖blockRealEquivFin β φ - w‖ := by
      have hsub0 : φ - (blockRealEquivFin β).symm w =
          (blockRealEquivFin β).symm (blockRealEquivFin β φ - w) := by
        rw [← blockRealEquivFin_symm_sub, Equiv.symm_apply_apply]
      have hsub (y : β) : φ y - (blockRealEquivFin β).symm w y =
          (blockRealEquivFin β).symm (blockRealEquivFin β φ - w) y := congr_fun hsub0 y
      simp_rw [hsub]
      rw [← norm_sq_blockRealEquivFin, Equiv.apply_symm_apply, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    exact hdist.trans hrad_le.le

/-- `explicitSeparablePureNet α k ε` is a finite `k`-separable pure-state `ε`-net for every
`ε > 0`. -/
theorem isSeparablePureNet_explicitSeparablePureNet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsSeparablePureNet α k ε
      (explicitSeparablePureNet α k ε : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) := by
  classical
  by_cases hne : ∀ i : ι, Nonempty (α i)
  · let δ (P : Finpartition (Finset.univ : Finset ι)) : ℝ :=
      ε / (Real.sqrt 2 * max 1 (P.parts.card : ℝ))
    have hδ_pos (P : Finpartition (Finset.univ : Finset ι)) : 0 < δ P := by dsimp [δ]; positivity
    have hδ_bound (P : Finpartition (Finset.univ : Finset ι)) :
        (P.parts.card : ℝ) * (Real.sqrt 2 * δ P) ≤ ε :=
      (show (P.parts.card : ℝ) * (Real.sqrt 2 * δ P) =
          ((P.parts.card : ℝ) / max 1 (P.parts.card : ℝ)) * ε by
        have := Real.sqrt_pos.mpr zero_lt_two; dsimp [δ]; field_simp) ▸
        mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (le_max_right 1 _))
    let N (P : Finpartition (Finset.univ : Finset ι)) (B : P.parts) :
        Finset ((∀ j : B.1, α j) → ℂ) :=
      @explicitBlockSphereNet (∀ j : B.1, α j) _ ⟨fun j ↦ (hne j.1).some⟩ (δ P)
    have hN_unit (P : Finpartition (Finset.univ : Finset ι)) (B : P.parts) :
        ∀ φ ∈ N P B, ∑ y, ‖φ y‖ ^ 2 = 1 :=
      (@explicitBlockSphereNet_spec (∀ j : B.1, α j) _ ⟨fun j ↦ (hne j.1).some⟩ (δ P)
        (hδ_pos P)).1
    have hN_cov (P : Finpartition (Finset.univ : Finset ι)) (B : P.parts) :
        ∀ φ : (∀ j : B.1, α j) → ℂ, (∑ y, ‖φ y‖ ^ 2 = 1) →
          ∃ φ' ∈ N P B, Real.sqrt (∑ y, ‖φ y - φ' y‖ ^ 2) ≤ δ P :=
      (@explicitBlockSphereNet_spec (∀ j : B.1, α j) _ ⟨fun j ↦ (hne j.1).some⟩ (δ P)
        (hδ_pos P)).2
    have hnet : explicitSeparablePureNet α k ε =
        (Finset.univ.filter (k ≤ ·.parts.card)).biUnion fun P ↦
          (Fintype.piFinset fun B : P.parts ↦ N P B).image
            fun φ ↦ pureProjector fun x : ∀ i, α i ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1) := by
      simp [explicitSeparablePureNet, hne, N, δ]
    rw [isSeparablePureNet_iff]
    refine ⟨hε, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
    · rw [hnet] at hρ
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop, Finset.mem_image,
        Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      obtain ⟨P, hkP, φ, hφ_mem, rfl⟩ := hρ
      exact mem_kSeparablePureStates_iff.mpr (isKSeparablePure_iff.mpr ⟨P, _, hkP,
        isPartitionProductVec_iff.mpr ⟨φ, fun B ↦ hN_unit P B _ (hφ_mem B), fun _ ↦ rfl⟩, rfl⟩)
    · obtain ⟨P, ψ, hkP, hψ, rfl⟩ := isKSeparablePure_iff.mp (mem_kSeparablePureStates_iff.mp hρ)
      obtain ⟨φ, hφ_norm, hφ_eq⟩ := isPartitionProductVec_iff.mp hψ
      choose φ' hφ'_m hφ'_d using fun B : P.parts ↦ hN_cov P B (φ B) (hφ_norm B)
      refine ⟨pureProjector fun x : ∀ i, α i ↦ ∏ B : P.parts, φ' B (fun i ↦ x i.1), ?_, ?_⟩
      · rw [hnet]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hkP⟩, Finset.mem_image.mpr ⟨φ', Fintype.mem_piFinset.mpr hφ'_m, rfl⟩⟩)
      · let e : (∀ B : P.parts, ∀ i : B.1, α i) ≃ ∀ i : ι, α i :=
          ⟨fun y i ↦ y ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
            ⟨i, P.mem_part (Finset.mem_univ i)⟩, fun x _ i ↦ x i.1,
           fun _ ↦ by funext ⟨_, hB⟩ ⟨_, hi⟩; have := P.part_eq_of_mem hB hi; subst this; rfl,
           fun _ ↦ rfl⟩
        have hre (M : Matrix _ _ ℂ) : ‖Matrix.reindex e e M‖ = ‖M‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.reindex_apply,
              Matrix.submatrix_apply]
            exact Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        have hpp (f : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ) :
            pureProjector (fun x : ∀ i, α i ↦ ∏ B : P.parts, f B (fun i ↦ x i.1)) =
              Matrix.reindex e e (Matrix.piKronecker fun B : P.parts ↦ pureProjector (f B)) := by
          ext x y; simp only [pureProjector_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.piKronecker_apply, star_prod, Finset.prod_mul_distrib]; rfl
        rw [show ψ = fun x ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1) from funext hφ_eq, hpp φ,
          hpp φ', show ∀ M₁ M₂ : Matrix _ _ ℂ, Matrix.reindex e e M₁ - Matrix.reindex e e M₂ =
            Matrix.reindex e e (M₁ - M₂) from fun _ _ ↦ rfl, hre]
        exact (norm_piKronecker_sub_le _ _ (fun B ↦ by rw [frobenius_norm_pureProjector, hφ_norm B])
          (fun B ↦ by rw [frobenius_norm_pureProjector, hN_unit P B _ (hφ'_m B)])).trans <|
          (Finset.sum_le_sum fun B _ ↦ (norm_pureProjector_sub_le (hφ_norm B)
            (hN_unit P B _ (hφ'_m B))).trans
            (mul_le_mul_of_nonneg_left (hφ'_d B) (Real.sqrt_nonneg 2))).trans
            (by simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe] using hδ_bound P)
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hks : kSeparablePureStates α k = ∅ := by
      ext ρ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hρ
      obtain ⟨P, ψ, _, hψ, _⟩ := isKSeparablePure_iff.mp (mem_kSeparablePureStates_iff.mp hρ)
      obtain ⟨φ, hφ_norm, _⟩ := isPartitionProductVec_iff.mp hψ
      let B₀ : P.parts := ⟨P.part i₀, P.part_mem.mpr (Finset.mem_univ i₀)⟩
      have hemp : IsEmpty (∀ j : B₀.1, α j) :=
        ⟨fun f ↦ hi₀.false (f ⟨i₀, P.mem_part (Finset.mem_univ i₀)⟩)⟩
      have h0 := hφ_norm B₀
      simp at h0
    have hemp_net : explicitSeparablePureNet α k ε = ∅ := by
      simp [explicitSeparablePureNet, show ¬ ∀ i : ι, Nonempty (α i) from fun h ↦
        hi₀.false (h i₀).some]
    rw [isSeparablePureNet_iff, hemp_net]
    exact ⟨hε, by simp, fun ρ hρ ↦ absurd hρ (by rw [hks]; exact Set.notMem_empty _)⟩

end CrossPolytopeExample

end Papers.arxiv_2507_17435
