module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import PaperLib.Combinatorics.Polymatroid.ExteriorMaximal
public import PaperLib.Combinatorics.Polymatroid.NaturalDual
public import Mathlib.Data.ENat.Basic

/-!
# Core Definitions and Slice Infrastructure for `arxiv-2509.22142`

Core polymatroid definitions, slice projections, cut invariants, flats, hyperplanes of fixed
corank, and polymatroid circuits for the formalization of Guan–Jin–Ma–Yang (`arXiv:2509.22142`).

## Main declarations

- `polyMinCoord`, `polyMaxCoord`, `polyCoordRange`, `toPolymatroidOfIsNonneg`,
  `eraseSlicePolymatroid`, `eraseSlicePolymatroid_rk_of_subset`,
  `coeff_succ_exteriorPoly_toBasePolymatroid`: coordinate ranges and projected coordinate slices
  on classical `Polymatroid α`, together with Proposition `\ref{rank function of Pj}` and Lemma
  `\ref{deletion-contraction-IX}`.
- `excess`, `eRCut`, `rCut`, `eRPrimeCut`, `rPrimeCut`: the excess `g(P)` and extended/natural
  cut invariants `r_k(P)` and `r'_k(P)`.
- `IsFlat`, `IsCircuit`, `circuits`, `hyperplanesOfCorank`, `circuitsOfCard`,
  `avoidingHyperplanes`: flats, circuits, `H_j(P)`, `C_j(P)`, and `H^t_j(P)`.

## Source correspondence

In `The_coefficients_of_interior_and_exterior_polynomials.tex`:
- Section 3 preliminaries (`L218–236`, `L249–278`, `L321`), Proposition `\ref{rank function of Pj}`
  (`L225–227`), and Lemma `\ref{deletion-contraction-IX}` (`L239–241`).

## Formalization Notes

None in the definitions collected here; subtraction-free `ℕ` rank comparisons and extended `ℕ∞`
cut values avoid `ℕ`-truncation artifacts when `P.r < k` or `excess P < k`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2509_22142

section CoordinatesAndSlices
variable {α : Type*}

/-- Lower coordinate bound `α_t = P.r - P.rk (P.E \ {t})` for `t` in `P : Polymatroid α`. -/
noncomputable def polyMinCoord (P : Polymatroid α) (t : α) : ℕ := P.r - P.rk (P.E \ {t})

/-- Definitional unfolding of `polyMinCoord`. -/
lemma polyMinCoord_def (P : Polymatroid α) (t : α) :
    polyMinCoord P t = P.r - P.rk (P.E \ {t}) := by rfl

/-- Subtraction-free identity `polyMinCoord P t + P.rk (P.E \ {t}) = P.r`. -/
lemma polyMinCoord_add_rk_sdiff (P : Polymatroid α) (t : α) :
    polyMinCoord P t + P.rk (P.E \ {t}) = P.r := by
  have hle : P.rk (P.E \ {t}) ≤ P.r := P.rk_ground ▸ P.rk_mono Set.sdiff_subset
  rw [polyMinCoord_def]
  omega

/-- Cast of `polyMinCoord P t` to `ℤ` equals `P.toBasePolymatroid.minCoord t`. -/
@[simp, grind =] lemma cast_polyMinCoord_eq_minCoord (P : Polymatroid α) (t : α) :
    (polyMinCoord P t : ℤ) = P.toBasePolymatroid.minCoord t := by
  classical
  have hsub : ((P.finite_ground.toFinset.erase t : Finset α) : Set α) = P.E \ {t} := by
    ext e
    simp
  have hadd := polyMinCoord_add_rk_sdiff P t
  rw [BasePolymatroid.minCoord_eq, Polymatroid.toBasePolymatroid_rk,
    Polymatroid.toBasePolymatroid_rk, Polymatroid.toBasePolymatroid_E,
    Set.Finite.coe_toFinset, P.rk_ground, hsub]
  omega

/-- Upper coordinate bound `β_t = P.rk {t}` for `t` in `P : Polymatroid α`. -/
noncomputable def polyMaxCoord (P : Polymatroid α) (t : α) : ℕ := P.rk {t}

/-- Definitional unfolding of `polyMaxCoord`. -/
lemma polyMaxCoord_def (P : Polymatroid α) (t : α) : polyMaxCoord P t = P.rk {t} := by rfl

/-- Cast of `polyMaxCoord P t` to `ℤ` equals `P.toBasePolymatroid.maxCoord t`. -/
@[simp, grind =] lemma cast_polyMaxCoord_eq_maxCoord (P : Polymatroid α) (t : α) :
    (polyMaxCoord P t : ℤ) = P.toBasePolymatroid.maxCoord t := by
  rw [polyMaxCoord_def, BasePolymatroid.maxCoord_def, Polymatroid.toBasePolymatroid_rk,
    Finset.coe_singleton]

/-- Coordinate range `T_t` of `P.toBasePolymatroid` at `t`. -/
noncomputable def polyCoordRange (P : Polymatroid α) (t : α) : Finset ℤ :=
  P.toBasePolymatroid.coordRange t

/-- Definitional unfolding of `polyCoordRange`. -/
lemma polyCoordRange_def (P : Polymatroid α) (t : α) :
    polyCoordRange P t = P.toBasePolymatroid.coordRange t := by rfl

/-- Membership characterization for `polyCoordRange`. -/
@[simp, grind =] lemma mem_polyCoordRange_iff {P : Polymatroid α} {t : α} {j : ℤ} :
    j ∈ polyCoordRange P t ↔ (polyMinCoord P t : ℤ) ≤ j ∧ j ≤ (polyMaxCoord P t : ℤ) := by
  rw [polyCoordRange_def, BasePolymatroid.mem_coordRange_iff,
    cast_polyMinCoord_eq_minCoord, cast_polyMaxCoord_eq_maxCoord]

/-- Every element in `polyCoordRange P t` is nonnegative. -/
lemma nonneg_of_mem_polyCoordRange {P : Polymatroid α} {t : α} {j : ℤ}
    (hj : j ∈ polyCoordRange P t) : 0 ≤ j := by
  have hmin := (mem_polyCoordRange_iff.mp hj).1
  omega

/-- Whenever `t ∈ P.E`, `polyMinCoord P t ≤ polyMaxCoord P t`. -/
lemma polyMinCoord_le_polyMaxCoord {P : Polymatroid α} {t : α} (ht : t ∈ P.E) :
    polyMinCoord P t ≤ polyMaxCoord P t := by
  have htB : t ∈ P.toBasePolymatroid.E := P.finite_ground.mem_toFinset.mpr ht
  have hle := P.toBasePolymatroid.minCoord_le_maxCoord htB
  rw [← cast_polyMinCoord_eq_minCoord, ← cast_polyMaxCoord_eq_maxCoord] at hle
  omega

/-- Conversion of a nonnegative `BasePolymatroid α` (`hQ : Q.IsNonneg`) to a classical
`Polymatroid α`. -/
noncomputable def toPolymatroidOfIsNonneg (Q : BasePolymatroid α) (hQ : Q.IsNonneg) :
    Polymatroid α :=
  Polymatroid.ofSetRank (Q.E : Set α) Q.E.finite_toSet
    (fun S ↦ (Q.rk (@Finset.filter α (· ∈ S) (Classical.decPred _) Q.E)).toNat)
    (by
      classical
      have hflt : @Finset.filter α (· ∈ (∅ : Set α)) (Classical.decPred _) Q.E = ∅ := by
        ext e
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        simp
      rw [hflt, Q.rk_empty]
      simp)
    (fun X Y hXY _ ↦ by
      classical
      have hsub : @Finset.filter α (· ∈ X) (Classical.decPred _) Q.E ⊆
          @Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E := by
        intro e he
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he ⊢
        exact ⟨he.1, hXY he.2⟩
      have h0 : 0 ≤ Q.rk (@Finset.filter α (· ∈ X) (Classical.decPred _) Q.E) :=
        hQ.rk_nonneg _
      have hm : Q.rk (@Finset.filter α (· ∈ X) (Classical.decPred _) Q.E) ≤
          Q.rk (@Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E) := hQ.rk_mono hsub
      omega)
    (fun X Y _ _ ↦ by
      classical
      have hinter : @Finset.filter α (· ∈ X ∩ Y) (Classical.decPred _) Q.E =
          @Finset.filter α (· ∈ X) (Classical.decPred _) Q.E ∩
            @Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E := by
        ext e
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_inter,
          @Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _), Set.mem_inter_iff]
        tauto
      have hunion : @Finset.filter α (· ∈ X ∪ Y) (Classical.decPred _) Q.E =
          @Finset.filter α (· ∈ X) (Classical.decPred _) Q.E ∪
            @Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E := by
        ext e
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_union,
          @Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _), Set.mem_union]
        tauto
      have hsub := Q.rk_submod (@Finset.filter α (· ∈ X) (Classical.decPred _) Q.E)
        (@Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E)
      have h1 : 0 ≤ Q.rk (@Finset.filter α (· ∈ X ∩ Y) (Classical.decPred _) Q.E) :=
        hQ.rk_nonneg _
      have h2 : 0 ≤ Q.rk (@Finset.filter α (· ∈ X ∪ Y) (Classical.decPred _) Q.E) :=
        hQ.rk_nonneg _
      have h3 : 0 ≤ Q.rk (@Finset.filter α (· ∈ X) (Classical.decPred _) Q.E) :=
        hQ.rk_nonneg _
      have h4 : 0 ≤ Q.rk (@Finset.filter α (· ∈ Y) (Classical.decPred _) Q.E) :=
        hQ.rk_nonneg _
      rw [← hinter, ← hunion] at hsub
      omega)

/-- The ground set of `toPolymatroidOfIsNonneg Q hQ` is `(Q.E : Set α)`. -/
lemma toPolymatroidOfIsNonneg_ground (Q : BasePolymatroid α) (hQ : Q.IsNonneg) :
    (toPolymatroidOfIsNonneg Q hQ).E = (Q.E : Set α) := by rfl

attribute [simp, grind =] toPolymatroidOfIsNonneg_ground

/-- Rank of `toPolymatroidOfIsNonneg Q hQ` on a finset `(X : Set α)`, cast to `ℤ`. -/
@[simp, grind =] lemma cast_toPolymatroidOfIsNonneg_rk_finset (Q : BasePolymatroid α)
    (hQ : Q.IsNonneg) (X : Finset α) :
    ((toPolymatroidOfIsNonneg Q hQ).rk (X : Set α) : ℤ) = Q.rk X := by
  classical
  rw [toPolymatroidOfIsNonneg, Polymatroid.ofSetRank_rk]
  have hflt : @Finset.filter α (· ∈ (X : Set α) ∩ (Q.E : Set α)) (Classical.decPred _) Q.E =
      X ∩ Q.E := by
    ext e
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_inter,
      Set.mem_inter_iff, Finset.mem_coe]
    tauto
  rw [hflt, Q.rk_inter_E]
  exact Int.toNat_of_nonneg (hQ.rk_nonneg X)

/-- Rank of `toPolymatroidOfIsNonneg Q hQ` on a finite subset `I ⊆ (Q.E : Set α)`, cast to `ℤ`. -/
lemma cast_toPolymatroidOfIsNonneg_rk_of_subset (Q : BasePolymatroid α) (hQ : Q.IsNonneg)
    {I : Set α} (hI : I ⊆ (Q.E : Set α)) :
    ((toPolymatroidOfIsNonneg Q hQ).rk I : ℤ) = Q.rk (Q.E.finite_toSet.subset hI).toFinset := by
  have hcoe : ((Q.E.finite_toSet.subset hI).toFinset : Set α) = I :=
    Set.Finite.coe_toFinset _
  conv_lhs => rw [← hcoe]
  exact cast_toPolymatroidOfIsNonneg_rk_finset Q hQ _

/-- Total rank of `toPolymatroidOfIsNonneg Q hQ`, cast to `ℤ`. -/
@[simp, grind =] lemma cast_toPolymatroidOfIsNonneg_r (Q : BasePolymatroid α)
    (hQ : Q.IsNonneg) : ((toPolymatroidOfIsNonneg Q hQ).r : ℤ) = Q.rk Q.E := by
  rw [Polymatroid.r_def, toPolymatroidOfIsNonneg_ground,
    cast_toPolymatroidOfIsNonneg_rk_finset]

/-- Embedding `toPolymatroidOfIsNonneg Q hQ` back into `BasePolymatroid α` recovers `Q`. -/
@[simp] lemma toPolymatroidOfIsNonneg_toBasePolymatroid (Q : BasePolymatroid α)
    (hQ : Q.IsNonneg) : (toPolymatroidOfIsNonneg Q hQ).toBasePolymatroid = Q := by
  refine BasePolymatroid.ext (by ext e; simp) fun X _ ↦ ?_
  rw [Polymatroid.toBasePolymatroid_rk, cast_toPolymatroidOfIsNonneg_rk_finset]

/-- The projected coordinate slice `P̂^t_j` as a classical `Polymatroid α`. -/
noncomputable def eraseSlicePolymatroid (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) : Polymatroid α :=
  toPolymatroidOfIsNonneg
    (P.toBasePolymatroid.eraseSlice (P.finite_ground.mem_toFinset.mpr ht) (j := j)
      (polyCoordRange_def P t ▸ hj))
    (P.toBasePolymatroid_isNonneg.eraseSlice _ (j := j) (polyCoordRange_def P t ▸ hj))

/-- The ground set of `eraseSlicePolymatroid P ht hj` is `P.E \ {t}`. -/
@[simp, grind =] lemma eraseSlicePolymatroid_ground (P : Polymatroid α) {t : α}
    (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ polyCoordRange P t) :
    (eraseSlicePolymatroid P ht hj).E = P.E \ {t} := by
  classical
  have htB : t ∈ P.toBasePolymatroid.E := P.finite_ground.mem_toFinset.mpr ht
  have hjB : j ∈ P.toBasePolymatroid.coordRange t := polyCoordRange_def P t ▸ hj
  rw [eraseSlicePolymatroid, toPolymatroidOfIsNonneg_ground,
    BasePolymatroid.eraseSlice_E P.toBasePolymatroid htB hjB,
    Finset.coe_erase, Polymatroid.toBasePolymatroid_E, Set.Finite.coe_toFinset]

/-- The base polymatroid of `eraseSlicePolymatroid P ht hj` is `P.toBasePolymatroid.eraseSlice`. -/
@[simp] lemma eraseSlicePolymatroid_toBasePolymatroid (P : Polymatroid α) {t : α}
    (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ polyCoordRange P t) :
    (eraseSlicePolymatroid P ht hj).toBasePolymatroid =
      P.toBasePolymatroid.eraseSlice (P.finite_ground.mem_toFinset.mpr ht) (j := j)
        (polyCoordRange_def P t ▸ hj) := by
  rw [eraseSlicePolymatroid, toPolymatroidOfIsNonneg_toBasePolymatroid]

/-- Proposition `\ref{rank function of Pj}` (`ℤ` form): for `I ⊆ P.E \ {t}`, the rank of `I` in
`eraseSlicePolymatroid P ht hj` equals `min (P.rk I) (P.rk (insert t I) - j)`. -/
lemma cast_eraseSlicePolymatroid_rk_of_subset (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) {I : Set α} (hI : I ⊆ P.E \ {t}) :
    ((eraseSlicePolymatroid P ht hj).rk I : ℤ) =
      min (P.rk I : ℤ) ((P.rk (insert t I) : ℤ) - j) := by
  classical
  have htB : t ∈ P.toBasePolymatroid.E := P.finite_ground.mem_toFinset.mpr ht
  have hjB : j ∈ P.toBasePolymatroid.coordRange t := polyCoordRange_def P t ▸ hj
  have hIfin : I.Finite := (P.finite_ground.subset Set.sdiff_subset).subset hI
  let If := hIfin.toFinset
  have hIf_sub : If ⊆ P.toBasePolymatroid.E.erase t := by
    intro e he
    have he' : e ∈ P.E \ {t} := hI (hIfin.mem_toFinset.mp he)
    rw [Finset.mem_erase, Polymatroid.toBasePolymatroid_E, Set.Finite.mem_toFinset]
    exact ⟨he'.2, he'.1⟩
  have hrk := BasePolymatroid.eraseSlice_rk_of_subset P.toBasePolymatroid htB hjB hIf_sub
  have hIcoe : (If : Set α) = I := hIfin.coe_toFinset
  have hins : ((insert t If : Finset α) : Set α) = insert t I := by rw [Finset.coe_insert, hIcoe]
  rw [Polymatroid.toBasePolymatroid_rk, Polymatroid.toBasePolymatroid_rk, hIcoe, hins] at hrk
  have heq : (P.toBasePolymatroid.eraseSlice htB hjB).rk If =
      ((eraseSlicePolymatroid P ht hj).rk I : ℤ) := by
    rw [← eraseSlicePolymatroid_toBasePolymatroid P ht hj, Polymatroid.toBasePolymatroid_rk,
      hIcoe]
  exact heq.symm.trans hrk

/-- Proposition `\ref{rank function of Pj}` (`ℕ` form): for `I ⊆ P.E \ {t}`, the rank of `I` in
`eraseSlicePolymatroid P ht hj` equals `min (P.rk I) (P.rk (insert t I) - j.toNat)`. -/
lemma eraseSlicePolymatroid_rk_of_subset (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) {I : Set α} (hI : I ⊆ P.E \ {t}) :
    (eraseSlicePolymatroid P ht hj).rk I = min (P.rk I) (P.rk (insert t I) - j.toNat) := by
  have hj0 : 0 ≤ j := nonneg_of_mem_polyCoordRange hj
  have hcast := cast_eraseSlicePolymatroid_rk_of_subset P ht hj hI
  have hjle : j.toNat ≤ P.rk (insert t I) := by
    have hmax := (mem_polyCoordRange_iff.mp hj).2
    have hmono : P.rk {t} ≤ P.rk (insert t I) :=
      P.rk_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
    rw [polyMaxCoord_def] at hmax
    omega
  have hz : ((P.rk (insert t I) : ℤ) - j) = ((P.rk (insert t I) - j.toNat : ℕ) : ℤ) := by
    omega
  rw [hz, ← Nat.cast_min, Nat.cast_inj] at hcast
  exact hcast

/-- Total rank (`ℤ`-cast) of `eraseSlicePolymatroid P ht hj` equals `P.r - j`. -/
lemma cast_eraseSlicePolymatroid_r (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) :
    ((eraseSlicePolymatroid P ht hj).r : ℤ) = (P.r : ℤ) - j := by
  rw [Polymatroid.r_def, eraseSlicePolymatroid_ground,
    cast_eraseSlicePolymatroid_rk_of_subset P ht hj Set.Subset.rfl]
  have hins : insert t (P.E \ {t}) = P.E := by
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun he ↦ he ▸ ht) And.left,
      fun he ↦ by by_cases het : e = t <;> [exact Or.inl het; exact Or.inr ⟨he, het⟩]⟩
  rw [hins, P.rk_ground]
  have hmin := (mem_polyCoordRange_iff.mp hj).1
  have hadd := polyMinCoord_add_rk_sdiff P t
  exact min_eq_right (by omega)

/-- Total rank of `eraseSlicePolymatroid P ht hj` equals `P.r - j.toNat`. -/
lemma eraseSlicePolymatroid_r (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) :
    (eraseSlicePolymatroid P ht hj).r = P.r - j.toNat := by
  have hj0 : 0 ≤ j := nonneg_of_mem_polyCoordRange hj
  have hc := cast_eraseSlicePolymatroid_r P ht hj
  omega

/-- At `j = polyMinCoord P t`, `eraseSlicePolymatroid` equals `P.delete {t}`. -/
lemma eraseSlicePolymatroid_minCoord_eq_delete (P : Polymatroid α) {t : α} (ht : t ∈ P.E) :
    eraseSlicePolymatroid P ht
        (mem_polyCoordRange_iff.mpr
          ⟨le_rfl, Int.ofNat_le.mpr (polyMinCoord_le_polyMaxCoord ht)⟩) =
      P.delete {t} := by
  apply Polymatroid.toBasePolymatroid_injective
  rw [eraseSlicePolymatroid_toBasePolymatroid, ← Finset.coe_singleton,
    Polymatroid.toBasePolymatroid_delete]
  simp only [cast_polyMinCoord_eq_minCoord]
  exact P.toBasePolymatroid.eraseSlice_minCoord_eq_delete
    (P.finite_ground.mem_toFinset.mpr ht)

/-- At `j = polyMaxCoord P t`, `eraseSlicePolymatroid` equals `P.contract {t}`. -/
lemma eraseSlicePolymatroid_maxCoord_eq_contract (P : Polymatroid α) {t : α} (ht : t ∈ P.E) :
    eraseSlicePolymatroid P ht
        (mem_polyCoordRange_iff.mpr
          ⟨Int.ofNat_le.mpr (polyMinCoord_le_polyMaxCoord ht), le_rfl⟩) =
      P.contract {t} := by
  apply Polymatroid.toBasePolymatroid_injective
  rw [eraseSlicePolymatroid_toBasePolymatroid, ← Finset.coe_singleton,
    Polymatroid.toBasePolymatroid_contract]
  simp only [cast_polyMaxCoord_eq_maxCoord]
  exact P.toBasePolymatroid.eraseSlice_maxCoord_eq_contract
    (P.finite_ground.mem_toFinset.mpr ht)

/-- Lemma `\ref{deletion-contraction-IX}` on `Polymatroid α`: slice recurrence for
`exteriorPoly`. -/
lemma exteriorPoly_toBasePolymatroid_eq_contract_add_sum (P : Polymatroid α) {t : α}
    (ht : t ∈ P.E) :
    P.toBasePolymatroid.exteriorPoly =
      (P.contract {t}).toBasePolymatroid.exteriorPoly +
        Polynomial.X *
          ∑ j ∈ (Finset.Ico (polyMinCoord P t : ℤ) (polyMaxCoord P t : ℤ)).attach,
            (eraseSlicePolymatroid P ht
              (mem_polyCoordRange_iff.mpr
                ⟨(Finset.mem_Ico.mp j.2).1,
                  (Finset.mem_Ico.mp j.2).2.le⟩)).toBasePolymatroid.exteriorPoly := by
  have htB : t ∈ P.toBasePolymatroid.E := P.finite_ground.mem_toFinset.mpr ht
  have hrec := BasePolymatroid.exteriorPoly_eq_contract_add_sum htB
  rw [hrec, ← Finset.coe_singleton, Polymatroid.toBasePolymatroid_contract]
  congr 2
  have hIco : Finset.Ico (P.toBasePolymatroid.minCoord t) (P.toBasePolymatroid.maxCoord t) =
      Finset.Ico (polyMinCoord P t : ℤ) (polyMaxCoord P t : ℤ) := by
    rw [cast_polyMinCoord_eq_minCoord, cast_polyMaxCoord_eq_maxCoord]
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hIco ▸ j.2⟩)
    (fun j _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val :
      {x // x ∈ Finset.Ico (polyMinCoord P t : ℤ) (polyMaxCoord P t : ℤ)} → ℤ) h))
    (fun j _ ↦ ⟨⟨j.1, hIco.symm ▸ j.2⟩, Finset.mem_attach _ _, rfl⟩)
    fun j _ ↦ ?_
  dsimp only
  rw [eraseSlicePolymatroid_toBasePolymatroid]

/-- Coefficient-level slice recurrence (`[y^{i+1}] X_P`) from Lemma
`\ref{deletion-contraction-IX}`. -/
lemma coeff_succ_exteriorPoly_toBasePolymatroid (P : Polymatroid α) {t : α} (ht : t ∈ P.E)
    (i : ℕ) :
    P.toBasePolymatroid.exteriorPoly.coeff (i + 1) =
      (P.contract {t}).toBasePolymatroid.exteriorPoly.coeff (i + 1) +
        ∑ j ∈ (Finset.Ico (polyMinCoord P t : ℤ) (polyMaxCoord P t : ℤ)).attach,
          (eraseSlicePolymatroid P ht
            (mem_polyCoordRange_iff.mpr
              ⟨(Finset.mem_Ico.mp j.2).1,
                (Finset.mem_Ico.mp j.2).2.le⟩)).toBasePolymatroid.exteriorPoly.coeff i := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff (i + 1))
    (exteriorPoly_toBasePolymatroid_eq_contract_add_sum P ht)
  simpa [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] using h

end CoordinatesAndSlices

section CutInvariantsAndFamilies
variable {α : Type*}

/-- Excess `g(P) = (∑ i ∈ P.E, P.rk {i}) - P.r` appearing in the interior polynomial formula. -/
noncomputable def excess (P : Polymatroid α) : ℕ :=
  (∑ i ∈ P.finite_ground.toFinset, P.rk {i}) - P.r

/-- Definitional unfolding of `excess`. -/
lemma excess_def (P : Polymatroid α) :
    excess P = (∑ i ∈ P.finite_ground.toFinset, P.rk {i}) - P.r := by rfl

/-- Subtraction-free excess identity `excess P + P.r = ∑ i ∈ P.E, P.rk {i}`. -/
lemma excess_add_r (P : Polymatroid α) :
    excess P + P.r = ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
  have hle : P.r ≤ ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
    have hsum := P.rk_le_sum_singleton P.finite_ground
    rwa [← Polymatroid.r_def] at hsum
  rw [excess_def]
  omega

/-- Excess equals the total rank `P.dual.r` of the natural dual `P.dual`. -/
lemma excess_eq_dual_r (P : Polymatroid α) : excess P = P.dual.r := by
  rw [excess_def, Polymatroid.dual_r]

private noncomputable def rCutFinset (P : Polymatroid α) (k : ℕ) : Finset ℕ :=
  (@Finset.filter (Finset α) (fun F ↦ P.rk (F : Set α) + k ≤ P.r) (Classical.decPred _)
    P.finite_ground.toFinset.powerset).image (fun F ↦ P.finite_ground.toFinset.card - F.card)

/-- Extended cut invariant `r_k(P) ∈ ℕ∞`, returning `⊤` precisely when `P.r < k`. -/
noncomputable def eRCut (P : Polymatroid α) (k : ℕ) : ℕ∞ :=
  (rCutFinset P k).inf (Nat.cast : ℕ → ℕ∞)

/-- Natural-number cut invariant `r_k(P) : ℕ` (guarded by `k ≤ P.r`). -/
noncomputable def rCut (P : Polymatroid α) (k : ℕ) : ℕ :=
  (eRCut P k).toNat

private lemma mem_rCutFinset_iff {P : Polymatroid α} {k m : ℕ} :
    m ∈ rCutFinset P k ↔
      ∃ F : Finset α, F ⊆ P.finite_ground.toFinset ∧ P.rk (F : Set α) + k ≤ P.r ∧
        P.finite_ground.toFinset.card - F.card = m := by
  classical
  rw [rCutFinset, Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset] at hF
    exact ⟨F, hF.1, hF.2, rfl⟩
  · rintro ⟨F, hFsub, hrk, rfl⟩
    refine ⟨F, ?_, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
    exact ⟨hFsub, hrk⟩

/-- Definitional characterization of `eRCut P k`. -/
lemma eRCut_def (P : Polymatroid α) (k : ℕ) :
    eRCut P k =
      ((@Finset.filter (Finset α) (fun F ↦ P.rk (F : Set α) + k ≤ P.r) (Classical.decPred _)
        P.finite_ground.toFinset.powerset).image
        (fun F ↦ P.finite_ground.toFinset.card - F.card)).inf (Nat.cast : ℕ → ℕ∞) := by rfl

private lemma ncard_sdiff_eq_sub_of_subset (P : Polymatroid α) {F : Finset α}
    (hF : F ⊆ P.finite_ground.toFinset) :
    (P.E \ (F : Set α)).ncard = P.finite_ground.toFinset.card - F.card := by
  classical
  conv_lhs => rw [← P.finite_ground.coe_toFinset]
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  have hcard := Finset.card_sdiff_add_card_eq_card hF
  omega

/-- Characterization of `(m : ℕ∞) ≤ eRCut P k`. -/
lemma le_eRCut_iff {P : Polymatroid α} {k m : ℕ} :
    (m : ℕ∞) ≤ eRCut P k ↔
      ∀ F : Set α, F ⊆ P.E → P.rk F + k ≤ P.r → m ≤ (P.E \ F).ncard := by
  classical
  rw [eRCut, Finset.le_inf_iff]
  constructor
  · intro h F hFE hrk
    have hFfin : F.Finite := P.finite_ground.subset hFE
    have hsub : hFfin.toFinset ⊆ P.finite_ground.toFinset :=
      Set.Finite.toFinset_subset_toFinset.mpr hFE
    have hmem : P.finite_ground.toFinset.card - hFfin.toFinset.card ∈ rCutFinset P k :=
      mem_rCutFinset_iff.mpr ⟨hFfin.toFinset, hsub, by simpa using hrk, rfl⟩
    have hm' : m ≤ P.finite_ground.toFinset.card - hFfin.toFinset.card := Nat.cast_le.mp (h _ hmem)
    rw [← ncard_sdiff_eq_sub_of_subset P hsub, Set.Finite.coe_toFinset] at hm'
    exact hm'
  · intro h x hx
    obtain ⟨F, hFsub, hrk, rfl⟩ := mem_rCutFinset_iff.mp hx
    have hFE : (F : Set α) ⊆ P.E := by
      simpa [Set.Finite.toFinset_subset] using hFsub
    have hm := h (F : Set α) hFE hrk
    rw [ncard_sdiff_eq_sub_of_subset P hFsub] at hm
    exact Nat.cast_le.mpr hm

/-- Characterization of `eRCut P k ≤ (m : ℕ∞)`. -/
lemma eRCut_le_iff {P : Polymatroid α} {k m : ℕ} :
    eRCut P k ≤ (m : ℕ∞) ↔
      ∃ F : Set α, F ⊆ P.E ∧ P.rk F + k ≤ P.r ∧ (P.E \ F).ncard ≤ m := by
  classical
  constructor
  · intro h
    have hne : (rCutFinset P k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have htop : eRCut P k = ⊤ := by rw [eRCut, hemp, Finset.inf_empty]
      rw [htop, top_le_iff] at h
      exact ENat.natCast_ne_top m h
    have heq : (rCutFinset P k).inf (Nat.cast : ℕ → ℕ∞) = ((rCutFinset P k).min' hne : ℕ∞) :=
      le_antisymm (Finset.inf_le (Finset.min'_mem _ hne))
        (Finset.le_inf fun x hx ↦ Nat.cast_le.mpr (Finset.min'_le _ x hx))
    have hxm : (rCutFinset P k).min' hne ≤ m := by
      rw [eRCut, heq, Nat.cast_le] at h
      exact h
    obtain ⟨F, hFsub, hrk, heqCard⟩ := mem_rCutFinset_iff.mp (Finset.min'_mem _ hne)
    refine ⟨(F : Set α), by simpa [Set.Finite.toFinset_subset] using hFsub, hrk, ?_⟩
    rw [ncard_sdiff_eq_sub_of_subset P hFsub]
    omega
  · rintro ⟨F, hFE, hrk, hle⟩
    have hFfin : F.Finite := P.finite_ground.subset hFE
    have hsub : hFfin.toFinset ⊆ P.finite_ground.toFinset :=
      Set.Finite.toFinset_subset_toFinset.mpr hFE
    have hmem : P.finite_ground.toFinset.card - hFfin.toFinset.card ∈ rCutFinset P k :=
      mem_rCutFinset_iff.mpr ⟨hFfin.toFinset, hsub, by simpa using hrk, rfl⟩
    have hle' : P.finite_ground.toFinset.card - hFfin.toFinset.card ≤ m := by
      rw [← ncard_sdiff_eq_sub_of_subset P hsub, Set.Finite.coe_toFinset]
      exact hle
    exact (Finset.inf_le hmem).trans (Nat.cast_le.mpr hle')

/-- `eRCut P k` is finite if and only if `k ≤ P.r`. -/
lemma eRCut_ne_top_iff {P : Polymatroid α} {k : ℕ} :
    eRCut P k ≠ ⊤ ↔ k ≤ P.r := by
  rw [eRCut, ne_eq, Finset.inf_eq_top_iff]
  push Not
  constructor
  · rintro ⟨m, hm, _⟩
    obtain ⟨F, _, hrk, _⟩ := mem_rCutFinset_iff.mp hm
    omega
  · intro hk
    refine ⟨P.finite_ground.toFinset.card - (∅ : Finset α).card,
      mem_rCutFinset_iff.mpr ⟨∅, Finset.empty_subset _, by simp [hk], rfl⟩, ?_⟩
    exact ENat.natCast_ne_top _

/-- `eRCut P k = ⊤` if and only if `P.r < k`. -/
@[simp, grind =] lemma eRCut_eq_top_iff {P : Polymatroid α} {k : ℕ} :
    eRCut P k = ⊤ ↔ P.r < k := by
  rw [← not_iff_not, not_lt]
  exact eRCut_ne_top_iff

/-- When `k ≤ P.r`, `(rCut P k : ℕ∞) = eRCut P k`. -/
lemma coe_rCut_of_le {P : Polymatroid α} {k : ℕ} (hk : k ≤ P.r) :
    (rCut P k : ℕ∞) = eRCut P k := by
  rw [rCut, ENat.natCast_toNat (eRCut_ne_top_iff.mpr hk)]

/-- Strict inequality `(i : ℕ∞) < eRCut P k` in terms of complement ranks. -/
lemma lt_eRCut_iff {P : Polymatroid α} {k i : ℕ} :
    (i : ℕ∞) < eRCut P k ↔ ∀ I : Set α, I ⊆ P.E → I.ncard ≤ i → P.r < P.rk (P.E \ I) + k := by
  have hsucc : (i : ℕ∞) < eRCut P k ↔ ((i + 1 : ℕ) : ℕ∞) ≤ eRCut P k := by
    rw [Nat.cast_add, Nat.cast_one, Order.add_one_le_iff_of_not_isMax (by simp)]
  rw [hsucc, le_eRCut_iff]
  constructor
  · intro h I hIE hIcard
    by_contra hnot
    have h1 := h (P.E \ I) Set.sdiff_subset (not_lt.mp hnot)
    have hcomp : P.E \ (P.E \ I) = I := by
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h2⟩ ↦ by tauto, fun he ↦ ⟨hIE he, fun h3 ↦ h3.2 he⟩⟩
    rw [hcomp] at h1
    omega
  · intro h F hFE hrk
    have hcomp : P.E \ (P.E \ F) = F := by
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h2⟩ ↦ by tauto, fun he ↦ ⟨hFE he, fun h3 ↦ h3.2 he⟩⟩
    by_contra hnot
    have hlt := h (P.E \ F) Set.sdiff_subset (by omega)
    rw [hcomp] at hlt
    omega

/-- When `k ≤ P.r`, `rCut P k ≤ m` characterization. -/
lemma rCut_le_iff {P : Polymatroid α} {k m : ℕ} (hk : k ≤ P.r) :
    rCut P k ≤ m ↔ ∃ F : Set α, F ⊆ P.E ∧ P.rk F + k ≤ P.r ∧ (P.E \ F).ncard ≤ m := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rCut_of_le hk, eRCut_le_iff]

/-- When `k ≤ P.r`, `i < rCut P k` characterization. -/
lemma lt_rCut_iff {P : Polymatroid α} {k i : ℕ} (hk : k ≤ P.r) :
    i < rCut P k ↔ ∀ I : Set α, I ⊆ P.E → I.ncard ≤ i → P.r < P.rk (P.E \ I) + k := by
  rw [← ENat.natCast_lt_natCast, coe_rCut_of_le hk, lt_eRCut_iff]

private noncomputable def rPrimeFinset (P : Polymatroid α) (k : ℕ) : Finset ℕ :=
  (@Finset.filter (Finset α) (fun F ↦ P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i})
    (Classical.decPred _) P.finite_ground.toFinset.powerset).image Finset.card

/-- Extended dual cut invariant `r'_k(P) ∈ ℕ∞`, returning `⊤` precisely when `excess P < k`. -/
noncomputable def eRPrimeCut (P : Polymatroid α) (k : ℕ) : ℕ∞ :=
  (rPrimeFinset P k).inf (Nat.cast : ℕ → ℕ∞)

/-- Natural-number dual cut invariant `r'_k(P) : ℕ` (guarded by `k ≤ excess P`). -/
noncomputable def rPrimeCut (P : Polymatroid α) (k : ℕ) : ℕ :=
  (eRPrimeCut P k).toNat

private lemma mem_rPrimeFinset_iff {P : Polymatroid α} {k m : ℕ} :
    m ∈ rPrimeFinset P k ↔
      ∃ F : Finset α, F ⊆ P.finite_ground.toFinset ∧
        P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} ∧ F.card = m := by
  classical
  rw [rPrimeFinset, Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset] at hF
    exact ⟨F, hF.1, hF.2, rfl⟩
  · rintro ⟨F, hFsub, hrk, rfl⟩
    refine ⟨F, ?_, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
    exact ⟨hFsub, hrk⟩

/-- Definitional characterization of `eRPrimeCut P k`. -/
lemma eRPrimeCut_def (P : Polymatroid α) (k : ℕ) :
    eRPrimeCut P k =
      ((@Finset.filter (Finset α) (fun F ↦ P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i})
        (Classical.decPred _) P.finite_ground.toFinset.powerset).image Finset.card).inf
        (Nat.cast : ℕ → ℕ∞) := by rfl

/-- Characterization of `(m : ℕ∞) ≤ eRPrimeCut P k`. -/
lemma le_eRPrimeCut_iff {P : Polymatroid α} {k m : ℕ} :
    (m : ℕ∞) ≤ eRPrimeCut P k ↔
      ∀ F : Finset α, (F : Set α) ⊆ P.E → P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} →
        m ≤ F.card := by
  classical
  rw [eRPrimeCut, Finset.le_inf_iff]
  constructor
  · intro h F hFE hrk
    have hFsub : F ⊆ P.finite_ground.toFinset := by
      intro e he
      exact P.finite_ground.mem_toFinset.mpr (hFE he)
    have hmem : F.card ∈ rPrimeFinset P k := mem_rPrimeFinset_iff.mpr ⟨F, hFsub, hrk, rfl⟩
    exact Nat.cast_le.mp (h _ hmem)
  · intro h x hx
    obtain ⟨F, hFsub, hrk, rfl⟩ := mem_rPrimeFinset_iff.mp hx
    have hFE : (F : Set α) ⊆ P.E := by
      simpa [Set.Finite.toFinset_subset] using hFsub
    exact Nat.cast_le.mpr (h F hFE hrk)

/-- Characterization of `eRPrimeCut P k ≤ (m : ℕ∞)`. -/
lemma eRPrimeCut_le_iff {P : Polymatroid α} {k m : ℕ} :
    eRPrimeCut P k ≤ (m : ℕ∞) ↔
      ∃ F : Finset α, (F : Set α) ⊆ P.E ∧ P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} ∧
        F.card ≤ m := by
  classical
  constructor
  · intro h
    have hne : (rPrimeFinset P k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have htop : eRPrimeCut P k = ⊤ := by rw [eRPrimeCut, hemp, Finset.inf_empty]
      rw [htop, top_le_iff] at h
      exact ENat.natCast_ne_top m h
    have heq : (rPrimeFinset P k).inf (Nat.cast : ℕ → ℕ∞) =
        ((rPrimeFinset P k).min' hne : ℕ∞) :=
      le_antisymm (Finset.inf_le (Finset.min'_mem _ hne))
        (Finset.le_inf fun x hx ↦ Nat.cast_le.mpr (Finset.min'_le _ x hx))
    have hxm : (rPrimeFinset P k).min' hne ≤ m := by
      rw [eRPrimeCut, heq, Nat.cast_le] at h
      exact h
    obtain ⟨F, hFsub, hrk, heqCard⟩ := mem_rPrimeFinset_iff.mp (Finset.min'_mem _ hne)
    exact ⟨F, by simpa [Set.Finite.toFinset_subset] using hFsub, hrk, by omega⟩
  · rintro ⟨F, hFE, hrk, hle⟩
    have hFsub : F ⊆ P.finite_ground.toFinset := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hFE he)
    have hmem : F.card ∈ rPrimeFinset P k := mem_rPrimeFinset_iff.mpr ⟨F, hFsub, hrk, rfl⟩
    exact (Finset.inf_le hmem).trans (Nat.cast_le.mpr hle)

private lemma sum_rk_sdiff_eq_of_subset [DecidableEq α] (P : Polymatroid α) {F : Finset α}
    (hF : F ⊆ P.finite_ground.toFinset) :
    (∑ i ∈ F, P.rk {i}) + ∑ i ∈ P.finite_ground.toFinset \ F, P.rk {i} =
      ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
  rw [add_comm, Finset.sum_sdiff hF]

/-- `eRPrimeCut P k` is finite if and only if `k ≤ excess P`. -/
lemma eRPrimeCut_ne_top_iff {P : Polymatroid α} {k : ℕ} :
    eRPrimeCut P k ≠ ⊤ ↔ k ≤ excess P := by
  classical
  rw [eRPrimeCut, ne_eq, Finset.inf_eq_top_iff]
  push Not
  have hex := excess_add_r P
  constructor
  · rintro ⟨m, hm, _⟩
    obtain ⟨F, hFsub, hrk, _⟩ := mem_rPrimeFinset_iff.mp hm
    have hpart := sum_rk_sdiff_eq_of_subset P hFsub
    have hFE : (F : Set α) ⊆ P.E := by simpa [Set.Finite.toFinset_subset] using hFsub
    have hcomp : P.r ≤ P.rk (F : Set α) + P.rk (P.E \ (F : Set α)) := by
      have hu : P.E = (F : Set α) ∪ (P.E \ (F : Set α)) := (Set.union_sdiff_cancel hFE).symm
      rw [Polymatroid.r_def]
      conv_lhs => rw [hu]
      exact P.rk_union_le_add _ _
    have hcomp_le : P.rk (P.E \ (F : Set α)) ≤ ∑ i ∈ P.finite_ground.toFinset \ F, P.rk {i} := by
      have hset : P.E \ (F : Set α) = ((P.finite_ground.toFinset \ F : Finset α) : Set α) := by
        ext e
        simp
      have hle := P.rk_le_sum_singleton (P.finite_ground.toFinset \ F).finite_toSet
      have hto : (P.finite_ground.toFinset \ F).finite_toSet.toFinset =
          P.finite_ground.toFinset \ F := by ext e; simp
      rw [hto] at hle
      rwa [hset]
    omega
  · intro hk
    refine ⟨P.finite_ground.toFinset.card,
      mem_rPrimeFinset_iff.mpr ⟨P.finite_ground.toFinset, Finset.Subset.rfl, ?_, rfl⟩,
      ENat.natCast_ne_top _⟩
    have hcoe : (P.finite_ground.toFinset : Set α) = P.E := P.finite_ground.coe_toFinset
    rw [hcoe, ← Polymatroid.r_def]
    omega

/-- `eRPrimeCut P k = ⊤` if and only if `excess P < k`. -/
@[simp, grind =] lemma eRPrimeCut_eq_top_iff {P : Polymatroid α} {k : ℕ} :
    eRPrimeCut P k = ⊤ ↔ excess P < k := by
  rw [← not_iff_not, not_lt]
  exact eRPrimeCut_ne_top_iff

/-- When `k ≤ excess P`, `(rPrimeCut P k : ℕ∞) = eRPrimeCut P k`. -/
lemma coe_rPrimeCut_of_le {P : Polymatroid α} {k : ℕ} (hk : k ≤ excess P) :
    (rPrimeCut P k : ℕ∞) = eRPrimeCut P k := by
  rw [rPrimeCut, ENat.natCast_toNat (eRPrimeCut_ne_top_iff.mpr hk)]

/-- Strict inequality `(i : ℕ∞) < eRPrimeCut P k` in terms of excess on subsets. -/
lemma lt_eRPrimeCut_iff {P : Polymatroid α} {k i : ℕ} :
    (i : ℕ∞) < eRPrimeCut P k ↔
      ∀ F : Finset α, (F : Set α) ⊆ P.E → F.card ≤ i →
        ∑ x ∈ F, P.rk {x} < P.rk (F : Set α) + k := by
  have hsucc : (i : ℕ∞) < eRPrimeCut P k ↔ ((i + 1 : ℕ) : ℕ∞) ≤ eRPrimeCut P k := by
    rw [Nat.cast_add, Nat.cast_one, Order.add_one_le_iff_of_not_isMax (by simp)]
  rw [hsucc, le_eRPrimeCut_iff]
  constructor
  · intro h F hFE hFcard
    by_contra hnot
    have h1 := h F hFE (not_lt.mp hnot)
    omega
  · intro h F hFE hrk
    by_contra hnot
    have hlt := h F hFE (by omega)
    omega

/-- When `k ≤ excess P`, `rPrimeCut P k ≤ m` characterization. -/
lemma rPrimeCut_le_iff {P : Polymatroid α} {k m : ℕ} (hk : k ≤ excess P) :
    rPrimeCut P k ≤ m ↔
      ∃ F : Finset α, (F : Set α) ⊆ P.E ∧ P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} ∧
        F.card ≤ m := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rPrimeCut_of_le hk, eRPrimeCut_le_iff]

/-- When `k ≤ excess P`, `i < rPrimeCut P k` characterization. -/
lemma lt_rPrimeCut_iff {P : Polymatroid α} {k i : ℕ} (hk : k ≤ excess P) :
    i < rPrimeCut P k ↔
      ∀ F : Finset α, (F : Set α) ⊆ P.E → F.card ≤ i →
        ∑ x ∈ F, P.rk {x} < P.rk (F : Set α) + k := by
  rw [← ENat.natCast_lt_natCast, coe_rPrimeCut_of_le hk, lt_eRPrimeCut_iff]

/-- A subset `I ⊆ P.E` is a *flat* of `P` if `P.closure I = I`. -/
def IsFlat (P : Polymatroid α) (I : Set α) : Prop :=
  P.closure I = I

/-- Definitional unfolding of `IsFlat`. -/
lemma isFlat_def (P : Polymatroid α) (I : Set α) : IsFlat P I ↔ P.closure I = I := by rfl

/-- Every flat of `P` is a subset of `P.E`. -/
lemma IsFlat.subset_ground {P : Polymatroid α} {I : Set α} (hI : IsFlat P I) : I ⊆ P.E := by
  rw [← (isFlat_def P I).mp hI]
  exact P.closure_subset_ground I

/-- Rank-strictness characterization of `IsFlat P I` (paper `L271`). -/
@[simp, grind =] lemma isFlat_iff_forall {P : Polymatroid α} {I : Set α} :
    IsFlat P I ↔ I ⊆ P.E ∧ ∀ e ∈ P.E \ I, P.rk I < P.rk (insert e I) := by
  rw [isFlat_def]
  constructor
  · intro hI
    have hIE : I ⊆ P.E := by
      rw [← hI]
      exact P.closure_subset_ground I
    refine ⟨hIE, fun e ⟨heE, heI⟩ ↦ ?_⟩
    have hmono : P.rk I ≤ P.rk (insert e I) := P.rk_mono (Set.subset_insert e I)
    have hne : P.rk (insert e I) ≠ P.rk I := fun heq ↦ by
      have hmem : e ∈ P.closure I := (P.mem_closure_iff I e).mpr ⟨heE, heq⟩
      rw [hI] at hmem
      exact heI hmem
    omega
  · rintro ⟨hIE, hlt⟩
    ext e
    rw [P.mem_closure_iff]
    refine ⟨fun ⟨heE, hrk⟩ ↦ ?_, fun heI ↦ ⟨hIE heI, by rw [Set.insert_eq_of_mem heI]⟩⟩
    by_contra henot
    have hstrict := hlt e ⟨heE, henot⟩
    omega

/-- The ground set `P.E` is a flat of `P`. -/
lemma isFlat_ground (P : Polymatroid α) : IsFlat P P.E := P.closure_ground

/-- A subset `C ⊆ P.E` is a *polymatroid circuit* (`C ∈ C(P)`, paper `L274`) if
`∑_{i' ∈ C} P.rk {i'} - P.rk C = 1` and `∑_{i' ∈ C \ {j}} P.rk {i'} = P.rk (C \ {j})`
for every `j ∈ C`. -/
def IsCircuit (P : Polymatroid α) (C : Set α) : Prop :=
  C ⊆ P.E ∧
    P.rk C + 1 =
      ∑ i ∈ @Finset.filter α (· ∈ C) (Classical.decPred _) P.finite_ground.toFinset, P.rk {i} ∧
    ∀ j ∈ C, P.rk (C \ {j}) =
      ∑ i ∈ @Finset.erase α (Classical.decEq α)
        (@Finset.filter α (· ∈ C) (Classical.decPred _) P.finite_ground.toFinset) j, P.rk {i}

/-- Definitional unfolding of `IsCircuit`. -/
lemma isCircuit_def (P : Polymatroid α) (C : Set α) :
    IsCircuit P C ↔
      C ⊆ P.E ∧
        P.rk C + 1 =
          ∑ i ∈ @Finset.filter α (· ∈ C) (Classical.decPred _) P.finite_ground.toFinset,
            P.rk {i} ∧
        ∀ j ∈ C, P.rk (C \ {j}) =
          ∑ i ∈ @Finset.erase α (Classical.decEq α)
            (@Finset.filter α (· ∈ C) (Classical.decPred _) P.finite_ground.toFinset) j,
            P.rk {i} := by rfl

/-- Characterization of `IsCircuit P (C : Set α)` for a `Finset α`. -/
lemma isCircuit_finset_iff [DecidableEq α] {P : Polymatroid α} {C : Finset α} :
    IsCircuit P (C : Set α) ↔
      (C : Set α) ⊆ P.E ∧
        P.rk (C : Set α) + 1 = ∑ i ∈ C, P.rk {i} ∧
        ∀ j ∈ C, P.rk ((C.erase j : Finset α) : Set α) = ∑ i ∈ C.erase j, P.rk {i} := by
  classical
  rw [isCircuit_def]
  have hflt : @Finset.filter α (· ∈ (C : Set α)) (Classical.decPred _)
      P.finite_ground.toFinset = C ↔ (C : Set α) ⊆ P.E := by
    constructor
    · intro h e he
      rw [← h, Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _),
        P.finite_ground.mem_toFinset] at he
      exact he.1
    · intro hCE
      ext e
      rw [@Finset.mem_filter _ _ (Classical.decPred _), P.finite_ground.mem_toFinset,
        Finset.mem_coe]
      exact ⟨And.right, fun he ↦ ⟨hCE he, he⟩⟩
  refine and_congr_right fun hCE ↦ ?_
  rw [hflt.mpr hCE, Subsingleton.elim (Classical.decEq α) inferInstance]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h j hj
    simpa [Finset.coe_erase] using h j (Finset.mem_coe.mpr hj)
  · intro h j hj
    simpa [Finset.coe_erase] using h j (Finset.mem_coe.mp hj)

/-- Finite set `C(P)` of all polymatroid circuits of `P`. -/
noncomputable def circuits (P : Polymatroid α) : Finset (Finset α) :=
  @Finset.filter (Finset α)
    (fun C ↦ P.rk (C : Set α) + 1 = ∑ i ∈ C, P.rk {i} ∧
      ∀ j ∈ C, P.rk (((@Finset.erase α (Classical.decEq α) C j : Finset α) : Set α)) =
        ∑ i ∈ @Finset.erase α (Classical.decEq α) C j, P.rk {i})
    (Classical.decPred _) P.finite_ground.toFinset.powerset

/-- Membership characterization for `circuits P`. -/
@[simp, grind =] lemma mem_circuits_iff [DecidableEq α] {P : Polymatroid α} {C : Finset α} :
    C ∈ circuits P ↔
      (C : Set α) ⊆ P.E ∧
        P.rk (C : Set α) + 1 = ∑ i ∈ C, P.rk {i} ∧
        ∀ j ∈ C, P.rk ((C.erase j : Finset α) : Set α) = ∑ i ∈ C.erase j, P.rk {i} := by
  classical
  rw [circuits, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  have hsub : C ⊆ P.finite_ground.toFinset ↔ (C : Set α) ⊆ P.E := by
    simp [Finset.subset_iff, Set.subset_def]
  rw [hsub, Subsingleton.elim (Classical.decEq α) inferInstance]

/-- Equivalence between `C ∈ circuits P` and `IsCircuit P (C : Set α)`. -/
lemma mem_circuits_iff_isCircuit {P : Polymatroid α} {C : Finset α} :
    C ∈ circuits P ↔ IsCircuit P (C : Set α) := by
  classical
  rw [mem_circuits_iff, isCircuit_finset_iff]

/-- Finite set `H_j(P)` of all flats `H ⊆ P.E` with `P.rk H + 1 = P.r` and `|P.E \ H| = j`. -/
noncomputable def hyperplanesOfCorank (P : Polymatroid α) (j : ℕ) : Finset (Finset α) :=
  @Finset.filter (Finset α)
    (fun H ↦ IsFlat P (H : Set α) ∧ P.rk (H : Set α) + 1 = P.r ∧
      H.card + j = P.finite_ground.toFinset.card)
    (Classical.decPred _) P.finite_ground.toFinset.powerset

/-- Membership characterization for `hyperplanesOfCorank P j`. -/
@[simp, grind =] lemma mem_hyperplanesOfCorank_iff {P : Polymatroid α} {j : ℕ} {H : Finset α} :
    H ∈ hyperplanesOfCorank P j ↔
      (H : Set α) ⊆ P.E ∧ IsFlat P (H : Set α) ∧ P.rk (H : Set α) + 1 = P.r ∧
        H.card + j = P.finite_ground.toFinset.card := by
  classical
  rw [hyperplanesOfCorank, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  have hsub : H ⊆ P.finite_ground.toFinset ↔ (H : Set α) ⊆ P.E := by
    simp [Finset.subset_iff, Set.subset_def]
  rw [hsub]

/-- Complement-cardinality characterization for `hyperplanesOfCorank P j`. -/
lemma mem_hyperplanesOfCorank_iff_sdiff_card [DecidableEq α] {P : Polymatroid α} {j : ℕ}
    {H : Finset α} :
    H ∈ hyperplanesOfCorank P j ↔
      (H : Set α) ⊆ P.E ∧ IsFlat P (H : Set α) ∧ P.rk (H : Set α) + 1 = P.r ∧
        (P.finite_ground.toFinset \ H).card = j := by
  rw [mem_hyperplanesOfCorank_iff]
  refine and_congr_right fun hHE ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hHsub : H ⊆ P.finite_ground.toFinset := fun e he ↦
    P.finite_ground.mem_toFinset.mpr (hHE he)
  have hcard := Finset.card_sdiff_add_card_eq_card hHsub
  omega

/-- `hyperplanesOfCorank P 0` is empty. -/
@[simp] lemma hyperplanesOfCorank_zero (P : Polymatroid α) :
    hyperplanesOfCorank P 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  obtain ⟨hHE, _, hrk, hcard⟩ := mem_hyperplanesOfCorank_iff.mp hH
  have hHsub : H ⊆ P.finite_ground.toFinset := fun e he ↦
    P.finite_ground.mem_toFinset.mpr (hHE he)
  have heq : H = P.finite_ground.toFinset :=
    Finset.eq_of_subset_of_card_le hHsub (by omega)
  have hcoe : (P.finite_ground.toFinset : Set α) = P.E := P.finite_ground.coe_toFinset
  rw [heq, hcoe, ← Polymatroid.r_def] at hrk
  omega

/-- Finite set `C_j(P)` of all polymatroid circuits of `P` with cardinality `j`. -/
noncomputable def circuitsOfCard (P : Polymatroid α) (j : ℕ) : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun C ↦ C.card = j) (Classical.decPred _) (circuits P)

/-- Membership characterization for `circuitsOfCard P j`. -/
@[simp, grind =] lemma mem_circuitsOfCard_iff {P : Polymatroid α} {j : ℕ} {C : Finset α} :
    C ∈ circuitsOfCard P j ↔ IsCircuit P (C : Set α) ∧ C.card = j := by
  classical
  rw [circuitsOfCard, @Finset.mem_filter _ _ (Classical.decPred _), mem_circuits_iff_isCircuit]

/-- `circuitsOfCard P 0` is empty. -/
@[simp] lemma circuitsOfCard_zero (P : Polymatroid α) : circuitsOfCard P 0 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hcirc, hcard⟩ := mem_circuitsOfCard_iff.mp hC
  rw [Finset.card_eq_zero.mp hcard, isCircuit_finset_iff] at hcirc
  simp at hcirc

/-- Finite set `H^t_j(P)` of all hyperplanes in `H_j(P)` avoiding `t`. -/
noncomputable def avoidingHyperplanes (P : Polymatroid α) (t : α) (j : ℕ) : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun H ↦ t ∉ H) (Classical.decPred _) (hyperplanesOfCorank P j)

/-- Membership characterization for `avoidingHyperplanes P t j`. -/
@[simp, grind =] lemma mem_avoidingHyperplanes_iff {P : Polymatroid α} {t : α} {j : ℕ}
    {H : Finset α} :
    H ∈ avoidingHyperplanes P t j ↔ H ∈ hyperplanesOfCorank P j ∧ t ∉ H := by
  classical
  rw [avoidingHyperplanes, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- `avoidingHyperplanes P t j` is a subset of `hyperplanesOfCorank P j`. -/
lemma avoidingHyperplanes_subset (P : Polymatroid α) (t : α) (j : ℕ) :
    avoidingHyperplanes P t j ⊆ hyperplanesOfCorank P j := by
  classical
  exact @Finset.filter_subset (Finset α) (fun H ↦ t ∉ H) (Classical.decPred _)
    (hyperplanesOfCorank P j)

/-- Partition identity for hyperplanes containing vs. avoiding `t`. -/
lemma card_sdiff_add_card_avoidingHyperplanes [DecidableEq (Finset α)] (P : Polymatroid α)
    (t : α) (j : ℕ) :
    (hyperplanesOfCorank P j \ avoidingHyperplanes P t j).card +
        (avoidingHyperplanes P t j).card =
      (hyperplanesOfCorank P j).card :=
  Finset.card_sdiff_add_card_eq_card (avoidingHyperplanes_subset P t j)

/-- `avoidingHyperplanes P t 0` is empty. -/
@[simp] lemma avoidingHyperplanes_zero (P : Polymatroid α) (t : α) :
    avoidingHyperplanes P t 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  have hmem := (mem_avoidingHyperplanes_iff.mp hH).1
  rw [hyperplanesOfCorank_zero] at hmem
  exact Finset.notMem_empty _ hmem

end CutInvariantsAndFamilies

end Papers.arxiv_2509_22142
