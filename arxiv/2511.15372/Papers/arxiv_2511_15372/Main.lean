module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Peter Sziklai, Zsuzsa
   Weiner, "A note on short minimal codes from subgeometries", arXiv:2511.15372,
   https://arxiv.org/abs/2511.15372v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15372.PlanarReduction

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Setoid.Partition

/-!
# Main Results: Short Minimal Codes from Three Subgeometries in `PG(3, q^3)` (`arXiv:2511.15372`)

This module formalizes the main Corollary (`main.tex:442-444`), its coding-theoretic consequence
(`main.tex:160-162`), the coset-subgeometry partition of $\mathrm{PG}(k-1, q^{k-1})$
(`main.tex:224-227`), the introductory `k = 3` existence proposition (`main.tex:190-194`), and a
concrete `q = 7` witness from Sam Adriaensen, Peter Sziklai, and Zsuzsa Weiner, *"A note on short
minimal codes from subgeometries"* (`arXiv:2511.15372v1`):

1. **Main Corollary (`main_corollary`, `main_corollary_fin_four`,
   `exists_three_subgeometries_strongBlockingSet`, `main.tex:442-444`)**: for every degree-`3`
   finite field extension `E / F` (`q = Nat.card F`) such that `q = 7` or `q > 9` is odd, there
   exist three `F`-subgeometries in `ℙ E V` ($\mathrm{PG}(3, q^3)$, both intrinsically over any
   `4`-dimensional `E`-space `V` and via coset subgeometries in `ℙ (subfieldLeft F L 4) L`) whose
   union is a projective strong `1`-blocking set of cardinality `3 * (q ^ 2 + 1) * (q + 1)`. Proved
   under standard Lean axioms.
2. **Minimal linear code corollaries (`exists_minimalCode_of_finrank_three`,
   `exists_minimalCode_three_subgeometries`)**: for `q = 7` or `q > 9` odd, there exists a generator
   matrix `G : Matrix (Fin 4) (Fin (3 * (q ^ 2 + 1) * (q + 1))) E` with linearly independent rows
   and nonzero columns generating a `1`-minimal linear code over `E` ($\mathbb{F}_{q^3}$). Proved
   under standard Lean axioms.
3. **Coset-subgeometry partition (`cosetSubgeometryPointSet_eq_or_disjoint`,
   `iUnion_cosetSubgeometryPointSet_eq_univ`, `isPartition_cosetSubgeometryPointSet`)**: distinct
   cosets of `R^*` partition the points of `ℙ (subfieldLeft F L k) L` into `F`-subgeometries.
4. **Introductory `k = 3` construction (`exists_two_disjoint_subgeometries_strongBlockingSet_coset`,
   `exists_two_disjoint_subgeometries_strongBlockingSet`)**: existence of two disjoint
   `F`-subgeometries in $\mathrm{PG}(2, q^2)$ forming a strong `1`-blocking set of size
   `2 * (q ^ 2 + q + 1)`.
5. **Concrete `q = 7` witnesses (`main_corollary_galoisField_seven_three`,
   `exists_minimalCode_galoisField_seven_three`)**: explicit instantiation over `ZMod 7` and
   `GaloisField 7 3` ($\mathbb{F}_{343}$) yielding `[1200, 4]_{343}` minimal codes.

## Main declarations

* `Papers.arxiv_2511_15372.exists_three_subgeometries_strongBlockingSet`
* `Papers.arxiv_2511_15372.main_corollary`
* `Papers.arxiv_2511_15372.main_corollary_fin_four`
* `Papers.arxiv_2511_15372.exists_minimalCode_three_subgeometries`
* `Papers.arxiv_2511_15372.exists_minimalCode_of_finrank_three`
* `Papers.arxiv_2511_15372.cosetSubgeometryPointSet_eq_iff`
* `Papers.arxiv_2511_15372.cosetSubgeometryPointSet_eq_or_disjoint`
* `Papers.arxiv_2511_15372.iUnion_cosetSubgeometryPointSet_eq_univ`
* `Papers.arxiv_2511_15372.isPartition_cosetSubgeometryPointSet`
* `Papers.arxiv_2511_15372.exists_two_disjoint_subgeometries_strongBlockingSet_coset`
* `Papers.arxiv_2511_15372.exists_two_disjoint_subgeometries_strongBlockingSet`
* `Papers.arxiv_2511_15372.main_corollary_galoisField_seven_three`
* `Papers.arxiv_2511_15372.exists_minimalCode_galoisField_seven_three`

## Source correspondence

* `main.tex` (`arXiv:2511.15372v1`):
  * Introductory `k = 3` proposition (lines 190–194):
    `exists_two_disjoint_subgeometries_strongBlockingSet_coset`,
    `exists_two_disjoint_subgeometries_strongBlockingSet`.
  * Coset-subgeometry partition (lines 224–227): `cosetSubgeometryPointSet_eq_iff`,
    `cosetSubgeometryPointSet_eq_or_disjoint`, `iUnion_cosetSubgeometryPointSet_eq_univ`,
    `isPartition_cosetSubgeometryPointSet`.
  * Corollary (lines 442–444): `exists_three_subgeometries_strongBlockingSet`, `main_corollary`,
    `main_corollary_fin_four`, `main_corollary_galoisField_seven_three`.
  * Result (lines 160–162) + Corollary (lines 442–444): `exists_minimalCode_three_subgeometries`,
    `exists_minimalCode_of_finrank_three`, `exists_minimalCode_galoisField_seven_three`.

## Formalization Notes

None.
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_15372

section MainTheorems

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- **Main Corollary (`main.tex:442-444`)**: if `Module.finrank F L = 12` (`F = F_q`,
`L = F_{q^{12}}`, `subfieldLeft F L 4 = F_{q^3}`) and `q = Nat.card F` satisfies `q = 7` or
`q > 9` is odd, then in `ℙ (subfieldLeft F L 4) L` ($\mathrm{PG}(3, q^3)$) there exist three
`F`-subgeometries whose union is a projective strong `1`-blocking set of cardinality
`3 * (q ^ 2 + 1) * (q + 1)`. Proved under standard Lean axioms. -/
theorem exists_three_subgeometries_strongBlockingSet (hdeg : Module.finrank F L = 12)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ∃ α : Fin 3 → L,
      (∀ i, IsSubgeometry (subfieldLeft F L 4) (cosetSubgeometrySubmodule F L 4 (α i))) ∧
      IsStrongBlockingSet (cosetSubgeometryUnion F L 4 α) 1 ∧
      (cosetSubgeometryUnion F L 4 α).ncard =
        3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let E' := subfieldLeft F L 4
  let _ : Fintype E' := Fintype.ofFinite E'
  obtain ⟨α, hα_ne, hsub, hind, hstrong⟩ :=
    prop_not_blocking (F := F) (L := L) (k := 4) hdeg
      (bSet_four_not_isBlockingSet hdeg hq)
  refine ⟨α, hsub, hstrong, ?_⟩
  -- The three coset subgeometries `cosetSubgeometryPointSet F L 4 (α i)` are pairwise disjoint
  -- (since `α` is `R`-independent) and each has size `(q^4 - 1)/(q - 1) = (q^2 + 1)(q + 1)`.
  have hdisj : (Set.univ : Set (Fin 3)).PairwiseDisjoint
      (fun i ↦ cosetSubgeometryPointSet F L 4 (α i)) := by
    intro i _ j _ hij
    change Disjoint (cosetSubgeometryPointSet F L 4 (α i))
      (cosetSubgeometryPointSet F L 4 (α j))
    rw [Set.disjoint_left]
    rintro P ⟨ρ₁, hρ₁R, hρ₁0, hmul₁0, rfl⟩ ⟨ρ₂, hρ₂R, hρ₂0, hmul₂0, hmk⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff E' (ρ₂ * α j) (ρ₁ * α i) hmul₂0 hmul₁0).mp hmk
    have hrel_eq : ((c : E') : L) * ρ₁ * α i + (-ρ₂) * α j = 0 := by
      have h1 : ((c : E') : L) * (ρ₁ * α i) = ρ₂ * α j := hc
      linear_combination h1
    let coeff : Fin 3 → L := fun m ↦
      if m = i then ((c : E') : L) * ρ₁ else if m = j then -ρ₂ else 0
    have hcoeffR : ∀ m : Fin 3, coeff m ∈ subfieldProduct F L 4 := by
      intro m
      by_cases hmi : m = i
      · subst hmi; simp only [coeff, ↓reduceIte]
        exact mul_mem_subfieldProduct F L (mem_subfieldProduct_of_mem_left F L (c : E').2) hρ₁R
      · by_cases hmj : m = j
        · subst hmj; simp only [coeff, hmi, ↓reduceIte]
          exact neg_mem_subfieldProduct F L hρ₂R
        · simp [coeff, hmi, hmj]
    have hsum0 : ∑ m : Fin 3, coeff m * α m = 0 := by
      have h3 : (Finset.univ : Finset (Fin 3)) = {i, j} ∪ (Finset.univ \ {i, j}) := by
        ext m; simp
      rw [h3, Finset.sum_union (Finset.disjoint_sdiff), Finset.sum_pair hij]
      have hrest : ∑ m ∈ Finset.univ \ {i, j}, coeff m * α m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmi : m ≠ i := fun h ↦ (Finset.mem_sdiff.mp hm).2 (by simp [h])
        have hmj : m ≠ j := fun h ↦ (Finset.mem_sdiff.mp hm).2 (by simp [h])
        simp [coeff, hmi, hmj]
      rw [hrest, add_zero]
      simp only [coeff, ↓reduceIte, hij.symm]
      exact hrel_eq
    have hj0 := hind coeff hcoeffR hsum0 j
    simp only [coeff, hij.symm, ↓reduceIte, neg_eq_zero] at hj0
    exact hρ₂0 hj0
  have heach_card : ∀ i : Fin 3,
      (cosetSubgeometryPointSet F L 4 (α i)).ncard =
        (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
    intro i
    have hmul := mul_ncard_cosetSubgeometryPointSet (F := F) (L := L) (k := 4)
      hdeg (hα_ne i)
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hfac : Nat.card F ^ 4 - 1 =
        (Nat.card F - 1) * ((Nat.card F ^ 2 + 1) * (Nat.card F + 1)) := by
      zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega)]
      ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1) hmul
  have hunion_eq : cosetSubgeometryUnion F L 4 α =
      ((Finset.univ : Finset (Fin 3)).biUnion fun i ↦
        (Set.toFinite (cosetSubgeometryPointSet F L 4 (α i))).toFinset : Set (ℙ E' L)) := by
    ext P
    simp only [mem_cosetSubgeometryUnion_iff, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_univ, Set.Finite.mem_toFinset, true_and]
  rw [hunion_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp_rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), heach_card,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint (Set.toFinite (cosetSubgeometryPointSet F L 4 (α i))).toFinset
      (Set.toFinite (cosetSubgeometryPointSet F L 4 (α j))).toFinset
    rw [Finset.disjoint_left]
    intro P hPi hPj
    exact Set.disjoint_left.mp (hdisj trivial trivial hij)
      ((Set.Finite.mem_toFinset _).mp hPi) ((Set.Finite.mem_toFinset _).mp hPj)

/-- **Minimal linear code corollary (`main.tex:160-162` & `442-444`)**: for `q = Nat.card F`
with `q = 7` or `q > 9` odd, there exists a generator matrix
`G : Matrix (Fin 4) (Fin (3 * (q ^ 2 + 1) * (q + 1))) (subfieldLeft F L 4)` with linearly
independent rows and nonzero columns whose row space `G.generatedBy` is a `1`-minimal linear code
over `subfieldLeft F L 4` ($\mathbb{F}_{q^3}$). Proved under standard Lean axioms. -/
theorem exists_minimalCode_three_subgeometries (hdeg : Module.finrank F L = 12)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ∃ G : Matrix (Fin 4) (Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1)))
        (subfieldLeft F L 4),
      LinearIndependent (subfieldLeft F L 4) G.row ∧
      (∀ j, G.col j ≠ 0) ∧
      G.generatedBy.IsMinimalCode 1 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let E' := subfieldLeft F L 4
  let _ : Fintype E' := Fintype.ofFinite E'
  obtain ⟨α, _, hstrong, hcard⟩ :=
    exists_three_subgeometries_strongBlockingSet (F := F) (L := L) hdeg hq
  have hE'L : Module.finrank E' L = 4 :=
    finrank_over_subfieldLeft (F := F) (L := L) (k := 4) hdeg
  let b := Module.finBasis E' L
  have hb_card : Fintype.card (Fin (Module.finrank E' L)) = 4 := by
    rw [Fintype.card_fin, hE'L]
  let b4 : Module.Basis (Fin 4) E' L := b.reindex (Fintype.equivFinOfCardEq hb_card)
  let eCoord : L ≃ₗ[E'] (Fin 4 → E') := b4.equivFun
  let Uset : Set (ℙ E' L) := cosetSubgeometryUnion F L 4 α
  let _ : Fintype Uset := Fintype.ofFinite Uset
  have hU_card : Fintype.card Uset = 3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  let eIdx : Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1)) ≃ Uset :=
    (Fintype.equivFinOfCardEq hU_card).symm
  let G : Matrix (Fin 4) (Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1))) E' :=
    Matrix.of fun i j ↦ eCoord (eIdx j).1.rep i
  have hcol_ne : ∀ j, G.col j ≠ 0 := by
    intro j h0
    apply (eIdx j).1.rep_ne_zero
    apply eCoord.injective
    ext i
    simpa [G, Matrix.col_apply] using congrFun h0 i
  have hrange_eq :
      (Set.range fun j ↦ mk E' (G.col j) (hcol_ne j)) =
        mapEquiv eCoord '' Uset := by
    ext Q
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(eIdx j).1, (eIdx j).2, ?_⟩
      have hcol_eq : G.col j = eCoord (eIdx j).1.rep := by
        ext i; simp [G, Matrix.col_apply]
      rw [← (eIdx j).1.mk_rep, mapEquiv_mk]
      simp_rw [hcol_eq]
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨j, hj⟩ := eIdx.surjective ⟨P, hP⟩
      refine ⟨j, ?_⟩
      have hj1 : (eIdx j).1 = P := congrArg Subtype.val hj
      have hcol_eq : G.col j = eCoord (eIdx j).1.rep := by
        ext i; simp [G, Matrix.col_apply]
      rw [← hj1, ← (eIdx j).1.mk_rep, mapEquiv_mk]
      simp_rw [hcol_eq]
  have hstrong_coords :
      IsStrongBlockingSet (Set.range fun j ↦ mk E' (G.col j) (hcol_ne j)) 1 := by
    rw [hrange_eq]
    intro S hS
    let S' : Submodule E' L := S.comap eCoord.toLinearMap
    have hS' : Module.finrank E' (L ⧸ S') = 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank S
      have h2 := Submodule.finrank_quotient_add_finrank S'
      have heq : Module.finrank E' S' = Module.finrank E' S := by
        have hmap : S' = S.map eCoord.symm.toLinearMap := by ext x; simp [S']
        rw [hmap]
        exact LinearEquiv.finrank_map_eq eCoord.symm S
      rw [Module.finrank_fin_fun] at h1
      rw [hE'L] at h2
      omega
    have hspan_S' := hstrong S' hS'
    have hmap_span : Submodule.span E'
        {v : Fin 4 → E' | ∃ hv : v ≠ 0,
          mk E' v hv ∈ mapEquiv eCoord '' Uset ∧ v ∈ S} =
        (Submodule.span E'
          {w : L | ∃ hw : w ≠ 0, mk E' w hw ∈ Uset ∧ w ∈ S'}).map eCoord.toLinearMap := by
      rw [Submodule.map_span]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hv, ⟨P, hPU, hPmap⟩, hvS⟩
        let w := eCoord.symm v
        have hw0 : w ≠ 0 := fun h0 ↦ hv (by
          have h1 := congrArg eCoord h0; simpa [w] using h1)
        have hmk_w : mk E' w hw0 = P := by
          apply (mapEquiv eCoord).injective
          rw [mapEquiv_mk, hPmap]
          have hw_eq : eCoord w = v := eCoord.apply_symm_apply v
          simp_rw [hw_eq]
        exact ⟨w, ⟨hw0, hmk_w ▸ hPU, by
          change eCoord w ∈ S; rw [eCoord.apply_symm_apply]; exact hvS⟩,
          eCoord.apply_symm_apply v⟩
      · rintro ⟨w, ⟨hw0, hwU, hwS'⟩, rfl⟩
        have hv0 : eCoord w ≠ 0 := map_zero eCoord ▸ eCoord.injective.ne hw0
        exact ⟨hv0, ⟨mk E' w hw0, hwU, mapEquiv_mk eCoord w hw0⟩, hwS'⟩
    rw [hmap_span, hspan_S']
    ext v; simp [S', Submodule.mem_comap]
  have hrow_li : LinearIndependent E' G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hc0; push Not at hc0; obtain ⟨i₀, hi₀⟩ := hc0
    let φ : (Fin 4 → E') →ₗ[E'] E' :=
      { toFun := fun v ↦ ∑ i : Fin 4, c i * v i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have hsurj : Function.Surjective φ := fun y ↦ ⟨Pi.single i₀ (y * (c i₀)⁻¹), by
      change ∑ i : Fin 4, c i * (Pi.single i₀ (y * (c i₀)⁻¹) : Fin 4 → E') i = y
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, mul_left_comm,
        mul_inv_cancel₀ hi₀, mul_one]⟩
    let S : Submodule E' (Fin 4 → E') := LinearMap.ker φ
    have hSdim : Module.finrank E' ((Fin 4 → E') ⧸ S) = 1 := by
      rw [(LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]
    have hcolS : ∀ j, G.col j ∈ S := fun j ↦ by
      change ∑ i : Fin 4, c i * G i j = 0
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun hc j
    have hB_le_S : ∀ S' : Submodule E' (Fin 4 → E'),
        Module.finrank E' ((Fin 4 → E') ⧸ S') = 1 → S' = S := by
      intro S' hS'dim
      have hsub : {v : Fin 4 → E' | ∃ hv : v ≠ 0,
          mk E' v hv ∈ (Set.range fun j ↦ mk E' (G.col j) (hcol_ne j)) ∧ v ∈ S'} ⊆
            (S : Set _) := by
        rintro v ⟨hv, ⟨j, hj⟩, _⟩
        obtain ⟨u, hu⟩ := (mk_eq_mk_iff E' (G.col j) v (hcol_ne j) hv).mp hj
        rw [← inv_smul_smul u v, hu, Units.smul_def]; exact S.smul_mem _ (hcolS j)
      have hle : S' ≤ S := by
        rw [← hstrong_coords S' hS'dim]; exact Submodule.span_le.mpr hsub
      have hfinS : Module.finrank E' S = 3 := by
        have hq := Submodule.finrank_quotient_add_finrank S
        rw [hSdim, Module.finrank_fin_fun] at hq; omega
      have hfinS' : Module.finrank E' S' = 3 := by
        have hq := Submodule.finrank_quotient_add_finrank S'
        rw [hS'dim, Module.finrank_fin_fun] at hq; omega
      exact Submodule.eq_of_le_of_finrank_eq hle (hfinS'.trans hfinS.symm)
    let H : Fin 4 → Submodule E' (Fin 4 → E') := fun k ↦
      LinearMap.ker (LinearMap.proj k : (Fin 4 → E') →ₗ[E'] E')
    have hHdim : ∀ k : Fin 4, Module.finrank E' ((Fin 4 → E') ⧸ H k) = 1 := fun k ↦ by
      have hksurj : Function.Surjective (LinearMap.proj k : (Fin 4 → E') →ₗ[E'] E') :=
        fun y ↦ ⟨Pi.single k y, by simp⟩
      rw [(LinearMap.quotKerEquivOfSurjective _ hksurj).finrank_eq, Module.finrank_self]
    have h01 : H 0 = H 1 := (hB_le_S (H 0) (hHdim 0)).trans (hB_le_S (H 1) (hHdim 1)).symm
    have hmem0 : (Pi.single (1 : Fin 4) (1 : E')) ∈ H 0 := by simp [H]
    rw [h01] at hmem0; simp [H] at hmem0
  refine ⟨G, hrow_li, hcol_ne, ?_⟩
  exact (Matrix.generatedBy_isMinimalCode_iff_projective_isStrongBlockingSet_cols
    hrow_li hcol_ne 1).mpr hstrong_coords

end MainTheorems

/-! ### 2. Coset-Subgeometry Partition of `PG(k - 1, q^{k-1})` and `k = 3` Existence -/

section CosetPartitionAndK3

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

omit [Finite L] in
/-- Two coset subgeometries `cosetSubgeometryPointSet F L k α` and
`cosetSubgeometryPointSet F L k β` (`β ≠ 0`) coincide iff `β = ρ * α` for some nonzero
`ρ ∈ subfieldProduct F L k`, and are otherwise disjoint (`main.tex:224-227`). -/
theorem cosetSubgeometryPointSet_eq_iff {k : ℕ} {α β : L} (hβ : β ≠ 0) :
    cosetSubgeometryPointSet F L k α = cosetSubgeometryPointSet F L k β ↔
      ∃ ρ ∈ subfieldProduct F L k, ρ ≠ 0 ∧ β = ρ * α := by
  let E' := subfieldLeft F L k
  constructor
  · intro heq
    have hmem_β : mk E' (1 * β) (by simpa using hβ) ∈ cosetSubgeometryPointSet F L k α := by
      rw [heq]
      exact ⟨1, one_mem_subfieldProduct F L k, one_ne_zero, by simpa using hβ, rfl⟩
    obtain ⟨ρ₁, hρ₁R, hρ₁0, hmul0, hmk⟩ := (mem_cosetSubgeometryPointSet_iff F L).mp hmem_β
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff E' (ρ₁ * α) (1 * β) hmul0 (by simpa using hβ)).mp hmk
    have hc_inv0 : (((c⁻¹ : E'ˣ) : E') : L) ≠ 0 := by
      intro h0
      exact c⁻¹.ne_zero (Subtype.ext h0)
    refine ⟨(((c⁻¹ : E'ˣ) : E') : L) * ρ₁,
      mul_mem_subfieldProduct F L
        (mem_subfieldProduct_of_mem_left F L ((c⁻¹ : E'ˣ) : E').2) hρ₁R,
      mul_ne_zero hc_inv0 hρ₁0, ?_⟩
    have hc' : ((c : E') : L) * β = ρ₁ * α := by
      have h1 : ((c : E') : L) * (1 * β) = ρ₁ * α := hc
      rwa [one_mul] at h1
    have hcinv : (((c⁻¹ : E'ˣ) : E') : L) * ((c : E') : L) = 1 := by
      exact_mod_cast c.inv_mul
    calc β = 1 * β := (one_mul β).symm
      _ = ((((c⁻¹ : E'ˣ) : E') : L) * ((c : E') : L)) * β := by rw [hcinv]
      _ = (((c⁻¹ : E'ˣ) : E') : L) * (((c : E') : L) * β) := by rw [mul_assoc]
      _ = ((((c⁻¹ : E'ˣ) : E') : L) * ρ₁) * α := by rw [hc', mul_assoc]
  · rintro ⟨ρ, hρR, hρ0, rfl⟩
    ext P
    simp only [mem_cosetSubgeometryPointSet_iff]
    constructor
    · rintro ⟨τ, hτR, hτ0, hmul0, rfl⟩
      refine ⟨τ * ρ⁻¹, mul_mem_subfieldProduct F L hτR (inv_mem_subfieldProduct F L hρR),
        mul_ne_zero hτ0 (inv_ne_zero hρ0), ?_, ?_⟩
      · simpa only [mul_assoc, inv_mul_cancel_left₀ hρ0] using hmul0
      · congr 1; simp only [mul_assoc, inv_mul_cancel_left₀ hρ0]
    · rintro ⟨τ, hτR, hτ0, hmul0, rfl⟩
      exact ⟨τ * ρ, mul_mem_subfieldProduct F L hτR hρR, mul_ne_zero hτ0 hρ0,
        by simpa only [mul_assoc] using hmul0, by congr 1; ring⟩

omit [Finite L] in
/-- Any two coset subgeometries (`β ≠ 0`) in `ℙ (subfieldLeft F L k) L` are either
equal or disjoint (`main.tex:224-227`). -/
theorem cosetSubgeometryPointSet_eq_or_disjoint {k : ℕ} {α β : L} (hβ : β ≠ 0) :
    cosetSubgeometryPointSet F L k α = cosetSubgeometryPointSet F L k β ∨
      Disjoint (cosetSubgeometryPointSet F L k α) (cosetSubgeometryPointSet F L k β) := by
  by_cases hcov : ∃ ρ ∈ subfieldProduct F L k, ρ ≠ 0 ∧ β = ρ * α
  · exact Or.inl ((cosetSubgeometryPointSet_eq_iff (F := F) (L := L) hβ).mpr hcov)
  · right
    rw [Set.disjoint_left]
    rintro P ⟨ρ₁, hρ₁R, hρ₁0, hmul₁0, rfl⟩ ⟨ρ₂, hρ₂R, hρ₂0, hmul₂0, hmk⟩
    let E' := subfieldLeft F L k
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff E' (ρ₂ * β) (ρ₁ * α) hmul₂0 hmul₁0).mp hmk
    have hc0 : ((c : E') : L) ≠ 0 := by
      intro h0
      exact c.ne_zero (Subtype.ext h0)
    apply hcov
    refine ⟨ρ₂⁻¹ * ((c : E') : L) * ρ₁,
      mul_mem_subfieldProduct F L
        (mul_mem_subfieldProduct F L (inv_mem_subfieldProduct F L hρ₂R)
          (mem_subfieldProduct_of_mem_left F L (c : E').2)) hρ₁R,
      mul_ne_zero (mul_ne_zero (inv_ne_zero hρ₂0) hc0) hρ₁0, ?_⟩
    have hc' : ((c : E') : L) * (ρ₁ * α) = ρ₂ * β := hc
    calc β = ρ₂⁻¹ * (ρ₂ * β) := by rw [← mul_assoc, inv_mul_cancel₀ hρ₂0, one_mul]
      _ = ρ₂⁻¹ * (((c : E') : L) * (ρ₁ * α)) := by rw [hc']
      _ = (ρ₂⁻¹ * ((c : E') : L) * ρ₁) * α := by ring

omit [Finite L] in
/-- The coset subgeometries `cosetSubgeometryPointSet F L k (α : L)` over `α : Lˣ` cover all of
`ℙ (subfieldLeft F L k) L`. -/
theorem iUnion_cosetSubgeometryPointSet_eq_univ (k : ℕ) :
    (⋃ α : Lˣ, cosetSubgeometryPointSet F L k (α : L)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun P ↦ Set.mem_iUnion.mpr ?_
  refine ⟨Units.mk0 P.rep P.rep_ne_zero, 1, one_mem_subfieldProduct F L k, one_ne_zero,
    by simpa using P.rep_ne_zero, ?_⟩
  simp [P.mk_rep]

omit [Finite L] in
/-- The family of coset subgeometry point sets
`{S | ∃ α : Lˣ, cosetSubgeometryPointSet F L k α = S}` forms a `Setoid.IsPartition` of
`ℙ (subfieldLeft F L k) L` (`main.tex:224-227`). -/
theorem isPartition_cosetSubgeometryPointSet (k : ℕ) :
    Setoid.IsPartition
      {S : Set (ℙ (subfieldLeft F L k) L) |
        ∃ α : Lˣ, cosetSubgeometryPointSet F L k (α : L) = S} := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro S₁ ⟨_, rfl⟩ S₂ ⟨β, rfl⟩ hne
    exact (cosetSubgeometryPointSet_eq_or_disjoint (F := F) (L := L) β.ne_zero).resolve_left hne
  · intro P
    have hP : P ∈ ⋃ α : Lˣ, cosetSubgeometryPointSet F L k (α : L) := by
      rw [iUnion_cosetSubgeometryPointSet_eq_univ]; trivial
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hP
    exact ⟨cosetSubgeometryPointSet F L k (α : L), ⟨α, rfl⟩, hα⟩
  · rintro ⟨α, hα_empty⟩
    let P : ℙ (subfieldLeft F L k) L := mk _ (1 * (α : L)) (by simp)
    have hmem : P ∈ cosetSubgeometryPointSet F L k (α : L) :=
      ⟨1, one_mem_subfieldProduct F L k, one_ne_zero, by simp, rfl⟩
    rw [hα_empty] at hmem
    exact hmem

/-- **Introductory `k = 3` Construction (`main.tex:190-194`, coset form)**: when
`Module.finrank F L = 6`, there exist two disjoint `F`-subgeometries in `ℙ (subfieldLeft F L 3) L`
($\mathrm{PG}(2, q^2)$) whose union is a projective strong `1`-blocking set of size
`2 * (q ^ 2 + q + 1)`. -/
theorem exists_two_disjoint_subgeometries_strongBlockingSet_coset
    (hdeg : Module.finrank F L = 6) :
    ∃ α : Fin 2 → L,
      (∀ i, α i ≠ 0) ∧
      (∀ i, IsSubgeometry (subfieldLeft F L 3) (cosetSubgeometrySubmodule F L 3 (α i))) ∧
      Disjoint (cosetSubgeometryPointSet F L 3 (α 0)) (cosetSubgeometryPointSet F L 3 (α 1)) ∧
      IsStrongBlockingSet (cosetSubgeometryUnion F L 3 α) 1 ∧
      (cosetSubgeometryUnion F L 3 α).ncard = 2 * (Nat.card F ^ 2 + Nat.card F + 1) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let E' := subfieldLeft F L 3
  let _ : Fintype E' := Fintype.ofFinite E'
  have h1_card : (cosetSubgeometryPointSet F L 3 (1 : L)).ncard =
      Nat.card F ^ 2 + Nat.card F + 1 := by
    have hmul := mul_ncard_cosetSubgeometryPointSet (F := F) (L := L) (k := 3)
      hdeg (one_ne_zero : (1 : L) ≠ 0)
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hfac : Nat.card F ^ 3 - 1 =
        (Nat.card F - 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
      zify [hq.le, Nat.one_le_pow 3 (Nat.card F) (by omega)]; ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1) hmul
  have huniv_card : (Set.univ : Set (ℙ E' L)).ncard =
      Nat.card F ^ 4 + Nat.card F ^ 2 + 1 := by
    have hcardE' : Nat.card E' = Nat.card F ^ 2 := by
      change Nat.card (subfieldLeft F L 3) = Nat.card F ^ 2
      rw [subfieldLeft_def, IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := L)
        ⟨3, by rw [hdeg]⟩]
    rw [ncard_univ_eq_qSum, finrank_over_subfieldLeft (F := F) (L := L) (k := 3) hdeg, hcardE',
      show (3 : ℕ) = 2 + 1 by rfl, qSum_succ, qSum_succ, qSum_one, pow_one]
    ring
  have hlt : (cosetSubgeometryPointSet F L 3 (1 : L)).ncard < (Set.univ : Set (ℙ E' L)).ncard := by
    rw [h1_card, huniv_card]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hpow : Nat.card F < Nat.card F ^ 4 :=
      calc Nat.card F < Nat.card F ^ 2 := by nlinarith
        _ ≤ Nat.card F ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hex_not : ∃ P : ℙ E' L, P ∉ cosetSubgeometryPointSet F L 3 (1 : L) := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set (ℙ E' L)) ⊆ cosetSubgeometryPointSet F L 3 (1 : L) :=
      fun P _ ↦ hall P
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨P, hP_not⟩ := hex_not
  let α : Fin 2 → L := ![1, P.rep]
  have hα_ne : ∀ i : Fin 2, α i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact P.rep_ne_zero
  have hdisj_pt : Disjoint (cosetSubgeometryPointSet F L 3 (α 0))
      (cosetSubgeometryPointSet F L 3 (α 1)) := by
    refine (cosetSubgeometryPointSet_eq_or_disjoint (F := F) (L := L)
      (hα_ne 1)).resolve_left fun heq ↦ hP_not ?_
    change P ∈ cosetSubgeometryPointSet F L 3 (α 0)
    rw [heq]
    refine ⟨1, one_mem_subfieldProduct F L 3, one_ne_zero,
      by simpa [α] using P.rep_ne_zero, ?_⟩
    simp [α]
  have hU0 : IsSubgeometry E' (cosetSubgeometrySubmodule F L 3 (α 0)) :=
    cosetSubgeometry_isSubgeometry hdeg (hα_ne 0)
  have hU1 : IsSubgeometry E' (cosetSubgeometrySubmodule F L 3 (α 1)) :=
    cosetSubgeometry_isSubgeometry hdeg (hα_ne 1)
  have hdisj_lin : Disjoint (linearSet E' (cosetSubgeometrySubmodule F L 3 (α 0)))
      (linearSet E' (cosetSubgeometrySubmodule F L 3 (α 1))) := by
    rwa [← cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne 0),
      ← cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne 1)]
  have hFE' : Module.finrank F E' = 2 := finrank_subfieldLeft (F := F) (L := L) (k := 3) hdeg
  have hE'L : Module.finrank E' L = 3 :=
    finrank_over_subfieldLeft (F := F) (L := L) (k := 3) hdeg
  obtain ⟨hstrong_lin, hcard_lin⟩ :=
    two_disjoint_subgeometries_isStrongBlockingSet hFE' hE'L hU0 hU1 hdisj_lin
  have hunion_eq : cosetSubgeometryUnion F L 3 α =
      linearSet E' (cosetSubgeometrySubmodule F L 3 (α 0)) ∪
        linearSet E' (cosetSubgeometrySubmodule F L 3 (α 1)) := by
    ext Q
    rw [mem_cosetSubgeometryUnion_iff, Fin.exists_fin_two, Set.mem_union,
      cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne 0),
      cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne 1)]
  exact ⟨α, hα_ne, fun i ↦ cosetSubgeometry_isSubgeometry hdeg (hα_ne i),
    hdisj_pt, hunion_eq ▸ hstrong_lin, hunion_eq ▸ hcard_lin⟩

end CosetPartitionAndK3

/-! ### 3. Splitting-Field Transfer and Intrinsic Corollaries in `PG(2, q^2)` & `PG(3, q^3)` -/

section SplittingFieldTransfer

private lemma splittingField_natCard_finrank (E : Type*) [Field E] [Finite E]
    {k : ℕ} (hk : 2 ≤ k) :
    let L := Polynomial.SplittingField
      (Polynomial.X ^ (Nat.card E ^ k) - Polynomial.X : Polynomial E)
    Nat.card L = Nat.card E ^ k ∧ Module.finrank E L = k := by
  classical
  set q := Nat.card E with hq_def
  let f : Polynomial E := Polynomial.X ^ (q ^ k) - Polynomial.X
  intro L
  have hq : 1 < q := Finite.one_lt_card
  have hqk : 1 < q ^ k := one_lt_pow₀ hq (by omega)
  have hf_deg : f.natDegree = q ^ k := by
    change (Polynomial.X ^ (q ^ k) - Polynomial.X : Polynomial E).natDegree = q ^ k
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hqk
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hf_deg]; omega)
  have hf_deriv : f.derivative = -1 := by
    have hcard0 : (q : E) = 0 := by
      let _ : Fintype E := Fintype.ofFinite E
      rw [hq_def, Nat.card_eq_fintype_card]
      exact FiniteField.cast_card_eq_zero E
    have hpow0 : ((q ^ k : ℕ) : E) = 0 := by
      rw [Nat.cast_pow, hcard0, zero_pow (by omega)]
    rw [show f = Polynomial.X ^ (q ^ k) - Polynomial.X from rfl,
      Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hpow0, Polynomial.C_0, zero_mul, zero_sub]
  have hf_sep : f.Separable := ⟨0, -1, by rw [hf_deriv]; ring⟩
  have hp_prime : (ringChar E).Prime := CharP.char_is_prime E (ringChar E)
  have hcharL : CharP L (ringChar E) :=
    charP_of_injective_algebraMap (algebraMap E L).injective (ringChar E)
  have hadd_pow (a b : L) : (a + b) ^ (q ^ k) = a ^ (q ^ k) + b ^ (q ^ k) := by
    let _ : Fact (ringChar E).Prime := ⟨hp_prime⟩
    let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
    have _ : ExpChar L (ringChar E) := ExpChar.prime hp_prime
    have hq_pow : q ^ k = ringChar E ^ (Module.finrank (ZMod (ringChar E)) E * k) := by
      rw [hq_def, Module.natCard_eq_pow_finrank (K := ZMod (ringChar E)) (V := E),
        Nat.card_zmod, pow_mul]
    have hexp := add_pow_expChar_pow a b (ringChar E) (Module.finrank (ZMod (ringChar E)) E * k)
    simpa only [← hq_pow] using hexp
  have hroot_iff (x : L) : x ∈ f.rootSet L ↔ x ^ (q ^ k) = x := by
    rw [Polynomial.mem_rootSet]
    simp only [hf_ne, ne_eq, not_false_eq_true, true_and, f, Polynomial.aeval_sub,
      Polynomial.aeval_X_pow, Polynomial.aeval_X, sub_eq_zero]
  let S : Subalgebra E L :=
    { carrier := {x : L | x ^ (q ^ k) = x}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ (q ^ k) = a * b; rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) ^ (q ^ k) = a + b; rw [hadd_pow, ha, hb]
      zero_mem' := zero_pow (by positivity)
      algebraMap_mem' := fun c ↦ by
        change (algebraMap E L c) ^ (q ^ k) = algebraMap E L c
        rw [← map_pow]
        congr 1
        let _ : Fintype E := Fintype.ofFinite E
        have h1 : c ^ q = c := by
          rw [hq_def, Nat.card_eq_fintype_card]
          exact FiniteField.pow_card c
        have hpow_c : ∀ m : ℕ, c ^ (q ^ m) = c := fun m ↦ by
          induction m with
          | zero => simp
          | succ r ih => rw [pow_succ, pow_mul, ih, h1]
        exact hpow_c k }
  have hsplit : Polynomial.IsSplittingField E L f :=
    show Polynomial.IsSplittingField E (Polynomial.SplittingField f) f from inferInstance
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : Subalgebra E L) = Algebra.adjoin E (f.rootSet L : Set L) :=
          hsplit.adjoin_rootSet.symm
      _ ≤ S := Algebra.adjoin_le fun x hx ↦ (hroot_iff x).mp hx
  have hall : ∀ x : L, x ^ (q ^ k) = x := fun x ↦ by
    change x ∈ S; rw [hStop]; exact Algebra.mem_top
  have hrootSet_univ : f.rootSet L = Set.univ := by ext x; simp [hroot_iff, hall x]
  have hcard_roots : (f.rootSet L).ncard = q ^ k := by
    have hcard_fin : (f.map (algebraMap E L)).roots.toFinset.card = q ^ k := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep.map),
        ← Polynomial.Splits.natDegree_eq_card_roots hsplit.splits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective, hf_deg]
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset, hcard_fin]
  have _ : FiniteDimensional E L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : Finite L := Module.finite_of_finite E
  have hcard_L : Nat.card L = q ^ k := by
    have h1 : (Set.univ : Set L).ncard = Nat.card L := Set.ncard_univ L
    rw [← hrootSet_univ] at h1
    exact h1.symm.trans hcard_roots
  have hfinrank : Module.finrank E L = k := by
    have hpow := Module.natCard_eq_pow_finrank (K := E) (V := L)
    rw [hcard_L] at hpow
    exact (Nat.pow_right_injective hq hpow).symm
  exact ⟨hcard_L, hfinrank⟩

private lemma transfer_subgeometries {F E V : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (k : ℕ) (hk : 2 ≤ k) (hFE : Module.finrank F E = k - 1) (hdim : Module.finrank E V = k)
    {L : Type*} [Field L] [Finite L] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (hEL : Module.finrank E L = k) (hFL : Module.finrank F L = k * (k - 1))
    {ι : Type*} (U' : ι → Submodule F L)
    (hU' : ∀ i, IsSubgeometry (subfieldLeft F L k) (U' i))
    (hstrong : IsStrongBlockingSet (⋃ i, linearSet (subfieldLeft F L k) (U' i)) 1) :
    ∃ U : ι → Submodule F V,
      (∀ i, IsSubgeometry E (U i)) ∧
      IsStrongBlockingSet (⋃ i, linearSet E (U i)) 1 ∧
      (⋃ i, linearSet E (U i)).ncard =
        (⋃ i, linearSet (subfieldLeft F L k) (U' i)).ncard := by
  have _ : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank E V)
  have _ : Finite V := Module.finite_of_finite E
  let E' := subfieldLeft F L k
  let e₀ : E ≃ₐ[F] (IsScalarTower.toAlgHom F E L).fieldRange :=
    AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E L)
  have hE'_eq : E' = (IsScalarTower.toAlgHom F E L).fieldRange := by
    apply (IntermediateField.eq_iff_finrank_eq _ _).mpr
    rw [finrank_subfieldLeft (F := F) (L := L) hFL]
    exact hFE.symm.trans e₀.toLinearEquiv.finrank_eq
  let eField : E' ≃ₐ[F] E := (IntermediateField.equivOfEq hE'_eq).trans e₀.symm
  have heField_val : ∀ c : E', (c : L) = algebraMap E L (eField c) := fun c ↦ by
    have h1 := congrArg (fun x : (IsScalarTower.toAlgHom F E L).fieldRange ↦ (x : L))
      (e₀.apply_symm_apply (IntermediateField.equivOfEq hE'_eq c))
    exact h1.symm
  have hdim_eq : Module.finrank E L = Module.finrank E V := hEL.trans hdim.symm
  let φ : L ≃ₗ[E] V := LinearEquiv.ofFinrankEq L V hdim_eq
  have hφ_ne : ∀ {v : L}, v ≠ 0 → φ v ≠ 0 := fun hv ↦ map_zero φ ▸ φ.injective.ne hv
  have hφ_symm_ne : ∀ {w : V}, w ≠ 0 → φ.symm w ≠ 0 :=
    fun hw ↦ map_zero φ.symm ▸ φ.symm.injective.ne hw
  have hφ_smul : ∀ (c : E') (v : L), φ (c • v) = eField c • φ v := fun c v ↦ by
    change φ (((c : E') : L) * v) = eField c • φ v
    rw [heField_val c, ← Algebra.smul_def]
    exact φ.map_smul (eField c) v
  have hφ_symm_smul : ∀ (a : E) (w : V), φ.symm (a • w) = eField.symm a • φ.symm w := fun a w ↦ by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_smul, eField.apply_symm_apply, φ.apply_symm_apply]
  let mapPtFun : ℙ E' L → ℙ E V := fun P ↦ mk E (φ P.rep) (hφ_ne P.rep_ne_zero)
  have hmapPtFun_mk : ∀ (v : L) (hv : v ≠ 0),
      mapPtFun (mk E' v hv) = mk E (φ v) (hφ_ne hv) := fun v hv ↦ by
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep E' v hv
    refine (mk_eq_mk_iff E (φ (mk E' v hv).rep) (φ v) _ _).mpr ?_
    refine ⟨Units.map eField.toMulEquiv.toMonoidHom c, ?_⟩
    rw [← hc]
    change (eField c : E) • φ v = φ ((c : E') • v)
    exact (hφ_smul c v).symm
  let invPtFun : ℙ E V → ℙ E' L := fun Q ↦ mk E' (φ.symm Q.rep) (hφ_symm_ne Q.rep_ne_zero)
  have hinvPtFun_mk : ∀ (w : V) (hw : w ≠ 0),
      invPtFun (mk E w hw) = mk E' (φ.symm w) (hφ_symm_ne hw) := fun w hw ↦ by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep E w hw
    refine (mk_eq_mk_iff E' (φ.symm (mk E w hw).rep) (φ.symm w) _ _).mpr ?_
    refine ⟨Units.map eField.symm.toMulEquiv.toMonoidHom a, ?_⟩
    rw [← ha]
    change (eField.symm a : E') • φ.symm w = φ.symm ((a : E) • w)
    exact (hφ_symm_smul a w).symm
  let mapPt : ℙ E' L ≃ ℙ E V :=
    { toFun := mapPtFun
      invFun := invPtFun
      left_inv := fun P ↦ by
        induction P using Projectivization.ind with | h v hv =>
        rw [hmapPtFun_mk, hinvPtFun_mk]
        congr 1; exact φ.symm_apply_apply v
      right_inv := fun Q ↦ by
        induction Q using Projectivization.ind with | h w hw =>
        rw [hinvPtFun_mk, hmapPtFun_mk]
        congr 1; exact φ.apply_symm_apply w }
  let U : ι → Submodule F V := fun i ↦ (U' i).map (φ.toLinearMap.restrictScalars F)
  have himg_lin : ∀ i, mapPt '' linearSet E' (U' i) = linearSet E (U i) := by
    intro i; ext Q; constructor
    · rintro ⟨P, ⟨v, hvU, hv0, rfl⟩, rfl⟩
      exact ⟨φ v, Submodule.mem_map_of_mem hvU, hφ_ne hv0, (hmapPtFun_mk v hv0).symm⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      obtain ⟨v, hvU, rfl⟩ := Submodule.mem_map.mp hw
      have hv0 : v ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
      exact ⟨mk E' v hv0, ⟨v, hvU, hv0, rfl⟩, hmapPtFun_mk v hv0⟩
  have himg_union :
      mapPt '' (⋃ i, linearSet E' (U' i)) = ⋃ i, linearSet E (U i) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr himg_lin
  refine ⟨U, fun i ↦ ?_, ?_, ?_⟩
  · rw [isSubgeometry_iff]
    obtain ⟨hdim_i, hspan_i⟩ := isSubgeometry_iff.mp (hU' i)
    refine ⟨?_, ?_⟩
    · change Module.finrank F ((U' i).map (φ.restrictScalars F).toLinearMap) = Module.finrank E V
      rw [LinearEquiv.finrank_map_eq (φ.restrictScalars F) (U' i), hdim_i,
        finrank_over_subfieldLeft (F := F) (L := L) hFL, hdim]
    · rw [span_linearSet]
      have hspan_top : Submodule.span E' (U' i : Set L) = ⊤ := by
        have h1 := congrArg Subspace.submodule (span_linearSet (E := E') (U' i) ▸ hspan_i)
        simpa [Subspace.submodule_span] using h1
      have hE_top : Submodule.span E (U i : Set V) = ⊤ := by
        refine eq_top_iff.mpr fun x _ ↦ ?_
        have hxL : φ.symm x ∈ Submodule.span E' (U' i : Set L) := by
          rw [hspan_top]; trivial
        have hmem_φ : ∀ y : L, y ∈ Submodule.span E' (U' i : Set L) →
            φ y ∈ Submodule.span E (U i : Set V) := fun y hy ↦ by
          induction hy using Submodule.span_induction with
          | mem v hv => exact Submodule.subset_span (Submodule.mem_map_of_mem hv)
          | zero => simp
          | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
          | smul c a _ ha =>
            rw [hφ_smul c a]
            exact Submodule.smul_mem _ (eField c) ha
        simpa using hmem_φ (φ.symm x) hxL
      rw [hE_top, Submodule.projectivization.map_top]
  · rw [isStrongBlockingSet_iff]
    intro S hS
    let S_L : Submodule E L := S.comap φ.toLinearMap
    let S' : Submodule E' L :=
      { carrier := (S_L : Set L)
        add_mem' := S_L.add_mem
        zero_mem' := S_L.zero_mem
        smul_mem' := fun c v hv ↦ by
          change φ (c • v) ∈ S
          rw [hφ_smul c v]
          exact S.smul_mem (eField c) hv }
    have hFE' : Module.finrank F E' = k - 1 := finrank_subfieldLeft (F := F) (L := L) hFL
    have hS_dim : Module.finrank E S = k - 1 := by
      have hq := Submodule.finrank_quotient_add_finrank S
      rw [hS, hdim] at hq; omega
    have hSL_dim : Module.finrank E S_L = k - 1 := by
      have heq : S_L = S.map φ.symm.toLinearMap := by
        ext x; simp [S_L]
      rw [heq, LinearEquiv.finrank_map_eq φ.symm S]
      exact hS_dim
    have hS'_F_dim : Module.finrank F S' = (k - 1) * (k - 1) := by
      change Module.finrank F (S'.restrictScalars F) = (k - 1) * (k - 1)
      have heq : (S'.restrictScalars F : Submodule F L) = S_L.restrictScalars F := rfl
      rw [heq]
      have hmul := Module.finrank_mul_finrank F E S_L
      rw [hFE, hSL_dim] at hmul
      exact hmul.symm
    have hS'_dim : Module.finrank E' S' = k - 1 := by
      have hmul := Module.finrank_mul_finrank F E' S'
      rw [hFE', hS'_F_dim] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k - 1) hmul
    have hS'_codim : Module.finrank E' (L ⧸ S') = 1 := by
      have hq := Submodule.finrank_quotient_add_finrank S'
      rw [hS'_dim, finrank_over_subfieldLeft (F := F) (L := L) hFL] at hq; omega
    have hspan_S' := hstrong S' hS'_codim
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, _, hvS⟩ ↦ hvS) ?_
    intro x hxS
    have hxS' : φ.symm x ∈ S' := by
      change φ (φ.symm x) ∈ S
      rwa [φ.apply_symm_apply]
    rw [← hspan_S'] at hxS'
    have hmem_φ : ∀ y : L,
        y ∈ Submodule.span E'
          {w : L | ∃ hw : w ≠ 0, mk E' w hw ∈ ⋃ i, linearSet E' (U' i) ∧ w ∈ S'} →
        φ y ∈ Submodule.span E
          {v : V | ∃ hv : v ≠ 0, mk E v hv ∈ ⋃ i, linearSet E (U i) ∧ v ∈ S} := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨hw0, hwU, hwS'⟩ := hw
        have hmem_im : mapPt (mk E' w hw0) ∈ ⋃ i, linearSet E (U i) :=
          himg_union ▸ ⟨mk E' w hw0, hwU, rfl⟩
        rw [show mapPt (mk E' w hw0) = mk E (φ w) (hφ_ne hw0) from
          hmapPtFun_mk w hw0] at hmem_im
        exact Submodule.subset_span ⟨hφ_ne hw0, hmem_im, hwS'⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [hφ_smul c a]
        exact Submodule.smul_mem _ (eField c) ha
    simpa using hmem_φ (φ.symm x) hxS'
  · rw [← himg_union, Set.ncard_image_of_injective _ mapPt.injective]

end SplittingFieldTransfer

/-! ### 4. Intrinsic Main Corollaries in `PG(2, q^2)` & `PG(3, q^3)` and `q = 7` Witness -/

section IntrinsicCorollaries

/-- **Introductory `k = 3` Construction (`main.tex:190-194`, intrinsic form)**: for any degree-`2`
finite field extension `E / F` and `3`-dimensional `E`-vector space `V`, there exist two
`F`-subgeometries in `ℙ E V` ($\mathrm{PG}(2, q^2)$) whose union is a strong `1`-blocking set of
size `2 * (Nat.card F ^ 2 + Nat.card F + 1)`. -/
theorem exists_two_disjoint_subgeometries_strongBlockingSet
    {F E V : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (hdeg : Module.finrank F E = 2) (hdim : Module.finrank E V = 3) :
    ∃ U₀ U₁ : Submodule F V,
      IsSubgeometry E U₀ ∧ IsSubgeometry E U₁ ∧
      IsStrongBlockingSet (linearSet E U₀ ∪ linearSet E U₁) 1 ∧
      (linearSet E U₀ ∪ linearSet E U₁).ncard =
        2 * (Nat.card F ^ 2 + Nat.card F + 1) := by
  let f : Polynomial E := Polynomial.X ^ (Nat.card E ^ 3) - Polynomial.X
  let L := Polynomial.SplittingField f
  obtain ⟨_, hEL⟩ := splittingField_natCard_finrank E (k := 3) (by omega)
  have _ : FiniteDimensional E L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : Finite L := Module.finite_of_finite E
  have hFL : Module.finrank F L = 6 := by
    have h1 := Module.finrank_mul_finrank F E L; rw [hdeg, hEL] at h1; exact h1.symm
  obtain ⟨α, hα_ne, hsub, _, hstrong_pt, hcard⟩ :=
    exists_two_disjoint_subgeometries_strongBlockingSet_coset (F := F) (L := L) hFL
  have hunion : (⋃ i : Fin 2, linearSet (subfieldLeft F L 3)
      (cosetSubgeometrySubmodule F L 3 (α i))) = cosetSubgeometryUnion F L 3 α := by
    ext P
    simp only [Set.mem_iUnion, mem_cosetSubgeometryUnion_iff]
    exact exists_congr fun i ↦ by
      rw [cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne i)]
  obtain ⟨U, hU_sub, hU_strong, hU_card⟩ := transfer_subgeometries (F := F) (E := E) (V := V)
    3 (by omega) hdeg hdim hEL (by rw [hFL]) (fun i ↦ cosetSubgeometrySubmodule F L 3 (α i))
    hsub (hunion ▸ hstrong_pt)
  have hunion_U : (⋃ i : Fin 2, linearSet E (U i)) = linearSet E (U 0) ∪ linearSet E (U 1) := by
    ext P; simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
  refine ⟨U 0, U 1, hU_sub 0, hU_sub 1, hunion_U ▸ hU_strong, ?_⟩
  rw [← hunion_U, hU_card, hunion, hcard]

/-- **Main Corollary (`main.tex:442-444`, intrinsic form)**: for any degree-`3` finite field
extension `E / F` ($\mathbb{F}_{q^3} / \mathbb{F}_q$) and `4`-dimensional `E`-vector space `V`
with `q = Nat.card F` satisfying `q = 7` or `q > 9` odd, there exist three `F`-subgeometries in
`ℙ E V` ($\mathrm{PG}(3, q^3)$) whose union is a projective strong `1`-blocking set of size
`3 * (q ^ 2 + 1) * (q + 1)`. Proved under standard Lean axioms. -/
theorem main_corollary
    {F E V : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (hdeg : Module.finrank F E = 3) (hdim : Module.finrank E V = 4)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ∃ U₀ U₁ U₂ : Submodule F V,
      IsSubgeometry E U₀ ∧ IsSubgeometry E U₁ ∧ IsSubgeometry E U₂ ∧
      IsStrongBlockingSet (linearSet E U₀ ∪ linearSet E U₁ ∪ linearSet E U₂) 1 ∧
      (linearSet E U₀ ∪ linearSet E U₁ ∪ linearSet E U₂).ncard =
        3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
  let f : Polynomial E := Polynomial.X ^ (Nat.card E ^ 4) - Polynomial.X
  let L := Polynomial.SplittingField f
  obtain ⟨_, hEL⟩ := splittingField_natCard_finrank E (k := 4) (by omega)
  have _ : FiniteDimensional E L := Polynomial.IsSplittingField.finiteDimensional L f
  have _ : Finite L := Module.finite_of_finite E
  have hFL : Module.finrank F L = 12 := by
    have h1 := Module.finrank_mul_finrank F E L; rw [hdeg, hEL] at h1; exact h1.symm
  obtain ⟨α, hsub, hstrong_pt, hcard⟩ :=
    exists_three_subgeometries_strongBlockingSet (F := F) (L := L) hFL hq
  have hα_ne : ∀ i : Fin 3, α i ≠ 0 := fun i hi ↦ by
    have h0 := (hsub i).1
    have hbot : cosetSubgeometrySubmodule F L 4 (α i) = ⊥ := by
      ext v
      simp only [mem_cosetSubgeometrySubmodule_iff, Submodule.mem_bot, hi, mul_zero]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hv ↦ ⟨0, zero_mem _, hv.symm⟩⟩
    rw [hbot, finrank_bot, finrank_over_subfieldLeft (F := F) (L := L) (k := 4) hFL] at h0
    omega
  have hunion : (⋃ i : Fin 3, linearSet (subfieldLeft F L 4)
      (cosetSubgeometrySubmodule F L 4 (α i))) = cosetSubgeometryUnion F L 4 α := by
    ext P
    simp only [Set.mem_iUnion, mem_cosetSubgeometryUnion_iff]
    exact exists_congr fun i ↦ by
      rw [cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) (hα_ne i)]
  obtain ⟨U, hU_sub, hU_strong, hU_card⟩ := transfer_subgeometries (F := F) (E := E) (V := V)
    4 (by omega) hdeg hdim hEL (by rw [hFL]) (fun i ↦ cosetSubgeometrySubmodule F L 4 (α i))
    hsub (hunion ▸ hstrong_pt)
  have hunion_U : (⋃ i : Fin 3, linearSet E (U i)) =
      linearSet E (U 0) ∪ linearSet E (U 1) ∪ linearSet E (U 2) := by
    ext P
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Set.mem_union,
      IsEmpty.exists_iff, or_false]
    tauto
  refine ⟨U 0, U 1, U 2, hU_sub 0, hU_sub 1, hU_sub 2, hunion_U ▸ hU_strong, ?_⟩
  rw [← hunion_U, hU_card, hunion, hcard]

/-- **Main Corollary (`main.tex:442-444`, `Fin 4 → E` coordinate form)**:
for any degree-`3` finite field extension `E / F` with `q = Nat.card F` satisfying `q = 7` or
`q > 9` odd, there exist three `F`-subgeometries in `ℙ E (Fin 4 → E)` whose union is a strong
`1`-blocking set of size `3 * (q ^ 2 + 1) * (q + 1)`. Proved under standard Lean axioms. -/
theorem main_corollary_fin_four
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ∃ U₀ U₁ U₂ : Submodule F (Fin 4 → E),
      IsSubgeometry E U₀ ∧ IsSubgeometry E U₁ ∧ IsSubgeometry E U₂ ∧
      IsStrongBlockingSet (linearSet E U₀ ∪ linearSet E U₁ ∪ linearSet E U₂) 1 ∧
      (linearSet E U₀ ∪ linearSet E U₁ ∪ linearSet E U₂).ncard =
        3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
  have hdim : Module.finrank E (Fin 4 → E) = 4 := by
    rw [Module.finrank_fin_fun]
  exact main_corollary hdeg hdim hq

/-- **Minimal linear code corollary (`main.tex:160-162` & `442-444`, intrinsic `E` form)**:
for any degree-`3` finite field extension `E / F` with `q = Nat.card F` satisfying `q = 7` or
`q > 9` odd, there exists a generator matrix
`G : Matrix (Fin 4) (Fin (3 * (q ^ 2 + 1) * (q + 1))) E` with linearly independent rows and
nonzero columns whose row space `G.generatedBy` is a `1`-minimal linear code over `E`
($\mathbb{F}_{q^3}$). Proved under standard Lean axioms. -/
theorem exists_minimalCode_of_finrank_three
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ∃ G : Matrix (Fin 4) (Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1))) E,
      LinearIndependent E G.row ∧
      (∀ j, G.col j ≠ 0) ∧
      G.generatedBy.IsMinimalCode 1 := by
  classical
  obtain ⟨U₀, U₁, U₂, _, _, _, hblock, hcard⟩ := main_corollary_fin_four hdeg hq
  let B : Set (ℙ E (Fin 4 → E)) := linearSet E U₀ ∪ linearSet E U₁ ∪ linearSet E U₂
  have _ : Fintype B := Fintype.ofFinite B
  have hBcard : Fintype.card B = 3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcard
  let e : Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1)) ≃ B :=
    (Fintype.equivFinOfCardEq hBcard).symm
  let G : Matrix (Fin 4) (Fin (3 * (Nat.card F ^ 2 + 1) * (Nat.card F + 1))) E :=
    Matrix.of fun i j ↦ ((e j).1).rep i
  have hcol : ∀ j, G.col j ≠ 0 := fun j ↦ ((e j).1).rep_ne_zero
  have hrange : Set.range (fun j ↦ mk E (G.col j) (hcol j)) = B := by
    ext P; constructor
    · rintro ⟨j, rfl⟩
      have hrep : G.col j = ((e j).1).rep := by ext i; simp [G]
      dsimp only; simp_rw [hrep]; rw [(e j).1.mk_rep]; exact (e j).2
    · intro hP; refine ⟨e.symm ⟨P, hP⟩, ?_⟩
      have hrep : G.col (e.symm ⟨P, hP⟩) = P.rep := by ext i; simp [G, e]
      dsimp only; simp_rw [hrep]; exact P.mk_rep
  have hrow : LinearIndependent E G.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hc0; push Not at hc0; obtain ⟨i₀, hi₀⟩ := hc0
    let φ : (Fin 4 → E) →ₗ[E] E :=
      { toFun := fun v ↦ ∑ i : Fin 4, c i * v i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have hsurj : Function.Surjective φ := fun y ↦ ⟨Pi.single i₀ (y * (c i₀)⁻¹), by
      change ∑ i : Fin 4, c i * (Pi.single i₀ (y * (c i₀)⁻¹) : Fin 4 → E) i = y
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, mul_left_comm,
        mul_inv_cancel₀ hi₀, mul_one]⟩
    let S : Submodule E (Fin 4 → E) := LinearMap.ker φ
    have hSdim : Module.finrank E ((Fin 4 → E) ⧸ S) = 1 := by
      rw [(LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]
    have hcolS : ∀ j, G.col j ∈ S := fun j ↦ by
      change ∑ i : Fin 4, c i * G i j = 0
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun hc j
    have hB_le_S : ∀ S' : Submodule E (Fin 4 → E),
        Module.finrank E ((Fin 4 → E) ⧸ S') = 1 → S' = S := by
      intro S' hS'dim
      have hsub : {v : Fin 4 → E | ∃ (hv : v ≠ 0), mk E v hv ∈ B ∧ v ∈ S'} ⊆ (S : Set _) := by
        rintro v ⟨hv, hvB, _⟩
        rw [← hrange] at hvB; obtain ⟨j, hj⟩ := hvB
        obtain ⟨u, hu⟩ := (mk_eq_mk_iff E (G.col j) v (hcol j) hv).mp hj
        rw [← inv_smul_smul u v, hu, Units.smul_def]; exact S.smul_mem _ (hcolS j)
      have hle : S' ≤ S := by rw [← hblock S' hS'dim]; exact Submodule.span_le.mpr hsub
      have hfinS : Module.finrank E S = 3 := by
        have hq := Submodule.finrank_quotient_add_finrank S
        rw [hSdim, Module.finrank_fin_fun] at hq; omega
      have hfinS' : Module.finrank E S' = 3 := by
        have hq := Submodule.finrank_quotient_add_finrank S'
        rw [hS'dim, Module.finrank_fin_fun] at hq; omega
      exact Submodule.eq_of_le_of_finrank_eq hle (hfinS'.trans hfinS.symm)
    let H : Fin 4 → Submodule E (Fin 4 → E) := fun k ↦
      LinearMap.ker (LinearMap.proj k : (Fin 4 → E) →ₗ[E] E)
    have hHdim : ∀ k : Fin 4, Module.finrank E ((Fin 4 → E) ⧸ H k) = 1 := fun k ↦ by
      have hksurj : Function.Surjective (LinearMap.proj k : (Fin 4 → E) →ₗ[E] E) :=
        fun y ↦ ⟨Pi.single k y, by simp⟩
      rw [(LinearMap.quotKerEquivOfSurjective _ hksurj).finrank_eq, Module.finrank_self]
    have h01 : H 0 = H 1 := (hB_le_S (H 0) (hHdim 0)).trans (hB_le_S (H 1) (hHdim 1)).symm
    have hmem0 : (Pi.single (1 : Fin 4) (1 : E)) ∈ H 0 := by simp [H]
    rw [h01] at hmem0; simp [H] at hmem0
  refine ⟨G, hrow, hcol, (Matrix.generatedBy_isMinimalCode_iff_projective_isStrongBlockingSet_cols
    hrow hcol 1).mpr (hrange.symm ▸ hblock)⟩

end IntrinsicCorollaries

section ConcreteWitnessQ7

/-- **Concrete `q = 7` witness (`main.tex:442-444`)**: over `F = ZMod 7` and
`E = @GaloisField 7 ⟨by decide⟩ 3` ($\mathbb{F}_{343}$), there exist three
$\mathbb{F}_7$-subgeometries in $\mathbb{P}_{\mathbb{F}_{343}}(\mathbb{F}_{343}^4)$ whose union is
a strong `1`-blocking set of cardinality `3 * (7^2 + 1) * (7 + 1) = 1200`. Proved under standard
Lean axioms. -/
theorem main_corollary_galoisField_seven_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ U₀ U₁ U₂ : Submodule (ZMod 7) (Fin 4 → GaloisField 7 3),
      IsSubgeometry (GaloisField 7 3) U₀ ∧ IsSubgeometry (GaloisField 7 3) U₁ ∧
      IsSubgeometry (GaloisField 7 3) U₂ ∧
      IsStrongBlockingSet
        (linearSet (GaloisField 7 3) U₀ ∪ linearSet (GaloisField 7 3) U₁ ∪
          linearSet (GaloisField 7 3) U₂) 1 ∧
      (linearSet (GaloisField 7 3) U₀ ∪ linearSet (GaloisField 7 3) U₁ ∪
          linearSet (GaloisField 7 3) U₂).ncard = 1200 := by
  intro _
  have hdeg : Module.finrank (ZMod 7) (GaloisField 7 3) = 3 := GaloisField.finrank 7 (by decide)
  have hq : Nat.card (ZMod 7) = 7 ∨ (9 < Nat.card (ZMod 7) ∧ Odd (Nat.card (ZMod 7))) :=
    Or.inl (Nat.card_zmod 7)
  simpa [Nat.card_zmod] using main_corollary_fin_four hdeg hq

/-- **Concrete `q = 7` minimal code witness**: over `GaloisField 7 3` ($\mathbb{F}_{343}$),
there exists a `[1200, 4]_{343}` generator matrix `G` with linearly independent rows and nonzero
columns generating a `1`-minimal linear code. Proved under standard Lean axioms. -/
theorem exists_minimalCode_galoisField_seven_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ G : Matrix (Fin 4) (Fin 1200) (GaloisField 7 3),
      LinearIndependent (GaloisField 7 3) G.row ∧
      (∀ j, G.col j ≠ 0) ∧
      G.generatedBy.IsMinimalCode 1 := by
  intro _
  have hdeg : Module.finrank (ZMod 7) (GaloisField 7 3) = 3 := GaloisField.finrank 7 (by decide)
  have hq : Nat.card (ZMod 7) = 7 ∨ (9 < Nat.card (ZMod 7) ∧ Odd (Nat.card (ZMod 7))) :=
    Or.inl (Nat.card_zmod 7)
  have h := exists_minimalCode_of_finrank_three hdeg hq
  have hn : 3 * (Nat.card (ZMod 7) ^ 2 + 1) * (Nat.card (ZMod 7) + 1) = 1200 := by
    rw [Nat.card_zmod]; norm_num
  rwa [hn] at h

end ConcreteWitnessQ7

end Papers.arxiv_2511_15372
