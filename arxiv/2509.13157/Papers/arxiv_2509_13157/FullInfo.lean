module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_13157.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Full-Information Protocols and Chromatic Subdivisions (`arXiv:2509.13157`)

This module formalizes Sections 3 and 4.1–4.3 of Toyos-Marfurt and Kuznetsov,
*"Space-Time Trade-off in Bounded Iterated Memory"* (`arXiv:2509.13157`):

## Main results

* `Papers.arxiv_2509_13157.lemma_FIP_prop_mesh` (Lemma 2, `lemma:FIP_prop_mesh`,
  `main.tex:490-513`): in one round of `FI_P`, no two distinct vertices can both observe only
  their own input.
* `Papers.arxiv_2509_13157.lemma_FIP_prop_cap` (Lemma 3, `lemma:FIP_prop_cap`,
  `main.tex:515-539`) and `iterFIStep_inter_eq`: full-information protocol maps preserve
  subcomplex intersections, `Ξ_{FI_P}^r(A ∩ B) = Ξ_{FI_P}^r(A) ∩ Ξ_{FI_P}^r(B)`.
* `Papers.arxiv_2509_13157.lemma_lateResultLowerBound` (Lemma 6, `lemma:lateResultLowerBound`,
  `main.tex:756-791`): for every write-read pattern `P ∈ {IC, IAS, IIS}`, finite chromatic complex
  `I`, vertex `v`, and `r`, `deg(Ξ_{FI_P}^r(I), v_r) ≥ deg(Ch^r(I), v_r)`.
* `Papers.arxiv_2509_13157.deg_chromaticSubdiv_corner`: exact degree formula
  `deg(Ch(K), corner(v)) = ∑_{σ ∈ K, v ∈ σ} (|σ| - 1)`.
* `Papers.arxiv_2509_13157.deg_iterChromaticSubdiv_stdSimplex_two`: exact closed form
  `deg(Ch^r(Δ²), v_r) = 3^r + 1` for every `r : ℕ`.
* `Papers.arxiv_2509_13157.deg_iterChromaticSubdiv_stdSimplex_ge`: for every `n ≥ 2` and
  `r ≥ 1`, `deg(Ch^r(Δ^n), v_r) ≥ n * (n! + 1)^(r - 1)`.
* `Papers.arxiv_2509_13157.refute_lemma_asymp_boundf` (refutation of Lemma 1,
  `lemma:asymp_boundf`, `main.tex:309-314`): for every `n ≥ 2`, there exist no `C : ℝ` and
  `r₀ : ℕ` with `deg(Ch^r(Δ^n), v_r) ≤ C * ((n!)^(r - 1) * 2^n * n)` for all `r > max 1 r₀`,
  refuting the claimed `Θ((n!)^(r - 1) * 2^n * n)` upper bound.
-/

public section

namespace Papers.arxiv_2509_13157

open Finset

/-! ### Lemma 2: No-Solo-Edge Property (`lemma:FIP_prop_mesh`) -/

/-- **Lemma 2** (`lemma:FIP_prop_mesh`, `main.tex:490-513`): for any write-read pattern
`P ∈ {IC, IAS, IIS}`, chromatic input complex `I`, and distinct vertices `v ≠ w`, the pair of
solo-execution vertices `{cornerVertex I v, cornerVertex I w}` is not a face of `Ξ_{FI_P}(I)`. -/
theorem lemma_FIP_prop_mesh {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    (P : WriteReadPattern) (I : ChromaticComplex V Proc) {v w : V} (hne : v ≠ w) :
    ({cornerVertex I v, cornerVertex I w} : Finset (Proc × Finset V)) ∉ (fiStep P I).complex := by
  rw [mem_fiStep_iff]
  rintro ⟨-, σ, hσ, S, hS, hτ⟩
  have hv := hτ (cornerVertex I v) (Finset.mem_insert_self _ _)
  have hw := hτ (cornerVertex I w) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [cornerVertex_eq] at hv hw
  have hv_mem : v ∈ σ := by
    have hv' : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
    rw [hv.2, Finset.mem_filter] at hv'
    exact hv'.1
  have hw_mem : w ∈ σ := by
    have hw' : w ∈ ({w} : Finset V) := Finset.mem_singleton_self w
    rw [hw.2, Finset.mem_filter] at hw'
    exact hw'.1
  rcases P.no_mutual_miss hS hv.1 hw.1 with hvw | hwv
  · have hv_in_w : v ∈ ({w} : Finset V) := by
      rw [hw.2, Finset.mem_filter]
      exact ⟨hv_mem, hvw⟩
    exact hne (Finset.mem_singleton.mp hv_in_w)
  · have hw_in_v : w ∈ ({v} : Finset V) := by
      rw [hv.2, Finset.mem_filter]
      exact ⟨hw_mem, hwv⟩
    exact hne (Finset.mem_singleton.mp hw_in_v).symm

/-- Iterated version of Lemma 2: after any positive number `r ≥ 1` of rounds of `FI_P`, the corner
vertices corresponding to distinct input vertices `v ≠ w` are never adjacent in `Ξ_{FI_P}^r(I)`. -/
theorem iterFIStep_no_solo_edge.{u} {V Proc : Type u} [DecidableEq V] [DecidableEq Proc]
    (P : WriteReadPattern) (I : ChromaticComplex V Proc) {v w : V} (hne : v ≠ w) :
    ∀ r : ℕ, 0 < r →
      ({iterCornerVertex I r v, iterCornerVertex I r w} : Finset (ChVertex V Proc r)) ∉
        (iterFIStep P I r).complex
  | 0, hr => absurd hr (Nat.lt_irrefl 0)
  | r + 1, _ => by
    have hcol := iterChromaticSubdiv_color_eq_iterFIStep P I r
    have hne_r : iterCornerVertex I r v ≠ iterCornerVertex I r w := fun h =>
      hne (iterCornerVertex_injective I r h)
    rw [iterFIStep_succ, iterCornerVertex_succ, iterCornerVertex_succ]
    have hc1 : cornerVertex (iterChromaticSubdiv I r) (iterCornerVertex I r v) =
        cornerVertex (iterFIStep P I r) (iterCornerVertex I r v) := by
      simp only [cornerVertex_eq, hcol]
    have hc2 : cornerVertex (iterChromaticSubdiv I r) (iterCornerVertex I r w) =
        cornerVertex (iterFIStep P I r) (iterCornerVertex I r w) := by
      simp only [cornerVertex_eq, hcol]
    rw [hc1, hc2]
    exact lemma_FIP_prop_mesh P (iterFIStep P I r) hne_r

/-! ### Lemma 3: Intersection Preservation (`lemma:FIP_prop_cap`) -/

/-- **Lemma 3** (`lemma:FIP_prop_cap`, `main.tex:515-539`): for any write-read pattern
`P ∈ {IC, IAS, IIS}` and subcomplexes `A, B ≤ I`, the full-information protocol map preserves
intersections: `Ξ_{FI_P}(A ∩ B) = Ξ_{FI_P}(A) ∩ Ξ_{FI_P}(B)`. -/
theorem lemma_FIP_prop_cap {V Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) (I : ChromaticComplex V Proc)
    (A B : PreAbstractSimplicialComplex V) (hA : A ≤ I.complex) (hB : B ≤ I.complex) :
    (fiStep P (I.subcomplex (A ⊓ B) (inf_le_left.trans hA))).complex =
      (fiStep P (I.subcomplex A hA)).complex ⊓ (fiStep P (I.subcomplex B hB)).complex := by
  classical
  apply le_antisymm
  · refine le_inf ?_ ?_
    · exact fiStep_mono_complex P (by simp [inf_le_left]) (by simp)
    · exact fiStep_mono_complex P (by simp [inf_le_right]) (by simp)
  · rintro τ ⟨hτA, hτB⟩
    change τ ∈ (fiStep P (I.subcomplex A hA)).complex at hτA
    change τ ∈ (fiStep P (I.subcomplex B hB)).complex at hτB
    change τ ∈ (fiStep P (I.subcomplex (A ⊓ B) (inf_le_left.trans hA))).complex
    rw [mem_fiStep_iff] at hτA hτB ⊢
    obtain ⟨hne, σA, hσA, S, hS, hviewA⟩ := hτA
    obtain ⟨_, σB, hσB, _, _, hviewB⟩ := hτB
    simp only [ChromaticComplex.subcomplex_complex] at hσA hσB ⊢
    simp only [ChromaticComplex.subcomplex_color] at hS hviewA hviewB ⊢
    let σ₀ : Finset V := τ.biUnion Prod.snd
    have hσ₀_ne : σ₀.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxU, hx2⟩ := hviewA x hx
      obtain ⟨v, hvσA, hvcol⟩ := Finset.mem_image.mp hxU
      have hvx : v ∈ x.2 := by
        rw [hx2, Finset.mem_filter]
        exact ⟨hvσA, hvcol.symm ▸ P.self_mem_of_allows hS hxU⟩
      exact ⟨v, Finset.mem_biUnion.mpr ⟨x, hx, hvx⟩⟩
    have hσ₀_sub_A : σ₀ ⊆ σA := by
      intro v hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      rw [(hviewA x hx).2, Finset.mem_filter] at hvx
      exact hvx.1
    have hσ₀_sub_B : σ₀ ⊆ σB := by
      intro v hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      rw [(hviewB x hx).2, Finset.mem_filter] at hvx
      exact hvx.1
    have hσ₀_mem : σ₀ ∈ A ⊓ B :=
      ⟨(A.isRelLowerSet_faces hσA).2 hσ₀_sub_A hσ₀_ne,
       (B.isRelLowerSet_faces hσB).2 hσ₀_sub_B hσ₀_ne⟩
    let W : Finset Proc := σ₀.image I.color
    have hW_sub : W ⊆ σA.image I.color := Finset.image_subset_image hσ₀_sub_A
    let S' : Proc → Finset Proc := fun p => if p ∈ W then S p ∩ W else ∅
    have hS' : P.Allows W S' := P.allows_restrict hW_sub hS
    refine ⟨hne, σ₀, hσ₀_mem, S', hS', fun x hx => ?_⟩
    obtain ⟨hxU, hx2⟩ := hviewA x hx
    obtain ⟨v₀, hv₀σA, hv₀col⟩ := Finset.mem_image.mp hxU
    have hv₀_x : v₀ ∈ x.2 := by
      rw [hx2, Finset.mem_filter]
      exact ⟨hv₀σA, hv₀col.symm ▸ P.self_mem_of_allows hS hxU⟩
    have hxW : x.1 ∈ W := Finset.mem_image.mpr
      ⟨v₀, Finset.mem_biUnion.mpr ⟨x, hx, hv₀_x⟩, hv₀col⟩
    refine ⟨hxW, ?_⟩
    ext v
    simp only [Finset.mem_filter, S', hxW, ↓reduceIte, Finset.mem_inter]
    constructor
    · intro hvx
      have hv₀ : v ∈ σ₀ := Finset.mem_biUnion.mpr ⟨x, hx, hvx⟩
      have hv_f := hvx
      rw [hx2, Finset.mem_filter] at hv_f
      exact ⟨hv₀, hv_f.2, Finset.mem_image_of_mem I.color hv₀⟩
    · rintro ⟨hv₀, hvS, _⟩
      rw [hx2, Finset.mem_filter]
      exact ⟨hσ₀_sub_A hv₀, hvS⟩

private theorem iterFIStep_subcomplex_le.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (I : ChromaticComplex V Proc)
    (A : PreAbstractSimplicialComplex V) (hA : A ≤ I.complex) :
    ∀ r : ℕ, (iterFIStep P (I.subcomplex A hA) r).complex ≤ (iterFIStep P I r).complex
  | 0 => by rw [iterFIStep_zero, iterFIStep_zero, ChromaticComplex.subcomplex_complex]; exact hA
  | r + 1 => by
    rw [iterFIStep_succ, iterFIStep_succ]
    exact fiStep_mono_complex P (iterFIStep_subcomplex_le P I A hA r)
      (iterFIStep_color_eq P (ChromaticComplex.subcomplex_color hA) r)

/-- Iterated version of Lemma 3: for every `r : ℕ`, `Ξ_{FI_P}^r(A ∩ B) = Ξ_{FI_P}^r(A) ∩
Ξ_{FI_P}^r(B)`. -/
theorem iterFIStep_inter_eq.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (I : ChromaticComplex V Proc)
    (A B : PreAbstractSimplicialComplex V) (hA : A ≤ I.complex) (hB : B ≤ I.complex) :
    ∀ r : ℕ,
      (iterFIStep P (I.subcomplex (A ⊓ B) (inf_le_left.trans hA)) r).complex =
        (iterFIStep P (I.subcomplex A hA) r).complex ⊓
          (iterFIStep P (I.subcomplex B hB) r).complex
  | 0 => by
    simp only [iterFIStep_zero, ChromaticComplex.subcomplex_complex]
    rfl
  | r + 1 => by
    have ih := iterFIStep_inter_eq P I A B hA hB r
    have hA_le := iterFIStep_subcomplex_le P I A hA r
    have hB_le := iterFIStep_subcomplex_le P I B hB r
    have hsubA : iterFIStep P (I.subcomplex A hA) r =
        (iterFIStep P I r).subcomplex (iterFIStep P (I.subcomplex A hA) r).complex hA_le := by
      apply ChromaticComplex.ext
      · exact (ChromaticComplex.subcomplex_complex hA_le).symm
      · rw [ChromaticComplex.subcomplex_color]
        exact iterFIStep_color_eq P (ChromaticComplex.subcomplex_color hA) r
    have hsubB : iterFIStep P (I.subcomplex B hB) r =
        (iterFIStep P I r).subcomplex (iterFIStep P (I.subcomplex B hB) r).complex hB_le := by
      apply ChromaticComplex.ext
      · exact (ChromaticComplex.subcomplex_complex hB_le).symm
      · rw [ChromaticComplex.subcomplex_color]
        exact iterFIStep_color_eq P (ChromaticComplex.subcomplex_color hB) r
    have hsubAB : iterFIStep P (I.subcomplex (A ⊓ B) (inf_le_left.trans hA)) r =
        (iterFIStep P I r).subcomplex
          ((iterFIStep P (I.subcomplex A hA) r).complex ⊓
            (iterFIStep P (I.subcomplex B hB) r).complex)
          (inf_le_left.trans hA_le) := by
      apply ChromaticComplex.ext
      · rw [ChromaticComplex.subcomplex_complex, ih]
      · rw [ChromaticComplex.subcomplex_color]
        exact iterFIStep_color_eq P (ChromaticComplex.subcomplex_color _) r
    rw [iterFIStep_succ, iterFIStep_succ, iterFIStep_succ, hsubAB]
    have hcap := lemma_FIP_prop_cap P (iterFIStep P I r)
      (iterFIStep P (I.subcomplex A hA) r).complex
      (iterFIStep P (I.subcomplex B hB) r).complex hA_le hB_le
    rw [← hsubA, ← hsubB] at hcap
    exact hcap

/-! ### Finiteness Preservation and Lemma 6 (`lemma:lateResultLowerBound`) -/

/-- One round of `FI_P` preserves finiteness of the face set. -/
theorem finite_faces_fiStep {V Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) :
    (fiStep P K).complex.faces.Finite := by
  classical
  let verts : Finset (Proc × Finset V) :=
    hfin.toFinset.biUnion fun σ => (σ.image K.color).product ({σ} : Finset (Finset V))
  refine (verts.powerset.finite_toSet).subset fun τ hτ => ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  change τ ∈ (fiStep P K).complex at hτ
  rw [mem_fiStep_iff] at hτ
  obtain ⟨-, σ, hσ, S, hS, hview⟩ := hτ
  intro x hx
  obtain ⟨hxU, hx2⟩ := hview x hx
  obtain ⟨v, hvσ, hvcol⟩ := Finset.mem_image.mp hxU
  have hv_mem : v ∈ x.2 := by
    rw [hx2, Finset.mem_filter]
    exact ⟨hvσ, hvcol.symm ▸ P.self_mem_of_allows hS hxU⟩
  have hx2_face : x.2 ∈ K.complex :=
    (K.complex.isRelLowerSet_faces hσ).2 (hx2 ▸ Finset.filter_subset _ _) ⟨v, hv_mem⟩
  refine Finset.mem_biUnion.mpr
    ⟨x.2, hfin.mem_toFinset.mpr hx2_face, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨v, hv_mem, hvcol⟩
  · exact Finset.mem_singleton_self x.2

/-- One chromatic subdivision step preserves finiteness of the face set. -/
theorem finite_faces_chromaticSubdiv {V Proc : Type*}
    {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) :
    (chromaticSubdiv K).complex.faces.Finite := by
  classical
  rw [← fiStep_iis_eq_chromaticSubdiv]
  exact finite_faces_fiStep .iis hfin

/-- Iterated `FI_P` preserves finiteness of the face set. -/
theorem finite_faces_iterFIStep.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) :
    ∀ r : ℕ, (iterFIStep P K r).complex.faces.Finite
  | 0 => by rw [iterFIStep_zero]; exact hfin
  | r + 1 => by rw [iterFIStep_succ]; exact finite_faces_fiStep P (finite_faces_iterFIStep P hfin r)

/-- Iterated chromatic subdivision preserves finiteness of the face set. -/
theorem finite_faces_iterChromaticSubdiv.{u} {V Proc : Type u}
    {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) (r : ℕ) :
    (iterChromaticSubdiv K r).complex.faces.Finite := by
  classical
  rw [← iterFIStep_iis_eq_iterChromaticSubdiv]
  exact finite_faces_iterFIStep .iis hfin r

/-- Every vertex of a finite-face chromatic complex has finitely many neighbors. -/
theorem finite_neighborSet_of_finite_faces {V Proc : Type*}
    {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) (v : V) :
    (K.neighborSet v).Finite := by
  classical
  refine (hfin.toFinset.biUnion id).finite_toSet.subset fun u hu => ?_
  change u ∈ K.neighborSet v at hu
  rw [ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff] at hu
  obtain ⟨_, σ, hσ, _, huσ⟩ := hu
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨σ, hfin.mem_toFinset.mpr hσ, huσ⟩)

/-- **Lemma 6** (`lemma:lateResultLowerBound`, `main.tex:756-791`): for every write-read pattern
`P ∈ {IC, IAS, IIS}`, finite chromatic input complex `I`, vertex `v`, and `r : ℕ`,
`deg(Ξ_{FI_P}^r(I), v_r) ≥ deg(Ch^r(I), v_r)`. -/
theorem lemma_lateResultLowerBound.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) {I : ChromaticComplex V Proc} (hfin : I.complex.faces.Finite)
    (v : V) (r : ℕ) :
    (iterChromaticSubdiv I r).deg (iterCornerVertex I r v) ≤
      (iterFIStep P I r).deg (iterCornerVertex I r v) :=
  ChromaticComplex.deg_mono (iterChromaticSubdiv_le_iterFIStep P I r)
    (finite_neighborSet_of_finite_faces (finite_faces_iterFIStep P hfin r) _)

/-! ### Exact Corner Degree in Chromatic Subdivisions and Refutation of Lemma 1 -/

/-- Exact characterization of neighbors of a corner vertex `cornerVertex K v` in `Ch(K)`:
`(c, σ)` is adjacent to `(color v, {v})` iff `σ ∈ K`, `v ∈ σ`, `c ∈ σ.image color`, and
`c ≠ color v`. -/
theorem adj_chromaticSubdiv_corner_iff {V Proc : Type*} [DecidableEq Proc]
    {K : ChromaticComplex V Proc} {v : V} (hv : K.IsVertex v) {x : Proc × Finset V} :
    (chromaticSubdiv K).Adj (cornerVertex K v) x ↔
      x.2 ∈ K.complex ∧ v ∈ x.2 ∧ x.1 ∈ x.2.image K.color ∧ x.1 ≠ K.color v := by
  classical
  rw [ChromaticComplex.adj_iff_pair_mem, mem_chromaticSubdiv_iff]
  constructor
  · rintro ⟨hne, -, hmem, hcol, hchain, -⟩
    have hx_mem : x ∈ ({cornerVertex K v, x} : Finset (Proc × Finset V)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    have hv_mem : cornerVertex K v ∈ ({cornerVertex K v, x} : Finset (Proc × Finset V)) :=
      Finset.mem_insert_self _ _
    obtain ⟨hx2, w, hwx, hwcol⟩ := hmem x hx_mem
    have hcol_ne : x.1 ≠ K.color v := fun heq => by
      have hc : (cornerVertex K v).1 = x.1 := by rw [cornerVertex_eq]; exact heq.symm
      exact hne (hcol _ hv_mem _ hx_mem hc)
    have hv_in_x2 : v ∈ x.2 := by
      rcases hchain _ hv_mem _ hx_mem with hsub | hsub
      · rw [cornerVertex_eq] at hsub
        exact Finset.singleton_subset_iff.mp hsub
      · rw [cornerVertex_eq] at hsub
        have hwv : w = v := Finset.mem_singleton.mp (hsub hwx)
        exact absurd (hwcol.symm.trans (congrArg K.color hwv)) hcol_ne
    exact ⟨hx2, hv_in_x2, Finset.mem_image.mpr ⟨w, hwx, hwcol⟩, hcol_ne⟩
  · rintro ⟨hx2, hvx, hc_in, hc_ne⟩
    have hne : cornerVertex K v ≠ x := fun h => by
      rw [cornerVertex_eq] at h
      exact hc_ne (congrArg Prod.fst h).symm
    refine ⟨hne, Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [cornerVertex_eq]
        exact ⟨ChromaticComplex.isVertex_iff.mp hv, v, Finset.mem_singleton_self v, rfl⟩
      · obtain ⟨w, hwx, hwcol⟩ := Finset.mem_image.mp hc_in
        exact ⟨hx2, w, hwx, hwcol⟩
    · intro y hy z hz hyz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · rfl
      · rw [cornerVertex_eq] at hyz; exact absurd hyz.symm hc_ne
      · rw [cornerVertex_eq] at hyz; exact absurd hyz hc_ne
      · rfl
    · intro y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact Or.inl Subset.rfl
      · left; rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hvx
      · right; rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hvx
      · exact Or.inl Subset.rfl
    · intro y hy z hz ⟨w, hwz, hwcol⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact Subset.rfl
      · rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hvx
      · rw [cornerVertex_eq] at hwz
        have hwv : w = v := Finset.mem_singleton.mp hwz
        exact absurd (hwcol.symm.trans (congrArg K.color hwv)) hc_ne
      · exact Subset.rfl

/-- Exact formula for the degree of a corner vertex in `Ch(K)`:
`deg(Ch(K), corner(v)) = ∑_{σ ∈ K, v ∈ σ} (|σ| - 1)`. -/
theorem deg_chromaticSubdiv_corner {V Proc : Type*} [DecidableEq V]
    {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) {v : V} (hv : K.IsVertex v) :
    (chromaticSubdiv K).deg (cornerVertex K v) =
      ∑ σ ∈ hfin.toFinset.filter (fun σ => v ∈ σ), (σ.card - 1) := by
  classical
  let incFaces : Finset (Finset V) := hfin.toFinset.filter (fun σ => v ∈ σ)
  let block (σ : Finset V) : Finset (Proc × Finset V) :=
    ((σ.image K.color).erase (K.color v)).image (fun c => (c, σ))
  let N : Finset (Proc × Finset V) := incFaces.biUnion block
  have hN_eq : (chromaticSubdiv K).neighborSet (cornerVertex K v) =
      (N : Set (Proc × Finset V)) := by
    ext x
    rw [ChromaticComplex.mem_neighborSet_iff, adj_chromaticSubdiv_corner_iff hv, Finset.mem_coe]
    simp only [N, incFaces, block, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hx2, hvx, hc_in, hc_ne⟩
      exact ⟨x.2, ⟨hx2, hvx⟩, x.1, ⟨hc_ne, hc_in⟩, Prod.eta x⟩
    · rintro ⟨σ, ⟨hσ, hvσ⟩, c, ⟨hc_ne, hc_in⟩, rfl⟩
      exact ⟨hσ, hvσ, hc_in, hc_ne⟩
  rw [ChromaticComplex.deg_eq_ncard, hN_eq, Set.ncard_coe_finset]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσ_mem : σ ∈ K.complex := (hfin.mem_toFinset).mp (Finset.mem_filter.mp hσ).1
    have hvσ : v ∈ σ := (Finset.mem_filter.mp hσ).2
    have hinj_pair : Function.Injective (fun c : Proc => (c, σ)) := fun _ _ h => (Prod.mk.inj h).1
    dsimp only [block]
    rw [Finset.card_image_of_injective _ hinj_pair,
      Finset.card_erase_of_mem (Finset.mem_image_of_mem K.color hvσ),
      Finset.card_image_of_injOn (K.chromatic σ hσ_mem)]
  · intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    simp only [block, Finset.mem_image] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, heq⟩ := hx₂
    exact hne (Prod.mk.inj heq).2.symm

/-- Exact one-step corner degree on the standard `n`-simplex `Δ^n`:
`2 * deg(Ch(Δ^n), corner(0)) = n * 2^n` (so `deg(Ch(Δ^n), corner(0)) = n * 2^(n - 1)` for
`n ≥ 1`). -/
theorem two_mul_deg_chromaticSubdiv_stdSimplex (n : ℕ) :
    2 * (chromaticSubdiv (ChromaticComplex.stdSimplex n)).deg
      (cornerVertex (ChromaticComplex.stdSimplex n) 0) = n * 2 ^ n := by
  have hfin : (ChromaticComplex.stdSimplex n).complex.faces.Finite := Set.toFinite _
  rw [deg_chromaticSubdiv_corner hfin (ChromaticComplex.stdSimplex_isVertex n 0)]
  let rest : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hrest_card : rest.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : ∑ σ ∈ hfin.toFinset.filter (fun σ => (0 : Fin (n + 1)) ∈ σ), (σ.card - 1) =
      ∑ s ∈ rest.powerset, s.card := by
    refine Finset.sum_bij (fun σ _ => σ.erase 0) ?_ ?_ ?_ ?_
    · intro σ _
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := (Finset.mem_filter.mp hσ₁).2
      have h2 := (Finset.mem_filter.mp hσ₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro s hs
      have h0s : (0 : Fin (n + 1)) ∉ s := fun h0 =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hs h0)).1 rfl
      refine ⟨insert 0 s, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
        (ChromaticComplex.mem_stdSimplex_iff.mpr (Finset.insert_nonempty 0 s)),
        Finset.mem_insert_self 0 s⟩, Finset.erase_insert h0s⟩
    · intro σ hσ
      exact (Finset.card_erase_of_mem (Finset.mem_filter.mp hσ).2).symm
  rw [hsum]
  have hpair : ∑ s ∈ rest.powerset, s.card = ∑ s ∈ rest.powerset, (rest \ s).card := by
    refine Finset.sum_bij (fun s _ => rest \ s) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := Finset.mem_powerset.mp hs₁
      have h2 := Finset.mem_powerset.mp hs₂
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
    · intro s hs
      exact ⟨rest \ s, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)⟩
    · intro s hs
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)]
  have hdouble : 2 * ∑ s ∈ rest.powerset, s.card =
      ∑ s ∈ rest.powerset, (s.card + (rest \ s).card) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  rw [hdouble]
  have hconst : ∀ s ∈ rest.powerset, s.card + (rest \ s).card = n := by
    intro s hs
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs), hrest_card]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powerset, hrest_card,
    smul_eq_mul, mul_comm]

/-! #### Top-Dimensional Faces Containing the Corner Vertex -/

/-- The finite set of `(k + 1)`-element faces (i.e. `k`-simplices) of a finite complex `K`
containing vertex `v`. -/
noncomputable def incidentFacesOfDim {V Proc : Type*} [DecidableEq V]
    {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite) (k : ℕ) (v : V) :
    Finset (Finset V) :=
  hfin.toFinset.filter fun σ => v ∈ σ ∧ σ.card = k + 1

private def permChainSub {V : Type*} [DecidableEq V] (v : V) {σ : Finset V} {n : ℕ}
    (e : Fin n ≃ {x // x ∈ σ.erase v}) (i : Fin n) : Finset V :=
  insert v (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) |>.image (fun j => (e j).val))

private theorem permChainSub_card {V : Type*} [DecidableEq V] {v : V} {σ : Finset V} {n : ℕ}
    (e : Fin n ≃ {x // x ∈ σ.erase v}) (i : Fin n) :
    (permChainSub v e i).card = i.val + 2 := by
  have hv_not : v ∉ (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).image
      (fun j => (e j).val) := by
    simp only [Finset.mem_image]
    rintro ⟨j, _, hj⟩
    exact (Finset.mem_erase.mp (e j).property).1 hj
  have hinj : Function.Injective (fun j : Fin n => (e j).val) :=
    fun j₁ j₂ h => e.injective (Subtype.ext h)
  rw [permChainSub, Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hinj]
  have hcard_filt : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).card = i.val + 1 := by
    have hbij : ((Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).image Fin.val) =
        Finset.range (i.val + 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hle, rfl⟩; omega
      · intro hlt; exact ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hlt, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  rw [hcard_filt]

private theorem permChainSub_subset {V : Type*} [DecidableEq V] {v : V} {σ : Finset V} {n : ℕ}
    (hv : v ∈ σ) (e : Fin n ≃ {x // x ∈ σ.erase v}) (i : Fin n) :
    permChainSub v e i ⊆ σ := by
  intro x hx
  simp only [permChainSub, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl | ⟨j, _, rfl⟩
  · exact hv
  · exact (Finset.mem_erase.mp (e j).property).2

private theorem permChainSub_mono {V : Type*} [DecidableEq V] {v : V} {σ : Finset V} {n : ℕ}
    (e : Fin n ≃ {x // x ∈ σ.erase v}) {i j : Fin n} (hij : i.val ≤ j.val) :
    permChainSub v e i ⊆ permChainSub v e j := by
  intro x hx
  simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx ⊢
  rcases hx with rfl | ⟨k, hki, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, hki.trans hij, rfl⟩

private def permFace {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    (K : ChromaticComplex V Proc) (v : V) {σ : Finset V} {n : ℕ}
    (e : Fin n ≃ {x // x ∈ σ.erase v}) : Finset (Proc × Finset V) :=
  insert (cornerVertex K v)
    (Finset.univ.image fun i : Fin n => (K.color (e i).val, permChainSub v e i))

private def simFace {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    (K : ChromaticComplex V Proc) (v : V) (σ : Finset V) : Finset (Proc × Finset V) :=
  insert (cornerVertex K v) ((σ.erase v).image fun w => (K.color w, σ))

private theorem permFace_mem {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    {K : ChromaticComplex V Proc} {v : V} {σ : Finset V} {n : ℕ}
    (hσ : σ ∈ K.complex) (hv : v ∈ σ) (e : Fin n ≃ {x // x ∈ σ.erase v}) :
    permFace K v e ∈ (chromaticSubdiv K).complex ∧
      cornerVertex K v ∈ permFace K v e ∧
      (permFace K v e).card = n + 1 := by
  have hcol_ne : ∀ i : Fin n, K.color (e i).val ≠ K.color v := fun i hcol =>
    (Finset.mem_erase.mp (e i).property).1
      (K.eq_of_mem_face_of_color_eq hσ (Finset.mem_erase.mp (e i).property).2 hv hcol)
  have hcol_inj : Function.Injective (fun i : Fin n => K.color (e i).val) := fun i j hcol =>
    e.injective (Subtype.ext (K.eq_of_mem_face_of_color_eq hσ
      (Finset.mem_erase.mp (e i).property).2 (Finset.mem_erase.mp (e j).property).2 hcol))
  have hmem_ch : permFace K v e ∈ (chromaticSubdiv K).complex := by
    rw [mem_chromaticSubdiv_iff]
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [permFace, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨i, rfl⟩
      · rw [cornerVertex_eq]
        exact ⟨ChromaticComplex.isVertex_iff.mp (K.isVertex_of_mem_face hσ hv),
          v, Finset.mem_singleton_self v, rfl⟩
      · have hne_sub : (permChainSub v e i).Nonempty := Finset.insert_nonempty v _
        refine ⟨(K.complex.isRelLowerSet_faces hσ).2 (permChainSub_subset hv e i) hne_sub,
          (e i).val, ?_, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩)
    · intro x hx y hy hxy
      simp only [permFace, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · rfl
      · rw [cornerVertex_eq] at hxy; exact absurd hxy.symm (hcol_ne j)
      · rw [cornerVertex_eq] at hxy; exact absurd hxy (hcol_ne i)
      · have hij := hcol_inj hxy; subst hij; rfl
    · intro x hx y hy
      simp only [permFace, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact Or.inl Subset.rfl
      · left
        rw [cornerVertex_eq]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · right
        rw [cornerVertex_eq]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · rcases le_total i.val j.val with hle | hle
        · exact Or.inl (permChainSub_mono e hle)
        · exact Or.inr (permChainSub_mono e hle)
    · intro x hx y hy ⟨w, hwy, hwcol⟩
      simp only [permFace, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact Subset.rfl
      · rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · rw [cornerVertex_eq] at hwy
        have hwv : w = v := Finset.mem_singleton.mp hwy
        exact absurd (hwcol.symm.trans (congrArg K.color hwv)) (hcol_ne i)
      · have hw_eq : w = (e i).val := K.eq_of_mem_face_of_color_eq hσ
          (permChainSub_subset hv e j hwy) (Finset.mem_erase.mp (e i).property).2 hwcol
        subst hw_eq
        simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hwy
        rcases hwy with heqv | ⟨k, hkj, hke⟩
        · exact absurd heqv (Finset.mem_erase.mp (e i).property).1
        · have hki : k = i := e.injective (Subtype.ext hke)
          subst hki
          exact permChainSub_mono e hkj
  have hnot_in : cornerVertex K v ∉
      Finset.univ.image (fun i : Fin n => (K.color (e i).val, permChainSub v e i)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    rw [cornerVertex_eq] at hi
    exact hcol_ne i (Prod.mk.inj hi).1
  have hcard : (permFace K v e).card = n + 1 := by
    rw [permFace, Finset.card_insert_of_notMem hnot_in,
      Finset.card_image_of_injective _ (fun i j h => hcol_inj (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hmem_ch, Finset.mem_insert_self _ _, hcard⟩

private theorem simFace_mem {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    {K : ChromaticComplex V Proc} {v : V} {σ : Finset V} {n : ℕ}
    (hσ : σ ∈ K.complex) (hv : v ∈ σ) (hcard_σ : σ.card = n + 1) :
    simFace K v σ ∈ (chromaticSubdiv K).complex ∧
      cornerVertex K v ∈ simFace K v σ ∧
      (simFace K v σ).card = n + 1 := by
  have hcol_ne : ∀ w ∈ σ.erase v, K.color w ≠ K.color v := fun w hw hcol =>
    (Finset.mem_erase.mp hw).1
      (K.eq_of_mem_face_of_color_eq hσ (Finset.mem_erase.mp hw).2 hv hcol)
  have hmem_ch : simFace K v σ ∈ (chromaticSubdiv K).complex := by
    rw [mem_chromaticSubdiv_iff]
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [simFace, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨w, hw, rfl⟩
      · rw [cornerVertex_eq]
        exact ⟨ChromaticComplex.isVertex_iff.mp (K.isVertex_of_mem_face hσ hv),
          v, Finset.mem_singleton_self v, rfl⟩
      · exact ⟨hσ, w, (Finset.mem_erase.mp hw).2, rfl⟩
    · intro x hx y hy hxy
      simp only [simFace, Finset.mem_insert, Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨w₁, hw₁, rfl⟩ <;> rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
      · rfl
      · rw [cornerVertex_eq] at hxy; exact absurd hxy.symm (hcol_ne w₂ hw₂)
      · rw [cornerVertex_eq] at hxy; exact absurd hxy (hcol_ne w₁ hw₁)
      · exact Prod.ext hxy rfl
    · intro x hx y hy
      simp only [simFace, Finset.mem_insert, Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨_, _, rfl⟩ <;> rcases hy with rfl | ⟨_, _, rfl⟩
      · exact Or.inl Subset.rfl
      · left; rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hv
      · right; rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hv
      · exact Or.inl Subset.rfl
    · intro x hx y hy ⟨u, huy, hucol⟩
      simp only [simFace, Finset.mem_insert, Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨w₁, hw₁, rfl⟩ <;> rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
      · exact Subset.rfl
      · rw [cornerVertex_eq]; exact Finset.singleton_subset_iff.mpr hv
      · rw [cornerVertex_eq] at huy
        have huv : u = v := Finset.mem_singleton.mp huy
        exact absurd (hucol.symm.trans (congrArg K.color huv)) (hcol_ne w₁ hw₁)
      · exact Subset.rfl
  have hnot_in : cornerVertex K v ∉ (σ.erase v).image (fun w => (K.color w, σ)) := by
    simp only [Finset.mem_image]
    rintro ⟨w, hw, heq⟩
    rw [cornerVertex_eq] at heq
    exact hcol_ne w hw (Prod.mk.inj heq).1
  have hinj_on : Set.InjOn (fun w => (K.color w, σ)) (σ.erase v : Set V) := fun w₁ hw₁ w₂ hw₂ h =>
    K.eq_of_mem_face_of_color_eq hσ (Finset.mem_erase.mp hw₁).2
      (Finset.mem_erase.mp hw₂).2 (Prod.mk.inj h).1
  have hcard : (simFace K v σ).card = n + 1 := by
    rw [simFace, Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj_on,
      Finset.card_erase_of_mem hv, hcard_σ]
    omega
  exact ⟨hmem_ch, Finset.mem_insert_self _ _, hcard⟩

private theorem permFace_biUnion_snd {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    {K : ChromaticComplex V Proc} {v : V} {σ : Finset V} {n : ℕ}
    (hv : v ∈ σ) (e : Fin n ≃ {x // x ∈ σ.erase v}) :
    (permFace K v e).biUnion Prod.snd = σ := by
  ext x
  simp only [permFace, Finset.biUnion_insert, Finset.mem_union, cornerVertex_eq,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨_, ⟨i, rfl⟩, hx⟩)
    · exact hv
    · exact permChainSub_subset hv e i hx
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      let i := e.symm ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
      refine ⟨(K.color (e i).val, permChainSub v e i), ⟨i, rfl⟩, ?_⟩
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, ?_⟩)
      simp [i]

private theorem simFace_biUnion_snd {V Proc : Type*} [DecidableEq V] [DecidableEq Proc]
    {K : ChromaticComplex V Proc} {v : V} {σ : Finset V} {n : ℕ}
    (hv : v ∈ σ) (hn : 1 ≤ n) (hcard : σ.card = n + 1) :
    (simFace K v σ).biUnion Prod.snd = σ := by
  have hne : (σ.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hcard]
    omega
  ext x
  simp only [simFace, Finset.biUnion_insert, Finset.mem_union, cornerVertex_eq,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨_, ⟨_, _, rfl⟩, hx⟩)
    · exact hv
    · exact hx
  · intro hx
    obtain ⟨w, hw⟩ := hne
    exact Or.inr ⟨(K.color w, σ), ⟨w, hw, rfl⟩, hx⟩

/-- For every `n ≥ 2`, each `n`-simplex containing `v` generates at least `n! + 1` distinct
`n`-simplices in `Ch(K)` containing `cornerVertex K v`. -/
theorem card_incidentFacesOfDim_chromaticSubdiv_ge {V Proc : Type*} [DecidableEq V]
    [DecidableEq Proc] {K : ChromaticComplex V Proc} (hfin : K.complex.faces.Finite)
    (hfin_ch : (chromaticSubdiv K).complex.faces.Finite)
    {n : ℕ} (hn : 2 ≤ n) {v : V} :
    (n.factorial + 1) * (incidentFacesOfDim hfin n v).card ≤
      (incidentFacesOfDim hfin_ch n (cornerVertex K v)).card := by
  classical
  let inc := incidentFacesOfDim hfin n v
  let block (σ : Finset V) : Finset (Finset (Proc × Finset V)) :=
    if h : σ ∈ inc then
      let hcard : (σ.erase v).card = n := by
        have hf := (Finset.mem_filter.mp h).2
        rw [Finset.card_erase_of_mem hf.1, hf.2]; omega
      let e₀ : Fin n ≃ {x // x ∈ σ.erase v} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      insert (simFace K v σ)
        (Finset.univ.image fun π : Equiv.Perm (Fin n) => permFace K v (π.trans e₀))
    else ∅
  have hblock_sub : inc.biUnion block ⊆ incidentFacesOfDim hfin_ch n (cornerVertex K v) := by
    intro τ hτ
    obtain ⟨σ, hσ, hτb⟩ := Finset.mem_biUnion.mp hτ
    have hσ_face : σ ∈ K.complex := hfin.mem_toFinset.mp (Finset.mem_filter.mp hσ).1
    have hσ_v : v ∈ σ := (Finset.mem_filter.mp hσ).2.1
    have hσ_card : σ.card = n + 1 := (Finset.mem_filter.mp hσ).2.2
    simp only [block, hσ, ↓reduceDIte, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hτb
    rcases hτb with rfl | ⟨π, rfl⟩
    · obtain ⟨hm, hv', hc⟩ := simFace_mem hσ_face hσ_v hσ_card
      exact Finset.mem_filter.mpr ⟨hfin_ch.mem_toFinset.mpr hm, hv', hc⟩
    · obtain ⟨hm, hv', hc⟩ := permFace_mem hσ_face hσ_v _
      exact Finset.mem_filter.mpr ⟨hfin_ch.mem_toFinset.mpr hm, hv', hc⟩
  have hblock_card : ∀ σ ∈ inc, (block σ).card = n.factorial + 1 := by
    intro σ hσ
    have hσ_face : σ ∈ K.complex := hfin.mem_toFinset.mp (Finset.mem_filter.mp hσ).1
    have hσ_v : v ∈ σ := (Finset.mem_filter.mp hσ).2.1
    have hσ_card : σ.card = n + 1 := (Finset.mem_filter.mp hσ).2.2
    simp only [block, hσ, ↓reduceDIte]
    set hcard : (σ.erase v).card = n := by rw [Finset.card_erase_of_mem hσ_v, hσ_card]; omega
    set e₀ : Fin n ≃ {x // x ∈ σ.erase v} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hsim_not : simFace K v σ ∉
        Finset.univ.image (fun π : Equiv.Perm (Fin n) => permFace K v (π.trans e₀)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨π, hπ⟩
      let i₀ : Fin n := ⟨0, by omega⟩
      have hi₀_val : i₀.val = 0 := rfl
      have hx_in : (K.color ((π.trans e₀) i₀).val, permChainSub v (π.trans e₀) i₀) ∈
          permFace K v (π.trans e₀) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩)
      rw [hπ] at hx_in
      simp only [simFace, Finset.mem_insert, Finset.mem_image] at hx_in
      rcases hx_in with h1 | ⟨w, _, h2⟩
      · rw [cornerVertex_eq] at h1
        have hlen := congrArg Finset.card (Prod.mk.inj h1).2
        rw [permChainSub_card, Finset.card_singleton] at hlen
        omega
      · have hlen := congrArg Finset.card (Prod.mk.inj h2).2
        rw [permChainSub_card, hi₀_val, hσ_card] at hlen
        omega
    have hperm_inj : Function.Injective (fun π : Equiv.Perm (Fin n) =>
        permFace K v (π.trans e₀)) := by
      intro π₁ π₂ heq
      dsimp only at heq
      ext i
      have hx_in : (K.color ((π₁.trans e₀) i).val, permChainSub v (π₁.trans e₀) i) ∈
          permFace K v (π₂.trans e₀) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [permFace, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx_in
      rcases hx_in with h1 | ⟨j, hj⟩
      · rw [cornerVertex_eq] at h1
        have hlen := congrArg Finset.card (Prod.mk.inj h1).2
        rw [permChainSub_card, Finset.card_singleton] at hlen
        omega
      · have hcard_eq := congrArg Finset.card (Prod.mk.inj hj).2
        rw [permChainSub_card, permChainSub_card] at hcard_eq
        have hij : j = i := Fin.ext (by omega)
        subst hij
        have hcol_eq : K.color ((π₂.trans e₀) j).val = K.color ((π₁.trans e₀) j).val :=
          (Prod.mk.inj hj).1
        have hv_eq : ((π₂.trans e₀) j).val = ((π₁.trans e₀) j).val :=
          K.eq_of_mem_face_of_color_eq hσ_face
            (Finset.mem_erase.mp ((π₂.trans e₀) j).property).2
            (Finset.mem_erase.mp ((π₁.trans e₀) j).property).2 hcol_eq
        exact congrArg Fin.val (e₀.injective (Subtype.ext hv_eq.symm))
    rw [Finset.card_insert_of_notMem hsim_not, Finset.card_image_of_injective _ hperm_inj,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hblock_disj : Set.PairwiseDisjoint (inc : Set (Finset V)) block := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
    have hbiUnion : ∀ σ ∈ inc, τ ∈ block σ → τ.biUnion Prod.snd = σ := by
      intro σ hσ hτb
      have hσ_v : v ∈ σ := (Finset.mem_filter.mp hσ).2.1
      have hσ_card : σ.card = n + 1 := (Finset.mem_filter.mp hσ).2.2
      simp only [block, hσ, ↓reduceDIte, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hτb
      rcases hτb with rfl | ⟨π, rfl⟩
      · exact simFace_biUnion_snd hσ_v (by omega) hσ_card
      · exact permFace_biUnion_snd hσ_v _
    exact hne ((hbiUnion σ₁ hσ₁ hτ₁).symm.trans (hbiUnion σ₂ hσ₂ hτ₂))
  calc (n.factorial + 1) * inc.card
      = ∑ _σ ∈ inc, (n.factorial + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ σ ∈ inc, (block σ).card := Finset.sum_congr rfl fun σ hσ => (hblock_card σ hσ).symm
    _ = (inc.biUnion block).card := (Finset.card_biUnion hblock_disj).symm
    _ ≤ (incidentFacesOfDim hfin_ch n (cornerVertex K v)).card := Finset.card_le_card hblock_sub

private theorem incidentFacesOfDim_card_congr {V Proc : Type*}
    {inst₁ inst₂ : DecidableEq V}
    {K₁ K₂ : ChromaticComplex V Proc} (hK : K₁ = K₂)
    (hfin₁ : K₁.complex.faces.Finite) (hfin₂ : K₂.complex.faces.Finite)
    (d : ℕ) {v₁ v₂ : V} (hv : v₁ = v₂) :
    (@incidentFacesOfDim V Proc inst₁ K₁ hfin₁ d v₁).card =
      (@incidentFacesOfDim V Proc inst₂ K₂ hfin₂ d v₂).card := by
  subst hK
  subst hv
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- Lower bound on the number of `n`-simplices containing the corner vertex in `Ch^r(Δ^n)` for
every `n ≥ 2`: at least `(n! + 1)^r`. -/
theorem card_topFaces_iterChromaticSubdiv_stdSimplex_ge {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (n.factorial + 1) ^ r ≤
      (incidentFacesOfDim
        (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex n) (Set.toFinite _) r)
        n (iterCornerVertex (ChromaticComplex.stdSimplex n) r 0)).card := by
  induction r with
  | zero =>
    have hfin0 : (ChromaticComplex.stdSimplex n).complex.faces.Finite := Set.toFinite _
    have hmem : (Finset.univ : Finset (Fin (n + 1))) ∈ incidentFacesOfDim hfin0 n 0 :=
      Finset.mem_filter.mpr ⟨hfin0.mem_toFinset.mpr
        (ChromaticComplex.mem_stdSimplex_iff.mpr Finset.univ_nonempty),
        Finset.mem_univ _, by simp⟩
    have hpos : 0 < (incidentFacesOfDim hfin0 n 0).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have heq := @incidentFacesOfDim_card_congr _ _ instDecidableEqChVertex inferInstance _ _
      (iterChromaticSubdiv_zero (ChromaticComplex.stdSimplex n))
      (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex n) (Set.toFinite _) 0)
      hfin0 n _ _ (iterCornerVertex_zero (ChromaticComplex.stdSimplex n) 0)
    rw [pow_zero, heq]
    exact hpos
  | succ r ih =>
    have hfin_r := finite_faces_iterChromaticSubdiv
      (K := ChromaticComplex.stdSimplex n) (Set.toFinite _) r
    have hfin_ch := finite_faces_chromaticSubdiv hfin_r
    have hstep := card_incidentFacesOfDim_chromaticSubdiv_ge hfin_r hfin_ch hn
      (v := iterCornerVertex (ChromaticComplex.stdSimplex n) r 0)
    have heq := @incidentFacesOfDim_card_congr _ _ instDecidableEqChVertex inferInstance _ _
      (iterChromaticSubdiv_succ (ChromaticComplex.stdSimplex n) r)
      (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex n)
        (Set.toFinite _) (r + 1))
      hfin_ch n _ _ (iterCornerVertex_succ (ChromaticComplex.stdSimplex n) r 0)
    rw [heq]
    calc (n.factorial + 1) ^ (r + 1)
        = (n.factorial + 1) * (n.factorial + 1) ^ r := by rw [pow_succ, mul_comm]
      _ ≤ (n.factorial + 1) * (incidentFacesOfDim hfin_r n _).card :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (incidentFacesOfDim hfin_ch n _).card := hstep

/-- For every `n ≥ 2` and `r ≥ 1`, the corner vertex degree in `Ch^r(Δ^n)` is at least
`n * (n! + 1)^(r - 1)`. -/
theorem deg_iterChromaticSubdiv_stdSimplex_ge {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    n * (n.factorial + 1) ^ (r - 1) ≤
      (iterChromaticSubdiv (ChromaticComplex.stdSimplex n) r).deg
        (iterCornerVertex (ChromaticComplex.stdSimplex n) r 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  have hfin_k := finite_faces_iterChromaticSubdiv
    (K := ChromaticComplex.stdSimplex n) (Set.toFinite _) k
  rw [iterChromaticSubdiv_deg_succ,
    deg_chromaticSubdiv_corner hfin_k
      (iterCornerVertex_isVertex (ChromaticComplex.stdSimplex_isVertex n 0) k)]
  have hsub : incidentFacesOfDim hfin_k n (iterCornerVertex (ChromaticComplex.stdSimplex n) k 0) ⊆
      hfin_k.toFinset.filter (fun σ => iterCornerVertex (ChromaticComplex.stdSimplex n) k 0 ∈ σ) :=
    fun σ hσ => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hσ).1, (Finset.mem_filter.mp hσ).2.1⟩
  calc n * (n.factorial + 1) ^ k
      ≤ n * (incidentFacesOfDim hfin_k n _).card :=
        Nat.mul_le_mul_left n (card_topFaces_iterChromaticSubdiv_stdSimplex_ge hn k)
    _ = ∑ σ ∈ incidentFacesOfDim hfin_k n _, (σ.card - 1) := by
        rw [Finset.sum_congr rfl fun σ hσ => by
          rw [(Finset.mem_filter.mp hσ).2.2, Nat.add_sub_cancel],
          Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ hfin_k.toFinset.filter _, (σ.card - 1) :=
        Finset.sum_le_sum_of_subset hsub

/-! #### Exact Closed Form `deg(Ch^r(Δ²), v_r) = 3^r + 1` -/

private theorem card_face_le_three_iterChromaticSubdiv_two (r : ℕ) :
    ∀ σ ∈ (iterChromaticSubdiv (ChromaticComplex.stdSimplex 2) r).complex, σ.card ≤ 3 := by
  intro σ hσ
  have hinj := (iterChromaticSubdiv (ChromaticComplex.stdSimplex 2) r).chromatic σ hσ
  have hcard := Finset.card_image_of_injOn hinj
  rw [← hcard]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)

private theorem card_topFaces_chromaticSubdiv_two {V : Type*} [DecidableEq V]
    {K : ChromaticComplex V (Fin 3)} (hfin : K.complex.faces.Finite)
    (hfin_ch : (chromaticSubdiv K).complex.faces.Finite) {v : V} :
    (incidentFacesOfDim hfin_ch 2 (cornerVertex K v)).card =
      3 * (incidentFacesOfDim hfin 2 v).card := by
  classical
  have hge := card_incidentFacesOfDim_chromaticSubdiv_ge hfin hfin_ch (le_refl 2) (v := v)
  have hle : (incidentFacesOfDim hfin_ch 2 (cornerVertex K v)).card ≤
      3 * (incidentFacesOfDim hfin 2 v).card := by
    let inc := incidentFacesOfDim hfin 2 v
    let fiber (σ : Finset V) : Finset (Finset (Fin 3 × Finset V)) :=
      if h : σ ∈ inc then
        let hcard : (σ.erase v).card = 2 := by
          have hf := (Finset.mem_filter.mp h).2
          rw [Finset.card_erase_of_mem hf.1, hf.2]
        let e₀ : Fin 2 ≃ {x // x ∈ σ.erase v} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        insert (simFace K v σ)
          (Finset.univ.image fun π : Equiv.Perm (Fin 2) => permFace K v (π.trans e₀))
      else ∅
    have hcov : incidentFacesOfDim hfin_ch 2 (cornerVertex K v) ⊆ inc.biUnion fiber := by
      intro τ hτ
      have hτ_f := Finset.mem_filter.mp hτ
      have hτ_ch : τ ∈ (chromaticSubdiv K).complex := hfin_ch.mem_toFinset.mp hτ_f.1
      rw [mem_chromaticSubdiv_iff] at hτ_ch
      have hv_τ : cornerVertex K v ∈ τ := hτ_f.2.1
      have hτ_card : τ.card = 3 := hτ_f.2.2
      obtain ⟨hne, hmem, hcol, hchain, -⟩ := hτ_ch
      obtain ⟨xmax, hxmax_mem, hxmax⟩ := Finset.exists_max_image τ (fun x => x.2.card) hne
      have hsub_max : ∀ x ∈ τ, x.2 ⊆ xmax.2 := fun x hx => by
        rcases hchain x hx xmax hxmax_mem with hle' | hge'
        · exact hle'
        · exact (Finset.eq_of_subset_of_card_le hge' (hxmax x hx)).symm.subset
      let σ : Finset V := xmax.2
      have hσ_K : σ ∈ K.complex := (hmem xmax hxmax_mem).1
      have hvσ : v ∈ σ := by
        have hsub := hsub_max (cornerVertex K v) hv_τ
        rw [cornerVertex_eq] at hsub
        exact Finset.singleton_subset_iff.mp hsub
      have hσ_card : σ.card = 3 := by
        have hle3 : σ.card ≤ 3 := by
          have h := Finset.card_image_of_injOn (K.chromatic σ hσ_K)
          rw [← h]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
        have hge3 : 3 ≤ σ.card := by
          have hsub_col : τ.image Prod.fst ⊆ σ.image K.color := by
            intro c hc
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
            obtain ⟨w, hwx, hwcol⟩ := (hmem x hx).2
            exact Finset.mem_image.mpr ⟨w, hsub_max x hx hwx, hwcol⟩
          have hτ_col : (τ.image Prod.fst).card = 3 := by
            rw [Finset.card_image_of_injOn (fun x hx y hy h => hcol x hx y hy h), hτ_card]
          calc 3 = (τ.image Prod.fst).card := hτ_col.symm
            _ ≤ (σ.image K.color).card := Finset.card_le_card hsub_col
            _ = σ.card := Finset.card_image_of_injOn (K.chromatic σ hσ_K)
        omega
      have hσ_inc : σ ∈ inc :=
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hσ_K, hvσ, hσ_card⟩
      refine Finset.mem_biUnion.mpr ⟨σ, hσ_inc, ?_⟩
      simp only [fiber, hσ_inc, ↓reduceDIte, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      set hcard_e : (σ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvσ, hσ_card]
      set e₀ : Fin 2 ≃ {x // x ∈ σ.erase v} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_e])).symm
      let a : V := (e₀ 0).val
      let b : V := (e₀ 1).val
      have ha_er : a ∈ σ.erase v := (e₀ 0).property
      have hb_er : b ∈ σ.erase v := (e₀ 1).property
      have hab : a ≠ b := fun h => by
        have := e₀.injective (Subtype.ext h); simp at this
      have hσ_eq : σ = {v, a, b} := by
        have hsub : ({v, a, b} : Finset V) ⊆ σ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hvσ
          · exact (Finset.mem_erase.mp ha_er).2
          · exact (Finset.mem_erase.mp hb_er).2
        have hcard3 : ({v, a, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.mem_erase.mp ha_er).1.symm, (Finset.mem_erase.mp hb_er).1.symm⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hσ_card])).symm
      have hcol_surj : τ.image Prod.fst = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn (fun x hx y hy h => hcol x hx y hy h), hτ_card,
          Fintype.card_fin]
      obtain ⟨xa, hxa_τ, hxa_col⟩ := Finset.mem_image.mp (hcol_surj ▸ Finset.mem_univ (K.color a))
      obtain ⟨xb, hxb_τ, hxb_col⟩ := Finset.mem_image.mp (hcol_surj ▸ Finset.mem_univ (K.color b))
      have hτ_eq : τ = {cornerVertex K v, xa, xb} := by
        have hsub : ({cornerVertex K v, xa, xb} : Finset (Fin 3 × Finset V)) ⊆ τ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hca_ne_v : K.color a ≠ K.color v := fun h =>
          (Finset.mem_erase.mp ha_er).1 (K.eq_of_mem_face_of_color_eq hσ_K
            (Finset.mem_erase.mp ha_er).2 hvσ h)
        have hcb_ne_v : K.color b ≠ K.color v := fun h =>
          (Finset.mem_erase.mp hb_er).1 (K.eq_of_mem_face_of_color_eq hσ_K
            (Finset.mem_erase.mp hb_er).2 hvσ h)
        have hca_ne_b : K.color a ≠ K.color b := fun h =>
          hab (K.eq_of_mem_face_of_color_eq hσ_K
            (Finset.mem_erase.mp ha_er).2 (Finset.mem_erase.mp hb_er).2 h)
        have hcard3 : ({cornerVertex K v, xa, xb} : Finset (Fin 3 × Finset V)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h; rw [h] at hxa_col; exact hca_ne_b (hxa_col.symm.trans hxb_col)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => hca_ne_v ?_, fun h => hcb_ne_v ?_⟩
            · rw [← hxa_col, ← h, cornerVertex_eq]
            · rw [← hxb_col, ← h, cornerVertex_eq]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hτ_card])).symm
      have hva : v ∈ xa.2 := by
        rcases hchain _ hv_τ _ hxa_τ with h | h
        · rw [cornerVertex_eq] at h; exact Finset.singleton_subset_iff.mp h
        · rw [cornerVertex_eq] at h
          obtain ⟨w, hwx, hwcol⟩ := (hmem xa hxa_τ).2
          have hwv := Finset.mem_singleton.mp (h hwx)
          have h1 : K.color v = K.color a := hwv ▸ hwcol.trans hxa_col
          exact absurd (K.eq_of_mem_face_of_color_eq hσ_K hvσ (Finset.mem_erase.mp ha_er).2 h1)
            (Finset.mem_erase.mp ha_er).1.symm
      have hvb : v ∈ xb.2 := by
        rcases hchain _ hv_τ _ hxb_τ with h | h
        · rw [cornerVertex_eq] at h; exact Finset.singleton_subset_iff.mp h
        · rw [cornerVertex_eq] at h
          obtain ⟨w, hwx, hwcol⟩ := (hmem xb hxb_τ).2
          have hwv := Finset.mem_singleton.mp (h hwx)
          have h1 : K.color v = K.color b := hwv ▸ hwcol.trans hxb_col
          exact absurd (K.eq_of_mem_face_of_color_eq hσ_K hvσ (Finset.mem_erase.mp hb_er).2 h1)
            (Finset.mem_erase.mp hb_er).1.symm
      have ha_in_xa : a ∈ xa.2 := by
        obtain ⟨w, hwx, hwcol⟩ := (hmem xa hxa_τ).2
        have hwa : w = a := K.eq_of_mem_face_of_color_eq hσ_K (hsub_max xa hxa_τ hwx)
          (Finset.mem_erase.mp ha_er).2 (hwcol.trans hxa_col)
        exact hwa ▸ hwx
      have hb_in_xb : b ∈ xb.2 := by
        obtain ⟨w, hwx, hwcol⟩ := (hmem xb hxb_τ).2
        have hwb : w = b := K.eq_of_mem_face_of_color_eq hσ_K (hsub_max xb hxb_τ hwx)
          (Finset.mem_erase.mp hb_er).2 (hwcol.trans hxb_col)
        exact hwb ▸ hwx
      have hxa_cases : xa.2 = {v, a} ∨ xa.2 = σ := by
        by_cases hbx : b ∈ xa.2
        · right
          apply Subset.antisymm (hsub_max xa hxa_τ)
          change σ ⊆ xa.2
          rw [hσ_eq]; intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            have hzσ : z ∈ σ := hsub_max xa hxa_τ hz
            rw [hσ_eq] at hzσ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzσ
            rcases hzσ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hz hbx
          · rintro (rfl | rfl) <;> assumption
      have hxb_cases : xb.2 = {v, b} ∨ xb.2 = σ := by
        by_cases hax : a ∈ xb.2
        · right
          apply Subset.antisymm (hsub_max xb hxb_τ)
          change σ ⊆ xb.2
          rw [hσ_eq]; intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            have hzσ : z ∈ σ := hsub_max xb hxb_τ hz
            rw [hσ_eq] at hzσ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzσ
            rcases hzσ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hz hax
            · exact Or.inr rfl
          · rintro (rfl | rfl) <;> assumption
      have hmem_σ_iff : ∀ z : V, z ∈ σ ↔ z = v ∨ z = a ∨ z = b := fun z => by
        rw [hσ_eq]; simp
      rcases hxa_cases with hxa_2 | hxa_3 <;> rcases hxb_cases with hxb_2 | hxb_3
      · rcases hchain xa hxa_τ xb hxb_τ with h | h
        · rw [hxa_2, hxb_2] at h
          have ha_in : a ∈ ({v, b} : Finset V) := h (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with hav | hab'
          · exact False.elim ((Finset.mem_erase.mp ha_er).1 hav)
          · exact False.elim (hab hab')
        · rw [hxa_2, hxb_2] at h
          have hb_in : b ∈ ({v, a} : Finset V) := h (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with hbv | hba
          · exact False.elim ((Finset.mem_erase.mp hb_er).1 hbv)
          · exact False.elim (hab hba.symm)
      · right; refine ⟨1, ?_⟩
        rw [hτ_eq]; ext x
        simp only [permFace, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.Perm.coe_one, id_eq]
        have h0 : permChainSub v ((1 : Equiv.Perm (Fin 2)).trans e₀) 0 = {v, a} := by
          ext z
          simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.trans_apply, Equiv.Perm.coe_one,
            id_eq]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact Or.inl rfl
            · have : j = 0 := Fin.ext (by omega); subst this; exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨0, le_rfl, rfl⟩
        have h1 : permChainSub v ((1 : Equiv.Perm (Fin 2)).trans e₀) 1 = σ := by
          ext z
          rw [hmem_σ_iff]
          simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.Perm.coe_one, id_eq]
          constructor
          · rintro (rfl | ⟨j, _, rfl⟩)
            · exact Or.inl rfl
            · fin_cases j
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨0, by decide, rfl⟩
            · exact Or.inr ⟨1, by decide, rfl⟩
        have hxa_eq : xa = (K.color a, {v, a}) := Prod.ext hxa_col hxa_2
        have hxb_eq : xb = (K.color b, σ) := Prod.ext hxb_col hxb_3
        rw [hxa_eq, hxb_eq]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · exact Or.inl rfl
          · fin_cases j
            · exact Or.inr (Or.inl (by simp [h0, a]))
            · exact Or.inr (Or.inr (by simp [h1, b]))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨0, by simp [h0, a]⟩
          · exact Or.inr ⟨1, by simp [h1, b]⟩
      · right; refine ⟨Equiv.swap 0 1, ?_⟩
        rw [hτ_eq]; ext x
        simp only [permFace, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, Equiv.trans_apply]
        have h0 : permChainSub v ((Equiv.swap 0 1).trans e₀) 0 = {v, b} := by
          ext z
          simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.trans_apply]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact Or.inl rfl
            · have : j = 0 := Fin.ext (by omega); subst this; exact Or.inr (by simp [b])
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨0, le_rfl, by simp [b]⟩
        have h1 : permChainSub v ((Equiv.swap 0 1).trans e₀) 1 = σ := by
          ext z
          rw [hmem_σ_iff]
          simp only [permChainSub, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.trans_apply]
          constructor
          · rintro (rfl | ⟨j, _, rfl⟩)
            · exact Or.inl rfl
            · fin_cases j
              · exact Or.inr (Or.inr (by simp [b]))
              · exact Or.inr (Or.inl (by simp [a]))
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨1, by decide, by simp [a]⟩
            · exact Or.inr ⟨0, by decide, by simp [b]⟩
        have hxa_eq : xa = (K.color a, σ) := Prod.ext hxa_col hxa_3
        have hxb_eq : xb = (K.color b, {v, b}) := Prod.ext hxb_col hxb_2
        rw [hxa_eq, hxb_eq]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · exact Or.inl rfl
          · fin_cases j
            · exact Or.inr (Or.inr (by simp [h0, b]))
            · exact Or.inr (Or.inl (by simp [h1, a]))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨1, by simp [h1, a]⟩
          · exact Or.inr ⟨0, by simp [h0, b]⟩
      · left
        rw [hτ_eq]; ext x
        simp only [simFace, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        have hxa_eq : xa = (K.color a, σ) := Prod.ext hxa_col hxa_3
        have hxb_eq : xb = (K.color b, σ) := Prod.ext hxb_col hxb_3
        rw [hxa_eq, hxb_eq]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ha_er, rfl⟩
          · exact Or.inr ⟨b, hb_er, rfl⟩
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact Or.inl rfl
          · have hw_σ := (Finset.mem_erase.mp hw).2
            rw [hmem_σ_iff] at hw_σ
            rcases hw_σ with rfl | rfl | rfl
            · exact absurd rfl (Finset.mem_erase.mp hw).1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    calc (incidentFacesOfDim hfin_ch 2 (cornerVertex K v)).card
        ≤ (inc.biUnion fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ σ ∈ inc, (fiber σ).card := Finset.card_biUnion_le
      _ ≤ ∑ _σ ∈ inc, 3 := Finset.sum_le_sum fun σ hσ => by
          simp only [fiber, hσ, ↓reduceDIte]
          refine (Finset.card_insert_le _ _).trans ?_
          calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin 2))).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ = 3 := by
                rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
                decide
      _ = 3 * inc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_antisymm hle (by simpa only [Nat.factorial] using hge)

/-- Exact number of `2`-simplices containing the corner vertex in `Ch^r(Δ²)` is `3^r`. -/
theorem card_topFaces_stdSimplex_two (r : ℕ) :
    (incidentFacesOfDim
      (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex 2) (Set.toFinite _) r)
      2 (iterCornerVertex (ChromaticComplex.stdSimplex 2) r 0)).card = 3 ^ r := by
  induction r with
  | zero =>
    have hfin0 : (ChromaticComplex.stdSimplex 2).complex.faces.Finite := Set.toFinite _
    have heq : incidentFacesOfDim hfin0 2 0 = ({Finset.univ} : Finset (Finset (Fin 3))) := by
      ext σ
      simp only [incidentFacesOfDim, Finset.mem_filter, Set.Finite.mem_toFinset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, hcard⟩
        exact Finset.eq_univ_of_card σ (by simpa using hcard)
      · rintro rfl
        exact ⟨ChromaticComplex.mem_stdSimplex_iff.mpr Finset.univ_nonempty,
          Finset.mem_univ _, by simp⟩
    have hcong :
        (incidentFacesOfDim
          (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex 2) (Set.toFinite _) 0)
          2 (iterCornerVertex (ChromaticComplex.stdSimplex 2) 0 0)).card =
        (incidentFacesOfDim hfin0 2 0).card :=
      @incidentFacesOfDim_card_congr (ChVertex (Fin 3) (Fin 3) 0) (Fin 3)
        instDecidableEqChVertex inferInstance _ _
        (iterChromaticSubdiv_zero (ChromaticComplex.stdSimplex 2))
        (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex 2) (Set.toFinite _) 0)
        hfin0 2 _ _ (iterCornerVertex_zero (ChromaticComplex.stdSimplex 2) 0)
    rw [hcong, heq, Finset.card_singleton, pow_zero]
  | succ r ih =>
    have hfin_r := finite_faces_iterChromaticSubdiv
      (K := ChromaticComplex.stdSimplex 2) (Set.toFinite _) r
    have hfin_ch := finite_faces_chromaticSubdiv hfin_r
    have hcong := @incidentFacesOfDim_card_congr _ _ instDecidableEqChVertex inferInstance _ _
      (iterChromaticSubdiv_succ (ChromaticComplex.stdSimplex 2) r)
      (finite_faces_iterChromaticSubdiv (K := ChromaticComplex.stdSimplex 2)
        (Set.toFinite _) (r + 1))
      hfin_ch 2 _ _ (iterCornerVertex_succ (ChromaticComplex.stdSimplex 2) r 0)
    rw [hcong, pow_succ, mul_comm, ← ih]
    exact card_topFaces_chromaticSubdiv_two hfin_r hfin_ch

/-- Exact closed form for the corner degree in `Ch^r(Δ²)`:
`deg(Ch^r(Δ²), v_r) = 3^r + 1` for every `r : ℕ`. -/
theorem deg_iterChromaticSubdiv_stdSimplex_two (r : ℕ) :
    (iterChromaticSubdiv (ChromaticComplex.stdSimplex 2) r).deg
      (iterCornerVertex (ChromaticComplex.stdSimplex 2) r 0) = 3 ^ r + 1 := by
  induction r with
  | zero =>
    have hN : (ChromaticComplex.stdSimplex 2).neighborSet 0 = ({1, 2} : Finset (Fin 3)) := by
      ext u
      rw [ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff_pair_mem,
        ChromaticComplex.mem_stdSimplex_iff]
      fin_cases u <;> simp
    rw [iterChromaticSubdiv_deg_zero, ChromaticComplex.deg_eq_ncard, hN, Set.ncard_coe_finset]
    decide
  | succ r ih =>
    have hfin_r := finite_faces_iterChromaticSubdiv
      (K := ChromaticComplex.stdSimplex 2) (Set.toFinite _) r
    rw [iterChromaticSubdiv_deg_succ,
      deg_chromaticSubdiv_corner hfin_r
        (iterCornerVertex_isVertex (ChromaticComplex.stdSimplex_isVertex 2 0) r)]
    let K := iterChromaticSubdiv (ChromaticComplex.stdSimplex 2) r
    let v_r := iterCornerVertex (ChromaticComplex.stdSimplex 2) r 0
    let F := hfin_r.toFinset.filter (fun σ => v_r ∈ σ)
    let F1 := incidentFacesOfDim hfin_r 1 v_r
    let F2 := incidentFacesOfDim hfin_r 2 v_r
    have hfinN : (K.neighborSet v_r).Finite := finite_neighborSet_of_finite_faces hfin_r v_r
    have hF1_eq : F1 = hfinN.toFinset.image (fun u => ({v_r, u} : Finset _)) := by
      ext σ
      simp only [F1, incidentFacesOfDim, Finset.mem_filter, Set.Finite.mem_toFinset,
        Finset.mem_image, ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff_pair_mem]
      constructor
      · rintro ⟨hσ, hv, hcard⟩
        have her : (σ.erase v_r).card = 1 := by rw [Finset.card_erase_of_mem hv, hcard]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her
        have huv : u ≠ v_r := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).1
        have hσeq : σ = {v_r, u} := by rw [← Finset.insert_erase hv, hu]
        exact ⟨u, ⟨huv.symm, hσeq ▸ hσ⟩, hσeq.symm⟩
      · rintro ⟨u, ⟨hne, hpair⟩, rfl⟩
        exact ⟨hpair, Finset.mem_insert_self _ _, Finset.card_pair hne⟩
    have hF1_card : F1.card = K.deg v_r := by
      rw [hF1_eq, Finset.card_image_of_injOn, ChromaticComplex.deg_eq_ncard,
        ← Set.ncard_coe_finset, hfinN.coe_toFinset]
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hne₁ : v_r ≠ u₁ :=
        (ChromaticComplex.adj_iff.mp
          (ChromaticComplex.mem_neighborSet_iff.mp
            (hfinN.mem_toFinset.mp (Finset.mem_coe.mp hu₁)))).1
      have hu₁_in : u₁ ∈ ({v_r, u₂} : Finset _) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in
      exact hu₁_in.resolve_left hne₁.symm
    have hF2_card : F2.card = 3 ^ r := card_topFaces_stdSimplex_two r
    have hdisj : Disjoint F1 F2 := by
      refine Finset.disjoint_left.mpr fun σ h1 h2 => ?_
      have c1 := (Finset.mem_filter.mp h1).2.2
      have c2 := (Finset.mem_filter.mp h2).2.2
      omega
    have hsub12 : F1 ∪ F2 ⊆ F := by
      intro σ hσ
      simp only [Finset.mem_union, F1, F2, F, incidentFacesOfDim, Finset.mem_filter] at hσ ⊢
      rcases hσ with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
    have hzero_outside : ∀ σ ∈ F, σ ∉ F1 ∪ F2 → σ.card - 1 = 0 := by
      intro σ hσ hnot
      have hσK : σ ∈ K.complex := hfin_r.mem_toFinset.mp (Finset.mem_filter.mp hσ).1
      have hvσ : v_r ∈ σ := (Finset.mem_filter.mp hσ).2
      have hle3 : σ.card ≤ 3 := card_face_le_three_iterChromaticSubdiv_two r σ hσK
      have hpos : 1 ≤ σ.card := Finset.card_pos.mpr ⟨v_r, hvσ⟩
      have hne2 : σ.card ≠ 2 := fun hc => hnot (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ).1, hvσ, hc⟩))
      have hne3 : σ.card ≠ 3 := fun hc => hnot (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ).1, hvσ, hc⟩))
      omega
    rw [← Finset.sum_subset hsub12 hzero_outside, Finset.sum_union hdisj]
    have hsum1 : ∑ σ ∈ F1, (σ.card - 1) = F1.card := by
      have h1 : ∀ σ ∈ F1, σ.card - 1 = 1 := fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).2.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum2 : ∑ σ ∈ F2, (σ.card - 1) = 2 * F2.card := by
      have h2 : ∀ σ ∈ F2, σ.card - 1 = 2 := fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).2.2]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum1, hsum2, hF1_card, hF2_card, ih, pow_succ]
    omega

/-! ### Refutation of Lemma 1 (`lemma:asymp_boundf`, `main.tex:309-314`) -/

/-- **Refutation of Lemma 1** (`lemma:asymp_boundf`, `main.tex:309-314`):
Lemma 1 claims that for `r > 1`, an `n`-dimensional simplicial complex `K`, and `v ∈ V(K)`,
`deg(Ch^r(K), v) ∈ Θ((n!)^(r - 1) * 2^n * n)`.
For every `n ≥ 2`, the `n`-dimensional standard chromatic simplex `Δ^n` and its corner vertex `0`
violate the upper bound as `r → ∞`: there exist no constant `C : ℝ` and threshold `r₀ : ℕ` such
that `deg(Ch^r(Δ^n), v_r) ≤ C * ((n!)^(r - 1) * 2^n * n)` for all `r > max 1 r₀`. -/
theorem refute_lemma_asymp_boundf (n : ℕ) (hn : 2 ≤ n) :
    (¬ ∃ C : ℝ, ∃ r₀ : ℕ, ∀ r : ℕ, max 1 r₀ < r →
      ((iterChromaticSubdiv (ChromaticComplex.stdSimplex n) r).deg
        (iterCornerVertex (ChromaticComplex.stdSimplex n) r 0) : ℝ) ≤
        C * ((n.factorial : ℝ) ^ (r - 1) * (2 : ℝ) ^ n * (n : ℝ))) ∧
    (ChromaticComplex.stdSimplex n).HasDim n ∧
    (ChromaticComplex.stdSimplex n).IsVertex 0 := by
  refine ⟨?_, ChromaticComplex.stdSimplex_hasDim n, ChromaticComplex.stdSimplex_isVertex n 0⟩
  rintro ⟨C, r₀, hC⟩
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let a : ℝ := ((n.factorial : ℝ) + 1) / (n.factorial : ℝ)
  have hratio_gt : (1 : ℝ) < a := by
    dsimp only [a]
    rw [one_lt_div hfac_pos]
    linarith
  have hbernoulli : ∀ k : ℕ, 1 + (k : ℝ) * (a - 1) ≤ a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hd : (0 : ℝ) < a - 1 := by linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_right ihk (by linarith : (0 : ℝ) ≤ a)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [sq_nonneg (a - 1), mul_nonneg hk0 (sq_nonneg (a - 1))]
  have hstep_pos : (0 : ℝ) < a - 1 := by linarith
  obtain ⟨k, hk_nat⟩ := exists_nat_gt ((max C 1 * (2 : ℝ) ^ n) / (a - 1))
  have hk : max C 1 * (2 : ℝ) ^ n < a ^ k := by
    have hmul : max C 1 * (2 : ℝ) ^ n < (k : ℝ) * (a - 1) :=
      (div_lt_iff₀ hstep_pos).mp hk_nat
    linarith [hbernoulli k]
  let m := max k (max 1 r₀)
  have hm_ge : k ≤ m := le_max_left k (max 1 r₀)
  have hm_pos : 1 ≤ m := le_trans (le_max_left 1 r₀) (le_max_right k (max 1 r₀))
  have hpow_ge : max C 1 * (2 : ℝ) ^ n <
      (((n.factorial : ℝ) + 1) / (n.factorial : ℝ)) ^ m :=
    lt_of_lt_of_le hk (pow_le_pow_right₀ hratio_gt.le hm_ge)
  have hdeg_nat := deg_iterChromaticSubdiv_stdSimplex_ge hn (r := m + 1) (by omega)
  have hdeg : (n : ℝ) * ((n.factorial : ℝ) + 1) ^ m ≤
      ((iterChromaticSubdiv (ChromaticComplex.stdSimplex n) (m + 1)).deg
        (iterCornerVertex (ChromaticComplex.stdSimplex n) (m + 1) 0) : ℝ) := by
    exact_mod_cast hdeg_nat
  have hpow_mul : max C 1 * (2 : ℝ) ^ n * (n.factorial : ℝ) ^ m <
      ((n.factorial : ℝ) + 1) ^ m := by
    rw [div_pow] at hpow_ge
    have hfp : (0 : ℝ) < (n.factorial : ℝ) ^ m := pow_pos hfac_pos m
    exact (lt_div_iff₀ hfp).mp hpow_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hlt : C * ((n.factorial : ℝ) ^ ((m + 1) - 1) * (2 : ℝ) ^ n * (n : ℝ)) <
      ((iterChromaticSubdiv (ChromaticComplex.stdSimplex n) (m + 1)).deg
        (iterCornerVertex (ChromaticComplex.stdSimplex n) (m + 1) 0) : ℝ) :=
    calc C * ((n.factorial : ℝ) ^ ((m + 1) - 1) * (2 : ℝ) ^ n * (n : ℝ))
        = C * ((n.factorial : ℝ) ^ m * (2 : ℝ) ^ n * (n : ℝ)) := by simp
      _ ≤ max C 1 * ((n.factorial : ℝ) ^ m * (2 : ℝ) ^ n * (n : ℝ)) := by gcongr
      _ = (max C 1 * (2 : ℝ) ^ n * (n.factorial : ℝ) ^ m) * (n : ℝ) := by ring
      _ < ((n.factorial : ℝ) + 1) ^ m * (n : ℝ) := mul_lt_mul_of_pos_right hpow_mul hn_pos
      _ = (n : ℝ) * ((n.factorial : ℝ) + 1) ^ m := mul_comm _ _
      _ ≤ _ := hdeg
  exact not_le_of_gt hlt (hC (m + 1) (by omega))

/-! ### Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness for Lemmas 2, 3, and 6 on the `2`-simplex `Δ²`
under all write-read patterns `P ∈ {IC, IAS, IIS}`. -/
theorem nonvacuity_fullInfo_stdSimplex_two (P : WriteReadPattern) :
    (ChromaticComplex.stdSimplex 2).HasDim 2 ∧
    ({cornerVertex (ChromaticComplex.stdSimplex 2) 0,
      cornerVertex (ChromaticComplex.stdSimplex 2) 1} :
        Finset (Fin 3 × Finset (Fin 3))) ∉ (fiStep P (ChromaticComplex.stdSimplex 2)).complex ∧
    4 ≤ (iterFIStep P (ChromaticComplex.stdSimplex 2) 1).deg
      (iterCornerVertex (ChromaticComplex.stdSimplex 2) 1 0) := by
  refine ⟨ChromaticComplex.stdSimplex_hasDim 2,
    lemma_FIP_prop_mesh P (ChromaticComplex.stdSimplex 2) (by decide), ?_⟩
  have h4 : (iterChromaticSubdiv (ChromaticComplex.stdSimplex 2) 1).deg
      (iterCornerVertex (ChromaticComplex.stdSimplex 2) 1 0) = 4 :=
    deg_iterChromaticSubdiv_stdSimplex_two 1
  rw [← h4]
  exact lemma_lateResultLowerBound P (Set.toFinite _) 0 1

end Papers.arxiv_2509_13157
