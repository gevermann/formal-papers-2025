module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2512_06478.FoldedReedSolomon

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rate-Improving Dilution and List-Decoding Capacity of Folded Reed–Solomon Codes

This module formalizes Section 6.3 of Madhu Sudan, *Algebra in Algorithmic Coding Theory*
(`arXiv:2512.06478v1`): the rate-improving dilution map from non-overlapping to overlapping Folded
Reed–Solomon (FRS) codes (Proposition 6.4), the parametric and infinite prime-field family
capacity-achieving list-decoding theorems for Folded Reed–Solomon codes (Theorem 6.5), a
canonical-carrier bridge to `InformationTheory.frsEncodeDegreeLT` and `InformationTheory.frsCode`,
and concrete intended-domain witnesses over `ZMod 7`.

## Main declarations

* `Papers.«arxiv-2512.06478».dilutionSymbol`, `Papers.«arxiv-2512.06478».dilutionSymbol_injective`,
  `Papers.«arxiv-2512.06478».dilutionWord`, `Papers.«arxiv-2512.06478».dilutionWord_injective`,
  `Papers.«arxiv-2512.06478».dilutedEvalSet`,
  `Papers.«arxiv-2512.06478».normHammingDist_dilutionWord_le`,
  `Papers.«arxiv-2512.06478».dilutedEvalEquiv`,
  `Papers.«arxiv-2512.06478».dilutionWord_frsEncode_eq`,
  `Papers.«arxiv-2512.06478».frsEncode_diluted_injective`,
  `Papers.«arxiv-2512.06478».codeRate_diluted_frsCode`: the dilution map `\phi^{(s, s')}`,
  injectivity, relative Hamming distance preservation, diluted evaluation bijection, and rate
  transformation `R' = \frac{1}{s'} \frac{s}{s - s' + 1} R`.
* `Papers.«arxiv-2512.06478».frs_capacity_agreement_threshold_le`,
  `Papers.«arxiv-2512.06478».frs_capacity_agreement_threshold_le_of_ceil`,
  `Papers.«arxiv-2512.06478».frs_geometric_evalSet_props`,
  `Papers.«arxiv-2512.06478».frs_achieves_list_decoding_capacity`,
  `Papers.«arxiv-2512.06478».exists_infinite_frs_achieves_list_decoding_capacity`:
  list-decoding capacity of Folded Reed–Solomon codes up to error fraction `1 - R - \epsilon`,
  including the infinite family over prime fields `ZMod q` with `|S| = \Omega_s(q)`.
* `Papers.«arxiv-2512.06478».frsEncode_geom_eq_frsEncodeDegreeLT`,
  `Papers.«arxiv-2512.06478».mem_frsCode_geom_iff_mem_canonical_frsCode`: canonical-carrier bridge
  identifying the geometric-progression FRS encoding and code with
  `InformationTheory.frsEncodeDegreeLT` and `InformationTheory.frsCode`.
* `Papers.«arxiv-2512.06478».isNonOverlappingFRS_zmod_seven`,
  `Papers.«arxiv-2512.06478».codeRate_frsCode_zmod_seven`: concrete non-overlapping FRS witness
  over `ZMod 7`.

## Source correspondence

* `arxiv-v2.tex`:
  Section 6 (lines 679–706),
  Proposition 6.4 (`\label{prop:dilute}`, lines 685–690),
  Theorem 6.5 (`\label{thm:frs}`, lines 694–705).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 6.3.1: Rate-Improving Dilution Map (Proposition 6.4) -/

section DilutionMap

/-- The **symbol dilution map** `\phi^{(s, s')} : F^s \to (F^{s'})^{s - s' + 1}` splitting a bundle
`(b_0, \ldots, b_{s-1})` of length `s` into `s - s' + 1` overlapping sub-bundles of length `s'`. -/
def dilutionSymbol {F : Type*} {s s' : ℕ} (hs : s' ≤ s) (b : Fin s → F) :
    Fin (s - s' + 1) → (Fin s' → F) :=
  fun j i ↦ b ⟨j.1 + i.1, by omega⟩

/-- Defining formula for `dilutionSymbol`. -/
theorem dilutionSymbol_def {F : Type*} {s s' : ℕ} (hs : s' ≤ s) (b : Fin s → F) :
    dilutionSymbol hs b = fun j : Fin (s - s' + 1) ↦ fun i : Fin s' ↦ b ⟨j.1 + i.1, by omega⟩ :=
  (rfl)

/-- Pointwise evaluation of `dilutionSymbol`. -/
@[simp, grind =]
theorem dilutionSymbol_apply {F : Type*} {s s' : ℕ} (hs : s' ≤ s) (b : Fin s → F)
    (j : Fin (s - s' + 1)) (i : Fin s') :
    dilutionSymbol hs b j i = b ⟨j.1 + i.1, by omega⟩ := (rfl)

/-- The symbol dilution map `dilutionSymbol hs` is injective whenever `1 ≤ s' ≤ s`. -/
theorem dilutionSymbol_injective {F : Type*} {s s' : ℕ} (hs' : 1 ≤ s') (hs : s' ≤ s) :
    Function.Injective (dilutionSymbol (F := F) hs) := by
  intro b₁ b₂ h
  ext idx
  by_cases hlt : (idx : ℕ) < s'
  · have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨idx.1, hlt⟩
    simpa [dilutionSymbol_apply] using h0
  · have h1 := congrFun (congrFun h ⟨idx.1 - (s' - 1), by omega⟩) ⟨s' - 1, by omega⟩
    simp only [dilutionSymbol_apply] at h1
    have hidx : (⟨idx.1 - (s' - 1) + (s' - 1), by omega⟩ : Fin s) = idx :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at h1

/-- The **word dilution map** `\phi_n : (F^s)^\iota \to (F^{s'})^{\iota \times (s - s' + 1)}`
applying `dilutionSymbol` coordinatewise to a word `x : ι → (Fin s → F)`. -/
def dilutionWord {ι F : Type*} {s s' : ℕ} (hs : s' ≤ s) (x : ι → (Fin s → F)) :
    ι × Fin (s - s' + 1) → (Fin s' → F) :=
  fun aj ↦ dilutionSymbol hs (x aj.1) aj.2

/-- Defining formula for `dilutionWord`. -/
theorem dilutionWord_def {ι F : Type*} {s s' : ℕ} (hs : s' ≤ s) (x : ι → (Fin s → F)) :
    dilutionWord hs x = fun aj : ι × Fin (s - s' + 1) ↦ dilutionSymbol hs (x aj.1) aj.2 := (rfl)

/-- Pointwise evaluation of `dilutionWord`. -/
@[simp, grind =]
theorem dilutionWord_apply {ι F : Type*} {s s' : ℕ} (hs : s' ≤ s) (x : ι → (Fin s → F))
    (aj : ι × Fin (s - s' + 1)) :
    dilutionWord hs x aj = dilutionSymbol hs (x aj.1) aj.2 := (rfl)

/-- The word dilution map `dilutionWord hs` is injective whenever `1 ≤ s' ≤ s`. -/
theorem dilutionWord_injective {ι F : Type*} {s s' : ℕ} (hs' : 1 ≤ s') (hs : s' ≤ s) :
    Function.Injective (dilutionWord (ι := ι) (F := F) hs) := by
  intro x₁ x₂ h
  funext a
  exact dilutionSymbol_injective hs' hs (funext fun j ↦ congrFun h (a, j))

/-- The **diluted evaluation set**
`S' = \{\alpha \cdot \omega^j \mid \alpha \in S,\, 0 \le j \le s - s'\}`. -/
def dilutedEvalSet {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s s' : ℕ) (S : Finset F) : Finset F :=
  (S ×ˢ Finset.range (s - s' + 1)).image fun aj ↦ aj.1 * ω ^ aj.2

/-- Defining formula for `dilutedEvalSet`. -/
theorem dilutedEvalSet_def {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s s' : ℕ) (S : Finset F) :
    dilutedEvalSet ω s s' S =
      (S ×ˢ Finset.range (s - s' + 1)).image fun aj ↦ aj.1 * ω ^ aj.2 := (rfl)

/-- Membership characterization for `dilutedEvalSet`. -/
@[simp, grind =]
theorem mem_dilutedEvalSet {F : Type*} [CommSemiring F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F} {x : F} :
    x ∈ dilutedEvalSet ω s s' S ↔ ∃ a ∈ S, ∃ j < s - s' + 1, a * ω ^ j = x := by
  simp only [dilutedEvalSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨a, j, ⟨ha, hj⟩, h⟩ ↦ ⟨a, ha, j, hj, h⟩,
    fun ⟨a, ha, j, hj, h⟩ ↦ ⟨a, j, ⟨ha, hj⟩, h⟩⟩

/-- Unnormalized Hamming distance under `dilutionWord` is at most `s - s' + 1` times the original
Hamming distance. -/
theorem hammingDist_dilutionWord_le {ι F : Type*} [Fintype ι] [DecidableEq F]
    {s s' : ℕ} (hs : s' ≤ s) (x y : ι → (Fin s → F)) :
    hammingDist (dilutionWord hs x) (dilutionWord hs y) ≤ (s - s' + 1) * hammingDist x y := by
  let D : Finset ι := Finset.univ.filter fun a : ι ↦ x a ≠ y a
  have hsub : (Finset.univ.filter fun aj : ι × Fin (s - s' + 1) ↦
      dilutionWord hs x aj ≠ dilutionWord hs y aj) ⊆
        D ×ˢ (Finset.univ : Finset (Fin (s - s' + 1))) := fun aj haj ↦ by
    rw [Finset.mem_filter] at haj; rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ aj.1, fun hxy ↦ haj.2 ?_⟩, Finset.mem_univ aj.2⟩
    simp [dilutionWord, hxy]
  calc hammingDist (dilutionWord hs x) (dilutionWord hs y)
      ≤ (D ×ˢ (Finset.univ : Finset (Fin (s - s' + 1)))).card := Finset.card_le_card hsub
    _ = (s - s' + 1) * hammingDist x y := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]; rfl

/-- **Relative distance monotonicity of the dilution map**: for any `s' ≤ s` and words
`x, y : ι → (Fin s → F)`, `\delta(\phi_n(x), \phi_n(y)) \le \delta(x, y)`. -/
theorem normHammingDist_dilutionWord_le {ι F : Type*} [Fintype ι] [DecidableEq F]
    {s s' : ℕ} (hs : s' ≤ s) (x y : ι → (Fin s → F)) :
    normHammingDist (dilutionWord hs x) (dilutionWord hs y) ≤ normHammingDist x y := by
  have hpos : (0 : ℝ) < ((s - s' + 1 : ℕ) : ℝ) := by positivity
  have hdist : (hammingDist (dilutionWord hs x) (dilutionWord hs y) : ℝ) ≤
      ((s - s' + 1 : ℕ) : ℝ) * (hammingDist x y : ℝ) := by
    exact_mod_cast hammingDist_dilutionWord_le hs x y
  rw [normHammingDist_def, normHammingDist_def, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_comm (Fintype.card ι : ℝ)]
  exact (div_le_div_of_nonneg_right hdist (by positivity)).trans_eq
    (mul_div_mul_left _ _ hpos.ne')

/-- Applying `dilutionSymbol hs` to a folded bundle `frsBundleEval ω s p a` at sub-bundle index `j`
yields `frsBundleEval ω s' p (a * ω ^ j)`. -/
@[simp, grind =]
theorem dilutionSymbol_frsBundleEval {F : Type*} [CommSemiring F]
    {s s' : ℕ} (hs : s' ≤ s) (ω : F) (p : Polynomial F) (a : F) (j : Fin (s - s' + 1)) :
    dilutionSymbol hs (frsBundleEval ω s p a) j = frsBundleEval ω s' p (a * ω ^ (j : ℕ)) := by
  ext i; simp only [dilutionSymbol_apply, frsBundleEval_apply]; congr 1; rw [pow_add]; ring

/-- For a non-overlapping FRS locus `S` with `(0 : F) ∉ S`, `1 ≤ s' ≤ s`, and `i \mapsto \omega^i`
injective on `Fin s`, the map `(a, j) \mapsto a \cdot \omega^j` is a bijection from
`S \times \mathrm{Fin}\,(s - s' + 1)` onto `dilutedEvalSet ω s s' S`. -/
def dilutedEvalEquiv {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ))) :
    S × Fin (s - s' + 1) ≃ dilutedEvalSet ω s s' S :=
  Equiv.ofBijective
    (fun aj ↦ ⟨aj.1.1 * ω ^ (aj.2 : ℕ),
      mem_dilutedEvalSet.mpr ⟨aj.1.1, aj.1.2, aj.2, aj.2.2, rfl⟩⟩)
    ⟨by
      rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ heq
      have hval : ω ^ (j₁ : ℕ) * a₁.1 = ω ^ (j₂ : ℕ) * a₂.1 := by
        have := congrArg Subtype.val heq; dsimp only at this; linear_combination this
      have hinj := frsTotalEval_injective hNO h0 hω
        (a₁ := (a₁, ⟨j₁.1, by omega⟩)) (a₂ := (a₂, ⟨j₂.1, by omega⟩)) hval
      have ha : a₁ = a₂ := congrArg Prod.fst hinj
      have hj : j₁ = j₂ := Fin.ext (congrArg (fun p : S × Fin s ↦ (p.2 : ℕ)) hinj)
      exact Prod.ext ha hj,
     by
      rintro ⟨x, hx⟩
      obtain ⟨a, ha, j, hj, rfl⟩ := mem_dilutedEvalSet.mp hx
      exact ⟨(⟨a, ha⟩, ⟨j, hj⟩), rfl⟩⟩

/-- Underlying field value of `dilutedEvalEquiv`. -/
@[simp, grind =]
theorem dilutedEvalEquiv_apply_coe {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)))
    (aj : S × Fin (s - s' + 1)) :
    ((dilutedEvalEquiv hs' hs hNO h0 hω aj : dilutedEvalSet ω s s' S) : F) =
      aj.1.1 * ω ^ (aj.2 : ℕ) := (rfl)

/-- Cardinality of `dilutedEvalSet ω s s' S` for a non-overlapping FRS locus `S`:
`|S'| = |S| (s - s' + 1)`. -/
theorem card_dilutedEvalSet {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ))) :
    (dilutedEvalSet ω s s' S).card = S.card * (s - s' + 1) := by
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_congr (dilutedEvalEquiv hs' hs hNO h0 hω)).symm

/-- **Dilution of a non-overlapping FRS encoding is an overlapping FRS encoding on `S'`**:
under `dilutedEvalEquiv`, `dilutionWord hs (frsEncode ω s S k m)` coincides with
`frsEncode ω s' (dilutedEvalSet ω s s' S) k m`. -/
theorem dilutionWord_frsEncode_eq {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F} {k : ℕ}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)))
    (m : Fin k → F) (aj : S × Fin (s - s' + 1)) :
    dilutionWord hs (frsEncode ω s S k m) aj =
      frsEncode ω s' (dilutedEvalSet ω s s' S) k m
        (dilutedEvalEquiv hs' hs hNO h0 hω aj) := by
  simp [dilutionWord_apply, frsEncode_apply, dilutionSymbol_frsBundleEval]

/-- Image of `frsCode ω s S k` under coordinate reindexing by `(dilutedEvalEquiv).symm` after
`dilutionWord hs` equals `frsCode ω s' (dilutedEvalSet ω s s' S) k`. -/
theorem image_dilutionWord_frsCode_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F} {k : ℕ}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ))) :
    (frsCode ω s S k).image
      (fun c x ↦ dilutionWord hs c ((dilutedEvalEquiv hs' hs hNO h0 hω).symm x)) =
        frsCode ω s' (dilutedEvalSet ω s s' S) k := by
  ext c'
  simp only [Finset.mem_image, mem_frsCode, exists_exists_eq_and]
  refine exists_congr fun m ↦ ?_
  have heq : (fun x ↦ dilutionWord hs (frsEncode ω s S k m)
      ((dilutedEvalEquiv hs' hs hNO h0 hω).symm x)) =
        frsEncode ω s' (dilutedEvalSet ω s s' S) k m := funext fun x ↦ by
    have h := dilutionWord_frsEncode_eq hs' hs hNO h0 hω m
      ((dilutedEvalEquiv hs' hs hNO h0 hω).symm x)
    rwa [Equiv.apply_symm_apply] at h
  rw [heq]

/-- For a non-overlapping FRS locus `S` with `(0 : F) ∉ S`, `1 ≤ s' ≤ s`, `i \mapsto \omega^i`
injective on `Fin s`, and `k ≤ s * S.card`, the diluted overlapping FRS encoder
`frsEncode ω s' (dilutedEvalSet ω s s' S) k` is injective. -/
theorem frsEncode_diluted_injective {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F} {k : ℕ}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)))
    (hk : k ≤ s * S.card) :
    Function.Injective (frsEncode ω s' (dilutedEvalSet ω s s' S) k) := by
  intro m₁ m₂ h
  have hdil : dilutionWord hs (frsEncode ω s S k m₁) =
      dilutionWord hs (frsEncode ω s S k m₂) := by
    funext aj
    rw [dilutionWord_frsEncode_eq hs' hs hNO h0 hω m₁ aj,
      dilutionWord_frsEncode_eq hs' hs hNO h0 hω m₂ aj, h]
  exact frsEncode_injective_of_isNonOverlappingFRS hNO h0 hω hk
    (dilutionWord_injective hs' hs hdil)

/-- **Rate transformation under the dilution map**: if `C = frsCode ω s S k` is a non-overlapping
FRS code of rate `R` and `C' = frsCode ω s' (dilutedEvalSet ω s s' S) k` is its diluted overlapping
FRS code, then `R(C') = \frac{1}{s'} \frac{s}{s - s' + 1} R(C)`. -/
theorem codeRate_diluted_frsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s s' : ℕ} {S : Finset F} {k : ℕ}
    (hs' : 1 ≤ s') (hs : s' ≤ s)
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ))) :
    codeRate (frsCode ω s' (dilutedEvalSet ω s s' S) k) =
      (1 / (s' : ℝ)) * ((s : ℝ) / ((s : ℝ) - (s' : ℝ) + 1)) *
        codeRate (frsCode ω s S k) := by
  let e := dilutedEvalEquiv hs' hs hNO h0 hω
  have hφ_inj : Function.Injective
      (fun (c : S → (Fin s → F)) (x : dilutedEvalSet ω s s' S) ↦
        dilutionWord hs c (e.symm x)) := by
    intro c₁ c₂ h
    refine dilutionWord_injective hs' hs (funext fun aj ↦ ?_)
    have h' := congrFun h (e aj)
    simpa [e] using h'
  have hcard : (frsCode ω s' (dilutedEvalSet ω s s' S) k).card = (frsCode ω s S k).card := by
    rw [← image_dilutionWord_frsCode_eq hs' hs hNO h0 hω]
    exact Finset.card_image_of_injective _ hφ_inj
  have hA : Fintype.card (Fin s → F) = (Fintype.card F) ^ s := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA' : Fintype.card (Fin s' → F) = (Fintype.card F) ^ s' := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hcast : ((S.card * (s - s' + 1) : ℕ) : ℝ) =
      (S.card : ℝ) * ((s : ℝ) - (s' : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hs, Nat.cast_one]
  rw [codeRate_def, codeRate_def, hcard, hA, hA', Fintype.card_coe, Fintype.card_coe,
    card_dilutedEvalSet hs' hs hNO h0 hω, hcast, Real.logb, Real.logb, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow]
  calc (Real.log ((frsCode ω s S k).card : ℝ) / ((s' : ℝ) * Real.log (Fintype.card F : ℝ))) /
          ((S.card : ℝ) * ((s : ℝ) - (s' : ℝ) + 1))
      = ((s : ℝ) * (s : ℝ)⁻¹) *
          (Real.log ((frsCode ω s S k).card : ℝ) *
            ((s' : ℝ)⁻¹ * (Real.log (Fintype.card F : ℝ))⁻¹) *
            ((S.card : ℝ)⁻¹ * ((s : ℝ) - (s' : ℝ) + 1)⁻¹)) := by
        rw [mul_inv_cancel₀ hs_ne, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    _ = (1 * (s' : ℝ)⁻¹) * ((s : ℝ) * ((s : ℝ) - (s' : ℝ) + 1)⁻¹) *
          ((Real.log ((frsCode ω s S k).card : ℝ) *
            ((s : ℝ)⁻¹ * (Real.log (Fintype.card F : ℝ))⁻¹)) * (S.card : ℝ)⁻¹) := by ring
    _ = (1 / (s' : ℝ)) * ((s : ℝ) / ((s : ℝ) - (s' : ℝ) + 1)) *
          ((Real.log ((frsCode ω s S k).card : ℝ) / ((s : ℝ) * Real.log (Fintype.card F : ℝ))) /
            (S.card : ℝ)) := by simp only [div_eq_mul_inv, mul_inv]

end DilutionMap

/-! ### Section 6.3.2: Folded Reed–Solomon Codes Achieve List-Decoding Capacity (Theorem 6.5) -/

section FRSCapacity

/-- **Capacity agreement-threshold inequality**: for `\epsilon > 0`, `2 \le s'`,
`1 / \epsilon \le s'`, `s = (s' + 1)(s' - 1)`, and `n' = n (s - s' + 1)`,
`k + \frac{n' - k}{s' + 1} \le \left(\frac{k}{s n} + \epsilon\right) n'`. -/
theorem frs_capacity_agreement_threshold_le
    {ε : ℝ} (hε : 0 < ε) {s' s k n n' : ℕ}
    (hs'2 : 2 ≤ s') (hεs' : 1 / ε ≤ (s' : ℝ))
    (hs_eq : s = (s' + 1) * (s' - 1))
    (hn : 1 ≤ n) (hn'_eq : n' = n * (s - s' + 1)) :
    (k : ℝ) + ((n' : ℝ) - (k : ℝ)) / ((s' : ℝ) + 1) ≤
      ((k : ℝ) / ((s : ℝ) * (n : ℝ)) + ε) * (n' : ℝ) := by
  have hs_ge : s' ≤ s := by
    rw [hs_eq]
    exact (mul_one s').symm.le.trans (Nat.mul_le_mul (Nat.le_succ s') (by omega))
  have hs_cast : (s : ℝ) = ((s' : ℝ) + 1) * ((s' : ℝ) - 1) := by
    rw [hs_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ s'), Nat.cast_one]
  have hn'_cast : (n' : ℝ) = (n : ℝ) * ((s : ℝ) - (s' : ℝ) + 1) := by
    rw [hn'_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hs_ge, Nat.cast_one]
  have hs'1_pos : (0 : ℝ) < (s' : ℝ) + 1 := by positivity
  have hs'm1_pos : (0 : ℝ) < (s' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'2
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by rw [hs_cast]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h_k_term :
      (k : ℝ) + (- (k : ℝ)) / ((s' : ℝ) + 1) =
        ((k : ℝ) / ((s : ℝ) * (n : ℝ))) * (n' : ℝ) := by
    rw [hn'_cast, hs_cast]; field_simp; ring
  have h_n'_term : (n' : ℝ) / ((s' : ℝ) + 1) ≤ ε * (n' : ℝ) := by
    rw [div_le_iff₀ hs'1_pos]
    have h1 : 1 ≤ (s' : ℝ) * ε := (div_le_iff₀ hε).mp hεs'
    have h2 : 1 ≤ ε * ((s' : ℝ) + 1) := by linarith
    calc (n' : ℝ) = 1 * (n' : ℝ) := (one_mul _).symm
      _ ≤ (ε * ((s' : ℝ) + 1)) * (n' : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n')
      _ = ε * (n' : ℝ) * ((s' : ℝ) + 1) := by ring
  calc (k : ℝ) + ((n' : ℝ) - (k : ℝ)) / ((s' : ℝ) + 1)
      = ((k : ℝ) + (- (k : ℝ)) / ((s' : ℝ) + 1)) + (n' : ℝ) / ((s' : ℝ) + 1) := by ring
    _ ≤ ((k : ℝ) / ((s : ℝ) * (n : ℝ))) * (n' : ℝ) + ε * (n' : ℝ) :=
        add_le_add (le_of_eq h_k_term) h_n'_term
    _ = ((k : ℝ) / ((s : ℝ) * (n : ℝ)) + ε) * (n' : ℝ) := by ring

/-- When `s' = max 2 (⌈1 / ε⌉₊ + 1)`, `s = (s' + 1) * (s' - 1)`, `n' = n * (s - s' + 1)` (`1 ≤ n`),
and `k = max 1 ⌈R * s * n⌉₊` (`0 ≤ R`), the overlapping FRS agreement threshold satisfies
`k + (n' - k) / (s' + 1) ≤ (R + ε) * n'`. -/
theorem frs_capacity_agreement_threshold_le_of_ceil
    {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    let s' := max 2 (⌈1 / ε⌉₊ + 1)
    let s := (s' + 1) * (s' - 1)
    let n' := n * (s - s' + 1)
    let k := max 1 ⌈R * (s : ℝ) * (n : ℝ)⌉₊
    (k : ℝ) + ((n' : ℝ) - (k : ℝ)) / ((s' : ℝ) + 1) ≤ (R + ε) * (n' : ℝ) := by
  intro s' s n' k
  have hs'2 : 2 ≤ s' := le_max_left 2 _
  have hs'_ge_ceil : ⌈1 / ε⌉₊ + 1 ≤ s' := le_max_right 2 _
  have h1_div_ε : 1 / ε ≤ (s' : ℝ) - 1 := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (s' : ℝ) := by exact_mod_cast hs'_ge_ceil
    linarith
  have hs'1_pos : (0 : ℝ) < (s' : ℝ) + 1 := by positivity
  have hs'm1_pos : (0 : ℝ) < (s' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'2
    linarith
  have hs_ge : s' ≤ s := by
    dsimp only [s]
    exact (mul_one s').symm.le.trans (Nat.mul_le_mul (Nat.le_succ s') (by omega))
  have hs_sub : s - s' + 1 = s' * (s' - 1) := by
    have h1 : s = s' * (s' - 1) + (s' - 1) := by dsimp only [s]; rw [add_mul, one_mul]
    omega
  have hs_cast : (s : ℝ) = ((s' : ℝ) + 1) * ((s' : ℝ) - 1) := by
    dsimp only [s]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ s'), Nat.cast_one]
  have hn'_cast : (n' : ℝ) = (n : ℝ) * (s' : ℝ) * ((s' : ℝ) - 1) := by
    dsimp only [n']
    rw [hs_sub, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s'), Nat.cast_one]; ring
  have hk_le : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) + 1 := by
    have hnonneg : 0 ≤ R * (s : ℝ) * (n : ℝ) := by positivity
    dsimp only [k]
    rcases le_total 1 ⌈R * (s : ℝ) * (n : ℝ)⌉₊ with hle | hle
    · rw [max_eq_right hle]; exact (Nat.ceil_lt_add_one hnonneg).le
    · rw [max_eq_left hle, Nat.cast_one]; linarith
  have h_k_part :
      (k : ℝ) + ((n' : ℝ) - (k : ℝ)) / ((s' : ℝ) + 1) ≤
        R * (n' : ℝ) + ((s' : ℝ) + (n' : ℝ)) / ((s' : ℝ) + 1) := by
    have hcoef : 0 ≤ (s' : ℝ) / ((s' : ℝ) + 1) := by positivity
    calc (k : ℝ) + ((n' : ℝ) - (k : ℝ)) / ((s' : ℝ) + 1)
        = (k : ℝ) * ((s' : ℝ) / ((s' : ℝ) + 1)) + (n' : ℝ) / ((s' : ℝ) + 1) := by
          field_simp; ring
      _ ≤ (R * (s : ℝ) * (n : ℝ) + 1) * ((s' : ℝ) / ((s' : ℝ) + 1)) +
            (n' : ℝ) / ((s' : ℝ) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hk_le hcoef) le_rfl
      _ = R * (n' : ℝ) + ((s' : ℝ) + (n' : ℝ)) / ((s' : ℝ) + 1) := by
          rw [hs_cast, hn'_cast]; field_simp; ring
  have hn'_ge : (s' : ℝ) * ((s' : ℝ) - 1) ≤ (n' : ℝ) := by
    rw [hn'_cast]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h_err_part : ((s' : ℝ) + (n' : ℝ)) / ((s' : ℝ) + 1) ≤ ε * (n' : ℝ) := by
    have h1 : ((s' : ℝ) + (n' : ℝ)) / ((s' : ℝ) + 1) ≤ (n' : ℝ) / ((s' : ℝ) - 1) := by
      rw [div_le_div_iff₀ hs'1_pos hs'm1_pos]; nlinarith
    have h2 : (n' : ℝ) / ((s' : ℝ) - 1) ≤ ε * (n' : ℝ) := by
      rw [div_le_iff₀ hs'm1_pos]
      have hε_mul : 1 ≤ ((s' : ℝ) - 1) * ε := (div_le_iff₀ hε).mp h1_div_ε
      have hn'_nonneg : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg n'
      nlinarith
    exact h1.trans h2
  linarith

private lemma finsetToTuple_mem_range {M : Type*} [Nonempty M] {L : ℕ}
    (A : Finset M) (hA : A.card ≤ L) :
    ∃ f : Fin L → M, ∀ m ∈ A, m ∈ Set.range f := by
  classical
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f : Fin L → M := fun i ↦
    if h : (i : ℕ) < A.card then (e ⟨i.1, h⟩).1 else Classical.arbitrary M
  refine ⟨f, fun m hm ↦ ?_⟩
  let idx : Fin A.card := e.symm ⟨m, hm⟩
  refine ⟨⟨idx.1, idx.2.trans_le hA⟩, ?_⟩
  dsimp only [f]; split_ifs with h
  · simp [idx]
  · exact False.elim (h idx.2)

private lemma card_attach_filter_eq_sub_hammingDist {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) (m : Fin k → F) (r : S → (Fin s → F)) :
    ((S.attach.filter fun x ↦ r x = frsBundleEval ω s (rsMsgPoly m) x.1).card : ℝ) =
      (S.card : ℝ) - (hammingDist (frsEncode ω s S k m) r : ℝ) := by
  have hpart :
      (S.attach.filter fun x ↦ r x = frsBundleEval ω s (rsMsgPoly m) x.1).card +
        hammingDist (frsEncode ω s S k m) r = S.card := by
    have h1 : hammingDist (frsEncode ω s S k m) r =
        (S.attach.filter fun x ↦ ¬ (r x = frsBundleEval ω s (rsMsgPoly m) x.1)).card := by
      rw [hammingDist, Finset.univ_eq_attach]
      refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
      rw [frsEncode_apply, ne_comm]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_attach]
  exact eq_sub_of_add_eq (by exact_mod_cast hpart)

/-- For a nonzero element `\omega \in F` with `\omega^i \ne 1` for all `0 < i < |F| - 1` and
`s n \le |F| - 1` (`1 \le s`), the geometric-progression locus
`S = \{\omega^{a s} \mid 0 \le a < n\}` has cardinality `n`, does not contain `0`, and is a
non-overlapping FRS locus. -/
theorem frs_geometric_evalSet_props {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} (hω0 : ω ≠ 0)
    (hω : ∀ i : ℕ, 0 < i → i < Fintype.card F - 1 → ω ^ i ≠ 1)
    {s n : ℕ} (hs : 1 ≤ s) (hsn : s * n ≤ Fintype.card F - 1) :
    let S : Finset F := (Finset.range n).image fun a ↦ ω ^ (a * s)
    S.card = n ∧ (0 : F) ∉ S ∧ IsNonOverlappingFRS ω s S := by
  intro S
  have hbound : ∀ {a i : ℕ}, a < n → i < s → a * s + i < Fintype.card F - 1 := fun ha hi ↦ by
    calc _ < _ + s := Nat.add_lt_add_left hi _
      _ = (_ + 1) * s := by ring
      _ ≤ n * s := Nat.mul_le_mul_right s ha
      _ ≤ Fintype.card F - 1 := by rw [mul_comm]; exact hsn
  have hpow_inj : ∀ {a b : ℕ}, a < Fintype.card F - 1 → b < Fintype.card F - 1 →
      ω ^ a = ω ^ b → a = b := fun {a b} ha hb hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have h1 : ω ^ (b - a) * ω ^ a = 1 * ω ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hab]
      exact hω (b - a) (by omega) (by omega) (mul_right_cancel₀ (pow_ne_zero a hω0) h1)
    · rfl
    · exfalso
      have h1 : ω ^ (a - b) * ω ^ b = 1 * ω ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, hab]
      exact hω (a - b) (by omega) (by omega) (mul_right_cancel₀ (pow_ne_zero b hω0) h1)
  have hS_card : S.card = n := by
    have hinj : Set.InjOn (fun a : ℕ ↦ ω ^ (a * s)) (Finset.range n) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
      exact Nat.eq_of_mul_eq_mul_right hs
        (hpow_inj (by simpa using hbound ha₁ hs) (by simpa using hbound ha₂ hs) heq)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have h0_not_mem : (0 : F) ∉ S := fun h0 ↦ by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h0
    exact pow_ne_zero (a * s) hω0 ha
  refine ⟨hS_card, h0_not_mem, isNonOverlappingFRS_iff.mpr fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
  rw [Finset.disjoint_left]; intro y hy₁ hy₂
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hx₂
  rw [Finset.mem_range] at ha₁ ha₂
  obtain ⟨i₁, hi₁, rfl⟩ := mem_frsBundleSet.mp hy₁
  obtain ⟨i₂, hi₂, heq⟩ := mem_frsBundleSet.mp hy₂
  rw [← pow_add, ← pow_add] at heq
  have hidx : a₁ * s + i₁ = a₂ * s + i₂ := hpow_inj (hbound ha₁ hi₁) (hbound ha₂ hi₂) heq.symm
  have h1 : (a₁ * s + i₁) / s = a₁ := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr hi₁), add_zero]
  have h2 : (a₂ * s + i₂) / s = a₂ := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr hi₂), add_zero]
  exact hne (by rw [← h1, ← h2, hidx])

/-- **Parametric Capacity-Achieving List Decoding of Folded Reed–Solomon Codes**:
for every `\epsilon > 0` and `R \in [0, 1]`, let `s' = \max(2, \lceil 1 / \epsilon \rceil + 1)` and
`s = (s' + 1)(s' - 1)`. For every finite field `F`, nonzero `\omega \in F` of multiplicative order
at least `Fintype.card F - 1` (`\forall 0 < i < |F| - 1,\, \omega^i \ne 1`), and `1 \le n` with
`s n \le |F| - 1`, let `S = \{\omega^{a s} \mid 0 \le a < n\}` and
`k = \max(1, \lceil R s n \rceil)`:
1. `S.card = n`, `(0 : F) ∉ S`, and `IsNonOverlappingFRS ω s S`,
2. `R \le codeRate (frsCode ω s S k)` and `codeRate (frsCode ω s S k) = k / (s n)`,
3. there exists a `(\max(0, 1 - R - \epsilon), |F|^{s'})`-list decoder `D` (and hence also a
   `(1 - R - \epsilon, |F|^{s'})`-list decoder) for `frsEncode ω s S k`. -/
theorem frs_achieves_list_decoding_capacity
    {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} (hω0 : ω ≠ 0)
    (hω : ∀ i : ℕ, 0 < i → i < Fintype.card F - 1 → ω ^ i ≠ 1)
    {n : ℕ} (hn : 1 ≤ n)
    (hsn : ((max 2 (⌈1 / ε⌉₊ + 1) + 1) * (max 2 (⌈1 / ε⌉₊ + 1) - 1)) * n ≤
      Fintype.card F - 1) :
    let s' := max 2 (⌈1 / ε⌉₊ + 1)
    let s := (s' + 1) * (s' - 1)
    let S : Finset F := (Finset.range n).image fun a ↦ ω ^ (a * s)
    let k := max 1 ⌈R * (s : ℝ) * (n : ℝ)⌉₊
    S.card = n ∧
      (0 : F) ∉ S ∧
      IsNonOverlappingFRS ω s S ∧
      R ≤ codeRate (frsCode ω s S k) ∧
      codeRate (frsCode ω s S k) = (k : ℝ) / ((s : ℝ) * (n : ℝ)) ∧
      ∃ D : (S → (Fin s → F)) → (Fin ((Fintype.card F) ^ s') → (Fin k → F)),
        IsListDecoder (max 0 (1 - R - ε)) (frsEncode ω s S k) D ∧
        IsListDecoder (1 - R - ε) (frsEncode ω s S k) D := by
  intro s' s S k
  change s * n ≤ Fintype.card F - 1 at hsn
  have hs'2 : 2 ≤ s' := le_max_left 2 _
  have hs'1 : 1 ≤ s' := by omega
  have hs_ge : s' ≤ s := by
    dsimp only [s]
    exact (mul_one s').symm.le.trans (Nat.mul_le_mul (Nat.le_succ s') (by omega))
  have hs_pos : 1 ≤ s := by omega
  obtain ⟨hS_card, h0_not_mem, hNO⟩ := frs_geometric_evalSet_props hω0 hω hs_pos hsn
  have hs_lt_q : s ≤ Fintype.card F - 1 :=
    (mul_one s).symm.le.trans ((Nat.mul_le_mul_left s hn).trans hsn)
  have hω_s : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)) :=
    pow_injective_on_fin hω0 fun i hi h1 ↦
      by_contra fun hne0 ↦ hω i (Nat.pos_of_ne_zero hne0) (hi.trans_le hs_lt_q) h1
  have hk_le_sn : k ≤ s * n := by
    have h1 : ⌈R * (s : ℝ) * (n : ℝ)⌉₊ ≤ s * n := by
      rw [Nat.ceil_le]
      have hsn_nonneg : (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by positivity
      calc R * (s : ℝ) * (n : ℝ) = R * ((s : ℝ) * (n : ℝ)) := by ring
        _ ≤ 1 * ((s : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_right hR1 hsn_nonneg
        _ = ((s * n : ℕ) : ℝ) := by push_cast; ring
    exact max_le (Nat.mul_pos hs_pos hn) h1
  have hk_le_sS : k ≤ s * S.card := by rwa [hS_card]
  have hrate_eq : codeRate (frsCode ω s S k) = (k : ℝ) / ((s : ℝ) * (n : ℝ)) := by
    rw [codeRate_frsCode_of_isNonOverlappingFRS hNO h0_not_mem hω_s hk_le_sS, hS_card]
  have hR_le : R ≤ codeRate (frsCode ω s S k) := by
    rw [hrate_eq]
    have hsn_pos : (0 : ℝ) < (s : ℝ) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hsn_pos]
    calc R * ((s : ℝ) * (n : ℝ)) = R * (s : ℝ) * (n : ℝ) := by ring
      _ ≤ (⌈R * (s : ℝ) * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
  refine ⟨hS_card, h0_not_mem, hNO, hR_le, hrate_eq, ?_⟩
  classical
  by_cases hp : 0 ≤ 1 - R - ε
  · let S' := dilutedEvalSet ω s s' S
    have hS'_card : S'.card = n * (s - s' + 1) := by
      rw [card_dilutedEvalSet hs'1 hs_ge hNO h0_not_mem hω_s, hS_card]
    have hω_k : Function.Injective (fun j : Fin k ↦ ω ^ (j : ℕ)) :=
      pow_injective_on_fin hω0 fun i hi h1 ↦
        by_contra fun hne0 ↦ hω i (Nat.pos_of_ne_zero hne0) (hi.trans_le (hk_le_sn.trans hsn)) h1
    let e := dilutedEvalEquiv hs'1 hs_ge hNO h0_not_mem hω_s
    let r' : (S → (Fin s → F)) → (S' → (Fin s' → F)) := fun r x ↦ dilutionWord hs_ge r (e.symm x)
    have hthresh := frs_capacity_agreement_threshold_le_of_ceil hε hR0 hn
    dsimp only at hthresh; rw [← hS'_card] at hthresh
    have hD_all : ∀ r : S → (Fin s → F),
        ∃ f : Fin ((Fintype.card F) ^ s') → (Fin k → F),
          ∀ m : Fin k → F,
            normHammingDist (frsEncode ω s S k m) r ≤ 1 - R - ε → m ∈ Set.range f := fun r ↦ by
      obtain ⟨L, hL_card, hL_mem⟩ := overlap_frs_list_decoder ω S' (r' r) hs'1 hω_k
      let M : Finset (Fin k → F) := Finset.univ.filter fun m : Fin k → F ↦ rsMsgPoly m ∈ L
      have hM_card : M.card ≤ (Fintype.card F) ^ s' := by
        have hsub : M.image rsMsgPoly ⊆ L := fun p hp ↦ by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hm).2
        rw [← Finset.card_image_of_injective M (rsMsgPoly_injective k)]
        exact (Finset.card_le_card hsub).trans hL_card
      obtain ⟨f, hf⟩ := finsetToTuple_mem_range M hM_card
      refine ⟨f, fun m hmr ↦ hf m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩)⟩
      apply hL_mem (rsMsgPoly m) (rsMsgPoly_mem_degreeLT m)
      have hdist_le : normHammingDist (frsEncode ω s' S' k m) (r' r) ≤ 1 - R - ε := by
        have heq : normHammingDist (frsEncode ω s' S' k m) (r' r) =
            normHammingDist (dilutionWord hs_ge (frsEncode ω s S k m))
              (dilutionWord hs_ge r) := by
          have hcomp := normHammingDist_comp_equiv e.symm (Equiv.refl (Fin s' → F))
            (dilutionWord hs_ge (frsEncode ω s S k m)) (dilutionWord hs_ge r)
          dsimp only [r', Equiv.refl_apply] at hcomp ⊢
          rw [← hcomp]; congr 1; refine funext fun x ↦ ?_
          have h := (dilutionWord_frsEncode_eq hs'1 hs_ge hNO h0_not_mem hω_s m (e.symm x)).symm
          change frsEncode ω s' S' k m (e (e.symm x)) = _ at h
          rwa [Equiv.apply_symm_apply] at h
        rw [heq]; exact (normHammingDist_dilutionWord_le hs_ge _ _).trans hmr
      have hS'_pos : (0 : ℝ) < (S'.card : ℝ) := by
        rw [hS'_card]; exact_mod_cast (by nlinarith : 0 < n * (s - s' + 1))
      rw [normHammingDist_def, Fintype.card_coe, div_le_iff₀ hS'_pos] at hdist_le
      rw [card_attach_filter_eq_sub_hammingDist ω s' S' k m (r' r)]; linarith
    choose D hD using hD_all
    have hD_dec : IsListDecoder (1 - R - ε) (frsEncode ω s S k) D :=
      (isListDecoder_iff_forall_normHammingDist_le _ D).mpr fun m r hmr ↦ hD r m hmr
    rw [max_eq_right hp]
    exact ⟨D, hD_dec, hD_dec⟩
  · have hlt : 1 - R - ε < 0 := lt_of_not_ge hp
    have hinj : Function.Injective (frsEncode ω s S k) :=
      frsEncode_injective_of_isNonOverlappingFRS hNO h0_not_mem hω_s hk_le_sS
    have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (hS_card ▸ hn))
    let D : (S → (Fin s → F)) → (Fin ((Fintype.card F) ^ s') → (Fin k → F)) :=
      fun r _ ↦ if h : ∃ m : Fin k → F, frsEncode ω s S k m = r then Classical.choose h else 0
    have hD0 : IsListDecoder 0 (frsEncode ω s S k) D := by
      rw [isListDecoder_iff_forall_normHammingDist_le]
      intro m r hmr
      have heq0 : normHammingDist (frsEncode ω s S k m) r = 0 :=
        le_antisymm hmr (normHammingDist_nonneg _ _)
      have hmr_eq : frsEncode ω s S k m = r := (normHammingDist_eq_zero_iff _ _).mp heq0
      have hex : ∃ m' : Fin k → F, frsEncode ω s S k m' = r := ⟨m, hmr_eq⟩
      refine ⟨⟨0, pow_pos Fintype.card_pos s'⟩, ?_⟩
      dsimp only [D]
      split_ifs
      exact hinj ((Classical.choose_spec hex).trans hmr_eq.symm)
    rw [max_eq_left hlt.le]
    exact ⟨D, hD0, hD0.anti_left hlt.le⟩

/-- **Infinite Family of Capacity-Achieving Folded Reed–Solomon Codes**:
for every `\epsilon > 0` and `R \in [0, 1]`, there exist folding parameters `s, s' \ge 1` such that
for infinitely many prime fields `\mathbb{F}_q = \mathrm{ZMod}\,q` (for every `N : \mathbb{N}`,
there exists a prime `q \ge N`), there exist a primitive element `\omega \in \mathbb{F}_q`,
message length `k`, and non-overlapping evaluation locus `S \subseteq \mathbb{F}_q` with
`1 \le |S|` and `q \le s (|S| + 1)` (so `|S| = \Omega_s(q)`) such that the Folded Reed–Solomon code
has rate at least `R` and admits a `(\max(0, 1 - R - \epsilon), q^{s'})`-list decoder (and hence a
`(1 - R - \epsilon, q^{s'})`-list decoder). -/
theorem exists_infinite_frs_achieves_list_decoding_capacity
    {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∃ (s s' : ℕ), 1 ≤ s ∧ 1 ≤ s' ∧
      ∀ N : ℕ, ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (ω : ZMod q) (k : ℕ) (S : Finset (ZMod q)),
        N ≤ q ∧
        ω ≠ 0 ∧ (∀ i : ℕ, 0 < i → i < q - 1 → ω ^ i ≠ 1) ∧
        1 ≤ S.card ∧ q ≤ s * (S.card + 1) ∧
        IsNonOverlappingFRS ω s S ∧
        R ≤ codeRate (frsCode ω s S k) ∧
        ∃ D : (S → (Fin s → ZMod q)) → (Fin (q ^ s') → (Fin k → ZMod q)),
          IsListDecoder (max 0 (1 - R - ε)) (frsEncode ω s S k) D ∧
          IsListDecoder (1 - R - ε) (frsEncode ω s S k) D := by
  let s' := max 2 (⌈1 / ε⌉₊ + 1)
  let s := (s' + 1) * (s' - 1)
  have hs'2 : 2 ≤ s' := le_max_left 2 _
  have hs'1 : 1 ≤ s' := by omega
  have hs_ge : s' ≤ s := by
    dsimp only [s]
    exact (mul_one s').symm.le.trans (Nat.mul_le_mul (Nat.le_succ s') (by omega))
  have hs1 : 1 ≤ s := by omega
  refine ⟨s, s', hs1, hs'1, fun N ↦ ?_⟩
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max N (s + 2))
  have hNq : N ≤ q := (le_max_left N (s + 2)).trans hq_ge
  have hsq : s + 2 ≤ q := (le_max_right N (s + 2)).trans hq_ge
  have hfact : Fact (Nat.Prime q) := ⟨hq_prime⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  let ω : ZMod q := (g : ZMod q)
  have hω0 : ω ≠ 0 := g.ne_zero
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card q]
  have hω_prim : ∀ i : ℕ, 0 < i → i < q - 1 → ω ^ i ≠ 1 := by
    intro i hi_pos hi_lt h1
    have hg1 : g ^ i = 1 := Units.ext (by simpa [ω] using h1)
    have hdvd : q - 1 ∣ i := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hg1
    have hle : q - 1 ≤ i := Nat.le_of_dvd hi_pos hdvd
    omega
  have hω_card : ∀ i : ℕ, 0 < i → i < Fintype.card (ZMod q) - 1 → ω ^ i ≠ 1 := by
    simpa [ZMod.card q] using hω_prim
  let n := (q - 1) / s
  have hn : 1 ≤ n := Nat.div_pos (by omega) hs1
  have hsn : s * n ≤ Fintype.card (ZMod q) - 1 := by
    rw [ZMod.card q]
    exact Nat.mul_div_le (q - 1) s
  have hq_le : q ≤ s * (n + 1) := by
    have hlt : q - 1 < s * (n + 1) := Nat.lt_mul_div_succ (q - 1) hs1
    omega
  have hcap := frs_achieves_list_decoding_capacity hε hR0 hR1 hω0 hω_card hn hsn
  dsimp only at hcap
  obtain ⟨hS_card, -, hNO, hR_le, -, D, hD_max, hD_raw⟩ := hcap
  let S : Finset (ZMod q) := (Finset.range n).image fun a ↦ ω ^ (a * s)
  let k := max 1 ⌈R * (s : ℝ) * (n : ℝ)⌉₊
  have hcard_pow : (Fintype.card (ZMod q)) ^ s' = q ^ s' := by rw [ZMod.card q]
  let D' : (S → (Fin s → ZMod q)) → (Fin (q ^ s') → (Fin k → ZMod q)) :=
    fun r i ↦ D r (Fin.cast hcard_pow.symm i)
  have hrange : ∀ r, Set.range (D' r) = Set.range (D r) := fun r ↦ by
    ext m; constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hcard_pow.symm i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hcard_pow i, by simp [D']⟩
  have hD'_max : IsListDecoder (max 0 (1 - R - ε)) (frsEncode ω s S k) D' := by
    rw [isListDecoder_iff_forall_normHammingDist_le] at hD_max ⊢
    intro m r hmr; rw [hrange]; exact hD_max m r hmr
  have hD'_raw : IsListDecoder (1 - R - ε) (frsEncode ω s S k) D' := by
    rw [isListDecoder_iff_forall_normHammingDist_le] at hD_raw ⊢
    intro m r hmr; rw [hrange]; exact hD_raw m r hmr
  refine ⟨q, hfact, ω, k, S, hNq, hω0, hω_prim, hS_card ▸ hn, ?_, hNO, hR_le, D', hD'_max, hD'_raw⟩
  rwa [hS_card]

end FRSCapacity

/-! ### Canonical-Carrier Bridge to `InformationTheory.frsCode` -/

section CanonicalFRSBridge

/-- Pointwise canonical-carrier bridge for geometric-progression Folded Reed–Solomon encoding:
on the geometric locus `S = \{\omega^{a s} \mid 0 \le a < n\}`, the paper's encoding
`frsEncode ω s S k m` at coordinate `\omega^{a s}` agrees with the canonical
`InformationTheory.frsEncodeDegreeLT ω s n k` applied to
`⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m⟩`. -/
theorem frsEncode_geom_eq_frsEncodeDegreeLT {F : Type*} [Field F] [DecidableEq F]
    (ω : F) (s n k : ℕ) (m : Fin k → F) (a : Fin n) :
    frsEncode ω s ((Finset.range n).image fun i ↦ ω ^ (i * s)) k m
        ⟨ω ^ ((a : ℕ) * s), Finset.mem_image.mpr ⟨a.1, Finset.mem_range.mpr a.2, rfl⟩⟩ =
      InformationTheory.frsEncodeDegreeLT ω s n k ⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m⟩ a := by
  ext j
  simp only [frsEncode_apply, frsBundleEval_apply, InformationTheory.frsEncodeDegreeLT_apply]
  congr 1
  rw [pow_add, mul_comm]

/-- Canonical-carrier bridge identifying membership in the geometric-progression Folded
Reed–Solomon code `frsCode ω s S k` (for `S = \{\omega^{i s} \mid 0 \le i < n\}`) with membership
of its reindexed codeword in `InformationTheory.frsCode ω s n k`. -/
theorem mem_frsCode_geom_iff_mem_canonical_frsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s n k : ℕ}
    {c : ((Finset.range n).image fun i : ℕ ↦ ω ^ (i * s)) → (Fin s → F)} :
    c ∈ frsCode ω s ((Finset.range n).image fun i : ℕ ↦ ω ^ (i * s)) k ↔
      (fun a : Fin n ↦
        c ⟨ω ^ ((a : ℕ) * s), Finset.mem_image.mpr ⟨a.1, Finset.mem_range.mpr a.2, rfl⟩⟩) ∈
        InformationTheory.frsCode ω s n k := by
  rw [mem_frsCode, InformationTheory.mem_frsCode]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m, fun a j ↦ ?_⟩
    simpa [InformationTheory.frsEncodeDegreeLT_apply] using
      (congrFun (frsEncode_geom_eq_frsEncodeDegreeLT ω s n k m a) j).symm
  · rintro ⟨f, hf, hfc⟩
    refine ⟨fun i : Fin k ↦ f.coeff (i : ℕ), funext fun x ↦ funext fun j ↦ ?_⟩
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp x.2
    rw [Finset.mem_range] at hi
    have hx : (⟨ω ^ (i * s), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩ :
        ((Finset.range n).image fun i : ℕ ↦ ω ^ (i * s))) = x := Subtype.ext hix
    rw [← hx, frsEncode_apply, frsBundleEval_apply, rsMsgPoly_surjective_degreeLT hf]
    have h := hfc ⟨i, hi⟩ j
    rwa [pow_add, mul_comm] at h

end CanonicalFRSBridge

/-! ### Concrete intended-domain non-overlapping FRS witness over `ZMod 7` -/

section ConcreteWitnesses

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete non-overlapping FRS evaluation locus `S = \{1, 2, 4\} \subseteq \mathbb{F}_7` with
primitive element `\omega = 3` and folding parameter `s = 2`: the bundles
`T_1 = \{1, 3\}`, `T_2 = \{2, 6\}`, `T_4 = \{4, 5\}` partition `\mathbb{F}_7^\times`. -/
theorem isNonOverlappingFRS_zmod_seven :
    IsNonOverlappingFRS (3 : ZMod 7) 2 ({1, 2, 4} : Finset (ZMod 7)) := by
  simp only [isNonOverlappingFRS_iff, frsBundleSet_def]; decide

/-- The non-overlapping Folded Reed–Solomon code over `ZMod 7` with `\omega = 3`, `s = 2`,
`S = \{1, 2, 4\}`, and `k = 4` has rate `4 / (2 \times 3) = 2 / 3`. -/
theorem codeRate_frsCode_zmod_seven :
    codeRate (frsCode (3 : ZMod 7) 2 ({1, 2, 4} : Finset (ZMod 7)) 4) = 2 / 3 := by
  have h := codeRate_frsCode_of_isNonOverlappingFRS (F := ZMod 7)
    (ω := 3) (s := 2) (S := {1, 2, 4}) (k := 4)
    isNonOverlappingFRS_zmod_seven (by decide) (by decide) (by decide)
  have hcard : ({1, 2, 4} : Finset (ZMod 7)).card = 3 := by decide
  rw [hcard] at h; linarith

end ConcreteWitnesses

end Papers.arxiv_2512_06478
