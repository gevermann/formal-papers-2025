module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03688.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Irredundant Orthogonal Arrays from Linear Codes and Their Euclidean Duals

This module formalizes Section 3.1 (`\label{sd-thm}`) and Section 3.2 (`\label{059}`) of
Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`),
on `TauCeti.LinearCode` and `Submodule.euclideanDual`.

## Main declarations

* `Papers.«arxiv-2506.03688».isOA_linearCode_of_euclideanDual_ne_bot`,
  `Papers.«arxiv-2506.03688».isOA_euclideanDual_of_ne_bot`: every linear code `C ≤ ι → F` with
  `C.euclideanDual ≠ ⊥` forms a linear orthogonal array of strength `d⊥ - 1` and index
  `q ^ (dim C - (d⊥ - 1))`, and dually for `C.euclideanDual`.
* `Papers.«arxiv-2506.03688».isMaximalStrengthOA_linearCode_of_euclideanDual_ne_bot`,
  `Papers.«arxiv-2506.03688».isMaximalStrengthOA_euclideanDual_of_ne_bot`: the orthogonal array
  strength `d⊥ - 1` of `C` (and dually `d - 1` of `C.euclideanDual`) is maximal.
* `Papers.«arxiv-2506.03688».hammingMinDist_add_hammingMinDist_euclideanDual_le`: the dual
  minimum distance inequality `d + d⊥ ≤ n + 2` and `2 * min (d⊥ - 1) (d - 1) ≤ n`.
* `Papers.«arxiv-2506.03688».isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le`,
  `Papers.«arxiv-2506.03688».isIrredundantOA_euclideanDual_iff_hammingMinDist_le`,
  `Papers.«arxiv-2506.03688».xor_isIrredundantOA_linearCode_euclideanDual`,
  `Papers.«arxiv-2506.03688».and_isIrredundantOA_linearCode_euclideanDual_iff`: characterization of
  when a linear code and/or its Euclidean dual yields an irredundant orthogonal array (Theorem 3).
* `Papers.«arxiv-2506.03688».isIrredundantOA_of_isSelfDual`: every Euclidean self-dual linear
  code over a finite field forms an `IrOA(q ^ (n / 2), n, q, d - 1)` (Theorem 4).

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * `\label{sd-thm}`:
    `Papers.«arxiv-2506.03688».isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le`,
    `Papers.«arxiv-2506.03688».isIrredundantOA_euclideanDual_iff_hammingMinDist_le`,
    `Papers.«arxiv-2506.03688».xor_isIrredundantOA_linearCode_euclideanDual`,
    `Papers.«arxiv-2506.03688».and_isIrredundantOA_linearCode_euclideanDual_iff`.
  * `\label{059}`: `Papers.«arxiv-2506.03688».isIrredundantOA_of_isSelfDual`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Matrix Module Set Submodule TauCeti

private lemma nonempty_linearCode_iff_ne_bot {F ι : Type*} [Ring F] (C : LinearCode F ι) :
    (C : Set (ι → F)).Nontrivial ↔ C ≠ ⊥ := by
  rw [Set.nontrivial_iff_exists_ne (x := (0 : ι → F)) C.zero_mem, Submodule.ne_bot_iff]
  exact ⟨fun ⟨x, hxC, hx0⟩ ↦ ⟨x, hxC, hx0⟩, fun ⟨x, hxC, hx0⟩ ↦ ⟨x, hxC, hx0⟩⟩

section DualityHelpers

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Coordinate projection `c ↦ (j ↦ c (f j))` from a linear code `C` onto `Fin t → F` is
surjective whenever `C.euclideanDual ≠ ⊥` and
`t ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist - 1`. -/
private theorem surjective_restrict_linearCode_of_le_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (hdual : C.euclideanDual ≠ ⊥) {t : ℕ}
    (ht : t ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist - 1) (f : Fin t ↪ ι) :
    Function.Surjective (fun c : C ↦ fun j : Fin t ↦ c.1 (f j)) := by
  classical
  let proj : C →ₗ[F] (Fin t → F) :=
    { toFun := fun c j ↦ c.1 (f j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change Function.Surjective proj
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  have hfin_lt : Module.finrank F (LinearMap.range proj) < t := by
    have hlt := Submodule.finrank_lt hne_top
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hlt
  have hdual_fin : 0 < Module.finrank F (Submodule.euclideanDual (LinearMap.range proj)) := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (LinearMap.range proj)
    rw [Fintype.card_fin] at hsum
    omega
  have hdual_ne : Submodule.euclideanDual (LinearMap.range proj) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdual_fin
    omega
  have ⟨y, hy_mem, hy0⟩ :
      ∃ y ∈ Submodule.euclideanDual (LinearMap.range proj), y ≠ 0 := by
    by_contra h
    push Not at h
    exact hdual_ne (eq_bot_iff.mpr h)
  let yExt : ι → F := fun i ↦ if h : ∃ j : Fin t, f j = i then y h.choose else 0
  have hyExt_apply : ∀ j : Fin t, yExt (f j) = y j := by
    intro j
    dsimp only [yExt]
    split_ifs with h
    · exact congrArg y (f.injective h.choose_spec)
    · exact False.elim (h ⟨j, rfl⟩)
  have hyExt_mem_dual : yExt ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have hdot : c ⬝ᵥ yExt = (proj ⟨c, hc⟩) ⬝ᵥ y := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun i _ hi ↦ by
        have hnot : ¬ ∃ j : Fin t, f j = i := by
          rintro ⟨j, rfl⟩
          exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp [yExt, hnot])]
      rw [Finset.sum_image (fun a _ b _ hab ↦ f.injective hab)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hyExt_apply]
      rfl
    rw [hdot]
    exact Submodule.mem_euclideanDual.mp hy_mem (proj ⟨c, hc⟩) ⟨⟨c, hc⟩, rfl⟩
  have hyExt_ne : yExt ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0
    intro h0
    have := congrFun h0 (f j₀)
    rw [hyExt_apply, Pi.zero_apply] at this
    exact hj₀ this
  have hsupp : Function.support yExt ⊆ Set.range f := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hnot
    dsimp only [yExt] at hi
    split_ifs at hi with h
    · exact hnot h
    · exact hi rfl
  have hwt : hammingNorm yExt ≤ t := by
    rw [hammingNorm_eq_ncard_support]
    calc
      (Function.support yExt).ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsupp
      _ = t := by
        rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd_pos : 0 < (C.euclideanDual : Set (ι → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual)
  have hle_d : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ hammingNorm yExt :=
    Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hyExt_mem_dual hyExt_ne
  omega

/-- **Dual minimum distance bound**: for any proper nonzero linear code `C` (`C ≠ ⊥` and
`C.euclideanDual ≠ ⊥`), `d + d⊥ ≤ n + 2` and `2 * min (d⊥ - 1) (d - 1) ≤ n`. -/
theorem hammingMinDist_add_hammingMinDist_euclideanDual_le
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hdual : C.euclideanDual ≠ ⊥) :
    (C : Set (ι → F)).hammingMinDist + (C.euclideanDual : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι + 2 ∧
      2 * min ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1)
        ((C : Set (ι → F)).hammingMinDist - 1) ≤ Fintype.card ι := by
  have h1 := finrank_add_hammingMinDist_le_card_add_one hC
  have h2 := finrank_add_hammingMinDist_le_card_add_one hdual
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hd_pos : 0 < (C : Set (ι → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C).mpr hC)
  have hdDual_pos : 0 < (C.euclideanDual : Set (ι → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual)
  omega

end DualityHelpers

section LinearCodeOA

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- Every linear code `C ≤ ι → F` over a finite field with `C.euclideanDual ≠ ⊥` forms a linear
orthogonal array `OA(q ^ k, n, q, d⊥ - 1)` of strength `d⊥ - 1` and index `q ^ (k - (d⊥ - 1))`. -/
theorem isOA_linearCode_of_euclideanDual_ne_bot
    {C : LinearCode F ι} (hdual : C.euclideanDual ≠ ⊥) :
    let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
    IsOA (C : Set (ι → F)) (dDual - 1) (Fintype.card F ^ (Module.finrank F C - (dDual - 1))) := by
  intro dDual
  have hdDual_pos : 0 < dDual :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual)
  have hdDual_le : dDual ≤ Fintype.card ι := Set.hammingMinDist_le_card
  refine ⟨by omega, fun f u ↦ ?_⟩
  let proj : C →ₗ[F] (Fin (dDual - 1) → F) :=
    { toFun := fun c j ↦ c.1 (f j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective proj :=
    surjective_restrict_linearCode_of_le_hammingMinDist_euclideanDual hdual le_rfl f
  obtain ⟨c₀, hc₀⟩ := hsurj u
  have hbij : {c ∈ (C : Set (ι → F)) | ∀ j, c (f j) = u j} ≃ LinearMap.ker proj :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.1⟩ - c₀, by
        rw [LinearMap.mem_ker, map_sub, hc₀, sub_eq_zero]
        ext j
        exact c.2.2 j⟩
      invFun := fun k ↦ ⟨(c₀ + k.1 : C).1, (c₀ + k.1 : C).2, fun j ↦ by
        have hk0 : proj k.1 j = 0 := congrFun (LinearMap.mem_ker.mp k.2) j
        have hc₀j : proj c₀ j = u j := congrFun hc₀ j
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          Pi.add_apply] at hk0 hc₀j ⊢
        rw [hc₀j, hk0, add_zero]⟩
      left_inv := fun c ↦ by
        ext i
        simp
      right_inv := fun k ↦ by
        ext i
        simp }
  have hrk := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker proj) = Module.finrank F C - (dDual - 1) := by
    omega
  rw [Nat.card_congr hbij, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    hker_dim]

/-- Every nonzero linear code `C ≤ ι → F` over a finite field has Euclidean dual `C.euclideanDual`
forming a linear orthogonal array `OA(q ^ (n - k), n, q, d - 1)`. -/
theorem isOA_euclideanDual_of_ne_bot
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    let d := (C : Set (ι → F)).hammingMinDist
    IsOA (C.euclideanDual : Set (ι → F)) (d - 1)
      (Fintype.card F ^ (Fintype.card ι - Module.finrank F C - (d - 1))) := by
  have hdd : (C.euclideanDual).euclideanDual ≠ ⊥ := by
    rwa [Submodule.euclideanDual_euclideanDual]
  have h := isOA_linearCode_of_euclideanDual_ne_bot (C := C.euclideanDual) hdd
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    omega
  simpa only [Submodule.euclideanDual_euclideanDual, hdual_dim] using h

/-- The orthogonal array strength `d⊥ - 1` of a linear code `C ≤ ι → F` with
`C.euclideanDual ≠ ⊥` is maximal: `C` is not an orthogonal array of any strength `t' ≥ d⊥`. -/
theorem isMaximalStrengthOA_linearCode_of_euclideanDual_ne_bot
    {C : LinearCode F ι} (hdual : C.euclideanDual ≠ ⊥) :
    let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
    IsMaximalStrengthOA (C : Set (ι → F)) (dDual - 1)
      (Fintype.card F ^ (Module.finrank F C - (dDual - 1))) := by
  classical
  intro dDual
  refine ⟨isOA_linearCode_of_euclideanDual_ne_bot hdual, fun t' lam' hOA' ↦ ?_⟩
  by_contra hlt
  have hdDual_pos : 0 < dDual :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual)
  have hdDual_le : dDual ≤ t' := by omega
  have hOAd := hOA'.of_le hdDual_le
  have hcard_pos : 0 < Nat.card (C : Set (ι → F)) := by
    have : Nonempty (C : Set (ι → F)) := ⟨⟨0, C.zero_mem⟩⟩
    exact Nat.card_pos
  have hlam_pos : 0 < lam' * Fintype.card F ^ (t' - dDual) := by
    have hcard := hOAd.natCard_eq
    by_contra h0
    have hzero : lam' * Fintype.card F ^ (t' - dDual) = 0 := by omega
    rw [hzero, zero_mul] at hcard
    omega
  have hdual_add_ne : C.euclideanDual.toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hdual
    exact Submodule.ext fun x ↦ by simpa using AddSubgroup.ext_iff.mp hbot x
  obtain ⟨y, hy_mem, _, hy_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hdual_add_ne
  let S : Finset ι := Finset.univ.filter fun i ↦ y i ≠ 0
  have hS_fcard : Fintype.card S = dDual := by
    rw [Fintype.card_coe]
    exact hy_norm
  let e : Fin dDual ≃ S := (Fintype.equivFinOfCardEq hS_fcard).symm
  let f : Fin dDual ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hS_eq : Finset.univ.image f = S := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hi
      exact ⟨e.symm ⟨i, hi⟩, by simp⟩
  let j₀ : Fin dDual := ⟨0, hdDual_pos⟩
  let u : Fin dDual → F := fun j ↦ if j = j₀ then 1 else 0
  have hempty : {c ∈ (C : Set (ι → F)) | ∀ j, c (f j) = u j} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨hcC, hcu⟩
    have hdot0 : c ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp hy_mem c hcC
    have hdot : c ⬝ᵥ y = y (f j₀) := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
        have hyi : y i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hyi])]
      rw [← hS_eq, Finset.sum_image (fun a _ b _ hab ↦ f.injective hab)]
      rw [Finset.sum_eq_single j₀]
      · simp [hcu, u]
      · intro j _ hj
        simp [hcu, u, hj]
      · intro h
        exact False.elim (h (Finset.mem_univ j₀))
    have hyj₀ : y (f j₀) ≠ 0 := (Finset.mem_filter.mp (e j₀).2).2
    exact hyj₀ (hdot.symm.trans hdot0)
  have hzero_fiber : Nat.card {c ∈ (C : Set (ι → F)) | ∀ j, c (f j) = u j} = 0 := by
    rw [hempty]
    simp
  have hEq := hOAd.2 f u
  omega

/-- The orthogonal array strength `d - 1` of the Euclidean dual `C.euclideanDual` of a nonzero
linear code `C ≤ ι → F` is maximal: `C.euclideanDual` is not an orthogonal array of any strength
`t' ≥ d`. -/
theorem isMaximalStrengthOA_euclideanDual_of_ne_bot
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    let d := (C : Set (ι → F)).hammingMinDist
    IsMaximalStrengthOA (C.euclideanDual : Set (ι → F)) (d - 1)
      (Fintype.card F ^ (Fintype.card ι - Module.finrank F C - (d - 1))) := by
  have hdd : (C.euclideanDual).euclideanDual ≠ ⊥ := by
    rwa [Submodule.euclideanDual_euclideanDual]
  have h := isMaximalStrengthOA_linearCode_of_euclideanDual_ne_bot (C := C.euclideanDual) hdd
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    omega
  simpa only [Submodule.euclideanDual_euclideanDual, hdual_dim] using h

/-- **Theorem 3(1) (`\label{sd-thm}`, primal)**: for a proper nonzero linear code `C`, `C`
forms an irredundant orthogonal array of strength `t = d⊥ - 1` if and only if `d⊥ ≤ d`. -/
theorem isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hdual : C.euclideanDual ≠ ⊥) :
    let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
    IsIrredundantOA (C : Set (ι → F)) (dDual - 1)
        (Fintype.card F ^ (Module.finrank F C - (dDual - 1))) ↔
      dDual ≤ (C : Set (ι → F)).hammingMinDist := by
  intro dDual
  have hoa := isOA_linearCode_of_euclideanDual_ne_bot hdual
  have hnt : (C : Set (ι → F)).Nontrivial := (nonempty_linearCode_iff_ne_bot C).mpr hC
  have hdDual_pos : 0 < dDual :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual)
  rw [hoa.isIrredundantOA_iff_succ_le_hammingMinDist hnt]
  omega

/-- **Theorem 3(1) (`\label{sd-thm}`, dual)**: for a proper nonzero linear code `C`,
`C.euclideanDual` forms an irredundant orthogonal array of strength `t⊥ = d - 1` if and only if
`d ≤ d⊥`. -/
theorem isIrredundantOA_euclideanDual_iff_hammingMinDist_le
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hdual : C.euclideanDual ≠ ⊥) :
    let d := (C : Set (ι → F)).hammingMinDist
    IsIrredundantOA (C.euclideanDual : Set (ι → F)) (d - 1)
        (Fintype.card F ^ (Fintype.card ι - Module.finrank F C - (d - 1))) ↔
      d ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  intro d
  have hoa := isOA_euclideanDual_of_ne_bot hC
  have hnt : (C.euclideanDual : Set (ι → F)).Nontrivial :=
    (nonempty_linearCode_iff_ne_bot C.euclideanDual).mpr hdual
  have hd_pos : 0 < d :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C).mpr hC)
  rw [hoa.isIrredundantOA_iff_succ_le_hammingMinDist hnt]
  omega

/-- **Theorem 3(1) (`\label{sd-thm}`, exclusivity when `d ≠ d⊥`)**: if `d ≠ d⊥`, then strictly
one of `C` and `C.euclideanDual` is an irredundant orthogonal array (the one with larger minimum
distance). -/
theorem xor_isIrredundantOA_linearCode_euclideanDual
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hdual : C.euclideanDual ≠ ⊥)
    (hne : (C : Set (ι → F)).hammingMinDist ≠
      (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    let d := (C : Set (ι → F)).hammingMinDist
    let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
    Xor (IsIrredundantOA (C : Set (ι → F)) (dDual - 1)
        (Fintype.card F ^ (Module.finrank F C - (dDual - 1))))
      (IsIrredundantOA (C.euclideanDual : Set (ι → F)) (d - 1)
        (Fintype.card F ^ (Fintype.card ι - Module.finrank F C - (d - 1)))) := by
  intro d dDual
  have h1 := isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le hC hdual
  have h2 := isIrredundantOA_euclideanDual_iff_hammingMinDist_le hC hdual
  dsimp only at h1 h2
  rw [h1, h2]
  by_cases hle : dDual ≤ d
  · exact Or.inl ⟨hle, by omega⟩
  · exact Or.inr ⟨by omega, hle⟩

/-- **Theorem 3(2) (`\label{sd-thm}`, simultaneity)**: both `C` and `C.euclideanDual` form
irredundant orthogonal arrays if and only if `d⊥ = d`. -/
theorem and_isIrredundantOA_linearCode_euclideanDual_iff
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hdual : C.euclideanDual ≠ ⊥) :
    let d := (C : Set (ι → F)).hammingMinDist
    let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
    (IsIrredundantOA (C : Set (ι → F)) (dDual - 1)
        (Fintype.card F ^ (Module.finrank F C - (dDual - 1))) ∧
      IsIrredundantOA (C.euclideanDual : Set (ι → F)) (d - 1)
        (Fintype.card F ^ (Fintype.card ι - Module.finrank F C - (d - 1)))) ↔
      dDual = d := by
  intro d dDual
  have h1 := isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le hC hdual
  have h2 := isIrredundantOA_euclideanDual_iff_hammingMinDist_le hC hdual
  dsimp only at h1 h2
  rw [h1, h2]
  omega

/-- **Theorem 4 (`\label{059}`)**: Every Euclidean self-dual linear code `C` of length `n` over
`F` (`q = Fintype.card F`) forms an `IrOA(q ^ (n / 2), n, q, d - 1)` with cardinality
`q ^ (n / 2)` and minimum distance `d = t + 1`. -/
theorem isIrredundantOA_of_isSelfDual [Nonempty ι]
    {C : LinearCode F ι} (hC : C.IsSelfDual) :
    let d := (C : Set (ι → F)).hammingMinDist
    Nat.card (C : Set (ι → F)) = Fintype.card F ^ (Fintype.card ι / 2) ∧
      IsIrredundantOA (C : Set (ι → F)) (d - 1)
        (Fintype.card F ^ (Fintype.card ι / 2 - (d - 1))) ∧
      d = (d - 1) + 1 := by
  intro d
  have h2k : 2 * Module.finrank F C = Fintype.card ι := hC.two_mul_finrank_eq_card
  have hk_eq : Module.finrank F C = Fintype.card ι / 2 := by omega
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h2k
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hdual_ne : C.euclideanDual ≠ ⊥ := by rwa [hC.euclideanDual_eq]
  have hd_eq : (C.euclideanDual : Set (ι → F)).hammingMinDist = d := by
    rw [hC.euclideanDual_eq]
  have hd_pos : 0 < d :=
    Set.hammingMinDist_pos_iff.mpr ((nonempty_linearCode_iff_ne_bot C).mpr hne)
  have hirr0 :=
    (isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le hne hdual_ne).mpr
      (by rw [hd_eq])
  rw [hd_eq, hk_eq] at hirr0
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ (Fintype.card ι / 2) := by
    change Nat.card C = Fintype.card F ^ (Fintype.card ι / 2)
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hk_eq]
  exact ⟨hcard, hirr0, by omega⟩

end LinearCodeOA

end Papers.arxiv_2506_03688
