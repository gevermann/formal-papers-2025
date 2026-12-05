module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SetFamily.WreathConjecture
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Core Definitions for the Wreath Matrix

This module defines the basic combinatorial and matrix objects from Sections 1 and 2 of
Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), on top of the canonical
`Finset.wreath` / `Finset.IsWreath` / `Finset.WreathConjectureAt` carriers in
`PaperLib.Combinatorics.SetFamily.WreathConjecture` and `Johnson.Slice` in
`PaperLib.Combinatorics.SetFamily.JohnsonSpace`.

## Main declarations

* `Wreath`: the finite type of `(n, k)`-wreaths on `ZMod n` (`[NeZero n]`), equipped with
  `Fintype`, `DecidableEq`, `Nonempty`, and the transitive `Equiv.Perm (ZMod n)` action.
* `wreathObj`: canonical surjection `Equiv.Perm (ZMod n) → Wreath n k`.
* `wreathGraph`: the wreath intersection graph `G_{\mathcal{W}_{n,k}}`.
* `wreathMatrix`, `pseudoWreathMatrix`: the wreath matrix `M(n, k)` and pseudoadjacency matrix
  `\widetilde{M} = M - (n / \gcd(n, k)) I`.
* `wVec`, `rankOneW`: the indicator vectors `w_T` of wreaths containing `T` and rank-one matrices
  `M_T = w_T w_T^T`.
* `wreathMatrix_eq_sum_rankOneW`, `wreathMatrix_posSemidef`, `wreathMatrix_mulVec_eq_zero_iff`:
  rank-one decomposition, positive semidefiniteness, and kernel
  characterization.
* `wreathConjectureAt_iff_exists_isIndepSet`, `indepNum_wreathGraph_le`,
  `card_le_of_isIndepSet_wreathGraph`: independent-set reformulation of the wreath conjecture.
* `wreathComplEquiv`, `wreathMatrix_complEquiv`, `wreathMatrix_half_eq_two_smul_one`:
  complementation duality `M(n, k) ≃ M(n, n - k)` and `M(2k, k) = 2 I`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 1
(lines 115–142, 170) and Section 2 (lines 181–249).

## Formalization Notes

None in this module. (Boundary discrepancies in `\label{prop:tfae}`, and
`\label{thm:matrixresults}` / `\label{pr:multiplicities}` are formalized in downstream modules
and documented in `README.md#formalization-notes`.)
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

/-! ### 1. The Finite Type of `(n, k)`-Wreaths and the Symmetric Group Action -/

/-- The finite type of all `(n, k)`-wreaths on `ZMod n` (`[NeZero n]`). -/
@[ext]
structure Wreath (n k : ℕ) [NeZero n] where
  /-- Underlying `Finset` of `k`-element subsets of `ZMod n`. -/
  val : Finset (Finset (ZMod n))
  /-- Proof that `val` is an `(n, k)`-wreath. -/
  isWreath : Finset.IsWreath n k val

/-- Extensionality equivalence for `Wreath n k`. -/
theorem wreath_ext_iff {n k : ℕ} [NeZero n] {ℱ₁ ℱ₂ : Wreath n k} :
    ℱ₁ = ℱ₂ ↔ ℱ₁.val = ℱ₂.val :=
  ⟨congrArg Wreath.val, fun h ↦ Wreath.ext h⟩

/-- Definitional projection of `Wreath.mk`. -/
@[simp]
theorem wreath_mk_val {n k : ℕ} [NeZero n] (val : Finset (Finset (ZMod n)))
    (h : Finset.IsWreath n k val) :
    (⟨val, h⟩ : Wreath n k).val = val := rfl

instance instDecidableEqWreath (n k : ℕ) [NeZero n] : DecidableEq (Wreath n k) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) wreath_ext_iff.symm

noncomputable instance instFintypeWreath (n k : ℕ) [NeZero n] : Fintype (Wreath n k) :=
  Fintype.ofEquiv
    {ℱ : Finset (Finset (ZMod n)) //
      ℱ ∈ (Finset.univ : Finset (Equiv.Perm (ZMod n))).image (Finset.wreath n k)}
    { toFun := fun ℱ ↦ ⟨ℱ.1, by
        obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp ℱ.2
        exact ⟨π, hπ.symm⟩⟩
      invFun := fun ℱ ↦ ⟨ℱ.val, by
        obtain ⟨π, hπ⟩ := ℱ.isWreath
        exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, hπ.symm⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Wreath.ext rfl }

/-- Canonical `(n, k, π)`-wreath associated to a permutation `π : Equiv.Perm (ZMod n)`. -/
def wreathObj (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) : Wreath n k :=
  ⟨Finset.wreath n k π, Finset.isWreath_wreath n k π⟩

/-- Definitional unfolding of `wreathObj`. -/
theorem wreathObj_def (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    wreathObj n k π = ⟨Finset.wreath n k π, Finset.isWreath_wreath n k π⟩ := (rfl)

@[simp]
theorem wreathObj_val (n k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    (wreathObj n k π).val = Finset.wreath n k π := (rfl)

instance instNonemptyWreath (n k : ℕ) [NeZero n] : Nonempty (Wreath n k) :=
  ⟨wreathObj n k 1⟩

/-- Every `(n, k)`-wreath arises as `wreathObj n k π` for some permutation `π`. -/
theorem wreathObj_surjective (n k : ℕ) [NeZero n] :
    Function.Surjective (wreathObj n k) := by
  intro ℱ
  obtain ⟨π, hπ⟩ := ℱ.isWreath
  exact ⟨π, Wreath.ext hπ.symm⟩

private lemma image_map_wreath (n k : ℕ) [NeZero n] (τ π : Equiv.Perm (ZMod n)) :
    (Finset.wreath n k π).image (Finset.map τ.toEmbedding) = Finset.wreath n k (τ * π) := by
  rw [Finset.wreath_def, Finset.wreath_def, Finset.image_image]
  refine Finset.image_congr fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

private lemma isWreath_image_map {n k : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n))
    {ℱ : Finset (Finset (ZMod n))} (hℱ : Finset.IsWreath n k ℱ) :
    Finset.IsWreath n k (ℱ.image (Finset.map τ.toEmbedding)) := by
  obtain ⟨π, rfl⟩ := hℱ
  exact ⟨τ * π, image_map_wreath n k τ π⟩

/-- Left action of `Equiv.Perm (ZMod n)` on `Wreath n k` by mapping each block under `τ`. -/
def smulWreath {n k : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n)) (ℱ : Wreath n k) : Wreath n k :=
  ⟨ℱ.val.image (Finset.map τ.toEmbedding), isWreath_image_map τ ℱ.isWreath⟩

instance instMulActionPermWreath (n k : ℕ) [NeZero n] :
    MulAction (Equiv.Perm (ZMod n)) (Wreath n k) where
  smul := smulWreath
  one_smul ℱ := by
    apply Wreath.ext
    change ℱ.val.image (Finset.map (1 : Equiv.Perm (ZMod n)).toEmbedding) = ℱ.val
    have h1 : ∀ T : Finset (ZMod n),
        T.map (1 : Equiv.Perm (ZMod n)).toEmbedding = T := fun T ↦ by
      ext x
      have hx : (1 : Equiv.Perm (ZMod n)).symm x = x := by rw [Equiv.symm_apply_eq]; rfl
      simp only [Finset.mem_map_equiv, hx]
    ext S
    simp only [Finset.mem_image, h1, exists_eq_right]
  mul_smul τ σ ℱ := by
    obtain ⟨π, hπ⟩ := ℱ.isWreath
    apply Wreath.ext
    change ℱ.val.image (Finset.map (τ * σ).toEmbedding) =
      (ℱ.val.image (Finset.map σ.toEmbedding)).image (Finset.map τ.toEmbedding)
    rw [hπ, image_map_wreath, image_map_wreath, image_map_wreath, mul_assoc]

@[simp]
theorem smul_wreath_val {n k : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n)) (ℱ : Wreath n k) :
    (τ • ℱ).val = ℱ.val.image (Finset.map τ.toEmbedding) := (rfl)

@[simp]
theorem smul_wreathObj {n k : ℕ} [NeZero n] (τ π : Equiv.Perm (ZMod n)) :
    τ • wreathObj n k π = wreathObj n k (τ * π) :=
  Wreath.ext (image_map_wreath n k τ π)

/-- Membership of `S.map τ.toEmbedding` in `(τ • ℱ).val`. -/
theorem map_mem_smul_wreath_iff {n k : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n))
    (ℱ : Wreath n k) (S : Finset (ZMod n)) :
    S.map τ.toEmbedding ∈ (τ • ℱ).val ↔ S ∈ ℱ.val := by
  rw [smul_wreath_val, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hEq⟩
    have := (Finset.map_injective τ.toEmbedding) hEq
    rwa [← this]
  · intro hS
    exact ⟨S, hS, rfl⟩

/-- Membership of `S` in `(τ • ℱ).val` in terms of `τ⁻¹`. -/
theorem mem_smul_wreath_iff {n k : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n))
    (ℱ : Wreath n k) (S : Finset (ZMod n)) :
    S ∈ (τ • ℱ).val ↔ S.map τ⁻¹.toEmbedding ∈ ℱ.val := by
  have hS : (S.map τ⁻¹.toEmbedding).map τ.toEmbedding = S := by
    ext x
    have hx : τ⁻¹.symm (τ.symm x) = x := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Finset.mem_map_equiv, hx]
  conv_lhs => rw [← hS]
  exact map_mem_smul_wreath_iff τ ℱ (S.map τ⁻¹.toEmbedding)

/-- `Equiv.Perm (ZMod n)` acts transitively on `Wreath n k`. -/
theorem wreath_mulAction_isPretransitive (n k : ℕ) [NeZero n] :
    MulAction.IsPretransitive (Equiv.Perm (ZMod n)) (Wreath n k) where
  exists_smul_eq ℱ₁ ℱ₂ := by
    obtain ⟨π₁, rfl⟩ := wreathObj_surjective n k ℱ₁
    obtain ⟨π₂, rfl⟩ := wreathObj_surjective n k ℱ₂
    exact ⟨π₂ * π₁⁻¹, by rw [smul_wreathObj, inv_mul_cancel_right]⟩

/-- Every `(n, k)`-wreath has cardinality `n / Nat.gcd n k` when `1 ≤ k ≤ n`. -/
theorem card_wreath_val {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (ℱ : Wreath n k) :
    #ℱ.val = n / Nat.gcd n k :=
  ℱ.isWreath.card_eq hk1 hkn

/-- Every block in an `(n, k)`-wreath has cardinality `k` when `k ≤ n`. -/
theorem card_mem_wreath_val {n k : ℕ} [NeZero n] (hk : k ≤ n) {ℱ : Wreath n k}
    {S : Finset (ZMod n)} (hS : S ∈ ℱ.val) : #S = k := by
  obtain ⟨π, hπ⟩ := ℱ.isWreath
  rw [hπ] at hS
  exact Finset.card_mem_wreath hk hS

/-- Cardinality of `Wreath n k` equals `#(univ.image (Finset.wreath n k))`. -/
theorem card_wreath_eq_card_image (n k : ℕ) [NeZero n] :
    Fintype.card (Wreath n k) =
      #((Finset.univ : Finset (Equiv.Perm (ZMod n))).image (Finset.wreath n k)) := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun ℱ _ ↦ ℱ.val) (fun ℱ _ ↦ ?_) (fun _ _ _ _ h ↦ Wreath.ext h)
    (fun ℱ hℱ ↦ ?_)
  · obtain ⟨π, hπ⟩ := ℱ.isWreath
    exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, hπ.symm⟩
  · obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp hℱ
    exact ⟨⟨ℱ, ⟨π, hπ.symm⟩⟩, Finset.mem_univ _, rfl⟩

/-- Permuting a `Johnson.Slice α l` by `π : Equiv.Perm α`. -/
def permSlice {α : Type*} {l : ℕ} (π : Equiv.Perm α)
    (A : Johnson.Slice α l) : Johnson.Slice α l :=
  ⟨A.1.map π.toEmbedding, by rw [Finset.card_map, A.2]⟩

/-- Definitional unfolding of `permSlice`. -/
theorem permSlice_def {α : Type*} {l : ℕ} (π : Equiv.Perm α)
    (A : Johnson.Slice α l) :
    permSlice π A = ⟨A.1.map π.toEmbedding, by rw [Finset.card_map, A.2]⟩ := (rfl)

@[simp]
theorem permSlice_val {α : Type*} {l : ℕ} (π : Equiv.Perm α)
    (A : Johnson.Slice α l) :
    (permSlice π A).1 = A.1.map π.toEmbedding := (rfl)

@[simp]
theorem permSlice_one {α : Type*} {l : ℕ} (A : Johnson.Slice α l) :
    permSlice (1 : Equiv.Perm α) A = A := by
  apply Subtype.ext
  ext x
  have hx : (1 : Equiv.Perm α).symm x = x := by rw [Equiv.symm_apply_eq]; rfl
  simp only [permSlice_val, Finset.mem_map_equiv, hx]

@[simp]
theorem permSlice_mul {α : Type*} {l : ℕ} (τ π : Equiv.Perm α)
    (A : Johnson.Slice α l) :
    permSlice (τ * π) A = permSlice τ (permSlice π A) := by
  apply Subtype.ext
  ext x
  have hx : (τ * π).symm x = π.symm (τ.symm x) := by
    rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  simp only [permSlice_val, Finset.mem_map_equiv, hx]

/-- The permutation action `permSlice π` preserves membership in a wreath `τ • ℱ`. -/
theorem permSlice_mem_smul_wreath_iff {n k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n))
    (ℱ : Wreath n k) (T : Johnson.Slice (ZMod n) k) :
    (permSlice π T).1 ∈ (π • ℱ).val ↔ T.1 ∈ ℱ.val := by
  rw [permSlice_val, map_mem_smul_wreath_iff]

/-- `Equiv.Perm α` acts transitively on `Johnson.Slice α l`. -/
theorem permSlice_transitive {α : Type*} [Finite α] {l : ℕ}
    (A B : Johnson.Slice α l) :
    ∃ π : Equiv.Perm α, permSlice π A = B := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : #(Finset.univ \ A.1) = #(Finset.univ \ B.1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), A.2, B.2]
  have e₁ : ↥A.1 ≃ ↥B.1 :=
    (Finset.equivFinOfCardEq A.2).trans (Finset.equivFinOfCardEq B.2).symm
  have e₂ : ↥(Finset.univ \ A.1) ≃ ↥(Finset.univ \ B.1) :=
    (Finset.equivFinOfCardEq rfl).trans (Finset.equivFinOfCardEq hcard.symm).symm
  let e : α ≃ α :=
    { toFun := fun x ↦ if hx : x ∈ A.1 then (e₁ ⟨x, hx⟩).1 else
        (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ B.1 then (e₁.symm ⟨y, hy⟩).1 else
        (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A.1
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ B.1 := (e₁ ⟨x, hx⟩).2
          simp only [hx, hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hy : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ B.1 :=
            (Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
          simp only [hx, hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B.1
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A.1 := (e₁.symm ⟨y, hy⟩).2
          simp only [hy, hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hx : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ A.1 :=
            (Finset.mem_sdiff.mp
              (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
          simp only [hy, hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨e, Subtype.ext ?_⟩
  ext y
  simp only [permSlice_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A.1 := (e₁.symm ⟨y, hy⟩).2
    simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-! ### 2. The Wreath Graph, Wreath Matrix, and Positive Semidefiniteness -/

/-- The wreath intersection graph `G_{\mathcal{W}_{n,k}}`: vertices are `(n, k)`-wreaths, and
two distinct wreaths are adjacent iff they are not disjoint. -/
def wreathGraph (n k : ℕ) [NeZero n] : SimpleGraph (Wreath n k) where
  Adj ℱ₁ ℱ₂ := ℱ₁ ≠ ℱ₂ ∧ ¬ Disjoint ℱ₁.val ℱ₂.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `wreathGraph`. -/
theorem wreathGraph_def (n k : ℕ) [NeZero n] :
    wreathGraph n k =
      { Adj := fun ℱ₁ ℱ₂ ↦ ℱ₁ ≠ ℱ₂ ∧ ¬ Disjoint ℱ₁.val ℱ₂.val
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp]
theorem wreathGraph_adj {n k : ℕ} [NeZero n] {ℱ₁ ℱ₂ : Wreath n k} :
    (wreathGraph n k).Adj ℱ₁ ℱ₂ ↔ ℱ₁ ≠ ℱ₂ ∧ ¬ Disjoint ℱ₁.val ℱ₂.val := Iff.rfl

instance instDecidableRelWreathGraphAdj (n k : ℕ) [NeZero n] :
    DecidableRel (wreathGraph n k).Adj :=
  fun ℱ₁ ℱ₂ ↦ decidable_of_iff (ℱ₁ ≠ ℱ₂ ∧ ¬ Disjoint ℱ₁.val ℱ₂.val) wreathGraph_adj.symm

/-- Adjacency in `wreathGraph n k` in terms of nonempty intersection. -/
theorem wreathGraph_adj_iff_inter_nonempty {n k : ℕ} [NeZero n] {ℱ₁ ℱ₂ : Wreath n k} :
    (wreathGraph n k).Adj ℱ₁ ℱ₂ ↔ ℱ₁ ≠ ℱ₂ ∧ (ℱ₁.val ∩ ℱ₂.val).Nonempty := by
  simp [Finset.not_disjoint_iff_nonempty_inter]

/-- The `(n, k)`-wreath matrix `M(n, k)` with entries `M_{ℱ₁, ℱ₂} = |ℱ₁ ∩ ℱ₂|`. -/
def wreathMatrix (n k : ℕ) [NeZero n] : Matrix (Wreath n k) (Wreath n k) ℝ :=
  Matrix.of fun ℱ₁ ℱ₂ ↦ ((ℱ₁.val ∩ ℱ₂.val).card : ℝ)

/-- Definitional unfolding of `wreathMatrix`. -/
theorem wreathMatrix_def (n k : ℕ) [NeZero n] :
    wreathMatrix n k = Matrix.of fun ℱ₁ ℱ₂ ↦ ((ℱ₁.val ∩ ℱ₂.val).card : ℝ) := (rfl)

@[simp]
theorem wreathMatrix_apply {n k : ℕ} [NeZero n] (ℱ₁ ℱ₂ : Wreath n k) :
    wreathMatrix n k ℱ₁ ℱ₂ = ((ℱ₁.val ∩ ℱ₂.val).card : ℝ) := (rfl)

/-- `M(n, k)` is symmetric. -/
theorem wreathMatrix_isSymm (n k : ℕ) [NeZero n] : (wreathMatrix n k).IsSymm := by
  ext ℱ₁ ℱ₂
  simp [Finset.inter_comm]

/-- Every entry of `M(n, k)` is nonnegative. -/
theorem wreathMatrix_nonneg (n k : ℕ) [NeZero n] (ℱ₁ ℱ₂ : Wreath n k) :
    0 ≤ wreathMatrix n k ℱ₁ ℱ₂ := by
  simp

/-- Diagonal entries of `M(n, k)` equal `n / Nat.gcd n k` when `1 ≤ k ≤ n`. -/
theorem wreathMatrix_diag {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (ℱ : Wreath n k) :
    wreathMatrix n k ℱ ℱ = ((n / Nat.gcd n k : ℕ) : ℝ) := by
  simp [card_wreath_val hk1 hkn ℱ]

/-- `M(n, k)` is invariant under the diagonal `Equiv.Perm (ZMod n)` action. -/
theorem wreathMatrix_smul {n k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) (ℱ₁ ℱ₂ : Wreath n k) :
    wreathMatrix n k (π • ℱ₁) (π • ℱ₂) = wreathMatrix n k ℱ₁ ℱ₂ := by
  simp only [wreathMatrix_apply]
  congr 1
  have himg : (π • ℱ₁).val ∩ (π • ℱ₂).val =
      (ℱ₁.val ∩ ℱ₂.val).image (Finset.map π.toEmbedding) := by
    ext S
    simp only [smul_wreath_val, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨T₁, hT₁, rfl⟩, ⟨T₂, hT₂, hEq⟩⟩
      have hT : T₁ = T₂ := Finset.map_injective π.toEmbedding hEq.symm
      exact ⟨T₁, ⟨hT₁, hT ▸ hT₂⟩, rfl⟩
    · rintro ⟨T, ⟨hT₁, hT₂⟩, rfl⟩
      exact ⟨⟨T, hT₁, rfl⟩, ⟨T, hT₂, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ (Finset.map_injective π.toEmbedding)]

/-- The centered matrix `\widetilde{M} = M(n, k) - (n / \gcd(n, k)) I`. -/
def pseudoWreathMatrix (n k : ℕ) [NeZero n] : Matrix (Wreath n k) (Wreath n k) ℝ :=
  wreathMatrix n k - ((n / Nat.gcd n k : ℕ) : ℝ) • (1 : Matrix (Wreath n k) (Wreath n k) ℝ)

/-- Definitional unfolding of `pseudoWreathMatrix`. -/
theorem pseudoWreathMatrix_def (n k : ℕ) [NeZero n] :
    pseudoWreathMatrix n k =
      wreathMatrix n k - ((n / Nat.gcd n k : ℕ) : ℝ) • (1 : Matrix (Wreath n k) (Wreath n k) ℝ) :=
  (rfl)

@[simp]
theorem pseudoWreathMatrix_apply {n k : ℕ} [NeZero n] (ℱ₁ ℱ₂ : Wreath n k) :
    pseudoWreathMatrix n k ℱ₁ ℱ₂ =
      if ℱ₁ = ℱ₂ then ((ℱ₁.val ∩ ℱ₂.val).card : ℝ) - ((n / Nat.gcd n k : ℕ) : ℝ)
      else ((ℱ₁.val ∩ ℱ₂.val).card : ℝ) := by
  by_cases h : ℱ₁ = ℱ₂
  · subst h
    simp [pseudoWreathMatrix_def]
  · simp [pseudoWreathMatrix_def, h]

/-- For `1 ≤ k ≤ n`, `\widetilde{M}` has zero diagonal, nonnegative entries, and vanishes on
non-edges of `wreathGraph n k`, so it belongs to `(wreathGraph n k).weightedAdjSet`. -/
theorem pseudoWreathMatrix_mem_weightedAdjSet {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pseudoWreathMatrix n k ∈ (wreathGraph n k).weightedAdjSet := by
  refine ⟨?_, ?_, ?_⟩
  · exact (wreathMatrix_isSymm n k).sub (Matrix.isSymm_one.smul _)
  · intro ℱ
    simp [card_wreath_val hk1 hkn ℱ]
  · intro ℱ₁ ℱ₂ hne hna
    have hdisj : Disjoint ℱ₁.val ℱ₂.val := by
      by_contra hnd
      exact hna ⟨hne, hnd⟩
    have hinter : ℱ₁.val ∩ ℱ₂.val = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    simp [hne, hinter]

/-- Every entry of `pseudoWreathMatrix n k` is nonnegative when `1 ≤ k ≤ n`. -/
theorem pseudoWreathMatrix_nonneg {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ℱ₁ ℱ₂ : Wreath n k) :
    0 ≤ pseudoWreathMatrix n k ℱ₁ ℱ₂ := by
  by_cases h : ℱ₁ = ℱ₂
  · subst h
    simp [card_wreath_val hk1 hkn ℱ₁]
  · simp [h]

/-- The indicator vector `w_T` of wreaths containing the `k`-subset `T`. -/
def wVec (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) : Wreath n k → ℝ :=
  fun ℱ ↦ if T.1 ∈ ℱ.val then 1 else 0

/-- Definitional unfolding of `wVec`. -/
theorem wVec_def (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    wVec n k T = fun ℱ ↦ if T.1 ∈ ℱ.val then 1 else 0 := (rfl)

@[simp]
theorem wVec_apply {n k : ℕ} [NeZero n] (T : Johnson.Slice (ZMod n) k) (ℱ : Wreath n k) :
    wVec n k T ℱ = if T.1 ∈ ℱ.val then 1 else 0 := (rfl)

/-- Equivariance of `wVec`: `w_{π • T} (π • ℱ) = w_T ℱ`. -/
theorem wVec_permSlice_smul {n k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n))
    (T : Johnson.Slice (ZMod n) k) (ℱ : Wreath n k) :
    wVec n k (permSlice π T) (π • ℱ) = wVec n k T ℱ := by
  simp

/-- The rank-one matrix `M_T = w_T w_T^T`. -/
def rankOneW (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    Matrix (Wreath n k) (Wreath n k) ℝ :=
  Matrix.vecMulVec (wVec n k T) (wVec n k T)

/-- Definitional unfolding of `rankOneW`. -/
theorem rankOneW_def (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    rankOneW n k T = Matrix.vecMulVec (wVec n k T) (wVec n k T) := (rfl)

@[simp]
theorem rankOneW_apply {n k : ℕ} [NeZero n] (T : Johnson.Slice (ZMod n) k) (ℱ₁ ℱ₂ : Wreath n k) :
    rankOneW n k T ℱ₁ ℱ₂ = wVec n k T ℱ₁ * wVec n k T ℱ₂ := (rfl)

private lemma rankOneW_mulVec {n k : ℕ} [NeZero n] (T : Johnson.Slice (ZMod n) k)
    (x : Wreath n k → ℝ) :
    rankOneW n k T *ᵥ x = (wVec n k T ⬝ᵥ x) • wVec n k T := by
  ext ℱ
  simp only [Matrix.mulVec, dotProduct, rankOneW_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
  ring

private lemma posSemidef_finset_sum {ι α : Type*} [Finite α]
    (s : Finset ι) (f : ι → Matrix α α ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  let _ := Fintype.ofFinite α
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix α α ℝ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Each `M_T` is symmetric and positive semidefinite. -/
theorem rankOneW_posSemidef (n k : ℕ) [NeZero n] (T : Johnson.Slice (ZMod n) k) :
    (rankOneW n k T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext ℱ₁ ℱ₂
    simp [mul_comm]
  · have hq : star x ⬝ᵥ rankOneW n k T *ᵥ x = (wVec n k T ⬝ᵥ x) ^ 2 := by
      rw [star_trivial, rankOneW_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]
    rw [hq]
    exact sq_nonneg _

/-- Decomposition `M(n, k) = ∑_T M_T` over all `k`-subsets `T` of `ZMod n` (`k ≤ n`). -/
theorem wreathMatrix_eq_sum_rankOneW {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    wreathMatrix n k = ∑ T : Johnson.Slice (ZMod n) k, rankOneW n k T := by
  ext ℱ₁ ℱ₂
  rw [wreathMatrix_apply, Matrix.sum_apply]
  have hcard : ((ℱ₁.val ∩ ℱ₂.val).card : ℝ) =
      ∑ T : Johnson.Slice (ZMod n) k, (if T.1 ∈ ℱ₁.val ∩ ℱ₂.val then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ?_)
    · simpa using hT
    · exact ⟨⟨S, card_mem_wreath_val hk (Finset.mem_inter.mp hS).1⟩, by simpa using hS, rfl⟩
  rw [hcard]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h₁ : T.1 ∈ ℱ₁.val <;> by_cases h₂ : T.1 ∈ ℱ₂.val <;> simp [h₁, h₂]

/-- **Proposition `pr:positive`** (`main.tex:244-246`): the wreath matrix `M(n, k)` is positive
semidefinite whenever `k ≤ n`. -/
theorem wreathMatrix_posSemidef {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    (wreathMatrix n k).PosSemidef := by
  rw [wreathMatrix_eq_sum_rankOneW hk]
  exact posSemidef_finset_sum Finset.univ (rankOneW n k) fun T _ ↦ rankOneW_posSemidef n k T

/-- For `k ≤ n`, `v` lies in the kernel of `M(n, k)` iff `v` is orthogonal to every `w_T`. -/
theorem wreathMatrix_mulVec_eq_zero_iff {n k : ℕ} [NeZero n] (hk : k ≤ n) (v : Wreath n k → ℝ) :
    wreathMatrix n k *ᵥ v = 0 ↔ ∀ T : Johnson.Slice (ZMod n) k, wVec n k T ⬝ᵥ v = 0 := by
  constructor
  · intro hv T
    have hq : v ⬝ᵥ (wreathMatrix n k *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [wreathMatrix_eq_sum_rankOneW hk, Matrix.sum_mulVec, dotProduct_sum] at hq
    have hsum : ∑ S : Johnson.Slice (ZMod n) k, (wVec n k S ⬝ᵥ v) ^ 2 = 0 := by
      refine (Eq.trans ?_ hq)
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [rankOneW_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v, sq]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum T
      (Finset.mem_univ T)
    exact sq_eq_zero_iff.mp hsq
  · intro hv
    rw [wreathMatrix_eq_sum_rankOneW hk, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [rankOneW_mulVec, hv T, zero_smul]

/-- Sum of `wVec n k T ℱ` over all `k`-subsets `T` equals `n / gcd(n, k)` for `1 ≤ k ≤ n`. -/
theorem sum_wVec_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (ℱ : Wreath n k) :
    ∑ T : Johnson.Slice (ZMod n) k, wVec n k T ℱ = ((n / Nat.gcd n k : ℕ) : ℝ) := by
  simp only [wVec_apply, Finset.sum_boole]
  congr 1
  rw [← card_wreath_val hk1 hkn ℱ]
  refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ?_)
  · simpa using hT
  · exact ⟨⟨S, card_mem_wreath_val hkn hS⟩, by simpa using hS, rfl⟩

/-- Any vector in `ker M(n, k)` sums to zero when `1 ≤ k ≤ n`. -/
theorem sum_eq_zero_of_wreathMatrix_mulVec_eq_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {v : Wreath n k → ℝ} (hv : wreathMatrix n k *ᵥ v = 0) :
    ∑ ℱ : Wreath n k, v ℱ = 0 := by
  have hdiv : (0 : ℝ) < ((n / Nat.gcd n k : ℕ) : ℝ) := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hgd : Nat.gcd n k ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)
    exact_mod_cast Nat.div_pos hgd (Nat.gcd_pos_of_pos_left k hn)
  have horth := (wreathMatrix_mulVec_eq_zero_iff hkn v).mp hv
  have hsum : ∑ T : Johnson.Slice (ZMod n) k, wVec n k T ⬝ᵥ v = 0 :=
    Finset.sum_eq_zero fun T _ ↦ horth T
  simp only [dotProduct] at hsum
  rw [Finset.sum_comm] at hsum
  have hsum' : ∑ ℱ : Wreath n k, (∑ T : Johnson.Slice (ZMod n) k, wVec n k T ℱ) * v ℱ = 0 := by
    simpa only [Finset.sum_mul] using hsum
  have hconst : ∑ ℱ : Wreath n k, (∑ T : Johnson.Slice (ZMod n) k, wVec n k T ℱ) * v ℱ =
      ((n / Nat.gcd n k : ℕ) : ℝ) * ∑ ℱ : Wreath n k, v ℱ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
    rw [sum_wVec_eq hk1 hkn ℱ]
  rw [hconst] at hsum'
  exact (mul_eq_zero.mp hsum').resolve_left hdiv.ne'

/-! ### 3. Independent Set Reformulation of `WreathConjectureAt` -/

private lemma card_wreath_decomp_target {n k : ℕ} [NeZero n] :
    Nat.gcd n k * n.choose k / n = n.choose k / (n / Nat.gcd n k) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hq : Nat.gcd n k * (n / Nat.gcd n k) = n := Nat.mul_div_cancel' hgd
  calc
    Nat.gcd n k * n.choose k / n
        = Nat.gcd n k * n.choose k / (Nat.gcd n k * (n / Nat.gcd n k)) := by rw [hq]
    _ = n.choose k / (n / Nat.gcd n k) :=
        Nat.mul_div_mul_left _ _ (Nat.gcd_pos_of_pos_left k hn)

/-- **Independence number upper bound** (`main.tex:185`): every independent set `S` in
`wreathGraph n k` satisfies `|S| ≤ gcd(n, k) * C(n, k) / n`, and equality holds iff `S`
corresponds to a wreath decomposition. -/
theorem card_le_of_isIndepSet_wreathGraph {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Finset (Wreath n k)} (hS : (wreathGraph n k).IsIndepSet (S : Set (Wreath n k))) :
    S.card ≤ Nat.gcd n k * n.choose k / n := by
  have hpd : (S : Set (Wreath n k)).PairwiseDisjoint Wreath.val := by
    intro ℱ₁ h₁ ℱ₂ h₂ hne
    by_contra hnd
    exact hS h₁ h₂ hne ⟨hne, hnd⟩
  have hsub : S.biUnion Wreath.val ⊆ (Finset.univ : Finset (ZMod n)).powersetCard k := by
    intro T hT
    obtain ⟨ℱ, _, hTℱ⟩ := Finset.mem_biUnion.mp hT
    exact ℱ.isWreath.subset_powersetCard hkn hTℱ
  have hcard_le : #(S.biUnion Wreath.val) ≤ n.choose k := by
    simpa [Finset.card_powersetCard, Finset.card_univ, ZMod.card] using Finset.card_le_card hsub
  rw [Finset.card_biUnion hpd] at hcard_le
  have hsum : ∑ ℱ ∈ S, #ℱ.val = S.card * (n / Nat.gcd n k) := by
    calc
      ∑ ℱ ∈ S, #ℱ.val = ∑ _ℱ ∈ S, (n / Nat.gcd n k) :=
        Finset.sum_congr rfl fun ℱ _ ↦ card_wreath_val hk1 hkn ℱ
      _ = S.card * (n / Nat.gcd n k) := by simp
  rw [hsum] at hcard_le
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdiv_pos : 0 < n / Nat.gcd n k :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) (Nat.gcd_pos_of_pos_left k hn)
  rw [card_wreath_decomp_target]
  exact (Nat.le_div_iff_mul_le hdiv_pos).mpr hcard_le

/-- `indepNum (wreathGraph n k) ≤ gcd(n, k) * C(n, k) / n` for `1 ≤ k ≤ n`. -/
theorem indepNum_wreathGraph_le {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (wreathGraph n k).indepNum ≤ Nat.gcd n k * n.choose k / n := by
  obtain ⟨S, hS⟩ := (wreathGraph n k).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_le_of_isIndepSet_wreathGraph hk1 hkn hS.isIndepSet

/-- **Graph formulation of the wreath conjecture** (`main.tex:185`): `WreathConjectureAt n k`
holds iff `wreathGraph n k` has an independent set of size `gcd(n, k) * C(n, k) / n`. -/
theorem wreathConjectureAt_iff_exists_isIndepSet {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Finset.WreathConjectureAt n k ↔
      ∃ S : Finset (Wreath n k),
        (wreathGraph n k).IsIndepSet (S : Set (Wreath n k)) ∧
          S.card = Nat.gcd n k * n.choose k / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hdiv_pos : 0 < n / Nat.gcd n k :=
    Nat.div_pos (Nat.le_of_dvd hn hgd) (Nat.gcd_pos_of_pos_left k hn)
  constructor
  · rintro ⟨𝒟, h𝒟⟩
    let S : Finset (Wreath n k) := Finset.univ.filter fun ℱ ↦ ℱ.val ∈ 𝒟
    have hbij : S.card = #𝒟 := by
      refine Finset.card_bij (fun ℱ _ ↦ ℱ.val) (fun ℱ hℱ ↦ (Finset.mem_filter.mp hℱ).2)
        (fun _ _ _ _ h ↦ Wreath.ext h) (fun ℱ hℱ ↦ ?_)
      exact ⟨⟨ℱ, h𝒟.1 ℱ hℱ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ⟩, rfl⟩
    refine ⟨S, ?_, ?_⟩
    · intro ℱ₁ h₁ ℱ₂ h₂ hne hadj
      have hm₁ := (Finset.mem_filter.mp h₁).2
      have hm₂ := (Finset.mem_filter.mp h₂).2
      exact hadj.2 (h𝒟.2.1 hm₁ hm₂ fun hval ↦ hne (Wreath.ext hval))
    · have hmul := h𝒟.card_mul_eq_choose hk1 hkn
      rw [hbij, card_wreath_decomp_target]
      exact (Nat.div_eq_of_eq_mul_left hdiv_pos hmul.symm).symm
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.image Wreath.val, ?_, ?_, ?_⟩
    · intro ℱ hℱ
      obtain ⟨ℱ', _, rfl⟩ := Finset.mem_image.mp hℱ
      exact ℱ'.isWreath
    · intro ℱ₁ h₁ ℱ₂ h₂ hne
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp h₂
      have hwne : w₁ ≠ w₂ := fun h ↦ hne (congrArg Wreath.val h)
      by_contra hnd
      exact hS hw₁ hw₂ hwne ⟨hwne, hnd⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro T hT
        obtain ⟨ℱ, hℱ, hTℱ⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hℱ
        exact w.isWreath.subset_powersetCard hkn hTℱ
      · have hpd : (S : Set (Wreath n k)).PairwiseDisjoint Wreath.val := by
          intro w₁ hw₁ w₂ hw₂ hne
          by_contra hnd
          exact hS hw₁ hw₂ hne ⟨hne, hnd⟩
        have hsum : #((S.image Wreath.val).biUnion id) = S.card * (n / Nat.gcd n k) := by
          have hbi : (S.image Wreath.val).biUnion id = S.biUnion Wreath.val := by
            ext T
            simp
          rw [hbi, Finset.card_biUnion hpd]
          calc
            ∑ w ∈ S, #w.val = ∑ _w ∈ S, (n / Nat.gcd n k) :=
              Finset.sum_congr rfl fun w _ ↦ card_wreath_val hk1 hkn w
            _ = S.card * (n / Nat.gcd n k) := by simp
        have hch : n * (n - 1).choose (k - 1) = k * n.choose k := by
          have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
          rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel (hk1.trans hkn)] at h
          linarith
        have hdvd_rhs : (n : ℤ) ∣ ((Nat.gcd n k : ℤ) * (n.choose k : ℤ)) := by
          rw [Nat.gcd_eq_gcd_ab n k, add_mul]
          refine dvd_add ⟨n.gcdA k * (n.choose k : ℤ), by ring⟩ ?_
          have hk_int :
              (k : ℤ) * (n.choose k : ℤ) = (n : ℤ) * ((n - 1).choose (k - 1) : ℤ) := by
            exact_mod_cast hch.symm
          refine ⟨n.gcdB k * ((n - 1).choose (k - 1) : ℤ), ?_⟩
          linear_combination n.gcdB k * hk_int
        have hdvd_nat : n ∣ Nat.gcd n k * n.choose k := by exact_mod_cast hdvd_rhs
        have hdvd_choose : n / Nat.gcd n k ∣ n.choose k := by
          obtain ⟨q, hq⟩ := hdvd_nat
          have hg_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn
          refine ⟨q, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          calc
            Nat.gcd n k * n.choose k = n * q := hq
            _ = Nat.gcd n k * (n / Nat.gcd n k) * q := by rw [Nat.mul_div_cancel' hgd]
            _ = Nat.gcd n k * (n / Nat.gcd n k * q) := mul_assoc _ _ _
        rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card, hsum, hcard,
          card_wreath_decomp_target, Nat.div_mul_cancel hdvd_choose]

/-! ### 4. Complementation Duality (`main.tex:170`) -/

/-- Complementation bijection `Wreath n k ≃ Wreath n (n - k)` (`main.tex:170`). -/
def wreathComplEquiv (n k : ℕ) [NeZero n] (hk : k ≤ n) : Wreath n k ≃ Wreath n (n - k) where
  toFun ℱ := ⟨ℱ.val.image compl, by
    obtain ⟨π, hπ⟩ := ℱ.isWreath
    exact ⟨π, by rw [hπ, Finset.image_compl_wreath hk π]⟩⟩
  invFun 𝒢 := ⟨𝒢.val.image compl, by
    obtain ⟨π, hπ⟩ := 𝒢.isWreath
    refine ⟨π, ?_⟩
    rw [hπ, Finset.image_compl_wreath (Nat.sub_le n k) π, Nat.sub_sub_self hk]⟩
  left_inv ℱ := by
    apply Wreath.ext
    ext S
    simp [Finset.mem_image]
  right_inv 𝒢 := by
    apply Wreath.ext
    ext S
    simp [Finset.mem_image]

/-- Complementation preserves `wreathMatrix` (`main.tex:170`). -/
theorem wreathMatrix_complEquiv {n k : ℕ} [NeZero n] (hk : k ≤ n) (ℱ₁ ℱ₂ : Wreath n k) :
    wreathMatrix n (n - k) (wreathComplEquiv n k hk ℱ₁) (wreathComplEquiv n k hk ℱ₂) =
      wreathMatrix n k ℱ₁ ℱ₂ := by
  simp only [wreathMatrix_apply]
  congr 1
  have himg : (wreathComplEquiv n k hk ℱ₁).val ∩ (wreathComplEquiv n k hk ℱ₂).val =
      (ℱ₁.val ∩ ℱ₂.val).image compl := by
    ext S
    simp only [wreathComplEquiv, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨T₁, hT₁, rfl⟩, ⟨T₂, hT₂, hEq⟩⟩
      exact ⟨T₁, ⟨hT₁, compl_injective hEq.symm ▸ hT₂⟩, rfl⟩
    · rintro ⟨T, ⟨hT₁, hT₂⟩, rfl⟩
      exact ⟨⟨T, hT₁, rfl⟩, ⟨T, hT₂, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ compl_injective]

/-- When `n = 2 * k` (`1 ≤ k`), every wreath consists of a `k`-set and its complement, so
`M(2 * k, k) = 2 I` (`main.tex:170`). -/
theorem wreathMatrix_half_eq_two_smul_one {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : n = 2 * k) :
    wreathMatrix n k = (2 : ℝ) • (1 : Matrix (Wreath n k) (Wreath n k) ℝ) := by
  subst hn
  ext ℱ₁ ℱ₂
  have hdiag_val : ∀ ℱ : Wreath (2 * k) k, #ℱ.val = 2 := fun ℱ ↦ by
    rw [card_wreath_val hk (by omega) ℱ, show Nat.gcd (2 * k) k = k from Nat.gcd_eq_right
      (dvd_mul_left k 2), Nat.mul_div_cancel _ hk]
  have hcompl_mem : ∀ (ℱ : Wreath (2 * k) k) {S : Finset (ZMod (2 * k))},
      S ∈ ℱ.val → Sᶜ ∈ ℱ.val := by
    intro ℱ S hS
    have hcomp_eq : (wreathComplEquiv (2 * k) k (by omega) ℱ).val = ℱ.val := by
      obtain ⟨π, hπ⟩ := ℱ.isWreath
      change ℱ.val.image compl = ℱ.val
      rw [hπ, Finset.image_compl_wreath (by omega), show 2 * k - k = k by omega]
    rw [← hcomp_eq]
    exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
  have hcompl_ne : ∀ (S : Finset (ZMod (2 * k))), Sᶜ ≠ S := by
    intro S hEq
    have h0 : (0 : ZMod (2 * k)) ∈ S ↔ (0 : ZMod (2 * k)) ∈ Sᶜ := by rw [hEq]
    simp at h0
  by_cases hEq : ℱ₁ = ℱ₂
  · subst hEq
    rw [wreathMatrix_diag hk (by omega) ℱ₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, show Nat.gcd (2 * k) k = k from Nat.gcd_eq_right (dvd_mul_left k 2),
      Nat.mul_div_cancel _ hk]
    norm_num
  · simp only [wreathMatrix_apply, Matrix.smul_apply, Matrix.one_apply_ne hEq, smul_zero,
      Nat.cast_eq_zero, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty,
      Finset.disjoint_left]
    intro S hS₁ hS₂
    have hc₁ := hcompl_mem ℱ₁ hS₁
    have hc₂ := hcompl_mem ℱ₂ hS₂
    have hpair₁ : ℱ₁.val = {S, Sᶜ} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact hS₁
        · rw [Finset.mem_singleton.mp hT']; exact hc₁
      · rw [Finset.card_pair (hcompl_ne S).symm, hdiag_val ℱ₁]
    have hpair₂ : ℱ₂.val = {S, Sᶜ} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact hS₂
        · rw [Finset.mem_singleton.mp hT']; exact hc₂
      · rw [Finset.card_pair (hcompl_ne S).symm, hdiag_val ℱ₂]
    exact hEq (Wreath.ext (hpair₁.trans hpair₂.symm))

end Papers.arxiv_2501_07269
