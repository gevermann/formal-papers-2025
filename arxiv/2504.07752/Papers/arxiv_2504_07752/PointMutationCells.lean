module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.MutationChains

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis Extraction, Linear-Group Invariance, and Canonical Point-Mutation Cells

Linear-algebraic basis extraction (`lem:basis1` / `lem:basis`), `GL_r(ℝ)` invariance of minor
determinants, single mutations, mutation cells, and mutation types, and canonical-frame point
mutation sign-pattern analysis supporting Section 4 (`sec:g-space`) of Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `lem_basis_of_atMostOne`, `lem_basis`, `lem_basis_of_ne_zero`, `exists_basis_of_lem_basis`:
  basis extraction from unit coordinate steps (`lem:basis1` / `lem:basis`, L718–733).
- `minorDet_mulVec`, `isSingleMutation_mulVec`, `isMutationCell_mulVec`,
  `isMutationOfType_mulVec`: `GL_r(ℝ)` invariance of single mutations, mutation cells, and
  mutation types.
- `det_ne_zero_of_linearIndependent`, `linearIndependent_snoc`, `exists_cons_one_notMem_span`:
  linear-independence helpers for lifted point configurations.
- `minorDet_canonical_pivot_ne_zero`, `minorDet_canonical_pivot_eq_zero`,
  `canonical_point_mutation`: canonical-frame mutation cells and types for point crossings.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 4 (`sec:g-space`, L718–733): `lem_basis_of_atMostOne`, `lem_basis`,
  `lem_basis_of_ne_zero`, `exists_basis_of_lem_basis`.
- Section 4 (`sec:g-space`, L764–767): canonical coordinate-frame mutation cell lemmas
  underlying `obs:point-mutation`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Basis Extraction from Unit Coordinate Steps (`lem:basis1`) -/

section BasisExtraction

/-- General basis-extraction lemma (`lem:basis1`): if `X : ℕ → Fin m → ℝ` starts at `X 0 = 0`,
consecutive steps `X t → X (t + 1)` differ in at most one coordinate, and every coordinate `i`
is nonzero at some step `t ≤ N`, then choosing the first step `t i` where `X t i ≠ 0` yields `m`
linearly independent vectors `X (t i)`. -/
theorem lem_basis_of_atMostOne {m N : ℕ} (X : ℕ → Fin m → ℝ) (h0 : X 0 = 0)
    (hstep : ∀ t, t < N → ∀ i j : Fin m, i ≠ j →
      X (t + 1) i = X t i ∨ X (t + 1) j = X t j)
    (hne : ∀ i : Fin m, ∃ t ≤ N, X t i ≠ 0) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 1 ≤ t i ∧ t i ≤ N) ∧
      LinearIndependent ℝ (fun i : Fin m ↦ X (t i)) := by
  classical
  let S : Fin m → Finset ℕ := fun i ↦ (Finset.range (N + 1)).filter fun s ↦ X s i ≠ 0
  have hS_ne : ∀ i : Fin m, (S i).Nonempty := fun i ↦ by
    obtain ⟨s, hsN, hxs⟩ := hne i
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsN), hxs⟩⟩
  let t : Fin m → ℕ := fun i ↦ (S i).min' (hS_ne i)
  have ht_mem : ∀ i : Fin m, t i ∈ S i := fun i ↦ Finset.min'_mem (S i) (hS_ne i)
  have ht_le : ∀ i : Fin m, t i ≤ N := fun i ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (ht_mem i)).1)
  have ht_nz : ∀ i : Fin m, X (t i) i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (ht_mem i)).2
  have ht_pos : ∀ i : Fin m, 1 ≤ t i := fun i ↦ by
    by_contra hlt
    have htz : t i = 0 := by omega
    have hxz : X (t i) i = 0 := by simp [htz, h0]
    exact ht_nz i hxz
  have ht_zero_lt : ∀ i : Fin m, ∀ s < t i, X s i = 0 := fun i s hs ↦ by
    by_contra hsnz
    have hsm : s ∈ S i :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_of_lt_of_le hs (ht_le i))), hsnz⟩
    exact not_lt_of_ge (Finset.min'_le (S i) s hsm) hs
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne_ij
    have hpos := ht_pos i
    have hle := ht_le i
    let u := t i - 1
    have huN : u < N := by omega
    have hu1 : u + 1 = t i := by omega
    have hu1' : u + 1 = t j := hu1.trans hij
    have hxi : X (u + 1) i ≠ X u i := by
      rw [hu1, ht_zero_lt i u (by omega)]
      exact ht_nz i
    have hxj : X (u + 1) j ≠ X u j := by
      rw [hu1', ht_zero_lt j u (by omega)]
      exact ht_nz j
    rcases hstep u huN i j hne_ij with hi_eq | hj_eq
    · exact hxi hi_eq
    · exact hxj hj_eq
  refine ⟨t, ht_inj, fun i ↦ ⟨ht_pos i, ht_le i⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hcnz
  push Not at hcnz
  let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i, hi⟩ := hcnz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_supp, hi₀_max⟩ := Finset.exists_max_image supp t hsupp_ne
  have hcoord := congrFun hsum i₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
  have hterm_zero : ∀ i : Fin m, i ≠ i₀ → c i * X (t i) i₀ = 0 := fun i hine ↦ by
    by_cases his : i ∈ supp
    · have hle : t i ≤ t i₀ := hi₀_max i his
      have hne_t : t i ≠ t i₀ := fun h ↦ hine (ht_inj h)
      have hlt : t i < t i₀ := lt_of_le_of_ne hle hne_t
      rw [ht_zero_lt i₀ (t i) hlt, mul_zero]
    · have hci : c i = 0 := by simpa [supp] using his
      rw [hci, zero_mul]
  have hsingle : c i₀ * X (t i₀) i₀ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i * X (t i) i₀)
      (Finset.mem_univ i₀)] at hcoord
    have hrest : ∑ i ∈ Finset.univ.erase i₀, c i * X (t i) i₀ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hterm_zero i (Finset.mem_erase.mp hi).1
    linarith
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_supp).2
  exact mul_ne_zero hci₀ (ht_nz i₀) hsingle

/-- Basis extraction (`lem:basis1` / `lem:basis`, L718–729): if `X 0 = 0`, consecutive steps
`X t → X (t + 1)` differ in a unique coordinate by `+1` or `-1`, and every coordinate `i` changes
at some step, then `m` vectors `X (t i)` are linearly independent in `Fin m → ℝ`. -/
theorem lem_basis {m N : ℕ} (X : ℕ → Fin m → ℝ) (h0 : X 0 = 0)
    (hstep : ∀ t, t < N → ∃ i₀ : Fin m,
      (X (t + 1) i₀ = X t i₀ + 1 ∨ X (t + 1) i₀ = X t i₀ - 1) ∧
      ∀ i ≠ i₀, X (t + 1) i = X t i)
    (hcov : ∀ i : Fin m, ∃ t, t < N ∧ X (t + 1) i ≠ X t i) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 1 ≤ t i ∧ t i ≤ N) ∧
      LinearIndependent ℝ (fun i : Fin m ↦ X (t i)) := by
  refine lem_basis_of_atMostOne X h0 (fun t ht i j hij ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨i₀, _, hrest⟩ := hstep t ht
    by_cases hi : i = i₀
    · subst hi; exact Or.inr (hrest j hij.symm)
    · exact Or.inl (hrest i hi)
  · obtain ⟨t, htN, hdiff⟩ := hcov i
    by_cases hxt : X t i = 0
    · exact ⟨t + 1, htN, fun h0' ↦ hdiff (h0'.trans hxt.symm)⟩
    · exact ⟨t, Nat.le_of_lt htN, hxt⟩

/-- Corollary of `lem_basis1` when all coordinates of `X N` are nonzero (`lem:basis1` Condition 3
remark, L726). -/
theorem lem_basis_of_ne_zero {m N : ℕ} (X : ℕ → Fin m → ℝ) (h0 : X 0 = 0)
    (hstep : ∀ t, t < N → ∃ i₀ : Fin m,
      (X (t + 1) i₀ = X t i₀ + 1 ∨ X (t + 1) i₀ = X t i₀ - 1) ∧
      ∀ i ≠ i₀, X (t + 1) i = X t i)
    (hN : ∀ i : Fin m, X N i ≠ 0) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 1 ≤ t i ∧ t i ≤ N) ∧
      LinearIndependent ℝ (fun i : Fin m ↦ X (t i)) :=
  lem_basis_of_atMostOne X h0
    (fun t ht i j hij ↦ by
      obtain ⟨i₀, _, hrest⟩ := hstep t ht
      by_cases hi : i = i₀
      · subst hi; exact Or.inr (hrest j hij.symm)
      · exact Or.inl (hrest i hi))
    (fun i ↦ ⟨N, le_refl N, hN i⟩)

/-- Spanning form of `lem_basis_of_atMostOne`: the extracted `m` vectors `X (t i)` span all of
`Fin m → ℝ`. -/
theorem exists_basis_of_lem_basis {m N : ℕ} (X : ℕ → Fin m → ℝ) (h0 : X 0 = 0)
    (hstep : ∀ t, t < N → ∀ i j : Fin m, i ≠ j →
      X (t + 1) i = X t i ∨ X (t + 1) j = X t j)
    (hne : ∀ i : Fin m, ∃ t ≤ N, X t i ≠ 0) :
    ∃ t : Fin m → ℕ, (∀ i, 1 ≤ t i ∧ t i ≤ N) ∧
      Submodule.span ℝ (Set.range (fun i : Fin m ↦ X (t i))) = ⊤ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨t, _, ht_bounds, hli⟩ := lem_basis_of_atMostOne X h0 hstep hne
    refine ⟨t, ht_bounds, ?_⟩
    have hfin : Module.finrank ℝ (Fin m → ℝ) = Fintype.card (Fin m) := by
      simp only [Module.finrank_fin_fun, Fintype.card_fin]
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hli hfin.symm).span_eq

end BasisExtraction

/-! ### 2. Linear-Group Invariance of Single Mutations and Mutation Types -/

section LinearInvariance

/-- Left multiplication of all vectors in `V` by `A : Matrix (Fin r) (Fin r) ℝ` scales every
`r × r` minor determinant by `A.det`. -/
lemma minorDet_mulVec {n r : ℕ} (V : Fin n → Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) :
    minorDet (fun i ↦ A *ᵥ V i) R hR = A.det * minorDet V R hR := by
  rw [minorDet_def, minorDet_def]
  have hmat : (Matrix.of fun a b ↦ (A *ᵥ V (R.orderEmbOfFin hR a)) b) =
      (Matrix.of fun a k ↦ V (R.orderEmbOfFin hR a) k) * Aᵀ := by
    ext a b
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- Left multiplication by an invertible matrix `A` (`A.det ≠ 0`) preserves `IsSingleMutation`. -/
theorem isSingleMutation_mulVec {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r}
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    IsSingleMutation (fun i ↦ A *ᵥ V i) (fun i ↦ A *ᵥ W i) R hR ↔
      IsSingleMutation V W R hR := by
  rw [isSingleMutation_def, isSingleMutation_def]
  have hsA : SignType.sign A.det ≠ 0 := sign_ne_zero.mpr hA
  have hcancel : ∀ x y : SignType,
      SignType.sign A.det * x = SignType.sign A.det * y ↔ x = y := fun x y ↦
    ⟨fun h ↦ by
      have h' := congrArg (SignType.sign A.det * ·) h
      simpa [← mul_assoc, sign_sq_eq_one hsA] using h', fun h ↦ by rw [h]⟩
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ inGeneralPosition_mulVec h A hA⟩
    (and_congr ⟨fun h ↦ ?_, fun h ↦ inGeneralPosition_mulVec h A hA⟩
      (and_congr ?_ ?_))
  · have h1 := inGeneralPosition_mulVec h A⁻¹ (by simp [hA])
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)] using h1
  · have h1 := inGeneralPosition_mulVec h A⁻¹ (by simp [hA])
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)] using h1
  · rw [minorDet_mulVec, minorDet_mulVec, sign_mul, sign_mul, ← mul_neg, hcancel]
  · refine forall₃_congr fun R' hR' _ ↦ ?_
    rw [minorDet_mulVec, minorDet_mulVec, sign_mul, sign_mul, hcancel]

/-- Left multiplication by an invertible matrix `A` (`A.det ≠ 0`) preserves `IsMutationCell`. -/
theorem isMutationCell_mulVec {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {Y : Fin n → SignType}
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    IsMutationCell (fun i ↦ A *ᵥ V i) (fun i ↦ A *ᵥ W i) R Y ↔ IsMutationCell V W R Y := by
  simp only [isMutationCell_def, dissectionPatterns_mulVec _ A hA]

/-- Left multiplication by an invertible matrix `A` (`A.det ≠ 0`) preserves `IsMutationOfType`. -/
theorem isMutationOfType_mulVec {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.det ≠ 0) :
    IsMutationOfType (fun i ↦ A *ᵥ V i) (fun i ↦ A *ᵥ W i) j k ↔
      IsMutationOfType V W j k := by
  simp only [isMutationOfType_def, isSingleMutation_mulVec A hA, isMutationCell_mulVec A hA]

end LinearInvariance

/-! ### 3. Linear Independence & Canonical-Frame Point-Mutation Cells -/

section CanonicalPointMutations

/-- A square real matrix whose rows are linearly independent has nonzero determinant. -/
lemma det_ne_zero_of_linearIndependent {r : ℕ} (M : Fin r → Fin r → ℝ)
    (hM : LinearIndependent ℝ M) : (Matrix.of M).det ≠ 0 := by
  intro h0
  rw [← Matrix.det_transpose] at h0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv_ne
  rw [Fintype.linearIndependent_iff] at hM
  ext i
  refine hM v ?_ i
  ext j
  have hj := congrFun hv_mul j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Pi.zero_apply] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa [mul_comm] using hj

/-- Appending a vector `w` outside the span of a linearly independent family `M` preserves linear
independence (`Fin.snoc M w`). -/
lemma linearIndependent_snoc {d : ℕ} {M : Fin d → Fin (d + 1) → ℝ}
    (hM : LinearIndependent ℝ M) {w : Fin (d + 1) → ℝ}
    (hw : w ∉ Submodule.span ℝ (Set.range M)) :
    LinearIndependent ℝ (Fin.snoc M w) := by
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro c hsum
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hcd : c (Fin.last d) = 0 := by
    by_contra hne
    have hw_eq : w = (-(c (Fin.last d))⁻¹) • ∑ a : Fin d, c a.castSucc • M a := by
      have h1 : c (Fin.last d) • w = -∑ a : Fin d, c a.castSucc • M a :=
        eq_neg_of_add_eq_zero_right hsum
      calc w = (c (Fin.last d))⁻¹ • (c (Fin.last d) • w) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (-(c (Fin.last d))⁻¹) • ∑ a : Fin d, c a.castSucc • M a := by
              rw [h1, smul_neg, neg_smul]
    apply hw
    rw [hw_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨a, rfl⟩
  rw [hcd, zero_smul, add_zero] at hsum
  have hca := hM (fun a ↦ c a.castSucc) hsum
  intro i
  induction i using Fin.lastCases with
  | cast a => exact hca a
  | last => exact hcd

/-- Given `d` linearly independent vectors `M` in `Fin (d + 1) → ℝ`, there exists `y : Fin d → ℝ`
such that `Fin.cons 1 y` lies outside `Submodule.span ℝ (Set.range M)`. -/
lemma exists_cons_one_notMem_span {d : ℕ} {M : Fin d → Fin (d + 1) → ℝ}
    (hM : LinearIndependent ℝ M) :
    ∃ y : Fin d → ℝ, Fin.cons (1 : ℝ) y ∉ Submodule.span ℝ (Set.range M) := by
  let S : Submodule ℝ (Fin (d + 1) → ℝ) := Submodule.span ℝ (Set.range M)
  have hfin : Module.finrank ℝ S < Module.finrank ℝ (Fin (d + 1) → ℝ) := by
    rw [finrank_span_eq_card hM, Fintype.card_fin]
    simp
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hfin
    exact lt_irrefl _ hfin
  have hnot_all : ¬ ∀ b : Fin (d + 1), Pi.single b (1 : ℝ) ∈ S := by
    intro hall
    apply hne_top
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ b : Fin (d + 1), x b • Pi.single b (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hall b)
  push Not at hnot_all
  obtain ⟨b, hb⟩ := hnot_all
  refine Fin.cases (fun hb0 ↦ ?_) (fun a hba ↦ ?_) b hb
  · refine ⟨0, fun hmem ↦ hb0 ?_⟩
    have heq : Fin.cons (1 : ℝ) (0 : Fin d → ℝ) = (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) := by
      ext j
      refine Fin.cases (by simp) (fun m ↦ by simp [Fin.succ_ne_zero]) j
    rwa [← heq]
  · let e0 : Fin (d + 1) → ℝ := Fin.cons 1 0
    by_cases he0 : e0 ∈ S
    · refine ⟨Pi.single a 1, fun hmem ↦ hba ?_⟩
      have hsub : Fin.cons (1 : ℝ) (Pi.single a (1 : ℝ)) - e0 ∈ S := S.sub_mem hmem he0
      have heq : Fin.cons (1 : ℝ) (Pi.single a (1 : ℝ)) - e0 =
          (Pi.single a.succ (1 : ℝ) : Fin (d + 1) → ℝ) := by
        ext j
        refine Fin.cases (by simp [e0, Fin.succ_ne_zero])
          (fun m ↦ by simp [e0, Pi.single_apply, Fin.succ_inj]) j
      rwa [← heq]
    · exact ⟨0, by simpa [e0] using he0⟩

private def signRealPM (s : SignType) : ℝ :=
  match s with
  | 0 => 0
  | 1 => 1
  | -1 => -1

private lemma sign_signRealPM (s : SignType) : SignType.sign (signRealPM s) = s := by
  cases s <;> simp [signRealPM]

private lemma signRealPM_eq_zero_iff (s : SignType) : signRealPM s = 0 ↔ s = 0 := by
  cases s <;> simp [signRealPM]

private noncomputable def canonicalRowN {n d : ℕ} (q : Fin d ↪ Fin n) (p0 i : Fin n) :
    Fin (d + 1) → ℝ := by
  classical
  exact if i = p0 then Pi.single 0 1
    else if h : i ∈ Set.range q then Pi.single h.choose.succ 1
    else 0

private lemma canonicalRowN_p0 {n d : ℕ} (q : Fin d ↪ Fin n) (p0 : Fin n) :
    canonicalRowN q p0 p0 = Pi.single 0 1 := by
  classical
  simp [canonicalRowN]

private lemma canonicalRowN_q {n d : ℕ} (q : Fin d ↪ Fin n) (p0 : Fin n)
    (hp0 : p0 ∉ Set.range q) (m : Fin d) :
    canonicalRowN q p0 (q m) = Pi.single m.succ 1 := by
  classical
  have hne : q m ≠ p0 := fun h ↦ hp0 ⟨m, h⟩
  have hmem : q m ∈ Set.range q := ⟨m, rfl⟩
  simp only [canonicalRowN, hne, ↓reduceIte, hmem, ↓reduceDIte, q.injective hmem.choose_spec]

private noncomputable def canonicalPermDet {n d : ℕ} (q : Fin d ↪ Fin n) (p0 : Fin n)
    (R : Finset (Fin n)) (hR : R.card = d + 1) : ℝ :=
  (Matrix.of fun a : Fin (d + 1) ↦ canonicalRowN q p0 (R.orderEmbOfFin hR a)).det

private lemma canonicalPermDet_ne_zero {n d : ℕ} (q : Fin d ↪ Fin n) (p0 : Fin n)
    (hp0 : p0 ∉ Set.range q) (R : Finset (Fin n)) (hR : R.card = d + 1)
    (hR_eq : R = insert p0 (Finset.univ.image q)) :
    canonicalPermDet q p0 R hR ≠ 0 := by
  classical
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a : Fin (d + 1) ↦ canonicalRowN q p0 (R.orderEmbOfFin hR a)
  have hp0_mem : p0 ∈ R := hR_eq ▸ Finset.mem_insert_self p0 _
  let a0 : Fin (d + 1) := (R.orderIsoOfFin hR).symm ⟨p0, hp0_mem⟩
  have ha0 : R.orderEmbOfFin hR a0 = p0 :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨p0, hp0_mem⟩)
  have hN_tr : ∀ v : Fin (d + 1) → ℝ, Nᵀ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have hva0 : v a0 = 0 := by
      have h0 := congrFun hv 0
      have hsum : (∑ a : Fin (d + 1), N a 0 * v a) = v a0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun a ↦ N a 0 * v a) (Finset.mem_univ a0)]
        have ha0_val : N a0 0 = 1 := by simp [N, ha0, canonicalRowN_p0]
        have hrest : ∑ a ∈ Finset.univ.erase a0, N a 0 * v a = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne_a0 : a ≠ a0 := (Finset.mem_erase.mp ha).1
          have ha_mem : R.orderEmbOfFin hR a ∈ insert p0 (Finset.univ.image q) :=
            hR_eq ▸ Finset.orderEmbOfFin_mem R hR a
          rcases Finset.mem_insert.mp ha_mem with ha_p0 | ha_img
          · exact (hne_a0 ((R.orderEmbOfFin hR).injective (ha_p0.trans ha0.symm))).elim
          · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp ha_img
            have ham0 : N a 0 = 0 := by
              simp [N, ← hm, canonicalRowN_q q p0 hp0 m, Fin.succ_ne_zero]
            rw [ham0, zero_mul]
        rw [ha0_val, one_mul, hrest, add_zero]
      simpa [Matrix.mulVec, dotProduct] using hsum.symm.trans h0
    have hvam : ∀ m : Fin d, ∀ am : Fin (d + 1), R.orderEmbOfFin hR am = q m → v am = 0 :=
      fun m am ham ↦ by
        have hm := congrFun hv m.succ
        have hsum : (∑ a : Fin (d + 1), N a m.succ * v a) = v am := by
          rw [← Finset.add_sum_erase Finset.univ (fun a ↦ N a m.succ * v a)
            (Finset.mem_univ am)]
          have ham_val : N am m.succ = 1 := by
            simp [N, ham, canonicalRowN_q q p0 hp0 m]
          have hrest : ∑ a ∈ Finset.univ.erase am, N a m.succ * v a = 0 := by
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have hne_am : a ≠ am := (Finset.mem_erase.mp ha).1
            have ha_mem : R.orderEmbOfFin hR a ∈ insert p0 (Finset.univ.image q) :=
              hR_eq ▸ Finset.orderEmbOfFin_mem R hR a
            rcases Finset.mem_insert.mp ha_mem with ha_p0 | ha_img
            · have hap0 : N a m.succ = 0 := by
                simp [N, ha_p0, canonicalRowN_p0, Fin.succ_ne_zero]
              rw [hap0, zero_mul]
            · obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp ha_img
              have hm_ne : m' ≠ m := fun h ↦
                hne_am ((R.orderEmbOfFin hR).injective (hm'.symm.trans (h ▸ ham.symm)))
              have ham' : N a m.succ = 0 := by
                simp [N, ← hm', canonicalRowN_q q p0 hp0 m', Fin.succ_inj, hm_ne]
              rw [ham', zero_mul]
          rw [ham_val, one_mul, hrest, add_zero]
        simpa [Matrix.mulVec, dotProduct] using hsum.symm.trans hm
    ext a
    have ha_mem : R.orderEmbOfFin hR a ∈ insert p0 (Finset.univ.image q) :=
      hR_eq ▸ Finset.orderEmbOfFin_mem R hR a
    rcases Finset.mem_insert.mp ha_mem with ha_p0 | ha_img
    · have haeq : a = a0 := (R.orderEmbOfFin hR).injective (ha_p0.trans ha0.symm)
      subst haeq
      exact hva0
    · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp ha_img
      exact hvam m a hm.symm
  intro h0
  change N.det = 0 at h0
  rw [← Matrix.det_transpose] at h0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv_ne (hN_tr v hv_mul)

private lemma minorDet_canonical_pivot {n d : ℕ} (U : Fin n → Fin (d + 1) → ℝ)
    (q : Fin d ↪ Fin n) (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (t : ℝ) (y : Fin d → ℝ)
    (hUp0 : U p0 = Fin.cons t y)
    (hUq : ∀ m : Fin d, U (q m) = Pi.single m.succ 1)
    (R : Finset (Fin n)) (hR : R.card = d + 1)
    (hR_eq : R = insert p0 (Finset.univ.image q)) :
    minorDet U R hR = t * canonicalPermDet q p0 R hR := by
  classical
  have hp0_mem : p0 ∈ R := hR_eq ▸ Finset.mem_insert_self p0 _
  let a0 : Fin (d + 1) := (R.orderIsoOfFin hR).symm ⟨p0, hp0_mem⟩
  have ha0 : R.orderEmbOfFin hR a0 = p0 :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨p0, hp0_mem⟩)
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a : Fin (d + 1) ↦ canonicalRowN q p0 (R.orderEmbOfFin hR a)
  have hM_eq : (Matrix.of fun a b ↦ U (R.orderEmbOfFin hR a) b) =
      N.updateRow a0 (t • Pi.single 0 1 + ∑ m : Fin d, y m • Pi.single m.succ 1) := by
    ext a b
    by_cases ha : a = a0
    · subst ha
      simp only [Matrix.of_apply, ha0, hUp0, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      refine Fin.cases ?_ (fun m ↦ ?_) b
      · simp
      · simp [Pi.single_apply, Fin.succ_inj]
    · have ha_mem : R.orderEmbOfFin hR a ∈ insert p0 (Finset.univ.image q) :=
        hR_eq ▸ Finset.orderEmbOfFin_mem R hR a
      rcases Finset.mem_insert.mp ha_mem with ha_p0 | ha_img
      · exact (ha ((R.orderEmbOfFin hR).injective (ha_p0.trans ha0.symm))).elim
      · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp ha_img
        have hrow : N a b = (Pi.single m.succ (1 : ℝ) : Fin (d + 1) → ℝ) b := by
          simp [N, ← hm, canonicalRowN_q q p0 hp0 m]
        simpa [Matrix.updateRow_ne ha, ← hm, hUq m] using hrow.symm
  rw [minorDet_def]
  change (Matrix.of fun a b ↦ U (R.orderEmbOfFin hR a) b).det = t * N.det
  rw [hM_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hup0 : N.updateRow a0 (Pi.single 0 1) = N := by
    ext a b
    by_cases ha : a = a0
    · subst ha; simp [N, ha0, canonicalRowN_p0]
    · simp [Matrix.updateRow_ne ha]
  have hsum_zero : (N.updateRow a0 (∑ m : Fin d, y m • Pi.single m.succ 1)).det = 0 := by
    clear hM_eq hup0
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      have hz : (N.updateRow a0 (0 : Fin (d + 1) → ℝ)).det = 0 := by
        have h := Matrix.det_updateRow_smul N a0 0 0
        simpa using h
      simpa using hz
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih, add_zero]
      have hm_mem : q m ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem q
        (Finset.mem_univ m))
      let am : Fin (d + 1) := (R.orderIsoOfFin hR).symm ⟨q m, hm_mem⟩
      have ham : R.orderEmbOfFin hR am = q m :=
        congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨q m, hm_mem⟩)
      have hne_am : a0 ≠ am := fun h ↦
        hp0 ⟨m, ham.symm.trans ((congrArg (R.orderEmbOfFin hR) h.symm).trans ha0)⟩
      have hrow_eq : (N.updateRow a0 (Pi.single m.succ (1 : ℝ))).row a0 =
          (N.updateRow a0 (Pi.single m.succ (1 : ℝ))).row am := by
        ext b
        simp only [Matrix.row_apply]
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hne_am.symm]
        simp [N, ham, canonicalRowN_q q p0 hp0 m]
      have hdet0 : (N.updateRow a0 (Pi.single m.succ (1 : ℝ))).det = 0 :=
        Matrix.det_zero_of_row_eq hne_am hrow_eq
      rw [hdet0, mul_zero]
  rw [hup0, hsum_zero, add_zero]

/-- In canonical pivot coordinates (`U p0 = Fin.cons t y` with `t ≠ 0` and
`U (q m) = Pi.single m.succ 1`), the pivot minor determinant `minorDet U R hR` is nonzero. -/
lemma minorDet_canonical_pivot_ne_zero {n d : ℕ} (U : Fin n → Fin (d + 1) → ℝ)
    (q : Fin d ↪ Fin n) (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    {t : ℝ} (ht : t ≠ 0) (y : Fin d → ℝ)
    (hUp0 : U p0 = Fin.cons t y)
    (hUq : ∀ m : Fin d, U (q m) = Pi.single m.succ 1)
    (R : Finset (Fin n)) (hR : R.card = d + 1)
    (hR_eq : R = insert p0 (Finset.univ.image q)) :
    minorDet U R hR ≠ 0 := by
  rw [minorDet_canonical_pivot U q p0 hp0 t y hUp0 hUq R hR hR_eq]
  exact mul_ne_zero ht (canonicalPermDet_ne_zero q p0 hp0 R hR hR_eq)

/-- In canonical pivot coordinates with `t = 0` (`U p0 = Fin.cons 0 y` and
`U (q m) = Pi.single m.succ 1`), the pivot minor determinant `minorDet U R hR` vanishes. -/
lemma minorDet_canonical_pivot_eq_zero {n d : ℕ} (U : Fin n → Fin (d + 1) → ℝ)
    (q : Fin d ↪ Fin n) (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (y : Fin d → ℝ)
    (hUp0 : U p0 = Fin.cons 0 y)
    (hUq : ∀ m : Fin d, U (q m) = Pi.single m.succ 1)
    (R : Finset (Fin n)) (hR : R.card = d + 1)
    (hR_eq : R = insert p0 (Finset.univ.image q)) :
    minorDet U R hR = 0 := by
  rw [minorDet_canonical_pivot U q p0 hp0 0 y hUp0 hUq R hR hR_eq, zero_mul]

/-- Negating a real number negates its `SignType.sign`. -/
lemma sign_neg_real_pm (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, sign_pos (neg_pos.mpr hx)]; rfl
  · simp
  · rw [sign_pos hx, sign_neg (neg_lt_zero.mpr hx)]

private lemma sign_div_pos_pm (x t : ℝ) (ht : 0 < t) :
    SignType.sign (x / t) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, sign_neg (div_neg_of_neg_of_pos hx ht)]
  · simp
  · rw [sign_pos hx, sign_pos (div_pos hx ht)]

private lemma canonical_cell_half {n d : ℕ} (U : Fin n → Fin (d + 1) → ℝ)
    (q : Fin d ↪ Fin n) (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (α : Fin d → ℝ) (hα_ne : ∀ a : Fin d, α a ≠ 0)
    (t : ℝ) (ht : 0 < t) (y : Fin d → ℝ)
    (hU_p0 : U p0 = Fin.cons t y)
    (hU_q : ∀ m : Fin d, U (q m) = Pi.single m.succ 1)
    (β0 : Fin n → ℝ) (β : Fin n → Fin d → ℝ)
    (hU_out : ∀ b, b ≠ p0 → b ∉ Set.range q →
      U b = Fin.cons (β0 b) (β b) ∧ β0 b ≠ 0 ∧
      ∀ a : Fin d, SignType.sign (β b a * t - β0 b * y a) = -SignType.sign (β0 b * α a))
    (Z : Fin n → SignType) (hZ_p0 : Z p0 = 1)
    (hZ_q : ∀ m : Fin d, Z (q m) = -SignType.sign (α m))
    (hZ_out : ∀ b, b ∉ insert p0 (Finset.univ.image q) → Z b = SignType.sign (β0 b)) :
    let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
    ∀ F : Fin n → SignType,
      (∀ i ∈ R, F i = Z i ∨ F i = 0) → (∃ i ∈ R, F i ≠ 0) → (∀ i ∉ R, F i = Z i) →
        F ∈ dissectionPatterns U := by
  classical
  intro R F hFR hFne hFout
  let u : Fin (d + 1) → ℝ := Fin.cons
    ((signRealPM (F p0) - ∑ m : Fin d, signRealPM (F (q m)) * y m) / t)
    (fun m : Fin d ↦ signRealPM (F (q m)))
  have hu_p0 : u ⬝ᵥ U p0 = signRealPM (F p0) := by
    rw [hU_p0]
    simp only [u, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [div_mul_cancel₀ _ (ne_of_gt ht), sub_add_cancel]
  have hu_q : ∀ m : Fin d, u ⬝ᵥ U (q m) = signRealPM (F (q m)) := fun m ↦ by
    rw [hU_q m, dotProduct_single, mul_one]
    simp [u]
  have hu0 : u ≠ 0 := by
    obtain ⟨i, hiR, hi_ne⟩ := hFne
    rcases Finset.mem_insert.mp hiR with rfl | hi_img
    · intro h0
      rw [h0, zero_dotProduct] at hu_p0
      exact hi_ne ((signRealPM_eq_zero_iff _).mp hu_p0.symm)
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi_img
      intro h0
      have hm0 := congrFun h0 m.succ
      simp only [u, Fin.cons_succ, Pi.zero_apply] at hm0
      exact hi_ne ((signRealPM_eq_zero_iff _).mp hm0)
  refine (mem_dissectionPatterns_iff U F).mpr ⟨u, hu0, fun i ↦ ?_⟩
  by_cases hiR : i ∈ R
  · rcases Finset.mem_insert.mp hiR with rfl | hi_img
    · rw [hu_p0, sign_signRealPM]
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi_img
      rw [hu_q m, sign_signRealPM]
  · have hne_p0 : i ≠ p0 := fun h ↦ hiR (h ▸ Finset.mem_insert_self p0 _)
    have hnmem_q : i ∉ Set.range q := fun ⟨m, hm⟩ ↦
      hiR (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩))
    obtain ⟨hUi, hβ0_ne, hsg⟩ := hU_out i hne_p0 hnmem_q
    let c0 : ℝ := β0 i / t
    let cm : Fin d → ℝ := fun m ↦ (β i m * t - β0 i * y m) / t
    have hUi_exp : U i = c0 • U p0 + ∑ m : Fin d, cm m • U (q m) := by
      ext b
      rw [hUi, hU_p0]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hU_q]
      refine Fin.cases ?_ (fun m₀ ↦ ?_) b
      · have hsum0 : (∑ x : Fin d, cm x * (Pi.single x.succ (1 : ℝ) : Fin (d + 1) → ℝ) 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [Fin.succ_ne_zero]
        simp only [Fin.cons_zero, hsum0, add_zero, c0]
        exact (div_mul_cancel₀ _ (ne_of_gt ht)).symm
      · have hsumm : (∑ x : Fin d,
            cm x * (Pi.single x.succ (1 : ℝ) : Fin (d + 1) → ℝ) m₀.succ) = cm m₀ := by
          simp [Pi.single_apply, Fin.succ_inj]
        simp only [Fin.cons_succ, hsumm, c0, cm]
        field_simp [ne_of_gt ht]
        ring
    have hdot : u ⬝ᵥ U i =
        c0 * signRealPM (F p0) + ∑ m : Fin d, cm m * signRealPM (F (q m)) := by
      rw [hUi_exp, dotProduct_add, dotProduct_smul, hu_p0, dotProduct_sum, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [dotProduct_smul, hu_q m, smul_eq_mul]
    rw [hFout i hiR, hdot, hZ_out i hiR]
    symm
    let term : Fin (d + 1) → ℝ := Fin.cons (c0 * signRealPM (F p0))
      (fun m : Fin d ↦ cm m * signRealPM (F (q m)))
    have hsum_eq : (∑ a : Fin (d + 1), term a) =
        c0 * signRealPM (F p0) + ∑ m : Fin d, cm m * signRealPM (F (q m)) :=
      Fin.sum_univ_succ term
    rw [← hsum_eq]
    have hterm_sign : ∀ a : Fin (d + 1),
        term a = 0 ∨ SignType.sign (term a) = SignType.sign (β0 i) := fun a ↦ by
      refine Fin.cases ?_ (fun m ↦ ?_) a
      · rcases hFR p0 (Finset.mem_insert_self p0 _) with hFp | hF0
        · right
          dsimp only [term]
          rw [hFp, hZ_p0]
          simp [signRealPM, c0, sign_div_pos_pm _ t ht]
        · left; simp [term, hF0, signRealPM]
      · have hqm_mem : q m ∈ R :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ m))
        rcases hFR (q m) hqm_mem with hFq | hF0
        · right
          simp only [term, Fin.cons_succ]
          rw [hFq, hZ_q m, sign_mul, sign_signRealPM]
          have hcm_sg : SignType.sign (cm m) = -SignType.sign (β0 i * α m) := by
            dsimp only [cm]
            rw [sign_div_pos_pm _ t ht]
            exact hsg m
          rw [hcm_sg, sign_mul]
          have hsq : SignType.sign (α m) * SignType.sign (α m) = 1 :=
            sign_sq_eq_one (sign_ne_zero.mpr (hα_ne m))
          calc -(SignType.sign (β0 i) * SignType.sign (α m)) * (-SignType.sign (α m))
              = SignType.sign (β0 i) * (SignType.sign (α m) * SignType.sign (α m)) := by
                  rw [neg_mul_neg]; ac_rfl
            _ = SignType.sign (β0 i) := by rw [hsq, mul_one]
        · left; simp [term, hF0, signRealPM]
    have hterm_ne : ∃ a : Fin (d + 1), term a ≠ 0 := by
      obtain ⟨kR, hkR_mem, hkR_ne⟩ := hFne
      rcases Finset.mem_insert.mp hkR_mem with rfl | hkR_img
      · refine ⟨0, mul_ne_zero (div_ne_zero hβ0_ne (ne_of_gt ht)) ?_⟩
        exact fun h0 ↦ hkR_ne ((signRealPM_eq_zero_iff _).mp h0)
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hkR_img
        refine ⟨m.succ, mul_ne_zero ?_ ?_⟩
        · intro h0
          have hsg0 : SignType.sign (cm m) = 0 := by rw [h0, sign_zero]
          have hcm_sg : SignType.sign (cm m) = -SignType.sign (β0 i * α m) := by
            dsimp only [cm]
            rw [sign_div_pos_pm _ t ht]
            exact hsg m
          rw [hcm_sg] at hsg0
          have h1 : SignType.sign (β0 i * α m) = 0 := by
            simpa using congrArg (-·) hsg0
          exact mul_ne_zero hβ0_ne (hα_ne m) (sign_eq_zero_iff.mp h1)
        · exact fun h0 ↦ hkR_ne ((signRealPM_eq_zero_iff _).mp h0)
    exact sign_sum_of_same_sign Finset.univ (sign_ne_zero.mpr hβ0_ne)
      (fun a _ ↦ hterm_sign a) (let ⟨a, ha⟩ := hterm_ne; ⟨a, Finset.mem_univ a, ha⟩)

/-- Canonical-coordinate point mutation theorem: when `U₁, U₂ : Fin n → Fin (d + 1) → ℝ` agree in
sign on all `(d + 1)`-subsets other than `R = insert p0 (univ.image q)`, fix `q m` at
`Pi.single m.succ 1`, move `p0` across the `0`-th coordinate hyperplane (`t1 < 0 < t2`) with
affine coordinates having signs given by `α`, and satisfy the boundary determinant-sign conditions
for all `b ∉ R`, the transition `U₁ → U₂` is a single mutation on `R` of type
`(d - σ.card + 1, k)` where `k = ((univ \ R).filter fun b ↦ 0 < β0 b).card`. -/
theorem canonical_point_mutation {n d : ℕ} (U₁ U₂ : Fin n → Fin (d + 1) → ℝ)
    (q : Fin d ↪ Fin n) (p0 : Fin n) (hp0 : p0 ∉ Set.range q)
    (σ : Finset (Fin d)) (α : Fin d → ℝ)
    (hα_pos : ∀ a ∈ σ, 0 < α a) (hα_neg : ∀ a ∉ σ, α a < 0)
    (t1 t2 : ℝ) (ht1 : t1 < 0) (ht2 : 0 < t2) (y1 y2 : Fin d → ℝ)
    (hU1_p0 : U₁ p0 = Fin.cons t1 y1) (hU2_p0 : U₂ p0 = Fin.cons t2 y2)
    (hU1_q : ∀ m : Fin d, U₁ (q m) = Pi.single m.succ 1)
    (hU2_q : ∀ m : Fin d, U₂ (q m) = Pi.single m.succ 1)
    (β0 : Fin n → ℝ) (β : Fin n → Fin d → ℝ)
    (hU_out : ∀ b, b ≠ p0 → b ∉ Set.range q →
      U₁ b = Fin.cons (β0 b) (β b) ∧ U₂ b = Fin.cons (β0 b) (β b) ∧ β0 b ≠ 0 ∧
      ∀ a : Fin d,
        SignType.sign (β b a * t1 - β0 b * y1 a) = -SignType.sign (β0 b * α a) ∧
        SignType.sign (β b a * t2 - β0 b * y2 a) = -SignType.sign (β0 b * α a))
    (hgp1 : TauCeti.InGeneralPosition U₁) (hgp2 : TauCeti.InGeneralPosition U₂)
    (hother : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
      R' ≠ insert p0 (Finset.univ.image q) →
      SignType.sign (minorDet U₂ R' hR') = SignType.sign (minorDet U₁ R' hR')) :
    let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
    ∃ hR : R.card = d + 1,
      IsSingleMutation U₁ U₂ R hR ∧
      IsMutationOfType U₁ U₂ (d - σ.card + 1)
        ((Finset.univ \ R).filter fun b ↦ 0 < β0 b).card := by
  classical
  intro R
  have hp0_mem : p0 ∉ Finset.univ.image q := by simpa using hp0
  have hR : R.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hp0_mem, Finset.card_image_of_injective _ q.injective,
      Finset.card_fin]
  have hdet1 : minorDet U₁ R hR = t1 * canonicalPermDet q p0 R hR :=
    minorDet_canonical_pivot U₁ q p0 hp0 t1 y1 hU1_p0 hU1_q R hR rfl
  have hdet2 : minorDet U₂ R hR = t2 * canonicalPermDet q p0 R hR :=
    minorDet_canonical_pivot U₂ q p0 hp0 t2 y2 hU2_p0 hU2_q R hR rfl
  have hsm : IsSingleMutation U₁ U₂ R hR := by
    refine (isSingleMutation_def U₁ U₂ R hR).mpr ⟨hgp1, hgp2, ?_, hother⟩
    rw [hdet1, hdet2, sign_mul, sign_mul, sign_pos ht2, sign_neg ht1, one_mul]
    simp
  have hα_ne : ∀ a : Fin d, α a ≠ 0 := fun a ↦ by
    by_cases ha : a ∈ σ
    · exact ne_of_gt (hα_pos a ha)
    · exact ne_of_lt (hα_neg a ha)
  let Y : Fin n → SignType := fun i ↦
    if i = p0 then 1
    else if h : i ∈ Set.range q then -SignType.sign (α h.choose)
    else SignType.sign (β0 i)
  have hY_p0 : Y p0 = 1 := by simp [Y]
  have hY_q : ∀ m : Fin d, Y (q m) = -SignType.sign (α m) := fun m ↦ by
    have hne : q m ≠ p0 := fun h ↦ hp0 ⟨m, h⟩
    have hmem : q m ∈ Set.range q := ⟨m, rfl⟩
    simp only [Y, hne, ↓reduceIte, hmem, ↓reduceDIte, q.injective hmem.choose_spec]
  have hY_out : ∀ b, b ∉ R → Y b = SignType.sign (β0 b) := fun b hb ↦ by
    have hne : b ≠ p0 := fun h ↦ hb (h ▸ Finset.mem_insert_self p0 _)
    have hnmem : b ∉ Set.range q := fun ⟨m, hm⟩ ↦
      hb (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩))
    simp only [Y, hne, ↓reduceIte, hnmem, ↓reduceDIte]
  have hY0 : ∀ i : Fin n, Y i ≠ 0 := fun i ↦ by
    by_cases hp : i = p0
    · simp [Y, hp]
    · by_cases hq : i ∈ Set.range q
      · simp only [Y, hp, ↓reduceIte, hq, ↓reduceDIte]
        have hs : SignType.sign (α hq.choose) ≠ 0 := sign_ne_zero.mpr (hα_ne hq.choose)
        intro h0
        apply hs
        cases hsg : SignType.sign (α hq.choose) <;> simp_all
      · have hiR : i ∉ R := by
          simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
          exact ⟨hp, fun ⟨m, hm⟩ ↦ hq ⟨m, hm⟩⟩
        rw [hY_out i hiR]
        exact sign_ne_zero.mpr (hU_out i hp hq).2.2.1
  have hcell : IsMutationCell U₁ U₂ R Y := by
    refine (isMutationCell_def U₁ U₂ R Y).mpr ⟨hY0, ?_, fun F hFR hFne hFout ↦ ?_⟩
    · exact canonical_cell_half U₂ q p0 hp0 α hα_ne t2 ht2 y2 hU2_p0 hU2_q β0 β
        (fun b hbp0 hbq ↦ ⟨(hU_out b hbp0 hbq).2.1, (hU_out b hbp0 hbq).2.2.1,
          fun a ↦ ((hU_out b hbp0 hbq).2.2.2 a).2⟩)
        Y hY_p0 hY_q hY_out
    · let Dflip : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ ↦ 1))
      have hDflip_det : Dflip.det = -1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp
      let U₁' : Fin n → Fin (d + 1) → ℝ := fun i ↦ Dflip *ᵥ U₁ i
      have hU1'_p0 : U₁' p0 = Fin.cons (-t1) y1 := by
        simp only [U₁', hU1_p0]
        ext j
        refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Dflip, Matrix.mulVec_diagonal]
      have hU1'_q : ∀ m : Fin d, U₁' (q m) = Pi.single m.succ 1 := fun m ↦ by
        simp only [U₁', hU1_q m]
        ext j
        refine Fin.cases ?_ (fun a ↦ ?_) j <;>
          simp [Dflip, Matrix.mulVec_diagonal, Pi.single_apply, Fin.succ_inj]
      have hU1'_out : ∀ b, b ≠ p0 → b ∉ Set.range q →
          U₁' b = Fin.cons (-β0 b) (β b) ∧ (-β0 b) ≠ 0 ∧
          ∀ a : Fin d, SignType.sign (β b a * (-t1) - (-β0 b) * y1 a) =
            -SignType.sign ((-β0 b) * α a) := fun b hbp0 hbq ↦ by
        obtain ⟨hUb, _, hβ0, hsg⟩ := hU_out b hbp0 hbq
        refine ⟨?_, neg_ne_zero.mpr hβ0, fun a ↦ ?_⟩
        · simp only [U₁', hUb]
          ext j
          refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Dflip, Matrix.mulVec_diagonal]
        · have heq1 : β b a * (-t1) - (-β0 b) * y1 a = -(β b a * t1 - β0 b * y1 a) := by ring
          have heq2 : (-β0 b) * α a = -(β0 b * α a) := by ring
          rw [heq1, heq2, sign_neg_real_pm, sign_neg_real_pm, (hsg a).1]
      let Z₁ : Fin n → SignType := -flipOn R Y
      have hZ1_p0 : Z₁ p0 = 1 := by simp [Z₁, R, hY_p0]
      have hZ1_q : ∀ m : Fin d, Z₁ (q m) = -SignType.sign (α m) := fun m ↦ by
        have hmR : q m ∈ R :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ m))
        simp [Z₁, hmR, hY_q m]
      have hZ1_out : ∀ b, b ∉ R → Z₁ b = SignType.sign (-β0 b) := fun b hb ↦ by
        simp [Z₁, hb, hY_out b hb, sign_neg_real_pm]
      have hnegF_mem : -F ∈ dissectionPatterns U₁' := by
        refine canonical_cell_half U₁' q p0 hp0 α hα_ne (-t1) (by linarith) y1 hU1'_p0 hU1'_q
          (fun b ↦ -β0 b) β hU1'_out Z₁ hZ1_p0 hZ1_q hZ1_out (-F) (fun i hi ↦ ?_) ?_
          (fun i hi ↦ ?_)
        · rcases hFR i hi with h1 | h0
          · left
            have hiR : i ∈ R := hi
            simp [Z₁, flipOn_apply, hiR, h1]
          · right; simp [h0]
        · obtain ⟨i, hiR, hine⟩ := hFne
          exact ⟨i, hiR, fun h0 ↦ hine (by simpa using congrArg (-·) h0)⟩
        · have hiR : i ∉ R := hi
          simp [Z₁, flipOn_apply, hiR, hFout i hiR]
      rw [← neg_mem_dissectionPatterns_iff U₁ F,
        ← dissectionPatterns_mulVec U₁ Dflip (by simp [hDflip_det])]
      exact hnegF_mem
  refine ⟨hR, hsm, ?_⟩
  rw [isMutationOfType_def]
  have hj_card : d - σ.card + 1 = (R.filter fun i ↦ (-Y) i = -1).card := by
    have hflt : (R.filter fun i ↦ (-Y) i = -1) =
        insert p0 ((Finset.univ \ σ).image q) := by
      ext i
      simp only [Finset.mem_filter, Pi.neg_apply, Finset.mem_insert, Finset.mem_image,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiR, hneg⟩
        rcases Finset.mem_insert.mp hiR with rfl | hi_img
        · exact Or.inl rfl
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi_img
          right
          refine ⟨m, fun hmσ ↦ ?_, rfl⟩
          rw [hY_q m, neg_neg, sign_pos (hα_pos m hmσ)] at hneg
          revert hneg; decide
      · rintro (rfl | ⟨m, hmσ, rfl⟩)
        · exact ⟨Finset.mem_insert_self _ _, by simp [hY_p0]⟩
        · refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ m)), ?_⟩
          rw [hY_q m, neg_neg, sign_neg (hα_neg m hmσ)]
    rw [hflt, Finset.card_insert_of_notMem (fun h ↦ by
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp h
      exact hp0 ⟨m, hm⟩), Finset.card_image_of_injective _ q.injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ, Fintype.card_fin]
  have hk_flt : ((Finset.univ \ R).filter fun b ↦ 0 < β0 b) = Rᶜ.filter fun i ↦ (-Y) i = -1 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Pi.neg_apply]
    constructor
    · rintro ⟨hbR, hb_pos⟩
      refine ⟨hbR, ?_⟩
      rw [hY_out b hbR, sign_pos hb_pos]
    · rintro ⟨hbR, hneg⟩
      rw [hY_out b hbR] at hneg
      refine ⟨hbR, ?_⟩
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with hb0 | hb_neg
      · have hne : b ≠ p0 := fun h ↦ hbR (h ▸ Finset.mem_insert_self _ _)
        have hnq : b ∉ Set.range q := fun ⟨m, hm⟩ ↦
          hbR (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩))
        exact (hU_out b hne hnq).2.2.1 hb0
      · rw [sign_neg hb_neg] at hneg
        revert hneg; decide
  exact ⟨R, hR, -Y, hsm, hcell.neg, hj_card, congrArg Finset.card hk_flt⟩

end CanonicalPointMutations

end Papers.arxiv_2504_07752
