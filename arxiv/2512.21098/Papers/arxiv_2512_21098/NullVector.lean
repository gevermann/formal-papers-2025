/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21098.StrikingOut

/-!
# Column-Intersecting Cobases and Common Row Relations at Minimal Codimension

Formalization of Lemma `lem:ALSDetNKZeroDimKThenExistVec` (Section 7, lines 1481–1724) of
Alexander Guterman and Andrey Yurkov, *Linear varieties and matroids with applications to the
Cullis' determinant* (`arXiv:2512.21098`,
`LinearSpacesCullistoArXiV.tex`).

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* `cobase_inter_col_nonempty_of_affineCodim_eq`: property **P1** — for
  `k + 2 ≤ n`, every cobase of `matrixMatroid K` intersects every column when `affineCodim K = k`
  and `cullisDet` vanishes on `K`.
* `exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq`: property **P2** — under the
  same hypotheses, all matrices in `K` share a common nonzero left nullvector `z : Fin n → F`
  (`z ᵥ* X = 0`).
* `cobase_inter_col_nonempty_and_exists_vecMul_eq_zero`: combined formulation of
  **P1** and **P2** matching `lem:ALSDetNKZeroDimKThenExistVec`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Section `\label{sec:linvarsann}`
(lines 1481–1724):
* Lemma `\label{lem:ALSDetNKZeroDimKThenExistVec}`:
  `cobase_inter_col_nonempty_of_affineCodim_eq` (**P1**),
  `exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq` (**P2**), and
  `cobase_inter_col_nonempty_and_exists_vecMul_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule Matroid
open scoped Affine Matrix Matroid


section NullVector

variable {F : Type*} [Field F]

private def CobaseMeetsAllCols {n k : ℕ}
    (K : AffineSubspace F (Matrix (Fin n) (Fin k) F)) : Prop :=
  ∀ Bstar, (matrixMatroid K)✶.IsBase Bstar →
    ∀ j : Fin k, ¬ Disjoint Bstar ((Set.univ : Set (Fin n)) ×ˢ {j})

private def ExistsLeftNullVec {n k : ℕ}
    (K : AffineSubspace F (Matrix (Fin n) (Fin k) F)) : Prop :=
  ∃ z : Fin n → F, z ≠ 0 ∧ ∀ X ∈ K, z ᵥ* X = 0

private lemma isBase_of_indep_of_ncard_eq_rank {α : Type*} {M : Matroid α} [M.Finite]
    {I : Set α} (hI : M.Indep I) (hcard : I.ncard = M.rank) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBfin : B.Finite := M.set_finite B hB.subset_ground
  have hBcard : B.ncard = I.ncard := hB.ncard_eq_rank.trans hcard.symm
  exact (Set.eq_of_subset_of_ncard_le hIB hBcard.le hBfin) ▸ hB

private lemma isReduced_of_identity_on_range {m p : ℕ}
    {A : Matrix (Fin p) (Fin m × Fin p) F} {row : Fin p → Fin m}
    (hA : ∀ i j : Fin p, A i (row j, j) = if i = j then 1 else 0) :
    IsReducedForCobasis A (Set.range (fun j : Fin p ↦ (row j, j))) := by
  let B : Set (Fin m × Fin p) := Set.range (fun j : Fin p ↦ (row j, j))
  let σ : Fin p ≃ B :=
    { toFun := fun j ↦ ⟨(row j, j), j, rfl⟩
      invFun := fun y ↦ y.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (by
        obtain ⟨j, hj⟩ := y.2
        have h2 : j = y.1.2 := congrArg Prod.snd hj
        subst h2
        exact hj) }
  have hσ : ∀ i j : Fin p, A i (σ j) = if i = j then 1 else 0 := fun i j ↦ hA i j
  have hrow_li : LinearIndependent F A.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc (row i, i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i (fun r _ hri ↦ by rw [hA r i, ite_eq_right hri, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim), hA i i, ite_eq_left rfl, mul_one] at hi
    exact hi
  exact ⟨hrow_li.rank_matrix, σ, hσ⟩

private lemma isReduced_rowRelationMatrix {m : ℕ} {z : Fin m → F} {i₀ : Fin m}
    (hz : z i₀ = 1) (p : ℕ) :
    let A : Matrix (Fin p) (Fin m × Fin p) F :=
      Matrix.of fun r q ↦ if q.2 = r then z q.1 else 0
    IsReducedForCobasis A (Set.range (fun j : Fin p ↦ (i₀, j))) := by
  intro A
  refine isReduced_of_identity_on_range fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [A, hz]
  · simp [A, hij, Ne.symm hij]

private lemma isCobase_singleton_altRowSumZeroSubmodule {m : ℕ} (hm : 1 ≤ m) (r₀ : Fin m) :
    (matrixMatroid ((altRowSumZeroSubmodule m 1 F :
        Submodule F (Matrix (Fin m) (Fin 1) F)) :
        AffineSubspace F (Matrix (Fin m) (Fin 1) F)))✶.IsBase {(r₀, 0)} := by
  have _ : NeZero m := ⟨by omega⟩
  let S : Submodule F (Matrix (Fin m) (Fin 1) F) := altRowSumZeroSubmodule m 1 F
  let e := prodFunLinearEquiv (Fin m) (Fin 1) F
  let z : Fin m → F := fun r ↦ (-1 : F) ^ (r₀ : ℕ) * (-1 : F) ^ (r : ℕ)
  have hz : z r₀ = 1 := by
    dsimp [z]; rw [← pow_add, ← two_mul, pow_mul]; simp
  let A : Matrix (Fin 1) (Fin m × Fin 1) F :=
    Matrix.of fun r q ↦ if q.2 = r then z q.1 else 0
  have hS_eq : (S : AffineSubspace F (Matrix (Fin m) (Fin 1) F)).map e.toAffineMap =
      solAffineSubspace A 0 := by
    ext f
    simp only [AffineSubspace.mem_map, Submodule.mem_toAffineSubspace,
      mem_solAffineSubspace_iff, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, rfl⟩
      rw [mem_altRowSumZeroSubmodule_iff] at hX
      ext u
      rw [Fin.eq_zero u]
      change (∑ p : Fin m × Fin 1, A 0 p * X p.1 p.2) = 0
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin m, (∑ j : Fin 1, A 0 (i, j) * X i j) =
          (-1 : F) ^ (r₀ : ℕ) * ((-1 : F) ^ (i : ℕ) * X i 0) := fun i ↦ by
        rw [Finset.univ_unique, Finset.sum_singleton]
        change A 0 (i, 0) * X i 0 = _
        simp only [A, Matrix.of_apply, ↓reduceIte, z, mul_assoc]
      simp_rw [h1, ← Finset.mul_sum]
      have h0 := congrFun hX 0
      rw [altRowSum_apply, Pi.zero_apply] at h0
      rw [h0, mul_zero]
    · intro hf
      refine ⟨e.symm f, ?_, by simp⟩
      rw [mem_altRowSumZeroSubmodule_iff]
      ext c
      rw [Fin.eq_zero c, altRowSum_apply, Pi.zero_apply]
      have h0 := congrFun hf 0
      change (∑ p : Fin m × Fin 1, A 0 p * f p) = 0 at h0
      rw [Fintype.sum_prod_type] at h0
      have h1 : ∀ i : Fin m, (∑ j : Fin 1, A 0 (i, j) * f (i, j)) =
          (-1 : F) ^ (r₀ : ℕ) * ((-1 : F) ^ (i : ℕ) * f (i, 0)) := fun i ↦ by
        rw [Finset.univ_unique, Finset.sum_singleton]
        change A 0 (i, 0) * f (i, 0) = _
        simp only [A, Matrix.of_apply, ↓reduceIte, z, mul_assoc]
      simp_rw [h1, ← Finset.mul_sum] at h0
      have hpow : (-1 : F) ^ (r₀ : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      simpa [e] using (mul_eq_zero.mp h0).resolve_left hpow
  have hred : IsReducedForCobasis A (Set.range (fun j : Fin 1 ↦ (r₀, j))) :=
    isReduced_rowRelationMatrix hz 1
  have hrange : Set.range (fun j : Fin 1 ↦ (r₀, j)) = {(r₀, 0)} := by
    ext ⟨r, j⟩; rw [Fin.eq_zero j]; simp [eq_comm]
  rw [hrange] at hred
  rw [matrixMatroid_def, hS_eq]
  exact hred.isCobase_realizedMatroid ⟨0, by simp⟩

private lemma strikeVariety_fin_two_cobase_pair {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {K : AffineSubspace F (Matrix (Fin (m + 1)) (Fin 2) F)}
    (hne : (K : Set (Matrix (Fin (m + 1)) (Fin 2) F)).Nonempty)
    (hcod : affineCodim K = 2) (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin (m + 1) × Fin 2)} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (m + 1))) ×ˢ {0}))
    {i' : Fin (m + 1)} (hi' : (i', (1 : Fin 2)) ∈ Bstar) :
    (matrixMatroid K)✶.IsBase {(i', (1 : Fin 2)), (i'.succAbove (0 : Fin m), (1 : Fin 2))} := by
  let c : Fin (m + 1) → F := fun i ↦ if i = i' then 1 else 0
  let K' := strikeVariety K i' 0 c
  have hK'ne : (K' : Set (Matrix (Fin m) (Fin 1) F)).Nonempty :=
    strikeVariety_nonempty hne hBstar i' hdj c
  have hK'det : ∀ X' ∈ K', X'.cullisDet = 0 :=
    strikeVariety_forall_cullisDet_eq_zero hdet i' 0
  have hmem_row : (i', (1 : Fin 2)) ∈ Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin 2))) :=
    ⟨hi', Set.mem_singleton i', Set.mem_univ 1⟩
  have h1 : 1 ≤ (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin 2)))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(i', 1), hmem_row⟩
  have hK'cod_le : affineCodim K' ≤ 1 := by
    have hle := strikeVariety_affineCodim_le_sub hne hBstar i' hdj c
    dsimp only [K']; omega
  have hK'cod_ge : 1 ≤ affineCodim K' :=
    affineCodim_ge_of_forall_cullisDet_eq_zero (by omega) K' hK'ne hK'det
  have hK'cod : affineCodim K' = 1 := le_antisymm hK'cod_le hK'cod_ge
  let S : Submodule F (Matrix (Fin m) (Fin 1) F) := altRowSumZeroSubmodule m 1 F
  have hle_S : K' ≤ (S : AffineSubspace F (Matrix (Fin m) (Fin 1) F)) := by
    intro X' hX'
    rw [Submodule.mem_toAffineSubspace, mem_altRowSumZeroSubmodule_iff]
    ext j
    rw [Fin.eq_zero j, altRowSum_apply, Pi.zero_apply, ← Matrix.cullisDet_one_col]
    exact hK'det X' hX'
  have hK'_eq : K' = (S : AffineSubspace F (Matrix (Fin m) (Fin 1) F)) :=
    eq_of_le_of_affineCodim_eq hK'ne hle_S
      (hK'cod.trans (affineCodim_altRowSumZeroSubmodule (by omega : 1 ≤ m) F).symm)
  have hB' : (matrixMatroid K')✶.IsBase {((0 : Fin m), (0 : Fin 1))} := by
    rw [hK'_eq]
    exact isCobase_singleton_altRowSumZeroSubmodule (by omega) 0
  have hcoind := strikeVariety_coindep_lift hne hBstar i' hdj c hB'
  have hsub_one : Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin 2))) = {(i', (1 : Fin 2))} := by
    ext ⟨r, j⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨hB, rfl⟩
      refine ⟨rfl, ?_⟩
      fin_cases j
      · exact absurd ⟨Set.mem_univ r, Set.mem_singleton 0⟩ (Set.disjoint_left.mp hdj hB)
      · rfl
    · rintro ⟨rfl, rfl⟩
      exact ⟨hi', rfl⟩
  have himg : cullisIns i' (0 : Fin 2) '' {((0 : Fin m), (0 : Fin 1))} =
      {(i'.succAbove 0, (1 : Fin 2))} := by
    ext p
    simp [cullisIns_apply]
  rw [hsub_one, himg] at hcoind
  have hpair_eq : (({(i', (1 : Fin 2))} : Set (Fin (m + 1) × Fin 2)) ∪
      {(i'.succAbove (0 : Fin m), (1 : Fin 2))}) =
      {(i', (1 : Fin 2)), (i'.succAbove (0 : Fin m), (1 : Fin 2))} := by
    ext x; simp [or_comm]
  rw [hpair_eq] at hcoind
  have hne_pair : i'.succAbove (0 : Fin m) ≠ i' := i'.succAbove_ne 0
  have hcard : ({(i', (1 : Fin 2)), (i'.succAbove (0 : Fin m), (1 : Fin 2))} :
      Set (Fin (m + 1) × Fin 2)).ncard = (matrixMatroid K)✶.rank := by
    rw [Set.ncard_pair (by intro h; exact hne_pair (congrArg Prod.fst h).symm),
      dual_matrixMatroid_rank_eq_affineCodim K, hcod]
  exact isBase_of_indep_of_ncard_eq_rank hcoind hcard

private lemma cullisDet_one_col_succAbove_fin_three {m : ℕ} (hm : 3 ≤ m)
    (X : Matrix (Fin (m + 1)) (Fin 2) F)
    (hge4 : ∀ i : Fin (m + 1), 4 ≤ i.1 → X i 1 = 0)
    (i : Fin (m + 1)) (hi4 : i.1 < 4) :
    (X.submatrix i.succAbove (0 : Fin 2).succAbove).cullisDet =
      X (i.succAbove ⟨0, by omega⟩) 1 - X (i.succAbove ⟨1, by omega⟩) 1 +
        X (i.succAbove ⟨2, by omega⟩) 1 := by
  rw [Matrix.cullisDet_one_col]
  let r0 : Fin m := ⟨0, by omega⟩
  let r1 : Fin m := ⟨1, by omega⟩
  let r2 : Fin m := ⟨2, by omega⟩
  have hcol1 : (0 : Fin 2).succAbove 0 = 1 := rfl
  rw [← Finset.sum_subset (Finset.subset_univ {r0, r1, r2})]
  · rw [Finset.sum_insert (by simp [r0, r1, r2, Fin.ext_iff]),
      Finset.sum_insert (by simp [r1, r2, Fin.ext_iff]),
      Finset.sum_singleton]
    simp only [r0, r1, r2, Matrix.submatrix_apply, hcol1]
    norm_num
    ring
  · intro r _ hr
    simp only [r0, r1, r2, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hr
    have hr3 : 3 ≤ r.1 := by omega
    have hnot : ¬ r.castSucc < i := by
      rw [Fin.lt_def]; exact not_lt.mpr (by simp; omega)
    have hsucc := Fin.succAbove_of_le_castSucc i r (not_lt.mp hnot)
    have hir : 4 ≤ (i.succAbove r).1 := by rw [hsucc]; simp; omega
    rw [Matrix.submatrix_apply, hcol1, hge4 _ hir, mul_zero]

private lemma not_disjoint_col_zero_fin_two {n : ℕ} (hn : 4 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin 2) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin 2) F)).Nonempty)
    (hcod : affineCodim K = 2) (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin n × Fin 2)} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin n)) ×ˢ {0})) : False := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm3 : 3 ≤ m := by omega
  have _ : NeZero m := ⟨by omega⟩
  have hBne : Bstar.Nonempty := by
    refine (Set.ncard_pos (Set.toFinite Bstar)).mp ?_
    rw [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K, hcod]
    omega
  have hstep1 : ∃ B1 : Set (Fin (m + 1) × Fin 2),
      (matrixMatroid K)✶.IsBase B1 ∧
      Disjoint B1 ((Set.univ : Set (Fin (m + 1))) ×ˢ {0}) ∧
      ((0 : Fin (m + 1)), (1 : Fin 2)) ∈ B1 := by
    by_cases h01 : ((0 : Fin (m + 1)), (1 : Fin 2)) ∈ Bstar
    · exact ⟨Bstar, hBstar, hdj, h01⟩
    · obtain ⟨⟨i', j₀⟩, hij⟩ := hBne
      have hj₀ : j₀ = 1 := by
        fin_cases j₀
        · exact absurd ⟨Set.mem_univ i', Set.mem_singleton 0⟩ (Set.disjoint_left.mp hdj hij)
        · rfl
      subst hj₀
      have hi'0 : i' ≠ 0 := fun h ↦ h01 (h ▸ hij)
      have hB1 := strikeVariety_fin_two_cobase_pair hm3 hne hcod hdet hBstar hdj hij
      have hsucc0 : i'.succAbove (0 : Fin m) = 0 := by
        have hlt : (0 : Fin m).castSucc < i' := by
          rw [Fin.lt_def]
          exact Nat.pos_of_ne_zero fun h ↦ hi'0 (Fin.ext h)
        rw [Fin.succAbove_of_castSucc_lt i' _ hlt]
        rfl
      have hdj1 : Disjoint {(i', (1 : Fin 2)), (i'.succAbove (0 : Fin m), (1 : Fin 2))}
          ((Set.univ : Set (Fin (m + 1))) ×ˢ {0}) := by
        rw [Set.disjoint_left]
        rintro p (rfl | rfl) ⟨_, hp⟩ <;> simp at hp
      exact ⟨_, hB1, hdj1, Or.inr (by simp [hsucc0])⟩
  obtain ⟨B1, hB1, hdj1, h01_mem⟩ := hstep1
  have hBC := strikeVariety_fin_two_cobase_pair hm3 hne hcod hdet hB1 hdj1 h01_mem
  have hsucc1 : (0 : Fin (m + 1)).succAbove (0 : Fin m) = ⟨1, by omega⟩ := by
    rw [Fin.succAbove_of_le_castSucc 0 _ (Fin.zero_le _)]
    rfl
  rw [hsucc1] at hBC
  let I : Set (Fin (m + 1) × Fin 2) :=
    Set.univ \ {((0 : Fin (m + 1)), (1 : Fin 2)), (⟨1, by omega⟩, (1 : Fin 2)),
      (⟨3, by omega⟩, (1 : Fin 2))}
  have hI_indep : (matrixMatroid K).Indep I := by
    refine hBC.compl_isBase_of_dual.indep.subset ?_
    rintro p ⟨hpU, hp3⟩
    exact ⟨hpU, fun hpBC ↦ hp3 (hpBC.elim Or.inl fun h ↦ Or.inr (Or.inl h))⟩
  let f : I → F := fun p ↦
    if p.1.2 = 0 then
      if p.1.1.1 = 0 then 1
      else if p.1.1.1 = 1 then 1
      else if p.1.1.1 = 3 then -1
      else 0
    else
      if p.1.1.1 = 2 then 1 else 0
  obtain ⟨X, hXK, hXf⟩ := (matrixMatroid_indep_iff_forall_exists_eqOn hne I).mp hI_indep f
  have hXval : ∀ (p : Fin (m + 1) × Fin 2) (hp : p ∈ I), X p.1 p.2 = f ⟨p, hp⟩ :=
    fun p hp ↦ hXf ⟨p, hp⟩
  have hmem_col0 : ∀ i : Fin (m + 1), (i, (0 : Fin 2)) ∈ I := fun i ↦ by
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (h | h | h) <;> exact Fin.zero_ne_one (congrArg Prod.snd h)
  have h00 : X 0 0 = 1 := by
    have h := hXval (0, 0) (hmem_col0 0)
    simpa [f] using h
  have h10 : X ⟨1, by omega⟩ 0 = 1 := by
    have h := hXval (⟨1, by omega⟩, 0) (hmem_col0 _)
    simpa [f] using h
  have h20 : X ⟨2, by omega⟩ 0 = 0 := by
    have h := hXval (⟨2, by omega⟩, 0) (hmem_col0 _)
    simpa [f] using h
  have h30 : X ⟨3, by omega⟩ 0 = -1 := by
    have h := hXval (⟨3, by omega⟩, 0) (hmem_col0 _)
    simpa [f] using h
  have h21 : X ⟨2, by omega⟩ 1 = 1 := by
    have hp : ((⟨2, by omega⟩ : Fin (m + 1)), (1 : Fin 2)) ∈ I := by
      refine ⟨Set.mem_univ _, ?_⟩
      rintro (h | h | h)
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h; simp at hv
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h; simp at hv
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h; simp at hv
    have h := hXval _ hp
    simpa [f] using h
  have hge4_col0 : ∀ i : Fin (m + 1), 4 ≤ i.1 → X i 0 = 0 := fun i hi ↦ by
    have h := hXval (i, 0) (hmem_col0 i)
    simp only [f, ↓reduceIte] at h
    rw [h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hge4_col1 : ∀ i : Fin (m + 1), 4 ≤ i.1 → X i 1 = 0 := fun i hi ↦ by
    have hp : (i, (1 : Fin 2)) ∈ I := by
      refine ⟨Set.mem_univ _, ?_⟩
      rintro (h | h | h)
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h
        change i.1 = 0 at hv; omega
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h
        change i.1 = 1 at hv; omega
      · have hv := congrArg (fun q : Fin (m + 1) × Fin 2 ↦ q.1.1) h
        change i.1 = 3 at hv; omega
    have h := hXval (i, 1) hp
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    dsimp only [f] at h
    rw [ite_eq_right h10_ne, ite_eq_right (by omega)] at h
    exact h
  have hdet0 : X.cullisDet = 0 := hdet X hXK
  rw [Matrix.cullisDet_eq_laplace_col X 0] at hdet0
  let i0 : Fin (m + 1) := 0
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let i2 : Fin (m + 1) := ⟨2, by omega⟩
  let i3 : Fin (m + 1) := ⟨3, by omega⟩
  have hkill : ∀ i : Fin (m + 1), i ∉ ({i0, i1, i3} : Finset (Fin (m + 1))) →
      (-1 : F) ^ ((i : ℕ) + ((0 : Fin 2) : ℕ)) * X i 0 *
        (X.submatrix i.succAbove (0 : Fin 2).succAbove).cullisDet = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi0' : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1' : i.1 ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
    have hi3' : i.1 ≠ 3 := fun h ↦ hi.2.2 (Fin.ext h)
    by_cases hi2 : i = i2
    · subst hi2; rw [h20, mul_zero, zero_mul]
    · have hi2' : i.1 ≠ 2 := fun h ↦ hi2 (Fin.ext h)
      have hi4 : 4 ≤ i.1 := by omega
      rw [hge4_col0 i hi4, mul_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ {i0, i1, i3}) (fun i _ hi ↦ hkill i hi)] at hdet0
  rw [Finset.sum_insert (by simp [i0, i1, i3, Fin.ext_iff]),
    Finset.sum_insert (by simp [i1, i3, Fin.ext_iff]), Finset.sum_singleton] at hdet0
  have hs0 := cullisDet_one_col_succAbove_fin_three hm3 X hge4_col1 i0 (by simp [i0])
  have hs1 := cullisDet_one_col_succAbove_fin_three hm3 X hge4_col1 i1 (by simp [i1])
  have hs3 := cullisDet_one_col_succAbove_fin_three hm3 X hge4_col1 i3 (by simp [i3])
  rw [hs0, hs1, hs3] at hdet0
  have ha0 : i0.succAbove ⟨0, by omega⟩ = i1 := by
    rw [Fin.succAbove_of_le_castSucc i0 _ (Fin.zero_le _)]; rfl
  have ha1 : i0.succAbove ⟨1, by omega⟩ = i2 := by
    rw [Fin.succAbove_of_le_castSucc i0 _ (Fin.zero_le _)]; rfl
  have ha2 : i0.succAbove ⟨2, by omega⟩ = i3 := by
    rw [Fin.succAbove_of_le_castSucc i0 _ (Fin.zero_le _)]; rfl
  have hb0 : i1.succAbove ⟨0, by omega⟩ = i0 := by
    rw [Fin.succAbove_of_castSucc_lt i1 _ (by simp [i1, Fin.lt_def])]; rfl
  have hb1 : i1.succAbove ⟨1, by omega⟩ = i2 := by
    rw [Fin.succAbove_of_le_castSucc i1 _ (by simp [i1])]; rfl
  have hb2 : i1.succAbove ⟨2, by omega⟩ = i3 := by
    rw [Fin.succAbove_of_le_castSucc i1 _ (by simp [i1, Fin.le_def])]; rfl
  have hc0 : i3.succAbove ⟨0, by omega⟩ = i0 := by
    rw [Fin.succAbove_of_castSucc_lt i3 _ (by simp [i3, Fin.lt_def])]; rfl
  have hc1 : i3.succAbove ⟨1, by omega⟩ = i1 := by
    rw [Fin.succAbove_of_castSucc_lt i3 _ (by simp [i3, Fin.lt_def])]; rfl
  have hc2 : i3.succAbove ⟨2, by omega⟩ = i2 := by
    rw [Fin.succAbove_of_castSucc_lt i3 _ (by simp [i3, Fin.lt_def])]; rfl
  rw [ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2] at hdet0
  have hx0 : X i0 0 = 1 := h00
  have hx1 : X i1 0 = 1 := h10
  have hx3 : X i3 0 = -1 := h30
  rw [hx0, hx1, hx3] at hdet0
  simp only [i0, i1, i3, Fin.val_zero, add_zero, pow_zero, one_mul, pow_one, mul_one] at hdet0
  have h1eq : X i2 1 = 0 := by
    calc
      X i2 1 =
          (X ⟨1, by omega⟩ 1 - X i2 1 + X ⟨3, by omega⟩ 1) +
          ((-1 : F) * (X 0 1 - X i2 1 + X ⟨3, by omega⟩ 1) +
            (-1 : F) ^ 3 * (-1 : F) * (X 0 1 - X ⟨1, by omega⟩ 1 + X i2 1)) := by
        norm_num; ring
      _ = 0 := hdet0
  exact one_ne_zero (h21.symm.trans h1eq)

private lemma cobaseMeetsAllCols_fin_two {n : ℕ} (hn : 4 ≤ n)
    (K : AffineSubspace F (Matrix (Fin n) (Fin 2) F))
    (hne : (K : Set (Matrix (Fin n) (Fin 2) F)).Nonempty)
    (hcod : affineCodim K = 2) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    CobaseMeetsAllCols K := by
  intro Bstar hBstar j hdj
  fin_cases j
  · exact not_disjoint_col_zero_fin_two hn hne hcod hdet hBstar hdj
  · let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let T : Matrix (Fin n) (Fin 2) F ≃ₗ[F] Matrix (Fin n) (Fin 2) F :=
      { toFun := fun X ↦ X.submatrix id sw
        invFun := fun Y ↦ Y.submatrix id sw
        left_inv := fun X ↦ by ext i c; simp [sw]
        right_inv := fun Y ↦ by ext i c; simp [sw]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let K' := K.map T.toAffineMap
    have hK'ne : (K' : Set (Matrix (Fin n) (Fin 2) F)).Nonempty :=
      nonempty_map_toAffineMap K T.toLinearMap hne
    have hK'cod : affineCodim K' = 2 := by
      have hdir : K'.direction = K.direction.map T.toLinearMap :=
        direction_map_linearMap K T.toLinearMap
      rw [affineCodim_def, hdir,
        (Submodule.equivMapOfInjective T.toLinearMap T.injective K.direction).finrank_eq.symm]
      exact hcod
    have hK'det : ∀ Y ∈ K', Y.cullisDet = 0 := by
      rintro _ ⟨X, hXK, rfl⟩
      change (X.submatrix id sw).cullisDet = 0
      rw [Matrix.cullisDet_swap_cols (by decide : (0 : Fin 2) ≠ 1), hdet X hXK, neg_zero]
    let perm : Fin n × Fin 2 ≃ Fin n × Fin 2 := Equiv.prodCongr (Equiv.refl _) sw
    let B' : Set (Fin n × Fin 2) := perm '' Bstar
    have hB' : (matrixMatroid K')✶.IsBase B' := by
      let g : (matrixMatroid K).E ≃ (matrixMatroid K').E := perm.subtypeEquiv (fun _ ↦ by simp)
      have hg_val : ∀ x : (matrixMatroid K).E, (g x : Fin n × Fin 2) = perm x.1 := fun _ ↦ rfl
      let hiso : (matrixMatroid K).Iso (matrixMatroid K') := Matroid.Iso.ofForallIndep g fun J ↦ by
        have h_eq : ((↑) '' (g '' J) : Set (Fin n × Fin 2)) = perm '' ((↑) '' J) := by
          ext p
          simp only [Set.mem_image]
          exact ⟨fun ⟨_, ⟨x, hxJ, rfl⟩, hgp⟩ ↦ ⟨x.1, ⟨x, hxJ, rfl⟩, (hg_val x).symm.trans hgp⟩,
            fun ⟨_, ⟨x, hxJ, rfl⟩, hxp⟩ ↦ ⟨g x, ⟨x, hxJ, rfl⟩, (hg_val x).trans hxp⟩⟩
        rw [h_eq, matrixMatroid_indep_iff_forall_exists_eqOn hne,
          matrixMatroid_indep_iff_forall_exists_eqOn hK'ne]
        refine ⟨fun hall c ↦ ?_, fun hall c ↦ ?_⟩
        · obtain ⟨X, hXK, hXc⟩ := hall fun p ↦ c ⟨perm p.1, ⟨p.1, p.2, rfl⟩⟩
          refine ⟨T X, ⟨X, hXK, rfl⟩, ?_⟩
          rintro ⟨_, ⟨p, hp, rfl⟩⟩
          change (X.submatrix id sw) p.1 (sw p.2) = _
          simp [sw, hXc ⟨p, hp⟩]
        · obtain ⟨_, ⟨X, hXK, rfl⟩, hXc⟩ := hall fun q ↦
            c ⟨perm.symm q.1, by obtain ⟨p, hp, hqp⟩ := q.2; rw [← hqp]; simpa using hp⟩
          refine ⟨X, hXK, fun p ↦ ?_⟩
          have hp' := hXc ⟨perm p.1, ⟨p.1, p.2, rfl⟩⟩
          change X p.1.1 (sw (sw p.1.2)) = _ at hp'
          rw [Equiv.swap_apply_self] at hp'
          exact hp'.trans (congrArg c (Subtype.ext (perm.symm_apply_apply p.1)))
      have hiso_val : ∀ x : (matrixMatroid K).E, (hiso.toEquiv x : Fin n × Fin 2) = perm x.1 :=
        fun _ ↦ rfl
      have hB'' := (hiso.dual.isBase_image_iff (B := Bstar) (by simp)).mpr hBstar
      have himg : hiso.dual.image Bstar = B' := by
        rw [Matroid.Iso.dual_image, Matroid.Iso.image_def]
        ext p
        simp only [Set.mem_image, Set.mem_preimage, B']
        exact ⟨fun ⟨_, ⟨x, hxB, rfl⟩, hxp⟩ ↦ ⟨x.1, hxB, (hiso_val x).symm.trans hxp⟩,
          fun ⟨a, haB, hap⟩ ↦ ⟨_, ⟨⟨a, Set.mem_univ a⟩, haB, rfl⟩,
            (hiso_val ⟨a, Set.mem_univ a⟩).trans hap⟩⟩
      rwa [himg] at hB''
    have hdj' : Disjoint B' ((Set.univ : Set (Fin n)) ×ˢ {0}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨r, c⟩, hrc, rfl⟩ ⟨_, hc⟩
      have hc1 : c = 1 := by
        have hsw : sw c = 0 := Set.mem_singleton_iff.mp hc
        fin_cases c <;> simp_all [sw]
      exact Set.disjoint_left.mp hdj hrc ⟨Set.mem_univ r, Set.mem_singleton_iff.mpr hc1⟩
    exact not_disjoint_col_zero_fin_two hn hK'ne hK'cod hK'det hB' hdj'

private lemma cobaseMeetsAllCols_succ_of_existsLeftNullVec {n m : ℕ} (hnm : m + 5 ≤ n)
    (hIH : ∀ K' : AffineSubspace F (Matrix (Fin (n - 1)) (Fin (m + 2)) F),
      (K' : Set (Matrix (Fin (n - 1)) (Fin (m + 2)) F)).Nonempty →
      affineCodim K' = m + 2 →
      (∀ X' ∈ K', X'.cullisDet = 0) →
      ExistsLeftNullVec K')
    (K : AffineSubspace F (Matrix (Fin n) (Fin (m + 3)) F))
    (hne : (K : Set (Matrix (Fin n) (Fin (m + 3)) F)).Nonempty)
    (hcod : affineCodim K = m + 3) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    CobaseMeetsAllCols K := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro Bstar hBstar j' hdj
  have hcap := cobase_row_ncard_le_one_of_affineCodim_eq (by omega : 2 ≤ m + 3)
    (by omega : m + 3 ≤ n' + 1) hne hcod hdet hBstar hdj
  have hBne : Bstar.Nonempty := by
    refine (Set.ncard_pos (Set.toFinite Bstar)).mp ?_
    rw [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K, hcod]
    omega
  obtain ⟨⟨i', j₀⟩, hij⟩ := hBne
  have hrow_card : (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (m + 3))))).ncard = 1 :=
    le_antisymm (hcap i') ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨(i', j₀), hij, Set.mem_singleton i', Set.mem_univ j₀⟩)
  let c : Fin (n' + 1) → F := fun i ↦ if i = i' then 1 else 0
  let K' := strikeVariety K i' j' c
  have hK'ne : (K' : Set (Matrix (Fin n') (Fin (m + 2)) F)).Nonempty :=
    strikeVariety_nonempty hne hBstar i' hdj c
  have hK'det : ∀ X' ∈ K', X'.cullisDet = 0 :=
    strikeVariety_forall_cullisDet_eq_zero hdet i' j'
  have hK'cod_le : affineCodim K' ≤ m + 2 := by
    have hle := strikeVariety_affineCodim_le_sub hne hBstar i' hdj c
    dsimp only [K']; omega
  have hK'cod_ge : m + 2 ≤ affineCodim K' :=
    affineCodim_ge_of_forall_cullisDet_eq_zero (by omega) K' hK'ne hK'det
  have hK'cod : affineCodim K' = m + 2 := le_antisymm hK'cod_le hK'cod_ge
  obtain ⟨z', hz'ne, hz'eq⟩ := hIH K' hK'ne hK'cod hK'det
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n', z' i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hz'ne (funext h)
  let z₁ : Fin n' → F := (z' i₀)⁻¹ • z'
  have hz₁ : z₁ i₀ = 1 := by simp [z₁, hi₀]
  have hz₁_mul : ∀ X' ∈ K', z₁ ᵥ* X' = 0 := fun X' hX' ↦ by
    rw [Matrix.smul_vecMul, hz'eq X' hX', smul_zero]
  let A' : Matrix (Fin (m + 2)) (Fin n' × Fin (m + 2)) F :=
    Matrix.of fun r q ↦ if q.2 = r then z₁ q.1 else 0
  let B' : Set (Fin n' × Fin (m + 2)) := Set.range (fun j : Fin (m + 2) ↦ (i₀, j))
  have hred' : IsReducedForCobasis A' B' := isReduced_rowRelationMatrix hz₁ (m + 2)
  let e' := prodFunLinearEquiv (Fin n') (Fin (m + 2)) F
  have hK'_le : K'.map e'.toAffineMap ≤ solAffineSubspace A' 0 := by
    rintro _ ⟨X', hX', rfl⟩
    rw [mem_solAffineSubspace_iff]
    ext r
    change (∑ p : Fin n' × Fin (m + 2), A' r p * X' p.1 p.2) = 0
    rw [Fintype.sum_prod_type]
    simp only [A', Matrix.of_apply]
    have hsum : (∑ x : Fin n', ∑ y : Fin (m + 2),
        (if y = r then z₁ x else 0) * X' x y) = ∑ x : Fin n', z₁ x * X' x r := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single r (fun y _ hy ↦ by simp [hy]) (fun h ↦ (h (Finset.mem_univ r)).elim)]
      simp
    rw [hsum]
    exact congrFun (hz₁_mul X' hX') r
  have hK'_eq_sol : K'.map e'.toAffineMap = solAffineSubspace A' 0 := by
    refine eq_of_le_of_affineCodim_eq (nonempty_map_toAffineMap K' e'.toLinearMap hK'ne) hK'_le ?_
    rw [affineCodim_map_prodFunLinearEquiv, hK'cod,
      ← rank_eq_affineCodim_of_eq_solAffineSubspace ⟨0, by simp⟩ rfl, hred'.1,
      Fintype.card_fin]
  have hB'_cob : (matrixMatroid K')✶.IsBase B' := by
    rw [matrixMatroid_def, hK'_eq_sol]
    exact hred'.isCobase_realizedMatroid ⟨0, by simp⟩
  have hcoind := strikeVariety_coindep_lift hne hBstar i' hdj c hB'_cob
  let Istar : Set (Fin (n' + 1) × Fin (m + 3)) :=
    (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (m + 3))))) ∪ (cullisIns i' j' '' B')
  have hdj_union : Disjoint (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (m + 3)))))
      (cullisIns i' j' '' B') := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, hi', _⟩ ⟨⟨a, b⟩, _, rfl⟩
    exact i'.succAbove_ne a (Set.mem_singleton_iff.mp hi')
  have hB'_card : B'.ncard = m + 2 := by
    rw [Set.ncard_range_of_injective (fun j₁ j₂ h ↦ congrArg Prod.snd h),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have himg_card : (cullisIns i' j' '' B').ncard = m + 2 := by
    rw [Set.ncard_image_of_injective B' (cullisIns i' j').injective, hB'_card]
  have hIcard : Istar.ncard = (matrixMatroid K)✶.rank := by
    rw [Set.ncard_union_eq hdj_union (Set.toFinite _) (Set.toFinite _), hrow_card, himg_card,
      dual_matrixMatroid_rank_eq_affineCodim K, hcod]
    omega
  have hIcob : (matrixMatroid K)✶.IsBase Istar :=
    isBase_of_indep_of_ncard_eq_rank hcoind hIcard
  have hIdj : Disjoint Istar ((Set.univ : Set (Fin (n' + 1))) ×ˢ {j'}) := by
    rw [Set.disjoint_left]
    rintro p (⟨hpB, _⟩ | ⟨q, _, rfl⟩) ⟨_, hpj⟩
    · exact Set.disjoint_left.mp hdj hpB ⟨Set.mem_univ p.1, hpj⟩
    · exact j'.succAbove_ne q.2 (Set.mem_singleton_iff.mp hpj)
  have hIcap := cobase_row_ncard_le_one_of_affineCodim_eq (by omega : 2 ≤ m + 3)
    (by omega : m + 3 ≤ n' + 1) hne hcod hdet hIcob hIdj (i'.succAbove i₀)
  have hsub_row : cullisIns i' j' '' B' ⊆
      Istar ∩ ({i'.succAbove i₀} ×ˢ (Set.univ : Set (Fin (m + 3)))) := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨Or.inr ⟨(i₀, j), ⟨j, rfl⟩, rfl⟩, Set.mem_singleton _, Set.mem_univ _⟩
  have hge2 := (Set.ncard_le_ncard hsub_row (Set.toFinite _)).trans hIcap
  rw [himg_card] at hge2
  omega

private def colShearEquiv (n k : ℕ) [NeZero k] (R : Type*) [Field R] {p₂ : Fin k}
    (hp₂0 : p₂ ≠ 0) :
    Matrix (Fin n) (Fin k) R ≃ₗ[R] Matrix (Fin n) (Fin k) R where
  toFun X := X.updateCol p₂ (Xᵀ p₂ - Xᵀ 0)
  invFun Y := Y.updateCol p₂ (Yᵀ p₂ + Yᵀ 0)
  left_inv X := by
    ext i c
    dsimp only
    by_cases hcp : c = p₂
    · subst hcp
      rw [Matrix.updateCol_self]
      simp [Matrix.updateCol_ne hp₂0.symm, sub_add_cancel]
    · simp [hcp]
  right_inv Y := by
    ext i c
    dsimp only
    by_cases hcp : c = p₂
    · subst hcp
      rw [Matrix.updateCol_self]
      simp [Matrix.updateCol_ne hp₂0.symm]
    · simp [hcp]
  map_add' X Y := by
    ext i c
    by_cases hcp : c = p₂
    · subst hcp; simp [sub_add_sub_comm]
    · simp [hcp]
  map_smul' a X := by
    ext i c
    by_cases hcp : c = p₂
    · subst hcp; simp [mul_sub]
    · simp [hcp]

private lemma exists_vecMul_const_of_cobaseMeetsAllCols {n k : ℕ} (hk : 2 ≤ k)
    (hP1 : ∀ K' : AffineSubspace F (Matrix (Fin n) (Fin k) F),
      (K' : Set (Matrix (Fin n) (Fin k) F)).Nonempty →
      affineCodim K' = k → (∀ X ∈ K', X.cullisDet = 0) → CobaseMeetsAllCols K')
    (K : AffineSubspace F (Matrix (Fin n) (Fin k) F))
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    ∃ (row0 : Fin n) (z : Fin n → F) (b' : Fin k → F),
      z row0 = 1 ∧ ∀ X ∈ K, z ᵥ* X = b' := by
  classical
  have _ : NeZero k := ⟨by omega⟩
  obtain ⟨Bstar, hBstar⟩ := (matrixMatroid K)✶.exists_isBase
  have hmeets := hP1 K hne hcod hdet Bstar hBstar
  have hex : ∀ j : Fin k, ∃ i : Fin n, (i, j) ∈ Bstar := fun j ↦ by
    obtain ⟨⟨i, j'⟩, hij, _, hj'⟩ := Set.not_disjoint_iff.mp (hmeets j)
    have hjj : j' = j := Set.mem_singleton_iff.mp hj'
    subst hjj
    exact ⟨i, hij⟩
  choose row hrow using hex
  have hBstar_eq : Bstar = Set.range (fun j : Fin k ↦ (row j, j)) := by
    refine (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hrow) ?_
      (Set.toFinite Bstar)).symm
    rw [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K, hcod,
      Set.ncard_range_of_injective (fun j₁ j₂ h ↦ congrArg Prod.snd h),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hBstar_mem : ∀ p ∈ Bstar, p = (row p.2, p.2) := fun p hp ↦ by
    rw [hBstar_eq] at hp
    obtain ⟨j, rfl⟩ := hp
    rfl
  let e := prodFunLinearEquiv (Fin n) (Fin k) F
  let K_flat := K.map e.toAffineMap
  have hne_flat : (K_flat : Set (Fin n × Fin k → F)).Nonempty :=
    nonempty_map_toAffineMap K e.toLinearMap hne
  obtain ⟨A₀, b₀, hK_sol, hred₀⟩ :=
    exists_isReducedForCobasis_solAffineSubspace K_flat hne_flat hBstar
  obtain ⟨_, σ₀, hσ₀⟩ := hred₀
  let π : Fin (affineCodim K_flat) ≃ Fin k :=
    { toFun := fun j ↦ (σ₀ j).1.2
      invFun := fun j ↦ σ₀.symm ⟨(row j, j), hrow j⟩
      left_inv := fun j ↦ by
        apply σ₀.injective
        apply Subtype.ext
        change (σ₀ (σ₀.symm ⟨(row (σ₀ j).1.2, (σ₀ j).1.2), _⟩) : Fin n × Fin k) = (σ₀ j).1
        rw [σ₀.apply_symm_apply]
        exact (hBstar_mem (σ₀ j).1 (σ₀ j).2).symm
      right_inv := fun j ↦
        congrArg (fun x : Bstar ↦ x.1.2) (σ₀.apply_symm_apply ⟨(row j, j), hrow j⟩) }
  let A : Matrix (Fin k) (Fin n × Fin k) F := A₀.submatrix π.symm id
  let b : Fin k → F := b₀ ∘ π.symm
  have hK_eq_Ab : K_flat = solAffineSubspace A b := by
    rw [hK_sol]; ext f
    simp only [mem_solAffineSubspace_iff, A, b]
    exact ⟨fun hf ↦ funext fun p ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrFun hf (π.symm p),
      fun hf ↦ funext fun p ↦ by
        have hp := congrFun hf (π p)
        simpa [Matrix.mulVec, dotProduct] using hp⟩
  have hσ_eq : ∀ q : Fin k, (σ₀ (π.symm q) : Fin n × Fin k) = (row q, q) := fun q ↦ by
    change (σ₀ (σ₀.symm ⟨(row q, q), hrow q⟩) : Fin n × Fin k) = (row q, q)
    rw [σ₀.apply_symm_apply]
  have hA_piv : ∀ p q : Fin k, A p (row q, q) = if p = q then 1 else 0 := fun p q ↦ by
    change A₀ (π.symm p) (row q, q) = _
    rw [← hσ_eq q, hσ₀ (π.symm p) (π.symm q)]
    simp [π.symm.injective.eq_iff]
  have hredA : IsReducedForCobasis A Bstar := by
    rw [hBstar_eq]
    exact isReduced_of_identity_on_range hA_piv
  have hne_Ab : (solAffineSubspace A b : Set (Fin n × Fin k → F)).Nonempty :=
    hK_eq_Ab ▸ hne_flat
  have hzero_offcol : ∀ (p q : Fin k) (i : Fin n), q ≠ p → A p (i, q) = 0 := fun p q i hqp ↦ by
    by_contra hne0
    have hcob := hredA.isCobase_insert_sdiff hne_Ab (hrow p)
      (by simp [hA_piv p p]) hne0
    rw [← hK_eq_Ab, ← matrixMatroid_def] at hcob
    have hdj : Disjoint (insert (i, q) (Bstar \ {(row p, p)}))
        ((Set.univ : Set (Fin n)) ×ˢ {p}) := by
      rw [Set.disjoint_left]
      rintro z (hz_eq | ⟨hcB, hcrp⟩) ⟨_, hcp⟩
      · rw [hz_eq] at hcp
        exact hqp (Set.mem_singleton_iff.mp hcp)
      · have hzc : z.2 = p := Set.mem_singleton_iff.mp hcp
        have hz_row := hBstar_mem z hcB
        rw [hzc] at hz_row
        exact hcrp (Set.mem_singleton_iff.mpr hz_row)
    exact hP1 K hne hcod hdet _ hcob _ hdj
  let w : Fin k → (Fin n → F) := fun p i ↦ A p (i, p)
  have hw_piv : ∀ p : Fin k, w p (row p) = 1 := fun p ↦ by simpa [w] using hA_piv p p
  have hw_prop : ∀ p : Fin k, ∃ α : F, w p = α • w 0 := fun p₂ ↦ by
    by_contra hnot
    have hp₂0 : p₂ ≠ 0 := fun h ↦ hnot ⟨1, by rw [h, one_smul]⟩
    let T := colShearEquiv n k F hp₂0
    let KT := K.map T.toAffineMap
    have hKTne : (KT : Set (Matrix (Fin n) (Fin k) F)).Nonempty :=
      nonempty_map_toAffineMap K T.toLinearMap hne
    have hKTcod : affineCodim KT = k := by
      have hdir : KT.direction = K.direction.map T.toLinearMap :=
        direction_map_linearMap K T.toLinearMap
      rw [affineCodim_def, hdir,
        (Submodule.equivMapOfInjective T.toLinearMap T.injective K.direction).finrank_eq.symm]
      exact hcod
    have hKTdet : ∀ Y ∈ KT, Y.cullisDet = 0 := by
      rintro _ ⟨X, hXK, rfl⟩
      change (T X).cullisDet = 0
      have heq : T X = X.updateCol p₂ (Xᵀ p₂ + (-1 : F) • Xᵀ 0) := by
        ext i c
        by_cases hcp : c = p₂
        · subst hcp; simp [T, colShearEquiv, sub_eq_add_neg]
        · simp [T, colShearEquiv, hcp]
      rw [heq, Matrix.cullisDet_updateCol_add_smul_of_ne hp₂0.symm (-1 : F) X, hdet X hXK]
    let α : F := w p₂ (row 0)
    let A'' : Matrix (Fin k) (Fin n × Fin k) F := Matrix.of fun p q ↦
      if p = p₂ then
        if q.2 = 0 then w p₂ q.1 - α * w 0 q.1
        else if q.2 = p₂ then w p₂ q.1 else 0
      else A p q
    let b'' : Fin k → F := fun p ↦ if p = p₂ then b p₂ - α * b 0 else b p
    have hA''_piv : ∀ p q : Fin k, A'' p (row q, q) = if p = q then 1 else 0 := fun p q ↦ by
      by_cases hpp : p = p₂
      · rw [hpp]
        by_cases hq0 : q = 0
        · rw [hq0]
          simp [A'', α, hw_piv 0, hp₂0]
        · by_cases hqp : q = p₂
          · rw [hqp]
            simp [A'', hp₂0, hw_piv p₂]
          · simp [A'', hq0, hqp, Ne.symm hqp]
      · simp [A'', hpp, hA_piv p q]
    have hred'' : IsReducedForCobasis A'' Bstar := by
      rw [hBstar_eq]
      exact isReduced_of_identity_on_range hA''_piv
    let KT_flat := KT.map e.toAffineMap
    have hKT_le : KT_flat ≤ solAffineSubspace A'' b'' := by
      rintro _ ⟨_, ⟨X, hXK, rfl⟩, rfl⟩
      have hX_sol : e X ∈ solAffineSubspace A b := hK_eq_Ab ▸ ⟨X, hXK, rfl⟩
      rw [mem_solAffineSubspace_iff] at hX_sol ⊢
      have hrow_eq : ∀ p : Fin k, (∑ i : Fin n, w p i * X i p) = b p := fun p ↦ by
        have hp := congrFun hX_sol p
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hp
        have hcol : ∀ x : Fin n, (∑ y : Fin k, A p (x, y) * e X (x, y)) = w p x * X x p :=
          fun x ↦ by
            rw [Finset.sum_eq_single p (fun y _ hyp ↦ by rw [hzero_offcol p y x hyp, zero_mul])
              (fun h ↦ (h (Finset.mem_univ p)).elim)]
            rfl
        simp_rw [hcol] at hp; exact hp
      ext p
      change (∑ q : Fin n × Fin k, A'' p q * (T X) q.1 q.2) = b'' p
      rw [Fintype.sum_prod_type]
      by_cases hpp : p = p₂
      · rw [hpp]
        have hinner : ∀ i : Fin n, (∑ j : Fin k, A'' p₂ (i, j) * (T X) i j) =
            (w p₂ i - α * w 0 i) * X i 0 + w p₂ i * (X i p₂ - X i 0) := fun i ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
            ← Finset.add_sum_erase (Finset.univ.erase 0) _
              (Finset.mem_erase.mpr ⟨hp₂0, Finset.mem_univ p₂⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase 0).erase p₂, A'' p₂ (i, j) * (T X) i j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              have hjp : j ≠ p₂ := (Finset.mem_erase.mp hj).1
              simp [A'', hj0, hjp]
          have h0v : (T X) i 0 = X i 0 := by
            simp [T, colShearEquiv, Matrix.updateCol_ne hp₂0.symm]
          have hpv : (T X) i p₂ = X i p₂ - X i 0 := by simp [T, colShearEquiv]
          rw [hrest, add_zero, h0v, hpv]
          simp [A'', hp₂0]
        simp_rw [hinner, Finset.sum_add_distrib]
        have halg : (∑ i : Fin n, (w p₂ i - α * w 0 i) * X i 0) +
            ∑ i : Fin n, w p₂ i * (X i p₂ - X i 0) =
            (∑ i : Fin n, w p₂ i * X i p₂) - α * ∑ i : Fin n, w 0 i * X i 0 := by
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
        rw [halg, hrow_eq p₂, hrow_eq 0]; simp [b'']
      · have hinner : ∀ i : Fin n, (∑ j : Fin k, A'' p (i, j) * (T X) i j) =
            w p i * X i p := fun i ↦ by
          rw [Finset.sum_eq_single p
            (fun j _ hjp ↦ by simp [A'', hpp, hzero_offcol p j i hjp])
            (fun h ↦ (h (Finset.mem_univ p)).elim)]
          have hpv : (T X) i p = X i p := by simp [T, colShearEquiv, hpp]
          rw [hpv]; simp [A'', hpp, w]
        simp_rw [hinner, hrow_eq p]; simp [b'', hpp]
    have hKT_eq : KT_flat = solAffineSubspace A'' b'' := by
      refine eq_of_le_of_affineCodim_eq (nonempty_map_toAffineMap KT e.toLinearMap hKTne) hKT_le ?_
      have hne_sol : (solAffineSubspace A'' b'' : Set (Fin n × Fin k → F)).Nonempty :=
        (nonempty_map_toAffineMap KT e.toLinearMap hKTne).mono hKT_le
      rw [affineCodim_map_prodFunLinearEquiv, hKTcod,
        ← rank_eq_affineCodim_of_eq_solAffineSubspace hne_sol rfl, hred''.1,
        Fintype.card_fin]
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, A'' p₂ (i₁, 0) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hnot ⟨α, funext fun i ↦ sub_eq_zero.mp (by simpa [A''] using h0 i)⟩
    have hcob_ex := hred''.isCobase_insert_sdiff
      ((nonempty_map_toAffineMap KT e.toLinearMap hKTne).mono hKT_le) (hrow p₂)
      (by simp [hA''_piv p₂ p₂]) hi₁
    rw [← hKT_eq, ← matrixMatroid_def] at hcob_ex
    have hdj_ex : Disjoint (insert (i₁, (0 : Fin k)) (Bstar \ {(row p₂, p₂)}))
        ((Set.univ : Set (Fin n)) ×ˢ {p₂}) := by
      rw [Set.disjoint_left]
      rintro z (hz_eq | ⟨hcB, hcrp⟩) ⟨_, hcp⟩
      · rw [hz_eq] at hcp
        exact hp₂0 (Set.mem_singleton_iff.mp hcp).symm
      · have hzc : z.2 = p₂ := Set.mem_singleton_iff.mp hcp
        have hz_row := hBstar_mem z hcB
        rw [hzc] at hz_row
        exact hcrp (Set.mem_singleton_iff.mpr hz_row)
    exact hP1 KT hKTne hKTcod hKTdet _ hcob_ex _ hdj_ex
  choose α hα using hw_prop
  have hα_ne : ∀ p : Fin k, α p ≠ 0 := fun p h0 ↦ by
    have h1 := hw_piv p
    rw [hα p, h0, zero_smul, Pi.zero_apply] at h1
    exact one_ne_zero h1.symm
  let z : Fin n → F := w 0
  let b' : Fin k → F := fun p ↦ (α p)⁻¹ * b p
  refine ⟨row 0, z, b', hw_piv 0, fun X hXK ↦ ?_⟩
  have hX_sol : e X ∈ solAffineSubspace A b := hK_eq_Ab ▸ ⟨X, hXK, rfl⟩
  rw [mem_solAffineSubspace_iff] at hX_sol
  ext p
  have hp := congrFun hX_sol p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hp
  have hcol : ∀ x : Fin n, (∑ y : Fin k, A p (x, y) * e X (x, y)) = w p x * X x p := fun x ↦ by
    rw [Finset.sum_eq_single p (fun y _ hyp ↦ by rw [hzero_offcol p y x hyp, zero_mul])
      (fun h ↦ (h (Finset.mem_univ p)).elim)]
    rfl
  simp_rw [hcol, hα p, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hp
  calc
    (z ᵥ* X) p = ∑ x : Fin n, z x * X x p := rfl
    _ = (α p)⁻¹ * (α p * ∑ x : Fin n, z x * X x p) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hα_ne p), one_mul]
    _ = (α p)⁻¹ * b p := by rw [hp]

private lemma vecMul_eq_zero_of_vecMul_const {n k : ℕ} (hk : 2 ≤ k) (hnk : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {r0 : Fin n} {z : Fin n → F} {b' : Fin k → F}
    (hz_piv : z r0 = 1) (hK_vec : ∀ X ∈ K, z ᵥ* X = b') :
    b' = 0 := by
  classical
  by_contra hb'0
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin k, b' p₀ ≠ 0 := by
    by_contra h; push Not at h; exact hb'0 (funext h)
  let e := prodFunLinearEquiv (Fin n) (Fin k) F
  let K_flat := K.map e.toAffineMap
  have hne_flat : (K_flat : Set (Fin n × Fin k → F)).Nonempty :=
    nonempty_map_toAffineMap K e.toLinearMap hne
  let Az : Matrix (Fin k) (Fin n × Fin k) F :=
    Matrix.of fun r q ↦ if q.2 = r then z q.1 else 0
  let Bz : Set (Fin n × Fin k) := Set.range (fun j : Fin k ↦ (r0, j))
  have hredz : IsReducedForCobasis Az Bz := isReduced_rowRelationMatrix hz_piv k
  have hKz_le : K_flat ≤ solAffineSubspace Az b' := by
    rintro _ ⟨X, hXK, rfl⟩
    rw [mem_solAffineSubspace_iff]
    ext p
    change (∑ q : Fin n × Fin k, Az p q * X q.1 q.2) = b' p
    rw [Fintype.sum_prod_type]
    simp only [Az, Matrix.of_apply]
    have hcol : ∀ x : Fin n, (∑ y : Fin k, (if y = p then z x else 0) * X x y) =
        z x * X x p := fun x ↦ by
      rw [Finset.sum_eq_single p (fun y _ hyp ↦ by simp [hyp])
        (fun h ↦ (h (Finset.mem_univ p)).elim)]
      simp
    simp_rw [hcol]
    exact congrFun (hK_vec X hXK) p
  have hKz_eq : K_flat = solAffineSubspace Az b' := by
    refine eq_of_le_of_affineCodim_eq hne_flat hKz_le ?_
    have hne_sol : (solAffineSubspace Az b' : Set (Fin n × Fin k → F)).Nonempty :=
      hne_flat.mono hKz_le
    rw [affineCodim_map_prodFunLinearEquiv, hcod,
      ← rank_eq_affineCodim_of_eq_solAffineSubspace hne_sol rfl, hredz.1, Fintype.card_fin]
  have hBz_cob : (matrixMatroid K)✶.IsBase Bz := by
    rw [matrixMatroid_def, show K.map e.toAffineMap = K_flat from rfl, hKz_eq]
    exact hredz.isCobase_realizedMatroid (hne_flat.mono hKz_le)
  have hBz_indep : (matrixMatroid K).Indep (Set.univ \ Bz) :=
    hBz_cob.compl_isBase_of_dual.indep
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let M0 : Matrix (Fin n') (Fin k') F := Matrix.stdInjectiveMatrix F n' k'
  let f : (Set.univ \ Bz : Set (Fin (n' + 1) × Fin (k' + 1))) → F := fun p ↦
    if hp2 : p.1.2 = p₀ then 0
    else if hp1 : p.1.1 = r0 then 0
    else
      let a := (Fin.exists_succAbove_eq hp1).choose
      let b := (Fin.exists_succAbove_eq hp2).choose
      M0 a b
  obtain ⟨Xn, hXnK, hXnf⟩ := (matrixMatroid_indep_iff_forall_exists_eqOn hne _).mp hBz_indep f
  have hXn_col : ∀ i ≠ r0, Xn i p₀ = 0 := fun i hir ↦ by
    have hp : (i, p₀) ∈ Set.univ \ Bz := by
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨j, hj⟩
      exact hir (congrArg Prod.fst hj).symm
    have hval := hXnf ⟨(i, p₀), hp⟩
    simpa [f] using hval
  have hXn_sub : Xn.submatrix r0.succAbove p₀.succAbove = M0 := by
    ext a b
    have hp : (r0.succAbove a, p₀.succAbove b) ∈ Set.univ \ Bz := by
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨j, hj⟩
      exact r0.succAbove_ne a (congrArg Prod.fst hj).symm
    have hval := hXnf ⟨(r0.succAbove a, p₀.succAbove b), hp⟩
    simp only [Matrix.submatrix_apply, f, p₀.succAbove_ne b, ↓reduceDIte,
      r0.succAbove_ne a] at hval ⊢
    have ha : (Fin.exists_succAbove_eq (r0.succAbove_ne a)).choose = a :=
      Fin.succAbove_right_injective (Fin.exists_succAbove_eq (r0.succAbove_ne a)).choose_spec
    have hb : (Fin.exists_succAbove_eq (p₀.succAbove_ne b)).choose = b :=
      Fin.succAbove_right_injective (Fin.exists_succAbove_eq (p₀.succAbove_ne b)).choose_spec
    rw [hval, ha, hb]
  have hXn_piv : Xn r0 p₀ ≠ 0 := fun h0 ↦ by
    have hsum := congrFun (hK_vec Xn hXnK) p₀
    have hz0 : (z ᵥ* Xn) p₀ = 0 := by
      change (∑ i : Fin (n' + 1), z i * Xn i p₀) = 0
      rw [Finset.sum_eq_single r0 (fun i _ hir ↦ by rw [hXn_col i hir, mul_zero])
        (fun h ↦ (h (Finset.mem_univ r0)).elim), h0, mul_zero]
    exact hp₀ (hsum.symm.trans hz0)
  have hdetXn := hdet Xn hXnK
  rw [Matrix.cullisDet_eq_laplace_col Xn p₀] at hdetXn
  have hsum : (∑ i : Fin (n' + 1), (-1 : F) ^ ((i : ℕ) + (p₀ : ℕ)) * Xn i p₀ *
      (Xn.submatrix i.succAbove p₀.succAbove).cullisDet) =
      (-1 : F) ^ ((r0 : ℕ) + (p₀ : ℕ)) * Xn r0 p₀ * M0.cullisDet := by
    rw [Finset.sum_eq_single r0 (fun i _ hir ↦ by rw [hXn_col i hir, mul_zero, zero_mul])
      (fun h ↦ (h (Finset.mem_univ r0)).elim), hXn_sub]
  rw [hsum, Matrix.cullisDet_stdInjective_eq_one (by omega : k' ≤ n'), mul_one, mul_eq_zero]
    at hdetXn
  exact hXn_piv (hdetXn.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

private lemma existsLeftNullVec_of_cobaseMeetsAllCols {n k : ℕ} (hk : 2 ≤ k) (hnk : k + 2 ≤ n)
    (hP1 : ∀ K' : AffineSubspace F (Matrix (Fin n) (Fin k) F),
      (K' : Set (Matrix (Fin n) (Fin k) F)).Nonempty →
      affineCodim K' = k → (∀ X ∈ K', X.cullisDet = 0) → CobaseMeetsAllCols K')
    (K : AffineSubspace F (Matrix (Fin n) (Fin k) F))
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    ExistsLeftNullVec K := by
  obtain ⟨r0, z, b', hz_piv, hK_vec⟩ :=
    exists_vecMul_const_of_cobaseMeetsAllCols hk hP1 K hne hcod hdet
  have hb'0 : b' = 0 := vecMul_eq_zero_of_vecMul_const hk hnk hne hcod hdet hz_piv hK_vec
  have hz_ne : z ≠ 0 := fun h0 ↦ one_ne_zero ((congrFun h0 r0).symm.trans hz_piv).symm
  exact ⟨z, hz_ne, fun X hXK ↦ (hK_vec X hXK).trans hb'0⟩

private lemma cobase_and_nullVec_of_dim_eq :
    ∀ {k n : ℕ}, k + 2 ≤ n →
      ∀ (K : AffineSubspace F (Matrix (Fin n) (Fin k) F)),
        (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty →
        affineCodim K = k → (∀ X ∈ K, X.cullisDet = 0) →
        CobaseMeetsAllCols K ∧ ExistsLeftNullVec K
  | 0, _, _, K, ⟨X, hXK⟩, _, hdet => by
    exfalso
    have h0 := hdet X hXK
    rw [Matrix.cullisDet_zero_cols] at h0
    exact one_ne_zero h0
  | 1, n, hn, K, _, hcod, hdet => by
    refine ⟨?_, ?_⟩
    · intro Bstar hBstar j
      have hcard : Bstar.ncard = 1 := by
        rw [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K, hcod]
      obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite Bstar)).mp (by omega)
      rw [Set.not_disjoint_iff]
      exact ⟨p, hp, Set.mem_univ p.1, Set.mem_singleton_iff.mpr (Fin.eq_zero j ▸ Fin.eq_zero p.2)⟩
    · refine ⟨fun i ↦ (-1 : F) ^ (i : ℕ), fun h0 ↦ ?_, fun X hXK ↦ ?_⟩
      · have h := congrFun h0 ⟨0, by omega⟩
        simp at h
      · ext j
        rw [Fin.eq_zero j, Pi.zero_apply, ← altRowSum_eq_vecMul, altRowSum_apply,
          ← Matrix.cullisDet_one_col]
        exact hdet X hXK
  | 2, n, hn, K, hne, hcod, hdet => by
    have hP1 : ∀ K' : AffineSubspace F (Matrix (Fin n) (Fin 2) F),
        (K' : Set (Matrix (Fin n) (Fin 2) F)).Nonempty →
        affineCodim K' = 2 → (∀ X ∈ K', X.cullisDet = 0) → CobaseMeetsAllCols K' :=
      fun K' hne' hcod' hdet' ↦ cobaseMeetsAllCols_fin_two hn K' hne' hcod' hdet'
    exact ⟨hP1 K hne hcod hdet,
      existsLeftNullVec_of_cobaseMeetsAllCols (by omega) hn hP1 K hne hcod hdet⟩
  | m + 3, n, hn, K, hne, hcod, hdet => by
    have hIH : ∀ K' : AffineSubspace F (Matrix (Fin (n - 1)) (Fin (m + 2)) F),
        (K' : Set (Matrix (Fin (n - 1)) (Fin (m + 2)) F)).Nonempty →
        affineCodim K' = m + 2 → (∀ X' ∈ K', X'.cullisDet = 0) → ExistsLeftNullVec K' :=
      fun K' hne' hcod' hdet' ↦
        (cobase_and_nullVec_of_dim_eq (by omega : m + 2 + 2 ≤ n - 1) K' hne' hcod' hdet').2
    have hP1 : ∀ K' : AffineSubspace F (Matrix (Fin n) (Fin (m + 3)) F),
        (K' : Set (Matrix (Fin n) (Fin (m + 3)) F)).Nonempty →
        affineCodim K' = m + 3 → (∀ X ∈ K', X.cullisDet = 0) → CobaseMeetsAllCols K' :=
      fun K' hne' hcod' hdet' ↦
        cobaseMeetsAllCols_succ_of_existsLeftNullVec (by omega) hIH K' hne' hcod' hdet'
    exact ⟨hP1 K hne hcod hdet,
      existsLeftNullVec_of_cobaseMeetsAllCols (by omega) hn hP1 K hne hcod hdet⟩

/-- **Cobase column-intersection lemma (`lem:ALSDetNKZeroDimKThenExistVec`, part P1)**: for
`k + 2 ≤ n`, if `K` has codimension `k` and annihilates `cullisDet`, then every cobase `Bstar` of
`matrixMatroid K` intersects every column `Set.univ ×ˢ {j}`. -/
theorem cobase_inter_col_nonempty_of_affineCodim_eq {n k : ℕ} (hn : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin n × Fin k)} (hBstar : (matrixMatroid K)✶.IsBase Bstar) (j : Fin k) :
    (Bstar ∩ ((Set.univ : Set (Fin n)) ×ˢ {j})).Nonempty := by
  rw [← Set.not_disjoint_iff_nonempty_inter]
  exact (cobase_and_nullVec_of_dim_eq hn K hne hcod hdet).1 Bstar hBstar j

/-- **Common nonzero row-relation vector (`lem:ALSDetNKZeroDimKThenExistVec`, part P2)**: for
`k + 2 ≤ n`, if `K` has codimension `k` and annihilates `cullisDet`, then there exists a nonzero
vector `z : Fin n → F` such that `z ᵥ* X = 0` for all `X ∈ K`. -/
theorem exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq {n k : ℕ} (hn : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    ∃ z : Fin n → F, z ≠ 0 ∧ ∀ X ∈ K, z ᵥ* X = 0 :=
  (cobase_and_nullVec_of_dim_eq hn K hne hcod hdet).2

/-- **Combined structure lemma (`lem:ALSDetNKZeroDimKThenExistVec`)**: for `k + 2 ≤ n`, every
linear variety `K` of codimension `k` annihilating `cullisDet` satisfies both P1 and P2. -/
theorem cobase_inter_col_nonempty_and_exists_vecMul_eq_zero {n k : ℕ} (hn : k + 2 ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0) :
    (∀ Bstar, (matrixMatroid K)✶.IsBase Bstar →
      ∀ j : Fin k, (Bstar ∩ ((Set.univ : Set (Fin n)) ×ˢ {j})).Nonempty) ∧
    (∃ z : Fin n → F, z ≠ 0 ∧ ∀ X ∈ K, z ᵥ* X = 0) :=
  ⟨fun _ hBstar j ↦ cobase_inter_col_nonempty_of_affineCodim_eq hn hne hcod hdet hBstar j,
    exists_ne_zero_vecMul_eq_zero_of_affineCodim_eq hn hne hcod hdet⟩

end NullVector


end Papers.arxiv_2512_21098
