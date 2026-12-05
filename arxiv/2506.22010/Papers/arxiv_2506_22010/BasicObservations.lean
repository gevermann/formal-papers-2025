module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2506_22010.Defs
public import PaperLib.Combinatorics.Matroid.Representable

import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Fault-Tolerant Matroid Bases: Basic Observations

Formalization of Section 3 (`prop:bounds`, tightness of the cardinality bounds, and `obs:minbase`)
of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle,
*Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

## Main results

- `faultTolerantSpanning_card_lower`: every `k`-fault-tolerant spanning set of a finite matroid of
  rank `r ≥ 1` has cardinality at least `r + k`.
- `faultTolerantBasis_card_bounds` (`prop:bounds`): every `k`-fault-tolerant basis `B` of a finite
  matroid `M` with `1 ≤ M.rank` satisfies `M.rank + k ≤ B.ncard ≤ (k + 1) * M.rank`.
- `bounds_lower_tight` and `bounds_upper_tight`: tightness of both bounds on `Matroid.unif r n` and
  the scaled standard-basis linear matroid over `ℝ`.
- `isFaultTolerantBasis_iff_isUniformSet_of_card_eq` (`obs:minbase`): a subset `B ⊆ M.E` of
  cardinality `k + M.rank` is a `k`-fault-tolerant basis iff it is `M.rank`-uniform.
-/

public section

open Set Function
open scoped Matroid

namespace Papers.arxiv_2506_22010

/-- Cardinality split for a subset `F ⊆ B` of a finite set `B`. -/
private theorem ncard_sdiff_add_ncard_eq {α : Type*} {F B : Set α}
    (hFB : F ⊆ B) (hBfin : B.Finite) : (B \ F).ncard + F.ncard = B.ncard := by
  classical
  have hFfin : F.Finite := hBfin.subset hFB
  have hsub : hFfin.toFinset ⊆ hBfin.toFinset := fun x hx ↦
    hBfin.mem_toFinset.mpr (hFB (hFfin.mem_toFinset.mp hx))
  have hEq : (B \ F) = ((hBfin.toFinset \ hFfin.toFinset : Finset α) : Set α) := by
    ext x; simp
  have hFc : F.ncard = hFfin.toFinset.card := by rw [← ncard_coe_finset, hFfin.coe_toFinset]
  have hBc : B.ncard = hBfin.toFinset.card := by rw [← ncard_coe_finset, hBfin.coe_toFinset]
  rw [hEq, ncard_coe_finset, hFc, hBc]
  exact Finset.card_sdiff_add_card_eq_card hsub

section Bounds

variable {α : Type*} {M : Matroid α} {k : ℕ} {B : Set α}

/-- Every `k`-fault-tolerant spanning set `B` of a finite matroid `M` with `1 ≤ M.rank` has
cardinality at least `M.rank + k`. -/
theorem faultTolerantSpanning_card_lower [M.Finite] (hr : 1 ≤ M.rank)
    (hB : IsFaultTolerantSpanning M k B) : M.rank + k ≤ B.ncard := by
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  by_contra hlt
  push Not at hlt
  by_cases hBk : B.ncard ≤ k
  · have hFk : B.encard ≤ k := by
      rw [← hBfin.cast_ncard_eq]
      exact Nat.cast_le.mpr hBk
    have hrk := hB.eRk_diff Subset.rfl hFk
    rw [sdiff_self, M.eRk_empty, ← M.cast_rank_eq] at hrk
    have h0 : M.rank = 0 := Nat.cast_injective hrk.symm
    omega
  · push Not at hBk
    have hk_le : (k : ℕ∞) ≤ B.encard := by
      rw [← hBfin.cast_ncard_eq]
      exact Nat.cast_le.mpr hBk.le
    obtain ⟨F, hFB, hFcard⟩ := exists_subset_encard_eq hk_le
    have hFfin : F.Finite := hBfin.subset hFB
    have hFncard : F.ncard = k := by
      rw [← hFfin.cast_ncard_eq] at hFcard
      exact Nat.cast_injective hFcard
    have hrk := hB.eRk_diff hFB hFcard.le
    have hdiff_rk : M.rk (B \ F) = M.rank := by
      rw [← Nat.cast_inj (R := ℕ∞), M.cast_rk_eq (M.isRkFinite_set _), M.cast_rank_eq]
      exact hrk
    have hle : M.rk (B \ F) ≤ (B \ F).ncard := M.rk_le_ncard (hBfin.subset sdiff_subset)
    have hcard_diff : (B \ F).ncard + F.ncard = B.ncard := ncard_sdiff_add_ncard_eq hFB hBfin
    omega

/-- Auxiliary iterative extraction of `m` pairwise-disjoint greedy bases from `B`. -/
private theorem exists_disjoint_bases_seq (hBE : B ⊆ M.E) (m : ℕ) :
    ∃ X : Fin m → Set α,
      (∀ i, M.IsBasis (X i) (B \ ⋃ j : {j : Fin m // j < i}, X j.1)) ∧
      Pairwise (Disjoint on X) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨X, hX, hdisj⟩ := ih
    let R : Set α := B \ ⋃ j : Fin m, X j
    have hRE : R ⊆ M.E := sdiff_subset.trans hBE
    obtain ⟨I, hI⟩ := M.exists_isBasis R hRE
    let X' : Fin (m + 1) → Set α := Fin.snoc (α := fun _ ↦ Set α) X I
    refine ⟨X', fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [X', Fin.snoc_last]
        have hEq : (⋃ j : {j : Fin (m + 1) // j < Fin.last m},
            Fin.snoc (α := fun _ ↦ Set α) X I j.1) = ⋃ j : Fin m, X j := by
          ext x
          simp only [mem_iUnion, Subtype.exists]
          constructor
          · rintro ⟨j, hj, hx⟩
            refine ⟨⟨j.1, hj⟩, ?_⟩
            have hj_eq : j = (⟨j.1, hj⟩ : Fin m).castSucc := by ext; rfl
            rwa [hj_eq, Fin.snoc_castSucc] at hx
          · rintro ⟨j, hx⟩
            exact ⟨j.castSucc, j.is_lt, by simpa using hx⟩
        rw [hEq]
        exact hI
      · simp only [X', Fin.snoc_castSucc]
        have hEq : (⋃ j : {j : Fin (m + 1) // j < i.castSucc},
            Fin.snoc (α := fun _ ↦ Set α) X I j.1) =
            ⋃ j : {j : Fin m // j < i}, X j.1 := by
          ext x
          simp only [mem_iUnion, Subtype.exists]
          constructor
          · rintro ⟨j, hj, hx⟩
            have hjlt : j.1 < m := lt_trans hj i.is_lt
            refine ⟨⟨j.1, hjlt⟩, hj, ?_⟩
            have hj_eq : j = (⟨j.1, hjlt⟩ : Fin m).castSucc := by ext; rfl
            rwa [hj_eq, Fin.snoc_castSucc] at hx
          · rintro ⟨j, hj, hx⟩
            exact ⟨j.castSucc, hj, by simpa using hx⟩
        rw [hEq]
        exact hX i
    · intro i j
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) j
        change Disjoint (X' (Fin.last m)) (X' j.castSucc)
        simp only [X', Fin.snoc_last, Fin.snoc_castSucc]
        rw [Set.disjoint_left]
        intro x hxI hxXj
        have hxR : x ∈ R := hI.subset hxI
        exact hxR.2 (mem_iUnion.mpr ⟨j, hxXj⟩)
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_) j
        · change Disjoint (X' i.castSucc) (X' (Fin.last m))
          simp only [X', Fin.snoc_castSucc, Fin.snoc_last]
          rw [Set.disjoint_right]
          intro x hxI hxXi
          have hxR : x ∈ R := hI.subset hxI
          exact hxR.2 (mem_iUnion.mpr ⟨i, hxXi⟩)
        · change Disjoint (X' i.castSucc) (X' j.castSucc)
          simp only [X', Fin.snoc_castSucc]
          exact hdisj (fun h ↦ hij (congrArg Fin.castSucc h))

/-- **Proposition 3 (`prop:bounds`)**: For any finite matroid `M` with `1 ≤ M.rank`, any `k : ℕ`,
and any `k`-fault-tolerant basis `B` of `M`,
`M.rank + k ≤ B.ncard ≤ (k + 1) * M.rank`. -/
theorem faultTolerantBasis_card_bounds [M.Finite] (hr : 1 ≤ M.rank)
    (hB : IsFaultTolerantBasis M k B) :
    M.rank + k ≤ B.ncard ∧ B.ncard ≤ (k + 1) * M.rank := by
  classical
  refine ⟨faultTolerantSpanning_card_lower hr hB.spanning, ?_⟩
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  obtain ⟨X, hX, hdisj⟩ := exists_disjoint_bases_seq hB.subset_ground (k + 1)
  let B' : Set α := ⋃ i : Fin (k + 1), X i
  have hB'sub : B' ⊆ B := iUnion_subset fun i ↦ (hX i).subset.trans sdiff_subset
  have hB'fin : B'.Finite := hBfin.subset hB'sub
  have hB'card : B'.ncard ≤ (k + 1) * M.rank := by
    have hXi_fin : ∀ i, (X i).Finite := fun i ↦
      hBfin.subset ((hX i).subset.trans sdiff_subset)
    have hXi_le : ∀ i, (X i).ncard ≤ M.rank := fun i ↦ by
      have h1 : M.rk (X i) = (X i).ncard := (hX i).indep.rk_eq_ncard
      rw [← h1]
      exact M.rk_le_rank _
    have hsum : (∑ i : Fin (k + 1), (X i).ncard) ≤ (k + 1) * M.rank := by
      calc ∑ i : Fin (k + 1), (X i).ncard
          ≤ ∑ _i : Fin (k + 1), M.rank := Finset.sum_le_sum fun i _ ↦ hXi_le i
        _ = (k + 1) * M.rank := by simp
    have hunion : B'.ncard ≤ ∑ i : Fin (k + 1), (X i).ncard := by
      have hfin_eq : B' =
          (Finset.univ.biUnion fun i : Fin (k + 1) ↦ (hXi_fin i).toFinset : Set α) := by
        ext x
        simp [B']
      rw [hfin_eq, ncard_coe_finset]
      calc (Finset.univ.biUnion fun i : Fin (k + 1) ↦ (hXi_fin i).toFinset).card
          ≤ ∑ i : Fin (k + 1), ((hXi_fin i).toFinset).card := Finset.card_biUnion_le
        _ = ∑ i : Fin (k + 1), (X i).ncard := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ncard_coe_finset, Finite.coe_toFinset]
    exact hunion.trans hsum
  have hB'sp : IsFaultTolerantSpanning M k B' := by
    rw [isFaultTolerantSpanning_iff_closure]
    refine ⟨hB'sub.trans hB.subset_ground, fun F hFB' hFk ↦ ?_⟩
    have hFfin : F.Finite := hB'fin.subset hFB'
    have hFncard : F.ncard ≤ k := by
      rw [← hFfin.cast_ncard_eq] at hFk
      exact Nat.cast_le.mp hFk
    -- By pigeonhole, some `X i` is disjoint from `F`.
    have hex_i : ∃ i : Fin (k + 1), Disjoint (X i) F := by
      by_contra hall
      push Not at hall
      have hne : ∀ i : Fin (k + 1), (X i ∩ F).Nonempty := fun i ↦
        Set.not_disjoint_iff_nonempty_inter.mp (hall i)
      choose f hf using hne
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne_ij
        exact (hdisj hne_ij).le_bot ⟨(hf i).1, hij ▸ (hf j).1⟩
      have hcard_le : Fintype.card (Fin (k + 1)) ≤ F.ncard := by
        have himg : (range f).ncard = k + 1 := by
          rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [Fintype.card_fin, ← himg]
        exact ncard_le_ncard (range_subset_iff.mpr fun i ↦ (hf i).2) hFfin
      rw [Fintype.card_fin] at hcard_le
      omega
    obtain ⟨i, hi_disj⟩ := hex_i
    have hXi_sub : X i ⊆ B' \ F :=
      subset_sdiff.mpr ⟨subset_iUnion X i, hi_disj⟩
    have hBdiff_sub : B \ B' ⊆ M.closure (X i) := by
      have hsub1 : B \ B' ⊆ B \ ⋃ j : {j : Fin (k + 1) // j < i}, X j.1 := by
        intro x ⟨hxB, hxB'⟩
        refine ⟨hxB, fun hxU ↦ hxB' ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
        exact mem_iUnion.mpr ⟨j.1, hj⟩
      exact hsub1.trans (hX i).subset_closure
    have hBF_sub : B \ F ⊆ M.closure (B' \ F) := by
      intro x ⟨hxB, hxF⟩
      by_cases hxB' : x ∈ B'
      · exact M.subset_closure (B' \ F) (sdiff_subset.trans (hB'sub.trans hB.subset_ground))
          ⟨hxB', hxF⟩
      · exact M.closure_subset_closure hXi_sub (hBdiff_sub ⟨hxB, hxB'⟩)
    have hBF_cl : M.closure (B \ F) = M.E :=
      ((isFaultTolerantSpanning_iff_closure.mp hB.spanning).2 F (hFB'.trans hB'sub) hFk)
    refine le_antisymm (M.closure_subset_ground _) ?_
    rw [← hBF_cl]
    exact (M.closure_subset_closure hBF_sub).trans_eq (M.closure_closure _)
  have hle : B.encard ≤ B'.encard := (isFaultTolerantBasis_iff.mp hB).2 B' hB'sp
  rw [← hBfin.cast_ncard_eq, ← hB'fin.cast_ncard_eq, Nat.cast_le] at hle
  exact hle.trans hB'card

end Bounds

section Tightness

/-- Tightness of the lower bound in `prop:bounds`: for `1 ≤ r`, `k : ℕ`, and `r + k ≤ n`,
the uniform matroid `Matroid.unif r n` has rank `r` and admits a `k`-fault-tolerant basis of
cardinality `r + k`. -/
theorem bounds_lower_tight {r k n : ℕ} (hr : 1 ≤ r) (hn : r + k ≤ n) :
    (Matroid.unif r n).rank = r ∧
      ∃ B : Set (Fin n), IsFaultTolerantBasis (Matroid.unif r n) k B ∧ B.ncard = r + k := by
  have hrank : (Matroid.unif r n).rank = r := by
    rw [Matroid.unif_def, Matroid.rank_def, Matroid.unifOn_eRank_eq,
      encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hle : (r : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr (by omega)
    rw [min_eq_right hle, ENat.toNat_natCast]
  refine ⟨hrank, ?_⟩
  let B : Set (Fin n) := {i : Fin n | i.1 < r + k}
  have hBcard : B.ncard = r + k := by
    have hEq : B = (Finset.univ.filter (fun i : Fin n ↦ i.1 < r + k) : Set (Fin n)) := by
      ext i; simp [B]
    rw [hEq, ncard_coe_finset]
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r + k)).card =
        (Finset.range (r + k)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hlt : j < r + k := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hlt hn⟩, by simp [hlt], rfl⟩
    simpa using hbij
  have hBsp : IsFaultTolerantSpanning (Matroid.unif r n) k B := by
    rw [isFaultTolerantSpanning_iff_rk]
    refine ⟨subset_univ _, fun F hFB hFk ↦ ?_⟩
    have hBfin : B.Finite := Set.toFinite B
    have hFfin : F.Finite := hBfin.subset hFB
    have hFncard : F.ncard ≤ k := by
      rw [← hFfin.cast_ncard_eq] at hFk
      exact Nat.cast_le.mp hFk
    have hdiff : (B \ F).ncard + F.ncard = B.ncard := ncard_sdiff_add_ncard_eq hFB hBfin
    rw [hrank, Matroid.unif_def, Matroid.unifOn_rk_eq finite_univ, inter_univ]
    exact min_eq_right (by omega)
  refine ⟨B, isFaultTolerantBasis_iff.mpr ⟨hBsp, fun B' hB' ↦ ?_⟩, hBcard⟩
  have hfinB : B.Finite := Set.toFinite B
  have hfinB' : B'.Finite := Set.toFinite B'
  rw [← hfinB.cast_ncard_eq, ← hfinB'.cast_ncard_eq, Nat.cast_le, hBcard, ← hrank]
  exact faultTolerantSpanning_card_lower (by omega) hB'

/-- Tightness of the upper bound in `prop:bounds`: for any `r : ℕ` and `k < n`, the linear matroid
over `ℝ` on `E = { (j + 1) • e_i | i : Fin r, j : Fin n }` has rank `r` and admits a
`k`-fault-tolerant basis of cardinality `(k + 1) * r`. -/
theorem bounds_upper_tight {r k n : ℕ} (hkn : k < n) :
    let v : Fin r × Fin n → (Fin r → ℝ) := fun p ↦ ((p.2.1 + 1 : ℕ) : ℝ) • Pi.single p.1 1
    let M : Matroid (Fin r × Fin n) := Matroid.vectorMatroid ℝ v Set.univ
    M.rank = r ∧
      ∃ B : Set (Fin r × Fin n), IsFaultTolerantBasis M k B ∧ B.ncard = (k + 1) * r := by
  classical
  intro v M
  have hspan_eq : ∀ S : Set (Fin r × Fin n),
      Submodule.span ℝ (v '' S) =
        Submodule.span ℝ
          ((fun i : Fin r ↦ (Pi.single i (1 : ℝ) : Fin r → ℝ)) '' (Prod.fst '' S)) := by
    intro S
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, hpS, rfl⟩
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨p.1, ⟨p, hpS, rfl⟩, rfl⟩)
    · rintro _ ⟨i, ⟨p, hpS, rfl⟩, rfl⟩
      have hne : ((p.2.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hmem : v p ∈ Submodule.span ℝ (v '' S) := Submodule.subset_span ⟨p, hpS, rfl⟩
      have hsmul := Submodule.smul_mem _ (((p.2.1 + 1 : ℕ) : ℝ)⁻¹) hmem
      dsimp only [v] at hsmul
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  have hrk_eq : ∀ S : Set (Fin r × Fin n), M.rk S = (Prod.fst '' S).ncard := by
    intro S
    have hex : ∀ i : Prod.fst '' S, ∃ p ∈ S, p.1 = i.1 := fun ⟨i, hi⟩ ↦ hi
    choose g hgS hgfst using hex
    let I : Set (Fin r × Fin n) := Set.range g
    have hIS : I ⊆ S := by
      rintro _ ⟨i, rfl⟩
      exact hgS i
    have hI_inj : Function.Injective g := fun i j hij ↦
      Subtype.ext ((hgfst i).symm.trans (congrArg Prod.fst hij |>.trans (hgfst j)))
    have hI_indep : M.Indep I := by
      rw [Matroid.vectorMatroid_indep_iff]
      refine ⟨subset_univ _, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc x
      have hx_eval := congrFun hc x.1.1
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v, smul_eq_mul,
        Pi.single_apply] at hx_eval
      have hsingle : ∀ y : I, y ≠ x → y.1.1 ≠ x.1.1 := by
        intro y hy heq
        obtain ⟨iy, hiy⟩ := y.2
        obtain ⟨ix, hix⟩ := x.2
        apply hy
        apply Subtype.ext
        rw [← hiy, ← hix]
        congr 1
        apply Subtype.ext
        rw [← hgfst iy, ← hgfst ix, hiy, hix, heq]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [(hsingle y hy).symm]) (by simp)] at hx_eval
      simp only [↓reduceIte, mul_one] at hx_eval
      have hne : ((x.1.2.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (mul_eq_zero.mp hx_eval).resolve_right hne
    have hI_basis : M.IsBasis I S := by
      refine hI_indep.isBasis_of_subset_of_subset_closure hIS fun p hpS ↦ ?_
      have hmem_cl : p ∈ M.closure I ↔ v p ∈ Submodule.span ℝ (v '' I) := by
        dsimp only [M]
        simp [Matroid.mem_vectorMatroid_closure_iff]
      rw [hmem_cl, hspan_eq]
      have hfst_eq : Prod.fst '' I = Prod.fst '' S := by
        ext i
        simp only [I, mem_image, mem_range, exists_exists_eq_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hgfst j ▸ j.2, fun hi ↦ ⟨⟨i, hi⟩, hgfst ⟨i, hi⟩⟩⟩
      rw [hfst_eq, ← hspan_eq]
      exact Submodule.subset_span ⟨p, hpS, rfl⟩
    rw [hI_basis.rk_eq_ncard]
    dsimp only [I]
    rw [ncard_range_of_injective hI_inj, Nat.card_coe_set_eq]
  have hrank : M.rank = r := by
    rw [← M.rk_ground]
    have hE : M.E = Set.univ := rfl
    rw [hE, hrk_eq]
    have hfst : Prod.fst '' (Set.univ : Set (Fin r × Fin n)) = Set.univ := by
      ext i
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨(i, ⟨0, by omega⟩), rfl⟩
    rw [hfst, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsp_iff : ∀ S : Set (Fin r × Fin n),
      IsFaultTolerantSpanning M k S ↔ ∀ i : Fin r, k + 1 ≤ ({p ∈ S | p.1 = i}).ncard := by
    intro S
    rw [isFaultTolerantSpanning_iff_rk]
    have hE : M.E = Set.univ := rfl
    simp only [hE, subset_univ, true_and, hrank, hrk_eq]
    constructor
    · intro h i
      by_contra hlt
      push Not at hlt
      let F : Set (Fin r × Fin n) := {p ∈ S | p.1 = i}
      have hFS : F ⊆ S := fun _ hp ↦ hp.1
      have hFfin : F.Finite := Set.toFinite F
      have hFk : F.encard ≤ k := by
        rw [← hFfin.cast_ncard_eq]
        dsimp only [F]
        exact Nat.cast_le.mpr (by omega)
      have hcard := h F hFS hFk
      have hnotmem : i ∉ Prod.fst '' (S \ F) := by
        rintro ⟨p, ⟨hpS, hpF⟩, rfl⟩
        exact hpF ⟨hpS, rfl⟩
      have hlt_univ : (Prod.fst '' (S \ F)).ncard < (Set.univ : Set (Fin r)).ncard :=
        ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦
          hnotmem (hEq ▸ mem_univ i)⟩) finite_univ
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt_univ
      omega
    · intro h F hFS hFk
      have hFfin : F.Finite := Set.toFinite F
      have hFncard : F.ncard ≤ k := by
        rw [← hFfin.cast_ncard_eq] at hFk
        exact Nat.cast_le.mp hFk
      have hfst : Prod.fst '' (S \ F) = Set.univ := by
        ext i
        simp only [mem_image, mem_sdiff, mem_univ, iff_true]
        by_contra hnone
        push Not at hnone
        have hsub : {p ∈ S | p.1 = i} ⊆ F := fun p ⟨hpS, hpi⟩ ↦ by
          by_contra hpF
          exact hnone p ⟨hpS, hpF⟩ hpi
        have hle := ncard_le_ncard hsub hFfin
        have := h i
        omega
      rw [hfst, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hrank, ?_⟩
  let B : Set (Fin r × Fin n) := {p | p.2.1 < k + 1}
  have hslice_B : ∀ i : Fin r, ({p ∈ B | p.1 = i}).ncard = k + 1 := by
    intro i
    have hEq : {p ∈ B | p.1 = i} =
        (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1 ∧ p.1 = i) :
          Set (Fin r × Fin n)) := by
      ext p; simp [B]
    rw [hEq, ncard_coe_finset]
    have hbij : (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1 ∧ p.1 = i)).card =
        (Finset.range (k + 1)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_range.mpr hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) (Fin.ext h)
      · intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        refine ⟨(i, ⟨j, by omega⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hlt
    simpa using hbij
  have hBcard : B.ncard = (k + 1) * r := by
    have hpart : (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1)).card =
        ∑ i : Fin r,
          (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1 ∧ p.1 = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hij (hp1.2.symm.trans hp2.2)
    have hB_fin : B = (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1) :
        Set (Fin r × Fin n)) := by
      ext p; simp [B]
    rw [hB_fin, ncard_coe_finset, hpart]
    have hterm : ∀ i : Fin r,
        (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1 ∧ p.1 = i)).card = k + 1 := by
      intro i
      have := hslice_B i
      have hEq' : {p ∈ B | p.1 = i} =
          (Finset.univ.filter (fun p : Fin r × Fin n ↦ p.2.1 < k + 1 ∧ p.1 = i) :
            Set (Fin r × Fin n)) := by
        ext p; simp [B]
      rwa [hEq', ncard_coe_finset] at this
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp [mul_comm]
  have hBsp : IsFaultTolerantSpanning M k B := (hsp_iff B).mpr fun i ↦ (hslice_B i).ge
  refine ⟨B, isFaultTolerantBasis_iff.mpr ⟨hBsp, fun B' hB' ↦ ?_⟩, hBcard⟩
  have hB'ge : (k + 1) * r ≤ B'.ncard := by
    have hB'fin : B'.Finite := Set.toFinite B'
    have hpart : B'.ncard = ∑ i : Fin r, ({p ∈ B' | p.1 = i}).ncard := by
      have hEq : hB'fin.toFinset =
          Finset.univ.biUnion (fun i : Fin r ↦ hB'fin.toFinset.filter (fun p ↦ p.1 = i)) := by
        ext p; simp
      calc B'.ncard = hB'fin.toFinset.card := by rw [← ncard_coe_finset, Finite.coe_toFinset]
        _ = (Finset.univ.biUnion (fun i : Fin r ↦ hB'fin.toFinset.filter (fun p ↦ p.1 = i))).card :=
            congrArg Finset.card hEq
        _ = ∑ i : Fin r, (hB'fin.toFinset.filter (fun p ↦ p.1 = i)).card := by
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact hij (hp1.2.symm.trans hp2.2)
        _ = ∑ i : Fin r, ({p ∈ B' | p.1 = i}).ncard := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hS : {p ∈ B' | p.1 = i} =
                (hB'fin.toFinset.filter (fun p ↦ p.1 = i) : Set (Fin r × Fin n)) := by
              ext p; simp
            rw [hS, ncard_coe_finset]
    rw [hpart]
    calc (k + 1) * r = ∑ _i : Fin r, (k + 1) := by simp [mul_comm]
      _ ≤ ∑ i : Fin r, ({p ∈ B' | p.1 = i}).ncard :=
        Finset.sum_le_sum fun i _ ↦ (hsp_iff B').mp hB' i
  have hfinB : B.Finite := Set.toFinite B
  have hfinB' : B'.Finite := Set.toFinite B'
  rw [← hfinB.cast_ncard_eq, ← hfinB'.cast_ncard_eq, Nat.cast_le, hBcard]
  exact hB'ge

end Tightness

section MinBase

variable {α : Type*} {M : Matroid α} {k : ℕ} {B : Set α}

/-- **Observation 2 (`obs:minbase`)**: Let `M` be a finite matroid of rank `r ≥ 1`, `k ≥ 0`, and
`B ⊆ M.E` a set of cardinality `k + M.rank`. Then `B` is a `k`-fault-tolerant basis of `M` if and
only if `B` is `M.rank`-uniform. -/
theorem isFaultTolerantBasis_iff_isUniformSet_of_card_eq [M.Finite] (hr : 1 ≤ M.rank)
    (hBE : B ⊆ M.E) (hBcard : B.ncard = k + M.rank) :
    IsFaultTolerantBasis M k B ↔ IsUniformSet M M.rank B := by
  have hBfin : B.Finite := M.ground_finite.subset hBE
  constructor
  · intro hB
    rw [isUniformSet_iff_rk]
    refine ⟨by omega, hBE, ?_, fun X hXB hXcard ↦ ?_⟩
    · have hrk := hB.spanning.eRk_eq
      rw [← M.cast_rk_eq (M.isRkFinite_set B), ← M.cast_rank_eq] at hrk
      exact Nat.cast_injective hrk
    · let F : Set α := B \ X
      have hFB : F ⊆ B := sdiff_subset
      have hFfin : F.Finite := hBfin.subset hFB
      have hdiff : F.ncard + X.ncard = B.ncard := ncard_sdiff_add_ncard_eq hXB hBfin
      have hFcard : F.encard ≤ k := by
        rw [← hFfin.cast_ncard_eq]
        exact Nat.cast_le.mpr (by omega)
      have hBX : B \ F = X := sdiff_sdiff_eq_self hXB
      have hrk := (isFaultTolerantSpanning_iff_rk.mp hB.spanning).2 F hFB hFcard
      rwa [hBX] at hrk
  · intro hU
    have hU' := isUniformSet_iff_rk.mp hU
    have hsp : IsFaultTolerantSpanning M k B := by
      rw [isFaultTolerantSpanning_iff_rk]
      refine ⟨hBE, fun F hFB hFk ↦ ?_⟩
      have hFfin : F.Finite := hBfin.subset hFB
      have hFncard : F.ncard ≤ k := by
        rw [← hFfin.cast_ncard_eq] at hFk
        exact Nat.cast_le.mp hFk
      have hdiff : (B \ F).ncard + F.ncard = B.ncard := ncard_sdiff_add_ncard_eq hFB hBfin
      have hge : (M.rank : ℕ∞) ≤ (B \ F).encard := by
        rw [← (hBfin.subset sdiff_subset).cast_ncard_eq]
        exact Nat.cast_le.mpr (by omega)
      obtain ⟨X, hXsub, hXenc⟩ := exists_subset_encard_eq hge
      have hXfin : X.Finite := (hBfin.subset sdiff_subset).subset hXsub
      have hXncard : X.ncard = M.rank := by
        rw [← hXfin.cast_ncard_eq] at hXenc
        exact Nat.cast_injective hXenc
      have hXrk : M.rk X = M.rank := hU'.2.2.2 X (hXsub.trans sdiff_subset) hXncard
      exact le_antisymm (M.rk_le_rank _) (hXrk ▸ M.rk_mono hXsub)
    refine isFaultTolerantBasis_iff.mpr ⟨hsp, fun B' hB' ↦ ?_⟩
    have hB'fin : B'.Finite := M.ground_finite.subset hB'.subset_ground
    rw [← hBfin.cast_ncard_eq, ← hB'fin.cast_ncard_eq, Nat.cast_le, hBcard, Nat.add_comm]
    exact faultTolerantSpanning_card_lower hr hB'

end MinBase

end Papers.arxiv_2506_22010
