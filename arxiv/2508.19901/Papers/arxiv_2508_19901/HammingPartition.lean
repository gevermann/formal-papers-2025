module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Heering, Vladislav Taranchuk,
   "Line-parallelisms of PG$(n, 2)$ from Preparata-like codes", arXiv:2508.19901,
   https://arxiv.org/abs/2508.19901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.LinearAlgebra.Projectivization.Parallelism
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Preparata-Like Codes, Hamming Code Partitions, and Induced Line-Parallelisms

This module formalizes Section 1.2, Theorem 1.1, Section 3, and
Corollary 3.1 of Philipp Heering and Vladislav Taranchuk,
*Line-parallelisms of $\mathrm{PG}(n, 2)$ from Preparata-like codes* (`arXiv:2508.19901`):

1. **Preparata-like codes (`Papers.arxiv_2508_19901.IsPreparataLikeCode`)**: binary codes
   $P_n \subseteq \mathbb{F}_2^{2^n - 1}$ of cardinality $2^{2^n - 2n}$ and Hamming minimum
   distance $5$ (which necessarily forces $3 \le n$, and `Even n` when $P_n \subseteq H_n$).
2. **Partitioning the binary linear Hamming code (`hamming_partition_of_preparataLike`)**:
   any Preparata-like code $P_n$ contained in `TauCeti.binaryHammingCode n` admits a partition of
   `TauCeti.binaryHammingCode n` into $2^{n - 1}$ additive translates $P_n + t$ ($t \in H_n$).
3. **Induced line-parallelisms of $\mathrm{PG}(n - 1, 2)$**
   (`parallelism_of_preparataLike_partition`, `exists_isLineParallelism_of_preparataLike`,
   `exists_isLineParallelism_of_preparataLike_embed`): the weight-$3$ words in the $2^{n - 1} - 1$
   translates not containing $0$ in any partition of `TauCeti.binaryHammingCode n` into translates
   of a Preparata-like code form a `Projectivization.IsLineParallelism` on
   `ℙ (ZMod 2) (Fin n → ZMod 2)`.

## Main declarations

* `Papers.arxiv_2508_19901.IsPreparataLikeCode`: binary Preparata-like code predicate.
* `Papers.arxiv_2508_19901.IsPreparataLikeCode.three_le_dim`: parameter bound $3 \le n$.
* `Papers.arxiv_2508_19901.hamming_partition_of_preparataLike`: Theorem 1.1.
* `Papers.arxiv_2508_19901.lineEquivWeightThreeHamming`: bijection between lines of
  $\mathrm{PG}(n - 1, 2)$ and weight-$3$ words of `TauCeti.binaryHammingCode n`.
* `Papers.arxiv_2508_19901.parallelism_of_preparataLike_partition`,
  `Papers.arxiv_2508_19901.exists_isLineParallelism_of_preparataLike`,
  `Papers.arxiv_2508_19901.exists_isLineParallelism_of_preparataLike_embed`: Corollary 3.1.

## Source correspondence

* Section 1.2 (`Parallelisms_Vlad_Philipp.tex:141`): `IsPreparataLikeCode`,
  `IsPreparataLikeCode.even_of_subset_binaryHammingCode`.
* Theorem 1.1 / Section 3 (`\label{T: Partition}`, lines 163–165, 440–458):
  `hamming_partition_of_preparataLike`.
* Section 1.3 & Corollary 3.1 (`\label{C: parallelisms}`, lines 174–176, 461–463):
  `lineEquivWeightThreeHamming`, `parallelism_of_preparataLike_partition`,
  `exists_isLineParallelism_of_preparataLike`, `exists_isLineParallelism_of_preparataLike_embed`.

## Formalization Notes

None for the results in this module (`Theorem 1.1` and `Corollary 3.1`); see
`README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2508_19901

open Finset Projectivization
open scoped LinearAlgebra.Projectivization

section PreparataDefinition

/-- A binary code $P \subseteq \mathbb{F}_2^{2^n - 1}$ (modeled on
`TauCeti.NonzeroBitVec n → ZMod 2`) is *Preparata-like* if $|P| = 2^{2^n - 2n}$ and its Hamming
minimum distance equals `5`. -/
@[expose]
def IsPreparataLikeCode (n : ℕ) (P : Set (TauCeti.NonzeroBitVec n → ZMod 2)) : Prop :=
  Nat.card P = 2 ^ (2 ^ n - 2 * n) ∧ P.hammingMinDist = 5

/-- Definitional unfolding of `IsPreparataLikeCode`. -/
lemma isPreparataLikeCode_def (n : ℕ) (P : Set (TauCeti.NonzeroBitVec n → ZMod 2)) :
    IsPreparataLikeCode n P =
      (Nat.card P = 2 ^ (2 ^ n - 2 * n) ∧ P.hammingMinDist = 5) :=
  rfl

/-- Characterization of `IsPreparataLikeCode`. -/
@[simp, grind =]
lemma isPreparataLikeCode_iff {n : ℕ} {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} :
    IsPreparataLikeCode n P ↔ Nat.card P = 2 ^ (2 ^ n - 2 * n) ∧ P.hammingMinDist = 5 :=
  Iff.rfl

private lemma zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmodTwo_sub_eq_add {ι : Type*} (u v : ι → ZMod 2) : u - v = u + v := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  generalize u i = a
  generalize v i = b
  revert a b; decide

private lemma two_mul_add_one_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ 3 ≤ 2 ^ (3 + k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 3 + (k + 1) = (3 + k) + 1 by omega, pow_succ]
    omega

private lemma natCard_eq_two_pow_sub_of_nontrivial {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 2 ≤ 2 ^ (2 ^ n - 2 * n)) : 3 ≤ n := by
  by_contra hlt
  have hn2 : n ≤ 2 := by omega
  rcases Nat.le_iff_lt_or_eq.mp hn2 with hlt2 | rfl
  · have hn1_eq : n = 1 := by omega
    subst hn1_eq
    exact absurd hn (by decide)
  · exact absurd hn (by decide)

/-- Every Preparata-like code is nontrivial and hence nonempty. -/
lemma IsPreparataLikeCode.nontrivial {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P) :
    P.Nontrivial :=
  Set.hammingMinDist_pos_iff.mp (by rw [hP.2]; decide)

/-- A Preparata-like code of length $2^n - 1$ necessarily satisfies $3 \le n$. -/
lemma IsPreparataLikeCode.three_le_dim {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P) :
    3 ≤ n := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨x, _, y, _, hxy⟩ := hP.nontrivial
    exact absurd (Subsingleton.elim x y) hxy
  · let _ : Fintype P := Fintype.ofFinite P
    have h2 : 2 ≤ Nat.card P := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hP.nontrivial
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩
    rw [hP.1] at h2
    exact natCard_eq_two_pow_sub_of_nontrivial (Nat.pos_of_ne_zero hn0) h2

/-- Any additive translate of a Preparata-like code is again a Preparata-like code. -/
lemma IsPreparataLikeCode.translate {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    (t : TauCeti.NonzeroBitVec n → ZMod 2) :
    IsPreparataLikeCode n ((· + t) '' P) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun c : TauCeti.NonzeroBitVec n → ZMod 2 ↦ c + t) :=
      fun a b h ↦ add_right_cancel h
    rw [Nat.card_image_of_injective hinj P, hP.1]
  · rw [Set.hammingMinDist_image (fun c ↦ c + t) fun x _ y _ _ ↦ ?_, hP.2]
    simp only [TauCeti.hammingDist_eq_hammingNorm_sub, add_sub_add_right_eq_sub]

/-- Any two distinct words in a Preparata-like code have Hamming distance at least `5`. -/
lemma IsPreparataLikeCode.five_le_hammingDist {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    {x y : TauCeti.NonzeroBitVec n → ZMod 2} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    5 ≤ hammingDist x y :=
  hP.2 ▸ Set.hammingMinDist_le hx hy hxy

end PreparataDefinition

section HammingPartition

private lemma partition_of_card_of_five_le_hammingDist {n : ℕ} (hn3 : 3 ≤ n)
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)}
    (hcard : Nat.card P = 2 ^ (2 ^ n - 2 * n))
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hPH : P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    ∃ T : Set (TauCeti.NonzeroBitVec n → ZMod 2),
      T ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2)) ∧
      Nat.card T = 2 ^ (n - 1) ∧
      (∀ t ∈ T, ((· + t) '' P) ⊆ (TauCeti.binaryHammingCode n : Set _)) ∧
      T.PairwiseDisjoint (fun t ↦ (· + t) '' P) ∧
      ⋃ t ∈ T, (· + t) '' P = (TauCeti.binaryHammingCode n : Set _) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let e1Vec : Fin n → ZMod 2 := Pi.single ⟨0, hn1⟩ 1
  have he1_ne : e1Vec ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn1⟩
    simp [e1Vec] at h0
  let e1 : TauCeti.NonzeroBitVec n := ⟨e1Vec, he1_ne⟩
  let A := { v : Fin n → ZMod 2 // v ≠ 0 ∧ v ⟨0, hn1⟩ = 0 }
  let eA : A ≃ TauCeti.NonzeroBitVec (n - 1) :=
    { toFun := fun v ↦
        ⟨fun i ↦ v.1 ⟨i.1 + 1, by omega⟩, fun h ↦ v.2.1 (funext fun j ↦ by
          rcases Nat.eq_zero_or_pos j.1 with hj | hj
          · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
            rw [hj0, v.2.2]; rfl
          · have hlt : j.1 - 1 < n - 1 := by omega
            have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by
              ext; simp; omega
            have h0 := congrFun h ⟨j.1 - 1, hlt⟩
            simpa [hj_eq] using h0)⟩
      invFun := fun w ↦
        ⟨fun j ↦ if hj : j.1 = 0 then 0 else w.1 ⟨j.1 - 1, by omega⟩,
          fun h ↦ w.2 (funext fun i ↦ by
            have h0 := congrFun h ⟨i.1 + 1, by omega⟩
            simpa using h0),
          by simp⟩
      left_inv := fun v ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
          simp [hj0, v.2.2]
        · have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by
            ext; simp; omega
          simp only [hj, ↓reduceDIte]
          exact congrArg v.1 hj_eq)
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by simp) }
  have hcard_A : Nat.card A = 2 ^ (n - 1) - 1 := by
    rw [Nat.card_congr eA]
    exact TauCeti.natCard_nonzeroBitVec (n - 1)
  let tFun : Option A → (TauCeti.NonzeroBitVec n → ZMod 2)
    | none => 0
    | some α =>
      let a : TauCeti.NonzeroBitVec n := ⟨α.1, α.2.1⟩
      let ea : TauCeti.NonzeroBitVec n :=
        ⟨e1Vec + α.1, fun h ↦ by
          have h0 := congrFun h ⟨0, hn1⟩
          simp [e1Vec, α.2.2] at h0⟩
      Pi.single e1 (1 : ZMod 2) + Pi.single a (1 : ZMod 2) + Pi.single ea (1 : ZMod 2)
  have htFun_ham : ∀ o : Option A, tFun o ∈ TauCeti.binaryHammingCode n := by
    intro o
    cases o with
    | none => exact (TauCeti.binaryHammingCode n).zero_mem
    | some α =>
      let a : TauCeti.NonzeroBitVec n := ⟨α.1, α.2.1⟩
      let ea : TauCeti.NonzeroBitVec n :=
        ⟨e1Vec + α.1, fun h ↦ by
          have h0 := congrFun h ⟨0, hn1⟩
          simp [e1Vec, α.2.2] at h0⟩
      rw [TauCeti.mem_binaryHammingCode_iff]
      have hsingle : ∀ v : TauCeti.NonzeroBitVec n,
          ∑ u : TauCeti.NonzeroBitVec n,
            ((@Pi.single _ (fun _ ↦ ZMod 2) _ _ v (1 : ZMod 2)) u) • u.1 = v.1 := fun v ↦ by
        rw [Fintype.sum_eq_single v]
        · simp
        · intro u hu; simp [hu]
      have htf : ∀ u : TauCeti.NonzeroBitVec n, tFun (some α) u =
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ e1 (1 : ZMod 2) u) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2) u) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2) u) := fun _ ↦ rfl
      have hsum : ∑ u : TauCeti.NonzeroBitVec n, tFun (some α) u • u.1 =
          e1.1 + a.1 + ea.1 := by
        calc ∑ u : TauCeti.NonzeroBitVec n, tFun (some α) u • u.1
            = ∑ u : TauCeti.NonzeroBitVec n,
                ((@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ e1 (1 : ZMod 2) u) • u.1 +
                 (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2) u) • u.1 +
                 (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2) u) • u.1) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [htf u, add_smul, add_smul]
          _ = (∑ u, (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ e1 (1 : ZMod 2) u) • u.1) +
              (∑ u, (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2) u) • u.1) +
              (∑ u, (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2) u) • u.1) := by
                simp only [Finset.sum_add_distrib]
          _ = e1.1 + a.1 + ea.1 := by
                rw [hsingle e1, hsingle a, hsingle ea]
      rw [hsum]
      ext i
      simp only [e1, a, ea, Pi.add_apply, Pi.zero_apply]
      generalize e1Vec i = p
      generalize α.1 i = q
      revert p q; decide
  have he1_ne_a : ∀ α : A, e1.1 ≠ α.1 := fun α h ↦ by
    have h0 := congrFun h ⟨0, hn1⟩
    simp [e1Vec, e1, α.2.2] at h0
  have he1_ne_ea : ∀ α : A, e1.1 ≠ e1Vec + α.1 := fun α h ↦ by
    apply α.2.1
    have h0 := congrArg (· - e1Vec) h
    simpa [e1, add_sub_cancel_left] using h0.symm
  have ha_ne_ea : ∀ α : A, α.1 ≠ e1Vec + α.1 := fun α h ↦ by
    have h0 := congrFun h ⟨0, hn1⟩
    simp [e1Vec, α.2.2] at h0
  have hwt_some : ∀ α : A, hammingNorm (tFun (some α)) = 3 := by
    intro α
    let a : TauCeti.NonzeroBitVec n := ⟨α.1, α.2.1⟩
    let ea : TauCeti.NonzeroBitVec n :=
      ⟨e1Vec + α.1, fun h ↦ by
        have h0 := congrFun h ⟨0, hn1⟩
        simp [e1Vec, α.2.2] at h0⟩
    have ha1 : e1 ≠ a := fun h ↦ he1_ne_a α (congrArg Subtype.val h)
    have hea1 : e1 ≠ ea := fun h ↦ he1_ne_ea α (congrArg Subtype.val h)
    have haea : a ≠ ea := fun h ↦ ha_ne_ea α (congrArg Subtype.val h)
    have hfilt : (Finset.univ.filter fun u : TauCeti.NonzeroBitVec n ↦ tFun (some α) u ≠ 0) =
        {e1, a, ea} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have htf : tFun (some α) u =
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ e1 (1 : ZMod 2) u) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2) u) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2) u) := rfl
      rw [htf]
      by_cases hu1 : u = e1
      · subst hu1; simp [ha1, hea1]
      · by_cases hu2 : u = a
        · subst hu2; simp [hu1, haea]
        · by_cases hu3 : u = ea
          · subst hu3; simp [hu1, hu2]
          · simp [hu1, hu2, hu3]
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem, Finset.card_pair haea]
    simp [ha1, hea1]
  have hwt_diff : ∀ α β : A, α ≠ β → hammingNorm (tFun (some α) + tFun (some β)) = 4 := by
    intro α β hab
    let a : TauCeti.NonzeroBitVec n := ⟨α.1, α.2.1⟩
    let ea : TauCeti.NonzeroBitVec n :=
      ⟨e1Vec + α.1, fun h ↦ by
        have h0 := congrFun h ⟨0, hn1⟩
        simp [e1Vec, α.2.2] at h0⟩
    let b : TauCeti.NonzeroBitVec n := ⟨β.1, β.2.1⟩
    let eb : TauCeti.NonzeroBitVec n :=
      ⟨e1Vec + β.1, fun h ↦ by
        have h0 := congrFun h ⟨0, hn1⟩
        simp [e1Vec, β.2.2] at h0⟩
    have hsum : tFun (some α) + tFun (some β) =
        (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2)) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2)) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ b (1 : ZMod 2)) +
          (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ eb (1 : ZMod 2)) := by
      ext u
      simp only [tFun, Pi.add_apply]
      generalize (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ e1 (1 : ZMod 2)) u = p1
      generalize (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ a (1 : ZMod 2)) u = p2
      generalize (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ ea (1 : ZMod 2)) u = p3
      generalize (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ b (1 : ZMod 2)) u = p4
      generalize (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ eb (1 : ZMod 2)) u = p5
      revert p1 p2 p3 p4 p5; decide
    have hab_val : a ≠ b := fun h ↦
      hab (Subtype.ext (congrArg (fun v : TauCeti.NonzeroBitVec n ↦ v.1) h))
    have haeb : a ≠ eb := fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) ⟨0, hn1⟩
      simp [a, eb, e1Vec, α.2.2, β.2.2] at h0
    have heab : ea ≠ b := fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) ⟨0, hn1⟩
      simp [ea, b, e1Vec, α.2.2, β.2.2] at h0
    have hea_eb : ea ≠ eb := fun h ↦ hab (Subtype.ext <| by
      have hval := congrArg Subtype.val h
      exact add_left_cancel hval)
    have ha_ea : a ≠ ea := fun h ↦ ha_ne_ea α (congrArg Subtype.val h)
    have hb_eb : b ≠ eb := fun h ↦ ha_ne_ea β (congrArg Subtype.val h)
    have hfilt : (Finset.univ.filter fun u : TauCeti.NonzeroBitVec n ↦
        (tFun (some α) + tFun (some β)) u ≠ 0) = {a, ea, b, eb} := by
      ext u
      rw [hsum]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Pi.add_apply]
      by_cases hu1 : u = a
      · subst hu1; simp [ha_ea, hab_val, haeb]
      · by_cases hu2 : u = ea
        · subst hu2; simp [hu1, heab, hea_eb]
        · by_cases hu3 : u = b
          · subst hu3; simp [hu1, hu2, hb_eb]
          · by_cases hu4 : u = eb
            · subst hu4; simp [hu1, hu2, hu3]
            · simp [hu1, hu2, hu3, hu4]
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hb_eb]
    · simp [heab, hea_eb]
    · simp [ha_ea, hab_val, haeb]
  have htFun_inj : Function.Injective tFun := by
    intro o1 o2 h
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some β =>
        exfalso
        have hw := hwt_some β
        rw [← h] at hw
        simp [tFun] at hw
    | some α =>
      cases o2 with
      | none =>
        exfalso
        have hw := hwt_some α
        rw [h] at hw
        simp [tFun] at hw
      | some β =>
        by_contra hne
        have hαβ : α ≠ β := fun h0 ↦ hne (congrArg some h0)
        have hw := hwt_diff α β hαβ
        rw [h] at hw
        have hsum0 : tFun (some β) + tFun (some β) = 0 := funext fun u ↦ zmodTwo_add_self _
        rw [hsum0] at hw
        simp at hw
  let T : Set (TauCeti.NonzeroBitVec n → ZMod 2) := Set.range tFun
  have hdisj : T.PairwiseDisjoint (fun t ↦ (· + t) '' P) := by
    rintro _ ⟨o1, rfl⟩ _ ⟨o2, rfl⟩ hne
    change Disjoint ((· + tFun o1) '' P) ((· + tFun o2) '' P)
    rw [Set.disjoint_left]
    rintro _ ⟨c1, hc1, rfl⟩ ⟨c2, hc2, hceq⟩
    have hceq' : c1 + tFun o1 = c2 + tFun o2 := hceq.symm
    have hc12 : c1 + c2 = tFun o1 + tFun o2 := by
      ext u
      have hu := congrFun hceq' u
      simp only [Pi.add_apply] at hu ⊢
      generalize c1 u = a1 at hu ⊢
      generalize c2 u = a2 at hu ⊢
      generalize tFun o1 u = b1 at hu ⊢
      generalize tFun o2 u = b2 at hu ⊢
      revert a1 a2 b1 b2 hu; decide
    have hnorm : hammingNorm (c1 + c2) = hammingDist c1 c2 := by
      rw [TauCeti.hammingDist_eq_hammingNorm_sub, zmodTwo_sub_eq_add]
    have hcne : c1 ≠ c2 := by
      rintro rfl
      have htf : tFun o1 = tFun o2 := add_left_cancel hceq'
      exact hne htf
    have h5 : 5 ≤ hammingNorm (tFun o1 + tFun o2) := by
      rw [← hc12, hnorm]
      exact hdist c1 hc1 c2 hc2 hcne
    cases o1 with
    | none =>
      cases o2 with
      | none => exact hne rfl
      | some β =>
        have hw := hwt_some β
        have h0add : tFun none + tFun (some β) = tFun (some β) := zero_add _
        rw [h0add] at h5
        omega
    | some α =>
      cases o2 with
      | none =>
        have hw := hwt_some α
        have hadd0 : tFun (some α) + tFun none = tFun (some α) := add_zero _
        rw [hadd0] at h5
        omega
      | some β =>
        have hαβ : α ≠ β := fun h0 ↦ hne (congrArg (fun o ↦ tFun o) (congrArg some h0))
        have hw := hwt_diff α β hαβ
        omega
  have hsub_H : ∀ t ∈ T, ((· + t) '' P) ⊆ (TauCeti.binaryHammingCode n : Set _) := by
    rintro _ ⟨o, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (TauCeti.binaryHammingCode n).add_mem (hPH hc) (htFun_ham o)
  have hT_sub : T ⊆ (TauCeti.binaryHammingCode n : Set _) := by
    rintro _ ⟨o, rfl⟩; exact htFun_ham o
  have hT_card : Nat.card T = 2 ^ (n - 1) := by
    rw [Nat.card_range_of_injective htFun_inj]
    let _ : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard_A]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
    omega
  have hunion : ⋃ t ∈ T, (· + t) '' P = (TauCeti.binaryHammingCode n : Set _) := by
    let U : Set (TauCeti.NonzeroBitVec n → ZMod 2) := ⋃ t ∈ T, (· + t) '' P
    have hUH : U ⊆ (TauCeti.binaryHammingCode n : Set _) := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      exact hsub_H t ht hxt
    let _ : Fintype T := Fintype.ofFinite T
    let _ : Fintype P := Fintype.ofFinite P
    let _ : Fintype (TauCeti.binaryHammingCode n) := Fintype.ofFinite _
    let _ : Fintype U := Fintype.ofFinite U
    have hcard_U : Nat.card U = 2 ^ (2 ^ n - 1 - n) := by
      let fU : (T × P) → U :=
        fun ⟨t, c⟩ ↦ ⟨c.1 + t.1, Set.mem_iUnion₂.mpr ⟨t.1, t.2, ⟨c.1, c.2, rfl⟩⟩⟩
      have hfU_bij : Function.Bijective fU := by
        constructor
        · rintro ⟨⟨t₁, ht₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨c₂, hc₂⟩⟩ heq
          have hval : c₁ + t₁ = c₂ + t₂ := congrArg Subtype.val heq
          have ht_eq : t₁ = t₂ := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj ht₁ ht₂ hne) ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, hval.symm⟩
          subst ht_eq
          have hc_eq : c₁ = c₂ := add_right_cancel hval
          subst hc_eq
          rfl
        · rintro ⟨x, hx⟩
          rw [Set.mem_iUnion₂] at hx
          obtain ⟨t, ht, c, hc, rfl⟩ := hx
          exact ⟨(⟨t, ht⟩, ⟨c, hc⟩), rfl⟩
      let eU : (T × P) ≃ U := Equiv.ofBijective fU hfU_bij
      rw [← Nat.card_congr eU, Nat.card_prod, hT_card, hcard, ← pow_add]
      have hle : 2 * n + 1 ≤ 2 ^ n := two_mul_add_one_lt_two_pow hn3
      congr 1
      omega
    have hcard_H :
        Nat.card (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2)) =
          2 ^ (2 ^ n - 1 - n) := by
      rw [Nat.card_coe_set_eq]
      exact TauCeti.natCard_binaryHammingCode n
    let finU : Finset (TauCeti.NonzeroBitVec n → ZMod 2) :=
      (Finset.univ.filter fun x ↦ x ∈ U)
    let finH : Finset (TauCeti.NonzeroBitVec n → ZMod 2) :=
      (Finset.univ.filter fun x ↦ x ∈ (TauCeti.binaryHammingCode n : Set _))
    have hsub_fin : finU ⊆ finH := fun x hx ↦ by
      simp only [finU, finH, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hUH hx
    have hcard_fin : finU.card = finH.card := by
      have h1 : finU.card = Nat.card U := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h2 : finH.card =
          Nat.card (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    have hfin_eq : finU = finH := Finset.eq_of_subset_of_card_le hsub_fin hcard_fin.symm.le
    ext x
    have hx_iff := Finset.ext_iff.mp hfin_eq x
    simpa only [finU, finH, Finset.mem_filter, Finset.mem_univ, true_and] using hx_iff
  exact ⟨T, hT_sub, hT_card, hsub_H, hdisj, hunion⟩

/-- Any Preparata-like code $P$ contained in `TauCeti.binaryHammingCode n` admits a partition of
`TauCeti.binaryHammingCode n` into $2^{n - 1}$ additive translates $P + t$
($t \in \mathcal{H}_n$). -/
theorem hamming_partition_of_preparataLike {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    (hPH : P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    ∃ T : Set (TauCeti.NonzeroBitVec n → ZMod 2),
      T ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2)) ∧
      Nat.card T = 2 ^ (n - 1) ∧
      (∀ t ∈ T, ((· + t) '' P) ⊆ (TauCeti.binaryHammingCode n : Set _)) ∧
      T.PairwiseDisjoint (fun t ↦ (· + t) '' P) ∧
      ⋃ t ∈ T, (· + t) '' P = (TauCeti.binaryHammingCode n : Set _) :=
  partition_of_card_of_five_le_hammingDist hP.three_le_dim hP.1
    (fun _ hx _ hy hxy ↦ hP.five_le_hammingDist hx hy hxy) hPH

end HammingPartition

section InducedParallelism

private lemma zmodTwo_add_ne_zero {n : ℕ} {u v : TauCeti.NonzeroBitVec n} (huv : u ≠ v) :
    u.1 + v.1 ≠ 0 := by
  intro h
  apply huv
  ext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  generalize u.1 i = a at hi
  generalize v.1 i = b at hi
  revert a b hi; decide

private lemma lineChar_eq_one_iff {n : ℕ}
    (L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) (v : TauCeti.NonzeroBitVec n) :
    (@ite _ (TauCeti.nonzeroBitVecEquivProj n v ∈ L) (Classical.propDecidable _) (1 : ZMod 2) 0) =
      1 ↔ TauCeti.nonzeroBitVecEquivProj n v ∈ L := by
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

private lemma lineChar_ne_zero_iff {n : ℕ}
    (L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) (v : TauCeti.NonzeroBitVec n) :
    (@ite _ (TauCeti.nonzeroBitVecEquivProj n v ∈ L) (Classical.propDecidable _) (1 : ZMod 2) 0) ≠
      0 ↔ TauCeti.nonzeroBitVecEquivProj n v ∈ L := by
  split_ifs with h
  · exact iff_of_true (by decide) h
  · exact iff_of_false (by decide) h

private lemma lineChar_eq_zero_iff {n : ℕ}
    (L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) (v : TauCeti.NonzeroBitVec n) :
    (@ite _ (TauCeti.nonzeroBitVecEquivProj n v ∈ L) (Classical.propDecidable _) (1 : ZMod 2) 0) =
      0 ↔ TauCeti.nonzeroBitVecEquivProj n v ∉ L := by
  split_ifs with h
  · exact iff_of_false (by decide) (fun hn ↦ hn h)
  · exact iff_of_true rfl h

/-- The canonical bijection between projective lines of `ℙ (ZMod 2) (Fin n → ZMod 2)` and
weight-`3` codewords of `TauCeti.binaryHammingCode n`. -/
@[expose]
noncomputable def lineEquivWeightThreeHamming (n : ℕ) :
    Projectivization.Line (ZMod 2) (Fin n → ZMod 2) ≃
      { w : TauCeti.NonzeroBitVec n → ZMod 2 //
        w ∈ TauCeti.binaryHammingCode n ∧ hammingNorm w = 3 } :=
  { toFun := fun L ↦
      ⟨fun v ↦ @ite _ (TauCeti.nonzeroBitVecEquivProj n v ∈ L) (Classical.propDecidable _) 1 0, by
        classical
        have hfin : Module.Finite (ZMod 2) L.1.submodule :=
          Module.finite_of_finrank_eq_succ L.isLine'
        let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
          Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
        let uVec : Fin n → ZMod 2 := (b 0 : Fin n → ZMod 2)
        let vVec : Fin n → ZMod 2 := (b 1 : Fin n → ZMod 2)
        have hu0 : uVec ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
        have hv0 : vVec ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
        have huv_ne : uVec ≠ vVec := Subtype.coe_injective.ne (b.injective.ne (by decide))
        let u : TauCeti.NonzeroBitVec n := ⟨uVec, hu0⟩
        let v : TauCeti.NonzeroBitVec n := ⟨vVec, hv0⟩
        have huv : u ≠ v := fun h ↦
          huv_ne (congrArg (fun x : TauCeti.NonzeroBitVec n ↦ x.1) h)
        let uv : TauCeti.NonzeroBitVec n := ⟨u.1 + v.1, zmodTwo_add_ne_zero huv⟩
        have hpu : TauCeti.nonzeroBitVecEquivProj n u ∈ L := by
          change Projectivization.mk (ZMod 2) uVec hu0 ∈ L.1
          exact (Subspace.mem_submodule_iff L.1 hu0).mp (b 0).2
        have hpv : TauCeti.nonzeroBitVecEquivProj n v ∈ L := by
          change Projectivization.mk (ZMod 2) vVec hv0 ∈ L.1
          exact (Subspace.mem_submodule_iff L.1 hv0).mp (b 1).2
        have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v := by
          intro h
          exact huv_ne ((zmodTwo_mk_eq_mk_iff uVec vVec hu0 hv0).mp h)
        have hL_eq : L = lineOfPoints hpuv := lineOfPoints_unique hpuv hpu hpv
        have hmem_iff : ∀ x : TauCeti.NonzeroBitVec n,
            TauCeti.nonzeroBitVecEquivProj n x ∈ L ↔ x = u ∨ x = v ∨ x = uv := fun x ↦ by
          rw [hL_eq, ← mem_coe_line]
          have hx_p : TauCeti.nonzeroBitVecEquivProj n x = Projectivization.mk (ZMod 2) x.1 x.2 :=
            TauCeti.nonzeroBitVecEquivProj_apply n x
          have hu_p : TauCeti.nonzeroBitVecEquivProj n u = Projectivization.mk (ZMod 2) uVec hu0 :=
            TauCeti.nonzeroBitVecEquivProj_apply n u
          have hv_p : TauCeti.nonzeroBitVecEquivProj n v = Projectivization.mk (ZMod 2) vVec hv0 :=
            TauCeti.nonzeroBitVecEquivProj_apply n v
          have hpuv' : Projectivization.mk (ZMod 2) uVec hu0 ≠
              Projectivization.mk (ZMod 2) vVec hv0 :=
            hu_p ▸ hv_p ▸ hpuv
          have hlp : lineOfPoints hpuv = lineOfPoints hpuv' := by congr 1
          rw [hx_p, hlp, zmodTwo_mem_lineOfPoints_iff hu0 hv0 x.2 hpuv']
          simp only [TauCeti.NonzeroBitVec.ext_iff]
          rfl
        have hu_uv : u ≠ uv := fun h ↦ hv0 <| by
          have := congrArg (· - uVec) (congrArg Subtype.val h)
          simpa [u, uv, add_sub_cancel_left] using this.symm
        have hv_uv : v ≠ uv := fun h ↦ hu0 <| by
          have := congrArg (· - vVec) (congrArg Subtype.val h)
          simpa [v, uv, add_sub_cancel_right] using this.symm
        have hchar : (fun x : TauCeti.NonzeroBitVec n ↦
              @ite _ (TauCeti.nonzeroBitVecEquivProj n x ∈ L)
                (Classical.propDecidable _) (1 : ZMod 2) 0) =
            (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ u (1 : ZMod 2)) +
              (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ v (1 : ZMod 2)) +
              (@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ uv (1 : ZMod 2)) := by
          ext x
          rw [Pi.add_apply, Pi.add_apply]
          by_cases hx1 : x = u
          · subst hx1
            rw [(lineChar_eq_one_iff L u).mpr hpu]
            simp [huv, hu_uv]
          · by_cases hx2 : x = v
            · subst hx2
              rw [(lineChar_eq_one_iff L v).mpr hpv]
              simp [huv.symm, hv_uv]
            · by_cases hx3 : x = uv
              · subst hx3
                rw [(lineChar_eq_one_iff L uv).mpr ((hmem_iff uv).mpr (Or.inr (Or.inr rfl)))]
                simp [hu_uv.symm, hv_uv.symm]
              · have hm : TauCeti.nonzeroBitVecEquivProj n x ∉ L := by
                  rw [hmem_iff]
                  rintro (rfl | rfl | rfl) <;> contradiction
                rw [(lineChar_eq_zero_iff L x).mpr hm]
                simp [hx1, hx2, hx3]
        refine ⟨?_, ?_⟩
        · rw [hchar, TauCeti.mem_binaryHammingCode_iff]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          have hs : ∀ z : TauCeti.NonzeroBitVec n,
              ∑ x : TauCeti.NonzeroBitVec n,
                ((@Pi.single _ (fun _ ↦ ZMod 2) (inferInstance) _ z (1 : ZMod 2)) x) • x.1 = z.1 :=
            fun z ↦ by
              rw [Fintype.sum_eq_single z]
              · simp
              · intro x hx; simp [hx]
          rw [hs u, hs v, hs uv]
          ext i
          simp only [uv, Pi.add_apply, Pi.zero_apply]
          have ha := u.1 i
          have hb := v.1 i
          change u.1 i + v.1 i + (u.1 i + v.1 i) = 0
          generalize u.1 i = a
          generalize v.1 i = b
          revert a b; decide
        · have hfilt : (Finset.univ.filter fun x : TauCeti.NonzeroBitVec n ↦
              @ite _ (TauCeti.nonzeroBitVecEquivProj n x ∈ L)
                (Classical.propDecidable _) (1 : ZMod 2) 0 ≠ 0) =
              {u, v, uv} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [lineChar_ne_zero_iff L x, hmem_iff x]
          rw [hammingNorm, hfilt, Finset.card_insert_of_notMem, Finset.card_pair hv_uv]
          simp [huv, hu_uv]⟩
    invFun := fun w ↦
      let S := Finset.univ.filter fun x : TauCeti.NonzeroBitVec n ↦ w.1 x ≠ 0
      have hS3 : S.card = 3 := w.2.2
      have hpos : 0 < S.card := by omega
      let hne1 : S.Nonempty := Finset.card_pos.mp hpos
      let u : TauCeti.NonzeroBitVec n := hne1.choose
      have huS : u ∈ S := hne1.choose_spec
      have hS2 : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem huS, hS3]
      let hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
      let v : TauCeti.NonzeroBitVec n := hne2.choose
      have hvS_er : v ∈ S.erase u := hne2.choose_spec
      have huv : u ≠ v := (Finset.mem_erase.mp hvS_er).1.symm
      have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v :=
        fun h ↦ huv (TauCeti.nonzeroBitVecEquivProj n |>.injective h)
      lineOfPoints hpuv
    left_inv := fun L ↦ by
      classical
      dsimp only
      let S := Finset.univ.filter fun x : TauCeti.NonzeroBitVec n ↦
        @ite _ (TauCeti.nonzeroBitVecEquivProj n x ∈ L)
          (Classical.propDecidable _) (1 : ZMod 2) 0 ≠ 0
      have hmemS : ∀ x, x ∈ S ↔ TauCeti.nonzeroBitVecEquivProj n x ∈ L := fun x ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lineChar_ne_zero_iff]
      have hS3 : S.card = 3 := by
        have hLcard : Nat.card L.1 = 3 := zmodTwo_natCard_line L.isLine'
        let eS : S ≃ ↥L.1 :=
          { toFun := fun x ↦ ⟨TauCeti.nonzeroBitVecEquivProj n x.1, (hmemS x.1).mp x.2⟩
            invFun := fun p ↦ ⟨(TauCeti.nonzeroBitVecEquivProj n).symm p.1,
              (hmemS _).mpr (by rw [Equiv.apply_symm_apply]; exact p.2)⟩
            left_inv := fun x ↦
              Subtype.ext ((TauCeti.nonzeroBitVecEquivProj n).symm_apply_apply x.1)
            right_inv := fun p ↦
              Subtype.ext ((TauCeti.nonzeroBitVecEquivProj n).apply_symm_apply p.1) }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eS, hLcard]
      let hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
      let u := hne1.choose
      have huL : TauCeti.nonzeroBitVecEquivProj n u ∈ L := (hmemS u).mp hne1.choose_spec
      have hS2 : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem hne1.choose_spec, hS3]
      let hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
      let v := hne2.choose
      have hvL : TauCeti.nonzeroBitVecEquivProj n v ∈ L :=
        (hmemS v).mp (Finset.mem_erase.mp hne2.choose_spec).2
      have huv : u ≠ v := (Finset.mem_erase.mp hne2.choose_spec).1.symm
      have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v :=
        fun h ↦ huv ((TauCeti.nonzeroBitVecEquivProj n).injective h)
      exact (lineOfPoints_unique hpuv huL hvL).symm
    right_inv := fun ⟨w, hwH, hw3⟩ ↦ by
      classical
      ext x
      let S := Finset.univ.filter fun y : TauCeti.NonzeroBitVec n ↦ w y ≠ 0
      have hS3 : S.card = 3 := hw3
      let hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
      let u := hne1.choose
      have huS : u ∈ S := hne1.choose_spec
      have hS2 : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem huS, hS3]
      let hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
      let v := hne2.choose
      have hv_er : v ∈ S.erase u := hne2.choose_spec
      have hvS : v ∈ S := (Finset.mem_erase.mp hv_er).2
      have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
      have hS1 : ((S.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv_er, hS2]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS1
      have hzS : z ∈ S :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hz_eq ▸ Finset.mem_singleton_self z)).2).2
      have hzu : z ≠ u :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hz_eq ▸ Finset.mem_singleton_self z)).2).1
      have hzv : z ≠ v := (Finset.mem_erase.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
      have hS_eq : S = {u, v, z} := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          by_cases hyu : y = u
          · exact Or.inl hyu
          · by_cases hyv : y = v
            · exact Or.inr (Or.inl hyv)
            · have hyer : y ∈ (S.erase u).erase v :=
                Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hy⟩⟩
              rw [hz_eq, Finset.mem_singleton] at hyer
              exact Or.inr (Or.inr hyer)
        · rintro (rfl | rfl | rfl) <;> assumption
      have hw_eq1 : ∀ y ∈ S, w y = 1 := fun y hy ↦ by
        have hne : w y ≠ 0 := (Finset.mem_filter.mp hy).2
        generalize w y = c at hne ⊢
        revert c hne; decide
      have hsum : ∑ y ∈ S, w y • y.1 = 0 := by
        have hsub : S = Finset.univ.filter fun y : TauCeti.NonzeroBitVec n ↦ w y • y.1 ≠ 0 := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hy h0
            have h1 : w y = 1 := by
              generalize w y = c at hy ⊢
              revert c hy; decide
            rw [h1, one_smul] at h0
            exact y.2 h0
          · intro hy h0
            apply hy
            rw [h0, zero_smul]
        rw [hsub, Finset.sum_filter_ne_zero]
        exact TauCeti.mem_binaryHammingCode_iff.mp hwH
      have hz_val : z.1 = u.1 + v.1 := by
        rw [hS_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
        · rw [hw_eq1 u huS, hw_eq1 v hvS, hw_eq1 z hzS, one_smul, one_smul, one_smul] at hsum
          ext i
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
          have hadd : ∀ a b c : ZMod 2, a + (b + c) = 0 → c = a + b := by decide
          exact hadd (u.1 i) (v.1 i) (z.1 i) hi
        · simp [hzv.symm]
        · simp [huv, hzu.symm]
      have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v :=
        fun h ↦ huv ((TauCeti.nonzeroBitVecEquivProj n).injective h)
      have hmem_line : TauCeti.nonzeroBitVecEquivProj n x ∈ lineOfPoints hpuv ↔ x ∈ S := by
        change TauCeti.nonzeroBitVecEquivProj n x ∈ (lineOfPoints hpuv).1 ↔ _
        have hx_p : TauCeti.nonzeroBitVecEquivProj n x = Projectivization.mk (ZMod 2) x.1 x.2 :=
          TauCeti.nonzeroBitVecEquivProj_apply n x
        have hu_p : TauCeti.nonzeroBitVecEquivProj n u = Projectivization.mk (ZMod 2) u.1 u.2 :=
          TauCeti.nonzeroBitVecEquivProj_apply n u
        have hv_p : TauCeti.nonzeroBitVecEquivProj n v = Projectivization.mk (ZMod 2) v.1 v.2 :=
          TauCeti.nonzeroBitVecEquivProj_apply n v
        have hpuv' : Projectivization.mk (ZMod 2) u.1 u.2 ≠ Projectivization.mk (ZMod 2) v.1 v.2 :=
          hu_p ▸ hv_p ▸ hpuv
        have hline_rw : lineOfPoints hpuv = lineOfPoints hpuv' := by congr 1
        rw [hx_p, hline_rw, zmodTwo_mem_lineOfPoints_iff u.2 v.2 x.2 hpuv', hS_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, TauCeti.NonzeroBitVec.ext_iff, hz_val]
      dsimp only
      by_cases hxS : x ∈ S
      · rw [(lineChar_eq_one_iff (lineOfPoints hpuv) x).mpr (hmem_line.mpr hxS), hw_eq1 x hxS]
      · have hxm : TauCeti.nonzeroBitVecEquivProj n x ∉ lineOfPoints hpuv :=
          fun h ↦ hxS (hmem_line.mp h)
        have hwx : w x = 0 := by
          by_contra hne
          exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
        rw [(lineChar_eq_zero_iff (lineOfPoints hpuv) x).mpr hxm, hwx] }

lemma lineEquivWeightThreeHamming_apply_apply (n : ℕ)
    (L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) (v : TauCeti.NonzeroBitVec n) :
    (lineEquivWeightThreeHamming n L).1 v =
      @ite _ (TauCeti.nonzeroBitVecEquivProj n v ∈ L) (Classical.propDecidable _) 1 0 :=
  rfl

private lemma disjoint_lines_iff_five_le_hammingDist {n : ℕ}
    (L₁ L₂ : Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) :
    5 ≤ hammingDist (lineEquivWeightThreeHamming n L₁).1 (lineEquivWeightThreeHamming n L₂).1 ↔
      ∀ p : ℙ (ZMod 2) (Fin n → ZMod 2), ¬ (p ∈ L₁ ∧ p ∈ L₂) := by
  classical
  let w₁ := (lineEquivWeightThreeHamming n L₁).1
  let w₂ := (lineEquivWeightThreeHamming n L₂).1
  let s₁ := Finset.univ.filter fun v : TauCeti.NonzeroBitVec n ↦
    TauCeti.nonzeroBitVecEquivProj n v ∈ L₁
  let s₂ := Finset.univ.filter fun v : TauCeti.NonzeroBitVec n ↦
    TauCeti.nonzeroBitVecEquivProj n v ∈ L₂
  have hs₁ : s₁.card = 3 := by
    have hw := (lineEquivWeightThreeHamming n L₁).2.2
    rw [hammingNorm] at hw
    convert hw using 2
    ext v
    simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and,
      lineEquivWeightThreeHamming_apply_apply, lineChar_ne_zero_iff]
  have hs₂ : s₂.card = 3 := by
    have hw := (lineEquivWeightThreeHamming n L₂).2.2
    rw [hammingNorm] at hw
    convert hw using 2
    ext v
    simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and,
      lineEquivWeightThreeHamming_apply_apply, lineChar_ne_zero_iff]
  have hdist : hammingDist w₁ w₂ = (s₁ \ s₂).card + (s₂ \ s₁).card := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub, zmodTwo_sub_eq_add, hammingNorm]
    have hfilt : (Finset.univ.filter fun v : TauCeti.NonzeroBitVec n ↦ (w₁ + w₂) v ≠ 0) =
        (s₁ \ s₂) ∪ (s₂ \ s₁) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, s₁, s₂]
      have hw12 : (w₁ + w₂) v ≠ 0 ↔
          (TauCeti.nonzeroBitVecEquivProj n v ∈ L₁ ∧ TauCeti.nonzeroBitVecEquivProj n v ∉ L₂) ∨
          (TauCeti.nonzeroBitVecEquivProj n v ∈ L₂ ∧ TauCeti.nonzeroBitVecEquivProj n v ∉ L₁) := by
        rw [Pi.add_apply]
        dsimp only [w₁, w₂]
        rw [lineEquivWeightThreeHamming_apply_apply, lineEquivWeightThreeHamming_apply_apply]
        by_cases h1 : TauCeti.nonzeroBitVecEquivProj n v ∈ L₁ <;>
          by_cases h2 : TauCeti.nonzeroBitVecEquivProj n v ∈ L₂
        · rw [(lineChar_eq_one_iff L₁ v).mpr h1, (lineChar_eq_one_iff L₂ v).mpr h2]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11]
          exact iff_of_false (by decide) fun h ↦ by
            rcases h with ⟨_, hn⟩ | ⟨_, hn⟩ <;> [exact hn h2; exact hn h1]
        · rw [(lineChar_eq_one_iff L₁ v).mpr h1, (lineChar_eq_zero_iff L₂ v).mpr h2]
          exact iff_of_true (by decide) (Or.inl ⟨h1, h2⟩)
        · rw [(lineChar_eq_zero_iff L₁ v).mpr h1, (lineChar_eq_one_iff L₂ v).mpr h2]
          exact iff_of_true (by decide) (Or.inr ⟨h2, h1⟩)
        · rw [(lineChar_eq_zero_iff L₁ v).mpr h1, (lineChar_eq_zero_iff L₂ v).mpr h2]
          exact iff_of_false (by decide) fun h ↦ by
            rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> [exact h1 hp; exact h2 hp]
      exact hw12
    rw [hfilt, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun v h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcard1 : (s₁ \ s₂).card + (s₁ ∩ s₂).card = 3 := by
    rw [Finset.card_sdiff_add_card_inter, hs₁]
  have hcard2 : (s₂ \ s₁).card + (s₁ ∩ s₂).card = 3 := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hs₂]
  have hinter_iff : (s₁ ∩ s₂).card = 0 ↔
      ∀ p : ℙ (ZMod 2) (Fin n → ZMod 2), ¬ (p ∈ L₁ ∧ p ∈ L₂) := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h p ⟨hp1, hp2⟩
      exact h ((TauCeti.nonzeroBitVecEquivProj n).symm p) (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hp1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hp2⟩⟩)
    · intro h v hv
      have hm := Finset.mem_inter.mp hv
      exact h (TauCeti.nonzeroBitVecEquivProj n v)
        ⟨(Finset.mem_filter.mp hm.1).2, (Finset.mem_filter.mp hm.2).2⟩
  rw [← hinter_iff, hdist]
  omega

private lemma natCard_lines_zmodTwo (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) * 3 =
      (2 ^ n - 1) * (2 ^ (n - 1) - 1) := by
  classical
  let _ : Fintype (ℙ (ZMod 2) (Fin n → ZMod 2)) :=
    Fintype.ofEquiv (TauCeti.NonzeroBitVec n) (TauCeti.nonzeroBitVecEquivProj n)
  let _ : Fintype (Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) :=
    Fintype.ofEquiv _ (lineEquivWeightThreeHamming n).symm
  let _ : Fintype { w : TauCeti.NonzeroBitVec n → ZMod 2 //
      w ∈ TauCeti.binaryHammingCode n ∧ hammingNorm w = 3 } := Subtype.fintype _
  let e2 : { p : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n // p.1 ≠ p.2 } ≃
      Σ L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2),
        { p : L.1 × L.1 // p.1.1 ≠ p.2.1 } :=
    { toFun := fun ⟨⟨u, v⟩, huv⟩ ↦
        have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v :=
          fun h ↦ huv ((TauCeti.nonzeroBitVecEquivProj n).injective h)
        let L := lineOfPoints hpuv
        ⟨L, ⟨⟨⟨TauCeti.nonzeroBitVecEquivProj n u, mem_lineOfPoints_left hpuv⟩,
              ⟨TauCeti.nonzeroBitVecEquivProj n v, mem_lineOfPoints_right hpuv⟩⟩, hpuv⟩⟩
      invFun := fun ⟨L, ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩⟩ ↦
        ⟨⟨(TauCeti.nonzeroBitVecEquivProj n).symm p, (TauCeti.nonzeroBitVecEquivProj n).symm q⟩,
          fun h ↦ hpq (by
            have h' := congrArg (TauCeti.nonzeroBitVecEquivProj n) h
            dsimp only at h'
            rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h')⟩
      left_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by ext <;> simp
      right_inv := fun ⟨L, ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩⟩ ↦ by
        let u := (TauCeti.nonzeroBitVecEquivProj n).symm p
        let v := (TauCeti.nonzeroBitVecEquivProj n).symm q
        have hp_eq : TauCeti.nonzeroBitVecEquivProj n u = p :=
          (TauCeti.nonzeroBitVecEquivProj n).apply_symm_apply p
        have hq_eq : TauCeti.nonzeroBitVecEquivProj n v = q :=
          (TauCeti.nonzeroBitVecEquivProj n).apply_symm_apply q
        have hpq' : p ≠ q := fun h ↦ hpq (by cases h; rfl)
        have hpuv : TauCeti.nonzeroBitVecEquivProj n u ≠ TauCeti.nonzeroBitVecEquivProj n v := by
          rw [hp_eq, hq_eq]; exact hpq'
        have hL_eq : lineOfPoints hpuv = L :=
          (lineOfPoints_unique hpuv (by rw [hp_eq]; exact hp) (by rw [hq_eq]; exact hq)).symm
        cases hL_eq
        refine Sigma.ext rfl ?_
        dsimp only
        rw [heq_iff_eq]
        ext1
        simp only [Prod.mk.injEq, Subtype.ext_iff]
        exact ⟨(TauCeti.nonzeroBitVecEquivProj n).apply_symm_apply p,
          (TauCeti.nonzeroBitVecEquivProj n).apply_symm_apply q⟩ }
  have hLHS : Nat.card { p : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n // p.1 ≠ p.2 } =
      (2 ^ n - 1) * (2 ^ n - 2) := by
    let eOff : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n ≃
        TauCeti.NonzeroBitVec n ⊕
          { p : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n // p.1 ≠ p.2 } :=
      { toFun := fun p ↦ if h : p.1 = p.2 then Sum.inl p.1 else Sum.inr ⟨p, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl x => (x, x)
          | Sum.inr p => p.1
        left_inv := fun p ↦ by
          by_cases h : p.1 = p.2
          · simp [h, Prod.ext_iff]
          · simp [h]
        right_inv := fun s ↦ by
          cases s with
          | inl x => simp
          | inr p => simp [p.2] }
    have hcard_prod : Nat.card (TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n) =
        (2 ^ n - 1) * (2 ^ n - 1) := by
      rw [Nat.card_prod, TauCeti.natCard_nonzeroBitVec]
    have hcard_sum : Nat.card (TauCeti.NonzeroBitVec n ⊕
          { p : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n // p.1 ≠ p.2 }) =
        (2 ^ n - 1) +
          Nat.card { p : TauCeti.NonzeroBitVec n × TauCeti.NonzeroBitVec n // p.1 ≠ p.2 } := by
      rw [Nat.card_sum, TauCeti.natCard_nonzeroBitVec]
    rw [Nat.card_congr eOff, hcard_sum] at hcard_prod
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have h2 : 2 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    zify [h1, h2] at hcard_prod ⊢
    linarith
  have hRHS : Nat.card (Σ L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2),
        { p : L.1 × L.1 // p.1.1 ≠ p.2.1 }) =
      Nat.card (Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) * 6 := by
    rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    have hL3 : Nat.card L.1 = 3 := zmodTwo_natCard_line L.isLine'
    let _ : Fintype L.1 := Fintype.ofFinite L.1
    let eLOff : (L.1 × L.1) ≃ (L.1 ⊕ { p : L.1 × L.1 // p.1.1 ≠ p.2.1 }) :=
      { toFun := fun p ↦ if h : p.1.1 = p.2.1 then Sum.inl p.1 else Sum.inr ⟨p, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl x => (x, x)
          | Sum.inr p => p.1
        left_inv := fun p ↦ by
          by_cases h : p.1.1 = p.2.1
          · simp [h, Prod.ext_iff, Subtype.ext_iff]
          · simp [h]
        right_inv := fun s ↦ by
          cases s with
          | inl x => simp
          | inr p => simp [p.2] }
    have hcard_p : Nat.card (L.1 × L.1) = 9 := by rw [Nat.card_prod, hL3]
    have hcard_s : Nat.card (L.1 ⊕ { p : L.1 × L.1 // p.1.1 ≠ p.2.1 }) =
        3 + Nat.card { p : L.1 × L.1 // p.1.1 ≠ p.2.1 } := by
      rw [Nat.card_sum, hL3]
    rw [Nat.card_congr eLOff, hcard_s] at hcard_p
    omega
  have heq := (Nat.card_congr e2).symm.trans hLHS
  rw [hRHS] at heq
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h1_le : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hfact : (2 ^ n - 1) * (2 ^ n - 2) = 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1)) := by
    rw [h2pow]
    zify [h1_le, show 1 ≤ 2 * 2 ^ (n - 1) by omega, show 2 ≤ 2 * 2 ^ (n - 1) by omega]
    ring
  rw [hfact] at heq
  omega

private lemma parallelism_of_partition_of_five_le {n : ℕ} (hn3 : 3 ≤ n)
    (𝒯 : Set (Set (TauCeti.NonzeroBitVec n → ZMod 2)))
    (hQ_card : ∀ Q ∈ 𝒯, Nat.card Q = 2 ^ (2 ^ n - 2 * n))
    (hQ_dist : ∀ Q ∈ 𝒯, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 5 ≤ hammingDist x y)
    (h𝒯_disj : 𝒯.PairwiseDisjoint id)
    (h𝒯_union : ⋃ Q ∈ 𝒯, Q = (TauCeti.binaryHammingCode n : Set _)) :
    let spreadOf : Set (TauCeti.NonzeroBitVec n → ZMod 2) →
        Set (Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2)) :=
      fun Q ↦ { L : Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2) |
        ∃ hL : IsLine L, (lineEquivWeightThreeHamming n ⟨L, hL⟩).1 ∈ Q }
    IsLineParallelism (spreadOf '' { Q ∈ 𝒯 | (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∉ Q }) := by
  intro spreadOf
  classical
  let 𝒯' := { Q ∈ 𝒯 | (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∉ Q }
  have hzero_mem : (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∈ ⋃ Q ∈ 𝒯, Q := by
    rw [h𝒯_union]; exact (TauCeti.binaryHammingCode n).zero_mem
  rw [Set.mem_iUnion₂] at hzero_mem
  obtain ⟨Q₀, hQ₀, h0Q₀⟩ := hzero_mem
  let _ : Fintype 𝒯 := Fintype.ofFinite 𝒯
  let _ : Fintype 𝒯' := Fintype.ofFinite 𝒯'
  let _ : Fintype (TauCeti.binaryHammingCode n) := Fintype.ofFinite _
  have h𝒯_card : Nat.card 𝒯 = 2 ^ (n - 1) := by
    let fH : (Σ Q : 𝒯, Q.1) → TauCeti.binaryHammingCode n := fun ⟨Q, x⟩ ↦ ⟨x.1, by
      change x.1 ∈ (TauCeti.binaryHammingCode n : Set _)
      rw [← h𝒯_union]
      exact Set.mem_iUnion₂.mpr ⟨Q.1, Q.2, x.2⟩⟩
    have hfH_bij : Function.Bijective fH := by
      constructor
      · rintro ⟨⟨Q₁, hQ₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨Q₂, hQ₂⟩, ⟨x₂, hx₂⟩⟩ heq
        have hxeq : x₁ = x₂ := congrArg Subtype.val heq
        subst hxeq
        have hQeq : Q₁ = Q₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (h𝒯_disj hQ₁ hQ₂ hne) hx₁ hx₂
        subst hQeq
        rfl
      · rintro ⟨x, hx⟩
        have hxU : x ∈ ⋃ Q ∈ 𝒯, Q := h𝒯_union.symm ▸ hx
        rw [Set.mem_iUnion₂] at hxU
        obtain ⟨Q, hQ, hxQ⟩ := hxU
        exact ⟨⟨⟨Q, hQ⟩, ⟨x, hxQ⟩⟩, rfl⟩
    let eH : (Σ Q : 𝒯, Q.1) ≃ TauCeti.binaryHammingCode n := Equiv.ofBijective fH hfH_bij
    have hsig : Nat.card (TauCeti.binaryHammingCode n) =
        Nat.card 𝒯 * 2 ^ (2 ^ n - 2 * n) := by
      rw [← Nat.card_congr eH, Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ,
        ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      exact hQ_card Q.1 Q.2
    rw [TauCeti.natCard_binaryHammingCode n] at hsig
    have hpow_eq : 2 ^ (n - 1) * 2 ^ (2 ^ n - 2 * n) = 2 ^ (2 ^ n - 1 - n) := by
      rw [← pow_add]
      have hle := two_mul_add_one_lt_two_pow hn3
      congr 1; omega
    have hpos : 0 < 2 ^ (2 ^ n - 2 * n) := pow_pos (by decide) _
    exact Nat.eq_of_mul_eq_mul_right hpos (hsig.symm.trans hpow_eq.symm)
  have h𝒯'_card : Nat.card 𝒯' = 2 ^ (n - 1) - 1 := by
    let eOpt : 𝒯 ≃ Option 𝒯' :=
      { toFun := fun Q ↦
          if h0 : (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∈ Q.1 then none
          else some ⟨Q.1, Q.2, h0⟩
        invFun := fun o ↦ match o with
          | none => ⟨Q₀, hQ₀⟩
          | some Q => ⟨Q.1, Q.2.1⟩
        left_inv := fun Q ↦ by
          by_cases h0 : (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∈ Q.1
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext
            by_contra hne
            exact Set.disjoint_left.mp (h𝒯_disj hQ₀ Q.2 hne) h0Q₀ h0
          · simp [h0]
        right_inv := fun o ↦ by
          cases o with
          | none => simp [h0Q₀]
          | some Q => simp [Q.2.2] }
    rw [Nat.card_congr eOpt, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card] at h𝒯_card
    omega
  have hQ₀_no_wt3 : ∀ w : TauCeti.NonzeroBitVec n → ZMod 2, w ∈ Q₀ → hammingNorm w ≠ 3 := by
    intro w hw h3
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0] at h3; simp at h3
    have h5 := hQ_dist Q₀ hQ₀ 0 h0Q₀ w hw hw0.symm
    rw [hammingDist_zero_left] at h5
    omega
  have hS_disj : ∀ Q ∈ 𝒯', ∀ L₁ ∈ spreadOf Q, ∀ L₂ ∈ spreadOf Q, L₁ ≠ L₂ →
      ∀ p : ℙ (ZMod 2) (Fin n → ZMod 2), ¬ (p ∈ L₁ ∧ p ∈ L₂) := by
    intro Q hQ L₁ hL₁ L₂ hL₂ hne p ⟨hp1, hp2⟩
    obtain ⟨hl1, hw1⟩ := hL₁
    obtain ⟨hl2, hw2⟩ := hL₂
    let M₁ : Projectivization.Line (ZMod 2) (Fin n → ZMod 2) := ⟨L₁, hl1⟩
    let M₂ : Projectivization.Line (ZMod 2) (Fin n → ZMod 2) := ⟨L₂, hl2⟩
    have hMne : M₁ ≠ M₂ := fun h ↦ hne (congrArg Line.coe h)
    have hwne : (lineEquivWeightThreeHamming n M₁).1 ≠ (lineEquivWeightThreeHamming n M₂).1 :=
      fun h ↦ hMne ((lineEquivWeightThreeHamming n).injective (Subtype.ext h))
    have h5 := hQ_dist Q hQ.1 _ hw1 _ hw2 hwne
    exact ((disjoint_lines_iff_five_le_hammingDist M₁ M₂).mp h5 p) ⟨hp1, hp2⟩
  let _ : Fintype (ℙ (ZMod 2) (Fin n → ZMod 2)) :=
    Fintype.ofEquiv (TauCeti.NonzeroBitVec n) (TauCeti.nonzeroBitVecEquivProj n)
  let _ : Fintype (Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) :=
    Fintype.ofEquiv _ (lineEquivWeightThreeHamming n).symm
  have hS_card_le : ∀ Q ∈ 𝒯', Nat.card (spreadOf Q) * 3 ≤ 2 ^ n - 1 := by
    intro Q hQ
    let _ : Fintype (spreadOf Q) := Subtype.fintype _
    have hcardP : Nat.card (ℙ (ZMod 2) (Fin n → ZMod 2)) = 2 ^ n - 1 := by
      rw [Nat.card_congr (TauCeti.nonzeroBitVecEquivProj n).symm, TauCeti.natCard_nonzeroBitVec]
    let f : (Σ L : spreadOf Q, ↥L.1) → ℙ (ZMod 2) (Fin n → ZMod 2) := fun ⟨_, p⟩ ↦ p.1
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨L₁, hL₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨L₂, hL₂⟩, ⟨p₂, hp₂⟩⟩ heq
      dsimp [f] at heq
      subst heq
      have hLL : L₁ = L₂ := by
        by_contra hne
        exact hS_disj Q hQ L₁ hL₁ L₂ hL₂ hne p₁ ⟨hp₁, hp₂⟩
      subst hLL
      rfl
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [hcardP, Nat.card_sigma] at hle
    have hsum : (∑ L : spreadOf Q, Nat.card L.1) = Nat.card (spreadOf Q) * 3 := by
      rw [Finset.sum_congr rfl fun L _ ↦ zmodTwo_natCard_line L.2.1, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    rwa [hsum] at hle
  have hline_cov : ∀ L : Projectivization.Line (ZMod 2) (Fin n → ZMod 2),
      ∃! Q ∈ 𝒯', L.1 ∈ spreadOf Q := by
    intro L
    let w := (lineEquivWeightThreeHamming n L).1
    have hw_ham : w ∈ (TauCeti.binaryHammingCode n : Set _) :=
      (lineEquivWeightThreeHamming n L).2.1
    have hw_3 : hammingNorm w = 3 := (lineEquivWeightThreeHamming n L).2.2
    rw [← h𝒯_union, Set.mem_iUnion₂] at hw_ham
    obtain ⟨Q, hQT, hwQ⟩ := hw_ham
    have h0_notMem : (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∉ Q := fun h0Q ↦ by
      have hQQ₀ : Q = Q₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (h𝒯_disj hQT hQ₀ hne) h0Q h0Q₀
      subst hQQ₀
      exact hQ₀_no_wt3 w hwQ hw_3
    refine ⟨Q, ⟨⟨hQT, h0_notMem⟩, ⟨L.2, hwQ⟩⟩, ?_⟩
    rintro Q' ⟨⟨hQ'T, _⟩, ⟨_, hwQ'⟩⟩
    by_contra hne
    exact Set.disjoint_left.mp (h𝒯_disj hQ'T hQT hne) hwQ' hwQ
  have hsum_lines : ∑ Q : 𝒯', Nat.card (spreadOf Q.1) =
      Nat.card (Projectivization.Line (ZMod 2) (Fin n → ZMod 2)) := by
    let fL : (Σ Q : 𝒯', spreadOf Q.1) → Projectivization.Line (ZMod 2) (Fin n → ZMod 2) :=
      fun ⟨_, L⟩ ↦ ⟨L.1, L.2.1⟩
    have hfL_bij : Function.Bijective fL := by
      constructor
      · rintro ⟨⟨Q₁, hQ₁⟩, ⟨L₁, hL₁⟩⟩ ⟨⟨Q₂, hQ₂⟩, ⟨L₂, hL₂⟩⟩ heq
        have hLeq : L₁ = L₂ := congrArg Line.coe heq
        subst hLeq
        have hQeq : Q₁ = Q₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (h𝒯_disj hQ₁.1 hQ₂.1 hne) hL₁.2 hL₂.2
        subst hQeq
        rfl
      · intro L
        obtain ⟨Q, ⟨hQT', hLS⟩, _⟩ := hline_cov L
        exact ⟨⟨⟨Q, hQT'⟩, ⟨L.1, hLS⟩⟩, by ext1; rfl⟩
    let eL : (Σ Q : 𝒯', spreadOf Q.1) ≃ Projectivization.Line (ZMod 2) (Fin n → ZMod 2) :=
      Equiv.ofBijective fL hfL_bij
    rw [← Nat.card_congr eL, Nat.card_sigma]
  have hS_card_eq : ∀ Q ∈ 𝒯', Nat.card (spreadOf Q) * 3 = 2 ^ n - 1 := by
    by_contra! hne
    obtain ⟨Q₁, hQ₁, hne1⟩ := hne
    have hlt1 : Nat.card (spreadOf Q₁) * 3 < 2 ^ n - 1 :=
      lt_of_le_of_ne (hS_card_le Q₁ hQ₁) hne1
    have hsum_lt : (∑ Q : 𝒯', Nat.card (spreadOf Q.1) * 3) <
        ∑ _Q : 𝒯', (2 ^ n - 1) := by
      refine Finset.sum_lt_sum (fun Q _ ↦ hS_card_le Q.1 Q.2) ?_
      exact ⟨⟨Q₁, hQ₁⟩, Finset.mem_univ _, hlt1⟩
    rw [← Finset.sum_mul, hsum_lines, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, h𝒯'_card, smul_eq_mul,
      natCard_lines_zmodTwo n (by omega), mul_comm (2 ^ (n - 1) - 1) (2 ^ n - 1)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hspread : ∀ Q ∈ 𝒯', IsLineSpread (spreadOf Q) := by
    intro Q hQ
    refine ⟨fun L hL ↦ hL.1, fun p ↦ ?_⟩
    let _ : Fintype (spreadOf Q) := Subtype.fintype _
    let f : (Σ L : spreadOf Q, ↥L.1) → ℙ (ZMod 2) (Fin n → ZMod 2) := fun ⟨_, q⟩ ↦ q.1
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨L₁, hL₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨L₂, hL₂⟩, ⟨p₂, hp₂⟩⟩ heq
      dsimp [f] at heq
      subst heq
      have hLL : L₁ = L₂ := by
        by_contra hne
        exact hS_disj Q hQ L₁ hL₁ L₂ hL₂ hne p₁ ⟨hp₁, hp₂⟩
      subst hLL
      rfl
    have hcard_sig : Nat.card (Σ L : spreadOf Q, ↥L.1) =
        Nat.card (ℙ (ZMod 2) (Fin n → ZMod 2)) := by
      rw [Nat.card_sigma, Nat.card_congr (TauCeti.nonzeroBitVecEquivProj n).symm,
        TauCeti.natCard_nonzeroBitVec]
      have hsum : ∑ L : spreadOf Q, Nat.card L.1 = ∑ _L : spreadOf Q, 3 :=
        Finset.sum_congr rfl fun L _ ↦ zmodTwo_natCard_line L.2.1
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      exact hS_card_eq Q hQ
    let _ : Fintype (Σ L : spreadOf Q, ↥L.1) := Fintype.ofFinite _
    have hf_surj : Function.Surjective f := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_sig
      exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_sig⟩).2
    obtain ⟨⟨⟨L, hL⟩, ⟨q, hq⟩⟩, hfq⟩ := hf_surj p
    dsimp [f] at hfq
    subst hfq
    refine ⟨L, ⟨hL, hq⟩, ?_⟩
    rintro L' ⟨hL', hpL'⟩
    by_contra hne
    exact hS_disj Q hQ L' hL' L hL hne q ⟨hpL', hq⟩
  refine ⟨?_, fun L hL ↦ ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hspread Q hQ
  · let M : Projectivization.Line (ZMod 2) (Fin n → ZMod 2) := ⟨L, hL⟩
    obtain ⟨Q, ⟨hQT', hLM⟩, huniq⟩ := hline_cov M
    refine ⟨spreadOf Q, ⟨⟨Q, hQT', rfl⟩, hLM⟩, ?_⟩
    rintro _ ⟨⟨Q', hQ'T', rfl⟩, hLM'⟩
    rw [huniq Q' ⟨hQ'T', hLM'⟩]

/-- Given any Preparata-like code $P$ and any partition of `TauCeti.binaryHammingCode n` into
additive translates of $P$, the weight-$3$ codewords in the translates not containing $0$ form the
line-spreads of a line-parallelism of $\mathrm{PG}(n - 1, 2)$. -/
theorem parallelism_of_preparataLike_partition {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    (𝒯 : Set (Set (TauCeti.NonzeroBitVec n → ZMod 2)))
    (h𝒯_trans : ∀ Q ∈ 𝒯, ∃ t : TauCeti.NonzeroBitVec n → ZMod 2, Q = (· + t) '' P)
    (h𝒯_disj : 𝒯.PairwiseDisjoint id)
    (h𝒯_union : ⋃ Q ∈ 𝒯, Q = (TauCeti.binaryHammingCode n : Set _)) :
    let spreadOf : Set (TauCeti.NonzeroBitVec n → ZMod 2) →
        Set (Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2)) :=
      fun Q ↦ { L : Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2) |
        ∃ hL : IsLine L, (lineEquivWeightThreeHamming n ⟨L, hL⟩).1 ∈ Q }
    IsLineParallelism (spreadOf '' { Q ∈ 𝒯 | (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∉ Q }) := by
  have hQ_prep : ∀ Q ∈ 𝒯, IsPreparataLikeCode n Q := fun Q hQ ↦ by
    obtain ⟨t, rfl⟩ := h𝒯_trans Q hQ
    exact hP.translate t
  exact parallelism_of_partition_of_five_le hP.three_le_dim 𝒯
    (fun Q hQ ↦ (hQ_prep Q hQ).1)
    (fun Q hQ _ hx _ hy hxy ↦ (hQ_prep Q hQ).five_le_hammingDist hx hy hxy)
    h𝒯_disj h𝒯_union

/-- Every Preparata-like code $P \subseteq \mathcal{H}_n$ induces a partition of $\mathcal{H}_n$
into $2^{n - 1}$ additive translates whose nonzero translates determine a line-parallelism of
$\mathrm{PG}(n - 1, 2)$. -/
theorem exists_isLineParallelism_of_preparataLike {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    (hPH : P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    ∃ T ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2)),
      Nat.card T = 2 ^ (n - 1) ∧
        T.PairwiseDisjoint (fun t ↦ (· + t) '' P) ∧
        (⋃ t ∈ T, (· + t) '' P) = (TauCeti.binaryHammingCode n : Set _) ∧
        let spreadOf : Set (TauCeti.NonzeroBitVec n → ZMod 2) →
            Set (Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2)) :=
          fun Q ↦ { L : Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2) |
            ∃ hL : IsLine L, (lineEquivWeightThreeHamming n ⟨L, hL⟩).1 ∈ Q }
        IsLineParallelism (spreadOf ''
          { Q ∈ (fun t ↦ (· + t) '' P) '' T | (0 : TauCeti.NonzeroBitVec n → ZMod 2) ∉ Q }) := by
  obtain ⟨T, hTH, hTcard, _, hTdisj, hTunion⟩ := hamming_partition_of_preparataLike hP hPH
  let 𝒯 : Set (Set (TauCeti.NonzeroBitVec n → ZMod 2)) := (fun t ↦ (· + t) '' P) '' T
  have h𝒯_trans : ∀ Q ∈ 𝒯, ∃ t : TauCeti.NonzeroBitVec n → ZMod 2, Q = (· + t) '' P := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  have h𝒯_disj : 𝒯.PairwiseDisjoint id := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    exact hTdisj ht₁ ht₂ fun h ↦ hne (congrArg (fun t ↦ (· + t) '' P) h)
  have h𝒯_union : ⋃ Q ∈ 𝒯, Q = (TauCeti.binaryHammingCode n : Set _) := by
    rw [Set.biUnion_image]
    exact hTunion
  exact ⟨T, hTH, hTcard, hTdisj, hTunion,
    parallelism_of_preparataLike_partition hP 𝒯 h𝒯_trans h𝒯_disj h𝒯_union⟩

/-- Every Preparata-like code $P$ that embeds isometrically into `TauCeti.binaryHammingCode n`
gives rise to a line-parallelism of $\mathrm{PG}(n - 1, 2)$. -/
theorem exists_isLineParallelism_of_preparataLike_embed {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    {φ : (TauCeti.NonzeroBitVec n → ZMod 2) → (TauCeti.NonzeroBitVec n → ZMod 2)}
    (hφ_iso : ∀ x y : TauCeti.NonzeroBitVec n → ZMod 2, hammingDist (φ x) (φ y) = hammingDist x y)
    (hφH : φ '' P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    ∃ (par : Set (Set (Projectivization.Subspace (ZMod 2) (Fin n → ZMod 2)))),
      IsLineParallelism par := by
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hd : hammingDist x y = 0 := by rw [← hφ_iso x y, hxy, hammingDist_self]
    exact hammingDist_eq_zero.mp hd
  have hcard : Nat.card (φ '' P) = 2 ^ (2 ^ n - 2 * n) := by
    rw [Nat.card_image_of_injective hinj P, hP.1]
  have hmin : (φ '' P).hammingMinDist = 5 := by
    rw [Set.hammingMinDist_image φ (fun x _ y _ _ ↦ hφ_iso x y), hP.2]
  obtain ⟨T, _, _, _, _, hPar⟩ := exists_isLineParallelism_of_preparataLike ⟨hcard, hmin⟩ hφH
  exact ⟨_, hPar⟩

/-- Any binary code $P \subseteq \mathcal{H}_n$ (`3 ≤ n`) of cardinality $2^{2^n - 2n}$ and
pairwise Hamming distance at least `5` forces `n` to be even. -/
theorem even_of_card_eq_of_five_le_hammingDist {n : ℕ} (hn3 : 3 ≤ n)
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)}
    (hcard : Nat.card P = 2 ^ (2 ^ n - 2 * n))
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 5 ≤ hammingDist x y)
    (hPH : P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    Even n := by
  obtain ⟨T, _, _, _, hTdisj, hTunion⟩ :=
    partition_of_card_of_five_le_hammingDist hn3 hcard hdist hPH
  let 𝒯 : Set (Set (TauCeti.NonzeroBitVec n → ZMod 2)) := (fun t ↦ (· + t) '' P) '' T
  have hQ_card : ∀ Q ∈ 𝒯, Nat.card Q = 2 ^ (2 ^ n - 2 * n) := by
    rintro _ ⟨t, _, rfl⟩
    rw [Nat.card_image_of_injective (fun a b h ↦ add_right_cancel h) P, hcard]
  have hQ_dist : ∀ Q ∈ 𝒯, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 5 ≤ hammingDist x y := by
    rintro _ ⟨t, _, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg (· + t) h)
    have hd : hammingDist (x + t) (y + t) = hammingDist x y := by
      simp only [TauCeti.hammingDist_eq_hammingNorm_sub, add_sub_add_right_eq_sub]
    rw [hd]
    exact hdist x hx y hy hxy
  have h𝒯_disj : 𝒯.PairwiseDisjoint id := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    exact hTdisj ht₁ ht₂ fun h ↦ hne (congrArg (fun t ↦ (· + t) '' P) h)
  have h𝒯_union : ⋃ Q ∈ 𝒯, Q = (TauCeti.binaryHammingCode n : Set _) := by
    rw [Set.biUnion_image]
    exact hTunion
  have hPar := parallelism_of_partition_of_five_le hn3 𝒯 hQ_card hQ_dist h𝒯_disj h𝒯_union
  let u₀ : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let u₁ : Fin n → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  have hu₀ : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using congrFun h ⟨0, by omega⟩
  have hu₁ : u₁ ≠ 0 := fun h ↦ by simpa [u₁] using congrFun h ⟨1, by omega⟩
  have hu₀₁ : Projectivization.mk (ZMod 2) u₀ hu₀ ≠ Projectivization.mk (ZMod 2) u₁ hu₁ := by
    intro h
    have heq := congrFun ((zmodTwo_mk_eq_mk_iff u₀ u₁ hu₀ hu₁).mp h) ⟨0, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    dsimp only [u₀, u₁] at heq
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h01] at heq
    exact one_ne_zero heq
  let L₀ := lineOfPoints hu₀₁
  obtain ⟨S, ⟨hS, _⟩, _⟩ := hPar.existsUnique_mem L₀.2
  have heven := (hPar.isLineSpread hS).even_finrank
  rwa [Module.finrank_fin_fun (ZMod 2)] at heven

/-- Any Preparata-like code contained in `TauCeti.binaryHammingCode n` forces `n` to be even. -/
theorem IsPreparataLikeCode.even_of_subset_binaryHammingCode {n : ℕ}
    {P : Set (TauCeti.NonzeroBitVec n → ZMod 2)} (hP : IsPreparataLikeCode n P)
    (hPH : P ⊆ (TauCeti.binaryHammingCode n : Set (TauCeti.NonzeroBitVec n → ZMod 2))) :
    Even n :=
  even_of_card_eq_of_five_le_hammingDist hP.three_le_dim hP.1
    (fun _ hx _ hy hxy ↦ hP.five_le_hammingDist hx hy hxy) hPH

end InducedParallelism

end Papers.arxiv_2508_19901
