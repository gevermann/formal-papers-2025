module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2506_10758.CirculantPaths
public import Papers.arxiv_2506_10758.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Encoding Sequences and Counting BLG Hamiltonian Paths for Powers of 2

This module formalizes Section 4 (`\label{sec:combo}`, `main.tex`
lines 589–756) of Samuel C. Gutekunst, *"Circulant TSP: Vertices of the Edge-Length Polytope and
Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`), characterizing and counting BLG Hamiltonian
path vectors on `n = 2 ^ k` vertices via encoding sequences (`sliceSet`, `EncodingSeq`,
`encodingSeqEdgeVec`, `encodingSeqPerm`, `blgPathVecEquivEncodingSeq`, `card_encodingSeq`,
`ncard_isBLGPathVec`, `two_pow_lt_blgPathCount`, and
`card_le_numRealizablePathEdgeLengths_and_euclidean`), proved under standard Lean axioms.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_10758

/-! ### 1. Power-of-2 Slice Partition `S_1, ..., S_k` -/

private lemma two_pow_half_eq {k : ℕ} (hk : 1 ≤ k) : 2 ^ k / 2 = 2 ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  simp

/-- Slice `S_{i + 1}` of circulant edge lengths on `2 ^ k` vertices. -/
def sliceSet (k : ℕ) (i : Fin k) : Finset (Fin (2 ^ k / 2)) :=
  Finset.univ.filter fun j ↦ Nat.gcd (2 ^ k) (j.val + 1) = 2 ^ (k - (i.val + 1))

theorem sliceSet_def (k : ℕ) (i : Fin k) :
    sliceSet k i =
      Finset.univ.filter fun j ↦ Nat.gcd (2 ^ k) (j.val + 1) = 2 ^ (k - (i.val + 1)) := by rfl

@[simp, grind =]
theorem mem_sliceSet_iff {k : ℕ} {i : Fin k} {j : Fin (2 ^ k / 2)} :
    j ∈ sliceSet k i ↔ Nat.gcd (2 ^ k) (j.val + 1) = 2 ^ (k - (i.val + 1)) := by simp [sliceSet]

theorem disjoint_sliceSet {k : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (sliceSet k i₁) (sliceSet k i₂) :=
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ hne <| Fin.ext <| by
    have := Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((mem_sliceSet_iff.mp hj₁).symm.trans (mem_sliceSet_iff.mp hj₂)); omega

theorem pairwiseDisjoint_sliceSet (k : ℕ) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (sliceSet k) := fun _ _ _ _ ↦ disjoint_sliceSet

private lemma exists_mem_sliceSet (k : ℕ) (j : Fin (2 ^ k / 2)) :
    ∃ i : Fin k, j ∈ sliceSet k i := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact j.elim0
  obtain ⟨r, hr_le, hgcd⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ k) (j.val + 1))
  have hr_lt : r < k := by
    by_contra hge; have hdvd := Nat.gcd_dvd_right (2 ^ k) (j.val + 1)
    rw [hgcd, show r = k by omega] at hdvd
    have := Nat.le_of_dvd (Nat.succ_pos j.val) hdvd; have := j.isLt; omega
  refine ⟨⟨k - 1 - r, by omega⟩, mem_sliceSet_iff.mpr ?_⟩
  simpa [show k - (k - 1 - r + 1) = r by omega] using hgcd

theorem biUnion_sliceSet (k : ℕ) : Finset.univ.biUnion (sliceSet k) = Finset.univ := by
  ext j; simpa using exists_mem_sliceSet k j

/-- Unique slice index `i : Fin k` such that `j ∈ sliceSet k i`. -/
def sliceIdx (k : ℕ) (j : Fin (2 ^ k / 2)) : Fin k :=
  (Finset.univ.filter fun i : Fin k ↦ j ∈ sliceSet k i).min'
    (let ⟨i, hi⟩ := exists_mem_sliceSet k j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Every edge-length index `j` belongs to `sliceSet k (sliceIdx k j)`. -/
theorem mem_sliceSet_sliceIdx (k : ℕ) (j : Fin (2 ^ k / 2)) : j ∈ sliceSet k (sliceIdx k j) :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i : Fin k ↦ j ∈ sliceSet k i) _)).2

theorem sliceIdx_eq_iff {k : ℕ} {j : Fin (2 ^ k / 2)} {i : Fin k} :
    sliceIdx k j = i ↔ j ∈ sliceSet k i :=
  ⟨fun h ↦ h ▸ mem_sliceSet_sliceIdx k j, fun hj ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_sliceSet hne) (mem_sliceSet_sliceIdx k j) hj⟩

/-- Exact cardinality of every slice: `(sliceSet k i).card = 2 ^ (i.val - 1)`. -/
theorem card_sliceSet (k : ℕ) (i : Fin k) : (sliceSet k i).card = 2 ^ (i.val - 1) := by
  have hk1 : 1 ≤ k := by have := i.isLt; omega
  have hhalf : 2 ^ k / 2 = 2 ^ (k - 1) := two_pow_half_eq hk1
  rcases eq_or_ne i.val 0 with hi0 | hi_ne
  · simp only [hi0, Nat.zero_sub, pow_zero]
    have hd_pos : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
    let j₀ : Fin (2 ^ k / 2) := ⟨2 ^ (k - 1) - 1, by omega⟩
    have hset : sliceSet k i = {j₀} := by
      ext j; simp only [mem_sliceSet_iff, Finset.mem_singleton, hi0, zero_add]
      refine ⟨fun hgcd ↦ ?_, fun h ↦ ?_⟩
      · have hdvd := Nat.gcd_dvd_right (2 ^ k) (j.val + 1); rw [hgcd] at hdvd
        have := Nat.le_of_dvd (Nat.succ_pos j.val) hdvd; have := j.isLt
        exact Fin.ext (by dsimp [j₀]; omega)
      · rw [h, show j₀.val + 1 = 2 ^ (k - 1) by dsimp [j₀]; omega]
        exact Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega))
    rw [hset, Finset.card_singleton]
  · let r : ℕ := k - (i.val + 1)
    have hr_pos : 0 < 2 ^ r := pow_pos (by decide) r
    have hpow_half : 2 ^ (k - 1) = 2 ^ r * (2 * 2 ^ (i.val - 1)) := by
      rw [show k - 1 = r + ((i.val - 1) + 1) by have := i.isLt; omega, pow_add, pow_succ']
    let f : Fin (2 ^ (i.val - 1)) → Fin (2 ^ k / 2) := fun q ↦ ⟨2 ^ r * (2 * q.val + 1) - 1, by
      have h1 : 1 ≤ 2 ^ r * (2 * q.val + 1) := Nat.mul_pos hr_pos (by omega)
      have h2 : 2 ^ r * (2 * q.val + 1) ≤ 2 ^ (k - 1) := by
        rw [hpow_half]; exact Nat.mul_le_mul_left (2 ^ r) (by omega)
      omega⟩
    have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
      have hval := congrArg Fin.val hq; dsimp [f] at hval
      have h1 : 1 ≤ 2 ^ r * (2 * q₁.val + 1) := Nat.mul_pos hr_pos (by omega)
      have h2 : 1 ≤ 2 ^ r * (2 * q₂.val + 1) := Nat.mul_pos hr_pos (by omega)
      have := Nat.eq_of_mul_eq_mul_left hr_pos
        (by omega : 2 ^ r * (2 * q₁.val + 1) = 2 ^ r * (2 * q₂.val + 1))
      exact Fin.ext (by omega)
    have hset : sliceSet k i = Finset.univ.image f := by
      ext j; simp only [mem_sliceSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hgcd ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · obtain ⟨m, hm⟩ : 2 ^ r ∣ j.val + 1 := by
          have hdvd := Nat.gcd_dvd_right (2 ^ k) (j.val + 1); rwa [hgcd] at hdvd
        have hm_pos : 0 < m := by by_contra hm0; simp [Nat.eq_zero_of_not_pos hm0] at hm
        have hnot2 : ¬ 2 ∣ m := fun ⟨t, ht⟩ ↦ by
          have hdvd_g := Nat.dvd_gcd (Nat.pow_dvd_pow 2 (by have := i.isLt; omega : r + 1 ≤ k))
            (⟨t, by rw [hm, ht, pow_succ]; ring⟩ : 2 ^ (r + 1) ∣ j.val + 1)
          rw [hgcd] at hdvd_g
          exact absurd (Nat.le_of_dvd hr_pos hdvd_g)
            (not_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
        have hm_odd : m = 2 * (m / 2) + 1 := by omega
        have hj_eq : j.val + 1 = 2 ^ r * (2 * (m / 2) + 1) := hm.trans (congrArg (2 ^ r * ·) hm_odd)
        have hlt_q : m / 2 < 2 ^ (i.val - 1) := by
          have hj_le : j.val + 1 ≤ 2 ^ (k - 1) := by have := j.isLt; omega
          rw [hj_eq, hpow_half] at hj_le; have := Nat.le_of_mul_le_mul_left hj_le hr_pos; omega
        refine ⟨⟨m / 2, hlt_q⟩, Fin.ext ?_⟩
        dsimp [f]; have : 1 ≤ 2 ^ r * (2 * (m / 2) + 1) := Nat.mul_pos hr_pos (by omega); omega
      · subst hq; have h1 : 1 ≤ 2 ^ r * (2 * q.val + 1) := Nat.mul_pos hr_pos (by omega)
        rw [show (f q).val + 1 = 2 ^ r * (2 * q.val + 1) by dsimp [f]; omega,
          show 2 ^ k = 2 ^ r * 2 ^ (i.val + 1) by rw [← pow_add]; congr 1; have := i.isLt; omega,
          Nat.gcd_mul_left,
          ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _).gcd_eq_one, mul_one]
    rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

theorem card_sliceSet_zero {k : ℕ} (hk : 1 ≤ k) : (sliceSet k ⟨0, hk⟩).card = 1 := by
  simpa using card_sliceSet k ⟨0, hk⟩

theorem card_sliceSet_one {k : ℕ} (hk : 2 ≤ k) : (sliceSet k ⟨1, by omega⟩).card = 1 := by
  simpa using card_sliceSet k ⟨1, by omega⟩

theorem card_sliceSet_mid {k : ℕ} {i : Fin k} (_hi2 : 2 ≤ i.val) (_hik : i.val < k - 1) :
    (sliceSet k i).card = 2 ^ (i.val - 1) := card_sliceSet k i

theorem card_sliceSet_last {k : ℕ} (hk : 2 ≤ k) :
    (sliceSet k ⟨k - 1, by omega⟩).card = 2 ^ (k - 2) := by
  simpa [show k - 1 - 1 = k - 2 by omega] using card_sliceSet k ⟨k - 1, by omega⟩

/-! ### 2. Structure of `g`-Sequences and Slice Optimality (Claims 4.1–4.3) -/

/-- **Claim 4.1 (part 1)** (`\label{cm:small}`): `gSeq (2 ^ k) φ` is antitone. -/
theorem gSeq_two_pow_antitone (k : ℕ) (φ : Equiv.Perm (Fin (2 ^ k / 2))) :
    Antitone (gSeq (2 ^ k) φ) := gSeq_antitone (2 ^ k) φ

/-- **Claim 4.1 (part 2)** (`\label{cm:small}`): every `gSeq (2 ^ k) φ m` is a power of `2`. -/
theorem gSeq_two_pow_eq_pow_two (k : ℕ) (φ : Equiv.Perm (Fin (2 ^ k / 2))) (m : ℕ) :
    ∃ r ≤ k, gSeq (2 ^ k) φ m = 2 ^ r :=
  (Nat.dvd_prime_pow Nat.prime_two).mp (gSeq_dvd_n (2 ^ k) φ m)

private lemma gSeq_succ_symm_le_of_mem_sliceSet {k : ℕ} {idx : Fin k}
    (φ : Equiv.Perm (Fin (2 ^ k / 2))) {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx) :
    gSeq (2 ^ k) φ ((φ.symm j).val + 1) ≤ 2 ^ (k - (idx.val + 1)) := by
  refine Nat.le_of_dvd (pow_pos (by decide) _) ?_
  rw [← mem_sliceSet_iff.mp hj]; refine Nat.dvd_gcd (gSeq_dvd_n (2 ^ k) φ _) ?_
  rw [gSeq_succ_of_lt φ (φ.symm j).isLt]
  simpa using Nat.gcd_dvd_left ((φ (φ.symm j)).val + 1) (gSeq (2 ^ k) φ (φ.symm j).val)

private lemma blgEdgeVec_eq_zero_of_gSeq_le {k : ℕ} {idx : Fin k}
    (φ : Equiv.Perm (Fin (2 ^ k / 2))) {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx)
    (hle : gSeq (2 ^ k) φ (φ.symm j).val ≤ 2 ^ (k - (idx.val + 1))) :
    blgEdgeVec (2 ^ k) φ j = 0 := by
  obtain ⟨r, _, hr⟩ := gSeq_two_pow_eq_pow_two k φ (φ.symm j).val
  have hr_le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hr ▸ hle)
  have hdvd : gSeq (2 ^ k) φ (φ.symm j).val ∣ j.val + 1 := by
    rw [hr]; refine (Nat.pow_dvd_pow 2 hr_le).trans ?_
    simpa [mem_sliceSet_iff.mp hj] using Nat.gcd_dvd_right (2 ^ k) (j.val + 1)
  rw [blgEdgeVec_apply, gSeq_succ_of_lt φ (φ.symm j).isLt]
  have hgcd : Nat.gcd ((φ (φ.symm j)).val + 1) (gSeq (2 ^ k) φ (φ.symm j).val) =
      gSeq (2 ^ k) φ (φ.symm j).val := by simpa using Nat.gcd_eq_right hdvd
  rw [hgcd, Nat.sub_self]

private lemma gSeq_succ_symm_eq_of_dvd {k : ℕ} {idx : Fin k}
    (φ : Equiv.Perm (Fin (2 ^ k / 2))) {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx)
    (hdvd : 2 ^ (k - (idx.val + 1)) ∣ gSeq (2 ^ k) φ (φ.symm j).val) :
    gSeq (2 ^ k) φ ((φ.symm j).val + 1) = 2 ^ (k - (idx.val + 1)) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← mem_sliceSet_iff.mp hj]; refine Nat.dvd_gcd (gSeq_dvd_n (2 ^ k) φ _) ?_
    rw [gSeq_succ_of_lt φ (φ.symm j).isLt]
    simpa using Nat.gcd_dvd_left ((φ (φ.symm j)).val + 1) (gSeq (2 ^ k) φ (φ.symm j).val)
  · rw [gSeq_succ_of_lt φ (φ.symm j).isLt]; refine Nat.dvd_gcd ?_ hdvd
    simpa [mem_sliceSet_iff.mp hj] using Nat.gcd_dvd_right (2 ^ k) (j.val + 1)

/-- **Proposition 4.2** (`\label{prop:lim}`): at most one edge length per slice is used. -/
theorem blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt {k : ℕ} {idx : Fin k}
    (φ : Equiv.Perm (Fin (2 ^ k / 2))) {i₁ i₂ : Fin (2 ^ k / 2)}
    (hi₁ : i₁ ∈ sliceSet k idx) (hi₂ : i₂ ∈ sliceSet k idx) (hlt : φ.symm i₁ < φ.symm i₂) :
    blgEdgeVec (2 ^ k) φ i₂ = 0 :=
  blgEdgeVec_eq_zero_of_gSeq_le φ hi₂
    ((gSeq_two_pow_antitone k φ (show (φ.symm i₁).val + 1 ≤ (φ.symm i₂).val from hlt)).trans
      (gSeq_succ_symm_le_of_mem_sliceSet φ hi₁))

theorem IsStrictCostPerm.symm_lt_iff {n : ℕ} {c : Fin (n / 2) → ℝ}
    {φ : Equiv.Perm (Fin (n / 2))} (hφ : IsStrictCostPerm c φ) {i j : Fin (n / 2)} :
    φ.symm i < φ.symm j ↔ c i < c j := by
  simpa [Function.comp] using
    ((isStrictCostPerm_iff.mp hφ).lt_iff_lt (a := φ.symm i) (b := φ.symm j)).symm

theorem blgEdgeVec_eq_zero_of_mem_sliceSet_of_cost_lt {k : ℕ} {idx : Fin k}
    {c : Fin (2 ^ k / 2) → ℝ} {φ : Equiv.Perm (Fin (2 ^ k / 2))}
    (hφ : IsStrictCostPerm c φ) {i₁ i₂ : Fin (2 ^ k / 2)}
    (hi₁ : i₁ ∈ sliceSet k idx) (hi₂ : i₂ ∈ sliceSet k idx) (hc : c i₁ < c i₂) :
    blgEdgeVec (2 ^ k) φ i₂ = 0 :=
  blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt φ hi₁ hi₂ (hφ.symm_lt_iff.mpr hc)

/-- **Proposition 4.3** (`\label{prop:cheap}`): the cheapest element `iStar ∈ sliceSet k idx` is
used iff `c iStar < c j` for all `j` in higher-indexed slices `idx < idx'`. -/
theorem zero_lt_blgEdgeVec_iff_lt_higher_slices {k : ℕ} {idx : Fin k}
    {c : Fin (2 ^ k / 2) → ℝ} {φ : Equiv.Perm (Fin (2 ^ k / 2))}
    (hφ : IsStrictCostPerm c φ) {iStar : Fin (2 ^ k / 2)} (hiStar : iStar ∈ sliceSet k idx)
    (hmin : ∀ j ∈ sliceSet k idx, c iStar ≤ c j) :
    0 < blgEdgeVec (2 ^ k) φ iStar ↔
      ∀ idx' : Fin k, idx < idx' → ∀ j ∈ sliceSet k idx', c iStar < c j := by
  have hsm := isStrictCostPerm_iff.mp hφ
  refine ⟨fun hpos idx' hlt j hj ↦ ?_, fun hhigh ↦ ?_⟩
  · by_contra hnot
    have hne_ij : j ≠ iStar := fun h ↦
      Finset.disjoint_left.mp (disjoint_sliceSet hlt.ne) hiStar (h ▸ hj)
    have hlt_s : φ.symm j < φ.symm iStar := lt_of_le_of_ne
      (hsm.le_iff_le.mp (by simpa [Function.comp] using le_of_not_gt hnot))
      (φ.symm.injective.ne hne_ij)
    have hg_le := (gSeq_two_pow_antitone k φ
      (show (φ.symm j).val + 1 ≤ (φ.symm iStar).val from hlt_s)).trans
      ((gSeq_succ_symm_le_of_mem_sliceSet φ hj).trans
        (Nat.pow_le_pow_right (by decide) (by omega : k - (idx'.val + 1) ≤ k - (idx.val + 1))))
    have := blgEdgeVec_eq_zero_of_gSeq_le φ hiStar hg_le; omega
  · have hdvd_prev : ∀ t ≤ (φ.symm iStar).val, 2 ^ (k - idx.val) ∣ gSeq (2 ^ k) φ t := by
      intro t ht; induction t with
      | zero => rw [gSeq_zero]; exact Nat.pow_dvd_pow 2 (by omega)
      | succ t ih =>
        have ht_lt : t < 2 ^ k / 2 := by have := (φ.symm iStar).isLt; omega
        rw [gSeq_succ_of_lt φ ht_lt]; refine Nat.dvd_gcd ?_ (ih (Nat.le_of_succ_le ht))
        let u : Fin (2 ^ k / 2) := φ ⟨t, ht_lt⟩
        have hcu : c u < c iStar :=
          hφ.symm_lt_iff.mp (by simpa [u, Fin.lt_def] using Nat.lt_of_succ_le ht)
        have hu_mem := mem_sliceSet_sliceIdx k u
        have hidx_lt : sliceIdx k u < idx := by
          rcases lt_trichotomy (sliceIdx k u) idx with hlt' | rfl | hgt'
          · exact hlt'
          · linarith [hmin u hu_mem]
          · linarith [hhigh _ hgt' u hu_mem]
        refine (Nat.pow_dvd_pow 2 (by have := idx.isLt; omega :
          k - idx.val ≤ k - ((sliceIdx k u).val + 1))).trans ?_
        simpa [mem_sliceSet_iff.mp hu_mem] using Nat.gcd_dvd_right (2 ^ k) (u.val + 1)
    have hdvd_m := hdvd_prev (φ.symm iStar).val le_rfl
    have hsucc := gSeq_succ_symm_eq_of_dvd φ hiStar ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd_m)
    have hge := Nat.le_of_dvd (gSeq_pos (Nat.one_le_pow k 2 (by decide)) φ _) hdvd_m
    have hgt := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by have := idx.isLt; omega : k - (idx.val + 1) < k - idx.val)
    rw [blgEdgeVec_apply, hsucc]; omega

/-! ### 3. Encoding Sequences, Uniqueness, and Bijection (Defs & Claims 4.4–4.6) -/

/-- **Definition 4.4**: An **encoding sequence** on `2 ^ k` vertices chooses `Option (sliceSet k i)`
for each `i : Fin k`, with the final slice `i = k - 1` required to be `isSome`. -/
structure EncodingSeq (k : ℕ) where
  /-- Slice choice at `i : Fin k` (`none` encodes skipping `sliceSet k i`). -/
  toFun : ∀ i : Fin k, Option (sliceSet k i)
  /-- The final slice `S_k` (`i.val + 1 = k`) cannot be skipped. -/
  isSome_of_succ_eq : ∀ i : Fin k, i.val + 1 = k → (toFun i).isSome = true

instance instCoeFunEncodingSeq (k : ℕ) :
    CoeFun (EncodingSeq k) (fun _ ↦ ∀ i : Fin k, Option (sliceSet k i)) := ⟨EncodingSeq.toFun⟩

@[simp]
theorem EncodingSeq.coe_mk {k : ℕ} (f : ∀ i : Fin k, Option (sliceSet k i))
    (hf : ∀ i : Fin k, i.val + 1 = k → (f i).isSome = true) (i : Fin k) :
    (EncodingSeq.mk f hf) i = f i := by rfl

@[ext]
theorem EncodingSeq.ext {k : ℕ} {s₁ s₂ : EncodingSeq k} (h : ∀ i : Fin k, s₁ i = s₂ i) :
    s₁ = s₂ := by cases s₁; cases s₂; simp only [EncodingSeq.mk.injEq]; exact funext h

/-- Equivalence between `EncodingSeq k` and the subtype of slice-choice functions satisfying
`isSome_of_succ_eq`. -/
def encodingSeqEquivSubtype (k : ℕ) :
    EncodingSeq k ≃ {f : ∀ i : Fin k, Option (sliceSet k i) //
      ∀ i : Fin k, i.val + 1 = k → (f i).isSome = true} where
  toFun s := ⟨s.toFun, s.isSome_of_succ_eq⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

instance instDecidableEqEncodingSeq (k : ℕ) : DecidableEq (EncodingSeq k) :=
  (encodingSeqEquivSubtype k).injective.decidableEq

instance instFintypeEncodingSeq (k : ℕ) : Fintype (EncodingSeq k) :=
  Fintype.ofEquiv _ (encodingSeqEquivSubtype k).symm

@[simp]
theorem EncodingSeq.isSome_last {k : ℕ} (s : EncodingSeq k) (hk : 1 ≤ k) :
    (s ⟨k - 1, by omega⟩).isSome = true :=
  s.isSome_of_succ_eq ⟨k - 1, by omega⟩ (by dsimp; omega)

private lemma map_val_eq_some_iff {k : ℕ} (s : EncodingSeq k) {idx : Fin k}
    {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx) :
    (s idx).map Subtype.val = some j ↔ s idx = some ⟨j, hj⟩ := by
  cases s idx <;> simp [Subtype.ext_iff]

/-- Exponent `r` such that the `g`-value immediately preceding slice `idx` is `2 ^ r`. -/
def encodingSeqPrevExp {k : ℕ} (s : EncodingSeq k) (idx : Fin k) : ℕ :=
  if h : (Finset.univ.filter fun j : Fin k ↦ j < idx ∧ (s j).isSome).Nonempty then
    k - (((Finset.univ.filter fun j : Fin k ↦ j < idx ∧ (s j).isSome).max' h).val + 1)
  else k

/-- Definitional unfolding of `encodingSeqPrevExp`. -/
theorem encodingSeqPrevExp_def {k : ℕ} (s : EncodingSeq k) (idx : Fin k) :
    encodingSeqPrevExp s idx =
      if h : (Finset.univ.filter fun j : Fin k ↦ j < idx ∧ (s j).isSome).Nonempty then
        k - (((Finset.univ.filter fun j : Fin k ↦ j < idx ∧ (s j).isSome).max' h).val + 1)
      else k := by rfl

theorem sub_lt_encodingSeqPrevExp {k : ℕ} (s : EncodingSeq k) (idx : Fin k) :
    k - (idx.val + 1) < encodingSeqPrevExp s idx := by
  dsimp [encodingSeqPrevExp]; split_ifs with h
  · have hlt : ((Finset.univ.filter fun j : Fin k ↦ j < idx ∧ (s j).isSome).max' h).val <
        idx.val := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2.1
    have := idx.isLt; omega
  · have := idx.isLt; omega

/-- Edge-length multiplicity vector determined by an encoding sequence `s : EncodingSeq k`. -/
def encodingSeqEdgeVec {k : ℕ} (s : EncodingSeq k) : Fin (2 ^ k / 2) → ℕ := fun j ↦
  if (s (sliceIdx k j)).map Subtype.val = some j then
    2 ^ encodingSeqPrevExp s (sliceIdx k j) - 2 ^ (k - ((sliceIdx k j).val + 1))
  else 0

theorem encodingSeqEdgeVec_def {k : ℕ} (s : EncodingSeq k) :
    encodingSeqEdgeVec s = fun j ↦
      if (s (sliceIdx k j)).map Subtype.val = some j then
        2 ^ encodingSeqPrevExp s (sliceIdx k j) - 2 ^ (k - ((sliceIdx k j).val + 1))
      else 0 := by rfl

@[simp, grind =]
theorem encodingSeqEdgeVec_apply {k : ℕ} (s : EncodingSeq k) (j : Fin (2 ^ k / 2)) :
    encodingSeqEdgeVec s j =
      if (s (sliceIdx k j)).map Subtype.val = some j then
        2 ^ encodingSeqPrevExp s (sliceIdx k j) - 2 ^ (k - ((sliceIdx k j).val + 1))
      else 0 := by rfl

theorem encodingSeqEdgeVec_apply_of_eq {k : ℕ} (s : EncodingSeq k) {idx : Fin k}
    {x : sliceSet k idx} (hs : s idx = some x) :
    encodingSeqEdgeVec s x.1 = 2 ^ encodingSeqPrevExp s idx - 2 ^ (k - (idx.val + 1)) := by
  have hmap : (s idx).map Subtype.val = some x.1 := by rw [hs]; rfl
  rw [encodingSeqEdgeVec_apply, sliceIdx_eq_iff.mpr x.2,
    ite_eq_left_iff.mpr fun hn ↦ absurd hmap hn]

/-- Positive entry characterization for `encodingSeqEdgeVec`. -/
theorem zero_lt_encodingSeqEdgeVec_iff {k : ℕ} (s : EncodingSeq k) (j : Fin (2 ^ k / 2)) :
    0 < encodingSeqEdgeVec s j ↔ (s (sliceIdx k j)).map Subtype.val = some j := by
  rw [encodingSeqEdgeVec_apply]; split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (sub_lt_encodingSeqPrevExp s (sliceIdx k j))
    omega
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hm ↦ absurd hm h⟩

private def encodingSeqRank {k : ℕ} (s : EncodingSeq k) (j : Fin (2 ^ k / 2)) : ℕ :=
  if (s (sliceIdx k j)).map Subtype.val = some j then (sliceIdx k j).val else k + j.val

private lemma encodingSeqRank_injective {k : ℕ} (s : EncodingSeq k) :
    Function.Injective (encodingSeqRank s) := by
  intro j₁ j₂ heq; dsimp [encodingSeqRank] at heq; split_ifs at heq with h₁ h₂ h₂
  · rw [Fin.ext heq, h₂] at h₁; exact Option.some.inj h₁.symm
  · have := (sliceIdx k j₁).isLt; omega
  · have := (sliceIdx k j₂).isLt; omega
  · exact Fin.ext (by omega)

/-- Real cost vector associated to an encoding sequence `s : EncodingSeq k`. -/
def encodingSeqCost {k : ℕ} (s : EncodingSeq k) (j : Fin (2 ^ k / 2)) : ℝ :=
  (encodingSeqRank s j : ℝ)

/-- Canonical permutation placing the non-`none` entries of `s` first in slice order. -/
def encodingSeqPerm {k : ℕ} (s : EncodingSeq k) : Equiv.Perm (Fin (2 ^ k / 2)) :=
  Tuple.sort (encodingSeqRank s)

theorem isStrictCostPerm_encodingSeqPerm {k : ℕ} (s : EncodingSeq k) :
    IsStrictCostPerm (encodingSeqCost s) (encodingSeqPerm s) := by
  rw [isStrictCostPerm_iff]
  have hstrict := (Tuple.monotone_sort (encodingSeqRank s)).strictMono_of_injective
    ((encodingSeqRank_injective s).comp (encodingSeqPerm s).injective)
  intro a b hab
  exact Nat.cast_lt.mpr (hstrict hab)

private def posSliceSet (k : ℕ) (t : Fin (2 ^ k / 2) → ℕ) (idx : Fin k) :
    Finset (Fin (2 ^ k / 2)) := (sliceSet k idx).filter fun j ↦ 0 < t j

private lemma card_posSliceSet_le_one {k : ℕ} (φ : Equiv.Perm (Fin (2 ^ k / 2))) (idx : Fin k) :
    (posSliceSet k (blgEdgeVec (2 ^ k) φ) idx).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro a b ha hb; by_contra hne
  rw [posSliceSet, Finset.mem_filter] at ha hb
  rcases lt_or_gt_of_ne (φ.symm.injective.ne hne) with hlt | hgt
  · have := blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt φ ha.1 hb.1 hlt; omega
  · have := blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt φ hb.1 ha.1 hgt; omega

private lemma nonempty_posSliceSet_last {k : ℕ} (hk : 1 ≤ k) (φ : Equiv.Perm (Fin (2 ^ k / 2))) :
    (posSliceSet k (blgEdgeVec (2 ^ k) φ) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).Nonempty := by
  let idxLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hcard : 0 < (sliceSet k idxLast).card := by rw [card_sliceSet]; positivity
  obtain ⟨iStar, hiStar, hmin⟩ := Finset.exists_min_image (sliceSet k idxLast)
    (fun j ↦ (φ.symm j).val) (Finset.card_pos.mp hcard)
  refine ⟨iStar, Finset.mem_filter.mpr ⟨hiStar, ?_⟩⟩
  rw [zero_lt_blgEdgeVec_iff_lt_higher_slices (isStrictCostPerm_rank (2 ^ k) φ) hiStar]
  · intro idx' hlt; exfalso; have h1 := idx'.isLt; have h2 : k - 1 < idx'.val := hlt; omega
  · intro j hj; exact_mod_cast hmin j hj

private def encodingSeqOfBLGVec {k : ℕ} (hk : 1 ≤ k) (t : Fin (2 ^ k / 2) → ℕ)
    (ht : IsBLGPathVec (2 ^ k) t) : EncodingSeq k where
  toFun idx :=
    if h : (posSliceSet k t idx).Nonempty then
      some ⟨(posSliceSet k t idx).min' h, (Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩
    else none
  isSome_of_succ_eq idx hidx := by
    obtain ⟨φ, rfl⟩ := isBLGPathVec_iff_exists_perm.mp ht
    rw [show idx = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]
    simp [nonempty_posSliceSet_last hk φ]

private lemma encodingSeqOfBLGVec_eq_some_iff {k : ℕ} (hk : 1 ≤ k)
    {t : Fin (2 ^ k / 2) → ℕ} (ht : IsBLGPathVec (2 ^ k) t)
    {idx : Fin k} {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx) :
    encodingSeqOfBLGVec hk t ht idx = some ⟨j, hj⟩ ↔ 0 < t j := by
  obtain ⟨φ, rfl⟩ := isBLGPathVec_iff_exists_perm.mp ht
  dsimp [encodingSeqOfBLGVec]; split_ifs with hne
  · refine ⟨fun hs ↦ ?_, fun hpos ↦ congrArg some (Subtype.ext (Finset.card_le_one_iff.mp
      (card_posSliceSet_le_one φ idx) (Finset.min'_mem _ hne) (Finset.mem_filter.mpr ⟨hj, hpos⟩)))⟩
    have hval : (posSliceSet k (blgEdgeVec (2 ^ k) φ) idx).min' hne = j := by
      simpa using congrArg Subtype.val (Option.some.inj hs)
    rw [← hval]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · simp only [false_iff, not_lt, Nat.le_zero]; by_contra hpos
    exact hne ⟨j, Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hpos⟩⟩

private lemma symm_lt_iff_slice_lt_of_pos {k : ℕ} (φ : Equiv.Perm (Fin (2 ^ k / 2)))
    {idx₁ idx₂ : Fin k} {x₁ x₂ : Fin (2 ^ k / 2)}
    (hx₁ : x₁ ∈ sliceSet k idx₁) (hx₂ : x₂ ∈ sliceSet k idx₂)
    (hp₁ : 0 < blgEdgeVec (2 ^ k) φ x₁) (hp₂ : 0 < blgEdgeVec (2 ^ k) φ x₂) :
    idx₁ < idx₂ ↔ φ.symm x₁ < φ.symm x₂ := by
  have hstep : ∀ {a b : Fin k} {u v : Fin (2 ^ k / 2)}, u ∈ sliceSet k a → v ∈ sliceSet k b →
      0 < blgEdgeVec (2 ^ k) φ u → a < b → φ.symm u < φ.symm v := by
    intro a b u v hu hv hpu hab
    have hmin_u : ∀ z ∈ sliceSet k a, ((φ.symm u).val : ℝ) ≤ ((φ.symm z).val : ℝ) := by
      intro z hz; by_contra hlt_r
      have := blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt φ hz hu
        (Fin.lt_def.mpr (by exact_mod_cast not_le.mp hlt_r)); omega
    exact (isStrictCostPerm_rank (2 ^ k) φ).symm_lt_iff.mpr
      ((zero_lt_blgEdgeVec_iff_lt_higher_slices
        (isStrictCostPerm_rank (2 ^ k) φ) hu hmin_u).mp hpu b hab v hv)
  refine ⟨hstep hx₁ hx₂ hp₁, fun hlt_s ↦ ?_⟩
  rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
  · exact hlt
  · have := blgEdgeVec_eq_zero_of_mem_sliceSet_of_lt φ hx₁ hx₂ hlt_s; omega
  · exact absurd (hlt_s.trans (hstep hx₂ hx₁ hp₂ hgt)) (lt_irrefl _)

private lemma gSeq_eq_of_blgEdgeVec_zero_Ico {n a b : ℕ} (φ : Equiv.Perm (Fin (n / 2)))
    (hab : a ≤ b) (hb : b ≤ n / 2)
    (hz : ∀ t (ht : t < n / 2), a ≤ t → t < b → blgEdgeVec n φ (φ ⟨t, ht⟩) = 0) :
    gSeq n φ b = gSeq n φ a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hm_lt : m < n / 2 := by omega
      have h0 := hz m hm_lt (by omega) (Nat.lt_succ_self m); rw [blgEdgeVec_apply_perm] at h0
      have hle : gSeq n φ (m + 1) ≤ gSeq n φ m := gSeq_antitone n φ (by omega)
      change gSeq n φ m - gSeq n φ (m + 1) = 0 at h0
      rw [show gSeq n φ (m + 1) = gSeq n φ m by omega]
      exact ih (by omega) (by omega) fun t ht h1 h2 ↦ hz t ht h1 (by omega)

private lemma gSeq_succ_eq_of_pos_blgEdgeVec {k : ℕ} (φ : Equiv.Perm (Fin (2 ^ k / 2)))
    {idx : Fin k} {x : Fin (2 ^ k / 2)} (hx : x ∈ sliceSet k idx)
    (hpos : 0 < blgEdgeVec (2 ^ k) φ x) :
    gSeq (2 ^ k) φ ((φ.symm x).val + 1) = 2 ^ (k - (idx.val + 1)) := by
  obtain ⟨r, _, hr⟩ := gSeq_two_pow_eq_pow_two k φ (φ.symm x).val
  have hr_gt : k - (idx.val + 1) < r := by
    by_contra hle
    have := blgEdgeVec_eq_zero_of_gSeq_le φ hx (hr ▸ Nat.pow_le_pow_right (by decide) (by omega))
    omega
  exact gSeq_succ_symm_eq_of_dvd φ hx (hr ▸ Nat.pow_dvd_pow 2 (by omega))

private lemma encodingSeqEdgeVec_encodingSeqOfBLGVec {k : ℕ} (hk : 1 ≤ k)
    (t : Fin (2 ^ k / 2) → ℕ) (ht : IsBLGPathVec (2 ^ k) t) :
    encodingSeqEdgeVec (encodingSeqOfBLGVec hk t ht) = t := by
  let s := encodingSeqOfBLGVec hk t ht
  obtain ⟨φ, hφ_eq⟩ := isBLGPathVec_iff_exists_perm.mp ht
  ext j
  have hj := mem_sliceSet_sliceIdx k j
  have hs_iff := encodingSeqOfBLGVec_eq_some_iff hk ht hj
  by_cases hpos : 0 < t j
  · have hpos' : 0 < blgEdgeVec (2 ^ k) φ j := hφ_eq ▸ hpos
    rw [encodingSeqEdgeVec_apply_of_eq s (hs_iff.mpr hpos), hφ_eq, blgEdgeVec_apply,
      gSeq_succ_eq_of_pos_blgEdgeVec φ hj hpos']
    have hact : ∀ m (hm : m < 2 ^ k / 2), m < (φ.symm j).val →
        blgEdgeVec (2 ^ k) φ (φ ⟨m, hm⟩) ≠ 0 →
        ∃ iMid : Fin k, iMid < sliceIdx k j ∧ (s iMid).isSome ∧
          (∀ y : sliceSet k iMid, s iMid = some y → (φ.symm y.1).val = m) := by
      intro m hm hlt_m hnz
      have hm_pos := Nat.pos_of_ne_zero hnz; let u := φ ⟨m, hm⟩
      have hu_mem := mem_sliceSet_sliceIdx k u
      have hs_u := (encodingSeqOfBLGVec_eq_some_iff hk ht hu_mem).mpr (hφ_eq.symm ▸ hm_pos)
      refine ⟨sliceIdx k u, (symm_lt_iff_slice_lt_of_pos φ hu_mem hj hm_pos hpos').mpr
        (by simpa [u, Fin.lt_def] using hlt_m), by rw [hs_u]; rfl, fun y hy ↦ ?_⟩
      simp [congrArg Subtype.val (Option.some.inj (hy.symm.trans hs_u)), u]
    have hg_prev : gSeq (2 ^ k) φ (φ.symm j).val = 2 ^ encodingSeqPrevExp s (sliceIdx k j) := by
      dsimp [encodingSeqPrevExp]; split_ifs with hne
      · let F := Finset.univ.filter fun i : Fin k ↦ i < sliceIdx k j ∧ (s i).isSome
        have hiMax := Finset.mem_filter.mp (Finset.max'_mem F hne)
        obtain ⟨y, hy_eq⟩ := Option.isSome_iff_exists.mp hiMax.2.2
        have hy_pos : 0 < blgEdgeVec (2 ^ k) φ y.1 :=
          hφ_eq ▸ (encodingSeqOfBLGVec_eq_some_iff hk ht y.2).mp hy_eq
        rw [← gSeq_succ_eq_of_pos_blgEdgeVec φ y.2 hy_pos]
        refine gSeq_eq_of_blgEdgeVec_zero_Ico φ
          ((symm_lt_iff_slice_lt_of_pos φ y.2 hj hy_pos hpos').mp hiMax.2.1)
          (φ.symm j).isLt.le fun m hm hge hlt_m ↦ ?_
        by_contra hnz; obtain ⟨iMid, hlt2, his, hval⟩ := hact m hm hlt_m hnz
        obtain ⟨z, hz_eq⟩ := Option.isSome_iff_exists.mp his
        have hz_pos : 0 < blgEdgeVec (2 ^ k) φ z.1 :=
          hφ_eq ▸ (encodingSeqOfBLGVec_eq_some_iff hk ht z.2).mp hz_eq
        have hlt1 : F.max' hne < iMid := (symm_lt_iff_slice_lt_of_pos φ y.2 z.2 hy_pos hz_pos).mpr
          (Fin.lt_def.mpr (by rw [hval z hz_eq]; exact hge))
        exact absurd (hlt1.trans_le (Finset.le_max' F iMid
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, his⟩))) (lt_irrefl _)
      · trans gSeq (2 ^ k) φ 0
        · refine gSeq_eq_of_blgEdgeVec_zero_Ico φ (Nat.zero_le _) (φ.symm j).isLt.le
            fun m hm _ hlt_m ↦ ?_
          by_contra hnz; obtain ⟨iMid, hlt2, his, _⟩ := hact m hm hlt_m hnz
          exact hne ⟨iMid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, his⟩⟩
        · exact gSeq_zero (2 ^ k) φ
    rw [hg_prev]
  · have hs_ne : (s (sliceIdx k j)).map Subtype.val ≠ some j :=
      fun hm ↦ hpos (hs_iff.mp ((map_val_eq_some_iff s hj).mp hm))
    rw [encodingSeqEdgeVec_apply, show t j = 0 by omega]
    exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hs_ne

/-- **Claim 4.5** (`\label{cm:unique}`): BLG path vectors on `2 ^ k` vertices are uniquely
determined by their support `{i | 0 < p i}`. -/
theorem blgEdgeVec_eq_of_support_eq {k : ℕ} {p h : Fin (2 ^ k / 2) → ℕ}
    (hp : IsBLGPathVec (2 ^ k) p) (hh : IsBLGPathVec (2 ^ k) h)
    (hsupp : {i : Fin (2 ^ k / 2) | 0 < p i} = {i : Fin (2 ^ k / 2) | 0 < h i}) : p = h := by
  rcases eq_or_ne k 0 with rfl | hk0
  · ext i; exact i.elim0
  have hk1 : 1 ≤ k := by omega
  have hseq : encodingSeqOfBLGVec hk1 p hp = encodingSeqOfBLGVec hk1 h hh :=
    EncodingSeq.ext fun idx ↦ by
      have hfilter : posSliceSet k p idx = posSliceSet k h idx := by
        ext j; simpa [posSliceSet] using fun _ ↦ Set.ext_iff.mp hsupp j
      dsimp [encodingSeqOfBLGVec]; simp_rw [hfilter]
  rw [← encodingSeqEdgeVec_encodingSeqOfBLGVec hk1 p hp, hseq,
    encodingSeqEdgeVec_encodingSeqOfBLGVec hk1 h hh]

private lemma encodingSeqRank_of_some {k : ℕ} (s : EncodingSeq k) {idx : Fin k}
    {x : sliceSet k idx} (hs : s idx = some x) : encodingSeqRank s x.1 = idx.val := by
  have hmap : (s idx).map Subtype.val = some x.1 := by rw [hs]; rfl
  dsimp [encodingSeqRank]; rw [sliceIdx_eq_iff.mpr x.2, ite_eq_left_iff.mpr fun hn ↦ absurd hmap hn]

private lemma encodingSeqRank_of_map_ne {k : ℕ} (s : EncodingSeq k) {idx : Fin k}
    {j : Fin (2 ^ k / 2)} (hj : j ∈ sliceSet k idx) (hne : (s idx).map Subtype.val ≠ some j) :
    encodingSeqRank s j = k + j.val := by
  dsimp [encodingSeqRank]; rw [sliceIdx_eq_iff.mpr hj]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hne

private lemma zero_lt_blgEdgeVec_encodingSeqPerm_iff {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k)
    (j : Fin (2 ^ k / 2)) :
    0 < blgEdgeVec (2 ^ k) (encodingSeqPerm s) j ↔
      (s (sliceIdx k j)).map Subtype.val = some j := by
  have hstrict := isStrictCostPerm_encodingSeqPerm s
  have hrev : ∀ z : Fin (2 ^ k / 2), (s (sliceIdx k z)).map Subtype.val = some z →
      0 < blgEdgeVec (2 ^ k) (encodingSeqPerm s) z := fun z hs_map ↦ by
    have hz_mem := mem_sliceSet_sliceIdx k z
    have hz_rank : encodingSeqRank s z = (sliceIdx k z).val := by
      dsimp [encodingSeqRank]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hs_map hn
    have hmin_z : ∀ w ∈ sliceSet k (sliceIdx k z),
        encodingSeqCost s z ≤ encodingSeqCost s w := fun w hw ↦ by
      rcases eq_or_ne w z with rfl | hne
      · exact le_rfl
      · dsimp [encodingSeqCost]; rw [hz_rank,
          encodingSeqRank_of_map_ne s hw (fun hc ↦ hne (Option.some.inj (hc.symm.trans hs_map)))]
        exact Nat.cast_le.mpr (by have := (sliceIdx k z).isLt; omega)
    rw [zero_lt_blgEdgeVec_iff_lt_higher_slices hstrict hz_mem hmin_z]
    intro idx' hlt w hw; dsimp [encodingSeqCost]; rw [hz_rank]
    refine Nat.cast_lt.mpr ?_; dsimp [encodingSeqRank]; rw [sliceIdx_eq_iff.mpr hw]
    split_ifs
    · exact hlt
    · have := (sliceIdx k z).isLt; omega
  refine ⟨fun hpos ↦ ?_, hrev j⟩
  have hj := mem_sliceSet_sliceIdx k j
  rcases hs : s (sliceIdx k j) with _ | x
  · exfalso; obtain ⟨xLast, hxLast⟩ := Option.isSome_iff_exists.mp (s.isSome_last hk)
    have hcost : encodingSeqCost s xLast.1 < encodingSeqCost s j := by
      dsimp [encodingSeqCost]; rw [encodingSeqRank_of_some s hxLast,
        encodingSeqRank_of_map_ne s hj (by rw [hs]; simp)]
      exact Nat.cast_lt.mpr (by omega)
    have hlt_s := hstrict.symm_lt_iff.mpr hcost
    have hg_le := (gSeq_two_pow_antitone k (encodingSeqPerm s)
      (show ((encodingSeqPerm s).symm xLast.1).val + 1 ≤
        ((encodingSeqPerm s).symm j).val from hlt_s)).trans
      ((gSeq_succ_symm_le_of_mem_sliceSet (encodingSeqPerm s) xLast.2).trans
        (Nat.pow_le_pow_right (by decide)
          (by omega : k - ((k - 1) + 1) ≤ k - ((sliceIdx k j).val + 1))))
    have := blgEdgeVec_eq_zero_of_gSeq_le (encodingSeqPerm s) hj hg_le; omega
  · have hx_pos := hrev x.1 (by rw [sliceIdx_eq_iff.mpr x.2, hs]; rfl)
    exact congrArg some (Finset.card_le_one_iff.mp
      (card_posSliceSet_le_one (encodingSeqPerm s) (sliceIdx k j))
      (Finset.mem_filter.mpr ⟨x.2, hx_pos⟩) (Finset.mem_filter.mpr ⟨hj, hpos⟩))

private lemma encodingSeqOfBLGVec_blgEdgeVec_encodingSeqPerm {k : ℕ} (hk : 1 ≤ k)
    (s : EncodingSeq k) :
    encodingSeqOfBLGVec hk (blgEdgeVec (2 ^ k) (encodingSeqPerm s))
      (isBLGPathVec_iff_exists_perm.mpr ⟨encodingSeqPerm s, rfl⟩) = s := by
  let ht := isBLGPathVec_iff_exists_perm.mpr ⟨encodingSeqPerm s, rfl⟩
  refine EncodingSeq.ext fun idx ↦ ?_
  rcases hopt : s idx with _ | x
  · cases hres : encodingSeqOfBLGVec hk _ ht idx with
    | none => rfl
    | some y =>
      have hs_y := (zero_lt_blgEdgeVec_encodingSeqPerm_iff hk s y.1).mp
        ((encodingSeqOfBLGVec_eq_some_iff hk ht y.2).mp hres)
      rw [sliceIdx_eq_iff.mpr y.2, hopt] at hs_y; simp at hs_y
  · refine (encodingSeqOfBLGVec_eq_some_iff hk ht x.2).mpr ?_
    rw [zero_lt_blgEdgeVec_encodingSeqPerm_iff hk s x.1, sliceIdx_eq_iff.mpr x.2, hopt]; rfl

@[simp]
theorem blgEdgeVec_encodingSeqPerm {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k) :
    blgEdgeVec (2 ^ k) (encodingSeqPerm s) = encodingSeqEdgeVec s := by
  have h1 := encodingSeqEdgeVec_encodingSeqOfBLGVec hk (blgEdgeVec (2 ^ k) (encodingSeqPerm s))
    (isBLGPathVec_iff_exists_perm.mpr ⟨encodingSeqPerm s, rfl⟩)
  rwa [encodingSeqOfBLGVec_blgEdgeVec_encodingSeqPerm hk s, eq_comm] at h1

theorem isBLGPathVec_encodingSeqEdgeVec {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k) :
    IsBLGPathVec (2 ^ k) (encodingSeqEdgeVec s) :=
  blgEdgeVec_encodingSeqPerm hk s ▸ isBLGPathVec_iff_exists_perm.mpr ⟨encodingSeqPerm s, rfl⟩

/-- **Proposition 4.6** (`\label{prop:bij}`): BLG path vectors on `2 ^ k` vertices (`1 ≤ k`) are
in bijection with `EncodingSeq k`. -/
def blgPathVecEquivEncodingSeq (k : ℕ) (hk : 1 ≤ k) :
    {t : Fin (2 ^ k / 2) → ℕ // IsBLGPathVec (2 ^ k) t} ≃ EncodingSeq k where
  toFun t := encodingSeqOfBLGVec hk t.1 t.2
  invFun s := ⟨encodingSeqEdgeVec s, isBLGPathVec_encodingSeqEdgeVec hk s⟩
  left_inv t := Subtype.ext (encodingSeqEdgeVec_encodingSeqOfBLGVec hk t.1 t.2)
  right_inv s := by
    simpa [blgEdgeVec_encodingSeqPerm hk s] using
      encodingSeqOfBLGVec_blgEdgeVec_encodingSeqPerm hk s

@[simp]
theorem blgPathVecEquivEncodingSeq_symm_coe {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k) :
    ((blgPathVecEquivEncodingSeq k hk).symm s).1 = encodingSeqEdgeVec s := by rfl

theorem blgStopIndex_encodingSeqPerm {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k) :
    blgStopIndex (2 ^ k) (encodingSeqPerm s) =
      ((encodingSeqPerm s).symm ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk)).1).val + 1 := by
  have hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  let xLast := (s ⟨k - 1, by omega⟩).get (s.isSome_last hk)
  have hx_pos : 0 < blgEdgeVec (2 ^ k) (encodingSeqPerm s) xLast.1 := by
    rw [blgEdgeVec_encodingSeqPerm hk s, zero_lt_encodingSeqEdgeVec_iff,
      sliceIdx_eq_iff.mpr xLast.2, show s ⟨k - 1, by omega⟩ = some xLast by simp [xLast]]; rfl
  have hlt_stop : ((encodingSeqPerm s).symm xLast.1).val <
      blgStopIndex (2 ^ k) (encodingSeqPerm s) := by
    by_contra hge
    have h0 := blgEdgeVec_eq_zero_of_blgStopIndex_le hn2 (encodingSeqPerm s) (Nat.not_lt.mp hge)
    rw [Equiv.apply_symm_apply] at h0; omega
  have hg_le1 : gSeq (2 ^ k) (encodingSeqPerm s) (((encodingSeqPerm s).symm xLast.1).val + 1) ≤ 1 :=
    by simpa [show k - (k - 1 + 1) = 0 by omega] using
      gSeq_succ_symm_le_of_mem_sliceSet (encodingSeqPerm s) xLast.2
  have hle_stop : blgStopIndex (2 ^ k) (encodingSeqPerm s) ≤
      ((encodingSeqPerm s).symm xLast.1).val + 1 := by
    by_contra hgt
    have := one_lt_gSeq_of_lt_blgStopIndex hn2 (encodingSeqPerm s) (Nat.lt_of_not_ge hgt); omega
  change blgStopIndex (2 ^ k) (encodingSeqPerm s) = ((encodingSeqPerm s).symm xLast.1).val + 1
  omega

theorem encodingSeqPerm_blgStopIndex_sub_one {k : ℕ} (hk : 1 ≤ k) (s : EncodingSeq k) :
    (encodingSeqPerm s) ⟨blgStopIndex (2 ^ k) (encodingSeqPerm s) - 1, by
      have hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
      have := one_le_blgStopIndex hn2 (encodingSeqPerm s)
      have := blgStopIndex_le_half hn2 (encodingSeqPerm s); omega⟩ =
      ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk)).1 := by
  rw [← (encodingSeqPerm s).eq_symm_apply]
  exact Fin.ext (by dsimp; rw [blgStopIndex_encodingSeqPerm hk s]; omega)

theorem encodingSeqEdgeVec_last_of_prev_isSome {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (hs : (s ⟨k - 2, by omega⟩).isSome) :
    encodingSeqEdgeVec s ((s ⟨k - 1, by omega⟩).get (s.isSome_last (by omega))).1 = 1 := by
  let idxLast : Fin k := ⟨k - 1, by omega⟩; let idxPrev : Fin k := ⟨k - 2, by omega⟩
  let xLast := (s idxLast).get (s.isSome_last (by omega))
  rw [encodingSeqEdgeVec_apply_of_eq s (show s idxLast = some xLast by simp [xLast])]
  have hprev_exp : encodingSeqPrevExp s idxLast = 1 := by
    let F := Finset.univ.filter fun j : Fin k ↦ j < idxLast ∧ (s j).isSome
    have hmem : idxPrev ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [idxPrev, idxLast]; omega), hs⟩
    have hne : F.Nonempty := ⟨idxPrev, hmem⟩
    dsimp [encodingSeqPrevExp]; simp only [F, hne, ↓reduceDIte]
    have hge : k - 2 ≤ ((Finset.univ.filter fun j : Fin k ↦ j < idxLast ∧ (s j).isSome).max'
        hne).val := Fin.le_iff_val_le_val.mp (Finset.le_max' F idxPrev hmem)
    have hlt : ((Finset.univ.filter fun j : Fin k ↦ j < idxLast ∧ (s j).isSome).max' hne).val <
        k - 1 := Fin.lt_def.mp (Finset.mem_filter.mp (F.max'_mem hne)).2.1
    omega
  rw [hprev_exp, show k - (idxLast.val + 1) = 0 by dsimp [idxLast]; omega]; decide

/-- When `2 ≤ k` and `(s ⟨k - 2, _⟩).isSome`, `gSeq (2 ^ k) (encodingSeqPerm s)` equals `2` at
`blgStopIndex (2 ^ k) (encodingSeqPerm s) - 1`. -/
theorem gSeq_encodingSeqPerm_blgStopIndex_sub_one {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (hs : (s ⟨k - 2, by omega⟩).isSome) :
    gSeq (2 ^ k) (encodingSeqPerm s) (blgStopIndex (2 ^ k) (encodingSeqPerm s) - 1) = 2 := by
  have hk1 : 1 ≤ k := by omega
  have hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
  let m := ((encodingSeqPerm s).symm ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk1)).1).val
  have hm_stop := blgStopIndex_encodingSeqPerm hk1 s
  have hvec : blgEdgeVec (2 ^ k) (encodingSeqPerm s)
      ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk1)).1 = 1 := by
    rw [blgEdgeVec_encodingSeqPerm hk1 s]; exact encodingSeqEdgeVec_last_of_prev_isSome hk s hs
  rw [blgEdgeVec_apply] at hvec
  change gSeq (2 ^ k) (encodingSeqPerm s) m - gSeq (2 ^ k) (encodingSeqPerm s) (m + 1) = 1 at hvec
  have hg_end : gSeq (2 ^ k) (encodingSeqPerm s) (m + 1) = 1 := by
    rw [← hm_stop]; exact gSeq_blgStopIndex hn2 (encodingSeqPerm s)
  have hle : gSeq (2 ^ k) (encodingSeqPerm s) (m + 1) ≤ gSeq (2 ^ k) (encodingSeqPerm s) m :=
    gSeq_antitone (2 ^ k) (encodingSeqPerm s) (Nat.le_succ m)
  rw [hm_stop, show m + 1 - 1 = m by omega]
  omega

/-! ### 4. Counting BLG Paths and Superpolynomial Lower Bounds (Props 4.7–4.8 & Cor 4.9) -/

private def equivInitProdLast {k : ℕ} (hk : 1 ≤ k) :
    EncodingSeq k ≃ ((i : Fin (k - 1)) → Option (sliceSet k ⟨i.val, by omega⟩)) ×
      sliceSet k ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ where
  toFun s := (fun i ↦ s ⟨i.val, by omega⟩,
    (s ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).get (s.isSome_last hk))
  invFun p :=
    { toFun := fun j ↦ if hj : j.val < k - 1 then p.1 ⟨j.val, hj⟩
        else (Fin.ext (by dsimp; omega) : ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = j) ▸ some p.2
      isSome_of_succ_eq := fun j _ ↦ by
        have heq : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        subst heq; simp }
  left_inv s := EncodingSeq.ext fun j ↦ by
    dsimp; split_ifs with hj
    · rfl
    · have heq : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst heq; simp
  right_inv p := by
    rcases p with ⟨f, xLast⟩; refine Prod.ext (funext fun i ↦ ?_) ?_
    · dsimp; simp [i.isLt]
    · dsimp; simp

/-- **Proposition 4.7 (encoding sequences)** (`\label{prop:BLGPaths}`). -/
theorem card_encodingSeq (k : ℕ) (hk : 4 ≤ k) :
    Fintype.card (EncodingSeq k) = 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by
  rw [Fintype.card_congr (equivInitProdLast (by omega : 1 ≤ k)), Fintype.card_prod, Fintype.card_pi]
  simp_rw [Fintype.card_option, Fintype.card_coe]; rw [card_sliceSet_last (by omega : 2 ≤ k)]
  have hprod : (∏ i : Fin (k - 1), ((sliceSet k ⟨i.val, by omega⟩).card + 1)) =
      2 * 2 * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by
    have heq_fn : (∏ i : Fin (k - 1), ((sliceSet k ⟨i.val, by omega⟩).card + 1)) =
        ∏ m ∈ Finset.range (k - 1), (2 ^ (m - 1) + 1) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [card_sliceSet]
    have hsplit : Finset.range (k - 1) =
        insert 0 (insert 1 ((Finset.Icc 1 (k - 3)).image (fun i ↦ i + 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · rcases eq_or_ne m 0 with rfl | hm0
        · exact Or.inl rfl
        rcases eq_or_ne m 1 with rfl | hm1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | rfl | ⟨i, ⟨_, _⟩, rfl⟩) <;> omega
    rw [heq_fn, hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_image (fun a _ b _ hab ↦ by omega)]
    simp only [Nat.zero_sub, Nat.sub_self, pow_zero, Nat.add_sub_cancel]; ring
  rw [hprod]
  have h2k : 2 * 2 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (2 : ℕ) * 2 = 2 ^ 2 by rfl, ← pow_add, show 2 + (k - 2) = k by omega]
  calc (2 * 2 * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) * 2 ^ (k - 2)
      = (2 * 2 * 2 ^ (k - 2)) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by ring
    _ = 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by rw [h2k]

theorem encodingSeqEdgeVec_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (encodingSeqEdgeVec (k := k)) := fun _ _ heq ↦
  (blgPathVecEquivEncodingSeq k hk).symm.injective (Subtype.ext heq)

/-- **Proposition 4.7 (BLG path vectors)** (`\label{prop:BLGPaths}`). -/
theorem ncard_isBLGPathVec (k : ℕ) (hk : 4 ≤ k) :
    {t : Fin (2 ^ k / 2) → ℕ | IsBLGPathVec (2 ^ k) t}.ncard =
      2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hrange : {t : Fin (2 ^ k / 2) → ℕ | IsBLGPathVec (2 ^ k) t} =
      Set.range (encodingSeqEdgeVec (k := k)) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ht ↦ ⟨blgPathVecEquivEncodingSeq k hk1 ⟨t, ht⟩,
      encodingSeqEdgeVec_encodingSeqOfBLGVec hk1 t ht⟩,
      fun ⟨s, hs⟩ ↦ hs ▸ isBLGPathVec_encodingSeqEdgeVec hk1 s⟩
  rw [hrange, Set.ncard_range_of_injective (encodingSeqEdgeVec_injective hk1),
    Nat.card_eq_fintype_card, card_encodingSeq k hk]

private lemma two_mul_sum_Icc_one (m : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 m, i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]; ring

/-- **Proposition 4.8** (`main.tex` lines 735–749). -/
theorem two_pow_lt_blgPathCount (k : ℕ) (hk : 4 ≤ k) :
    2 ^ ((k ^ 2 - 3 * k) / 2) < 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by
  have hsum := two_mul_sum_Icc_one (k - 3)
  have hexp_lt : (k ^ 2 - 3 * k) / 2 < k + ∑ i ∈ Finset.Icc 1 (k - 3), i := by
    have hsq : k ^ 2 - 3 * k = (k - 3) * (k - 3) + 3 * (k - 3) := by
      conv_lhs => rw [show k = (k - 3) + 3 by omega]
      rw [show ((k - 3) + 3) ^ 2 = (k - 3) * (k - 3) + 6 * (k - 3) + 9 by ring]; omega
    have hm : (k - 3) * (k - 3 + 1) = (k - 3) * (k - 3) + (k - 3) := by ring
    omega
  calc 2 ^ ((k ^ 2 - 3 * k) / 2)
      < 2 ^ (k + ∑ i ∈ Finset.Icc 1 (k - 3), i) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ = 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), 2 ^ i := by rw [pow_add, Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦ Nat.le_succ (2 ^ i))

/-- **Corollary 4.9** (`main.tex` lines 753–755): lower bound on OEIS A352568 and OEIS A030077
on powers of `2`. -/
theorem card_le_numRealizablePathEdgeLengths_and_euclidean {k : ℕ} (hk : 4 ≤ k) :
    2 ^ k * (∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) ≤
        SimpleGraph.numRealizablePathEdgeLengths (2 ^ k) ∧
      2 ^ k * (∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) ≤
        SimpleGraph.numRealizableEuclideanPathLengths (2 ^ k) ∧
      2 ^ ((k ^ 2 - 3 * k) / 2) <
        2 ^ k * (∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
  have hle_path : Fintype.card (EncodingSeq k) ≤
      SimpleGraph.numRealizablePathEdgeLengths (2 ^ k) :=
    SimpleGraph.card_le_numRealizablePathEdgeLengths_of_injective (encodingSeqEdgeVec (k := k))
      (fun s ↦ SimpleGraph.mem_realizablePathEdgeLengthVecs_iff.mpr <| by
        rw [← blgEdgeVec_encodingSeqPerm hk1 s]
        exact isRealizablePathEdgeLengths_blgEdgeVec hn2 (encodingSeqPerm s))
      (encodingSeqEdgeVec_injective hk1)
  rw [card_encodingSeq k hk] at hle_path
  refine ⟨hle_path, ?_, two_pow_lt_blgPathCount k hk⟩
  rwa [SimpleGraph.numRealizableEuclideanPathLengths_two_pow_eq]

/-- **Corollary 4.9 (superpolynomial growth)**: for every `C d : ℕ`, both OEIS A352568 and OEIS
A030077 strictly exceed `C * (2 ^ k) ^ d` for all sufficiently large `k`. -/
theorem superpolynomial_numRealizablePathEdgeLengths_and_euclidean (C d : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      C * (2 ^ k) ^ d < SimpleGraph.numRealizablePathEdgeLengths (2 ^ k) ∧
      C * (2 ^ k) ^ d < SimpleGraph.numRealizableEuclideanPathLengths (2 ^ k) := by
  refine ⟨max 4 (2 * C + 2 * d + 5), fun k hk ↦ ?_⟩
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkB : 2 * C + 2 * d + 5 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨h1, h2, hlt⟩ := card_le_numRealizablePathEdgeLengths_and_euclidean hk4
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hbound : C + k * d < (k ^ 2 - 3 * k) / 2 := by
    have hmul : (2 * C + 2 * d + 5) * k ≤ k * k := Nat.mul_le_mul_right k hkB
    have hk2 : 2 * (C + k * d) + 2 + 3 * k ≤ k ^ 2 := by rw [sq]; nlinarith
    omega
  have hpow : C * (2 ^ k) ^ d < 2 ^ ((k ^ 2 - 3 * k) / 2) := by
    calc C * (2 ^ k) ^ d
        < 2 ^ C * (2 ^ k) ^ d := Nat.mul_lt_mul_of_pos_right hC (pow_pos (by positivity) d)
      _ = 2 ^ (C + k * d) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ ((k ^ 2 - 3 * k) / 2) := Nat.pow_lt_pow_right (by decide) hbound
  exact ⟨hpow.trans (hlt.trans_le h1), hpow.trans (hlt.trans_le h2)⟩

end Papers.arxiv_2506_10758
