module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.GreenPolynomial
public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.Algebra
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Tactic.Ring

/-!
# Hall-Littlewood Raising-Operator Definitions and Dual Families

Defines the one-part Hall-Littlewood generators `qₙ` and dual generators `bₙ = ω(qₙ)`, together
with raising-operator Hall-Littlewood functions `Q_λ` and `B_λ = ω(Q_λ)` for arbitrary integer
compositions `λ : List ℤ` and partitions `μ : n.Partition`, over any commutative ring `R` and
parameter `t : R`.

## Main declarations
- `Papers.arxiv_2511_01114.raiseWeight`: coefficient of `u^k` in `(1 - u) / (1 - t u)`.
- `Papers.arxiv_2511_01114.qGen`, `Papers.arxiv_2511_01114.bGen`: one-part symmetric functions.
- `Papers.arxiv_2511_01114.qPart`, `Papers.arxiv_2511_01114.bPart`: partition products.
- `Papers.arxiv_2511_01114.hlQComp`, `Papers.arxiv_2511_01114.hlBComp`: composition functions.
- `Papers.arxiv_2511_01114.hlQ`, `Papers.arxiv_2511_01114.hlB`: partition functions.
- `Papers.arxiv_2511_01114.hlC`: Macdonald normalization `c_μ(t) = ∏_i ∏_{j=1}^{k_i} (1 - t^j)`.

## Source correspondence (`main.tex`)
- Section 2.1–2.4 (`arXiv:2511.01114v1`): compositions, partitions, raising operators, `qₙ`, `bₙ`,
  `Q_λ`, `B_λ`, `ω`-duality, and `c_λ(t)`.

## Formalization Notes
- None in these definitions (the `c_μ(t)` inner product normalization is addressed in
  `InnerProduct.lean`).
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset

section BasicGenerators

variable {R : Type*} [CommRing R]

/-- Coefficient of `u^k` in the formal power series `(1 - u) / (1 - t u)`:
`1` for `k = 0`, and `(t - 1) * t ^ (k - 1)` for `k ≥ 1`. -/
def raiseWeight (t : R) (k : ℕ) : R :=
  if k = 0 then 1 else (t - 1) * t ^ (k - 1)

theorem raiseWeight_def (t : R) (k : ℕ) :
    raiseWeight t k = if k = 0 then 1 else (t - 1) * t ^ (k - 1) := (rfl)

@[simp, grind =] theorem raiseWeight_zero (t : R) : raiseWeight t 0 = 1 := by
  simp [raiseWeight_def]

@[simp, grind =] theorem raiseWeight_succ (t : R) (k : ℕ) :
    raiseWeight t (k + 1) = (t - 1) * t ^ k := by
  simp [raiseWeight_def]

@[simp, grind =] theorem map_raiseWeight {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (k : ℕ) : f (raiseWeight t k) = raiseWeight (f t) k := by
  cases k <;> simp [raiseWeight_def]

@[simp] theorem raiseWeight_eval_zero (k : ℕ) :
    raiseWeight (0 : R) k = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rcases k with _ | _ | k <;> simp [raiseWeight_def]

@[simp] theorem raiseWeight_eval_one (k : ℕ) :
    raiseWeight (1 : R) k = if k = 0 then 1 else 0 := by
  cases k <;> simp [raiseWeight_def]

variable (R) in
/-- Single-row Hall-Littlewood function `qₙ(X; t) ∈ Λ_R` defined by `[z^n] σ_z(X) λ_{-tz}(X)`.
Vanishes for `n < 0`. -/
noncomputable def qGen (t : R) (n : ℤ) : SymmetricFunction R :=
  if 0 ≤ n then
    ∑ k ∈ range (n.toNat + 1), (-t) ^ k •
      ((DirectSum.of _ (n.toNat - k) (stableHsymm R (n.toNat - k)) : SymmetricFunction R) *
        DirectSum.of _ k (stableEsymm R k))
  else 0

theorem qGen_def (t : R) (n : ℤ) :
    qGen R t n = if 0 ≤ n then
      ∑ k ∈ range (n.toNat + 1), (-t) ^ k •
        ((DirectSum.of _ (n.toNat - k) (stableHsymm R (n.toNat - k)) : SymmetricFunction R) *
          DirectSum.of _ k (stableEsymm R k))
    else 0 := (rfl)

@[simp, grind =] theorem qGen_of_neg (t : R) {n : ℤ} (hn : n < 0) : qGen R t n = 0 := by
  simp [qGen_def, hn.not_ge]

@[simp, grind =] theorem qGen_zero (t : R) : qGen R t 0 = 1 := by
  simp [qGen_def, stableHsymm_zero, stableEsymm_zero, of_stableSymmetricOne]

theorem qGen_natCast (t : R) (n : ℕ) :
    qGen R t n = ∑ k ∈ range (n + 1), (-t) ^ k •
      ((DirectSum.of _ (n - k) (stableHsymm R (n - k)) : SymmetricFunction R) *
        DirectSum.of _ k (stableEsymm R k)) := by
  simp [qGen_def]

@[simp, grind =] theorem qGen_eval_zero_nat (n : ℕ) :
    qGen R (0 : R) n = DirectSum.of _ n (stableHsymm R n) := by
  rw [qGen_natCast, Finset.sum_eq_single 0]
  · simp [stableEsymm_zero, of_stableSymmetricOne]
  · intro k _ hk
    simp [hk]
  · simp

@[simp] theorem qGen_one (t : R) :
    qGen R t 1 = (1 - t) • (DirectSum.of _ 1 (stableHsymm R 1) : SymmetricFunction R) := by
  rw [show (1 : ℤ) = (1 : ℕ) from rfl, qGen_natCast, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : stableEsymm R 1 = stableHsymm R 1 := by
    apply stableSymmetricSubmodule_ext
    intro d
    ext : 1
    simp [coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm]
  rw [Nat.sub_self]
  simp only [Nat.sub_zero, pow_zero, one_smul, stableEsymm_zero, of_stableSymmetricOne, mul_one,
    stableHsymm_zero, one_mul, pow_one, h1]
  rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]

variable (R) in
/-- Dual single-row function `bₙ(X; t) = ω(qₙ(X; t)) ∈ Λ_R` defined by `[z^n] λ_z(X) σ_{-tz}(X)`.
Vanishes for `n < 0`. -/
noncomputable def bGen (t : R) (n : ℤ) : SymmetricFunction R :=
  if 0 ≤ n then
    ∑ k ∈ range (n.toNat + 1), (-t) ^ k •
      ((DirectSum.of _ (n.toNat - k) (stableEsymm R (n.toNat - k)) : SymmetricFunction R) *
        DirectSum.of _ k (stableHsymm R k))
  else 0

theorem bGen_def (t : R) (n : ℤ) :
    bGen R t n = if 0 ≤ n then
      ∑ k ∈ range (n.toNat + 1), (-t) ^ k •
        ((DirectSum.of _ (n.toNat - k) (stableEsymm R (n.toNat - k)) : SymmetricFunction R) *
          DirectSum.of _ k (stableHsymm R k))
    else 0 := (rfl)

@[simp, grind =] theorem bGen_of_neg (t : R) {n : ℤ} (hn : n < 0) : bGen R t n = 0 := by
  simp [bGen_def, hn.not_ge]

@[simp, grind =] theorem bGen_zero (t : R) : bGen R t 0 = 1 := by
  simp [bGen_def, stableHsymm_zero, stableEsymm_zero, of_stableSymmetricOne]

theorem bGen_natCast (t : R) (n : ℕ) :
    bGen R t n = ∑ k ∈ range (n + 1), (-t) ^ k •
      ((DirectSum.of _ (n - k) (stableEsymm R (n - k)) : SymmetricFunction R) *
        DirectSum.of _ k (stableHsymm R k)) := by
  simp [bGen_def]

@[simp, grind =] theorem bGen_eval_zero_nat (n : ℕ) :
    bGen R (0 : R) n = DirectSum.of _ n (stableEsymm R n) := by
  rw [bGen_natCast, Finset.sum_eq_single 0]
  · simp [stableHsymm_zero, of_stableSymmetricOne]
  · intro k _ hk
    simp [hk]
  · simp

@[simp, grind =] theorem omega_qGen (t : R) (n : ℤ) :
    SymmetricFunction.omega R (qGen R t n) = bGen R t n := by
  rw [qGen_def, bGen_def]
  split_ifs with hn
  · simp only [map_sum, map_smul, map_mul, omega_of_stableHsymm, omega_of_stableEsymm]
  · simp

@[simp, grind =] theorem omega_bGen (t : R) (n : ℤ) :
    SymmetricFunction.omega R (bGen R t n) = qGen R t n := by
  rw [← omega_qGen t n, SymmetricFunction.omega_omega]

@[simp, grind =] theorem symMap_qGen {S : Type*} [CommRing S] (f : R →+* S) (t : R) (n : ℤ) :
    SchurQ.symMap f (qGen R t n) = qGen S (f t) n := by
  rw [qGen_def, qGen_def]
  split_ifs with hn
  · simp only [map_sum, SchurQ.symMap_smul, map_mul, SchurQ.symMap_of_stableHsymm,
      SchurQ.symMap_of_stableEsymm, map_pow, map_neg]
  · simp

@[simp, grind =] theorem symMap_bGen {S : Type*} [CommRing S] (f : R →+* S) (t : R) (n : ℤ) :
    SchurQ.symMap f (bGen R t n) = bGen S (f t) n := by
  rw [bGen_def, bGen_def]
  split_ifs with hn
  · simp only [map_sum, SchurQ.symMap_smul, map_mul, SchurQ.symMap_of_stableHsymm,
      SchurQ.symMap_of_stableEsymm, map_pow, map_neg]
  · simp

/-- Component degree property: `qGen R t n` vanishes outside homogeneous degree `n.toNat`. -/
theorem qGen_component_eq_zero (t : R) (n : ℤ) {d : ℕ} (hd : n < 0 ∨ d ≠ n.toNat) :
    qGen R t n d = 0 := by
  by_cases hn : n < 0
  · simp [hn]
  · have hdn : d ≠ n.toNat := hd.resolve_left hn
    rw [qGen_def]
    split_ifs
    · rw [DirectSum.sum_apply, Finset.sum_eq_zero]
      intro k hk
      have hk_le : k ≤ n.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmul : (DirectSum.of _ (n.toNat - k) (stableHsymm R (n.toNat - k)) :
          SymmetricFunction R) * DirectSum.of _ k (stableEsymm R k) =
          DirectSum.of _ (n.toNat - k + k) (stableSymmetricMul R (n.toNat - k) k
            (stableHsymm R (n.toNat - k)) (stableEsymm R k)) := by
        rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule]
      rw [DirectSum.smul_apply, hmul, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
    · simp

/-- Component degree property: `bGen R t n` vanishes outside homogeneous degree `n.toNat`. -/
theorem bGen_component_eq_zero (t : R) (n : ℤ) {d : ℕ} (hd : n < 0 ∨ d ≠ n.toNat) :
    bGen R t n d = 0 := by
  have h := congrArg (fun x : SymmetricFunction R ↦ x d) (omega_qGen (R := R) t n)
  rw [omega_apply_degree, qGen_component_eq_zero t n hd, map_zero] at h
  exact h.symm

theorem qGen_eq_of (t : R) (n : ℕ) : qGen R t n = DirectSum.of _ n (qGen R t n n) := by
  refine DirectSum.ext fun d ↦ ?_
  by_cases hd : d = n
  · subst hd; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hd, qGen_component_eq_zero t n (Or.inr (by simpa))]

theorem bGen_eq_of (t : R) (n : ℕ) : bGen R t n = DirectSum.of _ n (bGen R t n n) := by
  refine DirectSum.ext fun d ↦ ?_
  by_cases hd : d = n
  · subst hd; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hd, bGen_component_eq_zero t n (Or.inr (by simpa))]

variable (R) in
/-- Product `q_v = ∏ i, q_{v_i}` for an integer composition `v : List ℤ`. -/
noncomputable def qComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  (v.map (qGen R t)).prod

theorem qComp_def (t : R) (v : List ℤ) : qComp R t v = (v.map (qGen R t)).prod := (rfl)
@[simp, grind =] theorem qComp_nil (t : R) : qComp R t [] = 1 := by simp [qComp_def]
@[simp, grind =] theorem qComp_cons (t : R) (a : ℤ) (v : List ℤ) :
    qComp R t (a :: v) = qGen R t a * qComp R t v := by simp [qComp_def]

variable (R) in
/-- Product `b_v = ∏ i, b_{v_i}` for an integer composition `v : List ℤ`. -/
noncomputable def bComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  (v.map (bGen R t)).prod

theorem bComp_def (t : R) (v : List ℤ) : bComp R t v = (v.map (bGen R t)).prod := (rfl)
@[simp, grind =] theorem bComp_nil (t : R) : bComp R t [] = 1 := by simp [bComp_def]
@[simp, grind =] theorem bComp_cons (t : R) (a : ℤ) (v : List ℤ) :
    bComp R t (a :: v) = bGen R t a * bComp R t v := by simp [bComp_def]

@[simp, grind =] theorem omega_qComp (t : R) (v : List ℤ) :
    SymmetricFunction.omega R (qComp R t v) = bComp R t v := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih]

@[simp, grind =] theorem omega_bComp (t : R) (v : List ℤ) :
    SymmetricFunction.omega R (bComp R t v) = qComp R t v := by
  rw [← omega_qComp t v, SymmetricFunction.omega_omega]

@[simp, grind =] theorem symMap_qComp {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (v : List ℤ) : SchurQ.symMap f (qComp R t v) = qComp S (f t) v := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih]

@[simp, grind =] theorem symMap_bComp {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (v : List ℤ) : SchurQ.symMap f (bComp R t v) = bComp S (f t) v := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih]

end BasicGenerators

section PartitionHelpers

/-- Canonical decreasing `List ℤ` representation of a partition `μ : n.Partition`. -/
def partitionToIntList {n : ℕ} (μ : n.Partition) : List ℤ :=
  (μ.parts.sort (· ≥ ·)).map Int.ofNat

theorem partitionToIntList_def {n : ℕ} (μ : n.Partition) :
    partitionToIntList μ = (μ.parts.sort (· ≥ ·)).map Int.ofNat := (rfl)

@[simp] theorem length_partitionToIntList {n : ℕ} (μ : n.Partition) :
    (partitionToIntList μ).length = μ.parts.card := by
  simp [partitionToIntList_def]

@[simp] theorem sum_partitionToIntList {n : ℕ} (μ : n.Partition) :
    (partitionToIntList μ).sum = n := by
  have hmap : ∀ l : List ℕ, (l.map Int.ofNat).sum = (l.sum : ℤ) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [partitionToIntList_def, hmap, ← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

private theorem parts_eq_zero_of_partition_zero (μ : (0 : ℕ).Partition) : μ.parts = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have hle : a ≤ μ.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a ha
  have hpos := μ.parts_pos ha
  rw [μ.parts_sum] at hle
  omega

theorem partitionToIntList_zero (μ : (0 : ℕ).Partition) : partitionToIntList μ = [] := by
  rw [partitionToIntList_def, parts_eq_zero_of_partition_zero μ]
  simp

theorem mem_partitionToIntList_pos {n : ℕ} {μ : n.Partition} {x : ℤ}
    (hx : x ∈ partitionToIntList μ) : 0 < x := by
  rw [partitionToIntList_def, List.mem_map] at hx
  rcases hx with ⟨a, ha, rfl⟩
  rw [Multiset.mem_sort] at ha
  exact Int.natCast_pos.mpr (μ.parts_pos ha)

theorem sorted_partitionToIntList {n : ℕ} (μ : n.Partition) :
    (partitionToIntList μ).Pairwise (· ≥ ·) := by
  rw [partitionToIntList_def]
  exact ((μ.parts.pairwise_sort (· ≥ ·)).map _ fun _ _ h ↦ Int.ofNat_le.mpr h)

/-- Largest part `μ₁` of a partition `μ : n.Partition` (`0` for the empty partition). -/
def partitionFirstPart {n : ℕ} (μ : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen 0

theorem partitionFirstPart_def {n : ℕ} (μ : n.Partition) :
    partitionFirstPart μ = (YoungDiagram.ofPartition μ).rowLen 0 := (rfl)

@[simp] theorem partitionFirstPart_zero (μ : (0 : ℕ).Partition) :
    partitionFirstPart μ = 0 := by
  rw [partitionFirstPart_def, YoungDiagram.rowLen_ofPartition, parts_eq_zero_of_partition_zero μ]
  simp

theorem partitionFirstPart_eq_getD {n : ℕ} (μ : n.Partition) :
    partitionFirstPart μ = (μ.parts.sort (· ≥ ·)).getD 0 0 :=
  YoungDiagram.rowLen_ofPartition μ 0

theorem le_partitionFirstPart_of_mem {n : ℕ} {μ : n.Partition} {a : ℕ}
    (ha : a ∈ μ.parts) : a ≤ partitionFirstPart μ := by
  rw [partitionFirstPart_eq_getD]
  have hs : a ∈ μ.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  cases i with
  | zero =>
    exact le_of_eq (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  | succ k =>
    have hp := μ.parts.pairwise_sort (· ≥ ·)
    have h0 : 0 < (μ.parts.sort (· ≥ ·)).length := Nat.zero_lt_of_lt hi
    have hle := List.pairwise_iff_getElem.mp hp 0 (k + 1) h0 hi (Nat.zero_lt_succ k)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0] using hle

/-- Prepending a part `m ≥ μ₁` to a partition `μ : n.Partition`. -/
def partitionCons {n : ℕ} (m : ℕ) (μ : n.Partition) (_hm : partitionFirstPart μ ≤ m) :
    (m + n).Partition where
  parts := if m = 0 then μ.parts else m ::ₘ μ.parts
  parts_pos := by
    intro a ha
    split_ifs at ha with hm0
    · exact μ.parts_pos ha
    · rcases Multiset.mem_cons.mp ha with rfl | ha'
      · exact Nat.pos_of_ne_zero hm0
      · exact μ.parts_pos ha'
  parts_sum := by
    split_ifs with hm0
    · simp [hm0, μ.parts_sum]
    · simp [μ.parts_sum]

@[simp] theorem partitionCons_zero {n : ℕ} (μ : n.Partition) (hm : partitionFirstPart μ ≤ 0) :
    (partitionCons 0 μ hm).parts = μ.parts := by
  simp [partitionCons]

theorem partitionCons_parts_of_pos {n : ℕ} {m : ℕ} (hm0 : 0 < m) (μ : n.Partition)
    (hm : partitionFirstPart μ ≤ m) :
    (partitionCons m μ hm).parts = m ::ₘ μ.parts := by
  simp [partitionCons, hm0.ne']

private theorem sort_partitionCons_of_pos {n : ℕ} {m : ℕ} (hm0 : 0 < m) (μ : n.Partition)
    (hm : partitionFirstPart μ ≤ m) :
    (partitionCons m μ hm).parts.sort (· ≥ ·) = m :: μ.parts.sort (· ≥ ·) := by
  rw [partitionCons_parts_of_pos hm0]
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, μ.parts.pairwise_sort (· ≥ ·)⟩
    rw [Multiset.mem_sort] at hb
    exact (le_partitionFirstPart_of_mem hb).trans hm
  · exact Multiset.coe_eq_coe.mp (by rw [← Multiset.cons_coe, Multiset.sort_eq, Multiset.sort_eq])

theorem rowLen_ofPartition_partitionCons {n : ℕ} (m : ℕ) (μ : n.Partition)
    (hm : partitionFirstPart μ ≤ m) (i : ℕ) :
    (YoungDiagram.ofPartition (partitionCons m μ hm)).rowLen i =
      if i = 0 then m else (YoungDiagram.ofPartition μ).rowLen (i - 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hμ0 : ∀ j, (YoungDiagram.ofPartition μ).rowLen j = 0 := fun j ↦ by
      have h0 : (YoungDiagram.ofPartition μ).rowLen 0 = 0 :=
        Nat.le_zero.mp (by simpa [partitionFirstPart_def] using hm)
      exact Nat.le_zero.mp ((YoungDiagram.ofPartition μ).rowLen_anti 0 j (Nat.zero_le j) |>.trans
        h0.le)
    rw [YoungDiagram.rowLen_ofPartition, partitionCons_zero, ← YoungDiagram.rowLen_ofPartition]
    simp [hμ0]
  · rw [YoungDiagram.rowLen_ofPartition, sort_partitionCons_of_pos (Nat.pos_of_ne_zero hm0) μ hm]
    cases i with
    | zero => simp
    | succ k => simp [YoungDiagram.rowLen_ofPartition]

theorem partitionToIntList_partitionCons {n : ℕ} {m : ℕ} (hm0 : 0 < m) (μ : n.Partition)
    (hm : partitionFirstPart μ ≤ m) :
    partitionToIntList (partitionCons m μ hm) = (m : ℤ) :: partitionToIntList μ := by
  rw [partitionToIntList_def, partitionToIntList_def, sort_partitionCons_of_pos hm0 μ hm]
  simp

/-- Partition product `q_μ = ∏_{r ∈ μ} q_r`. -/
noncomputable def qPart (R : Type*) [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction R :=
  qComp R t (partitionToIntList μ)

theorem qPart_def {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    qPart R t μ = qComp R t (partitionToIntList μ) := (rfl)

/-- Partition product `b_μ = ∏_{r ∈ μ} b_r`. -/
noncomputable def bPart (R : Type*) [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction R :=
  bComp R t (partitionToIntList μ)

theorem bPart_def {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    bPart R t μ = bComp R t (partitionToIntList μ) := (rfl)

@[simp, grind =] theorem omega_qPart {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction.omega R (qPart R t μ) = bPart R t μ := by
  simp [qPart_def, bPart_def]

@[simp, grind =] theorem omega_bPart {R : Type*} [CommRing R] {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction.omega R (bPart R t μ) = qPart R t μ := by
  simp [qPart_def, bPart_def]

@[simp] theorem qPart_eval_zero {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition) :
    qPart R (0 : R) μ =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableHsymmPart R μ) := by
  rw [qPart_def, qComp_def, partitionToIntList_def, List.map_map]
  have hmap : List.map (qGen R (0 : R) ∘ Int.ofNat) (μ.parts.sort (· ≥ ·)) =
      List.map (fun r ↦ (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) r
        (stableHsymm R r) : SymmetricFunction R)) (μ.parts.sort (· ≥ ·)) :=
    List.map_congr_left fun r _ ↦ qGen_eval_zero_nat r
  rw [hmap, SymmetricFunction.of_stableHsymmPart, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq]

@[simp] theorem bPart_eval_zero {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition) :
    bPart R (0 : R) μ =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableEsymmPart R μ) := by
  have h := congrArg (SymmetricFunction.omega R) (qPart_eval_zero (R := R) μ)
  rw [omega_qPart, omega_of_stableHsymmPart] at h
  exact h

end PartitionHelpers

section RaisingDefinitions

variable {R : Type*} [CommRing R]

/-- Finite upper bound on raising-operator multiplicities along `v : List ℤ`. -/
def raiseBound (v : List ℤ) : ℕ :=
  ∑ s : Fin v.length, (v.get s).natAbs

theorem raiseBound_def (v : List ℤ) :
    raiseBound v = ∑ s : Fin v.length, (v.get s).natAbs := (rfl)

@[simp] theorem raiseBound_nil : raiseBound [] = 0 := by simp [raiseBound_def]

theorem raiseBound_append_zero (v : List ℤ) : raiseBound (v ++ [0]) = raiseBound v := by
  rw [raiseBound_def, raiseBound_def]
  let e : Fin (v.length + 1) ≃ Fin (v ++ [0]).length := Fin.castOrderIso (by simp) |>.toEquiv
  rw [← Equiv.sum_comp e _]
  rw [Fin.sum_univ_castSucc]
  have hlast : ((v ++ [0]).get (e (Fin.last v.length))).natAbs = 0 := by
    simp [e, List.get_eq_getElem]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [e, List.get_eq_getElem, List.getElem_append_left s.isLt]

/-- Pair `{p : Fin m × Fin m // p.1 < p.2}` indexing raising operators `R_{ij}` (`i < j`). -/
abbrev RaisePair (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

/-- Raising-operator configuration assigning shift exponent `≤ M` to each pair `i < j`. -/
abbrev RaiseCfg (m M : ℕ) : Type := RaisePair m → Fin (M + 1)

/-- Shifted exponent at coordinate `s : Fin m` under configuration `f : RaiseCfg m M`. -/
def raiseShift {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) (s : Fin m) : ℤ :=
  v s + (∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0) -
    (∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0)

theorem raiseShift_def {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) (s : Fin m) :
    raiseShift v f s = v s + (∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0) -
      (∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0) := (rfl)

private theorem sum_raiseShift_ge {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) (j : Fin m) :
    ∑ s ∈ univ.filter (j ≤ ·), raiseShift v f s =
      (∑ s ∈ univ.filter (j ≤ ·), v s) -
        ∑ p : RaisePair m, if p.1.1 < j ∧ j ≤ p.1.2 then (f p : ℤ) else 0 := by
  have hsplit : ∀ s, raiseShift v f s = v s +
      ((∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0) -
        ∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0) := fun s ↦ by
    rw [raiseShift_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap₁ : ∑ s ∈ univ.filter (j ≤ ·), ∑ p : RaisePair m, (if p.1.1 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, if j ≤ p.1.1 then (f p : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_eq_single p.1.1]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hp
      exact absurd (Finset.mem_univ p.1.1) hp
  have hswap₂ : ∑ s ∈ univ.filter (j ≤ ·), ∑ p : RaisePair m, (if p.1.2 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, if j ≤ p.1.2 then (f p : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_eq_single p.1.2]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hp
      exact absurd (Finset.mem_univ p.1.2) hp
  rw [hswap₁, hswap₂, ← Finset.sum_sub_distrib]
  have hpair : ∀ p : RaisePair m,
      (if j ≤ p.1.1 then (f p : ℤ) else 0) - (if j ≤ p.1.2 then (f p : ℤ) else 0) =
        -(if p.1.1 < j ∧ j ≤ p.1.2 then (f p : ℤ) else 0) := fun p ↦ by
    by_cases h1 : j ≤ p.1.1
    · have h2 : j ≤ p.1.2 := h1.trans p.2.le
      simp [h1, h2, not_lt.mpr h1]
    · have h1lt : p.1.1 < j := lt_of_not_ge h1
      by_cases h2 : j ≤ p.1.2 <;> simp [h1, h2, h1lt]
  simp_rw [hpair, Finset.sum_neg_distrib, ← sub_eq_add_neg]

private theorem sum_raiseShift_eq {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) :
    ∑ s : Fin m, raiseShift v f s = ∑ s : Fin m, v s := by
  have hsplit : ∀ s, raiseShift v f s = v s +
      ((∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0) -
        ∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0) := fun s ↦ by
    rw [raiseShift_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin m, ∑ p : RaisePair m, (if p.1.1 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, (f p : ℤ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have h2 : ∑ s : Fin m, ∑ p : RaisePair m, (if p.1.2 = s then (f p : ℤ) else 0) =
      ∑ p : RaisePair m, (f p : ℤ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2, sub_self, add_zero]

private lemma sum_tail_le_raiseBound (v : List ℤ) (j : Fin v.length) :
    (∑ s ∈ univ.filter (j ≤ ·), v.get s) ≤ (raiseBound v : ℤ) := by
  calc
    ∑ s ∈ univ.filter (j ≤ ·), v.get s ≤ ∑ s ∈ univ.filter (j ≤ ·), ((v.get s).natAbs : ℤ) :=
      Finset.sum_le_sum fun _ _ ↦ Int.le_natAbs
    _ ≤ ∑ s : Fin v.length, ((v.get s).natAbs : ℤ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Int.natCast_nonneg _
    _ = (raiseBound v : ℤ) := by
      rw [raiseBound_def, Nat.cast_sum]

variable (R) in
/-- Hall-Littlewood function `Q_v(X; t) = ∏_{i < j} (1 - R_{ij})/(1 - t R_{ij}) q_v`
for any integer composition `v : List ℤ`. -/
noncomputable def hlQComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  ∑ f : RaiseCfg v.length (raiseBound v),
    (∏ p : RaisePair v.length, raiseWeight t (f p)) •
      ∏ s : Fin v.length, qGen R t (raiseShift (fun s ↦ v.get s) f s)

theorem hlQComp_def (t : R) (v : List ℤ) :
    hlQComp R t v = ∑ f : RaiseCfg v.length (raiseBound v),
      (∏ p : RaisePair v.length, raiseWeight t (f p)) •
        ∏ s : Fin v.length, qGen R t (raiseShift (fun s ↦ v.get s) f s) := (rfl)

variable (R) in
/-- Dual Hall-Littlewood function `B_v(X; t) = ω(Q_v(X; t))` for any integer composition
`v : List ℤ`. -/
noncomputable def hlBComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  ∑ f : RaiseCfg v.length (raiseBound v),
    (∏ p : RaisePair v.length, raiseWeight t (f p)) •
      ∏ s : Fin v.length, bGen R t (raiseShift (fun s ↦ v.get s) f s)

theorem hlBComp_def (t : R) (v : List ℤ) :
    hlBComp R t v = ∑ f : RaiseCfg v.length (raiseBound v),
      (∏ p : RaisePair v.length, raiseWeight t (f p)) •
        ∏ s : Fin v.length, bGen R t (raiseShift (fun s ↦ v.get s) f s) := (rfl)

@[simp, grind =] theorem omega_hlQComp (t : R) (v : List ℤ) :
    SymmetricFunction.omega R (hlQComp R t v) = hlBComp R t v := by
  rw [hlQComp_def, hlBComp_def, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [map_smul, map_prod]
  exact congrArg (_ • ·) (Finset.prod_congr rfl fun s _ ↦ omega_qGen t _)

@[simp, grind =] theorem omega_hlBComp (t : R) (v : List ℤ) :
    SymmetricFunction.omega R (hlBComp R t v) = hlQComp R t v := by
  rw [← omega_hlQComp t v, SymmetricFunction.omega_omega]

@[simp, grind =] theorem symMap_hlQComp {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (v : List ℤ) : SchurQ.symMap f (hlQComp R t v) = hlQComp S (f t) v := by
  rw [hlQComp_def, hlQComp_def, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [SchurQ.symMap_smul, map_prod, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun p _ ↦ map_raiseWeight f t _
  · exact Finset.prod_congr rfl fun s _ ↦ symMap_qGen f t _

@[simp, grind =] theorem symMap_hlBComp {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (v : List ℤ) : SchurQ.symMap f (hlBComp R t v) = hlBComp S (f t) v := by
  rw [hlBComp_def, hlBComp_def, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [SchurQ.symMap_smul, map_prod, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun p _ ↦ map_raiseWeight f t _
  · exact Finset.prod_congr rfl fun s _ ↦ symMap_bGen f t _

@[simp] theorem hlQComp_nil (t : R) : hlQComp R t [] = 1 := by
  rw [hlQComp_def]
  have : IsEmpty (RaisePair ([] : List ℤ).length) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
  have : Unique (RaiseCfg ([] : List ℤ).length (raiseBound [])) := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]
  simp [Finset.prod_empty]

@[simp] theorem hlBComp_nil (t : R) : hlBComp R t [] = 1 := by
  rw [← omega_hlQComp t [], hlQComp_nil, map_one]

@[simp] theorem hlQComp_singleton (t : R) (n : ℤ) : hlQComp R t [n] = qGen R t n := by
  rw [hlQComp_def]
  have : IsEmpty (RaisePair ([n].length)) := ⟨fun p ↦ by
    have h0 := Fin.eq_zero p.1.1; have h1 := Fin.eq_zero p.1.2
    have hlt := p.2; omega⟩
  have : Unique (RaiseCfg ([n].length) (raiseBound [n])) := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]
  simp [raiseShift_def]

@[simp] theorem hlBComp_singleton (t : R) (n : ℤ) : hlBComp R t [n] = bGen R t n := by
  rw [← omega_hlQComp t [n], hlQComp_singleton, omega_qGen]

/-- Enlarging the raising-operator cutoff `M ≥ raiseBound v` leaves `hlQComp R t v` unchanged. -/
theorem hlQComp_eq_sum_of_le (t : R) (v : List ℤ) {M : ℕ} (hM : raiseBound v ≤ M) :
    hlQComp R t v = ∑ f : RaiseCfg v.length M,
      (∏ p : RaisePair v.length, raiseWeight t (f p)) •
        ∏ s : Fin v.length, qGen R t (raiseShift (fun s ↦ v.get s) f s) := by
  let vfun : Fin v.length → ℤ := fun s ↦ v.get s
  have hvanish : ∀ (K : ℕ) (f : RaiseCfg v.length K),
      (∃ p : RaisePair v.length, raiseBound v < (f p : ℕ)) →
        (∏ s : Fin v.length, qGen R t (raiseShift vfun f s)) = 0 := by
    intro K f ⟨p, hp⟩
    have htail := sum_raiseShift_ge vfun f p.1.2
    have hle1 := sum_tail_le_raiseBound v p.1.2
    have hmem : (f p : ℤ) ≤
        ∑ q : RaisePair v.length, if q.1.1 < p.1.2 ∧ p.1.2 ≤ q.1.2 then (f q : ℤ) else 0 := by
      refine (Finset.single_le_sum (fun q _ ↦ by split_ifs <;> positivity)
        (Finset.mem_univ p)).trans_eq' ?_
      simp [p.2]
    have hneg : ∑ s ∈ univ.filter (p.1.2 ≤ ·), raiseShift vfun f s < 0 := by
      have hpz : (raiseBound v : ℤ) < (f p : ℤ) := Int.ofNat_lt.mpr hp
      linarith
    have hex : ∃ s ∈ univ.filter (p.1.2 ≤ ·), raiseShift vfun f s < 0 := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonneg hall]
    rcases hex with ⟨s, _, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (qGen_of_neg t hs)
  let emb : RaiseCfg v.length (raiseBound v) → RaiseCfg v.length M :=
    fun f p ↦ Fin.castLE (Nat.succ_le_succ hM) (f p)
  have hemb_inj : Function.Injective emb := fun f g hfg ↦ funext fun p ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val (congrFun hfg p))
  have hemb_sum :
      (∑ f : RaiseCfg v.length (raiseBound v),
        (∏ p : RaisePair v.length, raiseWeight t (f p)) •
          ∏ s : Fin v.length, qGen R t (raiseShift (fun s ↦ v.get s) f s)) =
      ∑ g ∈ univ.image emb,
        (∏ p : RaisePair v.length, raiseWeight t (g p)) •
          ∏ s : Fin v.length, qGen R t (raiseShift (fun s ↦ v.get s) g s) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hshift : ∀ s, raiseShift vfun (emb f) s = raiseShift vfun f s := fun _ ↦ rfl
    simp only [emb, Fin.val_castLE]
    exact congrArg (_ • ·) (Finset.prod_congr rfl fun s _ ↦ congrArg (qGen R t) (hshift s))
  rw [hlQComp_def, hemb_sum]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
  by_cases hbd : ∀ p, (g p : ℕ) ≤ raiseBound v
  · exfalso
    apply hg
    rw [Finset.mem_image]
    exact ⟨fun p ↦ ⟨g p, Nat.lt_succ_of_le (hbd p)⟩, Finset.mem_univ _, funext fun _ ↦ rfl⟩
  · push Not at hbd
    rw [hvanish M g hbd, smul_zero]

theorem hlQComp_append_zero (t : R) (v : List ℤ) :
    hlQComp R t (v ++ [0]) = hlQComp R t v := by
  have hM : raiseBound (v ++ [0]) = raiseBound v := raiseBound_append_zero v
  rw [hlQComp_def, hlQComp_def]
  let m := v.length
  let eFin : Fin (m + 1) ≃ Fin (v ++ [0]).length := Fin.castOrderIso (by simp [m]) |>.toEquiv
  let castIdx : Fin m → Fin (v ++ [0]).length := fun i ↦ eFin i.castSucc
  let lastIdx : Fin (v ++ [0]).length := eFin (Fin.last m)
  let embP : RaisePair m ↪ RaisePair (v ++ [0]).length :=
    ⟨fun p ↦ ⟨(castIdx p.1.1, castIdx p.1.2), by simpa [castIdx, eFin] using p.2⟩,
      fun p₁ p₂ h ↦ Subtype.ext (Prod.ext
        (Fin.ext (by simpa [castIdx, eFin] using congrArg (fun x ↦ (x.1.1 : ℕ)) h))
        (Fin.ext (by simpa [castIdx, eFin] using congrArg (fun x ↦ (x.1.2 : ℕ)) h)))⟩
  let liftCfg : RaiseCfg m (raiseBound v) → RaiseCfg (v ++ [0]).length (raiseBound (v ++ [0])) :=
    fun f p ↦
      if h : (p.1.2 : ℕ) < m then
        Fin.cast (by rw [hM]) (f ⟨(⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2, h⟩), p.2⟩)
      else 0
  have hlift_emb : ∀ f (p : RaisePair m), (liftCfg f (embP p) : ℕ) = (f p : ℕ) := fun f p ↦ by
    simp [liftCfg, embP, castIdx, eFin]
  have hlift_last : ∀ f (p : RaisePair (v ++ [0]).length),
      ¬ (p.1.2 : ℕ) < m → liftCfg f p = 0 := fun f p hp ↦ by simp [liftCfg, hp]
  have hlift_inj : Function.Injective liftCfg := fun f₁ f₂ h ↦ funext fun p ↦ by
    have hq := congrArg Fin.val (congrFun h (embP p))
    rw [hlift_emb, hlift_emb] at hq
    exact Fin.ext hq
  have hget_last : (v ++ [0]).get lastIdx = 0 := by
    simp [lastIdx, eFin, List.get_eq_getElem, m]
  have hvanish : ∀ g : RaiseCfg (v ++ [0]).length (raiseBound (v ++ [0])),
      (∃ p : RaisePair (v ++ [0]).length, (p.1.2 : ℕ) = m ∧ (g p : ℕ) ≠ 0) →
        ∏ s : Fin (v ++ [0]).length, qGen R t (raiseShift (fun s ↦ (v ++ [0]).get s) g s) = 0 := by
    intro g ⟨p, hp_last, hp_ne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ lastIdx) (qGen_of_neg t ?_)
    have h1 : ∀ q : RaisePair (v ++ [0]).length, q.1.1 ≠ lastIdx := fun q hq ↦ by
      have := q.2; have hlen : (v ++ [0]).length = m + 1 := by simp [m]
      have hq1 : (q.1.1 : ℕ) = m := by simpa [lastIdx, eFin] using congrArg Fin.val hq
      omega
    rw [raiseShift_def, hget_last, zero_add,
      Finset.sum_eq_zero (fun q _ ↦ by simp [h1 q]), zero_sub, Int.neg_neg_iff_pos]
    refine lt_of_lt_of_le (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hp_ne)) ?_
    have hp2 : p.1.2 = lastIdx := Fin.ext (by simp [lastIdx, eFin, hp_last])
    exact (Finset.single_le_sum (fun q _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ p)).trans_eq' (by simp [hp2])
  have hlift_sum :
      (∑ f : RaiseCfg m (raiseBound v),
        (∏ p : RaisePair m, raiseWeight t (f p)) •
          ∏ s : Fin m, qGen R t (raiseShift (fun s ↦ v.get s) f s)) =
      ∑ g ∈ univ.image liftCfg,
        (∏ p : RaisePair (v ++ [0]).length, raiseWeight t (g p)) •
          ∏ s : Fin (v ++ [0]).length, qGen R t (raiseShift (fun s ↦ (v ++ [0]).get s) g s) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hprod_wt : (∏ p : RaisePair (v ++ [0]).length, raiseWeight t (liftCfg f p)) =
        ∏ p : RaisePair m, raiseWeight t (f p) := by
      have hemb_prod : (∏ p : RaisePair m, raiseWeight t (f p)) =
          ∏ q ∈ univ.image embP, raiseWeight t (liftCfg f q) := by
        rw [Finset.prod_image (fun _ _ _ _ h ↦ embP.injective h)]
        exact Finset.prod_congr rfl fun p _ ↦ by simp [hlift_emb]
      rw [hemb_prod]
      refine (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
      have hnlt : ¬ (p.1.2 : ℕ) < m := fun hlt ↦ hp <| Finset.mem_image.mpr
        ⟨⟨(⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2, hlt⟩), p.2⟩, Finset.mem_univ _, by
          ext <;> simp [embP, castIdx, eFin]⟩
      simp [hlift_last f p hnlt]
    have hprod_q : (∏ s : Fin (v ++ [0]).length,
        qGen R t (raiseShift (fun s ↦ (v ++ [0]).get s) (liftCfg f) s)) =
        ∏ s : Fin m, qGen R t (raiseShift (fun s ↦ v.get s) f s) := by
      rw [← Fintype.prod_equiv eFin _ _ (fun _ ↦ rfl)]
      simp only [Fin.prod_univ_castSucc]
      have hlast_val : raiseShift (fun s ↦ (v ++ [0]).get s) (liftCfg f) lastIdx = 0 := by
        rw [raiseShift_def, hget_last, zero_add]
        have h1 : ∀ p : RaisePair (v ++ [0]).length, p.1.1 ≠ lastIdx := fun p h ↦ by
          have := p.2; have hlen : (v ++ [0]).length = m + 1 := by simp [m]
          have hv : (p.1.1 : ℕ) = m := by simpa [lastIdx, eFin] using congrArg Fin.val h
          omega
        have h2 : ∀ p : RaisePair (v ++ [0]).length, p.1.2 = lastIdx → ¬ (p.1.2 : ℕ) < m :=
          fun p h ↦ by
            have hv : (p.1.2 : ℕ) = m := by simpa [lastIdx, eFin] using congrArg Fin.val h
            omega
        rw [Finset.sum_eq_zero (fun p _ ↦ by simp [h1 p]),
          Finset.sum_eq_zero (fun p _ ↦ by
            split_ifs with h <;> [simp [hlift_last f p (h2 p h)]; rfl])]
        simp
      rw [show eFin (Fin.last m) = lastIdx from rfl, hlast_val, qGen_zero, mul_one]
      refine Finset.prod_congr rfl fun s _ ↦ congrArg (qGen R t) ?_
      have hget : (v ++ [0]).get (castIdx s) = v.get s := by
        simp [castIdx, eFin, List.get_eq_getElem, List.getElem_append_left s.isLt]
      rw [raiseShift_def, raiseShift_def, hget]
      have hsum_pair : ∀ (proj : ∀ {k}, RaisePair k → Fin k),
          (∀ (p : RaisePair m), proj (embP p) = castIdx (proj p)) →
          (∀ (p : RaisePair (v ++ [0]).length), ¬ (p.1.2 : ℕ) < m → liftCfg f p = 0) →
          (∑ p : RaisePair (v ++ [0]).length,
            if proj p = castIdx s then (liftCfg f p : ℤ) else 0) =
          ∑ p : RaisePair m, if proj p = s then (f p : ℤ) else 0 := by
        intro proj hproj hzero
        have hemb_sum2 : (∑ p : RaisePair m, if proj p = s then (f p : ℤ) else 0) =
            ∑ q ∈ univ.image embP, if proj q = castIdx s then (liftCfg f q : ℤ) else 0 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ embP.injective h)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hproj p, hlift_emb]
          have hinj : castIdx (proj p) = castIdx s ↔ proj p = s := by
            simp [castIdx, eFin, Fin.ext_iff]
          simp [hinj]
        rw [hemb_sum2]
        refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
        have hnlt : ¬ (p.1.2 : ℕ) < m := fun hlt ↦ hp <| Finset.mem_image.mpr
          ⟨⟨(⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2, hlt⟩), p.2⟩, Finset.mem_univ _, by
            ext <;> simp [embP, castIdx, eFin]⟩
        simp [hzero p hnlt]
      have hsum1 := hsum_pair (fun p ↦ p.1.1) (fun _ ↦ rfl) (hlift_last f)
      have hsum2 := hsum_pair (fun p ↦ p.1.2) (fun _ ↦ rfl) (hlift_last f)
      rw [hsum1, hsum2]
    rw [hprod_wt, hprod_q]
  rw [hlift_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_).symm
  by_cases hlast : ∀ p : RaisePair (v ++ [0]).length, (p.1.2 : ℕ) = m → (g p : ℕ) = 0
  · exfalso; apply hg; rw [Finset.mem_image]
    refine ⟨fun p ↦ Fin.cast (by rw [hM]) (g (embP p)), Finset.mem_univ _, funext fun p ↦ ?_⟩
    by_cases hp : (p.1.2 : ℕ) < m
    · apply Fin.ext; simp only [liftCfg, hp, ↓reduceDIte, Fin.val_cast]
      congr 2
    · have heqm : (p.1.2 : ℕ) = m := by
        have := p.1.2.isLt; have hlen : (v ++ [0]).length = m + 1 := by simp [m]
        omega
      apply Fin.ext; simp [liftCfg, hp, hlast p heqm]
  · push Not at hlast
    rw [hvanish g hlast, smul_zero]

theorem hlBComp_append_zero (t : R) (v : List ℤ) :
    hlBComp R t (v ++ [0]) = hlBComp R t v := by
  have h := congrArg (SymmetricFunction.omega R) (hlQComp_append_zero (R := R) t v)
  simpa using h

private theorem sum_fin_get : ∀ (v : List ℤ), (∑ s : Fin v.length, v.get s) = v.sum
  | [] => by simp
  | _ :: _ => by simp [Fin.sum_univ_succ]

/-- `hlQComp R t v = 0` whenever the total weight `v.sum < 0`. -/
theorem hlQComp_eq_zero_of_sum_neg (t : R) {v : List ℤ} (hv : v.sum < 0) :
    hlQComp R t v = 0 := by
  rw [hlQComp_def, Finset.sum_eq_zero]
  intro f _
  have hsum : ∑ s : Fin v.length, raiseShift (fun s ↦ v.get s) f s < 0 := by
    rw [sum_raiseShift_eq, sum_fin_get]
    exact hv
  have hex : ∃ s, raiseShift (fun s ↦ v.get s) f s < 0 := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonneg fun s _ ↦ h s) (not_le_of_gt hsum)
  rcases hex with ⟨s, hs⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (qGen_of_neg t hs), smul_zero]

theorem hlBComp_eq_zero_of_sum_neg (t : R) {v : List ℤ} (hv : v.sum < 0) :
    hlBComp R t v = 0 := by
  rw [← omega_hlQComp t v, hlQComp_eq_zero_of_sum_neg t hv, map_zero]

/-- `hlQComp R t v` is homogeneous of degree `v.sum.toNat` (and vanishes for `v.sum < 0`). -/
theorem hlQComp_component_eq_zero (t : R) (v : List ℤ) {d : ℕ}
    (hd : v.sum < 0 ∨ d ≠ v.sum.toNat) : hlQComp R t v d = 0 := by
  by_cases hv : v.sum < 0
  · simp [hlQComp_eq_zero_of_sum_neg t hv]
  · have hv0 : 0 ≤ v.sum := le_of_not_gt hv
    have hdn : d ≠ v.sum.toNat := hd.resolve_left hv
    rw [hlQComp_def, DirectSum.sum_apply, Finset.sum_eq_zero]
    intro f _
    rw [DirectSum.smul_apply]
    by_cases hneg : ∃ s, raiseShift (fun s ↦ v.get s) f s < 0
    · rcases hneg with ⟨s, hs⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (qGen_of_neg t hs)]
      simp
    · push Not at hneg
      have hmem : ∀ {m : ℕ} (g : Fin m → SymmetricFunction R) (deg : Fin m → ℕ),
          (∀ s, ∃ y : stableSymmetricSubmodule R (deg s),
            g s = DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) (deg s) y) →
          ∃ y : stableSymmetricSubmodule R (∑ s, deg s),
            (∏ s, g s) = DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) (∑ s, deg s) y := by
        intro m; induction m with
        | zero =>
          intro _ deg _
          have hz : (∑ s : Fin 0, deg s) = 0 := by simp
          rw [hz]
          exact ⟨stableSymmetricOne R, by simp [of_stableSymmetricOne]⟩
        | succ k ih =>
          intro g deg hg
          rcases hg 0 with ⟨y0, hy0⟩
          rcases ih (fun s ↦ g s.succ) (fun s ↦ deg s.succ) (fun s ↦ hg s.succ) with ⟨yk, hyk⟩
          have heq : (∑ s : Fin (k + 1), deg s) = deg 0 + ∑ s : Fin k, deg s.succ :=
            Fin.sum_univ_succ deg
          rw [heq, Fin.prod_univ_succ, hy0, hyk, DirectSum.of_mul_of,
            gMul_mul_stableSymmetricSubmodule]
          exact ⟨stableSymmetricMul R _ _ y0 yk, rfl⟩
      choose deg hdeg using fun s : Fin v.length ↦ Int.eq_ofNat_of_zero_le (hneg s)
      have hprod : ∀ s : Fin v.length, ∃ y : stableSymmetricSubmodule R (deg s),
          qGen R t (raiseShift (fun s ↦ v.get s) f s) =
            DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) (deg s) y := fun s ↦ by
        rw [hdeg s]
        exact ⟨qGen R t (deg s) (deg s), qGen_eq_of t (deg s)⟩
      have hdeg_sum : (∑ s : Fin v.length, deg s) = v.sum.toNat := by
        apply Nat.cast_inj (R := ℤ).mp
        rw [Nat.cast_sum]
        simp_rw [← hdeg]
        rw [sum_raiseShift_eq, sum_fin_get, Int.toNat_of_nonneg hv0]
      obtain ⟨y, hy⟩ := hmem _ deg hprod
      have hne : (∑ s : Fin v.length, deg s) ≠ d := by omega
      rw [hy, DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

theorem hlBComp_component_eq_zero (t : R) (v : List ℤ) {d : ℕ}
    (hd : v.sum < 0 ∨ d ≠ v.sum.toNat) : hlBComp R t v d = 0 := by
  have h := congrArg (fun x : SymmetricFunction R ↦ x d) (omega_hlQComp (R := R) t v)
  rw [omega_apply_degree, hlQComp_component_eq_zero t v hd, map_zero] at h
  exact h.symm

end RaisingDefinitions

section PartitionHL

variable {R : Type*} [CommRing R]

variable (R) in
/-- Partition-indexed Hall-Littlewood function `Q_μ(X; t)` on `μ : n.Partition`. -/
noncomputable def hlQ {n : ℕ} (t : R) (μ : n.Partition) : SymmetricFunction R :=
  hlQComp R t (partitionToIntList μ)

theorem hlQ_def {n : ℕ} (t : R) (μ : n.Partition) :
    hlQ R t μ = hlQComp R t (partitionToIntList μ) := (rfl)

variable (R) in
/-- Partition-indexed dual function `B_μ(X; t) = ω(Q_μ(X; t))` on `μ : n.Partition`. -/
noncomputable def hlB {n : ℕ} (t : R) (μ : n.Partition) : SymmetricFunction R :=
  hlBComp R t (partitionToIntList μ)

theorem hlB_def {n : ℕ} (t : R) (μ : n.Partition) :
    hlB R t μ = hlBComp R t (partitionToIntList μ) := (rfl)

@[simp, grind =] theorem hlQ_zero (t : R) (μ : (0 : ℕ).Partition) : hlQ R t μ = 1 := by
  rw [hlQ_def, partitionToIntList_zero, hlQComp_nil]

@[simp, grind =] theorem hlB_zero (t : R) (μ : (0 : ℕ).Partition) : hlB R t μ = 1 := by
  rw [hlB_def, partitionToIntList_zero, hlBComp_nil]

@[simp, grind =] theorem omega_hlQ {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction.omega R (hlQ R t μ) = hlB R t μ := by
  simp [hlQ_def, hlB_def]

@[simp, grind =] theorem omega_hlB {n : ℕ} (t : R) (μ : n.Partition) :
    SymmetricFunction.omega R (hlB R t μ) = hlQ R t μ := by
  simp [hlQ_def, hlB_def]

@[simp, grind =] theorem symMap_hlQ {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    {n : ℕ} (μ : n.Partition) : SchurQ.symMap f (hlQ R t μ) = hlQ S (f t) μ := by
  simp [hlQ_def]

@[simp, grind =] theorem symMap_hlB {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    {n : ℕ} (μ : n.Partition) : SchurQ.symMap f (hlB R t μ) = hlB S (f t) μ := by
  simp [hlB_def]

theorem hlQ_indiscrete (t : R) {n : ℕ} (hn : n ≠ 0) :
    hlQ R t (Nat.Partition.indiscrete n) = qGen R t n := by
  have hparts : (Nat.Partition.indiscrete n).parts = {n} := Nat.Partition.indiscrete_parts hn
  have hlist : partitionToIntList (Nat.Partition.indiscrete n) = [↑n] := by
    simp [partitionToIntList_def, hparts]
  rw [hlQ_def, hlist, hlQComp_singleton]

theorem hlB_indiscrete (t : R) {n : ℕ} (hn : n ≠ 0) :
    hlB R t (Nat.Partition.indiscrete n) = bGen R t n := by
  have h := congrArg (SymmetricFunction.omega R) (hlQ_indiscrete (R := R) t hn)
  simpa using h

theorem hlQ_component_eq_zero {n : ℕ} (t : R) (μ : n.Partition) {d : ℕ} (hd : d ≠ n) :
    hlQ R t μ d = 0 := by
  rw [hlQ_def]
  exact hlQComp_component_eq_zero t _ (Or.inr (by simpa [sum_partitionToIntList]))

theorem hlB_component_eq_zero {n : ℕ} (t : R) (μ : n.Partition) {d : ℕ} (hd : d ≠ n) :
    hlB R t μ d = 0 := by
  rw [hlB_def]
  exact hlBComp_component_eq_zero t _ (Or.inr (by simpa [sum_partitionToIntList]))

theorem hlQ_eq_of {n : ℕ} (t : R) (μ : n.Partition) :
    hlQ R t μ = DirectSum.of _ n (hlQ R t μ n) := by
  refine DirectSum.ext fun d ↦ ?_
  by_cases hd : d = n
  · subst hd; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hd, hlQ_component_eq_zero t μ hd]

theorem hlB_eq_of {n : ℕ} (t : R) (μ : n.Partition) :
    hlB R t μ = DirectSum.of _ n (hlB R t μ n) := by
  refine DirectSum.ext fun d ↦ ?_
  by_cases hd : d = n
  · subst hd; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hd, hlB_component_eq_zero t μ hd]

/-- Macdonald multiplicity normalization `c_μ(t) = ∏_{i ≥ 1} ∏_{j = 1}^{k_i} (1 - t^j)`. -/
def hlC {n : ℕ} (t : R) (μ : n.Partition) : R :=
  TauCeti.hlB (YoungDiagram.ofPartition μ) t

theorem hlC_def {n : ℕ} (t : R) (μ : n.Partition) :
    hlC t μ = TauCeti.hlB (YoungDiagram.ofPartition μ) t := (rfl)

@[simp, grind =] theorem hlC_zero (t : R) (μ : (0 : ℕ).Partition) : hlC t μ = 1 := by
  have hμ : YoungDiagram.ofPartition μ = ⊥ := by
    ext ⟨i, j⟩
    simp [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition]
  simp [hlC_def, hμ, hlB_bot]

@[simp, grind =] theorem map_hlC {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    {n : ℕ} (μ : n.Partition) : f (hlC t μ) = hlC (f t) μ :=
  TauCeti.map_hlB f (YoungDiagram.ofPartition μ) t

@[simp, grind =] theorem hlC_eval_zero {n : ℕ} (μ : n.Partition) : hlC (0 : R) μ = 1 :=
  TauCeti.hlB_eval_zero (YoungDiagram.ofPartition μ)

theorem hlC_indiscrete (t : R) {n : ℕ} (hn : 0 < n) :
    hlC t (Nat.Partition.indiscrete n) = 1 - t := by
  rw [hlC_def, hlB_eq_prod_Icc]
  have hparts : (Nat.Partition.indiscrete n).parts = {n} := Nat.Partition.indiscrete_parts hn.ne'
  have hrow0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
    simp [YoungDiagram.rowLen_ofPartition, hparts]
  have hcol : ∀ j, (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen j =
      if j < n then 1 else 0 := fun j ↦ by
    rw [YoungDiagram.colLen_ofPartition, hparts]
    by_cases hj : j < n
    · simp [Multiset.filter_singleton, hj]
    · simp [Multiset.filter_singleton, hj]
  rw [hrow0]
  have hprod : ∏ i ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1
      ((YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen (i - 1) -
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen i), (1 - t ^ k) =
      ∏ i ∈ Finset.Icc 1 n, if i = n then (1 - t) else 1 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [hcol (i - 1), hcol i]
    have hlt1 : i - 1 < n := by omega
    by_cases hin : i = n
    · subst hin; simp [hlt1]
    · have hlt2 : i < n := lt_of_le_of_ne hi.2 hin
      simp [hlt1, hlt2, hin]
  rw [hprod, Finset.prod_eq_single n]
  · simp
  · intro i _ hin; simp [hin]
  · intro hni; simp [Finset.mem_Icc] at hni; omega

/-- Prepending a strictly larger part `m > μ₁` multiplies `c_μ(t)` by `(1 - t)`. -/
theorem hlC_partitionCons_gt (t : R) {n m : ℕ} (μ : n.Partition)
    (hm : partitionFirstPart μ < m) :
    hlC t (partitionCons m μ hm.le) = (1 - t) * hlC t μ := by
  rw [hlC_def, hlC_def, hlB_eq_prod_Icc, hlB_eq_prod_Icc]
  set D := YoungDiagram.ofPartition μ
  set D' := YoungDiagram.ofPartition (partitionCons m μ hm.le)
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hrow0 : D'.rowLen 0 = m := by
    simpa [D'] using rowLen_ofPartition_partitionCons m μ hm.le 0
  have hcol : ∀ j, D'.colLen j = (if j < m then 1 else 0) + D.colLen j := fun j ↦ by
    change (YoungDiagram.ofPartition (partitionCons m μ hm.le)).colLen j =
      (if j < m then 1 else 0) + (YoungDiagram.ofPartition μ).colLen j
    rw [YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
      partitionCons_parts_of_pos hm0 μ hm.le, Multiset.filter_cons]
    split_ifs with hj <;> simp [add_comm]
  have hD0 : ∀ j, D.rowLen 0 ≤ j → D.colLen j = 0 := fun j hj ↦ by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hmem := D.mem_iff_lt_colLen.mpr hpos
    have := D.mem_iff_lt_rowLen.mp hmem
    omega
  rw [hrow0]
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.prod_insert (by simp; omega)]
  have hm_term : ∏ k ∈ Finset.Icc 1 (D'.colLen (m - 1) - D'.colLen m), (1 - t ^ k) = 1 - t := by
    have hD1 : D.colLen (m - 1) = 0 := hD0 (m - 1) (by rw [← partitionFirstPart_def]; omega)
    have hD2 : D.colLen m = 0 := hD0 m (by rw [← partitionFirstPart_def]; omega)
    rw [hcol (m - 1), hcol m, hD1, hD2]
    have hlt : m - 1 < m := Nat.sub_lt hm0 Nat.one_pos
    simp [hlt]
  rw [hm_term]
  congr 1
  have hsub : Finset.Icc 1 (D.rowLen 0) ⊆ Finset.Icc 1 (m - 1) := by
    intro i hi; rw [Finset.mem_Icc] at hi ⊢
    rw [partitionFirstPart_def] at hm; change D.rowLen 0 < m at hm; omega
  have h1 : (∏ i ∈ Finset.Icc 1 (D.rowLen 0),
      ∏ k ∈ Finset.Icc 1 (D'.colLen (i - 1) - D'.colLen i), (1 - t ^ k)) =
      ∏ i ∈ Finset.Icc 1 (m - 1),
        ∏ k ∈ Finset.Icc 1 (D'.colLen (i - 1) - D'.colLen i), (1 - t ^ k) := by
    refine Finset.prod_subset hsub ?_
    intro i hi hni
    rw [Finset.mem_Icc] at hi hni
    have hi_ge : D.rowLen 0 < i := by omega
    rw [hcol (i - 1), hcol i, hD0 (i - 1) (by omega), hD0 i (by omega)]
    have hi1 : i - 1 < m := by omega
    have hi2 : i < m := by omega
    simp [hi1, hi2]
  rw [← h1]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [partitionFirstPart_def] at hm; change D.rowLen 0 < m at hm
  have hi1 : i - 1 < m := by omega
  have hi2 : i < m := by omega
  simp [hcol (i - 1), hcol i, hi1, hi2]
  congr 2; omega

end PartitionHL

end Papers.arxiv_2511_01114
