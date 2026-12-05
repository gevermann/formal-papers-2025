module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.InformationTheory.Coding.RankMetric
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Trace.Basic

/-!
# General Rank-Metric Codes, Duality, and Code Equivalence

This module formalizes the general setup for rank-metric codes over finite fields from the Section 5
preamble of *Adjoint and duality for rank-metric codes in a skew polynomial framework*
(`arXiv:2511.05084v1`) by José Gómez-Torrecillas, F. J. Lobillo, Gabriel Navarro, and
Paolo Santonastaso:

1. **Rank distance, Singleton bound, and MRD codes**:
   - `rankDist` and `minRankDist`, with minimum-distance API (`minRankDist_le_rank_sub`,
     `exists_sub_rank_eq_minRankDist`, `one_le_minRankDist_of_two_le_ncard`, `minRankDist_le_min`).
   - Delsarte's Singleton-like bound (`card_le_singletonBound`) and `IsMRDCode`.
2. **Adjoint codes, trace-bilinear duals, and code equivalence**:
   - `adjointCode`, `adjointAddSubgroup`, `rankMetricBilin`, `frobMatrixBilin`, `dualCode`,
     `frobDualCode`, `adjoint_frobDualCode_eq_dualCode`, `dualAddSubgroup`, double-dual involution
     (`dualCode_dualCode`), and cardinality product (`ncard_mul_ncard_dualCode`).
   - Matrix equivalence `IsCodeEquiv` (`isCodeEquiv_refl`, `isCodeEquiv_symm`, `isCodeEquiv_trans`),
     preserving cardinality, minimum rank distance, and the MRD property.

## Main declarations

* `Papers.«arxiv-2511.05084».rankDist`, `Papers.«arxiv-2511.05084».minRankDist`,
  `Papers.«arxiv-2511.05084».card_le_singletonBound`, `Papers.«arxiv-2511.05084».IsMRDCode`.
* `Papers.«arxiv-2511.05084».adjointCode`, `Papers.«arxiv-2511.05084».adjointAddSubgroup`,
  `Papers.«arxiv-2511.05084».rankMetricBilin`, `Papers.«arxiv-2511.05084».frobMatrixBilin`,
  `Papers.«arxiv-2511.05084».dualCode`, `Papers.«arxiv-2511.05084».frobDualCode`,
  `Papers.«arxiv-2511.05084».adjoint_frobDualCode_eq_dualCode`,
  `Papers.«arxiv-2511.05084».dualAddSubgroup`,
  `Papers.«arxiv-2511.05084».ncard_mul_ncard_dualCode`,
  `Papers.«arxiv-2511.05084».dualCode_dualCode`,
  `Papers.«arxiv-2511.05084».IsCodeEquiv`.

## Source correspondence

* `newmain.tex` (`arXiv:2511.05084v1`):
  Section 5 preamble (`eq:singleton`, `eq:bilinearrank`, `eq:equivalencecode`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_05084

/-! ### Rank distance, Singleton bound, and MRD codes -/

section RankMetricBasics

variable {K : Type*} [Field K] {m n : ℕ}

/-- The rank distance between two $m \times n$ matrices over a field $K$. -/
@[expose] noncomputable def rankDist (A B : Matrix (Fin m) (Fin n) K) : ℕ := (A - B).rank

@[simp, grind =]
lemma rankDist_self (A : Matrix (Fin m) (Fin n) K) : rankDist A A = 0 := by simp [rankDist]

lemma rankDist_comm (A B : Matrix (Fin m) (Fin n) K) : rankDist A B = rankDist B A := by
  rw [rankDist, rankDist, ← neg_sub, ← neg_one_smul K (B - A)]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

private lemma rank_pos_of_ne_zero {r s : ℕ} {M : Matrix (Fin r) (Fin s) K} (hM : M ≠ 0) :
    0 < M.rank := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by by_contra! h; exact hM (Matrix.ext h)
  by_contra h0
  have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos h0
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
  have hi := congrFun (DFunLike.congr_fun hr0 (Pi.single j 1)) i
  simp [Matrix.mulVec_single, hij] at hi

@[simp]
lemma rankDist_eq_zero (A B : Matrix (Fin m) (Fin n) K) : rankDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rankDist_self A⟩
  by_contra hne
  exact (rank_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' h

lemma rank_le_min_dims (M : Matrix (Fin m) (Fin n) K) : M.rank ≤ min m n := by
  refine le_min ?_ M.rank_le_width
  rw [← Matrix.rank_transpose]
  exact Mᵀ.rank_le_width

/-- The minimum rank distance of a subset $C \subseteq M_{m \times n}(K)$, defined as the infimum
of $\mathrm{rank}(A - B)$ over all distinct pairs $A, B \in C$. -/
@[expose] noncomputable def minRankDist (C : Set (Matrix (Fin m) (Fin n) K)) : ℕ :=
  sInf { d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d }

lemma minRankDist_def (C : Set (Matrix (Fin m) (Fin n) K)) :
    minRankDist C = sInf { d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d } :=
  rfl

lemma minRankDist_le_rank_sub {C : Set (Matrix (Fin m) (Fin n) K)}
    {A B : Matrix (Fin m) (Fin n) K} (hA : A ∈ C) (hB : B ∈ C) (hne : A ≠ B) :
    minRankDist C ≤ (A - B).rank :=
  Nat.sInf_le ⟨A, hA, B, hB, hne, rfl⟩

lemma exists_sub_rank_eq_minRankDist {C : Set (Matrix (Fin m) (Fin n) K)}
    (hfin : C.Finite) (hC : 2 ≤ C.ncard) :
    ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = minRankDist C := by
  obtain ⟨A, hA, B, hB, hne⟩ := (Set.one_lt_ncard hfin).mp (lt_of_lt_of_le Nat.one_lt_two hC)
  have hne_set : { d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d }.Nonempty :=
    ⟨(A - B).rank, A, hA, B, hB, hne, rfl⟩
  exact Nat.sInf_mem hne_set

lemma one_le_minRankDist_of_two_le_ncard {C : Set (Matrix (Fin m) (Fin n) K)}
    (hfin : C.Finite) (hC : 2 ≤ C.ncard) : 1 ≤ minRankDist C := by
  obtain ⟨A, _, B, _, hne, hr⟩ := exists_sub_rank_eq_minRankDist hfin hC
  exact hr ▸ rank_pos_of_ne_zero (sub_ne_zero.mpr hne)

lemma minRankDist_le_min {C : Set (Matrix (Fin m) (Fin n) K)}
    (hfin : C.Finite) (hC : 2 ≤ C.ncard) : minRankDist C ≤ min m n := by
  obtain ⟨A, _, B, _, _, hr⟩ := exists_sub_rank_eq_minRankDist hfin hC
  exact hr ▸ rank_le_min_dims (A - B)

lemma minRankDist_le_rank_of_ne_zero {C : AddSubgroup (Matrix (Fin m) (Fin n) K)}
    {A : Matrix (Fin m) (Fin n) K} (hA : A ∈ C) (hne : A ≠ 0) :
    minRankDist (C : Set (Matrix (Fin m) (Fin n) K)) ≤ A.rank := by
  simpa using minRankDist_le_rank_sub hA C.zero_mem hne

lemma exists_mem_rank_eq_minRankDist {C : AddSubgroup (Matrix (Fin m) (Fin n) K)}
    (hfin : (C : Set (Matrix (Fin m) (Fin n) K)).Finite)
    (hC : 2 ≤ (C : Set (Matrix (Fin m) (Fin n) K)).ncard) :
    ∃ A ∈ C, A ≠ 0 ∧ A.rank = minRankDist (C : Set (Matrix (Fin m) (Fin n) K)) := by
  obtain ⟨A, hA, B, hB, hne, hr⟩ := exists_sub_rank_eq_minRankDist hfin hC
  exact ⟨A - B, C.sub_mem hA hB, sub_ne_zero.mpr hne, hr⟩

@[simp]
lemma minRankDist_transpose (C : Set (Matrix (Fin m) (Fin n) K)) :
    minRankDist (Matrix.transpose '' C) = minRankDist C := by
  rw [minRankDist, minRankDist]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hne, rfl⟩
    exact ⟨A, hA, B, hB, fun h ↦ hne (congrArg Matrix.transpose h),
      by rw [← Matrix.transpose_sub, Matrix.rank_transpose]⟩
  · rintro ⟨A, hA, B, hB, hne, rfl⟩
    exact ⟨Aᵀ, ⟨A, hA, rfl⟩, Bᵀ, ⟨B, hB, rfl⟩, fun h ↦ hne (Matrix.transpose_injective h),
      by rw [← Matrix.transpose_sub, Matrix.rank_transpose]⟩

private lemma card_le_singletonBound_of_le [Fintype K]
    (C : Set (Matrix (Fin m) (Fin n) K)) (hC : 2 ≤ C.ncard) :
    C.ncard ≤ (Fintype.card K) ^ (n * (m - minRankDist C + 1)) := by
  classical
  set d := minRankDist C
  have hd1 : 1 ≤ d := one_le_minRankDist_of_two_le_ncard (Set.toFinite C) hC
  have hdm : d ≤ m := (minRankDist_le_min (Set.toFinite C) hC).trans (min_le_left m n)
  set k := m - d + 1
  have hkm : k ≤ m := by omega
  let proj : Matrix (Fin m) (Fin n) K → Matrix (Fin k) (Fin n) K :=
    fun A ↦ A.submatrix (Fin.castLE hkm) id
  have hinj : Set.InjOn proj C := by
    intro A hA B hB hAB
    by_contra hne
    have hdrank : d ≤ (A - B).rank := minRankDist_le_rank_sub hA hB hne
    let D := A - B
    have htop : ∀ i : Fin k, D.row (Fin.castLE hkm i) = 0 := fun i ↦ by
      ext j
      have hij := congrFun (congrFun hAB i) j
      simp only [proj, Matrix.submatrix_apply, id_eq] at hij
      simp [D, hij]
    let f : Fin (d - 1) → (Fin n → K) := fun t ↦ D.row ⟨k + t.1, by omega⟩
    have hspan : Submodule.span K (Set.range D.row) ≤ Submodule.span K (Set.range f) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.1 < k
      · rw [show i = Fin.castLE hkm ⟨i.1, hi⟩ from Fin.ext rfl, htop]; exact Submodule.zero_mem _
      · rw [show i = ⟨k + (i.1 - k), by omega⟩ from Fin.ext (by dsimp; omega)]
        exact Submodule.subset_span ⟨⟨i.1 - k, by omega⟩, rfl⟩
    have hle : (A - B).rank ≤ d - 1 := by
      change D.rank ≤ d - 1
      rw [Matrix.rank_eq_finrank_span_row]
      refine (Submodule.finrank_mono hspan).trans ?_
      rw [← Fintype.range_linearCombination]
      exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun K)
    omega
  have hcard_img : C.ncard ≤ (proj '' C).ncard :=
    ((Set.ncard_image_iff (Set.toFinite C)).mpr hinj).symm.le
  have hcard_univ : (proj '' C).ncard ≤ Nat.card (Matrix (Fin k) (Fin n) K) :=
    (Nat.card_coe_set_eq _).symm.trans_le
      (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective)
  have hcard_mat : Nat.card (Matrix (Fin k) (Fin n) K) = (Fintype.card K) ^ (n * k) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin k → Fin n → K) = (Fintype.card K) ^ (n * k)
    simp [pow_mul]
  exact hcard_img.trans (hcard_univ.trans_eq hcard_mat)

/-- **Delsarte's Singleton-like bound** for rank-metric codes in $M_{m \times n}(K)$:
any code $C$ with at least two codewords satisfies
$|C| \le |K|^{\max(m,n) (\min(m,n) - d(C) + 1)}$. -/
theorem card_le_singletonBound [Fintype K] (_hm : 0 < m) (_hn : 0 < n)
    (C : Set (Matrix (Fin m) (Fin n) K)) (hC : 2 ≤ C.ncard) :
    C.ncard ≤ (Fintype.card K) ^ (max m n * (min m n - minRankDist C + 1)) := by
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn, min_eq_left hmn]
    exact card_le_singletonBound_of_le C hC
  · have hnm : n ≤ m := le_of_not_ge hmn
    rw [max_eq_left hnm, min_eq_right hnm]
    have hCT_card : (Matrix.transpose '' C).ncard = C.ncard :=
      Set.ncard_image_of_injective C Matrix.transpose_injective
    have hbound := card_le_singletonBound_of_le (Matrix.transpose '' C) (hCT_card.symm ▸ hC)
    simpa [hCT_card, minRankDist_transpose] using hbound

/-- A rank-metric code $C \subseteq M_n(K)$ is a **Maximum Rank Distance (MRD) code** if it has at
least two codewords and achieves equality in the Singleton bound. -/
@[expose] def IsMRDCode [Fintype K] (C : Set (Matrix (Fin n) (Fin n) K)) : Prop :=
  2 ≤ C.ncard ∧ C.ncard = (Fintype.card K) ^ (n * (n - minRankDist C + 1))

@[simp, grind =]
lemma isMRDCode_iff [Fintype K] (C : Set (Matrix (Fin n) (Fin n) K)) :
    IsMRDCode C ↔ 2 ≤ C.ncard ∧ C.ncard = (Fintype.card K) ^ (n * (n - minRankDist C + 1)) :=
  Iff.rfl

lemma pos_of_isMRDCode [Fintype K] {C : Set (Matrix (Fin n) (Fin n) K)} (hC : IsMRDCode C) :
    0 < n := by
  rcases hC with ⟨h2, _⟩
  by_contra! hn0
  obtain rfl : n = 0 := Nat.le_zero.mp hn0
  have h1 : C.ncard ≤ 1 := by
    rw [← Nat.card_coe_set_eq C]
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans_eq ?_
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin 0 → Fin 0 → K) = 1
    simp
  omega

lemma two_le_ncard_of_ne_bot [Finite K] (C : AddSubgroup (Matrix (Fin m) (Fin n) K))
    (hC : C ≠ ⊥) : 2 ≤ (C : Set (Matrix (Fin m) (Fin n) K)).ncard := by
  have := Fintype.ofFinite K
  obtain ⟨A, hA, hne⟩ : ∃ A ∈ C, A ≠ 0 := by
    by_contra! h
    exact hC (AddSubgroup.ext fun A ↦ ⟨h A, fun h0 ↦ h0 ▸ C.zero_mem⟩)
  have hsub : ({0, A} : Set (Matrix (Fin m) (Fin n) K)) ⊆ (C : Set _) := by
    rintro X (rfl | rfl); exacts [C.zero_mem, hA]
  exact (Set.ncard_pair hne.symm) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

lemma isMRDCode_iff_of_addSubgroup [Fintype K] (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (hC : C ≠ ⊥) :
    IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)) ↔
      (C : Set (Matrix (Fin n) (Fin n) K)).ncard =
        (Fintype.card K) ^ (n * (n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 1)) :=
  and_iff_right (two_le_ncard_of_ne_bot C hC)

end RankMetricBasics

/-! ### Adjoint code, trace-bilinear duals, and code equivalence -/

section AdjointDualEquiv

variable {K : Type*} [Field K] {n : ℕ}

/-- The **adjoint code** $C^\top$ of $C \subseteq M_n(K)$, obtained by transposing all codewords. -/
@[expose] def adjointCode (C : Set (Matrix (Fin n) (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K) :=
  Matrix.transpose '' C

omit [Field K] in
@[simp]
lemma mem_adjointCode_iff (C : Set (Matrix (Fin n) (Fin n) K)) (Y : Matrix (Fin n) (Fin n) K) :
    Y ∈ adjointCode C ↔ Yᵀ ∈ C :=
  ⟨fun ⟨_, hX, h⟩ ↦ h ▸ by simpa using hX, fun h ↦ ⟨Yᵀ, h, Matrix.transpose_transpose Y⟩⟩

omit [Field K] in
@[simp]
lemma adjointCode_adjointCode (C : Set (Matrix (Fin n) (Fin n) K)) :
    adjointCode (adjointCode C) = C := by ext X; simp

omit [Field K] in
lemma ncard_adjointCode (C : Set (Matrix (Fin n) (Fin n) K)) :
    (adjointCode C).ncard = C.ncard :=
  Set.ncard_image_of_injective C Matrix.transpose_injective

lemma minRankDist_adjointCode (C : Set (Matrix (Fin n) (Fin n) K)) :
    minRankDist (adjointCode C) = minRankDist C := minRankDist_transpose C

lemma isMRDCode_adjointCode [Fintype K] (C : Set (Matrix (Fin n) (Fin n) K)) :
    IsMRDCode (adjointCode C) ↔ IsMRDCode C := by
  simp [IsMRDCode, ncard_adjointCode, minRankDist_adjointCode]

/-- The adjoint of an additive rank-metric code $C \le M_n(K)$ as an additive subgroup. -/
@[expose] def adjointAddSubgroup (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    AddSubgroup (Matrix (Fin n) (Fin n) K) where
  carrier := adjointCode (C : Set (Matrix (Fin n) (Fin n) K))
  zero_mem' := ⟨0, C.zero_mem, Matrix.transpose_zero⟩
  add_mem' := fun ⟨A, hA, ha⟩ ⟨B, hB, hb⟩ ↦
    ⟨A + B, C.add_mem hA hB, ha ▸ hb ▸ Matrix.transpose_add A B⟩
  neg_mem' := fun ⟨A, hA, ha⟩ ↦ ⟨-A, C.neg_mem hA, ha ▸ Matrix.transpose_neg A⟩

@[simp]
lemma coe_adjointAddSubgroup (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    (adjointAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) =
      adjointCode (C : Set (Matrix (Fin n) (Fin n) K)) := rfl

/-- The rank-metric bilinear form $\langle A, B \rangle_{\mathrm{rk}} =
\mathrm{Tr}_{K/\mathbb{F}_p}(\mathrm{Tr}(A B^\top))$ on $M_n(K)$. -/
@[expose] noncomputable def rankMetricBilin
    (A B : Matrix (Fin n) (Fin n) K) : ZMod (ringChar K) :=
  @Algebra.trace (ZMod (ringChar K)) K _ _ (_root_.ZMod.algebra K (ringChar K))
    (Matrix.trace (A * Bᵀ))

/-- The Frobenius matrix bilinear form $\langle A, B \rangle =
\mathrm{Tr}_{K/\mathbb{F}_p}(\mathrm{Tr}(A B))$ on $M_n(K)$. -/
@[expose] noncomputable def frobMatrixBilin
    (A B : Matrix (Fin n) (Fin n) K) : ZMod (ringChar K) :=
  @Algebra.trace (ZMod (ringChar K)) K _ _ (_root_.ZMod.algebra K (ringChar K))
    (Matrix.trace (A * B))

lemma rankMetricBilin_eq_trace [Algebra (ZMod (ringChar K)) K]
    (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A B = Algebra.trace (ZMod (ringChar K)) K (Matrix.trace (A * Bᵀ)) := by
  rw [rankMetricBilin, Subsingleton.elim (_root_.ZMod.algebra K (ringChar K)) ‹_›]

lemma frobMatrixBilin_eq_trace [Algebra (ZMod (ringChar K)) K]
    (A B : Matrix (Fin n) (Fin n) K) :
    frobMatrixBilin A B = Algebra.trace (ZMod (ringChar K)) K (Matrix.trace (A * B)) := by
  rw [frobMatrixBilin, Subsingleton.elim (_root_.ZMod.algebra K (ringChar K)) ‹_›]

lemma rankMetricBilin_eq_frobMatrixBilin_transpose (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A B = frobMatrixBilin A Bᵀ := rfl

lemma rankMetricBilin_symm (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A B = rankMetricBilin B A := by
  unfold rankMetricBilin; congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma rankMetricBilin_add_left (A₁ A₂ B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin (A₁ + A₂) B = rankMetricBilin A₁ B + rankMetricBilin A₂ B := by
  have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
  simp only [rankMetricBilin_eq_trace, Matrix.add_mul, Matrix.trace_add, map_add]

lemma rankMetricBilin_add_right (A B₁ B₂ : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A (B₁ + B₂) = rankMetricBilin A B₁ + rankMetricBilin A B₂ := by
  rw [rankMetricBilin_symm, rankMetricBilin_add_left,
    rankMetricBilin_symm A B₁, rankMetricBilin_symm A B₂]

lemma rankMetricBilin_neg_right (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A (-B) = -rankMetricBilin A B := by
  have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
  simp only [rankMetricBilin_eq_trace, Matrix.transpose_neg, Matrix.mul_neg,
    Matrix.trace_neg, map_neg]

private lemma rankMetricBilin_smul_left [Algebra (ZMod (ringChar K)) K]
    (c : ZMod (ringChar K)) (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin (c • A) B = c * rankMetricBilin A B := by
  have htr : Matrix.trace ((c • A) * Bᵀ) = c • Matrix.trace (A * Bᵀ) := by
    simp [Matrix.trace, Finset.smul_sum]
  rw [rankMetricBilin_eq_trace, htr, map_smul, smul_eq_mul, rankMetricBilin_eq_trace]

private lemma rankMetricBilin_smul_right [Algebra (ZMod (ringChar K)) K]
    (c : ZMod (ringChar K)) (A B : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin A (c • B) = c * rankMetricBilin A B := by
  rw [rankMetricBilin_symm, rankMetricBilin_smul_left, rankMetricBilin_symm]

lemma rankMetricBilin_mul_left_transpose (A X Y : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin X (Aᵀ * Y) = rankMetricBilin (A * X) Y := by
  unfold rankMetricBilin; congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (X * Yᵀ) A, ← Matrix.mul_assoc]

lemma rankMetricBilin_mul_right_transpose (B X Y : Matrix (Fin n) (Fin n) K) :
    rankMetricBilin X (Y * Bᵀ) = rankMetricBilin (X * B) Y := by
  unfold rankMetricBilin; congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The **dual code** $C^\perp$ of $C \subseteq M_n(K)$ with respect to `rankMetricBilin`. -/
@[expose] def dualCode (C : Set (Matrix (Fin n) (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K) :=
  { Y | ∀ X ∈ C, rankMetricBilin X Y = 0 }

/-- The Frobenius-trace dual code $C^{\perp'}$ of $C \subseteq M_n(K)$ with respect to
`frobMatrixBilin`. -/
@[expose] def frobDualCode (C : Set (Matrix (Fin n) (Fin n) K)) :
    Set (Matrix (Fin n) (Fin n) K) :=
  { Y | ∀ X ∈ C, frobMatrixBilin X Y = 0 }

@[simp]
lemma mem_dualCode_iff (C : Set (Matrix (Fin n) (Fin n) K)) (Y : Matrix (Fin n) (Fin n) K) :
    Y ∈ dualCode C ↔ ∀ X ∈ C, rankMetricBilin X Y = 0 := Iff.rfl

@[simp]
lemma mem_frobDualCode_iff (C : Set (Matrix (Fin n) (Fin n) K)) (Y : Matrix (Fin n) (Fin n) K) :
    Y ∈ frobDualCode C ↔ ∀ X ∈ C, frobMatrixBilin X Y = 0 := Iff.rfl

theorem adjoint_frobDualCode_eq_dualCode (C : Set (Matrix (Fin n) (Fin n) K)) :
    adjointCode (frobDualCode C) = dualCode C := by
  ext Y; simp [rankMetricBilin_eq_frobMatrixBilin_transpose]

/-- The dual code $C^\perp$ of an additive code $C \le M_n(K)$ as an additive subgroup. -/
@[expose] def dualAddSubgroup (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    AddSubgroup (Matrix (Fin n) (Fin n) K) where
  carrier := dualCode (C : Set (Matrix (Fin n) (Fin n) K))
  zero_mem' := fun X _ ↦ by
    have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
    simp [rankMetricBilin_eq_trace]
  add_mem' := fun h₁ h₂ X hX ↦ by rw [rankMetricBilin_add_right, h₁ X hX, h₂ X hX, add_zero]
  neg_mem' := fun hY X hX ↦ by rw [rankMetricBilin_neg_right, hY X hX, neg_zero]

@[simp]
lemma coe_dualAddSubgroup (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) =
      dualCode (C : Set (Matrix (Fin n) (Fin n) K)) := rfl

lemma mem_dualAddSubgroup_iff (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (Y : Matrix (Fin n) (Fin n) K) :
    Y ∈ dualAddSubgroup C ↔ ∀ X ∈ C, rankMetricBilin X Y = 0 := Iff.rfl

private lemma trace_single_mul_transpose {i j : Fin n} (c : K) (Y : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (Matrix.single i j c * Yᵀ) = c * Y i j := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma rankMetricBilin_nondegenerate [Finite K] {Y : Matrix (Fin n) (Fin n) K} (hY : Y ≠ 0) :
    ∃ X : Matrix (Fin n) (Fin n) K, rankMetricBilin X Y ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by by_contra! h; exact hY (Matrix.ext h)
  have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K hij
  refine ⟨Matrix.single i j b, ?_⟩
  rw [rankMetricBilin_eq_trace, trace_single_mul_transpose, mul_comm]
  exact hb

private noncomputable def rankMetricBilinLin [Algebra (ZMod (ringChar K)) K] :
    Matrix (Fin n) (Fin n) K →ₗ[ZMod (ringChar K)]
      (Matrix (Fin n) (Fin n) K →ₗ[ZMod (ringChar K)] ZMod (ringChar K)) where
  toFun Y :=
    { toFun := fun X ↦ rankMetricBilin X Y
      map_add' := fun X₁ X₂ ↦ rankMetricBilin_add_left X₁ X₂ Y
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, smul_eq_mul]; exact rankMetricBilin_smul_left c X Y }
  map_add' Y₁ Y₂ := by ext X; exact rankMetricBilin_add_right X Y₁ Y₂
  map_smul' c Y := by
    ext X
    rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact rankMetricBilin_smul_right c X Y

private noncomputable def rankMetricBilinEquiv [Finite K] [Algebra (ZMod (ringChar K)) K] :
    Matrix (Fin n) (Fin n) K ≃ₗ[ZMod (ringChar K)]
      (Matrix (Fin n) (Fin n) K →ₗ[ZMod (ringChar K)] ZMod (ringChar K)) := by
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hinj : Function.Injective (rankMetricBilinLin (K := K) (n := n)) := by
    rw [injective_iff_map_eq_zero]
    intro Y hY
    by_contra hne
    obtain ⟨X, hXY⟩ := rankMetricBilin_nondegenerate hne
    exact hXY (DFunLike.congr_fun hY X)
  exact rankMetricBilinLin.linearEquivOfInjective hinj
    (Module.finrank_linearMap_self (Matrix (Fin n) (Fin n) K)
      (R := ZMod (ringChar K)) (S := ZMod (ringChar K))).symm

private def addSubgroupToZModSubmodule [Algebra (ZMod (ringChar K)) K]
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    Submodule (ZMod (ringChar K)) (Matrix (Fin n) (Fin n) K) where
  __ := C
  smul_mem' c X hX := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    simpa [Int.cast_smul_eq_zsmul] using C.zsmul_mem hX k

theorem ncard_mul_ncard_dualCode [Fintype K] (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    (C : Set (Matrix (Fin n) (Fin n) K)).ncard *
        (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard =
      (Fintype.card K) ^ (n * n) := by
  classical
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
  let S := addSubgroupToZModSubmodule C
  let res : (Matrix (Fin n) (Fin n) K →ₗ[ZMod (ringChar K)] ZMod (ringChar K)) →ₗ[ZMod (ringChar K)]
      (S →ₗ[ZMod (ringChar K)] ZMod (ringChar K)) :=
    { toFun := fun f ↦ f.comp S.subtype, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ := res.comp (rankMetricBilinEquiv (K := K) (n := n)).toLinearMap
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨f, hf⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    refine ⟨rankMetricBilinEquiv.symm (g.comp f), ?_⟩
    ext ⟨x, hx⟩
    have hfx : f x = ⟨x, hx⟩ := DFunLike.congr_fun hf ⟨x, hx⟩
    simp [φ, res, LinearEquiv.apply_symm_apply, LinearMap.comp_apply, hfx]
  have hker : LinearMap.ker φ = addSubgroupToZModSubmodule (dualAddSubgroup C) := by
    ext Y
    rw [LinearMap.mem_ker, LinearMap.ext_iff]
    exact ⟨fun h X hX ↦ h ⟨X, hX⟩, fun h ⟨X, hX⟩ ↦ h X hX⟩
  have hrk := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap_self, hker] at hrk
  have hpow : (Fintype.card (ZMod (ringChar K))) ^
      (Module.finrank (ZMod (ringChar K)) S +
        Module.finrank (ZMod (ringChar K)) (addSubgroupToZModSubmodule (dualAddSubgroup C))) =
      (Fintype.card (ZMod (ringChar K))) ^
        Module.finrank (ZMod (ringChar K)) (Matrix (Fin n) (Fin n) K) := congrArg _ hrk
  rw [pow_add, ← Module.card_eq_pow_finrank (K := ZMod (ringChar K)),
    ← Module.card_eq_pow_finrank (K := ZMod (ringChar K)),
    ← Module.card_eq_pow_finrank (K := ZMod (ringChar K))] at hpow
  have hC : (C : Set (Matrix (Fin n) (Fin n) K)).ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  have hD : (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard =
      Fintype.card (addSubgroupToZModSubmodule (dualAddSubgroup C)) := by
    rw [← coe_dualAddSubgroup, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  have hM : Fintype.card (Matrix (Fin n) (Fin n) K) = (Fintype.card K) ^ (n * n) := by
    change Fintype.card (Fin n → Fin n → K) = (Fintype.card K) ^ (n * n); simp [pow_mul]
  rw [hC, hD, hpow, hM]

theorem dualAddSubgroup_dualAddSubgroup [Finite K] (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    dualAddSubgroup (dualAddSubgroup C) = C := by
  classical
  have := Fintype.ofFinite K
  have hsub : (C : Set (Matrix (Fin n) (Fin n) K)) ⊆
      (dualAddSubgroup (dualAddSubgroup C) : Set (Matrix (Fin n) (Fin n) K)) :=
    fun _ hX _ hY ↦ (rankMetricBilin_symm _ _).trans (hY _ hX)
  have h1 := ncard_mul_ncard_dualCode C
  have h2 := ncard_mul_ncard_dualCode (dualAddSubgroup C)
  rw [coe_dualAddSubgroup] at h2
  have hpos : 0 < (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, (dualAddSubgroup C).zero_mem⟩
  have hcard_eq : (dualAddSubgroup (dualAddSubgroup C) : Set (Matrix (Fin n) (Fin n) K)).ncard =
      (C : Set (Matrix (Fin n) (Fin n) K)).ncard := by
    have hmul : (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard *
          (dualAddSubgroup (dualAddSubgroup C) : Set (Matrix (Fin n) (Fin n) K)).ncard =
        (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard *
          (C : Set (Matrix (Fin n) (Fin n) K)).ncard := by
      rw [coe_dualAddSubgroup, coe_dualAddSubgroup, h2,
        mul_comm (dualCode (C : Set (Matrix (Fin n) (Fin n) K))).ncard, h1]
    exact Nat.mul_left_cancel hpos hmul
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hcard_eq.le (Set.toFinite _)).symm

theorem dualCode_dualCode [Finite K] (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    dualCode (dualCode (C : Set (Matrix (Fin n) (Fin n) K))) =
      (C : Set (Matrix (Fin n) (Fin n) K)) := by
  rw [← coe_dualAddSubgroup, ← coe_dualAddSubgroup, dualAddSubgroup_dualAddSubgroup]

private lemma exists_submodule_le_finrank_eq_aux {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) {k : ℕ}
    (hk₁ : Module.finrank K U ≤ k) (hk₂ : k ≤ Module.finrank K V) :
    ∃ S : Submodule K V, U ≤ S ∧ Module.finrank K S = k := by
  obtain ⟨t, hk_eq⟩ := Nat.exists_eq_add_of_le hk₁
  subst hk_eq
  clear hk₁
  revert hk₂
  induction t with
  | zero => intro _; exact ⟨U, le_rfl, add_zero _⟩
  | succ t ih =>
    intro hk₂
    obtain ⟨S₀, hUS₀, hdim₀⟩ := ih (by omega)
    have hne_top : S₀ ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdim₀; omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S₀ := by by_contra! h; exact hne_top (Submodule.eq_top_iff'.mpr h)
    refine ⟨S₀ ⊔ Submodule.span K {v}, hUS₀.trans le_sup_left, ?_⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ S₀.zero_mem)
    have hdisj : Disjoint S₀ (Submodule.span K {v}) :=
      (Submodule.disjoint_span_singleton' hv0).mpr hv
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Submodule.span K {v})
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0, hdim₀] at hsum
    omega

private lemma mem_dualAddSubgroup_rank_ge_of_isMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    {Y : Matrix (Fin n) (Fin n) K} (hY : Y ∈ dualAddSubgroup C) (hY0 : Y ≠ 0) :
    n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 2 ≤ Y.rank := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hd1 : 1 ≤ d := one_le_minRankDist_of_two_le_ncard (Set.toFinite _) hC.1
  have hdn : d ≤ n := (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  by_contra! hrk_lt
  set k := n - d + 1
  have hRk_le : Module.finrank K (Submodule.span K (Set.range Y.row)) ≤ k := by
    rw [← Matrix.rank_eq_finrank_span_row]; omega
  have hk_le_n : k ≤ Module.finrank K (Fin n → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
  obtain ⟨S, hRS, hS_dim⟩ :=
    exists_submodule_le_finrank_eq_aux (Submodule.span K (Set.range Y.row)) hRk_le hk_le_n
  let res : C → (S →ₗ[K] (Fin n → K)) := fun X ↦ X.1.mulVecLin.comp S.subtype
  have hinj : Function.Injective res := by
    rintro ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ h12
    ext i j
    by_contra hij
    have hne : X₁ - X₂ ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (congrFun (congrFun h0 i) j))
    have hker : S ≤ LinearMap.ker (X₁ - X₂).mulVecLin := by
      intro v hv
      have hv12 := DFunLike.congr_fun h12 ⟨v, hv⟩
      simp only [res, LinearMap.comp_apply, Submodule.coe_subtype, Matrix.coe_mulVecLin] at hv12
      rw [LinearMap.mem_ker, Matrix.coe_mulVecLin, Matrix.sub_mulVec, hv12, sub_self]
    have hrk := (X₁ - X₂).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    have hle_ker := Submodule.finrank_mono hker
    have hd_le := minRankDist_le_rank_of_ne_zero (C.sub_mem hX₁ hX₂) hne
    change (X₁ - X₂).rank + Module.finrank K (LinearMap.ker (X₁ - X₂).mulVecLin) = n at hrk
    omega
  have hcardC : Fintype.card C = (Fintype.card K) ^ (n * k) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq (C : Set (Matrix (Fin n) (Fin n) K))).trans hC.2
  have : Finite (S →ₗ[K] (Fin n → K)) := Finite.of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite (S →ₗ[K] (Fin n → K))
  have hcardHom : Fintype.card (S →ₗ[K] (Fin n → K)) = (Fintype.card K) ^ (n * k) := by
    rw [Module.card_eq_pow_finrank (K := K), Module.finrank_linearMap,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hS_dim, mul_comm]
  have hsurj : Function.Surjective res :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardC.trans hcardHom.symm⟩).2
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, Y i₀ j₀ ≠ 0 := by by_contra! h; exact hY0 (Matrix.ext h)
  have : Algebra (ZMod (ringChar K)) K := _root_.ZMod.algebra K (ringChar K)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K hij₀
  let φ : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v ↦ Pi.single i₀ (b * v j₀)
      map_add' := fun u v ↦ by simp [mul_add, Pi.single_add]
      map_smul' := fun c v ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [mul_left_comm]
        · simp [hi] }
  obtain ⟨⟨X, hX⟩, hX_eq⟩ := hsurj (φ.comp S.subtype)
  have htr : Matrix.trace (X * Yᵀ) = Y i₀ j₀ * b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, X i j * Y i j = if i = i₀ then b * Y i₀ j₀ else 0 := by
      intro i
      have hiS : Y.row i ∈ S := hRS (Submodule.subset_span ⟨i, rfl⟩)
      have h1 := congrFun (DFunLike.congr_fun hX_eq ⟨Y.row i, hiS⟩) i
      simp only [res, LinearMap.comp_apply, Submodule.coe_subtype, Matrix.coe_mulVecLin,
        Matrix.mulVec, dotProduct, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.row_apply] at h1
      by_cases hi : i = i₀
      · subst hi; simpa using h1
      · simpa [hi] using h1
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  have hbil := hY X hX
  rw [rankMetricBilin_eq_trace, htr] at hbil
  exact hb hbil

/-- **Delsarte's MRD dual theorem** (additive case): if $C \le M_n(K)$ is an additive MRD code of
minimum rank distance $d(C) \ge 2$, then its dual code $C^\perp \le M_n(K)$ is an MRD code of
minimum rank distance $d(C^\perp) = n - d(C) + 2$. -/
theorem minRankDist_dualAddSubgroup_of_isMRD [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : 2 ≤ minRankDist (C : Set (Matrix (Fin n) (Fin n) K))) :
    minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) =
      n - minRankDist (C : Set (Matrix (Fin n) (Fin n) K)) + 2 := by
  classical
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hn : 0 < n := pos_of_isMRDCode hC
  have hdn : d ≤ n := (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  have hprod := ncard_mul_ncard_dualCode C
  rw [hC.2, ← coe_dualAddSubgroup] at hprod
  have hpow_split : (Fintype.card K) ^ (n * n) =
      (Fintype.card K) ^ (n * (n - d + 1)) * (Fintype.card K) ^ (n * (d - 1)) := by
    rw [← pow_add, ← mul_add, show n - d + 1 + (d - 1) = n by omega]
  rw [hpow_split] at hprod
  have hpos_pow : 0 < (Fintype.card K) ^ (n * (n - d + 1)) :=
    Nat.pow_pos Fintype.card_pos
  have hdual_card : (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)).ncard =
      (Fintype.card K) ^ (n * (d - 1)) :=
    Nat.mul_left_cancel hpos_pow hprod
  have hdual_two : 2 ≤ (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)).ncard := by
    rw [hdual_card]
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have h1le : 1 ≤ n * (d - 1) := Nat.mul_pos hn (by omega)
    exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card K) h1le)
  have hge : n - d + 2 ≤ minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) := by
    obtain ⟨Y, hY, hY0, hrk⟩ := exists_mem_rank_eq_minRankDist (Set.toFinite _) hdual_two
    rw [← hrk]
    exact mem_dualAddSubgroup_rank_ge_of_isMRD hC hY hY0
  have hle : minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) ≤ n - d + 2 := by
    have hbound := card_le_singletonBound hn hn
      (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) hdual_two
    rw [hdual_card, max_self, min_self] at hbound
    have hexp : n * (d - 1) ≤
        n * (n - minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) + 1) :=
      (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := K))).mp hbound
    have hexp' : d - 1 ≤ n - minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) + 1 :=
      Nat.le_of_mul_le_mul_left hexp hn
    have hle_n : minRankDist (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) ≤ n :=
      (minRankDist_le_min (Set.toFinite _) hdual_two).trans (min_le_right n n)
    omega
  exact le_antisymm hle hge

/-- **Delsarte's MRD dual theorem** (additive case): the dual code $C^\perp \le M_n(K)$ of an
additive MRD code $C \le M_n(K)$ with minimum rank distance $d(C) \ge 2$ is again an MRD code. -/
theorem isMRDCode_dualAddSubgroup [Fintype K]
    {C : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hC : IsMRDCode (C : Set (Matrix (Fin n) (Fin n) K)))
    (hd : 2 ≤ minRankDist (C : Set (Matrix (Fin n) (Fin n) K))) :
    IsMRDCode (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)) := by
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) K))
  have hdn : d ≤ n := (minRankDist_le_min (Set.toFinite _) hC.1).trans (min_le_right n n)
  have hd_dual := minRankDist_dualAddSubgroup_of_isMRD hC hd
  have hprod := ncard_mul_ncard_dualCode C
  rw [hC.2, ← coe_dualAddSubgroup] at hprod
  have hpow_split : (Fintype.card K) ^ (n * n) =
      (Fintype.card K) ^ (n * (n - d + 1)) * (Fintype.card K) ^ (n * (d - 1)) := by
    rw [← pow_add, ← mul_add, show n - d + 1 + (d - 1) = n by omega]
  rw [hpow_split] at hprod
  have hdual_card : (dualAddSubgroup C : Set (Matrix (Fin n) (Fin n) K)).ncard =
      (Fintype.card K) ^ (n * (d - 1)) :=
    Nat.mul_left_cancel (Nat.pow_pos Fintype.card_pos) hprod
  refine ⟨?_, ?_⟩
  · rw [hdual_card]
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have h1le : 1 ≤ n * (d - 1) := Nat.mul_pos (pos_of_isMRDCode hC) (by omega)
    exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card K) h1le)
  · rw [hdual_card, hd_dual, show n - (n - d + 2) + 1 = d - 1 by omega]

/-- Two rank-metric codes $C_1, C_2 \subseteq M_n(K)$ are **equivalent** if there exist invertible
matrices $U, V \in \mathrm{GL}_n(K)$ and a field automorphism $\rho \in \mathrm{Aut}(K)$ such that
$C_2 = \{ U A^\rho V \mid A \in C_1 \}$. -/
@[expose] def IsCodeEquiv (C₁ C₂ : Set (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∃ (U V : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K),
    C₂ = (fun A ↦ U.1 * A.map ρ * V.1) '' C₁

lemma isCodeEquiv_refl (C : Set (Matrix (Fin n) (Fin n) K)) : IsCodeEquiv C C := by
  refine ⟨1, 1, RingEquiv.refl K, ?_⟩; ext A; simp

lemma isCodeEquiv_symm {C₁ C₂ : Set (Matrix (Fin n) (Fin n) K)} (h : IsCodeEquiv C₁ C₂) :
    IsCodeEquiv C₂ C₁ := by
  rcases h with ⟨U, V, ρ, rfl⟩
  let e : Matrix (Fin n) (Fin n) K ≃+* Matrix (Fin n) (Fin n) K := RingEquiv.mapMatrix ρ
  refine ⟨Units.map e.symm.toRingHom.toMonoidHom U⁻¹,
    Units.map e.symm.toRingHom.toMonoidHom V⁻¹, ρ.symm, ?_⟩
  ext A
  simp only [Set.mem_image, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  have hid : ∀ X : Matrix (Fin n) (Fin n) K,
      e.symm U⁻¹.1 * (U.1 * X.map ρ * V.1).map ρ.symm * e.symm V⁻¹.1 = X := fun X ↦ by
    change e.symm U⁻¹.1 * e.symm (U.1 * e X * V.1) * e.symm V⁻¹.1 = X
    rw [← map_mul, ← map_mul]; simp [Matrix.mul_assoc]
  exact ⟨fun hA ↦ ⟨U.1 * A.map ρ * V.1, ⟨A, hA, rfl⟩, hid A⟩,
    fun ⟨_, ⟨B, hB, rfl⟩, hBA⟩ ↦ (hid B ▸ hBA) ▸ hB⟩

lemma isCodeEquiv_trans {C₁ C₂ C₃ : Set (Matrix (Fin n) (Fin n) K)}
    (h₁₂ : IsCodeEquiv C₁ C₂) (h₂₃ : IsCodeEquiv C₂ C₃) : IsCodeEquiv C₁ C₃ := by
  rcases h₁₂ with ⟨U₁, V₁, ρ₁, rfl⟩
  rcases h₂₃ with ⟨U₂, V₂, ρ₂, rfl⟩
  let e₂ : Matrix (Fin n) (Fin n) K ≃+* Matrix (Fin n) (Fin n) K := RingEquiv.mapMatrix ρ₂
  refine ⟨U₂ * Units.map e₂.toRingHom.toMonoidHom U₁,
    Units.map e₂.toRingHom.toMonoidHom V₁ * V₂, ρ₁.trans ρ₂, ?_⟩
  ext A
  simp only [Set.mem_image, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  have hmap : ∀ B : Matrix (Fin n) (Fin n) K, (B.map ρ₁).map ρ₂ = B.map (ρ₁.trans ρ₂) :=
    fun B ↦ by ext i j; simp
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨B, hB, by simp [e₂, Matrix.map_mul, hmap, Matrix.mul_assoc]⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨U₁.1 * B.map ρ₁ * V₁.1, ⟨B, hB, rfl⟩,
      by simp [e₂, Matrix.map_mul, hmap, Matrix.mul_assoc]⟩

lemma codeEquiv_map_injective (U V : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K) :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) K ↦ U.1 * A.map ρ * V.1) := by
  intro A B hAB
  have h1 : A.map ρ = B.map ρ := by
    have hL := congrArg (U⁻¹.1 * ·) hAB
    have hR := congrArg (· * V⁻¹.1) hL
    simpa [Matrix.mul_assoc] using hR
  ext i j
  exact ρ.injective (congrFun (congrFun h1 i) j)

private lemma rank_codeEquiv_sub (U V : (Matrix (Fin n) (Fin n) K)ˣ) (ρ : K ≃+* K)
    (A B : Matrix (Fin n) (Fin n) K) :
    ((U.1 * A.map ρ * V.1) - (U.1 * B.map ρ * V.1)).rank = (A - B).rank := by
  have hsub : (U.1 * A.map ρ * V.1) - (U.1 * B.map ρ * V.1) =
      U.1 * (A - B).map ρ * V.1 := by
    have hmap : (A - B).map ρ = A.map ρ - B.map ρ := by ext i j; simp
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hV : IsUnit V.1.det := (Matrix.isUnit_iff_isUnit_det V.1).mp V.isUnit
  have hU : IsUnit U.1.det := (Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det V.1 _ hV,
    Matrix.rank_mul_eq_right_of_isUnit_det U.1 _ hU]
  simpa using RankMetric.rank_map_ringHom ρ.toRingHom (A - B)

lemma ncard_eq_of_isCodeEquiv {C₁ C₂ : Set (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv C₁ C₂) : C₁.ncard = C₂.ncard := by
  rcases h with ⟨U, V, ρ, rfl⟩
  exact (Set.ncard_image_of_injective C₁ (codeEquiv_map_injective U V ρ)).symm

lemma minRankDist_eq_of_isCodeEquiv {C₁ C₂ : Set (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv C₁ C₂) : minRankDist C₁ = minRankDist C₂ := by
  rcases h with ⟨U, V, ρ, rfl⟩
  rw [minRankDist, minRankDist]; congr 1; ext d; constructor
  · rintro ⟨A, hA, B, hB, hne, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩,
      fun h ↦ hne (codeEquiv_map_injective U V ρ h), rank_codeEquiv_sub U V ρ A B⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hne, rfl⟩
    exact ⟨A, hA, B, hB, fun h ↦ hne (congrArg (fun M ↦ U.1 * M.map ρ * V.1) h),
      (rank_codeEquiv_sub U V ρ A B).symm⟩

lemma isMRDCode_iff_of_isCodeEquiv [Fintype K] {C₁ C₂ : Set (Matrix (Fin n) (Fin n) K)}
    (h : IsCodeEquiv C₁ C₂) : IsMRDCode C₁ ↔ IsMRDCode C₂ := by
  simp [IsMRDCode, ncard_eq_of_isCodeEquiv h, minRankDist_eq_of_isCodeEquiv h]

end AdjointDualEquiv

end Papers.arxiv_2511_05084
