module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange

/-!
# Core Definitions for Permutation Patterns in Streams (`arXiv:2507.11291`)

This module defines the fundamental combinatorial, streaming, and communication-complexity objects
from Section 2 (`sec:prelims`) of Benjamin Aram Berendsohn, *Permutation patterns in streams*
(`arXiv:2507.11291`), directly building on `Cslib.Streaming.Algorithm`,
`Cslib.Streaming.MultiPass`, `Cslib.Communication.Protocol`, and
`Cslib.Communication.disjointness` from `CslibFrontier`.

## Main definitions

* `ContainsPattern`: order-isomorphic containment of a permutation pattern `π : Equiv.Perm (Fin k)`
  inside a sequence `τ : List α`.
* `permComplement`, `permReverse`, `IsMonotone`: complement, reverse, and monotonicity of
  permutation patterns, together with the concrete length-3 and length-4 patterns.
* `IsPermStream`, `IsSeqStream`: valid input domains $S_n$ (permutations of $[n]$) and $S'_n$
  (sequences of pairwise distinct elements of $[n]$).
* `StreamingProblem`, `ppmProblem`, `seqPpmProblem`: streaming decision problems and the two
  pattern matching problems $\pi\text{-}\mathrm{PPM}_n$ and $\pi\text{-}\mathrm{SequencePPM}_n$.
* `SolvesInPasses`, `minPassSpace`, `minSpace`: $p$-pass and $1$-pass deterministic streaming
  correctness and bit-space complexity $\lceil \log_2 |Q| \rceil$ built on
  `Cslib.Streaming.Algorithm`.
* `IsKHard`, `disjFun`, `intersectsFun`, `OneWayProtocol`, `minOneWayComm`: $k$-$Q$-hardness,
  disjointness and its complement, and one-way two-party communication complexity.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming Cslib.Communication

/-! ### Permutation patterns and symmetries -/

/-- A sequence `τ : List α` *contains* a permutation pattern `π : Equiv.Perm (Fin k)` if there is
a strictly increasing map `f : Fin k ↪o Fin τ.length` whose image in `τ` is order-isomorphic to
`π`. -/
def ContainsPattern {α : Type*} [LinearOrder α] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : List α) : Prop :=
  ∃ f : Fin k ↪o Fin τ.length, ∀ i j : Fin k, π i < π j ↔ τ[f i] < τ[f j]

/-- Characterization of `ContainsPattern` by an order-preserving index embedding. -/
theorem containsPattern_iff {α : Type*} [LinearOrder α] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : List α) :
    ContainsPattern π τ ↔
      ∃ f : Fin k ↪o Fin τ.length, ∀ i j : Fin k, π i < π j ↔ τ[f i] < τ[f j] :=
  Iff.rfl

/-- The *complement* $\pi^{\mathrm{c}}$ of a permutation pattern `π : Equiv.Perm (Fin k)`,
replacing each value `v` by `k - 1 - v` (`Fin.rev v`). -/
@[expose] def permComplement {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  π.trans Fin.revPerm

/-- The *reverse* $\pi^{\mathrm{R}}$ of a permutation pattern `π : Equiv.Perm (Fin k)`,
reading `π` from right to left. -/
@[expose] def permReverse {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans π

/-- A permutation pattern is *monotone* if it is either the identity (increasing $1 2 \dots k$)
or the reversal (decreasing $k \dots 2 1$). -/
def IsMonotone {k : ℕ} (π : Equiv.Perm (Fin k)) : Prop :=
  π = 1 ∨ π = Fin.revPerm

/-- Characterization of `IsMonotone` as identity or reversal. -/
theorem isMonotone_eq_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    IsMonotone π ↔ π = 1 ∨ π = Fin.revPerm :=
  Iff.rfl

theorem permComplement_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) :
    permComplement π i = (π i).rev :=
  rfl

theorem permReverse_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) :
    permReverse π i = π i.rev :=
  rfl

@[simp] theorem permComplement_complement {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permComplement (permComplement π) = π := by
  ext i
  simp [permComplement_apply]

@[simp] theorem permReverse_reverse {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permReverse (permReverse π) = π := by
  ext i
  simp [permReverse_apply]

theorem permComplement_reverse_comm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permComplement (permReverse π) = permReverse (permComplement π) := by
  ext i
  simp [permComplement_apply, permReverse_apply]

private theorem eq_one_of_strictMono_perm {k : ℕ} {σ : Equiv.Perm (Fin k)} (h : StrictMono σ) :
    σ = 1 := by
  ext i
  have hge : ∀ j : Fin k, j ≤ σ j := h.id_le
  by_contra hne
  have hne' : σ i ≠ i := by
    intro heq
    exact hne (congrArg Fin.val heq)
  have hlt : i < σ i := lt_of_le_of_ne (hge i) (Ne.symm hne')
  have hsub : (Finset.univ.filter fun j : Fin k ↦ i ≤ j).image σ ⊆
      Finset.univ.filter fun j : Fin k ↦ i < j := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hij.eq_or_lt with rfl | hlt'
    · exact hlt
    · exact lt_of_lt_of_le hlt (h hlt').le
  have hlt_card :
      (Finset.univ.filter fun j : Fin k ↦ i < j).card <
      (Finset.univ.filter fun j : Fin k ↦ i ≤ j).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩,
        fun heq ↦ by
          have hmem : i ∈ Finset.univ.filter fun j : Fin k ↦ i ≤ j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2.false⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hle
  exact not_lt_of_ge hle hlt_card

theorem isMonotone_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    IsMonotone π ↔ StrictMono π ∨ StrictAnti π := by
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl strictMono_id
    · exact Or.inr fun _ _ h ↦ Fin.rev_lt_rev.mpr h
  · rintro (h | h)
    · exact Or.inl (eq_one_of_strictMono_perm h)
    · right
      have hcomp : StrictMono (permComplement π) := fun _ _ hab ↦
        Fin.rev_lt_rev.mpr (h hab)
      have h1 : permComplement π = 1 := eq_one_of_strictMono_perm hcomp
      calc
        π = permComplement (permComplement π) := (permComplement_complement π).symm
        _ = permComplement 1 := by rw [h1]
        _ = Fin.revPerm := by ext i; simp [permComplement_apply]

theorem isMonotone_complement_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    IsMonotone (permComplement π) ↔ IsMonotone π := by
  simp only [IsMonotone]
  constructor
  · rintro (h | h)
    · right
      calc
        π = permComplement (permComplement π) := (permComplement_complement π).symm
        _ = permComplement 1 := by rw [h]
        _ = Fin.revPerm := by ext i; simp [permComplement_apply]
    · left
      calc
        π = permComplement (permComplement π) := (permComplement_complement π).symm
        _ = permComplement Fin.revPerm := by rw [h]
        _ = 1 := by ext i; simp [permComplement_apply]
  · rintro (rfl | rfl)
    · right; ext i; simp [permComplement_apply]
    · left; ext i; simp [permComplement_apply]

theorem isMonotone_reverse_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    IsMonotone (permReverse π) ↔ IsMonotone π := by
  simp only [IsMonotone]
  constructor
  · rintro (h | h)
    · right
      calc
        π = permReverse (permReverse π) := (permReverse_reverse π).symm
        _ = permReverse 1 := by rw [h]
        _ = Fin.revPerm := by ext i; simp [permReverse_apply]
    · left
      calc
        π = permReverse (permReverse π) := (permReverse_reverse π).symm
        _ = permReverse Fin.revPerm := by rw [h]
        _ = 1 := by ext i; simp [permReverse_apply]
  · rintro (rfl | rfl)
    · right; ext i; simp [permReverse_apply]
    · left; ext i; simp [permReverse_apply]

/-- Build a computable permutation of `Fin k` from explicit forward and inverse maps. -/
@[expose] def mkPerm {k : ℕ} (f g : Fin k → Fin k)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) : Equiv.Perm (Fin k) :=
  ⟨f, g, hfg, hgf⟩

/-- Pattern `312` (`[2, 0, 1]` in 0-indexed `Fin 3`). -/
@[expose] def pat312 : Equiv.Perm (Fin 3) :=
  mkPerm ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)

/-- Pattern `132` (`[0, 2, 1]` in 0-indexed `Fin 3`). -/
@[expose] def pat132 : Equiv.Perm (Fin 3) :=
  mkPerm ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)

/-- Pattern `213` (`[1, 0, 2]` in 0-indexed `Fin 3`). -/
@[expose] def pat213 : Equiv.Perm (Fin 3) :=
  mkPerm ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)

/-- Pattern `231` (`[1, 2, 0]` in 0-indexed `Fin 3`). -/
@[expose] def pat231 : Equiv.Perm (Fin 3) :=
  mkPerm ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)

/-- Pattern `4231` (`[3, 1, 2, 0]` in 0-indexed `Fin 4`). -/
@[expose] def pat4231 : Equiv.Perm (Fin 4) :=
  mkPerm ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)

/-- Pattern `4213` (`[3, 1, 0, 2]` in 0-indexed `Fin 4`). -/
@[expose] def pat4213 : Equiv.Perm (Fin 4) :=
  mkPerm ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)

/-- Pattern `4132` (`[3, 0, 2, 1]` in 0-indexed `Fin 4`). -/
@[expose] def pat4132 : Equiv.Perm (Fin 4) :=
  mkPerm ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)

/-- Pattern `4123` (`[3, 0, 1, 2]` in 0-indexed `Fin 4`). -/
@[expose] def pat4123 : Equiv.Perm (Fin 4) :=
  mkPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)

/-- Pattern `4312` (`[3, 2, 0, 1]` in 0-indexed `Fin 4`). -/
@[expose] def pat4312 : Equiv.Perm (Fin 4) :=
  mkPerm ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)

/-- Pattern `3142` (`[2, 0, 3, 1]` in 0-indexed `Fin 4`). -/
@[expose] def pat3142 : Equiv.Perm (Fin 4) :=
  mkPerm ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)

/-- Pattern `2143` (`[1, 0, 3, 2]` in 0-indexed `Fin 4`). -/
@[expose] def pat2143 : Equiv.Perm (Fin 4) :=
  mkPerm ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)

/-- Pattern `3214` (`[2, 1, 0, 3]` in 0-indexed `Fin 4`), the reverse of `4123`. -/
@[expose] def pat3214 : Equiv.Perm (Fin 4) :=
  mkPerm ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)

theorem permComplement_pat312 : permComplement pat312 = pat132 := by decide

theorem permReverse_pat312 : permReverse pat312 = pat213 := by decide

theorem permComplement_pat213 : permComplement pat213 = pat231 := by decide

theorem permReverse_pat4123 : permReverse pat4123 = pat3214 := by decide

/-! ### Pattern containment API lemmas -/

theorem containsPattern_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    {k : ℕ} (π : Equiv.Perm (Fin k)) (g : α ↪o β) (τ : List α) :
    ContainsPattern π (τ.map g) ↔ ContainsPattern π τ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (Fin.castOrderIso (List.length_map g)).toOrderEmbedding, fun i j ↦ ?_⟩
    simpa [g.lt_iff_lt] using hf i j
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (Fin.castOrderIso (List.length_map g).symm).toOrderEmbedding, fun i j ↦ ?_⟩
    simpa [g.lt_iff_lt] using hf i j

theorem containsPattern_complement_iff {n k : ℕ} (π : Equiv.Perm (Fin k)) (τ : List (Fin n)) :
    ContainsPattern (permComplement π) τ ↔ ContainsPattern π (τ.map Fin.rev) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (Fin.castOrderIso (List.length_map Fin.rev).symm).toOrderEmbedding,
      fun i j ↦ ?_⟩
    have h := hf j i
    simp only [permComplement_apply, Fin.rev_lt_rev] at h
    simpa [Fin.rev_lt_rev] using h
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (Fin.castOrderIso (List.length_map Fin.rev)).toOrderEmbedding, fun i j ↦ ?_⟩
    have h := hf j i
    simp only [Fin.getElem_fin, List.getElem_map, Fin.rev_lt_rev] at h
    simpa [permComplement_apply, Fin.rev_lt_rev] using h

theorem containsPattern_reverse_iff {α : Type*} [LinearOrder α] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : List α) :
    ContainsPattern (permReverse π) τ ↔ ContainsPattern π τ.reverse := by
  constructor
  · rintro ⟨f, hf⟩
    have hstrict : StrictMono fun i : Fin k ↦ (f i.rev).rev.cast (List.length_reverse).symm := by
      intro i j hij
      change (f i.rev).rev < (f j.rev).rev
      exact Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij))
    let g : Fin k ↪o Fin τ.reverse.length := OrderEmbedding.ofStrictMono _ hstrict
    refine ⟨g, fun i j ↦ ?_⟩
    have h := hf i.rev j.rev
    simp only [permReverse_apply, Fin.rev_rev] at h
    have hget : ∀ m : Fin k, τ.reverse[(g m).val] = τ[(f m.rev).val] := fun m ↦ by
      rw [List.getElem_reverse]
      congr 1
      have hgm : (g m).val = τ.length - 1 - (f m.rev).val := by
        change (f m.rev).rev.val = _
        rw [Fin.val_rev]
        omega
      have hm : (f m.rev).val < τ.length := (f m.rev).isLt
      omega
    simpa [hget i, hget j] using h
  · rintro ⟨f, hf⟩
    have hstrict : StrictMono fun i : Fin k ↦ (f i.rev).rev.cast List.length_reverse := by
      intro i j hij
      change (f i.rev).rev < (f j.rev).rev
      exact Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij))
    let g : Fin k ↪o Fin τ.length := OrderEmbedding.ofStrictMono _ hstrict
    refine ⟨g, fun i j ↦ ?_⟩
    have h := hf i.rev j.rev
    have hget : ∀ m : Fin k, τ.reverse[(f m.rev).val] = τ[(g m).val] := fun m ↦ by
      rw [List.getElem_reverse]
      congr 1
      have hgm : (g m).val = τ.length - 1 - (f m.rev).val := by
        change (f m.rev).rev.val = _
        have hlen : τ.reverse.length = τ.length := List.length_reverse
        have hrev := Fin.val_rev (f m.rev)
        omega
      have hm : (f m.rev).val < τ.length := by simpa using (f m.rev).isLt
      omega
    simpa [permReverse_apply, hget i, hget j] using h

theorem containsPattern_one_iff {α : Type*} [LinearOrder α] {k : ℕ} (τ : List α) :
    ContainsPattern (1 : Equiv.Perm (Fin k)) τ ↔
      ∃ f : Fin k ↪o Fin τ.length, StrictMono (fun i ↦ τ[f i]) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i j hij ↦ (hf i j).mp hij⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i j ↦ hf.lt_iff_lt.symm⟩

theorem containsPattern_revPerm_iff {α : Type*} [LinearOrder α] {k : ℕ} (τ : List α) :
    ContainsPattern (Fin.revPerm : Equiv.Perm (Fin k)) τ ↔
      ∃ f : Fin k ↪o Fin τ.length, StrictAnti (fun i ↦ τ[f i]) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i j hij ↦ (hf j i).mp (Fin.rev_lt_rev.mpr hij)⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun i j ↦ ?_⟩
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    exact hf.lt_iff_gt.symm

theorem containsPattern_of_length_zero {α : Type*} [LinearOrder α]
    (π : Equiv.Perm (Fin 0)) (τ : List α) : ContainsPattern π τ :=
  ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0, fun i ↦ i.elim0⟩

theorem length_ge_of_containsPattern {α : Type*} [LinearOrder α] {k : ℕ}
    {π : Equiv.Perm (Fin k)} {τ : List α} (h : ContainsPattern π τ) : k ≤ τ.length := by
  rcases h with ⟨f, -⟩
  have := Fintype.card_le_of_injective f f.injective
  simpa using this

private def mkOrderEmb3 {n : ℕ} {i j m : Fin n} (hij : i < j) (hjm : j < m) :
    Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j, m] fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hij.trans hjm]

private theorem mkOrderEmb3_apply {n : ℕ} {i j m : Fin n} (hij : i < j) (hjm : j < m) (a : Fin 3) :
    mkOrderEmb3 hij hjm a = ![i, j, m] a :=
  rfl

/-- Characterization of `312`-containment by three indices. -/
theorem containsPattern_pat312_iff {α : Type*} [LinearOrder α] (τ : List α) :
    ContainsPattern pat312 τ ↔
      ∃ i j m : Fin τ.length, i < j ∧ j < m ∧ τ[j] < τ[m] ∧ τ[m] < τ[i] := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_, ?_⟩
    · exact (hf 1 2).mp (by decide)
    · exact (hf 2 0).mp (by decide)
  · rintro ⟨i, j, m, hij, hjm, h1, h2⟩
    refine ⟨mkOrderEmb3 hij hjm, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [mkOrderEmb3_apply, pat312, mkPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceLT, Fin.reduceFinMk,
        false_iff, true_iff, not_lt, lt_self_iff_false]
    all_goals first | exact h1 | exact h2 | exact h1.trans h2 | exact h1.le | exact h2.le |
      exact (h1.trans h2).le

/-- Characterization of `213`-containment by three indices. -/
theorem containsPattern_pat213_iff {α : Type*} [LinearOrder α] (τ : List α) :
    ContainsPattern pat213 τ ↔
      ∃ i j m : Fin τ.length, i < j ∧ j < m ∧ τ[j] < τ[i] ∧ τ[i] < τ[m] := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_, ?_⟩
    · exact (hf 1 0).mp (by decide)
    · exact (hf 0 2).mp (by decide)
  · rintro ⟨i, j, m, hij, hjm, h1, h2⟩
    refine ⟨mkOrderEmb3 hij hjm, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [mkOrderEmb3_apply, pat213, mkPerm, Equiv.coe_fn_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceLT, Fin.reduceFinMk,
        false_iff, true_iff, not_lt, lt_self_iff_false]
    all_goals first | exact h1 | exact h2 | exact h1.trans h2 | exact h1.le | exact h2.le |
      exact (h1.trans h2).le

/-! ### Streaming problems, algorithms, and space complexity -/

/-- A stream `τ : List (Fin n)` is a *permutation stream* ($S_n$) if each element of `Fin n`
appears exactly once, i.e., `τ` is a permutation of `List.finRange n`. -/
def IsPermStream (n : ℕ) (τ : List (Fin n)) : Prop :=
  τ.Perm (List.finRange n)

/-- A stream `τ : List (Fin n)` is a *distinct-element sequence stream* ($S'_n$) if its elements
are pairwise distinct. -/
def IsSeqStream (n : ℕ) (τ : List (Fin n)) : Prop :=
  τ.Nodup

/-- `IsSeqStream` holds iff the stream has no duplicate entries. -/
theorem isSeqStream_iff_nodup {n : ℕ} {τ : List (Fin n)} :
    IsSeqStream n τ ↔ τ.Nodup :=
  Iff.rfl

/-- `IsPermStream` holds iff the stream is a permutation of `List.finRange n`. -/
theorem isPermStream_iff_perm {n : ℕ} {τ : List (Fin n)} :
    IsPermStream n τ ↔ τ.Perm (List.finRange n) :=
  Iff.rfl

theorem isPermStream_iff_nodup_length {n : ℕ} {τ : List (Fin n)} :
    IsPermStream n τ ↔ τ.Nodup ∧ τ.length = n := by
  constructor
  · intro h
    exact ⟨h.symm.nodup (List.nodup_finRange n), h.length_eq.trans (List.length_finRange)⟩
  · rintro ⟨hnodup, hlen⟩
    have hsub : ∀ x : Fin n, x ∈ τ := by
      intro x
      have hcard : τ.toFinset.card = n := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have heq : τ.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ x)
    exact (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr
      fun x ↦ ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ hsub x⟩

theorem IsPermStream.isSeqStream {n : ℕ} {τ : List (Fin n)} (h : IsPermStream n τ) :
    IsSeqStream n τ :=
  (isPermStream_iff_nodup_length.mp h).1

theorem IsPermStream.length_eq {n : ℕ} {τ : List (Fin n)} (h : IsPermStream n τ) :
    τ.length = n :=
  (isPermStream_iff_nodup_length.mp h).2

theorem IsPermStream.mem {n : ℕ} {τ : List (Fin n)} (h : IsPermStream n τ) (x : Fin n) :
    x ∈ τ :=
  h.symm.subset (List.mem_finRange x)

theorem IsSeqStream.length_le {n : ℕ} {τ : List (Fin n)} (h : IsSeqStream n τ) :
    τ.length ≤ n := by
  have hcard : τ.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rwa [List.toFinset_card_of_nodup h, Fintype.card_fin] at hcard

theorem IsPermStream.map_rev {n : ℕ} {τ : List (Fin n)} (h : IsPermStream n τ) :
    IsPermStream n (τ.map Fin.rev) := by
  rw [isPermStream_iff_nodup_length] at h ⊢
  exact ⟨h.1.map Fin.rev_injective, by simpa using h.2⟩

theorem IsSeqStream.map_rev {n : ℕ} {τ : List (Fin n)} (h : IsSeqStream n τ) :
    IsSeqStream n (τ.map Fin.rev) :=
  h.map Fin.rev_injective

theorem IsPermStream.reverse {n : ℕ} {τ : List (Fin n)} (h : IsPermStream n τ) :
    IsPermStream n τ.reverse :=
  (List.reverse_perm τ).trans h

theorem IsSeqStream.reverse {n : ℕ} {τ : List (Fin n)} (h : IsSeqStream n τ) :
    IsSeqStream n τ.reverse :=
  List.nodup_reverse.mpr h

/-- A *streaming problem* $(\alpha, D, P)$ consists of a domain $D \subseteq \alpha^*$ and a set of
YES-instances $P \subseteq D$. -/
@[ext] structure StreamingProblem (α : Type*) where
  /-- The domain of valid input streams. -/
  domain : Set (List α)
  /-- The set of YES-instances. -/
  yes : Set (List α)
  /-- Every YES-instance lies in the domain. -/
  yes_subset_domain : yes ⊆ domain

/-- The permutation pattern matching problem $\pi\text{-}\mathrm{PPM}_n$. -/
def ppmProblem {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) : StreamingProblem (Fin n) where
  domain := { τ | IsPermStream n τ }
  yes := { τ | IsPermStream n τ ∧ ContainsPattern π τ }
  yes_subset_domain := fun _ h ↦ h.1

/-- Membership in the domain of `ppmProblem π n`. -/
@[simp] theorem mem_ppmProblem_domain {k n : ℕ} {π : Equiv.Perm (Fin k)} {τ : List (Fin n)} :
    τ ∈ (ppmProblem π n).domain ↔ IsPermStream n τ :=
  Iff.rfl

/-- Membership in the YES-set of `ppmProblem π n`. -/
theorem mem_ppmProblem_yes {k n : ℕ} {π : Equiv.Perm (Fin k)} {τ : List (Fin n)} :
    τ ∈ (ppmProblem π n).yes ↔ IsPermStream n τ ∧ ContainsPattern π τ :=
  Iff.rfl

/-- The sequence permutation pattern matching problem $\pi\text{-}\mathrm{SequencePPM}_n$. -/
def seqPpmProblem {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) : StreamingProblem (Fin n) where
  domain := { τ | IsSeqStream n τ }
  yes := { τ | IsSeqStream n τ ∧ ContainsPattern π τ }
  yes_subset_domain := fun _ h ↦ h.1

/-- Membership in the domain of `seqPpmProblem π n`. -/
@[simp] theorem mem_seqPpmProblem_domain {k n : ℕ} {π : Equiv.Perm (Fin k)} {τ : List (Fin n)} :
    τ ∈ (seqPpmProblem π n).domain ↔ IsSeqStream n τ :=
  Iff.rfl

/-- Membership in the YES-set of `seqPpmProblem π n`. -/
theorem mem_seqPpmProblem_yes {k n : ℕ} {π : Equiv.Perm (Fin k)} {τ : List (Fin n)} :
    τ ∈ (seqPpmProblem π n).yes ↔ IsSeqStream n τ ∧ ContainsPattern π τ :=
  Iff.rfl

/-- Repeat a stream `τ` `p` times in sequence (representing a `p`-pass presentation of `τ`,
matching Section 2.1 of `arXiv:2507.11291`). -/
def repeatStream {α : Type*} (p : ℕ) (τ : List α) : List α :=
  (List.replicate p τ).flatten

@[simp] theorem repeatStream_zero {α : Type*} (τ : List α) : repeatStream 0 τ = [] := by
  simp [repeatStream]

@[simp] theorem repeatStream_one {α : Type*} (τ : List α) : repeatStream 1 τ = τ := by
  simp [repeatStream]

theorem repeatStream_succ {α : Type*} (p : ℕ) (τ : List α) :
    repeatStream (p + 1) τ = τ ++ repeatStream p τ := by
  simp [repeatStream, List.replicate_succ]

/-- Repeating the empty stream yields the empty stream. -/
@[simp] theorem repeatStream_nil {α : Type*} (p : ℕ) : repeatStream p ([] : List α) = [] := by
  simp [repeatStream]

/-- Mapping a function over a repeated stream commutes with repetition. -/
theorem map_repeatStream {α β : Type*} (h : α → β) (p : ℕ) (τ : List α) :
    (repeatStream p τ).map h = repeatStream p (τ.map h) := by
  simp [repeatStream, List.map_flatten, List.map_replicate]

/-- Explicit expansion of `repeatStream` as `flatten (replicate p τ)`. -/
theorem repeatStream_eq_flatten_replicate {α : Type*} (p : ℕ) (τ : List α) :
    repeatStream p τ = (List.replicate p τ).flatten := by
  rfl

theorem Algorithm.stateFrom_repeatStream {σ α β : Type*} (A : Algorithm σ α β)
    (q : σ) (p : ℕ) (τ : List α) :
    A.stateFrom q (repeatStream p τ) = (fun s ↦ A.stateFrom s τ)^[p] q := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    rw [repeatStream_succ, Algorithm.stateFrom_append, ih, Function.iterate_succ_apply]

theorem Algorithm.run_repeatStream_eq_toMultiPass {σ α β : Type*} (A : Algorithm σ α β)
    (p : ℕ) (τ : List α) :
    A.run (repeatStream p τ) = A.toMultiPass.run p τ := by
  simp only [Algorithm.run, Algorithm.state, Algorithm.stateFrom_repeatStream,
    MultiPass.run, MultiPass.passes, Algorithm.toMultiPass]
  rfl

/-- A deterministic streaming algorithm `A : Cslib.Streaming.Algorithm σ α Bool` solves a
streaming problem `P` in `p` passes if on every `τ ∈ P.domain`, running `A` on `p` consecutive
copies of `τ` outputs `true` iff `τ ∈ P.yes`. -/
def SolvesInPasses {σ α : Type*} (A : Algorithm σ α Bool) (p : ℕ)
    (P : StreamingProblem α) : Prop :=
  ∀ τ ∈ P.domain, A.run (repeatStream p τ) = true ↔ τ ∈ P.yes

/-- One-pass correctness of a deterministic streaming algorithm for `P`. -/
def Solves {σ α : Type*} (A : Algorithm σ α Bool) (P : StreamingProblem α) : Prop :=
  ∀ τ ∈ P.domain, A.run τ = true ↔ τ ∈ P.yes

theorem solvesInPasses_one_iff {σ α : Type*} (A : Algorithm σ α Bool)
    (P : StreamingProblem α) : SolvesInPasses A 1 P ↔ Solves A P := by
  simp [SolvesInPasses, Solves]

/-- The bit-space usage $\lceil \log_2 |Q| \rceil$ of a finite state type `σ`. -/
def spaceBits (σ : Type*) [Fintype σ] : ℕ :=
  Nat.clog 2 (Fintype.card σ)

theorem spaceBits_le_iff (σ : Type*) [Fintype σ] {b : ℕ} :
    spaceBits σ ≤ b ↔ Fintype.card σ ≤ 2 ^ b :=
  Nat.clog_le_iff_le_pow (by decide)

theorem Algorithm.spaceLE_of_spaceBits_le {σ α β : Type*} [Fintype σ]
    (A : Algorithm σ α β) {m b : ℕ} (h : spaceBits σ ≤ b) : A.SpaceLE m b :=
  Algorithm.spaceLE_of_card_le ((spaceBits_le_iff σ).mp h)

/-- A streaming problem `P` can be solved in `p` passes with at most `b` bits of space
(using a state machine of at most `2 ^ b` states, i.e. `Fin m` with `m ≤ 2 ^ b`). -/
def SolvableInSpace {α : Type*} (P : StreamingProblem α) (p b : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Algorithm (Fin m) α Bool), m ≤ 2 ^ b ∧ SolvesInPasses A p P

/-- Characterization of `SolvableInSpace`. -/
theorem solvableInSpace_iff {α : Type*} {P : StreamingProblem α} {p b : ℕ} :
    SolvableInSpace P p b ↔
      ∃ (m : ℕ) (A : Algorithm (Fin m) α Bool), m ≤ 2 ^ b ∧ SolvesInPasses A p P :=
  Iff.rfl

/-- Characterization of `SolvesInPasses`. -/
theorem solvesInPasses_iff {σ α : Type*} {A : Algorithm σ α Bool} {p : ℕ}
    {P : StreamingProblem α} :
    SolvesInPasses A p P ↔ ∀ τ ∈ P.domain, A.run (repeatStream p τ) = true ↔ τ ∈ P.yes :=
  Iff.rfl

theorem solvableInSpace_of_fintype {σ α : Type*} [Fintype σ] {P : StreamingProblem α}
    {p b : ℕ} (A : Algorithm σ α Bool) (hcard : Fintype.card σ ≤ 2 ^ b)
    (hsol : SolvesInPasses A p P) : SolvableInSpace P p b := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let A' : Algorithm (Fin (Fintype.card σ)) α Bool :=
    { init := e A.init
      update := fun q x ↦ e (A.update (e.symm q) x)
      output := fun q ↦ A.output (e.symm q) }
  have hst : ∀ (q : σ) (s : List α), A'.stateFrom (e q) s = e (A.stateFrom q s) := by
    intro q s
    induction s generalizing q with
    | nil => rfl
    | cons a s ih =>
      simp only [Algorithm.stateFrom_cons, A', Equiv.symm_apply_apply]
      exact ih (A.update q a)
  refine ⟨Fintype.card σ, A', hcard, fun τ hτ ↦ ?_⟩
  have hrun : A'.run (repeatStream p τ) = A.run (repeatStream p τ) := by
    change A.output (e.symm (A'.stateFrom (e A.init) (repeatStream p τ))) = _
    rw [hst, Equiv.symm_apply_apply]
    rfl
  rw [hrun]
  exact hsol τ hτ

theorem SolvableInSpace.mono {α : Type*} {P : StreamingProblem α} {p b b' : ℕ}
    (h : SolvableInSpace P p b) (hbb' : b ≤ b') : SolvableInSpace P p b' := by
  rcases h with ⟨m, A, hm, hsol⟩
  exact ⟨m, A, hm.trans (Nat.pow_le_pow_right (by decide) hbb'), hsol⟩

/-- The minimum `p`-pass space complexity (in bits) of a streaming problem `P`. -/
noncomputable def minPassSpace {α : Type*} (P : StreamingProblem α) (p : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : SolvableInSpace P p b), (b : ℕ∞)

/-- The minimum 1-pass space complexity (in bits) of a streaming problem `P`. -/
noncomputable def minSpace {α : Type*} (P : StreamingProblem α) : ℕ∞ :=
  minPassSpace P 1

theorem minPassSpace_le_iff {α : Type*} {P : StreamingProblem α} {p b : ℕ} :
    minPassSpace P p ≤ b ↔ SolvableInSpace P p b := by
  constructor
  · intro h
    by_contra hnot
    have hge : ((b + 1 : ℕ) : ℕ∞) ≤ minPassSpace P p := by
      refine le_iInf fun b' ↦ le_iInf fun hb' ↦ ?_
      have hlt : b < b' := by
        by_contra hle
        exact hnot (hb'.mono (not_lt.mp hle))
      exact_mod_cast hlt
    have hcontra : ((b + 1 : ℕ) : ℕ∞) ≤ (b : ℕ∞) := hge.trans h
    have : b + 1 ≤ b := by exact_mod_cast hcontra
    omega
  · intro h
    exact iInf₂_le b h

theorem le_minPassSpace_iff {α : Type*} {P : StreamingProblem α} {p : ℕ} {c : ℕ∞} :
    c ≤ minPassSpace P p ↔ ∀ b : ℕ, SolvableInSpace P p b → c ≤ b := by
  simp [minPassSpace]

theorem minSpace_le_iff {α : Type*} {P : StreamingProblem α} {b : ℕ} :
    minSpace P ≤ b ↔ SolvableInSpace P 1 b :=
  minPassSpace_le_iff

theorem le_minSpace_iff {α : Type*} {P : StreamingProblem α} {c : ℕ∞} :
    c ≤ minSpace P ↔ ∀ b : ℕ, SolvableInSpace P 1 b → c ≤ b :=
  le_minPassSpace_iff

theorem SolvesInPasses.of_ppm_of_seqPpm {σ : Type*} {k n p : ℕ}
    {π : Equiv.Perm (Fin k)} {A : Algorithm σ (Fin n) Bool}
    (h : SolvesInPasses A p (seqPpmProblem π n)) :
    SolvesInPasses A p (ppmProblem π n) := by
  intro τ hτ
  have hseq : IsSeqStream n τ := hτ.isSeqStream
  have h1 := h τ hseq
  exact h1.trans ⟨fun h2 ↦ ⟨hτ, h2.2⟩, fun h2 ↦ ⟨hseq, h2.2⟩⟩

theorem minPassSpace_ppm_le_seqPpm {k n p : ℕ} (π : Equiv.Perm (Fin k)) :
    minPassSpace (ppmProblem π n) p ≤ minPassSpace (seqPpmProblem π n) p := by
  refine le_iInf fun b ↦ le_iInf fun hb ↦ ?_
  rcases hb with ⟨m, A, hm, hsol⟩
  exact iInf₂_le b ⟨m, A, hm, hsol.of_ppm_of_seqPpm⟩

theorem minSpace_ppm_le_seqPpm {k n : ℕ} (π : Equiv.Perm (Fin k)) :
    minSpace (ppmProblem π n) ≤ minSpace (seqPpmProblem π n) :=
  minPassSpace_ppm_le_seqPpm π

/-! ### Communication complexity reductions and one-way protocols -/

/-- Two streaming problems with the same `p`-pass space solvability have equal `minPassSpace`. -/
theorem minPassSpace_congr {α β : Type*} {P : StreamingProblem α} {Q : StreamingProblem β}
    {p : ℕ} (h : ∀ b : ℕ, SolvableInSpace P p b ↔ SolvableInSpace Q p b) :
    minPassSpace P p = minPassSpace Q p := by
  simp only [minPassSpace, h]

/-- `minSpace` is the 1-pass case of `minPassSpace`. -/
theorem minSpace_eq_minPassSpace_one {α : Type*} (P : StreamingProblem α) :
    minSpace P = minPassSpace P 1 := by
  rfl

/-- The disjointness Boolean function on `BitString n`, recalling `Cslib.Communication.disjointness`
from `CslibFrontier`. -/
def disjFun (n : ℕ) : BitString n → BitString n → Bool :=
  Cslib.Communication.disjointness

/-- Equality relating `disjFun n` to `Cslib.Communication.disjointness`. -/
theorem disjFun_eq_disjointness (n : ℕ) :
    disjFun n = (Cslib.Communication.disjointness : BitString n → BitString n → Bool) := by
  rfl

/-- The set-intersection Boolean function on `BitString n` (the Boolean complement of
`Cslib.Communication.disjointness`: `true` iff Alice's and Bob's sets share an element). -/
def intersectsFun (n : ℕ) (x y : BitString n) : Bool :=
  !(Cslib.Communication.disjointness x y)

/-- `intersectsFun n` is the pointwise Boolean negation of `disjFun n`. -/
theorem intersectsFun_eq_not_disjFun (n : ℕ) :
    intersectsFun n = fun x y ↦ !(disjFun n x y) := by
  rfl

/-- `intersectsFun n` is symmetric in Alice's and Bob's inputs. -/
theorem intersectsFun_symm {n : ℕ} (x y : BitString n) :
    intersectsFun n y x = intersectsFun n x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [intersectsFun, Bool.not_eq_true', Cslib.Communication.disjointness,
    decide_eq_false_iff_not, not_forall, Bool.and_eq_false_iff, not_or, Bool.not_eq_false]
  exact ⟨fun ⟨i, hy, hx⟩ ↦ ⟨i, hx, hy⟩, fun ⟨i, hx, hy⟩ ↦ ⟨i, hy, hx⟩⟩

theorem intersectsFun_eq_true_iff {n : ℕ} (x y : BitString n) :
    intersectsFun n x y = true ↔ ∃ i : Fin n, x i = true ∧ y i = true := by
  simp only [intersectsFun, Bool.not_eq_true', Cslib.Communication.disjointness,
    decide_eq_false_iff_not, not_forall, Bool.and_eq_false_iff, not_or,
    Bool.not_eq_false]

/-- Interleaving Alice's `k` chunks `f 0 a, ..., f (k-1) a` with Bob's `k` chunks
`g 0 b, ..., g (k-1) b`: `f 0 a ++ g 0 b ++ ... ++ f (k-1) a ++ g (k-1) b`. -/
def interleaveStreams {α A B : Type*} {k : ℕ}
    (f : Fin k → A → List α) (g : Fin k → B → List α) (a : A) (b : B) : List α :=
  ((List.finRange k).map fun i ↦ f i a ++ g i b).flatten

/-- Explicit formula for `interleaveStreams`. -/
theorem interleaveStreams_eq {α A B : Type*} {k : ℕ}
    (f : Fin k → A → List α) (g : Fin k → B → List α) (a : A) (b : B) :
    interleaveStreams f g a b = ((List.finRange k).map fun i ↦ f i a ++ g i b).flatten := by
  rfl

/-- For `k = 1`, `interleaveStreams` is a single concatenation `f 0 a ++ g 0 b`. -/
theorem interleaveStreams_one {α A B : Type*}
    (f : Fin 1 → A → List α) (g : Fin 1 → B → List α) (a : A) (b : B) :
    interleaveStreams f g a b = f 0 a ++ g 0 b := by
  simp [interleaveStreams, List.finRange_succ]

/-- For `k = 2`, `interleaveStreams` is `f 0 a ++ g 0 b ++ f 1 a ++ g 1 b`. -/
theorem interleaveStreams_two {α A B : Type*}
    (f : Fin 2 → A → List α) (g : Fin 2 → B → List α) (a : A) (b : B) :
    interleaveStreams f g a b = f 0 a ++ g 0 b ++ f 1 a ++ g 1 b := by
  simp [interleaveStreams, List.finRange_succ, List.append_assoc]

/-- Mapping a function over an interleaved stream commutes with interleaving. -/
theorem map_interleaveStreams {α β A B : Type*} {r : ℕ} (h : α → β)
    (f : Fin r → A → List α) (g : Fin r → B → List α) (a : A) (b : B) :
    (interleaveStreams f g a b).map h =
      interleaveStreams (fun i x ↦ (f i x).map h) (fun i y ↦ (g i y).map h) a b := by
  simp [interleaveStreams, List.map_flatten, List.map_map, Function.comp_def]

/-- Reversing an interleaved stream exchanges Alice's and Bob's chunks in reverse order. -/
theorem reverse_interleaveStreams {α A B : Type*} {r : ℕ}
    (f : Fin r → A → List α) (g : Fin r → B → List α) (a : A) (b : B) :
    (interleaveStreams f g a b).reverse =
      interleaveStreams (fun i y ↦ (g i.rev y).reverse)
        (fun i x ↦ (f i.rev x).reverse) b a := by
  simp only [interleaveStreams, List.reverse_flatten, List.map_map, ← List.map_reverse]
  congr 1
  have hrev : (List.finRange r).reverse = (List.finRange r).map Fin.rev := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_reverse, List.getElem_finRange, List.getElem_map,
        List.length_finRange, Fin.ext_iff, Fin.val_cast, Fin.val_rev]
      omega
  rw [hrev, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp_def]

/-- Appending a fixed suffix `pad` to Bob's final chunk appends `pad` to the interleaved stream. -/
theorem interleaveStreams_append_last {α A B : Type*} {r : ℕ} (hr : 0 < r)
    (f : Fin r → A → List α) (g : Fin r → B → List α) (pad : List α) (a : A) (b : B) :
    interleaveStreams f
      (fun i y ↦ if i.val = r - 1 then g i y ++ pad else g i y) a b =
      interleaveStreams f g a b ++ pad := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [interleaveStreams, List.finRange_succ_last, List.map_append, List.map_cons,
    List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    Nat.succ_sub_one, Fin.val_last, ↓reduceIte, List.append_assoc]
  have hinit : ((List.finRange r').map Fin.castSucc).map
      (fun i ↦ f i a ++ if i.val = r' then g i b ++ pad else g i b) =
      ((List.finRange r').map Fin.castSucc).map (fun i ↦ f i a ++ g i b) := by
    apply List.map_congr_left
    intro i hi
    rcases List.mem_map.mp hi with ⟨j, -, rfl⟩
    have hne : j.val ≠ r' := Nat.ne_of_lt j.isLt
    simp [hne]
  rw [hinit]

/-- Prepending a fixed prefix `pad` to Alice's first chunk prepends `pad` to the interleaved
stream. -/
theorem interleaveStreams_prepend_first {α A B : Type*} {r : ℕ} (hr : 0 < r)
    (f : Fin r → A → List α) (g : Fin r → B → List α) (pad : List α) (a : A) (b : B) :
    interleaveStreams (fun i x ↦ if i.val = 0 then pad ++ f i x else f i x) g a b =
      pad ++ interleaveStreams f g a b := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [interleaveStreams, List.finRange_succ, List.map_cons, List.flatten_cons,
    Fin.val_zero, ↓reduceIte, List.append_assoc]
  congr 3
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rcases List.mem_map.mp hi with ⟨j, -, rfl⟩
  simp

/-- A streaming problem `P` is *$k$-$Q$-hard* (for a Boolean communication function
`Q : A → B → Bool`) if there exist functions `f : Fin k → A → List α` and
`g : Fin k → B → List α` such that `interleaveStreams f g a b ∈ P.domain` and
`interleaveStreams f g a b ∈ P.yes ↔ Q a b = true` for all `a, b`. -/
def IsKHard {α A B : Type*} (k : ℕ) (P : StreamingProblem α) (Q : A → B → Bool) : Prop :=
  ∃ (f : Fin k → A → List α) (g : Fin k → B → List α),
    ∀ a b, interleaveStreams f g a b ∈ P.domain ∧
      (interleaveStreams f g a b ∈ P.yes ↔ Q a b = true)

/-- Characterization of `IsKHard`. -/
theorem isKHard_iff {α A B : Type*} {k : ℕ} {P : StreamingProblem α} {Q : A → B → Bool} :
    IsKHard k P Q ↔
      ∃ (f : Fin k → A → List α) (g : Fin k → B → List α),
        ∀ a b, interleaveStreams f g a b ∈ P.domain ∧
          (interleaveStreams f g a b ∈ P.yes ↔ Q a b = true) :=
  Iff.rfl

/-- A deterministic one-way two-party protocol of `b` bits: Alice sends `b` bits to Bob, and Bob
decides the Boolean output. -/
structure OneWayProtocol (X Y : Type*) (b : ℕ) where
  /-- Alice's `b`-bit message function. -/
  msg : X → BitString b
  /-- Bob's decision function from Alice's message and Bob's input. -/
  dec : BitString b → Y → Bool

/-- A one-way protocol solves one-way two-party $\pi\text{-}\mathrm{PPM}_n$ if for every split
`α ++ β` forming a permutation of `Fin n`, Bob decides `ContainsPattern π (α ++ β)`. -/
def OneWayProtocol.SolvesPPM {k n b : ℕ} (π : Equiv.Perm (Fin k))
    (P : OneWayProtocol (List (Fin n)) (List (Fin n)) b) : Prop :=
  ∀ α β : List (Fin n), IsPermStream n (α ++ β) →
    (P.dec (P.msg α) β = true ↔ ContainsPattern π (α ++ β))

/-- Characterization of `OneWayProtocol.SolvesPPM`. -/
theorem OneWayProtocol.solvesPPM_iff {k n b : ℕ} {π : Equiv.Perm (Fin k)}
    {P : OneWayProtocol (List (Fin n)) (List (Fin n)) b} :
    P.SolvesPPM π ↔ ∀ α β : List (Fin n), IsPermStream n (α ++ β) →
      (P.dec (P.msg α) β = true ↔ ContainsPattern π (α ++ β)) :=
  Iff.rfl

/-- The minimum number of bits Alice must send to Bob in one-way two-party
$\pi\text{-}\mathrm{PPM}_n$. -/
noncomputable def minOneWayComm {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∃ P : OneWayProtocol (List (Fin n)) (List (Fin n)) b, P.SolvesPPM π), (b : ℕ∞)

/-- Upper bound on `minOneWayComm`: it is at most `b` whenever a `b`-bit protocol exists. -/
theorem minOneWayComm_le_of_exists {k n b : ℕ} {π : Equiv.Perm (Fin k)}
    (h : ∃ P : OneWayProtocol (List (Fin n)) (List (Fin n)) b, P.SolvesPPM π) :
    minOneWayComm π n ≤ b :=
  iInf₂_le b h

/-- Lower bound characterization for `minOneWayComm`. -/
theorem le_minOneWayComm_iff {k n : ℕ} {π : Equiv.Perm (Fin k)} {c : ℕ∞} :
    c ≤ minOneWayComm π n ↔
      ∀ (b : ℕ) (P : OneWayProtocol (List (Fin n)) (List (Fin n)) b),
        P.SolvesPPM π → c ≤ b := by
  simp [minOneWayComm]

end Papers.arxiv_2507_11291
