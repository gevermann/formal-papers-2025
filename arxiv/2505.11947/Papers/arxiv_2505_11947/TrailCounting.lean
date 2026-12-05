module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.MinimalTrailSeq
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Minimum-Weight Trail Sequences and Path/Cycle Matching Bijections

Minimum-cardinality `𝒜`-admissible 0-1 sequences (`FenceCSeq`, `CrownCSeq`) and order-reversing
bijections with matchings and maximal matchings of path and cycle graphs (`arXiv:2505.11947v1`).

## Main declarations

- `FenceCSeq`, `CrownCSeq`, `fenceCSeq_iff_of_odd`, `fenceCSeq_iff_of_even`,
  `crownCSeq_iff_of_even`, `card_fenceCSeq_of_odd`, `card_fenceCSeq_of_even`,
  `card_crownCSeq_of_even`
- `pathSimpleGraph`, `cycleSimpleGraph`, `fenceASeqEquivPathMatching`,
  `fenceBSeqEquivMaximalPathMatching`, `crownASeqEquivCycleMatching`,
  `crownBSeqEquivMaximalCycleMatching`, `card_pathGraph_isMatching`, `card_cycleGraph_isMatching`,
  `card_pathGraph_maximal_isMatching`, `card_cycleGraph_maximal_isMatching`

## Source correspondence

- `takatora-counting.tex`:
  - Sec. 4.3, Eq. `(7)`
  - App. A.1–A.2.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function SimpleGraph

/-! ### 5. Minimum-Support-Network Sequence Families (`𝒞`) -/

/-- `𝒞`-admissible (minimum-weight `𝒜`-admissible) 0-1 sequence on a fence of length `m`. -/
def FenceCSeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  FenceASeq m b ∧ ∀ b' : Fin m → Bool, FenceASeq m b' → bitWeight b ≤ bitWeight b'
lemma fenceCSeq_def (m : ℕ) (b : Fin m → Bool) : FenceCSeq m b =
    (FenceASeq m b ∧ ∀ b' : Fin m → Bool, FenceASeq m b' → bitWeight b ≤ bitWeight b') := by rfl
/-- Decidability of `FenceCSeq m`. -/
instance instDecidablePredFenceCSeq (m : ℕ) : DecidablePred (FenceCSeq m) := fun b ↦
  decidable_of_iff (FenceASeq m b ∧ ∀ b' : Fin m → Bool, FenceASeq m b' →
    bitWeight b ≤ bitWeight b') (by rw [fenceCSeq_def])
/-- Every `FenceCSeq m` sequence satisfies `FenceASeq m`. -/
theorem FenceCSeq.fenceASeq {m : ℕ} {b : Fin m → Bool} (hb : FenceCSeq m b) : FenceASeq m b :=
  hb.1
/-- Every `FenceCSeq m` sequence is minimal in `FenceASeq m` (`FenceBSeq m`). -/
theorem FenceCSeq.fenceBSeq {m : ℕ} {b : Fin m → Bool} (hb : FenceCSeq m b) : FenceBSeq m b := by
  rw [fenceBSeq_def, minimal_iff]
  exact ⟨hb.1, fun b' hb' hle ↦ by_contra fun hne ↦
    not_lt_of_ge (hb.2 b' hb') (bitWeight_strictMono (lt_of_le_of_ne hle (Ne.symm hne)))⟩

/-- `𝒞`-admissible (minimum-weight `𝒜`-admissible) 0-1 sequence on a crown of length `m`. -/
def CrownCSeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  CrownASeq m b ∧ ∀ b' : Fin m → Bool, CrownASeq m b' → bitWeight b ≤ bitWeight b'
lemma crownCSeq_def (m : ℕ) (b : Fin m → Bool) : CrownCSeq m b =
    (CrownASeq m b ∧ ∀ b' : Fin m → Bool, CrownASeq m b' → bitWeight b ≤ bitWeight b') := by rfl
/-- Decidability of `CrownCSeq m`. -/
instance instDecidablePredCrownCSeq (m : ℕ) : DecidablePred (CrownCSeq m) := fun b ↦
  decidable_of_iff (CrownASeq m b ∧ ∀ b' : Fin m → Bool, CrownASeq m b' →
    bitWeight b ≤ bitWeight b') (by rw [crownCSeq_def])
/-- Every `CrownCSeq m` sequence satisfies `CrownASeq m`. -/
theorem CrownCSeq.crownASeq {m : ℕ} {b : Fin m → Bool} (hb : CrownCSeq m b) : CrownASeq m b :=
  hb.1
/-- Every `CrownCSeq m` sequence is minimal in `CrownASeq m` (`CrownBSeq m`). -/
theorem CrownCSeq.crownBSeq {m : ℕ} {b : Fin m → Bool} (hb : CrownCSeq m b) : CrownBSeq m b := by
  rw [crownBSeq_def, minimal_iff]
  exact ⟨hb.1, fun b' hb' hle ↦ by_contra fun hne ↦
    not_lt_of_ge (hb.2 b' hb') (bitWeight_strictMono (lt_of_le_of_ne hle (Ne.symm hne)))⟩

/-- For odd `m`, `FenceCSeq m` coincides with `NFenceTreeSeq m`. -/
theorem fenceCSeq_iff_of_odd {m : ℕ} (hm : Odd m) {b : Fin m → Bool} :
    FenceCSeq m b ↔ NFenceTreeSeq m b := by
  obtain ⟨r, rfl⟩ := hm
  let f : Fin r → Fin (2 * r + 1) := fun k ↦ ⟨2 * k.1, by omega⟩
  let g : Fin r → Fin (2 * r + 1) := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  have hwt : ∀ b' : Fin (2 * r + 1) → Bool, FenceASeq (2 * r + 1) b' → bitWeight b' =
      (∑ k : Fin r, ((if b' (f k) = true then 1 else 0) +
        (if b' (g k) = true then 1 else 0))) + 1 := fun b' hb' ↦ by
    have hlast : b' ⟨2 * r, by omega⟩ = true :=
      (Fin.ext (by simp) : (⟨2 * r, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * r + 1 - 1, by omega⟩) ▸
        (hb'.1 (by omega)).2
    rw [bitWeight_two_mul_add_one, hlast]; rfl
  have hlower : ∀ b' : Fin (2 * r + 1) → Bool, FenceASeq (2 * r + 1) b' → r + 1 ≤ bitWeight b' :=
    fun b' hb' ↦ by
      rw [hwt b' hb']; have := (pair_sum_ge_and_eq b' f g fun k ↦ hb'.2 (2 * k.1) (by omega)).1
      omega
  refine ⟨fun ⟨hbA, hbmin⟩ ↦ ?_, fun hb ↦ ⟨hb.fenceASeq ⟨r, rfl⟩, fun b' hb' ↦ ?_⟩⟩
  · have hbw : bitWeight b = r + 1 := le_antisymm
      ((by rw [bitWeight_evenSeq]; omega : bitWeight (fun i : Fin (2 * r + 1) ↦
          decide (Even i.1)) = r + 1) ▸
        hbmin _ (NFenceTreeSeq.fenceASeq ⟨r, rfl⟩ (nFenceTreeSeq_iff.mpr rfl))) (hlower b hbA)
    have hne := (pair_sum_ge_and_eq b f g fun k ↦ hbA.2 (2 * k.1) (by omega)).2
      (by rw [hwt b hbA] at hbw; omega)
    have heven : ∀ k : ℕ, (hk : k ≤ r) → b ⟨2 * k, by omega⟩ = true := fun k hk ↦ by
      induction k with
      | zero => exact (hbA.1 (by omega)).1
      | succ k ih =>
        have hk1 := bool_ne_of_true (ih (by omega)) (hne ⟨k, by omega⟩)
        exact (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * (k + 1), by omega⟩) ▸
          (hbA.2 (2 * k + 1) (by omega)).resolve_left (by simp [g, hk1])
    rw [nFenceTreeSeq_def]; intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [two_mul] using heven k (by omega)
    · simpa [g] using bool_ne_of_true (heven k (by omega)) (hne ⟨k, by omega⟩)
  · rw [hb.bitWeight_eq, show (2 * r + 1 + 1) / 2 = r + 1 by omega]; exact hlower b' hb'

/-- Every `FenceCSeq m` sequence on an odd-length fence has Hamming weight `(m + 1) / 2`. -/
theorem FenceCSeq.bitWeight_eq_of_odd {m : ℕ} (hm : Odd m) {b : Fin m → Bool}
    (hb : FenceCSeq m b) : bitWeight b = (m + 1) / 2 :=
  ((fenceCSeq_iff_of_odd hm).mp hb).bitWeight_eq

/-- For odd `m`, there is a unique sequence satisfying `FenceCSeq m`. -/
theorem card_fenceCSeq_of_odd {m : ℕ} (hm : Odd m) :
    Fintype.card {b : Fin m → Bool // FenceCSeq m b} = 1 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ fenceCSeq_iff_of_odd hm),
    card_nFenceTreeSeq]

/-- For even `m ≥ 2`, `FenceCSeq m` coincides with `MFenceTreeSeq m`. -/
theorem fenceCSeq_iff_of_even {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) {b : Fin m → Bool} :
    FenceCSeq m b ↔ MFenceTreeSeq m b := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 2 := ⟨(m - 2) / 2, by obtain ⟨k, rfl⟩ := hm_even; omega⟩
  let f : Fin r → Fin (2 * r + 2) := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  let g : Fin r → Fin (2 * r + 2) := fun k ↦ ⟨2 * k.1 + 2, by omega⟩
  have hwt : ∀ b' : Fin (2 * r + 2) → Bool, FenceASeq (2 * r + 2) b' → bitWeight b' =
      (∑ k : Fin r, ((if b' (f k) = true then 1 else 0) +
        (if b' (g k) = true then 1 else 0))) + 2 := fun b' hb' ↦ by
    have hlast : b' ⟨2 * r + 1, by omega⟩ = true :=
      (Fin.ext (by simp) :
        (⟨2 * r + 1, by omega⟩ : Fin (2 * r + 2)) = ⟨2 * r + 2 - 1, by omega⟩) ▸
          (hb'.1 (by omega)).2
    rw [bitWeight_two_mul_add_two, (hb'.1 (by omega)).1, hlast]; simp only [↓reduceIte, f, g]
    omega
  have hlower : ∀ b' : Fin (2 * r + 2) → Bool, FenceASeq (2 * r + 2) b' →
      (2 * r + 2) / 2 + 1 ≤ bitWeight b' := fun b' hb' ↦ by
    rw [hwt b' hb']; have := (pair_sum_ge_and_eq b' f g fun k ↦ hb'.2 (2 * k.1 + 1) (by omega)).1
    omega
  refine ⟨fun ⟨hbA, hbmin⟩ ↦ ?_,
    fun hb ↦ ⟨hb.fenceASeq, fun b' hb' ↦ hb.bitWeight_eq ▸ hlower b' hb'⟩⟩
  have hb₀M := mFenceTreeSeq_ofIndex ⟨r + 1, by omega⟩ hm2 ⟨0, by omega⟩
  have hbw : bitWeight b = (2 * r + 2) / 2 + 1 :=
    le_antisymm (hb₀M.bitWeight_eq ▸ hbmin _ hb₀M.fenceASeq) (hlower b hbA)
  have hne := (pair_sum_ge_and_eq b f g fun k ↦ hbA.2 (2 * k.1 + 1) (by omega)).2
    (by rw [hwt b hbA] at hbw; omega)
  exact (mFenceTreeSeq_iff_local ⟨r + 1, by omega⟩ hm2).mpr
    ⟨(hbA.1 (by omega)).1, (hbA.1 (by omega)).2, fun k hk ↦ hbA.2 (2 * k) hk,
      fun k hk ↦ hne ⟨k, by omega⟩⟩

/-- Every `FenceCSeq m` sequence on an even-length fence (`2 ≤ m`) has Hamming weight
`m / 2 + 1`. -/
theorem FenceCSeq.bitWeight_eq_of_even {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m)
    {b : Fin m → Bool} (hb : FenceCSeq m b) : bitWeight b = m / 2 + 1 :=
  ((fenceCSeq_iff_of_even hm_even hm2).mp hb).bitWeight_eq

/-- For even `m ≥ 2`, there are `m / 2` sequences satisfying `FenceCSeq m`. -/
theorem card_fenceCSeq_of_even {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) :
    Fintype.card {b : Fin m → Bool // FenceCSeq m b} = m / 2 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ fenceCSeq_iff_of_even hm_even hm2),
    card_mFenceTreeSeq hm_even hm2]

private lemma bitWeight_rotBits {m : ℕ} (b : Fin m → Bool) :
    bitWeight (rotBits b) = bitWeight b := by
  simp only [bitWeight_eq_sum]
  exact Fintype.sum_equiv ⟨cycNext, cycPrev, cycPrev_cycNext, cycNext_cycPrev⟩ _ _
    fun _ ↦ by rw [rotBits_apply]; rfl

private lemma crownCSeq_rotBits {m : ℕ} {b : Fin m → Bool} :
    CrownCSeq m (rotBits b) ↔ CrownCSeq m b := by
  refine ⟨fun ⟨hA, hm⟩ ↦ ⟨crownASeq_rotBits.mp hA, fun b' hb' ↦ ?_⟩,
    fun ⟨hA, hm⟩ ↦ ⟨crownASeq_rotBits.mpr hA, fun b' hb' ↦ ?_⟩⟩
  · simpa [bitWeight_rotBits] using hm (rotBits b') (crownASeq_rotBits.mpr hb')
  · rw [bitWeight_rotBits]
    have hm' := hm (rotBits.symm b') (crownASeq_rotBits.mp (by simpa using hb'))
    rwa [← bitWeight_rotBits (rotBits.symm b'), rotBits.apply_symm_apply] at hm'

/-- For even `m ≥ 4`, `CrownCSeq m` coincides with `CrownTreeSeq m`. -/
theorem crownCSeq_iff_of_even {m : ℕ} (hm_even : Even m) (hm4 : 4 ≤ m) {b : Fin m → Bool} :
    CrownCSeq m b ↔ CrownTreeSeq m b := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by obtain ⟨k, rfl⟩ := hm_even; omega⟩
  let f : Fin r → Fin (2 * r) := fun k ↦ ⟨2 * k.1, by omega⟩
  let g : Fin r → Fin (2 * r) := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  have horA : ∀ b' : Fin (2 * r) → Bool, CrownASeq (2 * r) b' →
      ∀ k : Fin r, b' (f k) = true ∨ b' (g k) = true := fun b' hb' k ↦ by
    have hx : b' (f k) = true ∨ b' (cycNext (f k)) = true := hb' (f k)
    rwa [show cycNext (f k) = g k from Fin.ext (Nat.mod_eq_of_lt (by dsimp [f]; omega))] at hx
  have hlower : ∀ b' : Fin (2 * r) → Bool, CrownASeq (2 * r) b' → (2 * r) / 2 ≤ bitWeight b' :=
    fun b' hb' ↦ by
      rw [bitWeight_two_mul, show (2 * r) / 2 = r by omega]
      exact (pair_sum_ge_and_eq b' f g (horA b' hb')).1
  have htrue : ∀ b' : Fin (2 * r) → Bool, CrownCSeq (2 * r) b' →
      b' ⟨0, by omega⟩ = true → ∀ i : Fin (2 * r), b' i = decide (Even i.1) := by
    intro b' ⟨hbA, hbmin⟩ hb0
    have hb₀T : CrownTreeSeq (2 * r) (fun i ↦ decide (Even i.1)) := .inl fun _ ↦ rfl
    have hbw : bitWeight b' = r := by
      have := le_antisymm (hb₀T.bitWeight_eq ⟨r, two_mul r⟩ ▸
        hbmin _ (hb₀T.crownASeq ⟨r, two_mul r⟩)) (hlower b' hbA); omega
    have hne := (pair_sum_ge_and_eq b' f g (horA b' hbA)).2
      (by rw [bitWeight_two_mul] at hbw; exact hbw)
    have hev : ∀ k : ℕ, (hk : k < r) →
        b' ⟨2 * k, by omega⟩ = true ∧ b' ⟨2 * k + 1, by omega⟩ = false := fun k hk ↦ by
      induction k with
      | zero => exact ⟨hb0, bool_ne_of_true hb0 (hne ⟨0, hk⟩)⟩
      | succ k ih =>
        obtain ⟨_, hk1⟩ := ih (by omega)
        have hx : b' ⟨2 * k + 1, by omega⟩ = true ∨
            b' (cycNext ⟨2 * k + 1, by omega⟩) = true := hbA ⟨2 * k + 1, by omega⟩
        rw [cycNext_mk_lt (by omega), hk1] at hx
        have hk2 : b' ⟨2 * (k + 1), by omega⟩ = true :=
          (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 * r)) = ⟨2 * (k + 1), by omega⟩) ▸
            hx.resolve_left (by decide)
        exact ⟨hk2, bool_ne_of_true hk2 (hne ⟨k + 1, hk⟩)⟩
    intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [two_mul] using (hev k (by omega)).1
    · simpa using (hev k (by omega)).2
  refine ⟨fun hC ↦ ?_, fun hb ↦
    ⟨hb.crownASeq ⟨r, two_mul r⟩, fun b' hb' ↦ hb.bitWeight_eq ⟨r, two_mul r⟩ ▸ hlower b' hb'⟩⟩
  by_cases hb0 : b ⟨0, by omega⟩ = true
  · exact .inl (htrue b hC hb0)
  · right
    have hx : b ⟨0, by omega⟩ = true ∨ b (cycNext ⟨0, by omega⟩) = true := hC.1 ⟨0, by omega⟩
    have hrot := htrue (rotBits b) (crownCSeq_rotBits.mpr hC)
      (by rw [rotBits_apply]; exact hx.resolve_left hb0)
    intro i; have hri := hrot (cycPrev i)
    rw [rotBits_apply] at hri
    rw [cycNext_cycPrev] at hri
    have hev : Even (cycPrev i).1 ↔ Odd i.1 := by
      have hn := even_cycNext_iff (cycPrev i)
      rw [cycNext_cycPrev] at hn
      rw [← Nat.not_even_iff_odd, iff_not_comm]
      exact hn
    rw [hri, decide_eq_decide]; exact hev

/-- Every `CrownCSeq m` sequence on an even-length crown (`4 ≤ m`) has Hamming weight `m / 2`. -/
theorem CrownCSeq.bitWeight_eq_of_even {m : ℕ} (hm_even : Even m) (hm4 : 4 ≤ m)
    {b : Fin m → Bool} (hb : CrownCSeq m b) : bitWeight b = m / 2 :=
  ((crownCSeq_iff_of_even hm_even hm4).mp hb).bitWeight_eq hm_even

/-- For even `m ≥ 4`, there are `2` sequences satisfying `CrownCSeq m`. -/
theorem card_crownCSeq_of_even {m : ℕ} (hm_even : Even m) (hm4 : 4 ≤ m) :
    Fintype.card {b : Fin m → Bool // CrownCSeq m b} = 2 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ crownCSeq_iff_of_even hm_even hm4),
    card_crownTreeSeq (by omega)]

/-! ### 6. Path and Cycle Graph Matching Bijections -/

/-- Path simple graph on `n` vertices (`i` adjacent to `j` iff `i + 1 = j` or `j + 1 = i`). -/
abbrev pathSimpleGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.pathGraph n

/-- Cycle simple graph on `m` vertices (`m ≥ 2` standard cyclic adjacency, `⊥` for `m ≤ 1`). -/
abbrev cycleSimpleGraph (m : ℕ) : SimpleGraph (Fin m) := SimpleGraph.cycleGraph m

private lemma isMatching_le_iff {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) : M₁ ≤ M₂ ↔ ∀ u v : V, M₁.Adj u v → M₂.Adj u v :=
  ⟨fun h _ _ huv ↦ h.2 huv, fun hadj ↦ ⟨fun v hv ↦ by
    obtain ⟨w, hvw, -⟩ := h₁ hv; exact M₂.edge_vert (hadj v w hvw), fun _ _ huv ↦ hadj _ _ huv⟩⟩

private lemma isMatching_ext {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching)
    (hadj : ∀ u v : V, M₁.Adj u v ↔ M₂.Adj u v) : M₁ = M₂ :=
  le_antisymm ((isMatching_le_iff h₁).mpr fun u v h ↦ (hadj u v).mp h)
    ((isMatching_le_iff h₂).mpr fun u v h ↦ (hadj u v).mpr h)

private def minimalEquivMaximalOfOrderRev {α β : Type*} [PartialOrder α] [PartialOrder β]
    {P : α → Prop} {Q : β → Prop} (e : {x : α // P x} ≃ {y : β // Q y})
    (hle : ∀ x₁ x₂ : {x : α // P x}, (e x₁).1 ≤ (e x₂).1 ↔ x₂.1 ≤ x₁.1) :
    {x : α // Minimal P x} ≃ {y : β // Maximal Q y} := by
  have hiff : ∀ x : {x : α // P x}, Minimal P x.1 ↔ Maximal Q (e x).1 := fun x ↦ by
    rw [minimal_iff, maximal_iff]
    refine ⟨fun ⟨_, hmin⟩ ↦ ⟨(e x).2, fun y hy hxy ↦ ?_⟩,
      fun ⟨_, hmax⟩ ↦ ⟨x.2, fun x' hx' hxx' ↦ ?_⟩⟩
    · have hres := hmin (e.symm ⟨y, hy⟩).2 ((hle x (e.symm ⟨y, hy⟩)).mp (by simpa using hxy))
      exact (congrArg (fun z : {y : β // Q y} ↦ z.1)
        ((e.apply_symm_apply ⟨y, hy⟩).symm.trans (congrArg e (Subtype.ext hres.symm)))).symm
    · exact congrArg Subtype.val
        (e.injective (Subtype.ext (hmax (e ⟨x', hx'⟩).2 ((hle x ⟨x', hx'⟩).mpr hxx'))))
  exact
    { toFun := fun x ↦ ⟨(e ⟨x.1, x.2.prop⟩).1, (hiff ⟨x.1, x.2.prop⟩).mp x.2⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, y.2.prop⟩).1,
        (hiff (e.symm ⟨y.1, y.2.prop⟩)).mpr (by simpa using y.2)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }

private noncomputable def edgeBit {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) (u v : V) :
    Bool := by classical exact decide (M.Adj u v)
private lemma edgeBit_eq_true {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v : V} :
    edgeBit M u v = true ↔ M.Adj u v := by classical simp [edgeBit]
private lemma edgeBit_eq_false {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v : V} :
    edgeBit M u v = false ↔ ¬ M.Adj u v := by classical simp [edgeBit]
private lemma edgeBit_symm {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) (u v : V) :
    edgeBit M u v = edgeBit M v u := by classical simp [edgeBit, M.adj_comm]

private def subgraphOfStepBits {V : Type*} (G : SimpleGraph V) (stepAdj : V → V → Prop)
    (hsym : ∀ u v, stepAdj u v → stepAdj v u) (hsub : ∀ u v, stepAdj u v → G.Adj u v) :
    G.Subgraph where
  verts := {v | ∃ w, stepAdj v w}
  Adj := stepAdj
  adj_sub h := hsub _ _ h
  edge_vert {_ w} h := ⟨w, h⟩
  symm := ⟨hsym⟩

private def pathMatchAdj {m : ℕ} (b : Fin m → Bool) (u v : Fin (m - 1)) : Prop :=
  (pathSimpleGraph (m - 1)).Adj u v ∧
    b ⟨max u.1 v.1, lt_of_lt_of_le (max_lt u.2 v.2) (Nat.sub_le m 1)⟩ = false

private lemma pathMatchAdj_symm {m : ℕ} {b : Fin m → Bool} {u v : Fin (m - 1)}
    (h : pathMatchAdj b u v) : pathMatchAdj b v u :=
  ⟨h.1.symm, by
    rw [show (⟨max v.1 u.1, lt_of_lt_of_le (max_lt v.2 u.2) (Nat.sub_le m 1)⟩ : Fin m) =
      ⟨max u.1 v.1, lt_of_lt_of_le (max_lt u.2 v.2) (Nat.sub_le m 1)⟩ from
      Fin.ext (Nat.max_comm v.1 u.1)]
    exact h.2⟩

private lemma pathMatchAdj_pred {m : ℕ} (b : Fin m → Bool) {j : ℕ} (h1 : 1 ≤ j) (hj : j < m - 1) :
    pathMatchAdj b ⟨j - 1, by omega⟩ ⟨j, hj⟩ ↔ b ⟨j, by omega⟩ = false := by
  have hadj : (pathSimpleGraph (m - 1)).Adj ⟨j - 1, by omega⟩ ⟨j, hj⟩ :=
    SimpleGraph.pathGraph_adj.mpr (.inl (by dsimp; omega))
  simp [pathMatchAdj, hadj]

private lemma isMatching_of_pathASeq {m : ℕ} (_hm : 3 ≤ m) {b : Fin m → Bool}
    (hb : FenceASeq m b) :
    (subgraphOfStepBits (pathSimpleGraph (m - 1)) (pathMatchAdj b)
      (fun _ _ ↦ pathMatchAdj_symm) (fun _ _ h ↦ h.1)).IsMatching := by
  intro v ⟨w, hvw⟩; refine ⟨w, hvw, fun y hy ↦ by_contra fun hne ↦ ?_⟩
  have hval_ne : y.1 ≠ w.1 := fun h ↦ hne (Fin.ext h)
  rcases SimpleGraph.pathGraph_adj.mp hvw.1 with h1 | h1 <;>
    rcases SimpleGraph.pathGraph_adj.mp hy.1 with h2 | h2
  · omega
  · have hb1 : b ⟨v.1 + 1, by omega⟩ = false :=
      (Fin.ext (by dsimp; omega) : (⟨max v.1 w.1, _⟩ : Fin m) = ⟨v.1 + 1, by omega⟩) ▸ hvw.2
    have hb0 : b ⟨v.1, by omega⟩ = false :=
      (Fin.ext (by dsimp; omega) : (⟨max v.1 y.1, _⟩ : Fin m) = ⟨v.1, by omega⟩) ▸ hy.2
    rcases hb.2 v.1 (by omega) with hc | hc <;> simp_all
  · have hb0 : b ⟨v.1, by omega⟩ = false :=
      (Fin.ext (by dsimp; omega) : (⟨max v.1 w.1, _⟩ : Fin m) = ⟨v.1, by omega⟩) ▸ hvw.2
    have hb1 : b ⟨v.1 + 1, by omega⟩ = false :=
      (Fin.ext (by dsimp; omega) : (⟨max v.1 y.1, _⟩ : Fin m) = ⟨v.1 + 1, by omega⟩) ▸ hy.2
    rcases hb.2 v.1 (by omega) with hc | hc <;> simp_all
  · omega

private noncomputable def fenceSeqOfPathMatching {m : ℕ} (hm : 3 ≤ m)
    (M : {M : (pathSimpleGraph (m - 1)).Subgraph // M.IsMatching}) :
    {b : Fin m → Bool // FenceASeq m b} :=
  ⟨fun j ↦ if h : 1 ≤ j.1 ∧ j.1 < m - 1 then
      !(edgeBit M.1 ⟨j.1 - 1, by omega⟩ ⟨j.1, by omega⟩) else true, by
    refine ⟨fun _ ↦ ⟨by simp, by simp⟩, fun i hi ↦ ?_⟩
    by_cases hi0 : i = 0; · subst hi0; exact .inl (by simp)
    by_cases hil : i + 1 = m - 1; · exact .inr (by simp [hil])
    have h1 : 1 ≤ i ∧ i < m - 1 := by omega
    have h2 : 1 ≤ i + 1 ∧ i + 1 < m - 1 := by omega
    dsimp only; rw [dite_eq_left h1, dite_eq_left h2]
    by_contra hnot; obtain ⟨hn1, hn2⟩ := not_or.mp hnot
    have ha1 := edgeBit_eq_true.mp (by simpa using hn1)
    have ha2 := edgeBit_eq_true.mp (by simpa using hn2)
    have hval := congrArg Fin.val (M.2.eq_of_adj_left ha1.symm ha2); dsimp at hval; omega⟩

/-- Order-reversing bijection between `FenceASeq m` (`3 ≤ m`) and matchings of the `(m - 2)`-edge
path graph `pathSimpleGraph (m - 1)` mapping `b` to its unselected non-terminal edges. -/
noncomputable def fenceASeqEquivPathMatching {m : ℕ} (hm : 3 ≤ m) :
    {b : Fin m → Bool // FenceASeq m b} ≃
      {M : (pathSimpleGraph (m - 1)).Subgraph // M.IsMatching} where
  toFun b := ⟨_, isMatching_of_pathASeq hm b.2⟩
  invFun := fenceSeqOfPathMatching hm
  left_inv b := by
    ext ⟨j, hj⟩; dsimp [fenceSeqOfPathMatching, subgraphOfStepBits]
    by_cases hmid : 1 ≤ j ∧ j < m - 1
    · rw [dite_eq_left hmid]; cases hbj : b.1 ⟨j, hj⟩
      · rw [edgeBit_eq_true.mpr ((pathMatchAdj_pred b.1 hmid.1 hmid.2).mpr hbj)]; rfl
      · rw [edgeBit_eq_false.mpr
          ((pathMatchAdj_pred b.1 hmid.1 hmid.2).not.mpr (by simp [hbj]))]; rfl
    · rw [dite_eq_right hmid]
      rcases (show j = 0 ∨ j = m - 1 by omega) with rfl | rfl
      exacts [(b.2.1 (by omega)).1.symm, (b.2.1 (by omega)).2.symm]
  right_inv M := by
    ext1
    refine isMatching_ext (isMatching_of_pathASeq hm (fenceSeqOfPathMatching hm M).2) M.2
      fun u v ↦ ?_
    dsimp [subgraphOfStepBits, pathMatchAdj, fenceSeqOfPathMatching]
    by_cases huv : (pathSimpleGraph (m - 1)).Adj u v
    · simp only [huv, true_and]
      have hmid : 1 ≤ max u.1 v.1 ∧ max u.1 v.1 < m - 1 := by
        rcases SimpleGraph.pathGraph_adj.mp huv with h1 | h2 <;> omega
      rw [dite_eq_left hmid]
      rcases SimpleGraph.pathGraph_adj.mp huv with h1 | h2
      · rw [show (⟨max u.1 v.1 - 1, by omega⟩ : Fin (m - 1)) = u from Fin.ext (by dsimp; omega),
          show (⟨max u.1 v.1, by omega⟩ : Fin (m - 1)) = v from Fin.ext (by dsimp; omega)]
        simp [edgeBit_eq_true]
      · rw [show (⟨max u.1 v.1 - 1, by omega⟩ : Fin (m - 1)) = v from Fin.ext (by dsimp; omega),
          show (⟨max u.1 v.1, by omega⟩ : Fin (m - 1)) = u from Fin.ext (by dsimp; omega),
          edgeBit_symm]; simp [edgeBit_eq_true]
    · exact ⟨fun h ↦ (huv h.1).elim, fun h ↦ (huv (M.1.adj_sub h)).elim⟩

/-- `fenceASeqEquivPathMatching` reverses the subgraph / pointwise order. -/
theorem fenceASeqEquivPathMatching_le_iff {m : ℕ} (hm : 3 ≤ m)
    (b₁ b₂ : {b : Fin m → Bool // FenceASeq m b}) :
    (fenceASeqEquivPathMatching hm b₁).1 ≤ (fenceASeqEquivPathMatching hm b₂).1 ↔
      b₂.1 ≤ b₁.1 := by
  rw [isMatching_le_iff (fenceASeqEquivPathMatching hm b₁).2, le_bool_fun_iff]
  refine ⟨fun h ⟨j, hj⟩ hbj ↦ ?_, fun h u v ⟨huv, hb1f⟩ ↦
    ⟨huv, Bool.eq_false_iff.mpr fun hb2t ↦ by rw [h _ hb2t] at hb1f; cases hb1f⟩⟩
  rcases (show j = 0 ∨ j = m - 1 ∨ (1 ≤ j ∧ j < m - 1) by omega) with rfl | rfl | hmid
  · exact (b₁.2.1 (by omega)).1
  · exact (b₁.2.1 (by omega)).2
  · by_contra hnb1
    have h2 := (pathMatchAdj_pred b₂.1 hmid.1 hmid.2).mp
      (h _ _ ((pathMatchAdj_pred b₁.1 hmid.1 hmid.2).mpr (Bool.eq_false_iff.mpr hnb1)))
    rw [hbj] at h2; cases h2

/-- Bijection between `FenceBSeq m` (`3 ≤ m`) and maximal matchings of
`pathSimpleGraph (m - 1)`. -/
noncomputable def fenceBSeqEquivMaximalPathMatching {m : ℕ} (hm : 3 ≤ m) :
    {b : Fin m → Bool // FenceBSeq m b} ≃
      {M : (pathSimpleGraph (m - 1)).Subgraph // Maximal Subgraph.IsMatching M} :=
  (Equiv.subtypeEquivRight fun b ↦ (fenceBSeq_def m b).to_iff).trans
    (minimalEquivMaximalOfOrderRev (fenceASeqEquivPathMatching hm)
      (fenceASeqEquivPathMatching_le_iff hm))

private lemma cycleGraph_adj_iff_succ_mod {m : ℕ} (hm : 2 ≤ m) (u v : Fin m) :
    (cycleSimpleGraph m).Adj u v ↔ v.1 = (u.1 + 1) % m ∨ u.1 = (v.1 + 1) % m := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin m, (a - b).1 = 1 ↔ a.1 = (b.1 + 1) % m := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    rw [Fin.sub_def]; dsimp
    by_cases hbm : b + 1 < m
    · rw [Nat.mod_eq_of_lt hbm]
      by_cases hab : b ≤ a
      · rw [show m - b + a = (a - b) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hb_eq : b = m - 1 := by omega
      subst hb_eq
      rw [show m - 1 + 1 = m by omega, Nat.mod_self, show m - (m - 1) = 1 by omega]
      by_cases ha0 : a = 0
      · subst ha0; simp [Nat.mod_eq_of_lt hm]
      · by_cases ham : a + 1 = m
        · rw [show 1 + a = m by omega, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub, hsub, or_comm]

private def cycMatchAdj {m : ℕ} (b : Fin m → Bool) (u v : Fin m) : Prop :=
  (v.1 = (u.1 + 1) % m ∧ b u = false) ∨ (u.1 = (v.1 + 1) % m ∧ b v = false)

private lemma cycMatchAdj_next {m : ℕ} (hm : 3 ≤ m) (b : Fin m → Bool) (i : Fin m) :
    cycMatchAdj b i (cycNext i) ↔ b i = false := by
  have hnot : i.1 ≠ ((i.1 + 1) % m + 1) % m := fun h ↦
    cycNext_cycNext_ne_self hm i (Fin.ext (by rw [cycNext_apply]; dsimp; exact h.symm))
  exact ⟨fun h ↦ h.elim And.right fun ⟨heq, _⟩ ↦ (hnot heq).elim, fun hb ↦ .inl ⟨rfl, hb⟩⟩

private lemma isMatching_of_crownASeq {m : ℕ} (_hm : 3 ≤ m) {b : Fin m → Bool}
    (hb : CrownASeq m b) :
    (subgraphOfStepBits (cycleSimpleGraph m) (cycMatchAdj b) (fun _ _ h ↦ h.symm)
      (fun u v h ↦ (cycleGraph_adj_iff_succ_mod (by omega) u v).mpr
        (h.imp And.left And.left))).IsMatching := by
  intro v ⟨w, hvw⟩; refine ⟨w, hvw, fun y hy ↦ by_contra fun hne ↦ ?_⟩
  have hval_ne : y.1 ≠ w.1 := fun h ↦ hne (Fin.ext h)
  rcases hvw with ⟨hw1, hbv⟩ | ⟨hw2, hbw⟩ <;> rcases hy with ⟨hy1, hbv'⟩ | ⟨hy2, hby⟩
  · omega
  · have h2 : b v = true := (show cycNext y = v from Fin.ext hy2.symm) ▸
      (hb y).resolve_left (by simp [hby])
    rw [hbv] at h2; cases h2
  · have h2 : b v = true := (show cycNext w = v from Fin.ext hw2.symm) ▸
      (hb w).resolve_left (by simp [hbw])
    rw [hbv'] at h2; cases h2
  · have : cycNext y = cycNext w := Fin.ext (hy2.symm.trans hw2)
    exact hne (by rw [← cycPrev_cycNext y, this, cycPrev_cycNext])

private noncomputable def crownSeqOfCycleMatching {m : ℕ} (hm : 3 ≤ m)
    (M : {M : (cycleSimpleGraph m).Subgraph // M.IsMatching}) :
    {b : Fin m → Bool // CrownASeq m b} :=
  ⟨fun i ↦ !(edgeBit M.1 i (cycNext i)), fun i ↦ by
    by_cases h1 : M.1.Adj i (cycNext i)
    · right
      have hn2 : ¬ M.1.Adj (cycNext i) (cycNext (cycNext i)) := fun h2 ↦
        cycNext_cycNext_ne_self hm i (M.2.eq_of_adj_left h1.symm h2).symm
      change !(edgeBit M.1 (cycNext i) (cycNext (cycNext i))) = true
      rw [edgeBit_eq_false.mpr hn2]; rfl
    · left; change !(edgeBit M.1 i (cycNext i)) = true; rw [edgeBit_eq_false.mpr h1]; rfl⟩

private noncomputable def crownASeqEquivCycleMatchingOfThreeLe {m : ℕ} (hm : 3 ≤ m) :
    {b : Fin m → Bool // CrownASeq m b} ≃
      {M : (cycleSimpleGraph m).Subgraph // M.IsMatching} where
  toFun b := ⟨_, isMatching_of_crownASeq hm b.2⟩
  invFun := crownSeqOfCycleMatching hm
  left_inv b := by
    ext i; dsimp [crownSeqOfCycleMatching, subgraphOfStepBits]
    cases hbi : b.1 i
    · rw [edgeBit_eq_true.mpr ((cycMatchAdj_next hm b.1 i).mpr hbi)]; rfl
    · rw [edgeBit_eq_false.mpr ((cycMatchAdj_next hm b.1 i).not.mpr (by simp [hbi]))]; rfl
  right_inv M := by
    ext1
    refine isMatching_ext (isMatching_of_crownASeq hm (crownSeqOfCycleMatching hm M).2) M.2
      fun u v ↦ ?_
    dsimp [subgraphOfStepBits, crownSeqOfCycleMatching]
    by_cases huv : (cycleSimpleGraph m).Adj u v
    · rcases (cycleGraph_adj_iff_succ_mod (by omega) u v).mp huv with h1 | h2
      · obtain rfl : v = cycNext u := Fin.ext h1
        rw [cycMatchAdj_next hm]; simp [edgeBit_eq_true]
      · obtain rfl : u = cycNext v := Fin.ext h2
        have hcomm : cycMatchAdj (crownSeqOfCycleMatching hm M).1 (cycNext v) v ↔
            cycMatchAdj (crownSeqOfCycleMatching hm M).1 v (cycNext v) := Or.comm
        change cycMatchAdj (crownSeqOfCycleMatching hm M).1 (cycNext v) v ↔ _
        rw [hcomm, cycMatchAdj_next hm, M.1.adj_comm]
        simp [crownSeqOfCycleMatching, edgeBit_eq_true]
    · exact ⟨fun h ↦ (huv ((cycleGraph_adj_iff_succ_mod (by omega) u v).mpr
        (h.imp And.left And.left))).elim, fun h ↦ (huv (M.1.adj_sub h)).elim⟩

private lemma crownASeqEquivCycleMatchingOfThreeLe_le_iff {m : ℕ} (hm : 3 ≤ m)
    (b₁ b₂ : {b : Fin m → Bool // CrownASeq m b}) :
    (crownASeqEquivCycleMatchingOfThreeLe hm b₁).1 ≤
      (crownASeqEquivCycleMatchingOfThreeLe hm b₂).1 ↔ b₂.1 ≤ b₁.1 := by
  rw [isMatching_le_iff (crownASeqEquivCycleMatchingOfThreeLe hm b₁).2, le_bool_fun_iff]
  refine ⟨fun h i hbi ↦ ?_, fun h u v huv ↦ ?_⟩
  · by_contra hnb1
    have h2 := (cycMatchAdj_next hm b₂.1 i).mp
      (h i _ ((cycMatchAdj_next hm b₁.1 i).mpr (Bool.eq_false_iff.mpr hnb1)))
    rw [hbi] at h2; cases h2
  · rcases huv with ⟨h1, hb1⟩ | ⟨h2, hb1⟩
    · exact .inl ⟨h1, Bool.eq_false_iff.mpr fun hb2 ↦ by rw [h _ hb2] at hb1; cases hb1⟩
    · exact .inr ⟨h2, Bool.eq_false_iff.mpr fun hb2 ↦ by rw [h _ hb2] at hb1; cases hb1⟩

/-- Order-reversing bijection between `CrownASeq m` (`4 ≤ m`) and matchings of the `m`-edge cycle
graph `cycleSimpleGraph m` mapping `b` to its unselected edges. -/
noncomputable def crownASeqEquivCycleMatching {m : ℕ} (hm : 4 ≤ m) :
    {b : Fin m → Bool // CrownASeq m b} ≃
      {M : (cycleSimpleGraph m).Subgraph // M.IsMatching} :=
  crownASeqEquivCycleMatchingOfThreeLe (by omega)

/-- `crownASeqEquivCycleMatching` reverses the subgraph / pointwise order. -/
theorem crownASeqEquivCycleMatching_le_iff {m : ℕ} (hm : 4 ≤ m)
    (b₁ b₂ : {b : Fin m → Bool // CrownASeq m b}) :
    (crownASeqEquivCycleMatching hm b₁).1 ≤ (crownASeqEquivCycleMatching hm b₂).1 ↔
      b₂.1 ≤ b₁.1 :=
  crownASeqEquivCycleMatchingOfThreeLe_le_iff (by omega) b₁ b₂

/-- Bijection between `CrownBSeq m` (`4 ≤ m`) and maximal matchings of `cycleSimpleGraph m`. -/
noncomputable def crownBSeqEquivMaximalCycleMatching {m : ℕ} (hm : 4 ≤ m) :
    {b : Fin m → Bool // CrownBSeq m b} ≃
      {M : (cycleSimpleGraph m).Subgraph // Maximal Subgraph.IsMatching M} :=
  (Equiv.subtypeEquivRight fun b ↦ (crownBSeq_def m b).to_iff).trans
    (minimalEquivMaximalOfOrderRev (crownASeqEquivCycleMatching hm)
      (crownASeqEquivCycleMatching_le_iff hm))

private lemma pathGraph_one_isMatching_eq_bot (M : (pathSimpleGraph 1).Subgraph)
    (hM : M.IsMatching) : M = ⊥ :=
  isMatching_ext hM (fun _ hv ↦ hv.elim) fun u v ↦ by
    obtain rfl : u = v := Subsingleton.elim u v
    exact ⟨fun h ↦ (M.loopless.irrefl u h).elim, False.elim⟩

/-- The number of matchings in the `ℓ`-edge path graph `pathSimpleGraph (ℓ + 1)` equals
`Nat.fib (ℓ + 2)` (Farrell 1986). -/
theorem card_pathGraph_isMatching (ℓ : ℕ) :
    Nat.card {M : (pathSimpleGraph (ℓ + 1)).Subgraph // M.IsMatching} = Nat.fib (ℓ + 2) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · have : Unique {M : (pathSimpleGraph 1).Subgraph // M.IsMatching} :=
      ⟨⟨⊥, fun _ hv ↦ hv.elim⟩, fun ⟨M, hM⟩ ↦ Subtype.ext (pathGraph_one_isMatching_eq_bot M hM)⟩
    simp
  · have h := Nat.card_congr (fenceASeqEquivPathMatching (m := ℓ + 2) (by omega))
    rw [show ℓ + 2 - 1 = ℓ + 1 by omega, Nat.card_eq_fintype_card, card_fenceASeq (by omega)] at h
    exact h.symm

/-- The number of matchings in the `ℓ`-edge cycle graph `cycleSimpleGraph ℓ` (`3 ≤ ℓ`)
equals `Nat.lucas ℓ` (Farrell 1986). -/
theorem card_cycleGraph_isMatching {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Nat.card {M : (cycleSimpleGraph ℓ).Subgraph // M.IsMatching} = Nat.lucas ℓ := by
  rw [← Nat.card_congr (crownASeqEquivCycleMatchingOfThreeLe hℓ),
    Nat.card_eq_fintype_card, card_crownASeq hℓ]

/-- The number of maximal matchings in the `ℓ`-edge path graph `pathSimpleGraph (ℓ + 1)`
equals `padovanSeq (ℓ + 2)` (Došlić–Zubac 2016). -/
theorem card_pathGraph_maximal_isMatching (ℓ : ℕ) :
    Nat.card {M : (pathSimpleGraph (ℓ + 1)).Subgraph // Maximal Subgraph.IsMatching M} =
      padovanSeq (ℓ + 2) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · have hbot : Subgraph.IsMatching (⊥ : (pathSimpleGraph 1).Subgraph) := fun _ hv ↦ hv.elim
    have : Unique {M : (pathSimpleGraph 1).Subgraph // Maximal Subgraph.IsMatching M} :=
      ⟨⟨⊥, ⟨hbot, fun M hM _ ↦ (pathGraph_one_isMatching_eq_bot M hM).le⟩⟩,
        fun ⟨M, hM⟩ ↦ Subtype.ext (pathGraph_one_isMatching_eq_bot M hM.prop)⟩
    simp [padovanSeq_two]
  · have h := Nat.card_congr (fenceBSeqEquivMaximalPathMatching (m := ℓ + 2) (by omega))
    rw [show ℓ + 2 - 1 = ℓ + 1 by omega, Nat.card_eq_fintype_card, card_fenceBSeq (by omega)] at h
    exact h.symm

/-- The number of maximal matchings in the `ℓ`-edge cycle graph `cycleSimpleGraph ℓ`
(`3 ≤ ℓ`) equals `Nat.perrin ℓ` (Došlić–Zubac 2016). -/
theorem card_cycleGraph_maximal_isMatching {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Nat.card {M : (cycleSimpleGraph ℓ).Subgraph // Maximal Subgraph.IsMatching M} =
      Nat.perrin ℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ4
  · have e3 : {b : Fin 3 → Bool // CrownBSeq 3 b} ≃
        {M : (cycleSimpleGraph 3).Subgraph // Maximal Subgraph.IsMatching M} :=
      (Equiv.subtypeEquivRight fun b ↦ (crownBSeq_def 3 b).to_iff).trans
        (minimalEquivMaximalOfOrderRev (crownASeqEquivCycleMatchingOfThreeLe (m := 3) le_rfl)
          (crownASeqEquivCycleMatchingOfThreeLe_le_iff (m := 3) le_rfl))
    rw [← Nat.card_congr e3, Nat.card_eq_fintype_card]
    let f : Fin 3 → {b : Fin 3 → Bool // CrownBSeq 3 b} := fun k ↦
      ⟨fun i ↦ decide (i ≠ k), (crownBSeq_iff_of_three_le le_rfl).mpr
        ⟨fun i ↦ by fin_cases k <;> fin_cases i <;> decide,
          fun i ↦ by fin_cases k <;> fin_cases i <;> decide⟩⟩
    have hbij : Bijective f := by
      refine ⟨fun k₁ k₂ h ↦ by simpa [f] using congrFun (Subtype.mk.inj h) k₁, fun ⟨b, hb⟩ ↦ ?_⟩
      obtain ⟨hA, hno⟩ := (crownBSeq_iff_of_three_le le_rfl).mp hb
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, b k = false := by
        by_contra hall; push Not at hall
        exact hno 0 ⟨Bool.eq_true_of_not_eq_false (hall 0),
          Bool.eq_true_of_not_eq_false (hall 1), Bool.eq_true_of_not_eq_false (hall 2)⟩
      refine ⟨k, Subtype.ext <| funext fun i ↦ ?_⟩
      by_cases hik : i = k
      · subst hik; simpa [f] using hk.symm
      · have hi_t : b i = true := by
          have hk0 := hA k; have hi0 := hA i
          fin_cases k <;> fin_cases i <;> simp_all
        simpa [f, hik] using hi_t.symm
    simpa [Nat.perrin_three] using (Fintype.card_of_bijective hbij).symm
  · rw [← Nat.card_congr (crownBSeqEquivMaximalCycleMatching (m := ℓ) (by omega)),
      Nat.card_eq_fintype_card, card_crownBSeq (by omega)]

end Papers.arxiv_2505_11947
