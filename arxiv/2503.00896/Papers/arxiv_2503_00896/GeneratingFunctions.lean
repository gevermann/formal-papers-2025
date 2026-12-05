

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2503_00896.Characterization

/-!
# Recurrence Relations and Generating Functions for $\mathcal{DS}(t)$ (`arXiv:2503.00896`)

Lean 4 formalization of Section 2 of Huan Xiong and Lihong Yang,
*A Self-Conjugate Partition Analog of $(t, t + 1)$-Core Partitions with Distinct Parts*
(`main.tex`, lines 208–231 and 409–617):
the bijections $\psi_t, \phi_t$, coupled recurrences for $f(t), g(t), h(t)$, and their rational
ordinary generating functions in $R\llbracket X \rrbracket$, $K\llbracket X \rrbracket$, and
`PowerSeries.WithPiTopology`.

## Main declarations

- `YoungDiagram.dsOmegaSets`, `YoungDiagram.dsOneSets`, `YoungDiagram.dsOmegaPrimeSets`,
  `YoungDiagram.dsPsiHookEquiv`, `YoungDiagram.dsPhiHookEquiv`,
  `YoungDiagram.witness_dsPsiHookEquiv_eight`, `YoungDiagram.witness_dsPhiHookEquiv_ten`
- `Nat.Partition.dsOmega`, `Nat.Partition.dsOne`, `Nat.Partition.dsOmegaPrime`,
  `Nat.Partition.dsPsiEquiv`, `Nat.Partition.dsPhiEquiv`
- `Nat.Partition.dsCount_recurrence`, `Nat.Partition.dsHookCountSum_recurrence`,
  `Nat.Partition.dsSizeSum_le_two_mul_dsHookCountSum`, `Nat.Partition.dsSizeSum_recurrence_add`,
  `Nat.Partition.dsSizeSum_recurrence_int`, `Nat.Partition.dsSizeSum_recurrence`
- `Nat.Partition.dsCountInt`, `Nat.Partition.dsHookCountSumInt`, `Nat.Partition.dsSizeSumInt`,
  `PowerSeries.dsCountSeries`, `PowerSeries.dsHookCountSumSeries`, `PowerSeries.dsSizeSumSeries`,
  `PowerSeries.mul_*`, `PowerSeries.sq_mul_dsHookCountSumSeries`, `PowerSeries.*Series_eq*`,
  `PowerSeries.hasSum_monomial_*`

## Source correspondence

- Case 1 (`Fig. \ref{fig:md1}`): `YoungDiagram.dsOmegaSets`, `YoungDiagram.dsPsiHookEquiv`,
  `Nat.Partition.dsOmega`, `Nat.Partition.dsPsiEquiv`, `YoungDiagram.witness_dsPsiHookEquiv_eight`.
- Case 2 (`Fig. \ref{fig:md2}`): `YoungDiagram.dsOneSets`, `YoungDiagram.dsOmegaPrimeSets`,
  `YoungDiagram.dsPhiHookEquiv`, `Nat.Partition.dsOne`, `Nat.Partition.dsOmegaPrime`,
  `Nat.Partition.dsPhiEquiv`, `YoungDiagram.witness_dsPhiHookEquiv_ten`.
- `Lemma \ref{lrec1}` (`\eqref{eq1}`–`\eqref{eq3}`): `Nat.Partition.dsCount_recurrence`,
  `Nat.Partition.dsHookCountSum_recurrence`, `Nat.Partition.dsSizeSum_recurrence*`.
- `Theorem \ref{gen1}` (`\eqref{egen1}`–`\eqref{egen3}`, `\eqref{geq}`, `\eqref{heq}`):
  `PowerSeries.mul_*`, `PowerSeries.*Series_eq*`, `PowerSeries.hasSum_monomial_*`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_00896

namespace YoungDiagram
open _root_.YoungDiagram

/-! ### Hook-Set Decomposition $\Omega(t)$, $\Omega'(t)$ and Bijections $\psi_t, \phi_t$ -/

/-- Hook sets in `dsHookSets t` not containing `1`. -/
def dsOmegaSets (t : ℕ) : Finset (Finset ℕ) := (dsHookSets t).filter fun S ↦ 1 ∉ S
theorem dsOmegaSets_def (t : ℕ) : dsOmegaSets t = (dsHookSets t).filter fun S ↦ 1 ∉ S := rfl
theorem mem_dsOmegaSets_iff_mem_dsHookSets {t : ℕ} {S : Finset ℕ} :
    S ∈ dsOmegaSets t ↔ S ∈ dsHookSets t ∧ 1 ∉ S := by simp [dsOmegaSets_def]
@[simp, grind =] theorem mem_dsOmegaSets_iff {t : ℕ} {S : Finset ℕ} :
    S ∈ dsOmegaSets t ↔ IsDSHookSet t S ∧ 1 ∉ S := by
  rw [mem_dsOmegaSets_iff_mem_dsHookSets, mem_dsHookSets_iff]
/-- Hook sets in `dsHookSets t` containing `1`. -/
def dsOneSets (t : ℕ) : Finset (Finset ℕ) := (dsHookSets t).filter fun S ↦ 1 ∈ S
theorem dsOneSets_def (t : ℕ) : dsOneSets t = (dsHookSets t).filter fun S ↦ 1 ∈ S := rfl
theorem mem_dsOneSets_iff_mem_dsHookSets {t : ℕ} {S : Finset ℕ} :
    S ∈ dsOneSets t ↔ S ∈ dsHookSets t ∧ 1 ∈ S := by simp [dsOneSets_def]
@[simp, grind =] theorem mem_dsOneSets_iff {t : ℕ} {S : Finset ℕ} :
    S ∈ dsOneSets t ↔ IsDSHookSet t S ∧ 1 ∈ S := by
  rw [mem_dsOneSets_iff_mem_dsHookSets, mem_dsHookSets_iff]
/-- Partition of `dsHookSets t` into `dsOmegaSets t` and `dsOneSets t`. -/
theorem dsHookSets_eq_dsOmegaSets_union_dsOneSets (t : ℕ) :
    dsHookSets t = dsOmegaSets t ∪ dsOneSets t := by
  ext S; simp only [Finset.mem_union, mem_dsOmegaSets_iff, mem_dsOneSets_iff, mem_dsHookSets_iff]
  tauto
/-- `dsOmegaSets t` and `dsOneSets t` are disjoint. -/
theorem disjoint_dsOmegaSets_dsOneSets (t : ℕ) : Disjoint (dsOmegaSets t) (dsOneSets t) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_dsOmegaSets_iff.mp h1).2 (mem_dsOneSets_iff.mp h2).2
/-- Elements of sets in `dsOmegaSets t` are odd. -/
theorem odd_of_mem_dsOmegaSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsOmegaSets t)
    {h : ℕ} (hh : h ∈ S) : Odd h := odd_of_mem_isDSHookSet (mem_dsOmegaSets_iff.mp hS).1 hh
/-- Elements of sets in `dsOneSets t` are odd. -/
theorem odd_of_mem_dsOneSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsOneSets t)
    {h : ℕ} (hh : h ∈ S) : Odd h := odd_of_mem_isDSHookSet (mem_dsOneSets_iff.mp hS).1 hh
/-- Hook sets obtained by erasing `1` from each member of `dsOneSets t`. -/
def dsOmegaPrimeSets (t : ℕ) : Finset (Finset ℕ) := (dsOneSets t).image fun S ↦ S.erase 1
theorem dsOmegaPrimeSets_def (t : ℕ) :
    dsOmegaPrimeSets t = (dsOneSets t).image fun S ↦ S.erase 1 := rfl
@[simp, grind =] theorem mem_dsOmegaPrimeSets_iff {t : ℕ} {S' : Finset ℕ} :
    S' ∈ dsOmegaPrimeSets t ↔ 1 ∉ S' ∧ IsDSHookSet t (insert 1 S') := by
  rw [dsOmegaPrimeSets_def, Finset.mem_image]
  refine ⟨fun ⟨S, hS, h⟩ ↦ ?_, fun ⟨h1, hDS⟩ ↦ ⟨insert 1 S',
    mem_dsOneSets_iff.mpr ⟨hDS, Finset.mem_insert_self 1 S'⟩, Finset.erase_insert h1⟩⟩
  obtain ⟨hDS, h1⟩ := mem_dsOneSets_iff.mp hS
  rw [← h]; exact ⟨Finset.notMem_erase 1 S, by rwa [Finset.insert_erase h1]⟩
/-- Elements of sets in `dsOmegaPrimeSets t` are odd. -/
theorem odd_of_mem_dsOmegaPrimeSets {t : ℕ} {S' : Finset ℕ} (hS' : S' ∈ dsOmegaPrimeSets t)
    {h : ℕ} (hh : h ∈ S') : Odd h :=
  odd_of_mem_isDSHookSet (mem_dsOmegaPrimeSets_iff.mp hS').2 (Finset.mem_insert_of_mem hh)
/-- Injectivity of `Finset.erase · 1` on `dsOneSets t`. -/
theorem injOn_erase_one_dsOneSets (t : ℕ) :
    Set.InjOn (fun S : Finset ℕ ↦ S.erase 1) (dsOneSets t) := by
  intro S₁ hS₁ S₂ hS₂ heq; dsimp only at heq
  rw [← Finset.insert_erase (mem_dsOneSets_iff.mp (Finset.mem_coe.mp hS₁)).2,
    ← Finset.insert_erase (mem_dsOneSets_iff.mp (Finset.mem_coe.mp hS₂)).2, heq]
/-- `dsOmegaPrimeSets t` has the same cardinality as `dsOneSets t`. -/
theorem card_dsOmegaPrimeSets (t : ℕ) : (dsOmegaPrimeSets t).card = (dsOneSets t).card :=
  Finset.card_image_of_injOn (injOn_erase_one_dsOneSets t)
/-- If `S ∈ dsOneSets t`, then `3 ∉ S`. -/
theorem three_notMem_of_mem_dsOneSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsOneSets t) : 3 ∉ S := by
  intro h3; obtain ⟨hDS, h1⟩ := mem_dsOneSets_iff.mp hS
  have := (isDSHookSet_iff.mp hDS).2.1 3 h3 1 h1 (by decide); omega
/-- For `1 ≤ t`, if `S ∈ dsOneSets t`, then `2 * t - 1 ∉ S`. -/
theorem two_mul_sub_one_notMem_of_mem_dsOneSets {t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsOneSets t) : 2 * t - 1 ∉ S := by
  intro htop; obtain ⟨hDS, h1⟩ := mem_dsOneSets_iff.mp hS
  have := ((isDSHookSet_iff.mp hDS).2.2 (2 * t - 1) htop 1 h1).1; omega
/-- For `1 ≤ t` and `S ∈ dsOneSets t`, every `x ∈ S.erase 1` satisfies `5 ≤ x ∧ x ≤ 2 * t - 3`. -/
theorem bounds_of_mem_erase_one_dsOneSets {t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsOneSets t) {x : ℕ} (hx : x ∈ S.erase 1) : 5 ≤ x ∧ x ≤ 2 * t - 3 := by
  obtain ⟨hx1, hxS⟩ := Finset.mem_erase.mp hx
  have hq := (isDSHookSet_iff.mp (mem_dsOneSets_iff.mp hS).1).1 hxS
  have := lt_two_mul_of_mem_qSet hq; obtain ⟨k, rfl⟩ := odd_of_mem_qSet hq
  have h3 : 2 * k + 1 ≠ 3 := fun h ↦ three_notMem_of_mem_dsOneSets hS (h ▸ hxS)
  have htop : 2 * k + 1 ≠ 2 * t - 1 :=
    fun h ↦ two_mul_sub_one_notMem_of_mem_dsOneSets ht hS (h ▸ hxS)
  omega
/-- For `1 ≤ t` and `S' ∈ dsOmegaPrimeSets t`, every `x ∈ S'` satisfies `5 ≤ x ∧ x ≤ 2 * t - 3`. -/
theorem bounds_of_mem_dsOmegaPrimeSets {t : ℕ} (ht : 1 ≤ t) {S' : Finset ℕ}
    (hS' : S' ∈ dsOmegaPrimeSets t) {x : ℕ} (hx : x ∈ S') : 5 ≤ x ∧ x ≤ 2 * t - 3 := by
  rw [dsOmegaPrimeSets_def, Finset.mem_image] at hS'
  obtain ⟨S, hS, rfl⟩ := hS'; exact bounds_of_mem_erase_one_dsOneSets ht hS hx
@[simp] theorem dsOmegaPrimeSets_three : dsOmegaPrimeSets 3 = {∅} := by
  ext S'; rw [Finset.mem_singleton]
  refine ⟨fun hS' ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, ?_⟩
  · have := bounds_of_mem_dsOmegaPrimeSets (by decide : 1 ≤ 3) hS' hx; omega
  · rintro rfl; refine mem_dsOmegaPrimeSets_iff.mpr ⟨Finset.notMem_empty 1, ?_⟩
    change IsDSHookSet 3 {1}; rw [← mem_dsHookSets_iff, dsHookSets_three]; decide

/-- Reflection `x ↦ C - x` preserves `IsDSHookSet` under matching `qSet`, spacing, and sum
conditions. -/
theorem isDSHookSet_image_sub {S : Finset ℕ} {C t' : ℕ}
    (hq : ∀ x ∈ S, C - x ∈ qSet t') (hle : ∀ x ∈ S, x ≤ C)
    (hgap : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₂ < x₁ → 4 ≤ x₁ - x₂)
    (hsum : ∀ x₁ ∈ S, ∀ x₂ ∈ S, (C - x₁) + (C - x₂) ≠ 2 * t' ∧ (C - x₁) + (C - x₂) ≠ 2 * t' + 2) :
    IsDSHookSet t' (S.image (C - ·)) := by
  refine isDSHookSet_iff.mpr ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ hlt ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hq x hx
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
    have := hle x₁ hx₁; have := hle x₂ hx₂; have := hgap x₂ hx₂ x₁ hx₁ (by omega); omega
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂; exact hsum x₁ hx₁ x₂ hx₂

/-- Adding `1` to an `IsDSHookSet t S` preserves `IsDSHookSet t` when `4 ≤ t` and every
`x ∈ S` satisfies `5 ≤ x ∧ x ≤ 2 * t - 3`. -/
theorem isDSHookSet_insert_one {t : ℕ} (ht : 4 ≤ t) {S : Finset ℕ} (hS : IsDSHookSet t S)
    (hb : ∀ x ∈ S, 5 ≤ x ∧ x ≤ 2 * t - 3) : IsDSHookSet t (insert 1 S) := by
  obtain ⟨hq, hgap, hsum⟩ := isDSHookSet_iff.mp hS
  refine isDSHookSet_iff.mpr ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_qSet_iff.mpr ⟨by omega, ⟨0, rfl⟩, by omega, by omega⟩
    · exact hq hx'
  · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
    · omega
    · have := hb x₂ hx₂'; omega
    · have := hb x₁ hx₁'; omega
    · exact hgap x₁ hx₁' x₂ hx₂' hlt
  · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
    · omega
    · have := hb x₂ hx₂'; omega
    · have := hb x₁ hx₁'; omega
    · exact hsum x₁ hx₁' x₂ hx₂'

private theorem card_image_sub {S : Finset ℕ} {C : ℕ} (hle : ∀ x ∈ S, x ≤ C) :
    (S.image (C - ·)).card = S.card :=
  Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have := hle x₁ hx₁; have := hle x₂ hx₂; omega

private theorem sum_image_sub {S : Finset ℕ} {C : ℕ} (hle : ∀ x ∈ S, x ≤ C) :
    (∑ y ∈ S.image (C - ·), y) + ∑ x ∈ S, x = C * S.card := by
  rw [Finset.sum_image (fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have := hle x₁ hx₁; have := hle x₂ hx₂; omega), ← Finset.sum_add_distrib]
  have hc : ∑ x ∈ S, (C - x + x) = ∑ _ ∈ S, C :=
    Finset.sum_congr rfl fun x hx ↦ by have := hle x hx; omega
  rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For `3 ≤ t`, the bijection $\psi_t : \Omega(t) \simeq \mathcal{DS}(t - 1)$ at the hook-set
level, mapping $S \mapsto \{2t - x \mid x \in S\}$. -/
def dsPsiHookEquiv {t : ℕ} (ht : 3 ≤ t) : dsOmegaSets t ≃ dsHookSets (t - 1) where
  toFun S := ⟨S.1.image (2 * t - ·), mem_dsHookSets_iff.mpr (by
    obtain ⟨hDS, h1⟩ := mem_dsOmegaSets_iff.mp S.2
    obtain ⟨hsub, hgap, hsum⟩ := isDSHookSet_iff.mp hDS
    refine isDSHookSet_image_sub (fun x hx ↦ ?_) (fun x hx ↦ (lt_two_mul_of_mem_qSet (hsub hx)).le)
      hgap (fun x₁ hx₁ x₂ hx₂ ↦ ?_)
    · have hxq := mem_qSet_iff.mp (hsub hx); have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
      obtain ⟨k, _⟩ := hxq.2.1
      exact mem_qSet_iff.mpr ⟨by omega, ⟨t - k - 1, by omega⟩, by omega, by omega⟩
    · have := lt_two_mul_of_mem_qSet (hsub hx₁); have := lt_two_mul_of_mem_qSet (hsub hx₂)
      have := hsum x₁ hx₁ x₂ hx₂; omega)⟩
  invFun T := ⟨T.1.image (2 * t - ·), by
    obtain ⟨hsub, hgap, hsum⟩ := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp T.2)
    refine mem_dsOmegaSets_iff.mpr ⟨isDSHookSet_image_sub (fun y hy ↦ ?_)
      (fun y hy ↦ by have := lt_two_mul_of_mem_qSet (hsub hy); omega) hgap
      (fun y₁ hy₁ y₂ hy₂ ↦ ?_), fun h1 ↦ ?_⟩
    · have hyq := mem_qSet_iff.mp (hsub hy); obtain ⟨k, _⟩ := hyq.2.1
      exact mem_qSet_iff.mpr ⟨by omega, ⟨t - k - 1, by omega⟩, by omega, by omega⟩
    · have := lt_two_mul_of_mem_qSet (hsub hy₁); have := lt_two_mul_of_mem_qSet (hsub hy₂)
      have := hsum y₁ hy₁ y₂ hy₂; omega
    · obtain ⟨y, hy, _⟩ := Finset.mem_image.mp h1; have := mem_qSet_iff.mp (hsub hy); omega⟩
  left_inv S := Subtype.ext (by
    have hsub := (isDSHookSet_iff.mp (mem_dsOmegaSets_iff.mp S.2).1).1
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ by
        have := lt_two_mul_of_mem_qSet (hsub hz); rwa [show x = z by omega],
      fun hx ↦ ⟨2 * t - x, ⟨x, hx, rfl⟩, by have := lt_two_mul_of_mem_qSet (hsub hx); omega⟩⟩)
  right_inv T := Subtype.ext (by
    have hsub := (isDSHookSet_iff.mp (mem_dsHookSets_iff.mp T.2)).1
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ by
        have := lt_two_mul_of_mem_qSet (hsub hz); rwa [show y = z by omega],
      fun hy ↦ ⟨2 * t - y, ⟨y, hy, rfl⟩, by have := lt_two_mul_of_mem_qSet (hsub hy); omega⟩⟩)

@[simp, grind =] theorem dsPsiHookEquiv_apply {t : ℕ} (ht : 3 ≤ t) (S : dsOmegaSets t) :
    (dsPsiHookEquiv ht S).1 = S.1.image (2 * t - ·) := rfl
@[simp, grind =] theorem dsPsiHookEquiv_symm_apply {t : ℕ} (ht : 3 ≤ t) (T : dsHookSets (t - 1)) :
    ((dsPsiHookEquiv ht).symm T).1 = T.1.image (2 * t - ·) := rfl
/-- `dsPsiHookEquiv` preserves hook-set cardinality. -/
theorem card_dsPsiHookEquiv {t : ℕ} (ht : 3 ≤ t) (S : dsOmegaSets t) :
    (dsPsiHookEquiv ht S).1.card = S.1.card :=
  card_image_sub fun _ hx ↦
    (lt_two_mul_of_mem_qSet ((isDSHookSet_iff.mp (mem_dsOmegaSets_iff.mp S.2).1).1 hx)).le
/-- Hook-sum identity under `dsPsiHookEquiv`: `∑ y ∈ ψ_t(S), y + ∑ x ∈ S, x = 2 * t * S.card`. -/
theorem sum_dsPsiHookEquiv {t : ℕ} (ht : 3 ≤ t) (S : dsOmegaSets t) :
    (∑ y ∈ (dsPsiHookEquiv ht S).1, y) + ∑ x ∈ S.1, x = 2 * t * S.1.card :=
  sum_image_sub fun _ hx ↦
    (lt_two_mul_of_mem_qSet ((isDSHookSet_iff.mp (mem_dsOmegaSets_iff.mp S.2).1).1 hx)).le

/-- For `3 ≤ t`, the bijection $\phi_t : \Omega'(t) \simeq \mathcal{DS}(t - 3)$ at the hook-set
level, mapping $S' \mapsto \{2t - 2 - x \mid x \in S'\}$. -/
def dsPhiHookEquiv {t : ℕ} (ht : 3 ≤ t) : dsOmegaPrimeSets t ≃ dsHookSets (t - 3) where
  toFun S' := ⟨S'.1.image (2 * t - 2 - ·), mem_dsHookSets_iff.mpr (by
    obtain ⟨_, hDS⟩ := mem_dsOmegaPrimeSets_iff.mp S'.2
    obtain ⟨hsub, hgap, hsum⟩ := isDSHookSet_iff.mp hDS
    have hb := fun {x : ℕ} (hx : x ∈ S'.1) ↦ bounds_of_mem_dsOmegaPrimeSets (by omega) S'.2 hx
    refine isDSHookSet_image_sub (fun x hx ↦ ?_) (fun x hx ↦ by have := hb hx; omega)
      (fun x₁ hx₁ x₂ hx₂ ↦ hgap x₁ (Finset.mem_insert_of_mem hx₁) x₂ (Finset.mem_insert_of_mem hx₂))
      (fun x₁ hx₁ x₂ hx₂ ↦ ?_)
    · have := hb hx; have hxq := mem_qSet_iff.mp (hsub (Finset.mem_insert_of_mem hx))
      obtain ⟨k, _⟩ := hxq.2.1
      exact mem_qSet_iff.mpr ⟨by omega, ⟨t - 2 - k, by omega⟩, by omega, by omega⟩
    · have := hb hx₁; have := hb hx₂
      have := hsum x₁ (Finset.mem_insert_of_mem hx₁) x₂ (Finset.mem_insert_of_mem hx₂); omega)⟩
  invFun T := ⟨T.1.image (2 * t - 2 - ·), by
    obtain ⟨hsub, hgap, hsum⟩ := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp T.2)
    have hb : ∀ {y : ℕ}, y ∈ T.1 → 1 ≤ y ∧ y ≤ 2 * t - 7 ∧ 4 ≤ t := fun {y} hy ↦ by
      have hyq := mem_qSet_iff.mp (hsub hy); obtain ⟨k, _⟩ := hyq.2.1
      exact ⟨by omega, by omega, by omega⟩
    refine mem_dsOmegaPrimeSets_iff.mpr ⟨fun h1 ↦ ?_, ?_⟩
    · obtain ⟨y, hy, _⟩ := Finset.mem_image.mp h1; have := hb hy; omega
    · have hS' : IsDSHookSet t (T.1.image (2 * t - 2 - ·)) :=
        isDSHookSet_image_sub (fun y hy ↦ by
          have hyq := mem_qSet_iff.mp (hsub hy); have := hb hy; obtain ⟨k, _⟩ := hyq.2.1
          exact mem_qSet_iff.mpr ⟨by omega, ⟨t - 2 - k, by omega⟩, by omega, by omega⟩)
          (fun y hy ↦ by have := hb hy; omega) hgap (fun y₁ hy₁ y₂ hy₂ ↦ by
            have := hb hy₁; have := hb hy₂; have := hsum y₁ hy₁ y₂ hy₂; omega)
      rcases T.1.eq_empty_or_nonempty with hE | ⟨y₀, hy₀⟩
      · rw [hE, Finset.image_empty, show insert (1 : ℕ) ∅ = {1} from rfl]
        refine isDSHookSet_iff.mpr ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ _ ↦ ?_,
          fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        · rw [Finset.mem_singleton.mp hx, mem_qSet_iff]
          exact ⟨by omega, ⟨0, rfl⟩, by omega, by omega⟩
        · simp only [Finset.mem_singleton] at hx₁ hx₂; omega
        · simp only [Finset.mem_singleton] at hx₁ hx₂; omega
      · exact isDSHookSet_insert_one (hb hy₀).2.2 hS' fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hb hy; omega⟩
  left_inv S' := Subtype.ext (by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ by
        have := bounds_of_mem_dsOmegaPrimeSets (by omega) S'.2 hz; rwa [show x = z by omega],
      fun hx ↦ ⟨2 * t - 2 - x, ⟨x, hx, rfl⟩,
        by have := bounds_of_mem_dsOmegaPrimeSets (by omega) S'.2 hx; omega⟩⟩)
  right_inv T := Subtype.ext (by
    have hsub := (isDSHookSet_iff.mp (mem_dsHookSets_iff.mp T.2)).1
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ by
        have := lt_two_mul_of_mem_qSet (hsub hz); rwa [show y = z by omega],
      fun hy ↦ ⟨2 * t - 2 - y, ⟨y, hy, rfl⟩,
        by have := lt_two_mul_of_mem_qSet (hsub hy); omega⟩⟩)

@[simp, grind =] theorem dsPhiHookEquiv_apply {t : ℕ} (ht : 3 ≤ t) (S' : dsOmegaPrimeSets t) :
    (dsPhiHookEquiv ht S').1 = S'.1.image (2 * t - 2 - ·) := rfl
@[simp, grind =] theorem dsPhiHookEquiv_symm_apply {t : ℕ} (ht : 3 ≤ t) (T : dsHookSets (t - 3)) :
    ((dsPhiHookEquiv ht).symm T).1 = T.1.image (2 * t - 2 - ·) := rfl
/-- `dsPhiHookEquiv` preserves hook-set cardinality. -/
theorem card_dsPhiHookEquiv {t : ℕ} (ht : 3 ≤ t) (S' : dsOmegaPrimeSets t) :
    (dsPhiHookEquiv ht S').1.card = S'.1.card :=
  card_image_sub fun _ hx ↦ by have := bounds_of_mem_dsOmegaPrimeSets (by omega) S'.2 hx; omega
/-- Hook-sum identity under `dsPhiHookEquiv`:
`∑ y ∈ φ_t(S'), y + ∑ x ∈ S', x = (2 * t - 2) * S'.card`. -/
theorem sum_dsPhiHookEquiv {t : ℕ} (ht : 3 ≤ t) (S' : dsOmegaPrimeSets t) :
    (∑ y ∈ (dsPhiHookEquiv ht S').1, y) + ∑ x ∈ S'.1, x = (2 * t - 2) * S'.1.card :=
  sum_image_sub fun _ hx ↦ by have := bounds_of_mem_dsOmegaPrimeSets (by omega) S'.2 hx; omega

/-- Concrete witness for $\psi_8$: `{13, 7} ∈ dsOmegaSets 8` maps to `{9, 3} ∈ dsHookSets 7`. -/
theorem witness_dsPsiHookEquiv_eight :
    ∃ hmem : ({13, 7} : Finset ℕ) ∈ dsOmegaSets 8,
      (dsPsiHookEquiv (by decide : 3 ≤ 8) ⟨{13, 7}, hmem⟩).1 = {9, 3} ∧
        ({9, 3} : Finset ℕ) ∈ dsHookSets 7 := by
  have hmem : ({13, 7} : Finset ℕ) ∈ dsOmegaSets 8 := by
    refine mem_dsOmegaSets_iff.mpr ⟨isDSHookSet_iff.mpr ⟨?_, ?_, ?_⟩, by decide⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [mem_qSet_iff] <;> decide
    · intro h₁ hh₁ h₂ hh₂ hlt; simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
      rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;> omega
    · intro h₁ hh₁ h₂ hh₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
      rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;> decide
  exact ⟨hmem, by rw [dsPsiHookEquiv_apply]; dsimp only; decide, by rw [dsHookSets_seven]; decide⟩

/-- Concrete witness for $\phi_{10}$: `{9, 5, 1} ∈ dsOneSets 10`, erasing `1` gives `{9, 5}`,
and `dsPhiHookEquiv` maps `{9, 5}` to `{13, 9} ∈ dsHookSets 7`. -/
theorem witness_dsPhiHookEquiv_ten :
    ({9, 5, 1} : Finset ℕ) ∈ dsOneSets 10 ∧ ({9, 5, 1} : Finset ℕ).erase 1 = {9, 5} ∧
      ∃ hmem : ({9, 5} : Finset ℕ) ∈ dsOmegaPrimeSets 10,
        (dsPhiHookEquiv (by decide : 3 ≤ 10) ⟨{9, 5}, hmem⟩).1 = {13, 9} ∧
          ({13, 9} : Finset ℕ) ∈ dsHookSets 7 := by
  have hone : ({9, 5, 1} : Finset ℕ) ∈ dsOneSets 10 := by
    refine mem_dsOneSets_iff.mpr ⟨isDSHookSet_iff.mpr ⟨?_, ?_, ?_⟩, by decide⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rw [mem_qSet_iff] <;> decide
    · intro h₁ hh₁ h₂ hh₂ hlt; simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
      rcases hh₁ with rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl <;> omega
    · intro h₁ hh₁ h₂ hh₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂
      rcases hh₁ with rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl <;> decide
  have herase : ({9, 5, 1} : Finset ℕ).erase 1 = {9, 5} := by decide
  have hmem : ({9, 5} : Finset ℕ) ∈ dsOmegaPrimeSets 10 := by
    rw [← herase, dsOmegaPrimeSets_def]; exact Finset.mem_image_of_mem _ hone
  exact ⟨hone, herase, hmem, by rw [dsPhiHookEquiv_apply]; dsimp only; decide,
    by rw [dsHookSets_seven]; decide⟩

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

private theorem sigma_shapePartition_ofPartition {n : ℕ} (p : n.Partition) :
    (⟨(YoungDiagram.ofPartition p).card,
      TauCeti.shapePartition (YoungDiagram.ofPartition p)⟩ : Σ k : ℕ, k.Partition) = ⟨n, p⟩ := by
  have key : ∀ {m : ℕ} (hm : m = n) (q : m.Partition), q.parts = p.parts →
      (⟨m, q⟩ : Σ k : ℕ, k.Partition) = ⟨n, p⟩ := by
    rintro m rfl q hp
    exact congrArg (fun r ↦ (⟨m, r⟩ : Σ k : ℕ, k.Partition)) (Nat.Partition.ext hp)
  exact key (YoungDiagram.card_ofPartition p) _ (by simp)

/-! ### Partition-Level Subsets $\Omega(t), \Omega'(t)$ and Bijections -/

/-- The subset $\Omega(t) \subseteq \mathcal{DS}(t)$ with $1 \notin MD(\lambda)$. -/
def dsOmega (t : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (dsPartitionSet t).filter fun x ↦ 1 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks
theorem dsOmega_def (t : ℕ) :
    dsOmega t =
      (dsPartitionSet t).filter fun x ↦ 1 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks := rfl
@[simp, grind =] theorem mem_dsOmega_iff {t : ℕ} {x : Σ n : ℕ, n.Partition} :
    x ∈ dsOmega t ↔ IsDS t x.2 ∧ 1 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks := by
  simp [dsOmega_def, mem_dsPartitionSet_iff]
/-- The subset of $\mathcal{DS}(t)$ with $1 \in MD(\lambda)$. -/
def dsOne (t : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (dsPartitionSet t).filter fun x ↦ 1 ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks
theorem dsOne_def (t : ℕ) :
    dsOne t =
      (dsPartitionSet t).filter fun x ↦ 1 ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks := rfl
@[simp, grind =] theorem mem_dsOne_iff {t : ℕ} {x : Σ n : ℕ, n.Partition} :
    x ∈ dsOne t ↔ IsDS t x.2 ∧ 1 ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks := by
  simp [dsOne_def, mem_dsPartitionSet_iff]
/-- Decomposition `dsPartitionSet t = dsOmega t ∪ dsOne t`. -/
theorem dsPartitionSet_eq_dsOmega_union_dsOne (t : ℕ) : dsPartitionSet t = dsOmega t ∪ dsOne t := by
  ext x; simp only [Finset.mem_union, mem_dsOmega_iff, mem_dsOne_iff, mem_dsPartitionSet_iff]; tauto
/-- `dsOmega t` and `dsOne t` are disjoint. -/
theorem disjoint_dsOmega_dsOne (t : ℕ) : Disjoint (dsOmega t) (dsOne t) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_dsOmega_iff.mp h1).2 (mem_dsOne_iff.mp h2).2
/-- The set $\Omega'(t)$ obtained by erasing `1` from `mainDiagHooks` on `dsOne t`. -/
def dsOmegaPrime (t : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (dsOne t).image fun x ↦
    let μ := YoungDiagram.ofMainDiagHooks ((YoungDiagram.ofPartition x.2).mainDiagHooks.erase 1)
    ⟨μ.card, TauCeti.shapePartition μ⟩
theorem dsOmegaPrime_def (t : ℕ) :
    dsOmegaPrime t = (dsOne t).image fun x ↦
      let μ := YoungDiagram.ofMainDiagHooks ((YoungDiagram.ofPartition x.2).mainDiagHooks.erase 1)
      ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl
@[simp, grind =] theorem mem_dsOmegaPrime_iff {t : ℕ} {x : Σ n : ℕ, n.Partition} :
    x ∈ dsOmegaPrime t ↔
      x.2.IsSelfConjugate ∧
        (YoungDiagram.ofPartition x.2).mainDiagHooks ∈ YoungDiagram.dsOmegaPrimeSets t := by
  rw [dsOmegaPrime_def, Finset.mem_image]; constructor
  · rintro ⟨y, hy, rfl⟩; obtain ⟨hyDS, hy1⟩ := mem_dsOne_iff.mp hy
    have hyhook : (YoungDiagram.ofPartition y.2).mainDiagHooks ∈ YoungDiagram.dsOneSets t :=
      YoungDiagram.mem_dsOneSets_iff_mem_dsHookSets.mpr
        ⟨mainDiagHooks_mem_dsHookSets (mem_dsPartitionSet_iff.mpr hyDS), hy1⟩
    have hodd : ∀ h ∈ (YoungDiagram.ofPartition y.2).mainDiagHooks.erase 1, Odd h := fun _ hh ↦
      YoungDiagram.odd_of_mem_dsOneSets hyhook (Finset.erase_subset _ _ hh)
    refine ⟨?_, ?_⟩
    · rw [isSelfConjugate_iff_ofPartition, TauCeti.ofPartition_shapePartition]
      exact YoungDiagram.isSelfConjugate_ofMainDiagHooks _
    · dsimp only; rw [TauCeti.ofPartition_shapePartition,
        YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd, YoungDiagram.dsOmegaPrimeSets_def]
      exact Finset.mem_image_of_mem _ hyhook
  · rintro ⟨hsc, hmem⟩; rw [YoungDiagram.dsOmegaPrimeSets_def, Finset.mem_image] at hmem
    obtain ⟨S, hS, heq⟩ := hmem
    have hodd : ∀ h ∈ S, Odd h := fun _ hh ↦ YoungDiagram.odd_of_mem_dsOneSets hS hh
    let μ := YoungDiagram.ofMainDiagHooks S
    refine ⟨⟨μ.card, TauCeti.shapePartition μ⟩, mem_dsOne_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [isDS_iff_ofPartition, TauCeti.ofPartition_shapePartition, ← YoungDiagram.mem_dsSet_iff,
        YoungDiagram.dsSet_def]
      exact Finset.mem_image_of_mem _ (YoungDiagram.mem_dsOneSets_iff_mem_dsHookSets.mp hS).1
    · rw [TauCeti.ofPartition_shapePartition, YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd]
      exact (YoungDiagram.mem_dsOneSets_iff.mp hS).2
    · dsimp only; rw [TauCeti.ofPartition_shapePartition,
        YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd, heq,
        YoungDiagram.ofMainDiagHooks_mainDiagHooks (isSelfConjugate_iff_ofPartition.mp hsc)]
      exact sigma_shapePartition_ofPartition x.2

/-- Canonical bijection between a finset of self-conjugate partitions `A` and its corresponding
finset of main-diagonal hook sets `B`. -/
def selfConjFinsetEquivHookSets (A : Finset (Σ n : ℕ, n.Partition)) (B : Finset (Finset ℕ))
    (hAB : ∀ {x}, x ∈ A → x.2.IsSelfConjugate ∧ (YoungDiagram.ofPartition x.2).mainDiagHooks ∈ B)
    (hBA : ∀ {S}, S ∈ B → (∀ h ∈ S, Odd h) ∧
      (let μ := YoungDiagram.ofMainDiagHooks S; ⟨μ.card, TauCeti.shapePartition μ⟩) ∈ A) :
    A ≃ B where
  toFun x := ⟨(YoungDiagram.ofPartition x.1.2).mainDiagHooks, (hAB x.2).2⟩
  invFun S := ⟨let μ := YoungDiagram.ofMainDiagHooks S.1; ⟨μ.card, TauCeti.shapePartition μ⟩,
    (hBA S.2).2⟩
  left_inv x := Subtype.ext (by
    dsimp only; rw [YoungDiagram.ofMainDiagHooks_mainDiagHooks
      (isSelfConjugate_iff_ofPartition.mp (hAB x.2).1)]
    exact sigma_shapePartition_ofPartition x.1.2)
  right_inv S := Subtype.ext (by
    dsimp only; rw [TauCeti.ofPartition_shapePartition,
      YoungDiagram.mainDiagHooks_ofMainDiagHooks (hBA S.2).1])

/-- Canonical bijection between `dsPartitionSet t` and `YoungDiagram.dsHookSets t`. -/
def dsPartitionSetEquivHookSets (t : ℕ) : dsPartitionSet t ≃ YoungDiagram.dsHookSets t :=
  selfConjFinsetEquivHookSets (dsPartitionSet t) (YoungDiagram.dsHookSets t)
    (fun hx ↦ ⟨(mem_dsPartitionSet_iff.mp hx).1, mainDiagHooks_mem_dsHookSets hx⟩)
    (fun {S} hS ↦ ⟨fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS,
      mem_dsPartitionSet_iff.mpr (isDS_iff_ofPartition.mpr (by
        rw [TauCeti.ofPartition_shapePartition, ← YoungDiagram.mem_dsSet_iff,
          YoungDiagram.dsSet_def]
        exact Finset.mem_image_of_mem _ hS))⟩)
/-- Canonical bijection between `dsOmega t` and `YoungDiagram.dsOmegaSets t`. -/
def dsOmegaEquivSets (t : ℕ) : dsOmega t ≃ YoungDiagram.dsOmegaSets t :=
  selfConjFinsetEquivHookSets (dsOmega t) (YoungDiagram.dsOmegaSets t)
    (fun hx ↦ ⟨(mem_dsOmega_iff.mp hx).1.1, YoungDiagram.mem_dsOmegaSets_iff_mem_dsHookSets.mpr
      ⟨mainDiagHooks_mem_dsHookSets (mem_dsPartitionSet_iff.mpr (mem_dsOmega_iff.mp hx).1),
        (mem_dsOmega_iff.mp hx).2⟩⟩)
    (fun {S} hS ↦ ⟨fun _ ↦ YoungDiagram.odd_of_mem_dsOmegaSets hS, mem_dsOmega_iff.mpr ⟨by
      rw [isDS_iff_ofPartition, TauCeti.ofPartition_shapePartition, ← YoungDiagram.mem_dsSet_iff,
        YoungDiagram.dsSet_def]
      exact Finset.mem_image_of_mem _ (YoungDiagram.mem_dsOmegaSets_iff_mem_dsHookSets.mp hS).1, by
      rw [TauCeti.ofPartition_shapePartition, YoungDiagram.mainDiagHooks_ofMainDiagHooks
        (fun _ ↦ YoungDiagram.odd_of_mem_dsOmegaSets hS)]
      exact (YoungDiagram.mem_dsOmegaSets_iff.mp hS).2⟩⟩)
/-- Canonical bijection between `dsOmegaPrime t` and `YoungDiagram.dsOmegaPrimeSets t`. -/
def dsOmegaPrimeEquivSets (t : ℕ) : dsOmegaPrime t ≃ YoungDiagram.dsOmegaPrimeSets t :=
  selfConjFinsetEquivHookSets (dsOmegaPrime t) (YoungDiagram.dsOmegaPrimeSets t)
    (fun hx ↦ mem_dsOmegaPrime_iff.mp hx)
    (fun {S'} hS' ↦ ⟨fun _ ↦ YoungDiagram.odd_of_mem_dsOmegaPrimeSets hS',
      mem_dsOmegaPrime_iff.mpr ⟨by
        rw [isSelfConjugate_iff_ofPartition, TauCeti.ofPartition_shapePartition]
        exact YoungDiagram.isSelfConjugate_ofMainDiagHooks _, by
        rw [TauCeti.ofPartition_shapePartition, YoungDiagram.mainDiagHooks_ofMainDiagHooks
          (fun _ ↦ YoungDiagram.odd_of_mem_dsOmegaPrimeSets hS')]
        exact hS'⟩⟩)
/-- For `3 ≤ t`, the partition-level bijection $\psi_t : \Omega(t) \simeq \mathcal{DS}(t - 1)$. -/
def dsPsiEquiv {t : ℕ} (ht : 3 ≤ t) : dsOmega t ≃ dsPartitionSet (t - 1) :=
  (dsOmegaEquivSets t).trans ((YoungDiagram.dsPsiHookEquiv ht).trans
    (dsPartitionSetEquivHookSets (t - 1)).symm)
@[simp, grind =] theorem dsPsiEquiv_apply {t : ℕ} (ht : 3 ≤ t) (x : dsOmega t) :
    (dsPsiEquiv ht x).1 =
      let μ := YoungDiagram.ofMainDiagHooks
        ((YoungDiagram.ofPartition x.1.2).mainDiagHooks.image (2 * t - ·))
      ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl
@[simp, grind =] theorem dsPsiEquiv_symm_apply {t : ℕ} (ht : 3 ≤ t) (y : dsPartitionSet (t - 1)) :
    ((dsPsiEquiv ht).symm y).1 =
      let μ := YoungDiagram.ofMainDiagHooks
        ((YoungDiagram.ofPartition y.1.2).mainDiagHooks.image (2 * t - ·))
      ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl
/-- For `3 ≤ t`, the partition-level bijection $\phi_t : \Omega'(t) \simeq \mathcal{DS}(t - 3)$. -/
def dsPhiEquiv {t : ℕ} (ht : 3 ≤ t) : dsOmegaPrime t ≃ dsPartitionSet (t - 3) :=
  (dsOmegaPrimeEquivSets t).trans ((YoungDiagram.dsPhiHookEquiv ht).trans
    (dsPartitionSetEquivHookSets (t - 3)).symm)
@[simp, grind =] theorem dsPhiEquiv_apply {t : ℕ} (ht : 3 ≤ t) (x : dsOmegaPrime t) :
    (dsPhiEquiv ht x).1 =
      let μ := YoungDiagram.ofMainDiagHooks
        ((YoungDiagram.ofPartition x.1.2).mainDiagHooks.image (2 * t - 2 - ·))
      ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl
@[simp, grind =] theorem dsPhiEquiv_symm_apply {t : ℕ} (ht : 3 ≤ t) (y : dsPartitionSet (t - 3)) :
    ((dsPhiEquiv ht).symm y).1 =
      let μ := YoungDiagram.ofMainDiagHooks
        ((YoungDiagram.ofPartition y.1.2).mainDiagHooks.image (2 * t - 2 - ·))
      ⟨μ.card, TauCeti.shapePartition μ⟩ := rfl

/-! ### Coupled Recurrence Relations (`Lemma \ref{lrec1}`, `\eqref{eq1}`–`\eqref{eq3}`) -/

private theorem card_dsOneSets_eq {t : ℕ} (ht : 3 ≤ t) :
    (YoungDiagram.dsOneSets t).card = (YoungDiagram.dsHookSets (t - 3)).card := by
  rw [← YoungDiagram.card_dsOmegaPrimeSets]
  simpa only [Fintype.card_coe] using Fintype.card_congr (YoungDiagram.dsPhiHookEquiv ht)

private theorem sum_hook_equiv_add {A B : Finset (Finset ℕ)} (e : A ≃ B) (C : ℕ)
    (hsum : ∀ S : A, (∑ y ∈ (e S).1, y) + ∑ x ∈ S.1, x = C * S.1.card)
    (hcard : ∀ S : A, (e S).1.card = S.1.card) :
    (∑ T ∈ B, ∑ y ∈ T, y) + ∑ S ∈ A, ∑ x ∈ S, x = C * ∑ T ∈ B, T.card := by
  have h1 : ∑ T ∈ B, ∑ y ∈ T, y = ∑ S : A, ∑ y ∈ (e S).1, y := by
    rw [← Finset.sum_coe_sort B]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have h2 : ∑ S ∈ A, S.card = ∑ T ∈ B, T.card := by
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
    exact Fintype.sum_equiv e _ _ fun S ↦ (hcard S).symm
  rw [h1, ← Finset.sum_coe_sort A, ← Finset.sum_add_distrib]
  have hc : (∑ S : A, ((∑ y ∈ (e S).1, y) + ∑ x ∈ S.1, x)) = ∑ S ∈ A, C * S.card := by
    rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun S _ ↦ hsum S
  rw [hc, ← Finset.mul_sum, h2]

/-- **Count recurrence (`\eqref{eq1}`)**: for `3 ≤ t`, `f(t) = f(t - 1) + f(t - 3)`. -/
theorem dsCount_recurrence {t : ℕ} (ht : 3 ≤ t) :
    dsCount t = dsCount (t - 1) + dsCount (t - 3) := by
  rw [dsCount_eq_card_dsHookSets, dsCount_eq_card_dsHookSets, dsCount_eq_card_dsHookSets,
    YoungDiagram.dsHookSets_eq_dsOmegaSets_union_dsOneSets,
    Finset.card_union_of_disjoint (YoungDiagram.disjoint_dsOmegaSets_dsOneSets t)]
  have h1 : (YoungDiagram.dsOmegaSets t).card = (YoungDiagram.dsHookSets (t - 1)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (YoungDiagram.dsPsiHookEquiv ht)
  rw [h1, card_dsOneSets_eq ht]
/-- **Main-diagonal hook-count recurrence (`\eqref{eq2}`)**: for `3 ≤ t`,
`g(t) = g(t - 1) + g(t - 3) + f(t - 3)`. -/
theorem dsHookCountSum_recurrence {t : ℕ} (ht : 3 ≤ t) :
    dsHookCountSum t = dsHookCountSum (t - 1) + dsHookCountSum (t - 3) + dsCount (t - 3) := by
  rw [dsHookCountSum_eq_sum_dsHookSets, dsHookCountSum_eq_sum_dsHookSets,
    dsHookCountSum_eq_sum_dsHookSets, dsCount_eq_card_dsHookSets,
    YoungDiagram.dsHookSets_eq_dsOmegaSets_union_dsOneSets,
    Finset.sum_union (YoungDiagram.disjoint_dsOmegaSets_dsOneSets t)]
  have hω : ∑ S ∈ YoungDiagram.dsOmegaSets t, S.card =
      ∑ T ∈ YoungDiagram.dsHookSets (t - 1), T.card := by
    rw [← Finset.sum_coe_sort (YoungDiagram.dsOmegaSets t),
      ← Finset.sum_coe_sort (YoungDiagram.dsHookSets (t - 1))]
    exact Fintype.sum_equiv (YoungDiagram.dsPsiHookEquiv ht) _ _
      fun S ↦ (YoungDiagram.card_dsPsiHookEquiv ht S).symm
  have hone : ∑ S ∈ YoungDiagram.dsOneSets t, S.card =
      (∑ S' ∈ YoungDiagram.dsOmegaPrimeSets t, S'.card) + (YoungDiagram.dsOneSets t).card := by
    have hc : ∑ S ∈ YoungDiagram.dsOneSets t, S.card =
        ∑ S ∈ YoungDiagram.dsOneSets t, ((S.erase 1).card + 1) := Finset.sum_congr rfl fun S hS ↦ by
      have := Finset.card_erase_add_one (YoungDiagram.mem_dsOneSets_iff.mp hS).2; omega
    rw [hc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      YoungDiagram.dsOmegaPrimeSets_def,
      Finset.sum_image (YoungDiagram.injOn_erase_one_dsOneSets t)]
  have hω' : ∑ S' ∈ YoungDiagram.dsOmegaPrimeSets t, S'.card =
      ∑ T ∈ YoungDiagram.dsHookSets (t - 3), T.card := by
    rw [← Finset.sum_coe_sort (YoungDiagram.dsOmegaPrimeSets t),
      ← Finset.sum_coe_sort (YoungDiagram.dsHookSets (t - 3))]
    exact Fintype.sum_equiv (YoungDiagram.dsPhiHookEquiv ht) _ _
      fun S' ↦ (YoungDiagram.card_dsPhiHookEquiv ht S').symm
  rw [hω, hone, hω', card_dsOneSets_eq ht, add_assoc]
/-- **Non-underflow bound**: for all `t : ℕ`, `h(t) ≤ 2 * t * g(t)`. -/
theorem dsSizeSum_le_two_mul_dsHookCountSum (t : ℕ) :
    dsSizeSum t ≤ 2 * t * dsHookCountSum t := by
  rw [dsSizeSum_eq_sum_dsHookSets, dsHookCountSum_eq_sum_dsHookSets, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hle : ∑ h ∈ S, h ≤ ∑ _ ∈ S, 2 * t := Finset.sum_le_sum fun h hh ↦
    (YoungDiagram.lt_two_mul_of_mem_qSet
      ((YoungDiagram.isDSHookSet_iff.mp (YoungDiagram.mem_dsHookSets_iff.mp hS)).1 hh)).le
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm S.card (2 * t)] using hle
/-- **Additive size-sum recurrence**: for `3 ≤ t`,
`h(t) + h(t - 1) + h(t - 3) = 2 * t * g(t - 1) + (2 * t - 2) * g(t - 3) + f(t - 3)`. -/
theorem dsSizeSum_recurrence_add {t : ℕ} (ht : 3 ≤ t) :
    dsSizeSum t + dsSizeSum (t - 1) + dsSizeSum (t - 3) =
      2 * t * dsHookCountSum (t - 1) + (2 * t - 2) * dsHookCountSum (t - 3) + dsCount (t - 3) := by
  rw [dsSizeSum_eq_sum_dsHookSets, dsSizeSum_eq_sum_dsHookSets, dsSizeSum_eq_sum_dsHookSets,
    dsHookCountSum_eq_sum_dsHookSets, dsHookCountSum_eq_sum_dsHookSets,
    dsCount_eq_card_dsHookSets, YoungDiagram.dsHookSets_eq_dsOmegaSets_union_dsOneSets,
    Finset.sum_union (YoungDiagram.disjoint_dsOmegaSets_dsOneSets t)]
  have hone : ∑ S ∈ YoungDiagram.dsOneSets t, ∑ h ∈ S, h =
      (∑ S' ∈ YoungDiagram.dsOmegaPrimeSets t, ∑ h ∈ S', h) + (YoungDiagram.dsOneSets t).card := by
    have hc : ∑ S ∈ YoungDiagram.dsOneSets t, ∑ h ∈ S, h =
        ∑ S ∈ YoungDiagram.dsOneSets t, ((∑ h ∈ S.erase 1, h) + 1) :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [← Finset.add_sum_erase S (fun h ↦ h) (YoungDiagram.mem_dsOneSets_iff.mp hS).2, add_comm]
    rw [hc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      YoungDiagram.dsOmegaPrimeSets_def,
      Finset.sum_image (YoungDiagram.injOn_erase_one_dsOneSets t)]
  have hω := sum_hook_equiv_add (YoungDiagram.dsPsiHookEquiv ht) (2 * t)
    (YoungDiagram.sum_dsPsiHookEquiv ht) (YoungDiagram.card_dsPsiHookEquiv ht)
  have hω' := sum_hook_equiv_add (YoungDiagram.dsPhiHookEquiv ht) (2 * t - 2)
    (YoungDiagram.sum_dsPhiHookEquiv ht) (YoungDiagram.card_dsPhiHookEquiv ht)
  rw [hone, card_dsOneSets_eq ht]; omega
/-- **Integer size-sum recurrence (`\eqref{eq3}` in `ℤ`)**: for `3 ≤ t`,
`(h(t) : ℤ) = 2 * t * g(t - 1) + (2 * t - 2) * g(t - 3) - h(t - 1) - h(t - 3) + f(t - 3)`. -/
theorem dsSizeSum_recurrence_int {t : ℕ} (ht : 3 ≤ t) :
    (dsSizeSum t : ℤ) = 2 * (t : ℤ) * (dsHookCountSum (t - 1) : ℤ) +
      (2 * (t : ℤ) - 2) * (dsHookCountSum (t - 3) : ℤ) -
      (dsSizeSum (t - 1) : ℤ) - (dsSizeSum (t - 3) : ℤ) + (dsCount (t - 3) : ℤ) := by
  have hadd := congrArg (Nat.cast (R := ℤ)) (dsSizeSum_recurrence_add ht)
  have h2t : ((2 * t - 2 : ℕ) : ℤ) = 2 * (t : ℤ) - 2 := by omega
  push_cast at hadd; rw [h2t] at hadd; omega
/-- **Natural-number size-sum recurrence (`\eqref{eq3}`)**: for `3 ≤ t`,
`h(t) = 2 * t * g(t - 1) + (2 * t - 2) * g(t - 3) - h(t - 1) - h(t - 3) + f(t - 3)`. -/
theorem dsSizeSum_recurrence {t : ℕ} (ht : 3 ≤ t) :
    dsSizeSum t = 2 * t * dsHookCountSum (t - 1) + (2 * t - 2) * dsHookCountSum (t - 3) -
      dsSizeSum (t - 1) - dsSizeSum (t - 3) + dsCount (t - 3) := by
  have h1 : dsSizeSum (t - 1) ≤ 2 * t * dsHookCountSum (t - 1) :=
    (dsSizeSum_le_two_mul_dsHookCountSum (t - 1)).trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : dsSizeSum (t - 3) ≤ (2 * t - 2) * dsHookCountSum (t - 3) :=
    (dsSizeSum_le_two_mul_dsHookCountSum (t - 3)).trans (Nat.mul_le_mul_right _ (by omega))
  have := dsSizeSum_recurrence_add ht; omega

/-! ### Integer-Indexed Extensions of $f(t)$, $g(t)$, and $h(t)$ -/

/-- Integer-indexed extension of `dsCount`, matching $f(-1) = f(0) = 1$ and $f(t) = dsCount(t)$. -/
def dsCountInt (t : ℤ) : ℕ := if t ≤ 0 then 1 else dsCount t.toNat
theorem dsCountInt_def (t : ℤ) : dsCountInt t = if t ≤ 0 then 1 else dsCount t.toNat := rfl
@[simp] theorem dsCountInt_neg_one : dsCountInt (-1) = 1 := by simp [dsCountInt_def]
@[simp] theorem dsCountInt_zero : dsCountInt 0 = 1 := by simp [dsCountInt_def]
@[simp] theorem dsCountInt_one : dsCountInt 1 = 1 := by simp [dsCountInt_def]
@[simp] theorem dsCountInt_two : dsCountInt 2 = 2 := by
  rw [dsCountInt_def, ite_eq_right (by decide)]; simp
@[simp] theorem dsCountInt_natCast (t : ℕ) : dsCountInt t = dsCount t := by
  rw [dsCountInt_def]; rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [ite_eq_right (by omega), Int.toNat_natCast]
/-- Integer-indexed recurrence for `dsCountInt`: valid for all `2 ≤ t`. -/
theorem dsCountInt_recurrence {t : ℤ} (ht : 2 ≤ t) :
    dsCountInt t = dsCountInt (t - 1) + dsCountInt (t - 3) := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 3 = -1 from rfl]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = ((n + 3 : ℕ) : ℤ) := ⟨(t - 3).toNat, by omega⟩
    rw [show ((n + 3 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n + 3 : ℕ) : ℤ) - 3 = (n : ℤ) by omega]
    simp only [dsCountInt_natCast]
    simpa [Nat.add_sub_cancel] using dsCount_recurrence (t := n + 3) (by omega)
/-- Integer-indexed extension of `dsHookCountSum`, matching $g(-1) = g(0) = 0$. -/
def dsHookCountSumInt (t : ℤ) : ℕ := if t ≤ 0 then 0 else dsHookCountSum t.toNat
theorem dsHookCountSumInt_def (t : ℤ) :
    dsHookCountSumInt t = if t ≤ 0 then 0 else dsHookCountSum t.toNat := rfl
@[simp] theorem dsHookCountSumInt_neg_one : dsHookCountSumInt (-1) = 0 := by
  simp [dsHookCountSumInt_def]
@[simp] theorem dsHookCountSumInt_zero : dsHookCountSumInt 0 = 0 := by
  simp [dsHookCountSumInt_def]
@[simp] theorem dsHookCountSumInt_one : dsHookCountSumInt 1 = 0 := by
  simp [dsHookCountSumInt_def]
@[simp] theorem dsHookCountSumInt_two : dsHookCountSumInt 2 = 1 := by
  rw [dsHookCountSumInt_def, ite_eq_right (by decide)]; simp
@[simp] theorem dsHookCountSumInt_natCast (t : ℕ) : dsHookCountSumInt t = dsHookCountSum t := by
  rw [dsHookCountSumInt_def]; rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [ite_eq_right (by omega), Int.toNat_natCast]
/-- Integer-indexed recurrence for `dsHookCountSumInt`: valid for all `2 ≤ t`. -/
theorem dsHookCountSumInt_recurrence {t : ℤ} (ht : 2 ≤ t) :
    dsHookCountSumInt t =
      dsHookCountSumInt (t - 1) + dsHookCountSumInt (t - 3) + dsCountInt (t - 3) := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 3 = -1 from rfl]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = ((n + 3 : ℕ) : ℤ) := ⟨(t - 3).toNat, by omega⟩
    rw [show ((n + 3 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n + 3 : ℕ) : ℤ) - 3 = (n : ℤ) by omega]
    simp only [dsHookCountSumInt_natCast, dsCountInt_natCast]
    simpa [Nat.add_sub_cancel] using dsHookCountSum_recurrence (t := n + 3) (by omega)
/-- Integer-indexed extension of `dsSizeSum`, matching $h(-1) = h(0) = 0$. -/
def dsSizeSumInt (t : ℤ) : ℕ := if t ≤ 0 then 0 else dsSizeSum t.toNat
theorem dsSizeSumInt_def (t : ℤ) : dsSizeSumInt t = if t ≤ 0 then 0 else dsSizeSum t.toNat := rfl
@[simp] theorem dsSizeSumInt_neg_one : dsSizeSumInt (-1) = 0 := by simp [dsSizeSumInt_def]
@[simp] theorem dsSizeSumInt_zero : dsSizeSumInt 0 = 0 := by simp [dsSizeSumInt_def]
@[simp] theorem dsSizeSumInt_one : dsSizeSumInt 1 = 0 := by simp [dsSizeSumInt_def]
@[simp] theorem dsSizeSumInt_two : dsSizeSumInt 2 = 1 := by
  rw [dsSizeSumInt_def, ite_eq_right (by decide)]; simp
@[simp] theorem dsSizeSumInt_natCast (t : ℕ) : dsSizeSumInt t = dsSizeSum t := by
  rw [dsSizeSumInt_def]; rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [ite_eq_right (by omega), Int.toNat_natCast]
/-- Additive integer-indexed recurrence for `dsSizeSumInt`: valid for all `2 ≤ t`. -/
theorem dsSizeSumInt_recurrence_add {t : ℤ} (ht : 2 ≤ t) :
    dsSizeSumInt t + dsSizeSumInt (t - 1) + dsSizeSumInt (t - 3) =
      2 * t.toNat * dsHookCountSumInt (t - 1) +
        (2 * t.toNat - 2) * dsHookCountSumInt (t - 3) + dsCountInt (t - 3) := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 3 = -1 from rfl,
      show Int.toNat 2 = 2 from rfl]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = ((n + 3 : ℕ) : ℤ) := ⟨(t - 3).toNat, by omega⟩
    rw [show ((n + 3 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n + 3 : ℕ) : ℤ) - 3 = (n : ℤ) by omega, Int.toNat_natCast]
    simp only [dsSizeSumInt_natCast, dsHookCountSumInt_natCast, dsCountInt_natCast]
    simpa [Nat.add_sub_cancel] using dsSizeSum_recurrence_add (t := n + 3) (by omega)
/-- Integer-cast recurrence for `dsSizeSumInt`: valid for all `2 ≤ t`. -/
theorem dsSizeSumInt_recurrence_int {t : ℤ} (ht : 2 ≤ t) :
    (dsSizeSumInt t : ℤ) = 2 * t * (dsHookCountSumInt (t - 1) : ℤ) +
      (2 * t - 2) * (dsHookCountSumInt (t - 3) : ℤ) -
      (dsSizeSumInt (t - 1) : ℤ) - (dsSizeSumInt (t - 3) : ℤ) + (dsCountInt (t - 3) : ℤ) := by
  have hadd := congrArg (Nat.cast (R := ℤ)) (dsSizeSumInt_recurrence_add ht)
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have h2t : ((2 * t.toNat - 2 : ℕ) : ℤ) = 2 * t - 2 := by omega
  push_cast at hadd; rw [htn, h2t] at hadd; omega

end Nat.Partition

/-! ### Ordinary Generating Functions (`Theorem \ref{gen1}`, `\eqref{egen1}`–`\eqref{egen3}`) -/

namespace PowerSeries
open _root_.PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- Ordinary generating series $F(X) = \sum_{t \ge 0} f(t - 1) X^t \in R\llbracket X \rrbracket$. -/
noncomputable def dsCountSeries : R⟦X⟧ :=
  mk fun t : ℕ ↦ (Nat.Partition.dsCountInt ((t : ℤ) - 1) : R)
theorem dsCountSeries_def :
    dsCountSeries R = mk fun t : ℕ ↦ (Nat.Partition.dsCountInt ((t : ℤ) - 1) : R) := rfl
@[simp] theorem coeff_dsCountSeries (t : ℕ) :
    coeff t (dsCountSeries R) = (Nat.Partition.dsCountInt ((t : ℤ) - 1) : R) := by
  rw [dsCountSeries_def, coeff_mk]
@[simp] theorem constantCoeff_dsCountSeries : constantCoeff (dsCountSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dsCountSeries]; simp
/-- Ordinary generating series $G(X) = \sum_{t \ge 0} g(t - 1) X^t \in R\llbracket X \rrbracket$. -/
noncomputable def dsHookCountSumSeries : R⟦X⟧ :=
  mk fun t : ℕ ↦ (Nat.Partition.dsHookCountSumInt ((t : ℤ) - 1) : R)
theorem dsHookCountSumSeries_def :
    dsHookCountSumSeries R = mk fun t : ℕ ↦ (Nat.Partition.dsHookCountSumInt ((t : ℤ) - 1) : R) :=
  rfl
@[simp] theorem coeff_dsHookCountSumSeries (t : ℕ) :
    coeff t (dsHookCountSumSeries R) = (Nat.Partition.dsHookCountSumInt ((t : ℤ) - 1) : R) := by
  rw [dsHookCountSumSeries_def, coeff_mk]
@[simp] theorem constantCoeff_dsHookCountSumSeries :
    constantCoeff (dsHookCountSumSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dsHookCountSumSeries]; simp
/-- Ordinary generating series $H(X) = \sum_{t \ge 0} h(t - 1) X^t \in R\llbracket X \rrbracket$. -/
noncomputable def dsSizeSumSeries : R⟦X⟧ :=
  mk fun t : ℕ ↦ (Nat.Partition.dsSizeSumInt ((t : ℤ) - 1) : R)
theorem dsSizeSumSeries_def :
    dsSizeSumSeries R = mk fun t : ℕ ↦ (Nat.Partition.dsSizeSumInt ((t : ℤ) - 1) : R) := rfl
@[simp] theorem coeff_dsSizeSumSeries (t : ℕ) :
    coeff t (dsSizeSumSeries R) = (Nat.Partition.dsSizeSumInt ((t : ℤ) - 1) : R) := by
  rw [dsSizeSumSeries_def, coeff_mk]
@[simp] theorem constantCoeff_dsSizeSumSeries : constantCoeff (dsSizeSumSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dsSizeSumSeries]; simp
end Semiring

section CommRing
variable (R : Type*) [CommRing R]

private theorem coeff_X_mul_eq (n : ℕ) (φ : R⟦X⟧) :
    coeff n (X * φ) = if n = 0 then 0 else coeff (n - 1) φ := by cases n <;> simp

/-- Formal generating-function equation $(1 - X - X^3) F(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem mul_dsCountSeries : (1 - X - X ^ 3 : R⟦X⟧) * dsCountSeries R = 1 := by
  ext n
  have hmul : (1 - X - X ^ 3 : R⟦X⟧) * dsCountSeries R =
      dsCountSeries R - X * dsCountSeries R - X ^ 3 * dsCountSeries R := by ring
  rw [hmul, coeff_one]
  rcases lt_or_ge n 3 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp [coeff_X_pow_mul']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [map_sub, coeff_X_mul_eq, coeff_X_pow_mul', coeff_dsCountSeries,
      ite_eq_right (by omega : m + 3 ≠ 0), ite_eq_left (by omega : 3 ≤ m + 3)]
    have hrec := Nat.Partition.dsCountInt_recurrence (t := ((m + 2 : ℕ) : ℤ)) (by omega)
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 3 = (m : ℤ) - 1 by omega] at hrec
    rw [show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      congrArg (Nat.cast (R := R)) hrec]
    simp
/-- Over any commutative ring $R$, `dsCountSeries R` equals `(1 - X - X ^ 3).invOfUnit 1`. -/
theorem dsCountSeries_eq_invOfUnit :
    dsCountSeries R = (1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
  have hconst : constantCoeff (1 - X - X ^ 3 : R⟦X⟧) = ((1 : Rˣ) : R) := by
    simp [map_sub, map_pow]
  have h := congrArg ((1 - X - X ^ 3 : R⟦X⟧).invOfUnit 1 * ·) (mul_dsCountSeries R)
  rwa [mul_one, ← mul_assoc, invOfUnit_mul _ 1 hconst, one_mul] at h
/-- Formal generating-function equation $(1 - X - X^3) G(X) = X^3 F(X)$ (`\eqref{geq}`). -/
theorem mul_dsHookCountSumSeries_eq_geq :
    (1 - X - X ^ 3 : R⟦X⟧) * dsHookCountSumSeries R = X ^ 3 * dsCountSeries R := by
  ext n
  have hmul : (1 - X - X ^ 3 : R⟦X⟧) * dsHookCountSumSeries R =
      dsHookCountSumSeries R - X * dsHookCountSumSeries R - X ^ 3 * dsHookCountSumSeries R := by
    ring
  rw [hmul]
  rcases lt_or_ge n 3 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp [coeff_X_pow_mul']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [map_sub, coeff_X_mul_eq, coeff_X_pow_mul', coeff_dsHookCountSumSeries,
      coeff_dsCountSeries, ite_eq_right (by omega : m + 3 ≠ 0),
      ite_eq_left (by omega : 3 ≤ m + 3)]
    have hrec := Nat.Partition.dsHookCountSumInt_recurrence (t := ((m + 2 : ℕ) : ℤ)) (by omega)
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 3 = (m : ℤ) - 1 by omega] at hrec
    rw [show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      congrArg (Nat.cast (R := R)) hrec]
    push_cast; ring
/-- Formal identity $(1 - X - X^3)^2 G(X) = X^3$ in $R\llbracket X \rrbracket$. -/
theorem sq_mul_dsHookCountSumSeries :
    (1 - X - X ^ 3 : R⟦X⟧) ^ 2 * dsHookCountSumSeries R = X ^ 3 := by
  calc (1 - X - X ^ 3 : R⟦X⟧) ^ 2 * dsHookCountSumSeries R
      = (1 - X - X ^ 3 : R⟦X⟧) * ((1 - X - X ^ 3 : R⟦X⟧) * dsHookCountSumSeries R) := by ring
    _ = (1 - X - X ^ 3 : R⟦X⟧) * (X ^ 3 * dsCountSeries R) := by
        rw [mul_dsHookCountSumSeries_eq_geq]
    _ = X ^ 3 * ((1 - X - X ^ 3 : R⟦X⟧) * dsCountSeries R) := by ring
    _ = X ^ 3 := by rw [mul_dsCountSeries, mul_one]

/-- Formal generating-function equation
$(1 + X + X^3) H(X) = 2 X^3 G(X) + (2 X^2 + 2 X^4) G'(X) + X^3 F(X)$ (`\eqref{heq}`). -/
theorem mul_dsSizeSumSeries_eq_heq :
    (1 + X + X ^ 3 : R⟦X⟧) * dsSizeSumSeries R =
      2 * X ^ 3 * dsHookCountSumSeries R +
        (2 * X ^ 2 + 2 * X ^ 4) * d⁄dX (dsHookCountSumSeries R) +
        X ^ 3 * dsCountSeries R := by
  ext n
  have hlhs : (1 + X + X ^ 3 : R⟦X⟧) * dsSizeSumSeries R =
      dsSizeSumSeries R + X * dsSizeSumSeries R + X ^ 3 * dsSizeSumSeries R := by ring
  have hrhs : 2 * X ^ 3 * dsHookCountSumSeries R +
        (2 * X ^ 2 + 2 * X ^ 4) * d⁄dX (dsHookCountSumSeries R) + X ^ 3 * dsCountSeries R =
      (X ^ 3 * dsHookCountSumSeries R + X ^ 3 * dsHookCountSumSeries R) +
        ((X ^ 2 * d⁄dX (dsHookCountSumSeries R) + X ^ 2 * d⁄dX (dsHookCountSumSeries R)) +
          (X ^ 4 * d⁄dX (dsHookCountSumSeries R) + X ^ 4 * d⁄dX (dsHookCountSumSeries R))) +
        X ^ 3 * dsCountSeries R := by ring
  rw [hlhs, hrhs]
  rcases lt_or_ge n 4 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
    · simp
    · simp [coeff_X_pow_mul']
    · simp [coeff_X_pow_mul', coeff_derivative]
    · simp [coeff_X_pow_mul', coeff_derivative]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [map_add, coeff_X_mul_eq, coeff_X_pow_mul', coeff_derivative,
      ite_eq_right (by omega : m + 4 ≠ 0), ite_eq_left (by omega : 3 ≤ m + 4),
      ite_eq_left (by omega : 2 ≤ m + 4), ite_eq_left (by omega : 4 ≤ m + 4),
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega,
      coeff_dsSizeSumSeries, coeff_dsHookCountSumSeries, coeff_dsCountSeries]
    have hrec := Nat.Partition.dsSizeSumInt_recurrence_add (t := ((m + 3 : ℕ) : ℤ)) (by omega)
    rw [show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
      show ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) by omega, Int.toNat_natCast] at hrec
    rw [show ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) by omega,
      show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ← Nat.cast_add, ← Nat.cast_add, hrec]
    have h2m : ((2 * (m + 3) - 2 : ℕ) : R) = 2 * ((m : R) + 3) - 2 := by
      have hcast := congrArg (Nat.cast (R := R)) (show 2 * (m + 3) = (2 * (m + 3) - 2) + 2 by omega)
      push_cast at hcast; exact eq_sub_of_add_eq hcast.symm
    push_cast; rw [h2m]; ring

/-- Polynomial clearing identity for $H(X)$ (`\eqref{egen3}`) over any commutative ring $R$:
$(1 + X + X^3)(1 - X - X^3)^3 H(X) = (1 + 4X - X^2 + 6X^3 + 4X^4 + 5X^6) X^3$. -/
theorem mul_dsSizeSumSeries_eq :
    (1 + X + X ^ 3 : R⟦X⟧) * (1 - X - X ^ 3 : R⟦X⟧) ^ 3 * dsSizeSumSeries R =
      (1 + 4 * X - X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 6) * X ^ 3 := by
  set P : R⟦X⟧ := 1 - X - X ^ 3; set F := dsCountSeries R
  set G := dsHookCountSumSeries R; set H := dsSizeSumSeries R
  have hPF : P * F = 1 := mul_dsCountSeries R
  have hP2G : P ^ 2 * G = X ^ 3 := sq_mul_dsHookCountSumSeries R
  have hdP : d⁄dX P = -1 - 3 * X ^ 2 := by
    have hpow : d⁄dX (X ^ 3 : R⟦X⟧) = 3 * X ^ 2 := by rw [derivative_pow, derivative_X]; ring
    simp only [P, map_sub, derivative_one, derivative_X, hpow]; ring
  have hdX3 : d⁄dX (P ^ 2 * G) = 3 * X ^ 2 := by rw [hP2G, derivative_pow, derivative_X]; ring
  have hdP2G : d⁄dX (P ^ 2 * G) = P ^ 2 * d⁄dX G + 2 * P * (-1 - 3 * X ^ 2) * G := by
    rw [Derivation.leibniz, derivative_pow, hdP]; simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  have hP3dG : P ^ 3 * d⁄dX G = 3 * X ^ 2 * P - 2 * (-1 - 3 * X ^ 2) * X ^ 3 := by
    have h1 : P * d⁄dX (P ^ 2 * G) = 3 * X ^ 2 * P := by
      rw [mul_comm (3 * X ^ 2) P]; exact congrArg (P * ·) hdX3
    rw [hdP2G] at h1
    have h2 : P * (P ^ 2 * d⁄dX G + 2 * P * (-1 - 3 * X ^ 2) * G) =
        P ^ 3 * d⁄dX G + 2 * (-1 - 3 * X ^ 2) * (P ^ 2 * G) := by ring
    rw [h2, hP2G] at h1; exact eq_sub_of_add_eq h1
  have hheq := congrArg (P ^ 3 * ·) (mul_dsSizeSumSeries_eq_heq R)
  have hcalc : P ^ 3 * (2 * X ^ 3 * G + (2 * X ^ 2 + 2 * X ^ 4) * d⁄dX G + X ^ 3 * F) =
      2 * X ^ 3 * (P * (P ^ 2 * G)) + (2 * X ^ 2 + 2 * X ^ 4) * (P ^ 3 * d⁄dX G) +
        X ^ 3 * (P ^ 2 * (P * F)) := by ring
  rw [hcalc, hP2G, hP3dG, hPF] at hheq
  have hlin : (1 + X + X ^ 3 : R⟦X⟧) * P ^ 3 * H = P ^ 3 * ((1 + X + X ^ 3 : R⟦X⟧) * H) := by ring
  rw [hlin, hheq]; simp only [P]; ring
end CommRing

section Field

variable (K : Type*) [Field K]

/-- **Count generating function (`\eqref{egen1}`)**:
$\sum_{t \ge 0} f(t - 1) X^t = (1 - X - X^3)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem dsCountSeries_eq_inv : dsCountSeries K = (1 - X - X ^ 3 : K⟦X⟧)⁻¹ := by
  have hconst : constantCoeff (1 - X - X ^ 3 : K⟦X⟧) ≠ 0 := by simp [map_sub, map_pow]
  rw [eq_inv_iff_mul_eq_one hconst, mul_comm]; exact mul_dsCountSeries K
/-- **Hook-count generating function (`\eqref{geq}`)**:
$G(X) = X^3 F(X) (1 - X - X^3)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem dsHookCountSumSeries_eq_geq :
    dsHookCountSumSeries K = X ^ 3 * dsCountSeries K * (1 - X - X ^ 3 : K⟦X⟧)⁻¹ := by
  have hconst : constantCoeff (1 - X - X ^ 3 : K⟦X⟧) ≠ 0 := by simp [map_sub, map_pow]
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]; exact mul_dsHookCountSumSeries_eq_geq K
/-- **Hook-count generating function (`\eqref{egen2}`)**:
$\sum_{t \ge 0} g(t - 1) X^t = X^3 ((1 - X - X^3)^2)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem dsHookCountSumSeries_eq :
    dsHookCountSumSeries K = X ^ 3 * ((1 - X - X ^ 3 : K⟦X⟧) ^ 2)⁻¹ := by
  have hconst : constantCoeff ((1 - X - X ^ 3 : K⟦X⟧) ^ 2) ≠ 0 := by simp [map_pow, map_sub]
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]; exact sq_mul_dsHookCountSumSeries K
/-- **Size-sum generating function (`\eqref{heq}`)**:
$H(X) = (2 X^3 G(X) + (2 X^2 + 2 X^4) G'(X) + X^3 F(X)) (1 + X + X^3)^{-1}$. -/
theorem dsSizeSumSeries_eq_heq :
    dsSizeSumSeries K =
      (2 * X ^ 3 * dsHookCountSumSeries K +
          (2 * X ^ 2 + 2 * X ^ 4) * d⁄dX (dsHookCountSumSeries K) +
          X ^ 3 * dsCountSeries K) * (1 + X + X ^ 3 : K⟦X⟧)⁻¹ := by
  have hconst : constantCoeff (1 + X + X ^ 3 : K⟦X⟧) ≠ 0 := by simp [map_add, map_pow]
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]; exact mul_dsSizeSumSeries_eq_heq K
/-- **Size-sum generating function (`\eqref{egen3}`)**: $\sum_{t \ge 0} h(t - 1) X^t =
(1 + 4X - X^2 + 6X^3 + 4X^4 + 5X^6) X^3 ((1 + X + X^3)(1 - X - X^3)^3)^{-1}$. -/
theorem dsSizeSumSeries_eq :
    dsSizeSumSeries K =
      (1 + 4 * X - X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 6) * X ^ 3 *
        ((1 + X + X ^ 3 : K⟦X⟧) * (1 - X - X ^ 3 : K⟦X⟧) ^ 3)⁻¹ := by
  have hconst : constantCoeff ((1 + X + X ^ 3 : K⟦X⟧) * (1 - X - X ^ 3 : K⟦X⟧) ^ 3) ≠ 0 := by
    simp [map_mul, map_pow, map_add, map_sub]
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]; exact mul_dsSizeSumSeries_eq K
end Field

section Topological
open scoped _root_.PowerSeries.WithPiTopology
/-- Convergence of $\sum_{t \ge 0} f(t - 1) X^t$ to $(1 - X - X^3)^{-1}$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_monomial_dsCountSeries (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun t : ℕ ↦ monomial t (Nat.Partition.dsCountInt ((t : ℤ) - 1) : K))
      (1 - X - X ^ 3 : K⟦X⟧)⁻¹ := by
  rw [← dsCountSeries_eq_inv K]; simpa using hasSum_of_monomials_self (dsCountSeries K)
/-- Convergence of $\sum_{t \ge 0} g(t - 1) X^t$ to $X^3 ((1 - X - X^3)^2)^{-1}$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_monomial_dsHookCountSumSeries (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun t : ℕ ↦ monomial t (Nat.Partition.dsHookCountSumInt ((t : ℤ) - 1) : K))
      (X ^ 3 * ((1 - X - X ^ 3 : K⟦X⟧) ^ 2)⁻¹) := by
  rw [← dsHookCountSumSeries_eq K]; simpa using hasSum_of_monomials_self (dsHookCountSumSeries K)
/-- Convergence of $\sum_{t \ge 0} h(t - 1) X^t$ to
$(1 + 4X - X^2 + 6X^3 + 4X^4 + 5X^6) X^3 ((1 + X + X^3)(1 - X - X^3)^3)^{-1}$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_monomial_dsSizeSumSeries (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun t : ℕ ↦ monomial t (Nat.Partition.dsSizeSumInt ((t : ℤ) - 1) : K))
      ((1 + 4 * X - X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 6) * X ^ 3 *
        ((1 + X + X ^ 3 : K⟦X⟧) * (1 - X - X ^ 3 : K⟦X⟧) ^ 3)⁻¹) := by
  rw [← dsSizeSumSeries_eq K]; simpa using hasSum_of_monomials_self (dsSizeSumSeries K)
end Topological

end PowerSeries

namespace Nat.Partition
open _root_.Nat.Partition

/-! ### Concrete Witnesses for $f(t)$, $g(t)$, and $h(t)$ at $t = 3, 4, 5, 6$ -/

@[simp] theorem dsHookCountSum_three : dsHookCountSum 3 = 2 := by
  rw [dsHookCountSum_recurrence (by decide : 3 ≤ 3)]; simp
@[simp] theorem dsHookCountSum_four : dsHookCountSum 4 = 3 := by
  rw [dsHookCountSum_recurrence (by decide : 3 ≤ 4)]; simp
@[simp] theorem dsHookCountSum_five : dsHookCountSum 5 = 6 := by
  rw [dsHookCountSum_recurrence (by decide : 3 ≤ 5)]; simp
@[simp] theorem dsHookCountSum_six : dsHookCountSum 6 = 11 := by
  rw [dsHookCountSum_recurrence (by decide : 3 ≤ 6)]; simp
@[simp] theorem dsSizeSum_three : dsSizeSum 3 = 6 := by
  rw [dsSizeSum_recurrence (by decide : 3 ≤ 3)]; simp
@[simp] theorem dsSizeSum_four : dsSizeSum 4 = 11 := by
  rw [dsSizeSum_recurrence (by decide : 3 ≤ 4)]; simp
@[simp] theorem dsSizeSum_five : dsSizeSum 5 = 28 := by
  rw [dsSizeSum_recurrence (by decide : 3 ≤ 5)]; simp
@[simp] theorem dsSizeSum_six : dsSizeSum 6 = 61 := by
  rw [dsSizeSum_recurrence (by decide : 3 ≤ 6)]; simp

/-- Concrete witness verifying `(dsCount t, dsHookCountSum t, dsSizeSum t)` for `t = 3, 4, 5, 6`. -/
theorem witness_dsStats_three_to_six :
    (dsCount 3, dsHookCountSum 3, dsSizeSum 3) = (3, 2, 6) ∧
      (dsCount 4, dsHookCountSum 4, dsSizeSum 4) = (4, 3, 11) ∧
      (dsCount 5, dsHookCountSum 5, dsSizeSum 5) = (6, 6, 28) ∧
      (dsCount 6, dsHookCountSum 6, dsSizeSum 6) = (9, 11, 61) := by
  simp

end Nat.Partition

end Papers.arxiv_2503_00896
