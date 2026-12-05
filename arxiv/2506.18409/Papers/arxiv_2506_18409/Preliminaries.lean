module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.EReal.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Preliminaries on the Supremum of a Real Sequence

This module formalizes Subsection 2.1 ("Basic results on the supremum of a real sequence") of
Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`).

## Main declarations

* `Papers.arxiv_2506_18409.seqSup`, `seqSupReal`, `seqLimsup` — supremum and limit superior of
  a real sequence in `EReal` (together with real-valued projection for bounded-above sequences).
* `Papers.arxiv_2506_18409.LambdaSet` — set of sequences with finite supremum, characterized
  by `mem_lambdaSet_iff_bddAbove` and `mem_lambdaSet_iff_seqLimsup_lt_top`.
* `Papers.arxiv_2506_18409.argmaxSet` — set of indices achieving `seqSup`.
* `Papers.arxiv_2506_18409.deltaSet`, `deltaStrictSet`, `kInf`, `ksInf`, `kNat`, `ksNat` —
  prefix-dominates-tail index sets and their `ℕ∞` and `ℕ` infima (with `kNat` used for
  `min argmax(u)` in `algomaingen` and `algomaincst`).
* `Papers.arxiv_2506_18409.rSet`, `rStrictSet` — indices where terms dominate `seqLimsup`.
* `notin_lambdaSet_eq_empty`, `deltaStrictSet_nonempty_iff_rStrictSet_nonempty`,
  `deltaSet_nonempty_iff_rSet_nonempty`, `deltaStrictSet_eq_empty_iff_seqSup_eq_seqLimsup`,
  `argmaxSet_subset_deltaSet`, `argmaxSet_nonempty_iff_deltaSet_nonempty`,
  `kInf_eq_sInf_argmaxSet`, `seqSup_eq_seqLimsup_of_argmaxSet_empty_or_unbounded`,
  `ksInf_eq_greatest_argmaxSet`.

## Source correspondence

* Notations (`\mathfrak{s}(u)`, `\boldsymbol{\ell}(u)`, `\Lambda`, `\Delta_u^s`, `\mathbf{K}_u^s`,
  `\mathrm{R}_u^s`) — `seqSup`, `seqLimsup`, `LambdaSet`, `deltaStrictSet`, `ksInf`, `rStrictSet`.
* Asymptotic characterization of `\Lambda` (Subsection 2.1, line 199) —
  `mem_lambdaSet_iff_seqLimsup_lt_top`.
* `argmax` (preamble and items 1–4) — `notin_lambdaSet_eq_empty`,
  `deltaStrictSet_nonempty_iff_rStrictSet_nonempty`,
  `deltaStrictSet_eq_empty_iff_seqSup_eq_seqLimsup`,
  `seqSup_eq_seqLimsup_of_argmaxSet_empty_or_unbounded`, `ksInf_eq_greatest_argmaxSet`.
* Auxiliary minimum-argmax characterization used by `algomaingen` and `algomaincst`
  (`\mathbf{K}_u = \min \mathrm{Argmax}(u)`) — `deltaSet`, `kInf`, `kNat`,
  `argmaxSet_subset_deltaSet`, `argmaxSet_nonempty_iff_deltaSet_nonempty`,
  `kInf_eq_sInf_argmaxSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open Filter Set

/-! ### Core definitions and definitional equations -/

/-- The supremum of a real sequence `u : ℕ → ℝ` in `EReal`. -/
def seqSup (u : ℕ → ℝ) : EReal :=
  ⨆ n : ℕ, (u n : EReal)

/-- Definition lemma for `seqSup`. -/
theorem seqSup_def (u : ℕ → ℝ) : seqSup u = ⨆ n : ℕ, (u n : EReal) :=
  rfl

/-- Real-valued projection of `seqSup u`. -/
def seqSupReal (u : ℕ → ℝ) : ℝ :=
  (seqSup u).toReal

/-- Definition lemma for `seqSupReal`. -/
theorem seqSupReal_def (u : ℕ → ℝ) : seqSupReal u = (seqSup u).toReal :=
  rfl

/-- The limit superior of a real sequence `u : ℕ → ℝ` in `EReal` along `Filter.atTop`. -/
def seqLimsup (u : ℕ → ℝ) : EReal :=
  Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop

/-- Definition lemma for `seqLimsup`. -/
theorem seqLimsup_def (u : ℕ → ℝ) :
    seqLimsup u = Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop :=
  rfl

/-- The set `Λ` of real sequences whose supremum is finite (`< +∞`). -/
def LambdaSet : Set (ℕ → ℝ) :=
  {u | seqSup u < ⊤}

/-- Definition lemma for `LambdaSet`. -/
theorem LambdaSet_def : LambdaSet = {u | seqSup u < ⊤} :=
  rfl

/-- Membership characterization for `LambdaSet`. -/
@[simp, grind =]
theorem mem_lambdaSet_iff {u : ℕ → ℝ} : u ∈ LambdaSet ↔ seqSup u < ⊤ :=
  Iff.rfl

/-- The set `Argmax(u)` of natural indices achieving the supremum `seqSup u`. -/
def argmaxSet (u : ℕ → ℝ) : Set ℕ :=
  {n | (u n : EReal) = seqSup u}

/-- Definition lemma for `argmaxSet`. -/
theorem argmaxSet_def (u : ℕ → ℝ) : argmaxSet u = {n | (u n : EReal) = seqSup u} :=
  rfl

/-- Membership characterization for `argmaxSet`. -/
@[simp, grind =]
theorem mem_argmaxSet_iff {u : ℕ → ℝ} {n : ℕ} : n ∈ argmaxSet u ↔ (u n : EReal) = seqSup u :=
  Iff.rfl

/-- The set `Δ_u` of indices `k` where the prefix max up to `k` dominates the tail sup after `k`. -/
def deltaSet (u : ℕ → ℝ) : Set ℕ :=
  {k | (⨆ j : Fin (k + 1), (u j : EReal)) ≥ ⨆ j : {j : ℕ // k < j}, (u j : EReal)}

/-- Definition lemma for `deltaSet`. -/
theorem deltaSet_def (u : ℕ → ℝ) :
    deltaSet u =
      {k | (⨆ j : Fin (k + 1), (u j : EReal)) ≥ ⨆ j : {j : ℕ // k < j}, (u j : EReal)} :=
  rfl

/-- Membership characterization for `deltaSet`. -/
@[simp, grind =]
theorem mem_deltaSet_iff {u : ℕ → ℝ} {k : ℕ} :
    k ∈ deltaSet u ↔
      ⨆ j : {j : ℕ // k < j}, (u j : EReal) ≤ ⨆ j : Fin (k + 1), (u j : EReal) :=
  Iff.rfl

/-- The set `Δ_u^s` of indices `k` where the prefix max strictly exceeds the tail sup after `k`. -/
def deltaStrictSet (u : ℕ → ℝ) : Set ℕ :=
  {k | (⨆ j : Fin (k + 1), (u j : EReal)) > ⨆ j : {j : ℕ // k < j}, (u j : EReal)}

/-- Definition lemma for `deltaStrictSet`. -/
theorem deltaStrictSet_def (u : ℕ → ℝ) :
    deltaStrictSet u =
      {k | (⨆ j : Fin (k + 1), (u j : EReal)) > ⨆ j : {j : ℕ // k < j}, (u j : EReal)} :=
  rfl

/-- Membership characterization for `deltaStrictSet`. -/
@[simp, grind =]
theorem mem_deltaStrictSet_iff {u : ℕ → ℝ} {k : ℕ} :
    k ∈ deltaStrictSet u ↔
      ⨆ j : {j : ℕ // k < j}, (u j : EReal) < ⨆ j : Fin (k + 1), (u j : EReal) :=
  Iff.rfl

/-- The infimum `K_u` of `Δ_u` in `ℕ∞`. -/
def kInf (u : ℕ → ℝ) : ℕ∞ :=
  sInf ((↑) '' deltaSet u)

/-- Definition lemma for `kInf`. -/
theorem kInf_def (u : ℕ → ℝ) : kInf u = sInf ((↑) '' deltaSet u) :=
  rfl

/-- The infimum `K_u^s` of `Δ_u^s` in `ℕ∞`. -/
def ksInf (u : ℕ → ℝ) : ℕ∞ :=
  sInf ((↑) '' deltaStrictSet u)

/-- Definition lemma for `ksInf`. -/
theorem ksInf_def (u : ℕ → ℝ) : ksInf u = sInf ((↑) '' deltaStrictSet u) :=
  rfl

/-- The natural infimum of `Δ_u` (equals `0` when `Δ_u` is empty). -/
def kNat (u : ℕ → ℝ) : ℕ :=
  sInf (deltaSet u)

/-- Definition lemma for `kNat`. -/
theorem kNat_def (u : ℕ → ℝ) : kNat u = sInf (deltaSet u) :=
  rfl

/-- The natural infimum of `Δ_u^s` (equals `0` when `Δ_u^s` is empty). -/
def ksNat (u : ℕ → ℝ) : ℕ :=
  sInf (deltaStrictSet u)

/-- Definition lemma for `ksNat`. -/
theorem ksNat_def (u : ℕ → ℝ) : ksNat u = sInf (deltaStrictSet u) :=
  rfl

/-- The set `R_u` of indices `k` where `u k ≥ seqLimsup u`. -/
def rSet (u : ℕ → ℝ) : Set ℕ :=
  {k | seqLimsup u ≤ (u k : EReal)}

/-- Definition lemma for `rSet`. -/
theorem rSet_def (u : ℕ → ℝ) : rSet u = {k | seqLimsup u ≤ (u k : EReal)} :=
  rfl

/-- Membership characterization for `rSet`. -/
@[simp, grind =]
theorem mem_rSet_iff {u : ℕ → ℝ} {k : ℕ} : k ∈ rSet u ↔ seqLimsup u ≤ (u k : EReal) :=
  Iff.rfl

/-- The set `R_u^s` of indices `k` where `u k > seqLimsup u`. -/
def rStrictSet (u : ℕ → ℝ) : Set ℕ :=
  {k | seqLimsup u < (u k : EReal)}

/-- Definition lemma for `rStrictSet`. -/
theorem rStrictSet_def (u : ℕ → ℝ) : rStrictSet u = {k | seqLimsup u < (u k : EReal)} :=
  rfl

/-- Membership characterization for `rStrictSet`. -/
@[simp, grind =]
theorem mem_rStrictSet_iff {u : ℕ → ℝ} {k : ℕ} : k ∈ rStrictSet u ↔ seqLimsup u < (u k : EReal) :=
  Iff.rfl

/-! ### Basic API for `seqSup`, `seqSupReal`, `LambdaSet`, `argmaxSet`, and `kInf`/`ksInf` -/

/-- Every term `(u n : EReal)` is bounded above by `seqSup u`. -/
theorem le_seqSup (u : ℕ → ℝ) (n : ℕ) : (u n : EReal) ≤ seqSup u :=
  le_iSup (fun m ↦ (u m : EReal)) n

/-- `seqSup u` is never `⊥` since `u 0 : EReal` lies below it. -/
@[simp]
theorem seqSup_ne_bot (u : ℕ → ℝ) : seqSup u ≠ ⊥ := by
  intro hbot
  have h0 : (u 0 : EReal) ≤ ⊥ := hbot ▸ le_seqSup u 0
  exact EReal.coe_ne_bot (u 0) (le_bot_iff.mp h0)

/-- `⊥ < seqSup u` for every sequence `u`. -/
@[simp]
theorem bot_lt_seqSup (u : ℕ → ℝ) : ⊥ < seqSup u :=
  bot_lt_iff_ne_bot.mpr (seqSup_ne_bot u)

/-- Every prefix supremum over `Fin (k + 1)` is attained at some index `j ≤ k`. -/
private theorem exists_eq_prefixSup (u : ℕ → ℝ) (k : ℕ) :
    ∃ j ≤ k, (u j : EReal) = ⨆ i : Fin (k + 1), (u i : EReal) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (k + 1) ↦ (u i : EReal))
  exact ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩

/-- `seqSup u` splits as the maximum of the prefix supremum up to `k` and the tail supremum
strictly past `k`. -/
theorem prefixSup_sup_tailSup_eq_seqSup (u : ℕ → ℝ) (k : ℕ) :
    (⨆ j : Fin (k + 1), (u j : EReal)) ⊔ (⨆ j : {j : ℕ // k < j}, (u j : EReal)) =
      seqSup u := by
  apply le_antisymm
  · refine sup_le (iSup_le fun j ↦ le_seqSup u j.1) (iSup_le fun j ↦ le_seqSup u j.1)
  · refine iSup_le fun n ↦ ?_
    rcases le_or_gt n k with hle | hlt
    · exact le_sup_of_le_left
        (le_iSup (fun j : Fin (k + 1) ↦ (u j : EReal)) ⟨n, Nat.lt_succ_of_le hle⟩)
    · exact le_sup_of_le_right
        (le_iSup (fun j : {j : ℕ // k < j} ↦ (u j : EReal)) ⟨n, hlt⟩)

/-- `u ∈ LambdaSet` iff the range of `u` in `ℝ` is bounded above. -/
theorem mem_lambdaSet_iff_bddAbove {u : ℕ → ℝ} :
    u ∈ LambdaSet ↔ BddAbove (Set.range u) := by
  constructor
  · intro hu
    have hne : seqSup u ≠ ⊤ := ne_of_lt hu
    refine ⟨seqSupReal u, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : (u n : EReal) ≤ seqSup u := le_seqSup u n
    have h2 : seqSup u = (seqSupReal u : EReal) :=
      (EReal.coe_toReal hne (seqSup_ne_bot u)).symm
    rw [h2, EReal.coe_le_coe_iff] at h1
    exact h1
  · rintro ⟨M, hM⟩
    have hle : seqSup u ≤ (M : EReal) := by
      refine iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr ?_
      exact hM ⟨n, rfl⟩
    exact lt_of_le_of_lt hle (EReal.coe_lt_top M)

/-- When `u ∈ LambdaSet`, `(seqSupReal u : EReal) = seqSup u`. -/
@[simp]
theorem coe_seqSupReal {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    (seqSupReal u : EReal) = seqSup u :=
  EReal.coe_toReal (ne_of_lt hu) (seqSup_ne_bot u)

/-- When `u ∈ LambdaSet`, every term `u n` is at most `seqSupReal u`. -/
theorem le_seqSupReal {u : ℕ → ℝ} (hu : u ∈ LambdaSet) (n : ℕ) :
    u n ≤ seqSupReal u := by
  rw [← EReal.coe_le_coe_iff, coe_seqSupReal hu]
  exact le_seqSup u n

/-- When `u ∈ LambdaSet`, `seqSupReal u ≤ M` whenever `∀ n, u n ≤ M`. -/
theorem seqSupReal_le {u : ℕ → ℝ} {M : ℝ} (hM : ∀ n, u n ≤ M) :
    seqSupReal u ≤ M := by
  have hu : u ∈ LambdaSet := mem_lambdaSet_iff_bddAbove.mpr ⟨M, Set.forall_mem_range.mpr hM⟩
  rw [← EReal.coe_le_coe_iff, coe_seqSupReal hu]
  exact iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (hM n)

/-- `n ∈ argmaxSet u` iff `u n` dominates all terms `u m` in `EReal` (equivalently in `ℝ`). -/
theorem mem_argmaxSet_iff_forall_le {u : ℕ → ℝ} {n : ℕ} :
    n ∈ argmaxSet u ↔ ∀ m : ℕ, u m ≤ u n := by
  constructor
  · intro hn m
    rw [mem_argmaxSet_iff] at hn
    rw [← EReal.coe_le_coe_iff, hn]
    exact le_seqSup u m
  · intro h
    rw [mem_argmaxSet_iff]
    exact le_antisymm (le_seqSup u n) (iSup_le fun m ↦ EReal.coe_le_coe_iff.mpr (h m))

/-- `deltaStrictSet u` is a subset of `deltaSet u`. -/
theorem deltaStrictSet_subset_deltaSet (u : ℕ → ℝ) : deltaStrictSet u ⊆ deltaSet u :=
  fun _ hk ↦ le_of_lt ((mem_deltaStrictSet_iff).mp hk)

/-- `rStrictSet u` is a subset of `rSet u`. -/
theorem rStrictSet_subset_rSet (u : ℕ → ℝ) : rStrictSet u ⊆ rSet u :=
  fun _ hk ↦ le_of_lt ((mem_rStrictSet_iff).mp hk)

/-- `kInf u < ⊤` iff `(deltaSet u).Nonempty`. -/
theorem kInf_lt_top_iff {u : ℕ → ℝ} : kInf u < ⊤ ↔ (deltaSet u).Nonempty := by
  rw [kInf_def, lt_top_iff_ne_top]
  constructor
  · intro hne
    by_contra hne'
    rw [Set.not_nonempty_iff_eq_empty] at hne'
    simp [hne'] at hne
  · rintro ⟨k, hk⟩
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨k, hk, rfl⟩) (ENat.natCast_lt_top k))

/-- `ksInf u < ⊤` iff `(deltaStrictSet u).Nonempty`. -/
theorem ksInf_lt_top_iff {u : ℕ → ℝ} : ksInf u < ⊤ ↔ (deltaStrictSet u).Nonempty := by
  rw [ksInf_def, lt_top_iff_ne_top]
  constructor
  · intro hne
    by_contra hne'
    rw [Set.not_nonempty_iff_eq_empty] at hne'
    simp [hne'] at hne
  · rintro ⟨k, hk⟩
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨k, hk, rfl⟩) (ENat.natCast_lt_top k))

/-- When `(deltaSet u).Nonempty`, `kNat u` belongs to `deltaSet u`. -/
theorem kNat_mem_deltaSet {u : ℕ → ℝ} (hu : (deltaSet u).Nonempty) : kNat u ∈ deltaSet u :=
  Nat.sInf_mem hu

/-- When `(deltaStrictSet u).Nonempty`, `ksNat u` belongs to `deltaStrictSet u`. -/
theorem ksNat_mem_deltaStrictSet {u : ℕ → ℝ} (hu : (deltaStrictSet u).Nonempty) :
    ksNat u ∈ deltaStrictSet u :=
  Nat.sInf_mem hu

/-- When `(deltaSet u).Nonempty`, `(kNat u : ℕ∞) = kInf u`. -/
theorem coe_kNat_eq_kInf {u : ℕ → ℝ} (hu : (deltaSet u).Nonempty) :
    (kNat u : ℕ∞) = kInf u := by
  rw [kNat_def, kInf_def, ENat.natCast_sInf hu, sInf_image]

/-- When `(deltaStrictSet u).Nonempty`, `(ksNat u : ℕ∞) = ksInf u`. -/
theorem coe_ksNat_eq_ksInf {u : ℕ → ℝ} (hu : (deltaStrictSet u).Nonempty) :
    (ksNat u : ℕ∞) = ksInf u := by
  rw [ksNat_def, ksInf_def, ENat.natCast_sInf hu, sInf_image]

/-- For `s : Set ℕ` nonempty, `(sInf s : ℕ∞) = sInf ((↑) '' s)`. -/
private theorem coe_sInf_nat_eq_sInf_image {s : Set ℕ} (hs : s.Nonempty) :
    ((sInf s : ℕ) : ℕ∞) = sInf (((↑) : ℕ → ℕ∞) '' s) := by
  rw [ENat.natCast_sInf hs, sInf_image]

/-! ### Section 2 propositions -/

/-- The limit superior never exceeds the supremum. -/
theorem seqLimsup_le_seqSup (u : ℕ → ℝ) : seqLimsup u ≤ seqSup u :=
  Filter.limsup_le_iSup

/-- Every tail supremum bounds `seqLimsup u` from above. -/
private theorem seqLimsup_le_tailSup (u : ℕ → ℝ) (k : ℕ) :
    seqLimsup u ≤ ⨆ j : {j : ℕ // k < j}, (u j : EReal) := by
  rw [seqLimsup_def, Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_le_of_le (k + 1) ?_
  refine iSup₂_le fun j hj ↦ ?_
  exact le_iSup (fun m : {m : ℕ // k < m} ↦ (u m : EReal)) ⟨j, Nat.lt_of_succ_le hj⟩

/-- Asymptotic characterization of `LambdaSet` (Subsection 2.1, line 199):
`u ∈ LambdaSet ↔ seqLimsup u < ⊤`. -/
theorem mem_lambdaSet_iff_seqLimsup_lt_top (u : ℕ → ℝ) :
    u ∈ LambdaSet ↔ seqLimsup u < ⊤ := by
  constructor
  · intro hu
    exact lt_of_le_of_lt (seqLimsup_le_seqSup u) hu
  · intro hlt
    rw [mem_lambdaSet_iff, seqSup_def]
    by_cases hbot : seqLimsup u = ⊥
    · have hev : ∀ᶠ n : ℕ in Filter.atTop, (u n : EReal) < (u 0 : EReal) := by
        refine Filter.eventually_lt_of_limsup_lt ?_
        rw [← seqLimsup_def, hbot]
        exact EReal.bot_lt_coe (u 0)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hprefix : ⨆ n : ℕ, (u n : EReal) ≤ ⨆ j : Fin (N + 1), (u j : EReal) := by
        refine iSup_le fun n ↦ ?_
        rcases lt_or_ge n N with hltN | hgeN
        · exact le_iSup (fun j : Fin (N + 1) ↦ (u j : EReal)) ⟨n, Nat.lt_succ_of_lt hltN⟩
        · have hlt0 : (u n : EReal) < (u 0 : EReal) := hN n hgeN
          exact hlt0.le.trans (le_iSup (fun j : Fin (N + 1) ↦ (u j : EReal)) ⟨0, Nat.succ_pos N⟩)
      obtain ⟨j, _, hj⟩ := exists_eq_prefixSup u N
      exact lt_of_le_of_lt (hprefix.trans hj.symm.le) (EReal.coe_lt_top (u j))
    · have hntop : seqLimsup u ≠ ⊤ := ne_of_lt hlt
      let ℓ : ℝ := (seqLimsup u).toReal
      have hcoe : seqLimsup u = (ℓ : EReal) := (EReal.coe_toReal hntop hbot).symm
      have hev : ∀ᶠ n : ℕ in Filter.atTop, (u n : EReal) < ((ℓ + 1 : ℝ) : EReal) := by
        refine Filter.eventually_lt_of_limsup_lt ?_
        rw [← seqLimsup_def, hcoe, EReal.coe_lt_coe_iff]
        linarith
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      obtain ⟨j, _, hj⟩ := exists_eq_prefixSup u N
      let M : ℝ := max (u j) (ℓ + 1)
      have hbound : ⨆ n : ℕ, (u n : EReal) ≤ (M : EReal) := by
        refine iSup_le fun n ↦ ?_
        rcases lt_or_ge n N with hltN | hgeN
        · have hle : (u n : EReal) ≤ ⨆ i : Fin (N + 1), (u i : EReal) :=
            le_iSup (fun i : Fin (N + 1) ↦ (u i : EReal)) ⟨n, Nat.lt_succ_of_lt hltN⟩
          rw [← hj] at hle
          exact hle.trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
        · exact (hN n hgeN).le.trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
      exact lt_of_le_of_lt hbound (EReal.coe_lt_top M)

/-- Unbounded sequences have empty `deltaSet`, `rSet`, `deltaStrictSet`, and `rStrictSet`. -/
theorem notin_lambdaSet_eq_empty (u : ℕ → ℝ) (hu : u ∉ LambdaSet) :
    deltaSet u = ∅ ∧ rSet u = ∅ ∧ deltaStrictSet u = ∅ ∧ rStrictSet u = ∅ := by
  have hlim : seqLimsup u = ⊤ := by
    rw [mem_lambdaSet_iff_seqLimsup_lt_top] at hu
    exact top_le_iff.mp (not_lt.mp hu)
  have hr : rSet u = ∅ := by
    ext k
    simp only [mem_rSet_iff, hlim, top_le_iff, EReal.coe_ne_top, Set.mem_empty_iff_false]
  have hrs : rStrictSet u = ∅ :=
    Set.eq_empty_of_subset_empty ((rStrictSet_subset_rSet u).trans hr.subset)
  have hdelta : deltaSet u = ∅ := by
    ext k
    simp only [Set.mem_empty_iff_false, iff_false, mem_deltaSet_iff, not_le]
    have htail : ⨆ j : {j : ℕ // k < j}, (u j : EReal) = ⊤ :=
      top_le_iff.mp (hlim ▸ seqLimsup_le_tailSup u k)
    obtain ⟨j, _, hj⟩ := exists_eq_prefixSup u k
    rw [htail, ← hj]
    exact EReal.coe_lt_top (u j)
  have hdeltas : deltaStrictSet u = ∅ :=
    Set.eq_empty_of_subset_empty ((deltaStrictSet_subset_deltaSet u).trans hdelta.subset)
  exact ⟨hdelta, hr, hdeltas, hrs⟩

/-- For `u ∈ LambdaSet`, `deltaStrictSet u` is nonempty iff `rStrictSet u` is nonempty. -/
theorem deltaStrictSet_nonempty_iff_rStrictSet_nonempty {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    (deltaStrictSet u).Nonempty ↔ (rStrictSet u).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_deltaStrictSet_iff] at hk
    obtain ⟨l, _, hl⟩ := exists_eq_prefixSup u k
    rw [← hl] at hk
    have hlt : seqLimsup u < (u l : EReal) :=
      lt_of_le_of_lt (seqLimsup_le_tailSup u k) hk
    exact ⟨l, hlt⟩
  · rintro ⟨k, hk⟩
    rw [mem_rStrictSet_iff] at hk
    by_cases hbot : seqLimsup u = ⊥
    · have hev : ∀ᶠ j : ℕ in Filter.atTop, (u j : EReal) < ((u 0 - 1 : ℝ) : EReal) := by
        refine Filter.eventually_lt_of_limsup_lt ?_
        rw [← seqLimsup_def, hbot]
        exact EReal.bot_lt_coe (u 0 - 1)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, ?_⟩
      rw [mem_deltaStrictSet_iff]
      have htail : ⨆ j : {j : ℕ // N < j}, (u j : EReal) ≤ ((u 0 - 1 : ℝ) : EReal) := by
        refine iSup_le fun j ↦ (hN j.1 j.2.le).le
      have hlt0 : ((u 0 - 1 : ℝ) : EReal) < (u 0 : EReal) := by
        rw [EReal.coe_lt_coe_iff]
        linarith
      have h0le : (u 0 : EReal) ≤ ⨆ j : Fin (N + 1), (u j : EReal) :=
        le_iSup (fun j : Fin (N + 1) ↦ (u j : EReal)) ⟨0, Nat.succ_pos N⟩
      exact lt_of_le_of_lt htail (lt_of_lt_of_le hlt0 h0le)
    · have hlt_top : seqLimsup u < ⊤ := (mem_lambdaSet_iff_seqLimsup_lt_top u).mp hu
      have hcoe : seqLimsup u = ((seqLimsup u).toReal : EReal) :=
        (EReal.coe_toReal (ne_of_lt hlt_top) hbot).symm
      have hlt_real : (seqLimsup u).toReal < u k := by
        rw [hcoe, EReal.coe_lt_coe_iff] at hk
        exact hk
      have hmid_gt : (seqLimsup u).toReal < (u k + (seqLimsup u).toReal) / 2 := by linarith
      have hmid_lt : (u k + (seqLimsup u).toReal) / 2 < u k := by linarith
      have hev : ∀ᶠ j : ℕ in Filter.atTop,
          (u j : EReal) < (((u k + (seqLimsup u).toReal) / 2 : ℝ) : EReal) := by
        refine Filter.eventually_lt_of_limsup_lt ?_
        rw [← seqLimsup_def, hcoe, EReal.coe_lt_coe_iff]
        exact hmid_gt
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let n : ℕ := max N k
      refine ⟨n, ?_⟩
      rw [mem_deltaStrictSet_iff]
      have htail : ⨆ j : {j : ℕ // n < j}, (u j : EReal) ≤
          (((u k + (seqLimsup u).toReal) / 2 : ℝ) : EReal) := by
        refine iSup_le fun j ↦ ?_
        have hjN : N ≤ j.1 := le_trans (le_max_left N k) j.2.le
        exact (hN j.1 hjN).le
      have hkle : (u k : EReal) ≤ ⨆ j : Fin (n + 1), (u j : EReal) :=
        le_iSup (fun j : Fin (n + 1) ↦ (u j : EReal))
          ⟨k, Nat.lt_succ_of_le (le_max_right N k)⟩
      exact lt_of_le_of_lt htail (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hmid_lt) hkle)

/-- For `u ∈ LambdaSet`, `deltaSet u` is nonempty iff `rSet u` is nonempty. -/
theorem deltaSet_nonempty_iff_rSet_nonempty {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    (deltaSet u).Nonempty ↔ (rSet u).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_deltaSet_iff] at hk
    obtain ⟨l, _, hl⟩ := exists_eq_prefixSup u k
    rw [← hl] at hk
    exact ⟨l, le_trans (seqLimsup_le_tailSup u k) hk⟩
  · rintro ⟨k, hk⟩
    by_cases hrs : (rStrictSet u).Nonempty
    · obtain ⟨m, hm⟩ := (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hrs
      exact ⟨m, deltaStrictSet_subset_deltaSet u hm⟩
    · have hle_all : ∀ j : ℕ, (u j : EReal) ≤ seqLimsup u := by
        intro j
        by_contra hnot
        exact hrs ⟨j, not_le.mp hnot⟩
      have heq : (u k : EReal) = seqLimsup u := le_antisymm (hle_all k) hk
      refine ⟨k, ?_⟩
      rw [mem_deltaSet_iff]
      have htail : ⨆ j : {j : ℕ // k < j}, (u j : EReal) ≤ (u k : EReal) := by
        refine iSup_le fun j ↦ ?_
        exact (hle_all j.1).trans heq.symm.le
      have hkle : (u k : EReal) ≤ ⨆ j : Fin (k + 1), (u j : EReal) :=
        le_iSup (fun j : Fin (k + 1) ↦ (u j : EReal)) ⟨k, Nat.lt_succ_self k⟩
      exact htail.trans hkle

/-- For `u ∈ LambdaSet`, `deltaStrictSet u` is empty iff `seqSup u = seqLimsup u`. -/
theorem deltaStrictSet_eq_empty_iff_seqSup_eq_seqLimsup {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    deltaStrictSet u = ∅ ↔ seqSup u = seqLimsup u := by
  have h1 : deltaStrictSet u = ∅ ↔ rStrictSet u = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).not
  have h2 : rStrictSet u = ∅ ↔ ∀ k : ℕ, (u k : EReal) ≤ seqLimsup u := by
    rw [Set.eq_empty_iff_forall_notMem]
    simp_rw [mem_rStrictSet_iff, not_lt]
  have h3 : (∀ k : ℕ, (u k : EReal) ≤ seqLimsup u) ↔ seqSup u ≤ seqLimsup u := by
    rw [seqSup_def, iSup_le_iff]
  rw [h1, h2, h3]
  exact ⟨fun hle ↦ le_antisymm hle (seqLimsup_le_seqSup u), fun heq ↦ heq.le⟩

/-- Helper: when `k ∈ deltaSet u`, the prefix supremum up to `k` equals `seqSup u`. -/
private theorem prefixSup_eq_seqSup_of_mem_deltaSet {u : ℕ → ℝ} {k : ℕ} (hk : k ∈ deltaSet u) :
    (⨆ j : Fin (k + 1), (u j : EReal)) = seqSup u := by
  rw [mem_deltaSet_iff] at hk
  rw [← prefixSup_sup_tailSup_eq_seqSup u k, sup_of_le_left hk]

/-- For `u ∈ LambdaSet`, every index in `argmaxSet u` belongs to `deltaSet u`. -/
theorem argmaxSet_subset_deltaSet {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    argmaxSet u ⊆ deltaSet u := by
  intro k hk
  rw [mem_argmaxSet_iff, ← coe_seqSupReal hu, EReal.coe_eq_coe_iff] at hk
  rw [mem_deltaSet_iff]
  have htail : ⨆ j : {j : ℕ // k < j}, (u j : EReal) ≤ (u k : EReal) :=
    iSup_le fun j ↦ EReal.coe_le_coe_iff.mpr (hk ▸ le_seqSupReal hu j.1)
  have hkle : (u k : EReal) ≤ ⨆ j : Fin (k + 1), (u j : EReal) :=
    le_iSup (fun j : Fin (k + 1) ↦ (u j : EReal)) ⟨k, Nat.lt_succ_self k⟩
  exact htail.trans hkle

/-- For `u ∈ LambdaSet`, `argmaxSet u` is nonempty iff `deltaSet u` is nonempty. -/
theorem argmaxSet_nonempty_iff_deltaSet_nonempty {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    (argmaxSet u).Nonempty ↔ (deltaSet u).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, argmaxSet_subset_deltaSet hu hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, hj⟩ := exists_eq_prefixSup u k
    refine ⟨j, ?_⟩
    rw [mem_argmaxSet_iff, hj]
    exact prefixSup_eq_seqSup_of_mem_deltaSet hk

/-- For `u ∈ LambdaSet`, `kInf u = sInf ((↑) '' argmaxSet u)` in `ℕ∞`. -/
theorem kInf_eq_sInf_argmaxSet {u : ℕ → ℝ} (hu : u ∈ LambdaSet) :
    kInf u = sInf ((↑) '' argmaxSet u) := by
  by_cases hne : (deltaSet u).Nonempty
  · have harg : (argmaxSet u).Nonempty :=
      (argmaxSet_nonempty_iff_deltaSet_nonempty hu).mpr hne
    have hmem : kNat u ∈ deltaSet u := kNat_mem_deltaSet hne
    have hprefix : (⨆ j : Fin (kNat u + 1), (u j : EReal)) = seqSup u :=
      prefixSup_eq_seqSup_of_mem_deltaSet hmem
    obtain ⟨j, hjle, hj⟩ := exists_eq_prefixSup u (kNat u)
    have hjarg : j ∈ argmaxSet u := by
      rw [mem_argmaxSet_iff, hj, hprefix]
    have hkj : kNat u ≤ j := Nat.sInf_le (argmaxSet_subset_deltaSet hu hjarg)
    have hkeq : kNat u = j := le_antisymm hkj hjle
    have hkarg : kNat u ∈ argmaxSet u := hkeq ▸ hjarg
    have hnat : kNat u = sInf (argmaxSet u) := by
      apply le_antisymm
      · exact le_csInf harg fun m hm ↦ Nat.sInf_le (argmaxSet_subset_deltaSet hu hm)
      · exact Nat.sInf_le hkarg
    rw [← coe_kNat_eq_kInf hne, hnat, coe_sInf_nat_eq_sInf_image harg]
  · have hdelta_empty : deltaSet u = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have harg_empty : argmaxSet u = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp
        (mt (argmaxSet_nonempty_iff_deltaSet_nonempty hu).mp hne)
    rw [kInf_def, hdelta_empty, harg_empty]

/-- For `u ∈ LambdaSet`, if `argmaxSet u` is empty or unbounded above, then
`seqSup u = seqLimsup u`. -/
theorem seqSup_eq_seqLimsup_of_argmaxSet_empty_or_unbounded {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (h : argmaxSet u = ∅ ∨ ¬ BddAbove (argmaxSet u)) :
    seqSup u = seqLimsup u := by
  rw [← deltaStrictSet_eq_empty_iff_seqSup_eq_seqLimsup hu]
  rcases h with hemp | hunb
  · have hdelta_empty : deltaSet u = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      intro hne
      have harg : (argmaxSet u).Nonempty :=
        (argmaxSet_nonempty_iff_deltaSet_nonempty hu).mpr hne
      rw [hemp] at harg
      exact Set.not_nonempty_empty harg
    exact Set.eq_empty_of_subset_empty
      ((deltaStrictSet_subset_deltaSet u).trans hdelta_empty.subset)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_deltaStrictSet_iff] at hk
    have hnot : ∃ j ∈ argmaxSet u, k < j := by
      by_contra hforall
      push Not at hforall
      exact hunb ⟨k, fun j hj ↦ hforall j hj⟩
    obtain ⟨j, hj, hkj⟩ := hnot
    rw [mem_argmaxSet_iff] at hj
    have htail : seqSup u ≤ ⨆ i : {i : ℕ // k < i}, (u i : EReal) := by
      rw [← hj]
      exact le_iSup (fun i : {i : ℕ // k < i} ↦ (u i : EReal)) ⟨j, hkj⟩
    have hpre : (⨆ i : Fin (k + 1), (u i : EReal)) ≤ seqSup u :=
      iSup_le fun i ↦ le_seqSup u i.1
    exact (lt_of_le_of_lt (le_trans hpre htail) hk).false

/-- For `u ∈ LambdaSet`, if `deltaStrictSet u` is nonempty, then `ksNat u` is the greatest
element of `argmaxSet u`, `(ksNat u : ℕ∞) = ksInf u`, and
`(ksNat u : ℕ∞) = sSup ((↑) '' argmaxSet u)`. -/
theorem ksInf_eq_greatest_argmaxSet {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hne : (deltaStrictSet u).Nonempty) :
    ksNat u ∈ argmaxSet u ∧
      (∀ k ∈ argmaxSet u, k ≤ ksNat u) ∧
      (ksNat u : ℕ∞) = ksInf u ∧
      (ksNat u : ℕ∞) = sSup ((↑) '' argmaxSet u) := by
  let K : ℕ := ksNat u
  have hKmem : K ∈ deltaStrictSet u := ksNat_mem_deltaStrictSet hne
  have hKdelta : K ∈ deltaSet u := deltaStrictSet_subset_deltaSet u hKmem
  have hKprefix : (⨆ j : Fin (K + 1), (u j : EReal)) = seqSup u :=
    prefixSup_eq_seqSup_of_mem_deltaSet hKdelta
  have hle_K : ∀ k ∈ argmaxSet u, k ≤ K := by
    intro k hk
    by_contra hnot
    have hKk : K < k := lt_of_not_ge hnot
    rw [mem_argmaxSet_iff] at hk
    have htail : seqSup u ≤ ⨆ j : {j : ℕ // K < j}, (u j : EReal) := by
      rw [← hk]
      exact le_iSup (fun j : {j : ℕ // K < j} ↦ (u j : EReal)) ⟨k, hKk⟩
    have hstrict : ⨆ j : {j : ℕ // K < j}, (u j : EReal) < seqSup u := by
      simpa [hKprefix] using hKmem
    exact (lt_of_le_of_lt htail hstrict).false
  have hK_in_arg : K ∈ argmaxSet u := by
    by_contra hKnot
    have harg_ne : (argmaxSet u).Nonempty :=
      (argmaxSet_nonempty_iff_deltaSet_nonempty hu).mpr ⟨K, hKdelta⟩
    let S : Set ℕ := {l | l ≤ K ∧ (u l : EReal) = seqSup u}
    have hSne : S.Nonempty := by
      obtain ⟨l, hl⟩ := harg_ne
      exact ⟨l, hle_K l hl, hl⟩
    have hSbdd : BddAbove S := ⟨K, fun _ hl ↦ hl.1⟩
    let lbar : ℕ := sSup S
    have hlbar_mem : lbar ∈ S := Nat.sSup_mem hSne hSbdd
    have hlbar_le : lbar ≤ K := hlbar_mem.1
    have hlbar_arg : (u lbar : EReal) = seqSup u := hlbar_mem.2
    have hlbar_lt : lbar < K := lt_of_le_of_ne hlbar_le fun heq ↦ hKnot (heq ▸ hlbar_arg)
    have htail_le : ⨆ j : {j : ℕ // lbar < j}, (u j : EReal) < seqSup u := by
      have hpart1 : ∀ j : {j : ℕ // lbar < j}, j.1 ≤ K →
          (u j.1 : EReal) ≤ ⨆ m : {m : ℕ // lbar < m ∧ m ≤ K}, (u m.1 : EReal) := by
        intro j hjK
        exact le_iSup (fun m : {m : ℕ // lbar < m ∧ m ≤ K} ↦ (u m.1 : EReal)) ⟨j.1, j.2, hjK⟩
      have : Nonempty {m : ℕ // lbar < m ∧ m ≤ K} := ⟨⟨K, hlbar_lt, le_rfl⟩⟩
      have : Finite {m : ℕ // lbar < m ∧ m ≤ K} :=
        Finite.of_injective (fun m ↦ (⟨m.1, Nat.lt_succ_of_le m.2.2⟩ : Fin (K + 1)))
          fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
      obtain ⟨m0, hm0⟩ :=
        exists_eq_ciSup_of_finite (f := fun m : {m : ℕ // lbar < m ∧ m ≤ K} ↦ (u m.1 : EReal))
      have hm0_lt : (u m0.1 : EReal) < seqSup u := by
        refine lt_of_le_of_ne (le_seqSup u m0.1) fun heq ↦ ?_
        have hm0S : m0.1 ∈ S := ⟨m0.2.2, heq⟩
        have hm0_le : m0.1 ≤ lbar := le_csSup hSbdd hm0S
        exact (not_le_of_gt m0.2.1) hm0_le
      have hK_tail_lt : ⨆ j : {j : ℕ // K < j}, (u j : EReal) < seqSup u := by
        simpa [hKprefix] using hKmem
      have htail_le_sup : ⨆ j : {j : ℕ // lbar < j}, (u j : EReal) ≤
          (u m0.1 : EReal) ⊔ ⨆ j : {j : ℕ // K < j}, (u j : EReal) := by
        refine iSup_le fun j ↦ ?_
        rcases le_or_gt j.1 K with hjK | hjK
        · exact le_sup_of_le_left (hm0 ▸ hpart1 j hjK)
        · exact le_sup_of_le_right
            (le_iSup (fun i : {i : ℕ // K < i} ↦ (u i.1 : EReal)) ⟨j.1, hjK⟩)
      exact lt_of_le_of_lt htail_le_sup (sup_lt_iff.mpr ⟨hm0_lt, hK_tail_lt⟩)
    have hlbar_in_deltas : lbar ∈ deltaStrictSet u := by
      rw [mem_deltaStrictSet_iff]
      have hlbar_le_prefix : seqSup u ≤ ⨆ j : Fin (lbar + 1), (u j : EReal) := by
        rw [← hlbar_arg]
        exact le_iSup (fun j : Fin (lbar + 1) ↦ (u j : EReal)) ⟨lbar, Nat.lt_succ_self lbar⟩
      exact lt_of_lt_of_le htail_le hlbar_le_prefix
    have hK_le_lbar : K ≤ lbar := Nat.sInf_le hlbar_in_deltas
    exact (not_le_of_gt hlbar_lt) hK_le_lbar
  have hKsInf : (K : ℕ∞) = ksInf u := coe_ksNat_eq_ksInf hne
  have hSup : (K : ℕ∞) = sSup ((↑) '' argmaxSet u) := by
    apply le_antisymm
    · exact le_sSup ⟨K, hK_in_arg, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      exact Nat.cast_le.mpr (hle_K k hk)
  exact ⟨hK_in_arg, hle_K, hKsInf, hSup⟩

end

end Papers.arxiv_2506_18409
