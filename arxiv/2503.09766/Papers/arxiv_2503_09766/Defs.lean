/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

/-!
# Definitions for the Frog Model on `ℤ` with Random Survival Parameter

This module defines the discrete-time frog model $\mathrm{FM}(\mathbb{Z}, L, \eta)$ on `ℤ`,
its survival event (Definition 1.1), its oriented-percolation characterization, vertex-`0`
visit count and recurrence (Definition 1.6), directional and maximal particle displacements
(Equation 1.1), and the probabilistic predicates `IsFrogProcess`, `IsGeomFrogProcess`, and
`IsBetaFrogProcess` (`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Deterministic dynamics and survival**:
  - `frogReachSet`, `frogReachSet_def`, `mem_frogReachSet_iff` (`A(x)`).
  - `frogVisitedAt`, `frogVisitedAt_zero`, `frogVisitedAt_succ`, `frogVisitedAt_mono`,
    `finite_frogVisitedAt`.
  - `frogActivationTime`, `frogActivationTime_zero`, `frogActivationTime_lt_top_iff`.
  - `frogActiveParticlesAt`, `mem_frogActiveParticlesAt_iff`, `FrogSurvives`, `frogSurvives_iff`,
    `FrogOrientedPercolates`, `frogOrientedPercolates_iff`,
    `frogOrientedPercolates_imp_frogSurvives`, `frogSurvives_iff_orientedPercolates`.
- **Recurrence at the origin**:
  - `frogRootVisits`, `frogRootVisits_def`, `IsFrogRecurrent`, `isFrogRecurrent_iff`,
    `frogRecurrent_le_survival`.
- **Particle displacements**:
  - `frogRightDisp`, `frogRightDisp_def`, `frogLeftDisp`, `frogLeftDisp_def`, `frogMaxDisp`,
    `frogMaxDisp_def`, `le_frogRightDisp_iff`, `le_frogLeftDisp_iff`, `le_frogMaxDisp_iff`.
- **Probabilistic specifications**:
  - `geomLifetimeMeasure`, `geomLifetimeMeasure_def`, `IsFrogProcess`, `IsGeomFrogProcess`,
    `IsBetaFrogProcess`.

## Source correspondence

- Section 1 setup (`beta-ressubmissao_SPA-02Out.tex`, lines 90–109):
  `frogReachSet`, `frogVisitedAt`, `frogActivationTime`, `frogActiveParticlesAt`,
  `FrogSurvives` (Definition 1.1), `FrogOrientedPercolates`, `frogSurvives_iff_orientedPercolates`.
- Equation (1.1) (`\label{eq:d->}`, lines 111–123):
  `frogRightDisp`, `frogLeftDisp`, `frogMaxDisp`.
- Geometric and Beta survival setups (lines 135–158):
  `geomLifetimeMeasure`, `IsFrogProcess`, `IsGeomFrogProcess`, `IsBetaFrogProcess`.
- Definition 1.6 (`beta-ressubmissao_SPA-02Out.tex`, lines 192–204):
  `frogRootVisits`, `IsFrogRecurrent`, `frogRecurrent_le_survival`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Deterministic frog dynamics on `ℤ` -/

/-- The set `A(x)` of vertices potentially visited by particles initially placed at `x`. -/
def frogReachSet (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (x : ℤ) : Set ℤ :=
  {y : ℤ | ∃ i < η x, ∃ n : ℕ, (n : ℕ∞) ≤ L x i ∧ S x i n = y}

/-- Definitional unfolding of `frogReachSet`. -/
theorem frogReachSet_def (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (x : ℤ) :
    frogReachSet η L S x = {y : ℤ | ∃ i < η x, ∃ n : ℕ, (n : ℕ∞) ≤ L x i ∧ S x i n = y} := by
  rw [frogReachSet]

@[simp]
theorem mem_frogReachSet_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ} {x y : ℤ} :
    y ∈ frogReachSet η L S x ↔ ∃ i < η x, ∃ n : ℕ, (n : ℕ∞) ≤ L x i ∧ S x i n = y :=
  Iff.rfl

/-- Cumulative visit history up to horizon `t`, evaluated at step `s`. -/
def frogVisitedHistory (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) :
    ℕ → ℕ → Set ℤ
  | 0 => fun _ ↦ {0}
  | t + 1 =>
      let prev := frogVisitedHistory η L S t
      fun s ↦
        if s ≤ t then prev s
        else prev t ∪ {y : ℤ | ∃ x, ∃ r ≤ t, (x ∈ prev r ∧ ∀ r' < r, x ∉ prev r') ∧
          ∃ i < η x, ((t + 1 - r : ℕ) : ℕ∞) ≤ L x i ∧ S x i (t + 1 - r) = y}

private lemma frogVisitedHistory_eq_of_le (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ)
    {t s : ℕ} (hst : s ≤ t) :
    frogVisitedHistory η L S t s = frogVisitedHistory η L S s s := by
  induction t with
  | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      rfl
  | succ t ih =>
      rcases Nat.eq_or_lt_of_le hst with rfl | hlt
      · rfl
      · have hle : s ≤ t := by omega
        simp only [frogVisitedHistory, hle, ↓reduceIte]
        exact ih hle

/-- The set of vertices visited by the frog model on `ℤ` by discrete time `t`. -/
def frogVisitedAt (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (t : ℕ) : Set ℤ :=
  frogVisitedHistory η L S t t

@[simp]
theorem frogVisitedAt_zero (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) :
    frogVisitedAt η L S 0 = {0} := by
  simp [frogVisitedAt, frogVisitedHistory]

theorem frogVisitedAt_succ (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (t : ℕ) :
    frogVisitedAt η L S (t + 1) =
      frogVisitedAt η L S t ∪
        {y : ℤ | ∃ x, ∃ r ≤ t,
          (x ∈ frogVisitedAt η L S r ∧ ∀ r' < r, x ∉ frogVisitedAt η L S r') ∧
          ∃ i < η x, ((t + 1 - r : ℕ) : ℕ∞) ≤ L x i ∧ S x i (t + 1 - r) = y} := by
  simp only [frogVisitedAt, frogVisitedHistory, Nat.not_succ_le_self, ↓reduceIte]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, r, hrt, ⟨hxr, hfirst⟩, i, hi, hrL, hxy⟩
    rw [frogVisitedHistory_eq_of_le η L S hrt] at hxr
    refine ⟨x, r, hrt, ⟨hxr, fun r' hr' ↦ ?_⟩, i, hi, hrL, hxy⟩
    have h1 := hfirst r' hr'
    rwa [frogVisitedHistory_eq_of_le η L S (by omega)] at h1
  · rintro ⟨x, r, hrt, ⟨hxr, hfirst⟩, i, hi, hrL, hxy⟩
    refine ⟨x, r, hrt, ⟨?_, fun r' hr' ↦ ?_⟩, i, hi, hrL, hxy⟩
    · rwa [frogVisitedHistory_eq_of_le η L S hrt]
    · have h1 := hfirst r' hr'
      rwa [frogVisitedHistory_eq_of_le η L S (by omega)]

/-- `frogVisitedAt` is monotone in time `t`. -/
theorem frogVisitedAt_mono (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) :
    Monotone (frogVisitedAt η L S) := by
  intro a b hab
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih =>
      rw [frogVisitedAt_succ]
      exact ih.trans Set.subset_union_left

/-- At every finite time `t`, only finitely many vertices have been visited. -/
theorem finite_frogVisitedAt (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (t : ℕ) :
    (frogVisitedAt η L S t).Finite := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
      rw [frogVisitedAt_succ]
      refine ih.union ?_
      have hfin_idx := Finset.finite_toSet ((Finset.Iic t).biUnion fun s ↦
          ih.toFinset.biUnion fun x ↦
            (Finset.range (η x)).image fun i ↦ S x i (t + 1 - s))
      refine hfin_idx.subset ?_
      rintro y ⟨x, s, hst, hxs, i, hi, _, rfl⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨s, Finset.mem_Iic.mpr hst, Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩⟩
      · exact ih.mem_toFinset.mpr (frogVisitedAt_mono η L S hst hxs.1)
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- The first activation time of vertex `x` in `ℕ∞` (`⊤` if `x` is never visited). -/
noncomputable def frogActivationTime (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ)
    (x : ℤ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | x ∈ frogVisitedAt η L S t})

@[simp]
theorem frogActivationTime_zero (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) :
    frogActivationTime η L S 0 = 0 := by
  exact le_antisymm (sInf_le ⟨0, by simp, rfl⟩) zero_le

/-- `frogActivationTime η L S x < ⊤` iff `x` is visited at some finite time `t`. -/
theorem frogActivationTime_lt_top_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {x : ℤ} :
    frogActivationTime η L S x < ⊤ ↔ ∃ t : ℕ, x ∈ frogVisitedAt η L S t := by
  constructor
  · intro hlt
    by_contra! hnever
    have hemp : ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | x ∈ frogVisitedAt η L S t}) = ∅ := by
      ext a
      simp [hnever]
    simp [frogActivationTime, hemp] at hlt
  · rintro ⟨t, ht⟩
    have hmem : (t : ℕ∞) ∈ ((Nat.cast : ℕ → ℕ∞) '' {u : ℕ | x ∈ frogVisitedAt η L S u}) :=
      ⟨t, ht, rfl⟩
    exact (sInf_le hmem).trans_lt (ENat.natCast_lt_top t)

/-- If `x` is visited at time `t`, then `frogActivationTime η L S x ≤ t`. -/
theorem frogActivationTime_le_of_mem {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {x : ℤ} {t : ℕ} (ht : x ∈ frogVisitedAt η L S t) :
    frogActivationTime η L S x ≤ (t : ℕ∞) :=
  sInf_le ⟨t, ht, rfl⟩

/-- If `frogActivationTime η L S x = (s : ℕ∞)`, then `x ∈ frogVisitedAt η L S s`. -/
theorem mem_frogVisitedAt_of_activationTime_eq {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} {x : ℤ} {s : ℕ}
    (hs : frogActivationTime η L S x = (s : ℕ∞)) :
    x ∈ frogVisitedAt η L S s := by
  have hlt : frogActivationTime η L S x < ⊤ := hs ▸ ENat.natCast_lt_top s
  obtain ⟨t, ht⟩ := frogActivationTime_lt_top_iff.mp hlt
  have hne : ((Nat.cast : ℕ → ℕ∞) '' {u : ℕ | x ∈ frogVisitedAt η L S u}).Nonempty :=
    ⟨(t : ℕ∞), t, ht, rfl⟩
  have hmem := csInf_mem hne
  rw [← frogActivationTime, hs] at hmem
  obtain ⟨u, hu, hu_eq⟩ := hmem
  exact Nat.cast_injective hu_eq ▸ hu

/-- Active particles `(x, i)` at discrete time `t`. -/
def frogActiveParticlesAt (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ)
    (t : ℕ) : Set (ℤ × ℕ) :=
  {p : ℤ × ℕ | p.2 < η p.1 ∧ frogActivationTime η L S p.1 ≤ (t : ℕ∞) ∧
    (t : ℕ∞) ≤ frogActivationTime η L S p.1 + L p.1 p.2}

@[simp]
theorem mem_frogActiveParticlesAt_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {t : ℕ} {p : ℤ × ℕ} :
    p ∈ frogActiveParticlesAt η L S t ↔
      p.2 < η p.1 ∧ frogActivationTime η L S p.1 ≤ (t : ℕ∞) ∧
        (t : ℕ∞) ≤ frogActivationTime η L S p.1 + L p.1 p.2 :=
  Iff.rfl

/-- Definition 1.1: the frog model survives if at every time step there is at least one active
particle. -/
def FrogSurvives (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) : Prop :=
  ∀ t : ℕ, (frogActiveParticlesAt η L S t).Nonempty

/-- Characterization of `FrogSurvives` via active particle nonemptiness at all times `t`. -/
theorem frogSurvives_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ} :
    FrogSurvives η L S ↔ ∀ t : ℕ, (frogActiveParticlesAt η L S t).Nonempty :=
  Iff.rfl

/-- Oriented-percolation survival criterion: an infinite sequence of distinct vertices starting at
`0` with `x (j + 1) ∈ A(x j)`. -/
def FrogOrientedPercolates (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) : Prop :=
  ∃ x : ℕ → ℤ, Function.Injective x ∧ x 0 = 0 ∧ ∀ j : ℕ, x (j + 1) ∈ frogReachSet η L S (x j)

/-- Characterization of `FrogOrientedPercolates` via an infinite distinct reach sequence. -/
theorem frogOrientedPercolates_iff {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ} :
    FrogOrientedPercolates η L S ↔
      ∃ x : ℕ → ℤ, Function.Injective x ∧ x 0 = 0 ∧
        ∀ j : ℕ, x (j + 1) ∈ frogReachSet η L S (x j) :=
  Iff.rfl

/-- Oriented percolation implies survival at all times (Definition 1.1). -/
theorem frogOrientedPercolates_imp_frogSurvives {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hS0 : ∀ x i, S x i 0 = x)
    (hperc : FrogOrientedPercolates η L S) :
    FrogSurvives η L S := by
  obtain ⟨x, hinj, hx0, hstep⟩ := hperc
  have hact : ∀ j : ℕ, frogActivationTime η L S (x j) < ⊤ := by
    intro j
    induction j with
    | zero => simp [hx0]
    | succ j ih =>
        obtain ⟨i, hi, n, hnL, hxy⟩ := hstep j
        rcases eq_or_ne (frogActivationTime η L S (x j)) ⊤ with htop | hne
        · simp [htop] at ih
        lift frogActivationTime η L S (x j) to ℕ using hne with s hs
        have hxs : x j ∈ frogVisitedAt η L S s := mem_frogVisitedAt_of_activationTime_eq hs.symm
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [← hxy, hS0]
          exact frogActivationTime_lt_top_iff.mpr ⟨s, hxs⟩
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          refine frogActivationTime_lt_top_iff.mpr ⟨s + m + 1, ?_⟩
          rw [frogVisitedAt_succ]
          right
          refine ⟨x j, s, by omega, ⟨hxs, fun r' hr' hmem ↦ ?_⟩, i, hi, ?_, ?_⟩
          · have hlt := (frogActivationTime_le_of_mem hmem).trans_lt
              (ENat.natCast_lt_natCast.mpr hr')
            rw [← hs] at hlt
            exact lt_irrefl _ hlt
          · simpa [show s + m + 1 - s = m + 1 by omega] using hnL
          · simpa [show s + m + 1 - s = m + 1 by omega] using hxy
  intro t
  have hex_gt : ∃ j : ℕ, (t : ℕ∞) < frogActivationTime η L S (x j) := by
    by_contra! hle
    have hsub : Set.range x ⊆ frogVisitedAt η L S t := by
      rintro _ ⟨j, rfl⟩
      have hne : frogActivationTime η L S (x j) ≠ ⊤ := (hact j).ne
      have hlej := hle j
      lift frogActivationTime η L S (x j) to ℕ using hne with s hs
      have hst : s ≤ t := ENat.natCast_le_natCast.mp hlej
      exact frogVisitedAt_mono η L S hst (mem_frogVisitedAt_of_activationTime_eq hs.symm)
    exact (Set.infinite_range_of_injective hinj) ((finite_frogVisitedAt η L S t).subset hsub)
  classical
  let j := Nat.find hex_gt
  have hj_gt : (t : ℕ∞) < frogActivationTime η L S (x j) := Nat.find_spec hex_gt
  have hj_ne : j ≠ 0 := by
    intro h0
    have hgt0 : (t : ℕ∞) < frogActivationTime η L S (x 0) := h0 ▸ hj_gt
    simp [hx0] at hgt0
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
  have hm_lt_j : m < j := by omega
  have hm_le : frogActivationTime η L S (x m) ≤ (t : ℕ∞) :=
    not_lt.mp (Nat.find_min hex_gt hm_lt_j)
  have hm_ne : frogActivationTime η L S (x m) ≠ ⊤ := (hact m).ne
  lift frogActivationTime η L S (x m) to ℕ using hm_ne with s hs
  have hxs : x m ∈ frogVisitedAt η L S s := mem_frogVisitedAt_of_activationTime_eq hs.symm
  obtain ⟨i, hi, n, hnL, hxy⟩ := hstep m
  refine ⟨(x m, i), hi, ?_, ?_⟩
  · change frogActivationTime η L S (x m) ≤ (t : ℕ∞)
    rw [← hs]
    exact hm_le
  · have hnext_le : frogActivationTime η L S (x (m + 1)) ≤ (s : ℕ∞) + (n : ℕ∞) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [← hxy, hS0]
        exact (frogActivationTime_le_of_mem hxs).trans (by simp)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hmem : x (m + 1) ∈ frogVisitedAt η L S (s + k + 1) := by
          rw [frogVisitedAt_succ]
          right
          refine ⟨x m, s, by omega, ⟨hxs, fun r' hr' hmem ↦ ?_⟩, i, hi,
            by simpa [show s + k + 1 - s = k + 1 by omega] using hnL,
            by simpa [show s + k + 1 - s = k + 1 by omega] using hxy⟩
          have hlt := (frogActivationTime_le_of_mem hmem).trans_lt
            (ENat.natCast_lt_natCast.mpr hr')
          rw [← hs] at hlt
          exact lt_irrefl _ hlt
        exact (frogActivationTime_le_of_mem hmem).trans (by
          rw [← Nat.cast_add]
          exact ENat.natCast_le_natCast.mpr (by omega))
    have hj_gt' : (t : ℕ∞) < frogActivationTime η L S (x (m + 1)) := by
      have hm_eq' : j = m + 1 := hm_eq
      rwa [← hm_eq']
    change (t : ℕ∞) ≤ frogActivationTime η L S (x m) + L (x m) i
    rw [← hs]
    exact hj_gt'.le.trans (hnext_le.trans (add_le_add_right hnL (s : ℕ∞)))

/-- When every particle at `x` has finite lifetime, `frogReachSet η L S x` is finite. -/
theorem finite_frogReachSet_of_lt_top {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ}
    {x : ℤ} (hL : ∀ i < η x, L x i < ⊤) :
    (frogReachSet η L S x).Finite := by
  classical
  refine Finset.finite_toSet ((Finset.range (η x)).biUnion fun i ↦
    (Finset.Iic (L x i).toNat).image fun n ↦ S x i n) |>.subset ?_
  rintro y ⟨i, hi, n, hnL, rfl⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr ⟨n, Finset.mem_Iic.mpr ?_, rfl⟩⟩
  have hne : L x i ≠ ⊤ := (hL i hi).ne
  have hcast : ((n : ℕ) : ℕ∞) ≤ ((L x i).toNat : ℕ∞) := by
    rwa [ENat.natCast_toNat hne]
  exact ENat.natCast_le_natCast.mp hcast

private def IsFrogPath (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ)
    (p : List ℤ) : Prop :=
  p.Nodup ∧ p.head? = some 0 ∧
    ∀ (j : ℕ) (hj : j + 1 < p.length), p[j + 1] ∈ frogReachSet η L S p[j]

/-- Equivalence between survival (Definition 1.1) and oriented percolation when every particle
has finite lifetime. -/
theorem frogSurvives_iff_orientedPercolates {η : ℤ → ℕ} {L : ℤ → ℕ → ℕ∞}
    {S : ℤ → ℕ → ℕ → ℤ} (hS0 : ∀ x i, S x i 0 = x)
    (hL_fin : ∀ x i, i < η x → L x i < ⊤) :
    FrogSurvives η L S ↔ FrogOrientedPercolates η L S := by
  classical
  have hfin : ∀ x : ℤ, (frogReachSet η L S x).Finite := fun x ↦
    finite_frogReachSet_of_lt_top (hL_fin x)
  refine ⟨?_, frogOrientedPercolates_imp_frogSurvives hS0⟩
  intro hsurv
  have hreach_path : ∀ t : ℕ, ∀ y ∈ frogVisitedAt η L S t,
      ∃ p : List ℤ, IsFrogPath η L S p ∧ p.getLast? = some y := by
    intro t
    induction t with
    | zero =>
        intro y hy
        rw [frogVisitedAt_zero, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨[0], ⟨List.nodup_singleton 0, rfl, fun j hj ↦ by simp at hj⟩, rfl⟩
    | succ t ih =>
        intro y hy
        rw [frogVisitedAt_succ] at hy
        rcases hy with hy | ⟨x, s, hst, ⟨hxs, _⟩, i, hi, hnL, hxy⟩
        · exact ih y hy
        · obtain ⟨p, ⟨hnodup, hhead, hstep⟩, hlast⟩ := ih x (frogVisitedAt_mono η L S hst hxs)
          have hy_reach : y ∈ frogReachSet η L S x := ⟨i, hi, t + 1 - s, hnL, hxy⟩
          by_cases hy_mem : y ∈ p
          · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy_mem
            refine ⟨p.take (m + 1), ⟨hnodup.take, ?_, ?_⟩, ?_⟩
            · rw [List.head?_take]
              simpa using hhead
            · intro j hj
              rw [List.length_take, Nat.lt_min] at hj
              simp only [List.getElem_take]
              exact hstep j (by omega)
            · rw [List.getLast?_take]
              simp [hm]
          · refine ⟨p ++ [y], ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton y,
                fun a ha b hb ↦ by
                  simp only [List.mem_singleton] at hb
                  subst hb
                  exact fun h ↦ hy_mem (h ▸ ha)⟩,
              ?_, ?_⟩, List.getLast?_append_of_ne_nil p (by simp)⟩
            · cases p with
              | nil => simp at hhead
              | cons a l => simpa using hhead
            · intro j hj
              rw [List.length_append, List.length_singleton] at hj
              by_cases hj1 : j + 1 < p.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
                exact hstep j hj1
              · have hjp : j = p.length - 1 := by omega
                have hp_ne : p ≠ [] := by intro hnil; simp [hnil] at hhead
                have hplast : p[p.length - 1] = x := by
                  have h1 := List.getLast?_eq_some_getLast hp_ne
                  rw [h1, Option.some.injEq] at hlast
                  simpa [List.getLast_eq_getElem] using hlast
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have hidx0 : j + 1 - p.length = 0 := by omega
                simp only [List.getElem_singleton, hjp, hplast]
                exact hy_reach
  have hinf_vis : (⋃ t : ℕ, frogVisitedAt η L S t).Infinite := by
    intro hfin_vis
    let V := hfin_vis.toFinset
    let M : ℕ := V.sup fun x ↦
      (frogActivationTime η L S x).toNat + (Finset.range (η x)).sup fun i ↦ (L x i).toNat
    obtain ⟨⟨x, i⟩, hi, hact_le, ht_le⟩ := hsurv (M + 1)
    have hx_vis : x ∈ ⋃ t : ℕ, frogVisitedAt η L S t := by
      obtain ⟨t, ht⟩ := frogActivationTime_lt_top_iff.mp
        (hact_le.trans_lt (ENat.natCast_lt_top (M + 1)))
      exact Set.mem_iUnion.mpr ⟨t, ht⟩
    have hxV : x ∈ V := hfin_vis.mem_toFinset.mpr hx_vis
    have hact_ne : frogActivationTime η L S x ≠ ⊤ :=
      (hact_le.trans_lt (ENat.natCast_lt_top (M + 1))).ne
    have hL_ne : L x i ≠ ⊤ := (hL_fin x i hi).ne
    have hsum_eq :
        frogActivationTime η L S x + L x i =
          (((frogActivationTime η L S x).toNat + (L x i).toNat : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, ENat.natCast_toNat hact_ne, ENat.natCast_toNat hL_ne]
    rw [hsum_eq, ENat.natCast_le_natCast] at ht_le
    have h1 : (L x i).toNat ≤ (Finset.range (η x)).sup fun j ↦ (L x j).toNat :=
      Finset.le_sup (f := fun j ↦ (L x j).toNat) (Finset.mem_range.mpr hi)
    have h2 : (frogActivationTime η L S x).toNat +
        ((Finset.range (η x)).sup fun j ↦ (L x j).toNat) ≤ M :=
      Finset.le_sup (f := fun u ↦ (frogActivationTime η L S u).toNat +
        (Finset.range (η u)).sup fun j ↦ (L u j).toNat) hxV
    omega
  have htree_inf : ∀ k : ℕ, ∃ p : List ℤ, IsFrogPath η L S p ∧ p.length = k + 1 := by
    intro k
    have hnot_sub : ¬ ((⋃ t : ℕ, frogVisitedAt η L S t) ⊆
        ⋃ (m : ℕ) (_ : m < k), {y : ℤ | ∃ p : List ℤ,
          IsFrogPath η L S p ∧ p.length = m + 1 ∧ p.getLast? = some y}) := by
      intro hsub
      apply hinf_vis
      refine ((Set.finite_lt_nat k).biUnion fun m hm ↦ ?_).subset hsub
      induction m with
      | zero =>
          refine (Set.finite_singleton 0).subset ?_
          rintro y ⟨p, ⟨_, hhead, _⟩, hlen, hlast⟩
          cases p with
          | nil => simp at hlen
          | cons a l =>
              cases l with
              | nil =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                  exact hlast.symm.trans hhead
              | cons b l' => simp at hlen
      | succ m ihm =>
          refine ((ihm (Nat.lt_of_succ_lt hm)).biUnion fun u _ ↦ hfin u).subset ?_
          rintro y ⟨p, ⟨hnodup, hhead, hstep⟩, hlen, hlast⟩
          have hp_ne : p ≠ [] := by intro hnil; simp [hnil] at hlen
          have hplen : 2 ≤ p.length := by omega
          refine Set.mem_iUnion₂.mpr ⟨p[m], ?_, ?_⟩
          · refine ⟨p.take (m + 1), ⟨hnodup.take, ?_, ?_⟩, ?_, ?_⟩
            · rw [List.head?_take]; simpa using hhead
            · intro j hj
              rw [List.length_take, Nat.lt_min] at hj
              simp only [List.getElem_take]
              exact hstep j (by omega)
            · rw [List.length_take]; omega
            · rw [List.getLast?_take]; simp [show m < p.length by omega]
          · have hy_eq : p[m + 1] = y := by
              have h1 := List.getLast?_eq_some_getLast hp_ne
              rw [h1, Option.some.injEq] at hlast
              simpa [List.getLast_eq_getElem, hlen] using hlast
            rw [← hy_eq]
            exact hstep m (by omega)
    obtain ⟨y, hy_vis, hy_not⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp hy_vis
    obtain ⟨p, ⟨hnodup, hhead, hstep⟩, hlast⟩ := hreach_path t y hyt
    have hkm : k + 1 ≤ p.length := by
      by_contra! hlt
      have hp_ne : p ≠ [] := by intro hnil; simp [hnil] at hhead
      have hlen1 : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
      exact hy_not (Set.mem_iUnion₂.mpr ⟨p.length - 1, by omega, p, ⟨hnodup, hhead, hstep⟩,
        by omega, hlast⟩)
    refine ⟨p.take (k + 1), ⟨hnodup.take, ?_, ?_⟩, ?_⟩
    · rw [List.head?_take]; simpa using hhead
    · intro j hj
      rw [List.length_take, Nat.lt_min] at hj
      simp only [List.getElem_take]
      exact hstep j (by omega)
    · rw [List.length_take]; omega
  let Good (k : ℕ) (p : List ℤ) : Prop :=
    IsFrogPath η L S p ∧ p.length = k + 1 ∧
    ∀ N : ℕ, ∃ q : List ℤ, IsFrogPath η L S q ∧ q.length = k + N + 1 ∧ q.take (k + 1) = p
  have hgood0 : Good 0 [0] := by
    refine ⟨⟨List.nodup_singleton 0, rfl, fun j hj ↦ by simp at hj⟩, rfl, fun N ↦ ?_⟩
    obtain ⟨q, hqpath, hqlen⟩ := htree_inf N
    refine ⟨q, hqpath, by omega, ?_⟩
    cases q with
    | nil => simp at hqlen
    | cons a l =>
        have ha0 : a = 0 := by simpa using hqpath.2.1
        simp [ha0]
  have hstep_good : ∀ k (p : List ℤ), Good k p → ∃ y : ℤ, Good (k + 1) (p ++ [y]) := by
    intro k p ⟨⟨hnodup, hhead, hstep⟩, hlen, hext⟩
    have hp_ne : p ≠ [] := by intro hnil; simp [hnil] at hlen
    let lastV := p[k]'(by omega)
    have hex_y : ∃ y ∈ (hfin lastV).toFinset,
        ∀ N : ℕ, ∃ q : List ℤ, IsFrogPath η L S q ∧ q.length = k + 1 + N + 1 ∧
          q.take (k + 2) = p ++ [y] := by
      by_contra! hall
      choose N hN using hall
      let M := ((hfin lastV).toFinset).attach.sup fun y ↦ N y.1 y.2
      obtain ⟨q, hqpath, hqlen, qpref⟩ := hext (M + 1)
      let y := q[k + 1]'(by omega)
      have hy_reach : y ∈ frogReachSet η L S lastV := by
        have h := hqpath.2.2 k (by omega)
        have hqk : q[k]'(by omega) = lastV := by
          have h1 : (q.take (k + 1))[k]'(by rw [List.length_take]; omega) = p[k]'(by omega) := by
            simp [qpref]
          simpa [List.getElem_take] using h1
        simpa [y, hqk] using h
      have hy_fin : y ∈ (hfin lastV).toFinset := (hfin _).mem_toFinset.mpr hy_reach
      have hNM : N y hy_fin ≤ M :=
        Finset.le_sup (f := fun u : {u // u ∈ (hfin lastV).toFinset} ↦ N u.1 u.2)
          (Finset.mem_attach _ ⟨y, hy_fin⟩)
      let L' := k + 1 + N y hy_fin + 1
      have hL'_le : L' ≤ q.length := by omega
      have hq'path : IsFrogPath η L S (q.take L') := by
        refine ⟨hqpath.1.take, ?_, ?_⟩
        · rw [List.head?_take]; simpa using hqpath.2.1
        · intro j hj
          rw [List.length_take, Nat.lt_min] at hj
          simp only [List.getElem_take]
          exact hqpath.2.2 j (by omega)
      apply hN y hy_fin (q.take L') hq'path (by rw [List.length_take]; omega)
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega), qpref]
      simp [y]
    obtain ⟨y, hy_fin, hy_ext⟩ := hex_y
    obtain ⟨q1, hq1path, _, q1pref⟩ := hy_ext 0
    have hnodup' : (p ++ [y]).Nodup := by
      rw [← q1pref]
      exact hq1path.1.take
    refine ⟨y, ⟨hnodup', ?_, ?_⟩, by simp [hlen], hy_ext⟩
    · cases p with
      | nil => simp at hlen
      | cons a l => simpa using hhead
    · intro j hj
      rw [List.length_append, List.length_singleton, hlen] at hj
      by_cases hjk : j + 1 < k + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hstep j (by omega)
      · have hjk_eq : j = k := by omega
        subst hjk_eq
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx0 : j + 1 - p.length = 0 := by omega
        simp only [hidx0, List.getElem_singleton]
        exact (hfin _).mem_toFinset.mp hy_fin
  let buildSeq : (k : ℕ) → {p : List ℤ // Good k p} :=
    Nat.rec ⟨[0], hgood0⟩ fun k prev ↦
      let h := hstep_good k prev.1 prev.2
      ⟨prev.1 ++ [h.choose], h.choose_spec⟩
  have hlen_seq : ∀ k : ℕ, (buildSeq k).1.length = k + 1 := fun k ↦ (buildSeq k).2.2.1
  have hpref_seq : ∀ (d k : ℕ), (buildSeq (k + d)).1.take (k + 1) = (buildSeq k).1 := by
    intro d
    induction d with
    | zero =>
        intro k
        simp [List.take_of_length_le (hlen_seq k).le]
    | succ d ih =>
        intro k
        have hlen_kd : (buildSeq (k + d)).1.length = k + d + 1 := hlen_seq (k + d)
        have h1 : (buildSeq ((k + d) + 1)).1.take (k + d + 1) = (buildSeq (k + d)).1 := by
          change ((buildSeq (k + d)).1 ++ _).take (k + d + 1) = (buildSeq (k + d)).1
          simp [hlen_kd]
        have h2 : (buildSeq (k + (d + 1))).1.take (k + 1) =
            ((buildSeq ((k + d) + 1)).1.take (k + d + 1)).take (k + 1) := by
          rw [List.take_take, show k + (d + 1) = (k + d) + 1 by omega, Nat.min_eq_left (by omega)]
        rw [h2, h1, ih k]
  refine ⟨fun k ↦ (buildSeq k).1[k]'(by rw [hlen_seq]; omega), ?_, rfl, ?_⟩
  · intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this (a := b) (b := a) hab.symm (Nat.le_of_not_le hle)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have ha_eq : (buildSeq (a + d)).1[a]'(by rw [hlen_seq]; omega) =
        (buildSeq a).1[a]'(by rw [hlen_seq]; omega) := by
      have h1 : ((buildSeq (a + d)).1.take (a + 1))[a]'(by rw [List.length_take, hlen_seq]; omega) =
          (buildSeq a).1[a]'(by rw [hlen_seq]; omega) := by
        simp [hpref_seq d a]
      simpa [List.getElem_take] using h1
    have hb_eq : (buildSeq (a + d)).1[a]'(by rw [hlen_seq]; omega) =
        (buildSeq (a + d)).1[a + d]'(by rw [hlen_seq]; omega) :=
      ha_eq.trans hab
    have hidx := ((buildSeq (a + d)).2.1.1.getElem_inj_iff).mp hb_eq
    omega
  · intro j
    have hstep_j := (buildSeq (j + 1)).2.1.2.2 j (by rw [hlen_seq]; omega)
    have hprev_j : (buildSeq (j + 1)).1[j]'(by rw [hlen_seq]; omega) =
        (buildSeq j).1[j]'(by rw [hlen_seq]; omega) := by
      have h1 : (buildSeq (j + 1)).1.take (j + 1) = (buildSeq j).1 := hpref_seq 1 j
      have h2 : ((buildSeq (j + 1)).1.take (j + 1))[j]'(by rw [List.length_take, hlen_seq]; omega) =
          (buildSeq j).1[j]'(by rw [hlen_seq]; omega) := by
        simp [h1]
      simpa [List.getElem_take] using h2
    rwa [hprev_j] at hstep_j

/-! ### Recurrence at the origin (Definition 1.6) -/

/-- The number of times vertex `0` is visited by activated particles in `ℕ∞`. -/
noncomputable def frogRootVisits (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) : ℕ∞ :=
  Set.encard {q : ℤ × ℕ × ℕ | q.2.1 < η q.1 ∧ frogActivationTime η L S q.1 < ⊤ ∧
    (q.2.2 : ℕ∞) ≤ L q.1 q.2.1 ∧ S q.1 q.2.1 q.2.2 = 0}

/-- Definition 1.6: the frog model is recurrent if `P(V_0 = ∞) > 0`. -/
def IsFrogRecurrent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞) (S : Ω → ℤ → ℕ → ℕ → ℤ) : Prop :=
  0 < P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤}

/-- Definitional unfolding of `frogRootVisits`. -/
theorem frogRootVisits_def (η : ℤ → ℕ) (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) :
    frogRootVisits η L S =
      Set.encard {q : ℤ × ℕ × ℕ | q.2.1 < η q.1 ∧ frogActivationTime η L S q.1 < ⊤ ∧
        (q.2.2 : ℕ∞) ≤ L q.1 q.2.1 ∧ S q.1 q.2.1 q.2.2 = 0} := by
  rw [frogRootVisits]

/-- Characterization of `IsFrogRecurrent` via the infinite-visit probability at vertex `0`. -/
theorem isFrogRecurrent_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞) (S : Ω → ℤ → ℕ → ℕ → ℤ) :
    IsFrogRecurrent P η L S ↔ 0 < P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} :=
  Iff.rfl

/-- Visiting vertex `0` infinitely often implies survival, so `P(V_0 = ∞) ≤ P(survives)`. -/
theorem frogRecurrent_le_survival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ} :
    P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} ≤
      P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  classical
  refine measure_mono fun ω hinf t ↦ ?_
  by_contra! hemp
  have hfinV := finite_frogVisitedAt (η ω) (L ω) (S ω) t
  let box := hfinV.toFinset.sigma fun x ↦
    (Finset.range (η ω x)).sigma fun i ↦ Finset.range (t + 1)
  have hsub : {q : ℤ × ℕ × ℕ | q.2.1 < η ω q.1 ∧ frogActivationTime (η ω) (L ω) (S ω) q.1 < ⊤ ∧
      (q.2.2 : ℕ∞) ≤ L ω q.1 q.2.1 ∧ S ω q.1 q.2.1 q.2.2 = 0} ⊆
      (fun p : (_ : ℤ) × (_ : ℕ) × ℕ ↦ (p.1, p.2.1, p.2.2)) ''
        (box : Set ((_ : ℤ) × (_ : ℕ) × ℕ)) := by
    rintro ⟨x, i, n⟩ ⟨hi, hact, hnL, _⟩
    have hact_le : frogActivationTime (η ω) (L ω) (S ω) x ≤ (t : ℕ∞) := by
      by_contra! hgt_act
      lift frogActivationTime (η ω) (L ω) (S ω) x to ℕ using hact.ne with s hs
      have hxs : x ∈ frogVisitedAt (η ω) (L ω) (S ω) s :=
        mem_frogVisitedAt_of_activationTime_eq hs.symm
      have h_step : ∀ (r : ℕ), (t : ℕ∞) < (r : ℕ∞) → ∀ (z : ℤ),
          frogActivationTime (η ω) (L ω) (S ω) z = (r : ℕ∞) →
          z ∈ frogVisitedAt (η ω) (L ω) (S ω) r →
          ∃ u, frogActivationTime (η ω) (L ω) (S ω) u ≤ (t : ℕ∞) ∧
            ∃ j < η ω u, (t : ℕ∞) ≤ frogActivationTime (η ω) (L ω) (S ω) u + L ω u j := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
            intro hgt_r z hz_act hzr
            rcases eq_or_ne r 0 with rfl | hr0
            · simp at hgt_r
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
            have htm : t < m + 1 := ENat.natCast_lt_natCast.mp hgt_r
            have hnot_m : z ∉ frogVisitedAt (η ω) (L ω) (S ω) m := by
              intro hmem
              have hle1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
                hz_act ▸ frogActivationTime_le_of_mem hmem
              have hm1 : m + 1 ≤ m := ENat.natCast_le_natCast.mp hle1
              omega
            rw [frogVisitedAt_succ] at hzr
            rcases hzr with hzm | ⟨u, q, hqm, ⟨huq, hfirst_u⟩, j, hj, hqL, _⟩
            · exact absurd hzm hnot_m
            have hu_act_le : frogActivationTime (η ω) (L ω) (S ω) u ≤ (q : ℕ∞) :=
              frogActivationTime_le_of_mem huq
            have hu_ne : frogActivationTime (η ω) (L ω) (S ω) u ≠ ⊤ :=
              (hu_act_le.trans_lt (ENat.natCast_lt_top q)).ne
            let q₀ := (frogActivationTime (η ω) (L ω) (S ω) u).toNat
            have hq₀_eq : frogActivationTime (η ω) (L ω) (S ω) u = (q₀ : ℕ∞) :=
              (ENat.natCast_toNat hu_ne).symm
            have huq₀ : u ∈ frogVisitedAt (η ω) (L ω) (S ω) q₀ :=
              mem_frogVisitedAt_of_activationTime_eq hq₀_eq
            have hq₀_le_q : q₀ ≤ q := ENat.natCast_le_natCast.mp (hq₀_eq ▸ hu_act_le)
            have hq₀_eq_q : q₀ = q :=
              le_antisymm hq₀_le_q (not_lt.mp fun hlt ↦ hfirst_u q₀ hlt huq₀)
            by_cases hq₀_t : q₀ ≤ t
            · refine ⟨u, hq₀_eq ▸ ENat.natCast_le_natCast.mpr hq₀_t, j, hj, ?_⟩
              rw [hq₀_eq]
              have h2 : (t : ℕ∞) ≤ (q₀ : ℕ∞) + ((m + 1 - q : ℕ) : ℕ∞) := by
                rw [← Nat.cast_add]
                have hqm_eq : q + (m + 1 - q) = m + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le hqm)
                exact ENat.natCast_le_natCast.mpr (by omega)
              exact h2.trans (add_le_add_right hqL _)
            · exact ih q₀ (by omega) (ENat.natCast_lt_natCast.mpr (by omega)) u hq₀_eq huq₀
      obtain ⟨u, hu_act, hu_i, hu_hi, hu_L⟩ := h_step s (hs ▸ hgt_act) x hs.symm hxs
      have hmem_act : (u, hu_i) ∈ frogActiveParticlesAt (η ω) (L ω) (S ω) t :=
        ⟨hu_hi, hu_act, hu_L⟩
      rw [hemp] at hmem_act
      exact hmem_act
    have hn_le : n ≤ t := by
      by_contra! htn
      have h1 : (t : ℕ∞) ≤ frogActivationTime (η ω) (L ω) (S ω) x + L ω x i :=
        (ENat.natCast_le_natCast.mpr htn.le).trans (hnL.trans le_add_self)
      have hmem_act : (x, i) ∈ frogActiveParticlesAt (η ω) (L ω) (S ω) t :=
        ⟨hi, hact_le, h1⟩
      rw [hemp] at hmem_act
      exact hmem_act
    lift frogActivationTime (η ω) (L ω) (S ω) x to ℕ using hact.ne with s hs
    have hst : s ≤ t := ENat.natCast_le_natCast.mp hact_le
    have hxt : x ∈ frogVisitedAt (η ω) (L ω) (S ω) t :=
      frogVisitedAt_mono (η ω) (L ω) (S ω) hst (mem_frogVisitedAt_of_activationTime_eq hs.symm)
    refine ⟨⟨x, ⟨i, n⟩⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨hfinV.mem_toFinset.mpr hxt, ?_⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)⟩
  have hfin_enc : frogRootVisits (η ω) (L ω) (S ω) < ⊤ :=
    (Set.encard_mono hsub).trans_lt (Set.Finite.encard_lt_top ((Finset.finite_toSet box).image _))
  rw [hinf] at hfin_enc
  exact lt_irrefl _ hfin_enc

/-! ### Particle displacements (Equation 1.1) -/

/-- Maximum rightward displacement `D_{z,i}^→ = max_{0 ≤ n ≤ L_{z,i}} (S_{z,i}(n) - z)`. -/
noncomputable def frogRightDisp (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (S z i n - z).toNat = d})

/-- Maximum leftward displacement `D_{z,i}^← = max_{0 ≤ n ≤ L_{z,i}} (z - S_{z,i}(n))`. -/
noncomputable def frogLeftDisp (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (z - S z i n).toNat = d})

/-- Maximum bidirectional displacement `D_{z,i}^* = max(D_{z,i}^→, D_{z,i}^←)`. -/
noncomputable def frogMaxDisp (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) : ℕ∞ :=
  max (frogRightDisp L S z i) (frogLeftDisp L S z i)

/-- Definitional unfolding of `frogRightDisp`. -/
theorem frogRightDisp_def (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) :
    frogRightDisp L S z i =
      sSup ((Nat.cast : ℕ → ℕ∞) ''
        {d : ℕ | ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (S z i n - z).toNat = d}) := by
  rw [frogRightDisp]

/-- Definitional unfolding of `frogLeftDisp`. -/
theorem frogLeftDisp_def (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) :
    frogLeftDisp L S z i =
      sSup ((Nat.cast : ℕ → ℕ∞) ''
        {d : ℕ | ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (z - S z i n).toNat = d}) := by
  rw [frogLeftDisp]

/-- Definitional unfolding of `frogMaxDisp`. -/
theorem frogMaxDisp_def (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i : ℕ) :
    frogMaxDisp L S z i = max (frogRightDisp L S z i) (frogLeftDisp L S z i) := by
  rw [frogMaxDisp]

/-- Tail event characterization for `frogRightDisp`: `(k : ℕ∞) ≤ frogRightDisp L S z i` iff
some step `n ≤ L z i` achieves `S z i n - z ≥ k`. -/
theorem le_frogRightDisp_iff {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ} {z : ℤ} {i : ℕ}
    (hS0 : S z i 0 = z) (k : ℕ) :
    (k : ℕ∞) ≤ frogRightDisp L S z i ↔ ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (k : ℤ) ≤ S z i n - z := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_le, true_iff]
    exact ⟨0, zero_le, by simp [hS0]⟩
  constructor
  · intro hle
    by_contra! hall
    have hupper : frogRightDisp L S z i ≤ ((k - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨d, ⟨n, hnL, rfl⟩, rfl⟩
      have hlt : S z i n - z < (k : ℤ) := hall n hnL
      have hto : (S z i n - z).toNat ≤ k - 1 := Int.toNat_le.mpr (by omega)
      exact ENat.natCast_le_natCast.mpr hto
    have h1 : k ≤ k - 1 := ENat.natCast_le_natCast.mp (hle.trans hupper)
    omega
  · rintro ⟨n, hnL, hkn⟩
    have hto : k ≤ (S z i n - z).toNat := (Int.le_toNat (by omega)).mpr hkn
    exact (ENat.natCast_le_natCast.mpr hto).trans
      (le_sSup ⟨(S z i n - z).toNat, ⟨n, hnL, rfl⟩, rfl⟩)

/-- Tail event characterization for `frogLeftDisp`: `(k : ℕ∞) ≤ frogLeftDisp L S z i` iff
some step `n ≤ L z i` achieves `z - S z i n ≥ k`. -/
theorem le_frogLeftDisp_iff {L : ℤ → ℕ → ℕ∞} {S : ℤ → ℕ → ℕ → ℤ} {z : ℤ} {i : ℕ}
    (hS0 : S z i 0 = z) (k : ℕ) :
    (k : ℕ∞) ≤ frogLeftDisp L S z i ↔ ∃ n : ℕ, (n : ℕ∞) ≤ L z i ∧ (k : ℤ) ≤ z - S z i n := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_le, true_iff]
    exact ⟨0, zero_le, by simp [hS0]⟩
  constructor
  · intro hle
    by_contra! hall
    have hupper : frogLeftDisp L S z i ≤ ((k - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨d, ⟨n, hnL, rfl⟩, rfl⟩
      have hlt : z - S z i n < (k : ℤ) := hall n hnL
      have hto : (z - S z i n).toNat ≤ k - 1 := Int.toNat_le.mpr (by omega)
      exact ENat.natCast_le_natCast.mpr hto
    have h1 : k ≤ k - 1 := ENat.natCast_le_natCast.mp (hle.trans hupper)
    omega
  · rintro ⟨n, hnL, hkn⟩
    have hto : k ≤ (z - S z i n).toNat := (Int.le_toNat (by omega)).mpr hkn
    exact (ENat.natCast_le_natCast.mpr hto).trans
      (le_sSup ⟨(z - S z i n).toNat, ⟨n, hnL, rfl⟩, rfl⟩)

/-- Tail event characterization for `frogMaxDisp`. -/
theorem le_frogMaxDisp_iff (L : ℤ → ℕ → ℕ∞) (S : ℤ → ℕ → ℕ → ℤ) (z : ℤ) (i k : ℕ) :
    (k : ℕ∞) ≤ frogMaxDisp L S z i ↔
      (k : ℕ∞) ≤ frogRightDisp L S z i ∨ (k : ℕ∞) ≤ frogLeftDisp L S z i :=
  le_max_iff

/-! ### Probabilistic frog model specifications -/

/-- Geometric lifetime law on `ℕ∞` with survival parameter `p ∈ (0, 1]` (`P(L = k) = (1 - p) p^k`
for `p < 1`, and `δ_⊤` for `p = 1`). -/
noncomputable def geomLifetimeMeasure (p : ℝ) : Measure ℕ∞ :=
  if h : 0 < p ∧ p < 1 then
    (ProbabilityTheory.geometricMeasure ⟨1 - p, sub_nonneg.mpr h.2.le, sub_le_self 1 h.1.le⟩).map
      Nat.cast
  else if p = 1 then
    Measure.dirac ⊤
  else
    Measure.dirac 0

/-- Definitional unfolding of `geomLifetimeMeasure`. -/
theorem geomLifetimeMeasure_def (p : ℝ) :
    geomLifetimeMeasure p =
      if h : 0 < p ∧ p < 1 then
        (ProbabilityTheory.geometricMeasure
          ⟨1 - p, sub_nonneg.mpr h.2.le, sub_le_self 1 h.1.le⟩).map Nat.cast
      else if p = 1 then
        Measure.dirac ⊤
      else
        Measure.dirac 0 := by
  rw [geomLifetimeMeasure]

/-- General frog model `FM(ℤ, L, η)` on a probability space `(Ω, P)` with independent i.i.d.
initial particle counts `η`, lifetimes `L`, and simple symmetric random walks `S` on `ℤ`. -/
class IsFrogProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞) (S : Ω → ℤ → ℕ → ℕ → ℤ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_η : ∀ x, Measurable (fun ω ↦ η ω x)
  measurable_L : ∀ x i, Measurable (fun ω ↦ L ω x i)
  measurable_S : ∀ x i n, Measurable (fun ω ↦ S ω x i n)
  start_at : ∀ ω x i, S ω x i 0 = x
  iIndepFun_η : iIndepFun (fun x ω ↦ η ω x) P
  identDistrib_η : ∀ x, IdentDistrib (fun ω ↦ η ω x) (fun ω ↦ η ω 0) P P
  iIndepFun_L : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ L ω p.1 p.2) P
  identDistrib_L : ∀ x i, IdentDistrib (fun ω ↦ L ω x i) (fun ω ↦ L ω 0 0) P P
  iIndepFun_S : iIndepFun (fun p : ℤ × ℕ ↦ fun ω n ↦ S ω p.1 p.2 n) P
  hasLaw_S : ∀ x i, HasLaw (fun ω n ↦ S ω x i n)
    (TauCeti.Probability.markovChainLaw (Measure.dirac x)
      (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)) P
  indep_η_L : IndepFun (fun ω ↦ η ω) (fun ω ↦ L ω) P
  indep_ηL_S : IndepFun (fun ω ↦ (η ω, L ω)) (fun ω ↦ S ω) P

/-- Frog model `FM(ℤ, 𝒢_π, η)` with i.i.d. geometric survival parameters `π_{x,i} ∈ (0, 1]`. -/
structure IsGeomFrogProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞) (S : Ω → ℤ → ℕ → ℕ → ℤ)
    (π : Ω → ℤ → ℕ → ℝ) : Prop extends IsFrogProcess P η L S where
  measurable_π : ∀ x i, Measurable (fun ω ↦ π ω x i)
  ae_mem_Ioc_π : ∀ x i, ∀ᵐ ω ∂P, π ω x i ∈ Set.Ioc (0 : ℝ) 1
  iIndepFun_π : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ π ω p.1 p.2) P
  identDistrib_π : ∀ x i, IdentDistrib (fun ω ↦ π ω x i) (fun ω ↦ π ω 0 0) P P
  indep_πL_ηS : IndepFun (fun ω ↦ (π ω, L ω)) (fun ω ↦ (η ω, S ω)) P
  condLaw_L_π : ∀ x i {B : Set ℝ} {A : Set ℕ∞}, MeasurableSet B → MeasurableSet A →
    P ({ω | π ω x i ∈ B} ∩ {ω | L ω x i ∈ A}) =
      ∫⁻ ω in {ω | π ω x i ∈ B}, geomLifetimeMeasure (π ω x i) A ∂P

/-- Independence of the survival parameter collection `π` from `(η, S)` derived from
`indep_πL_ηS`. -/
theorem IsGeomFrogProcess.indep_π_ηS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ} {π : Ω → ℤ → ℕ → ℝ}
    (hgeom : IsGeomFrogProcess P η L S π) :
    IndepFun (fun ω ↦ π ω) (fun ω ↦ (η ω, S ω)) P :=
  hgeom.indep_πL_ηS.comp measurable_fst measurable_id

/-- Frog model `FM(ℤ, 𝒢_π, η)` with Beta-distributed survival parameters `π_{x,i} ~ Beta(α, β)`. -/
structure IsBetaFrogProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → ℤ → ℕ) (L : Ω → ℤ → ℕ → ℕ∞) (S : Ω → ℤ → ℕ → ℕ → ℤ)
    (π : Ω → ℤ → ℕ → ℝ) (α β : ℝ) : Prop extends IsGeomFrogProcess P η L S π where
  alpha_pos : 0 < α
  beta_pos : 0 < β
  hasLaw_π : HasLaw (fun ω ↦ π ω 0 0) (betaMeasure α β) P

end Papers.arxiv_2503_09766
