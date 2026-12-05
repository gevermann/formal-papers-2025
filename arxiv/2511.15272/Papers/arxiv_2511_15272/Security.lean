module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Entropy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_15272.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QADR Protocol: Security Analysis, Anonymity Partitioning, Entropy, and Shuffle Mitigation

Formalizes the security analysis from Sections IV.C and VI of *QADR: A Scalable,
Quantum-Resistant Protocol for Anonymous Data Reporting* by Nilesh Vyas and Konstantin Baier
(`arXiv:2511.15272`).

## Main definitions

* `HonestEdge`, `KnownEdge`, `buildSymmetricPads`: symmetric pairwise pad matrices
  split into secret honest-honest edges and adversary-visible edges.
* `qadrOtpViewPMF`: full adversary view distribution (malicious SP plus corrupt participants
  outside `H`) in QKD one-time pad mode (Sections III.B, VI.A, VI.D).
* `qadrHybridViewPMF`: full adversary view distribution in hybrid QKD + QS-PRF mode using
  `Cslib.Crypto.PRG.Generator` (Sections III.B, VI.A).
* `anonymityInformationGain`: Shannon entropy reduction `H_initial - H_final` after Round 1
  anonymity-set partitioning (Eqs. (12)–(14), `main.tex:326-337`).
* `obliviousShufflePMF`: ideal verifiable oblivious shuffle distribution (Section VI.C,
  `main.tex:342-353`).

## Main results

* `qadrOtpViewPMF_eq_of_honest_sum_eq`, `qadrOtp_unlinkable`, `qadrOtp_senderAnonymous`: exact
  information-theoretic unlinkability (`StatisticallyClose _ _ 0`) and sender anonymity against a
  malicious SP and up to `n - 2` corrupt participants (`main.tex:153-158,285-290,374-376`).
* `qadrHybrid_unlinkability_advantage_le`: concrete multi-sample hybrid security reduction
  bounding any distinguisher's unlinkability advantage in QS-PRF mode by `2 · (|H| - 1) · ε`
  (Sections III.B, VI.A).
* `successfulParticipants_union_collidingParticipants`,
  `successfulParticipants_disjoint_collidingParticipants`, `sum_mul_collisionStructure_eq`,
  `card_occupiedSlots_eq_sum_collisionStructure`, `card_successfulParticipants_eq`,
  `card_collidingParticipants_eq_sum`, `card_collidingParticipants_eq_sub`: anonymity-set
  partition and collision-structure identities (Section VI.B.1, `main.tex:298-316`).
* `collision_sum_posterior_uniform`, `roundTwo_partition_unlinkable`: `k`-anonymity of garbled
  collision XOR sums and unlinkability within the colliding partition (`main.tex:322`).
* `initialEntropy_eq`, `collidingEntropy_eq`, `anonymityInformationGain_eq_logb_div`,
  `anonymityInformationGain_nonneg`, `guessingProb_le_colliding`: Shannon entropy and guessing
  probability quantification (Section VI.B.2, Eqs. (12)–(14), `main.tex:320-338`).
* `obliviousShuffle_unlinkable`, `obliviousShuffle_slot_uniform`,
  `obliviousShuffle_zero_info_gain`: mitigation of anonymity-set partitioning via a verifiable
  oblivious shuffle (Section VI.C, `main.tex:342-353`).
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF
open scoped NNReal

/-! ### Pairwise Pad Decomposition and Adversary Views -/

/-- Pairwise edges between two honest participants in `H` (secret from the adversary),
canonically oriented with `i < j`. -/
abbrev HonestEdge {n : ℕ} (H : Finset (Fin n)) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ H ∧ p.2 ∈ H }

/-- Pairwise edges with at least one corrupt endpoint outside `H` (visible to the adversary),
canonically oriented with `i < j`. -/
abbrev KnownEdge {n : ℕ} (H : Finset (Fin n)) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ ¬ (p.1 ∈ H ∧ p.2 ∈ H) }

/-- Reconstruct a symmetric `n × n` pad matrix from secret honest-honest edge pads and
adversary-known edge pads (with zero diagonal). -/
def buildSymmetricPads {n : ℕ} {V : Type*} [Zero V] (H : Finset (Fin n))
    (honestPads : HonestEdge H → V) (knownPads : KnownEdge H → V) (i j : Fin n) : V :=
  if hij : i < j then
    if hH : i ∈ H ∧ j ∈ H then
      honestPads ⟨(i, j), hij, hH⟩
    else
      knownPads ⟨(i, j), hij, hH⟩
  else if hji : j < i then
    if hH : j ∈ H ∧ i ∈ H then
      honestPads ⟨(j, i), hji, hH⟩
    else
      knownPads ⟨(j, i), hji, hH⟩
  else
    0

/-- `buildSymmetricPads` always produces a symmetric pad matrix. -/
theorem isSymmetricPads_buildSymmetricPads {n : ℕ} {V : Type*} [Zero V] (H : Finset (Fin n))
    (honestPads : HonestEdge H → V) (knownPads : KnownEdge H → V) :
    IsSymmetricPads (buildSymmetricPads H honestPads knownPads) := by
  rw [isSymmetricPads_iff]
  intro i j
  unfold buildSymmetricPads
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := not_lt_of_gt hij
    simp [hij, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt_of_gt hji
    simp [hji, hnot]

/-- Full adversary view distribution in QKD one-time pad mode: the adversary (malicious SP plus
corrupt participants outside `H`) observes all corrupt-incident pads `knownPads` together with all
`n` masked participant vectors `C_1, ..., C_n`. -/
noncomputable def qadrOtpViewPMF {n : ℕ} {V : Type*} [AddCommGroup V] [Fintype V]
    (H : Finset (Fin n)) (msg : Fin n → V) :
    PMF ((KnownEdge H → V) × (Fin n → V)) :=
  (uniformOfFintype (KnownEdge H → V)).bind fun knownPads ↦
    (uniformOfFintype (HonestEdge H → V)).map fun honestPads ↦
      (knownPads, maskedVector msg (buildSymmetricPads H honestPads knownPads))

/-- Full adversary view distribution in hybrid QKD + QS-PRF mode (`Cslib.Crypto.PRG.Generator`):
each pair shares an independent uniform QKD seed `S_{ij}`, expanded into a pad `G S_{ij}`. The
adversary sees all corrupt-incident seeds `knownSeeds` and all `n` masked vectors `C_1, ..., C_n`.
-/
noncomputable def qadrHybridViewPMF {n : ℕ} {Seed V : Type*} [AddCommGroup V]
    [Fintype Seed] [Nonempty Seed]
    (H : Finset (Fin n)) (G : Cslib.Crypto.PRG.Generator Seed V) (msg : Fin n → V) :
    PMF ((KnownEdge H → Seed) × (Fin n → V)) :=
  (uniformOfFintype (KnownEdge H → Seed)).bind fun knownSeeds ↦
    (uniformOfFintype (HonestEdge H → Seed)).map fun honestSeeds ↦
      (knownSeeds, maskedVector msg
        (buildSymmetricPads H (fun e ↦ G (honestSeeds e)) (fun e ↦ G (knownSeeds e))))

/-! ### Star-Edge Translation Lemma and Exact Information-Theoretic Anonymity -/

private def starEdgeOf {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    (h : H.erase h₀) : HonestEdge H :=
  if hlt : h₀ < h.1 then
    ⟨(h₀, h.1), hlt, hh₀, Finset.mem_of_mem_erase h.2⟩
  else
    have hgt : h.1 < h₀ := lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp h.2).1
    ⟨(h.1, h₀), hgt, Finset.mem_of_mem_erase h.2, hh₀⟩

private abbrev isStarEdge {n : ℕ} {H : Finset (Fin n)} (h₀ : Fin n) (e : HonestEdge H) : Prop :=
  e.1.1 = h₀ ∨ e.1.2 = h₀

private def starEndpoint {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n}
    (e : HonestEdge H) (hs : isStarEdge h₀ e) : H.erase h₀ :=
  if h1 : e.1.1 = h₀ then
    ⟨e.1.2, Finset.mem_erase.mpr ⟨(h1 ▸ e.2.1).ne', e.2.2.2⟩⟩
  else
    have h2 : e.1.2 = h₀ := hs.resolve_left h1
    ⟨e.1.1, Finset.mem_erase.mpr ⟨(h2 ▸ e.2.1).ne, e.2.2.1⟩⟩

private lemma starEdgeOf_isStar {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    (h : H.erase h₀) : isStarEdge h₀ (starEdgeOf hh₀ h) := by
  unfold starEdgeOf
  dsimp only [isStarEdge]
  split_ifs <;> simp

private lemma starEndpoint_starEdgeOf {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    (h : H.erase h₀) : starEndpoint (starEdgeOf hh₀ h) (starEdgeOf_isStar hh₀ h) = h := by
  apply Subtype.ext
  dsimp only [starEndpoint, starEdgeOf]
  split_ifs with hlt h1 h2
  · rfl
  · exact absurd rfl h1
  · exfalso
    exact (Finset.mem_erase.mp h.2).1 h2
  · rfl

private lemma starEdgeOf_starEndpoint {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    (e : HonestEdge H) (hs : isStarEdge h₀ e) :
    starEdgeOf hh₀ (starEndpoint e hs) = e := by
  apply Subtype.ext
  rcases e with ⟨⟨a, b⟩, hab, ha, hb⟩
  dsimp only [starEdgeOf, starEndpoint, isStarEdge] at hs ⊢
  by_cases h1 : a = h₀
  · subst h1
    simp only [↓reduceDIte, hab]
  · have h2 : b = h₀ := hs.resolve_left h1
    subst h2
    have hnot : ¬ b < a := not_lt_of_gt hab
    simp only [h1, ↓reduceDIte, hnot]

private abbrev NonStarEdge {n : ℕ} (H : Finset (Fin n)) (h₀ : Fin n) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ H ∧ p.2 ∈ H ∧ ¬ (p.1 = h₀ ∨ p.2 = h₀) }

private def splitHonestPads {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {V : Type*} :
    (HonestEdge H → V) ≃ (NonStarEdge H h₀ → V) × (H.erase h₀ → V) where
  toFun f := (fun e ↦ f ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩, fun h ↦ f (starEdgeOf hh₀ h))
  invFun p e :=
    if hs : isStarEdge h₀ e then
      p.2 (starEndpoint e hs)
    else
      p.1 ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, hs⟩
  left_inv f := by
    funext e
    by_cases hs : isStarEdge h₀ e
    · dsimp only
      rw [dite_eq_left hs, starEdgeOf_starEndpoint hh₀ e hs]
    · dsimp only
      rw [dite_eq_right hs]
  right_inv p := by
    apply Prod.ext
    · funext e
      dsimp only
      rw [dite_eq_right e.2.2.2.2]
    · funext h
      have hs : isStarEdge h₀ (starEdgeOf hh₀ h) := starEdgeOf_isStar hh₀ h
      dsimp only
      rw [dite_eq_left hs, starEndpoint_starEdgeOf hh₀ h]

private lemma buildSymmetricPads_shift_star {n : ℕ} {V : Type*} [AddCommGroup V]
    {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    (knownPads : KnownEdge H → V)
    (nonStarPads : NonStarEdge H h₀ → V)
    (starPads δ : H.erase h₀ → V) (i j : Fin n) (hne : j ≠ i) :
    buildSymmetricPads H ((splitHonestPads hh₀).symm (nonStarPads, starPads + δ)) knownPads i j =
      buildSymmetricPads H ((splitHonestPads hh₀).symm (nonStarPads, starPads)) knownPads i j +
        (if i = h₀ then
          if hj : j ∈ H.erase h₀ then δ ⟨j, hj⟩ else 0
        else if j = h₀ then
          if hiH : i ∈ H.erase h₀ then δ ⟨i, hiH⟩ else 0
        else 0) := by
  unfold buildSymmetricPads
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij, ↓reduceDIte]
    by_cases hH : i ∈ H ∧ j ∈ H
    · simp only [hH]
      let e : HonestEdge H := ⟨(i, j), hij, hH⟩
      change (splitHonestPads hh₀).symm (nonStarPads, starPads + δ) e =
        (splitHonestPads hh₀).symm (nonStarPads, starPads) e + _
      dsimp only [splitHonestPads, Equiv.coe_fn_symm_mk]
      by_cases hi : i = h₀
      · have hs : isStarEdge h₀ e := Or.inl hi
        have hj : j ∈ H.erase h₀ := Finset.mem_erase.mpr ⟨hi ▸ hne, hH.2⟩
        have hend : starEndpoint e hs = ⟨j, hj⟩ := by
          apply Subtype.ext
          simp [starEndpoint, e, hi]
        rw [dite_eq_left hs, dite_eq_left hs, hend, ite_eq_left hi, dite_eq_left hj,
          Pi.add_apply]
      · by_cases hj : j = h₀
        · have hs : isStarEdge h₀ e := Or.inr hj
          have hiH : i ∈ H.erase h₀ := Finset.mem_erase.mpr ⟨hi, hH.1⟩
          have hend : starEndpoint e hs = ⟨i, hiH⟩ := by
            apply Subtype.ext
            simp [starEndpoint, e, hi]
          rw [dite_eq_left hs, dite_eq_left hs, hend, ite_eq_right hi, ite_eq_left hj,
            dite_eq_left hiH, Pi.add_apply]
        · have hs : ¬ isStarEdge h₀ e := by simp [isStarEdge, e, hi, hj]
          rw [dite_eq_right hs, dite_eq_right hs, ite_eq_right hi, ite_eq_right hj, add_zero]
    · simp only [hH, ↓reduceDIte]
      by_cases hi : i = h₀
      · have hj : j ∉ H.erase h₀ := fun hmem ↦ hH ⟨hi ▸ hh₀, Finset.mem_of_mem_erase hmem⟩
        simp [hi, hj]
      · by_cases hj : j = h₀
        · have hiH : i ∉ H.erase h₀ := fun hmem ↦ hH ⟨Finset.mem_of_mem_erase hmem, hj ▸ hh₀⟩
          simp [hi, hj, hiH]
        · simp [hi, hj]
  · exact absurd rfl hne
  · have hnot : ¬ i < j := not_lt_of_gt hji
    simp only [hnot, hji, ↓reduceDIte]
    by_cases hH : j ∈ H ∧ i ∈ H
    · simp only [hH]
      let e : HonestEdge H := ⟨(j, i), hji, hH⟩
      change (splitHonestPads hh₀).symm (nonStarPads, starPads + δ) e =
        (splitHonestPads hh₀).symm (nonStarPads, starPads) e + _
      dsimp only [splitHonestPads, Equiv.coe_fn_symm_mk]
      by_cases hi : i = h₀
      · have hjne : j ≠ h₀ := hi ▸ hne
        have hs : isStarEdge h₀ e := Or.inr hi
        have hj : j ∈ H.erase h₀ := Finset.mem_erase.mpr ⟨hjne, hH.1⟩
        have hend : starEndpoint e hs = ⟨j, hj⟩ := by
          apply Subtype.ext
          simp [starEndpoint, e, hjne]
        rw [dite_eq_left hs, dite_eq_left hs, hend, ite_eq_left hi, dite_eq_left hj,
          Pi.add_apply]
      · by_cases hj : j = h₀
        · have hs : isStarEdge h₀ e := Or.inl hj
          have hiH : i ∈ H.erase h₀ := Finset.mem_erase.mpr ⟨hi, hH.2⟩
          have hend : starEndpoint e hs = ⟨i, hiH⟩ := by
            apply Subtype.ext
            simp [starEndpoint, e, hj]
          rw [dite_eq_left hs, dite_eq_left hs, hend, ite_eq_right hi, ite_eq_left hj,
            dite_eq_left hiH, Pi.add_apply]
        · have hs : ¬ isStarEdge h₀ e := by simp [isStarEdge, e, hi, hj]
          rw [dite_eq_right hs, dite_eq_right hs, ite_eq_right hi, ite_eq_right hj, add_zero]
    · simp only [hH, ↓reduceDIte]
      by_cases hi : i = h₀
      · have hj : j ∉ H.erase h₀ := fun hmem ↦ hH ⟨Finset.mem_of_mem_erase hmem, hi ▸ hh₀⟩
        simp [hi, hj]
      · by_cases hj : j = h₀
        · have hiH : i ∉ H.erase h₀ := fun hmem ↦ hH ⟨hj ▸ hh₀, Finset.mem_of_mem_erase hmem⟩
          simp [hi, hj, hiH]
        · simp [hi, hj]

private lemma maskedVector_shift_star_eq {n : ℕ} {V : Type*} [AddCommGroup V]
    (h2 : ∀ v : V, v + v = 0)
    {H : Finset (Fin n)} {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {msg₁ msg₂ : Fin n → V}
    (hcorrupt : ∀ i, i ∉ H → msg₁ i = msg₂ i)
    (hsum : ∑ i ∈ H, msg₁ i = ∑ i ∈ H, msg₂ i)
    (knownPads : KnownEdge H → V)
    (nonStarPads : NonStarEdge H h₀ → V)
    (starPads : H.erase h₀ → V) :
    maskedVector msg₂
        (buildSymmetricPads H
          ((splitHonestPads hh₀).symm (nonStarPads, starPads + fun h ↦ msg₁ h.1 + msg₂ h.1))
          knownPads) =
      maskedVector msg₁
        (buildSymmetricPads H ((splitHonestPads hh₀).symm (nonStarPads, starPads)) knownPads) := by
  let δ : H.erase h₀ → V := fun h ↦ msg₁ h.1 + msg₂ h.1
  funext i
  rw [maskedVector_eq, maskedVector_eq]
  have hpad :
      ∑ j ∈ Finset.univ.erase i,
        buildSymmetricPads H ((splitHonestPads hh₀).symm (nonStarPads, starPads + δ))
          knownPads i j =
      (∑ j ∈ Finset.univ.erase i,
        buildSymmetricPads H ((splitHonestPads hh₀).symm (nonStarPads, starPads))
          knownPads i j) +
      ∑ j ∈ Finset.univ.erase i,
        (if i = h₀ then
          if hj : j ∈ H.erase h₀ then δ ⟨j, hj⟩ else 0
        else if j = h₀ then
          if hiH : i ∈ H.erase h₀ then δ ⟨i, hiH⟩ else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact buildSymmetricPads_shift_star hh₀ knownPads nonStarPads starPads δ i j
      (Finset.mem_erase.mp hj).1
  rw [hpad, ← add_assoc, add_comm (msg₂ i), add_assoc, add_comm (msg₁ i)]
  congr 1
  by_cases hi : i = h₀
  · subst hi
    simp only [↓reduceIte]
    have hδsum :
        ∑ j ∈ Finset.univ.erase i, (if hj : j ∈ H.erase i then δ ⟨j, hj⟩ else 0) =
          ∑ j ∈ H.erase i, (msg₁ j + msg₂ j) := by
      have hsub : H.erase i ⊆ Finset.univ.erase i :=
        Finset.erase_subset_erase i (Finset.subset_univ H)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj, δ]
      · intro j _ hjnot
        simp [hjnot]
    rw [hδsum, Finset.sum_add_distrib]
    have h1 := Finset.add_sum_erase H msg₁ hh₀
    have h2' := Finset.add_sum_erase H msg₂ hh₀
    have hrem : ∑ j ∈ H.erase i, msg₁ j + (∑ j ∈ H.erase i, msg₁ j) = 0 := h2 _
    have hstep :
        (∑ j ∈ H.erase i, msg₁ j) + (∑ j ∈ H.erase i, msg₂ j) + msg₂ i =
          (∑ j ∈ H.erase i, msg₁ j) + ∑ j ∈ H, msg₂ j := by
      rw [add_assoc, add_comm (∑ j ∈ H.erase i, msg₂ j) (msg₂ i), h2']
    rw [add_comm (msg₂ i), hstep, ← hsum, ← h1, ← add_assoc,
      add_comm (∑ j ∈ H.erase i, msg₁ j) (msg₁ i), add_assoc, hrem, add_zero]
  · simp only [hi, ↓reduceIte]
    have hh0mem : h₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ h₀⟩
    rw [Finset.sum_eq_single h₀]
    · by_cases hiH : i ∈ H.erase h₀
      · simp only [↓reduceIte, ↓reduceDIte, hiH, δ]
        rw [add_comm (msg₁ i) (msg₂ i), ← add_assoc, h2 (msg₂ i), zero_add]
      · have hnotH : i ∉ H := fun hmem ↦ hiH (Finset.mem_erase.mpr ⟨hi, hmem⟩)
        simp [hiH, hcorrupt i hnotH]
    · intro j _ hjne
      simp [hjne]
    · intro hnot
      exact absurd hh0mem hnot

/-- **Exact Information-Theoretic Transcript Dependence Only on Honest XOR Sum (Sections VI.A
and VI.D, `main.tex:285-290,374-376`)**: in QKD one-time pad mode, if two message profiles
`msg₁, msg₂` agree on corrupt participants and have the same XOR sum over the honest set `H`,
then the adversary's full view distribution (all corrupt-incident pads and all `n` masked
vectors `C_1, ..., C_n`) is strictly identical. -/
theorem qadrOtpViewPMF_eq_of_honest_sum_eq {n : ℕ} {V : Type*} [AddCommGroup V] [Fintype V]
    (h2 : ∀ v : V, v + v = 0)
    {H : Finset (Fin n)} (hH : H.Nonempty)
    {msg₁ msg₂ : Fin n → V}
    (hcorrupt : ∀ i, i ∉ H → msg₁ i = msg₂ i)
    (hsum : ∑ i ∈ H, msg₁ i = ∑ i ∈ H, msg₂ i) :
    qadrOtpViewPMF H msg₁ = qadrOtpViewPMF H msg₂ := by
  obtain ⟨h₀, hh₀⟩ := hH
  unfold qadrOtpViewPMF
  congr 1
  funext knownPads
  let e := splitHonestPads (V := V) hh₀
  have h1 :
      (uniformOfFintype (HonestEdge H → V)).map
        (fun honestPads ↦
          (knownPads, maskedVector msg₁ (buildSymmetricPads H honestPads knownPads))) =
      ((uniformOfFintype (NonStarEdge H h₀ → V)).bind fun nonStarPads ↦
        (uniformOfFintype (H.erase h₀ → V)).map fun starPads ↦
          (knownPads, maskedVector msg₁
            (buildSymmetricPads H (e.symm (nonStarPads, starPads)) knownPads))) := by
    rw [← uniformOfFintype_map_equiv e.symm, PMF.map_comp,
      ← uniformOfFintype_prod (NonStarEdge H h₀ → V) (H.erase h₀ → V), PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext nonStarPads
    rw [PMF.map_comp]
    rfl
  have h2_eq :
      (uniformOfFintype (HonestEdge H → V)).map
        (fun honestPads ↦
          (knownPads, maskedVector msg₂ (buildSymmetricPads H honestPads knownPads))) =
      ((uniformOfFintype (NonStarEdge H h₀ → V)).bind fun nonStarPads ↦
        (uniformOfFintype (H.erase h₀ → V)).map fun starPads ↦
          (knownPads, maskedVector msg₂
            (buildSymmetricPads H (e.symm (nonStarPads, starPads)) knownPads))) := by
    rw [← uniformOfFintype_map_equiv e.symm, PMF.map_comp,
      ← uniformOfFintype_prod (NonStarEdge H h₀ → V) (H.erase h₀ → V), PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext nonStarPads
    rw [PMF.map_comp]
    rfl
  rw [h1, h2_eq]
  apply congrArg (PMF.bind _)
  funext nonStarPads
  let δ : H.erase h₀ → V := fun h ↦ msg₁ h.1 + msg₂ h.1
  conv_rhs => rw [← uniformOfFintype_map_add_right δ, PMF.map_comp]
  congr 1
  funext starPads
  change (knownPads, maskedVector msg₁
      (buildSymmetricPads H (e.symm (nonStarPads, starPads)) knownPads)) =
    (knownPads, maskedVector msg₂
      (buildSymmetricPads H (e.symm (nonStarPads, starPads + δ)) knownPads))
  congr 1
  exact (maskedVector_shift_star_eq h2 hh₀ hcorrupt hsum knownPads nonStarPads starPads).symm

/-- **Theorem (Perfect Unlinkability in QKD-OTP Mode, Definition 2, Sections VI.A and VI.D,
`main.tex:156-158,285-290,374-376`)**: for any honest set `H` (in particular any coalition of up
to `n - 2` corrupt participants plus a malicious SP), QADR in QKD-OTP mode achieves exact
information-theoretic unlinkability (`StatisticallyClose _ _ 0`). -/
theorem qadrOtp_unlinkable {n : ℕ} {V : Type*} [AddCommGroup V] [Fintype V]
    (h2 : ∀ v : V, v + v = 0)
    {H : Finset (Fin n)} (hH : H.Nonempty) :
    Unlinkable H (qadrOtpViewPMF (V := V) H) 0 := by
  rw [unlinkable_iff]
  intro msg σ hσ
  rw [statisticallyClose_zero_iff]
  apply qadrOtpViewPMF_eq_of_honest_sum_eq h2 hH
  · intro i hi
    simp [fixesCompl_apply hσ hi]
  · refine (Finset.sum_nbij σ ?_ ?_ ?_ ?_).symm
    · intro i hi
      exact fixesCompl_mem hσ hi
    · intro i _ j _ h
      exact σ.injective h
    · intro i hi
      refine ⟨σ⁻¹ i, ?_, by simp⟩
      exact Finset.mem_coe.mpr (fixesCompl_mem (fixesCompl_inv hσ) (Finset.mem_coe.mp hi))
    · intro _ _
      rfl

/-- Helper: if a channel is constant on the support of `p`, then conditioning on any observable
output leaves the prior `p` unchanged. -/
private lemma posteriorDist_eq_prior_of_const_on_support {α β : Type*}
    (p : PMF α) (f : α → PMF β) (q : PMF β)
    (hconst : ∀ a ∈ p.support, f a = q)
    (b : β) (hb : b ∈ (p.bind f).support) :
    posteriorDist p f b hb = p := by
  have hbind : p.bind f = q := by
    calc p.bind f = p.bind (fun _ ↦ q) := bind_congr_on_support p f (fun _ ↦ q) hconst
      _ = q := PMF.bind_const p q
  ext a
  rw [posteriorDist_apply, bind_pair_apply, hbind]
  by_cases ha : a ∈ p.support
  · rw [hconst a ha]
    exact ENNReal.mul_div_cancel_right ((PMF.mem_support_iff _ _).mp (hbind ▸ hb))
      (PMF.apply_ne_top _ _)
  · have hp0 : p a = 0 := by rwa [PMF.mem_support_iff, not_not] at ha
    simp [hp0]

/-- **Theorem (Perfect Sender Anonymity in QKD-OTP Mode, Definition 1, Sections VI.A and VI.D,
`main.tex:153-155,285-290,374-376`)**: conditioning on any observable QADR transcript leaves the
adversary's posterior over the message originator uniformly distributed over `H`. -/
theorem qadrOtp_senderAnonymous {n : ℕ} {V : Type*} [AddCommGroup V] [Fintype V]
    (h2 : ∀ v : V, v + v = 0)
    {H : Finset (Fin n)} (hH : H.Nonempty) :
    SenderAnonymous H hH (qadrOtpViewPMF (V := V) H) := by
  rw [senderAnonymous_iff]
  intro msg i₀ hi₀
  dsimp only
  intro v hv
  apply posteriorDist_eq_prior_of_const_on_support _ _ (qadrOtpViewPMF H msg) _ v hv
  intro i hi
  have hiH : i ∈ H := (mem_support_uniformOfFinset_iff hH i).mp hi
  have hfix : FixesCompl H (Equiv.swap i₀ i) := by
    rw [fixesCompl_iff]
    intro j hj
    have hj1 : j ≠ i₀ := fun h ↦ hj (h ▸ hi₀)
    have hj2 : j ≠ i := fun h ↦ hj (h ▸ hiH)
    exact Equiv.swap_apply_of_ne_of_ne hj1 hj2
  have hunlink := (unlinkable_iff H _ 0).mp (qadrOtp_unlinkable (V := V) h2 hH) msg
    (Equiv.swap i₀ i) hfix
  exact ((statisticallyClose_zero_iff _ _).mp hunlink).symm

/-! ### Hybrid QS-PRF Computational Unlinkability Reduction (Sections III.B and VI.A) -/

/-- Hybrid distribution on `Fin k → Output`: coordinates `< m` are sampled uniformly from `Output`,
and coordinates `≥ m` are sampled from `G` applied to independent uniform seeds. -/
noncomputable def multiPadHybrid {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k m : ℕ) : PMF (Fin k → Output) :=
  (uniformOfFintype (Fin k → Seed)).bind fun seeds ↦
    (uniformOfFintype (Fin k → Output)).map fun unif i ↦
      if i.val < m then unif i else G (seeds i)

/-- Single-pad hybrid reduction for coordinate `j : Fin k`: given a challenge pad `y : Output`,
samples uniform pads for indices `< j` and QS-PRF pads for indices `> j`, places `y` at `j`, and
invokes the multi-pad distinguisher `A`. -/
noncomputable def multiPadReduction {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ) (j : Fin k)
    (A : Cslib.Crypto.PRG.Adversary (Fin k → Output)) :
    Cslib.Crypto.PRG.Adversary Output :=
  fun y ↦
    (uniformOfFintype (Fin k → Seed)).bind fun seeds ↦
      (uniformOfFintype (Fin k → Output)).bind fun unif ↦
        A fun i ↦
          if i = j then y
          else if i.val < j.val then unif i
          else G (seeds i)

private lemma multiPadHybrid_zero {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ) :
    multiPadHybrid G k 0 = (uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i)) := by
  unfold multiPadHybrid
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hconst : ∀ s : Fin k → Seed,
      (uniformOfFintype (Fin k → Output)).map (fun _ i ↦ G (s i)) =
        PMF.pure (fun i ↦ G (s i)) :=
    fun s ↦ PMF.map_const _ (fun i ↦ G (s i))
  simp_rw [hconst]
  rfl

private lemma multiPadHybrid_self {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ) :
    multiPadHybrid G k k = uniformOfFintype (Fin k → Output) := by
  unfold multiPadHybrid
  have hlt : ∀ (s : Fin k → Seed),
      (uniformOfFintype (Fin k → Output)).map
          (fun u (i : Fin k) ↦ if i.val < k then u i else G (s i)) =
        uniformOfFintype (Fin k → Output) := by
    intro s
    have hfun : (fun u (i : Fin k) ↦ if i.val < k then u i else G (s i)) = id := by
      funext u i
      simp [i.isLt]
    rw [hfun, PMF.map_id]
  simp_rw [hlt]
  exact PMF.bind_const _ _

private def swapCoord {k : ℕ} {α : Type*} (j : Fin k) :
    α × (Fin k → α) ≃ α × (Fin k → α) where
  toFun p := (p.2 j, Function.update p.2 j p.1)
  invFun p := (p.2 j, Function.update p.2 j p.1)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      by_cases h : i = j <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      by_cases h : i = j <;> simp [h]

private lemma multiPadHybrid_bind_eq_real {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ) (j : Fin k)
    (A : Cslib.Crypto.PRG.Adversary (Fin k → Output)) :
    (multiPadHybrid G k j.val).bind A = G.realExperiment (multiPadReduction G k j A) := by
  unfold multiPadHybrid multiPadReduction
  change _ = ((uniformOfFintype Seed).map G).bind _
  rw [PMF.bind_bind, PMF.bind_map]
  simp_rw [PMF.bind_map, Function.comp_def]
  have hrhs :
      ((uniformOfFintype Seed).bind fun s₀ ↦
        (uniformOfFintype (Fin k → Seed)).bind fun seeds ↦
          (uniformOfFintype (Fin k → Output)).bind fun unif ↦
            A fun i ↦ if i = j then G s₀ else if i.val < j.val then unif i else G (seeds i)) =
      (uniformOfFintype (Seed × (Fin k → Seed))).bind fun p ↦
        (uniformOfFintype (Fin k → Output)).bind fun unif ↦
          A fun i ↦ if i = j then G p.1 else if i.val < j.val then unif i else G (p.2 i) := by
    rw [← uniformOfFintype_prod Seed (Fin k → Seed), PMF.bind_bind]
    congr 1
    funext s₀
    rw [PMF.bind_map]
    rfl
  rw [hrhs, ← uniformOfFintype_map_equiv (swapCoord (α := Seed) j), PMF.bind_map]
  have hfun : ∀ (p : Seed × (Fin k → Seed)) (unif : Fin k → Output),
      (fun i : Fin k ↦
        if i = j then G (swapCoord j p).1
        else if i.val < j.val then unif i
        else G ((swapCoord j p).2 i)) =
      (fun i : Fin k ↦ if i.val < j.val then unif i else G (p.2 i)) := by
    intro p unif
    funext i
    by_cases hij : i = j
    · subst hij
      simp [swapCoord]
    · simp [swapCoord, hij]
  simp_rw [Function.comp_def, hfun]
  rw [← uniformOfFintype_prod Seed (Fin k → Seed), PMF.bind_bind]
  have hconst : ∀ s₀ : Seed,
      ((uniformOfFintype (Fin k → Seed)).map fun b ↦ (s₀, b)).bind
        (fun p ↦ (uniformOfFintype (Fin k → Output)).bind fun unif ↦
          A fun i ↦ if i.val < j.val then unif i else G (p.2 i)) =
      (uniformOfFintype (Fin k → Seed)).bind fun seeds ↦
        (uniformOfFintype (Fin k → Output)).bind fun unif ↦
          A fun i ↦ if i.val < j.val then unif i else G (seeds i) := by
    intro s₀
    rw [PMF.bind_map]
    rfl
  simp_rw [hconst]
  rw [PMF.bind_const]

private lemma multiPadHybrid_bind_succ_eq_ideal {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ) (j : Fin k)
    (A : Cslib.Crypto.PRG.Adversary (Fin k → Output)) :
    (multiPadHybrid G k (j.val + 1)).bind A =
      Cslib.Crypto.PRG.Generator.idealExperiment (multiPadReduction G k j A) := by
  unfold multiPadHybrid multiPadReduction
  change _ = (uniformOfFintype Output).bind _
  rw [PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (uniformOfFintype Output) (uniformOfFintype (Fin k → Seed))]
  congr 1
  funext seeds
  have hrhs :
      ((uniformOfFintype Output).bind fun u₀ ↦
        (uniformOfFintype (Fin k → Output)).bind fun unif ↦
          A fun i ↦ if i = j then u₀ else if i.val < j.val then unif i else G (seeds i)) =
      (uniformOfFintype (Output × (Fin k → Output))).bind fun p ↦
        A fun i ↦ if i = j then p.1 else if i.val < j.val then p.2 i else G (seeds i) := by
    rw [← uniformOfFintype_prod Output (Fin k → Output), PMF.bind_bind]
    congr 1
    funext u₀
    rw [PMF.bind_map]
    rfl
  rw [hrhs, ← uniformOfFintype_map_equiv (swapCoord (α := Output) j), PMF.bind_map]
  have hfun : ∀ p : Output × (Fin k → Output),
      (fun i : Fin k ↦
        if i = j then (swapCoord j p).1
        else if i.val < j.val then (swapCoord j p).2 i
        else G (seeds i)) =
      (fun i : Fin k ↦ if i.val < j.val + 1 then p.2 i else G (seeds i)) := by
    intro p
    funext i
    by_cases hij : i = j
    · subst hij
      simp [swapCoord]
    · have hiff : i.val < j.val ↔ i.val < j.val + 1 := by
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        omega
      simp [swapCoord, hij, hiff]
  simp_rw [Function.comp_def, hfun]
  rw [← uniformOfFintype_prod Output (Fin k → Output), PMF.bind_bind]
  have hconst : ∀ u₀ : Output,
      ((uniformOfFintype (Fin k → Output)).map fun b ↦ (u₀, b)).bind
        (fun p ↦ A fun i ↦ if i.val < j.val + 1 then p.2 i else G (seeds i)) =
      (uniformOfFintype (Fin k → Output)).bind fun unif ↦
        A fun i ↦ if i.val < j.val + 1 then unif i else G (seeds i) := by
    intro u₀
    rw [PMF.bind_map]
    rfl
  simp_rw [hconst]
  rw [PMF.bind_const]

/-- **Multi-Sample Hybrid Lemma for `Cslib.Crypto.PRG.Generator`**: replacing `k` independent
QS-PRF outputs with `k` independent uniform outputs changes any distinguisher's acceptance
probability by at most the sum of single-pad advantages across the `k` hybrid reductions. -/
theorem multiPad_hybrid_advantage_le {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : Cslib.Crypto.PRG.Generator Seed Output) (k : ℕ)
    (A : Cslib.Crypto.PRG.Adversary (Fin k → Output)) :
    |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A) true).toReal -
      (((uniformOfFintype (Fin k → Output)).bind A) true).toReal| ≤
      ∑ j : Fin k, G.advantage (multiPadReduction G k j A) := by
  rw [← multiPadHybrid_zero G k, ← multiPadHybrid_self G k]
  let f : ℕ → ℝ := fun m ↦ (((multiPadHybrid G k m).bind A) true).toReal
  change |f 0 - f k| ≤ _
  have htele : f 0 - f k = ∑ j : Fin k, (f j.val - f (j.val + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f m - f (m + 1))]
    exact (Finset.sum_range_sub' f k).symm
  rw [htele]
  calc |∑ j : Fin k, (f j.val - f (j.val + 1))|
      ≤ ∑ j : Fin k, |f j.val - f (j.val + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, G.advantage (multiPadReduction G k j A) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change |(((multiPadHybrid G k j.val).bind A) true).toReal -
            (((multiPadHybrid G k (j.val + 1)).bind A) true).toReal| =
          |((G.realExperiment (multiPadReduction G k j A)) true).toReal -
            ((Cslib.Crypto.PRG.Generator.idealExperiment (multiPadReduction G k j A)) true).toReal|
        rw [multiPadHybrid_bind_eq_real G k j A, multiPadHybrid_bind_succ_eq_ideal G k j A]

/-- Star-pad distinguisher lifting a QADR adversary distinguisher `D` on the full hybrid view
to a multi-pad distinguisher on the `|H| - 1` star edges rooted at `h₀ ∈ H`. -/
noncomputable def starPadDistinguisher {n : ℕ} {Seed V : Type*} [AddCommGroup V]
    [Fintype Seed] [Nonempty Seed]
    (H : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {k : ℕ} (eStar : Fin k ≃ H.erase h₀)
    (G : Cslib.Crypto.PRG.Generator Seed V)
    (msg : Fin n → V)
    (D : ((KnownEdge H → Seed) × (Fin n → V)) → PMF Bool) :
    Cslib.Crypto.PRG.Adversary (Fin k → V) :=
  fun starPads ↦
    (uniformOfFintype (KnownEdge H → Seed)).bind fun knownSeeds ↦
      (uniformOfFintype (NonStarEdge H h₀ → Seed)).bind fun nonStarSeeds ↦
        D (knownSeeds, maskedVector msg
          (buildSymmetricPads H
            ((splitHonestPads hh₀).symm
              (fun e ↦ G (nonStarSeeds e), fun h ↦ starPads (eStar.symm h)))
            (fun e ↦ G (knownSeeds e))))

private lemma qadrHybridViewPMF_bind_eq_starPad {n : ℕ} {Seed V : Type*}
    [AddCommGroup V] [Fintype Seed] [Nonempty Seed]
    (H : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {k : ℕ} (eStar : Fin k ≃ H.erase h₀)
    (G : Cslib.Crypto.PRG.Generator Seed V)
    (m : Fin n → V)
    (D : ((KnownEdge H → Seed) × (Fin n → V)) → PMF Bool) :
    (qadrHybridViewPMF H G m).bind D =
      ((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind
        (starPadDistinguisher H hh₀ eStar G m D) := by
  unfold qadrHybridViewPMF starPadDistinguisher
  rw [PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  let eS := splitHonestPads (V := Seed) hh₀
  let eFin : (H.erase h₀ → Seed) ≃ (Fin k → Seed) :=
    Equiv.arrowCongr eStar.symm (Equiv.refl Seed)
  have hhon : ∀ knownSeeds : KnownEdge H → Seed,
      ((uniformOfFintype (HonestEdge H → Seed)).bind fun honestSeeds ↦
        D (knownSeeds, maskedVector m
          (buildSymmetricPads H (fun e ↦ G (honestSeeds e)) (fun e ↦ G (knownSeeds e))))) =
      ((uniformOfFintype (Fin k → Seed)).bind fun starSeeds ↦
        (uniformOfFintype (NonStarEdge H h₀ → Seed)).bind fun nonStarSeeds ↦
          D (knownSeeds, maskedVector m
            (buildSymmetricPads H
              ((splitHonestPads hh₀).symm
                (fun e ↦ G (nonStarSeeds e), fun h ↦ G (starSeeds (eStar.symm h))))
              (fun e ↦ G (knownSeeds e))))) := by
    intro knownSeeds
    rw [← uniformOfFintype_map_equiv eS.symm, PMF.bind_map,
      ← uniformOfFintype_prod (NonStarEdge H h₀ → Seed) (H.erase h₀ → Seed),
      PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    rw [← uniformOfFintype_map_equiv eFin.symm, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext starSeeds
    apply congrArg (PMF.bind _)
    funext nonStarSeeds
    have hpadEq :
        (fun e ↦ G ((eS.symm (nonStarSeeds, eFin.symm starSeeds)) e)) =
          (splitHonestPads hh₀).symm
            (fun e ↦ G (nonStarSeeds e), fun h ↦ G (starSeeds (eStar.symm h))) := by
      funext e
      dsimp only [eS, eFin, splitHonestPads, Equiv.coe_fn_symm_mk]
      by_cases hs : isStarEdge h₀ e
      · rw [dite_eq_left hs, dite_eq_left hs]
        rfl
      · rw [dite_eq_right hs, dite_eq_right hs]
    rw [hpadEq]
  simp_rw [hhon]
  rw [PMF.bind_comm]

private lemma starPadDistinguisher_uniform_perm_eq {n : ℕ} {Seed V : Type*}
    [AddCommGroup V] [Fintype V] [Fintype Seed] [Nonempty Seed]
    (h2 : ∀ v : V, v + v = 0)
    (H : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {k : ℕ} (eStar : Fin k ≃ H.erase h₀)
    (G : Cslib.Crypto.PRG.Generator Seed V)
    (msg : Fin n → V) (σ : Equiv.Perm (Fin n)) (hσ : FixesCompl H σ)
    (D : ((KnownEdge H → Seed) × (Fin n → V)) → PMF Bool) :
    (uniformOfFintype (Fin k → V)).bind (starPadDistinguisher H hh₀ eStar G msg D) =
      (uniformOfFintype (Fin k → V)).bind (starPadDistinguisher H hh₀ eStar G (msg ∘ σ) D) := by
  unfold starPadDistinguisher
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext knownSeeds
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext nonStarSeeds
  have hcorrupt : ∀ i, i ∉ H → msg i = (msg ∘ σ) i := by
    intro i hi
    simp [fixesCompl_apply hσ hi]
  have hsum : ∑ i ∈ H, msg i = ∑ i ∈ H, (msg ∘ σ) i := by
    refine (Finset.sum_nbij σ ?_ ?_ ?_ ?_).symm
    · intro i hi
      exact fixesCompl_mem hσ hi
    · intro i _ j _ h
      exact σ.injective h
    · intro i hi
      refine ⟨σ⁻¹ i, ?_, by simp⟩
      exact Finset.mem_coe.mpr (fixesCompl_mem (fixesCompl_inv hσ) (Finset.mem_coe.mp hi))
    · intro _ _
      rfl
  let δ : Fin k → V := fun j ↦ msg (eStar j).1 + (msg ∘ σ) (eStar j).1
  conv_rhs => rw [← uniformOfFintype_map_add_right δ, PMF.bind_map]
  congr 1
  funext starPads
  change D (knownSeeds, maskedVector msg
      (buildSymmetricPads H
        ((splitHonestPads hh₀).symm
          (fun e ↦ G (nonStarSeeds e), fun h ↦ starPads (eStar.symm h)))
        (fun e ↦ G (knownSeeds e)))) =
    D (knownSeeds, maskedVector (msg ∘ σ)
      (buildSymmetricPads H
        ((splitHonestPads hh₀).symm
          (fun e ↦ G (nonStarSeeds e), fun h ↦ (starPads + δ) (eStar.symm h)))
        (fun e ↦ G (knownSeeds e))))
  congr 2
  have hδfun :
      (fun h : H.erase h₀ ↦ (starPads + δ) (eStar.symm h)) =
        (fun h : H.erase h₀ ↦ starPads (eStar.symm h)) +
          fun h : H.erase h₀ ↦ msg h.1 + (msg ∘ σ) h.1 := by
    funext h
    simp [δ]
  rw [hδfun]
  exact (maskedVector_shift_star_eq h2 hh₀ hcorrupt hsum
    (fun e ↦ G (knownSeeds e)) (fun e ↦ G (nonStarSeeds e))
    (fun h ↦ starPads (eStar.symm h))).symm

/-- **Hybrid QS-PRF Computational Unlinkability Bound (Sections III.B and VI.A)**:
for any honest set `H` (`h₀ ∈ H`), any QS-PRF generator `G : Cslib.Crypto.PRG.Generator Seed V`
that is `ε`-secure against an admissible adversary class containing the `2 · (|H| - 1)` star-edge
hybrid reductions, and any honest permutation `σ` (`FixesCompl H σ`), any distinguisher `D` has
unlinkability advantage at most `2 · (|H| - 1) · ε`. -/
theorem qadrHybrid_unlinkability_advantage_le {n : ℕ} {Seed V : Type*}
    [AddCommGroup V] [Fintype V] [Fintype Seed] [Nonempty Seed]
    (h2 : ∀ v : V, v + v = 0)
    (H : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∈ H)
    {k : ℕ} (eStar : Fin k ≃ H.erase h₀)
    (G : Cslib.Crypto.PRG.Generator Seed V)
    {Admissible : Cslib.Crypto.PRG.Adversary V → Prop} {ε : ℝ≥0}
    (hG : G.Secure Admissible ε)
    (msg : Fin n → V) (σ : Equiv.Perm (Fin n)) (hσ : FixesCompl H σ)
    (D : ((KnownEdge H → Seed) × (Fin n → V)) → PMF Bool)
    (hAdm₁ : ∀ j : Fin k,
      Admissible (multiPadReduction G k j (starPadDistinguisher H hh₀ eStar G msg D)))
    (hAdm₂ : ∀ j : Fin k,
      Admissible (multiPadReduction G k j (starPadDistinguisher H hh₀ eStar G (msg ∘ σ) D))) :
    |(((qadrHybridViewPMF H G msg).bind D) true).toReal -
      (((qadrHybridViewPMF H G (msg ∘ σ)).bind D) true).toReal| ≤
      2 * (k : ℝ) * (ε : ℝ) := by
  rw [qadrHybridViewPMF_bind_eq_starPad H hh₀ eStar G msg D,
    qadrHybridViewPMF_bind_eq_starPad H hh₀ eStar G (msg ∘ σ) D]
  let A₁ := starPadDistinguisher H hh₀ eStar G msg D
  let A₂ := starPadDistinguisher H hh₀ eStar G (msg ∘ σ) D
  change |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₁) true).toReal -
    ((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal| ≤ _
  have h1 := multiPad_hybrid_advantage_le G k A₁
  have h2_bd := multiPad_hybrid_advantage_le G k A₂
  have hsum1 : ∑ j : Fin k, G.advantage (multiPadReduction G k j A₁) ≤ (k : ℝ) * (ε : ℝ) := by
    calc ∑ j : Fin k, G.advantage (multiPadReduction G k j A₁)
        ≤ ∑ _j : Fin k, (ε : ℝ) := Finset.sum_le_sum fun j _ ↦ hG _ (hAdm₁ j)
      _ = (k : ℝ) * (ε : ℝ) := by simp
  have hsum2 : ∑ j : Fin k, G.advantage (multiPadReduction G k j A₂) ≤ (k : ℝ) * (ε : ℝ) := by
    calc ∑ j : Fin k, G.advantage (multiPadReduction G k j A₂)
        ≤ ∑ _j : Fin k, (ε : ℝ) := Finset.sum_le_sum fun j _ ↦ hG _ (hAdm₂ j)
      _ = (k : ℝ) * (ε : ℝ) := by simp
  have hideal :
      (uniformOfFintype (Fin k → V)).bind A₁ = (uniformOfFintype (Fin k → V)).bind A₂ :=
    starPadDistinguisher_uniform_perm_eq h2 H hh₀ eStar G msg σ hσ D
  have hmid :
      (((uniformOfFintype (Fin k → V)).bind A₁) true).toReal =
        (((uniformOfFintype (Fin k → V)).bind A₂) true).toReal :=
    congrArg (fun p : PMF Bool ↦ (p true).toReal) hideal
  have htri := abs_sub_le
    ((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₁) true).toReal
    (((uniformOfFintype (Fin k → V)).bind A₁) true).toReal
    ((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal
  have htri' :
      |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₁) true).toReal -
          ((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal| ≤
        |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₁) true).toReal -
            (((uniformOfFintype (Fin k → V)).bind A₁) true).toReal| +
          |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal -
            (((uniformOfFintype (Fin k → V)).bind A₂) true).toReal| := by
    have hsw :
        |(((uniformOfFintype (Fin k → V)).bind A₁) true).toReal -
            ((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal| =
          |((((uniformOfFintype (Fin k → Seed)).map (fun s i ↦ G (s i))).bind A₂) true).toReal -
            (((uniformOfFintype (Fin k → V)).bind A₂) true).toReal| := by
      rw [hmid, abs_sub_comm]
    linarith
  linarith

/-! ### Anonymity Set Partitioning and Collision Structure Identities (Section VI.B.1) -/

/-- **Participant Partition Union (`main.tex:309`)**: every participant is either successful
(unique in their slot) or colliding (in a slot of occupancy `≥ 2`). -/
theorem successfulParticipants_union_collidingParticipants {n m : ℕ} (f : Fin n → Fin m) :
    successfulParticipants f ∪ collidingParticipants f = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_successfulParticipants_iff, mem_collidingParticipants_iff,
    Finset.mem_univ, iff_true]
  have h1 := one_le_slotOccupancy_self f i
  omega

/-- **Participant Partition Disjointness (`main.tex:309`)**: no participant is both successful
and colliding. -/
theorem successfulParticipants_disjoint_collidingParticipants {n m : ℕ} (f : Fin n → Fin m) :
    Disjoint (successfulParticipants f) (collidingParticipants f) := by
  refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
  simp only [mem_successfulParticipants_iff, mem_collidingParticipants_iff] at h1 h2
  omega

/-- Observed nonzero and zero slots partition `Fin m` (`main.tex:298`). -/
theorem nonzeroSlots_union_zeroSlots {m l : ℕ} (C : SlotVector m l) :
    nonzeroSlots C ∪ zeroSlots C = Finset.univ := by
  ext s
  simp only [Finset.mem_union, mem_nonzeroSlots_iff, mem_zeroSlots_iff, Finset.mem_univ, iff_true]
  exact ne_or_eq (C s) 0

/-- Observed nonzero and zero slots are disjoint (`main.tex:298`). -/
theorem nonzeroSlots_disjoint_zeroSlots {m l : ℕ} (C : SlotVector m l) :
    Disjoint (nonzeroSlots C) (zeroSlots C) := by
  refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
  simp only [mem_nonzeroSlots_iff, mem_zeroSlots_iff] at h1 h2
  exact h1 h2

/-- When every occupied slot has a nonzero aggregated SRM XOR sum (e.g., all collisions are
pairwise with distinct SRMs), the adversary's observed sets `ℳ_occ` and `ℳ_emp` coincide exactly
with `occupiedSlots f` and `emptySlots f`. -/
theorem nonzeroSlots_eq_occupiedSlots {n m l : ℕ} (f : Fin n → Fin m) (srm : Fin n → XorWord l)
    (C : SlotVector m l)
    (hC : ∀ s : Fin m, C s = ∑ i ∈ slotFiber f s, srm i)
    (hnoCancel : ∀ s ∈ occupiedSlots f, ∑ i ∈ slotFiber f s, srm i ≠ 0) :
    nonzeroSlots C = occupiedSlots f ∧ zeroSlots C = emptySlots f := by
  have hocc : nonzeroSlots C = occupiedSlots f := by
    ext s
    simp only [mem_nonzeroSlots_iff, mem_occupiedSlots_iff, hC s]
    constructor
    · intro hne
      by_contra hnot
      have h0 : slotOccupancy f s = 0 := by omega
      have hempty : slotFiber f s = ∅ := by
        rw [← Finset.card_eq_zero, ← slotOccupancy_eq_card_slotFiber]
        exact h0
      exact hne (by simp [hempty])
    · intro hpos
      exact hnoCancel s ((mem_occupiedSlots_iff f s).mpr hpos)
  refine ⟨hocc, ?_⟩
  ext s
  simp only [mem_zeroSlots_iff, mem_emptySlots_iff]
  have hmem : s ∈ nonzeroSlots C ↔ s ∈ occupiedSlots f := by rw [hocc]
  simp only [mem_nonzeroSlots_iff, mem_occupiedSlots_iff] at hmem
  constructor
  · intro h0
    have hnot : ¬ 0 < slotOccupancy f s := fun hpos ↦ (hmem.mpr hpos) h0
    omega
  · intro h0
    by_contra hne
    have hpos := hmem.mp hne
    omega

/-- **Collision Structure Participant Sum (`main.tex:316,495`)**: `∑_{k=1}^n k · c_k = n`, so
every slot assignment's collision structure vector satisfies `IsValidCollisionStructure`. -/
theorem sum_mul_collisionStructure_eq {n m : ℕ} (f : Fin n → Fin m) :
    IsValidCollisionStructure n (collisionStructure f) := by
  rw [isValidCollisionStructure_iff]
  have hfibsum : ∑ s : Fin m, slotOccupancy f s = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)
    have hcongr : ∑ s : Fin m, slotOccupancy f s =
        ∑ s : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = s).card := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [slotOccupancy_eq_card_slotFiber]
      congr 1
      ext i
      simp
    rw [hcongr]
    simpa [Finset.card_fin] using h.symm
  have hgroup :
      ∑ s : Fin m, slotOccupancy f s =
        ∑ k ∈ Finset.Icc 0 n, ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = k),
          slotOccupancy f s :=
    (Finset.sum_fiberwise_of_maps_to
      (fun s _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, slotOccupancy_le f s⟩)
      (fun s ↦ slotOccupancy f s)).symm
  have hinner : ∀ k ∈ Finset.Icc 0 n,
      (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = k), slotOccupancy f s) =
        k * collisionStructure f k := by
    intro k _
    have hcongr :
        (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = k), slotOccupancy f s) =
          ∑ _s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = k), k :=
      Finset.sum_congr rfl fun s hs ↦ (Finset.mem_filter.mp hs).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, collisionStructure_eq_card]
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  calc ∑ k ∈ Finset.Icc 1 n, k * collisionStructure f k
      = ∑ k ∈ Finset.Icc 0 n, k * collisionStructure f k := by
          rw [hsplit, Finset.sum_insert (by simp), zero_mul, zero_add]
    _ = ∑ k ∈ Finset.Icc 0 n,
          ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = k), slotOccupancy f s :=
          (Finset.sum_congr rfl hinner).symm
    _ = ∑ s : Fin m, slotOccupancy f s := hgroup.symm
    _ = n := hfibsum

/-- **Total Occupied Slots (`main.tex:316,495`)**: `#(occupiedSlots f) = ∑_{k=1}^n c_k`. -/
theorem card_occupiedSlots_eq_sum_collisionStructure {n m : ℕ} (f : Fin n → Fin m) :
    (occupiedSlots f).card = totalOccupiedSlots n (collisionStructure f) := by
  rw [totalOccupiedSlots_eq]
  have hcard :
      (occupiedSlots f).card =
        ∑ k ∈ Finset.Icc 1 n,
          ((occupiedSlots f).filter fun s : Fin m ↦ slotOccupancy f s = k).card := by
    refine Finset.card_eq_sum_card_fiberwise fun s hs ↦ ?_
    simp only [Finset.mem_coe, mem_occupiedSlots_iff, Finset.mem_Icc] at hs ⊢
    exact ⟨hs, slotOccupancy_le f s⟩
  rw [hcard]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [collisionStructure_eq_card]
  congr 1
  ext s
  simp only [Finset.mem_filter, mem_occupiedSlots_iff, Finset.mem_univ, true_and]
  have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨h ▸ hkpos, h⟩

/-- **Successful Participants Count (`main.tex:316`)**: `|𝒫_succ| = c_1`. -/
theorem card_successfulParticipants_eq {n m : ℕ} (f : Fin n → Fin m) :
    (successfulParticipants f).card = collisionStructure f 1 := by
  rw [collisionStructure_eq_card]
  have hmaps :
      ∀ i ∈ successfulParticipants f,
        f i ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_successfulParticipants_iff] at hi ⊢
    exact hi
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin m ↦ slotOccupancy f s = 1),
      ((successfulParticipants f).filter fun i ↦ f i = s).card = 1 := by
    intro s hs
    have hs1 : slotOccupancy f s = 1 := (Finset.mem_filter.mp hs).2
    have hset : (successfulParticipants f).filter (fun i ↦ f i = s) = slotFiber f s := by
      ext i
      simp only [Finset.mem_filter, mem_successfulParticipants_iff, mem_slotFiber_iff]
      constructor
      · exact fun h ↦ h.2
      · intro hfi
        exact ⟨hfi ▸ hs1, hfi⟩
    rw [hset, ← slotOccupancy_eq_card_slotFiber, hs1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Colliding Participants Count (`main.tex:316`)**: `|𝒫_coll| = n - c_1`. -/
theorem card_collidingParticipants_eq_sub {n m : ℕ} (f : Fin n → Fin m) :
    (collidingParticipants f).card = n - collisionStructure f 1 := by
  have hsum : (successfulParticipants f).card + (collidingParticipants f).card = n := by
    rw [← Finset.card_union_of_disjoint (successfulParticipants_disjoint_collidingParticipants f),
      successfulParticipants_union_collidingParticipants f, Finset.card_fin]
  rw [card_successfulParticipants_eq f] at hsum
  omega

/-- **Colliding Participants Sum Formula (`main.tex:316`)**:
`|𝒫_coll| = ∑_{k=2}^n k · c_k = n - c_1`. -/
theorem card_collidingParticipants_eq_sum {n m : ℕ} (f : Fin n → Fin m) :
    (collidingParticipants f).card = ∑ k ∈ Finset.Icc 2 n, k * collisionStructure f k := by
  rw [card_collidingParticipants_eq_sub f]
  have hvalid := (isValidCollisionStructure_iff n (collisionStructure f)).mp
    (sum_mul_collisionStructure_eq f)
  by_cases hn : n = 0
  · subst hn
    have h0 : collisionStructure f 1 = 0 := by
      rw [collisionStructure_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have h1 : slotOccupancy f s = 1 := (Finset.mem_filter.mp hs).2
      have hle := slotOccupancy_le f s
      omega
    simp [h0]
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), one_mul] at hvalid
    omega

/-! ### Collision `k`-Anonymity and Within-Partition Unlinkability (Section VI.B.2) -/

/-- Channel mapping participant `r`'s SRM `x` to the garbled XOR sum `x ⊕ ⨁_{i ≠ r} SRM_i` of a
`k`-way collision with independent uniform other SRMs (`main.tex:322`). -/
noncomputable def collisionSumChannel {k l : ℕ} (r : Fin k) (x : XorWord l) : PMF (XorWord l) :=
  (uniformOfFintype (Fin k → XorWord l)).map fun rest ↦ x + ∑ i ∈ Finset.univ.erase r, rest i

/-- **Collision `k`-Anonymity (`main.tex:322`)**: in a `k`-way collision (`k ≥ 2`) of independent
uniform `l`-bit SRMs, conditioning on the observed garbled XOR sum `S = ⨁_{i=1}^k SRM_i` leaves
the posterior distribution of every individual `SRM_r` strictly uniform on `XorWord l`. -/
theorem collision_sum_posterior_uniform {k l : ℕ} (hk : 2 ≤ k) (r : Fin k)
    (S : XorWord l)
    (hS : S ∈ ((uniformOfFintype (XorWord l)).bind (collisionSumChannel r)).support) :
    posteriorDist (uniformOfFintype (XorWord l)) (collisionSumChannel r) S hS =
      uniformOfFintype (XorWord l) := by
  apply posteriorDist_eq_prior_of_outputIndist
  intro x₀ x₁
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ r := by
    by_cases hr : r.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv : (1 : ℕ) = r.val := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hv : (0 : ℕ) = r.val := congrArg Fin.val h
      omega
  let δ : XorWord l := x₀ + x₁
  let eShift : Equiv.Perm (Fin k → XorWord l) :=
    { toFun := fun rest ↦ Function.update rest j (rest j + δ)
      invFun := fun rest ↦ Function.update rest j (rest j + δ)
      left_inv := fun rest ↦ by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [add_assoc]
        · simp [hi]
      right_inv := fun rest ↦ by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [add_assoc]
        · simp [hi] }
  have hjmem : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hcomp :
      (fun rest : Fin k → XorWord l ↦ x₀ + ∑ i ∈ Finset.univ.erase r, rest i) =
        (fun rest : Fin k → XorWord l ↦ x₁ + ∑ i ∈ Finset.univ.erase r, rest i) ∘ eShift := by
    funext rest
    dsimp only [Function.comp_def, eShift, Equiv.coe_fn_mk]
    rw [← Finset.add_sum_erase (Finset.univ.erase r) rest hjmem,
      ← Finset.add_sum_erase (Finset.univ.erase r) (Function.update rest j (rest j + δ)) hjmem,
      Function.update_self]
    have hrest :
        ∑ i ∈ (Finset.univ.erase r).erase j, Function.update rest j (rest j + δ) i =
          ∑ i ∈ (Finset.univ.erase r).erase j, rest i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [hrest]
    dsimp only [δ]
    have hcancel : x₁ + (rest j + (x₀ + x₁)) = x₀ + rest j := by
      calc x₁ + (rest j + (x₀ + x₁))
          = (x₁ + x₁) + (x₀ + rest j) := by abel
        _ = 0 + (x₀ + rest j) := by rw [xorWord_add_self]
        _ = x₀ + rest j := zero_add _
    rw [← add_assoc, ← add_assoc, hcancel]
  unfold collisionSumChannel
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eShift]

/-- **Within-Partition Unlinkability (`main.tex:322`)**: after Round 1 partitions participants
into `𝒫_succ` and `𝒫_coll`, honest permutations restricted to the colliding subset `H ∩ 𝒫_coll`
(or to any sub-partition `S ⊆ H`) retain exact information-theoretic unlinkability. -/
theorem roundTwo_partition_unlinkable {n m : ℕ} {V : Type*} [AddCommGroup V] [Fintype V]
    (h2 : ∀ v : V, v + v = 0)
    {H : Finset (Fin n)} (hH : H.Nonempty) (f₁ : Fin n → Fin m) :
    Unlinkable (H ∩ collidingParticipants f₁) (qadrOtpViewPMF (V := V) H) 0 := by
  rw [unlinkable_iff]
  intro msg σ hσ
  have hσH : FixesCompl H σ := by
    rw [fixesCompl_iff]
    intro i hi
    exact fixesCompl_apply hσ fun hmem ↦ hi (Finset.mem_inter.mp hmem).1
  exact (unlinkable_iff H _ 0).mp (qadrOtp_unlinkable (V := V) h2 hH) msg σ hσH

/-! ### Shannon Entropy Quantification of Anonymity Loss (Section VI.B.2, Eqs. (12)–(14)) -/

/-- **Initial Shannon Entropy (Eq. (12), `main.tex:328`)**: before Round 1, uniform uncertainty
over all `n > 0` participants has Shannon entropy `H_initial = -∑_{i=1}^n (1/n) log₂(1/n) = log₂ n`
bits. -/
theorem initialEntropy_eq {n : ℕ} (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    entropy (uniformOfFintype (Fin n)) = Real.logb 2 (n : ℝ) ∧
      -∑ _i : Fin n, (1 / (n : ℝ)) * Real.logb 2 (1 / (n : ℝ)) = Real.logb 2 (n : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  constructor
  · simp [Fintype.card_fin]
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, Real.logb_inv, mul_neg,
      neg_neg]
    field_simp [hn0]

/-- **Post-Round-1 Colliding-Group Entropy (Eq. (13), `main.tex:332`)**: confining the
adversary's uniform knowledge to `𝒫_coll` yields Shannon entropy `H_final = log₂(n - c₁)` bits. -/
theorem collidingEntropy_eq {n m : ℕ} (f : Fin n → Fin m)
    (hcoll : (collidingParticipants f).Nonempty) :
    entropy (uniformOfFinset (collidingParticipants f) hcoll) =
      Real.logb 2 ((n - collisionStructure f 1 : ℕ) : ℝ) := by
  have _ : Nonempty (collidingParticipants f) := Finset.nonempty_coe_sort.mpr hcoll
  rw [← uniformOfFintype_finset_map_val (collidingParticipants f),
    entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe,
    card_collidingParticipants_eq_sub f]

/-- Adversary information gain (anonymity loss) `I_gain = H_initial - H_final` in bits
(Eq. (14), `main.tex:335-337`). -/
noncomputable def anonymityInformationGain {n m : ℕ} (f : Fin n → Fin m)
    (hcoll : (collidingParticipants f).Nonempty) : ℝ :=
  let _ : Nonempty (Fin n) :=
    let ⟨i, _⟩ := hcoll
    ⟨i⟩
  entropy (uniformOfFintype (Fin n)) - entropy (uniformOfFinset (collidingParticipants f) hcoll)

/-- **Information Gain Formula (Eq. (14), `main.tex:335-337`)**:
`I_gain = log₂(n) - log₂(n - c₁) = log₂(n / (n - c₁))` bits. -/
theorem anonymityInformationGain_eq {n m : ℕ} (f : Fin n → Fin m)
    (hcoll : (collidingParticipants f).Nonempty) :
    anonymityInformationGain f hcoll =
        Real.logb 2 (n : ℝ) - Real.logb 2 ((n - collisionStructure f 1 : ℕ) : ℝ) ∧
      anonymityInformationGain f hcoll =
        Real.logb 2 ((n : ℝ) / ((n - collisionStructure f 1 : ℕ) : ℝ)) := by
  have hposColl : 0 < n - collisionStructure f 1 := by
    rw [← card_collidingParticipants_eq_sub f]
    exact Finset.card_pos.mpr hcoll
  have hn : 0 < n := by omega
  have hdiff :
      anonymityInformationGain f hcoll =
        Real.logb 2 (n : ℝ) - Real.logb 2 ((n - collisionStructure f 1 : ℕ) : ℝ) := by
    unfold anonymityInformationGain
    rw [collidingEntropy_eq f hcoll]
    simp [Fintype.card_fin]
  refine ⟨hdiff, ?_⟩
  rw [hdiff, ← Real.logb_div (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hposColl))]

/-- Adversary information gain is nonnegative and equals `0` iff no participant succeeded in
Round 1 (`c₁ = 0`). -/
theorem anonymityInformationGain_nonneg_and_eq_zero_iff {n m : ℕ} (f : Fin n → Fin m)
    (hcoll : (collidingParticipants f).Nonempty) :
    0 ≤ anonymityInformationGain f hcoll ∧
      (anonymityInformationGain f hcoll = 0 ↔ collisionStructure f 1 = 0) := by
  have hposColl : 0 < n - collisionStructure f 1 := by
    rw [← card_collidingParticipants_eq_sub f]
    exact Finset.card_pos.mpr hcoll
  have hc1_lt : collisionStructure f 1 < n := by omega
  have hposCollR : (0 : ℝ) < ((n - collisionStructure f 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hposColl
  have hleR : ((n - collisionStructure f 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n (collisionStructure f 1)
  have hdiv_ge : (1 : ℝ) ≤ (n : ℝ) / ((n - collisionStructure f 1 : ℕ) : ℝ) :=
    (one_le_div hposCollR).mpr hleR
  rw [(anonymityInformationGain_eq f hcoll).2]
  refine ⟨Real.logb_nonneg (by norm_num) hdiv_ge, ?_⟩
  have hposDiv : (0 : ℝ) < (n : ℝ) / ((n - collisionStructure f 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le zero_lt_one hdiv_ge
  constructor
  · intro h
    rw [Real.logb_eq_zero] at h
    rcases h with h2 | h1 | hneg | h0 | h1x | hnegx
    · norm_num at h2
    · norm_num at h1
    · norm_num at hneg
    · linarith
    · have heq : (n : ℝ) = ((n - collisionStructure f 1 : ℕ) : ℝ) :=
        (div_eq_one_iff_eq (ne_of_gt hposCollR)).mp h1x
      have heqN : n = n - collisionStructure f 1 := by exact_mod_cast heq
      omega
    · linarith
  · intro hc0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hc0, Nat.sub_zero, div_self hn0, Real.logb_one]

/-- **Guessing Probability Increase (`main.tex:320`)**: restricting to the colliding group
increases the adversary's guessing probability from `1 / n` to `1 / (n - c₁)` (strictly whenever
`c₁ > 0`). -/
theorem guessingProb_le_colliding {n m : ℕ} (f : Fin n → Fin m)
    (hcoll : (collidingParticipants f).Nonempty) :
    (1 : ℝ) / (n : ℝ) ≤ 1 / ((n - collisionStructure f 1 : ℕ) : ℝ) ∧
      (0 < collisionStructure f 1 →
        (1 : ℝ) / (n : ℝ) < 1 / ((n - collisionStructure f 1 : ℕ) : ℝ)) := by
  have hposColl : 0 < n - collisionStructure f 1 := by
    rw [← card_collidingParticipants_eq_sub f]
    exact Finset.card_pos.mpr hcoll
  have hposCollR : (0 : ℝ) < ((n - collisionStructure f 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hposColl
  refine ⟨one_div_le_one_div_of_le hposCollR (by exact_mod_cast Nat.sub_le n _), fun hcpos ↦ ?_⟩
  have hlt : ((n - collisionStructure f 1 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.sub_lt (by omega) hcpos
  exact one_div_lt_one_div_of_lt hposCollR hlt

/-! ### Verifiable Oblivious Shuffle Mitigation (Section VI.C, `main.tex:342-353`) -/

/-- Ideal verifiable oblivious shuffle distribution: applies a uniformly random permutation
`π ∈ Perm (Fin n)` to the list of `n` participant pseudonyms (`main.tex:347-348`). -/
noncomputable def obliviousShufflePMF {n : ℕ} {α : Type*} (pn : Fin n → α) :
    PMF (Fin n → α) :=
  (uniformOfFintype (Equiv.Perm (Fin n))).map fun π j ↦ pn (π j)

/-- **Oblivious Shuffle Unlinkability (`main.tex:350-352`)**: permuting the input pseudonyms by
any `σ : Perm (Fin n)` leaves the shuffled output distribution strictly unchanged (`dist = 0`). -/
theorem obliviousShuffle_unlinkable {n : ℕ} {α : Type*} [Fintype α] :
    Unlinkable (Finset.univ : Finset (Fin n)) (obliviousShufflePMF (n := n) (α := α)) 0 := by
  rw [unlinkable_iff]
  intro pn σ _
  rw [statisticallyClose_zero_iff]
  unfold obliviousShufflePMF
  have hcomp : (fun π : Equiv.Perm (Fin n) ↦ fun j ↦ (pn ∘ σ) (π j)) =
      (fun π : Equiv.Perm (Fin n) ↦ fun j ↦ pn (π j)) ∘ (Equiv.mulLeft σ) := by
    funext π j
    rfl
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv (Equiv.mulLeft σ)]

/-- **Oblivious Shuffle Slot Uniformity and Zero Partitioning (`main.tex:352`)**: for any output
slot `j : Fin n`, the index `π j` of the participant placed in slot `j` by a uniform shuffle is
uniformly distributed over all `n` participants, preserving full entropy `log₂ n` (`I_gain = 0`). -/
theorem obliviousShuffle_slot_uniform {n : ℕ} (hn : 0 < n) (j : Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j) = uniformOfFintype (Fin n) ∧
      entropy ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) =
        Real.logb 2 (n : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hunif :
      (uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j) = uniformOfFintype (Fin n) := by
    ext i
    have hconst : ∀ a b : Fin n,
        ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) a =
          ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) b := by
      intro a b
      have hswap :
          (uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ Equiv.swap a b (π j)) =
            (uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j) := by
        have hcomp : (fun π : Equiv.Perm (Fin n) ↦ Equiv.swap a b (π j)) =
            (fun π : Equiv.Perm (Fin n) ↦ π j) ∘ (Equiv.mulLeft (Equiv.swap a b)) := by
          funext π
          rfl
        rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv (Equiv.mulLeft (Equiv.swap a b))]
      have hcomp2 : (fun π : Equiv.Perm (Fin n) ↦ Equiv.swap a b (π j)) =
          (Equiv.swap a b) ∘ (fun π : Equiv.Perm (Fin n) ↦ π j) := rfl
      rw [hcomp2, ← PMF.map_comp] at hswap
      have happ := congrArg (fun p : PMF (Fin n) ↦ p b) hswap
      rw [PMF.map_apply, tsum_eq_single a] at happ
      · simpa using happ
      · intro c hc
        have hne : b ≠ Equiv.swap a b c := by
          intro heq
          apply hc
          have := congrArg (Equiv.swap a b) heq
          simpa using this.symm
        simp [hne]
    have hsum :
        ∑ a : Fin n, ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) a = 1 := by
      have hts := PMF.tsum_coe ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j))
      rwa [tsum_fintype] at hts
    have hmul :
        (n : ENNReal) * ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) i = 1 := by
      calc (n : ENNReal) * ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) i
          = ∑ _a : Fin n, ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) i := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a : Fin n, ((uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ π j)) a :=
            Finset.sum_congr rfl fun a _ ↦ hconst i a
        _ = 1 := hsum
    have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hntop : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [uniformOfFintype_apply, Fintype.card_fin]
    have := congrArg ((n : ENNReal)⁻¹ * ·) hmul
    simpa [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop] using this
  refine ⟨hunif, ?_⟩
  rw [hunif]
  simp [Fintype.card_fin]

end Papers.arxiv_2511_15272
