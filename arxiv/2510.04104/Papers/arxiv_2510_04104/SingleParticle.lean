module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Emilio N. M. Cirillo,
   Matteo Colangeli, Lamberto Rondoni, "Dynamics of the Kac Ring Model with switching
   scatterers", arXiv:2510.04104 (v1), https://arxiv.org/abs/2510.04104v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04104.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Particle Dynamics of the Generalized Kac Ring Model

Formalization of the single-particle regime (`N = 1`, `S = L`) of the Generalized Kac Ring (GKR)
cellular automaton under standard Lean axioms, covering the macroscopic scatterer count relations,
the reductions of homogeneous-scatterer initial conditions to the canonical initial configuration,
and the exact analytical trajectories and attractors for ring lengths `L = 1` and `L = 2` for
arbitrary rigidity `r ≥ 1`.

## Main declarations

* `Papers.arxiv_2510_04104.homogSingleParticleConfig`: single-particle configuration at site `0`
  with uniform scatterer state `s₀` and zero counters.
* `Papers.arxiv_2510_04104.singleParticleInit`: canonical non-trivial single-particle initial
  configuration (`o_0 = 1`, `o_i = 0` for `i ≠ 0`, `s_i = -1`, `c_i = 0`).
* `Papers.arxiv_2510_04104.activeCount_eq_of_scattererCount_eq` and
  `Papers.arxiv_2510_04104.passiveCount_eq_of_scattererCount_eq`: identities
  `S_a = (1 - Φ) L / 2` and `S_p = (1 + Φ) L / 2` when `S = L`.
* `Papers.arxiv_2510_04104.homog_negOne_posOne_frozen`,
  `Papers.arxiv_2510_04104.homog_negOne_negOne_step`, and
  `Papers.arxiv_2510_04104.homog_posOne_posOne_sweeps`: reductions of the three remaining
  homogeneous-scatterer single-particle initial states.
* `Papers.arxiv_2510_04104.singleParticle_len1_frozen`: exact trajectory for `L = 1`, reaching
  the invariant frozen state `(o_0, s_0, c_0) = (-1, 1, 0)` at time `2r - 1`.
* `Papers.arxiv_2510_04104.swapSites` and
  `Papers.arxiv_2510_04104.singleParticle_len2_oscillating`: site-exchange symmetry and exact
  oscillating periodic attractor of period `8r - 2` reached at time `2(r - 1)` for `L = 2`.

## Source correspondence

* Section 3 (`\label{s:one}`, `arXiv:2510.04104v1`, lines 318–529): single-particle setup,
  identities `S_a(t) = (1 - Φ(t)) L / 2` and `S_p(t) = (1 + Φ(t)) L / 2`, homogeneous-scatterer
  bullet reductions (lines 334–340), and Lemma 3.1 (`\label{t:one}`, items `\label{t:one-01}`
  and `\label{t:one-02}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_04104

/-! ### Single-particle initial configurations and local transition rules -/

/-- Single-particle configuration with occupation `o₀` at site `0`, empty sites elsewhere,
homogeneous scatterer state `s₀` on every site, and all counters initialized to `0`. -/
def homogSingleParticleConfig (L r : ℕ) [NeZero r]
    (o₀ s₀ : SignOrZero) : Config L r := fun i ↦
  { occ := if i = 0 then o₀ else SignOrZero.zero
    scat := s₀
    cnt := ⟨0, NeZero.pos r⟩ }

theorem homogSingleParticleConfig_def (L r : ℕ) [NeZero r] (o₀ s₀ : SignOrZero) :
    homogSingleParticleConfig L r o₀ s₀ = fun i ↦
      { occ := if i = 0 then o₀ else SignOrZero.zero
        scat := s₀
        cnt := ⟨0, NeZero.pos r⟩ } := by rfl

@[simp]
theorem homogSingleParticleConfig_apply (L r : ℕ) [NeZero r]
    (o₀ s₀ : SignOrZero) (i : ZMod L) :
    homogSingleParticleConfig L r o₀ s₀ i =
      { occ := if i = 0 then o₀ else SignOrZero.zero
        scat := s₀
        cnt := ⟨0, NeZero.pos r⟩ } := by rfl

theorem hasZeroCounters_homogSingleParticleConfig (L r : ℕ) [NeZero r]
    (o₀ s₀ : SignOrZero) :
    HasZeroCounters (homogSingleParticleConfig L r o₀ s₀) := by
  intro _
  rfl

/-- Canonical single-particle initial configuration on `Λ_L` with a black particle at site `0`,
empty sites for `i ≠ 0`, active scatterers (`s_i = -1`) everywhere, and zero counters. -/
def singleParticleInit (L r : ℕ) [NeZero r] : Config L r :=
  homogSingleParticleConfig L r SignOrZero.posOne SignOrZero.negOne

theorem singleParticleInit_def (L r : ℕ) [NeZero r] :
    singleParticleInit L r =
      homogSingleParticleConfig L r SignOrZero.posOne SignOrZero.negOne := by rfl

@[simp]
theorem singleParticleInit_apply (L r : ℕ) [NeZero r] (i : ZMod L) :
    singleParticleInit L r i =
      { occ := if i = 0 then SignOrZero.posOne else SignOrZero.zero
        scat := SignOrZero.negOne
        cnt := ⟨0, NeZero.pos r⟩ } := by rfl

theorem hasZeroCounters_singleParticleInit (L r : ℕ) [NeZero r] :
    HasZeroCounters (singleParticleInit L r) := by
  intro _
  rfl

/-- Local one-step site update given current site state `q` and incoming occupation `o_in`. -/
private def localStep {r : ℕ} [NeZero r] (q : SiteState r) (o_in : SignOrZero) : SiteState r :=
  let c_next := nextCounter q.scat o_in q.cnt
  { occ := nextOcc q.scat o_in
    scat := nextScatterer q.scat o_in c_next
    cnt := c_next }

private theorem step_eq_localStep {L r : ℕ} [NeZero r] (x : Config L r) (i : ZMod L) :
    step x i = localStep (x i) (x (i - 1)).occ := rfl

private theorem signOrZero_posOne_ne_zero : SignOrZero.posOne ≠ SignOrZero.zero := by
  intro h; have hv := congrArg SignOrZero.val h; norm_num at hv

private theorem signOrZero_negOne_ne_zero : SignOrZero.negOne ≠ SignOrZero.zero := by
  intro h; have hv := congrArg SignOrZero.val h; norm_num at hv

private theorem signOrZero_negOne_ne_posOne : SignOrZero.negOne ≠ SignOrZero.posOne := by
  intro h; have hv := congrArg SignOrZero.val h; norm_num at hv

private theorem localStep_zero_in {r : ℕ} [NeZero r] {o s : SignOrZero}
    (hs : s ≠ SignOrZero.zero) (c : Fin r) :
    localStep ⟨o, s, c⟩ SignOrZero.zero = ⟨SignOrZero.zero, s, c⟩ := by
  have h01 : SignOrZero.zero ≠ SignOrZero.posOne := signOrZero_posOne_ne_zero.symm
  have habs : |s.val|.toNat = 1 := by
    induction s using SignOrZero.casesOnThree
    · rfl
    · exact absurd rfl hs
    · rfl
  ext
  · simp [localStep]
  · simp [localStep, SignOrZero.kronecker_of_ne h01]
  · simp [localStep, h01, habs, Nat.mod_eq_of_lt c.isLt]

private theorem localStep_posOne_scat_negOne_in {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) :
    localStep ⟨o, SignOrZero.posOne, c⟩ SignOrZero.negOne =
      ⟨SignOrZero.negOne, SignOrZero.posOne, c⟩ := by
  have hne : SignOrZero.negOne ≠ SignOrZero.posOne := signOrZero_negOne_ne_posOne
  ext
  · simp [localStep]
  · simp [localStep, SignOrZero.kronecker_of_ne hne]
  · simp [localStep, hne, Nat.mod_eq_of_lt c.isLt]

private theorem localStep_negOne_scat_negOne_in {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) :
    localStep ⟨o, SignOrZero.negOne, c⟩ SignOrZero.negOne =
      ⟨SignOrZero.posOne, SignOrZero.negOne, c⟩ := by
  have hne : SignOrZero.negOne ≠ SignOrZero.posOne := signOrZero_negOne_ne_posOne
  ext
  · simp [localStep]
  · simp [localStep, SignOrZero.kronecker_of_ne hne]
  · simp [localStep, hne, Nat.mod_eq_of_lt c.isLt]

private theorem localStep_posOne_scat_posOne_in_lt {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) (hc : c.val + 1 < r) :
    localStep ⟨o, SignOrZero.posOne, c⟩ SignOrZero.posOne =
      ⟨SignOrZero.posOne, SignOrZero.posOne, ⟨c.val + 1, hc⟩⟩ := by
  have hmod : (c.val + 1) % r = c.val + 1 := Nat.mod_eq_of_lt hc
  have hnz : (c.val + 1) % r ≠ 0 := by omega
  ext
  · simp [localStep]
  · simp [localStep, hnz]
  · simp [localStep, hmod]

private theorem localStep_negOne_scat_posOne_in_lt {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) (hc : c.val + 1 < r) :
    localStep ⟨o, SignOrZero.negOne, c⟩ SignOrZero.posOne =
      ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨c.val + 1, hc⟩⟩ := by
  have hmod : (c.val + 1) % r = c.val + 1 := Nat.mod_eq_of_lt hc
  have hnz : (c.val + 1) % r ≠ 0 := by omega
  ext
  · simp [localStep]
  · simp [localStep, hnz]
  · simp [localStep, hmod]

private theorem localStep_posOne_scat_posOne_in_wrap {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) (hc : c.val + 1 = r) :
    localStep ⟨o, SignOrZero.posOne, c⟩ SignOrZero.posOne =
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩ := by
  have hmod : (c.val + 1) % r = 0 := by rw [hc, Nat.mod_self]
  ext
  · simp [localStep]
  · simp [localStep, hmod]
  · simp [localStep, hmod]

private theorem localStep_negOne_scat_posOne_in_wrap {r : ℕ} [NeZero r]
    (o : SignOrZero) (c : Fin r) (hc : c.val + 1 = r) :
    localStep ⟨o, SignOrZero.negOne, c⟩ SignOrZero.posOne =
      ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨0, NeZero.pos r⟩⟩ := by
  have hmod : (c.val + 1) % r = 0 := by rw [hc, Nat.mod_self]
  ext
  · simp [localStep]
  · simp [localStep, hmod]
  · simp [localStep, hmod]

/-! ### Conservation helpers and scatterer count relations -/

private theorem abs_val_eq_one_of_ne_zero {u : SignOrZero} (hu : u ≠ SignOrZero.zero) :
    |u.val| = 1 := by
  induction u using SignOrZero.casesOnThree
  · norm_num
  · exact absurd rfl hu
  · norm_num

private theorem abs_val_eq_kronecker_sum (u : SignOrZero) :
    |u.val| = SignOrZero.kronecker SignOrZero.negOne u +
      SignOrZero.kronecker SignOrZero.posOne u := by
  induction u using SignOrZero.casesOnThree
  · simp [SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne.symm]
  · simp [SignOrZero.kronecker_of_ne signOrZero_negOne_ne_zero,
      SignOrZero.kronecker_of_ne signOrZero_posOne_ne_zero]
  · simp [SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne]

private theorem abs_nextOcc_val (s o_in : SignOrZero) :
    |(nextOcc s o_in).val| = |o_in.val| := by
  induction s using SignOrZero.casesOnThree <;>
    induction o_in using SignOrZero.casesOnThree <;> simp

private theorem abs_nextScatterer_val {r : ℕ} (s o_in : SignOrZero) (c : Fin r) :
    |(nextScatterer s o_in c).val| = |s.val| := by
  induction s using SignOrZero.casesOnThree <;>
    by_cases ho : o_in = SignOrZero.posOne <;>
    by_cases hc : c.val = 0 <;> simp [ho, hc]

private theorem particleCount_step_iterate {L r : ℕ} [NeZero L] [NeZero r]
    (x : Config L r) (t : ℕ) :
    particleCount (step^[t] x) = particleCount x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    change ∑ i : ZMod L, |(nextOcc (step^[t] x i).scat (step^[t] x (i - 1)).occ).val| =
      ∑ i : ZMod L, |(step^[t] x i).occ.val|
    simp_rw [abs_nextOcc_val]
    exact Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) (fun j ↦ |(step^[t] x j).occ.val|)

private theorem scattererCount_step_iterate {L r : ℕ} [NeZero L] [NeZero r]
    (x : Config L r) (t : ℕ) :
    scattererCount (step^[t] x) = scattererCount x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    change ∑ i : ZMod L,
        |(nextScatterer (step^[t] x i).scat (step^[t] x (i - 1)).occ
          (nextCounter (step^[t] x i).scat (step^[t] x (i - 1)).occ (step^[t] x i).cnt)).val| =
      ∑ i : ZMod L, |(step^[t] x i).scat.val|
    simp_rw [abs_nextScatterer_val]

private theorem scattererCount_eq_active_add_passive {L r : ℕ} [NeZero L] (x : Config L r) :
    scattererCount x = activeCount x + passiveCount x := by
  change ∑ i : ZMod L, |(x i).scat.val| =
    (∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).scat) +
      ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).scat
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ abs_val_eq_kronecker_sum (x i).scat)

/-- Any homogeneous single-particle configuration with a particle at site `0` has `N = 1`. -/
theorem particleCount_homogSingleParticleConfig {L r : ℕ} [NeZero L] [NeZero r]
    {o₀ : SignOrZero} (ho : o₀ ≠ SignOrZero.zero) (s₀ : SignOrZero) :
    particleCount (homogSingleParticleConfig L r o₀ s₀) = 1 := by
  change ∑ i : ZMod L, |(homogSingleParticleConfig L r o₀ s₀ i).occ.val| = 1
  have hterm : ∀ i : ZMod L,
      |(homogSingleParticleConfig L r o₀ s₀ i).occ.val| = if i = 0 then 1 else 0 := by
    intro i
    by_cases hi : i = 0 <;> simp [hi, abs_val_eq_one_of_ne_zero ho]
  simp_rw [hterm]
  simp

/-- Any homogeneous single-particle configuration with `s₀ ≠ 0` has scatterer count `S = L`. -/
theorem scattererCount_homogSingleParticleConfig {L r : ℕ} [NeZero L] [NeZero r]
    (o₀ : SignOrZero) {s₀ : SignOrZero} (hs : s₀ ≠ SignOrZero.zero) :
    scattererCount (homogSingleParticleConfig L r o₀ s₀) = L := by
  change ∑ i : ZMod L, |(homogSingleParticleConfig L r o₀ s₀ i).scat.val| = L
  simp [abs_val_eq_one_of_ne_zero hs, ZMod.card]

/-- The canonical single-particle initial state has total particle count `N = 1`. -/
@[simp]
theorem particleCount_singleParticleInit (L r : ℕ) [NeZero L] [NeZero r] :
    particleCount (singleParticleInit L r) = 1 :=
  particleCount_homogSingleParticleConfig signOrZero_posOne_ne_zero SignOrZero.negOne

/-- The canonical single-particle initial state has total scatterer count `S = L`. -/
@[simp]
theorem scattererCount_singleParticleInit (L r : ℕ) [NeZero L] [NeZero r] :
    scattererCount (singleParticleInit L r) = L :=
  scattererCount_homogSingleParticleConfig SignOrZero.posOne signOrZero_negOne_ne_zero

/-- When every site carries a scatterer (`S = L`), the active scatterer count satisfies
`S_a = (1 - Φ) L / 2`. -/
theorem activeCount_eq_of_scattererCount_eq {L r : ℕ} [NeZero L]
    {x : Config L r} (hS : scattererCount x = L) :
    (activeCount x : ℝ) = ((1 - orderPhi x) * (L : ℝ)) / 2 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsum_int : activeCount x + passiveCount x = (L : ℤ) := by
    rw [← scattererCount_eq_active_add_passive, hS]
  have hsum : (activeCount x : ℝ) + (passiveCount x : ℝ) = (L : ℝ) := by exact_mod_cast hsum_int
  rw [orderPhi_def, hS]
  push_cast
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hLne]
  linarith

/-- When every site carries a scatterer (`S = L`), the passive scatterer count satisfies
`S_p = (1 + Φ) L / 2`. -/
theorem passiveCount_eq_of_scattererCount_eq {L r : ℕ} [NeZero L]
    {x : Config L r} (hS : scattererCount x = L) :
    (passiveCount x : ℝ) = ((1 + orderPhi x) * (L : ℝ)) / 2 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsum_int : activeCount x + passiveCount x = (L : ℤ) := by
    rw [← scattererCount_eq_active_add_passive, hS]
  have hsum : (activeCount x : ℝ) + (passiveCount x : ℝ) = (L : ℝ) := by exact_mod_cast hsum_int
  rw [orderPhi_def, hS]
  push_cast
  rw [add_mul, one_mul, div_mul_cancel₀ _ hLne]
  linarith

private theorem scattererCount_eq_len_of_forall_ne_zero {L r : ℕ} [NeZero L]
    {x : Config L r} (hs : ∀ i : ZMod L, (x i).scat ≠ SignOrZero.zero) :
    scattererCount x = L := by
  change ∑ i : ZMod L, |(x i).scat.val| = L
  have h1 : ∀ i : ZMod L, |(x i).scat.val| = 1 := fun i ↦ abs_val_eq_one_of_ne_zero (hs i)
  simp [h1, ZMod.card]

/-- Along any trajectory whose initial configuration has a scatterer at every site (`s_i(0) ≠ 0`),
the active scatterer count at time `t` satisfies `S_a(t) = (1 - Φ(t)) L / 2`. -/
theorem activeCount_step_iterate_of_forall_scat_ne_zero {L r : ℕ} [NeZero L] [NeZero r]
    {x : Config L r} (hs : ∀ i : ZMod L, (x i).scat ≠ SignOrZero.zero) (t : ℕ) :
    (activeCount (step^[t] x) : ℝ) = ((1 - orderPhi (step^[t] x)) * (L : ℝ)) / 2 := by
  apply activeCount_eq_of_scattererCount_eq
  rw [scattererCount_step_iterate]
  exact scattererCount_eq_len_of_forall_ne_zero hs

/-- Along any trajectory whose initial configuration has a scatterer at every site (`s_i(0) ≠ 0`),
the passive scatterer count at time `t` satisfies `S_p(t) = (1 + Φ(t)) L / 2`. -/
theorem passiveCount_step_iterate_of_forall_scat_ne_zero {L r : ℕ} [NeZero L] [NeZero r]
    {x : Config L r} (hs : ∀ i : ZMod L, (x i).scat ≠ SignOrZero.zero) (t : ℕ) :
    (passiveCount (step^[t] x) : ℝ) = ((1 + orderPhi (step^[t] x)) * (L : ℝ)) / 2 := by
  apply passiveCount_eq_of_scattererCount_eq
  rw [scattererCount_step_iterate]
  exact scattererCount_eq_len_of_forall_ne_zero hs

/-! ### Reductions of homogeneous-scatterer single-particle initial states -/

private theorem step_shift {L r : ℕ} [NeZero r] (d : ZMod L) (x : Config L r) :
    step (fun i ↦ x (i - d)) = fun i ↦ step x (i - d) := by
  funext i
  have hidx : i - 1 - d = i - d - 1 := by ring
  simp only [step_apply, hidx]

private theorem step_iterate_shift {L r : ℕ} [NeZero r] (d : ZMod L) (t : ℕ) (x : Config L r) :
    step^[t] (fun i ↦ x (i - d)) = fun i ↦ step^[t] x (i - d) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, step_shift, Function.iterate_succ_apply']

private theorem periodAverage_eq_of_const {L r : ℕ} [NeZero L] [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) (t₀ : ℕ) {c : ℝ}
    (hc : ∀ t : ℕ, t₀ ≤ t → O (step^[t] x) = c) :
    periodAverage O x t₀ 1 = c := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [periodAverage_def]
  have hsum : ∑ t ∈ Finset.Icc (t₀ + 1) (t₀ + 1 * L), O (step^[t] x) =
      ∑ _t ∈ Finset.Icc (t₀ + 1) (t₀ + 1 * L), c := by
    apply Finset.sum_congr rfl
    intro t ht
    exact hc t (by have := (Finset.mem_Icc.mp ht).1; omega)
  rw [hsum, Finset.sum_const, Nat.card_Icc]
  have hcard : t₀ + 1 * L + 1 - (t₀ + 1) = L := by omega
  rw [hcard, nsmul_eq_mul, one_mul, one_div, inv_mul_cancel_left₀ hLne]

/-- Exact free-streaming evolution for `o_0(0) = -1` and `s_i(0) = +1`: the single white particle
translates clockwise around the ring while all scatterers stay passive and counters stay `0`. -/
theorem homog_negOne_posOne_step_iterate (L r : ℕ) [NeZero r] (t : ℕ) :
    step^[t] (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne) =
      fun i ↦
        homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne (i - (t : ZMod L)) := by
  set x₀ := homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne
  have h1 : step x₀ = fun i ↦ x₀ (i - 1) := by
    funext i
    rw [step_eq_localStep]
    by_cases hi : i - 1 = 0
    · simp [x₀, hi, localStep_posOne_scat_negOne_in]
    · simp [x₀, hi, localStep_zero_in signOrZero_posOne_ne_zero]
  induction t with
  | zero =>
    funext i
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, step_shift, h1]
    funext i
    dsimp only
    have hidx : i - (t : ZMod L) - 1 = i - ((t + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [hidx]

/-- If `o_0(0) = -1` and `s_i(0) = +1` for all `i`, the initial state is already periodic of
period `L` (one sweep). -/
theorem homog_negOne_posOne_periodic (L r : ℕ) [NeZero r] :
    Function.IsPeriodicPt step L
      (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne) := by
  change step^[L] (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne) =
    homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne
  rw [homog_negOne_posOne_step_iterate]
  funext i
  simp

/-- For `L = 1`, the configuration with `o_0(0) = -1` and `s_0(0) = +1` satisfies the full-ring
`IsFrozenConfig` predicate at `t = 0`. -/
theorem homog_negOne_posOne_frozenConfig_len1 (r : ℕ) [NeZero r] :
    IsFrozenConfig (homogSingleParticleConfig 1 r SignOrZero.negOne SignOrZero.posOne) := by
  intro i
  rw [Subsingleton.elim i 0]
  simp

/-- First homogeneous-scatterer reduction: if `o_0(0) = -1` and `s_i(0) = +1` for all `i ∈ Λ_L`,
the system is in a frozen periodic orbit from `t₀ = 0` (`(χ̄, Φ̄, Σ̄) = (-1, 1, 0)`). -/
theorem homog_negOne_posOne_frozen (L r : ℕ) [NeZero L] [NeZero r] :
    IsFrozenOrbit (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne) := by
  set x₀ := homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.posOne
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hchi : ∀ t : ℕ, orderChi (step^[t] x₀) = -1 := by
    intro t
    rw [orderChi_def, particleCount_step_iterate,
      particleCount_homogSingleParticleConfig signOrZero_negOne_ne_zero,
      homog_negOne_posOne_step_iterate]
    have hb : blackCount (fun i ↦ x₀ (i - (t : ZMod L))) = 0 := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x₀ (i - (t : ZMod L))).occ = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i - (t : ZMod L) = 0
      · simp [x₀, hi, SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne.symm]
      · simp [x₀, hi, SignOrZero.kronecker_of_ne signOrZero_posOne_ne_zero]
    have hw : whiteCount (fun i ↦ x₀ (i - (t : ZMod L))) = 1 := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x₀ (i - (t : ZMod L))).occ = 1
      have hterm : ∀ i : ZMod L,
          SignOrZero.kronecker SignOrZero.negOne (x₀ (i - (t : ZMod L))).occ =
            if i = (t : ZMod L) then 1 else 0 := by
        intro i
        by_cases hi : i = (t : ZMod L)
        · subst hi; simp [x₀]
        · simp [x₀, hi, sub_ne_zero.mpr hi, SignOrZero.kronecker_of_ne signOrZero_negOne_ne_zero]
      simp_rw [hterm]
      simp
    rw [hb, hw]
    norm_num
  have hphi : ∀ t : ℕ, orderPhi (step^[t] x₀) = 1 := by
    intro t
    rw [orderPhi_def, scattererCount_step_iterate,
      scattererCount_homogSingleParticleConfig _ signOrZero_posOne_ne_zero,
      homog_negOne_posOne_step_iterate]
    have hp : passiveCount (fun i ↦ x₀ (i - (t : ZMod L))) = L := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x₀ (i - (t : ZMod L))).scat = L
      simp [x₀, ZMod.card]
    have ha : activeCount (fun i ↦ x₀ (i - (t : ZMod L))) = 0 := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x₀ (i - (t : ZMod L))).scat = 0
      simp [x₀, SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne]
    rw [hp, ha]
    push_cast
    rw [sub_zero, div_self hLne]
  have hsig : ∀ t : ℕ, orderSigma (step^[t] x₀) = 0 := by
    intro t
    rw [orderSigma_def, homog_negOne_posOne_step_iterate]
    have hrev : ∑ i : ZMod L, reversalIndicator (x₀ (i - (t : ZMod L))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change (if |(x₀ (i - (t : ZMod L))).occ.val| = 1 ∧
          (x₀ (i - (t : ZMod L))).scat = SignOrZero.negOne then (1 : ℤ) else 0) = 0
      simp [x₀, signOrZero_negOne_ne_posOne.symm]
    rw [hrev]
    simp
  refine ⟨0, 1, Nat.one_pos, ?_,
    periodAverage_eq_of_const _ _ _ (fun t _ ↦ hchi t),
    periodAverage_eq_of_const _ _ _ (fun t _ ↦ hphi t),
    periodAverage_eq_of_const _ _ _ (fun t _ ↦ hsig t)⟩
  simpa using homog_negOne_posOne_periodic L r

/-- Second homogeneous-scatterer reduction: if `o_0(0) = -1` and `s_i(0) = -1` for all `i ∈ Λ_L`,
then after one step a black particle appears at site `1`, all scatterers remain active (`-1`), and
all counters remain `0`, coinciding with `singleParticleInit L r` shifted by `1`. -/
theorem homog_negOne_negOne_step (L r : ℕ) [NeZero r] :
    step (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.negOne) =
      fun i ↦ singleParticleInit L r (i - 1) := by
  funext i
  rw [step_eq_localStep]
  by_cases hi : i - 1 = 0
  · simp [hi, localStep_negOne_scat_negOne_in]
  · simp [hi, localStep_zero_in signOrZero_negOne_ne_zero]

/-- Trajectory equivalence for the second reduction: for all `t ≥ 0`, step `t + 1` from
`o_0(0) = -1, s_i(0) = -1` is the unit spatial shift of step `t` from `singleParticleInit L r`. -/
theorem homog_negOne_negOne_step_succ (L r : ℕ) [NeZero r] (t : ℕ) :
    step^[t + 1] (homogSingleParticleConfig L r SignOrZero.negOne SignOrZero.negOne) =
      fun i ↦ step^[t] (singleParticleInit L r) (i - 1) := by
  rw [Function.iterate_succ_apply, homog_negOne_negOne_step, step_iterate_shift]

/-- Time within a single sweep `{1, ..., L}` at which a clockwise particle starting from site `0`
arrives at site `i ∈ Λ_L`. -/
private def sweepArrivalTime {L : ℕ} (i : ZMod L) : ℕ :=
  if i = 0 then L else i.val

private theorem sweepArrivalTime_pos {L : ℕ} [NeZero L] (i : ZMod L) :
    1 ≤ sweepArrivalTime i := by
  unfold sweepArrivalTime
  split_ifs with hi
  · exact NeZero.pos L
  · have hne : i.val ≠ 0 := fun hv ↦ hi ((ZMod.val_eq_zero i).mp hv)
    omega

private theorem sweepArrivalTime_le {L : ℕ} [NeZero L] (i : ZMod L) :
    sweepArrivalTime i ≤ L := by
  unfold sweepArrivalTime
  split_ifs
  · exact le_rfl
  · exact le_of_lt (ZMod.val_lt i)

private theorem sub_one_eq_natCast_iff_sweepArrivalTime {L : ℕ} [NeZero L]
    (i : ZMod L) {m : ℕ} (hm : m < L) :
    i - 1 = (m : ZMod L) ↔ sweepArrivalTime i = m + 1 := by
  have heq : i - 1 = (m : ZMod L) ↔ i = ((m + 1 : ℕ) : ZMod L) := by
    constructor
    · intro h
      rw [eq_add_of_sub_eq h, Nat.cast_add, Nat.cast_one]
    · intro h
      rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [heq]
  by_cases hm1 : m + 1 = L
  · rw [hm1, ZMod.natCast_self]
    unfold sweepArrivalTime
    by_cases hi : i = 0
    · simp [hi]
    · have hlt : i.val < L := ZMod.val_lt i
      simp only [hi, ite_false]
      exact ⟨False.elim, fun _ ↦ by omega⟩
  · have hlt : m + 1 < L := by omega
    have hval : (((m + 1 : ℕ) : ZMod L)).val = m + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcast_ne : ((m + 1 : ℕ) : ZMod L) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hval
      omega
    unfold sweepArrivalTime
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true]
      exact ⟨fun h ↦ absurd h.symm hcast_ne, fun h ↦ absurd h.symm hm1⟩
    · simp only [hi, ite_false]
      constructor
      · intro h
        rw [h, hval]
      · intro h
        apply ZMod.val_injective
        rw [h, hval]

/-- Configuration at the beginning of sweep `k < r` starting from `o_0(0) = 1, s_i(0) = 1`:
black particle at site `0`, all scatterers passive (`+1`), and all counters equal to `k`. -/
private def passiveSweepConfig (L r : ℕ) {k : ℕ} (hk : k < r) : Config L r := fun i ↦
  { occ := if i = 0 then SignOrZero.posOne else SignOrZero.zero
    scat := SignOrZero.posOne
    cnt := ⟨k, hk⟩ }

private theorem step_iterate_passiveSweep (L r : ℕ) [NeZero L] [NeZero r]
    {k : ℕ} (hk : k < r) {m : ℕ} (hm : m ≤ L) :
    step^[m] (passiveSweepConfig L r hk) = fun i ↦
      { occ := if i = (m : ZMod L) then SignOrZero.posOne else SignOrZero.zero
        scat := if sweepArrivalTime i ≤ m then
                  (if k + 1 < r then SignOrZero.posOne else SignOrZero.negOne)
                else SignOrZero.posOne
        cnt := if sweepArrivalTime i ≤ m then ⟨(k + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩
               else ⟨k, hk⟩ } := by
  induction m with
  | zero =>
    funext i
    have hpos : ¬ sweepArrivalTime i ≤ 0 := by have := sweepArrivalTime_pos i; omega
    simp [passiveSweepConfig, hpos]
  | succ m ih =>
    have hm_lt : m < L := Nat.lt_of_succ_le hm
    set prev : Config L r := fun i ↦
      { occ := if i = (m : ZMod L) then SignOrZero.posOne else SignOrZero.zero
        scat := if sweepArrivalTime i ≤ m then
                  (if k + 1 < r then SignOrZero.posOne else SignOrZero.negOne)
                else SignOrZero.posOne
        cnt := if sweepArrivalTime i ≤ m then ⟨(k + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩
               else ⟨k, hk⟩ }
    rw [Function.iterate_succ_apply', ih (le_of_lt hm_lt)]
    change step prev = _
    funext i
    rw [step_eq_localStep]
    by_cases hhit : i - 1 = (m : ZMod L)
    · have harr : sweepArrivalTime i = m + 1 :=
        (sub_one_eq_natCast_iff_sweepArrivalTime i hm_lt).mp hhit
      have hnotle : ¬ sweepArrivalTime i ≤ m := by omega
      have hle' : sweepArrivalTime i ≤ m + 1 := by omega
      have hi_eq : i = (m : ZMod L) + 1 := eq_add_of_sub_eq hhit
      have hprev_i : prev i = ⟨(prev i).occ, SignOrZero.posOne, ⟨k, hk⟩⟩ := by
        ext <;> simp [prev, hnotle]
      have hprev_in : (prev (i - 1)).occ = SignOrZero.posOne := by simp [prev, hhit]
      rw [hprev_i, hprev_in]
      by_cases hk1 : k + 1 < r
      · have hmod : (k + 1) % r = k + 1 := Nat.mod_eq_of_lt hk1
        rw [localStep_posOne_scat_posOne_in_lt _ ⟨k, hk⟩ hk1]
        ext
        · simp [hi_eq]
        · simp [hle', hk1]
        · simp [hle', hmod]
      · have hk_eq : k + 1 = r := by omega
        have hwrap : (⟨k, hk⟩ : Fin r).val + 1 = r := hk_eq
        have hmod : (k + 1) % r = 0 := by rw [hk_eq, Nat.mod_self]
        rw [localStep_posOne_scat_posOne_in_wrap _ ⟨k, hk⟩ hwrap]
        ext
        · simp [hi_eq]
        · simp [hle', hk1]
        · simp [hle', hmod]
    · have harr_ne : sweepArrivalTime i ≠ m + 1 :=
        mt (sub_one_eq_natCast_iff_sweepArrivalTime i hm_lt).mpr hhit
      have hle_iff : sweepArrivalTime i ≤ m + 1 ↔ sweepArrivalTime i ≤ m := by omega
      have hi_ne : i ≠ (m : ZMod L) + 1 := by
        intro hi_eq
        exact hhit (by rw [hi_eq, add_sub_cancel_right])
      have hprev_in : (prev (i - 1)).occ = SignOrZero.zero := by simp [prev, hhit]
      have hs_ne : (prev i).scat ≠ SignOrZero.zero := by
        dsimp only [prev]
        split_ifs
        · exact signOrZero_posOne_ne_zero
        · exact signOrZero_negOne_ne_zero
        · exact signOrZero_posOne_ne_zero
      have hprev_i : prev i = ⟨(prev i).occ, (prev i).scat, (prev i).cnt⟩ := rfl
      rw [hprev_in, hprev_i, localStep_zero_in hs_ne]
      ext
      · simp [hi_ne]
      · simp [prev, hle_iff]
      · simp [prev, hle_iff]

/-- State after `k < r` full sweeps from `o_0(0) = 1` and `s_i(0) = 1`: the black particle is at
site `0`, every scatterer is still passive (`+1`), and every counter equals `k`. -/
theorem homog_posOne_posOne_sweep_lt (L r : ℕ) [NeZero L] [NeZero r]
    {k : ℕ} (hk : k < r) :
    step^[k * L] (homogSingleParticleConfig L r SignOrZero.posOne SignOrZero.posOne) =
      fun i ↦
        { occ := if i = 0 then SignOrZero.posOne else SignOrZero.zero
          scat := SignOrZero.posOne
          cnt := ⟨k, hk⟩ } := by
  induction k with
  | zero =>
    simp [homogSingleParticleConfig_def]
  | succ k ih =>
    have hk0 : k < r := Nat.lt_of_succ_lt hk
    have hmul : (k + 1) * L = L + k * L := by ring
    rw [hmul, Function.iterate_add_apply, ih hk0]
    change step^[L] (passiveSweepConfig L r hk0) = _
    rw [step_iterate_passiveSweep L r hk0 le_rfl]
    funext i
    have hmod : (k + 1) % r = k + 1 := Nat.mod_eq_of_lt hk
    ext <;> simp [sweepArrivalTime_le i, hk, hmod]

/-- Third homogeneous-scatterer reduction: if `o_0(0) = 1` and `s_i(0) = 1` for all `i ∈ Λ_L`,
then after `r` full sweeps (`r * L` time steps) the system reaches `singleParticleInit L r`
(`o_0 = 1`, `o_i = 0` for `i ≠ 0`, `s_i = -1` for all `i`, and all counters `0`). -/
theorem homog_posOne_posOne_sweeps (L r : ℕ) [NeZero L] [NeZero r] :
    step^[r * L] (homogSingleParticleConfig L r SignOrZero.posOne SignOrZero.posOne) =
      singleParticleInit L r := by
  have hr_pos : 0 < r := NeZero.pos r
  have hr1 : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
  have hmul : r * L = L + (r - 1) * L := by
    have hr_eq : r = 1 + (r - 1) := (Nat.add_sub_of_le hr_pos).symm
    calc r * L = (1 + (r - 1)) * L := by rw [← hr_eq]
      _ = L + (r - 1) * L := by ring
  rw [hmul, Function.iterate_add_apply, homog_posOne_posOne_sweep_lt L r hr1]
  change step^[L] (passiveSweepConfig L r hr1) = singleParticleInit L r
  rw [step_iterate_passiveSweep L r hr1 le_rfl]
  have hnotlt : ¬ (r - 1 + 1 < r) := by omega
  have hmod : (r - 1 + 1) % r = 0 := by
    have hr_eq : r - 1 + 1 = r := by omega
    rw [hr_eq, Nat.mod_self]
  funext i
  ext <;> simp [sweepArrivalTime_le i, hnotlt, hmod]

/-! ### Exact trajectory and frozen attractor for `L = 1` -/

private theorem step_of_isFrozenConfig {L r : ℕ} [NeZero r] {z : Config L r}
    (hz : IsFrozenConfig z) : step z = z := by
  funext i
  rw [step_eq_localStep]
  have hq : z i = ⟨SignOrZero.negOne, SignOrZero.posOne, (z i).cnt⟩ := by
    ext <;> simp [(hz i).1, (hz i).2]
  rw [hq, (hz (i - 1)).1, localStep_posOne_scat_negOne_in]

private theorem observables_of_isFrozenConfig {L r : ℕ} [NeZero L] {z : Config L r}
    (hz : IsFrozenConfig z) :
    orderChi z = -1 ∧ orderPhi z = 1 ∧ orderSigma z = 0 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hocc : ∀ i : ZMod L, (z i).occ = SignOrZero.negOne := fun i ↦ (hz i).1
  have hscat : ∀ i : ZMod L, (z i).scat = SignOrZero.posOne := fun i ↦ (hz i).2
  have hN : particleCount z = L := by
    change ∑ i : ZMod L, |(z i).occ.val| = L
    simp [hocc, ZMod.card]
  have hS : scattererCount z = L := by
    change ∑ i : ZMod L, |(z i).scat.val| = L
    simp [hscat, ZMod.card]
  refine ⟨?_, ?_, ?_⟩
  · rw [orderChi_def, hN]
    have hb : blackCount z = 0 := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (z i).occ = 0
      simp [hocc, SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne.symm]
    have hw : whiteCount z = L := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (z i).occ = L
      simp [hocc, ZMod.card]
    rw [hb, hw]
    push_cast
    rw [zero_sub, neg_div, div_self hLne]
  · rw [orderPhi_def, hS]
    have hp : passiveCount z = L := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (z i).scat = L
      simp [hscat, ZMod.card]
    have ha : activeCount z = 0 := by
      change ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (z i).scat = 0
      simp [hscat, SignOrZero.kronecker_of_ne signOrZero_negOne_ne_posOne]
    rw [hp, ha]
    push_cast
    rw [sub_zero, div_self hLne]
  · rw [orderSigma_def]
    have hrev : ∑ i : ZMod L, reversalIndicator (z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change (if |(z i).occ.val| = 1 ∧ (z i).scat = SignOrZero.negOne then (1 : ℤ) else 0) = 0
      simp [hscat i, signOrZero_negOne_ne_posOne.symm]
    rw [hrev]
    simp

private theorem isFrozenOrbit_of_isFrozenConfig_step_iterate {L r : ℕ} [NeZero L] [NeZero r]
    {x : Config L r} {t₀ : ℕ} (hz : IsFrozenConfig (step^[t₀] x)) :
    IsFrozenOrbit x := by
  have hfix : ∀ n : ℕ, step^[n] (step^[t₀] x) = step^[t₀] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step_of_isFrozenConfig hz]
  have hstay : ∀ t : ℕ, t₀ ≤ t → step^[t] x = step^[t₀] x := by
    intro t ht
    rw [← Nat.sub_add_cancel ht, Function.iterate_add_apply]
    exact hfix (t - t₀)
  rcases observables_of_isFrozenConfig hz with ⟨hchi, hphi, hsig⟩
  refine ⟨t₀, 1, Nat.one_pos, hfix (1 * L),
    periodAverage_eq_of_const _ _ _ (fun t ht ↦ by rw [hstay t ht, hchi]),
    periodAverage_eq_of_const _ _ _ (fun t ht ↦ by rw [hstay t ht, hphi]),
    periodAverage_eq_of_const _ _ _ (fun t ht ↦ by rw [hstay t ht, hsig])⟩

private theorem step_len1_at_zero {r : ℕ} [NeZero r] (z : Config 1 r) :
    step z 0 = localStep (z 0) (z 0).occ := by
  rw [step_eq_localStep, Subsingleton.elim ((0 : ZMod 1) - 1) 0]

/-- Even-time states `t = 2k` (`k < r`) for `L = 1`: site `0` carries a black particle (`+1`),
an active scatterer (`-1`), and counter `k`. -/
theorem singleParticle_len1_even_step {r : ℕ} [NeZero r] {k : ℕ} (hk : k < r) :
    step^[2 * k] (singleParticleInit 1 r) 0 =
      { occ := SignOrZero.posOne, scat := SignOrZero.negOne, cnt := ⟨k, hk⟩ } := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : k < r := Nat.lt_of_succ_lt hk
    have hstep1 : step^[2 * k + 1] (singleParticleInit 1 r) 0 =
        { occ := SignOrZero.negOne, scat := SignOrZero.negOne, cnt := ⟨k + 1, hk⟩ } := by
      rw [Function.iterate_succ_apply', step_len1_at_zero, ih hk0]
      exact localStep_negOne_scat_posOne_in_lt _ ⟨k, hk0⟩ hk
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Function.iterate_succ_apply', step_len1_at_zero, hstep1]
    exact localStep_negOne_scat_negOne_in _ ⟨k + 1, hk⟩

/-- Odd-time transient states `t = 2k + 1` (`k + 1 < r`, hence `r ≥ 2`) for `L = 1`: site `0`
carries a white particle (`-1`), an active scatterer (`-1`), and counter `k + 1`. -/
theorem singleParticle_len1_odd_step {r : ℕ} [NeZero r] {k : ℕ} (hk : k + 1 < r) :
    step^[2 * k + 1] (singleParticleInit 1 r) 0 =
      { occ := SignOrZero.negOne, scat := SignOrZero.negOne, cnt := ⟨k + 1, hk⟩ } := by
  have hk0 : k < r := Nat.lt_of_succ_lt hk
  rw [Function.iterate_succ_apply', step_len1_at_zero, singleParticle_len1_even_step hk0]
  exact localStep_negOne_scat_posOne_in_lt _ ⟨k, hk0⟩ hk

/-- For `L = 1` and any rigidity `r ≥ 1`, the trajectory starting from `singleParticleInit 1 r`
reaches the invariant frozen state `(o_0, s_0, c_0) = (-1, 1, 0)` at time `2r - 1`. -/
theorem singleParticle_len1_frozen {r : ℕ} [NeZero r] :
    let x := singleParticleInit 1 r
    step^[2 * r - 1] x 0 =
      { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := ⟨0, NeZero.pos r⟩ } ∧
    IsFrozenConfig (step^[2 * r - 1] x) ∧
    IsFrozenOrbit x := by
  intro x
  have hr_pos : 0 < r := NeZero.pos r
  have hr1 : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
  have htime : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  have hwrap : (⟨r - 1, hr1⟩ : Fin r).val + 1 = r := by simp; omega
  have hstate : step^[2 * r - 1] x 0 =
      { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := ⟨0, hr_pos⟩ } := by
    rw [htime, Function.iterate_succ_apply', step_len1_at_zero,
      singleParticle_len1_even_step hr1]
    exact localStep_negOne_scat_posOne_in_wrap _ ⟨r - 1, hr1⟩ hwrap
  have hfrozenCfg : IsFrozenConfig (step^[2 * r - 1] x) := by
    intro i
    rw [Subsingleton.elim i 0, hstate]
    exact ⟨rfl, rfl⟩
  exact ⟨hstate, hfrozenCfg, isFrozenOrbit_of_isFrozenConfig_step_iterate hfrozenCfg⟩

/-! ### Site-exchange symmetry and exact oscillating orbit for `L = 2` -/

/-- Exchange of the two sites `0` and `1` on the two-site ring `Λ_2 = ZMod 2`. -/
def swapSites {r : ℕ} (z : Config 2 r) : Config 2 r :=
  fun i ↦ z (i + 1)

theorem swapSites_def {r : ℕ} (z : Config 2 r) :
    swapSites z = fun i ↦ z (i + 1) := by rfl

@[simp]
theorem swapSites_apply {r : ℕ} (z : Config 2 r) (i : ZMod 2) :
    swapSites z i = z (i + 1) := by rfl

/-- Exchanging the two sites of `Λ_2` twice restores the original configuration. -/
@[simp]
theorem swapSites_involutive {r : ℕ} (z : Config 2 r) :
    swapSites (swapSites z) = z := by
  funext i
  fin_cases i <;> rfl

/-- The GKR one-step map on `Λ_2` commutes with exchanging the two sites. -/
theorem step_swapSites {r : ℕ} [NeZero r] (z : Config 2 r) :
    step (swapSites z) = swapSites (step z) := by
  funext i
  have hidx : (i - 1 : ZMod 2) + 1 = i + 1 - 1 := by ring
  simp only [step_apply, swapSites_apply, hidx]

/-- Iterated GKR evolution on `Λ_2` commutes with exchanging the two sites. -/
theorem step_iterate_swapSites {r : ℕ} [NeZero r] (t : ℕ) (z : Config 2 r) :
    step^[t] (swapSites z) = swapSites (step^[t] z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, step_swapSites, Function.iterate_succ_apply']

/-- Two-site configuration constructor assigning `q₀` to site `0` and `q₁` to site `1`. -/
private def twoSiteConfig {r : ℕ} (q₀ q₁ : SiteState r) : Config 2 r :=
  fun i ↦ if i = 0 then q₀ else q₁

private theorem twoSiteConfig_zero {r : ℕ} (q₀ q₁ : SiteState r) :
    twoSiteConfig q₀ q₁ 0 = q₀ := rfl

private theorem twoSiteConfig_one {r : ℕ} (q₀ q₁ : SiteState r) :
    twoSiteConfig q₀ q₁ 1 = q₁ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [twoSiteConfig, h10]

private theorem swapSites_twoSiteConfig {r : ℕ} (q₀ q₁ : SiteState r) :
    swapSites (twoSiteConfig q₀ q₁) = twoSiteConfig q₁ q₀ := by
  funext i
  fin_cases i <;> rfl

private theorem singleParticleInit_len2_eq {r : ℕ} [NeZero r] :
    singleParticleInit 2 r =
      twoSiteConfig
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
        ⟨SignOrZero.zero, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩ := by
  funext i
  fin_cases i <;> rfl

private theorem step_twoSiteConfig {r : ℕ} [NeZero r] (q₀ q₁ : SiteState r) :
    step (twoSiteConfig q₀ q₁) =
      twoSiteConfig (localStep q₀ q₁.occ) (localStep q₁ q₀.occ) := by
  funext i
  fin_cases i
  · change step (twoSiteConfig q₀ q₁) 0 = localStep q₀ q₁.occ
    have h01 : ((0 : ZMod 2) - 1) = 1 := by decide
    rw [step_eq_localStep, h01, twoSiteConfig_zero, twoSiteConfig_one]
  · change step (twoSiteConfig q₀ q₁) 1 = localStep q₁ q₀.occ
    have h10 : ((1 : ZMod 2) - 1) = 0 := by decide
    rw [step_eq_localStep, h10, twoSiteConfig_zero, twoSiteConfig_one]

/-- First phase of the `L = 2` trajectory at even times `t = 2k` (`k < r`): site `0` is in state
`(+1, -1, 0)` while site `1` is in state `(0, -1, k)`. -/
theorem singleParticle_len2_phase1_even {r : ℕ} [NeZero r] {k : ℕ} (hk : k < r) :
    step^[2 * k] (singleParticleInit 2 r) =
      fun i ↦
        if i = 0 then ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
        else ⟨SignOrZero.zero, SignOrZero.negOne, ⟨k, hk⟩⟩ := by
  change step^[2 * k] (singleParticleInit 2 r) =
    twoSiteConfig
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
      ⟨SignOrZero.zero, SignOrZero.negOne, ⟨k, hk⟩⟩
  induction k with
  | zero => exact singleParticleInit_len2_eq
  | succ k ih =>
    have hk0 : k < r := Nat.lt_of_succ_lt hk
    have hodd : step^[2 * k + 1] (singleParticleInit 2 r) =
        twoSiteConfig
          ⟨SignOrZero.zero, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
          ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk⟩⟩ := by
      rw [Function.iterate_succ_apply', ih hk0, step_twoSiteConfig,
        localStep_zero_in signOrZero_negOne_ne_zero,
        localStep_negOne_scat_posOne_in_lt _ ⟨k, hk0⟩ hk]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Function.iterate_succ_apply', hodd, step_twoSiteConfig,
      localStep_negOne_scat_negOne_in, localStep_zero_in signOrZero_negOne_ne_zero]

/-- First phase of the `L = 2` trajectory at odd times `t = 2k + 1` (`k + 1 < r`): site `0` is in
state `(0, -1, 0)` while site `1` is in state `(-1, -1, k + 1)`. -/
theorem singleParticle_len2_phase1_odd {r : ℕ} [NeZero r] {k : ℕ} (hk : k + 1 < r) :
    step^[2 * k + 1] (singleParticleInit 2 r) =
      fun i ↦
        if i = 0 then ⟨SignOrZero.zero, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
        else ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk⟩⟩ := by
  have hk0 : k < r := Nat.lt_of_succ_lt hk
  change step^[2 * k + 1] (singleParticleInit 2 r) =
    twoSiteConfig
      ⟨SignOrZero.zero, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
      ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk⟩⟩
  have heven : step^[2 * k] (singleParticleInit 2 r) =
      twoSiteConfig
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
        ⟨SignOrZero.zero, SignOrZero.negOne, ⟨k, hk0⟩⟩ :=
    singleParticle_len2_phase1_even hk0
  rw [Function.iterate_succ_apply', heven, step_twoSiteConfig,
    localStep_zero_in signOrZero_negOne_ne_zero,
    localStep_negOne_scat_posOne_in_lt _ ⟨k, hk0⟩ hk]

private theorem singleParticle_len2_onset_eq {r : ℕ} [NeZero r] :
    step^[2 * (r - 1)] (singleParticleInit 2 r) =
      twoSiteConfig
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩
        ⟨SignOrZero.zero, SignOrZero.negOne,
          ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩⟩ :=
  singleParticle_len2_phase1_even (Nat.sub_lt (NeZero.pos r) Nat.one_pos)

private theorem singleParticle_len2_phase2_cycle {r : ℕ} [NeZero r] {j : ℕ} (hj : j < r) :
    let y := step^[2 * (r - 1)] (singleParticleInit 2 r)
    step^[2 + 4 * j] y =
      twoSiteConfig
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨j, hj⟩⟩
        ⟨SignOrZero.zero, SignOrZero.posOne, ⟨j, hj⟩⟩ := by
  intro y
  have hr_pos : 0 < r := NeZero.pos r
  have hr1 : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
  induction j with
  | zero =>
    have hwrap : (⟨r - 1, hr1⟩ : Fin r).val + 1 = r := by simp; omega
    have hy1 : step y =
        twoSiteConfig
          ⟨SignOrZero.zero, SignOrZero.negOne, ⟨0, hr_pos⟩⟩
          ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨0, hr_pos⟩⟩ := by
      rw [show y = _ from singleParticle_len2_onset_eq, step_twoSiteConfig,
        localStep_zero_in signOrZero_negOne_ne_zero,
        localStep_negOne_scat_posOne_in_wrap _ ⟨r - 1, hr1⟩ hwrap]
    change step (step y) = _
    rw [hy1, step_twoSiteConfig, localStep_negOne_scat_negOne_in,
      localStep_zero_in signOrZero_posOne_ne_zero]
  | succ j ih =>
    have hj0 : j < r := Nat.lt_of_succ_lt hj
    have hs0 : step^[2 + 4 * j] y =
        twoSiteConfig
          ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨j, hj0⟩⟩
          ⟨SignOrZero.zero, SignOrZero.posOne, ⟨j, hj0⟩⟩ := ih hj0
    have hs1 : step^[2 + 4 * j + 1] y =
        twoSiteConfig
          ⟨SignOrZero.zero, SignOrZero.negOne, ⟨j, hj0⟩⟩
          ⟨SignOrZero.posOne, SignOrZero.posOne, ⟨j + 1, hj⟩⟩ := by
      rw [Function.iterate_succ_apply', hs0, step_twoSiteConfig,
        localStep_zero_in signOrZero_negOne_ne_zero,
        localStep_posOne_scat_posOne_in_lt _ ⟨j, hj0⟩ hj]
    have hs2 : step^[2 + 4 * j + 2] y =
        twoSiteConfig
          ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨j + 1, hj⟩⟩
          ⟨SignOrZero.zero, SignOrZero.posOne, ⟨j + 1, hj⟩⟩ := by
      rw [Function.iterate_succ_apply', hs1, step_twoSiteConfig,
        localStep_negOne_scat_posOne_in_lt _ ⟨j, hj0⟩ hj,
        localStep_zero_in signOrZero_posOne_ne_zero]
    have hs3 : step^[2 + 4 * j + 3] y =
        twoSiteConfig
          ⟨SignOrZero.zero, SignOrZero.negOne, ⟨j + 1, hj⟩⟩
          ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨j + 1, hj⟩⟩ := by
      rw [Function.iterate_succ_apply', hs2, step_twoSiteConfig,
        localStep_zero_in signOrZero_negOne_ne_zero,
        localStep_posOne_scat_negOne_in]
    have h4 : 2 + 4 * (j + 1) = (2 + 4 * j + 3) + 1 := by ring
    rw [h4, Function.iterate_succ_apply', hs3, step_twoSiteConfig,
      localStep_negOne_scat_negOne_in, localStep_zero_in signOrZero_posOne_ne_zero]

/-- Half-period site-exchange identity for `L = 2` and any `r ≥ 1`: starting from
`y = step^[2(r - 1)] (singleParticleInit 2 r)`, advancing `4r - 1` steps reaches `swapSites y`
(at total time `6r - 3`, i.e. `t = 3` for `r = 1` and `t = 9` for `r = 2`). -/
theorem singleParticle_len2_half_period {r : ℕ} [NeZero r] :
    let y := step^[2 * (r - 1)] (singleParticleInit 2 r)
    step^[4 * r - 1] y = swapSites y := by
  intro y
  have hr1 : r - 1 < r := Nat.sub_lt (NeZero.pos r) Nat.one_pos
  have hpre : step^[2 + 4 * (r - 1)] y =
      twoSiteConfig
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨r - 1, hr1⟩⟩
        ⟨SignOrZero.zero, SignOrZero.posOne, ⟨r - 1, hr1⟩⟩ :=
    singleParticle_len2_phase2_cycle hr1
  have htime : 4 * r - 1 = (2 + 4 * (r - 1)) + 1 := by omega
  have hwrap : (⟨r - 1, hr1⟩ : Fin r).val + 1 = r := by
    have := NeZero.pos r
    simp
    omega
  rw [htime, Function.iterate_succ_apply', hpre, step_twoSiteConfig,
    localStep_zero_in signOrZero_negOne_ne_zero,
    localStep_posOne_scat_posOne_in_wrap _ ⟨r - 1, hr1⟩ hwrap,
    show y = _ from singleParticle_len2_onset_eq, swapSites_twoSiteConfig]

/-- Special case `L = 2, r = 1`: after `3` steps, `singleParticleInit 2 1` equals its site-swapped
configuration, so `singleParticleInit 2 1` is immediately periodic of period `6`. -/
theorem singleParticle_len2_rigidity1_periodic :
    step^[3] (singleParticleInit 2 1) = swapSites (singleParticleInit 2 1) ∧
    Function.IsPeriodicPt step 6 (singleParticleInit 2 1) := by
  have hhalf := singleParticle_len2_half_period (r := 1)
  simp only [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply] at hhalf
  refine ⟨hhalf, ?_⟩
  change step^[3 + 3] (singleParticleInit 2 1) = singleParticleInit 2 1
  rw [Function.iterate_add_apply, hhalf, step_iterate_swapSites, hhalf, swapSites_involutive]

/-- Special case `L = 2, r = 2`: the configuration at time `9` equals the site-swapped
configuration of time `2`, so `step^[2] (singleParticleInit 2 2)` is periodic of period `14`. -/
theorem singleParticle_len2_rigidity2_periodic :
    step^[9] (singleParticleInit 2 2) = swapSites (step^[2] (singleParticleInit 2 2)) ∧
    Function.IsPeriodicPt step 14 (step^[2] (singleParticleInit 2 2)) := by
  have hhalf := singleParticle_len2_half_period (r := 2)
  have h9 : step^[9] (singleParticleInit 2 2) = step^[7] (step^[2] (singleParticleInit 2 2)) := by
    rw [← Function.iterate_add_apply]
  refine ⟨h9.trans hhalf, ?_⟩
  change step^[7 + 7] (step^[2] (singleParticleInit 2 2)) = step^[2] (singleParticleInit 2 2)
  rw [Function.iterate_add_apply, hhalf, step_iterate_swapSites, hhalf, swapSites_involutive]

/-- For `L = 2` and any rigidity `r ≥ 1`, the trajectory starting from `singleParticleInit 2 r`
enters an oscillating periodic orbit of period `8r - 2 = (4r - 1) * 2` at time `2(r - 1)`. -/
theorem singleParticle_len2_oscillating {r : ℕ} [NeZero r] :
    let x := singleParticleInit 2 r
    Function.IsPeriodicPt step (8 * r - 2) (step^[2 * (r - 1)] x) ∧
    IsOscillatingOrbit x := by
  intro x
  let t₀ := 2 * (r - 1)
  let m := 4 * r - 1
  let y := step^[t₀] x
  have hr_pos : 0 < r := NeZero.pos r
  have hm_pos : 0 < m := by omega
  have hhalf : step^[m] y = swapSites y := singleParticle_len2_half_period
  have hper_eq : 8 * r - 2 = m + m := by omega
  have hper : Function.IsPeriodicPt step (8 * r - 2) y := by
    change step^[8 * r - 2] y = y
    rw [hper_eq, Function.iterate_add_apply, hhalf, step_iterate_swapSites, hhalf,
      swapSites_involutive]
  refine ⟨hper, t₀, m, hm_pos, ?_, ?_⟩
  · have hm2 : m * 2 = 8 * r - 2 := by omega
    rw [hm2]
    exact hper
  · rw [periodAverage_def]
    have hdenom_pos : (0 : ℝ) < 1 / ((m * 2 : ℕ) : ℝ) := by
      have hm2_pos : (0 : ℝ) < ((m * 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m * 2)
      exact one_div_pos.mpr hm2_pos
    apply mul_pos hdenom_pos
    have hnonneg : ∀ t ∈ Finset.Icc (t₀ + 1) (t₀ + m * 2),
        0 ≤ orderSigma (step^[t] x) := by
      intro t _
      rw [orderSigma_def, particleCount_step_iterate, particleCount_singleParticleInit]
      have hsum_nn : (0 : ℤ) ≤ ∑ i : ZMod 2, reversalIndicator (step^[t] x i) := by
        apply Finset.sum_nonneg
        intro i _
        change (0 : ℤ) ≤
          if |(step^[t] x i).occ.val| = 1 ∧ (step^[t] x i).scat = SignOrZero.negOne then 1 else 0
        split_ifs <;> norm_num
      have hreal_nn : (0 : ℝ) ≤ ((∑ i : ZMod 2, reversalIndicator (step^[t] x i) : ℤ) : ℝ) := by
        exact_mod_cast hsum_nn
      simpa using hreal_nn
    have ht_mem : t₀ + m * 2 ∈ Finset.Icc (t₀ + 1) (t₀ + m * 2) := by
      rw [Finset.mem_Icc]
      omega
    have ht_pos : 0 < orderSigma (step^[t₀ + m * 2] x) := by
      have hret : step^[t₀ + m * 2] x = y := by
        have hcomm : t₀ + m * 2 = (8 * r - 2) + t₀ := by omega
        rw [hcomm, Function.iterate_add_apply]
        exact hper
      rw [hret, orderSigma_def]
      have hNy : particleCount y = 1 := by
        rw [particleCount_step_iterate, particleCount_singleParticleInit]
      have hy : y = _ := singleParticle_len2_onset_eq
      have hy0 : reversalIndicator (y 0) = 1 := by
        rw [hy, twoSiteConfig_zero]
        rfl
      have hy1 : reversalIndicator (y 1) = 0 := by
        rw [hy, twoSiteConfig_one]
        rfl
      have hsum_y : (∑ i : ZMod 2, reversalIndicator (y i)) = 1 := by
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        rw [huniv, Finset.sum_pair h01, hy0, hy1]
        ring
      rw [hNy, hsum_y]
      norm_num
    exact Finset.sum_pos' hnonneg ⟨t₀ + m * 2, ht_mem, ht_pos⟩

end Papers.arxiv_2510_04104
