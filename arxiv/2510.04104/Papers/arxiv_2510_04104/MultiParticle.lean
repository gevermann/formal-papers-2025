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
# Multi-Particle Uniform Dynamics and Convergence to Frozen States

Formalization of the two-particle and full-ring spatially uniform dynamics of the Generalized Kac
Ring (GKR) model with switching scatterers under standard Lean axioms. When every site of the
annulus `Λ_L` starts in the same local state `(o_i(0), s_i(0), c_i(0)) = (1, -1, 0)` (so `N = L`
black particles interact with `L` active scatterers at zero initial counter), spatial homogeneity
is preserved at every step and reduces the ring evolution for arbitrary `L ≥ 1` to the single-site
(`L = 1`) trajectory, reaching the invariant frozen configuration at exact time `2r - 1`.

## Main declarations

* `Papers.arxiv_2510_04104.uniformConfig`: spatially homogeneous ring configuration assigning a
  fixed local state `q : SiteState r` to every site of `Λ_L`.
* `Papers.arxiv_2510_04104.step_uniformConfig` and
  `Papers.arxiv_2510_04104.iterate_step_uniformConfig`: exact reduction of `L`-site uniform
  dynamics to the single-site `L = 1` dynamics at every time `t`.
* `Papers.arxiv_2510_04104.fullBlackActiveInit`: the spatially uniform initial configuration
  with `o_i(0) = 1`, `s_i(0) = -1`, and `c_i(0) = 0` on `Λ_L`.
* `Papers.arxiv_2510_04104.twoParticle_len2_frozen`: two-particle `L = 2, N = 2` convergence to
  the invariant frozen state at time `2r - 1`.
* `Papers.arxiv_2510_04104.fullRing_uniform_frozen`: general `L ≥ 1, N = L` full-ring uniform
  convergence to the invariant frozen state at time `2r - 1`.
* `Papers.arxiv_2510_04104.not_isFrozenConfig_fullBlackActiveInit_of_lt` and
  `Papers.arxiv_2510_04104.iterate_step_fullBlackActiveInit_of_ge`: sharpness of the hitting
  time `2r - 1` and invariance for all `t ≥ 2r - 1`.

## Source correspondence

* Section 4 (`\label{s:two}`, `arXiv:2510.04104v1`, lines 712–740): Lemma 4.1,
  its reduction to the `L = 1` case (`\label{t:one-01}` of Lemma 3.1), and Corollary 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_04104

/-! ### Spatially uniform configurations and reduction to `L = 1` -/

/-- Spatially homogeneous ring configuration assigning the same local site state `q`
to every site of `Λ_L`. -/
def uniformConfig (L : ℕ) {r : ℕ} (q : SiteState r) : Config L r :=
  fun _ ↦ q

theorem uniformConfig_def (L : ℕ) {r : ℕ} (q : SiteState r) :
    uniformConfig L q = fun _ ↦ q := by rfl

@[simp]
theorem uniformConfig_apply (L : ℕ) {r : ℕ} (q : SiteState r) (i : ZMod L) :
    uniformConfig L q i = q := by rfl

/-- One clockwise step of a spatially uniform configuration on `Λ_L` remains spatially uniform,
with local state given by one step of the `L = 1` ring at site `0`. -/
theorem step_uniformConfig {L r : ℕ} [NeZero r] (q : SiteState r) :
    step (uniformConfig L q) = uniformConfig L (step (uniformConfig 1 q) 0) := by
  funext i
  simp only [step_apply, uniformConfig_apply]

/-- On a spatially uniform configuration, clockwise and anticlockwise updates coincide. -/
theorem anticlockwiseStep_uniformConfig {L r : ℕ} [NeZero r] (q : SiteState r) :
    anticlockwiseStep (uniformConfig L q) = step (uniformConfig L q) := by
  funext i
  simp only [anticlockwiseStep_apply, step_apply, uniformConfig_apply]

/-- Iterating `t` clockwise steps on a spatially uniform configuration on `Λ_L` preserves spatial
uniformity and matches the `L = 1` trajectory at site `0`. -/
theorem iterate_step_uniformConfig {L r : ℕ} [NeZero r] (q : SiteState r) (t : ℕ) :
    step^[t] (uniformConfig L q) = uniformConfig L (step^[t] (uniformConfig 1 q) 0) := by
  induction t generalizing L with
  | zero => funext i; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', @ih L, step_uniformConfig,
      ← @ih 1]

/-- Total particle count of a spatially uniform configuration `uniformConfig L q`. -/
theorem particleCount_uniformConfig {L r : ℕ} [NeZero L] (q : SiteState r) :
    particleCount (uniformConfig L q) = (L : ℤ) * |q.occ.val| := by
  change (∑ i : ZMod L, |(uniformConfig L q i).occ.val|) = (L : ℤ) * |q.occ.val|
  simp [ZMod.card]

/-! ### Self-contained `L = 1` trajectory from `(1, -1, 0)` to `(-1, 1, 0)` -/

private theorem posOne_ne_negOne : SignOrZero.posOne ≠ SignOrZero.negOne := by
  intro h
  have hval := congrArg SignOrZero.val h
  simp at hval

private theorem negOne_ne_posOne : SignOrZero.negOne ≠ SignOrZero.posOne :=
  posOne_ne_negOne.symm

private theorem step_uniformConfig_one_black_active_lt {r k : ℕ} [NeZero r] (hk1 : k + 1 < r) :
    step (uniformConfig 1 ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨k, by omega⟩⟩) 0 =
      ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk1⟩⟩ := by
  have hc : nextCounter SignOrZero.negOne SignOrZero.posOne (⟨k, by omega⟩ : Fin r) =
      ⟨k + 1, hk1⟩ := by
    apply Fin.ext; rw [val_nextCounter]; simp [Nat.mod_eq_of_lt hk1]
  rw [step_apply]; simp only [uniformConfig_apply, hc]
  ext
  · simp
  · rw [val_nextScatterer]; simp
  · rfl

private theorem step_uniformConfig_one_white_active {r k : ℕ} [NeZero r] (hk : k < r) :
    step (uniformConfig 1 ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k, hk⟩⟩) 0 =
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨k, hk⟩⟩ := by
  have hc : nextCounter SignOrZero.negOne SignOrZero.negOne (⟨k, hk⟩ : Fin r) = ⟨k, hk⟩ := by
    apply Fin.ext; rw [val_nextCounter]; simp [negOne_ne_posOne, Nat.mod_eq_of_lt hk]
  rw [step_apply]; simp only [uniformConfig_apply, hc]
  ext
  · simp
  · rw [val_nextScatterer]; simp [negOne_ne_posOne]
  · rfl

private theorem step_uniformConfig_one_black_active_last {r : ℕ} [NeZero r] :
    step (uniformConfig 1
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩⟩) 0 =
      ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨0, NeZero.pos r⟩⟩ := by
  have hr : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
  have hc : nextCounter SignOrZero.negOne SignOrZero.posOne
      (⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ : Fin r) = ⟨0, NeZero.pos r⟩ := by
    apply Fin.ext; rw [val_nextCounter]; simp [hr]
  rw [step_apply]; simp only [uniformConfig_apply, hc]
  ext
  · simp
  · rw [val_nextScatterer]; simp
  · rfl

/-- Even-time states `t = 2k` (`k < r`) on the `L = 1` trajectory starting from `(1, -1, 0)`. -/
theorem iterate_step_uniformConfig_one_even {r : ℕ} [NeZero r] :
    ∀ k : ℕ, (hk : k < r) →
      step^[2 * k] (uniformConfig 1
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩) 0 =
        ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨k, hk⟩⟩
  | 0, _ => rfl
  | k + 1, hk1 => by
    have hk : k < r := by omega
    have h_even := iterate_step_uniformConfig_one_even k hk
    have h_odd :
        step^[2 * k + 1] (uniformConfig 1
          ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩) 0 =
          ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk1⟩⟩ := by
      rw [Function.iterate_succ_apply', iterate_step_uniformConfig, h_even]
      exact step_uniformConfig_one_black_active_lt hk1
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Function.iterate_succ_apply', iterate_step_uniformConfig, h_odd]
    exact step_uniformConfig_one_white_active hk1

/-- Odd-time states `t = 2k + 1` (`k + 1 < r`) along the `L = 1` trajectory starting from
`(1, -1, 0)`. -/
theorem iterate_step_uniformConfig_one_odd {r k : ℕ} [NeZero r] (hk1 : k + 1 < r) :
    step^[2 * k + 1] (uniformConfig 1
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩) 0 =
      ⟨SignOrZero.negOne, SignOrZero.negOne, ⟨k + 1, hk1⟩⟩ := by
  have hk : k < r := by omega
  rw [Function.iterate_succ_apply', iterate_step_uniformConfig,
    iterate_step_uniformConfig_one_even k hk]
  exact step_uniformConfig_one_black_active_lt hk1

/-- At time `t = 2r - 1`, the `L = 1` trajectory starting from `(1, -1, 0)` reaches the frozen
site state `(-1, 1, 0)`. -/
theorem iterate_step_uniformConfig_one_two_mul_sub_one {r : ℕ} [NeZero r] :
    step^[2 * r - 1] (uniformConfig 1
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩) 0 =
      ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨0, NeZero.pos r⟩⟩ := by
  have hr_sub : r - 1 < r := Nat.sub_lt (NeZero.pos r) Nat.one_pos
  have ht : 2 * r - 1 = (2 * (r - 1)) + 1 := by omega
  rw [ht, Function.iterate_succ_apply', iterate_step_uniformConfig,
    iterate_step_uniformConfig_one_even (r - 1) hr_sub]
  exact step_uniformConfig_one_black_active_last

/-! ### Invariance and macroscopic averages of frozen configurations -/

private theorem isFixedPt_step_of_isFrozenConfig {L r : ℕ} [NeZero r] {y : Config L r}
    (hy : IsFrozenConfig y) : Function.IsFixedPt step y := by
  funext i
  have hi := hy i
  have hprev := hy (i - 1)
  have hc : nextCounter (y i).scat (y (i - 1)).occ (y i).cnt = (y i).cnt := by
    apply Fin.ext
    rw [val_nextCounter, hi.2, hprev.1]
    simp [negOne_ne_posOne, Nat.mod_eq_of_lt (y i).cnt.isLt]
  rw [step_apply]
  simp only [hc]
  ext
  · rw [val_nextOcc, hi.1, hi.2, hprev.1]; simp
  · rw [val_nextScatterer, hi.2, hprev.1]; simp [negOne_ne_posOne]
  · rfl

private theorem orderChi_of_isFrozenConfig {L r : ℕ} [NeZero L] {y : Config L r}
    (hy : IsFrozenConfig y) : orderChi y = -1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hb : blackCount y = 0 := by
    change (∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (y i).occ) = 0
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(hy i).1]; exact SignOrZero.kronecker_of_ne posOne_ne_negOne
  have hw : whiteCount y = (L : ℤ) := by
    change (∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (y i).occ) = (L : ℤ)
    simp [fun i ↦ (hy i).1, ZMod.card]
  have hp : particleCount y = (L : ℤ) := by
    change (∑ i : ZMod L, |(y i).occ.val|) = (L : ℤ)
    simp [fun i ↦ (hy i).1, ZMod.card]
  rw [orderChi_def, hb, hw, hp]
  push_cast
  rw [zero_sub, neg_div, div_self hL]

private theorem orderPhi_of_isFrozenConfig {L r : ℕ} [NeZero L] {y : Config L r}
    (hy : IsFrozenConfig y) : orderPhi y = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hpas : passiveCount y = (L : ℤ) := by
    change (∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (y i).scat) = (L : ℤ)
    simp [fun i ↦ (hy i).2, ZMod.card]
  have hact : activeCount y = 0 := by
    change (∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (y i).scat) = 0
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(hy i).2]; exact SignOrZero.kronecker_of_ne negOne_ne_posOne
  have hs : scattererCount y = (L : ℤ) := by
    change (∑ i : ZMod L, |(y i).scat.val|) = (L : ℤ)
    simp [fun i ↦ (hy i).2, ZMod.card]
  rw [orderPhi_def, hpas, hact, hs]
  push_cast
  rw [sub_zero, div_self hL]

private theorem orderSigma_of_isFrozenConfig {L r : ℕ} [NeZero L] {y : Config L r}
    (hy : IsFrozenConfig y) : orderSigma y = 0 := by
  have hsum : (∑ i : ZMod L, reversalIndicator (y i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (if |(y i).occ.val| = 1 ∧ (y i).scat = SignOrZero.negOne then (1 : ℤ) else 0) = 0
    rw [(hy i).2]
    simp [posOne_ne_negOne]
  rw [orderSigma_def, hsum]
  simp

private theorem periodAverage_const_of_fixedPt {L r : ℕ} [NeZero L] [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) (t₀ : ℕ)
    (hfix : Function.IsFixedPt step (step^[t₀] x)) :
    periodAverage O x t₀ 1 = O (step^[t₀] x) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hiter : ∀ t ∈ Finset.Icc (t₀ + 1) (t₀ + 1 * L), O (step^[t] x) = O (step^[t₀] x) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_split : t = (t - t₀) + t₀ := by omega
    rw [ht_split, Function.iterate_add_apply, hfix.iterate (t - t₀)]
  have hcard : (Finset.Icc (t₀ + 1) (t₀ + 1 * L)).card = L := by rw [Nat.card_Icc]; omega
  rw [periodAverage_def, Finset.sum_congr rfl hiter, Finset.sum_const, hcard, one_mul,
    nsmul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

private theorem isFrozenOrbit_of_isFrozenConfig_iterate {L r : ℕ} [NeZero L] [NeZero r]
    {x : Config L r} {t₀ : ℕ} (hf : IsFrozenConfig (step^[t₀] x)) :
    IsFrozenOrbit x := by
  have hfix : Function.IsFixedPt step (step^[t₀] x) := isFixedPt_step_of_isFrozenConfig hf
  refine ⟨t₀, 1, Nat.zero_lt_one, hfix.isPeriodicPt (1 * L), ?_, ?_, ?_⟩
  · rw [periodAverage_const_of_fixedPt orderChi x t₀ hfix]; exact orderChi_of_isFrozenConfig hf
  · rw [periodAverage_const_of_fixedPt orderPhi x t₀ hfix]; exact orderPhi_of_isFrozenConfig hf
  · rw [periodAverage_const_of_fixedPt orderSigma x t₀ hfix]
    exact orderSigma_of_isFrozenConfig hf

/-! ### Full-ring black-active initial state, two-particle case, and general `N = L` corollary -/

/-- Spatially uniform initial configuration on `Λ_L` with a black particle (`o_i = 1`), an active
scatterer (`s_i = -1`), and zero counter (`c_i = 0`) at every site. -/
def fullBlackActiveInit (L r : ℕ) [NeZero r] : Config L r :=
  fun _ ↦ ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩

theorem fullBlackActiveInit_def (L r : ℕ) [NeZero r] :
    fullBlackActiveInit L r =
      fun _ ↦ ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩ := by rfl

@[simp]
theorem fullBlackActiveInit_apply (L r : ℕ) [NeZero r] (i : ZMod L) :
    fullBlackActiveInit L r i =
      ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩ := by rfl

theorem fullBlackActiveInit_eq_uniformConfig (L r : ℕ) [NeZero r] :
    fullBlackActiveInit L r =
      uniformConfig L ⟨SignOrZero.posOne, SignOrZero.negOne, ⟨0, NeZero.pos r⟩⟩ := by
  rw [fullBlackActiveInit_def, uniformConfig_def]

/-- All local counters of `fullBlackActiveInit L r` vanish initially. -/
theorem hasZeroCounters_fullBlackActiveInit (L r : ℕ) [NeZero r] :
    HasZeroCounters (fullBlackActiveInit L r) := by
  intro i; simp

/-- The initial configuration `fullBlackActiveInit L r` contains `N = L` particles. -/
theorem particleCount_fullBlackActiveInit (L r : ℕ) [NeZero L] [NeZero r] :
    particleCount (fullBlackActiveInit L r) = (L : ℤ) := by
  rw [fullBlackActiveInit_eq_uniformConfig, particleCount_uniformConfig]
  simp

/-- For any ring length `L ≥ 1` and rigidity `r ≥ 1`, the spatially uniform `N = L` initial
configuration with `o_i(0) = 1`, `s_i(0) = -1`, and `c_i(0) = 0` for all `i ∈ Λ_L` reaches the
invariant frozen state `o_i = -1, s_i = 1, c_i = 0` at time `2r - 1` and settles into a frozen
orbit. -/
theorem fullRing_uniform_frozen {L r : ℕ} [NeZero L] [NeZero r] :
    let x := fullBlackActiveInit L r
    particleCount x = (L : ℤ) ∧
      (∀ i : ZMod L, step^[2 * r - 1] x i =
        { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := ⟨0, NeZero.pos r⟩ }) ∧
      IsFrozenConfig (step^[2 * r - 1] x) ∧
      IsFrozenOrbit x := by
  dsimp only
  have hsite : ∀ i : ZMod L, step^[2 * r - 1] (fullBlackActiveInit L r) i =
      { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := ⟨0, NeZero.pos r⟩ } := by
    intro i
    rw [fullBlackActiveInit_eq_uniformConfig, iterate_step_uniformConfig, uniformConfig_apply,
      iterate_step_uniformConfig_one_two_mul_sub_one]
  have hfrozen : IsFrozenConfig (step^[2 * r - 1] (fullBlackActiveInit L r)) := by
    intro i; rw [hsite i]; exact ⟨rfl, rfl⟩
  exact ⟨particleCount_fullBlackActiveInit L r, hsite, hfrozen,
    isFrozenOrbit_of_isFrozenConfig_iterate hfrozen⟩

/-- On the two-site ring `L = 2` with `N = 2` black particles, active scatterers, and zero initial
counters (`o_0(0) = o_1(0) = 1`, `s_0(0) = s_1(0) = -1`, `c_0(0) = c_1(0) = 0`), for any rigidity
`r ≥ 1`, the GKR automaton reaches the invariant frozen state at time `2r - 1`. -/
theorem twoParticle_len2_frozen {r : ℕ} [NeZero r] :
    let x := fullBlackActiveInit 2 r
    particleCount x = 2 ∧
      (∀ i : ZMod 2, step^[2 * r - 1] x i =
        { occ := SignOrZero.negOne, scat := SignOrZero.posOne, cnt := ⟨0, NeZero.pos r⟩ }) ∧
      IsFrozenConfig (step^[2 * r - 1] x) ∧
      IsFrozenOrbit x :=
  fullRing_uniform_frozen (L := 2)

/-- Strictly before time `2r - 1`, every scatterer along the trajectory of
`fullBlackActiveInit L r` remains active (`s_i(t) = -1`), so the configuration is not yet
frozen. -/
theorem not_isFrozenConfig_fullBlackActiveInit_of_lt {L r t : ℕ} [NeZero r]
    (ht : t < 2 * r - 1) :
    ¬ IsFrozenConfig (step^[t] (fullBlackActiveInit L r)) := by
  intro hf
  have h0 := (hf 0).2
  rw [fullBlackActiveInit_eq_uniformConfig, iterate_step_uniformConfig, uniformConfig_apply] at h0
  have hpar : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
  rcases hpar with heven | hodd
  · have hk : t / 2 < r := by omega
    rw [heven, iterate_step_uniformConfig_one_even (t / 2) hk] at h0
    exact negOne_ne_posOne h0
  · have hk1 : t / 2 + 1 < r := by omega
    rw [hodd, iterate_step_uniformConfig_one_odd hk1] at h0
    exact negOne_ne_posOne h0

/-- Once the invariant frozen state is reached at time `2r - 1`, every subsequent iterate
`t ≥ 2r - 1` of `fullBlackActiveInit L r` remains at the frozen configuration
`(-1, 1, 0)` on `Λ_L`. -/
theorem iterate_step_fullBlackActiveInit_of_ge {L r t : ℕ} [NeZero L] [NeZero r]
    (ht : 2 * r - 1 ≤ t) :
    step^[t] (fullBlackActiveInit L r) =
      uniformConfig L ⟨SignOrZero.negOne, SignOrZero.posOne, ⟨0, NeZero.pos r⟩⟩ := by
  have h_at := (fullRing_uniform_frozen (L := L) (r := r)).2.1
  have hf := (fullRing_uniform_frozen (L := L) (r := r)).2.2.1
  have hfix : Function.IsFixedPt step (step^[2 * r - 1] (fullBlackActiveInit L r)) :=
    isFixedPt_step_of_isFrozenConfig hf
  have hsplit : t = (t - (2 * r - 1)) + (2 * r - 1) := by omega
  rw [hsplit, Function.iterate_add_apply, hfix.iterate (t - (2 * r - 1))]
  funext i
  rw [h_at i, uniformConfig_apply]

end Papers.arxiv_2510_04104
