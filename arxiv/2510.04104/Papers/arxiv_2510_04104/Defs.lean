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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Kac Ring (GKR) Model: State Space, Dynamics, and Observables

Formalization of the deterministic cellular automaton dynamics, conservation counts,
macroscopic order parameters, sweeps, and frozen/oscillating attractor predicates for the
Generalized Kac Ring (GKR) model with switching scatterers.

## Main declarations

* `Papers.arxiv_2510_04104.SignOrZero`: the three-valued integer alphabet `{-1, 0, 1}`.
* `Papers.arxiv_2510_04104.SiteState`: local site triple `(o_i, s_i, c_i) ∈ Q`.
* `Papers.arxiv_2510_04104.Config`: ring configuration space `X_L = Q^{Λ_L}` over `Λ_L = ZMod L`.
* `Papers.arxiv_2510_04104.step` and `Papers.arxiv_2510_04104.anticlockwiseStep`: clockwise and
  anticlockwise deterministic one-step transitions of the GKR cellular automaton.
* `Papers.arxiv_2510_04104.particleCount`, `Papers.arxiv_2510_04104.scattererCount`,
  `Papers.arxiv_2510_04104.whiteCount`, `Papers.arxiv_2510_04104.blackCount`,
  `Papers.arxiv_2510_04104.activeCount`, `Papers.arxiv_2510_04104.passiveCount`:
  microscopic population counts.
* `Papers.arxiv_2510_04104.orderChi`, `Papers.arxiv_2510_04104.orderPhi`,
  `Papers.arxiv_2510_04104.reversalIndicator`, `Papers.arxiv_2510_04104.orderSigma`:
  macroscopic order parameters `χ`, `Φ`, `σ_i`, and `Σ`.
* `Papers.arxiv_2510_04104.IsFrozenConfig`, `Papers.arxiv_2510_04104.IsFrozenOrbit`,
  `Papers.arxiv_2510_04104.IsOscillatingOrbit`: invariant frozen states and periodic attractors.
* `Papers.arxiv_2510_04104.ClassicalKacConfig`, `Papers.arxiv_2510_04104.classicalKacStep`,
  `Papers.arxiv_2510_04104.embedClassicalKac`: classical inert-scatterer Kac ring configuration
  space, transition map, and zero-counter embedding into `Config L r`.

## Source correspondence

* Section 2 (`\label{s:model}`, `arXiv:2510.04104v1`): state space `Q`, ring `Λ_L = ℤ/Lℤ`,
  configuration space `X_L = Q^{Λ_L}`, update rules, sweeps, Eq. `\eqref{orderpam}`,
  Eq. `\eqref{Sigma}`, and frozen vs. oscillating orbits.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_04104

/-- The three-valued alphabet `{-1, 0, 1} ⊂ ℤ` used for site occupation numbers `o_i`
and scatterer states `s_i`. -/
@[ext]
structure SignOrZero where
  /-- Underlying integer value in `{-1, 0, 1}`. -/
  val : ℤ
  /-- Membership condition `val ∈ {-1, 0, 1}`. -/
  mem : val = -1 ∨ val = 0 ∨ val = 1
deriving DecidableEq

namespace SignOrZero

/-- White particle (`-1`) or active scatterer (`-1`). -/
def negOne : SignOrZero := ⟨-1, Or.inl rfl⟩

/-- Empty site (`0`) or absent scatterer (`0`). -/
def zero : SignOrZero := ⟨0, Or.inr (Or.inl rfl)⟩

/-- Black particle (`+1`) or passive scatterer (`+1`). -/
def posOne : SignOrZero := ⟨1, Or.inr (Or.inr rfl)⟩

@[simp] theorem val_negOne : negOne.val = -1 := rfl
@[simp] theorem val_zero : zero.val = 0 := rfl
@[simp] theorem val_posOne : posOne.val = 1 := rfl

/-- Exhaustive three-case elimination on `SignOrZero`. -/
def casesOnThree {motive : SignOrZero → Sort*}
    (hneg : motive negOne) (hzero : motive zero) (hpos : motive posOne)
    (x : SignOrZero) : motive x :=
  if h1 : x.val = -1 then
    have hx : x = negOne := SignOrZero.ext h1
    hx ▸ hneg
  else if h0 : x.val = 0 then
    have hx : x = zero := SignOrZero.ext h0
    hx ▸ hzero
  else
    have hpos1 : x.val = 1 := by
      rcases x.mem with h | h | h
      · exact absurd h h1
      · exact absurd h h0
      · exact h
    have hx : x = posOne := SignOrZero.ext hpos1
    hx ▸ hpos

/-- Equivalence between `SignOrZero` and `Fin 3` (`0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`). -/
def equivFin3 : SignOrZero ≃ Fin 3 where
  toFun x :=
    if x.val = -1 then 0 else if x.val = 0 then 1 else 2
  invFun i :=
    match i with
    | ⟨0, _⟩ => negOne
    | ⟨1, _⟩ => zero
    | ⟨2, _⟩ => posOne
  left_inv x := by
    induction x using casesOnThree <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance : Fintype SignOrZero :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

@[simp]
theorem card_signOrZero : Fintype.card SignOrZero = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Negation on `{-1, 0, 1}`. -/
def neg (x : SignOrZero) : SignOrZero :=
  ⟨-x.val, by
    rcases x.mem with h | h | h
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)⟩

@[simp]
theorem val_neg (x : SignOrZero) : x.neg.val = -x.val := rfl

/-- Product of two elements of `{-1, 0, 1}`. -/
def mul (x y : SignOrZero) : SignOrZero :=
  ⟨x.val * y.val, by
    rcases x.mem with hx | hx | hx <;> rcases y.mem with hy | hy | hy <;> simp [hx, hy]⟩

@[simp]
theorem val_mul (x y : SignOrZero) : (x.mul y).val = x.val * y.val := rfl

/-- Kronecker delta `δ_{x, y} ∈ {0, 1} ⊂ ℤ`. -/
def kronecker (x y : SignOrZero) : ℤ :=
  if x = y then 1 else 0

@[simp]
theorem kronecker_self (x : SignOrZero) : kronecker x x = 1 :=
  ite_eq_left rfl

@[simp]
theorem kronecker_of_ne {x y : SignOrZero} (h : x ≠ y) : kronecker x y = 0 :=
  ite_eq_right h

theorem abs_val_eq_zero_or_one (x : SignOrZero) : |x.val| = 0 ∨ |x.val| = 1 := by
  induction x using casesOnThree <;> simp

theorem abs_val_nonneg (x : SignOrZero) : 0 ≤ |x.val| :=
  abs_nonneg x.val

theorem abs_val_le_one (x : SignOrZero) : |x.val| ≤ 1 := by
  induction x using casesOnThree <;> simp

end SignOrZero

/-- The set of local site states `Q = {-1, 0, 1} × {-1, 0, 1} × {0, ..., r - 1}`
for rigidity parameter `r ≥ 1`. -/
@[ext]
structure SiteState (r : ℕ) where
  /-- Occupation number `o_i ∈ {-1, 0, 1}` (`-1` white, `0` empty, `+1` black). -/
  occ : SignOrZero
  /-- Scatterer state `s_i ∈ {-1, 0, 1}` (`-1` active, `0` none, `+1` passive). -/
  scat : SignOrZero
  /-- Local scatterer counter `c_i ∈ {0, ..., r - 1}`. -/
  cnt : Fin r
deriving DecidableEq

namespace SiteState

/-- Equivalence between `SiteState r` and `SignOrZero × SignOrZero × Fin r`. -/
def equivProd (r : ℕ) : SiteState r ≃ SignOrZero × SignOrZero × Fin r where
  toFun q := (q.occ, q.scat, q.cnt)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv q := by cases q; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance (r : ℕ) : Fintype (SiteState r) :=
  Fintype.ofEquiv (SignOrZero × SignOrZero × Fin r) (equivProd r).symm

@[simp]
theorem card_siteState (r : ℕ) : Fintype.card (SiteState r) = 9 * r := by
  rw [Fintype.card_congr (equivProd r), Fintype.card_prod, Fintype.card_prod,
    SignOrZero.card_signOrZero, Fintype.card_fin]
  ring

end SiteState

/-- The configuration space `X_L = Q^{Λ_L}` of the Generalized Kac Ring on the
`L`-point annulus `Λ_L = ZMod L` with rigidity `r`. -/
abbrev Config (L r : ℕ) : Type :=
  ZMod L → SiteState r

theorem card_config (L r : ℕ) [NeZero L] :
    Fintype.card (Config L r) = (9 * r) ^ L := by
  rw [Fintype.card_fun, SiteState.card_siteState, ZMod.card]

/-- Zero-counter condition: the local scatterer counter at every ring site vanishes. -/
def HasZeroCounters {L r : ℕ} (x : Config L r) : Prop :=
  ∀ i : ZMod L, (x i).cnt.val = 0

@[simp]
theorem hasZeroCounters_iff {L r : ℕ} (x : Config L r) :
    HasZeroCounters x ↔ ∀ i : ZMod L, (x i).cnt.val = 0 :=
  Iff.rfl

/-- Next counter value at a site with scatterer `s`, current counter `c : Fin r`,
and incoming occupation `o_in`, implementing `c_i(t) = |s_i| (c_i(t-1) + δ_{o_{i-1}, 1}) mod r`. -/
def nextCounter {r : ℕ} [NeZero r] (s o_in : SignOrZero) (c : Fin r) : Fin r :=
  ⟨(|s.val|.toNat * (c.val + if o_in = SignOrZero.posOne then 1 else 0)) % r,
    Nat.mod_lt _ (NeZero.pos r)⟩

@[simp]
theorem val_nextCounter {r : ℕ} [NeZero r] (s o_in : SignOrZero) (c : Fin r) :
    (nextCounter s o_in c).val =
      (|s.val|.toNat * (c.val + if o_in = SignOrZero.posOne then 1 else 0)) % r := rfl

/-- Next scatterer state at a site with current scatterer `s`, incoming occupation `o_in`, and
updated counter `c_next`, implementing `s_i(t) = s_i(t-1) (1 - 2 δ_{o_{i-1}, 1} δ_{c_i(t), 0})`. -/
def nextScatterer {r : ℕ} (s o_in : SignOrZero) (c_next : Fin r) : SignOrZero :=
  ⟨s.val * (1 - 2 * SignOrZero.kronecker o_in SignOrZero.posOne *
      if c_next.val = 0 then 1 else 0), by
    induction s using SignOrZero.casesOnThree <;>
      by_cases ho : o_in = SignOrZero.posOne <;>
      by_cases hc : c_next.val = 0 <;>
      simp [ho, hc]⟩

@[simp]
theorem val_nextScatterer {r : ℕ} (s o_in : SignOrZero) (c_next : Fin r) :
    (nextScatterer s o_in c_next).val =
      s.val * (1 - 2 * SignOrZero.kronecker o_in SignOrZero.posOne *
        if c_next.val = 0 then 1 else 0) := rfl

/-- Next occupation number at a site with current scatterer `s` and incoming occupation `o_in`,
implementing `o_i(t) = o_{i-1}(t-1) (1 + s_i(t-1) - |s_i|)`. -/
def nextOcc (s o_in : SignOrZero) : SignOrZero :=
  ⟨o_in.val * (1 + s.val - |s.val|), by
    induction s using SignOrZero.casesOnThree <;>
      induction o_in using SignOrZero.casesOnThree <;>
      simp⟩

@[simp]
theorem val_nextOcc (s o_in : SignOrZero) :
    (nextOcc s o_in).val = o_in.val * (1 + s.val - |s.val|) := rfl

/-- One deterministic clockwise time step of the Generalized Kac Ring cellular automaton:
particles move from `i - 1` to `i` and interact with the scatterer at `i`. -/
def step {L r : ℕ} [NeZero r] (x : Config L r) : Config L r := fun i ↦
  let o_in := (x (i - 1)).occ
  let s := (x i).scat
  let c_next := nextCounter s o_in (x i).cnt
  { occ := nextOcc s o_in
    scat := nextScatterer s o_in c_next
    cnt := c_next }

@[simp]
theorem step_apply {L r : ℕ} [NeZero r] (x : Config L r) (i : ZMod L) :
    step x i =
      { occ := nextOcc (x i).scat (x (i - 1)).occ
        scat := nextScatterer (x i).scat (x (i - 1)).occ
          (nextCounter (x i).scat (x (i - 1)).occ (x i).cnt)
        cnt := nextCounter (x i).scat (x (i - 1)).occ (x i).cnt } := rfl

/-- One deterministic anticlockwise time step of the Generalized Kac Ring cellular automaton:
particles move from `i + 1` to `i` and interact with the scatterer at `i`. -/
def anticlockwiseStep {L r : ℕ} [NeZero r] (x : Config L r) : Config L r := fun i ↦
  let o_in := (x (i + 1)).occ
  let s := (x i).scat
  let c_next := nextCounter s o_in (x i).cnt
  { occ := nextOcc s o_in
    scat := nextScatterer s o_in c_next
    cnt := c_next }

@[simp]
theorem anticlockwiseStep_apply {L r : ℕ} [NeZero r] (x : Config L r) (i : ZMod L) :
    anticlockwiseStep x i =
      { occ := nextOcc (x i).scat (x (i + 1)).occ
        scat := nextScatterer (x i).scat (x (i + 1)).occ
          (nextCounter (x i).scat (x (i + 1)).occ (x i).cnt)
        cnt := nextCounter (x i).scat (x (i + 1)).occ (x i).cnt } := rfl

/-- The `k`-th sweep `{1 + k L, 2 + k L, ..., L + k L}` (`k = 0, 1, ...`). -/
def sweep (L k : ℕ) : Finset ℕ :=
  Finset.Icc (1 + k * L) (L + k * L)

/-- Total number of particles `N = ∑_{i ∈ Λ_L} |o_i|`. -/
def particleCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, |(x i).occ.val|

/-- Total number of scatterers `S = ∑_{i ∈ Λ_L} |s_i|`. -/
def scattererCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, |(x i).scat.val|

/-- Number of white particles `N_w = ∑_{i ∈ Λ_L} δ_{-1, o_i}`. -/
def whiteCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).occ

/-- Number of black particles `N_b = ∑_{i ∈ Λ_L} δ_{1, o_i}`. -/
def blackCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).occ

/-- Number of active scatterers `S_a = ∑_{i ∈ Λ_L} δ_{-1, s_i}`. -/
def activeCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.negOne (x i).scat

/-- Number of passive scatterers `S_p = ∑_{i ∈ Λ_L} δ_{1, s_i}`. -/
def passiveCount {L r : ℕ} [NeZero L] (x : Config L r) : ℤ :=
  ∑ i : ZMod L, SignOrZero.kronecker SignOrZero.posOne (x i).scat

/-- Macroscopic particle color order parameter `χ(x) = (N_b - N_w) / N`. -/
noncomputable def orderChi {L r : ℕ} [NeZero L] (x : Config L r) : ℝ :=
  ((blackCount x - whiteCount x : ℤ) : ℝ) / (particleCount x : ℝ)

theorem orderChi_def {L r : ℕ} [NeZero L] (x : Config L r) :
    orderChi x = ((blackCount x - whiteCount x : ℤ) : ℝ) / (particleCount x : ℝ) := rfl

/-- Macroscopic scatterer order parameter `Φ(x) = (S_p - S_a) / S`. -/
noncomputable def orderPhi {L r : ℕ} [NeZero L] (x : Config L r) : ℝ :=
  ((passiveCount x - activeCount x : ℤ) : ℝ) / (scattererCount x : ℝ)

theorem orderPhi_def {L r : ℕ} [NeZero L] (x : Config L r) :
    orderPhi x = ((passiveCount x - activeCount x : ℤ) : ℝ) / (scattererCount x : ℝ) := rfl

/-- Local color-reversal indicator `σ_i(x) = 1` if `|o_i| = 1` and `s_i = -1`, else `0`. -/
def reversalIndicator {r : ℕ} (q : SiteState r) : ℤ :=
  if |q.occ.val| = 1 ∧ q.scat = SignOrZero.negOne then 1 else 0

/-- Macroscopic color-reversal observable `Σ(x) = (1 / N) ∑_{i ∈ Λ_L} σ_i(x)`. -/
noncomputable def orderSigma {L r : ℕ} [NeZero L] (x : Config L r) : ℝ :=
  ((∑ i : ZMod L, reversalIndicator (x i) : ℤ) : ℝ) / (particleCount x : ℝ)

theorem orderSigma_def {L r : ℕ} [NeZero L] (x : Config L r) :
    orderSigma x = ((∑ i : ZMod L, reversalIndicator (x i) : ℤ) : ℝ) / (particleCount x : ℝ) := rfl

/-- Full-ring invariant frozen configuration: every site hosts a white particle (`o_i = -1`)
and a passive scatterer (`s_i = +1`). -/
def IsFrozenConfig {L r : ℕ} (x : Config L r) : Prop :=
  ∀ i : ZMod L, (x i).occ = SignOrZero.negOne ∧ (x i).scat = SignOrZero.posOne

@[simp]
theorem isFrozenConfig_iff {L r : ℕ} (x : Config L r) :
    IsFrozenConfig x ↔
      ∀ i : ZMod L, (x i).occ = SignOrZero.negOne ∧ (x i).scat = SignOrZero.posOne :=
  Iff.rfl

/-- Time average of an observable `O : Config L r → ℝ` over `m * L` consecutive steps starting
after transient time `t₀`. -/
noncomputable def periodAverage {L r : ℕ} [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) (t₀ m : ℕ) : ℝ :=
  (1 / ((m * L : ℕ) : ℝ)) *
    ∑ t ∈ Finset.Icc (t₀ + 1) (t₀ + m * L), O (step^[t] x)

theorem periodAverage_def {L r : ℕ} [NeZero r]
    (O : Config L r → ℝ) (x : Config L r) (t₀ m : ℕ) :
    periodAverage O x t₀ m =
      (1 / ((m * L : ℕ) : ℝ)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) (t₀ + m * L), O (step^[t] x) := rfl

/-- A trajectory starting from `x` settles into a *frozen state* (periodic orbit of period `m * L`
after transient `t₀` with asymptotic order parameters `(χ̄, Φ̄, Σ̄) = (-1, 1, 0)`). -/
def IsFrozenOrbit {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) : Prop :=
  ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) ∧
    periodAverage orderChi x t₀ m = -1 ∧
    periodAverage orderPhi x t₀ m = 1 ∧
    periodAverage orderSigma x t₀ m = 0

@[simp]
theorem isFrozenOrbit_iff {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    IsFrozenOrbit x ↔
      ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) ∧
        periodAverage orderChi x t₀ m = -1 ∧
        periodAverage orderPhi x t₀ m = 1 ∧
        periodAverage orderSigma x t₀ m = 0 :=
  Iff.rfl

/-- A trajectory starting from `x` settles into an *oscillating state* (periodic orbit of period
`m * L` after transient `t₀` with strictly positive average color-reversal rate `Σ̄ > 0`). -/
def IsOscillatingOrbit {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) : Prop :=
  ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) ∧
    0 < periodAverage orderSigma x t₀ m

@[simp]
theorem isOscillatingOrbit_iff {L r : ℕ} [NeZero L] [NeZero r] (x : Config L r) :
    IsOscillatingOrbit x ↔
      ∃ t₀ m : ℕ, 0 < m ∧ Function.IsPeriodicPt step (m * L) (step^[t₀] x) ∧
        0 < periodAverage orderSigma x t₀ m :=
  Iff.rfl

/-- Configuration space of the classical (inert-scatterer) Kac ring on `Λ_L = ZMod L`, consisting
of site occupation numbers and fixed scatterer states without internal counters. -/
@[ext]
structure ClassicalKacConfig (L : ℕ) where
  /-- Particle occupation `o_i ∈ {-1, 0, 1}` at each ring site. -/
  occ : ZMod L → SignOrZero
  /-- Time-independent scatterer state `s_i ∈ {-1, 0, 1}` at each ring site. -/
  scat : ZMod L → SignOrZero

/-- Equivalence of `ClassicalKacConfig L` with `(ZMod L → SignOrZero) × (ZMod L → SignOrZero)`. -/
def ClassicalKacConfig.equivProd (L : ℕ) :
    ClassicalKacConfig L ≃ (ZMod L → SignOrZero) × (ZMod L → SignOrZero) where
  toFun y := (y.occ, y.scat)
  invFun p := ⟨p.1, p.2⟩
  left_inv y := by cases y; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

instance (L : ℕ) [NeZero L] : DecidableEq (ClassicalKacConfig L) :=
  Equiv.decidableEq (ClassicalKacConfig.equivProd L)

instance (L : ℕ) [NeZero L] : Fintype (ClassicalKacConfig L) :=
  Fintype.ofEquiv _ (ClassicalKacConfig.equivProd L).symm

/-- One clockwise step of the classical Kac ring model with inert scatterers. -/
def classicalKacStep {L : ℕ} (y : ClassicalKacConfig L) : ClassicalKacConfig L where
  occ i := nextOcc (y.scat i) (y.occ (i - 1))
  scat := y.scat

theorem classicalKacStep_def {L : ℕ} (y : ClassicalKacConfig L) :
    classicalKacStep y = ⟨fun i ↦ nextOcc (y.scat i) (y.occ (i - 1)), y.scat⟩ := by rfl

@[simp]
theorem classicalKacStep_occ {L : ℕ} (y : ClassicalKacConfig L) (i : ZMod L) :
    (classicalKacStep y).occ i = nextOcc (y.scat i) (y.occ (i - 1)) := by rfl

@[simp]
theorem classicalKacStep_scat {L : ℕ} (y : ClassicalKacConfig L) :
    (classicalKacStep y).scat = y.scat := by rfl

/-- Embedding of a classical Kac ring configuration into the GKR phase space `Config L r` with all
local counters initialized to zero. -/
def embedClassicalKac {L : ℕ} (r : ℕ) [NeZero r]
    (y : ClassicalKacConfig L) : Config L r := fun i ↦
  { occ := y.occ i, scat := y.scat i, cnt := ⟨0, NeZero.pos r⟩ }

theorem embedClassicalKac_def {L : ℕ} (r : ℕ) [NeZero r] (y : ClassicalKacConfig L) :
    embedClassicalKac r y = fun i ↦
      { occ := y.occ i, scat := y.scat i, cnt := ⟨0, NeZero.pos r⟩ } := by rfl

@[simp]
theorem embedClassicalKac_occ {L : ℕ} (r : ℕ) [NeZero r]
    (y : ClassicalKacConfig L) (i : ZMod L) :
    (embedClassicalKac r y i).occ = y.occ i := by rfl

@[simp]
theorem embedClassicalKac_scat {L : ℕ} (r : ℕ) [NeZero r]
    (y : ClassicalKacConfig L) (i : ZMod L) :
    (embedClassicalKac r y i).scat = y.scat i := by rfl

@[simp]
theorem embedClassicalKac_cnt_val {L : ℕ} (r : ℕ) [NeZero r]
    (y : ClassicalKacConfig L) (i : ZMod L) :
    (embedClassicalKac r y i).cnt.val = 0 := by rfl

end Papers.arxiv_2510_04104
