module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom-Lukas Breitkopf, Julien Dallot, Antoine
   El-Hayek, Stefan Schmid, "Brief Announcement: Minimizing Energy Solves Relative Majority with
   a Cubic Number of States in Population Protocols", arXiv:2505.02785,
   https://arxiv.org/abs/2505.02785. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Fintype.EquivFin

/-!
# Population Protocols and the `Circles` Protocol

This module formalizes the population protocol model, configurations, weakly fair schedules,
modulo ranges, and the `Circles` protocol for relative majority from Breitkopf, Dallot, El-Hayek,
and Schmid (`arXiv:2505.02785`, Sections 1–2, `main.tex:141-224`).

## Main definitions

* `Papers.arxiv_2505_02785.Interaction`: an ordered pairwise interaction between two distinct
  agents.
* `Papers.arxiv_2505_02785.Schedule`: an infinite interaction schedule (`Cslib.ωSequence`).
* `Papers.arxiv_2505_02785.PopulationProtocol`: a population protocol with input, output, and
  pairwise transition functions.
* `Papers.arxiv_2505_02785.configuration`: the configuration (multiset of states) of a
  population (`main.tex:149-152`).
* `Papers.arxiv_2505_02785.WeaklyFair`: weakly fair interaction schedule (`main.tex:157-159`).
* `Papers.arxiv_2505_02785.modClosedRange`, `Papers.arxiv_2505_02785.modOpenRange`: modulo
  ranges `[x, y]_p` and `(x, y)_p` (`main.tex:188-192`).
* `Papers.arxiv_2505_02785.Braket`, `Papers.arxiv_2505_02785.CirclesState`,
  `Papers.arxiv_2505_02785.braketWeight`, `Papers.arxiv_2505_02785.circlesProtocol`: the
  `Circles` protocol (`main.tex:199-224`).

## Main results

* `Papers.arxiv_2505_02785.card_circlesState`: the `Circles` protocol has state complexity `k ^ 3`
  (`main.tex:165, 206`).
* `Papers.arxiv_2505_02785.circlesTransition_symm`: the `Circles` transition function is symmetric
  in the two interacting agents.
* `Papers.arxiv_2505_02785.diag_out_invariant`: at every time step of a `Circles` execution, any
  agent with equal bra and ket outputs that color.
-/

public section

namespace Papers.arxiv_2505_02785

/-! ### General Population Protocol Model -/

/-- A pairwise interaction between two distinct agents `initiator` and `responder`. -/
@[ext]
structure Interaction (ι : Type*) where
  /-- The first interacting agent. -/
  initiator : ι
  /-- The second interacting agent. -/
  responder : ι
  /-- The two interacting agents are distinct. -/
  ne : initiator ≠ responder

/-- An infinite sequence of pairwise interactions between agents, modeled as a
`Cslib.ωSequence`. -/
abbrev Schedule (ι : Type*) := Cslib.ωSequence (Interaction ι)

/-- A population protocol over input alphabet `Input`, state space `State`, and output alphabet
`Output` (`main.tex:141-147, 202`). -/
@[ext]
structure PopulationProtocol (Input State Output : Type*) where
  /-- Initial state assigned to an agent given its input. -/
  input : Input → State
  /-- Output value read from an agent's state. -/
  output : State → Output
  /-- Pairwise transition function updating the states of two interacting agents. -/
  transition : State → State → State × State

/-- The configuration of a finite population `cfg : ι → State` is the multiset of all agent states
(`main.tex:149-152`, Definition: Configuration). -/
def configuration {ι State : Type*} [Fintype ι] (cfg : ι → State) : Multiset State :=
  Finset.univ.val.map cfg

/-- Cardinality of a configuration equals the number of agents. -/
@[simp]
theorem card_configuration {ι State : Type*} [Fintype ι] (cfg : ι → State) :
    (configuration cfg).card = Fintype.card ι := by
  simp [configuration]

/-- One pairwise interaction step of a population protocol on a population state assignment. -/
def PopulationProtocol.step {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (cfg : ι → State) (e : Interaction ι) :
    ι → State :=
  let res := P.transition (cfg e.initiator) (cfg e.responder)
  Function.update (Function.update cfg e.initiator res.1) e.responder res.2

/-- Value of `step` at the initiator. -/
@[simp]
theorem PopulationProtocol.step_initiator {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (cfg : ι → State) (e : Interaction ι) :
    P.step cfg e e.initiator = (P.transition (cfg e.initiator) (cfg e.responder)).1 := by
  simp [PopulationProtocol.step, e.ne]

/-- Value of `step` at the responder. -/
@[simp]
theorem PopulationProtocol.step_responder {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (cfg : ι → State) (e : Interaction ι) :
    P.step cfg e e.responder = (P.transition (cfg e.initiator) (cfg e.responder)).2 := by
  simp [PopulationProtocol.step]

/-- Value of `step` at any agent not participating in the interaction. -/
theorem PopulationProtocol.step_of_ne {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (cfg : ι → State) (e : Interaction ι)
    {a : ι} (h₁ : a ≠ e.initiator) (h₂ : a ≠ e.responder) :
    P.step cfg e a = cfg a := by
  simp [PopulationProtocol.step, h₁, h₂]

/-- The infinite execution of a population protocol `P` from initial inputs `init` under schedule
`σ`. -/
def PopulationProtocol.run {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (init : ι → Input) (σ : Schedule ι) :
    ℕ → (ι → State)
  | 0 => fun a ↦ P.input (init a)
  | t + 1 => P.step (P.run init σ t) (σ t)

/-- Initial state at time `0` of a population protocol execution. -/
@[simp]
theorem PopulationProtocol.run_zero {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (init : ι → Input) (σ : Schedule ι) (a : ι) :
    P.run init σ 0 a = P.input (init a) := by
  simp [PopulationProtocol.run]

/-- One-step recurrence of a population protocol execution. -/
@[simp]
theorem PopulationProtocol.run_succ {ι Input State Output : Type*} [DecidableEq ι]
    (P : PopulationProtocol Input State Output) (init : ι → Input) (σ : Schedule ι) (t : ℕ) :
    P.run init σ (t + 1) = P.step (P.run init σ t) (σ t) := by
  simp [PopulationProtocol.run]

/-- Two agents `a` and `b` interact at time `t` under schedule `σ` (in either order). -/
def InteractsAt {ι : Type*} (σ : Schedule ι) (a b : ι) (t : ℕ) : Prop :=
  ((σ t).initiator = a ∧ (σ t).responder = b) ∨ ((σ t).initiator = b ∧ (σ t).responder = a)

/-- Characterization of `InteractsAt`. -/
theorem interactsAt_iff {ι : Type*} (σ : Schedule ι) (a b : ι) (t : ℕ) :
    InteractsAt σ a b t ↔
      ((σ t).initiator = a ∧ (σ t).responder = b) ∨
        ((σ t).initiator = b ∧ (σ t).responder = a) :=
  Iff.rfl

/-- `InteractsAt` is symmetric in the two agents. -/
theorem interactsAt_symm {ι : Type*} {σ : Schedule ι} {a b : ι} {t : ℕ} :
    InteractsAt σ a b t ↔ InteractsAt σ b a t :=
  or_comm

/-- A schedule is weakly fair if every pair of distinct agents interacts infinitely often
(`main.tex:157-159`, Definition: Weakly Fair Scheduler). -/
def WeaklyFair {ι : Type*} (σ : Schedule ι) : Prop :=
  ∀ a b : ι, a ≠ b → ∀ T : ℕ, ∃ t ≥ T, InteractsAt σ a b t

/-- Characterization of `WeaklyFair`. -/
theorem weaklyFair_iff {ι : Type*} (σ : Schedule ι) :
    WeaklyFair σ ↔ ∀ a b : ι, a ≠ b → ∀ T : ℕ, ∃ t ≥ T, InteractsAt σ a b t :=
  Iff.rfl

/-- Extract a future interaction time `t ≥ T` between distinct agents `a` and `b` from weak
fairness. -/
theorem WeaklyFair.exists_interaction {ι : Type*} {σ : Schedule ι} (hfair : WeaklyFair σ)
    {a b : ι} (hab : a ≠ b) (T : ℕ) : ∃ t ≥ T, InteractsAt σ a b t :=
  hfair a b hab T

/-- Ordered weak fairness: every ordered pair of distinct agents is scheduled infinitely often. -/
def OrderedWeaklyFair {ι : Type*} (σ : Schedule ι) : Prop :=
  ∀ a b : ι, a ≠ b → ∀ T : ℕ, ∃ t ≥ T, (σ t).initiator = a ∧ (σ t).responder = b

/-- Ordered weak fairness implies weak fairness. -/
theorem weaklyFair_of_ordered {ι : Type*} {σ : Schedule ι} (h : OrderedWeaklyFair σ) :
    WeaklyFair σ := by
  intro a b hab T
  obtain ⟨t, ht, h₁, h₂⟩ := h a b hab T
  exact ⟨t, ht, Or.inl ⟨h₁, h₂⟩⟩

/-- A population protocol is symmetric if swapping the two interacting agents swaps their updated
states. -/
def PopulationProtocol.IsSymmetric {Input State Output : Type*}
    (P : PopulationProtocol Input State Output) : Prop :=
  ∀ s₁ s₂ : State, P.transition s₂ s₁ = (P.transition s₁ s₂).swap

/-- For a symmetric protocol, reversing the order of an interaction yields the same next state
assignment. -/
theorem PopulationProtocol.step_symm {ι Input State Output : Type*} [DecidableEq ι]
    {P : PopulationProtocol Input State Output} (hsym : P.IsSymmetric)
    (cfg : ι → State) (e : Interaction ι) :
    P.step cfg ⟨e.responder, e.initiator, e.ne.symm⟩ = P.step cfg e := by
  funext a
  by_cases ha₁ : a = e.initiator
  · subst ha₁
    rw [PopulationProtocol.step_initiator]
    have hstep : P.step cfg ⟨e.responder, e.initiator, e.ne.symm⟩ e.initiator =
        (P.transition (cfg e.responder) (cfg e.initiator)).2 :=
      PopulationProtocol.step_responder P cfg ⟨e.responder, e.initiator, e.ne.symm⟩
    rw [hstep, hsym]
    rfl
  · by_cases ha₂ : a = e.responder
    · subst ha₂
      rw [PopulationProtocol.step_responder]
      have hstep : P.step cfg ⟨e.responder, e.initiator, e.ne.symm⟩ e.responder =
          (P.transition (cfg e.responder) (cfg e.initiator)).1 :=
        PopulationProtocol.step_initiator P cfg ⟨e.responder, e.initiator, e.ne.symm⟩
      rw [hstep, hsym]
      rfl
    · rw [PopulationProtocol.step_of_ne P cfg ⟨e.responder, e.initiator, e.ne.symm⟩ ha₂ ha₁,
        PopulationProtocol.step_of_ne P cfg e ha₁ ha₂]

/-! ### Modulo Ranges (`main.tex:188-192`) -/

/-- Forward modular distance `(y - x) mod p` in `ℕ` for `p > 0` (`main.tex:179-180, 190`). -/
def modDist (x y p : ℕ) : ℕ :=
  if p = 0 then 0 else (p - x % p + y % p) % p

/-- Closed modulo range `[x, y]_p` (`main.tex:190`). -/
def modClosedRange (x y p : ℕ) : Finset ℕ :=
  if p = 0 then ∅
  else (Finset.range (modDist x y p + 1)).image (fun t ↦ (x + t) % p)

/-- Open modulo range `(x, y)_p` (`main.tex:190`). -/
def modOpenRange (x y p : ℕ) : Finset ℕ :=
  if p = 0 then ∅
  else (Finset.range (modDist x y p - 1)).image (fun t ↦ (x + (t + 1)) % p)

/-- Value of `modDist` when `p ≠ 0`. -/
theorem modDist_of_ne_zero {x y p : ℕ} (hp : p ≠ 0) :
    modDist x y p = (p - x % p + y % p) % p := by
  simp [modDist, hp]

/-- Membership characterization for `modOpenRange x y p`. -/
theorem mem_modOpenRange_iff {x y p z : ℕ} :
    z ∈ modOpenRange x y p ↔
      p ≠ 0 ∧ ∃ t : ℕ, 1 ≤ t ∧ t < modDist x y p ∧ (x + t) % p = z := by
  unfold modOpenRange
  split_ifs with hp
  · simp [hp]
  · simp only [hp, ne_eq, not_false_eq_true, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t + 1, by omega, by omega, rfl⟩
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨t - 1, by omega, ?_⟩
      have h : t - 1 + 1 = t := by omega
      rw [h]

/-- Paper example: `[2, 7]_10 = {2, 3, 4, 5, 6, 7}` (`main.tex:191`). -/
theorem modClosedRange_example : modClosedRange 2 7 10 = {2, 3, 4, 5, 6, 7} := by
  decide

/-- Paper example: `(8, 3)_10 = {9, 0, 1, 2}` (`main.tex:191`). -/
theorem modOpenRange_example : modOpenRange 8 3 10 = {9, 0, 1, 2} := by
  decide

/-- For elements of `Fin k`, `modDist x.val y.val k` agrees with `(y - x).val`. -/
theorem modDist_fin_eq {k : ℕ} (x y : Fin k) :
    modDist x.val y.val k = (y - x).val := by
  have hk : k ≠ 0 := by rintro rfl; exact Fin.elim0 x
  simp only [modDist, hk, ↓reduceIte, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Fin.val_sub]

/-- Helper expressing `(y - x).val` in `Fin k` when `x ≤ y`. -/
theorem fin_val_sub_of_le {k : ℕ} {x y : Fin k} (hxy : x ≤ y) :
    (y - x).val = y.val - x.val := by
  have := x.isLt; have := y.isLt; have : x.val ≤ y.val := hxy
  rw [Fin.val_sub]
  have h1 : k - x.val + y.val = (y.val - x.val) + k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Helper expressing `(y - x).val` in `Fin k` when `y < x`. -/
theorem fin_val_sub_of_gt {k : ℕ} {x y : Fin k} (hyx : y < x) :
    (y - x).val = k - x.val + y.val := by
  have := x.isLt; have := y.isLt; have : y.val < x.val := hyx
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

/-- Membership in `modOpenRange x.val y.val k` for `x y z : Fin k` is equivalent to
`0 < (z - x).val` and `(z - x).val < (y - x).val`. -/
theorem mem_modOpenRange_fin_iff {k : ℕ} (x y z : Fin k) :
    z.val ∈ modOpenRange x.val y.val k ↔
      0 < (z - x).val ∧ (z - x).val < (y - x).val := by
  have hk0 : k ≠ 0 := by rintro rfl; exact Fin.elim0 x
  simp only [modOpenRange, hk0, ↓reduceIte, modDist_fin_eq, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, hzt⟩
    have ht1 : t + 1 < (y - x).val := by omega
    have htk : t + 1 < k := lt_trans ht1 (y - x).isLt
    have hzx : (z - x).val = t + 1 := by
      rw [Fin.val_sub, ← hzt]
      have h1 : (k - x.val + (x.val + (t + 1)) % k) % k =
          (k - x.val + (x.val + (t + 1))) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : k - x.val + (x.val + (t + 1)) = (t + 1) + k := by have := x.isLt; omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt htk]
    rw [hzx]
    omega
  · rintro ⟨h0, hlt⟩
    refine ⟨(z - x).val - 1, by omega, ?_⟩
    have hsub : (z - x).val - 1 + 1 = (z - x).val := by omega
    rw [hsub, Fin.val_sub]
    have h1 : (x.val + (k - x.val + z.val) % k) % k =
        (x.val + (k - x.val + z.val)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + (k - x.val + z.val) = z.val + k := by have := x.isLt; omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]

/-- If `x < y` in `Fin k`, then `z ∈ (x, y)_k` iff `x < z ∧ z < y`. -/
theorem mem_modOpenRange_fin_of_lt {k : ℕ} {x y z : Fin k} (hxy : x < y) :
    z.val ∈ modOpenRange x.val y.val k ↔ x < z ∧ z < y := by
  rw [mem_modOpenRange_fin_iff, fin_val_sub_of_le (le_of_lt hxy)]
  have := x.isLt; have := y.isLt; have := z.isLt
  have : x.val < y.val := hxy
  by_cases hxz : x ≤ z
  · rw [fin_val_sub_of_le hxz]
    have : x.val ≤ z.val := hxz
    change 0 < z.val - x.val ∧ z.val - x.val < y.val - x.val ↔ x.val < z.val ∧ z.val < y.val
    omega
  · have hzx : z < x := lt_of_not_ge hxz
    rw [fin_val_sub_of_gt hzx]
    have : z.val < x.val := hzx
    change 0 < k - x.val + z.val ∧ k - x.val + z.val < y.val - x.val ↔
      x.val < z.val ∧ z.val < y.val
    omega

/-- If `y < x` in `Fin k`, then `z ∈ (x, y)_k` iff `x < z ∨ z < y`. -/
theorem mem_modOpenRange_fin_of_gt {k : ℕ} {x y z : Fin k} (hyx : y < x) :
    z.val ∈ modOpenRange x.val y.val k ↔ x < z ∨ z < y := by
  rw [mem_modOpenRange_fin_iff, fin_val_sub_of_gt hyx]
  have := x.isLt; have := y.isLt; have := z.isLt
  have : y.val < x.val := hyx
  by_cases hxz : x ≤ z
  · rw [fin_val_sub_of_le hxz]
    have : x.val ≤ z.val := hxz
    change 0 < z.val - x.val ∧ z.val - x.val < k - x.val + y.val ↔
      x.val < z.val ∨ z.val < y.val
    omega
  · have hzx : z < x := lt_of_not_ge hxz
    rw [fin_val_sub_of_gt hzx]
    have : z.val < x.val := hzx
    change 0 < k - x.val + z.val ∧ k - x.val + z.val < k - x.val + y.val ↔
      x.val < z.val ∨ z.val < y.val
    omega

/-! ### The `Circles` Protocol (`main.tex:199-224`) -/

/-- A bra-ket pair `⟨bra|ket⟩` of colors in `Fin k` (`main.tex:194-197`). -/
@[ext]
structure Braket (k : ℕ) where
  /-- The bra color `i`. -/
  bra : Fin k
  /-- The ket color `j`. -/
  ket : Fin k
  deriving DecidableEq

/-- A state `(bra, ket, out) ∈ [0, k-1]^3` of an agent in the `Circles` protocol
(`main.tex:206-207`). -/
@[ext]
structure CirclesState (k : ℕ) where
  /-- The bra color `i`. -/
  bra : Fin k
  /-- The ket color `j`. -/
  ket : Fin k
  /-- The current output estimate `o`. -/
  out : Fin k
  deriving DecidableEq

/-- The bra-ket pair stored in a `CirclesState`. -/
def CirclesState.braket {k : ℕ} (s : CirclesState k) : Braket k :=
  ⟨s.bra, s.ket⟩

/-- The bra component of `s.braket` is `s.bra`. -/
@[simp]
theorem CirclesState.braket_bra {k : ℕ} (s : CirclesState k) : s.braket.bra = s.bra := by
  simp [CirclesState.braket]

/-- The ket component of `s.braket` is `s.ket`. -/
@[simp]
theorem CirclesState.braket_ket {k : ℕ} (s : CirclesState k) : s.braket.ket = s.ket := by
  simp [CirclesState.braket]

/-- Bra-ket projection of an explicitly constructed `CirclesState`. -/
@[simp]
theorem CirclesState.braket_mk {k : ℕ} (i j o : Fin k) :
    (CirclesState.mk i j o).braket = ⟨i, j⟩ := by
  simp [CirclesState.braket]

/-- The multiset of bra-kets of all agents in a `Circles` population state assignment. -/
def braketConfiguration {ι : Type*} [Fintype ι] {k : ℕ}
    (cfg : ι → CirclesState k) : Multiset (Braket k) :=
  (configuration cfg).map CirclesState.braket

/-- `braketConfiguration` maps `CirclesState.braket` over `Finset.univ.val`. -/
theorem braketConfiguration_eq_map {ι : Type*} [Fintype ι] {k : ℕ}
    (cfg : ι → CirclesState k) :
    braketConfiguration cfg = Finset.univ.val.map (fun a ↦ (cfg a).braket) := by
  simp [braketConfiguration, configuration, Multiset.map_map]

/-- Cardinality of `braketConfiguration` equals the number of agents. -/
@[simp]
theorem card_braketConfiguration {ι : Type*} [Fintype ι] {k : ℕ}
    (cfg : ι → CirclesState k) :
    (braketConfiguration cfg).card = Fintype.card ι := by
  simp [braketConfiguration]

/-- Membership in `braketConfiguration` corresponds to an agent holding that bra-ket. -/
theorem mem_braketConfiguration_iff {ι : Type*} [Fintype ι] {k : ℕ}
    {cfg : ι → CirclesState k} {bk : Braket k} :
    bk ∈ braketConfiguration cfg ↔ ∃ a : ι, (cfg a).braket = bk := by
  simp [braketConfiguration_eq_map]

/-- Equivalence between `CirclesState k` and `Fin k × Fin k × Fin k`. -/
def circlesStateEquiv (k : ℕ) : CirclesState k ≃ Fin k × Fin k × Fin k where
  toFun s := (s.bra, s.ket, s.out)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CirclesState k` is finite. -/
instance instFintypeCirclesState (k : ℕ) : Fintype (CirclesState k) :=
  Fintype.ofEquiv (Fin k × Fin k × Fin k) (circlesStateEquiv k).symm

/-- State complexity of `Circles`: the state space has size `k ^ 3` (`main.tex:165, 206`). -/
theorem card_circlesState (k : ℕ) : Fintype.card (CirclesState k) = k ^ 3 := by
  rw [Fintype.card_congr (circlesStateEquiv k)]
  simp [Fintype.card_prod, pow_succ, mul_assoc]

/-- Weight `w(⟨i|j⟩)` of a bra-ket pair (`main.tex:210-217`): `k` if `i = j`, and
`(j - i) mod k` otherwise. -/
def braketWeight {k : ℕ} (bk : Braket k) : ℕ :=
  if bk.bra = bk.ket then k else (bk.ket - bk.bra).val

/-- Weight of a diagonal bra-ket `⟨i|i⟩` is `k`. -/
@[simp]
theorem braketWeight_diag {k : ℕ} (i : Fin k) : braketWeight ⟨i, i⟩ = k := by
  simp [braketWeight]

/-- Weight of a non-diagonal bra-ket `⟨i|j⟩` is `(j - i).val`. -/
theorem braketWeight_of_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    braketWeight ⟨i, j⟩ = (j - i).val := by
  simp [braketWeight, h]

/-- Every bra-ket weight is strictly positive. -/
theorem braketWeight_pos {k : ℕ} (bk : Braket k) : 0 < braketWeight bk := by
  rcases bk with ⟨i, j⟩
  by_cases h : i = j
  · subst h
    simp only [braketWeight_diag]
    exact Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  · rw [braketWeight_of_ne h]
    by_cases hij : i ≤ j
    · rw [fin_val_sub_of_le hij]
      have : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
      have : i.val ≤ j.val := hij
      omega
    · have hji : j < i := lt_of_not_ge hij
      rw [fin_val_sub_of_gt hji]
      have := i.isLt
      omega

/-- Every bra-ket weight is at most `k`. -/
theorem braketWeight_le {k : ℕ} (bk : Braket k) : braketWeight bk ≤ k := by
  rcases bk with ⟨i, j⟩
  by_cases h : i = j
  · simp [braketWeight, h]
  · simp only [braketWeight, h, ↓reduceIte]
    exact le_of_lt (j - i).isLt

/-- A bra-ket has weight strictly less than `k` iff its bra and ket are distinct. -/
theorem braketWeight_lt_iff {k : ℕ} (bk : Braket k) :
    braketWeight bk < k ↔ bk.bra ≠ bk.ket := by
  rcases bk with ⟨i, j⟩
  by_cases h : i = j
  · simp [braketWeight, h]
  · simp [braketWeight, h, (j - i).isLt]

/-- A bra-ket has weight equal to `k` iff its bra and ket are equal. -/
theorem braketWeight_eq_iff {k : ℕ} (bk : Braket k) :
    braketWeight bk = k ↔ bk.bra = bk.ket := by
  rcases bk with ⟨i, j⟩
  by_cases h : i = j
  · simp [braketWeight, h]
  · simp only [braketWeight, h, ↓reduceIte, iff_false]
    exact ne_of_lt (j - i).isLt

/-- Condition for two bra-kets to exchange kets in Step 1 of `Circles` (`main.tex:221`):
exchanging kets strictly decreases the minimum of their two weights. -/
def shouldSwapBraket {k : ℕ} (b₁ b₂ : Braket k) : Prop :=
  min (braketWeight ⟨b₁.bra, b₂.ket⟩) (braketWeight ⟨b₂.bra, b₁.ket⟩) <
    min (braketWeight b₁) (braketWeight b₂)

/-- Characterization of `shouldSwapBraket`. -/
theorem shouldSwapBraket_iff {k : ℕ} (b₁ b₂ : Braket k) :
    shouldSwapBraket b₁ b₂ ↔
      min (braketWeight ⟨b₁.bra, b₂.ket⟩) (braketWeight ⟨b₂.bra, b₁.ket⟩) <
        min (braketWeight b₁) (braketWeight b₂) :=
  Iff.rfl

instance instDecidableShouldSwapBraket {k : ℕ} (b₁ b₂ : Braket k) :
    Decidable (shouldSwapBraket b₁ b₂) :=
  decidable_of_iff _ (shouldSwapBraket_iff b₁ b₂).symm

/-- `shouldSwapBraket` is symmetric in its two arguments. -/
theorem shouldSwapBraket_symm {k : ℕ} (b₁ b₂ : Braket k) :
    shouldSwapBraket b₂ b₁ ↔ shouldSwapBraket b₁ b₂ := by
  simp only [shouldSwapBraket, min_comm]

/-- If `shouldSwapBraket b₁ b₂` holds, then `b₁.ket ≠ b₂.ket`. -/
theorem ket_ne_of_shouldSwapBraket {k : ℕ} {b₁ b₂ : Braket k} (h : shouldSwapBraket b₁ b₂) :
    b₁.ket ≠ b₂.ket := by
  rcases b₁ with ⟨i₁, j₁⟩
  rcases b₂ with ⟨i₂, j₂⟩
  intro heq
  dsimp only at heq
  subst heq
  exact lt_irrefl _ h

/-- If two agents have distinct diagonal bra-kets `⟨i|i⟩` and `⟨j|j⟩`, they strictly decrease
their minimum weight by exchanging kets. -/
theorem shouldSwapBraket_diag_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    shouldSwapBraket ⟨i, i⟩ ⟨j, j⟩ := by
  unfold shouldSwapBraket
  simp only [braketWeight_diag, min_self]
  exact lt_of_le_of_lt (min_le_left _ _) ((braketWeight_lt_iff ⟨i, j⟩).mpr hij)

/-- Step 1 of `Circles`: exchange kets iff `shouldSwapBraket` holds (`main.tex:221`). -/
def stepOneBrakets {k : ℕ} (b₁ b₂ : Braket k) : Braket k × Braket k :=
  if shouldSwapBraket b₁ b₂ then (⟨b₁.bra, b₂.ket⟩, ⟨b₂.bra, b₁.ket⟩) else (b₁, b₂)

/-- `stepOneBrakets` when a ket exchange occurs. -/
theorem stepOneBrakets_of_shouldSwap {k : ℕ} {b₁ b₂ : Braket k} (h : shouldSwapBraket b₁ b₂) :
    stepOneBrakets b₁ b₂ = (⟨b₁.bra, b₂.ket⟩, ⟨b₂.bra, b₁.ket⟩) := by
  simp [stepOneBrakets, h]

/-- `stepOneBrakets` when no ket exchange occurs. -/
theorem stepOneBrakets_of_not_shouldSwap {k : ℕ} {b₁ b₂ : Braket k}
    (h : ¬ shouldSwapBraket b₁ b₂) :
    stepOneBrakets b₁ b₂ = (b₁, b₂) := by
  simp [stepOneBrakets, h]

/-- `stepOneBrakets` preserves the first bra. -/
@[simp]
theorem stepOneBrakets_fst_bra {k : ℕ} (b₁ b₂ : Braket k) :
    (stepOneBrakets b₁ b₂).1.bra = b₁.bra := by
  unfold stepOneBrakets
  split_ifs <;> rfl

/-- `stepOneBrakets` preserves the second bra. -/
@[simp]
theorem stepOneBrakets_snd_bra {k : ℕ} (b₁ b₂ : Braket k) :
    (stepOneBrakets b₁ b₂).2.bra = b₂.bra := by
  unfold stepOneBrakets
  split_ifs <;> rfl

/-- After Step 1 of `Circles`, it is impossible for both resulting bra-kets to be diagonal with
distinct colors. This guarantees that Step 2 (`main.tex:222`) is unambiguous and symmetric. -/
theorem stepOneBrakets_diag_eq {k : ℕ} {b₁ b₂ : Braket k}
    (h₁ : (stepOneBrakets b₁ b₂).1.bra = (stepOneBrakets b₁ b₂).1.ket)
    (h₂ : (stepOneBrakets b₁ b₂).2.bra = (stepOneBrakets b₁ b₂).2.ket) :
    (stepOneBrakets b₁ b₂).1.bra = (stepOneBrakets b₁ b₂).2.bra := by
  unfold stepOneBrakets at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢ with hswap
  · exfalso
    unfold shouldSwapBraket at hswap
    have hw₁ : braketWeight ⟨b₁.bra, b₂.ket⟩ = k := (braketWeight_eq_iff _).mpr h₁
    have hw₂ : braketWeight ⟨b₂.bra, b₁.ket⟩ = k := (braketWeight_eq_iff _).mpr h₂
    rw [hw₁, hw₂, min_self] at hswap
    have hle : min (braketWeight b₁) (braketWeight b₂) ≤ k :=
      le_trans (min_le_left _ _) (braketWeight_le b₁)
    omega
  · by_contra hne
    rcases b₁ with ⟨i₁, j₁⟩
    rcases b₂ with ⟨i₂, j₂⟩
    dsimp only at h₁ h₂ hne
    subst h₁; subst h₂
    exact hswap (shouldSwapBraket_diag_of_ne hne)

/-- Pairwise transition function of the `Circles` protocol (`main.tex:219-223`). -/
def circlesTransition {k : ℕ} (s₁ s₂ : CirclesState k) : CirclesState k × CirclesState k :=
  let b := stepOneBrakets s₁.braket s₂.braket
  let b₁ := b.1
  let b₂ := b.2
  if b₁.bra = b₁.ket then
    (⟨b₁.bra, b₁.ket, b₁.bra⟩, ⟨b₂.bra, b₂.ket, b₁.bra⟩)
  else if b₂.bra = b₂.ket then
    (⟨b₁.bra, b₁.ket, b₂.bra⟩, ⟨b₂.bra, b₂.ket, b₂.bra⟩)
  else
    (⟨b₁.bra, b₁.ket, s₁.out⟩, ⟨b₂.bra, b₂.ket, s₂.out⟩)

/-- The `Circles` population protocol for `k` colors (`main.tex:199-224`). -/
def circlesProtocol (k : ℕ) : PopulationProtocol (Fin k) (CirclesState k) (Fin k) where
  input i := ⟨i, i, i⟩
  output s := s.out
  transition := circlesTransition

/-- Input function of `circlesProtocol`. -/
@[simp]
theorem circlesProtocol_input (k : ℕ) (i : Fin k) :
    (circlesProtocol k).input i = ⟨i, i, i⟩ := by
  simp [circlesProtocol]

/-- Output function of `circlesProtocol`. -/
@[simp]
theorem circlesProtocol_output (k : ℕ) (s : CirclesState k) :
    (circlesProtocol k).output s = s.out := by
  simp [circlesProtocol]

/-- Transition function of `circlesProtocol`. -/
@[simp]
theorem circlesProtocol_transition (k : ℕ) (s₁ s₂ : CirclesState k) :
    (circlesProtocol k).transition s₁ s₂ = circlesTransition s₁ s₂ := by
  simp [circlesProtocol]

/-- The `Circles` transition preserves the first agent's bra. -/
@[simp]
theorem circlesTransition_bra_fst {k : ℕ} (s₁ s₂ : CirclesState k) :
    (circlesTransition s₁ s₂).1.bra = s₁.bra := by
  unfold circlesTransition
  dsimp only
  split_ifs <;> exact stepOneBrakets_fst_bra s₁.braket s₂.braket

/-- The `Circles` transition preserves the second agent's bra. -/
@[simp]
theorem circlesTransition_bra_snd {k : ℕ} (s₁ s₂ : CirclesState k) :
    (circlesTransition s₁ s₂).2.bra = s₂.bra := by
  unfold circlesTransition
  dsimp only
  split_ifs <;> exact stepOneBrakets_snd_bra s₁.braket s₂.braket

/-- The bra-kets produced by `circlesTransition` are exactly `stepOneBrakets`. -/
theorem circlesTransition_brakets {k : ℕ} (s₁ s₂ : CirclesState k) :
    ((circlesTransition s₁ s₂).1.braket, (circlesTransition s₁ s₂).2.braket) =
      stepOneBrakets s₁.braket s₂.braket := by
  unfold circlesTransition
  dsimp only
  split_ifs <;> rfl

/-- Symmetry of `stepOneBrakets`. -/
theorem stepOneBrakets_symm {k : ℕ} (b₁ b₂ : Braket k) :
    stepOneBrakets b₂ b₁ = (stepOneBrakets b₁ b₂).swap := by
  unfold stepOneBrakets
  by_cases h : shouldSwapBraket b₁ b₂
  · simp [h, (shouldSwapBraket_symm b₁ b₂).mpr h]
  · simp [h, mt (shouldSwapBraket_symm b₁ b₂).mp h]

/-- The `Circles` transition function is symmetric in the two interacting agents. -/
theorem circlesTransition_symm {k : ℕ} (s₁ s₂ : CirclesState k) :
    circlesTransition s₂ s₁ = (circlesTransition s₁ s₂).swap := by
  unfold circlesTransition
  have hsym : stepOneBrakets s₂.braket s₁.braket = (stepOneBrakets s₁.braket s₂.braket).swap :=
    stepOneBrakets_symm s₁.braket s₂.braket
  rw [hsym]
  dsimp only [Prod.swap]
  split_ifs with h₂ h₁ h₁'
  · have heq := stepOneBrakets_diag_eq h₁ h₂
    simp only [stepOneBrakets_fst_bra, stepOneBrakets_snd_bra, CirclesState.braket_bra] at heq
    simp [heq]
  · rfl
  · rfl
  · rfl

/-- `circlesProtocol k` is a symmetric population protocol. -/
theorem circlesProtocol_isSymmetric (k : ℕ) : (circlesProtocol k).IsSymmetric :=
  circlesTransition_symm

/-- The `Circles` transition preserves the multiset of the two interacting agents' kets. -/
theorem circlesTransition_kets_multiset {k : ℕ} (s₁ s₂ : CirclesState k) :
    ({(circlesTransition s₁ s₂).1.ket, (circlesTransition s₁ s₂).2.ket} : Multiset (Fin k)) =
      {s₁.ket, s₂.ket} := by
  have hbr := circlesTransition_brakets s₁ s₂
  have h₁ : (circlesTransition s₁ s₂).1.ket = (stepOneBrakets s₁.braket s₂.braket).1.ket :=
    congrArg (fun p ↦ p.1.ket) hbr
  have h₂ : (circlesTransition s₁ s₂).2.ket = (stepOneBrakets s₁.braket s₂.braket).2.ket :=
    congrArg (fun p ↦ p.2.ket) hbr
  rw [h₁, h₂]
  by_cases hswap : shouldSwapBraket s₁.braket s₂.braket
  · rw [stepOneBrakets_of_shouldSwap hswap]
    simp only [CirclesState.braket_ket]
    exact Multiset.pair_comm s₂.ket s₁.ket
  · rw [stepOneBrakets_of_not_shouldSwap hswap]
    simp

/-- When no ket exchange occurs and the first agent has diagonal bra-ket `⟨i|i⟩`, both agents
update their output to `i` (`main.tex:222`). -/
theorem circlesTransition_out_of_diag_fst {k : ℕ} {s₁ s₂ : CirclesState k}
    (hno : ¬ shouldSwapBraket s₁.braket s₂.braket) (h₁ : s₁.bra = s₁.ket) :
    (circlesTransition s₁ s₂).1.out = s₁.bra ∧ (circlesTransition s₁ s₂).2.out = s₁.bra := by
  unfold circlesTransition
  rw [stepOneBrakets_of_not_shouldSwap hno]
  simp [h₁]

/-- When no ket exchange occurs and the second agent has diagonal bra-ket `⟨i|i⟩`, both agents
update their output to `i` (`main.tex:222`). -/
theorem circlesTransition_out_of_diag_snd {k : ℕ} {s₁ s₂ : CirclesState k}
    (hno : ¬ shouldSwapBraket s₁.braket s₂.braket) (h₂ : s₂.bra = s₂.ket) :
    (circlesTransition s₁ s₂).1.out = s₂.bra ∧ (circlesTransition s₁ s₂).2.out = s₂.bra := by
  have hsym := circlesTransition_symm s₁ s₂
  have hno' : ¬ shouldSwapBraket s₂.braket s₁.braket :=
    mt (shouldSwapBraket_symm s₁.braket s₂.braket).mp hno
  have h := circlesTransition_out_of_diag_fst hno' h₂
  rw [hsym] at h
  exact ⟨h.2, h.1⟩

/-- When no ket exchange occurs and any diagonal bra-ket among the two interacting agents has color
`μ`, an agent already outputting `μ` continues to output `μ`. -/
theorem circlesTransition_out_preserved {k : ℕ} {s₁ s₂ : CirclesState k} {μ : Fin k}
    (hno : ¬ shouldSwapBraket s₁.braket s₂.braket)
    (h₁ : s₁.bra = s₁.ket → s₁.bra = μ) (h₂ : s₂.bra = s₂.ket → s₂.bra = μ) :
    (s₁.out = μ → (circlesTransition s₁ s₂).1.out = μ) ∧
      (s₂.out = μ → (circlesTransition s₁ s₂).2.out = μ) := by
  unfold circlesTransition
  rw [stepOneBrakets_of_not_shouldSwap hno]
  dsimp only [CirclesState.braket_bra, CirclesState.braket_ket]
  split_ifs with hd₁ hd₂
  · exact ⟨fun _ ↦ h₁ hd₁, fun _ ↦ h₁ hd₁⟩
  · exact ⟨fun _ ↦ h₂ hd₂, fun _ ↦ h₂ hd₂⟩
  · exact ⟨id, id⟩

/-- When after Step 1 neither bra-ket is diagonal, both agents keep their previous outputs
(`main.tex:222`). -/
theorem circlesTransition_out_of_non_diag {k : ℕ} {s₁ s₂ : CirclesState k}
    (h₁ : (stepOneBrakets s₁.braket s₂.braket).1.bra ≠ (stepOneBrakets s₁.braket s₂.braket).1.ket)
    (h₂ : (stepOneBrakets s₁.braket s₂.braket).2.bra ≠ (stepOneBrakets s₁.braket s₂.braket).2.ket) :
    (circlesTransition s₁ s₂).1.out = s₁.out ∧ (circlesTransition s₁ s₂).2.out = s₂.out := by
  unfold circlesTransition
  dsimp only
  rw [ite_eq_right h₁, ite_eq_right h₂]
  exact ⟨rfl, rfl⟩

/-- Predicate indicating that a ket exchange occurs at step `t` of a `Circles` run. -/
def ketExchangeAt {ι : Type*} [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) : Prop :=
  let cfg := (circlesProtocol k).run init σ t
  shouldSwapBraket (cfg (σ t).initiator).braket (cfg (σ t).responder).braket

/-- Characterization of `ketExchangeAt`. -/
theorem ketExchangeAt_iff {ι : Type*} [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) :
    ketExchangeAt init σ t ↔
      shouldSwapBraket (((circlesProtocol k).run init σ t) (σ t).initiator).braket
        (((circlesProtocol k).run init σ t) (σ t).responder).braket :=
  Iff.rfl

/-- If no ket exchange occurs at step `t`, every agent keeps the same bra-ket at step `t + 1`. -/
theorem braket_eq_of_not_ketExchangeAt {ι : Type*} [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} {t : ℕ}
    (hno : ¬ ketExchangeAt init σ t) (a : ι) :
    ((circlesProtocol k).run init σ (t + 1) a).braket =
      ((circlesProtocol k).run init σ t a).braket := by
  rw [PopulationProtocol.run_succ]
  set cfg := (circlesProtocol k).run init σ t
  set e := σ t
  have hbr := circlesTransition_brakets (cfg e.initiator) (cfg e.responder)
  unfold ketExchangeAt at hno
  change ¬ shouldSwapBraket (cfg e.initiator).braket (cfg e.responder).braket at hno
  have hstep1 : stepOneBrakets (cfg e.initiator).braket (cfg e.responder).braket =
      ((cfg e.initiator).braket, (cfg e.responder).braket) := by
    simp [stepOneBrakets, hno]
  rw [hstep1] at hbr
  by_cases ha₁ : a = e.initiator
  · subst ha₁
    rw [PopulationProtocol.step_initiator]
    exact congrArg Prod.fst hbr
  · by_cases ha₂ : a = e.responder
    · subst ha₂
      rw [PopulationProtocol.step_responder]
      exact congrArg Prod.snd hbr
    · rw [PopulationProtocol.step_of_ne _ _ _ ha₁ ha₂]

/-- At every time `t`, if an agent's bra equals its ket, then its output equals its bra. -/
theorem diag_out_invariant {ι : Type*} [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) (a : ι) :
    ((circlesProtocol k).run init σ t a).bra = ((circlesProtocol k).run init σ t a).ket →
      ((circlesProtocol k).run init σ t a).out = ((circlesProtocol k).run init σ t a).bra := by
  induction t generalizing a with
  | zero =>
    intro _
    rfl
  | succ t ih =>
    rw [PopulationProtocol.run_succ]
    set cfg := (circlesProtocol k).run init σ t
    set e := σ t
    by_cases ha₁ : a = e.initiator
    · subst ha₁
      rw [PopulationProtocol.step_initiator]
      change (circlesTransition (cfg e.initiator) (cfg e.responder)).1.bra =
          (circlesTransition (cfg e.initiator) (cfg e.responder)).1.ket →
        (circlesTransition (cfg e.initiator) (cfg e.responder)).1.out =
          (circlesTransition (cfg e.initiator) (cfg e.responder)).1.bra
      unfold circlesTransition
      dsimp only
      split_ifs with h₁ h₂
      · intro _; rfl
      · intro hc; exact absurd hc h₁
      · intro hc; exact absurd hc h₁
    · by_cases ha₂ : a = e.responder
      · subst ha₂
        rw [PopulationProtocol.step_responder]
        change (circlesTransition (cfg e.initiator) (cfg e.responder)).2.bra =
            (circlesTransition (cfg e.initiator) (cfg e.responder)).2.ket →
          (circlesTransition (cfg e.initiator) (cfg e.responder)).2.out =
            (circlesTransition (cfg e.initiator) (cfg e.responder)).2.bra
        unfold circlesTransition
        dsimp only
        split_ifs with h₁ h₂
        · intro h₂'
          exact stepOneBrakets_diag_eq h₁ h₂'
        · intro _; rfl
        · intro hc; exact absurd hc h₂
      · rw [PopulationProtocol.step_of_ne _ _ _ ha₁ ha₂]
        exact ih a

end Papers.arxiv_2505_02785
