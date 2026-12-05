module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Computation as a
   Game", arXiv:2511.00058, https://arxiv.org/abs/2511.00058. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.Payoff
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.SaddlePoint
public import Mathlib.Order.ScottContinuity
public import Papers.arxiv_2511_00058.Defs

import CslibFrontier.Computability.Complexity.Problems.Halting
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Domain-Theoretic and Game-Theoretic Reformulation of Complexity Classes (`arXiv:2511.00058`, §2)

This module formalizes Section 2 (`main.tex:42-108`) of Paul Alexander Bilokon,
*"Computation as a Game"* (`arXiv:2511.00058`), under standard Lean axioms:

* **§2.1 (`main.tex:44-53`)**: Domain-theoretic computations as continuous endomaps on pointed
  `OmegaCompletePartialOrder` / `ScottContinuous` domains (`scottContinuous_sSup_eq`), stagewise
  Kleene approximations `f^[n] ⊥`, and convergence to the least fixed point `kleeneFixedPoint f`.
* **§2.2 (`main.tex:54-79`, Definition 2.1)**: Two-player zero-sum computation games
  `G_f = (S_A, S_N, u_A, u_N)` with `u_A(x, y) = -c(x) - d(x, y)` and `u_N = -u_A`,
  `IsComputationEquilibrium`, and exact equivalences with `Mathlib`'s `IsSaddlePointOn` and
  `Cslib.GameTheory.PayoffGame.IsPureNash`.
* **§2.3 (`main.tex:80-93`, Definition 2.2)**: Game-theoretic complexity classes `GameTimeClass`,
  `GameP`, and `GameNP`, and exact equality theorems `GameP enc = Cslib.Complexity.P enc` and
  `GameNP enc = Cslib.Complexity.NP enc`.
* **§2.4 (`main.tex:94-108`, Theorem 2.3)**: Equivalence between `Cslib.Complexity.P = NP` and
  coincidence of deterministic (`HasDetPolyEquilibrium`) and existential
  (`HasExistPolyEquilibrium`) Nash equilibria across all computational decision games, together
  with the quantifier-scoping analysis documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_00058

section DomainRepresentation

/-- Stage-`n` Kleene approximation `f^[n] ⊥` of an `ω`-Scott-continuous computation `f : D →𝒄 D`
on a pointed `OmegaCompletePartialOrder` (`main.tex:52`). -/
def kleeneApprox {D : Type*} [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) (n : ℕ) : D :=
  (f : D → D)^[n] ⊥

/-- Least fixed point `f*(⊥) = ωSup_n f^[n](⊥)` of an `ω`-Scott-continuous computation
`f : D →𝒄 D` (`main.tex:52`). -/
def kleeneFixedPoint {D : Type*} [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) : D :=
  OmegaCompletePartialOrder.ωSup
    (OmegaCompletePartialOrder.fixedPoints.iterateChain f.toOrderHom ⊥ bot_le)

/-- Kleene approximations form a monotone ascending sequence `⊥ ≤ f(⊥) ≤ f²(⊥) ≤ ⋯`. -/
theorem kleeneApprox_monotone {D : Type*} [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) : Monotone (kleeneApprox f) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    simp [kleeneApprox]
  | succ k ih =>
    simp only [kleeneApprox, Function.iterate_succ_apply'] at ih ⊢
    exact f.monotone ih

/-- `kleeneFixedPoint f` is a fixed point of `f`. -/
theorem kleeneFixedPoint_mem_fixedPoints {D : Type*} [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) : kleeneFixedPoint f ∈ Function.fixedPoints f :=
  OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint f ⊥ bot_le

/-- `kleeneFixedPoint f` is the least fixed point of `f` in `(D, ≤)`. -/
theorem kleeneFixedPoint_isLeast {D : Type*} [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) : IsLeast (Function.fixedPoints f) (kleeneFixedPoint f) :=
  ⟨kleeneFixedPoint_mem_fixedPoints f, fun _ ha ↦
    OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_fixedPoint f ⊥ bot_le ha bot_le⟩

/-- On any `CompletePartialOrder`, a `ScottContinuous` map preserves directed suprema
(`main.tex:48-51`). -/
theorem scottContinuous_sSup_eq {D : Type*} [CompletePartialOrder D] {f : D → D}
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    IsLUB (f '' s) (f (sSup s)) :=
  CompletePartialOrder.scottContinuous.mp hf hne hdir

end DomainRepresentation

section ComputationGame

/-- Two-player zero-sum computation game `G_f = (S_A, S_N, u_A, u_N)` over a metric/pseudometric
domain `D` (`main.tex:56-70`). -/
@[ext]
structure ComputationGame (D : Type*) [PseudoMetricSpace D] where
  /-- Strategy space `S_A ⊆ D` of the Algorithm (available approximations). -/
  algStrategies : Set D
  /-- Strategy space `S_N ⊆ D` of Nature (truth states / adversarial evaluations). -/
  natStrategies : Set D
  /-- Computational cost `c : D → ℝ` of producing approximation `x`. -/
  cost : D → ℝ

instance {D : Type*} [PseudoMetricSpace D] : Inhabited (ComputationGame D) :=
  ⟨⟨Set.univ, Set.univ, fun _ ↦ 0⟩⟩

/-- Algorithm utility `u_A(x, y) = -c(x) - d(x, y)` (`main.tex:67`). -/
def ComputationGame.algUtility {D : Type*} [PseudoMetricSpace D]
    (G : ComputationGame D) (x y : D) : ℝ :=
  -G.cost x - dist x y

/-- Nature utility `u_N(x, y) = -u_A(x, y) = c(x) + d(x, y)` (`main.tex:62`). -/
def ComputationGame.natUtility {D : Type*} [PseudoMetricSpace D]
    (G : ComputationGame D) (x y : D) : ℝ :=
  -G.algUtility x y

/-- Zero-sum identity `u_A(x, y) + u_N(x, y) = 0`. -/
@[simp]
theorem ComputationGame.algUtility_add_natUtility {D : Type*} [PseudoMetricSpace D]
    (G : ComputationGame D) (x y : D) :
    G.algUtility x y + G.natUtility x y = 0 := by
  simp [ComputationGame.natUtility]

/-- **Definition 2.1 (`Computation Equilibrium`, `main.tex:71-76`)**: a pair `(x*, y*)` is a
computation equilibrium of `G` if `x* ∈ S_A` maximizes `u_A(·, y*)` over `S_A` and `y* ∈ S_N`
minimizes `u_A(x*, ·)` over `S_N`. -/
def ComputationGame.IsComputationEquilibrium {D : Type*} [PseudoMetricSpace D]
    (G : ComputationGame D) (xStar yStar : D) : Prop :=
  xStar ∈ G.algStrategies ∧
    yStar ∈ G.natStrategies ∧
    (∀ x ∈ G.algStrategies, G.algUtility x yStar ≤ G.algUtility xStar yStar) ∧
    (∀ y ∈ G.natStrategies, G.algUtility xStar yStar ≤ G.algUtility xStar y)

/-- `IsComputationEquilibrium` coincides with `Mathlib`'s `IsSaddlePointOn` for Nature's loss
kernel `natUtility`. -/
theorem ComputationGame.isComputationEquilibrium_iff_isSaddlePointOn
    {D : Type*} [PseudoMetricSpace D] (G : ComputationGame D) (xStar yStar : D) :
    G.IsComputationEquilibrium xStar yStar ↔
      xStar ∈ G.algStrategies ∧ yStar ∈ G.natStrategies ∧
        IsSaddlePointOn G.algStrategies G.natStrategies G.natUtility xStar yStar := by
  unfold ComputationGame.IsComputationEquilibrium IsSaddlePointOn ComputationGame.natUtility
  constructor
  · rintro ⟨hx, hy, hmax, hmin⟩
    refine ⟨hx, hy, fun x hxS y hyS ↦ ?_⟩
    linarith [hmax x hxS, hmin y hyS]
  · rintro ⟨hx, hy, hsaddle⟩
    refine ⟨hx, hy, fun x hxS ↦ ?_, fun y hyS ↦ ?_⟩
    · linarith [hsaddle x hxS yStar hy]
    · linarith [hsaddle xStar hx y hyS]

/-- Player-indexed strategy carrier for `ComputationGame.toPayoffGame`: `false` is the Algorithm
and `true` is Nature. -/
@[expose]
def ComputationGame.PlayerStrategy {D : Type*} [PseudoMetricSpace D]
    (G : ComputationGame D) : Bool → Type _
  | false => G.algStrategies
  | true => G.natStrategies

/-- Two-player strategy profile pairing `xStar : G.algStrategies` and `yStar : G.natStrategies`. -/
@[expose]
def ComputationGame.mkProfile {D : Type*} [PseudoMetricSpace D] {G : ComputationGame D}
    (xStar : G.algStrategies) (yStar : G.natStrategies) :
    ∀ b : Bool, G.PlayerStrategy b
  | false => xStar
  | true => yStar

/-- Embedding of `G : ComputationGame D` into `Cslib.GameTheory.PayoffGame` with two players
`false` (Algorithm) and `true` (Nature). -/
def ComputationGame.toPayoffGame {D : Type*} [PseudoMetricSpace D] (G : ComputationGame D) :
    Cslib.GameTheory.PayoffGame Bool G.PlayerStrategy where
  payoff b s :=
    let x : D := (s false).1
    let y : D := (s true).1
    if b then G.natUtility x y else G.algUtility x y

/-- A strategy profile in `G.toPayoffGame` is a pure Nash equilibrium
(`Cslib.GameTheory.PayoffGame.IsPureNash`) if and only if the underlying pair `(x*, y*)` is a
computation equilibrium (`main.tex:78`). -/
theorem ComputationGame.isComputationEquilibrium_iff_isPureNash
    {D : Type*} [PseudoMetricSpace D] (G : ComputationGame D)
    (xStar : G.algStrategies) (yStar : G.natStrategies) :
    G.IsComputationEquilibrium xStar.1 yStar.1 ↔
      G.toPayoffGame.IsPureNash (ComputationGame.mkProfile xStar yStar) := by
  classical
  let s₀ := ComputationGame.mkProfile xStar yStar
  constructor
  · rintro ⟨_, _, hmax, hmin⟩
    intro i a'
    cases i
    · change G.toPayoffGame.payoff false (Function.update s₀ false a') ≤
        G.toPayoffGame.payoff false s₀
      simpa [ComputationGame.toPayoffGame, ComputationGame.mkProfile, s₀] using hmax a'.1 a'.2
    · change G.toPayoffGame.payoff true (Function.update s₀ true a') ≤
        G.toPayoffGame.payoff true s₀
      simpa [ComputationGame.toPayoffGame, ComputationGame.natUtility,
        ComputationGame.mkProfile, s₀] using neg_le_neg (hmin a'.1 a'.2)
  · intro hnash
    refine ⟨xStar.2, yStar.2, ?_, ?_⟩
    · intro x hx
      have h := hnash false ⟨x, hx⟩
      simpa [ComputationGame.toPayoffGame, ComputationGame.mkProfile, Function.update, s₀] using h
    · intro y hy
      have h := hnash true ⟨y, hy⟩
      have hneg : -G.algUtility xStar.1 y ≤ -G.algUtility xStar.1 yStar.1 := by
        simpa [ComputationGame.toPayoffGame, ComputationGame.natUtility,
          ComputationGame.mkProfile, Function.update, s₀] using h
      linarith

/-- Computational game canonically associated with an `ω`-Scott-continuous map `f : D →𝒄 D`
whose true target is the Kleene least fixed point `kleeneFixedPoint f` (`main.tex:52, 67`). -/
def domainFixedPointGame {D : Type*} [MetricSpace D] [OmegaCompletePartialOrder D] [OrderBot D]
    (f : D →𝒄 D) (c : D → ℝ) : ComputationGame D where
  algStrategies := Set.univ
  natStrategies := {kleeneFixedPoint f}
  cost := c

/-- When `c` attains its minimum at `kleeneFixedPoint f`, `(kleeneFixedPoint f, kleeneFixedPoint f)`
is the unique computation equilibrium of `domainFixedPointGame f c`. -/
theorem domainFixedPointGame_equilibrium_iff {D : Type*} [MetricSpace D]
    [OmegaCompletePartialOrder D] [OrderBot D] (f : D →𝒄 D) (c : D → ℝ)
    (hc : ∀ x : D, c (kleeneFixedPoint f) ≤ c x) (xStar yStar : D) :
    (domainFixedPointGame f c).IsComputationEquilibrium xStar yStar ↔
      xStar = kleeneFixedPoint f ∧ yStar = kleeneFixedPoint f := by
  constructor
  · rintro ⟨_, hy, hmax, _⟩
    have hy_eq : yStar = kleeneFixedPoint f := Set.mem_singleton_iff.mp hy
    subst hy_eq
    refine ⟨?_, rfl⟩
    have hle := hmax (kleeneFixedPoint f) (Set.mem_univ _)
    simp only [domainFixedPointGame, ComputationGame.algUtility, dist_self, sub_zero] at hle
    have hcost : c (kleeneFixedPoint f) ≤ c xStar := hc xStar
    have hdist_nonpos : dist xStar (kleeneFixedPoint f) ≤ 0 := by linarith
    exact dist_le_zero.mp hdist_nonpos
  · rintro ⟨rfl, rfl⟩
    refine ⟨Set.mem_univ _, Set.mem_singleton _, ?_, ?_⟩
    · intro x _
      simp only [domainFixedPointGame, ComputationGame.algUtility, dist_self, sub_zero]
      have hcost : c (kleeneFixedPoint f) ≤ c x := hc x
      have hdist : 0 ≤ dist x (kleeneFixedPoint f) := dist_nonneg
      linarith
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]

/-- Non-degenerate two-strategy saddle-point computation game on `ℝ` in which both the Algorithm
and Nature have two distinct available actions `{0, 1}` and `(0, 1)` is a pure computation
equilibrium. -/
def twoActionSaddleGame : ComputationGame ℝ where
  algStrategies := {0, 1}
  natStrategies := {0, 1}
  cost x := 2 * x

/-- `(0, 1)` is a genuine computation equilibrium of `twoActionSaddleGame`. -/
theorem twoActionSaddleGame_equilibrium :
    twoActionSaddleGame.IsComputationEquilibrium 0 1 := by
  refine ⟨by simp [twoActionSaddleGame], by simp [twoActionSaddleGame], ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num [twoActionSaddleGame, ComputationGame.algUtility]
  · intro y hy
    rcases hy with rfl | rfl <;> norm_num [twoActionSaddleGame, ComputationGame.algUtility]

end ComputationGame

section GameComplexityClasses

/-- Decision computation game `G_{L, a}` for language `L : Set α` on input `a : α`, with
Algorithm choices `{0, 1} ⊂ ℝ`, Nature's truth state `{truthReal L a}`, and zero intrinsic
action cost (resource bounds constrain admissible Algorithm strategy families). -/
noncomputable def decisionComputationGame {α : Type*} (L : Set α) (a : α) :
    ComputationGame ℝ where
  algStrategies := {0, 1}
  natStrategies := {truthReal L a}
  cost _ := 0

/-- On `decisionComputationGame L a`, `(boolToReal b, truthReal L a)` is a computation
equilibrium if and only if `b = indicator L a`. -/
theorem decisionComputationGame_equilibrium_iff {α : Type*} (L : Set α) (a : α) (b : Bool) :
    (decisionComputationGame L a).IsComputationEquilibrium (boolToReal b) (truthReal L a) ↔
      b = Turing.MultiTapeTM.indicator L a := by
  constructor
  · rintro ⟨_, _, hmax, _⟩
    have htrue_mem : truthReal L a ∈ (decisionComputationGame L a).algStrategies := by
      rw [truthReal_eq]
      exact boolToReal_mem_pair _
    have hle := hmax (truthReal L a) htrue_mem
    simp only [decisionComputationGame, ComputationGame.algUtility, neg_zero, zero_sub,
      dist_self] at hle
    have hdist_zero : dist (boolToReal b) (truthReal L a) = 0 := by
      have hnn : 0 ≤ dist (boolToReal b) (truthReal L a) := dist_nonneg
      linarith
    have hlt : dist (boolToReal b) (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq, hdist_zero]
      exact zero_lt_one
    exact eq_of_dist_boolToReal_lt_one hlt
  · intro hb
    rw [hb]
    refine ⟨boolToReal_mem_pair _, Set.mem_singleton _, ?_, ?_⟩
    · intro x _
      simp only [decisionComputationGame, ComputationGame.algUtility, ← truthReal_eq,
        neg_zero, zero_sub, dist_self]
      linarith [dist_nonneg (x := x) (y := truthReal L a)]
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]

/-- **Definition 2.2 (`GameTimeClass`, $C_T$, `main.tex:84-86`)**: decision problems admitting an
Algorithm strategy computable in `O(T(n))` time whose distance to the equilibrium truth value is
bounded by a vanishing schedule `ε(n) → 0`. -/
def GameTimeClass {α : Type} (enc : α ↪ List Bool) (T : ℕ → ℕ) : Set (Set α) :=
  {L : Set α | ∃ (s : α → Bool) (S : α → ℕ) (ε : ℕ → ℝ),
    Turing.MultiTapeTM.ComputableInO s enc Turing.MultiTapeTM.encBool
      (fun a ↦ T (enc a).length) S ∧
    IsVanishingSchedule ε ∧
    ∀ a : α, dist (boolToReal (s a)) (truthReal L a) ≤ ε (enc a).length}

/-- **Definition 2.2 (`GameP`, `main.tex:87`)**: game-theoretic polynomial time
`P = ⋃_{k ∈ ℕ} C_{n^k}`. -/
def GameP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, GameTimeClass enc (fun n ↦ n ^ k)

/-- **Definition 2.2 (`GameNP`, `main.tex:88`)**: game-theoretic nondeterministic polynomial
time via polynomial-time verifier strategies up to vanishing equilibrium error `ε(n) → 0`. -/
def GameNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L : Set α | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (B : Set α) (ε : ℕ → ℝ),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    Cslib.Complexity.IsVerifier enc p V B ∧
    IsVanishingSchedule ε ∧
    ∀ a : α, dist (truthReal B a) (truthReal L a) ≤ ε (enc a).length}

/-- `GameP enc` coincides with `Cslib.Complexity.P enc`. -/
theorem gameP_eq_P {α : Type} (enc : α ↪ List Bool) :
    GameP enc = Cslib.Complexity.P enc := by
  ext L
  constructor
  · intro hL
    rw [GameP, Set.mem_iUnion] at hL
    rcases hL with ⟨k, s, S, ε, hs, hε, hdist⟩
    have hs_dtime : {a : α | s a = true} ∈ Cslib.Complexity.DTIME enc (fun n ↦ n ^ k) :=
      Cslib.Complexity.setOf_mem_DTIME_of_computableInO hs (fun _ ↦ le_rfl)
    have hs_P : {a : α | s a = true} ∈ Cslib.Complexity.P enc :=
      Cslib.Complexity.mem_P_iff_exists_mem_DTIME.mpr ⟨k, hs_dtime⟩
    obtain ⟨N₀, hN₀⟩ := hε.exists_lt_one
    refine mem_P_of_eventually_length hs_P (N₀ := N₀) fun a ha ↦ ?_
    have hlt : dist (boolToReal (s a)) (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq]
      exact lt_of_le_of_lt (hdist a) (hN₀ (enc a).length ha)
    have heq : s a = Turing.MultiTapeTM.indicator L a :=
      eq_of_dist_boolToReal_lt_one hlt
    simp only [Set.mem_ofPred_eq, heq, indicator_eq_true_iff]
  · intro hL
    obtain ⟨k, hk⟩ := Cslib.Complexity.mem_P_iff_exists_mem_DTIME.mp hL
    have hind := Cslib.Complexity.computableInO_indicator_of_mem_DTIME hk
    rw [GameP, Set.mem_iUnion]
    refine ⟨k, Turing.MultiTapeTM.indicator L, fun a ↦ (enc a).length ^ k, fun _ ↦ 0,
      hind, isVanishingSchedule_zero, fun a ↦ ?_⟩
    rw [truthReal_eq, dist_self]

/-- `GameNP enc` coincides with `Cslib.Complexity.NP enc`. -/
theorem gameNP_eq_NP {α : Type} (enc : α ↪ List Bool) :
    GameNP enc = Cslib.Complexity.NP enc := by
  ext L
  constructor
  · rintro ⟨p, V, B, ε, hV_poly, hVer, hε, hdist⟩
    have hB_NP : B ∈ Cslib.Complexity.NP enc :=
      Cslib.Complexity.mem_NP.mpr ⟨p, V, hV_poly, hVer⟩
    obtain ⟨N₀, hN₀⟩ := hε.exists_lt_one
    refine mem_NP_of_eventually_length hB_NP (N₀ := N₀) fun a ha ↦ ?_
    have hlt : dist (boolToReal (Turing.MultiTapeTM.indicator B a))
        (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq, ← truthReal_eq]
      exact lt_of_le_of_lt (hdist a) (hN₀ (enc a).length ha)
    have heq : Turing.MultiTapeTM.indicator B a = Turing.MultiTapeTM.indicator L a :=
      eq_of_dist_boolToReal_lt_one hlt
    rw [← indicator_eq_true_iff (L := L), ← indicator_eq_true_iff (L := B)]
    exact Iff.of_eq (congrArg (· = true) heq.symm)
  · intro hL
    obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hL
    exact ⟨p, V, L, fun _ ↦ 0, hV_poly, hVer, isVanishingSchedule_zero, fun a ↦ by simp⟩

end GameComplexityClasses

section GameTheoreticPvsNP

/-- Deterministic polynomial-time computation equilibrium (`(A_P, N)`, `main.tex:96-103`):
there exists a polynomial-time Algorithm strategy `s : α → Bool` achieving computation
equilibrium against Nature on every instance `a : α`. -/
def HasDetPolyEquilibrium {α : Type} (enc : α ↪ List Bool) (L : Set α) : Prop :=
  ∃ s : α → Bool,
    Turing.MultiTapeTM.ComputableInPolyTime s enc Turing.MultiTapeTM.encBool ∧
    ∀ a : α, (decisionComputationGame L a).IsComputationEquilibrium
      (boolToReal (s a)) (truthReal L a)

/-- Existential verifier-assisted polynomial-time computation equilibrium (`(A_{NP}, N)`,
`main.tex:96-103`): there exist a polynomial witness length `p`, a polynomial-time verifier `V`,
and an existential witness response `wStrat : α → Bool` achieving computation equilibrium
against Nature on every instance `a : α`. -/
def HasExistPolyEquilibrium {α : Type} (enc : α ↪ List Bool) (L : Set α) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (wStrat : α → Bool),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    (∀ a : α, wStrat a = true ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true) ∧
    ∀ a : α, (decisionComputationGame L a).IsComputationEquilibrium
      (boolToReal (wStrat a)) (truthReal L a)

/-- `HasDetPolyEquilibrium enc L` holds if and only if `L ∈ Cslib.Complexity.P enc`. -/
theorem hasDetPolyEquilibrium_iff_mem_P {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    HasDetPolyEquilibrium enc L ↔ L ∈ Cslib.Complexity.P enc := by
  constructor
  · rintro ⟨s, hs_poly, heq⟩
    refine Cslib.Complexity.mem_P.mpr ⟨s, hs_poly, fun a ↦ ?_⟩
    have hs_ind := (decisionComputationGame_equilibrium_iff L a (s a)).mp (heq a)
    rw [hs_ind, indicator_eq_true_iff]
  · intro hL
    obtain ⟨s, hs_poly, hs_iff⟩ := Cslib.Complexity.mem_P.mp hL
    refine ⟨s, hs_poly, fun a ↦ (decisionComputationGame_equilibrium_iff L a (s a)).mpr ?_⟩
    have h1 := hs_iff a
    have h2 := indicator_eq_true_iff (L := L) (a := a)
    cases hs : s a <;> cases hi : Turing.MultiTapeTM.indicator L a <;> simp_all

/-- `HasExistPolyEquilibrium enc L` holds if and only if `L ∈ Cslib.Complexity.NP enc`. -/
theorem hasExistPolyEquilibrium_iff_mem_NP {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    HasExistPolyEquilibrium enc L ↔ L ∈ Cslib.Complexity.NP enc := by
  constructor
  · rintro ⟨p, V, wStrat, hV_poly, hw_iff, heq⟩
    refine Cslib.Complexity.mem_NP.mpr ⟨p, V, hV_poly, fun a ↦ ?_⟩
    have hw_ind := (decisionComputationGame_equilibrium_iff L a (wStrat a)).mp (heq a)
    rw [← indicator_eq_true_iff (L := L), ← hw_ind]
    exact hw_iff a
  · intro hL
    obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hL
    refine ⟨p, V, Turing.MultiTapeTM.indicator L, hV_poly, ?_, fun a ↦
      (decisionComputationGame_equilibrium_iff L a _).mpr rfl⟩
    intro a
    rw [indicator_eq_true_iff]
    exact hVer a

/-- **Theorem 2.3 (`Game-Theoretic P vs NP`, `main.tex:98-105`)**: `P = NP` over an encoded
domain `(α, enc)` holds if and only if deterministic polynomial-time equilibria and existential
verifier polynomial-time equilibria coincide in every computational decision game `L : Set α`. -/
theorem game_theoretic_P_eq_NP_iff {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc ↔
      ∀ L : Set α, HasDetPolyEquilibrium enc L ↔ HasExistPolyEquilibrium enc L := by
  rw [Set.ext_iff]
  refine forall_congr' fun L ↦ ?_
  rw [hasDetPolyEquilibrium_iff_mem_P, hasExistPolyEquilibrium_iff_mem_NP]

/-- Equivalent formulation of Theorem 2.3 directly on `GameP` and `GameNP`. -/
theorem gameP_eq_gameNP_iff {α : Type} (enc : α ↪ List Bool) :
    GameP enc = GameNP enc ↔
      ∀ L : Set α, HasDetPolyEquilibrium enc L ↔ HasExistPolyEquilibrium enc L := by
  rw [gameP_eq_P, gameNP_eq_NP, game_theoretic_P_eq_NP_iff]

/-- Not every computational game admits an existential polynomial-time equilibrium: an
undecidable halting language has no `NP` equilibrium (`main.tex:100-103` parenthesization note). -/
theorem not_forall_hasExistPolyEquilibrium_pair :
    ¬ ∀ L : Set (List Bool × List Bool),
      HasExistPolyEquilibrium
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) L := by
  intro hall
  exact Cslib.Complexity.haltingProblem_notMem_NP
    (hasExistPolyEquilibrium_iff_mem_NP.mp (hall _))

/-- Distributing universal quantification across `↔` (`(∀ L, Det L) ↔ (∀ L, Exist L)`) holds
unconditionally on `List Bool × List Bool` because both sides are refuted by `haltingProblem`,
confirming that Theorem 2.3 requires the pointwise scope `∀ L, (Det L ↔ Exist L)` stated in
`main.tex:104` (or quantification restricted to `L ∈ GameNP enc`). -/
theorem distributed_quantifier_holds_unconditionally_pair :
    (∀ L : Set (List Bool × List Bool),
      HasDetPolyEquilibrium
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) L) ↔
    (∀ L : Set (List Bool × List Bool),
      HasExistPolyEquilibrium
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) L) := by
  have hnotNP := not_forall_hasExistPolyEquilibrium_pair
  have hnotP : ¬ ∀ L : Set (List Bool × List Bool),
      HasDetPolyEquilibrium
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) L := by
    intro hallP
    apply hnotNP
    intro L
    rw [hasExistPolyEquilibrium_iff_mem_NP]
    exact Cslib.Complexity.P_subset_NP (hasDetPolyEquilibrium_iff_mem_P.mp (hallP L))
  exact ⟨fun h ↦ False.elim (hnotP h), fun h ↦ False.elim (hnotNP h)⟩

/-- Restricting universal quantification to `GameNP enc` also recovers `P enc = NP enc`
equivalently (`(∀ L ∈ GameNP enc, HasDetPolyEquilibrium enc L)`). -/
theorem game_theoretic_P_eq_NP_iff_on_gameNP {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc ↔
      ∀ L ∈ GameNP enc, HasDetPolyEquilibrium enc L := by
  rw [gameNP_eq_NP]
  constructor
  · intro heq L hL
    rw [hasDetPolyEquilibrium_iff_mem_P, heq]
    exact hL
  · intro h
    apply Set.Subset.antisymm Cslib.Complexity.P_subset_NP
    intro L hL
    exact hasDetPolyEquilibrium_iff_mem_P.mp (h L hL)

/-- Joint non-vacuity witness for Section 2 on `nonEmptyBitsLanguage`: both deterministic and
existential polynomial-time equilibria exist on a non-trivial language (`∅ ⊂ L ⊂ univ`). -/
theorem nonvacuity_section2_nonEmptyBits :
    HasDetPolyEquilibrium Turing.MultiTapeTM.encBits nonEmptyBitsLanguage ∧
      HasExistPolyEquilibrium Turing.MultiTapeTM.encBits nonEmptyBitsLanguage ∧
      [true] ∈ nonEmptyBitsLanguage ∧ [] ∉ nonEmptyBitsLanguage :=
  ⟨hasDetPolyEquilibrium_iff_mem_P.mpr nonEmptyBitsLanguage_mem_P,
    hasExistPolyEquilibrium_iff_mem_NP.mpr nonEmptyBitsLanguage_mem_NP,
    single_true_mem_nonEmptyBitsLanguage,
    nil_notMem_nonEmptyBitsLanguage⟩

end GameTheoreticPvsNP

end Papers.arxiv_2511_00058
