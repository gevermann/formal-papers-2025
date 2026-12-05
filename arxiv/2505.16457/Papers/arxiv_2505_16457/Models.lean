module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Communication Complexity Models and Non-Local Relations (`arXiv:2505.16457`)

This module defines the communication complexity models and non-local relation problems used in
*Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement*
(`arXiv:2505.16457`, Section 2.1):

## Main definitions

* `Papers.arxiv_2505_16457.TwoPartyProtocol`, `PublicCoinTwoParty`, `PrivateCoinTwoParty`:
  two-way classical communication protocols for relations `R ⊆ X × Y × Z × W` where Alice outputs
  `z ∈ Z` and Bob outputs `w ∈ W`, with public-coin and private-coin complexities.
* `Papers.arxiv_2505_16457.QuantumProtocol`, `PublicCoinQuantumProtocol`:
  interactive two-way quantum communication protocols with arbitrary finite-dimensional local
  workspaces, fixed turn schedule, local unitaries, and final local POVMs (with or without
  prior shared entanglement and with or without public randomness).
* `Papers.arxiv_2505_16457.NonSignalingStrategy`, `prBox`, `prBoxPow`:
  zero-communication non-signaling correlations and the Popescu–Rohrlich box (and its `n`-fold
  parallel repetition).
* `Papers.arxiv_2505_16457.NonLocalDeutschJozsa`, `NonLocalHiddenMatching`:
  the non-local Deutsch–Jozsa problem (Definition 1, `body.tex:23-25`) and the non-local
  Hidden Matching problem (Definition 2, `body.tex:27-29`).

## Main results

* `Papers.arxiv_2505_16457.oneWay_nonLocal_prob_eq`: the conversion probability identity from
  one-way quantum protocols to entanglement-assisted non-local relations (`body.tex:17-19`).
* `Papers.arxiv_2505_16457.quantumStrategyToNonSignaling`: every zero-communication
  entanglement-assisted quantum strategy is non-signaling.
* `Papers.arxiv_2505_16457.prBoxPow_solves_chshPow`: the `n`-fold PR-box solves `chsh.pow n`
  with zero error and zero communication.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker

private theorem one_sub_le_answersWinProb_of_error_le {X Y A B : Type*}
    (G : TwoProverGame X Y A B) (ans : X → Y → PMF (A × B)) {ε : ℝ}
    (h : ∀ x y, ((ans x y).toOuterMeasure {ab | ¬ G.accepts x y ab.1 ab.2}).toReal ≤ ε) :
    1 - ε ≤ G.answersWinProb ans := by
  classical
  rw [TwoProverGame.answersWinProb_eq, PMF.toOuterMeasure_bind_apply]
  have hterm (q : X × Y) :
      ENNReal.ofReal (1 - ε) ≤
        ((ans q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z} := by
    rw [PMF.toOuterMeasure_map_apply]
    set S : Set (A × B) := {ab | ¬ G.accepts q.1 q.2 ab.1 ab.2}
    have hpre : (fun ab : A × B => (q, ab)) ⁻¹' {z | G.AcceptsRound z} = Sᶜ := by
      ext ab; simp [S, TwoProverGame.acceptsRound_eq]
    rw [hpre]
    have hadd := Probability.PMF.toOuterMeasure_add_compl_ennreal (ans q.1 q.2) S
    have hcompl : (ans q.1 q.2).toOuterMeasure Sᶜ = 1 - (ans q.1 q.2).toOuterMeasure S :=
      ENNReal.eq_sub_of_add_eq (Probability.PMF.toOuterMeasure_ne_top _ _)
        (by rw [add_comm]; exact hadd)
    rw [hcompl]
    have herr : (ans q.1 q.2).toOuterMeasure S ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (h q.1 q.2)
    have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans (h q.1 q.2)
    rw [ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left herr 1
  have hsum : ENNReal.ofReal (1 - ε) ≤
      ∑' q : X × Y, G.questions q *
        ((ans q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z} := by
    calc ENNReal.ofReal (1 - ε) = (∑' q : X × Y, G.questions q) * ENNReal.ofReal (1 - ε) := by
          rw [PMF.tsum_coe, one_mul]
      _ = ∑' q : X × Y, G.questions q * ENNReal.ofReal (1 - ε) := ENNReal.tsum_mul_right.symm
      _ ≤ _ := tsum_le_tsum fun q => mul_le_mul_right (hterm q) _
  have hne_top : (∑' q : X × Y, G.questions q *
      ((ans q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z}) ≠ ⊤ := by
    rw [← PMF.toOuterMeasure_bind_apply]
    exact Probability.PMF.toOuterMeasure_ne_top _ _
  by_cases hε : 1 - ε ≤ 0
  · exact hε.trans ENNReal.toReal_nonneg
  · push Not at hε
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hsum

/-! ### Classical two-way protocols for two-party relations -/

/-- A deterministic two-way classical communication protocol for a two-party relation on
`X × Y × Z × W`: Alice holds `x : X`, Bob holds `y : Y`, they exchange single bits interactively,
and at each leaf Alice locally outputs `aliceOut x : Z` while Bob locally outputs
`bobOut y : W`. -/
inductive TwoPartyProtocol (X Y Z W : Type*) where
  /-- Termination leaf: Alice outputs `aliceOut x` and Bob outputs `bobOut y`. -/
  | output (aliceOut : X → Z) (bobOut : Y → W) : TwoPartyProtocol X Y Z W
  /-- Alice sends one bit `send x` and execution branches to `p₀` (false) or `p₁` (true). -/
  | alice (send : X → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) : TwoPartyProtocol X Y Z W
  /-- Bob sends one bit `send y` and execution branches to `p₀` (false) or `p₁` (true). -/
  | bob (send : Y → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) : TwoPartyProtocol X Y Z W

namespace TwoPartyProtocol

variable {X Y Z W X' Y' : Type*}

/-- Execute a deterministic two-party protocol on inputs `(x, y)` to obtain `(z, w) ∈ Z × W`. -/
@[expose] def run : TwoPartyProtocol X Y Z W → X → Y → Z × W
  | output f g, x, y => (f x, g y)
  | alice s p₀ p₁, x, y => cond (s x) (p₁.run x y) (p₀.run x y)
  | bob s p₀ p₁, x, y => cond (s y) (p₁.run x y) (p₀.run x y)

/-- Worst-case communication cost (tree depth in bits) of a deterministic two-party protocol. -/
@[expose] def depth : TwoPartyProtocol X Y Z W → ℕ
  | output _ _ => 0
  | alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem run_output (f : X → Z) (g : Y → W) (x : X) (y : Y) :
    (output f g).run x y = (f x, g y) := rfl

@[simp] theorem run_alice (s : X → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) (x : X) (y : Y) :
    (alice s p₀ p₁).run x y = cond (s x) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem run_bob (s : Y → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) (x : X) (y : Y) :
    (bob s p₀ p₁).run x y = cond (s y) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem depth_output (f : X → Z) (g : Y → W) :
    (output f g : TwoPartyProtocol X Y Z W).depth = 0 := rfl

@[simp] theorem depth_alice (s : X → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) :
    (alice s p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem depth_bob (s : Y → Bool) (p₀ p₁ : TwoPartyProtocol X Y Z W) :
    (bob s p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- Precompose a deterministic two-party protocol with local input transformations. -/
def comap (φ : X' → X) (ψ : Y' → Y) : TwoPartyProtocol X Y Z W → TwoPartyProtocol X' Y' Z W
  | output f g => output (f ∘ φ) (g ∘ ψ)
  | alice s p₀ p₁ => alice (s ∘ φ) (p₀.comap φ ψ) (p₁.comap φ ψ)
  | bob s p₀ p₁ => bob (s ∘ ψ) (p₀.comap φ ψ) (p₁.comap φ ψ)

@[simp] theorem run_comap (φ : X' → X) (ψ : Y' → Y) (p : TwoPartyProtocol X Y Z W)
    (x : X') (y : Y') : (p.comap φ ψ).run x y = p.run (φ x) (ψ y) := by
  induction p with
  | output _ _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [comap, run_alice, Function.comp_apply]
    cases s (φ x) <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [comap, run_bob, Function.comp_apply]
    cases s (ψ y) <;> simp [ih₀, ih₁]

@[simp] theorem depth_comap (φ : X' → X) (ψ : Y' → Y) (p : TwoPartyProtocol X Y Z W) :
    (p.comap φ ψ).depth = p.depth := by
  induction p with
  | output _ _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [comap, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [comap, ih₀, ih₁]

/-- Alice sends a `k`-bit message `msg x` bit by bit, and both players continue with
`cont (msg x)`. -/
def aliceSend : (k : ℕ) → (X → BitString k) → (BitString k → TwoPartyProtocol X Y Z W) →
    TwoPartyProtocol X Y Z W
  | 0, _, cont => cont Fin.elim0
  | k + 1, msg, cont =>
    alice (fun x => msg x 0)
      (aliceSend k (fun x i => msg x i.succ) fun tail => cont (Fin.cons false tail))
      (aliceSend k (fun x i => msg x i.succ) fun tail => cont (Fin.cons true tail))

/-- Running `aliceSend` evaluates the continuation on Alice's full `k`-bit message. -/
theorem run_aliceSend : ∀ (k : ℕ) (msg : X → BitString k)
    (cont : BitString k → TwoPartyProtocol X Y Z W) (x : X) (y : Y),
    (aliceSend k msg cont).run x y = (cont (msg x)).run x y
  | 0, msg, cont, x, y => by
    have h : msg x = Fin.elim0 := funext fun i => i.elim0
    simp [aliceSend, h]
  | k + 1, msg, cont, x, y => by
    simp only [aliceSend, run_alice]
    cases h0 : msg x 0 with
    | false =>
      simp only [Bool.cond_false, run_aliceSend]
      have h : Fin.cons false (fun i : Fin k => msg x i.succ) = msg x := by
        ext i; refine Fin.cases ?_ (fun _ => rfl) i; simpa using h0.symm
      rw [h]
    | true =>
      simp only [Bool.cond_true, run_aliceSend]
      have h : Fin.cons true (fun i : Fin k => msg x i.succ) = msg x := by
        ext i; refine Fin.cases ?_ (fun _ => rfl) i; simpa using h0.symm
      rw [h]

/-- Sending `k` bits adds at most `k` to the depth of the continuation. -/
theorem depth_aliceSend_le : ∀ (k : ℕ) (msg : X → BitString k)
    (cont : BitString k → TwoPartyProtocol X Y Z W) {c : ℕ},
    (∀ m, (cont m).depth ≤ c) → (aliceSend k msg cont).depth ≤ k + c
  | 0, _, cont, c, hc => by simpa [aliceSend] using hc Fin.elim0
  | k + 1, msg, cont, c, hc => by
    simp only [aliceSend, depth_alice]
    have h0 := depth_aliceSend_le k (fun x i => msg x i.succ)
      (fun tail => cont (Fin.cons false tail)) (fun m => hc _)
    have h1 := depth_aliceSend_le k (fun x i => msg x i.succ)
      (fun tail => cont (Fin.cons true tail)) (fun m => hc _)
    omega

/-- Pad a deterministic protocol to uniform depth `d` by dummy Alice bits at leaves. -/
def padToDepth : TwoPartyProtocol X Y Z W → ℕ → TwoPartyProtocol X Y Z W
  | output f g, 0 => output f g
  | output f g, d + 1 => alice (fun _ => false) (padToDepth (output f g) d)
      (padToDepth (output f g) d)
  | alice s p₀ p₁, 0 => alice s p₀ p₁
  | alice s p₀ p₁, d + 1 => alice s (padToDepth p₀ d) (padToDepth p₁ d)
  | bob s p₀ p₁, 0 => bob s p₀ p₁
  | bob s p₀ p₁, d + 1 => bob s (padToDepth p₀ d) (padToDepth p₁ d)

/-- Padding a protocol does not change its input-output behavior. -/
theorem run_padToDepth (p : TwoPartyProtocol X Y Z W) (d : ℕ) (x : X) (y : Y) :
    (p.padToDepth d).run x y = p.run x y := by
  induction p generalizing d with
  | output f g =>
    induction d with
    | zero => rfl
    | succ d ih => simp [padToDepth, ih]
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [padToDepth, run_alice]
      cases s x <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [padToDepth, run_bob]
      cases s y <;> simp [ih₀, ih₁]

end TwoPartyProtocol

/-- A public-coin classical two-way protocol for a two-party relation: a distribution over
deterministic `TwoPartyProtocol`s. -/
abbrev PublicCoinTwoParty (X Y Z W : Type*) : Type _ :=
  PMF (TwoPartyProtocol X Y Z W)

/-- Averaging answer distributions over a public coin `μ : PMF α` cannot exceed a uniform upper
bound `bound ≥ 0` on the winning probability of each branch in `μ.support`. -/
theorem answersWinProb_bind_le {X Y A B α : Type*} (G : TwoProverGame X Y A B)
    (μ : PMF α) (ans : α → X → Y → PMF (A × B)) {bound : ℝ} (hbound : 0 ≤ bound)
    (h : ∀ r ∈ μ.support, G.answersWinProb (ans r) ≤ bound) :
    G.answersWinProb (fun x y => μ.bind fun r => ans r x y) ≤ bound := by
  rw [TwoProverGame.answersWinProb_eq]
  have hbind : (G.questions.bind fun q => (μ.bind fun r => ans r q.1 q.2).map fun ab => (q, ab)) =
      μ.bind fun r => G.questions.bind fun q => (ans r q.1 q.2).map fun ab => (q, ab) := by
    have hstep : ∀ q : X × Y,
        (μ.bind fun r => ans r q.1 q.2).map (fun ab => (q, ab)) =
          μ.bind fun r => (ans r q.1 q.2).map (fun ab => (q, ab)) := fun q => by
      rw [PMF.map_bind]
    simp_rw [hstep]
    rw [PMF.bind_comm]
  rw [hbind, PMF.toOuterMeasure_bind_apply]
  have hle : (∑' r, μ r * (G.questions.bind fun q =>
      (ans r q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z}) ≤
      ENNReal.ofReal bound := by
    calc (∑' r, μ r * (G.questions.bind fun q =>
            (ans r q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z})
        ≤ ∑' r, μ r * ENNReal.ofReal bound := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : μ r = 0
          · simp [hr]
          · refine mul_le_mul_right ?_ (μ r)
            have hmem : r ∈ μ.support := (PMF.mem_support_iff μ r).mpr hr
            have hwin := h r hmem
            rw [TwoProverGame.answersWinProb_eq] at hwin
            have hle1 : (G.questions.bind fun q =>
                (ans r q.1 q.2).map fun ab => (q, ab)).toOuterMeasure
                  {z | G.AcceptsRound z} ≤ 1 := by
              rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe (G.questions.bind fun q =>
                (ans r q.1 q.2).map fun ab => (q, ab))]
              exact tsum_le_tsum fun z => Set.indicator_le_self' (fun _ _ => zero_le) z
            have hne : (G.questions.bind fun q =>
                (ans r q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z} ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top hle1
            exact (ENNReal.le_ofReal_iff_toReal_le hne hbound).mpr hwin
      _ = (∑' r, μ r) * ENNReal.ofReal bound := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal bound := by rw [PMF.tsum_coe, one_mul]
  calc (∑' r, μ r * (G.questions.bind fun q =>
          (ans r q.1 q.2).map fun ab => (q, ab)).toOuterMeasure {z | G.AcceptsRound z}).toReal
      ≤ (ENNReal.ofReal bound).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = bound := ENNReal.toReal_ofReal hbound

namespace PublicCoinTwoParty

variable {X Y Z W : Type*}

/-- Worst-case communication cost (in bits) over the support of a public-coin protocol. -/
noncomputable def depth (μ : PublicCoinTwoParty X Y Z W) : ℕ∞ :=
  Probability.PMF.maxCost TwoPartyProtocol.depth μ

/-- Error probability of a public-coin protocol on relation `R` at input `(x, y)`. -/
@[expose] noncomputable def errorProb (μ : PublicCoinTwoParty X Y Z W)
    (R : X → Y → Z → W → Prop) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | ¬ R x y (p.run x y).1 (p.run x y).2}).toReal

/-- A public-coin protocol solves relation `R` with error at most `ε` on all inputs `(x, y)`. -/
@[expose] def Solves (μ : PublicCoinTwoParty X Y Z W) (ε : ℝ) (R : X → Y → Z → W → Prop) : Prop :=
  ∀ x y, μ.errorProb R x y ≤ ε

/-- Classical two-way public-coin communication complexity `C_ε^{pub}(R)` of relation `R`. -/
noncomputable def ecomplexity (ε : ℝ) (R : X → Y → Z → W → Prop) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoinTwoParty X Y Z W // μ.Solves ε R}, μ.1.depth

/-- Winning probability of a public-coin classical two-way protocol on a two-prover game `G`. -/
@[expose] noncomputable def gameWinProb (μ : PublicCoinTwoParty X Y Z W)
    (G : TwoProverGame X Y Z W) : ℝ :=
  G.answersWinProb (fun x y => μ.map fun p => p.run x y)

theorem depth_le_iff {μ : PublicCoinTwoParty X Y Z W} {c : ℕ∞} :
    μ.depth ≤ c ↔ ∀ p ∈ μ.support, (p.depth : ℕ∞) ≤ c :=
  Probability.PMF.maxCost_le_iff

theorem depth_le_depth {μ : PublicCoinTwoParty X Y Z W} {p : TwoPartyProtocol X Y Z W}
    (hp : p ∈ μ.support) : (p.depth : ℕ∞) ≤ μ.depth :=
  Probability.PMF.le_maxCost hp

theorem ecomplexity_le_depth {μ : PublicCoinTwoParty X Y Z W} {ε : ℝ}
    {R : X → Y → Z → W → Prop} (h : μ.Solves ε R) : ecomplexity ε R ≤ μ.depth :=
  ENat.iInf_subtype_le h

theorem ecomplexity_le_iff {ε : ℝ} {R : X → Y → Z → W → Prop} {k : ℕ} :
    ecomplexity ε R ≤ k ↔
      ∃ μ : PublicCoinTwoParty X Y Z W, μ.Solves ε R ∧ μ.depth ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

theorem le_ecomplexity_iff {ε : ℝ} {R : X → Y → Z → W → Prop} {k : ℕ∞} :
    k ≤ ecomplexity ε R ↔
      ∀ μ : PublicCoinTwoParty X Y Z W, μ.Solves ε R → k ≤ μ.depth :=
  ENat.le_iInf_subtype_iff

/-- A public-coin protocol solving `G.accepts` with error `ε` wins `G` with probability at least
`1 - ε`. -/
theorem one_sub_le_gameWinProb_of_solves {μ : PublicCoinTwoParty X Y Z W} {ε : ℝ}
    {G : TwoProverGame X Y Z W} (h : μ.Solves ε G.accepts) :
    1 - ε ≤ μ.gameWinProb G :=
  one_sub_le_answersWinProb_of_error_le G _ fun x y => by
    rw [PMF.toOuterMeasure_map_apply]
    exact h x y

/-- Semantic bound on the game winning probability of a public-coin classical protocol from a
uniform upper bound over its support. -/
theorem gameWinProb_le_of_forall {μ : PublicCoinTwoParty X Y Z W} {G : TwoProverGame X Y Z W}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ μ.support, G.answersWinProb (fun x y => PMF.pure (p.run x y)) ≤ M) :
    μ.gameWinProb G ≤ M := by
  have hmap : (fun x y => μ.map fun p => p.run x y) =
      (fun x y => μ.bind fun p => PMF.pure (p.run x y)) := rfl
  rw [gameWinProb, hmap]
  exact answersWinProb_bind_le G μ (fun p x y => PMF.pure (p.run x y)) hM h

/-- Expected boolean error indicator of a public-coin protocol equals its `errorProb`. -/
theorem errorProb_eq_sum_map {μ : PublicCoinTwoParty X Y Z W} {R : X → Y → Z → W → Prop}
    {Ω : Type*} [Fintype Ω] (err : TwoPartyProtocol X Y Z W → Ω) (P : Ω → Bool)
    (x : X) (y : Y)
    (herr : ∀ p, P (err p) = true ↔ ¬ R x y (p.run x y).1 (p.run x y).2) :
    ∑ s : Ω, ((μ.map err) s).toReal * (if P s then (1 : ℝ) else 0) = μ.errorProb R x y := by
  have hev : (μ.map err).toOuterMeasure {s | P s = true} =
      μ.toOuterMeasure {p | ¬ R x y (p.run x y).1 (p.run x y).2} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext p; exact herr p
  rw [errorProb, ← hev, Probability.PMF.toOuterMeasure_apply_toReal]
  exact Finset.sum_congr rfl fun s _ => by by_cases hs : P s <;> simp [hs]

end PublicCoinTwoParty

/-- A private-coin classical two-way protocol where Alice holds `a` and Bob holds `b` uniformly
random private bits. -/
abbrev PrivateCoinTwoParty (a b : ℕ) (X Y Z W : Type*) : Type _ :=
  TwoPartyProtocol (X × BitString a) (Y × BitString b) Z W

namespace PrivateCoinTwoParty

variable {a b : ℕ} {X Y Z W : Type*}

/-- Fix the private random strings `(rA, rB)` to obtain a deterministic protocol. -/
def fix (P : PrivateCoinTwoParty a b X Y Z W) (r : BitString a × BitString b) :
    TwoPartyProtocol X Y Z W :=
  P.comap (fun x => (x, r.1)) (fun y => (y, r.2))

/-- Error probability of a private-coin protocol on relation `R` at `(x, y)`. -/
@[expose] noncomputable def errorProb (P : PrivateCoinTwoParty a b X Y Z W)
    (R : X → Y → Z → W → Prop) (x : X) (y : Y) : ℝ :=
  ((Probability.PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
    {r | ¬ R x y (P.run (x, r.1) (y, r.2)).1 (P.run (x, r.1) (y, r.2)).2}).toReal

/-- A private-coin protocol solves relation `R` with error at most `ε`. -/
@[expose] def Solves (P : PrivateCoinTwoParty a b X Y Z W) (ε : ℝ)
    (R : X → Y → Z → W → Prop) : Prop :=
  ∀ x y, P.errorProb R x y ≤ ε

/-- Classical two-way private-coin communication complexity `C_ε(R)` of relation `R`. -/
noncomputable def ecomplexity (ε : ℝ) (R : X → Y → Z → W → Prop) : ℕ∞ :=
  ⨅ (a : ℕ) (b : ℕ) (P : {P : PrivateCoinTwoParty a b X Y Z W // P.Solves ε R}),
    (P.1.depth : ℕ∞)

theorem ecomplexity_le_depth {P : PrivateCoinTwoParty a b X Y Z W} {ε : ℝ}
    {R : X → Y → Z → W → Prop} (h : P.Solves ε R) : ecomplexity ε R ≤ P.depth :=
  ENat.iInf₂_subtype_natCast_le h

theorem le_ecomplexity_iff {ε : ℝ} {R : X → Y → Z → W → Prop} {k : ℕ∞} :
    k ≤ ecomplexity ε R ↔
      ∀ a b (P : PrivateCoinTwoParty a b X Y Z W), P.Solves ε R → k ≤ P.depth :=
  ENat.le_iInf₂_subtype_natCast_iff

/-- Uniform-average formula for the error probability of a private-coin protocol when Bob uses
zero private random bits. -/
theorem errorProb_zero_eq_avg {a : ℕ} (P : PrivateCoinTwoParty a 0 X Y Z W)
    (R : X → Y → Z → W → Prop) (x : X) (y : Y)
    [∀ rA : BitString a, Decidable (R x y (P.run (x, rA) (y, Fin.elim0)).1
      (P.run (x, rA) (y, Fin.elim0)).2)] :
    P.errorProb R x y =
      ((2 : ℝ) ^ a)⁻¹ *
        ∑ rA : BitString a,
          if R x y (P.run (x, rA) (y, Fin.elim0)).1 (P.run (x, rA) (y, Fin.elim0)).2 then
            (0 : ℝ) else 1 := by
  classical
  rw [errorProb, Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have huniq : ∀ f : BitString 0 → ℝ, ∑ rB : BitString 0, f rB = f Fin.elim0 := fun f => by
    have : Unique (BitString 0) :=
      { default := Fin.elim0, uniq := fun g => funext fun i => i.elim0 }
    rw [Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  simp_rw [huniq]
  simp only [Set.mem_ofPred_eq, Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rA _ => ?_
  by_cases hr : R x y (P.run (x, rA) (y, Fin.elim0)).1 (P.run (x, rA) (y, Fin.elim0)).2 <;>
    simp [hr]

/-- Convert a private-coin protocol into a public-coin protocol by drawing the private coins
publicly. -/
noncomputable def toPublicCoin (P : PrivateCoinTwoParty a b X Y Z W) :
    PublicCoinTwoParty X Y Z W :=
  (Probability.PMF.uniformOfFintype (BitString a × BitString b)).map P.fix

theorem errorProb_toPublicCoin (P : PrivateCoinTwoParty a b X Y Z W)
    (R : X → Y → Z → W → Prop) (x : X) (y : Y) :
    P.toPublicCoin.errorProb R x y = P.errorProb R x y := by
  simp [PublicCoinTwoParty.errorProb, toPublicCoin, errorProb, fix,
    PMF.toOuterMeasure_map_apply, Set.preimage]

theorem depth_toPublicCoin_le (P : PrivateCoinTwoParty a b X Y Z W) :
    P.toPublicCoin.depth ≤ P.depth :=
  Probability.PMF.maxCost_map_le_of_le TwoPartyProtocol.depth P.fix _ fun r _ => by
    simp [fix]

/-- Public randomness is at least as powerful as private randomness for any relation. -/
theorem publicCoin_ecomplexity_le (ε : ℝ) (R : X → Y → Z → W → Prop) :
    PublicCoinTwoParty.ecomplexity ε R ≤ ecomplexity ε R :=
  le_ecomplexity_iff.mpr fun _ _ P hP =>
    (PublicCoinTwoParty.ecomplexity_le_depth (fun x y => by
      rw [errorProb_toPublicCoin]; exact hP x y)).trans P.depth_toPublicCoin_le

end PrivateCoinTwoParty

/-! ### Interactive two-way quantum communication protocols -/

/-- At step `t` of a `q`-qubit interactive quantum protocol with turn schedule `dir : Fin q → Bool`
(`false` = Alice to Bob, `true` = Bob to Alice), `aliceOwns dir t j` is `true` iff Alice holds
message qubit `j` at step `t`. Before step `j` (`j ≥ t`), the sender owns qubit `j`; after step
`j` (`j < t`), the receiver owns qubit `j`. -/
@[expose] def aliceOwns {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (j : Fin q) : Bool :=
  if (j : ℕ) < t then dir j else !dir j

/-- After qubit `j` has been transmitted (`j < t`), Alice owns it iff `dir j = true`. -/
theorem aliceOwns_of_lt {q t : ℕ} (dir : Fin q → Bool) {j : Fin q} (hj : j.1 < t) :
    aliceOwns dir t j = dir j := by
  simp [aliceOwns, hj]

/-- Before qubit `j` is transmitted (`t ≤ j`), Alice owns it iff `dir j = false`. -/
theorem aliceOwns_of_le {q t : ℕ} (dir : Fin q → Bool) {j : Fin q} (hj : t ≤ j.1) :
    aliceOwns dir t j = !dir j := by
  simp [aliceOwns, Nat.not_lt.mpr hj]

/-- Ownership of every qubit `j ≠ t` is unchanged across step `t → t + 1`. -/
theorem aliceOwns_succ_of_ne {q t : ℕ} (dir : Fin q → Bool) {j : Fin q} (hj : j.1 ≠ t) :
    aliceOwns dir (t + 1) j = aliceOwns dir t j := by
  simp only [aliceOwns]
  have hiff : j.1 < t + 1 ↔ j.1 < t := by omega
  simp only [hiff]

/-- Immediately before step `t`, the sender of qubit `t` owns it. -/
theorem aliceOwns_self {q t : ℕ} (dir : Fin q → Bool) (ht : t < q) :
    aliceOwns dir t ⟨t, ht⟩ = !dir ⟨t, ht⟩ :=
  aliceOwns_of_le dir le_rfl

/-- Immediately after step `t`, the receiver of qubit `t` owns it. -/
theorem aliceOwns_succ_self {q t : ℕ} (dir : Fin q → Bool) (ht : t < q) :
    aliceOwns dir (t + 1) ⟨t, ht⟩ = dir ⟨t, ht⟩ :=
  aliceOwns_of_lt dir (Nat.lt_succ_self t)

/-- Reversing all communication directions complements Alice's ownership predicate. -/
theorem aliceOwns_neg {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (j : Fin q) :
    aliceOwns (fun r => !dir r) t j = !aliceOwns dir t j := by
  simp only [aliceOwns]
  split_ifs <;> simp

/-- Alice's register basis at step `t`: her private workspace `ιA` paired with the message qubits
she owns at step `t`. -/
abbrev AliceReg {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (ιA : Type*) : Type _ :=
  ιA × ({j : Fin q // aliceOwns dir t j = true} → Bool)

/-- Bob's register basis at step `t`: his private workspace `ιB` paired with the message qubits
he owns at step `t`. -/
abbrev BobReg {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (ιB : Type*) : Type _ :=
  ιB × ({j : Fin q // aliceOwns dir t j = false} → Bool)

/-- Total computational basis of a `q`-qubit interactive quantum protocol with local private
workspaces `ιA` and `ιB`. -/
abbrev TotalReg (q : ℕ) (ιA ιB : Type*) : Type _ :=
  (ιA × ιB) × (Fin q → Bool)

/-- Equivalence splitting the total register `TotalReg q ιA ιB` into Alice's register and Bob's
register at step `t`. -/
@[expose] def splitEquiv {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (ιA ιB : Type*) :
    TotalReg q ιA ιB ≃ AliceReg dir t ιA × BobReg dir t ιB where
  toFun := fun ⟨⟨a, b⟩, m⟩ =>
    ((a, fun j => m j.1), (b, fun j => m j.1))
  invFun := fun ⟨⟨a, mA⟩, ⟨b, mB⟩⟩ =>
    ((a, b), fun j =>
      if h : aliceOwns dir t j = true then mA ⟨j, h⟩
      else mB ⟨j, Bool.eq_false_iff.mpr h⟩)
  left_inv := fun ⟨⟨a, b⟩, m⟩ => by
    ext
    · rfl
    · rfl
    · rename_i j
      dsimp only
      split_ifs <;> rfl
  right_inv := fun ⟨⟨a, mA⟩, ⟨b, mB⟩⟩ => by
    ext
    · rfl
    · rename_i j
      simp [j.2]
    · rfl
    · rename_i j
      simp [j.2]

/-- Forward action of `splitEquiv` on a computational basis state `((a, b), m)`. -/
@[simp] theorem splitEquiv_apply {q : ℕ} (dir : Fin q → Bool) (t : ℕ) {ιA ιB : Type*}
    (a : ιA) (b : ιB) (m : Fin q → Bool) :
    splitEquiv dir t ιA ιB ((a, b), m) = ((a, fun j => m j.1), (b, fun j => m j.1)) := rfl

/-- Workspace projection of `(splitEquiv dir t ιA ιB).symm`. -/
@[simp] theorem splitEquiv_symm_fst {q : ℕ} (dir : Fin q → Bool) (t : ℕ) {ιA ιB : Type*}
    (a : ιA) (mA : {j : Fin q // aliceOwns dir t j = true} → Bool)
    (b : ιB) (mB : {j : Fin q // aliceOwns dir t j = false} → Bool) :
    ((splitEquiv dir t ιA ιB).symm ((a, mA), (b, mB))).1 = (a, b) := rfl

/-- Message-bit projection of `(splitEquiv dir t ιA ιB).symm` on an Alice-owned qubit. -/
theorem splitEquiv_symm_snd_of_true {q : ℕ} (dir : Fin q → Bool) (t : ℕ) {ιA ιB : Type*}
    (a : ιA) (mA : {j : Fin q // aliceOwns dir t j = true} → Bool)
    (b : ιB) (mB : {j : Fin q // aliceOwns dir t j = false} → Bool)
    {j : Fin q} (hj : aliceOwns dir t j = true) :
    ((splitEquiv dir t ιA ιB).symm ((a, mA), (b, mB))).2 j = mA ⟨j, hj⟩ := by
  simp [splitEquiv, hj]

/-- Message-bit projection of `(splitEquiv dir t ιA ιB).symm` on a Bob-owned qubit. -/
theorem splitEquiv_symm_snd_of_false {q : ℕ} (dir : Fin q → Bool) (t : ℕ) {ιA ιB : Type*}
    (a : ιA) (mA : {j : Fin q // aliceOwns dir t j = true} → Bool)
    (b : ιB) (mB : {j : Fin q // aliceOwns dir t j = false} → Bool)
    {j : Fin q} (hj : aliceOwns dir t j = false) :
    ((splitEquiv dir t ιA ιB).symm ((a, mA), (b, mB))).2 j = mB ⟨j, hj⟩ := by
  simp [splitEquiv, hj]

/-- Reindexing a unitary matrix along an equivalence yields a unitary matrix. -/
@[expose] noncomputable def reindexUnitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (U : unitaryGroup α ℂ) : unitaryGroup β ℂ :=
  ⟨Matrix.reindexStarAlgEquiv ℂ ℂ e (U : Matrix α α ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU := (Matrix.mem_unitaryGroup_iff).mp U.2
    rw [← map_star, ← map_mul, hU, map_one]⟩

/-- Lift a pair of local unitaries `(U, V)` across a register splitting equivalence `e` to a
global unitary on `Ω`. -/
@[expose] noncomputable def liftBipartiteUnitary {Ω α β : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : Ω ≃ α × β) (U : unitaryGroup α ℂ) (V : unitaryGroup β ℂ) :
    unitaryGroup Ω ℂ :=
  reindexUnitary e.symm ⟨(U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ),
    Matrix.kronecker_mem_unitary U.2 V.2⟩

/-- Lifting the identity unitaries `(1, 1)` gives the global identity matrix `1`. -/
theorem liftBipartiteUnitary_one {Ω α β : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : Ω ≃ α × β) :
    (liftBipartiteUnitary e (1 : unitaryGroup α ℂ) (1 : unitaryGroup β ℂ) : Matrix Ω Ω ℂ) = 1 := by
  dsimp only [liftBipartiteUnitary, reindexUnitary]
  simp only [OneMemClass.coe_one, one_kronecker_one]
  exact map_one (Matrix.reindexStarAlgEquiv ℂ ℂ _)

/-- A two-party interactive quantum communication protocol for inputs `(x, y) ∈ X × Y` and
outputs `(a, b) ∈ A × B`, communicating `qubits` qubits along a turn schedule `dir`, with
finite-dimensional private workspaces `ιA`, `ιB` and arbitrary initial bipartite pure state
`initState` (entangled in general, or a product state when `IsUnentangled`). -/
structure QuantumProtocol (X Y A B ιA ιB : Type*)
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] where
  /-- Total number of qubits communicated across all rounds. -/
  qubits : ℕ
  /-- Direction of each communicated qubit (`false` = Alice to Bob, `true` = Bob to Alice). -/
  dir : Fin qubits → Bool
  /-- Initial bipartite pure state shared on `ιA × ιB`. -/
  initState : EuclideanSpace ℂ (ιA × ιB)
  /-- The initial state is normalized. -/
  norm_initState : ‖initState‖ = 1
  /-- Alice's local unitary at step `t ∈ {0, ..., qubits}` on input `x`. -/
  aliceStep : (t : Fin (qubits + 1)) → X → unitaryGroup (AliceReg dir t ιA) ℂ
  /-- Bob's local unitary at step `t ∈ {0, ..., qubits}` on input `y`. -/
  bobStep : (t : Fin (qubits + 1)) → Y → unitaryGroup (BobReg dir t ιB) ℂ
  /-- Alice's final local POVM on input `x` producing output `a ∈ A`. -/
  alicePOVM : X → POVM A (AliceReg dir qubits ιA)
  /-- Bob's final local POVM on input `y` producing output `b ∈ B`. -/
  bobPOVM : Y → POVM B (BobReg dir qubits ιB)

namespace QuantumProtocol

variable {X Y A B ιA ιB : Type*}
variable [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- A quantum protocol uses no prior shared entanglement if its initial state is a pure product
state `ψA ⊗ ψB`. -/
@[expose] def IsUnentangled (P : QuantumProtocol X Y A B ιA ιB) : Prop :=
  ∃ (ψA : EuclideanSpace ℂ ιA) (ψB : EuclideanSpace ℂ ιB),
    ‖ψA‖ = 1 ∧ ‖ψB‖ = 1 ∧ P.initState = prodState ψA ψB

/-- The initial full state `initState ⊗ |0...0⟩` on `TotalReg P.qubits ιA ιB`. -/
@[expose] noncomputable def initFullState (P : QuantumProtocol X Y A B ιA ιB) :
    EuclideanSpace ℂ (TotalReg P.qubits ιA ιB) :=
  prodState P.initState (ket (fun _ : Fin P.qubits => false))

theorem norm_initFullState (P : QuantumProtocol X Y A B ιA ιB) :
    ‖P.initFullState‖ = 1 := by
  rw [initFullState, norm_prodState, P.norm_initState, norm_ket, mul_one]

/-- State of the protocol after applying the first `t` local unitary layers (`0 ≤ t ≤ qubits + 1`).
-/
@[expose] noncomputable def stateAt (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    (t : ℕ) → t ≤ P.qubits + 1 → EuclideanSpace ℂ (TotalReg P.qubits ιA ιB)
  | 0, _ => P.initFullState
  | t + 1, ht =>
    unitaryEquiv (liftBipartiteUnitary (splitEquiv P.dir t ιA ιB)
      (P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x)
      (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y))
      (P.stateAt x y t (Nat.le_of_succ_le ht))

theorem norm_stateAt (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y)
    (t : ℕ) (ht : t ≤ P.qubits + 1) : ‖P.stateAt x y t ht‖ = 1 := by
  induction t with
  | zero => exact P.norm_initFullState
  | succ t ih =>
    simp only [stateAt, LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le ht)

/-- The final joint pure state of the protocol before Alice and Bob perform their final POVMs. -/
@[expose] noncomputable def finalState (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    EuclideanSpace ℂ (TotalReg P.qubits ιA ιB) :=
  P.stateAt x y (P.qubits + 1) le_rfl

theorem norm_finalState (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    ‖P.finalState x y‖ = 1 :=
  P.norm_stateAt x y (P.qubits + 1) le_rfl

/-- The final joint state reindexed as a bipartite vector in `AliceReg × BobReg`. -/
@[expose] noncomputable def finalBipartiteState (P : QuantumProtocol X Y A B ιA ιB)
    (x : X) (y : Y) :
    EuclideanSpace ℂ (AliceReg P.dir P.qubits ιA × BobReg P.dir P.qubits ιB) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA ιB) (P.finalState x y)

theorem norm_finalBipartiteState (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    ‖P.finalBipartiteState x y‖ = 1 := by
  rw [finalBipartiteState, LinearIsometryEquiv.norm_map, P.norm_finalState]

/-- Joint answer distribution produced by protocol `P` on inputs `(x, y)`. -/
@[expose] noncomputable def answers (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    PMF (A × B) :=
  ((P.alicePOVM x).kronecker (P.bobPOVM y)).measure
    (P.finalBipartiteState x y) (P.norm_finalBipartiteState x y)

/-- Error probability of quantum protocol `P` on relation `R` at inputs `(x, y)`. -/
@[expose] noncomputable def errorProb (P : QuantumProtocol X Y A B ιA ιB)
    (R : X → Y → A → B → Prop) (x : X) (y : Y) : ℝ :=
  ((P.answers x y).toOuterMeasure {ab | ¬ R x y ab.1 ab.2}).toReal

/-- Protocol `P` solves relation `R` with error at most `ε` on all inputs `(x, y)`. -/
@[expose] def Solves (P : QuantumProtocol X Y A B ιA ιB) (ε : ℝ)
    (R : X → Y → A → B → Prop) : Prop :=
  ∀ x y, P.errorProb R x y ≤ ε

/-- Winning probability of quantum protocol `P` on two-prover game `G`. -/
@[expose] noncomputable def gameWinProb (P : QuantumProtocol X Y A B ιA ιB)
    (G : TwoProverGame X Y A B) : ℝ :=
  G.answersWinProb P.answers

/-- A quantum protocol solving `G.accepts` with error `ε` wins `G` with probability at least
`1 - ε`. -/
theorem one_sub_le_gameWinProb_of_solves (P : QuantumProtocol X Y A B ιA ιB) {ε : ℝ}
    {G : TwoProverGame X Y A B} (h : P.Solves ε G.accepts) :
    1 - ε ≤ P.gameWinProb G :=
  one_sub_le_answersWinProb_of_error_le G P.answers h

/-- Real-valued probability of a specific answer pair `(a, b)` under `P.answers x y`. -/
theorem answers_apply_toReal (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) (a : A) (b : B) :
    (P.answers x y (a, b)).toReal =
      ((P.alicePOVM x).kronecker (P.bobPOVM y)).prob (P.finalBipartiteState x y) (a, b) := by
  rw [answers, POVM.measure_apply, ENNReal.toReal_ofReal (POVM.prob_nonneg _ _ _)]

/-- Explicit finite-sum formula for `P.gameWinProb G`. -/
theorem gameWinProb_eq_sum [Fintype X] [Fintype Y] (P : QuantumProtocol X Y A B ιA ιB)
    (G : TwoProverGame X Y A B) [∀ x y a b, Decidable (G.accepts x y a b)] :
    P.gameWinProb G =
      ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal *
        ∑ a : A, ∑ b : B, if G.accepts x y a b then (P.answers x y (a, b)).toReal else 0 := by
  rw [gameWinProb, TwoProverGame.answersWinProb_eq_sum]

/-- If `P.answers x y = PMF.pure (a, b)` and `R x y a b` holds, then `P.errorProb R x y = 0`. -/
theorem errorProb_eq_zero_of_answers_pure (P : QuantumProtocol X Y A B ιA ιB)
    {R : X → Y → A → B → Prop} {x : X} {y : Y} {a : A} {b : B}
    (hans : P.answers x y = PMF.pure (a, b)) (hR : R x y a b) :
    P.errorProb R x y = 0 := by
  rw [errorProb, hans]
  have hzero : (PMF.pure (a, b)).toOuterMeasure {ab | ¬ R x y ab.1 ab.2} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun ab hab hnot => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hab
    subst hab; exact hnot hR
  rw [hzero, ENNReal.toReal_zero]

/-- Convert a zero-communication `QuantumStrategy` into a `0`-qubit `QuantumProtocol` with the
exact same answer distribution. -/
@[expose] noncomputable def ofQuantumStrategy (S : QuantumStrategy X Y A B ιA ιB) :
    QuantumProtocol X Y A B ιA ιB where
  qubits := 0
  dir := Fin.elim0
  initState := S.state
  norm_initState := S.norm_state
  aliceStep _ _ := 1
  bobStep _ _ := 1
  alicePOVM x := (S.alice x).reindex (Equiv.prodUnique ιA _).symm
  bobPOVM y := (S.bob y).reindex (Equiv.prodUnique ιB _).symm

/-- `ofQuantumStrategy S` communicates `0` qubits. -/
@[simp] theorem qubits_ofQuantumStrategy (S : QuantumStrategy X Y A B ιA ιB) :
    (ofQuantumStrategy S).qubits = 0 := rfl

private theorem star_dotProduct_submatrix_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) (v : α → ℂ) :
    star (v ∘ e.symm) ⬝ᵥ (M.submatrix e.symm e.symm *ᵥ (v ∘ e.symm)) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply]

/-- `ofQuantumStrategy S` reproduces the exact answer distribution of `S`. -/
theorem answers_ofQuantumStrategy (S : QuantumStrategy X Y A B ιA ιB) (x : X) (y : Y) :
    (ofQuantumStrategy S).answers x y = S.answers x y := by
  ext ⟨a, b⟩
  simp only [answers, QuantumStrategy.answers, POVM.measure_apply]
  congr 1
  simp only [POVM.prob, POVM.kronecker]
  congr 1
  have hstate : ∀ p : AliceReg (Fin.elim0 : Fin 0 → Bool) 0 ιA ×
      BobReg (Fin.elim0 : Fin 0 → Bool) 0 ιB,
      ((ofQuantumStrategy S).finalBipartiteState x y).ofLp p = S.state.ofLp (p.1.1, p.2.1) := by
    intro ⟨⟨i, mA⟩, ⟨k, mB⟩⟩
    have hm : (splitEquiv (Fin.elim0 : Fin 0 → Bool) 0 ιA ιB).symm ((i, mA), (k, mB)) =
        ((i, k), fun j => j.elim0) := by
      ext
      · rfl
      · rfl
      · rename_i j; exact j.elim0
    change ((ofQuantumStrategy S).finalState x y).ofLp
      ((splitEquiv (Fin.elim0 : Fin 0 → Bool) 0 ιA ιB).symm ((i, mA), (k, mB))) = _
    rw [hm]
    let W := liftBipartiteUnitary (splitEquiv (Fin.elim0 : Fin 0 → Bool) 0 ιA ιB)
      (1 : unitaryGroup (AliceReg (Fin.elim0 : Fin 0 → Bool) 0 ιA) ℂ)
      (1 : unitaryGroup (BobReg (Fin.elim0 : Fin 0 → Bool) 0 ιB) ℂ)
    have hunit : (W : Matrix (TotalReg 0 ιA ιB) (TotalReg 0 ιA ιB) ℂ) = 1 := by
      dsimp only [W, liftBipartiteUnitary, reindexUnitary]
      simp only [OneMemClass.coe_one, one_kronecker_one]
      exact map_one (Matrix.reindexStarAlgEquiv ℂ ℂ _)
    change (unitaryEquiv W (prodState S.state (ket (fun _ : Fin 0 => false)))).ofLp
      ((i, k), fun j => j.elim0) = _
    rw [unitaryEquiv_apply, hunit, Matrix.one_mulVec, prodState_apply, ket_apply]
    have hfun : (fun j : Fin 0 => j.elim0 : Fin 0 → Bool) = (fun _ : Fin 0 => false) :=
      funext fun j => j.elim0
    simp [hfun]
  let e : (ιA × ιB) ≃ AliceReg (Fin.elim0 : Fin 0 → Bool) 0 ιA ×
      BobReg (Fin.elim0 : Fin 0 → Bool) 0 ιB :=
    (Equiv.prodUnique ιA _).symm.prodCongr (Equiv.prodUnique ιB _).symm
  have hvec : ((ofQuantumStrategy S).finalBipartiteState x y).ofLp = S.state.ofLp ∘ e.symm := by
    funext p; exact hstate p
  rw [hvec]
  change star (S.state.ofLp ∘ e.symm) ⬝ᵥ
    ((((S.alice x).effect a).submatrix (Equiv.prodUnique ιA _).symm.symm
        (Equiv.prodUnique ιA _).symm.symm ⊗ₖ
      ((S.bob y).effect b).submatrix (Equiv.prodUnique ιB _).symm.symm
        (Equiv.prodUnique ιB _).symm.symm) *ᵥ (S.state.ofLp ∘ e.symm)) = _
  have hsub : ((S.alice x).effect a).submatrix (Equiv.prodUnique ιA _).symm.symm
        (Equiv.prodUnique ιA _).symm.symm ⊗ₖ
      ((S.bob y).effect b).submatrix (Equiv.prodUnique ιB _).symm.symm
        (Equiv.prodUnique ιB _).symm.symm =
      ((S.alice x).effect a ⊗ₖ (S.bob y).effect b).submatrix e.symm e.symm := by
    ext ⟨⟨i, mA⟩, ⟨k, mB⟩⟩ ⟨⟨i', mA'⟩, ⟨k', mB'⟩⟩
    rfl
  rw [hsub]
  exact star_dotProduct_submatrix_mulVec_eq e
    ((S.alice x).effect a ⊗ₖ (S.bob y).effect b) S.state.ofLp

/-- Error probability of `ofQuantumStrategy S` equals the error probability of `S`. -/
theorem errorProb_ofQuantumStrategy (S : QuantumStrategy X Y A B ιA ιB)
    (R : X → Y → A → B → Prop) (x : X) (y : Y) :
    (ofQuantumStrategy S).errorProb R x y =
      ((S.answers x y).toOuterMeasure {ab | ¬ R x y ab.1 ab.2}).toReal := by
  rw [errorProb, answers_ofQuantumStrategy]

/-- Build a `0`-qubit unentangled `QuantumProtocol` from deterministic local functions `(f, g)`. -/
noncomputable def ofDeterministic [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    QuantumProtocol X Y A B (Fin 1) (Fin 1) :=
  ofQuantumStrategy (QuantumStrategy.ofDeterministic f g)

theorem isUnentangled_ofDeterministic [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    (ofDeterministic f g).IsUnentangled := by
  refine ⟨ket (0 : Fin 1), ket (0 : Fin 1), norm_ket 0, norm_ket 0, ?_⟩
  rw [prodState_ket]
  rfl

theorem answers_ofDeterministic [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B)
    (x : X) (y : Y) : (ofDeterministic f g).answers x y = PMF.pure (f x, g y) := by
  rw [ofDeterministic, answers_ofQuantumStrategy, QuantumStrategy.answers_ofDeterministic]

/-- A `0`-qubit quantum protocol induces a `QuantumStrategy` with the exact same answer
distribution (absorbing the step-0 local unitaries into the final POVMs). -/
noncomputable def toQuantumStrategy (P : QuantumProtocol X Y A B ιA ιB) (hq : P.qubits = 0) :
    QuantumStrategy X Y A B (AliceReg P.dir P.qubits ιA) (BobReg P.dir P.qubits ιB) where
  state := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA ιB) P.initFullState
  norm_state := by rw [LinearIsometryEquiv.norm_map, P.norm_initFullState]
  alice x :=
    let eA : AliceReg P.dir 0 ιA ≃ AliceReg P.dir P.qubits ιA :=
      Equiv.prodCongr (Equiv.refl ιA)
        (Equiv.piCongrLeft' (fun _ => Bool)
          (Equiv.subtypeEquivRight fun j =>
            iff_of_eq (congrArg (fun k => aliceOwns P.dir k j = true) hq.symm)))
    let U := reindexUnitary eA (P.aliceStep ⟨0, Nat.zero_lt_succ _⟩ x)
    (P.alicePOVM x).comap (U : Matrix _ _ ℂ) U.2
  bob y :=
    let eB : BobReg P.dir 0 ιB ≃ BobReg P.dir P.qubits ιB :=
      Equiv.prodCongr (Equiv.refl ιB)
        (Equiv.piCongrLeft' (fun _ => Bool)
          (Equiv.subtypeEquivRight fun j =>
            iff_of_eq (congrArg (fun k => aliceOwns P.dir k j = false) hq.symm)))
    let V := reindexUnitary eB (P.bobStep ⟨0, Nat.zero_lt_succ _⟩ y)
    (P.bobPOVM y).comap (V : Matrix _ _ ℂ) V.2

/-- A `0`-qubit quantum protocol has the exact same answer distribution as its induced
`QuantumStrategy`. -/
theorem answers_eq_toQuantumStrategy (P : QuantumProtocol X Y A B ιA ιB) (hq : P.qubits = 0)
    (x : X) (y : Y) : (P.toQuantumStrategy hq).answers x y = P.answers x y := by
  cases P with
  | mk qubits dir initState norm_initState aliceStep bobStep alicePOVM bobPOVM =>
    dsimp only at hq
    subst hq
    ext ⟨a, b⟩
    simp only [QuantumStrategy.answers, answers, POVM.measure_apply]
    congr 1
    simp only [POVM.prob, POVM.kronecker, toQuantumStrategy, POVM.comap,
      finalBipartiteState, finalState, stateAt]
    congr 1
    set U : Matrix (AliceReg dir 0 ιA) (AliceReg dir 0 ιA) ℂ :=
      (aliceStep ⟨0, Nat.zero_lt_succ 0⟩ x).1
    set V : Matrix (BobReg dir 0 ιB) (BobReg dir 0 ιB) ℂ :=
      (bobStep ⟨0, Nat.zero_lt_succ 0⟩ y).1
    set e := splitEquiv dir 0 ιA ιB
    set v : TotalReg 0 ιA ιB → ℂ :=
      (prodState initState (ket (fun _ : Fin 0 => false))).ofLp
    have hU' : (reindexUnitary (Equiv.prodCongr (Equiv.refl ιA)
        (Equiv.piCongrLeft' (fun _ => Bool)
          (Equiv.subtypeEquivRight fun j =>
            iff_of_eq (congrArg (fun k => aliceOwns dir k j = true) rfl))))
        (aliceStep ⟨0, Nat.zero_lt_succ 0⟩ x) : Matrix _ _ ℂ) = U := by
      ext ⟨i, m⟩ ⟨i', m'⟩; rfl
    have hV' : (reindexUnitary (Equiv.prodCongr (Equiv.refl ιB)
        (Equiv.piCongrLeft' (fun _ => Bool)
          (Equiv.subtypeEquivRight fun j =>
            iff_of_eq (congrArg (fun k => aliceOwns dir k j = false) rfl))))
        (bobStep ⟨0, Nat.zero_lt_succ 0⟩ y) : Matrix _ _ ℂ) = V := by
      ext ⟨i, m⟩ ⟨i', m'⟩; rfl
    rw [hU', hV']
    have hmul : (Uᴴ * (alicePOVM x).effect a * U) ⊗ₖ (Vᴴ * (bobPOVM y).effect b * V) =
        (U ⊗ₖ V)ᴴ * ((alicePOVM x).effect a ⊗ₖ (bobPOVM y).effect b) * (U ⊗ₖ V) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [hmul]
    have hvec : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (unitaryEquiv (liftBipartiteUnitary e (aliceStep ⟨0, Nat.zero_lt_succ 0⟩ x)
            (bobStep ⟨0, Nat.zero_lt_succ 0⟩ y))
          (prodState initState (ket (fun _ : Fin 0 => false))))).ofLp =
        (U ⊗ₖ V) *ᵥ (v ∘ e.symm) := by
      funext p
      change ((Matrix.reindex e.symm e.symm (U ⊗ₖ V)) *ᵥ v) (e.symm p) =
        ((U ⊗ₖ V) *ᵥ (v ∘ e.symm)) p
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
      simpa [Function.comp_apply, Equiv.symm_apply_apply] using
        e.sum_comp fun q => (U ⊗ₖ V) p q * v (e.symm q)
    change star (v ∘ e.symm) ⬝ᵥ
        (((U ⊗ₖ V)ᴴ * ((alicePOVM x).effect a ⊗ₖ (bobPOVM y).effect b) * (U ⊗ₖ V)) *ᵥ
          (v ∘ e.symm)) =
      star (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (unitaryEquiv (liftBipartiteUnitary e (aliceStep ⟨0, Nat.zero_lt_succ 0⟩ x)
            (bobStep ⟨0, Nat.zero_lt_succ 0⟩ y))
          (prodState initState (ket (fun _ : Fin 0 => false))))).ofLp ⬝ᵥ
        (((alicePOVM x).effect a ⊗ₖ (bobPOVM y).effect b) *ᵥ
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
            (unitaryEquiv (liftBipartiteUnitary e (aliceStep ⟨0, Nat.zero_lt_succ 0⟩ x)
                (bobStep ⟨0, Nat.zero_lt_succ 0⟩ y))
              (prodState initState (ket (fun _ : Fin 0 => false))))).ofLp)
    rw [hvec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- Reindex the private workspaces of a `QuantumProtocol` along equivalences `eA` and `eB`. -/
noncomputable def reindex {ιA' ιB' : Type*}
    [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (P : QuantumProtocol X Y A B ιA ιB) (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') :
    QuantumProtocol X Y A B ιA' ιB' where
  qubits := P.qubits
  dir := P.dir
  initState := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eA.prodCongr eB) P.initState
  norm_initState := by rw [LinearIsometryEquiv.norm_map, P.norm_initState]
  aliceStep t x :=
    reindexUnitary
      (eA.prodCongr (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir t j = true} → Bool)))
      (P.aliceStep t x)
  bobStep t y :=
    reindexUnitary
      (eB.prodCongr (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir t j = false} → Bool)))
      (P.bobStep t y)
  alicePOVM x := (P.alicePOVM x).reindex
    (eA.prodCongr (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir P.qubits j = true} → Bool)))
  bobPOVM y := (P.bobPOVM y).reindex
    (eB.prodCongr (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir P.qubits j = false} → Bool)))

/-- Relabelling private workspaces preserves the answer distribution. -/
theorem answers_reindex {ιA' ιB' : Type*}
    [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (P : QuantumProtocol X Y A B ιA ιB) (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (x : X) (y : Y) :
    (P.reindex eA eB).answers x y = P.answers x y := by
  let eTot : TotalReg P.qubits ιA ιB ≃ TotalReg P.qubits ιA' ιB' :=
    (eA.prodCongr eB).prodCongr (Equiv.refl (Fin P.qubits → Bool))
  have hstate : ∀ (t : ℕ) (ht : t ≤ P.qubits + 1),
      (P.reindex eA eB).stateAt x y t ht =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eTot (P.stateAt x y t ht) := by
    intro t ht
    induction t with
    | zero =>
      ext ⟨⟨a', b'⟩, m⟩
      change (prodState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eA.prodCongr eB) P.initState)
          (ket (fun _ : Fin P.qubits => false))).ofLp ((a', b'), m) =
        (prodState P.initState (ket (fun _ : Fin P.qubits => false))).ofLp
          ((eA.symm a', eB.symm b'), m)
      rw [prodState_apply, prodState_apply]
      rfl
    | succ t ih =>
      change unitaryEquiv (liftBipartiteUnitary (splitEquiv P.dir t ιA' ιB')
          ((P.reindex eA eB).aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x)
          ((P.reindex eA eB).bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y))
          ((P.reindex eA eB).stateAt x y t (Nat.le_of_succ_le ht)) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eTot
          (unitaryEquiv (liftBipartiteUnitary (splitEquiv P.dir t ιA ιB)
            (P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x)
            (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y))
            (P.stateAt x y t (Nat.le_of_succ_le ht)))
      rw [ih (Nat.le_of_succ_le ht)]
      ext p'
      change (((liftBipartiteUnitary (splitEquiv P.dir t ιA' ιB')
        ((P.reindex eA eB).aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x)
        ((P.reindex eA eB).bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y) : Matrix _ _ ℂ) *ᵥ
        ((P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp ∘ eTot.symm)) p') =
        (((liftBipartiteUnitary (splitEquiv P.dir t ιA ιB)
          (P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x)
          (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y) : Matrix _ _ ℂ) *ᵥ
          (P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp) (eTot.symm p'))
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      rw [← eTot.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      change (((P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x).1
          (eA.symm p'.1.1, fun j : {j // aliceOwns P.dir t j = true} => p'.2 j.1)
          (eA.symm (eA q.1.1), fun j : {j // aliceOwns P.dir t j = true} => q.2 j.1) *
        (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y).1
          (eB.symm p'.1.2, fun j : {j // aliceOwns P.dir t j = false} => p'.2 j.1)
          (eB.symm (eB q.1.2), fun j : {j // aliceOwns P.dir t j = false} => q.2 j.1)) *
        (P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp (eTot.symm (eTot q))) =
        (((P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x).1
          (eA.symm p'.1.1, fun j : {j // aliceOwns P.dir t j = true} => p'.2 j.1)
          (q.1.1, fun j : {j // aliceOwns P.dir t j = true} => q.2 j.1) *
        (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y).1
          (eB.symm p'.1.2, fun j : {j // aliceOwns P.dir t j = false} => p'.2 j.1)
          (q.1.2, fun j : {j // aliceOwns P.dir t j = false} => q.2 j.1)) *
        (P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp q)
      simp only [Equiv.symm_apply_apply]
  ext ⟨a, b⟩
  simp only [answers, POVM.measure_apply]
  congr 1
  simp only [POVM.prob, POVM.kronecker, finalBipartiteState, finalState]
  let eA' := eA.prodCongr
    (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir P.qubits j = true} → Bool))
  let eB' := eB.prodCongr
    (Equiv.refl ({j : Fin P.qubits // aliceOwns P.dir P.qubits j = false} → Bool))
  have hbip : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA' ιB')
      ((P.reindex eA eB).stateAt x y (P.qubits + 1) le_rfl)).ofLp =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA ιB)
        (P.stateAt x y (P.qubits + 1) le_rfl)).ofLp ∘ (eA'.prodCongr eB').symm := by
    rw [hstate (P.qubits + 1) le_rfl]
    funext ⟨⟨a', mA⟩, ⟨b', mB⟩⟩
    change (P.stateAt x y (P.qubits + 1) le_rfl).ofLp _ =
      (P.stateAt x y (P.qubits + 1) le_rfl).ofLp _
    congr 1
  change (star (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA' ιB')
      ((P.reindex eA eB).stateAt x y (P.qubits + 1) le_rfl)).ofLp ⬝ᵥ
    ((((P.alicePOVM x).effect a).submatrix eA'.symm eA'.symm ⊗ₖ
      ((P.bobPOVM y).effect b).submatrix eB'.symm eB'.symm) *ᵥ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA' ιB')
        ((P.reindex eA eB).stateAt x y (P.qubits + 1) le_rfl)).ofLp)).re = _
  rw [hbip]
  congr 1
  have hsub : (((P.alicePOVM x).effect a).submatrix eA'.symm eA'.symm ⊗ₖ
      ((P.bobPOVM y).effect b).submatrix eB'.symm eB'.symm) =
      ((P.alicePOVM x).effect a ⊗ₖ (P.bobPOVM y).effect b).submatrix
        (eA'.prodCongr eB').symm (eA'.prodCongr eB').symm := by
    ext ⟨⟨i, mA⟩, ⟨k, mB⟩⟩ ⟨⟨i', mA'⟩, ⟨k', mB'⟩⟩
    rfl
  rw [hsub]
  exact star_dotProduct_submatrix_mulVec_eq (eA'.prodCongr eB')
    ((P.alicePOVM x).effect a ⊗ₖ (P.bobPOVM y).effect b)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv P.dir P.qubits ιA ιB)
      (P.stateAt x y (P.qubits + 1) le_rfl)).ofLp

end QuantumProtocol

/-- A two-way quantum communication protocol without shared entanglement and with public
randomness: a distribution over unentangled `QuantumProtocol`s with communication bounded by
`qubits`. -/
structure PublicCoinQuantumProtocol (X Y A B : Type*) [Fintype A] [Fintype B] where
  /-- Sample space for the shared public randomness. -/
  rand : Type
  /-- Distribution of the shared public randomness. -/
  coin : PMF rand
  /-- Worst-case communication cost in qubits. -/
  qubits : ℕ
  /-- Alice's local workspace dimension for each public coin value. -/
  dimA : rand → ℕ
  /-- Bob's local workspace dimension for each public coin value. -/
  dimB : rand → ℕ
  /-- The unentangled quantum protocol executed for each public coin value. -/
  proto : (r : rand) → QuantumProtocol X Y A B (Fin (dimA r)) (Fin (dimB r))
  /-- Every branch uses no prior shared entanglement. -/
  unentangled : ∀ r, (proto r).IsUnentangled
  /-- Every branch communicates at most `qubits` qubits. -/
  qubits_le : ∀ r, (proto r).qubits ≤ qubits

namespace PublicCoinQuantumProtocol

variable {X Y A B : Type*} [Fintype A] [Fintype B]

/-- Joint answer distribution of a public-coin unentangled quantum protocol on `(x, y)`. -/
@[expose] noncomputable def answers (P : PublicCoinQuantumProtocol X Y A B) (x : X) (y : Y) :
    PMF (A × B) :=
  P.coin.bind fun r => (P.proto r).answers x y

/-- Error probability of a public-coin unentangled quantum protocol on relation `R` at `(x, y)`. -/
@[expose] noncomputable def errorProb (P : PublicCoinQuantumProtocol X Y A B)
    (R : X → Y → A → B → Prop) (x : X) (y : Y) : ℝ :=
  ((P.answers x y).toOuterMeasure {ab | ¬ R x y ab.1 ab.2}).toReal

/-- A public-coin unentangled quantum protocol solves relation `R` with error at most `ε`. -/
@[expose] def Solves (P : PublicCoinQuantumProtocol X Y A B) (ε : ℝ)
    (R : X → Y → A → B → Prop) : Prop :=
  ∀ x y, P.errorProb R x y ≤ ε

/-- Winning probability of a public-coin unentangled quantum protocol on a two-prover game `G`. -/
@[expose] noncomputable def gameWinProb (P : PublicCoinQuantumProtocol X Y A B)
    (G : TwoProverGame X Y A B) : ℝ :=
  G.answersWinProb P.answers

/-- Lift a single unentangled quantum protocol to a public-coin protocol using trivial coins. -/
noncomputable def ofUnentangled {dA dB : ℕ}
    (P : QuantumProtocol X Y A B (Fin dA) (Fin dB)) (hU : P.IsUnentangled) :
    PublicCoinQuantumProtocol X Y A B where
  rand := Unit
  coin := PMF.pure ()
  qubits := P.qubits
  dimA _ := dA
  dimB _ := dB
  proto _ := P
  unentangled _ := hU
  qubits_le _ := le_rfl

theorem answers_ofUnentangled {dA dB : ℕ}
    (P : QuantumProtocol X Y A B (Fin dA) (Fin dB)) (hU : P.IsUnentangled) (x : X) (y : Y) :
    (ofUnentangled P hU).answers x y = P.answers x y := by
  rw [answers, ofUnentangled, PMF.pure_bind]

/-- A public-coin quantum protocol solving `G.accepts` with error `ε` wins `G` with probability
at least `1 - ε`. -/
theorem one_sub_le_gameWinProb_of_solves (P : PublicCoinQuantumProtocol X Y A B) {ε : ℝ}
    {G : TwoProverGame X Y A B} (h : P.Solves ε G.accepts) :
    1 - ε ≤ P.gameWinProb G :=
  one_sub_le_answersWinProb_of_error_le G P.answers h

/-- A public-coin quantum protocol's game winning probability is bounded by any uniform bound
`M ≥ 0` on its constituent unentangled protocols. -/
theorem gameWinProb_le_of_forall (P : PublicCoinQuantumProtocol X Y A B)
    {G : TwoProverGame X Y A B} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r ∈ P.coin.support, (P.proto r).gameWinProb G ≤ M) :
    P.gameWinProb G ≤ M := by
  rw [gameWinProb]
  exact answersWinProb_bind_le G P.coin (fun r => (P.proto r).answers) hM h

end PublicCoinQuantumProtocol

/-- Entanglement-assisted two-way quantum communication complexity `Q*_2(R)` at error `ε`. -/
noncomputable def entangledComplexity {X Y A B : Type*} [Fintype A] [Fintype B]
    (ε : ℝ) (R : X → Y → A → B → Prop) : ℕ∞ :=
  ⨅ (dA : ℕ) (dB : ℕ)
    (P : {P : QuantumProtocol X Y A B (Fin dA) (Fin dB) // P.Solves ε R}),
    (P.1.qubits : ℕ∞)

/-- Two-way quantum communication complexity without shared entanglement and without public
randomness `Q_2(R)` at error `ε`. -/
noncomputable def quantumComplexity {X Y A B : Type*} [Fintype A] [Fintype B]
    (ε : ℝ) (R : X → Y → A → B → Prop) : ℕ∞ :=
  ⨅ (dA : ℕ) (dB : ℕ)
    (P : {P : QuantumProtocol X Y A B (Fin dA) (Fin dB) // P.IsUnentangled ∧ P.Solves ε R}),
    (P.1.qubits : ℕ∞)

/-- Two-way quantum communication complexity without shared entanglement and with public
randomness `Q_2^{pub}(R)` at error `ε`. -/
noncomputable def quantumPubComplexity {X Y A B : Type*} [Fintype A] [Fintype B]
    (ε : ℝ) (R : X → Y → A → B → Prop) : ℕ∞ :=
  ⨅ P : {P : PublicCoinQuantumProtocol X Y A B // P.Solves ε R}, (P.1.qubits : ℕ∞)

theorem entangledComplexity_le {X Y A B ιA ιB : Type*} [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ε : ℝ} {R : X → Y → A → B → Prop} (P : QuantumProtocol X Y A B ιA ιB)
    (hP : P.Solves ε R) : entangledComplexity ε R ≤ P.qubits := by
  let eA := Fintype.equivFin ιA
  let eB := Fintype.equivFin ιB
  have hsol : (P.reindex eA eB).Solves ε R := by
    intro x y
    change (((P.reindex eA eB).answers x y).toOuterMeasure {ab | ¬ R x y ab.1 ab.2}).toReal ≤ ε
    rw [P.answers_reindex eA eB]
    exact hP x y
  unfold entangledComplexity
  exact ENat.iInf₂_subtype_natCast_le
    (R := fun dA dB (Q : QuantumProtocol X Y A B (Fin dA) (Fin dB)) => Q.Solves ε R)
    (g := fun _ _ Q => Q.qubits) hsol

theorem quantumComplexity_le {X Y A B : Type*} [Fintype A] [Fintype B]
    {dA dB : ℕ} {ε : ℝ} {R : X → Y → A → B → Prop}
    (P : QuantumProtocol X Y A B (Fin dA) (Fin dB))
    (hU : P.IsUnentangled) (hP : P.Solves ε R) : quantumComplexity ε R ≤ P.qubits := by
  unfold quantumComplexity
  exact ENat.iInf₂_subtype_natCast_le
    (g := fun _ _ (Q : QuantumProtocol X Y A B _ _) => Q.qubits) ⟨hU, hP⟩

theorem quantumPubComplexity_le {X Y A B : Type*} [Fintype A] [Fintype B]
    {ε : ℝ} {R : X → Y → A → B → Prop}
    (P : PublicCoinQuantumProtocol X Y A B) (hP : P.Solves ε R) :
    quantumPubComplexity ε R ≤ P.qubits :=
  ENat.iInf_subtype_natCast_le hP

theorem quantumPubComplexity_le_quantumComplexity {X Y A B : Type*} [Fintype A] [Fintype B]
    (ε : ℝ) (R : X → Y → A → B → Prop) :
    quantumPubComplexity ε R ≤ quantumComplexity ε R := by
  unfold quantumComplexity
  refine ENat.le_iInf₂_subtype_natCast_iff.mpr fun dA dB P ⟨hU, hS⟩ => ?_
  have hS' : (PublicCoinQuantumProtocol.ofUnentangled P hU).Solves ε R := fun x y => by
    change (((PublicCoinQuantumProtocol.ofUnentangled P hU).answers x y).toOuterMeasure
      {ab | ¬ R x y ab.1 ab.2}).toReal ≤ ε
    rw [PublicCoinQuantumProtocol.answers_ofUnentangled]
    exact hS x y
  exact quantumPubComplexity_le (PublicCoinQuantumProtocol.ofUnentangled P hU) hS'

theorem le_quantumPubComplexity_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {ε : ℝ} {R : X → Y → A → B → Prop} {k : ℕ∞} :
    k ≤ quantumPubComplexity ε R ↔
      ∀ P : PublicCoinQuantumProtocol X Y A B, P.Solves ε R → k ≤ P.qubits :=
  ENat.le_iInf_subtype_natCast_iff

theorem le_entangledComplexity_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {ε : ℝ} {R : X → Y → A → B → Prop} {k : ℕ∞} :
    k ≤ entangledComplexity ε R ↔
      ∀ dA dB (P : QuantumProtocol X Y A B (Fin dA) (Fin dB)), P.Solves ε R → k ≤ P.qubits :=
  ENat.le_iInf₂_subtype_natCast_iff

theorem entangledComplexity_eq_zero_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {ε : ℝ} {R : X → Y → A → B → Prop} :
    entangledComplexity ε R = 0 ↔
      ∃ (dA dB : ℕ) (P : QuantumProtocol X Y A B (Fin dA) (Fin dB)),
        P.Solves ε R ∧ P.qubits = 0 := by
  unfold entangledComplexity
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) by rfl,
    ENat.iInf₂_subtype_natCast_le_natCast_iff]
  simp only [Nat.le_zero]

/-! ### Non-signaling correlations and the PR-box -/

/-- A zero-communication non-signaling correlation (Popescu–Rohrlich 1994): joint answer
distributions `answers x y` whose Alice marginal depends only on `x` and whose Bob marginal
depends only on `y`. -/
@[ext] structure NonSignalingStrategy (X Y A B : Type*) where
  /-- Joint distribution of `(a, b)` given inputs `(x, y)`. -/
  answers : X → Y → PMF (A × B)
  /-- Alice's marginal distribution does not depend on Bob's input `y`. -/
  alice_marginal_eq : ∀ x y₁ y₂, (answers x y₁).map Prod.fst = (answers x y₂).map Prod.fst
  /-- Bob's marginal distribution does not depend on Alice's input `x`. -/
  bob_marginal_eq : ∀ x₁ x₂ y, (answers x₁ y).map Prod.snd = (answers x₂ y).map Prod.snd

namespace NonSignalingStrategy

variable {X Y A B : Type*}

/-- Error probability of a non-signaling correlation on relation `R` at `(x, y)`. -/
@[expose] noncomputable def errorProb (S : NonSignalingStrategy X Y A B)
    (R : X → Y → A → B → Prop) (x : X) (y : Y) : ℝ :=
  ((S.answers x y).toOuterMeasure {ab | ¬ R x y ab.1 ab.2}).toReal

/-- A non-signaling correlation solves relation `R` with error at most `ε`. -/
@[expose] def Solves (S : NonSignalingStrategy X Y A B) (ε : ℝ)
    (R : X → Y → A → B → Prop) : Prop :=
  ∀ x y, S.errorProb R x y ≤ ε

/-- Winning probability of a non-signaling correlation on two-prover game `G`. -/
@[expose] noncomputable def gameWinProb (S : NonSignalingStrategy X Y A B)
    (G : TwoProverGame X Y A B) : ℝ :=
  G.answersWinProb S.answers

/-- Independent `n`-fold parallel repetition of a non-signaling correlation. -/
noncomputable def pow [Finite A] [Finite B] (S : NonSignalingStrategy X Y A B) (n : ℕ) :
    NonSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) where
  answers x y :=
    (Probability.PMF.pi fun i => S.answers (x i) (y i)).map fun ab =>
      (fun i => (ab i).1, fun i => (ab i).2)
  alice_marginal_eq x y₁ y₂ := by
    have h (y : Fin n → Y) :
        ((Probability.PMF.pi fun i => S.answers (x i) (y i)).map fun ab =>
            (fun i => (ab i).1, fun i => (ab i).2)).map Prod.fst =
          Probability.PMF.pi fun i => (S.answers (x i) (y i)).map Prod.fst := by
      rw [PMF.map_comp]
      exact (Probability.PMF.pi_map (fun i => S.answers (x i) (y i)) (fun _ => Prod.fst)).symm
    rw [h y₁, h y₂]
    congr 1; funext i; exact S.alice_marginal_eq (x i) (y₁ i) (y₂ i)
  bob_marginal_eq x₁ x₂ y := by
    have h (x : Fin n → X) :
        ((Probability.PMF.pi fun i => S.answers (x i) (y i)).map fun ab =>
            (fun i => (ab i).1, fun i => (ab i).2)).map Prod.snd =
          Probability.PMF.pi fun i => (S.answers (x i) (y i)).map Prod.snd := by
      rw [PMF.map_comp]
      exact (Probability.PMF.pi_map (fun i => S.answers (x i) (y i)) (fun _ => Prod.snd)).symm
    rw [h x₁, h x₂]
    congr 1; funext i; exact S.bob_marginal_eq (x₁ i) (x₂ i) (y i)

end NonSignalingStrategy

/-- Relation `R` has zero non-signaling communication complexity (`Q^{NS}(R) = 0`) at error `ε`
if a zero-communication non-signaling correlation solves `R` with error at most `ε`. -/
@[expose] def HasZeroNonSignalingComplexity {X Y A B : Type*} (ε : ℝ) (R : X → Y → A → B → Prop) :
    Prop :=
  ∃ S : NonSignalingStrategy X Y A B, S.Solves ε R

/-- Every zero-communication entanglement-assisted `QuantumStrategy` satisfies the no-signaling
conditions (marginals depend only on each player's own input). -/
noncomputable def quantumStrategyToNonSignaling {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) : NonSignalingStrategy X Y A B where
  answers := S.answers
  alice_marginal_eq x y₁ y₂ := by
    classical
    ext a
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsum (y : Y) :
        ∑ a' : A, ∑ b : B, (if a = a' then S.answers x y (a', b) else 0) =
          ENNReal.ofReal
            (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
              S.state.ofLp)).re := by
      have hite : ∀ a' : A,
          (∑ b : B, if a = a' then S.answers x y (a', b) else 0) =
            if a = a' then ∑ b : B, S.answers x y (a', b) else 0 := by
        intro a'; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true, QuantumStrategy.answers_apply]
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun b =>
          (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re)
        fun b _ => ((S.alice x).kronecker (S.bob y)).prob_nonneg S.state (a, b)]
      congr 1
      rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec]
      have hkr : ∑ b : B, (S.alice x).effect a ⊗ₖ (S.bob y).effect b =
          (S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ) := by
        rw [← (S.bob y).sum_effect]
        ext ⟨i, k⟩ ⟨i', k'⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hkr]
    rw [hsum y₁, hsum y₂]
  bob_marginal_eq x₁ x₂ y := by
    classical
    ext b
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hsum (x : X) :
        ∑ a : A, ∑ b' : B, (if b = b' then S.answers x y (a, b') else 0) =
          ENNReal.ofReal
            (star S.state.ofLp ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b) *ᵥ
              S.state.ofLp)).re := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, QuantumStrategy.answers_apply]
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun a =>
          (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re)
        fun a _ => ((S.alice x).kronecker (S.bob y)).prob_nonneg S.state (a, b)]
      congr 1
      rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec]
      have hkr : ∑ a : A, (S.alice x).effect a ⊗ₖ (S.bob y).effect b =
          (1 : Matrix ι ι ℂ) ⊗ₖ (S.bob y).effect b := by
        rw [← (S.alice x).sum_effect]
        ext ⟨i, k⟩ ⟨i', k'⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [hkr]
    rw [hsum x₁, hsum x₂]

/-- The Popescu–Rohrlich (PR) box: the perfect non-signaling correlation for the CHSH game.
On inputs `(x, y) ∈ Bool × Bool`, it outputs a uniformly random pair `(a, b)` satisfying
`a ⊕ b = x ∧ y`. -/
noncomputable def prBox : NonSignalingStrategy Bool Bool Bool Bool where
  answers x y := (Probability.PMF.uniformOfFintype Bool).map fun a => (a, a ^^ (x && y))
  alice_marginal_eq x y₁ y₂ := by
    simp [PMF.map_comp, Function.comp_def]
  bob_marginal_eq x₁ x₂ y := by
    ext b
    simp only [PMF.map_comp, Function.comp_def, PMF.map_apply, tsum_fintype,
      Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.sum_bool]
    cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> simp

/-- The `n`-fold independent PR-box solves `chsh.pow n` with zero error (`Q^{NS}(CHSH^n) = 0`). -/
noncomputable def prBoxPow (n : ℕ) :
    NonSignalingStrategy (Fin n → Bool) (Fin n → Bool) (Fin n → Bool) (Fin n → Bool) :=
  prBox.pow n

theorem prBoxPow_solves_chshPow (n : ℕ) :
    (prBoxPow n).Solves 0 (TwoProverGame.chsh.pow n).accepts := by
  intro x y
  have hzero : ((prBoxPow n).answers x y).toOuterMeasure
      {ab | ¬ (TwoProverGame.chsh.pow n).accepts x y ab.1 ab.2} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun ⟨a, b⟩ hsupp hnot => ?_
    apply hnot
    rw [prBoxPow, NonSignalingStrategy.pow, PMF.mem_support_map_iff] at hsupp
    obtain ⟨ab, hab, habEq⟩ := hsupp
    rcases Prod.mk.inj habEq with ⟨rfl, rfl⟩
    rw [Probability.PMF.mem_support_pi_iff] at hab
    intro i
    have hi := hab i
    rw [prBox, PMF.mem_support_map_iff] at hi
    obtain ⟨a₀, _, heq⟩ := hi
    change ((ab i).1 ^^ (ab i).2) = (x i && y i)
    rw [← heq]
    cases a₀ <;> cases x i <;> cases y i <;> rfl
  simp [NonSignalingStrategy.errorProb, hzero]

theorem hasZeroNonSignalingComplexity_chshPow (n : ℕ) :
    HasZeroNonSignalingComplexity 0 (TwoProverGame.chsh.pow n).accepts :=
  ⟨prBoxPow n, prBoxPow_solves_chshPow n⟩

/-! ### Non-local relations from one-way protocols, Deutsch–Jozsa, and Hidden Matching -/

/-- Conversion of a one-way quantum communication protocol (`body.tex:17-19`, [BCMdW10] Section 4):
measuring `(U_A(x)^T ⊗ U_B(y)) |ψ⟩` in the computational basis on the maximally entangled state
`|ψ⟩ = 2^{-q/2} ∑_i |i⟩|i⟩` yields `(k, l)` with probability `2^{-q} |⟨l| U_B(y) U_A(x) |k⟩|²`. -/
theorem oneWay_nonLocal_prob_eq (q : ℕ)
    (UA UB : Matrix (BitString q) (BitString q) ℂ) (k l : BitString q) :
    ‖(((UAᵀ ⊗ₖ UB) *ᵥ (maxEntangled (BitString q)).ofLp) (k, l))‖ ^ 2 =
      ((2 : ℝ) ^ q)⁻¹ * ‖(UB * UA) l k‖ ^ 2 := by
  have hamp : ((UAᵀ ⊗ₖ UB) *ᵥ (maxEntangled (BitString q)).ofLp) (k, l) =
      (((Real.sqrt (Fintype.card (BitString q)))⁻¹ : ℝ) : ℂ) * (UB * UA) l k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, maxEntangled_apply,
      Fintype.sum_prod_type, Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hamp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_cast

/-- Bitwise GF(2) inner product of two `m`-bit strings (`body.tex:21`). -/
@[expose] def bitInner {m : ℕ} (a b : BitString m) : Bool :=
  (Finset.univ.filter fun i : Fin m => a i && b i).card % 2 == 1

/-- Bitwise XOR of two `m`-bit strings (`body.tex:21`). -/
@[expose] def bitXor {m : ℕ} (a b : BitString m) : BitString m :=
  fun i => a i ^^ b i

/-- Hamming weight of the bitwise XOR `|x ⊕ y|` (`body.tex:24`). -/
@[expose] def hammingDist {n : ℕ} (x y : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Promise predicate for the Non-local Deutsch–Jozsa problem (`body.tex:23-25`, [BCT99]):
either `x = y` or `|x ⊕ y| = n / 2` (with `n = 2^m`). -/
@[expose] def NonLocalDeutschJozsaPromise (m : ℕ) (x y : BitString (2 ^ m)) : Prop :=
  x = y ∨ 2 * hammingDist x y = 2 ^ m

/-- **Definition 1** (Non-local Deutsch–Jozsa problem, `body.tex:23-25`, [BCT99]):
given promised inputs `x, y ∈ {0,1}^{2^m}`, Alice outputs `a ∈ {0,1}^m` and Bob outputs
`b ∈ {0,1}^m` such that `a = b` when `x = y`, and `a ≠ b` when `|x ⊕ y| = 2^m / 2`. -/
@[expose] def NonLocalDeutschJozsa (m : ℕ)
    (x y : BitString (2 ^ m)) (a b : BitString m) : Prop :=
  (x = y → a = b) ∧ (2 * hammingDist x y = 2 ^ m → a ≠ b)

/-- A perfect matching on `BitString m` (`2^m` vertices): a finite set of non-diagonal unordered
pairs partitioning all `m`-bit strings (`body.tex:28`). -/
@[ext] structure PerfectMatching (m : ℕ) where
  /-- The set of matched pairs `{i, j}`. -/
  edges : Finset (Sym2 (BitString m))
  /-- Every edge joins two distinct vertices. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  /-- Every vertex belongs to a unique edge of the matching. -/
  covers_unique : ∀ v : BitString m, ∃! e ∈ edges, v ∈ e

/-- **Definition 2** (Non-local Hidden Matching problem, `body.tex:27-29`, Section 6 in [BBT05]):
with `n = 2^m`, Alice receives `x ∈ {0,1}^{2^m}` and outputs `k ∈ {0,1}^m`; Bob receives a perfect
matching `M` on `{0,1}^m` and outputs a matched pair `(i, j) ∈ M` together with `l ∈ {0,1}^m`,
satisfying `(i ⊕ j) · (k ⊕ l) = x_i ⊕ x_j`. -/
@[expose] def NonLocalHiddenMatching (m : ℕ)
    (x : BitString m → Bool) (M : PerfectMatching m)
    (k : BitString m) (bobOut : (BitString m × BitString m) × BitString m) : Prop :=
  let (⟨i, j⟩, l) := bobOut
  s(i, j) ∈ M.edges ∧ bitInner (bitXor i j) (bitXor k l) = (x i ^^ x j)

end Papers.arxiv_2505_16457
