module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population Protocols and Undecided State Dynamics

Core mathematical model for `arXiv:2505.02765`, Sections 1.1 and 1.4:

* Generic deterministic population protocols over a finite population `V` of size `n = |V| ≥ 2`
  interacting uniformly at random (without replacement) on the clique, formalized as a discrete
  Markov chain `Cslib.Probability.MarkovChain (V → Q)` and lifted to finite-horizon trajectories
  via `Cslib.Probability.PMF.seqProcess`.
* The unconditional **Undecided State Dynamics (USD)** for `k`-opinion plurality consensus on
  state space `Option (Fin k)` (`some i` for opinion `i`, `none` for undecided `⊥`).
* Exact one-step counting and transition probability laws for `u(t)`, `x_i(t)`, and
  `Δ_{ij}(t) = x_i(t) - x_j(t)`.
* Stabilization and consensus predicates, together with absorbing-state invariance.
-/

public section

namespace Papers.arxiv_2505_02765

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Ordered distinct pairs of agents -/

/-- An ordered pair of distinct agents in a population `V`. -/
@[ext]
structure DistinctPair (V : Type*) where
  /-- The first interacting agent. -/
  fst : V
  /-- The second interacting agent. -/
  snd : V
  /-- The two interacting agents are distinct. -/
  ne : fst ≠ snd

/-- Equivalence between ordered distinct pairs in `V` and the off-diagonal of `Finset.univ`. -/
def distinctPairEquivOffDiag (V : Type*) [Fintype V] :
    DistinctPair V ≃ (Finset.univ : Finset V).offDiag where
  toFun p := ⟨(p.fst, p.snd), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.ne⟩⟩
  invFun q := ⟨q.1.1, q.1.2, (Finset.mem_offDiag.mp q.2).2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

/-- `DistinctPair V` is finite whenever `V` is finite. -/
instance instFintypeDistinctPair (V : Type*) [Fintype V] :
    Fintype (DistinctPair V) :=
  Fintype.ofEquiv _ (distinctPairEquivOffDiag V).symm

/-- `DistinctPair V` has decidable equality whenever `V` does. -/
instance instDecidableEqDistinctPair (V : Type*) [DecidableEq V] :
    DecidableEq (DistinctPair V) := fun p q =>
  if h : p.fst = q.fst ∧ p.snd = q.snd then
    isTrue (DistinctPair.ext h.1 h.2)
  else
    isFalse fun heq => h (heq ▸ ⟨rfl, rfl⟩)

/-- The number of ordered distinct pairs in a population of size `n` is `n * (n - 1)`. -/
theorem card_distinctPair (V : Type*) [Fintype V] :
    Fintype.card (DistinctPair V) = Fintype.card V * (Fintype.card V - 1) := by
  rw [Fintype.card_congr (distinctPairEquivOffDiag V), Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Nat.mul_sub_one]

/-- A population with at least two agents has at least one ordered distinct pair. -/
theorem nonempty_distinctPair {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V) :
    Nonempty (DistinctPair V) := by
  have hpos : 0 < Fintype.card (DistinctPair V) := by
    rw [card_distinctPair]
    exact Nat.mul_pos (by omega) (by omega)
  exact Fintype.card_pos_iff.mp hpos

/-! ### Population protocols and sequential Markov trajectories -/

/-- A deterministic population protocol with state space `Q` and output alphabet `O`
(`arXiv:2505.02765`, Section 1.1). -/
@[ext]
structure PopulationProtocol (Q O : Type*) where
  /-- Pairwise state transition function `f : Q × Q → Q × Q`. -/
  transition : Q × Q → Q × Q
  /-- Per-agent output map `γ : Q → O`. -/
  output : Q → O

/-- Apply a pairwise transition `f` to an ordered distinct pair `p` in configuration `c`. -/
def applyInteraction {V Q : Type*} [DecidableEq V] (f : Q × Q → Q × Q)
    (p : DistinctPair V) (c : V → Q) : V → Q :=
  fun v =>
    if v = p.fst then (f (c p.fst, c p.snd)).1
    else if v = p.snd then (f (c p.fst, c p.snd)).2
    else c v

@[simp]
theorem applyInteraction_fst {V Q : Type*} [DecidableEq V] (f : Q × Q → Q × Q)
    (p : DistinctPair V) (c : V → Q) :
    applyInteraction f p c p.fst = (f (c p.fst, c p.snd)).1 := by
  simp [applyInteraction]

@[simp]
theorem applyInteraction_snd {V Q : Type*} [DecidableEq V] (f : Q × Q → Q × Q)
    (p : DistinctPair V) (c : V → Q) :
    applyInteraction f p c p.snd = (f (c p.fst, c p.snd)).2 := by
  simp [applyInteraction, p.ne.symm]

theorem applyInteraction_of_ne {V Q : Type*} [DecidableEq V] (f : Q × Q → Q × Q)
    (p : DistinctPair V) (c : V → Q) {v : V} (h1 : v ≠ p.fst) (h2 : v ≠ p.snd) :
    applyInteraction f p c v = c v := by
  simp [applyInteraction, h1, h2]

/-- One-step Markov chain of a population protocol under the uniform random clique scheduler
(two distinct agents selected uniformly at random without replacement). -/
noncomputable def protocolChain {V Q O : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (P : PopulationProtocol Q O) : MarkovChain (V → Q) where
  step c :=
    have : Nonempty (DistinctPair V) := nonempty_distinctPair hn
    (PMF.uniformOfFintype (DistinctPair V)).map fun p => applyInteraction P.transition p c

/-- The state at time `t` along a length-`t` trajectory `h : Fin t → S` starting from `s₀`. -/
def trajState {S : Type*} (s₀ : S) : ∀ (t : ℕ), (Fin t → S) → S
  | 0, _ => s₀
  | t + 1, h => h (Fin.last t)

/-- At time `0`, `trajState` returns the initial state `s₀`. -/
@[simp]
theorem trajState_zero {S : Type*} (s₀ : S) (h : Fin 0 → S) :
    trajState s₀ 0 h = s₀ := by
  simp [trajState]

/-- At time `t + 1`, `trajState` returns the last recorded state `h (Fin.last t)`. -/
@[simp]
theorem trajState_succ {S : Type*} (s₀ : S) (t : ℕ) (h : Fin (t + 1) → S) :
    trajState s₀ (t + 1) h = h (Fin.last t) := by
  simp [trajState]

/-- Appending a new state `x` via `Fin.snoc` advances `trajState` to `x`. -/
theorem trajState_snoc {S : Type*} (s₀ : S) (t : ℕ) (h : Fin t → S) (x : S) :
    trajState s₀ (t + 1) (Fin.snoc (α := fun _ => S) h x) = x := by
  simp [trajState]

/-- Sequential transition kernel driving a time-homogeneous Markov chain `P` from `s₀`. -/
noncomputable def chainStep {S : Type*} (P : MarkovChain S) (s₀ : S) :
    ∀ t : ℕ, (Fin t → S) → PMF S :=
  fun t h => P (trajState s₀ t h)

/-- Evaluating `chainStep P s₀ t h` yields the one-step transition distribution at the current
state `trajState s₀ t h`. -/
theorem chainStep_eq {S : Type*} (P : MarkovChain S) (s₀ : S) (t : ℕ) (h : Fin t → S) :
    chainStep P s₀ t h = P (trajState s₀ t h) := by
  rfl

/-- Finite-horizon trajectory distribution of a Markov chain `P` started at `s₀`. -/
noncomputable def protocolProcess {S : Type*} (P : MarkovChain S) (s₀ : S) (t : ℕ) :
    PMF (Fin t → S) :=
  seqProcess (chainStep P s₀) t

/-- `protocolProcess P s₀ t` coincides with `seqProcess (chainStep P s₀) t`. -/
theorem protocolProcess_eq_seqProcess {S : Type*} (P : MarkovChain S) (s₀ : S) (t : ℕ) :
    protocolProcess P s₀ t = seqProcess (chainStep P s₀) t := by
  rfl

/-- The marginal distribution of the final state at time `t` equals `(P ^ t) s₀`. -/
theorem protocolProcess_map_trajState {S : Type*} (P : MarkovChain S) (s₀ : S) (t : ℕ) :
    (protocolProcess P s₀ t).map (trajState s₀ t) = (P ^ t) s₀ := by
  induction t with
  | zero =>
    simp [protocolProcess, seqProcess, trajState]
  | succ t ih =>
    rw [protocolProcess, seqProcess, PMF.map_bind, MarkovChain.pow_succ_apply, ← ih,
      PMF.bind_map]
    refine congrArg (PMF.bind (protocolProcess P s₀ t)) (funext fun h => ?_)
    rw [PMF.map_comp]
    have hcomp : trajState s₀ (t + 1) ∘ (fun a => Fin.snoc (α := fun _ => S) h a) = id :=
      funext fun a => trajState_snoc s₀ t h a
    rw [hcomp, PMF.map_id]
    rfl

/-- Taking a prefix of length `k` of a trajectory preserves `trajState` at earlier times `j ≤ k`. -/
theorem trajState_take_take {S : Type*} (s₀ : S) {n k j : ℕ} (hj : j ≤ k) (hk : k ≤ n)
    (h : Fin n → S) :
    trajState s₀ j (Fin.take j hj (Fin.take k hk h)) =
      trajState s₀ j (Fin.take j (hj.trans hk) h) := by
  congr 1

/-- Concatenating `h₁ : Fin t₁ → S` and `h₂ : Fin t₂ → S` into `Fin (t₁ + t₂) → S`. -/
def trajAppend {S : Type*} {t₁ t₂ : ℕ} (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S) :
    Fin (t₁ + t₂) → S :=
  Fin.append h₁ h₂

/-- Evaluating `trajAppend h₁ h₂` on the left block `Fin.castAdd t₂ i` recovers `h₁ i`. -/
@[simp]
theorem trajAppend_castAdd {S : Type*} {t₁ t₂ : ℕ} (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S)
    (i : Fin t₁) : trajAppend h₁ h₂ (Fin.castAdd t₂ i) = h₁ i := by
  simp [trajAppend]

/-- Evaluating `trajAppend h₁ h₂` on the right block `Fin.natAdd t₁ j` recovers `h₂ j`. -/
@[simp]
theorem trajAppend_natAdd {S : Type*} {t₁ t₂ : ℕ} (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S)
    (j : Fin t₂) : trajAppend h₁ h₂ (Fin.natAdd t₁ j) = h₂ j := by
  simp [trajAppend]

/-- Prefix of `trajAppend h₁ h₂` of length `t₁` recovers `h₁`. -/
theorem take_trajAppend_left {S : Type*} {t₁ t₂ : ℕ} (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S) :
    Fin.take t₁ (Nat.le_add_right t₁ t₂) (trajAppend h₁ h₂) = h₁ := by
  ext i
  simp [trajAppend, Fin.take]

/-- Evaluating `trajState` at `t₁ + j` along `trajAppend h₁ h₂` equals evaluating the suffix
trajectory `h₂` started from `trajState s₀ t₁ h₁`. -/
theorem trajState_take_trajAppend {S : Type*} (s₀ : S) {t₁ t₂ j : ℕ} (hj : j ≤ t₂)
    (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S) :
    trajState s₀ (t₁ + j) (Fin.take (t₁ + j) (Nat.add_le_add_left hj t₁) (trajAppend h₁ h₂)) =
      trajState (trajState s₀ t₁ h₁) j (Fin.take j hj h₂) := by
  cases j with
  | zero =>
    simp only [Nat.add_zero, trajState_zero]
    congr 1
    exact take_trajAppend_left h₁ h₂
  | succ m =>
    change Fin.append h₁ h₂ (Fin.castLE (Nat.add_le_add_left hj t₁) (Fin.last (t₁ + m))) =
      h₂ (Fin.castLE hj (Fin.last m))
    have hidx : Fin.castLE (Nat.add_le_add_left hj t₁) (Fin.last (t₁ + m)) =
        Fin.natAdd t₁ (Fin.castLE hj (Fin.last m)) := by
      ext
      simp
    rw [hidx, Fin.append_right]

private theorem trajAppend_snoc {S : Type*} {t₁ t₂ : ℕ} (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S)
    (a : S) :
    trajAppend h₁ (Fin.snoc (α := fun _ => S) h₂ a) =
      Fin.snoc (α := fun _ => S) (trajAppend h₁ h₂) a := by
  ext ⟨i, hi⟩
  by_cases hlt : i < t₁
  · have hi' : i < t₁ + t₂ := lt_of_lt_of_le hlt (Nat.le_add_right t₁ t₂)
    have hL : (⟨i, hi⟩ : Fin (t₁ + (t₂ + 1))) = Fin.castAdd (t₂ + 1) ⟨i, hlt⟩ := rfl
    have hR : (⟨i, hi⟩ : Fin (t₁ + t₂ + 1)) = Fin.castSucc ⟨i, hi'⟩ := rfl
    have hL2 : (⟨i, hi'⟩ : Fin (t₁ + t₂)) = Fin.castAdd t₂ ⟨i, hlt⟩ := rfl
    rw [trajAppend, hL, Fin.append_left]
    change h₁ ⟨i, hlt⟩ = Fin.snoc (α := fun _ => S) (trajAppend h₁ h₂) a (Fin.castSucc ⟨i, hi'⟩)
    rw [Fin.snoc_castSucc, trajAppend, hL2, Fin.append_left]
  · by_cases heq : i = t₁ + t₂
    · subst heq
      have hL : (⟨t₁ + t₂, hi⟩ : Fin (t₁ + (t₂ + 1))) = Fin.natAdd t₁ (Fin.last t₂) := by
        ext; simp
      rw [trajAppend, hL, Fin.append_right, Fin.snoc_last]
      have hR : (⟨t₁ + t₂, hi⟩ : Fin (t₁ + t₂ + 1)) = Fin.last (t₁ + t₂) := by ext; simp
      change a = Fin.snoc (α := fun _ => S) (trajAppend h₁ h₂) a (Fin.last (t₁ + t₂))
      rw [Fin.snoc_last]
    · have hi' : i < t₁ + t₂ := by omega
      have hsub : i - t₁ < t₂ := by omega
      have hL : (⟨i, hi⟩ : Fin (t₁ + (t₂ + 1))) = Fin.natAdd t₁ (Fin.castSucc ⟨i - t₁, hsub⟩) := by
        ext; simp; omega
      have hR : (⟨i, hi⟩ : Fin (t₁ + t₂ + 1)) = Fin.castSucc ⟨i, hi'⟩ := rfl
      have hL2 : (⟨i, hi'⟩ : Fin (t₁ + t₂)) = Fin.natAdd t₁ ⟨i - t₁, hsub⟩ := by
        ext; simp; omega
      have hLHS : trajAppend h₁ (Fin.snoc (α := fun _ => S) h₂ a) ⟨i, hi⟩ = h₂ ⟨i - t₁, hsub⟩ := by
        rw [trajAppend, hL, Fin.append_right, Fin.snoc_castSucc]
      have hRHS : Fin.snoc (α := fun _ => S) (trajAppend h₁ h₂) a ⟨i, hi⟩ = h₂ ⟨i - t₁, hsub⟩ := by
        rw [hR, Fin.snoc_castSucc, trajAppend, hL2, Fin.append_right]
      exact hLHS.trans hRHS.symm

/-- **Markov property for trajectory processes**: running `t₁ + t₂` steps from `s₀` equals running
`t₁` steps from `s₀` to reach `s₁ = trajState s₀ t₁ h₁` and then appending `t₂` steps from `s₁`. -/
theorem protocolProcess_add {S : Type*} (P : MarkovChain S) (s₀ : S) (t₁ t₂ : ℕ) :
    protocolProcess P s₀ (t₁ + t₂) =
      (protocolProcess P s₀ t₁).bind fun h₁ =>
        (protocolProcess P (trajState s₀ t₁ h₁) t₂).map (trajAppend h₁) := by
  induction t₂ with
  | zero =>
    simp only [Nat.add_zero, protocolProcess, seqProcess, PMF.pure_map]
    have heq : (fun h₁ : Fin t₁ → S => PMF.pure (trajAppend h₁ Fin.elim0)) = PMF.pure := by
      funext h₁
      congr 1
      ext ⟨i, hi⟩
      change Fin.append h₁ Fin.elim0 (Fin.castAdd 0 ⟨i, hi⟩) = h₁ ⟨i, hi⟩
      rw [Fin.append_left]
    rw [heq, PMF.bind_pure]
  | succ t₂ ih =>
    change (protocolProcess P s₀ (t₁ + t₂)).bind
        (fun h => (chainStep P s₀ (t₁ + t₂) h).map fun a => Fin.snoc h a) =
      (protocolProcess P s₀ t₁).bind fun h₁ =>
        ((protocolProcess P (trajState s₀ t₁ h₁) t₂).bind fun h₂ =>
          (chainStep P (trajState s₀ t₁ h₁) t₂ h₂).map fun a => Fin.snoc h₂ a).map (trajAppend h₁)
    rw [ih, PMF.bind_bind]
    refine congrArg (PMF.bind (protocolProcess P s₀ t₁)) (funext fun h₁ => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind (protocolProcess P (trajState s₀ t₁ h₁) t₂)) (funext fun h₂ => ?_)
    have hst : trajState s₀ (t₁ + t₂) (trajAppend h₁ h₂) =
        trajState (trajState s₀ t₁ h₁) t₂ h₂ := by
      simpa using trajState_take_trajAppend s₀ (le_refl t₂) h₁ h₂
    simp only [Function.comp_def, chainStep, hst, PMF.map_comp]
    refine congrArg (fun f => (P (trajState (trajState s₀ t₁ h₁) t₂ h₂)).map f) (funext fun a => ?_)
    exact (trajAppend_snoc h₁ h₂ a).symm

/-- Suffix event bound via the Markov property: if for every intermediate state `s₁`, a suffix
event `Esuf s₁` has probability at most `δ` under `protocolProcess P s₁ t₂`, then the
corresponding lifted event under `protocolProcess P s₀ (t₁ + t₂)` has probability at most `δ`. -/
theorem protocolProcess_add_toOuterMeasure_le {S : Type*} (P : MarkovChain S) (s₀ : S)
    (t₁ t₂ : ℕ) (E : Set (Fin (t₁ + t₂) → S)) (Esuf : S → Set (Fin t₂ → S)) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hinc : ∀ (h₁ : Fin t₁ → S) (h₂ : Fin t₂ → S),
      trajAppend h₁ h₂ ∈ E → h₂ ∈ Esuf (trajState s₀ t₁ h₁))
    (hbound : ∀ s₁ : S, ((protocolProcess P s₁ t₂).toOuterMeasure (Esuf s₁)).toReal ≤ δ) :
    ((protocolProcess P s₀ (t₁ + t₂)).toOuterMeasure E).toReal ≤ δ := by
  rw [protocolProcess_add]
  have hle : ((protocolProcess P s₀ t₁).bind fun h₁ =>
      (protocolProcess P (trajState s₀ t₁ h₁) t₂).map (trajAppend h₁)).toOuterMeasure E ≤
      ENNReal.ofReal δ := by
    refine toOuterMeasure_bind_le _ _ E fun h₁ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono fun h₂ hh₂ => hinc h₁ h₂ hh₂).trans ?_
    have hb := hbound (trajState s₀ t₁ h₁)
    rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hδ)

/-- Prefix projection of `protocolProcess P s₀ t₂` recovers `protocolProcess P s₀ t₁`
(`t₁ ≤ t₂`). -/
theorem protocolProcess_map_take {S : Type*} (P : MarkovChain S) (s₀ : S) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    (protocolProcess P s₀ t₂).map (Fin.take t₁ h) = protocolProcess P s₀ t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [protocolProcess_add, PMF.map_bind]
  have hinner : (fun h₁ : Fin t₁ → S =>
      ((protocolProcess P (trajState s₀ t₁ h₁) d).map (trajAppend h₁)).map
        (Fin.take t₁ (Nat.le_add_right t₁ d))) = PMF.pure := by
    funext h₁
    rw [PMF.map_comp]
    have hconst : (Fin.take t₁ (Nat.le_add_right t₁ d) ∘ trajAppend h₁) = fun _ => h₁ :=
      funext fun h₂ => take_trajAppend_left h₁ h₂
    rw [hconst]
    ext x
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hx : x = h₁
    · rw [hx]; simp [(protocolProcess P (trajState s₀ t₁ h₁) d).tsum_coe]
    · simp [hx]
  rw [hinner, PMF.bind_pure]

/-! ### Undecided State Dynamics (USD) -/

/-- The deterministic transition function of the unconditional Undecided State Dynamics
for `k`-opinion plurality consensus (`arXiv:2505.02765`, Section 1.1).
State `some i` denotes opinion `i : Fin k` and `none` denotes the undecided state `⊥`. -/
def usdTransition (k : ℕ) :
    Option (Fin k) × Option (Fin k) → Option (Fin k) × Option (Fin k)
  | (some i, some j) => if i = j then (some i, some j) else (none, none)
  | (some i, none) => (some i, some i)
  | (none, some j) => (some j, some j)
  | (none, none) => (none, none)

/-- The Undecided State Dynamics population protocol (`O = Q = Option (Fin k)`, `γ = id`). -/
def usdProtocol (k : ℕ) : PopulationProtocol (Option (Fin k)) (Option (Fin k)) where
  transition := usdTransition k
  output := id

/-- One-step Markov chain of the Undecided State Dynamics on population `V`. -/
noncomputable def usdChain (V : Type*) [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V)
    (k : ℕ) : MarkovChain (V → Option (Fin k)) :=
  protocolChain hn (usdProtocol k)

/-- Trajectory distribution of `t` interactions of the Undecided State Dynamics from `c₀`. -/
noncomputable def usdProcess (V : Type*) [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V)
    (k : ℕ) (c₀ : V → Option (Fin k)) (t : ℕ) : PMF (Fin t → (V → Option (Fin k))) :=
  protocolProcess (usdChain V hn k) c₀ t

/-- `usdProcess` equals `protocolProcess (usdChain V hn k) c₀ t`. -/
theorem usdProcess_eq_protocolProcess {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (c₀ : V → Option (Fin k)) (t : ℕ) :
    usdProcess V hn k c₀ t = protocolProcess (usdChain V hn k) c₀ t := by
  rfl

/-- Suffix event bound for `usdProcess` via the Markov property. -/
theorem usdProcess_add_toOuterMeasure_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (c₀ : V → Option (Fin k)) (t₁ t₂ : ℕ)
    (E : Set (Fin (t₁ + t₂) → (V → Option (Fin k))))
    (Esuf : (V → Option (Fin k)) → Set (Fin t₂ → (V → Option (Fin k)))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hinc : ∀ (h₁ : Fin t₁ → (V → Option (Fin k))) (h₂ : Fin t₂ → (V → Option (Fin k))),
      trajAppend h₁ h₂ ∈ E → h₂ ∈ Esuf (trajState c₀ t₁ h₁))
    (hbound : ∀ s₁ : V → Option (Fin k),
      ((usdProcess V hn k s₁ t₂).toOuterMeasure (Esuf s₁)).toReal ≤ δ) :
    ((usdProcess V hn k c₀ (t₁ + t₂)).toOuterMeasure E).toReal ≤ δ :=
  protocolProcess_add_toOuterMeasure_le (usdChain V hn k) c₀ t₁ t₂ E Esuf hδ hinc hbound

/-- Prefix projection of `usdProcess V hn k c₀ t₂` recovers `usdProcess V hn k c₀ t₁`
(`t₁ ≤ t₂`). -/
theorem usdProcess_map_take {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (c₀ : V → Option (Fin k)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (usdProcess V hn k c₀ t₂).map (Fin.take t₁ h) = usdProcess V hn k c₀ t₁ :=
  protocolProcess_map_take (usdChain V hn k) c₀ h

/-- Embed an initial opinion assignment `x₀ : V → Fin k` into a USD configuration (`u(0) = 0`). -/
def initConfig {V : Type*} {k : ℕ} (x₀ : V → Fin k) : V → Option (Fin k) :=
  fun v => some (x₀ v)

/-- Number of agents holding opinion `i` in configuration `c` (`x_i` in the paper). -/
def opinionCount {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k)) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun v : V => c v = some i).card

/-- Number of undecided agents in configuration `c` (`u` in the paper). -/
def undecidedCount {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k)) : ℕ :=
  (Finset.univ.filter fun v : V => c v = none).card

/-- Signed difference `Δ_{ij} = x_i - x_j` between two opinion counts in configuration `c`. -/
def opinionDiff {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k)) (i j : Fin k) : ℤ :=
  (opinionCount c i : ℤ) - (opinionCount c j : ℤ)

/-- Maximum pairwise difference `max_{i,j} (x_i - x_j)` between opinions in configuration `c`. -/
def maxOpinionDiff {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k)) : ℕ :=
  Finset.univ.sup fun p : Fin k × Fin k => opinionCount c p.1 - opinionCount c p.2

/-- Every initial opinion assignment embedded via `initConfig` has zero undecided agents. -/
@[simp]
theorem undecidedCount_initConfig {V : Type*} [Fintype V] {k : ℕ} (x₀ : V → Fin k) :
    undecidedCount (initConfig x₀) = 0 := by
  simp [undecidedCount, initConfig]

/-- In `initConfig x₀`, the count of opinion `i` equals the number of agents assigned `i`. -/
theorem opinionCount_initConfig {V : Type*} [Fintype V] {k : ℕ} (x₀ : V → Fin k) (i : Fin k) :
    opinionCount (initConfig x₀) i = (Finset.univ.filter fun v : V => x₀ v = i).card := by
  simp [opinionCount, initConfig]

/-- Express `opinionDiff c i j` as the integer difference of opinion counts. -/
theorem opinionDiff_eq_sub {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) (i j : Fin k) :
    opinionDiff c i j = (opinionCount c i : ℤ) - (opinionCount c j : ℤ) := by
  rfl

/-- Any opinion has zero difference with itself. -/
@[simp]
theorem opinionDiff_self {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) (i : Fin k) :
    opinionDiff c i i = 0 := by
  simp [opinionDiff]

/-- In any configuration, the opinion counts and the undecided count partition the `n` agents. -/
theorem sum_opinionCount_add_undecidedCount {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) :
    (∑ i : Fin k, opinionCount c i) + undecidedCount c = Fintype.card V := by
  classical
  have hpart : (∑ s : Option (Fin k), (Finset.univ.filter fun v : V => c v = s).card) =
      Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro s₁ _ s₂ _ hne
      change Disjoint (Finset.univ.filter fun v : V => c v = s₁)
        (Finset.univ.filter fun v : V => c v = s₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  rw [Fintype.sum_option] at hpart
  simpa [opinionCount, undecidedCount, add_comm] using hpart

/-- The undecided count cannot exceed the population size. -/
theorem undecidedCount_le_card {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k)) :
    undecidedCount c ≤ Fintype.card V := by
  have h := sum_opinionCount_add_undecidedCount c
  omega

/-- Each opinion count cannot exceed the population size. -/
theorem opinionCount_le_card {V : Type*} [Fintype V] {k : ℕ} (c : V → Option (Fin k))
    (i : Fin k) : opinionCount c i ≤ Fintype.card V := by
  exact Finset.card_filter_le _ _

/-- For two distinct opinions `i ≠ j`, their counts plus the undecided count are at most `n`. -/
theorem opinionCount_add_opinionCount_le_decided {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    opinionCount c i + opinionCount c j + undecidedCount c ≤ Fintype.card V := by
  have hsum := sum_opinionCount_add_undecidedCount c
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := opinionCount c) hsub
  rw [Finset.sum_pair hij] at hle
  omega

/-- Every pairwise opinion difference is bounded above by `maxOpinionDiff`. -/
theorem opinionDiff_le_maxOpinionDiff {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) (i j : Fin k) :
    opinionDiff c i j ≤ (maxOpinionDiff c : ℤ) := by
  have hle : opinionCount c i - opinionCount c j ≤ maxOpinionDiff c :=
    Finset.le_sup (f := fun p : Fin k × Fin k => opinionCount c p.1 - opinionCount c p.2)
      (Finset.mem_univ (i, j))
  unfold opinionDiff
  omega

/-- Characterization of `maxOpinionDiff c ≤ M` via all pairwise opinion differences. -/
theorem maxOpinionDiff_le_iff {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) (M : ℕ) :
    maxOpinionDiff c ≤ M ↔ ∀ i j : Fin k, opinionDiff c i j ≤ (M : ℤ) := by
  unfold maxOpinionDiff opinionDiff
  rw [Finset.sup_le_iff]
  constructor
  · intro h i j
    have hij : opinionCount c i - opinionCount c j ≤ M := h (i, j) (Finset.mem_univ _)
    omega
  · intro h p _
    have hp : (opinionCount c p.1 : ℤ) - (opinionCount c p.2 : ℤ) ≤ (M : ℤ) := h p.1 p.2
    omega

/-- If every pairwise opinion difference is at most `α`, then every opinion count is at most
`n / k + α`. -/
theorem opinionCount_le_card_div_add_of_diff_le {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k)
    (c : V → Option (Fin k)) {α : ℝ}
    (hdiff : ∀ i j : Fin k, (opinionDiff c i j : ℝ) ≤ α) (i : Fin k) :
    (opinionCount c i : ℝ) ≤ (Fintype.card V : ℝ) / k + α := by
  have hsum_le : (∑ j : Fin k, (opinionCount c j : ℝ)) ≤ Fintype.card V := by
    have h := sum_opinionCount_add_undecidedCount c
    have hcast : (∑ j : Fin k, (opinionCount c j : ℝ)) + (undecidedCount c : ℝ) =
        Fintype.card V := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) (undecidedCount c)]
  have hlower : (k : ℝ) * ((opinionCount c i : ℝ) - α) ≤ ∑ j : Fin k, (opinionCount c j : ℝ) := by
    calc (k : ℝ) * ((opinionCount c i : ℝ) - α)
        = ∑ _j : Fin k, ((opinionCount c i : ℝ) - α) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin k, (opinionCount c j : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hdiff i j
          simp only [opinionDiff, Int.cast_sub, Int.cast_natCast] at hj
          linarith
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmul : (k : ℝ) * ((opinionCount c i : ℝ) - α) ≤ Fintype.card V := hlower.trans hsum_le
  have hdiv : (opinionCount c i : ℝ) - α ≤ (Fintype.card V : ℝ) / k := by
    rwa [le_div_iff₀ hkpos, mul_comm]
  linarith

/-! ### Stabilization and consensus predicates -/

/-- A USD configuration is stable if all agents hold the exact same state. -/
def IsStableConfig {V : Type*} {k : ℕ} (c : V → Option (Fin k)) : Prop :=
  ∀ a b : V, c a = c b

/-- A USD configuration is in consensus if all agents hold the same decided opinion `i`. -/
def IsConsensusConfig {V : Type*} {k : ℕ} (c : V → Option (Fin k)) : Prop :=
  ∃ i : Fin k, ∀ a : V, c a = some i

/-- Every consensus configuration is stable. -/
theorem IsConsensusConfig.isStableConfig {V : Type*} {k : ℕ} {c : V → Option (Fin k)}
    (h : IsConsensusConfig c) : IsStableConfig c := by
  obtain ⟨i, hi⟩ := h
  intro a b
  rw [hi a, hi b]

/-- A configuration is stable iff it is fixed by every pairwise USD interaction. -/
theorem isStableConfig_iff_forall_applyInteraction {V : Type*} [DecidableEq V] {k : ℕ}
    (c : V → Option (Fin k)) :
    IsStableConfig c ↔ ∀ p : DistinctPair V, applyInteraction (usdTransition k) p c = c := by
  constructor
  · intro h p
    funext v
    by_cases hv1 : v = p.fst
    · subst hv1
      rw [applyInteraction_fst, h p.snd p.fst]
      cases c p.fst <;> simp [usdTransition]
    · by_cases hv2 : v = p.snd
      · subst hv2
        rw [applyInteraction_snd, h p.fst p.snd]
        cases c p.snd <;> simp [usdTransition]
      · exact applyInteraction_of_ne _ p c hv1 hv2
  · intro h a b
    by_cases hab : a = b
    · exact congrArg c hab
    · let p : DistinctPair V := ⟨a, b, hab⟩
      have hp : applyInteraction (usdTransition k) p c p.fst = c p.fst := congrFun (h p) a
      have hp2 : applyInteraction (usdTransition k) p c p.snd = c p.snd := congrFun (h p) b
      rw [applyInteraction_fst] at hp
      rw [applyInteraction_snd] at hp2
      change (usdTransition k (c a, c b)).1 = c a at hp
      change (usdTransition k (c a, c b)).2 = c b at hp2
      cases ha : c a with
      | none =>
        cases hb : c b with
        | none => rfl
        | some j =>
          rw [ha, hb] at hp
          simp [usdTransition] at hp
      | some i =>
        cases hb : c b with
        | none =>
          rw [ha, hb] at hp2
          simp [usdTransition] at hp2
        | some j =>
          by_cases hij : i = j
          · rw [hij]
          · rw [ha, hb] at hp
            simp [usdTransition, hij] at hp

/-- Stable USD configurations are absorbing under `usdChain`. -/
theorem usdChain_eq_of_isStableConfig {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} {c c' : V → Option (Fin k)}
    (hs : IsStableConfig c) (hc' : c' ∈ (usdChain V hn k c).support) :
    c' = c := by
  simp only [usdChain, protocolChain, usdProtocol, PMF.mem_support_map_iff] at hc'
  obtain ⟨p, _, rfl⟩ := hc'
  exact (isStableConfig_iff_forall_applyInteraction c).mp hs p

/-- A trajectory of length `t` has stabilized by interaction `t` if some prefix `s ≤ t`
is stable. -/
def StabilizedBy {V : Type*} {k : ℕ} (c₀ : V → Option (Fin k)) (t : ℕ)
    (h : Fin t → (V → Option (Fin k))) : Prop :=
  ∃ (s : ℕ) (hs : s ≤ t), IsStableConfig (trajState c₀ s (Fin.take s hs h))

/-- A trajectory of length `t` has reached consensus by interaction `t` if some prefix `s ≤ t`
is a consensus configuration. -/
def ConsensusBy {V : Type*} {k : ℕ} (c₀ : V → Option (Fin k)) (t : ℕ)
    (h : Fin t → (V → Option (Fin k))) : Prop :=
  ∃ (s : ℕ) (hs : s ≤ t), IsConsensusConfig (trajState c₀ s (Fin.take s hs h))

/-- Reaching consensus by step `t` implies stabilization by step `t`. -/
theorem ConsensusBy.stabilizedBy {V : Type*} {k : ℕ} {c₀ : V → Option (Fin k)} {t : ℕ}
    {h : Fin t → (V → Option (Fin k))} (hc : ConsensusBy c₀ t h) : StabilizedBy c₀ t h :=
  let ⟨s, hs, hcon⟩ := hc
  ⟨s, hs, hcon.isStableConfig⟩

/-- Stabilization is monotone in the horizon: stabilizing along a prefix of length `T₁ ≤ T₂`
implies stabilizing along the full trajectory of length `T₂`. -/
theorem stabilizedBy_mono {V : Type*} {k : ℕ} {c₀ : V → Option (Fin k)} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) {h : Fin T₂ → (V → Option (Fin k))}
    (hstab : StabilizedBy c₀ T₁ (Fin.take T₁ hT h)) : StabilizedBy c₀ T₂ h := by
  obtain ⟨s, hs, hst⟩ := hstab
  refine ⟨s, hs.trans hT, ?_⟩
  have htk : Fin.take s hs (Fin.take T₁ hT h) = Fin.take s (hs.trans hT) h := funext fun _ => rfl
  rwa [htk] at hst

/-- Support decomposition for one step of `usdProcess`: a supported length-`m + 1` trajectory
has a supported length-`m` prefix and a supported final transition. -/
theorem mem_support_usdProcess_succ {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} {c₀ : V → Option (Fin k)} {m : ℕ}
    {h : Fin (m + 1) → (V → Option (Fin k))}
    (hh : h ∈ (usdProcess V hn k c₀ (m + 1)).support) :
    Fin.init h ∈ (usdProcess V hn k c₀ m).support ∧
      h (Fin.last m) ∈ (usdChain V hn k (trajState c₀ m (Fin.init h))).support := by
  simp only [usdProcess, protocolProcess, seqProcess, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hh
  obtain ⟨p, hp, x, hx, rfl⟩ := hh
  simpa [Fin.init_snoc, Fin.snoc_last, chainStep] using ⟨hp, hx⟩

/-- Along any supported USD trajectory, once the system enters a stable configuration at time `s`,
it remains in that exact configuration for all later times `t ≥ s`. -/
theorem trajState_eq_of_isStableConfig_prefix {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} {c₀ : V → Option (Fin k)} :
    ∀ {t s : ℕ} (hs : s ≤ t) {h : Fin t → (V → Option (Fin k))},
      h ∈ (usdProcess V hn k c₀ t).support →
      IsStableConfig (trajState c₀ s (Fin.take s hs h)) →
      trajState c₀ t h = trajState c₀ s (Fin.take s hs h)
  | 0, s, hs, h, _, _ => by
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rfl
  | m + 1, s, hs, h, hh, hstab => by
    rcases Nat.of_le_succ hs with hsm | rfl
    · obtain ⟨hinit, hlast⟩ := mem_support_usdProcess_succ hn hh
      have htake : Fin.take s hsm (Fin.init h) = Fin.take s hs h := funext fun _ => rfl
      have hih := trajState_eq_of_isStableConfig_prefix hn hsm hinit (htake.symm ▸ hstab)
      have hstab_m : IsStableConfig (trajState c₀ m (Fin.init h)) := hih.symm ▸ (htake.symm ▸ hstab)
      have hstep := usdChain_eq_of_isStableConfig hn hstab_m hlast
      change h (Fin.last m) = _
      rw [hstep, hih, htake]
    · have hself : Fin.take (m + 1) le_rfl h = h := funext fun _ => rfl
      rw [hself]

/-- If a supported USD trajectory is not stable at time `t`, then it has not stabilized at any
time `s ≤ t`. -/
theorem not_stabilizedBy_of_not_isStableConfig {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} {c₀ : V → Option (Fin k)} {t : ℕ}
    {h : Fin t → (V → Option (Fin k))}
    (hh : h ∈ (usdProcess V hn k c₀ t).support)
    (hnot : ¬ IsStableConfig (trajState c₀ t h)) :
    ¬ StabilizedBy c₀ t h := by
  rintro ⟨s, hs, hstab⟩
  have heq := trajState_eq_of_isStableConfig_prefix hn hs hh hstab
  exact hnot (heq.symm ▸ hstab)

/-- If every opinion count and the undecided count are strictly less than `n`, the configuration
is not stable. -/
theorem not_isStableConfig_of_counts_lt {V : Type*} [Fintype V] {k : ℕ}
    (hn : 1 ≤ Fintype.card V) {c : V → Option (Fin k)}
    (hu : undecidedCount c < Fintype.card V)
    (hx : ∀ i : Fin k, opinionCount c i < Fintype.card V) :
    ¬ IsStableConfig c := by
  intro hstab
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  cases hv₀ : c v₀ with
  | none =>
    have hall : undecidedCount c = Fintype.card V := by
      unfold undecidedCount
      rw [Finset.card_eq_iff_eq_univ]
      ext v
      simp [hstab v v₀, hv₀]
    omega
  | some i =>
    have hall : opinionCount c i = Fintype.card V := by
      unfold opinionCount
      rw [Finset.card_eq_iff_eq_univ]
      ext v
      simp [hstab v v₀, hv₀]
    have hxi := hx i
    omega

/-! ### Exact one-step counting lemmas for USD -/

private theorem card_filter_update_pair {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (c : V → α) (p : DistinctPair V) (y₁ y₂ z : α) :
    ((Finset.univ.filter fun v : V =>
        (if v = p.fst then y₁ else if v = p.snd then y₂ else c v) = z).card : ℤ) =
      ((Finset.univ.filter fun v : V => c v = z).card : ℤ) +
        (if y₁ = z then 1 else 0) + (if y₂ = z then 1 else 0) -
        (if c p.fst = z then 1 else 0) - (if c p.snd = z then 1 else 0) := by
  let c' : V → α := fun v => if v = p.fst then y₁ else if v = p.snd then y₂ else c v
  have hsum : ∀ f : V → α,
      ((Finset.univ.filter fun v : V => f v = z).card : ℤ) =
        ∑ v : V, if f v = z then (1 : ℤ) else 0 := by
    intro f
    simp [Finset.sum_boole]
  rw [hsum c', hsum c]
  let S : Finset V := {p.fst, p.snd}
  have hsplit (f : V → α) :
      (∑ v : V, if f v = z then (1 : ℤ) else 0) =
        (if f p.fst = z then 1 else 0) + (if f p.snd = z then 1 else 0) +
          ∑ v ∈ Finset.univ \ S, if f v = z then (1 : ℤ) else 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm, Finset.sum_pair p.ne]
  rw [hsplit c', hsplit c]
  have hrest :
      ∑ v ∈ Finset.univ \ S, (if c' v = z then (1 : ℤ) else 0) =
        ∑ v ∈ Finset.univ \ S, (if c v = z then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hv
    simp [c', hv.1, hv.2]
  have hc1 : c' p.fst = y₁ := by simp [c']
  have hc2 : c' p.snd = y₂ := by simp [c', p.ne.symm]
  rw [hrest, hc1, hc2]
  ring

/-- One-step integer increment of `undecidedCount` under a USD interaction of pair `p`. -/
theorem undecidedCount_applyInteraction_sub {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Option (Fin k)) (p : DistinctPair V) :
    (undecidedCount (applyInteraction (usdTransition k) p c) : ℤ) - (undecidedCount c : ℤ) =
      match c p.fst, c p.snd with
      | some i, some j => if i = j then 0 else 2
      | some _, none => -1
      | none, some _ => -1
      | none, none => 0 := by
  unfold undecidedCount applyInteraction
  rw [card_filter_update_pair c p _ _ none]
  cases ha : c p.fst with
  | none =>
    cases hb : c p.snd with
    | none => simp [usdTransition]
    | some j => simp [usdTransition]
  | some i =>
    cases hb : c p.snd with
    | none => simp [usdTransition]
    | some j =>
      by_cases hij : i = j
      · simp [usdTransition, hij]
      · simp [usdTransition, hij]; omega

/-- In any USD interaction, `u` changes by at most `2` in absolute value. -/
theorem abs_undecidedCount_sub_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k))
    {c' : V → Option (Fin k)} (hc' : c' ∈ (usdChain V hn k c).support) :
    |(undecidedCount c' : ℝ) - (undecidedCount c : ℝ)| ≤ 2 := by
  simp only [usdChain, protocolChain, usdProtocol, PMF.mem_support_map_iff] at hc'
  obtain ⟨p, _, rfl⟩ := hc'
  have h := undecidedCount_applyInteraction_sub c p
  have hcast : (undecidedCount (applyInteraction (usdTransition k) p c) : ℝ) -
      (undecidedCount c : ℝ) =
      (((undecidedCount (applyInteraction (usdTransition k) p c) : ℤ) -
        (undecidedCount c : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, h]
  cases c p.fst with
  | none =>
    cases c p.snd with
    | none => norm_num
    | some _ => norm_num
  | some i =>
    cases c p.snd with
    | none => norm_num
    | some j => by_cases hij : i = j <;> simp [hij]

private theorem card_distinctPair_disjoint {V : Type*} [Fintype V]
    (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ v, ¬ (P v ∧ Q v)) :
    (Finset.univ.filter fun p : DistinctPair V => P p.fst ∧ Q p.snd).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  let A := Finset.univ.filter P
  let B := Finset.univ.filter Q
  have hcard : (A ×ˢ B).card = A.card * B.card := Finset.card_product A B
  rw [← hcard]
  refine Finset.card_bij (fun p _ => (p.fst, p.snd)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
  · intro p₁ _ p₂ _ heq
    exact DistinctPair.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have hp1 : P q.1 := (Finset.mem_filter.mp hq1).2
    have hp2 : Q q.2 := (Finset.mem_filter.mp hq2).2
    have hne : q.1 ≠ q.2 := fun heq => hdisj q.1 ⟨hp1, heq ▸ hp2⟩
    exact ⟨⟨q.1, q.2, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2⟩, rfl⟩

/-- Exact conditional expectation of the one-step change `u(t+1) - u(t)` in USD
(`arXiv:2505.02765`, Lemma 3.1 proof, display L384–392). -/
theorem undecidedCount_expected_step {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) :
    ∑' c' : V → Option (Fin k),
        (usdChain V hn k c c').toReal * ((undecidedCount c' : ℝ) - (undecidedCount c : ℝ)) =
      (2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        (((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) ^ 2 -
          (undecidedCount c : ℝ) * ((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) -
          ∑ i : Fin k, (opinionCount c i : ℝ) ^ 2) := by
  have : Nonempty (DistinctPair V) := nonempty_distinctPair hn
  rw [tsum_fintype]
  change ∑ c', (((PMF.uniformOfFintype (DistinctPair V)).map
      (fun p => applyInteraction (usdTransition k) p c)) c').toReal *
      ((undecidedCount c' : ℝ) - (undecidedCount c : ℝ)) = _
  rw [sum_map_mul]
  have hunif : ∀ p : DistinctPair V,
      ((PMF.uniformOfFintype (DistinctPair V)) p).toReal =
        (1 : ℝ) / (Fintype.card (DistinctPair V) : ℝ) := by
    intro p
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hunif, ← Finset.mul_sum]
  have hcard_cast : (Fintype.card (DistinctPair V) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [card_distinctPair, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  rw [hcard_cast]
  have hsum_delta :
      (∑ p : DistinctPair V,
        ((undecidedCount (applyInteraction (usdTransition k) p c) : ℝ) - (undecidedCount c : ℝ))) =
      2 * (((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) ^ 2 -
        (undecidedCount c : ℝ) * ((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) -
        ∑ i : Fin k, (opinionCount c i : ℝ) ^ 2) := by
    have hterm (p : DistinctPair V) :
        ((undecidedCount (applyInteraction (usdTransition k) p c) : ℝ) - (undecidedCount c : ℝ)) =
          (if (c p.fst).isSome ∧ c p.snd = none then (-1 : ℝ) else 0) +
          (if c p.fst = none ∧ (c p.snd).isSome then (-1 : ℝ) else 0) +
          ∑ i : Fin k, if c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i) then
            (2 : ℝ) else 0 := by
      have h := undecidedCount_applyInteraction_sub c p
      have hcast : (undecidedCount (applyInteraction (usdTransition k) p c) : ℝ) -
          (undecidedCount c : ℝ) =
          (((undecidedCount (applyInteraction (usdTransition k) p c) : ℤ) -
            (undecidedCount c : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, h]
      cases ha : c p.fst with
      | none =>
        cases hb : c p.snd with
        | none => simp
        | some j => simp
      | some a =>
        cases hb : c p.snd with
        | none => simp
        | some b =>
          by_cases hab : a = b
          · subst hab; simp
          · have hsum_a : (∑ i : Fin k,
                if a = i ∧ b ≠ i then (2 : ℝ) else 0) = 2 := by
              rw [Finset.sum_eq_single a]
              · simp [Ne.symm hab]
              · intro i _ hia; simp [Ne.symm hia]
              · intro h; exact absurd (Finset.mem_univ a) h
            simpa [hab] using hsum_a.symm
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hc1 : (∑ p : DistinctPair V, if (c p.fst).isSome ∧ c p.snd = none then (-1 : ℝ) else 0) =
        -((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) * (undecidedCount c : ℝ) := by
      have hcard := card_distinctPair_disjoint (fun v => (c v).isSome) (fun v => c v = none)
        (fun v ⟨h1, h2⟩ => by simp [h2] at h1)
      have hdec : (Finset.univ.filter fun v : V => (c v).isSome).card + undecidedCount c =
          Fintype.card V := by
        unfold undecidedCount
        have hcomp : (Finset.univ.filter fun v : V => (c v).isSome) =
            Finset.univ.filter fun v : V => ¬ (c v = none) := by
          ext v; simp [Option.isSome_iff_ne_none]
        rw [hcomp, add_comm]
        exact Finset.card_filter_add_card_filter_not (fun v : V => c v = none)
      have hsum_neg : (∑ p : DistinctPair V,
            if (c p.fst).isSome ∧ c p.snd = none then (-1 : ℝ) else 0) =
          -((Finset.univ.filter fun p : DistinctPair V =>
              (c p.fst).isSome ∧ c p.snd = none).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        ring
      rw [hsum_neg, hcard, Nat.cast_mul]
      have hdecR : ((Finset.univ.filter fun v : V => (c v).isSome).card : ℝ) =
          (Fintype.card V : ℝ) - (undecidedCount c : ℝ) := by
        have : ((Finset.univ.filter fun v : V => (c v).isSome).card : ℝ) +
            (undecidedCount c : ℝ) = Fintype.card V := by exact_mod_cast hdec
        linarith
      rw [hdecR]; unfold undecidedCount; ring
    have hc2 : (∑ p : DistinctPair V, if c p.fst = none ∧ (c p.snd).isSome then (-1 : ℝ) else 0) =
        -(undecidedCount c : ℝ) * ((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) := by
      have hcard := card_distinctPair_disjoint (fun v => c v = none) (fun v => (c v).isSome)
        (fun v ⟨h1, h2⟩ => by simp [h1] at h2)
      have hdec : (Finset.univ.filter fun v : V => (c v).isSome).card + undecidedCount c =
          Fintype.card V := by
        unfold undecidedCount
        have hcomp : (Finset.univ.filter fun v : V => (c v).isSome) =
            Finset.univ.filter fun v : V => ¬ (c v = none) := by
          ext v; simp [Option.isSome_iff_ne_none]
        rw [hcomp, add_comm]
        exact Finset.card_filter_add_card_filter_not (fun v : V => c v = none)
      have hsum_neg : (∑ p : DistinctPair V,
            if c p.fst = none ∧ (c p.snd).isSome then (-1 : ℝ) else 0) =
          -((Finset.univ.filter fun p : DistinctPair V =>
              c p.fst = none ∧ (c p.snd).isSome).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        ring
      rw [hsum_neg, hcard, Nat.cast_mul]
      have hdecR : ((Finset.univ.filter fun v : V => (c v).isSome).card : ℝ) =
          (Fintype.card V : ℝ) - (undecidedCount c : ℝ) := by
        have : ((Finset.univ.filter fun v : V => (c v).isSome).card : ℝ) +
            (undecidedCount c : ℝ) = Fintype.card V := by exact_mod_cast hdec
        linarith
      rw [hdecR]; unfold undecidedCount; ring
    have hc3 (i : Fin k) :
        (∑ p : DistinctPair V,
            if c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i) then (2 : ℝ) else 0) =
          2 * ((opinionCount c i : ℝ) *
            ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ))) := by
      have hcard := card_distinctPair_disjoint (fun v => c v = some i)
        (fun v => (c v).isSome ∧ c v ≠ some i)
        (fun v ⟨h1, _, h2⟩ => h2 h1)
      have hother : (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card +
          opinionCount c i + undecidedCount c = Fintype.card V := by
        have h12 : Disjoint (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i)
            (Finset.univ.filter fun v : V => c v = some i) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          exact hv1.2 hv2
        have hu12 : (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i) ∪
            (Finset.univ.filter fun v : V => c v = some i) =
            Finset.univ.filter fun v : V => c v ≠ none := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases c v with
          | none => simp
          | some m => by_cases hmi : m = i <;> simp [hmi]
        unfold opinionCount undecidedCount
        rw [← Finset.card_union_of_disjoint h12, hu12, add_comm]
        exact Finset.card_filter_add_card_filter_not (fun v : V => c v = none)
      have hsum_two : (∑ p : DistinctPair V,
            if c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i) then (2 : ℝ) else 0) =
          2 * ((Finset.univ.filter fun p : DistinctPair V =>
            c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        ring
      rw [hsum_two, hcard, Nat.cast_mul]
      have hotherR : ((Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card : ℝ) =
          (Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) := by
        have : ((Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card : ℝ) +
            (opinionCount c i : ℝ) + (undecidedCount c : ℝ) = Fintype.card V := by
          exact_mod_cast hother
        linarith
      rw [hotherR]; unfold opinionCount; ring
    rw [hc1, hc2]
    simp_rw [hc3]
    have hsum_xi : (∑ i : Fin k, (opinionCount c i : ℝ)) =
        (Fintype.card V : ℝ) - (undecidedCount c : ℝ) := by
      have h := sum_opinionCount_add_undecidedCount c
      have hcast : (∑ i : Fin k, (opinionCount c i : ℝ)) + (undecidedCount c : ℝ) =
          Fintype.card V := by exact_mod_cast h
      linarith
    have hsum3 : (∑ i : Fin k,
          2 * ((opinionCount c i : ℝ) *
            ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ)))) =
        2 * (((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) ^ 2 -
          ∑ i : Fin k, (opinionCount c i : ℝ) ^ 2) := by
      have hrew (i : Fin k) :
          2 * ((opinionCount c i : ℝ) *
            ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ))) =
          2 * ((Fintype.card V : ℝ) - (undecidedCount c : ℝ)) * (opinionCount c i : ℝ) -
            2 * (opinionCount c i : ℝ) ^ 2 := by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_xi]
      ring
    rw [hsum3]
    ring
  rw [hsum_delta]
  ring

/-- One-step integer increment of `opinionCount c i` under a USD interaction of pair `p`. -/
theorem opinionCount_applyInteraction_sub {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Option (Fin k)) (i : Fin k) (p : DistinctPair V) :
    (opinionCount (applyInteraction (usdTransition k) p c) i : ℤ) - (opinionCount c i : ℤ) =
      if (c p.fst = some i ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some i) then 1
      else if (c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i)) ∨
          (c p.snd = some i ∧ ((c p.fst).isSome ∧ c p.fst ≠ some i)) then -1
      else 0 := by
  unfold opinionCount applyInteraction
  rw [card_filter_update_pair c p _ _ (some i)]
  cases ha : c p.fst with
  | none =>
    cases hb : c p.snd with
    | none => simp [usdTransition]
    | some j => by_cases hij : j = i <;> simp [usdTransition, hij]
  | some a =>
    cases hb : c p.snd with
    | none => by_cases hai : a = i <;> simp [usdTransition, hai]
    | some b =>
      by_cases hab : a = b
      · subst hab; simp [usdTransition]
      · by_cases hai : a = i
        · subst hai
          have hbi : b ≠ a := Ne.symm hab
          simp [usdTransition, hab, hbi]
        · by_cases hbi : b = i
          · subst hbi
            simp [usdTransition, hab]
          · simp [usdTransition, hab, hai, hbi]

/-- In any USD step, `x_i` changes by `-1`, `0`, or `+1`. -/
theorem opinionCount_step_mem {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) (i : Fin k)
    {c' : V → Option (Fin k)} (hc' : c' ∈ (usdChain V hn k c).support) :
    (opinionCount c' i : ℤ) - (opinionCount c i : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [usdChain, protocolChain, usdProtocol, PMF.mem_support_map_iff] at hc'
  obtain ⟨p, _, rfl⟩ := hc'
  rw [opinionCount_applyInteraction_sub]
  split_ifs <;> simp

/-- Exact probability that `x_i` increases by `1` in one USD step (`arXiv:2505.02765`, L489):
`2 * x_i * u / (n * (n - 1))`. -/
theorem opinionCount_prob_inc {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) (i : Fin k) :
    ((usdChain V hn k c).toOuterMeasure
        {c' | (opinionCount c' i : ℤ) = (opinionCount c i : ℤ) + 1}).toReal =
      2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have : Nonempty (DistinctPair V) := nonempty_distinctPair hn
  change (((PMF.uniformOfFintype (DistinctPair V)).map
      (fun p => applyInteraction (usdTransition k) p c)).toOuterMeasure _).toReal = _
  rw [PMF.toOuterMeasure_map_apply]
  have hev : (fun p => applyInteraction (usdTransition k) p c) ⁻¹'
      {c' | (opinionCount c' i : ℤ) = (opinionCount c i : ℤ) + 1} =
      {p : DistinctPair V |
        (c p.fst = some i ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some i)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h := opinionCount_applyInteraction_sub c i p
    constructor
    · intro heq
      have h1 : (opinionCount (applyInteraction (usdTransition k) p c) i : ℤ) -
          (opinionCount c i : ℤ) = 1 := by omega
      rw [h1] at h
      split_ifs at h with hpos hneg
      · exact hpos
      · omega
    · intro hpos
      rw [ite_eq_left hpos] at h
      omega
  rw [hev, toOuterMeasure_uniformOfFintype_toReal]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : DistinctPair V => c p.fst = some i ∧ c p.snd = none)
      (Finset.univ.filter fun p : DistinctPair V => c p.fst = none ∧ c p.snd = some i) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1.1] at h2
  have hfilt : (Finset.univ.filter fun p : DistinctPair V =>
      p ∈ {p : DistinctPair V |
        (c p.fst = some i ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some i)}) =
      (Finset.univ.filter fun p : DistinctPair V => c p.fst = some i ∧ c p.snd = none) ∪
      (Finset.univ.filter fun p : DistinctPair V => c p.fst = none ∧ c p.snd = some i) := by
    ext p; simp
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  have hc1 := card_distinctPair_disjoint (fun v : V => c v = some i) (fun v => c v = none)
    (fun v ⟨h1, h2⟩ => by simp [h1] at h2)
  have hc2 := card_distinctPair_disjoint (fun v : V => c v = none) (fun v => c v = some i)
    (fun v ⟨h1, h2⟩ => by simp [h1] at h2)
  rw [hc1, hc2, card_distinctPair]
  unfold opinionCount undecidedCount
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  ring

/-- Exact probability that `x_i` decreases by `1` in one USD step (`arXiv:2505.02765`, L491):
`2 * x_i * (n - u - x_i) / (n * (n - 1))`. -/
theorem opinionCount_prob_dec {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) (i : Fin k) :
    ((usdChain V hn k c).toOuterMeasure
        {c' | (opinionCount c' i : ℤ) = (opinionCount c i : ℤ) - 1}).toReal =
      2 * (opinionCount c i : ℝ) *
        ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have : Nonempty (DistinctPair V) := nonempty_distinctPair hn
  change (((PMF.uniformOfFintype (DistinctPair V)).map
      (fun p => applyInteraction (usdTransition k) p c)).toOuterMeasure _).toReal = _
  rw [PMF.toOuterMeasure_map_apply]
  have hev : (fun p => applyInteraction (usdTransition k) p c) ⁻¹'
      {c' | (opinionCount c' i : ℤ) = (opinionCount c i : ℤ) - 1} =
      {p : DistinctPair V |
        (c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i)) ∨
        (c p.snd = some i ∧ ((c p.fst).isSome ∧ c p.fst ≠ some i))} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h := opinionCount_applyInteraction_sub c i p
    constructor
    · intro heq
      have h1 : (opinionCount (applyInteraction (usdTransition k) p c) i : ℤ) -
          (opinionCount c i : ℤ) = -1 := by omega
      rw [h1] at h
      split_ifs at h with hpos hneg
      exact hneg
    · intro hneg
      have hnotpos : ¬ ((c p.fst = some i ∧ c p.snd = none) ∨
          (c p.fst = none ∧ c p.snd = some i)) := by
        rcases hneg with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> simp [h3, h4] at h1 h2
        · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> simp [h3, h4] at h1 h2
      rw [ite_eq_right hnotpos, ite_eq_left hneg] at h
      omega
  rw [hev, toOuterMeasure_uniformOfFintype_toReal]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : DistinctPair V =>
        c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i))
      (Finset.univ.filter fun p : DistinctPair V =>
        ((c p.fst).isSome ∧ c p.fst ≠ some i) ∧ c p.snd = some i) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1.2 h1.1
  have hfilt : (Finset.univ.filter fun p : DistinctPair V =>
      p ∈ {p : DistinctPair V |
        (c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i)) ∨
        (c p.snd = some i ∧ ((c p.fst).isSome ∧ c p.fst ≠ some i))}) =
      (Finset.univ.filter fun p : DistinctPair V =>
        c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i)) ∪
      (Finset.univ.filter fun p : DistinctPair V =>
        ((c p.fst).isSome ∧ c p.fst ≠ some i) ∧ c p.snd = some i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_union]
    tauto
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  have hc1 := card_distinctPair_disjoint (fun v : V => c v = some i)
    (fun v => (c v).isSome ∧ c v ≠ some i) (fun v ⟨h1, _, h2⟩ => h2 h1)
  have hc2 := card_distinctPair_disjoint (fun v : V => (c v).isSome ∧ c v ≠ some i)
    (fun v => c v = some i) (fun v ⟨⟨_, h1⟩, h2⟩ => h1 h2)
  rw [hc1, hc2, card_distinctPair]
  have hother : ((Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card : ℝ) =
      (Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) := by
    have h12 : Disjoint (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i)
        (Finset.univ.filter fun v : V => c v = some i) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hv1.2 hv2
    have hu12 : (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i) ∪
        (Finset.univ.filter fun v : V => c v = some i) =
        Finset.univ.filter fun v : V => c v ≠ none := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases c v with
      | none => simp
      | some m => by_cases hmi : m = i <;> simp [hmi]
    have hnat : (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card +
        opinionCount c i + undecidedCount c = Fintype.card V := by
      unfold opinionCount undecidedCount
      rw [← Finset.card_union_of_disjoint h12, hu12, add_comm]
      exact Finset.card_filter_add_card_filter_not (fun v : V => c v = none)
    have hcast : ((Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i).card : ℝ) +
        (opinionCount c i : ℝ) + (undecidedCount c : ℝ) = Fintype.card V := by
      exact_mod_cast hnat
    linarith
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one, hother]
  unfold opinionCount
  ring

/-- One-step integer increment of `Δ_{ij} = x_i - x_j` for distinct opinions `i ≠ j`. -/
theorem opinionDiff_applyInteraction_sub {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j) (p : DistinctPair V) :
    opinionDiff (applyInteraction (usdTransition k) p c) i j - opinionDiff c i j =
      if (c p.fst = some i ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some i) ∨
         (c p.fst = some j ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i ∧ c p.snd ≠ some j)) ∨
         (((c p.fst).isSome ∧ c p.fst ≠ some i ∧ c p.fst ≠ some j) ∧ c p.snd = some j) then 1
      else if (c p.fst = some j ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some j) ∨
         (c p.fst = some i ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i ∧ c p.snd ≠ some j)) ∨
         (((c p.fst).isSome ∧ c p.fst ≠ some i ∧ c p.fst ≠ some j) ∧ c p.snd = some i) then -1
      else 0 := by
  have hi := opinionCount_applyInteraction_sub c i p
  have hj := opinionCount_applyInteraction_sub c j p
  have hdiff : opinionDiff (applyInteraction (usdTransition k) p c) i j - opinionDiff c i j =
      ((opinionCount (applyInteraction (usdTransition k) p c) i : ℤ) - (opinionCount c i : ℤ)) -
      ((opinionCount (applyInteraction (usdTransition k) p c) j : ℤ) - (opinionCount c j : ℤ)) := by
    unfold opinionDiff; ring
  rw [hdiff, hi, hj]
  cases ha : c p.fst with
  | none =>
    cases hb : c p.snd with
    | none => simp
    | some b =>
      by_cases hbi : b = i
      · subst hbi; simp [hij]
      · by_cases hbj : b = j
        · subst hbj; simp [Ne.symm hij]
        · simp [hbi, hbj]
  | some a =>
    cases hb : c p.snd with
    | none =>
      by_cases hai : a = i
      · subst hai; simp [hij]
      · by_cases haj : a = j
        · subst haj; simp [Ne.symm hij]
        · simp [hai, haj]
    | some b =>
      by_cases hai : a = i
      · subst hai
        by_cases hbi : b = a
        · subst hbi; simp [hij]
        · by_cases hbj : b = j
          · subst hbj; simp [hij, Ne.symm hij]
          · simp [hij, hbi, hbj]
      · by_cases haj : a = j
        · subst haj
          by_cases hbi : b = i
          · subst hbi; simp [hij, Ne.symm hij]
          · by_cases hbj : b = a
            · subst hbj; simp [Ne.symm hij]
            · simp [Ne.symm hij, hbi, hbj]
        · by_cases hbi : b = i
          · subst hbi; simp [hai, haj, hij]
          · by_cases hbj : b = j
            · subst hbj; simp [hai, haj, Ne.symm hij]
            · simp [hai, haj, hbi, hbj]

/-- In any USD step, `Δ_{ij}` (`i ≠ j`) changes by `-1`, `0`, or `+1`. -/
theorem opinionDiff_step_mem {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j)
    {c' : V → Option (Fin k)} (hc' : c' ∈ (usdChain V hn k c).support) :
    opinionDiff c' i j - opinionDiff c i j ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [usdChain, protocolChain, usdProtocol, PMF.mem_support_map_iff] at hc'
  obtain ⟨p, _, rfl⟩ := hc'
  rw [opinionDiff_applyInteraction_sub c hij]
  split_ifs <;> simp

private theorem card_other_two_opinions {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    ((Finset.univ.filter fun v : V =>
        (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j).card : ℝ) =
      (Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
        (opinionCount c j : ℝ) := by
  classical
  let S_other := Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j
  let S_i := Finset.univ.filter fun v : V => c v = some i
  let S_j := Finset.univ.filter fun v : V => c v = some j
  have h1 : Disjoint S_other S_i := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S_other, S_i, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2.1 h2
  have h2 : Disjoint (S_other ∪ S_i) S_j := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S_other, S_i, S_j, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact h1.2.2 h2
    · exact hij (Option.some.inj (h1.symm.trans h2))
  have hunion : (S_other ∪ S_i) ∪ S_j = Finset.univ.filter fun v : V => c v ≠ none := by
    ext v
    simp only [S_other, S_i, S_j, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c v with
    | none => simp
    | some m =>
      by_cases hmi : m = i
      · subst hmi; simp
      · by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmi, hmj]
  have hnat : S_other.card + opinionCount c i + opinionCount c j + undecidedCount c =
      Fintype.card V := by
    change S_other.card + S_i.card + S_j.card +
        (Finset.univ.filter fun v : V => c v = none).card = Fintype.card V
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hunion, add_comm]
    exact Finset.card_filter_add_card_filter_not (fun v : V => c v = none)
  have hcast : (S_other.card : ℝ) + (opinionCount c i : ℝ) + (opinionCount c j : ℝ) +
      (undecidedCount c : ℝ) = Fintype.card V := by exact_mod_cast hnat
  linarith

/-- Exact probability that `Δ_{ij} = x_i - x_j` increases by `1` in one USD step
(`arXiv:2505.02765`, Lemma 3.4 proof, L538):
`(2 * x_i * u + 2 * x_j * (n - u - x_i - x_j)) / (n * (n - 1))`. -/
theorem opinionDiff_prob_inc {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    ((usdChain V hn k c).toOuterMeasure
        {c' | opinionDiff c' i j = opinionDiff c i j + 1}).toReal =
      (2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c j : ℝ) *
          ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have : Nonempty (DistinctPair V) := nonempty_distinctPair hn
  change (((PMF.uniformOfFintype (DistinctPair V)).map
      (fun p => applyInteraction (usdTransition k) p c)).toOuterMeasure _).toReal = _
  rw [PMF.toOuterMeasure_map_apply]
  let A₁ := Finset.univ.filter fun p : DistinctPair V => c p.fst = some i ∧ c p.snd = none
  let A₂ := Finset.univ.filter fun p : DistinctPair V => c p.fst = none ∧ c p.snd = some i
  let A₃ := Finset.univ.filter fun p : DistinctPair V =>
    c p.fst = some j ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i ∧ c p.snd ≠ some j)
  let A₄ := Finset.univ.filter fun p : DistinctPair V =>
    ((c p.fst).isSome ∧ c p.fst ≠ some i ∧ c p.fst ≠ some j) ∧ c p.snd = some j
  have hev : (fun p => applyInteraction (usdTransition k) p c) ⁻¹'
      {c' | opinionDiff c' i j = opinionDiff c i j + 1} =
      ↑(((A₁ ∪ A₂) ∪ A₃) ∪ A₄) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
      A₁, A₂, A₃, A₄, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := opinionDiff_applyInteraction_sub c hij p
    constructor
    · intro heq
      have h1 : opinionDiff (applyInteraction (usdTransition k) p c) i j - opinionDiff c i j = 1 :=
        by omega
      rw [h1] at h
      split_ifs at h with hpos hneg
      · tauto
      · omega
    · intro hmem
      have hpos : (c p.fst = some i ∧ c p.snd = none) ∨ (c p.fst = none ∧ c p.snd = some i) ∨
         (c p.fst = some j ∧ ((c p.snd).isSome ∧ c p.snd ≠ some i ∧ c p.snd ≠ some j)) ∨
         (((c p.fst).isSome ∧ c p.fst ≠ some i ∧ c p.fst ≠ some j) ∧ c p.snd = some j) := by
        tauto
      rw [ite_eq_left hpos] at h
      omega
  rw [hev, toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun p : DistinctPair V =>
      p ∈ (↑(((A₁ ∪ A₂) ∪ A₃) ∪ A₄) : Set _)) = ((A₁ ∪ A₂) ∪ A₃) ∪ A₄ := by
    ext p; simp
  rw [hfilt]
  have hd12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1.1] at h2
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact hij (Option.some.inj (h1.1.symm.trans h2.1))
    · simp [h1.1] at h2
  have hd123_4 : Disjoint ((A₁ ∪ A₂) ∪ A₃) A₄ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · simp [h1.2] at h2
    · exact hij (Option.some.inj (h1.2.symm.trans h2.2))
    · exact h2.1.2.2 h1.1
  rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12]
  have hc1 : A₁.card = opinionCount c i * undecidedCount c :=
    card_distinctPair_disjoint (fun v : V => c v = some i) (fun v : V => c v = none)
      (fun v ⟨h1, h2⟩ => by simp [h1] at h2)
  have hc2 : A₂.card = undecidedCount c * opinionCount c i :=
    card_distinctPair_disjoint (fun v : V => c v = none) (fun v : V => c v = some i)
      (fun v ⟨h1, h2⟩ => by simp [h1] at h2)
  have hc3 : A₃.card = opinionCount c j *
      (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j).card :=
    card_distinctPair_disjoint (fun v : V => c v = some j)
      (fun v : V => (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j)
      (fun v ⟨h1, _, _, h2⟩ => h2 h1)
  have hc4 : A₄.card =
      (Finset.univ.filter fun v : V => (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j).card *
        opinionCount c j :=
    card_distinctPair_disjoint (fun v : V => (c v).isSome ∧ c v ≠ some i ∧ c v ≠ some j)
      (fun v : V => c v = some j)
      (fun v ⟨⟨_, _, h1⟩, h2⟩ => h1 h2)
  rw [hc1, hc2, hc3, hc4, card_distinctPair]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  rw [card_other_two_opinions c hij]
  ring

/-- Exact probability that `Δ_{ij} = x_i - x_j` decreases by `1` in one USD step
(`arXiv:2505.02765`, Lemma 3.4 proof, L541):
`(2 * x_j * u + 2 * x_i * (n - u - x_i - x_j)) / (n * (n - 1))`. -/
theorem opinionDiff_prob_dec {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (c : V → Option (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    ((usdChain V hn k c).toOuterMeasure
        {c' | opinionDiff c' i j = opinionDiff c i j - 1}).toReal =
      (2 * (opinionCount c j : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c i : ℝ) *
          ((Fintype.card V : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have hev : {c' : V → Option (Fin k) | opinionDiff c' i j = opinionDiff c i j - 1} =
      {c' : V → Option (Fin k) | opinionDiff c' j i = opinionDiff c j i + 1} := by
    ext c'
    simp only [Set.mem_ofPred_eq, opinionDiff]
    omega
  rw [hev, opinionDiff_prob_inc hn c hij.symm]
  ring

end Papers.arxiv_2505_02765
