module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Congested Clique Model and 3D Subcube Routing Primitives

This module formalizes the synchronous point-to-point Congested Clique model (Section 2.1 of
Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`)
together with explicit, deterministic `O(n^{1/3})`-round two-hop subcube routing and aggregation
protocols underlying Theorem 1 (`simulationTheorem`) and Corollary 1 (general local Gibbs
counting).

## Main definitions

* `Papers.arxiv_2508_13083.CCProtocol`: synchronous all-to-all point-to-point Congested Clique
  protocol on `n` machines (`Fin n`), where in each round every machine sends one message of type
  `Msg` to each machine and produces its own local output solely from its final local state.
* `Papers.arxiv_2508_13083.RandCCProtocol`: randomized Congested Clique protocol with
  independent per-machine private random tapes.
* `Papers.arxiv_2508_13083.CCProtocol.seq`,
  `Papers.arxiv_2508_13083.RandCCProtocol.seq`: sequential composition of Congested Clique
  protocols.
* `Papers.arxiv_2508_13083.gatherAtZero`, `Papers.arxiv_2508_13083.gatherMatrixAtZero`:
  1-round vector gather and `n`-round full matrix gather at machine `0`.
* `Papers.arxiv_2508_13083.cubeRoot`, `Papers.arxiv_2508_13083.blockSize`,
  `Papers.arxiv_2508_13083.twoHopDistribute`, `Papers.arxiv_2508_13083.twoHopAggregate`:
  block partition of `Fin n` into `m = ⌊n^{1/3}⌋` blocks of size `≤ 8 m^2` and deterministic
  `O(m) = O(n^{1/3})`-round point-to-point subcube broadcast and commutative-monoid aggregation.

## Main results

* `Papers.arxiv_2508_13083.CCProtocol.run_seq`,
  `Papers.arxiv_2508_13083.RandCCProtocol.runPMF_seq`: operational semantics of sequential
  composition.
* `Papers.arxiv_2508_13083.twoHopDistribute_correct`,
  `Papers.arxiv_2508_13083.twoHopDistribute_rounds_le`: exact `O(n^{1/3})`-round subcube
  distribution.
* `Papers.arxiv_2508_13083.twoHopAggregate_correct`,
  `Papers.arxiv_2508_13083.twoHopAggregate_rounds_le`: exact `O(n^{1/3})`-round subcube
  aggregation over any commutative monoid.
-/

public section

open scoped ENNReal

universe u v w s r

namespace Papers.arxiv_2508_13083

/-! ### Deterministic and Randomized Congested Clique Protocols -/

/-- A synchronous point-to-point Congested Clique protocol on `n` machines (`Fin n`) with
message alphabet `Msg`, per-machine input types `Input v`, and per-machine local output types
`LocalOut v`. In each of `rounds` synchronous rounds, each machine `v` sends a single message
`send r v s w : Msg` to each machine `w` and updates its local state from all `n` received
messages. Machine `v`'s final output depends solely on machine `v`'s own final state. -/
structure CCProtocol (n : ℕ) (Input : Fin n → Type u) (Msg : Type v)
    (LocalOut : Fin n → Type w) where
  /-- Number of synchronous communication rounds. -/
  rounds : ℕ
  /-- Local memory state type of machine `v`. -/
  State : Fin n → Type s
  /-- Initial local state of machine `v` given its local input. -/
  init : (v : Fin n) → Input v → State v
  /-- Message sent by machine `v` to machine `w` in round `r`. -/
  send : Fin rounds → (v : Fin n) → State v → (w : Fin n) → Msg
  /-- Local state transition of machine `v` in round `r` given incoming messages from all nodes. -/
  step : Fin rounds → (v : Fin n) → State v → (Fin n → Msg) → State v
  /-- Local output extracted by machine `v` from its final state. -/
  out : (v : Fin n) → State v → LocalOut v

namespace CCProtocol

variable {n : ℕ} {Input : Fin n → Type u} {Msg : Type v} {LocalOut : Fin n → Type w}

/-- Machine states after executing the first `r ≤ P.rounds` synchronous rounds. -/
def runAt (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v) :
    (k : ℕ) → k ≤ P.rounds → ∀ v, P.State v
  | 0, _ => fun v ↦ P.init v (inp v)
  | k + 1, hk =>
    let prev := P.runAt inp k (Nat.le_of_succ_le hk)
    fun v ↦ P.step ⟨k, hk⟩ v (prev v) (fun u ↦ P.send ⟨k, hk⟩ u (prev u) v)

/-- The vector of local outputs produced by running `P` for all `P.rounds` rounds. -/
def run (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v) :
    ∀ v, LocalOut v :=
  fun v ↦ P.out v (P.runAt inp P.rounds le_rfl v)

theorem runAt_zero (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v)
    (h : 0 ≤ P.rounds) : P.runAt inp 0 h = fun v ↦ P.init v (inp v) := by
  rfl

theorem runAt_succ (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v)
    (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    P.runAt inp (k + 1) hk =
      let prev := P.runAt inp k (Nat.le_of_succ_le hk)
      fun v ↦ P.step ⟨k, hk⟩ v (prev v) (fun u ↦ P.send ⟨k, hk⟩ u (prev u) v) := by
  rfl

theorem run_eq (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v) :
    P.run inp = fun v ↦ P.out v (P.runAt inp P.rounds le_rfl v) := by
  rfl

/-- A 0-round local computation protocol requiring no communication. -/
def localComp (f : (v : Fin n) → Input v → LocalOut v) :
    CCProtocol.{u, 0, w, w} n Input PUnit LocalOut where
  rounds := 0
  State := LocalOut
  init := f
  send k := Fin.elim0 k
  step k := Fin.elim0 k
  out _ st := st

theorem run_localComp (f : (v : Fin n) → Input v → LocalOut v) (inp : ∀ v, Input v) :
    (localComp f).run inp = fun v ↦ f v (inp v) := by
  rfl

/-- Pre-compose a protocol with a local input map (0 extra rounds). -/
def comapInput {Input' : Fin n → Type r} (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) : CCProtocol.{r, v, w, s} n Input' Msg LocalOut where
  rounds := P.rounds
  State := P.State
  init v x := P.init v (f v x)
  send := P.send
  step := P.step
  out := P.out

theorem run_comapInput {Input' : Fin n → Type r}
    (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) (inp : ∀ v, Input' v) :
    (P.comapInput f).run inp = P.run (fun v ↦ f v (inp v)) := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      (P.comapInput f).runAt inp k hk = P.runAt (fun v ↦ f v (inp v)) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      funext v
      dsimp only [runAt]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  funext v
  change P.out v ((P.comapInput f).runAt inp P.rounds le_rfl v) =
    P.out v (P.runAt (fun v ↦ f v (inp v)) P.rounds le_rfl v)
  rw [hAt P.rounds le_rfl]

/-- Post-compose a protocol with a local output map (0 extra rounds). -/
def mapOut {LocalOut' : Fin n → Type r} (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) :
    CCProtocol.{u, v, r, s} n Input Msg LocalOut' where
  rounds := P.rounds
  State := P.State
  init := P.init
  send := P.send
  step := P.step
  out v st := g v (P.out v st)

theorem run_mapOut {LocalOut' : Fin n → Type r}
    (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) (inp : ∀ v, Input v) :
    (P.mapOut g).run inp = fun v ↦ g v (P.run inp v) := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      (P.mapOut g).runAt inp k hk = P.runAt inp k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      funext v
      dsimp only [runAt]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  funext v
  change g v (P.out v ((P.mapOut g).runAt inp P.rounds le_rfl v)) =
    g v (P.out v (P.runAt inp P.rounds le_rfl v))
  rw [hAt P.rounds le_rfl]

/-- Embed the message alphabet along a split injection without changing rounds or outputs. -/
def mapMsg {Msg₂ : Type r} (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (enc : Msg → Msg₂) (dec : Msg₂ → Msg) : CCProtocol.{u, r, w, s} n Input Msg₂ LocalOut where
  rounds := P.rounds
  State := P.State
  init := P.init
  send k v st w := enc (P.send k v st w)
  step k v st inbox := P.step k v st (fun u ↦ dec (inbox u))
  out := P.out

theorem run_mapMsg {Msg₂ : Type r} (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (enc : Msg → Msg₂) (dec : Msg₂ → Msg) (h : ∀ m, dec (enc m) = m) (inp : ∀ v, Input v) :
    (P.mapMsg enc dec).run inp = P.run inp := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      (P.mapMsg enc dec).runAt inp k hk = P.runAt inp k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      funext v
      dsimp only [runAt]
      rw [ih (Nat.le_of_succ_le hk)]
      simp only [mapMsg, h]
  funext v
  change P.out v ((P.mapMsg enc dec).runAt inp P.rounds le_rfl v) =
    P.out v (P.runAt inp P.rounds le_rfl v)
  rw [hAt P.rounds le_rfl]

/-- Keep a copy of each machine's input alongside a protocol's output (0 extra rounds). -/
def withInput (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) :
    CCProtocol.{u, v, max u w, max u s} n Input Msg (fun v ↦ Input v × LocalOut v) where
  rounds := P.rounds
  State v := Input v × P.State v
  init v x := (x, P.init v x)
  send k v st w := P.send k v st.2 w
  step k v st inbox := (st.1, P.step k v st.2 inbox)
  out v st := (st.1, P.out v st.2)

theorem run_withInput (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v) :
    (P.withInput).run inp = fun v ↦ (inp v, P.run inp v) := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      (P.withInput).runAt inp k hk = fun v ↦ (inp v, P.runAt inp k hk v) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      funext v
      dsimp only [runAt]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  funext v
  change (((P.withInput).runAt inp P.rounds le_rfl v).1,
      P.out v ((P.withInput).runAt inp P.rounds le_rfl v).2) =
    (inp v, P.out v (P.runAt inp P.rounds le_rfl v))
  rw [hAt P.rounds le_rfl]

/-- Sequential composition of two Congested Clique protocols sharing message alphabet `Msg`.
Phase 1 executes `P₁` for `P₁.rounds`; phase 2 initializes `P₂` locally from `P₁`'s output and
runs `P₂` for `P₂.rounds`. -/
def seq {Mid : Fin n → Type r}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg LocalOut) :
    CCProtocol.{u, v, w, s} n Input Msg LocalOut where
  rounds := P₁.rounds + P₂.rounds
  State v := P₁.State v × Option (P₂.State v)
  init v x := (P₁.init v x, none)
  send k v st w :=
    if hk : k.1 < P₁.rounds then
      P₁.send ⟨k.1, hk⟩ v st.1 w
    else
      let st₂ := st.2.getD (P₂.init v (P₁.out v st.1))
      P₂.send ⟨k.1 - P₁.rounds, by omega⟩ v st₂ w
  step k v st inbox :=
    if hk : k.1 < P₁.rounds then
      (P₁.step ⟨k.1, hk⟩ v st.1 inbox, none)
    else
      let st₂ := st.2.getD (P₂.init v (P₁.out v st.1))
      (st.1, some (P₂.step ⟨k.1 - P₁.rounds, by omega⟩ v st₂ inbox))
  out v st :=
    let st₂ := st.2.getD (P₂.init v (P₁.out v st.1))
    P₂.out v st₂

private theorem runAt_seq_le {Mid : Fin n → Type r}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg LocalOut) (inp : ∀ v, Input v)
    (k : ℕ) (hk : k ≤ P₁.rounds) :
    (P₁.seq P₂).runAt inp k (Nat.le_trans hk (Nat.le_add_right _ _)) =
      fun v ↦ (P₁.runAt inp k hk v, none) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    have hlt : k < P₁.rounds := hk
    dsimp only [runAt]
    rw [ih (Nat.le_of_succ_le hk)]
    dsimp only [seq]
    rw [dite_eq_left hlt]
    congr 2
    funext u
    rw [dite_eq_left hlt]

private theorem runAt_seq_add {Mid : Fin n → Type r}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg LocalOut) (inp : ∀ v, Input v)
    (k : ℕ) (hk : k ≤ P₂.rounds) :
    ∀ v,
      ((P₁.seq P₂).runAt inp (P₁.rounds + k) (Nat.add_le_add_left hk P₁.rounds) v).2.getD
          (P₂.init v (P₁.out v
            ((P₁.seq P₂).runAt inp (P₁.rounds + k) (Nat.add_le_add_left hk P₁.rounds) v).1)) =
        P₂.runAt (P₁.run inp) k hk v := by
  induction k with
  | zero =>
    intro v
    have h1 := runAt_seq_le P₁ P₂ inp P₁.rounds le_rfl
    simpa [run, runAt] using congrArg (fun f ↦
      (f v).2.getD (P₂.init v (P₁.out v (f v).1))) h1
  | succ k ih =>
    intro v
    have hge : ¬(P₁.rounds + k < P₁.rounds) := by omega
    have hfin : (⟨P₁.rounds + k - P₁.rounds, by omega⟩ : Fin P₂.rounds) = ⟨k, hk⟩ :=
      Fin.ext (by dsimp only; omega)
    set prev := (P₁.seq P₂).runAt inp (P₁.rounds + k)
      (Nat.add_le_add_left (Nat.le_of_succ_le hk) P₁.rounds)
    have hstep :
        (P₁.seq P₂).runAt inp (P₁.rounds + (k + 1)) (Nat.add_le_add_left hk P₁.rounds) v =
          (P₁.seq P₂).step ⟨P₁.rounds + k, Nat.add_le_add_left hk P₁.rounds⟩ v (prev v)
            (fun u ↦ (P₁.seq P₂).send ⟨P₁.rounds + k, Nat.add_le_add_left hk P₁.rounds⟩ u
              (prev u) v) := rfl
    rw [hstep]
    dsimp only [seq]
    rw [dite_eq_right hge, Option.getD_some]
    have ih' := ih (Nat.le_of_succ_le hk)
    dsimp only [runAt]
    rw [ih' v]
    have hsend :
        (fun u ↦
          if hk' : P₁.rounds + k < P₁.rounds then
            P₁.send ⟨P₁.rounds + k, hk'⟩ u (prev u).1 v
          else
            P₂.send ⟨P₁.rounds + k - P₁.rounds, by omega⟩ u
              ((prev u).2.getD (P₂.init u (P₁.out u (prev u).1))) v) =
        fun u ↦ P₂.send ⟨k, hk⟩ u (P₂.runAt (P₁.run inp) k (Nat.le_of_succ_le hk) u) v := by
      funext u
      rw [dite_eq_right hge, ih' u]
      exact congrArg (fun r ↦ P₂.send r u _ v) hfin
    rw [hsend]
    exact congrArg (fun r ↦ P₂.step r v _ _) hfin

theorem run_seq {Mid : Fin n → Type r}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg LocalOut)
    (inp : ∀ v, Input v) :
    (P₁.seq P₂).run inp = P₂.run (P₁.run inp) := by
  funext v
  simp only [run, seq]
  exact congrArg (P₂.out v) (runAt_seq_add P₁ P₂ inp P₂.rounds le_rfl v)

/-- Sequential composition of two protocols with possibly different message alphabets, embedding
both into `Msg₁ ⊕ Msg₂`. -/
def seqSum {Mid : Fin n → Type r} {Msg₂ : Type v}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg₂ LocalOut)
    [Inhabited Msg] [Inhabited Msg₂] :
    CCProtocol.{u, v, w, s} n Input (Msg ⊕ Msg₂) LocalOut :=
  (P₁.mapMsg Sum.inl (fun m ↦ m.elim id (fun _ ↦ default))).seq
    (P₂.mapMsg Sum.inr (fun m ↦ m.elim (fun _ ↦ default) id))

theorem run_seqSum {Mid : Fin n → Type r} {Msg₂ : Type v}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg₂ LocalOut)
    [Inhabited Msg] [Inhabited Msg₂] (inp : ∀ v, Input v) :
    (P₁.seqSum P₂).run inp = P₂.run (P₁.run inp) := by
  unfold seqSum
  rw [run_seq, run_mapMsg _ _ _ (fun _ ↦ rfl), run_mapMsg _ _ _ (fun _ ↦ rfl)]

theorem rounds_localComp (f : (v : Fin n) → Input v → LocalOut v) :
    (localComp f).rounds = 0 := by
  rfl

theorem rounds_comapInput {Input' : Fin n → Type r}
    (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) :
    (P.comapInput f).rounds = P.rounds := by
  rfl

theorem rounds_mapOut {LocalOut' : Fin n → Type r}
    (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) :
    (P.mapOut g).rounds = P.rounds := by
  rfl

theorem rounds_mapMsg {Msg' : Type r}
    (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut)
    (enc : Msg → Msg') (dec : Msg' → Msg) :
    (P.mapMsg enc dec).rounds = P.rounds := by
  rfl

theorem rounds_withInput (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) :
    P.withInput.rounds = P.rounds := by
  rfl

theorem rounds_seq {Mid : Fin n → Type r}
    (P₁ : CCProtocol.{u, v, r, s} n Input Msg Mid)
    (P₂ : CCProtocol.{r, v, w, s} n Mid Msg LocalOut) :
    (P₁.seq P₂).rounds = P₁.rounds + P₂.rounds := by
  rfl

end CCProtocol

/-- A randomized Congested Clique protocol on `n` machines: each machine `v` draws an
independent private random tape from `randPMF v` before executing a deterministic `CCProtocol`. -/
structure RandCCProtocol (n : ℕ) (Input : Fin n → Type u) (Msg : Type v)
    (LocalOut : Fin n → Type w) where
  /-- Local private random tape type at machine `v`. -/
  Rand : Fin n → Type r
  /-- Finiteness of each machine's private random tape space. -/
  finiteRand : ∀ v, Finite (Rand v)
  /-- Distribution of machine `v`'s private random tape. -/
  randPMF : ∀ v, PMF (Rand v)
  /-- Underlying deterministic synchronous protocol consuming `(input v, rand v)`. -/
  protocol : CCProtocol.{max u r, v, w, s} n (fun v ↦ Input v × Rand v) Msg LocalOut

namespace RandCCProtocol

variable {n : ℕ} {Input : Fin n → Type u} {Msg : Type v} {LocalOut : Fin n → Type w}

/-- Number of synchronous communication rounds of a randomized Congested Clique protocol. -/
def rounds (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut) : ℕ :=
  P.protocol.rounds

theorem rounds_eq (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut) :
    P.rounds = P.protocol.rounds := by
  rfl

/-- Output probability distribution of `P` on input `inp`, induced by independent per-machine
private randomness `PMF.pi P.randPMF`. -/
noncomputable def runPMF (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (inp : ∀ v, Input v) : PMF (∀ v, LocalOut v) :=
  (@Cslib.Probability.PMF.pi (Fin n) _ P.Rand P.finiteRand P.randPMF).map
    fun t ↦ P.protocol.run fun v ↦ (inp v, t v)

theorem runPMF_eq (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (inp : ∀ v, Input v) :
    P.runPMF inp =
      (@Cslib.Probability.PMF.pi (Fin n) _ P.Rand P.finiteRand P.randPMF).map
        fun t ↦ P.protocol.run fun v ↦ (inp v, t v) := by
  rfl

/-- Lift a deterministic `CCProtocol` to a `RandCCProtocol` with trivial randomness. -/
noncomputable def ofDet (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) :
    RandCCProtocol.{u, v, w, s, 0} n Input Msg LocalOut where
  Rand _ := PUnit.{1}
  finiteRand _ := inferInstanceAs (Finite PUnit.{1})
  randPMF _ := PMF.pure PUnit.unit
  protocol := P.comapInput (fun _ x ↦ x.1)

theorem rounds_ofDet (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) :
    (ofDet P).rounds = P.rounds := by
  rfl

theorem runPMF_ofDet (P : CCProtocol.{u, v, w, s} n Input Msg LocalOut) (inp : ∀ v, Input v) :
    (ofDet P).runPMF inp = PMF.pure (P.run inp) := by
  have hpi : Cslib.Probability.PMF.pi (fun _ : Fin n ↦ PMF.pure (PUnit.unit : PUnit.{1})) =
      PMF.pure (fun _ : Fin n ↦ (PUnit.unit : PUnit.{1})) := by
    ext t
    rw [Cslib.Probability.PMF.pi_apply]
    have ht : t = fun _ ↦ (PUnit.unit : PUnit.{1}) := by funext v; cases t v; rfl
    subst ht
    simp
  rw [runPMF, ofDet, hpi, PMF.pure_map]
  congr 1
  exact P.run_comapInput (fun _ x ↦ x.1) (fun v ↦ (inp v, PUnit.unit))

/-- Pre-compose a randomized protocol with a local input map (0 extra rounds). -/
def comapInput {Input' : Fin n → Type u} (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) :
    RandCCProtocol.{u, v, w, s, r} n Input' Msg LocalOut where
  Rand := P.Rand
  finiteRand := P.finiteRand
  randPMF := P.randPMF
  protocol := P.protocol.comapInput (fun v x ↦ (f v x.1, x.2))

theorem runPMF_comapInput {Input' : Fin n → Type u}
    (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) (inp : ∀ v, Input' v) :
    (P.comapInput f).runPMF inp = P.runPMF (fun v ↦ f v (inp v)) := by
  unfold runPMF comapInput
  congr 1
  funext t
  exact P.protocol.run_comapInput (fun v x ↦ (f v x.1, x.2)) (fun v ↦ (inp v, t v))

theorem rounds_comapInput {Input' : Fin n → Type u}
    (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (f : (v : Fin n) → Input' v → Input v) :
    (P.comapInput f).rounds = P.rounds := by
  rfl

/-- Post-compose a randomized protocol with a local output map (0 extra rounds). -/
def mapOut {LocalOut' : Fin n → Type w} (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) :
    RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut' where
  Rand := P.Rand
  finiteRand := P.finiteRand
  randPMF := P.randPMF
  protocol := P.protocol.mapOut g

theorem rounds_mapOut {LocalOut' : Fin n → Type w}
    (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) :
    (P.mapOut g).rounds = P.rounds := by
  rfl

theorem runPMF_mapOut {LocalOut' : Fin n → Type w}
    (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (g : (v : Fin n) → LocalOut v → LocalOut' v) (inp : ∀ v, Input v) :
    (P.mapOut g).runPMF inp = (P.runPMF inp).map (fun out v ↦ g v (out v)) := by
  unfold runPMF mapOut
  rw [PMF.map_comp]
  congr 1
  funext t
  exact P.protocol.run_mapOut g (fun v ↦ (inp v, t v))

/-- Re-encode a randomized protocol's message alphabet via a section-retraction pair
(`0` extra rounds). -/
def mapMsg {Msg' : Type*} (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (enc : Msg → Msg') (dec : Msg' → Msg) :
    RandCCProtocol.{u, _, w, s, r} n Input Msg' LocalOut where
  Rand := P.Rand
  finiteRand := P.finiteRand
  randPMF := P.randPMF
  protocol := P.protocol.mapMsg enc dec

theorem rounds_mapMsg {Msg' : Type*} (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (enc : Msg → Msg') (dec : Msg' → Msg) :
    (P.mapMsg enc dec).rounds = P.rounds := by
  rfl

theorem runPMF_mapMsg {Msg' : Type*} (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (enc : Msg → Msg') (dec : Msg' → Msg) (h : ∀ m, dec (enc m) = m) (inp : ∀ v, Input v) :
    (P.mapMsg enc dec).runPMF inp = P.runPMF inp := by
  unfold runPMF mapMsg
  congr 1
  funext t
  exact P.protocol.run_mapMsg enc dec h (fun v ↦ (inp v, t v))

/-- Keep each machine's input alongside a randomized protocol's output (`0` extra rounds). -/
def withInput (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut) :
    RandCCProtocol.{u, v, max u w, max (max u r) s, r} n Input Msg
      (fun v ↦ Input v × LocalOut v) where
  Rand := P.Rand
  finiteRand := P.finiteRand
  randPMF := P.randPMF
  protocol := P.protocol.withInput.mapOut fun _ pair ↦ (pair.1.1, pair.2)

theorem rounds_withInput (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut) :
    P.withInput.rounds = P.rounds := by
  rfl

theorem runPMF_withInput (P : RandCCProtocol.{u, v, w, s, r} n Input Msg LocalOut)
    (inp : ∀ v, Input v) :
    P.withInput.runPMF inp = (P.runPMF inp).map (fun out v ↦ (inp v, out v)) := by
  unfold runPMF withInput
  rw [PMF.map_comp]
  congr 1
  funext t
  dsimp only [Function.comp_apply]
  rw [CCProtocol.run_mapOut, CCProtocol.run_withInput]

/-- Prepend a deterministic protocol `P₁` before a randomized protocol `P₂` with possibly
distinct message alphabets, embedding messages into `Msg₁ ⊕ Msg₂` (`P₁.rounds + P₂.rounds`
rounds). -/
def preSeqDet.{u₁, v₁, v₂, w₁, w₂, s₁, s₂, r₁} {n : ℕ}
    {Input : Fin n → Type u₁} {Mid : Fin n → Type w₁} {LocalOut : Fin n → Type w₂}
    {Msg₁ : Type v₁} {Msg₂ : Type v₂}
    [Inhabited Msg₁] [Inhabited Msg₂]
    (P₁ : CCProtocol.{u₁, v₁, w₁, s₁} n Input Msg₁ Mid)
    (P₂ : RandCCProtocol.{w₁, v₂, w₂, s₂, r₁} n Mid Msg₂ LocalOut) :
    RandCCProtocol.{u₁, max v₁ v₂, w₂, max s₁ s₂ r₁, r₁} n Input (Msg₁ ⊕ Msg₂) LocalOut where
  Rand := P₂.Rand
  finiteRand := P₂.finiteRand
  randPMF := P₂.randPMF
  protocol :=
    let enc₁ : CCProtocol.{max u₁ r₁, max v₁ v₂, max w₁ r₁, max s₁ s₂ r₁} n
        (fun v ↦ Input v × P₂.Rand v) (Msg₁ ⊕ Msg₂) (fun v ↦ Mid v × P₂.Rand v) :=
      { rounds := P₁.rounds
        State := fun v ↦ ULift.{max s₂ r₁, s₁} (P₁.State v) × P₂.Rand v
        init := fun v x ↦ (ULift.up (P₁.init v x.1), x.2)
        send := fun k v st w ↦ Sum.inl (P₁.send k v st.1.down w)
        step := fun k v st inbox ↦
          (ULift.up (P₁.step k v st.1.down (fun u ↦ (inbox u).elim id (fun _ ↦ default))), st.2)
        out := fun v st ↦ (P₁.out v st.1.down, st.2) }
    let enc₂ : CCProtocol.{max w₁ r₁, max v₁ v₂, w₂, max s₁ s₂ r₁} n
        (fun v ↦ Mid v × P₂.Rand v) (Msg₁ ⊕ Msg₂) LocalOut :=
      { rounds := P₂.protocol.rounds
        State := fun v ↦ ULift.{max s₁ r₁, s₂} (P₂.protocol.State v)
        init := fun v x ↦ ULift.up (P₂.protocol.init v x)
        send := fun k v st w ↦ Sum.inr (P₂.protocol.send k v st.down w)
        step := fun k v st inbox ↦
          ULift.up (P₂.protocol.step k v st.down (fun u ↦ (inbox u).elim (fun _ ↦ default) id))
        out := fun v st ↦ P₂.protocol.out v st.down }
    enc₁.seq enc₂

theorem rounds_preSeqDet.{u₁, v₁, v₂, w₁, w₂, s₁, s₂, r₁} {n : ℕ}
    {Input : Fin n → Type u₁} {Mid : Fin n → Type w₁} {LocalOut : Fin n → Type w₂}
    {Msg₁ : Type v₁} {Msg₂ : Type v₂}
    [Inhabited Msg₁] [Inhabited Msg₂]
    (P₁ : CCProtocol.{u₁, v₁, w₁, s₁} n Input Msg₁ Mid)
    (P₂ : RandCCProtocol.{w₁, v₂, w₂, s₂, r₁} n Mid Msg₂ LocalOut) :
    (preSeqDet P₁ P₂).rounds = P₁.rounds + P₂.rounds := by
  rfl

theorem runPMF_preSeqDet.{u₁, v₁, v₂, w₁, w₂, s₁, s₂, r₁} {n : ℕ}
    {Input : Fin n → Type u₁} {Mid : Fin n → Type w₁} {LocalOut : Fin n → Type w₂}
    {Msg₁ : Type v₁} {Msg₂ : Type v₂}
    [Inhabited Msg₁] [Inhabited Msg₂]
    (P₁ : CCProtocol.{u₁, v₁, w₁, s₁} n Input Msg₁ Mid)
    (P₂ : RandCCProtocol.{w₁, v₂, w₂, s₂, r₁} n Mid Msg₂ LocalOut) (inp : ∀ v, Input v) :
    (preSeqDet P₁ P₂).runPMF inp = P₂.runPMF (P₁.run inp) := by
  unfold runPMF preSeqDet
  dsimp only
  congr 1
  funext t
  rw [CCProtocol.run_seq]
  let enc₁ : CCProtocol.{max u₁ r₁, max v₁ v₂, max w₁ r₁, max s₁ s₂ r₁} n
      (fun v ↦ Input v × P₂.Rand v) (Msg₁ ⊕ Msg₂) (fun v ↦ Mid v × P₂.Rand v) :=
    { rounds := P₁.rounds
      State := fun v ↦ ULift.{max s₂ r₁, s₁} (P₁.State v) × P₂.Rand v
      init := fun v x ↦ (ULift.up (P₁.init v x.1), x.2)
      send := fun k v st w ↦ Sum.inl (P₁.send k v st.1.down w)
      step := fun k v st inbox ↦
        (ULift.up (P₁.step k v st.1.down (fun u ↦ (inbox u).elim id (fun _ ↦ default))), st.2)
      out := fun v st ↦ (P₁.out v st.1.down, st.2) }
  have h1 : enc₁.run (fun v ↦ (inp v, t v)) = fun v ↦ (P₁.run inp v, t v) := by
    have hAt : ∀ (k : ℕ) (hk : k ≤ P₁.rounds) (v : Fin n),
        enc₁.runAt (fun v ↦ (inp v, t v)) k hk v = (ULift.up (P₁.runAt inp k hk v), t v) := by
      intro k hk
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        dsimp only [CCProtocol.runAt, enc₁]
        rw [ih (Nat.le_of_succ_le hk) v]
        congr 2
        refine congrArg (P₁.step ⟨k, hk⟩ v _) ?_
        funext u
        rw [ih (Nat.le_of_succ_le hk) u]
        rfl
    funext v
    change (P₁.out v (enc₁.runAt (fun v ↦ (inp v, t v)) P₁.rounds le_rfl v).1.down,
      (enc₁.runAt (fun v ↦ (inp v, t v)) P₁.rounds le_rfl v).2) = _
    rw [hAt P₁.rounds le_rfl v]
    rfl
  let enc₂ : CCProtocol.{max w₁ r₁, max v₁ v₂, w₂, max s₁ s₂ r₁} n
      (fun v ↦ Mid v × P₂.Rand v) (Msg₁ ⊕ Msg₂) LocalOut :=
    { rounds := P₂.protocol.rounds
      State := fun v ↦ ULift.{max s₁ r₁, s₂} (P₂.protocol.State v)
      init := fun v x ↦ ULift.up (P₂.protocol.init v x)
      send := fun k v st w ↦ Sum.inr (P₂.protocol.send k v st.down w)
      step := fun k v st inbox ↦
        ULift.up (P₂.protocol.step k v st.down (fun u ↦ (inbox u).elim (fun _ ↦ default) id))
      out := fun v st ↦ P₂.protocol.out v st.down }
  change enc₂.run (enc₁.run (fun v ↦ (inp v, t v))) = _
  rw [h1]
  have h2 : ∀ (k : ℕ) (hk : k ≤ P₂.protocol.rounds) (v : Fin n),
      (enc₂.runAt (fun v ↦ (P₁.run inp v, t v)) k hk v).down =
        P₂.protocol.runAt (fun v ↦ (P₁.run inp v, t v)) k hk v := by
    intro k hk
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      dsimp only [CCProtocol.runAt, enc₂]
      rw [ih (Nat.le_of_succ_le hk) v]
      refine congrArg (P₂.protocol.step ⟨k, hk⟩ v _) ?_
      funext u
      rw [ih (Nat.le_of_succ_le hk) u]
      rfl
  funext v
  change P₂.protocol.out v
      (enc₂.runAt (fun v ↦ (P₁.run inp v, t v)) P₂.protocol.rounds le_rfl v).down = _
  rw [h2 P₂.protocol.rounds le_rfl v]
  rfl

/-- Sequential composition of two randomized Congested Clique protocols with independent
fresh private randomness for phase 2 (all universe levels uniform in `Type u`). -/
noncomputable def seq {Input Mid LocalOut : Fin n → Type u} {Msg : Type v}
    (P₁ : RandCCProtocol.{u, v, u, u, u} n Input Msg Mid)
    (P₂ : RandCCProtocol.{u, v, u, u, u} n Mid Msg LocalOut) :
    RandCCProtocol.{u, v, u, u, u} n Input Msg LocalOut where
  Rand v := P₁.Rand v × P₂.Rand v
  finiteRand v :=
    let _ := P₁.finiteRand v
    let _ := P₂.finiteRand v
    inferInstanceAs (Finite (P₁.Rand v × P₂.Rand v))
  randPMF v := (P₁.randPMF v).bind fun r₁ ↦ (P₂.randPMF v).map (r₁, ·)
  protocol :=
    let phase1 : CCProtocol.{u, v, u, u} n (fun v ↦ Input v × (P₁.Rand v × P₂.Rand v)) Msg
        (fun v ↦ Mid v × P₂.Rand v) :=
      (P₁.protocol.comapInput (fun _ x ↦ (x.1, x.2.1))).withInput.mapOut
        (fun _ y ↦ (y.2, y.1.2.2))
    phase1.seq P₂.protocol

theorem rounds_seq {Input Mid LocalOut : Fin n → Type u} {Msg : Type v}
    (P₁ : RandCCProtocol.{u, v, u, u, u} n Input Msg Mid)
    (P₂ : RandCCProtocol.{u, v, u, u, u} n Mid Msg LocalOut) :
    (P₁.seq P₂).rounds = P₁.rounds + P₂.rounds := by
  rfl

theorem runPMF_seq {Input Mid LocalOut : Fin n → Type u} {Msg : Type v}
    (P₁ : RandCCProtocol.{u, v, u, u, u} n Input Msg Mid)
    (P₂ : RandCCProtocol.{u, v, u, u, u} n Mid Msg LocalOut)
    (inp : ∀ v, Input v) :
    (P₁.seq P₂).runPMF inp = (P₁.runPMF inp).bind P₂.runPMF := by
  let _ := P₁.finiteRand
  let _ := P₂.finiteRand
  unfold runPMF seq
  have hpi :
      Cslib.Probability.PMF.pi (fun v ↦ (P₁.randPMF v).bind fun r₁ ↦ (P₂.randPMF v).map (r₁, ·)) =
        (Cslib.Probability.PMF.pi P₁.randPMF).bind fun r₁ ↦
          (Cslib.Probability.PMF.pi P₂.randPMF).map fun r₂ v ↦ (r₁ v, r₂ v) := by
    rw [Cslib.Probability.PMF.pi_bind]
    congr 1
    funext r₁
    rw [Cslib.Probability.PMF.pi_map]
  rw [hpi, PMF.bind_map, PMF.map_bind]
  congr 1
  funext r₁
  rw [PMF.map_comp]
  congr 1
  funext r₂
  dsimp only [Function.comp_apply]
  rw [CCProtocol.run_seq, CCProtocol.run_mapOut, CCProtocol.run_withInput,
    CCProtocol.run_comapInput]

/-- Iterating a state-updating randomized Congested Clique protocol `t` times produces the
`t`-step Markov iterate in `t * P.rounds` rounds. -/
noncomputable def iterate {Input : Fin n → Type u} {Msg : Type v} [Inhabited Msg]
    (P : RandCCProtocol.{u, v, u, u, u} n Input Msg Input) :
    ℕ → RandCCProtocol.{u, v, u, u, u} n Input Msg Input
  | 0 =>
    { Rand := fun _ ↦ PUnit
      finiteRand := fun _ ↦ inferInstanceAs (Finite PUnit)
      randPMF := fun _ ↦ PMF.pure PUnit.unit
      protocol :=
        { rounds := 0
          State := fun v ↦ Input v
          init := fun _ x ↦ x.1
          send := fun k ↦ Fin.elim0 k
          step := fun k ↦ Fin.elim0 k
          out := fun _ st ↦ st } }
  | t + 1 => (P.iterate t).seq P

theorem rounds_iterate {Input : Fin n → Type u} {Msg : Type v} [Inhabited Msg]
    (P : RandCCProtocol.{u, v, u, u, u} n Input Msg Input) (t : ℕ) :
    (P.iterate t).rounds = t * P.rounds := by
  induction t with
  | zero => simp [iterate, rounds]
  | succ t ih =>
    rw [iterate, rounds_seq, ih, Nat.succ_mul]

theorem runPMF_iterate_succ {Input : Fin n → Type u} {Msg : Type v} [Inhabited Msg]
    (P : RandCCProtocol.{u, v, u, u, u} n Input Msg Input)
    (t : ℕ) (inp : ∀ v, Input v) :
    (P.iterate (t + 1)).runPMF inp = ((P.iterate t).runPMF inp).bind P.runPMF :=
  runPMF_seq (P.iterate t) P inp

theorem runPMF_iterate_zero {Input : Fin n → Type u} {Msg : Type v} [Inhabited Msg]
    (P : RandCCProtocol.{u, v, u, u, u} n Input Msg Input) (inp : ∀ v, Input v) :
    (P.iterate 0).runPMF inp = PMF.pure inp := by
  have hpi : Cslib.Probability.PMF.pi (fun _ : Fin n ↦ PMF.pure (PUnit.unit : PUnit.{u + 1})) =
      PMF.pure (fun _ : Fin n ↦ (PUnit.unit : PUnit.{u + 1})) := by
    ext t
    rw [Cslib.Probability.PMF.pi_apply]
    have ht : t = fun _ ↦ (PUnit.unit : PUnit.{u + 1}) := by funext v; cases t v; rfl
    subst ht
    simp
  change (Cslib.Probability.PMF.pi
    (fun _ : Fin n ↦ PMF.pure (PUnit.unit : PUnit.{u + 1}))).map (fun _ ↦ inp) = PMF.pure inp
  rw [hpi, PMF.pure_map]

end RandCCProtocol

/-! ### Basic Gather Primitives -/

/-- 1-round Congested Clique protocol gathering one message `inp v : α` from every machine `v`
at machine `0` (all other machines output `none`). -/
def gatherAtZero {n : ℕ} {α : Type u} :
    CCProtocol.{u, u, u, u} n (fun _ ↦ α) α (fun _ ↦ Option (Fin n → α)) where
  rounds := 1
  State _ := α × Option (Fin n → α)
  init _ x := (x, none)
  send _ _ st _ := st.1
  step _ v st inbox := (st.1, if v.1 = 0 then some inbox else none)
  out _ st := st.2

theorem run_gatherAtZero {n : ℕ} {α : Type u} (hn : 0 < n) (inp : Fin n → α) :
    (gatherAtZero (n := n)).run inp ⟨0, hn⟩ = some inp := by
  rfl

theorem gatherAtZero_rounds {n : ℕ} {α : Type u} :
    (gatherAtZero (n := n) (α := α)).rounds = 1 := by
  rfl

/-- `n`-round Congested Clique protocol gathering an entire `n × n` matrix `inp : Fin n → Fin n → α`
(held row-by-row across the `n` machines) at machine `0`. In round `w : Fin n`, machine `v` sends
entry `inp v w` to machine `0`. -/
def gatherMatrixAtZero {n : ℕ} {α : Type u} [Inhabited α] :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → α) α (fun _ ↦ Fin n → Fin n → α) where
  rounds := n
  State _ := (Fin n → α) × (Fin n → Fin n → α)
  init _ row := (row, fun _ _ ↦ default)
  send k _ st _ := st.1 k
  step k v st inbox :=
    (st.1, if v.1 = 0 then fun u w ↦ if w = k then inbox u else st.2 u w else st.2)
  out _ st := st.2

theorem gatherMatrixAtZero_rounds {n : ℕ} {α : Type u} [Inhabited α] :
    (gatherMatrixAtZero (n := n) (α := α)).rounds = n := by
  rfl

theorem run_gatherMatrixAtZero {n : ℕ} {α : Type u} [Inhabited α] (hn : 0 < n)
    (inp : Fin n → Fin n → α) :
    (gatherMatrixAtZero (n := n)).run inp ⟨0, hn⟩ = inp := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ n),
      (∀ u, (gatherMatrixAtZero.runAt inp k hk u).1 = inp u) ∧
      ∀ u (w : Fin n), w.1 < k → (gatherMatrixAtZero.runAt inp k hk ⟨0, hn⟩).2 u w = inp u w := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ rfl, fun _ w hw ↦ absurd hw (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hrow, hmat⟩
      refine ⟨fun u ↦ ?_, fun u w hw ↦ ?_⟩
      · dsimp only [CCProtocol.runAt]
        exact hrow u
      · dsimp only [CCProtocol.runAt]
        change (if (⟨0, hn⟩ : Fin n).1 = 0 then
          if w = ⟨k, hk⟩ then (gatherMatrixAtZero.runAt inp k (Nat.le_of_succ_le hk) u).1 ⟨k, hk⟩
          else (gatherMatrixAtZero.runAt inp k (Nat.le_of_succ_le hk) ⟨0, hn⟩).2 u w
          else (gatherMatrixAtZero.runAt inp k (Nat.le_of_succ_le hk) ⟨0, hn⟩).2 u w) = inp u w
        rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
        by_cases hwk : w = ⟨k, hk⟩
        · rw [ite_eq_left hwk, hrow u, hwk]
        · rw [ite_eq_right hwk]
          have hlt : w.1 < k := by
            have hne : w.1 ≠ k := fun h ↦ hwk (Fin.ext h)
            omega
          exact hmat u w hlt
  funext u w
  exact (hAt n le_rfl).2 u w w.2

/-! ### Cube-Root Block Partition and `O(n^{1/3})`-Round Two-Hop Subcube Primitives -/

section Subcube

private theorem exists_lt_succ_cube (n : ℕ) : ∃ m : ℕ, n < (m + 1) ^ 3 :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) (n + 1))⟩

/-- Integer floor cube root `⌊n^{1/3}⌋`: the largest natural number `m` with `m ^ 3 ≤ n`. -/
def cubeRoot (n : ℕ) : ℕ :=
  Nat.find (exists_lt_succ_cube n)

theorem lt_succ_cubeRoot_cube (n : ℕ) : n < (cubeRoot n + 1) ^ 3 :=
  Nat.find_spec (exists_lt_succ_cube n)

theorem cubeRoot_cube_le (n : ℕ) : (cubeRoot n) ^ 3 ≤ n := by
  cases hm : cubeRoot n with
  | zero => simp
  | succ k =>
    have hlt : k < cubeRoot n := by omega
    have hmin := Nat.find_min (exists_lt_succ_cube n) hlt
    omega

theorem one_le_cubeRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cubeRoot n := by
  by_contra h
  have h0 : cubeRoot n = 0 := by omega
  have hlt := lt_succ_cubeRoot_cube n
  rw [h0] at hlt
  omega

theorem cubeRoot_le_rpow (n : ℕ) : (cubeRoot n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hcube : ((cubeRoot n : ℝ) ^ (3 : ℝ)) ≤ (n : ℝ) := by
    norm_cast
    exact cubeRoot_cube_le n
  have hnonneg : (0 : ℝ) ≤ (cubeRoot n : ℝ) := Nat.cast_nonneg _
  calc
    (cubeRoot n : ℝ) = ((cubeRoot n : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_mul hnonneg]
      norm_num
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hcube (by positivity)

/-- Block size `⌈n / m⌉` where `m = cubeRoot n`. -/
noncomputable def blockSize (n : ℕ) : ℕ :=
  (n + cubeRoot n - 1) / cubeRoot n

theorem blockSize_le_eight_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    blockSize n ≤ 8 * (cubeRoot n) ^ 2 := by
  have hm : 1 ≤ cubeRoot n := one_le_cubeRoot hn
  have hlt : n < (cubeRoot n + 1) ^ 3 := lt_succ_cubeRoot_cube n
  have h8 : (cubeRoot n + 1) ^ 3 ≤ 8 * (cubeRoot n) ^ 3 := by
    have : cubeRoot n + 1 ≤ 2 * cubeRoot n := by omega
    calc
      (cubeRoot n + 1) ^ 3 ≤ (2 * cubeRoot n) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * (cubeRoot n) ^ 3 := by ring
  have hnum : n + cubeRoot n - 1 < (8 * (cubeRoot n) ^ 2 + 1) * cubeRoot n := by
    have : n ≤ 8 * (cubeRoot n) ^ 3 - 1 := by omega
    have hmul : (8 * (cubeRoot n) ^ 2 + 1) * cubeRoot n = 8 * (cubeRoot n) ^ 3 + cubeRoot n := by
      ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hnum)

theorem le_cubeRoot_mul_blockSize {n : ℕ} (hn : 1 ≤ n) :
    n ≤ cubeRoot n * blockSize n := by
  have hm : 0 < cubeRoot n := one_le_cubeRoot hn
  unfold blockSize
  have hmod := Nat.div_add_mod (n + cubeRoot n - 1) (cubeRoot n)
  have hrem : (n + cubeRoot n - 1) % cubeRoot n < cubeRoot n := Nat.mod_lt _ hm
  omega

/-- Block index `x ∈ Fin m` of vertex/chain `u : Fin n`. -/
noncomputable def blockOf {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin (cubeRoot n) :=
  ⟨u.1 / blockSize n, by
    have hb : 0 < blockSize n := by
      have h1 := le_cubeRoot_mul_blockSize hn
      by_contra h0
      have : blockSize n = 0 := by omega
      rw [this, mul_zero] at h1
      omega
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by
      calc u.1 < n := u.2
        _ ≤ cubeRoot n * blockSize n := le_cubeRoot_mul_blockSize hn)⟩

/-- Within-block offset `o < 8 * m^2` of vertex/chain `u : Fin n`. -/
noncomputable def offsetOf {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin (8 * (cubeRoot n) ^ 2) :=
  ⟨u.1 % blockSize n, by
    have hb : 0 < blockSize n := by
      have h1 := le_cubeRoot_mul_blockSize hn
      by_contra h0
      have : blockSize n = 0 := by omega
      rw [this, mul_zero] at h1
      omega
    exact lt_of_lt_of_le (Nat.mod_lt u.1 hb) (blockSize_le_eight_mul_sq hn)⟩

/-- First fine coordinate `a ∈ Fin m` of `u`'s within-block offset. -/
noncomputable def offA {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin (cubeRoot n) :=
  ⟨(offsetOf hn u).1 % cubeRoot n, Nat.mod_lt _ (one_le_cubeRoot hn)⟩

/-- Second fine coordinate `c ∈ Fin m` of `u`'s within-block offset. -/
noncomputable def offC {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin (cubeRoot n) :=
  ⟨((offsetOf hn u).1 / cubeRoot n) % cubeRoot n, Nat.mod_lt _ (one_le_cubeRoot hn)⟩

/-- Third fine coordinate `t ∈ Fin 8` of `u`'s within-block offset. -/
noncomputable def offT {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin 8 :=
  ⟨(offsetOf hn u).1 / (cubeRoot n) ^ 2, by
    have hlt : (offsetOf hn u).1 < 8 * (cubeRoot n) ^ 2 := (offsetOf hn u).2
    have hm : 0 < (cubeRoot n) ^ 2 := pow_pos (one_le_cubeRoot hn) 2
    exact (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩

/-- Reconstruct `u : Fin n` from its block index `b` and fine offset `(a, c, t)`. -/
noncomputable def decodeVertex {n : ℕ} (_hn : 1 ≤ n)
    (b a c : Fin (cubeRoot n)) (t : Fin 8) : Option (Fin n) :=
  let m := cubeRoot n
  let off := (t.1 * m + c.1) * m + a.1
  if off < blockSize n then
    let idx := b.1 * blockSize n + off
    if hi : idx < n then some ⟨idx, hi⟩ else none
  else
    none

theorem decodeVertex_eq_some {n : ℕ} (hn : 1 ≤ n) (u : Fin n) :
    decodeVertex hn (blockOf hn u) (offA hn u) (offC hn u) (offT hn u) = some u := by
  have hb : 0 < blockSize n := by
    have h1 := le_cubeRoot_mul_blockSize hn
    by_contra h0
    have : blockSize n = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  set m := cubeRoot n
  set o := u.1 % blockSize n
  have hoff : ((o / m ^ 2) * m + (o / m) % m) * m + o % m = o := by
    have h1 : o / m ^ 2 = (o / m) / m := by rw [sq, Nat.div_div_eq_div_mul]
    rw [h1, Nat.div_add_mod' (o / m) m, Nat.div_add_mod' o m]
  have ho : o < blockSize n := Nat.mod_lt u.1 hb
  have hidx : (u.1 / blockSize n) * blockSize n + o = u.1 := Nat.div_add_mod' u.1 (blockSize n)
  unfold decodeVertex blockOf offA offC offT offsetOf
  dsimp only
  rw [hoff, ite_eq_left ho, hidx, dite_eq_left u.2]

/-- Injectively map a subcube triple `(x, y, z) ∈ (Fin m)^3` to a machine in `Fin n`. -/
noncomputable def subcubeMachine {n : ℕ} (x y z : Fin (cubeRoot n)) : Fin n :=
  let m := cubeRoot n
  ⟨(x.1 * m + y.1) * m + z.1, by
    have h1 : (x.1 * m + y.1) * m + z.1 < m ^ 3 := by
      have hx : x.1 + 1 ≤ m := x.2
      have hy : y.1 + 1 ≤ m := y.2
      have hz : z.1 < m := z.2
      have hxy : x.1 * m + y.1 + 1 ≤ m * m := by nlinarith
      nlinarith
    exact lt_of_lt_of_le h1 (cubeRoot_cube_le n)⟩

/-- Left inverse of `subcubeMachine`, returning `some (x, y, z)` on machines `< m^3`. -/
noncomputable def machineTriple {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    Option (Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n)) :=
  let m := cubeRoot n
  if hv : v.1 < m ^ 3 then
    have hm : 0 < m := one_le_cubeRoot hn
    have hx : v.1 / m ^ 2 < m :=
      (Nat.div_lt_iff_lt_mul (pow_pos hm 2)).mpr (by simpa [pow_succ, mul_comm] using hv)
    some (⟨v.1 / m ^ 2, hx⟩, ⟨(v.1 / m) % m, Nat.mod_lt _ hm⟩, ⟨v.1 % m, Nat.mod_lt _ hm⟩)
  else
    none

theorem machineTriple_subcubeMachine {n : ℕ} (hn : 1 ≤ n) (x y z : Fin (cubeRoot n)) :
    machineTriple hn (subcubeMachine x y z) = some (x, y, z) := by
  have hm : 0 < cubeRoot n := one_le_cubeRoot hn
  have hlt : (x.1 * cubeRoot n + y.1) * cubeRoot n + z.1 < (cubeRoot n) ^ 3 := by
    have hx : x.1 + 1 ≤ cubeRoot n := x.2
    have hy : y.1 + 1 ≤ cubeRoot n := y.2
    have hz : z.1 < cubeRoot n := z.2
    have hxy : x.1 * cubeRoot n + y.1 + 1 ≤ cubeRoot n * cubeRoot n := by nlinarith
    nlinarith
  unfold machineTriple subcubeMachine
  dsimp only
  rw [dite_eq_left hlt]
  congr 1
  have hz_mod : ((x.1 * cubeRoot n + y.1) * cubeRoot n + z.1) % cubeRoot n = z.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.2]
  have hdiv1 : ((x.1 * cubeRoot n + y.1) * cubeRoot n + z.1) / cubeRoot n =
      x.1 * cubeRoot n + y.1 := by
    rw [mul_comm _ (cubeRoot n), Nat.mul_add_div hm, Nat.div_eq_of_lt z.2, add_zero]
  have hy_mod : (x.1 * cubeRoot n + y.1) % cubeRoot n = y.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.2]
  have hx_div : ((x.1 * cubeRoot n + y.1) * cubeRoot n + z.1) / (cubeRoot n) ^ 2 = x.1 := by
    rw [sq, ← Nat.div_div_eq_div_mul, hdiv1, mul_comm _ (cubeRoot n), Nat.mul_add_div hm,
      Nat.div_eq_of_lt y.2, add_zero]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact hx_div
  · change ((x.1 * cubeRoot n + y.1) * cubeRoot n + z.1) / cubeRoot n % cubeRoot n = y.1
    rw [hdiv1, hy_mod]
  · exact hz_mod

theorem subcubeMachine_of_machineTriple {n : ℕ} (hn : 1 ≤ n) {M : Fin n}
    {x y z : Fin (cubeRoot n)} (hM : machineTriple hn M = some (x, y, z)) :
    subcubeMachine x y z = M := by
  unfold machineTriple at hM
  dsimp only at hM
  split_ifs at hM with hv
  have hxyz := Option.some.inj hM
  have hx : x.1 = M.1 / (cubeRoot n) ^ 2 := (congrArg (fun t ↦ t.1.1) hxyz).symm
  have hy : y.1 = (M.1 / cubeRoot n) % cubeRoot n := (congrArg (fun t ↦ t.2.1.1) hxyz).symm
  have hz : z.1 = M.1 % cubeRoot n := (congrArg (fun t ↦ t.2.2.1) hxyz).symm
  apply Fin.ext
  change (x.1 * cubeRoot n + y.1) * cubeRoot n + z.1 = M.1
  rw [hx, hy, hz, sq, ← Nat.div_div_eq_div_mul, mul_comm (M.1 / cubeRoot n / cubeRoot n),
    Nat.div_add_mod, mul_comm (M.1 / cubeRoot n), Nat.div_add_mod]

/-- Modular addition on `Fin m` (with `m ≥ 1`). -/
def finAdd {m : ℕ} (a b : Fin m) : Fin m :=
  ⟨(a.1 + b.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos a).ne')⟩

/-- Modular subtraction on `Fin m` (with `m ≥ 1`). -/
def finSub {m : ℕ} (a b : Fin m) : Fin m :=
  ⟨(a.1 + m - b.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos a).ne')⟩

theorem finSub_finAdd_left {m : ℕ} (a b : Fin m) : finSub (finAdd a b) a = b := by
  apply Fin.ext
  change ((a.1 + b.1) % m + m - a.1) % m = b.1
  have ha : a.1 < m := a.2
  have hb : b.1 < m := b.2
  by_cases h : a.1 + b.1 < m
  · rw [Nat.mod_eq_of_lt h]
    have heq : a.1 + b.1 + m - a.1 = m + b.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  · have hge : m ≤ a.1 + b.1 := by omega
    have hlt2 : a.1 + b.1 - m < m := by omega
    have hmod : (a.1 + b.1) % m = a.1 + b.1 - m := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have heq : a.1 + b.1 - m + m - a.1 = b.1 := by omega
    rw [heq, Nat.mod_eq_of_lt hb]

theorem finSub_finAdd_right {m : ℕ} (a b : Fin m) : finSub (finAdd a b) b = a := by
  have hcomm : finAdd a b = finAdd b a := by
    apply Fin.ext; simp [finAdd, add_comm]
  rw [hcomm]
  exact finSub_finAdd_left b a

/-- Hop-1 protocol (`8` rounds): each vertex `u = (b₁, a, c, t)` sends `f u w` for
`w = (r₃ - a, i, j, s)` to relay `subcubeMachine i j r₃` in round `s : Fin 8`. -/
noncomputable def twoHopDistributeHop1 {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α] :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → α) α (fun _ ↦ Fin 8 → Fin n → α) where
  rounds := 8
  State _ := (Fin n → α) × (Fin 8 → Fin n → α)
  init _ row := (row, fun _ _ ↦ default)
  send s u st relay :=
    match machineTriple hn relay with
    | none => default
    | some (i, j, r₃) =>
      let b₂ := finSub r₃ (offA hn u)
      match decodeVertex hn b₂ i j s with
      | none => default
      | some w => st.1 w
  step s _ st inbox :=
    (st.1, fun s' u ↦ if s' = s then inbox u else st.2 s' u)
  out _ st := st.2

theorem run_twoHopDistributeHop1 {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (f : Fin n → Fin n → α) (u : Fin n) (i j r₃ : Fin (cubeRoot n)) (s : Fin 8)
    (w : Fin n) (hw : decodeVertex hn (finSub r₃ (offA hn u)) i j s = some w) :
    (twoHopDistributeHop1 hn).run f (subcubeMachine i j r₃) s u = f u w := by
  have hAt : ∀ (k : ℕ) (hk : k ≤ 8),
      (∀ v, ((twoHopDistributeHop1 hn).runAt f k hk v).1 = f v) ∧
      ∀ (s' : Fin 8), s'.1 < k →
        ((twoHopDistributeHop1 hn).runAt f k hk (subcubeMachine i j r₃)).2 s' u =
          match decodeVertex hn (finSub r₃ (offA hn u)) i j s' with
          | none => default
          | some w' => f u w' := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ rfl, fun s' hs' ↦ absurd hs' (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hrow, hrec⟩
      refine ⟨fun v ↦ ?_, fun s' hs' ↦ ?_⟩
      · dsimp only [CCProtocol.runAt]
        exact hrow v
      · dsimp only [CCProtocol.runAt]
        change (if s' = ⟨k, hk⟩ then
          (twoHopDistributeHop1 hn).send ⟨k, hk⟩ u
            ((twoHopDistributeHop1 hn).runAt f k (Nat.le_of_succ_le hk) u)
            (subcubeMachine i j r₃)
          else ((twoHopDistributeHop1 hn).runAt f k (Nat.le_of_succ_le hk)
            (subcubeMachine i j r₃)).2 s' u) = _
        by_cases hsk : s' = ⟨k, hk⟩
        · rw [ite_eq_left hsk]
          set st := (twoHopDistributeHop1 hn).runAt f k (Nat.le_of_succ_le hk) u
          dsimp only [twoHopDistributeHop1]
          rw [machineTriple_subcubeMachine hn i j r₃, hrow u, hsk]
        · rw [ite_eq_right hsk]
          have hlt : s'.1 < k := by
            have hne : s'.1 ≠ k := fun h ↦ hsk (Fin.ext h)
            omega
          exact hrec s' hlt
  have hres := (hAt 8 le_rfl).2 s s.2
  rw [hw] at hres
  exact hres

/-- Index round `(c, t, s) ∈ Fin m × Fin 8 × Fin 8` inside `Fin (64 * m)`. -/
def hop2Index {m : ℕ} (c : Fin m) (t s : Fin 8) : Fin (64 * m) :=
  ⟨(c.1 * 8 + t.1) * 8 + s.1, by omega⟩

/-- Decode a Hop-2 round index `k : Fin (64 * m)` into `(c, t, s)`. -/
def hop2Decode {m : ℕ} (_hm : 0 < m) (k : Fin (64 * m)) : Fin m × Fin 8 × Fin 8 :=
  (⟨k.1 / 64, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by have hk := k.2; omega)⟩,
   ⟨(k.1 / 8) % 8, Nat.mod_lt _ (by norm_num)⟩,
   ⟨k.1 % 8, Nat.mod_lt _ (by norm_num)⟩)

theorem hop2Decode_hop2Index {m : ℕ} (hm : 0 < m) (c : Fin m) (t s : Fin 8) :
    hop2Decode hm (hop2Index c t s) = (c, t, s) := by
  unfold hop2Decode hop2Index
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega

/-- Hop-2 protocol (`64 * m` rounds): relay `(i, j, r₃)` forwards its Hop-1 table to target
machine `M = (x, y, z)` for block pair `(slot₁ (x,y,z), slot₂ (x,y,z))`. -/
noncomputable def twoHopDistributeHop2 {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (slot₁ slot₂ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n)) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin 8 → Fin n → α) α (fun _ ↦ Fin n → Fin n → α) where
  rounds := 64 * cubeRoot n
  State _ := (Fin 8 → Fin n → α) × (Fin n → Fin n → α)
  init _ tbl := (tbl, fun _ _ ↦ default)
  send k relay st target :=
    let (c, t, s) := hop2Decode (one_le_cubeRoot hn) k
    match machineTriple hn relay, machineTriple hn target with
    | some (_, _, r₃), some xyz =>
      let b₁ := slot₁ xyz
      let b₂ := slot₂ xyz
      let a := finSub r₃ b₂
      match decodeVertex hn b₁ a c t with
      | none => default
      | some u => st.1 s u
    | _, _ => default
  step k target st inbox :=
    let (c, t, s) := hop2Decode (one_le_cubeRoot hn) k
    match machineTriple hn target with
    | none => st
    | some xyz =>
      let b₁ := slot₁ xyz
      let b₂ := slot₂ xyz
      (st.1, fun u w ↦
        if blockOf hn u = b₁ ∧ blockOf hn w = b₂ ∧
           offC hn u = c ∧ offT hn u = t ∧ offT hn w = s then
          inbox (subcubeMachine (offA hn w) (offC hn w) (finAdd (offA hn u) b₂))
        else
          st.2 u w)
  out _ st := st.2

/-- Complete two-hop subcube distribution protocol (`8 + 64 * m` rounds):
every machine `M = subcubeMachine x y z` learns `f u w` for all `u` in block `slot₁ (x, y, z)`
and all `w` in block `slot₂ (x, y, z)`. -/
noncomputable def twoHopDistribute {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (slot₁ slot₂ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n)) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → α) α (fun _ ↦ Fin n → Fin n → α) :=
  (twoHopDistributeHop1 hn).seq (twoHopDistributeHop2 hn slot₁ slot₂)

theorem twoHopDistribute_rounds {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (slot₁ slot₂ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n)) :
    (twoHopDistribute hn (α := α) slot₁ slot₂).rounds = 8 + 64 * cubeRoot n := by
  rfl

theorem twoHopDistribute_rounds_le {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (slot₁ slot₂ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n)) :
    ((twoHopDistribute hn (α := α) slot₁ slot₂).rounds : ℝ) ≤
      8 + 64 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [twoHopDistribute_rounds]
  push_cast
  linarith [cubeRoot_le_rpow n]

theorem twoHopDistribute_correct {n : ℕ} (hn : 1 ≤ n) {α : Type u} [Inhabited α]
    (slot₁ slot₂ : Fin (cubeRoot n) × Fin (cubeRoot n) × Fin (cubeRoot n) → Fin (cubeRoot n))
    (f : Fin n → Fin n → α) (x y z : Fin (cubeRoot n)) (u w : Fin n)
    (hu : blockOf hn u = slot₁ (x, y, z)) (hw : blockOf hn w = slot₂ (x, y, z)) :
    (twoHopDistribute hn slot₁ slot₂).run f (subcubeMachine x y z) u w = f u w := by
  rw [twoHopDistribute, CCProtocol.run_seq]
  set tbl := (twoHopDistributeHop1 hn).run f
  set target := subcubeMachine x y z
  set rStar := hop2Index (offC hn u) (offT hn u) (offT hn w)
  have hm : 0 < cubeRoot n := one_le_cubeRoot hn
  have hAt : ∀ (k : ℕ) (hk : k ≤ 64 * cubeRoot n),
      (∀ v, ((twoHopDistributeHop2 hn slot₁ slot₂).runAt tbl k hk v).1 = tbl v) ∧
      (rStar.1 < k →
        ((twoHopDistributeHop2 hn slot₁ slot₂).runAt tbl k hk target).2 u w = f u w) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ rfl, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨htbl, hval⟩
      refine ⟨fun v ↦ ?_, fun hlt ↦ ?_⟩
      · dsimp only [CCProtocol.runAt]
        change ((match machineTriple hn v with
          | none => (twoHopDistributeHop2 hn slot₁ slot₂).runAt tbl k (Nat.le_of_succ_le hk) v
          | some _ => (((twoHopDistributeHop2 hn slot₁ slot₂).runAt tbl k
              (Nat.le_of_succ_le hk) v).1, _)).1) = tbl v
        cases machineTriple hn v <;> exact htbl v
      · dsimp only [CCProtocol.runAt]
        set dec := hop2Decode hm ⟨k, hk⟩
        set prev := (twoHopDistributeHop2 hn slot₁ slot₂).runAt tbl k (Nat.le_of_succ_le hk)
        change ((match machineTriple hn target with
          | none => prev target
          | some xyz =>
            (prev target |>.1, fun u' w' ↦
              if blockOf hn u' = slot₁ xyz ∧ blockOf hn w' = slot₂ xyz ∧
                 offC hn u' = dec.1 ∧ offT hn u' = dec.2.1 ∧ offT hn w' = dec.2.2 then
                (twoHopDistributeHop2 hn slot₁ slot₂).send ⟨k, hk⟩
                  (subcubeMachine (offA hn w') (offC hn w') (finAdd (offA hn u') (slot₂ xyz)))
                  (prev (subcubeMachine (offA hn w') (offC hn w')
                    (finAdd (offA hn u') (slot₂ xyz))))
                  target
              else (prev target).2 u' w')).2 u w) = f u w
        rw [machineTriple_subcubeMachine hn x y z]
        dsimp only
        by_cases heq : k = rStar.1
        · have hfin : (⟨k, hk⟩ : Fin (64 * cubeRoot n)) = rStar := Fin.ext heq
          have hdec : dec = (offC hn u, offT hn u, offT hn w) := by
            simp only [dec, hfin, rStar, hop2Decode_hop2Index]
          have hcond : blockOf hn u = slot₁ (x, y, z) ∧ blockOf hn w = slot₂ (x, y, z) ∧
              offC hn u = dec.1 ∧ offT hn u = dec.2.1 ∧ offT hn w = dec.2.2 := by
            simp [hdec, hu, hw]
          rw [ite_eq_left hcond]
          set relay :=
            subcubeMachine (offA hn w) (offC hn w) (finAdd (offA hn u) (slot₂ (x, y, z)))
          dsimp only [twoHopDistributeHop2]
          change (match machineTriple hn relay, machineTriple hn target with
            | some (_, _, r₃), some xyz =>
              match decodeVertex hn (slot₁ xyz) (finSub r₃ (slot₂ xyz)) dec.1 dec.2.1 with
              | none => default
              | some u' => (prev relay).1 dec.2.2 u'
            | _, _ => default) = f u w
          rw [machineTriple_subcubeMachine hn, machineTriple_subcubeMachine hn]
          simp only [hdec, finSub_finAdd_right, ← hu, decodeVertex_eq_some hn u, htbl relay]
          refine run_twoHopDistributeHop1 hn f u (offA hn w) (offC hn w)
            (finAdd (offA hn u) (slot₂ (x, y, z))) (offT hn w) w ?_
          rw [finSub_finAdd_left, ← hw]
          exact decodeVertex_eq_some hn w
        · have hnot : ¬(blockOf hn u = slot₁ (x, y, z) ∧ blockOf hn w = slot₂ (x, y, z) ∧
              offC hn u = dec.1 ∧ offT hn u = dec.2.1 ∧ offT hn w = dec.2.2) := by
            rintro ⟨_, _, hc, ht, hs⟩
            apply heq
            have hidx : hop2Index dec.1 dec.2.1 dec.2.2 = ⟨k, hk⟩ := by
              unfold dec hop2Decode hop2Index
              apply Fin.ext
              dsimp only
              omega
            have hstar : hop2Index dec.1 dec.2.1 dec.2.2 = rStar := by
              simp [rStar, hc, ht, hs]
            exact congrArg Fin.val (hidx.symm.trans hstar)
          rw [ite_eq_right hnot]
          exact hval (by omega)
  exact (hAt (64 * cubeRoot n) le_rfl).2 rStar.2

/-- Reverse Hop-1 protocol (`64 * m` rounds): each subcube machine `M = (x, y, z)` sends its
compressed table `g M u k` (with `u` in block `x`, `k` in block `z`) to relay `(i, j, r₃)`,
which aggregates over all `y : Fin m` using a commutative associative operation `op` with `e`. -/
noncomputable def twoHopAggregateHop1 {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → Fin n → β) β (fun _ ↦ Fin 8 → Fin n → β) where
  rounds := 64 * cubeRoot n
  State _ := (Fin n → Fin n → β) × (Fin 8 → Fin n → β)
  init _ g := (g, fun _ _ ↦ e)
  send k mach st relay :=
    let (c, t, s) := hop2Decode (one_le_cubeRoot hn) k
    match machineTriple hn mach, machineTriple hn relay with
    | some (x, _, z), some (i, j, r₃) =>
      let a := finSub r₃ z
      match decodeVertex hn x a c t, decodeVertex hn z i j s with
      | some u, some ch => st.1 u ch
      | _, _ => e
    | _, _ => e
  step k relay st inbox :=
    let (c, t, s) := hop2Decode (one_le_cubeRoot hn) k
    match machineTriple hn relay with
    | none => st
    | some (_, _, r₃) =>
      (st.1, fun s' u ↦
        if s' = s ∧ offC hn u = c ∧ offT hn u = t then
          let x := blockOf hn u
          let z := finSub r₃ (offA hn u)
          Finset.univ.fold op e (fun y : Fin (cubeRoot n) ↦ inbox (subcubeMachine x y z))
        else
          st.2 s' u)
  out _ st := st.2

/-- Reverse Hop-2 protocol (`8` rounds): relay `(i, j, r₃)` sends the aggregated value for
`(u, k)` (where `k = (r₃ - offA u, i, j, s)`) directly to vertex `u` in round `s : Fin 8`. -/
noncomputable def twoHopAggregateHop2 {n : ℕ} (hn : 1 ≤ n) {β : Type u} (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin 8 → Fin n → β) β (fun _ ↦ Fin n → β) where
  rounds := 8
  State _ := (Fin 8 → Fin n → β) × (Fin n → β)
  init _ agg := (agg, fun _ ↦ e)
  send s _ st u := st.1 s u
  step s u st inbox :=
    (st.1, fun ch ↦
      if offT hn ch = s then
        inbox (subcubeMachine (offA hn ch) (offC hn ch) (finAdd (offA hn u) (blockOf hn ch)))
      else
        st.2 ch)
  out _ st := st.2

/-- Complete reverse two-hop subcube aggregation protocol (`64 * m + 8` rounds):
each vertex `u` receives `Finset.univ.fold op e (fun y ↦ g (subcubeMachine (blockOf u) y
(blockOf k)) u k)` for every chain `k : Fin n`. -/
noncomputable def twoHopAggregate {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    CCProtocol.{u, u, u, u} n (fun _ ↦ Fin n → Fin n → β) β (fun _ ↦ Fin n → β) :=
  (twoHopAggregateHop1 hn op e).seq (twoHopAggregateHop2 hn e)

theorem twoHopAggregate_rounds {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    (twoHopAggregate hn op e).rounds = 64 * cubeRoot n + 8 := by
  rfl

theorem twoHopAggregate_rounds_le {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β) :
    ((twoHopAggregate hn op e).rounds : ℝ) ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 3) + 8 := by
  rw [twoHopAggregate_rounds]
  push_cast
  linarith [cubeRoot_le_rpow n]

theorem twoHopAggregate_correct {n : ℕ} (hn : 1 ≤ n) {β : Type u}
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (e : β)
    (g : Fin n → Fin n → Fin n → β) (u ch : Fin n) :
    (twoHopAggregate hn op e).run g u ch =
      Finset.univ.fold op e
        (fun y : Fin (cubeRoot n) ↦ g (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u ch) := by
  rw [twoHopAggregate, CCProtocol.run_seq]
  set agg := (twoHopAggregateHop1 hn op e).run g
  set relay := subcubeMachine (offA hn ch) (offC hn ch) (finAdd (offA hn u) (blockOf hn ch))
  have hm : 0 < cubeRoot n := one_le_cubeRoot hn
  have hHop1 : agg relay (offT hn ch) u =
      Finset.univ.fold op e
        (fun y : Fin (cubeRoot n) ↦
          g (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u ch) := by
    set rStar := hop2Index (offC hn u) (offT hn u) (offT hn ch)
    have hAt : ∀ (k : ℕ) (hk : k ≤ 64 * cubeRoot n),
        (∀ v, ((twoHopAggregateHop1 hn op e).runAt g k hk v).1 = g v) ∧
        (rStar.1 < k →
          ((twoHopAggregateHop1 hn op e).runAt g k hk relay).2 (offT hn ch) u =
            Finset.univ.fold op e (fun y : Fin (cubeRoot n) ↦
              g (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u ch)) := by
      intro k hk
      induction k with
      | zero => exact ⟨fun _ ↦ rfl, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with ⟨hg, hval⟩
        refine ⟨fun v ↦ ?_, fun hlt ↦ ?_⟩
        · dsimp only [CCProtocol.runAt]
          set st := (twoHopAggregateHop1 hn op e).runAt g k (Nat.le_of_succ_le hk) v
          dsimp only [twoHopAggregateHop1]
          cases machineTriple hn v <;> exact hg v
        · dsimp only [CCProtocol.runAt]
          set dec := hop2Decode hm ⟨k, hk⟩
          set prev := (twoHopAggregateHop1 hn op e).runAt g k (Nat.le_of_succ_le hk)
          change ((match machineTriple hn relay with
            | none => prev relay
            | some (_, _, r₃) =>
              ((prev relay).1, fun s' u' ↦
                if s' = dec.2.2 ∧ offC hn u' = dec.1 ∧ offT hn u' = dec.2.1 then
                  Finset.univ.fold op e (fun y : Fin (cubeRoot n) ↦
                    (twoHopAggregateHop1 hn op e).send ⟨k, hk⟩
                      (subcubeMachine (blockOf hn u') y (finSub r₃ (offA hn u')))
                      (prev (subcubeMachine (blockOf hn u') y (finSub r₃ (offA hn u'))))
                      relay)
                else (prev relay).2 s' u')).2 (offT hn ch) u) = _
          rw [machineTriple_subcubeMachine hn]
          dsimp only
          by_cases heq : k = rStar.1
          · have hfin : (⟨k, hk⟩ : Fin (64 * cubeRoot n)) = rStar := Fin.ext heq
            have hdec : dec = (offC hn u, offT hn u, offT hn ch) := by
              simp only [dec, hfin, rStar, hop2Decode_hop2Index]
            have hcond : offT hn ch = dec.2.2 ∧ offC hn u = dec.1 ∧ offT hn u = dec.2.1 := by
              simp [hdec]
            rw [ite_eq_left hcond]
            congr 1
            funext y
            dsimp only [twoHopAggregateHop1]
            change (match machineTriple hn
                (subcubeMachine (blockOf hn u) y
                  (finSub (finAdd (offA hn u) (blockOf hn ch)) (offA hn u))),
                machineTriple hn relay with
              | some (x, _, z), some (i, j, r₃) =>
                match decodeVertex hn x (finSub r₃ z) dec.1 dec.2.1,
                  decodeVertex hn z i j dec.2.2 with
                | some u', some ch' =>
                  (prev (subcubeMachine (blockOf hn u) y
                    (finSub (finAdd (offA hn u) (blockOf hn ch)) (offA hn u)))).1 u' ch'
                | _, _ => e
              | _, _ => e) = g (subcubeMachine (blockOf hn u) y (blockOf hn ch)) u ch
            rw [finSub_finAdd_left, machineTriple_subcubeMachine hn,
              machineTriple_subcubeMachine hn]
            simp only [hdec, finSub_finAdd_right, decodeVertex_eq_some hn u,
              decodeVertex_eq_some hn ch, hg]
          · have hnot : ¬(offT hn ch = dec.2.2 ∧ offC hn u = dec.1 ∧ offT hn u = dec.2.1) := by
              rintro ⟨hs, hc, ht⟩
              apply heq
              have hidx : hop2Index dec.1 dec.2.1 dec.2.2 = ⟨k, hk⟩ := by
                unfold dec hop2Decode hop2Index
                apply Fin.ext
                dsimp only
                omega
              have hstar : hop2Index dec.1 dec.2.1 dec.2.2 = rStar := by
                simp [rStar, hc, ht, hs]
              exact congrArg Fin.val (hidx.symm.trans hstar)
            rw [ite_eq_right hnot]
            exact hval (by omega)
    exact (hAt (64 * cubeRoot n) le_rfl).2 rStar.2
  have hHop2 : ∀ (k : ℕ) (hk : k ≤ 8),
      (∀ v, ((twoHopAggregateHop2 hn e).runAt agg k hk v).1 = agg v) ∧
      ((offT hn ch).1 < k → ((twoHopAggregateHop2 hn e).runAt agg k hk u).2 ch =
        agg relay (offT hn ch) u) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ rfl, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨ha, hval⟩
      refine ⟨fun v ↦ ?_, fun hlt ↦ ?_⟩
      · dsimp only [CCProtocol.runAt]
        exact ha v
      · dsimp only [CCProtocol.runAt]
        change (if offT hn ch = ⟨k, hk⟩ then
          ((twoHopAggregateHop2 hn e).runAt agg k (Nat.le_of_succ_le hk) relay).1 ⟨k, hk⟩ u
          else ((twoHopAggregateHop2 hn e).runAt agg k (Nat.le_of_succ_le hk) u).2 ch) = _
        by_cases heq : offT hn ch = ⟨k, hk⟩
        · rw [ite_eq_left heq, ha relay, heq]
        · rw [ite_eq_right heq]
          have hlt' : (offT hn ch).1 < k := by
            have hne : (offT hn ch).1 ≠ k := fun h ↦ heq (Fin.ext h)
            omega
          exact hval hlt'
  change ((twoHopAggregateHop2 hn e).runAt agg 8 le_rfl u).2 ch = _
  rw [(hHop2 8 le_rfl).2 (offT hn ch).2, hHop1]

end Subcube

end Papers.arxiv_2508_13083
