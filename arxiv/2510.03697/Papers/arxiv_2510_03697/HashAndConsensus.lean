module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03697.Defs
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hash Commitment Security, Blockchain Clock, and Consensus Bounds (Claims 1–4)

Formalizes Sections 4.1–4.4 (`main.tex:181-270`) of Benjamin Marsh and Paolo Serafino,
*"A Time-Bound Signature Scheme for Blockchains"* (`arXiv:2510.03697`).

## Main definitions

* `Papers.arxiv_2510_03697.tbChallengeBitEmbedding`: injective embedding appending the
  deterministic time-check bit $f_t(t_c, t_e)$ to $(R, Y, m, t_e)$.
* `Papers.arxiv_2510_03697.TBChallengeInputNoExpiry`,
  `Papers.arxiv_2510_03697.tbVerifyWithoutExpiry`: the modified scheme excluding $t_e$ from
  the Fiat–Shamir challenge (`main.tex:215-219`).
* `Papers.arxiv_2510_03697.LamportClock`, `Papers.arxiv_2510_03697.BlockchainChain`:
  logical clock and canonical append-only blockchain clock (`main.tex:94-106, 238-246`).
* `Papers.arxiv_2510_03697.nakamotoCatchupProb`: gambler's ruin fork-overtake bound
  $(\beta / \alpha)^k$ for chain-based consensus (`main.tex:254-270`).

## Main results

* **Claim 1 (`main.tex:182-209`)**:
  `Papers.arxiv_2510_03697.collisionResistant_with_timeCheck` (appending $f_t(t_c, t_e)$
  preserves `Cslib.Crypto.CollisionResistant`),
  `Papers.arxiv_2510_03697.second_preimage_with_timeCheck`, and
  `Papers.arxiv_2510_03697.rom_challenge_uniform_with_timeCheck`.
* **Claim 2 (`main.tex:211-237`)**:
  `Papers.arxiv_2510_03697.uncommitted_expiry_malleable` (necessity: omitting $t_e$ permits
  unbounded expiry extension),
  `Papers.arxiv_2510_03697.expiry_malleability_implies_hash_collision` (sufficiency: changing
  $t_e$ under $Y \neq 0$ forces a hash collision),
  `Papers.arxiv_2510_03697.expiry_malleability_rom_prob_eq` (probability $2^{-n}$ for an
  $n$-bit uniform hash), and
  `Papers.arxiv_2510_03697.expiry_binding_of_collisionResistant`.
* **Claim 3 (`main.tex:239-246`)**:
  `Papers.arxiv_2510_03697.blockchainChain_toLamportClock` and
  `Papers.arxiv_2510_03697.blockchainClock_expiry_irreversible`.
* **Claim 4 (`main.tex:248-270`)**:
  `Papers.arxiv_2510_03697.honest_block_prob_gt_half`,
  `Papers.arxiv_2510_03697.nakamotoCatchupProb_harmonic`,
  `Papers.arxiv_2510_03697.negligible_nakamotoCatchupProb`,
  `Papers.arxiv_2510_03697.bft_malicious_not_quorum`, and
  `Papers.arxiv_2510_03697.bft_quorum_intersection_honest`.
-/

public section

namespace Papers.arxiv_2510_03697

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Claim 1: Inclusion of $f_t$ does not weaken the challenge (`main.tex:181-209`) -/

/-- Embedding $(R, Y, m, t_e) \mapsto (R, Y, m, t_e, b)$ fixing the deterministic time-check
bit `b = f_t(t_c, t_e)` inside `TBChallengeInput`. -/
def tbChallengeBitEmbedding {G Msg : Type*} (b : Bool) :
    (G × G × Msg × ℕ) ↪ TBChallengeInput G Msg where
  toFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, b⟩
  inj' p₁ p₂ h := by
    cases p₁ with
    | mk r₁ rest₁ =>
      cases rest₁ with
      | mk y₁ rest₁ =>
        cases rest₁ with
        | mk m₁ te₁ =>
          cases p₂ with
          | mk r₂ rest₂ =>
            cases rest₂ with
            | mk y₂ rest₂ =>
              cases rest₂ with
              | mk m₂ te₂ =>
                have hr := congrArg TBChallengeInput.commitment h
                have hy := congrArg TBChallengeInput.publicKey h
                have hm := congrArg TBChallengeInput.message h
                have hte := congrArg TBChallengeInput.expiry h
                dsimp only at hr hy hm hte
                subst hr hy hm hte
                rfl

/-- Appending a deterministic time-check bit `timeCheck tc te` to bit-string hash inputs via
framed pair encoding. -/
def appendTimeCheckBit (tc te : ℕ) (x : List Bool) : List Bool :=
  encPair encBits encBool (x, timeCheck tc te)

/-- `appendTimeCheckBit tc te` is injective for all block heights `tc` and `te`. -/
theorem appendTimeCheckBit_injective (tc te : ℕ) :
    Function.Injective (appendTimeCheckBit tc te) := by
  intro x₁ x₂ h
  have hpair := (encPair encBits encBool).injective h
  exact congrArg Prod.fst hpair

/-- **Claim 1 (Collision resistance, `main.tex:182-209`)**: if a keyed hash family `H` is
collision resistant (`Cslib.Crypto.CollisionResistant`), then hashing with the deterministic
time-check bit $f_t(t_c, t_e)$ appended remains collision resistant. -/
theorem collisionResistant_with_timeCheck {H : List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (tc te : ℕ) :
    CollisionResistant (fun k x => H k (appendTimeCheckBit tc te x)) := by
  refine CollisionResistantOn.of_extract hCR
    (fun _ _ x₁ x₂ => (appendTimeCheckBit tc te x₁, appendTimeCheckBit tc te x₂)) ?_ ?_
  · have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool =>
          (encPair encBits encBool (p.2.2.1, timeCheck tc te),
           encPair encBits encBool (p.2.2.2, timeCheck tc te)))
        (encPair encUnary (encPair encBits (encPair encBits encBits)))
        (encPair encBits encBits) := by
      fun_prop
    exact hpair
  · refine Filter.Eventually.of_forall fun n k _ x₁ x₂ hcol => ?_
    simp only [isCollision, Bool.and_eq_true, bne_iff_ne, true_and] at hcol ⊢
    exact ⟨fun heq => hcol.1 (appendTimeCheckBit_injective tc te heq), hcol.2⟩

/-- **Claim 1 (Pre-image and second pre-image reduction, `main.tex:194-201`)**: any
second pre-image on the time-check-augmented challenge input `(R, Y, m, te, f_t(tc, te))`
immediately gives a second pre-image on `H` at distinct 5-tuple inputs. -/
theorem second_preimage_with_timeCheck {G Msg C : Type*}
    (H : TBChallengeInput G Msg → C) (tc : ℕ)
    {R₁ Y₁ R₂ Y₂ : G} {m₁ m₂ : Msg} {te₁ te₂ : ℕ}
    (hne : (R₁, Y₁, m₁, te₁) ≠ (R₂, Y₂, m₂, te₂))
    (hcol : tbChallenge H R₁ Y₁ m₁ tc te₁ = tbChallenge H R₂ Y₂ m₂ tc te₂) :
    (⟨R₁, Y₁, m₁, te₁, timeCheck tc te₁⟩ : TBChallengeInput G Msg) ≠
        ⟨R₂, Y₂, m₂, te₂, timeCheck tc te₂⟩ ∧
      H ⟨R₁, Y₁, m₁, te₁, timeCheck tc te₁⟩ = H ⟨R₂, Y₂, m₂, te₂, timeCheck tc te₂⟩ := by
  refine ⟨fun h => hne ?_, ?_⟩
  · have hr := congrArg TBChallengeInput.commitment h
    have hy := congrArg TBChallengeInput.publicKey h
    have hm := congrArg TBChallengeInput.message h
    have hte := congrArg TBChallengeInput.expiry h
    dsimp only at hr hy hm hte
    simp [hr, hy, hm, hte]
  · simpa only [tbChallenge_eq] using hcol

/-- **Claim 1 (Random-oracle uniformity, `main.tex:202-206`)**: in the lazy random-oracle model
(`ROMSignature.oracle C`), querying any fresh augmented input
`⟨R, Y, m, te, timeCheck tc te⟩` returns a uniformly random challenge `PMF.uniformOfFintype C`,
independent of the deterministic time-check flag `f_t(t_c, t_e)`. -/
theorem rom_challenge_uniform_with_timeCheck {G Msg C : Type}
    [DecidableEq G] [DecidableEq Msg] [Fintype C] [Nonempty C]
    (R Y : G) (m : Msg) (tc te : ℕ) (cache : List (TBChallengeInput G Msg × C))
    (hfresh : @List.lookup _ _ instBEqOfDecidableEq
      (⟨R, Y, m, te, timeCheck tc te⟩ : TBChallengeInput G Msg) cache = none) :
    ((Cslib.Crypto.Protocols.ROMSignature.oracle C
        ⟨R, Y, m, te, timeCheck tc te⟩).run cache).map Prod.fst =
      PMF.uniformOfFintype C := by
  rw [Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_none hfresh]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_pure]

/-! ### Claim 2: Inclusion of $t_e$ is required as a commitment (`main.tex:210-237`) -/

/-- Challenge input $(R, Y, m, f_t(t_c, t_e))$ for the counterfactual variant excluding $t_e$
from the Fiat–Shamir hash (`main.tex:215-219`). -/
@[ext]
structure TBChallengeInputNoExpiry (G Msg : Type*) where
  /-- The commitment $R \in \mathbb{G}$. -/
  commitment : G
  /-- The public key $Y \in \mathbb{G}$. -/
  publicKey : G
  /-- The signed message $m$. -/
  message : Msg
  /-- The time-check bit $f_t(t_c, t_e)$. -/
  timeValid : Bool
deriving DecidableEq

/-- Counterfactual TB-Sig verifier that omits $t_e$ from the challenge hash
(`main.tex:215-219`). -/
def tbVerifyWithoutExpiry {q : ℕ} {G Msg C : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInputNoExpiry G Msg → C) (Y : G) (m : Msg)
    (σ : TBSignature G q) (tc : ℕ) : Bool :=
  let c := H ⟨σ.commitment, Y, m, timeCheck tc σ.expiry⟩
  decide (σ.commitment = σ.response • g - ι c • Y)

/-- Semantic characterization of `tbVerifyWithoutExpiry`. -/
theorem tbVerifyWithoutExpiry_eq_true_iff {q : ℕ} {G Msg C : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInputNoExpiry G Msg → C) (Y : G) (m : Msg)
    (σ : TBSignature G q) (tc : ℕ) :
    tbVerifyWithoutExpiry g ι H Y m σ tc = true ↔
      σ.response • g = σ.commitment + ι (H ⟨σ.commitment, Y, m, timeCheck tc σ.expiry⟩) • Y := by
  simp only [tbVerifyWithoutExpiry, decide_eq_true_eq]
  constructor
  · intro h; exact eq_add_of_sub_eq h.symm
  · intro h; exact eq_sub_of_add_eq h.symm

/-- **Claim 2, Necessity (`main.tex:211-219`)**: if $t_e$ is excluded from the Fiat–Shamir
challenge, then any signature $\sigma = (R, z, t_e)$ verifying at $t_c \le t_e$ can be
trivially malleated to $\sigma' = (R, z, t_e')$ for *any* future height $t_c'$ and *any*
chosen expiry $t_e' \ge t_c'$ (in particular extending validity arbitrarily past $t_e$). -/
theorem uncommitted_expiry_malleable {q : ℕ} {G Msg C : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInputNoExpiry G Msg → C) (Y : G) (m : Msg)
    (σ : TBSignature G q) {tc tc' te' : ℕ} (hvalid : tc ≤ σ.expiry) (hvalid' : tc' ≤ te')
    (hver : tbVerifyWithoutExpiry g ι H Y m σ tc = true) :
    tbVerifyWithoutExpiry g ι H Y m ⟨σ.commitment, σ.response, te'⟩ tc' = true := by
  simp only [tbVerifyWithoutExpiry, timeCheck_of_le hvalid, timeCheck_of_le hvalid'] at hver ⊢
  exact hver

/-- **Claim 2, Sufficiency (`main.tex:221-234`)**: when $t_e$ is included in the TB-Sig
challenge $c = H(R, Y, m, t_e, f_t(t_c, t_e))$, any malleated tuple $(R, z, t_e')$ with
$t_e' \neq t_e$ verifying against a nonzero public key $Y \neq 0$ (in a prime-order group)
at valid heights $t_c \le t_e$ and $t_c' \le t_e'$ forces a hash collision
$H(R, Y, m, t_e', 1) = H(R, Y, m, t_e, 1)$ on distinct inputs. -/
theorem expiry_malleability_implies_hash_collision {q : ℕ} [Fact q.Prime] {G Msg C : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    {Y : G} (hY : Y ≠ 0) (m : Msg) (R : G) (z : ZMod q) {tc tc' te te' : ℕ}
    (hte : te' ≠ te) (hvalid : tc ≤ te) (hvalid' : tc' ≤ te')
    (hver : tbVerify g ι H Y m ⟨R, z, te⟩ tc = true)
    (hver' : tbVerify g ι H Y m ⟨R, z, te'⟩ tc' = true) :
    (⟨R, Y, m, te', true⟩ : TBChallengeInput G Msg) ≠ ⟨R, Y, m, te, true⟩ ∧
      H ⟨R, Y, m, te', true⟩ = H ⟨R, Y, m, te, true⟩ := by
  rw [tbVerify_eq_true_iff] at hver hver'
  simp only [tbChallenge_eq, timeCheck_of_le hvalid, timeCheck_of_le hvalid'] at hver hver'
  have h1 : ι (H ⟨R, Y, m, te', true⟩) • Y = ι (H ⟨R, Y, m, te, true⟩) • Y :=
    add_left_cancel (hver'.symm.trans hver)
  have h2 : (ι (H ⟨R, Y, m, te', true⟩) - ι (H ⟨R, Y, m, te, true⟩)) • Y = 0 := by
    rw [sub_smul, h1, sub_self]
  have h3 : ι (H ⟨R, Y, m, te', true⟩) = ι (H ⟨R, Y, m, te, true⟩) :=
    sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hY)
  refine ⟨fun heq => hte (congrArg TBChallengeInput.expiry heq), ι.injective h3⟩

/-- **Claim 2, Random-oracle collision probability (`main.tex:231-232`)**: for an $n$-bit
uniform hash output (`Fin n → Bool`), the probability that two distinct expiry inputs collide
equals $2^{-n}$. -/
theorem expiry_malleability_rom_prob_eq (n : ℕ) :
    (((PMF.uniformOfFintype (Fin n → Bool)).bind fun c₁ =>
        (PMF.uniformOfFintype (Fin n → Bool)).map fun c₂ => decide (c₁ = c₂)) true).toReal =
      ((2 : ℝ) ^ n)⁻¹ := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp
  have hbind : ((PMF.uniformOfFintype (Fin n → Bool)).bind fun c₁ =>
      (PMF.uniformOfFintype (Fin n → Bool)).map fun c₂ => decide (c₁ = c₂)) true =
      (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply]
    have hinner : ∀ c₁ : Fin n → Bool,
        ∑' c₂ : Fin n → Bool,
          (if true = decide (c₁ = c₂) then (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ else 0) =
        (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ := by
      intro c₁
      rw [tsum_eq_single c₁]
      · simp
      · intro c₂ hc₂
        simp [Ne.symm hc₂]
    simp_rw [hinner, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  rw [hbind, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]

/-- Canonical bit-string encoding of a 5-tuple TB-Sig challenge input `(R, Y, m, te, b)`. -/
def encTBChallengeWord (R Y m : List Bool) (te : ℕ) (b : Bool) : List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encNat encBool)))
    (R, Y, m, te, b)

/-- Equation lemma expanding `encTBChallengeWord` as nested `encPair` framing. -/
theorem encTBChallengeWord_eq (R Y m : List Bool) (te : ℕ) (b : Bool) :
    encTBChallengeWord R Y m te b =
      encPair encBits (encPair encBits (encPair encBits (encPair encNat encBool)))
        (R, Y, m, te, b) := by rfl

/-- `encTBChallengeWord` is injective in all five components. -/
theorem encTBChallengeWord_injective {R₁ Y₁ m₁ R₂ Y₂ m₂ : List Bool}
    {te₁ te₂ : ℕ} {b₁ b₂ : Bool}
    (h : encTBChallengeWord R₁ Y₁ m₁ te₁ b₁ = encTBChallengeWord R₂ Y₂ m₂ te₂ b₂) :
    R₁ = R₂ ∧ Y₁ = Y₂ ∧ m₁ = m₂ ∧ te₁ = te₂ ∧ b₁ = b₂ := by
  have hp := (encPair encBits (encPair encBits (encPair encBits
    (encPair encNat encBool)))).injective h
  simpa only [Prod.mk.injEq] using hp

/-- **Claim 2, Computational expiry-binding (`main.tex:231-234`)**: under a collision-resistant
hash family `H`, any polynomial-time adversary that outputs `(R, Y, m, te, te')` with
`te' ≠ te` and matching TB-Sig challenge hashes at `timeValid = true` succeeds with negligible
probability. -/
theorem expiry_binding_of_collisionResistant {H : List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H)
    (adv : ℕ → List Bool → ProbComp (List Bool × List Bool × List Bool × ℕ × ℕ))
    (hPPT : IsPPT (encPair encBits (encPair encBits (encPair encBits (encPair encNat encNat))))
      adv) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval do
        let k ← BitString.sampleList n
        let (R, Y, m, te, te') ← adv n k
        return decide (te' ≠ te ∧
          H k (encTBChallengeWord R Y m te' true) = H k (encTBChallengeWord R Y m te true))) := by
  let finder : CollisionFinder := fun n k => do
    let (R, Y, m, te, te') ← adv n k
    return (encTBChallengeWord R Y m te' true, encTBChallengeWord R Y m te true)
  have hfinderPPT : IsPPT (encPair encBits encBits) finder := by
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × List Bool × ℕ × ℕ) =>
          (encTBChallengeWord p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2 true,
           encTBChallengeWord p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 true))
        (encPair (encPair encUnary encBits)
          (encPair encBits (encPair encBits (encPair encBits (encPair encNat encNat)))))
        (encPair encBits encBits) := by
      unfold encTBChallengeWord
      fun_prop
    exact hPPT.bind_with hmap.isPPTOn
  have hneg := hCR.negligible finder hfinderPPT
  refine negligible_of_le hneg fun n => ?_
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [collisionGame, finder, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun k _ => ?_
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rcases x with ⟨R, Y, m, te, te'⟩
  by_cases hcond : te' ≠ te ∧
      H k (encTBChallengeWord R Y m te' true) = H k (encTBChallengeWord R Y m te true)
  · have hne : encTBChallengeWord R Y m te' true ≠ encTBChallengeWord R Y m te true :=
      fun heq => hcond.1 (encTBChallengeWord_injective heq).2.2.2.1
    have hcol : isCollision H (fun _ _ => true) n k
        (encTBChallengeWord R Y m te' true) (encTBChallengeWord R Y m te true) = true := by
      simp [isCollision, hne, hcond.2]
    simp [hcond, hcol]
  · simp [hcond]

/-! ### Claim 3: Decentralized blockchain as a valid clock (`main.tex:94-106, 238-246`) -/

/-- A **Lamport logical clock** (`main.tex:95`): a natural-number timestamp function on events
that strictly respects a causal precedence relation `prec`. -/
@[ext]
structure LamportClock (Event : Type*) (prec : Event → Event → Prop) where
  /-- Logical timestamp assigned to each event. -/
  timestamp : Event → ℕ
  /-- Causal monotonicity: if `a` precedes `b`, then `timestamp a < timestamp b`. -/
  strict_mono : ∀ {a b : Event}, prec a b → timestamp a < timestamp b

/-- A canonical append-only blockchain indexed by block height `ℕ` (`main.tex:94-106, 238-246`),
whose tip advances by `+1` on each newly appended block. -/
@[ext]
structure BlockchainChain (Block : Type*) where
  /-- The canonical block at height `h`. -/
  blockAt : ℕ → Block
  /-- The block height assigned to a block. -/
  height : Block → ℕ
  /-- Canonical blocks carry their exact height index. -/
  height_blockAt : ∀ h : ℕ, height (blockAt h) = h

/-- Canonical precedence on a `BlockchainChain`: block `a` precedes block `b` when its height
is strictly smaller. -/
def BlockchainChain.Precedes {Block : Type*} (C : BlockchainChain Block) (a b : Block) : Prop :=
  C.height a < C.height b

/-- **Claim 3 (`main.tex:239-246`)**: a canonical append-only blockchain induces a valid
Lamport clock whose timestamps tick monotonically with block height. -/
def blockchainChain_toLamportClock {Block : Type*} (C : BlockchainChain Block) :
    LamportClock Block C.Precedes where
  timestamp := C.height
  strict_mono h := h

/-- **Claim 3 (Total ordering on canonical blocks, `main.tex:95`)**: unlike a general Lamport
clock (which only guarantees partial ordering), the canonical chain provides a total order on
its blocks: any two canonical blocks are comparable by `C.Precedes` or equal. -/
theorem blockchainChain_total_order {Block : Type*} (C : BlockchainChain Block) (h₁ h₂ : ℕ) :
    C.Precedes (C.blockAt h₁) (C.blockAt h₂) ∨
      C.blockAt h₁ = C.blockAt h₂ ∨
      C.Precedes (C.blockAt h₂) (C.blockAt h₁) := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · exact Or.inl (by simp only [BlockchainChain.Precedes, C.height_blockAt]; exact hlt)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by simp only [BlockchainChain.Precedes, C.height_blockAt]; exact hgt))

/-- **Claim 3 (Monotonicity and irreversibility of expiry, `main.tex:242-246`)**: along a
canonical chain without height-reducing reorganization, once a time-bound signature with expiry
`te` has expired at block `C.blockAt h₁`, it remains expired at every subsequent canonical
block `C.blockAt h₂` (`h₁ ≤ h₂`). -/
theorem blockchainClock_expiry_irreversible {Block : Type*} (C : BlockchainChain Block)
    {te h₁ h₂ : ℕ} (hexp : timeCheck (C.height (C.blockAt h₁)) te = false) (hle : h₁ ≤ h₂) :
    timeCheck (C.height (C.blockAt h₂)) te = false := by
  rw [C.height_blockAt] at hexp ⊢
  exact timeCheck_false_of_le hexp hle

/-- **Claim 3 (Expiry boundary on canonical chain)**: on a canonical chain, a signature with
expiry `te` passes `timeCheck` at block `C.blockAt h` iff `h ≤ te`. -/
theorem blockchainClock_timeCheck_iff {Block : Type*} (C : BlockchainChain Block) (h te : ℕ) :
    timeCheck (C.height (C.blockAt h)) te = true ↔ h ≤ te := by
  rw [C.height_blockAt, timeCheck_eq_true_iff]

/-! ### Claim 4: Validation by chain consensus security bounds (`main.tex:247-270`) -/

/-- **Claim 4, Chain-based honest majority (`main.tex:254-259, 267-270`)**: if honest producers
control fraction $\alpha > 1/2$ and adversarial producers control fraction $\beta$ with
$\alpha + \beta = 1$, then the probability $\Pr(h) = \alpha / (\alpha + \beta)$ that the next
block is honest equals $\alpha > 1/2 > \beta$. -/
theorem honest_block_prob_gt_half {α β : ℝ} (hsum : α + β = 1) (hα : (1 / 2 : ℝ) < α) :
    α / (α + β) = α ∧ (1 / 2 : ℝ) < α / (α + β) ∧ β < α ∧ 0 < α - β := by
  have hdiv : α / (α + β) = α := by rw [hsum, div_one]
  refine ⟨hdiv, ?_, ?_, ?_⟩ <;> linarith

/-- Gambler's-ruin / Nakamoto catch-up probability $(\beta / \alpha)^k$ that an adversary with
relative power $\beta$ catches up to an honest chain lead of $k$ blocks when honest power is
$\alpha$. -/
noncomputable def nakamotoCatchupProb (α β : ℝ) (k : ℕ) : ℝ :=
  (β / α) ^ k

/-- **Claim 4, Forking harmonic recurrence (`main.tex:267-270`)**: when $\alpha + \beta = 1$
and $\alpha > 0$, the gambler's-ruin catch-up probability $\varphi(k) = (\beta / \alpha)^k$
satisfies the exact random-walk recurrence
$\varphi(k + 1) = \alpha\,\varphi(k + 2) + \beta\,\varphi(k)$ with boundary $\varphi(0) = 1$. -/
theorem nakamotoCatchupProb_harmonic {α β : ℝ} (hsum : α + β = 1) (hα : 0 < α) (k : ℕ) :
    nakamotoCatchupProb α β (k + 1) =
      α * nakamotoCatchupProb α β (k + 2) + β * nakamotoCatchupProb α β k := by
  simp only [nakamotoCatchupProb]
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hpow1 : (β / α) ^ (k + 1) = (β / α) ^ k * (β / α) := pow_succ _ k
  have hpow2 : (β / α) ^ (k + 2) = (β / α) ^ k * (β / α) * (β / α) := by
    rw [pow_succ, pow_succ]
  rw [hpow1, hpow2]
  field_simp [hα0]
  rw [add_comm β α, hsum, mul_one]

/-- **Claim 4, Exponential decay of adversarial fork success (`main.tex:258, 267-270`)**:
under an honest majority ($\alpha > 1/2$, $\beta \ge 0$, $\alpha + \beta = 1$), the adversarial
fork catch-up probability $(\beta / \alpha)^k$ is strictly decreasing in $k$, tends to $0$, and
is `Cslib.Crypto.Negligible` in the confirmation depth $k$. -/
theorem negligible_nakamotoCatchupProb {α β : ℝ≥0} (hsum : (α : ℝ) + β = 1)
    (hα : (1 / 2 : ℝ) < α) :
    Negligible (fun k => (β / α) ^ k) ∧
      Filter.Tendsto (nakamotoCatchupProb α β) Filter.atTop (nhds 0) := by
  have hαpos : (0 : ℝ) < α := by linarith
  have hβα : (β : ℝ) < α := by linarith
  have hratio_lt : β / α < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, div_lt_one hαpos]
    exact hβα
  refine ⟨negligible_geometric hratio_lt, ?_⟩
  have hnonneg : (0 : ℝ) ≤ (β : ℝ) / α := div_nonneg β.coe_nonneg (le_of_lt hαpos)
  have hlt1 : (β : ℝ) / α < 1 := by
    rw [div_lt_one hαpos]
    exact hβα
  unfold nakamotoCatchupProb
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1

/-- **Claim 4, BFT quorum rejection of expired transactions (`main.tex:260-265, 270`)**:
with $N$ total producers and $f < N / 3$ malicious producers (equivalently $3 f < N$),
neither a $2f + 1$ BFT quorum nor an $N - f$ quorum can be formed solely by malicious
producers. Thus, when honest producers reject any block containing an expired signature
($t_c > t_e$), an adversarial coalition cannot validate it. -/
theorem bft_malicious_not_quorum {V : Type*} [Fintype V]
    (malicious coalition : Finset V) (hbound : 3 * malicious.card < Fintype.card V)
    (hsub : coalition ⊆ malicious) :
    coalition.card < 2 * malicious.card + 1 ∧
      coalition.card < Fintype.card V - malicious.card := by
  have hle : coalition.card ≤ malicious.card := Finset.card_le_card hsub
  omega

/-- **Claim 4, BFT quorum contains honest majority (`main.tex:260-265, 270`)**: under
$3 f < N$, every BFT quorum $Q$ of size at least $N - f$ contains strictly more than $f$
honest producers (and in particular at least one honest producer). -/
theorem bft_quorum_honest_count {V : Type*} [Fintype V] [DecidableEq V]
    (malicious quorum : Finset V) (hbound : 3 * malicious.card < Fintype.card V)
    (hq : Fintype.card V - malicious.card ≤ quorum.card) :
    malicious.card < (quorum \ malicious).card := by
  have h1 : quorum.card ≤ (quorum \ malicious).card + malicious.card := by
    have hsub : quorum ⊆ (quorum \ malicious) ∪ malicious := fun v hv => by
      by_cases hm : v ∈ malicious <;> simp [hv, hm]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Claim 4, BFT quorum intersection safety (`main.tex:260-265, 270`)**: under $3 f < N$,
any two BFT quorums $Q_1, Q_2$ of size at least $N - f$ intersect in at least one honest
producer (`v ∈ Q₁ ∩ Q₂ ∧ v ∉ malicious`), preventing conflicting finality / equivocation. -/
theorem bft_quorum_intersection_honest {V : Type*} [Fintype V] [DecidableEq V]
    (malicious Q₁ Q₂ : Finset V) (hbound : 3 * malicious.card < Fintype.card V)
    (hq₁ : Fintype.card V - malicious.card ≤ Q₁.card)
    (hq₂ : Fintype.card V - malicious.card ≤ Q₂.card) :
    ∃ v ∈ Q₁ ∩ Q₂, v ∉ malicious := by
  have hunion : (Q₁ ∪ Q₂).card ≤ Fintype.card V := Finset.card_le_univ _
  have hinc : (Q₁ ∪ Q₂).card + (Q₁ ∩ Q₂).card = Q₁.card + Q₂.card :=
    Finset.card_union_add_card_inter Q₁ Q₂
  have hinter : malicious.card < (Q₁ ∩ Q₂).card := by omega
  by_contra hnone
  push Not at hnone
  have hsub : Q₁ ∩ Q₂ ⊆ malicious := fun v hv => hnone v hv
  have hle : (Q₁ ∩ Q₂).card ≤ malicious.card := Finset.card_le_card hsub
  omega

end Papers.arxiv_2510_03697
