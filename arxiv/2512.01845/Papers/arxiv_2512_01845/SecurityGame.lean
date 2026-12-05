module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pericle Perazzo, Massimiliano Mattei,
   Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati, "JPEGs
   Just Got Snipped: Croppable Signatures Against Deepfake Images", arXiv:2512.01845,
   https://arxiv.org/abs/2512.01845, DOI: https://doi.org/10.1109/IJCNN64981.2025.11227387.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01845.Defs
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Croppable EUF-CMA Security Game, Base-Signature Reduction, and Ephemeral-Key Collision Bound

Defines the adaptive chosen-image existential unforgeability game in the random-oracle model for
Perazzo et al., *"JPEGs Just Got Snipped: Croppable Signatures Against Deepfake Images"*
(`arXiv:2512.01845`, Section 3 `sec:proposed_method`, `main.tex:39, 76, 200-206, 240-241`), and
proves the first two components of the security union bound:

1. **Header-forgery reduction (`baseSignatureForger`, `succProbability_headerForgery_le`)**: any
   forger outputting a verifying cropped signature whose authenticated header `w | h | pk` was
   never signed by the base signing key yields an EUF-CMA forgery against the base signature scheme
   `base.eufCmaExperiment`.
2. **Ephemeral-key birthday collision bound (`succProbability_ephemeralCollision_le`)**: across at
   most `Qs` image-signing queries drawing independent uniform ephemeral keys in `(ℤ_r)ˣ`, the
   probability that any two queries collide on `pk` is at most `Qs.choose 2 / (r - 1)`.
3. **Single-block tampering extraction (`singleBlockTamper_extracts_bls_sig`)**: altering a single
   block inside an otherwise honest cropped rectangle yields an exact single-message BLS signature
   on the tampered block message.

The third component (the Co-CDH reduction for forged cropped blocks under an honestly authenticated
ephemeral key) and the combined security theorems live in `Papers.arxiv_2512_01845.Security`.
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

/-! ### Oracle specification, call-bounded forgers, and the croppable EUF-CMA game -/

/-- Oracle specification for an adaptive croppable-signature forger:
- `.inl img`: request a full signature on an arbitrary block image `img : ImageGrid (List Bool)`.
- `.inr q`: query the shared random oracle `H : List Bool → G₁`. -/
abbrev CroppableSpec (P : PairingGroupFamily) (d : P.G₀.Desc) (BaseSig : Type) :
    OracleSpec (ImageGrid (List Bool) ⊕ List Bool) :=
  (fun img : ImageGrid (List Bool) => FullSignature P d BaseSig img.height img.width) ⊕ₒ
    (fun _ : List Bool => P.G₀.Carrier d)

/-- Cost function counting image-signing queries (`1` per `.inl`, `0` per `.inr`). -/
@[expose] def imageSignCost : ImageGrid (List Bool) ⊕ List Bool → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- `imageSignCost` assigns cost `1` to image-signing queries. -/
theorem imageSignCost_inl (img : ImageGrid (List Bool)) : imageSignCost (.inl img) = 1 := rfl

/-- `imageSignCost` assigns cost `0` to random-oracle queries. -/
theorem imageSignCost_inr (x : List Bool) : imageSignCost (.inr x) = 0 := rfl

/-- Cost function counting total random-oracle hash evaluations (`h * w` per signed image, `1` per
direct random-oracle query). -/
@[expose] def totalHashCost : ImageGrid (List Bool) ⊕ List Bool → ℕ
  | .inl img => img.height * img.width
  | .inr _ => 1

/-- `totalHashCost` assigns cost `img.height * img.width` to image-signing queries. -/
theorem totalHashCost_inl (img : ImageGrid (List Bool)) :
    totalHashCost (.inl img) = img.height * img.width := rfl

/-- `totalHashCost` assigns cost `1` to direct random-oracle queries. -/
theorem totalHashCost_inr (x : List Bool) : totalHashCost (.inr x) = 1 := rfl

/-- Every terminal output of an `OracleComp` program satisfies predicate `Q`. -/
inductive OutputsSatisfy {ι : Type} {spec : OracleSpec ι} {α : Type} (Q : α → Prop) :
    OracleComp spec α → Prop
  | pure {a : α} (ha : Q a) : OutputsSatisfy Q (Pure.pure a)
  | query_bind {q : ι} {cont : spec q → OracleComp spec α}
      (hcont : ∀ r, OutputsSatisfy Q (cont r)) :
      OutputsSatisfy Q (OracleComp.query q >>= cont)

/-- If `prog` satisfies `OutputsSatisfy Q`, every terminal output reachable under any stateful
`PMF` handler satisfies `Q`. -/
theorem OutputsSatisfy.mem_support {ι σ α : Type} {spec : OracleSpec ι} {Q : α → Prop}
    {prog : OracleComp spec α} (hQ : OutputsSatisfy Q prog)
    (hnd : (q : ι) → StateT σ PMF (spec q)) {st : σ} {res : α × σ}
    (hres : res ∈ ((OracleComp.interpret hnd prog).run st).support) :
    Q res.1 := by
  induction hQ generalizing st with
  | pure ha =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    exact hres ▸ ha
  | query_bind _ ih =>
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st₁⟩, _, hcont⟩ := hres
    exact ih r hcont

/-- An adaptive forger against the croppable BLS signature scheme: draws its random coins via
`ProbComp`, receives the signer's long-term base public key `PK`, adaptively queries the image
signing oracle and random oracle `H`, and outputs a candidate cropped forgery. -/
structure CroppableForger (P : PairingGroupFamily) (d : P.G₀.Desc) (BasePK BaseSig : Type) where
  /-- Randomness type of the forger. -/
  Coins : Type
  /-- Probabilistic coin generator. -/
  coins : ProbComp Coins
  /-- Adaptive oracle program producing a candidate cropped forgery. -/
  forge : BasePK → Coins →
    OracleComp (CroppableSpec P d BaseSig) (CroppedForgeryCandidate P d BaseSig)

/-- Query-budget bound for a `CroppableForger`: across every public key and coin choice, the forger
makes at most `Qs` image-signing queries, at most `Qrun` hash queries during execution (counting
both direct RO queries and all blocks of signed images), and outputs a candidate crop with at most
`Bout` blocks. -/
structure CroppableForger.CallBounded {P : PairingGroupFamily} {d : P.G₀.Desc}
    {BasePK BaseSig : Type} (A : CroppableForger P d BasePK BaseSig) (Qs Qrun Bout : ℕ) : Prop where
  /-- At most `Qs` image-signing queries. -/
  signBound : ∀ PK c, (A.forge PK c).IsCostBounded imageSignCost Qs
  /-- At most `Qrun` total hash queries during `A.forge`. -/
  hashBound : ∀ PK c, (A.forge PK c).IsCostBounded totalHashCost Qrun
  /-- Candidate cropped image has at most `Bout` blocks. -/
  outBound : ∀ PK c, OutputsSatisfy (fun cand => cand.rect.blockCount ≤ Bout) (A.forge PK c)

private theorem isCostBounded_totalHash_of_separate {P : PairingGroupFamily} {d : P.G₀.Desc}
    {BaseSig α : Type} {prog : OracleComp (CroppableSpec P d BaseSig) α} {Qs Qro Bimg : ℕ}
    (hsign : prog.IsCostBounded imageSignCost Qs)
    (hro : prog.IsCostBounded
      (fun q : ImageGrid (List Bool) ⊕ List Bool => match q with | .inl _ => 0 | .inr _ => 1) Qro)
    (himg : prog.QueriesSatisfy
      (fun q : ImageGrid (List Bool) ⊕ List Bool =>
        match q with | .inl img => img.height * img.width ≤ Bimg | .inr _ => True)) :
    prog.IsCostBounded totalHashCost (Qro + Qs * Bimg) := by
  induction hsign generalizing Qro with
  | pure a _ => exact OracleComp.IsCostBounded.pure a _
  | liftBind q cont cs _ ih =>
    have ⟨hro_le, hro_cont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hro
    have ⟨himg_q, himg_cont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp himg
    cases q with
    | inl img =>
      simp only [imageSignCost] at himg_q ⊢
      refine (OracleComp.IsCostBounded.liftBind (cost := totalHashCost) (Sum.inl img) cont
        (Qro + cs * Bimg)
        (fun r => ih r
          (by
            simpa only [Nat.sub_zero] using
              show (cont r).IsCostBounded _ (Qro - 0) from hro_cont r)
          (show (cont r).QueriesSatisfy _ from himg_cont r))).mono ?_
      simp only [totalHashCost]
      have : (cs + 1) * Bimg = cs * Bimg + Bimg := by ring
      omega
    | inr x =>
      simp only [imageSignCost] at hro_le ⊢
      refine (OracleComp.IsCostBounded.liftBind (cost := totalHashCost) (Sum.inr x) cont
        (Qro - 1 + cs * Bimg)
        (fun r => ih r
          (show (cont r).IsCostBounded _ (Qro - 1) from hro_cont r)
          (show (cont r).QueriesSatisfy _ from himg_cont r))).mono ?_
      simp only [totalHashCost, Nat.add_zero]
      omega

/-- Deriving `CallBounded` from separate bounds on signing queries `Qs`, direct RO queries `Qro`,
per-image block count `Bimg`, and output crop block count `Bout`, giving `Qrun = Qro + Qs * Bimg`.
-/
theorem CroppableForger.CallBounded.of_separate {P : PairingGroupFamily} {d : P.G₀.Desc}
    {BasePK BaseSig : Type} {A : CroppableForger P d BasePK BaseSig} {Qs Qro Bimg Bout : ℕ}
    (hsign : ∀ PK c, (A.forge PK c).IsCostBounded imageSignCost Qs)
    (hro : ∀ PK c, (A.forge PK c).IsCostBounded
      (fun q : ImageGrid (List Bool) ⊕ List Bool => match q with | .inl _ => 0 | .inr _ => 1) Qro)
    (himg : ∀ PK c, (A.forge PK c).QueriesSatisfy
      (fun q : ImageGrid (List Bool) ⊕ List Bool =>
        match q with | .inl img => img.height * img.width ≤ Bimg | .inr _ => True))
    (hout : ∀ PK c, OutputsSatisfy (fun cand => cand.rect.blockCount ≤ Bout) (A.forge PK c)) :
    A.CallBounded Qs (Qro + Qs * Bimg) Bout where
  signBound := hsign
  hashBound PK c := isCostBounded_totalHash_of_separate (hsign PK c) (hro PK c) (himg PK c)
  outBound := hout

/-! ### Shared real-game state, handler, and execution transcript -/

/-- State threaded through the real croppable EUF-CMA game:
- `cache`: lazily sampled random-oracle table `List (List Bool × G₁)`.
- `signed`: log of `(img, ephemeralPk)` pairs for all images signed so far. -/
abbrev RealGameState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (List Bool × P.G₀.Carrier d) × List (ImageGrid (List Bool) × P.G₁.Carrier d)

/-- Full outcome of one run of the croppable EUF-CMA game (before selecting an event predicate). -/
structure RealGameOutcome (P : PairingGroupFamily) (d : P.G₀.Desc) (BasePK BaseSig : Type) where
  /-- Signer's long-term base public key. -/
  pk : BasePK
  /-- Candidate cropped forgery returned by the forger. -/
  cand : CroppedForgeryCandidate P d BaseSig
  /-- Final random-oracle cache after running `romVerify`. -/
  cache : List (List Bool × P.G₀.Carrier d)
  /-- Log of `(img, ephemeralPk)` signed during the game. -/
  signed : List (ImageGrid (List Bool) × P.G₁.Carrier d)
  /-- Verification outcome of `romVerify`. -/
  verified : Bool

section RealGamePredicates

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
variable {BasePK BaseSig : Type}

/-- Candidate header message `w | h | pk` extracted from a `CroppedForgeryCandidate`. -/
@[expose] def candidateHeaderMsg (cand : CroppedForgeryCandidate P d BaseSig) : List Bool :=
  encodeHeaderMsg cand.width cand.height (P.G₁.encode d cand.sig.ephemeralPk)

/-- List of header messages `w | h | pk` authenticated during a list of `(img, pk)` signing
queries. -/
def signedHeaderMsgs (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d)) : List (List Bool) :=
  signed.map fun entry => encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2)

/-- Membership characterization for `signedHeaderMsgs`. -/
theorem mem_signedHeaderMsgs_iff (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d))
    (m : List Bool) :
    m ∈ signedHeaderMsgs P d signed ↔
      ∃ entry ∈ signed,
        encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2) = m := by
  simp [signedHeaderMsgs]

/-- Winning predicate of the **croppable EUF-CMA game**: the cropped signature verifies AND the
cropped image is not a valid crop of any previously signed image (`main.tex:39, 76, 240`). -/
def croppableWinPred (out : RealGameOutcome P d BasePK BaseSig) : Bool :=
  out.verified && decide (IsFreshCroppedForgery (out.signed.map Prod.fst)
    out.cand.rect out.cand.cropped)

/-- Event E1 (header forgery): the adversary wins and its candidate header `w | h | pk` was never
signed by the base signing scheme. -/
def headerForgeryPred (out : RealGameOutcome P d BasePK BaseSig) : Bool :=
  croppableWinPred P d out &&
    !(signedHeaderMsgs P d out.signed).contains (candidateHeaderMsg P d out.cand)

/-- Event E_coll (ephemeral-key collision): two signing queries drew the same ephemeral public key
`pk`. -/
def ephemeralCollisionPred (out : RealGameOutcome P d BasePK BaseSig) : Bool :=
  !decide (out.signed.map Prod.snd).Nodup

/-- Event E2_nocoll (fresh block forgery under a unique honestly signed ephemeral key):
the adversary wins, its header matched some signing query, and all signed ephemeral public keys are
distinct. -/
def freshBlockForgeryPred (out : RealGameOutcome P d BasePK BaseSig) : Bool :=
  croppableWinPred P d out &&
    (signedHeaderMsgs P d out.signed).contains (candidateHeaderMsg P d out.cand) &&
    decide (out.signed.map Prod.snd).Nodup

/-- Characterization of Event E2_nocoll (`freshBlockForgeryPred = true`). -/
theorem freshBlockForgeryPred_eq_true_iff (out : RealGameOutcome P d BasePK BaseSig) :
    freshBlockForgeryPred P d out = true ↔
      out.verified = true ∧
      IsFreshCroppedForgery (out.signed.map Prod.fst) out.cand.rect out.cand.cropped ∧
      candidateHeaderMsg P d out.cand ∈ signedHeaderMsgs P d out.signed ∧
      (out.signed.map Prod.snd).Nodup := by
  simp [freshBlockForgeryPred, croppableWinPred, and_assoc]

/-- **Three-way event partition**: every winning outcome of `croppableEufCmaGame` is either a
base-signature header forgery (E1), an ephemeral-key collision (E_coll), or a fresh block forgery
under a unique honestly signed ephemeral key (E2_nocoll). -/
theorem croppableWinPred_le_three_events (out : RealGameOutcome P d BasePK BaseSig)
    (hwin : croppableWinPred P d out = true) :
    headerForgeryPred P d out = true ∨
      ephemeralCollisionPred P d out = true ∨
      freshBlockForgeryPred P d out = true := by
  by_cases hhdr : candidateHeaderMsg P d out.cand ∈ signedHeaderMsgs P d out.signed
  · by_cases hnodup : (out.signed.map Prod.snd).Nodup
    · right; right
      simp [freshBlockForgeryPred, hwin, hhdr, hnodup]
    · right; left
      simp [ephemeralCollisionPred, hnodup]
  · left
    simp [headerForgeryPred, hwin, hhdr]

/-- **Single-block tampering yields an exact single-message BLS signature**
(`main.tex:39, 76, 201`): suppose an image `img` was honestly signed under ephemeral key `k`
(`pk = k • P₂`), and an adversary outputs a verifying aggregated block signature `S''` on a
cropped image `cropped` that agrees with `cropMatrix img r` everywhere except at a single tampered
block `(a*, b*)`. Then subtracting the known honest block signatures for all `(a, b) ≠ (a*, b*)`
from `S''` yields the exact BLS signature `k • H(i₁ + a* | j₁ + b* | cropped a* b*)` on the
tampered block message. -/
theorem singleBlockTamper_extracts_bls_sig {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (aStar : Fin r.croppedHeight) (bStar : Fin r.croppedWidth)
    (hagree : ∀ a b, (a, b) ≠ (aStar, bStar) → cropped a b = cropMatrix img r a b)
    (aggSig : P.G₀.Carrier d)
    (hver : verifyPairingWithOracle P d H r cropped
      ((k : ZMod (P.G₀.order d)) • P.G₁.generator d) aggSig = true) :
    let fullSig := signWithOracle P d H k headerSig img
    aggSig - ∑ p ∈ (Finset.univ : Finset (Fin r.croppedHeight × Fin r.croppedWidth)).erase
        (aStar, bStar), fullSig.blockSigs (r.rowIdx p.1) (r.colIdx p.2) =
      (k : ZMod (P.G₀.order d)) •
        H (encodeBlockMsg (r.i₁ + aStar.1) (r.j₁ + bStar.1) (cropped aStar bStar)) := by
  dsimp only
  rw [verifyPairingWithOracle_eq_true_iff] at hver
  have hsum_eq :
      P.pair d aggSig (P.G₁.generator d) =
        P.pair d ((k : ZMod (P.G₀.order d)) •
          ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
            H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)))
          (P.G₁.generator d) := by
    rw [hver]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  have hagg :
      aggSig = (k : ZMod (P.G₀.order d)) •
        ∑ p : Fin r.croppedHeight × Fin r.croppedWidth,
          H (encodeBlockMsg (r.i₁ + p.1.1) (r.j₁ + p.2.1) (cropped p.1 p.2)) := by
    have hinj := P.pair_right_generator_injective d hsum_eq
    rwa [← Fintype.sum_prod_type'] at hinj
  rw [hagg, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (aStar, bStar))]
  have hother :
      ∑ p ∈ (Finset.univ : Finset (Fin r.croppedHeight × Fin r.croppedWidth)).erase (aStar, bStar),
        (k : ZMod (P.G₀.order d)) •
          H (encodeBlockMsg (r.i₁ + p.1.1) (r.j₁ + p.2.1) (cropped p.1 p.2)) =
      ∑ p ∈ (Finset.univ : Finset (Fin r.croppedHeight × Fin r.croppedWidth)).erase (aStar, bStar),
        (signWithOracle P d H k headerSig img).blockSigs (r.rowIdx p.1) (r.colIdx p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p ≠ (aStar, bStar) := (Finset.mem_erase.mp hp).1
    simp only [signWithOracle_blockSigs, r.rowIdx_oneBased, r.colIdx_oneBased,
      hagree p.1 p.2 hne, cropMatrix_apply]
  rw [hother, add_sub_cancel_right]

end RealGamePredicates

section RealGame

variable (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
variable {BasePK BaseSK BaseSig : Type}

/-- Stateful handler answering `.inl img` via `romSign` (and logging `(img, pk)`) and `.inr q` via
the shared `ROMSignature.oracle`. -/
noncomputable def realGameHandler
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK) :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (RealGameState P d) PMF (CroppableSpec P d BaseSig q)
  | .inl img => fun st => do
    let res ← (romSign P d base K img).run st.1
    return (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2))
  | .inr x => fun st => do
    let res ← (ROMSignature.oracle (P.G₀.Carrier d) x).run st.1
    return (res.1, (res.2, st.2))

/-- Execute the croppable EUF-CMA experiment and return the full `RealGameOutcome`. -/
noncomputable def runCroppableGame
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) :
    PMF (RealGameOutcome P d BasePK BaseSig) := do
  let keys ← ProbComp.eval base.keyGen
  let coins ← ProbComp.eval A.coins
  let runRes ← (OracleComp.interpret (realGameHandler P d base keys.2)
    (A.forge keys.1 coins)).run ([], [])
  let cand := runRes.1
  let verRes ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (romVerify P d base.verify keys.1 cand.rect cand.cropped cand.sig)).run runRes.2.1
  return {
    pk := keys.1
    cand := cand
    cache := verRes.2
    signed := runRes.2.2
    verified := verRes.1
  }

/-- Signing step law for `realGameHandler`. -/
theorem realGameHandler_inl
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (img : ImageGrid (List Bool)) (st : RealGameState P d) :
    (realGameHandler P d base K (.inl img)).run st =
      ((romSign P d base K img).run st.1).bind fun res =>
        PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2)) := by
  rfl

/-- Random-oracle step law for `realGameHandler`. -/
theorem realGameHandler_inr
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (x : List Bool) (st : RealGameState P d) :
    (realGameHandler P d base K (.inr x)).run st =
      ((ROMSignature.oracle (P.G₀.Carrier d) x).run st.1).bind fun res =>
        PMF.pure (res.1, (res.2, st.2)) := by
  rfl

/-- Mapping a function over `runCroppableGame` expands cleanly into its staged bind law. -/
theorem runCroppableGame_map {α : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig)
    (f : RealGameOutcome P d BasePK BaseSig → α) :
    (runCroppableGame P d base A).map f =
      (ProbComp.eval base.keyGen).bind fun keys =>
        (ProbComp.eval A.coins).bind fun coins =>
          ((OracleComp.interpret (realGameHandler P d base keys.2)
            (A.forge keys.1 coins)).run ([], [])).bind fun runRes =>
            ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
              (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
                runRes.1.sig)).run runRes.2.1).bind fun verRes =>
              PMF.pure (f ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩) := by
  simp only [runCroppableGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]

/-- Support characterization of `runCroppableGame`. -/
theorem mem_support_runCroppableGame_iff
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (out : RealGameOutcome P d BasePK BaseSig) :
    out ∈ (runCroppableGame P d base A).support ↔
      ∃ keys ∈ (ProbComp.eval base.keyGen).support,
        ∃ coins ∈ (ProbComp.eval A.coins).support,
          ∃ runRes ∈ ((OracleComp.interpret (realGameHandler P d base keys.2)
            (A.forge keys.1 coins)).run ([], [])).support,
            ∃ verRes ∈ ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
              (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
                runRes.1.sig)).run runRes.2.1).support,
              out = ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩ := by
  simp only [runCroppableGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]

/-- **The adaptive croppable EUF-CMA game in the random-oracle model** (`main.tex:39, 76, 240`):
draw base keys `(PK, K)`, run `A` with adaptive image-signing and random-oracle access, verify `A`'s
cropped signature, and accept iff verification succeeds and the cropped image is not a valid crop of
any queried image. -/
noncomputable def croppableEufCmaGame
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) : Game :=
  (runCroppableGame P d base A).map (croppableWinPred P d)

/-- Union bound splitting `croppableEufCmaGame` into E1 + E_coll + E2_nocoll. -/
theorem succProbability_croppableEufCmaGame_le_sum_events
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) :
    Game.succProbability (croppableEufCmaGame P d base A) ≤
      Game.succProbability ((runCroppableGame P d base A).map (headerForgeryPred P d)) +
      Game.succProbability ((runCroppableGame P d base A).map (ephemeralCollisionPred P d)) +
      Game.succProbability ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) := by
  have hmap {f : RealGameOutcome P d BasePK BaseSig → Bool} :
      (runCroppableGame P d base A).map f =
        (runCroppableGame P d base A).bind fun out => PMF.pure (f out) := rfl
  have h1 : Game.succProbability (croppableEufCmaGame P d base A) ≤
      Game.succProbability ((runCroppableGame P d base A).map (headerForgeryPred P d)) +
      Game.succProbability ((runCroppableGame P d base A).map fun out =>
        ephemeralCollisionPred P d out || freshBlockForgeryPred P d out) := by
    unfold croppableEufCmaGame
    rw [hmap, hmap, hmap]
    refine Game.succProbability_bind_pure_le_add _ fun out _ hwin => ?_
    rcases croppableWinPred_le_three_events P d out hwin with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
  have h2 : Game.succProbability ((runCroppableGame P d base A).map fun out =>
        ephemeralCollisionPred P d out || freshBlockForgeryPred P d out) ≤
      Game.succProbability ((runCroppableGame P d base A).map (ephemeralCollisionPred P d)) +
      Game.succProbability ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) := by
    rw [hmap, hmap, hmap]
    refine Game.succProbability_bind_pure_le_add _ fun out _ hor => ?_
    exact Bool.or_eq_true_iff.mp hor
  calc Game.succProbability (croppableEufCmaGame P d base A)
      ≤ _ := h1
    _ ≤ _ := add_le_add le_rfl h2
    _ = _ := by rw [add_assoc]

/-! ### Component 1: Reduction of header forgeries (Event E1) to base-signature EUF-CMA -/

/-- Lazily sampled random oracle realized inside `ProbComp` (using `ProbComp.uniform`). -/
private noncomputable def probCompOracle (q : List Bool) :
    StateT (List (List Bool × P.G₀.Carrier d)) ProbComp (P.G₀.Carrier d) :=
  fun cache =>
    match cache.lookup q with
    | some h => pure (h, cache)
    | none => do
      let h ← ProbComp.uniform (P.G₀.Carrier d)
      return (h, (q, h) :: cache)

private theorem eval_probCompOracle (q : List Bool) (cache : List (List Bool × P.G₀.Carrier d)) :
    ProbComp.eval ((probCompOracle P d q).run cache) =
      (ROMSignature.oracle (P.G₀.Carrier d) q).run cache := by
  have hcongr := list_lookup_listBool_beq_eq q cache
  change ProbComp.eval (match cache.lookup q with
    | some h => pure (h, cache)
    | none => do
      let h ← ProbComp.uniform (P.G₀.Carrier d)
      return (h, (q, h) :: cache)) =
    (ROMSignature.oracle (P.G₀.Carrier d) q).run cache
  cases hq : cache.lookup q with
  | some h =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = some h := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_some hq', ProbComp.eval_pure]
  | none =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = none := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_none hq']
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

private theorem eval_interpret_probCompOracle {α : Type}
    (prog : OracleComp (fun _ : List Bool => P.G₀.Carrier d) α)
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ProbComp.eval ((OracleComp.interpret (probCompOracle P d) prog).run cache) =
      (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d)) prog).run cache := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
    change ProbComp.eval ((OracleComp.interpret (probCompOracle P d)
      (OracleComp.query q >>= cont)).run cache) =
      (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
        (OracleComp.query q >>= cont)).run cache
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      ProbComp.eval_bind, eval_probCompOracle, PMF.monad_bind_eq_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cache₁⟩ _ => ih h cache₁

/-- Explicit `Cslib.Crypto.Signature.Forger` reducing Event E1 (header forgery in the croppable
EUF-CMA game) to `base.eufCmaExperiment`: simulates ephemeral keys and the lazy random oracle
locally, querying the base signing oracle once per image signing query on `w | h | pk`, and outputs
`(w* | h* | pk*, S'*)`. -/
noncomputable def baseSignatureForger
    (A : CroppableForger P d BasePK BaseSig) :
    Cslib.Crypto.Signature.Forger BasePK (List Bool) BaseSig :=
  fun PK => do
    let coins ← ProbOracleComp.sample A.coins
    let res ← (OracleComp.interpret (m := StateT (List (List Bool × P.G₀.Carrier d))
        (ProbOracleComp (fun _ : List Bool => BaseSig)))
      (fun q => match q with
        | .inl img => fun cache => do
          let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (P.G₀.order d))ˣ)
          let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
          let sPrime ← ProbOracleComp.query (spec := fun _ : List Bool => BaseSig)
            (encodeHeaderMsg img.width img.height (P.G₁.encode d pk))
          let signed ← ProbOracleComp.sample
            ((OracleComp.interpret (probCompOracle P d)
              (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run cache)
          return signed
        | .inr x => fun cache =>
          ProbOracleComp.sample ((probCompOracle P d x).run cache))
      (A.forge PK coins)).run []
    return (candidateHeaderMsg P d res.1, res.1.sig.headerSig)

private noncomputable def baseForgerHandler :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (List (List Bool × P.G₀.Carrier d))
        (ProbOracleComp (fun _ : List Bool => BaseSig)) (CroppableSpec P d BaseSig q)
  | .inl img => fun c => do
    let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (P.G₀.order d))ˣ)
    let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
    let sPrime ← ProbOracleComp.query (spec := fun _ : List Bool => BaseSig)
      (encodeHeaderMsg img.width img.height (P.G₁.encode d pk))
    let signed ← ProbOracleComp.sample
      ((OracleComp.interpret (probCompOracle P d)
        (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run c)
    return signed
  | .inr x => fun c => ProbOracleComp.sample ((probCompOracle P d x).run c)

private theorem eval_run_logOracle_ofSign [Inhabited BaseSig]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (K : BaseSK) (m : List Bool) (log : List (List Bool × BaseSig)) :
    ProbComp.eval ((ProbOracleComp.logOracle (Signer.ofSign base.sign K) m).run log) =
      (ProbComp.eval (base.sign K m)).bind fun s => PMF.pure (s, log ++ [(m, s)]) := by
  simp only [ProbOracleComp.logOracle, Signer.ofSign_apply, StateT.run, ProbComp.eval_map]
  rfl

private theorem run_baseForger_eq [Inhabited BaseSig]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (K : BaseSK) {α : Type}
    (prog : OracleComp (CroppableSpec P d BaseSig) α)
    (cache : List (List Bool × P.G₀.Carrier d))
    (log : List (List Bool × BaseSig))
    (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d))
    (hlog : (log.map Prod.fst).reverse = signedHeaderMsgs P d signed) :
    (ProbComp.eval ((ProbOracleComp.runState
      ((OracleComp.interpret (baseForgerHandler P d) prog).run cache)
      (ProbOracleComp.logOracle ((Signer.ofSign base.sign) K))).run log)).map
        (fun ((a, c'), log') => (a, c', (log'.map Prod.fst).reverse)) =
    ((OracleComp.interpret (realGameHandler P d base K) prog).run (cache, signed)).map
      (fun (a, (c', s')) => (a, c', signedHeaderMsgs P d s')) := by
  induction prog using OracleComp.induction generalizing cache log signed with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runState_pure,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, PMF.pure_map, hlog]
  | query_bind q cont ih =>
    change (ProbComp.eval ((ProbOracleComp.runState
      ((OracleComp.interpret (baseForgerHandler P d)
        (OracleComp.query q >>= cont)).run cache)
      (ProbOracleComp.logOracle ((Signer.ofSign base.sign) K))).run log)).map
        (fun ((a, c'), log') => (a, c', (log'.map Prod.fst).reverse)) =
      ((OracleComp.interpret (realGameHandler P d base K)
        (OracleComp.query q >>= cont)).run (cache, signed)).map
        (fun (a, (c', s')) => (a, c', signedHeaderMsgs P d s'))
    cases q with
    | inl img =>
      have hstep : (baseForgerHandler P d (.inl img)).run cache = (do
          let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (P.G₀.order d))ˣ)
          let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
          let sPrime ← ProbOracleComp.query (spec := fun _ : List Bool => BaseSig)
            (encodeHeaderMsg img.width img.height (P.G₁.encode d pk))
          let signed ← ProbOracleComp.sample
            ((OracleComp.interpret (probCompOracle P d)
              (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run cache)
          return signed) := rfl
      have hrstep : (realGameHandler P d base K (.inl img)).run (cache, signed) =
          ((romSign P d base K img).run cache).bind fun res =>
            PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed)) := rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        hstep, hrstep, romSign_run, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, eval_run_logOracle_ofSign, eval_interpret_probCompOracle,
        PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun sPrime _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun res hfull => ?_
      obtain ⟨hpk, _, _, _, _, _⟩ := mem_support_romSignBlocks P d
        (ROMSignature.oracle (P.G₀.Carrier d)) (fun c q => c.lookup q)
        (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
        (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
        (k : ZMod (P.G₀.order d)) sPrime img.blocks hfull
      have hlog' :
          ((log ++ [(encodeHeaderMsg img.width img.height
            (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d)), sPrime)]).map
              Prod.fst).reverse =
          signedHeaderMsgs P d ((img, res.1.ephemeralPk) :: signed) := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          signedHeaderMsgs, hpk, hlog]
      exact ih res.1 res.2
        (log ++ [(encodeHeaderMsg img.width img.height
          (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d)), sPrime)])
        ((img, res.1.ephemeralPk) :: signed) hlog'
    | inr x =>
      have hstep : (baseForgerHandler P d (BaseSig := BaseSig) (.inr x)).run cache =
          ProbOracleComp.sample ((probCompOracle P d x).run cache) := rfl
      have hrstep : (realGameHandler P d base K (.inr x)).run (cache, signed) =
          ((ROMSignature.oracle (P.G₀.Carrier d) x).run cache).bind fun res =>
            PMF.pure (res.1, (res.2, signed)) := rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        hstep, hrstep, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure, eval_probCompOracle,
        PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2 log signed hlog

/-- **Component 1 (Header-forgery reduction to base-signature EUF-CMA)**: the probability of Event
E1 in `croppableEufCmaGame` is bounded above by the EUF-CMA success probability of
`baseSignatureForger A` against `base`. -/
theorem succProbability_headerForgery_le [Inhabited BaseSig]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) :
    Game.succProbability ((runCroppableGame P d base A).map (headerForgeryPred P d)) ≤
      (base.eufCmaExperiment (baseSignatureForger P d A)).succProbability := by
  apply Game.succProbability_mono
  change ((runCroppableGame P d base A).map (headerForgeryPred P d)) true ≤
    (ProbComp.eval (base.eufCmaExperiment (baseSignatureForger P d A))) true
  rw [Cslib.Crypto.Signature.Scheme.eufCmaExperiment, Cslib.Crypto.eval_forgeExperiment_eq]
  have hforger_eq : ∀ PK,
      baseSignatureForger P d A PK = do
        let coins ← ProbOracleComp.sample A.coins
        let res ← (OracleComp.interpret (baseForgerHandler P d) (A.forge PK coins)).run []
        return (candidateHeaderMsg P d res.1, res.1.sig.headerSig) := fun _ => rfl
  simp only [runCroppableGame, hforger_eq, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun keys => mul_le_mul_right ?_ _
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
    PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun coins => mul_le_mul_right ?_ _
  have hcouple := run_baseForger_eq P d base keys.2 (A.forge keys.1 coins) [] [] [] rfl
  let g : (CroppedForgeryCandidate P d BaseSig ×
      List (List Bool × P.G₀.Carrier d) × List (List Bool)) → Bool :=
    fun (cand, _, hdrs) =>
      base.verify keys.1 (candidateHeaderMsg P d cand) cand.sig.headerSig &&
        !hdrs.contains (candidateHeaderMsg P d cand)
  have hbase_eq :
      (ProbComp.eval ((ProbOracleComp.runState
        ((OracleComp.interpret (baseForgerHandler P d) (A.forge keys.1 coins)).run [])
        (ProbOracleComp.logOracle ((Signer.ofSign base.sign) keys.2))).run [])).bind
        (fun x => PMF.pure
          (base.verify keys.1 (candidateHeaderMsg P d x.1.1) x.1.1.sig.headerSig &&
            freshMessage (candidateHeaderMsg P d x.1.1) x.1.1.sig.headerSig x.2)) =
      (((OracleComp.interpret (realGameHandler P d base keys.2)
          (A.forge keys.1 coins)).run ([], [])).map
            (fun (a, (c', s')) => (a, c', signedHeaderMsgs P d s'))).map g := by
    rw [← hcouple, PMF.map_comp, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    simp only [Function.comp_apply]
    congr 1
    simp only [g]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [freshMessage]
  rw [hbase_eq, PMF.map_comp, PMF.map_apply_true, PMF.bind_apply]
  refine tsum_le_tsum fun runRes => mul_le_mul_right ?_ _
  by_cases hg : g (runRes.1, runRes.2.1, signedHeaderMsgs P d runRes.2.2) = true
  · simp only [Function.comp_apply, hg, ↓reduceIte]
    exact PMF.coe_le_one _ true
  · simp only [Function.comp_apply, hg, Bool.false_eq_true, ↓reduceIte, nonpos_iff_eq_zero]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro verRes
    by_cases hsupp : verRes ∈ ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
        (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
          runRes.1.sig)).run runRes.2.1).support
    · obtain ⟨_, _, _, hres⟩ := mem_support_romVerify P d
        (ROMSignature.oracle (P.G₀.Carrier d)) (fun c q => c.lookup q)
        (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
        (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
        base.verify keys.1 runRes.1.rect runRes.1.cropped runRes.1.sig hsupp
      have hfalse : headerForgeryPred P d
          ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩ = false := by
        by_contra htrue
        have htrue' : headerForgeryPred P d
            ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩ = true := by
          cases h : headerForgeryPred P d
            ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩ <;> simp_all
        simp only [headerForgeryPred, croppableWinPred, hres, Bool.and_eq_true] at htrue'
        have hgt : g (runRes.1, runRes.2.1, signedHeaderMsgs P d runRes.2.2) = true := by
          simp only [g, candidateHeaderMsg, Bool.and_eq_true]
          exact ⟨htrue'.1.1.1, htrue'.2⟩
        exact hg hgt
      simp [hfalse]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]

/-! ### Component 2: Ephemeral-key birthday collision bound (`Qs.choose 2 / (r - 1)`) -/

private theorem card_units_zmod (q : ℕ) [Fact q.Prime] :
    Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

private theorem toOuterMeasure_uniformOfFintype_eq {α : Type*} [Fintype α] [Nonempty α]
    (S : Set α) [DecidablePred (· ∈ S)] :
    (PMF.uniformOfFintype α).toOuterMeasure S =
      (S.toFinset.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum :
      (∑ x : α, S.indicator (PMF.uniformOfFintype α) x) =
      ∑ x ∈ S.toFinset, (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ S.toFinset)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [Set.indicator, Set.mem_toFinset.mp hx, PMF.uniformOfFintype_apply]
    · intro x _ hx
      simp [Set.indicator, show x ∉ S from fun h => hx (Set.mem_toFinset.mpr h)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- **Component 2 (Ephemeral-key birthday collision bound)**: if `A` makes at most `Qs`
image-signing queries, the probability that any two signing queries draw the same ephemeral public
key `pk = k • P₂` (`k ∈ (ℤ_r)ˣ`) is at most `Qs.choose 2 / (r - 1)`. -/
theorem succProbability_ephemeralCollision_le
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) :
    (Game.succProbability ((runCroppableGame P d base A).map (ephemeralCollisionPred P d)) : ℝ) ≤
      (Qs.choose 2 : ℝ) / ((P.G₀.order d - 1 : ℕ) : ℝ) := by
  have hprime : (P.G₀.order d).Prime := P.G₀.prime_order d
  have hcard : Fintype.card (ZMod (P.G₀.order d))ˣ = P.G₀.order d - 1 :=
    card_units_zmod (P.G₀.order d)
  have hrpos : 0 < P.G₀.order d - 1 := by have := hprime.two_le; omega
  have hmain_enn :
      ((runCroppableGame P d base A).map (ephemeralCollisionPred P d)) true ≤
        (Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hstep_run : ∀ (keys : BasePK × BaseSK) (coins : A.Coins),
        (((OracleComp.interpret (realGameHandler P d base keys.2)
            (A.forge keys.1 coins)).run ([], [])).bind fun runRes =>
          ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
            (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
              runRes.1.sig)).run runRes.2.1).bind fun verRes =>
            PMF.pure (ephemeralCollisionPred P d
              ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩)) true ≤
        (Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro keys coins
      have hbad :
          (((OracleComp.interpret (realGameHandler P d base keys.2)
              (A.forge keys.1 coins)).run ([], [])).toOuterMeasure
            {x | ¬(x.2.2.map Prod.snd).Nodup}) ≤
          (Qs * 0 + Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        refine OracleComp.toOuterMeasure_bad_choose_two_of_isCostBounded
          (handler := realGameHandler P d base keys.2)
          (bad := fun st : RealGameState P d => ¬(st.2.map Prod.snd).Nodup)
          imageSignCost (fun st => st.2.length) ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹
          ?_ ?_ (hA.signBound keys.1 coins) (by simp)
        · intro q st hgood
          cases q with
          | inr x =>
            rw [PMF.toOuterMeasure_apply]
            have hzero :
                (∑' res, ({y : P.G₀.Carrier d × RealGameState P d |
                  ¬(y.2.2.map Prod.snd).Nodup}).indicator
                  (realGameHandler P d base keys.2 (.inr x) st) res) = 0 := by
              rw [tsum_eq_zero_iff]
              intro res
              by_cases hmem : res ∈ (realGameHandler P d base keys.2 (.inr x) st).support
              · simp only [realGameHandler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
                  PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
                obtain ⟨r, _, rfl⟩ := hmem
                have hnd : (st.2.map Prod.snd).Nodup := not_not.mp hgood
                simp [Set.indicator, hnd]
              · rw [PMF.mem_support_iff, not_not] at hmem
                simp [Set.indicator, hmem]
            rw [hzero]
            exact bot_le
          | inl img =>
            simp only [imageSignCost, one_mul, Nat.choose_eq_zero_of_lt Nat.one_lt_two, add_zero]
            rw [PMF.toOuterMeasure_apply]
            have hnodup : (st.2.map Prod.snd).Nodup := not_not.mp hgood
            have hle_sum :
                (∑' x, ({x : FullSignature P d BaseSig img.height img.width ×
                    RealGameState P d | ¬(x.2.2.map Prod.snd).Nodup}).indicator
                  (realGameHandler P d base keys.2 (.inl img) st) x) ≤
                ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).toOuterMeasure
                  {k | (k : ZMod (P.G₀.order d)) • P.G₁.generator d ∈
                    st.2.map Prod.snd}) := by
              rw [PMF.toOuterMeasure_apply]
              have hrewrite :
                  (∑' x, ({x : FullSignature P d BaseSig img.height img.width ×
                      RealGameState P d | ¬(x.2.2.map Prod.snd).Nodup}).indicator
                    (realGameHandler P d base keys.2 (.inl img) st) x) =
                  (((realGameHandler P d base keys.2 (.inl img) st).map
                    (fun x => decide (¬(x.2.2.map Prod.snd).Nodup))) true) := by
                rw [PMF.map_apply_true]
                refine tsum_congr fun x => ?_
                by_cases hx : ¬(x.2.2.map Prod.snd).Nodup <;> simp [Set.indicator, hx]
              rw [hrewrite]
              have hbind_eq :
                  ((realGameHandler P d base keys.2 (.inl img) st).map
                    (fun x => decide (¬(x.2.2.map Prod.snd).Nodup))) true ≤
                  ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
                    (fun k : (ZMod (P.G₀.order d))ˣ =>
                      decide ((k : ZMod (P.G₀.order d)) • P.G₁.generator d ∈
                        st.2.map Prod.snd))) true := by
                simp only [realGameHandler, romSign_run, PMF.monad_bind_eq_bind,
                  PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
                rw [PMF.bind_apply,
                  PMF.map_apply_true (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)]
                refine tsum_le_tsum fun k => mul_le_mul_right ?_ _
                by_cases hk : (k : ZMod (P.G₀.order d)) • P.G₁.generator d ∈ st.2.map Prod.snd
                · simp only [hk, decide_true, ↓reduceIte]
                  exact PMF.coe_le_one _ true
                · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte,
                    nonpos_iff_eq_zero]
                  rw [PMF.bind_apply, tsum_eq_zero_iff]
                  intro sPrime
                  by_cases hs : sPrime ∈ (ProbComp.eval (base.sign keys.2
                    (encodeHeaderMsg img.width img.height
                      (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d))))).support
                  · rw [mul_eq_zero]
                    right
                    rw [PMF.bind_apply, tsum_eq_zero_iff]
                    intro res
                    by_cases hres : res ∈ ((OracleComp.interpret
                      (ROMSignature.oracle (P.G₀.Carrier d))
                      (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run
                        st.1).support
                    · obtain ⟨hpk, _, _, _, _, _⟩ := mem_support_romSignBlocks P d
                        (ROMSignature.oracle (P.G₀.Carrier d)) (fun c q => c.lookup q)
                        (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
                        (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
                        (k : ZMod (P.G₀.order d)) sPrime img.blocks hres
                      have hnd : (((img, res.1.ephemeralPk) :: st.2).map Prod.snd).Nodup := by
                        rw [List.map_cons, List.nodup_cons, hpk]
                        exact ⟨hk, hnodup⟩
                      simp only [hnd, not_true_eq_false, decide_false, PMF.pure_apply,
                        Bool.true_eq_false, ↓reduceIte, mul_zero]
                    · rw [PMF.mem_support_iff, not_not] at hres
                      simp [hres]
                  · rw [PMF.mem_support_iff, not_not] at hs
                    simp [hs]
              refine hbind_eq.trans_eq ?_
              rw [PMF.map_apply_true (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)]
              refine tsum_congr fun k => ?_
              by_cases hk : (k : ZMod (P.G₀.order d)) • P.G₁.generator d ∈ st.2.map Prod.snd <;>
                simp [Set.indicator, hk]
            refine hle_sum.trans ?_
            classical
            rw [toOuterMeasure_uniformOfFintype_eq, hcard]
            have hcard_le :
                ({k : (ZMod (P.G₀.order d))ˣ |
                  (k : ZMod (P.G₀.order d)) • P.G₁.generator d ∈ st.2.map Prod.snd}.toFinset.card)
                  ≤ st.2.length := by
              let f : (ZMod (P.G₀.order d))ˣ → P.G₁.Carrier d :=
                fun k => (k : ZMod (P.G₀.order d)) • P.G₁.generator d
              have hf : Function.Injective f := fun k₁ k₂ heq =>
                Units.ext (P.G₁.toFamily.smul_generator_injective d heq)
              calc ({k : (ZMod (P.G₀.order d))ˣ | f k ∈ st.2.map Prod.snd}.toFinset.card)
                  = (({k : (ZMod (P.G₀.order d))ˣ | f k ∈ st.2.map Prod.snd}.toFinset).image
                      f).card := (Finset.card_image_of_injective _ hf).symm
                _ ≤ (st.2.map Prod.snd).toFinset.card := by
                    refine Finset.card_le_card fun y hy => ?_
                    simp only [Finset.mem_image, Set.mem_toFinset, Set.mem_ofPred_eq,
                      List.mem_toFinset] at hy ⊢
                    obtain ⟨k, hk, rfl⟩ := hy
                    exact hk
                _ ≤ (st.2.map Prod.snd).length := List.toFinset_card_le _
                _ = st.2.length := List.length_map _
            exact mul_le_mul_left (Nat.cast_le.mpr hcard_le) _
        · intro q st _ res hres _
          cases q with
          | inl img =>
            simp only [realGameHandler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
            obtain ⟨r, _, rfl⟩ := hres
            simp [imageSignCost]
          | inr x =>
            simp only [realGameHandler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
            obtain ⟨r, _, rfl⟩ := hres
            simp [imageSignCost]
      simp only [mul_zero, zero_add] at hbad
      refine le_trans ?_ hbad
      rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
      refine tsum_le_tsum fun runRes => ?_
      by_cases hcoll : ¬(runRes.2.2.map Prod.snd).Nodup
      · rw [Set.indicator_of_mem hcoll]
        exact mul_le_of_le_one_right' (PMF.coe_le_one _ true)
      · rw [Set.indicator_of_notMem hcoll, nonpos_iff_eq_zero]
        have hnd : (runRes.2.2.map Prod.snd).Nodup := not_not.mp hcoll
        rw [mul_eq_zero]; right
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro verRes
        simp [ephemeralCollisionPred, hnd]
    unfold runCroppableGame
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_apply]
    calc (∑' keys, ProbComp.eval base.keyGen keys *
            ((ProbComp.eval A.coins).bind fun coins =>
              ((OracleComp.interpret (realGameHandler P d base keys.2)
                (A.forge keys.1 coins)).run ([], [])).bind fun runRes =>
                ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
                  (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
                    runRes.1.sig)).run runRes.2.1).bind fun verRes =>
                  PMF.pure (ephemeralCollisionPred P d
                    ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩)) true)
        ≤ ∑' keys, ProbComp.eval base.keyGen keys *
            ((Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          refine tsum_le_tsum fun keys => mul_le_mul_right ?_ _
          rw [PMF.bind_apply]
          calc (∑' coins, ProbComp.eval A.coins coins * _)
              ≤ ∑' coins, ProbComp.eval A.coins coins *
                  ((Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) :=
                tsum_le_tsum fun coins => mul_le_mul_right (hstep_run keys coins) _
            _ = (Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = (Qs.choose 2 : ℕ) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, div_eq_mul_inv]
  have hne : ((Qs.choose 2 : ℕ) : ℝ≥0∞) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hrpos.ne'))
  have hreal := ENNReal.toReal_mono hne hmain_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    at hreal

end RealGame

end Papers.arxiv_2512_01845
