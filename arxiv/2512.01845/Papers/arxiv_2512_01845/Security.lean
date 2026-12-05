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

public import Papers.arxiv_2512_01845.CoCDHSim
public import Papers.arxiv_2512_01845.Correctness
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Co-CDH Reduction and Full EUF-CMA Security of Croppable BLS Signatures

Completes the security proof in the random-oracle model for Perazzo et al., *"JPEGs Just Got
Snipped: Croppable Signatures Against Deepfake Images"* (`arXiv:2512.01845`, Section 3
`sec:proposed_method`, `main.tex:39, 76, 200-206, 240-241`):

- **Component 3 (`coCdhReduction`, `succProbability_freshBlockForgery_le`)**: any `CallBounded`
  forger winning on Event E2_nocoll (a fresh cropped forgery under an honestly authenticated
  ephemeral key with no ephemeral-key collision) yields an explicit solver against the co-CDH
  problem `coCdhAdvantage` in `(G₁, G₂)` with concrete tightness loss `(r / (r - 1)) * Qs *
  (Qrun + Bout)`.
- **Combined concrete EUF-CMA bound (`succProbability_croppableEufCmaGame_le`)**: combines
  Component 1 (`succProbability_headerForgery_le`), Component 2
  (`succProbability_ephemeralCollision_le`), and Component 3 into a single concrete upper bound on
  `Game.succProbability (croppableEufCmaGame P d base A)`.
- **Symmetric-pairing CDH corollary (`cdhReduction`,
  `succProbability_croppableEufCmaGame_le_cdh`)**:
  when `P.G₁ = P.G₀.self` (Type-1 symmetric pairing, `main.tex:149, 240`), `coCdhAdvantage`
  specializes identically to `cdhAdvantage` via `coCdhExperiment_self`.
- **Asymptotic EUF-CMA security (`negligible_croppableEufCmaGame`)**: when the base-signature
  EUF-CMA advantage, co-CDH advantage, and `(r n - 1)⁻¹` are `Negligible` and `Qs, Qrun, Bout` are
  `PolynomiallyBounded`, the croppable EUF-CMA success probability is `Negligible`.
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

section ReductionCore

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
variable {BasePK BaseSK BaseSig : Type}

/-! ### Deterministic target indices, `coCdhReduction`, `cdhReduction`, and key extraction -/

/-- Chronological index (in `out.signed.reverse`) of the first signing query whose header matches
`candidateHeaderMsg out.cand`. -/
private def matchIdx (out : RealGameOutcome P d BasePK BaseSig) : ℕ :=
  out.signed.reverse.findIdx fun entry =>
    encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2) ==
      candidateHeaderMsg P d out.cand

/-- First cropped block message of `out.cand` that does not belong to the matching signed image
at chronological index `matchIdx out`. -/
private def unqueriedBlockMsg (out : RealGameOutcome P d BasePK BaseSig) : Option (List Bool) :=
  match out.signed.reverse[matchIdx P d out]? with
  | none => none
  | some entry =>
    (croppedBlockMessages out.cand.rect out.cand.cropped).find? fun m =>
      !(imageBlockMessages entry.1.blocks).contains m

/-- First-query hash index of `unqueriedBlockMsg out` inside `out.cache`. -/
private def targetHashIdx (out : RealGameOutcome P d BasePK BaseSig) : Option ℕ :=
  (unqueriedBlockMsg P d out).bind (firstIdx out.cache)

/-- Refinement of Event E2_nocoll pinned to target signing index `lStar` and target hash index
`jStar`. -/
private def goodForPred (lStar jStar : ℕ) (out : RealGameOutcome P d BasePK BaseSig) : Bool :=
  freshBlockForgeryPred P d out &&
    decide (matchIdx P d out = lStar) &&
    decide (targetHashIdx P d out = some jStar)

/-- Fixed-`(lStar, jStar)` Co-CDH reduction solver. -/
private noncomputable def coCdhReductionWith
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (lStar jStar : ℕ)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    ProbComp (P.G₀.Carrier d) := do
  let keys ← base.keyGen
  let coins ← A.coins
  let runRes ← (OracleComp.interpret
    (realCoCdhHandlerProb P d base keys.2 u₀ u₁ v₀ lStar jStar)
    (A.forge keys.1 coins)).run ([], [], false)
  let cand := runRes.1
  let verRes ← (OracleComp.interpret (simOracleProb P d v₀ jStar)
    (romHashCropped P d cand.rect cand.cropped)).run runRes.2.1
  let ρSum : ZMod (P.G₀.order d) :=
    ∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth,
      match verRes.2.lookup (encodeBlockMsg (cand.rect.i₁ + a.1) (cand.rect.j₁ + b.1)
          (cand.cropped a b)) with
      | some (_, ρ) => ρ
      | none => 0
  return cand.sig.aggBlockSig - ρSum • u₀

/-- **Explicit Co-CDH reduction solver** for Event E2_nocoll in the croppable EUF-CMA game:
guesses uniformly `(lStar, jStar) ∈ Fin Qs × Fin QH`, embeds the challenge `(u₀, u₁, v₀)` at
signing query `lStar` and random-oracle query `jStar`, and extracts `(α * β) • P₁` from any
verifying fresh cropped forgery hitting `(lStar, jStar)`. -/
noncomputable def coCdhReduction
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (Qs QH : ℕ) :
    P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d → ProbComp (P.G₀.Carrier d) :=
  fun u₀ u₁ v₀ =>
    if hQs : 0 < Qs then
      if hQH : 0 < QH then
        have : NeZero Qs := ⟨hQs.ne'⟩
        have : NeZero QH := ⟨hQH.ne'⟩
        do
          let lStar ← ProbComp.uniform (Fin Qs)
          let jStar ← ProbComp.uniform (Fin QH)
          coCdhReductionWith P d base A lStar.1 jStar.1 u₀ u₁ v₀
      else pure 0
    else pure 0

/-- Explicit CDH solver obtained from `coCdhReduction` on a symmetric pairing (`P.G₁ = P.G₀.self`,
`main.tex:149, 240`). -/
noncomputable def cdhReduction (hSym : P.G₁ = P.G₀.self)
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (Qs QH : ℕ) :
    P.G₀.Carrier d → P.G₀.Carrier d → ProbComp (P.G₀.Carrier d) :=
  fun u v =>
    coCdhReduction P d base A Qs QH u (cast (congrArg (fun C => C.Carrier d) hSym.symm) u) v

/-- On a symmetric pairing (`P.G₁ = P.G₀.self`), `coCdhAdvantage` of `coCdhReduction` equals
`cdhAdvantage` of `cdhReduction` (`coCdhExperiment_self`). -/
theorem coCdhAdvantage_coCdhReduction_eq_cdhAdvantage (hSym : P.G₁ = P.G₀.self)
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (Qs QH : ℕ) :
    coCdhAdvantage (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (coCdhReduction P d base A Qs QH) =
    cdhAdvantage (P.G₀.order d) (P.G₀.generator d)
      (cdhReduction P d hSym base A Qs QH) := by
  rcases P with ⟨G₀, G₁, GT, pair, pair_gen, pairEncoded, pairEncoded_encode, hpoly⟩
  dsimp only at hSym
  subst hSym
  rfl

/-- Key extraction lemma: when `goodForPred lStar jStar` holds on the projected ideal trace
`(keys, runRes, verRes)`, `runRes.2.2.2 = false` (no abort) and the extraction formula recovers
`(α * β) • P₁`. -/
private theorem extract_coCdh_of_goodFor
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (keys : BasePK × BaseSK) (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d))
    (lStar jStar : ℕ) (cand : CroppedForgeryCandidate P d BaseSig)
    (st₁ : SimState P d)
    (hinv : SimInv P d lStar jStar ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) st₁)
    (verRes : Matrix (Fin cand.rect.croppedHeight) (Fin cand.rect.croppedWidth) (P.G₀.Carrier d) ×
      SimTable P d)
    (hver : verRes ∈ ((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
      (romHashCropped P d cand.rect cand.cropped)).run st₁.1).support)
    (hgood : goodForPred P d lStar jStar
      { pk := keys.1
        cand := cand
        cache := projTable P d (β • P.G₀.generator d) jStar verRes.2
        signed := st₁.2.1
        verified := base.verify keys.1 (candidateHeaderMsg P d cand) cand.sig.headerSig &&
          decide (P.pair d cand.sig.aggBlockSig (P.G₁.generator d) =
            ∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth,
              P.pair d (verRes.1 a b) cand.sig.ephemeralPk) } = true) :
    st₁.2.2 = false ∧
    cand.sig.aggBlockSig -
      (∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth,
        match verRes.2.lookup (encodeBlockMsg (cand.rect.i₁ + a.1) (cand.rect.j₁ + b.1)
            (cand.cropped a b)) with
        | some (_, ρ) => ρ
        | none => 0) • ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) =
      ((α : ZMod (P.G₀.order d)) * β) • P.G₀.generator d := by
  obtain ⟨hwf₁, hpkAt, habInv⟩ := (simInv_iff P d lStar jStar _ st₁).mp hinv
  have ⟨hwfStep, hpres⟩ := mem_support_interpret_simOracle P d hver
  have hwfF : TableWf verRes.2 := hwfStep hwf₁
  have hcropMem := (mem_support_romHashCropped P d
    (simOracle P d (β • P.G₀.generator d) jStar)
    (fun t q => (t.lookup q).map fun p => simEval P d (β • P.G₀.generator d) jStar p.1 p.2)
    (fun _ t _ q' _ hr hl => by
      cases hl' : t.lookup q' with
      | none => simp [hl'] at hl
      | some v =>
        obtain ⟨_, hpr, _⟩ := mem_support_simOracle P d hr
        rw [hpr q' v hl']
        simpa [hl'] using hl)
    (fun _ _ _ hr => by
      obtain ⟨_, _, idx, ρ, hl, he⟩ := mem_support_simOracle P d hr
      simp [hl, he])
    cand.rect cand.cropped hver).2
  set out : RealGameOutcome P d BasePK BaseSig :=
    { pk := keys.1
      cand := cand
      cache := projTable P d (β • P.G₀.generator d) jStar verRes.2
      signed := st₁.2.1
      verified := base.verify keys.1 (candidateHeaderMsg P d cand) cand.sig.headerSig &&
        decide (P.pair d cand.sig.aggBlockSig (P.G₁.generator d) =
          ∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth,
            P.pair d (verRes.1 a b) cand.sig.ephemeralPk) }
  have hgood' : freshBlockForgeryPred P d out = true ∧
      matchIdx P d out = lStar ∧ targetHashIdx P d out = some jStar := by
    simpa only [goodForPred, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hgood
  obtain ⟨hFreshPred, hMatchEq, hTargetEq⟩ := hgood'
  obtain ⟨hVerTrue, _, _, _⟩ := (freshBlockForgeryPred_eq_true_iff P d out).mp hFreshPred
  have hPairEq : P.pair d cand.sig.aggBlockSig (P.G₁.generator d) =
      ∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth,
        P.pair d (verRes.1 a b) cand.sig.ephemeralPk := by
    simp only [out, Bool.and_eq_true, decide_eq_true_eq] at hVerTrue
    exact hVerTrue.2
  simp only [targetHashIdx, Option.bind_eq_some_iff] at hTargetEq
  obtain ⟨mStar, hmStarEq, hFirstStar⟩ := hTargetEq
  have hmStarEq' := hmStarEq
  simp only [unqueriedBlockMsg, hMatchEq, out] at hmStarEq'
  cases hget : st₁.2.1.reverse[lStar]? with
  | none => simp [hget] at hmStarEq'
  | some entry =>
    simp only [hget] at hmStarEq'
    have hmStarIn : mStar ∈ croppedBlockMessages cand.rect cand.cropped :=
      List.mem_of_find?_eq_some hmStarEq'
    have hmStarNotIn : mStar ∉ imageBlockMessages entry.1.blocks := by
      have hp := List.find?_some hmStarEq'
      simpa [List.contains_iff_mem] using hp
    have hltLen : matchIdx P d out < st₁.2.1.reverse.length := by
      rw [hMatchEq]
      exact (List.getElem?_eq_some_iff.mp hget).1
    have hEntryEq : st₁.2.1.reverse[matchIdx P d out]'hltLen = entry := by
      have h' : st₁.2.1.reverse[lStar]? = some (st₁.2.1.reverse[matchIdx P d out]'hltLen) := by
        simpa only [hMatchEq] using List.getElem?_eq_getElem hltLen
      rw [hget] at h'
      exact Option.some.inj h'.symm
    have hHdrEq : encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2) =
        candidateHeaderMsg P d cand := by
      have hp := beq_iff_eq.mp (List.findIdx_getElem (w := hltLen))
      change encodeHeaderMsg (st₁.2.1.reverse[matchIdx P d out]'hltLen).1.width
          (st₁.2.1.reverse[matchIdx P d out]'hltLen).1.height
          (P.G₁.encode d (st₁.2.1.reverse[matchIdx P d out]'hltLen).2) =
        candidateHeaderMsg P d cand at hp
      rwa [hEntryEq] at hp
    obtain ⟨_, _, hEncPk⟩ := encodeHeaderMsg_injective hHdrEq
    have hPkEq : cand.sig.ephemeralPk = (α : ZMod (P.G₀.order d)) • P.G₁.generator d := by
      have h1 : entry.2 = cand.sig.ephemeralPk := P.G₁.encode_injective d hEncPk
      rw [← h1, hpkAt entry hget]
    obtain ⟨aStar, bStar, rfl⟩ :=
      (mem_croppedBlockMessages_iff cand.rect cand.cropped _).mp hmStarIn
    have hlookStarOpt := hcropMem aStar bStar
    cases hlookStar : verRes.2.lookup
        (encodeBlockMsg (cand.rect.i₁ + aStar.1) (cand.rect.j₁ + bStar.1)
          (cand.cropped aStar bStar)) with
    | none => simp [hlookStar] at hlookStarOpt
    | some pStar =>
      rcases pStar with ⟨idxStar, ρStar⟩
      have hIdxStarEq : idxStar = jStar := by
        have hf := firstIdx_projTable P d (v₀ := β • P.G₀.generator d) (jStar := jStar)
          hwfF hlookStar
        rw [hFirstStar] at hf
        exact Option.some.inj hf.symm
      subst hIdxStarEq
      have hNotAborted : st₁.2.2 = false := by
        by_contra hne
        have htrue : st₁.2.2 = true := by cases h : st₁.2.2 <;> simp_all
        obtain ⟨entry', hentry', m', hm', ρ', hlook'⟩ := habInv htrue
        rw [hget] at hentry'
        injection hentry' with hEE
        subst hEE
        have hlookF' := hpres m' (idxStar, ρ') hlook'
        have hmEq := TableWf.key_inj P d hwfF hlookStar hlookF'
        rw [hmEq] at hmStarNotIn
        exact hmStarNotIn hm'
      refine ⟨hNotAborted, ?_⟩
      have hAggEq : cand.sig.aggBlockSig =
          (α : ZMod (P.G₀.order d)) •
            ∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth, verRes.1 a b := by
        apply P.pair_right_generator_injective d
        dsimp only
        rw [hPairEq, hPkEq]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
      let ρOf : Fin cand.rect.croppedHeight → Fin cand.rect.croppedWidth →
          ZMod (P.G₀.order d) := fun a b =>
        match verRes.2.lookup (encodeBlockMsg (cand.rect.i₁ + a.1) (cand.rect.j₁ + b.1)
            (cand.cropped a b)) with
        | some (_, ρ) => ρ
        | none => 0
      have hHashSum :
          (∑ p : Fin cand.rect.croppedHeight × Fin cand.rect.croppedWidth, verRes.1 p.1 p.2) =
          β • P.G₀.generator d +
            (∑ p : Fin cand.rect.croppedHeight × Fin cand.rect.croppedWidth, ρOf p.1 p.2) •
              P.G₀.generator d := by
        rw [← Finset.add_sum_erase Finset.univ (fun p : Fin cand.rect.croppedHeight ×
            Fin cand.rect.croppedWidth => verRes.1 p.1 p.2) (Finset.mem_univ (aStar, bStar)),
          ← Finset.add_sum_erase Finset.univ (fun p : Fin cand.rect.croppedHeight ×
            Fin cand.rect.croppedWidth => ρOf p.1 p.2) (Finset.mem_univ (aStar, bStar)),
          add_smul]
        have hAtStar : verRes.1 aStar bStar =
            ρOf aStar bStar • P.G₀.generator d + β • P.G₀.generator d := by
          simp only [hlookStar, Option.map_some, Option.some.injEq] at hlookStarOpt
          simp only [ρOf, hlookStar, ← hlookStarOpt, simEval_self]
        have hOffStar :
            (∑ p ∈ (Finset.univ : Finset (Fin cand.rect.croppedHeight ×
              Fin cand.rect.croppedWidth)).erase (aStar, bStar), verRes.1 p.1 p.2) =
            (∑ p ∈ (Finset.univ : Finset (Fin cand.rect.croppedHeight ×
              Fin cand.rect.croppedWidth)).erase (aStar, bStar), ρOf p.1 p.2) •
              P.G₀.generator d := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p ≠ (aStar, bStar) := (Finset.mem_erase.mp hp).1
          have hlookOpt := hcropMem p.1 p.2
          cases hlookP : verRes.2.lookup
              (encodeBlockMsg (cand.rect.i₁ + p.1.1) (cand.rect.j₁ + p.2.1)
                (cand.cropped p.1 p.2)) with
          | none => simp [hlookP] at hlookOpt
          | some qP =>
            rcases qP with ⟨idxP, ρP⟩
            have hIdxNe : idxP ≠ idxStar := by
              intro hEqIdx
              subst hEqIdx
              have hmEq := TableWf.key_inj P d hwfF hlookP hlookStar
              exact hne
                (@croppedBlockMsg_injective _ _ cand.rect cand.cropped p (aStar, bStar) hmEq)
            simp only [hlookP, Option.map_some, Option.some.injEq] at hlookOpt
            simp only [ρOf, hlookP, ← hlookOpt, simEval_of_ne P d _ hIdxNe]
        rw [hAtStar, hOffStar]
        abel
      have hAgg' : cand.sig.aggBlockSig =
          ((α : ZMod (P.G₀.order d)) * β) • P.G₀.generator d +
            (∑ a : Fin cand.rect.croppedHeight, ∑ b : Fin cand.rect.croppedWidth, ρOf a b) •
              ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) := by
        rw [hAggEq, ← Fintype.sum_prod_type' (fun a b => verRes.1 a b), hHashSum,
          Fintype.sum_prod_type' ρOf, smul_add, smul_smul, smul_smul, smul_smul,
          mul_comm (α : ZMod (P.G₀.order d)) (∑ a, ∑ b, ρOf a b)]
      rw [hAgg', add_sub_cancel_right]

end ReductionCore

section SecurityBounds

variable (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
variable {BasePK BaseSK BaseSig : Type}

/-! ### Cost-to-length bounds on `runCroppableGame` support -/

private theorem measure_le_of_isCostBounded {ι σ α : Type} {spec : OracleSpec ι}
    {cost : ι → ℕ} {hnd : (q : ι) → StateT σ PMF (spec q)} {meas : σ → ℕ}
    (hstep : ∀ q st res, res ∈ (hnd q st).support → meas res.2 ≤ meas st + cost q)
    {prog : OracleComp spec α} {B : ℕ} (hb : prog.IsCostBounded cost B)
    {st : σ} {res : α × σ} (hres : res ∈ ((OracleComp.interpret hnd prog).run st).support) :
    meas res.2 ≤ meas st + B := by
  induction hb generalizing st with
  | pure a _ =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    dsimp only
    omega
  | liftBind q cont cs _ ih =>
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st₁⟩, h₁, h₂⟩ := hres
    have hle₁ := hstep q st (r, st₁) h₁
    have hle₂ := ih r h₂
    omega

private theorem mem_support_romOracle_length_le {q : List Bool}
    {cache : List (List Bool × P.G₀.Carrier d)}
    {res : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d)}
    (hres : res ∈ ((ROMSignature.oracle (P.G₀.Carrier d) q).run cache).support) :
    res.2.length ≤ cache.length + 1 := by
  have hcongr := list_lookup_listBool_beq_eq q cache
  cases hq : cache.lookup q with
  | some u =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = some u := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_some hq', PMF.mem_support_pure_iff] at hres
    subst hres
    dsimp only
    omega
  | none =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = none := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_none hq', PMF.mem_support_bind_iff] at hres
    obtain ⟨u, _, hu⟩ := hres
    rw [PMF.mem_support_pure_iff] at hu
    subst hu
    simp

private theorem mem_support_runCroppableGame_bounds
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) {out : RealGameOutcome P d BasePK BaseSig}
    (hout : out ∈ (runCroppableGame P d base A).support) :
    out.signed.length ≤ Qs ∧
    out.cache.length ≤ Qrun + Bout ∧
    1 ≤ Bout ∧
    (∀ (a : Fin out.cand.rect.croppedHeight) (b : Fin out.cand.rect.croppedWidth),
      ∃ hpt, out.cache.lookup
        (encodeBlockMsg (out.cand.rect.i₁ + a.1) (out.cand.rect.j₁ + b.1)
          (out.cand.cropped a b)) = some hpt) := by
  obtain ⟨keys, _, coins, _, runRes, hrun, verRes, hver, rfl⟩ :=
    (mem_support_runCroppableGame_iff P d base A out).mp hout
  have hsLen : runRes.2.2.length ≤ Qs := by
    have h := measure_le_of_isCostBounded (meas := fun st : RealGameState P d => st.2.length)
      (fun q st res hres => by
        cases q with
        | inl img =>
          change res ∈ ((realGameHandler P d base keys.2 (.inl img)).run st).support at hres
          rw [realGameHandler_inl, PMF.mem_support_bind_iff] at hres
          obtain ⟨r, _, hr⟩ := hres
          rw [PMF.mem_support_pure_iff] at hr
          subst hr
          simp [imageSignCost_inl]
        | inr x =>
          change res ∈ ((realGameHandler P d base keys.2 (.inr x)).run st).support at hres
          rw [realGameHandler_inr, PMF.mem_support_bind_iff] at hres
          obtain ⟨r, _, hr⟩ := hres
          rw [PMF.mem_support_pure_iff] at hr
          subst hr
          simp [imageSignCost_inr])
      (hA.signBound keys.1 coins) hrun
    simpa using h
  have hcLen₁ : runRes.2.1.length ≤ Qrun := by
    have h := measure_le_of_isCostBounded (meas := fun st : RealGameState P d => st.1.length)
      (fun q st res hres => by
        cases q with
        | inl img =>
          change res ∈ ((realGameHandler P d base keys.2 (.inl img)).run st).support at hres
          rw [realGameHandler_inl, romSign_run] at hres
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
          obtain ⟨r, ⟨k, _, sPrime, _, hbl⟩, rfl⟩ := hres
          rw [interpret_romSignBlocks, PMF.mem_support_bind_iff] at hbl
          obtain ⟨hmat, hmatSupp, hEq⟩ := hbl
          rw [PMF.mem_support_pure_iff] at hEq
          have hr2 : r.2 = hmat.2 := (Prod.mk.inj hEq).2
          rw [hr2]
          have hle := measure_le_of_isCostBounded (meas := List.length)
            (fun _ _ _ hq => mem_support_romOracle_length_le P d hq)
            (isQueryBounded_romHashMatrix P d img.blocks) hmatSupp
          simpa [totalHashCost_inl] using hle
        | inr x =>
          change res ∈ ((realGameHandler P d base keys.2 (.inr x)).run st).support at hres
          rw [realGameHandler_inr, PMF.mem_support_bind_iff] at hres
          obtain ⟨r, hr, hEq⟩ := hres
          rw [PMF.mem_support_pure_iff] at hEq
          subst hEq
          simpa [totalHashCost_inr] using mem_support_romOracle_length_le P d hr)
      (hA.hashBound keys.1 coins) hrun
    simpa using h
  have hbout : runRes.1.rect.blockCount ≤ Bout :=
    (hA.outBound keys.1 coins).mem_support (realGameHandler P d base keys.2) hrun
  have hpos : 1 ≤ runRes.1.rect.blockCount := runRes.1.rect.blockCount_pos
  have hcLen₂ : verRes.2.length ≤ runRes.2.1.length + runRes.1.rect.blockCount := by
    rw [interpret_romVerify, PMF.mem_support_bind_iff] at hver
    obtain ⟨hmat, hmatSupp, hEq⟩ := hver
    rw [PMF.mem_support_pure_iff] at hEq
    have hv2 : verRes.2 = hmat.2 := (Prod.mk.inj hEq).2
    rw [hv2]
    exact measure_le_of_isCostBounded (meas := List.length)
      (fun _ _ _ hq => mem_support_romOracle_length_le P d hq)
      (isQueryBounded_romHashCropped P d runRes.1.rect runRes.1.cropped) hmatSupp
  have hverMem := mem_support_romVerify P d (ROMSignature.oracle (P.G₀.Carrier d))
    (fun c q => c.lookup q)
    (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
    (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
    base.verify keys.1 runRes.1.rect runRes.1.cropped runRes.1.sig hver
  obtain ⟨_, hashes, hhashes, _⟩ := hverMem
  dsimp only
  exact ⟨hsLen, by omega, by omega, fun a b => ⟨hashes a b, hhashes a b⟩⟩

private theorem exists_goodFor_of_freshBlockForgery
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) {out : RealGameOutcome P d BasePK BaseSig}
    (hout : out ∈ (runCroppableGame P d base A).support)
    (hfresh : freshBlockForgeryPred P d out = true) :
    ∃ (lStar : Fin Qs) (jStar : Fin (Qrun + Bout)),
      goodForPred P d lStar.1 jStar.1 out = true := by
  obtain ⟨hsLen, hcLen, _, hcached⟩ := mem_support_runCroppableGame_bounds P d base A hA hout
  obtain ⟨_, hFreshCrop, hHdrMem, _⟩ := (freshBlockForgeryPred_eq_true_iff P d out).mp hfresh
  obtain ⟨entry₀, hentry₀Mem, hentry₀Eq⟩ := (mem_signedHeaderMsgs_iff P d out.signed _).mp hHdrMem
  have hexRev : ∃ entry ∈ out.signed.reverse,
      (encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2) ==
        candidateHeaderMsg P d out.cand) = true :=
    ⟨entry₀, List.mem_reverse.mpr hentry₀Mem, beq_iff_eq.mpr hentry₀Eq⟩
  have hltIdx : matchIdx P d out < out.signed.reverse.length :=
    List.findIdx_lt_length.mpr hexRev
  have hltQs : matchIdx P d out < Qs := by
    rw [List.length_reverse] at hltIdx; omega
  have hget : out.signed.reverse[matchIdx P d out]? =
      some (out.signed.reverse[matchIdx P d out]'hltIdx) := List.getElem?_eq_getElem hltIdx
  set entry := out.signed.reverse[matchIdx P d out]'hltIdx
  have hpredEntry :
      encodeHeaderMsg entry.1.width entry.1.height (P.G₁.encode d entry.2) =
        candidateHeaderMsg P d out.cand :=
    beq_iff_eq.mp (List.findIdx_getElem (w := hltIdx))
  obtain ⟨hw, hh, _⟩ := encodeHeaderMsg_injective hpredEntry
  have hentryInSigned : entry.1 ∈ out.signed.map Prod.fst :=
    List.mem_map.mpr ⟨entry, List.mem_reverse.mp (List.getElem_mem hltIdx), rfl⟩
  have hnotValid : ¬ IsValidCropOf entry.1 out.cand.rect out.cand.cropped :=
    (isFreshCroppedForgery_iff _ _ _).mp hFreshCrop entry.1 hentryInSigned
  obtain ⟨a₀, b₀, hm₀NotIn⟩ :=
    exists_unqueried_block_of_not_isValidCropOf hh hw out.cand.rect out.cand.cropped hnotValid
  have hm₀In : encodeBlockMsg (out.cand.rect.i₁ + a₀.1) (out.cand.rect.j₁ + b₀.1)
      (out.cand.cropped a₀ b₀) ∈ croppedBlockMessages out.cand.rect out.cand.cropped :=
    (mem_croppedBlockMessages_iff out.cand.rect out.cand.cropped _).mpr ⟨a₀, b₀, rfl⟩
  have hfindSome : (unqueriedBlockMsg P d out).isSome = true := by
    simp only [unqueriedBlockMsg, hget, Option.isSome_iff_exists]
    cases hfind : (croppedBlockMessages out.cand.rect out.cand.cropped).find?
        (fun m => !(imageBlockMessages entry.1.blocks).contains m) with
    | some m => exact ⟨m, rfl⟩
    | none =>
      have hall := List.find?_eq_none.mp hfind _ hm₀In
      simp [hm₀NotIn] at hall
  obtain ⟨mStar, hmStarEq⟩ := Option.isSome_iff_exists.mp hfindSome
  have hmStarMem : mStar ∈ croppedBlockMessages out.cand.rect out.cand.cropped := by
    simp only [unqueriedBlockMsg, hget] at hmStarEq
    exact List.mem_of_find?_eq_some hmStarEq
  obtain ⟨aStar, bStar, rfl⟩ := (mem_croppedBlockMessages_iff _ _ _).mp hmStarMem
  obtain ⟨hpt, hlook⟩ := hcached aStar bStar
  obtain ⟨jVal, hjLt, hfirst⟩ := exists_firstIdx_of_lookup_eq_some hlook
  have hjQH : jVal < Qrun + Bout := lt_of_lt_of_le hjLt hcLen
  refine ⟨⟨matchIdx P d out, hltQs⟩, ⟨jVal, hjQH⟩, ?_⟩
  simp only [goodForPred, targetHashIdx, hfresh, hmStarEq, Option.bind_some, hfirst,
    decide_true, Bool.and_self]

/-- Single-`(lStar, jStar)` inequality: for fixed `(α, β)` with `α ∈ (ℤ_r)ˣ`, the probability of
`goodForPred lStar jStar` in the projected ideal run is bounded above by the probability that
`coCdhReductionWith lStar jStar` outputs `(α * β) • P₁`. -/
private theorem goodFor_le_coCdhReductionWith
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) (lStar jStar : ℕ)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) :
    ((ProbComp.eval base.keyGen).bind fun keys =>
      (ProbComp.eval A.coins).bind fun coins =>
        ((OracleComp.interpret (realFixedHandler P d base keys.2 α lStar)
          (A.forge keys.1 coins)).run ([], [])).bind fun runRes =>
          ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
            (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
              runRes.1.sig)).run runRes.2.1).bind fun verRes =>
            PMF.pure (goodForPred P d lStar jStar
              ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩)) true ≤
    (ProbComp.eval (coCdhReductionWith P d base A lStar jStar
      ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
      (β • P.G₀.generator d))) (((α : ZMod (P.G₀.order d)) * β) • P.G₀.generator d) := by
  have hrhs :
      ProbComp.eval (coCdhReductionWith P d base A lStar jStar
        ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
        (β • P.G₀.generator d)) =
      (ProbComp.eval base.keyGen).bind fun keys =>
        (ProbComp.eval A.coins).bind fun coins =>
          ((OracleComp.interpret
            (realCoCdhHandler P d base keys.2 ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
              ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
              (β • P.G₀.generator d) lStar jStar)
            (A.forge keys.1 coins)).run ([], [], false)).bind fun runRes =>
            ((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
              (romHashCropped P d runRes.1.rect runRes.1.cropped)).run runRes.2.1).bind
                fun verRes =>
                  PMF.pure (runRes.1.sig.aggBlockSig -
                    (∑ a : Fin runRes.1.rect.croppedHeight, ∑ b : Fin runRes.1.rect.croppedWidth,
                      match verRes.2.lookup (encodeBlockMsg (runRes.1.rect.i₁ + a.1)
                          (runRes.1.rect.j₁ + b.1) (runRes.1.cropped a b)) with
                      | some (_, ρ) => ρ
                      | none => 0) • ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    simp only [coCdhReductionWith, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_interpret_realCoCdhHandlerProb, eval_interpret_simOracleProb]
  rw [hrhs, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun keys => mul_le_mul_right ?_ _
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun coins => mul_le_mul_right ?_ _
  have hprojRun := idealSim_proj_eq_realFixed P d base keys.2 α β lStar jStar
    (A.forge keys.1 coins) [] [] false
  rw [projTable_nil] at hprojRun
  rw [← hprojRun, PMF.bind_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun runRes => ?_
  by_cases hrunSupp : runRes ∈ ((OracleComp.interpret
      (idealSimHandler P d base keys.2 α β lStar jStar)
        (A.forge keys.1 coins)).run ([], [], false)).support
  · have hinv : SimInv P d lStar jStar ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) runRes.2 :=
      simInv_idealSim P d base keys.2 α β lStar jStar (A.forge keys.1 coins)
        (simInv_init P d lStar jStar _) hrunSupp
    have hromVer :
        ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
            runRes.1.sig)).run (projTable P d (β • P.G₀.generator d) jStar runRes.2.1)).bind
          (fun verRes => PMF.pure (goodForPred P d lStar jStar
            ⟨keys.1, runRes.1, verRes.2, runRes.2.2.1, verRes.1⟩)) =
        ((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
          (romHashCropped P d runRes.1.rect runRes.1.cropped)).run runRes.2.1).bind
          (fun verRes => PMF.pure (goodForPred P d lStar jStar
            ⟨keys.1, runRes.1, projTable P d (β • P.G₀.generator d) jStar verRes.2, runRes.2.2.1,
              base.verify keys.1 (candidateHeaderMsg P d runRes.1) runRes.1.sig.headerSig &&
                decide (P.pair d runRes.1.sig.aggBlockSig (P.G₁.generator d) =
                  ∑ a : Fin runRes.1.rect.croppedHeight, ∑ b : Fin runRes.1.rect.croppedWidth,
                    P.pair d (verRes.1 a b) runRes.1.sig.ephemeralPk)⟩)) := by
      simp only [interpret_romVerify, PMF.pure_bind, PMF.bind_bind]
      rw [← interpret_simOracle_proj P d (β • P.G₀.generator d) jStar
        (romHashCropped P d runRes.1.rect runRes.1.cropped) runRes.2.1, PMF.bind_map]
      rfl
    dsimp only [Function.comp_apply]
    rw [hromVer]
    by_cases hab : runRes.2.2.2 = false
    · have hEqMass := realCoCdh_eq_idealSim_of_not_aborted P d base keys.2 α β lStar jStar
        (A.forge keys.1 coins) [] tableWf_nil [] false runRes hab
      rw [hEqMass]
      refine mul_le_mul_right ?_ _
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun verRes => ?_
      by_cases hverSupp : verRes ∈ ((OracleComp.interpret
          (simOracle P d (β • P.G₀.generator d) jStar)
            (romHashCropped P d runRes.1.rect runRes.1.cropped)).run runRes.2.1).support
      · refine mul_le_mul_right ?_ _
        by_cases hgood : goodForPred P d lStar jStar
            ⟨keys.1, runRes.1, projTable P d (β • P.G₀.generator d) jStar verRes.2, runRes.2.2.1,
              base.verify keys.1 (candidateHeaderMsg P d runRes.1) runRes.1.sig.headerSig &&
                decide (P.pair d runRes.1.sig.aggBlockSig (P.G₁.generator d) =
                  ∑ a : Fin runRes.1.rect.croppedHeight, ∑ b : Fin runRes.1.rect.croppedWidth,
                    P.pair d (verRes.1 a b) runRes.1.sig.ephemeralPk)⟩ = true
        · have ⟨_, hExt⟩ := extract_coCdh_of_goodFor P d base keys α β lStar jStar runRes.1
            runRes.2 hinv verRes hverSupp hgood
          simp [hgood, hExt]
        · have hgoodF : goodForPred P d lStar jStar _ = false := Bool.eq_false_iff.mpr hgood
          simp [hgoodF]
      · rw [PMF.mem_support_iff, not_not] at hverSupp
        simp [hverSupp]
    · have hzero :
          (((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
            (romHashCropped P d runRes.1.rect runRes.1.cropped)).run runRes.2.1).bind
            (fun verRes => PMF.pure (goodForPred P d lStar jStar
              ⟨keys.1, runRes.1, projTable P d (β • P.G₀.generator d) jStar verRes.2, runRes.2.2.1,
                base.verify keys.1 (candidateHeaderMsg P d runRes.1) runRes.1.sig.headerSig &&
                  decide (P.pair d runRes.1.sig.aggBlockSig (P.G₁.generator d) =
                    ∑ a : Fin runRes.1.rect.croppedHeight, ∑ b : Fin runRes.1.rect.croppedWidth,
                      P.pair d (verRes.1 a b) runRes.1.sig.ephemeralPk)⟩))) true = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro verRes
        by_cases hverSupp : verRes ∈ ((OracleComp.interpret
            (simOracle P d (β • P.G₀.generator d) jStar)
              (romHashCropped P d runRes.1.rect runRes.1.cropped)).run runRes.2.1).support
        · rw [mul_eq_zero]; right
          let outV : RealGameOutcome P d BasePK BaseSig :=
            ⟨keys.1, runRes.1, projTable P d (β • P.G₀.generator d) jStar verRes.2, runRes.2.2.1,
              base.verify keys.1 (candidateHeaderMsg P d runRes.1) runRes.1.sig.headerSig &&
                decide (P.pair d runRes.1.sig.aggBlockSig (P.G₁.generator d) =
                  ∑ a : Fin runRes.1.rect.croppedHeight, ∑ b : Fin runRes.1.rect.croppedWidth,
                    P.pair d (verRes.1 a b) runRes.1.sig.ephemeralPk)⟩
          have hfalse : goodForPred P d lStar jStar outV = false := by
            by_contra hne
            have htrue : goodForPred P d lStar jStar outV = true := by
              cases h : goodForPred P d lStar jStar outV <;> simp_all
            exact hab (extract_coCdh_of_goodFor P d base keys α β lStar jStar runRes.1
              runRes.2 hinv verRes hverSupp htrue).1
          change PMF.pure (goodForPred P d lStar jStar outV) true = 0
          simp [hfalse]
        · rw [PMF.mem_support_iff, not_not] at hverSupp
          simp [hverSupp]
      rw [hzero, mul_zero]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hrunSupp
    rw [hrunSupp, zero_mul]
    exact bot_le

/-! ### Component 3, Combined Concrete EUF-CMA Bound, and Symmetric CDH Corollary -/

private theorem card_units_zmod_sec (q : ℕ) [Fact q.Prime] :
    Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- **Component 3 (Co-CDH reduction for fresh cropped block forgeries)**: for any `CallBounded`
forger `A`, the probability of Event E2_nocoll in `croppableEufCmaGame` is bounded above by
`(r / (r - 1)) * Qs * (Qrun + Bout) * coCdhAdvantage (coCdhReduction A)`. -/
theorem succProbability_freshBlockForgery_le
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) :
    Game.succProbability ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) ≤
      ((P.G₀.order d : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0)) *
        (Qs : ℝ≥0) * ((Qrun + Bout : ℕ) : ℝ≥0) *
        coCdhAdvantage (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
          (coCdhReduction P d base A Qs (Qrun + Bout)) := by
  set r := P.G₀.order d
  set QH := Qrun + Bout
  have hprime : r.Prime := P.G₀.prime_order d
  have hrpos : 0 < r - 1 := by have := hprime.two_le; omega
  have hrne : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  by_cases hQs : 0 < Qs
  · by_cases hQH : 0 < QH
    · let : NeZero Qs := ⟨hQs.ne'⟩
      let : NeZero QH := ⟨hQH.ne'⟩
      have hmain_enn :
          ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) true ≤
            ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * (Qs : ℝ≥0∞) * (QH : ℝ≥0∞) *
              (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                (coCdhReduction P d base A Qs QH))) true := by
        have hpart :
            ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) true ≤
              ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true := by
          simp only [PMF.map_apply_true, mul_ite, mul_one, mul_zero]
          have hswap1 :
              (∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                ∑' out, if goodForPred P d lStar.1 jStar.1 out = true then
                  (runCroppableGame P d base A) out else 0) =
              ∑' out, ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                if goodForPred P d lStar.1 jStar.1 out = true then
                  (runCroppableGame P d base A) out else 0 := by
            calc _ = ∑' lStar : Fin Qs, ∑' jStar : Fin QH,
                    ∑' out, if goodForPred P d lStar.1 jStar.1 out = true then
                      (runCroppableGame P d base A) out else 0 := by
                  rw [tsum_fintype]
                  exact Finset.sum_congr rfl fun lStar _ => (tsum_fintype _).symm
              _ = ∑' lStar : Fin Qs, ∑' out, ∑' jStar : Fin QH,
                    if goodForPred P d lStar.1 jStar.1 out = true then
                      (runCroppableGame P d base A) out else 0 :=
                  tsum_congr fun lStar => tsum_comm
              _ = ∑' out, ∑' lStar : Fin Qs, ∑' jStar : Fin QH,
                    if goodForPred P d lStar.1 jStar.1 out = true then
                      (runCroppableGame P d base A) out else 0 := tsum_comm
              _ = _ := tsum_congr fun out => by
                  rw [tsum_fintype]
                  exact Finset.sum_congr rfl fun lStar _ => tsum_fintype _
          rw [hswap1]
          refine tsum_le_tsum fun out => ?_
          by_cases hsupp : out ∈ (runCroppableGame P d base A).support
          · by_cases hf : freshBlockForgeryPred P d out = true
            · simp only [hf, ↓reduceIte]
              obtain ⟨l0, j0, hg0⟩ := exists_goodFor_of_freshBlockForgery P d base A hA hsupp hf
              calc (runCroppableGame P d base A) out
                  = (if goodForPred P d l0.1 j0.1 out = true then
                      (runCroppableGame P d base A) out else 0) := by simp [hg0]
                _ ≤ ∑ jStar : Fin QH, if goodForPred P d l0.1 jStar.1 out = true then
                      (runCroppableGame P d base A) out else 0 :=
                    Finset.single_le_sum
                      (f := fun jStar : Fin QH =>
                        if goodForPred P d l0.1 jStar.1 out = true then
                          (runCroppableGame P d base A) out else 0)
                      (fun _ _ => bot_le) (Finset.mem_univ j0)
                _ ≤ ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                      if goodForPred P d lStar.1 jStar.1 out = true then
                        (runCroppableGame P d base A) out else 0 :=
                    Finset.single_le_sum
                      (f := fun lStar : Fin Qs => ∑ jStar : Fin QH,
                        if goodForPred P d lStar.1 jStar.1 out = true then
                          (runCroppableGame P d base A) out else 0)
                      (fun _ _ => bot_le) (Finset.mem_univ l0)
            · simp only [hf]
              exact bot_le
          · rw [PMF.mem_support_iff, not_not] at hsupp
            simp [hsupp]
        have hterm : ∀ (lStar : Fin Qs) (jStar : Fin QH),
            ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true ≤
              ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                  (coCdhReductionWith P d base A lStar.1 jStar.1))) true := by
          intro lStar jStar
          have hrealEq : ∀ β : ZMod r,
              ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true =
                ((PMF.uniformOfFintype (ZMod r)ˣ).bind fun α =>
                  (ProbComp.eval base.keyGen).bind fun keys =>
                    (ProbComp.eval A.coins).bind fun coins =>
                      ((OracleComp.interpret (realFixedHandler P d base keys.2 α lStar.1)
                        (A.forge keys.1 coins)).run ([], [])).bind fun runRes =>
                        ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
                          (romVerify P d base.verify keys.1 runRes.1.rect runRes.1.cropped
                            runRes.1.sig)).run runRes.2.1).bind fun verRes =>
                          PMF.pure (goodForPred P d lStar.1 jStar.1
                            ⟨keys.1, runRes.1, verRes.2, runRes.2.2, verRes.1⟩)) true := by
            intro _
            rw [runCroppableGame_map]
            rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)ˣ) (ProbComp.eval base.keyGen)]
            congr 1
            refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
            rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)ˣ) (ProbComp.eval A.coins)]
            refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
            rw [← PMF.bind_bind,
              bind_uniform_realFixed_eq_realGame P d base keys.2 lStar.1 (A.forge keys.1 coins)
                [] []]
          have havgβ :
              ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true =
                ∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                  ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [havgβ]
          calc (∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                  ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true)
              ≤ ∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                  ∑' α : (ZMod r)ˣ, (PMF.uniformOfFintype (ZMod r)ˣ) α *
                    (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                      ((α : ZMod r) • P.G₀.generator d) ((α : ZMod r) • P.G₁.generator d)
                      (β • P.G₀.generator d))) (((α : ZMod r) * β) • P.G₀.generator d) := by
                refine tsum_le_tsum fun β => mul_le_mul_right ?_ _
                rw [hrealEq β, PMF.bind_apply]
                exact tsum_le_tsum fun α =>
                  mul_le_mul_right (goodFor_le_coCdhReductionWith P d base A lStar.1 jStar.1 α β) _
            _ = ∑' α : (ZMod r)ˣ, (PMF.uniformOfFintype (ZMod r)ˣ) α *
                  ∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                    (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                      ((α : ZMod r) • P.G₀.generator d) ((α : ZMod r) • P.G₁.generator d)
                      (β • P.G₀.generator d))) (((α : ZMod r) * β) • P.G₀.generator d) := by
                simp only [← ENNReal.tsum_mul_left]
                rw [tsum_comm]
                refine tsum_congr fun α => tsum_congr fun β => by ring
            _ ≤ ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                  ∑' α : ZMod r, (PMF.uniformOfFintype (ZMod r)) α *
                    ∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                      (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                        (α • P.G₀.generator d) (α • P.G₁.generator d)
                        (β • P.G₀.generator d))) ((α * β) • P.G₀.generator d) := by
                let f : ZMod r → ℝ≥0∞ := fun α =>
                  ∑' β : ZMod r, (PMF.uniformOfFintype (ZMod r)) β *
                    (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                      (α • P.G₀.generator d) (α • P.G₁.generator d)
                      (β • P.G₀.generator d))) ((α * β) • P.G₀.generator d)
                change ∑' α : (ZMod r)ˣ, (PMF.uniformOfFintype (ZMod r)ˣ) α * f α.1 ≤
                  ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                    ∑' α : ZMod r, (PMF.uniformOfFintype (ZMod r)) α * f α
                simp only [tsum_fintype, PMF.uniformOfFintype_apply, card_units_zmod_sec,
                  ZMod.card]
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
                have hcoeff : (((r - 1 : ℕ) : ℝ≥0∞)⁻¹) =
                    ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * (r : ℝ≥0∞)⁻¹ := by
                  rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hrne
                    (ENNReal.natCast_ne_top r), one_mul]
                rw [hcoeff]
                refine mul_le_mul_right ?_ _
                calc (∑ α : (ZMod r)ˣ, f α.1)
                    = ∑ a ∈ (Finset.univ : Finset (ZMod r)ˣ).image Units.val, f a :=
                      (Finset.sum_image fun _ _ _ _ h => Units.ext h).symm
                  _ ≤ ∑ a : ZMod r, f a :=
                      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                  (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                    (coCdhReductionWith P d base A lStar.1 jStar.1))) true := by
                congr 1
                simp only [coCdhExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
                  ProbComp.eval_pure]
                rw [PMF.bind_apply]
                refine tsum_congr fun α => congrArg (_ * ·) ?_
                rw [PMF.bind_apply]
                refine tsum_congr fun β => congrArg (_ * ·) ?_
                rw [PMF.bind_apply]
                have hsingle : ∀ z : P.G₀.Carrier d,
                    (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                      (α • P.G₀.generator d) (α • P.G₁.generator d)
                      (β • P.G₀.generator d))) z *
                      PMF.pure (decide (z = (α * β) • P.G₀.generator d)) true =
                    if z = (α * β) • P.G₀.generator d then
                      (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                        (α • P.G₀.generator d) (α • P.G₁.generator d)
                        (β • P.G₀.generator d))) z
                    else 0 := by
                  intro z
                  by_cases hz : z = (α * β) • P.G₀.generator d <;> simp [hz]
                simp only [hsingle, tsum_ite_eq]
        have hredExp :
            (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
              (coCdhReduction P d base A Qs QH))) true =
            (Qs : ℝ≥0∞)⁻¹ * (QH : ℝ≥0∞)⁻¹ *
              ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                  (coCdhReductionWith P d base A lStar.1 jStar.1))) true := by
          have hredEq : ∀ u₀ u₁ v₀,
              ProbComp.eval (coCdhReduction P d base A Qs QH u₀ u₁ v₀) =
              (PMF.uniformOfFintype (Fin Qs)).bind fun lStar =>
                (PMF.uniformOfFintype (Fin QH)).bind fun jStar =>
                  ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1 u₀ u₁ v₀) := by
            intro u₀ u₁ v₀
            simp only [coCdhReduction, hQs, hQH, ↓reduceDIte, ProbComp.eval_bind,
              ProbComp.eval_uniform]
          have hswap :
              ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                (coCdhReduction P d base A Qs QH)) =
              (PMF.uniformOfFintype (Fin Qs)).bind fun lStar =>
                (PMF.uniformOfFintype (Fin QH)).bind fun jStar =>
                  ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                    (coCdhReductionWith P d base A lStar.1 jStar.1)) := by
            simp only [coCdhExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, hredEq,
              ProbComp.eval_pure, PMF.bind_bind]
            have hinner : ∀ a : ZMod r,
                ((PMF.uniformOfFintype (ZMod r)).bind fun b =>
                  (PMF.uniformOfFintype (Fin Qs)).bind fun lStar =>
                    (PMF.uniformOfFintype (Fin QH)).bind fun jStar =>
                      (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                        (a • P.G₀.generator d) (a • P.G₁.generator d)
                        (b • P.G₀.generator d))).bind fun z =>
                          PMF.pure (decide (z = (a * b) • P.G₀.generator d))) =
                ((PMF.uniformOfFintype (Fin Qs)).bind fun lStar =>
                  (PMF.uniformOfFintype (Fin QH)).bind fun jStar =>
                    (PMF.uniformOfFintype (ZMod r)).bind fun b =>
                      (ProbComp.eval (coCdhReductionWith P d base A lStar.1 jStar.1
                        (a • P.G₀.generator d) (a • P.G₁.generator d)
                        (b • P.G₀.generator d))).bind fun z =>
                          PMF.pure (decide (z = (a * b) • P.G₀.generator d))) := by
              intro a
              rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)) (PMF.uniformOfFintype (Fin Qs))]
              refine PMF.bind_congr_on_support _ _ _ fun lStar _ => ?_
              rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)) (PMF.uniformOfFintype (Fin QH))]
            simp only [hinner]
            rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)) (PMF.uniformOfFintype (Fin Qs))]
            refine PMF.bind_congr_on_support _ _ _ fun lStar _ => ?_
            rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod r)) (PMF.uniformOfFintype (Fin QH))]
          rw [hswap, PMF.bind_apply]
          simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
          rw [← Finset.mul_sum, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun lStar _ => ?_
          rw [PMF.bind_apply]
          simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
        calc ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) true
            ≤ ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                ((runCroppableGame P d base A).map (goodForPred P d lStar.1 jStar.1)) true := hpart
          _ ≤ ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                  (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                    (coCdhReductionWith P d base A lStar.1 jStar.1))) true :=
              Finset.sum_le_sum fun lStar _ => Finset.sum_le_sum fun jStar _ => hterm lStar jStar
          _ = ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                  (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                    (coCdhReductionWith P d base A lStar.1 jStar.1))) true := by
              simp only [← Finset.mul_sum]
          _ = ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * (Qs : ℝ≥0∞) * (QH : ℝ≥0∞) *
                (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                  (coCdhReduction P d base A Qs QH))) true := by
              rw [hredExp]
              have hQsNe : (Qs : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hQs.ne'
              have hQHNe : (QH : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hQH.ne'
              set S : ℝ≥0∞ := ∑ lStar : Fin Qs, ∑ jStar : Fin QH,
                (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
                  (coCdhReductionWith P d base A lStar.1 jStar.1))) true
              calc ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * S
                  = ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) *
                      (((Qs : ℝ≥0∞) * (Qs : ℝ≥0∞)⁻¹) * ((QH : ℝ≥0∞) * (QH : ℝ≥0∞)⁻¹)) * S := by
                    rw [ENNReal.mul_inv_cancel hQsNe (ENNReal.natCast_ne_top Qs),
                      ENNReal.mul_inv_cancel hQHNe (ENNReal.natCast_ne_top QH), mul_one, mul_one]
                _ = ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * (Qs : ℝ≥0∞) * (QH : ℝ≥0∞) *
                      ((Qs : ℝ≥0∞)⁻¹ * (QH : ℝ≥0∞)⁻¹ * S) := by ring
      rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
      have hcast :
          ((((r : ℝ≥0) / ((r - 1 : ℕ) : ℝ≥0)) * (Qs : ℝ≥0) * (QH : ℝ≥0) *
            coCdhAdvantage r (P.G₀.generator d) (P.G₁.generator d)
              (coCdhReduction P d base A Qs QH) : ℝ≥0) : ℝ≥0∞) =
          ((r : ℝ≥0∞) / ((r - 1 : ℕ) : ℝ≥0∞)) * (Qs : ℝ≥0∞) * (QH : ℝ≥0∞) *
            (ProbComp.eval (coCdhExperiment r (P.G₀.generator d) (P.G₁.generator d)
              (coCdhReduction P d base A Qs QH))) true := by
        simp only [ENNReal.coe_mul, ENNReal.coe_div (Nat.cast_ne_zero.mpr hrpos.ne'),
          ENNReal.coe_natCast, coCdhAdvantage, Experiment.succProbability,
          Game.coe_succProbability_ennreal]
      rwa [hcast]
    · have hzero :
          Game.succProbability ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) =
            0 := by
        rw [← ENNReal.coe_eq_zero, Game.coe_succProbability_ennreal]
        rw [PMF.map_apply_true, tsum_eq_zero_iff]
        intro out
        by_cases hsupp : out ∈ (runCroppableGame P d base A).support
        · obtain ⟨_, _, h1, _⟩ := mem_support_runCroppableGame_bounds P d base A hA hsupp
          omega
        · rw [PMF.mem_support_iff, not_not] at hsupp
          simp [hsupp]
      rw [hzero]
      exact zero_le
  · have hzero :
        Game.succProbability ((runCroppableGame P d base A).map (freshBlockForgeryPred P d)) =
          0 := by
      rw [← ENNReal.coe_eq_zero, Game.coe_succProbability_ennreal]
      rw [PMF.map_apply_true, tsum_eq_zero_iff]
      intro out
      by_cases hsupp : out ∈ (runCroppableGame P d base A).support
      · obtain ⟨hsLen, _, _, _⟩ := mem_support_runCroppableGame_bounds P d base A hA hsupp
        have hsNil : out.signed = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hfalse : freshBlockForgeryPred P d out = false := by
          by_contra hne
          have htrue : freshBlockForgeryPred P d out = true := by
            cases h : freshBlockForgeryPred P d out <;> simp_all
          have hmem := ((freshBlockForgeryPred_eq_true_iff P d out).mp htrue).2.2.1
          rw [mem_signedHeaderMsgs_iff, hsNil] at hmem
          simp at hmem
        simp [hfalse]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hzero]
    exact zero_le

/-- **Main concrete EUF-CMA security theorem for croppable BLS signatures** (`main.tex:39, 76,
200-206, 240-241`): for any adaptive `CallBounded` forger `A` making at most `Qs` image-signing
queries, `Qrun` total hash evaluations during execution, and outputting a cropped image of at most
`Bout` blocks,
```
Pr[croppableEufCmaGame P d base A = true]
  ≤ Pr[base.eufCmaExperiment (baseSignatureForger P d A) = true]
    + Qs.choose 2 / (r - 1)
    + (r / (r - 1)) * Qs * (Qrun + Bout) * coCdhAdvantage (coCdhReduction ...).
```
-/
theorem succProbability_croppableEufCmaGame_le [Inhabited BaseSig]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) :
    Game.succProbability (croppableEufCmaGame P d base A) ≤
      (base.eufCmaExperiment (baseSignatureForger P d A)).succProbability +
      (Qs.choose 2 : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0) +
      ((P.G₀.order d : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0)) *
        (Qs : ℝ≥0) * ((Qrun + Bout : ℕ) : ℝ≥0) *
        coCdhAdvantage (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
          (coCdhReduction P d base A Qs (Qrun + Bout)) := by
  have hsum := succProbability_croppableEufCmaGame_le_sum_events P d base A
  have h1 := succProbability_headerForgery_le P d base A
  have h2 : Game.succProbability
      ((runCroppableGame P d base A).map (ephemeralCollisionPred P d)) ≤
      (Qs.choose 2 : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast succProbability_ephemeralCollision_le P d base A hA
  have h3 := succProbability_freshBlockForgery_le P d base A hA
  exact hsum.trans (add_le_add (add_le_add h1 h2) h3)

/-- **Symmetric-pairing CDH corollary** (`main.tex:149, 240`): when `P.G₁ = P.G₀.self`, croppable
EUF-CMA unforgeability reduces directly to base-signature EUF-CMA and the standard CDH problem in
`G₁`. -/
theorem succProbability_croppableEufCmaGame_le_cdh [Inhabited BaseSig]
    (hSym : P.G₁ = P.G₀.self)
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (A : CroppableForger P d BasePK BaseSig) {Qs Qrun Bout : ℕ}
    (hA : A.CallBounded Qs Qrun Bout) :
    Game.succProbability (croppableEufCmaGame P d base A) ≤
      (base.eufCmaExperiment (baseSignatureForger P d A)).succProbability +
      (Qs.choose 2 : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0) +
      ((P.G₀.order d : ℝ≥0) / ((P.G₀.order d - 1 : ℕ) : ℝ≥0)) *
        (Qs : ℝ≥0) * ((Qrun + Bout : ℕ) : ℝ≥0) *
        cdhAdvantage (P.G₀.order d) (P.G₀.generator d)
          (cdhReduction P d hSym base A Qs (Qrun + Bout)) := by
  rw [← coCdhAdvantage_coCdhReduction_eq_cdhAdvantage P d hSym base A Qs (Qrun + Bout)]
  exact succProbability_croppableEufCmaGame_le P d base A hA

end SecurityBounds

section Asymptotic

/-- **Asymptotic EUF-CMA security of croppable BLS signatures** (`main.tex:39, 76, 240-241`):
for any family of pairing parameters, base signature schemes, and polynomially query-bounded
forgers, if the base-signature EUF-CMA advantage, the Co-CDH advantage of `coCdhReduction`, and
`(r n - 1)⁻¹` are all `Negligible`, then the croppable EUF-CMA success probability is `Negligible`.
-/
theorem negligible_croppableEufCmaGame
    (P : PairingGroupFamily) (desc : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (desc n))]
    {BasePK BaseSK BaseSig : ℕ → Type} [∀ n, Inhabited (BaseSig n)]
    (base : ∀ n, Cslib.Crypto.Signature.Scheme (BasePK n) (BaseSK n) (List Bool) (BaseSig n))
    (A : ∀ n, CroppableForger P (desc n) (BasePK n) (BaseSig n))
    (Qs Qrun Bout : ℕ → ℕ)
    (hA : ∀ n, (A n).CallBounded (Qs n) (Qrun n) (Bout n))
    (hQs : PolynomiallyBounded Qs) (hQrun : PolynomiallyBounded Qrun)
    (hBout : PolynomiallyBounded Bout)
    (horder : Negligible fun n => (((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0))⁻¹)
    (hbase : Negligible fun n =>
      ((base n).eufCmaExperiment (baseSignatureForger P (desc n) (A n))).succProbability)
    (hcoCdh : Negligible fun n =>
      coCdhAdvantage (P.G₀.order (desc n)) (P.G₀.generator (desc n)) (P.G₁.generator (desc n))
        (coCdhReduction P (desc n) (base n) (A n) (Qs n) (Qrun n + Bout n))) :
    Negligible fun n => Game.succProbability (croppableEufCmaGame P (desc n) (base n) (A n)) := by
  have hchoosePB : PolynomiallyBounded (fun n => (Qs n).choose 2) := by
    obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hQs
    refine polynomiallyBounded_iff_le.mpr ⟨c * c, d + d, fun n => ?_⟩
    have h1 : (Qs n).choose 2 ≤ Qs n * Qs n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc (Qs n).choose 2
        ≤ Qs n * Qs n := h1
      _ ≤ (c * (n + 1) ^ d) * (c * (n + 1) ^ d) := Nat.mul_le_mul (hle n) (hle n)
      _ = c * c * (n + 1) ^ (d + d) := by rw [pow_add]; ring
  have hfacPB : PolynomiallyBounded (fun n => 2 * Qs n * (Qrun n + Bout n)) := by
    obtain ⟨c₁, d₁, h₁⟩ := polynomiallyBounded_iff_le.mp hQs
    obtain ⟨c₂, d₂, h₂⟩ := polynomiallyBounded_iff_le.mp hQrun
    obtain ⟨c₃, d₃, h₃⟩ := polynomiallyBounded_iff_le.mp hBout
    refine polynomiallyBounded_iff_le.mpr
      ⟨2 * c₁ * (c₂ + c₃), d₁ + max d₂ d₃, fun n => ?_⟩
    have hsum : Qrun n + Bout n ≤ (c₂ + c₃) * (n + 1) ^ max d₂ d₃ := by
      have hp₂ : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₂ d₃ :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hp₃ : (n + 1) ^ d₃ ≤ (n + 1) ^ max d₂ d₃ :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      calc Qrun n + Bout n
          ≤ c₂ * (n + 1) ^ d₂ + c₃ * (n + 1) ^ d₃ := Nat.add_le_add (h₂ n) (h₃ n)
        _ ≤ c₂ * (n + 1) ^ max d₂ d₃ + c₃ * (n + 1) ^ max d₂ d₃ :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hp₂) (Nat.mul_le_mul_left _ hp₃)
        _ = (c₂ + c₃) * (n + 1) ^ max d₂ d₃ := by ring
    calc 2 * Qs n * (Qrun n + Bout n)
        ≤ 2 * (c₁ * (n + 1) ^ d₁) * ((c₂ + c₃) * (n + 1) ^ max d₂ d₃) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (h₁ n)) hsum
      _ = 2 * c₁ * (c₂ + c₃) * (n + 1) ^ (d₁ + max d₂ d₃) := by rw [pow_add]; ring
  have hterm2 : Negligible (fun n =>
      ((Qs n).choose 2 : ℝ≥0) / ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0)) :=
    Negligible.polynomiallyBounded_div hchoosePB horder
  have hterm3 : Negligible (fun n =>
      ((2 * Qs n * (Qrun n + Bout n) : ℕ) : ℝ≥0) *
        coCdhAdvantage (P.G₀.order (desc n)) (P.G₀.generator (desc n)) (P.G₁.generator (desc n))
          (coCdhReduction P (desc n) (base n) (A n) (Qs n) (Qrun n + Bout n))) :=
    hcoCdh.polynomiallyBounded_mul hfacPB
  refine negligible_of_le ((hbase.add hterm2).add hterm3) fun n => ?_
  refine (succProbability_croppableEufCmaGame_le P (desc n) (base n) (A n) (hA n)).trans ?_
  refine add_le_add le_rfl ?_
  have hratio : ((P.G₀.order (desc n) : ℝ≥0) / ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0)) ≤ 2 := by
    have hge2 : 2 ≤ P.G₀.order (desc n) := (P.G₀.prime_order (desc n)).two_le
    have hpos : (0 : ℝ≥0) < ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 0 < P.G₀.order (desc n) - 1 by omega)
    rw [div_le_iff₀ hpos]
    exact_mod_cast (show P.G₀.order (desc n) ≤ 2 * (P.G₀.order (desc n) - 1) by omega)
  have hmul :
      ((P.G₀.order (desc n) : ℝ≥0) / ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0)) *
        (Qs n : ℝ≥0) * ((Qrun n + Bout n : ℕ) : ℝ≥0) ≤
      ((2 * Qs n * (Qrun n + Bout n) : ℕ) : ℝ≥0) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio zero_le) zero_le
  exact mul_le_mul_of_nonneg_right hmul zero_le

end Asymptotic

end Papers.arxiv_2512_01845
