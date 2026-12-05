module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Thibault, Joseph Lenormand, Catalin
   Hritcu, "Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation
   Proofs", arXiv:2503.19609, https://arxiv.org/abs/2503.19609. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs

/-!
# Secure Compilation Criteria: RSP, RFrSP, and the Proof Technique

Formalizes the trace-based secure compilation criteria and proof-technique reduction from
Sections 2 and 3.1 of Thibault, Lenormand, and Hrițcu (`arXiv:2503.19609`), based on
Abate et al. (2018, 2019).

## Main definitions

- `CompilationChain`: abstract signature of a compilation chain with source/target partial
  programs (and contexts), linking operations, a compiler, and trace-set semantics (`srcTraces`,
  `trgTraces`).
- `CompilationChain.SatisfiesRSP`: Robust Safety Preservation (Definition 1, `def:rsp`).
- `CompilationChain.SatisfiesRFrSP`: Robust Finite-relational Safety Preservation
  (Definition 2, `def:rfrsp`).

## Main results

- `CompilationChain.SatisfiesRFrSP.toRSP`: `RFrSP` implies `RSP` (the `K = 1` specialization).
- `CompilationChain.satisfiesRFrSP_of_proof_technique`: Figure 1 (`fig:proof-technique`) proof
  technique reducing `RFrSP` to multi-trace back-translation, forward compiler correctness,
  recomposition, and backward compiler correctness.
-/

public section

namespace Papers.arxiv_2503_19609

universe u v w

/-- An abstract compilation chain consisting of source and target partial programs/contexts,
linking operations `linkSrc` and `linkTrg`, a compiler `compile`, and trace-set semantics
`srcTraces` and `trgTraces` (Sections 2 and 3.1 of `arXiv:2503.19609`). -/
structure CompilationChain where
  /-- Source-language partial programs and contexts (sets of compartments). -/
  SrcPart : Type u
  /-- Target-language partial programs and contexts (sets of compartments). -/
  TrgPart : Type v
  /-- Finite execution traces. -/
  Trace : Type w
  /-- Linking a source partial program with a source context (`ℙ_S ∪ ℂ_S`). -/
  linkSrc : SrcPart → SrcPart → SrcPart
  /-- Linking a target partial program with a target context (`ℙ_T ∪ ℂ_T`). -/
  linkTrg : TrgPart → TrgPart → TrgPart
  /-- Compilation of a source partial program or context (`ℙ↓`). -/
  compile : SrcPart → TrgPart
  /-- Set of finite traces produced by a whole source program (`{ m | W ⇝_S m }`). -/
  srcTraces : SrcPart → Set Trace
  /-- Set of finite traces produced by a whole target program (`{ m | W ⇝_T m }`). -/
  trgTraces : TrgPart → Set Trace

namespace CompilationChain

/-- Source trace-producing relation (`W ⇝_S m`), i.e. `m ∈ cc.srcTraces W`. -/
@[expose] def srcProduces (cc : CompilationChain.{u, v, w}) (W : cc.SrcPart) (m : cc.Trace) :
    Prop :=
  m ∈ cc.srcTraces W

/-- Target trace-producing relation (`W ⇝_T m`), i.e. `m ∈ cc.trgTraces W`. -/
@[expose] def trgProduces (cc : CompilationChain.{u, v, w}) (W : cc.TrgPart) (m : cc.Trace) :
    Prop :=
  m ∈ cc.trgTraces W

/-- **Definition 1 (`def:rsp`, Section 2)**: *Robust Safety Preservation (RSP)*.
A compilation chain satisfies `RSP` when for every source partial program `P_S`, target context
`C_T`, and finite trace `m`, if `P_S↓ ∪ C_T ⇝ m` then there exists a source context `C_S` such
that `P_S ∪ C_S ⇝ m`. -/
def SatisfiesRSP (cc : CompilationChain.{u, v, w}) : Prop :=
  ∀ (P_S : cc.SrcPart) (C_T : cc.TrgPart) (m : cc.Trace),
    cc.trgProduces (cc.linkTrg (cc.compile P_S) C_T) m →
    ∃ C_S : cc.SrcPart, cc.srcProduces (cc.linkSrc P_S C_S) m

/-- Characterization of `SatisfiesRSP`. -/
theorem satisfiesRSP_iff (cc : CompilationChain.{u, v, w}) :
    cc.SatisfiesRSP ↔
      ∀ (P_S : cc.SrcPart) (C_T : cc.TrgPart) (m : cc.Trace),
        cc.trgProduces (cc.linkTrg (cc.compile P_S) C_T) m →
        ∃ C_S : cc.SrcPart, cc.srcProduces (cc.linkSrc P_S C_S) m :=
  Iff.rfl

/-- **Definition 2 (`def:rfrsp`, Section 3.1)**: *Robust Finite-relational Safety Preservation
(RFrSP)*. A compilation chain satisfies `RFrSP` when for every `K`, every `K`-tuple of source
partial programs `P_1, ..., P_K`, every target context `C_T`, and every `K`-tuple of finite
trace prefixes `m_1, ..., m_K`, if `P_i↓ ∪ C_T ⇝ m_i` for all `i`, then there exists a single
source context `C_S` such that `P_i ∪ C_S ⇝ m_i` for all `i`. -/
def SatisfiesRFrSP (cc : CompilationChain.{u, v, w}) : Prop :=
  ∀ (K : Nat) (P : Fin K → cc.SrcPart) (C_T : cc.TrgPart) (m : Fin K → cc.Trace),
    (∀ i : Fin K, cc.trgProduces (cc.linkTrg (cc.compile (P i)) C_T) (m i)) →
    ∃ C_S : cc.SrcPart, ∀ i : Fin K, cc.srcProduces (cc.linkSrc (P i) C_S) (m i)

/-- Characterization of `SatisfiesRFrSP`. -/
theorem satisfiesRFrSP_iff (cc : CompilationChain.{u, v, w}) :
    cc.SatisfiesRFrSP ↔
      ∀ (K : Nat) (P : Fin K → cc.SrcPart) (C_T : cc.TrgPart) (m : Fin K → cc.Trace),
        (∀ i : Fin K, cc.trgProduces (cc.linkTrg (cc.compile (P i)) C_T) (m i)) →
        ∃ C_S : cc.SrcPart, ∀ i : Fin K, cc.srcProduces (cc.linkSrc (P i) C_S) (m i) :=
  Iff.rfl

/-- `RFrSP` strictly generalizes `RSP`: instantiating `RFrSP` at `K = 1` recovers `RSP`
(Section 2, `fig:proof-technique` discussion). -/
theorem SatisfiesRFrSP.toRSP {cc : CompilationChain.{u, v, w}} (h : cc.SatisfiesRFrSP) :
    cc.SatisfiesRSP := by
  intro P_S C_T m htrg
  obtain ⟨C_S, hsrc⟩ := h 1 (fun _ ↦ P_S) C_T (fun _ ↦ m) (fun _ ↦ htrg)
  exact ⟨C_S, hsrc ⟨0, Nat.zero_lt_one⟩⟩

/-- **Figure 1 (`fig:proof-technique`, Section 3.1)**: Proof technique for `RFrSP` adapted from
Abate et al. (2018). A compilation chain satisfies `RFrSP` if it has:
1. *(I) Multi-trace back-translation*: from target executions `P_i↓ ∪ C_T ⇝ m_i`, produces a
   shared source context `C_S` and source partial programs `P'_i` with `P'_i ∪ C_S ⇝ m_i`;
2. *(II) Forward compiler correctness (with separate compilation)*:
   `P' ∪ C_S ⇝ m → P'↓ ∪ C_S↓ ⇝ m`;
3. *(III) Recomposition*: `P↓ ∪ C_T ⇝ m → P'↓ ∪ C_S↓ ⇝ m → P↓ ∪ C_S↓ ⇝ m`;
4. *(IV) Backward compiler correctness*: `P↓ ∪ C_S↓ ⇝ m → P ∪ C_S ⇝ m`. -/
theorem satisfiesRFrSP_of_proof_technique (cc : CompilationChain.{u, v, w})
    (hBackTranslate :
      ∀ (K : Nat) (P : Fin K → cc.SrcPart) (C_T : cc.TrgPart) (m : Fin K → cc.Trace),
        (∀ i : Fin K, cc.trgProduces (cc.linkTrg (cc.compile (P i)) C_T) (m i)) →
        ∃ (C_S : cc.SrcPart) (P' : Fin K → cc.SrcPart),
          ∀ i : Fin K, cc.srcProduces (cc.linkSrc (P' i) C_S) (m i))
    (hFwdCC :
      ∀ (P' C_S : cc.SrcPart) (m : cc.Trace),
        cc.srcProduces (cc.linkSrc P' C_S) m →
        cc.trgProduces (cc.linkTrg (cc.compile P') (cc.compile C_S)) m)
    (hRecomp :
      ∀ (P P' C_S : cc.SrcPart) (C_T : cc.TrgPart) (m : cc.Trace),
        cc.trgProduces (cc.linkTrg (cc.compile P) C_T) m →
        cc.trgProduces (cc.linkTrg (cc.compile P') (cc.compile C_S)) m →
        cc.trgProduces (cc.linkTrg (cc.compile P) (cc.compile C_S)) m)
    (hBwdCC :
      ∀ (P C_S : cc.SrcPart) (m : cc.Trace),
        cc.trgProduces (cc.linkTrg (cc.compile P) (cc.compile C_S)) m →
        cc.srcProduces (cc.linkSrc P C_S) m) :
    cc.SatisfiesRFrSP := by
  intro K P C_T m hTrg
  -- Step I: Back-translate the family of finite trace prefixes.
  obtain ⟨C_S, P', hSrc'⟩ := hBackTranslate K P C_T m hTrg
  refine ⟨C_S, fun i ↦ ?_⟩
  -- Step II: Forward compiler correctness (with separate compilation).
  have hTrg' := hFwdCC (P' i) C_S (m i) (hSrc' i)
  -- Step III: Recomposition.
  have hRecomp' := hRecomp (P i) (P' i) C_S C_T (m i) (hTrg i) hTrg'
  -- Step IV: Backward compiler correctness.
  exact hBwdCC (P i) C_S (m i) hRecomp'

end CompilationChain

end Papers.arxiv_2503_19609
