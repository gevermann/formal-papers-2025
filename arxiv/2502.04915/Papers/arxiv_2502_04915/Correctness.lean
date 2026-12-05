module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz,
   Syed Rafiul Hussain, "Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol",
   arXiv:2502.04915, https://arxiv.org/abs/2502.04915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04915.Defs

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Correctness, Additive Key Properties, and Algebraic Extraction for `E2IBS`

Establishes the algebraic and completeness foundations of Algorithms 1 and 2 in
`arXiv:2502.04915`:

- **Algorithm 1 completeness (`e2ibs_schnorr_equation`, `e2ibsScheme_correct`)**: Schnorr
  signing-verification cancellation and honest extraction, signing, and verification under the
  shared two-random-oracle model always accept.
- **Algorithm 2 ARIS verification & additive key composition (`lawfulExtract_arisPartialKeyVerify`,
  `cmpKey_effectivePK_eq`, `lawfulKeyGen_e2ibs_verify`)**: honest PKG partial keys satisfy the
  ARIS verification equation (`main.tex:487`), combining `x_U = u₁ + z_U` yields a valid `E2IBS`
  signing key, and distinct sequence numbers yield domain-separated `H₁` inputs
  (`lawfulExtractWithSeq_input_ne`).
- **Single point of failure in Algorithm 1 (`alg1_single_point_of_failure`)**: a compromised PKG
  knowing `msk` forges valid Algorithm 1 signatures for any `(U, m)` with probability `1`
  (`main.tex:486-487`).
- **`Z_{j*}`-embedding algebraic extraction and `k`-combinatorial bounds**: single-fork and
  double-fork ECDL extraction lemmas (`e2ibs_zStar_singleFork_extract`,
  `e2ibs_zStar_doubleFork_extract`) and the combinatorial multiset-collision bound
  `k! / t^k ≤ 1 / C(t, k) ≤ 1 / 2^κ` (`factorial_div_pow_le_inv_two_pow_kappa`,
  `main.tex:351, 362, 466-478`).
-/

public section

namespace Papers.arxiv_2502_04915

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature

/-! ## Core Algebraic Identities -/

/-- The scalar sum `∑_i z_{j_i}` lifts to the master public-key sum `∑_i (z_{j_i} • P)`. -/
theorem e2ibsSecKeySum_smul {p t k : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (z : Fin t → ZMod p) (idx : Fin k → Fin t) :
    e2ibsSecKeySum z idx • P = e2ibsPubKeySum (fun i => z i • P) idx := by
  simp only [e2ibsSecKeySum_eq_sum, e2ibsPubKeySum_eq_sum, Finset.sum_smul]

/-- Key-consistency relation for Algorithm 1 (`alg:IBS`, `main.tex:377, 397`):
`(∑_i z_{j_i} + u) • P = ∑_i Z_{j_i} + u • P`. -/
theorem e2ibs_key_relation {p t k : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (z : Fin t → ZMod p) (idx : Fin k → Fin t) (u : ZMod p) :
    (e2ibsSecKeySum z idx + u) • P = e2ibsEffectivePK (fun i => z i • P) idx (u • P) := by
  rw [add_smul, e2ibsSecKeySum_smul, e2ibsEffectivePK_eq_add]

/-- Schnorr signing-verification cancellation (`alg:IBS`, `main.tex:386, 397`):
if `sk • P = pk` and `s = r - ι h * sk`, then `s • P + ι h • pk = r • P`. -/
theorem e2ibs_schnorr_equation {p : ℕ} {G Ch : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) {sk r : ZMod p} {pk : G} (hpk : sk • P = pk) (h : Ch) :
    (r - ι h * sk) • P + ι h • pk = r • P := by
  rw [← hpk, smul_smul, sub_smul, sub_add_cancel]

private theorem mem_support_oracle_of_lookup {Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {q : Query} {cache : List (Query × Digest)} {d : Digest}
    (h : cache.lookup q = some d) {res : Digest × List (Query × Digest)}
    (hres : res ∈ (oracle Digest q cache).support) : res = (d, cache) := by
  have hrun : oracle Digest q cache = PMF.pure (d, cache) := run_oracle_of_lookup_eq_some h
  rw [hrun, PMF.mem_support_pure_iff] at hres
  exact hres

/-! ## Algorithm 1 Completeness (`alg:IBS`, `main.tex:356-402`) -/

/-- **Algorithm 1 completeness**: for any PRF `F`, every honestly extracted user key and honest
`E2IBS` signature verifies with probability `1` under the shared random oracles `H₁, H₂`. -/
theorem e2ibsScheme_correct {p t k : ℕ} [NeZero p] [NeZero t] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).Correct := by
  intro keys hkeys u ecoins _ caches ext hext m r _ signed hsigned verified hverified
  change ZMod p at r
  obtain ⟨msk, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  simp only [e2ibsScheme_extract, e2ibsExtract_eq_map_query, interpret_map, interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hext
  obtain ⟨res1, hres1, rfl⟩ := hext
  dsimp only [StateT.run] at hres1
  rw [twoOracle_inl] at hres1
  obtain ⟨q1, hq1, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres1
  simp only [e2ibsScheme_sign, e2ibsSign_eq_map_query, interpret_map, interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hsigned
  obtain ⟨res2, hres2, rfl⟩ := hsigned
  dsimp only [StateT.run] at hres2
  rw [twoOracle_inr] at hres2
  obtain ⟨q2, hq2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres2
  have hlook1 : q1.2.lookup (u, F msk (.inr u) • P) = some q1.1 :=
    lookup_of_mem_support_oracle hq1
  have hlook2 : q2.2.lookup (m, r • P) = some q2.1 :=
    lookup_of_mem_support_oracle hq2
  simp only [e2ibsScheme_verify, e2ibsVerify_eq_bind, interpret_bind, interpret_query,
    interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hverified
  obtain ⟨v1, hv1, v2, hv2, hfin⟩ := hverified
  dsimp only [StateT.run] at hv1 hv2
  rw [twoOracle_inl] at hv1
  rw [twoOracle_inr] at hv2
  obtain ⟨⟨idx', c1'⟩, hv1', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv1
  obtain ⟨⟨h', c2'⟩, hv2', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook1 hv1')
  have hR : (r - ι q2.1 * (e2ibsSecKeySum (fun i => F msk (.inl i)) q1.1 + F msk (.inr u))) • P +
      ι q2.1 • e2ibsEffectivePK (fun i => F msk (.inl i) • P) q1.1 (F msk (.inr u) • P) =
      r • P :=
    e2ibs_schnorr_equation P ι (e2ibs_key_relation P (fun i => F msk (.inl i)) q1.1 _) q2.1
  rw [hR] at hv2'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook2 hv2')
  rw [hfin]
  simp

/-! ## Algorithm 2 Correctness, ARIS Verification & Lawful Interception (`alg:IBS_lawful`) -/

/-- **Honest PKG passes ARIS verification (`main.tex:487`)**: any output of `lawfulExtract` with
honest `mpk i = prf (.inl i) • P` satisfies `arisPartialKeyVerify`. -/
theorem lawfulExtract_arisPartialKeyVerify {p t k : ℕ} [NeZero t] {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (prf : Fin t ⊕ ID → ZMod p) (u : ID) (userComm : G)
    (caches : List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch))
    {res : LawfulExtractOutput p G ×
      (List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch))}
    (hres : res ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      (lawfulExtract (Msg := Msg) (Ch := Ch) P prf u userComm)).run caches).support) :
    ∃ idx, res.2.1.lookup (u, res.1.combinedComm) = some idx ∧
      arisPartialKeyVerify P (fun i => prf (.inl i) • P) userComm idx res.1 = true := by
  simp only [lawfulExtract_eq_map_query, interpret_map, interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hres
  obtain ⟨⟨idx, c1'⟩, h1, hfin⟩ := hres
  dsimp only [StateT.run] at h1
  rw [twoOracle_inl] at h1
  obtain ⟨⟨d, c1''⟩, hd, hmap⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
  rw [← hfin]
  refine ⟨d, lookup_of_mem_support_oracle hd, ?_⟩
  simp only [arisPartialKeyVerify_eq_decide, decide_eq_true_eq, add_smul, e2ibsSecKeySum_smul,
    and_self]

/-- **Additive key composition (`alg:IBS_lawful`, `main.tex:406, 443, 487`)**: if the PKG's
partial key passes `arisPartialKeyVerify`, then `x_U = u₁ + z_U` satisfies the exact `E2IBS`
public-key equation `x_U • P = ∑_i mpk(idx_i) + C_U`. -/
theorem cmpKey_effectivePK_eq {p t k : ℕ} {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (mpk : Fin t → G) (u₁ : ZMod p) (idx : Fin k → Fin t)
    (out : LawfulExtractOutput p G)
    (haris : arisPartialKeyVerify P mpk (u₁ • P) idx out = true) :
    cmpKey u₁ out.partialSecret • P = e2ibsEffectivePK mpk idx out.combinedComm := by
  simp only [arisPartialKeyVerify_eq_decide, decide_eq_true_eq] at haris
  obtain ⟨hz, hc⟩ := haris
  rw [cmpKey_eq_add, add_smul, hz, e2ibsEffectivePK_eq_add, hc]
  abel

/-- **Algorithm 2 end-to-end signing/verification completeness**: whenever the user's commitment
`Q_U = u₁ • P` and the PKG's partial key `out` pass `arisPartialKeyVerify` for the cached
`H₁(u, C_U) = idx`, any `E2IBS` signature generated with `x_U = cmpKey u₁ out.partialSecret`
verifies under `e2ibsVerify`. -/
theorem lawfulKeyGen_e2ibs_verify {p t k : ℕ} [NeZero t] {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G) (u : ID) (u₁ : ZMod p)
    (idx : Fin k → Fin t) (out : LawfulExtractOutput p G)
    (haris : arisPartialKeyVerify P mpk (u₁ • P) idx out = true)
    (caches : List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch))
    (hcache : caches.1.lookup (u, out.combinedComm) = some idx)
    (m : Msg) (r : ZMod p)
    {signed : (ZMod p × Ch) × (List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch))}
    (hsigned : signed ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      (e2ibsSign (t := t) (k := k) (ID := ID) P ι (cmpKey u₁ out.partialSecret) m r)).run
      caches).support)
    {verified : Bool × (List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch))}
    (hverified : verified ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      (e2ibsVerify P ι mpk u out.combinedComm m signed.1)).run signed.2).support) :
    verified.1 = true := by
  simp only [e2ibsSign_eq_map_query, interpret_map, interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hsigned
  obtain ⟨res2, hres2, rfl⟩ := hsigned
  dsimp only [StateT.run] at hres2
  rw [twoOracle_inr] at hres2
  obtain ⟨q2, hq2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres2
  have hlook2 : q2.2.lookup (m, r • P) = some q2.1 := lookup_of_mem_support_oracle hq2
  simp only [e2ibsVerify_eq_bind, interpret_bind, interpret_query, interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hverified
  obtain ⟨v1, hv1, v2, hv2, hfin⟩ := hverified
  dsimp only [StateT.run] at hv1 hv2
  rw [twoOracle_inl] at hv1
  rw [twoOracle_inr] at hv2
  obtain ⟨⟨idx', c1'⟩, hv1', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv1
  obtain ⟨⟨h', c2'⟩, hv2', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hcache hv1')
  have hR : (r - ι q2.1 * cmpKey u₁ out.partialSecret) • P +
      ι q2.1 • e2ibsEffectivePK mpk idx' out.combinedComm = r • P :=
    e2ibs_schnorr_equation P ι (cmpKey_effectivePK_eq P mpk u₁ idx' out haris) q2.1
  dsimp only at hv2'
  rw [hR] at hv2'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook2 hv2')
  rw [hfin]
  simp

/-- **Fine-grained lawful interception domain separation (`main.tex:408, 527`)**: distinct
sequence numbers `seq₁ ≠ seq₂` yield distinct `H₁` inputs `((u, seq₁), C₁) ≠ ((u, seq₂), C₂)`,
binding each reissued key to its sequence number. -/
theorem lawfulExtractWithSeq_input_ne {ID G : Type*} (u : ID) {seq₁ seq₂ : ℕ}
    (hseq : seq₁ ≠ seq₂) (C₁ C₂ : G) :
    ((u, seq₁), C₁) ≠ ((u, seq₂), C₂) := by
  intro h
  exact hseq (congrArg (fun x => x.1.2) h)

/-! ## Algorithm 1 Single Point of Failure (`main.tex:486-487`) -/

/-- **Compromised PKG forgery in Algorithm 1 (`main.tex:486-487`)**: in Algorithm 1, any party
holding the master secret `msk` (hence `z_i = F msk (.inl i)` and `u_U = F msk (.inr U)`) can
directly compute `x_U` and forge a signature on any target identity `uTarget` and message
`mTarget` without ever querying `O_Corrupt` or `O_Sign`, succeeding with probability `1`. -/
@[expose] noncomputable def alg1CompromisedPKGForger {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) (prf : Fin t ⊕ ID → ZMod p)
    (uTarget : ID) (mTarget : Msg) (r : ZMod p) :
    IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let uVal := prf (.inr uTarget)
    let comm := uVal • P
    let idx ← OracleComp.query (spec := IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (.hash1 (uTarget, comm))
    let sk := e2ibsSecKeySum (fun i => prf (.inl i)) idx + uVal
    let h ← OracleComp.query (spec := IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (.hash2 (mTarget, r • P))
    return (uTarget, mTarget, (r - ι h * sk, h))

/-- **Single point of failure of Algorithm 1 (`main.tex:486-487`)**: against any fixed master key
`msk`, the compromised-PKG forger makes `0` corruption queries and `0` signing queries and wins
the EU-CMA verification and freshness check with probability `1`. -/
theorem alg1_single_point_of_failure {p t k : ℕ} [NeZero p] [NeZero t]
    {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) (msk : Key)
    (uTarget : ID) (mTarget : Msg) (r : ZMod p) :
    let mpk : Fin t → G := fun i => F msk (.inl i) • P
    let A := alg1CompromisedPKGForger (k := k) P ι (F msk) uTarget mTarget r
    let game : Game := do
      let ((uStar, mStar, sigStar), st) ←
        (interpret (ibsHandler (e2ibsScheme (k := k) P ι F) msk)
          (A.forge mpk ())).run ⟨[], [], [], [], []⟩
      let (pairStar, st') ← ibsExtractCached (e2ibsScheme (k := k) P ι F) msk uStar st
      let (ok, _) ← (interpret (twoOracle (Fin k → Fin t) Ch)
        ((e2ibsScheme (k := k) P ι F).verify mpk uStar pairStar.2 mStar sigStar)).run
        (st'.h1Cache, st'.h2Cache)
      return (ok && !st'.corrupted.contains uStar && !st'.signed.contains (uStar, mStar))
    Game.succProbability game = 1 := by
  intro mpk A game
  have hsupp : ∀ b ∈ game.support, b = true := by
    intro b hb
    simp only [game, A, alg1CompromisedPKGForger, interpret_bind, interpret_query, interpret_pure,
      StateT.run_bind, StateT.run_pure, e2ibsScheme_verify, e2ibsVerify_eq_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
    obtain ⟨w, hw, ⟨pairStar, st'⟩, hext, ⟨ok, caches'⟩, hver, rfl⟩ := hb
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hw
    dsimp only [StateT.run] at hw1 hw2
    rw [ibsHandler_hash1] at hw1
    rw [ibsHandler_hash2] at hw2
    obtain ⟨⟨idx, c1⟩, hq1, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw1
    obtain ⟨⟨h, c2⟩, hq2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw2
    dsimp only at hext hver ⊢
    have hlook1 : c1.lookup (uTarget, F msk (.inr uTarget) • P) = some idx :=
      lookup_of_mem_support_oracle hq1
    have hlook2 : c2.lookup (mTarget, r • P) = some h :=
      lookup_of_mem_support_oracle hq2
    rw [ibsExtractCached_e2ibs_none P ι F msk uTarget _ List.lookup_nil,
      PMF.mem_support_map_iff] at hext
    obtain ⟨⟨idx1, c1'⟩, hq1', hst'⟩ := hext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook1 hq1')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst'
    dsimp only at hver ⊢
    obtain ⟨v1, hv1, v2, hv2, hok⟩ := hver
    dsimp only [StateT.run] at hv1 hv2
    rw [twoOracle_inl] at hv1
    rw [twoOracle_inr] at hv2
    obtain ⟨⟨idx2, c1''⟩, hq1'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv1
    obtain ⟨⟨h', c2''⟩, hq2', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook1 hq1'')
    have hR : (r - ι h * (e2ibsSecKeySum (fun i => F msk (.inl i)) idx2 + F msk (.inr uTarget))) •
        P + ι h • e2ibsEffectivePK mpk idx2 (F msk (.inr uTarget) • P) = r • P :=
      e2ibs_schnorr_equation P ι (e2ibs_key_relation P (fun i => F msk (.inl i)) idx2 _) h
    dsimp only at hq2'
    rw [hR] at hq2'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_oracle_of_lookup hlook2 hq2')
    have hok1 : ok = true := by
      have h1 := (Prod.mk.inj hok).1
      simpa using h1
    simp [hok1]
  have hgame : game = PMF.pure true := by
    ext b
    cases b with
    | false =>
      rw [PMF.pure_apply_of_ne _ _ (by decide)]
      by_contra hne
      exact Bool.false_ne_true (hsupp false ((PMF.mem_support_iff game false).mpr hne))
    | true =>
      rw [PMF.pure_apply_self]
      have hsum := game.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hsum
      have hf : game false = 0 := by
        by_contra hne
        exact Bool.false_ne_true (hsupp false ((PMF.mem_support_iff game false).mpr hne))
      rw [hf, add_zero] at hsum
      exact hsum
  simp [Game.succProbability, hgame]

/-! ## `Z_{j*}`-Embedding Algebraic Extraction & Combinatorial Bounds (`main.tex:351, 466-478`) -/

/-- Multiplicity of target index `jStar : Fin t` in an `H₁` output tuple `idx : Fin k → Fin t`. -/
@[expose] def indexMult {t k : ℕ} (jStar : Fin t) (idx : Fin k → Fin t) : ℕ :=
  (Finset.univ.filter fun i : Fin k => idx i = jStar).card

/-- The multiplicity of any index in a `k`-tuple is at most `k`. -/
theorem indexMult_le {t k : ℕ} (jStar : Fin t) (idx : Fin k → Fin t) :
    indexMult jStar idx ≤ k := by
  simpa [indexMult] using Finset.card_le_univ (Finset.univ.filter fun i : Fin k => idx i = jStar)

/-- Splitting the public-key sum `∑_i mpk (idx i)` into the target index `jStar` contribution
and the remaining known-exponent indices (`main.tex:466, 478`). -/
theorem e2ibsPubKeySum_split {p t k : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (mpk : Fin t → G) (jStar : Fin t) (idx : Fin k → Fin t) :
    e2ibsPubKeySum mpk idx =
      (indexMult jStar idx : ZMod p) • mpk jStar +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i ≠ jStar), mpk (idx i) := by
  rw [e2ibsPubKeySum_eq_sum]
  unfold indexMult
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => idx i = jStar)]
  congr 1
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i = jStar), mpk (idx i)
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => idx i = jStar), mpk jStar :=
        Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi]
    _ = (Finset.univ.filter (fun i : Fin k => idx i = jStar)).card • mpk jStar :=
        Finset.sum_const _
    _ = ((Finset.univ.filter (fun i : Fin k => idx i = jStar)).card : ZMod p) • mpk jStar :=
        (Nat.cast_smul_eq_nsmul (ZMod p) _ _).symm

/-- **Single-fork ECDL extraction with `Z_{j*}`-embedding (`main.tex:466-478`)**: when
`mpk jStar = ZStar`, `mpk j = z j • P` for `j ≠ jStar`, and `comm = u • P` with known `u`, two
valid forgeries `(s₁, h₁)` and `(s₂, h₂)` on the same commitment point `R'` with `h₁ ≠ h₂`
and `1 ≤ indexMult jStar idx ≤ k < p` recover `zStar` with `zStar • P = ZStar`. -/
theorem e2ibs_zStar_singleFork_extract {p t k : ℕ} [Fact p.Prime] {G Ch : Type*}
    [AddCommGroup G] [Module (ZMod p) G]
    (P ZStar : G) (ι : Ch ↪ ZMod p) (jStar : Fin t)
    (z : Fin t → ZMod p) (mpk : Fin t → G)
    (hmpk_star : mpk jStar = ZStar)
    (hmpk_other : ∀ j, j ≠ jStar → mpk j = z j • P)
    (idx : Fin k → Fin t) (hmult_pos : 0 < indexMult jStar idx) (hk_lt : k < p)
    (u s₁ s₂ : ZMod p) (h₁ h₂ : Ch) (hne : h₁ ≠ h₂)
    (hfork : s₁ • P + ι h₁ • e2ibsEffectivePK mpk idx (u • P) =
      s₂ • P + ι h₂ • e2ibsEffectivePK mpk idx (u • P)) :
    let c : ZMod p := indexMult jStar idx
    let knownSum : ZMod p :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i ≠ jStar), z (idx i)
    let xStar : ZMod p := (ι h₁ - ι h₂)⁻¹ * (s₂ - s₁)
    (c⁻¹ * (xStar - knownSum - u)) • P = ZStar := by
  intro c knownSum xStar
  have hdh : ι h₁ - ι h₂ ≠ 0 := sub_ne_zero.mpr (ι.injective.ne hne)
  have hc_lt : indexMult jStar idx < p := lt_of_le_of_lt (indexMult_le jStar idx) hk_lt
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hdvd : p ∣ indexMult jStar idx := (ZMod.natCast_eq_zero_iff _ _).mp hc0
    exact absurd (Nat.le_of_dvd hmult_pos hdvd) (not_le.mpr hc_lt)
  have hpk : xStar • P = e2ibsEffectivePK mpk idx (u • P) := by
    have hsub : (ι h₁ - ι h₂) • e2ibsEffectivePK mpk idx (u • P) = (s₂ - s₁) • P := by
      rw [sub_smul, sub_smul]
      exact eq_sub_of_add_eq (by
        have := eq_sub_of_add_eq' hfork
        rw [this]; abel)
    calc xStar • P
        = (ι h₁ - ι h₂)⁻¹ • ((s₂ - s₁) • P) := by rw [smul_smul]
      _ = (ι h₁ - ι h₂)⁻¹ • ((ι h₁ - ι h₂) • e2ibsEffectivePK mpk idx (u • P)) := by rw [hsub]
      _ = e2ibsEffectivePK mpk idx (u • P) := by rw [smul_smul, inv_mul_cancel₀ hdh, one_smul]
  have hknown : ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i ≠ jStar), mpk (idx i) =
      knownSum • P := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hmpk_other (idx i) hi
  have hsplit : e2ibsEffectivePK mpk idx (u • P) = c • ZStar + (knownSum + u) • P := by
    rw [e2ibsEffectivePK_eq_add, e2ibsPubKeySum_split (p := p) mpk jStar idx, hmpk_star, hknown,
      add_smul]
    abel
  have hcZ : c • ZStar = (xStar - knownSum - u) • P := by
    rw [hsplit] at hpk
    rw [sub_sub, sub_smul]
    exact eq_sub_of_add_eq hpk.symm
  calc (c⁻¹ * (xStar - knownSum - u)) • P
      = c⁻¹ • ((xStar - knownSum - u) • P) := by rw [smul_smul]
    _ = c⁻¹ • (c • ZStar) := by rw [hcZ]
    _ = ZStar := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- **Double-fork ECDL extraction for arbitrary (adversarial) commitments `comm`**: given two
extracted secret keys `x₁, x₂` for the same commitment `comm` under two `H₁` index tuples
`idx₁, idx₂` with distinct target multiplicities `indexMult jStar idx₁ ≠ indexMult jStar idx₂`
(and `k < p`), subtracting the two equations cancels `comm` completely and recovers `zStar` with
`zStar • P = ZStar`. -/
theorem e2ibs_zStar_doubleFork_extract {p t k : ℕ} [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod p) G]
    (P ZStar comm : G) (jStar : Fin t) (z : Fin t → ZMod p) (mpk : Fin t → G)
    (hmpk_star : mpk jStar = ZStar)
    (hmpk_other : ∀ j, j ≠ jStar → mpk j = z j • P)
    (idx₁ idx₂ : Fin k → Fin t) (hmult_ne : indexMult jStar idx₁ ≠ indexMult jStar idx₂)
    (hk_lt : k < p) {x₁ x₂ : ZMod p}
    (hx₁ : x₁ • P = e2ibsEffectivePK mpk idx₁ comm)
    (hx₂ : x₂ • P = e2ibsEffectivePK mpk idx₂ comm) :
    let dc : ZMod p := (indexMult jStar idx₁ : ZMod p) - (indexMult jStar idx₂ : ZMod p)
    let known₁ : ZMod p :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx₁ i ≠ jStar), z (idx₁ i)
    let known₂ : ZMod p :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx₂ i ≠ jStar), z (idx₂ i)
    (dc⁻¹ * ((x₁ - x₂) - (known₁ - known₂))) • P = ZStar := by
  intro dc known₁ known₂
  have hdc_ne : dc ≠ 0 := by
    intro h0
    have heq : (indexMult jStar idx₁ : ZMod p) = (indexMult jStar idx₂ : ZMod p) :=
      sub_eq_zero.mp h0
    have hlt₁ : indexMult jStar idx₁ < p := lt_of_le_of_lt (indexMult_le jStar idx₁) hk_lt
    have hlt₂ : indexMult jStar idx₂ < p := lt_of_le_of_lt (indexMult_le jStar idx₂) hk_lt
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact hmult_ne hval
  have hknown (idx : Fin k → Fin t) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i ≠ jStar), mpk (idx i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => idx i ≠ jStar), z (idx i)) • P := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hmpk_other (idx i) hi
  have h1 : x₁ • P = (indexMult jStar idx₁ : ZMod p) • ZStar + known₁ • P + comm := by
    rw [hx₁, e2ibsEffectivePK_eq_add, e2ibsPubKeySum_split (p := p) mpk jStar idx₁, hmpk_star,
      hknown]
  have h2 : x₂ • P = (indexMult jStar idx₂ : ZMod p) • ZStar + known₂ • P + comm := by
    rw [hx₂, e2ibsEffectivePK_eq_add, e2ibsPubKeySum_split (p := p) mpk jStar idx₂, hmpk_star,
      hknown]
  have hdiff : dc • ZStar = ((x₁ - x₂) - (known₁ - known₂)) • P := by
    have hsub : (x₁ - x₂) • P = dc • ZStar + (known₁ - known₂) • P := by
      rw [sub_smul, h1, h2, sub_smul, sub_smul]
      abel
    conv_rhs => rw [sub_smul]
    exact eq_sub_of_add_eq hsub.symm
  calc (dc⁻¹ * ((x₁ - x₂) - (known₁ - known₂))) • P
      = dc⁻¹ • (((x₁ - x₂) - (known₁ - known₂)) • P) := by rw [smul_smul]
    _ = dc⁻¹ • (dc • ZStar) := by rw [hdiff]
    _ = ZStar := by rw [smul_smul, inv_mul_cancel₀ hdc_ne, one_smul]

/-- **Combinatorial multiset-collision bound (`main.tex:351, 362`)**: for any fixed `k`-tuple
`idx : Fin k → Fin t`, at most `k!` tuples `idx' : Fin k → Fin t` share the exact same index
multiplicity vector as `idx`. -/
theorem card_same_indexMult_le_factorial {t k : ℕ} (idx : Fin k → Fin t) :
    (Finset.univ.filter fun idx' : Fin k → Fin t =>
      ∀ j : Fin t, indexMult j idx' = indexMult j idx).card ≤ k.factorial := by
  have hsub : (Finset.univ.filter fun idx' : Fin k → Fin t =>
      ∀ j : Fin t, indexMult j idx' = indexMult j idx) ⊆
      Finset.univ.image (fun π : Equiv.Perm (Fin k) => idx ∘ π) := by
    intro idx' hidx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx'
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hfib : ∀ j : Fin t,
        Fintype.card {i : Fin k // idx' i = j} = Fintype.card {i : Fin k // idx i = j} := by
      intro j
      simpa only [Fintype.card_subtype, indexMult] using hidx' j
    let e : ∀ j : Fin t, {i : Fin k // idx' i = j} ≃ {i : Fin k // idx i = j} :=
      fun j => Classical.choice ⟨Fintype.equivOfCardEq (hfib j)⟩
    let π : Equiv.Perm (Fin k) :=
      (Equiv.sigmaFiberEquiv idx').symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv idx))
    refine ⟨π, ?_⟩
    funext i
    simpa [π, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight] using ((e (idx' i)) ⟨i, rfl⟩).property
  calc (Finset.univ.filter fun idx' : Fin k → Fin t =>
        ∀ j : Fin t, indexMult j idx' = indexMult j idx).card
      ≤ (Finset.univ.image (fun π : Equiv.Perm (Fin k) => idx ∘ π)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
    _ = k.factorial := by simp [Fintype.card_perm]

/-- **Connection to the `k`-combinatorial condition `C(t, k) ≥ 2^κ` (`main.tex:351, 362`)**:
`k! / t^k ≤ 1 / C(t, k) ≤ 1 / 2^κ`, bounding the probability that two random `H₁` outputs have
identical multiplicity vectors. -/
theorem factorial_div_pow_le_inv_two_pow_kappa (params : E2IBSParams) :
    (params.k.factorial : ℝ) / (params.t : ℝ) ^ params.k ≤ 1 / (2 : ℝ) ^ params.kappa := by
  have ht_pos : (0 : ℝ) < (params.t : ℝ) ^ params.k :=
    pow_pos (Nat.cast_pos.mpr params.t_pos) _
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ params.kappa := by positivity
  have hmul : params.k.factorial * 2 ^ params.kappa ≤ params.t ^ params.k :=
    calc params.k.factorial * 2 ^ params.kappa
        ≤ params.k.factorial * params.t.choose params.k :=
          Nat.mul_le_mul_left _ params.comb_bound
      _ = params.t.descFactorial params.k :=
          (Nat.descFactorial_eq_factorial_mul_choose params.t params.k).symm
      _ ≤ params.t ^ params.k := Nat.descFactorial_le_pow params.t params.k
  rw [div_le_div_iff₀ ht_pos h2_pos, one_mul]
  exact_mod_cast hmul

end Papers.arxiv_2502_04915
