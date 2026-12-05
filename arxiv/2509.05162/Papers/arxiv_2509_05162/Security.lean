module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Bottoni, Giulio Zizzo, Stefano
   Braghin, Alberto Trombetta, "Verifiability and Privacy in Federated Learning through
   Context-Hiding Multi-Key Homomorphic Authenticators", arXiv:2509.05162,
   https://arxiv.org/abs/2509.05162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2509_05162.Protocol

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Security Analysis: Malicious Verifiability, Context-Hiding, and Semi-Honest Privacy (Section 4.2)

Formalizes the security analysis of Section 4.2 (`subsec:security_consideration`,
`main.tex:340-360`) of Bottoni, Zizzo, Braghin, and Trombetta (`arXiv:2509.05162`), covering:

1. **Malicious aggregator verifiability (`main.tex:349-359`)**: tight game-based reductions
   from undetected aggregation tampering to multi-column MK-LHA unforgeability, plus exact
   concrete `1 / p` detection bounds on `bilinearMKHomAuth` for additive tampering
   (`x'_agg = x_agg + e`), replacement (`x'_agg = e`), unauthorized signer injection
   (`Eval({σ_k}_{k ∈ S} ∪ {σ_e})`), and client omission.
2. **Phase-2 broadcast context-hiding (`main.tex:165,175,237`)**: perfect and `m * δ`
   statistical context-hiding of the server's broadcast `(X_agg, σ_agg)`.
3. **Semi-honest aggregator privacy (`main.tex:216,307,346-348`) — discrepancy & repair**:
   - In literal Algorithm 1 (`main.tex:216,307`), clients send unmasked-column authenticators
     `σ_j^(k) = Auth(sk_k, x_j^(k))` alongside masked updates while `vk_k` is public on the
     bulletin board. We prove a general distinguishing attack
     (`literalPhase1_semiHonest_advantage_ge`) and concrete `0-sorry` counterexamples on
     `bilinearMKHomAuth` over `ZMod p` achieving advantage `1 - 1 / p` even while the masked
     updates alone have advantage `0`.
   - Under the repaired Phase 1 authenticating masked columns `σ_j^(k) = Auth(sk_k, c_j^(k))`,
     we prove exact zero-advantage semi-honest privacy with ideal masks, exact collusion
     resilience against arbitrary coalitions `C ⊆ S`, and `(S.card.choose 2) * ε` computational
     privacy with PRG masks (`Cslib.Crypto.PRG.Generator`), while preserving full malicious
     verifiability and honest federated averaging.
4. **Joint non-vacuity witness**: unconditional intended-domain witness (`p = 7`, `d = 2`, `m = 2`,
   `|S| = 3`) inhabiting all hypotheses simultaneously under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_05162

open Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open scoped NNReal ENNReal

section MaliciousAggregator

variable {Id R PP MSK SK VK Sig : Type*}

/-- Malicious aggregator adversary (`main.tex:349-357`): given public parameters `pp`,
bulletin-board verification keys `vk : S → VK`, masked update matrices `C`, and client column
authenticators `σ`, outputs a claimed aggregate matrix `X*` and claimed column authenticators
`σ*`. -/
abbrev MaliciousAggregator (Id R PP VK Sig : Type*) (S : Finset Id) (d m : ℕ) :=
  PP → (S → VK) → (S → Matrix (Fin d) (Fin m) R) → (Fin m → S → Sig) →
    PMF (Matrix (Fin d) (Fin m) R × (Fin m → Sig))

/-- Malicious-aggregator cheating game for literal Algorithm 1 (`main.tex:349-358`):
the adversary wins iff every column passes Phase 3 verification under `{vk_u}_{u ∈ S}` while
the broadcast aggregate `X*` differs from the true aggregate `∑ k ∈ S, X k`. -/
noncomputable def vflMaliciousGame [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m) : Game :=
  scheme.setup.bind fun q ↦
    (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
      padDist.bind fun pads ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).bind fun σ ↦
          (adv q.1 (fun u ↦ (keys u).2)
              (fun u ↦ maskMatrix S (symmPad S pads) X u.1) σ).map fun out ↦
            verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
              decide (out.1 ≠ ∑ k ∈ S, X k)

/-- Extract a disagreeing column index from `X* ≠ ∑ k ∈ S, X k` (falling back to `⟨0, hm⟩`). -/
private noncomputable def extractBadCol [AddCommMonoid R] [DecidableEq R] {d m : ℕ}
    (hm : 0 < m) (S : Finset Id) (X : Id → Matrix (Fin d) (Fin m) R)
    (XStar : Matrix (Fin d) (Fin m) R) : Fin m := by
  classical
  exact if h : ∃ j : Fin m, matrixCol XStar j ≠ ∑ u : S, matrixCol (X u.1) j then
    h.choose
  else
    ⟨0, hm⟩

private lemma extractBadCol_spec [AddCommMonoid R] [DecidableEq R] {d m : ℕ}
    (hm : 0 < m) (S : Finset Id) (X : Id → Matrix (Fin d) (Fin m) R)
    {XStar : Matrix (Fin d) (Fin m) R} (hne : XStar ≠ ∑ k ∈ S, X k) :
    matrixCol XStar (extractBadCol hm S X XStar) ≠
      ∑ u : S, matrixCol (X u.1) (extractBadCol hm S X XStar) := by
  classical
  have hex : ∃ j : Fin m, matrixCol XStar j ≠ ∑ u : S, matrixCol (X u.1) j := by
    by_contra hall
    push Not at hall
    apply hne
    rw [matrix_eq_iff_col_eq]
    intro j
    rw [hall j, sum_subtype_matrixCol]
  simp only [extractBadCol, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Tight reduction turning any malicious aggregator `adv` into a multi-column MK-LHA forger:
samples pads internally, executes `adv`, and extracts the tampered column forgery. -/
noncomputable def vflMaliciousToForger [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    {d m : ℕ} (hm : 0 < m) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m) :
    MKHomAuth.MultiColForger Id (Fin d → R) PP VK Sig S m :=
  fun pp vk σ ↦
    padDist.bind fun pads ↦
      (adv pp vk (fun u ↦ maskMatrix S (symmPad S pads) X u.1) σ).map fun out ↦
        let j := extractBadCol hm S X out.1
        (j, matrixCol out.1 j, out.2 j)

/-- **Tight Malicious-Aggregator Verifiability Reduction (`main.tex:349-359`)**:
Any malicious aggregator that fools Phase 3 verification with tampered matrix `X* ≠ ∑ k ∈ S, X k`
directly breaks multi-column MK-LHA unforgeability with at least the same probability. -/
theorem vflMaliciousGame_le_multiColForgery [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ} (hm : 0 < m)
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m) :
    Game.succProbability (vflMaliciousGame scheme S padDist X adv) ≤
      Game.succProbability
        (scheme.multiColForgeryGame S m (fun u j ↦ matrixCol (X u.1) j)
          (vflMaliciousToForger hm S padDist X adv)) := by
  refine Game.succProbability_mono ?_
  rw [vflMaliciousGame, MKHomAuth.multiColForgeryGame_eq]
  refine PMF.bind_apply_mono_on_support _ true fun q _ ↦ ?_
  refine PMF.bind_apply_mono_on_support _ true fun keys _ ↦ ?_
  rw [PMF.bind_comm padDist]
  refine PMF.bind_apply_mono_on_support _ true fun σ _ ↦ ?_
  simp only [vflMaliciousToForger, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ true fun pads _ ↦ ?_
  rw [PMF.map_comp]
  change ((adv q.1 (fun u ↦ (keys u).2) (fun u ↦ maskMatrix S (symmPad S pads) X u.1) σ).bind
    fun out ↦ PMF.pure (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
      decide (out.1 ≠ ∑ k ∈ S, X k))) true ≤ _
  refine PMF.bind_apply_mono_on_support _ true fun out _ ↦ ?_
  by_cases hwin :
      (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
        decide (out.1 ≠ ∑ k ∈ S, X k)) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
    have hcol := (verifyAllColumns_eq_true_iff scheme q.1 S (fun u ↦ (keys u).2)
      out.1 out.2).mp hwin'.1 (extractBadCol hm S X out.1)
    rw [verifyColumn_eq_ver] at hcol
    have hne := extractBadCol_spec hm S X hwin'.2
    have hwin2 :
        (scheme.ver q.1 S (fun u ↦ (keys u).2) (matrixCol out.1 (extractBadCol hm S X out.1))
          (out.2 (extractBadCol hm S X out.1)) &&
          decide (matrixCol out.1 (extractBadCol hm S X out.1) ≠
            ∑ u : S, matrixCol (X u.1) (extractBadCol hm S X out.1))) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨hcol, decide_eq_true hne⟩
    change PMF.pure (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
        decide (out.1 ≠ ∑ k ∈ S, X k)) true ≤
      PMF.pure (scheme.ver q.1 S (fun u ↦ (keys u).2)
          (matrixCol out.1 (extractBadCol hm S X out.1))
          (out.2 (extractBadCol hm S X out.1)) &&
        decide (matrixCol out.1 (extractBadCol hm S X out.1) ≠
          ∑ u : S, matrixCol (X u.1) (extractBadCol hm S X out.1))) true
    rw [hwin, hwin2]
  · simp only [Bool.not_eq_true] at hwin
    rw [hwin]
    simp

/-- **Malicious Aggregator Soundness Corollary (`main.tex:349-359`)**:
If the MK-LHA scheme is `(Admissible, ε)`-unforgeable and the reduction is admissible, then
a malicious aggregator can cause clients to accept a tampered aggregate with probability at
most `ε`. -/
theorem vflMalicious_soundness_of_unforgeable [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ} (hm : 0 < m)
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m)
    (Admissible : MKHomAuth.MultiColForger Id (Fin d → R) PP VK Sig S m → Prop) (ε : ℝ≥0)
    (huf : scheme.Unforgeable S m (fun u j ↦ matrixCol (X u.1) j) Admissible ε)
    (hadm : Admissible (vflMaliciousToForger hm S padDist X adv)) :
    Game.succProbability (vflMaliciousGame scheme S padDist X adv) ≤ ε :=
  (vflMaliciousGame_le_multiColForgery hm scheme S padDist X adv).trans
    (huf.succProbability_le hadm)

/-- Malicious-aggregator cheating game for the **repaired** protocol where clients authenticate
their masked columns `c_j^(k)` instead of unmasked `x_j^(k)`. -/
noncomputable def vflRepairedMaliciousGame [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m) : Game :=
  padDist.bind fun pads ↦
    let C := fun k ↦ maskMatrix S (symmPad S pads) X k
    scheme.setup.bind fun q ↦
      (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (C u.1) j)).bind fun σ ↦
          (adv q.1 (fun u ↦ (keys u).2) (fun u ↦ C u.1) σ).map fun out ↦
            verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
              decide (out.1 ≠ ∑ k ∈ S, X k)

/-- Fixed-pad reduction for the repaired protocol: converts a malicious aggregator into an
MK-LHA forger on the masked matrix profile `C k = maskMatrix S (symmPad S pads) X k`. -/
noncomputable def vflRepairedToForger [LinearOrder Id] [AddCommGroup R] [DecidableEq R]
    {d m : ℕ} (hm : 0 < m) (S : Finset Id)
    (pads : OrderedPair S → Matrix (Fin d) (Fin m) R)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m) :
    MKHomAuth.MultiColForger Id (Fin d → R) PP VK Sig S m :=
  fun pp vk σ ↦
    (adv pp vk (fun u ↦ maskMatrix S (symmPad S pads) X u.1) σ).map fun out ↦
      let j := extractBadCol hm S (maskMatrix S (symmPad S pads) X) out.1
      (j, matrixCol out.1 j, out.2 j)

/-- **Malicious Aggregator Soundness of the Repaired Protocol**:
Because pairwise masks cancel column-wise (`∑ k ∈ S, C k = ∑ k ∈ S, X k`), authenticating
masked columns preserves the exact same unforgeability guarantee against malicious aggregators. -/
theorem vflRepairedMalicious_soundness_of_unforgeable [LinearOrder Id] [AddCommGroup R]
    [DecidableEq R] [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ} (hm : 0 < m)
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (padDist : PMF (OrderedPair S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R)
    (adv : MaliciousAggregator Id R PP VK Sig S d m)
    (Admissible : MKHomAuth.MultiColForger Id (Fin d → R) PP VK Sig S m → Prop) (ε : ℝ≥0)
    (huf : ∀ pads ∈ padDist.support,
      scheme.Unforgeable S m
        (fun u j ↦ matrixCol (maskMatrix S (symmPad S pads) X u.1) j) Admissible ε)
    (hadm : ∀ pads ∈ padDist.support,
      Admissible (vflRepairedToForger hm S pads X adv)) :
    Game.succProbability (vflRepairedMaliciousGame scheme S padDist X adv) ≤ ε := by
  have hle :
      vflRepairedMaliciousGame scheme S padDist X adv true ≤ (ε : ℝ≥0∞) := by
    rw [vflRepairedMaliciousGame]
    refine PMF.bind_apply_le_on_support padDist fun pads hpads ↦ ?_
    let C := maskMatrix S (symmPad S pads) X
    have hsumC : ∑ k ∈ S, C k = ∑ k ∈ S, X k := by
      rw [← unmaskMatrix_eq_sum]
      exact unmaskMatrix_maskMatrix S (symmPad S pads)
        (fun u _ v _ ↦ symmPad_symm S pads u v) X
    have hstep :
        (scheme.setup.bind fun q ↦
          (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
            (PMF.pi fun j : Fin m ↦
              PMF.pi fun u : S ↦ scheme.auth q.1 (keys u).1 (matrixCol (C u.1) j)).bind fun σ ↦
              (adv q.1 (fun u ↦ (keys u).2) (fun u ↦ C u.1) σ).map fun out ↦
                verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
                  decide (out.1 ≠ ∑ k ∈ S, X k)) true ≤
        scheme.multiColForgeryGame S m (fun u j ↦ matrixCol (C u.1) j)
          (vflRepairedToForger hm S pads X adv) true := by
      rw [MKHomAuth.multiColForgeryGame_eq]
      refine PMF.bind_apply_mono_on_support _ true fun q _ ↦ ?_
      refine PMF.bind_apply_mono_on_support _ true fun keys _ ↦ ?_
      refine PMF.bind_apply_mono_on_support _ true fun σ _ ↦ ?_
      simp only [vflRepairedToForger, PMF.map_comp]
      change ((adv q.1 (fun u ↦ (keys u).2) (fun u ↦ C u.1) σ).bind fun out ↦
        PMF.pure (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
          decide (out.1 ≠ ∑ k ∈ S, X k))) true ≤ _
      refine PMF.bind_apply_mono_on_support _ true fun out _ ↦ ?_
      by_cases hwin :
          (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
            decide (out.1 ≠ ∑ k ∈ S, X k)) = true
      · have hwin' := hwin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
        have hneC : out.1 ≠ ∑ k ∈ S, C k := hsumC.symm ▸ hwin'.2
        have hcol := (verifyAllColumns_eq_true_iff scheme q.1 S (fun u ↦ (keys u).2)
          out.1 out.2).mp hwin'.1 (extractBadCol hm S C out.1)
        rw [verifyColumn_eq_ver] at hcol
        have hne := extractBadCol_spec hm S C hneC
        have hwin2 :
            (scheme.ver q.1 S (fun u ↦ (keys u).2) (matrixCol out.1 (extractBadCol hm S C out.1))
              (out.2 (extractBadCol hm S C out.1)) &&
              decide (matrixCol out.1 (extractBadCol hm S C out.1) ≠
                ∑ u : S, matrixCol (C u.1) (extractBadCol hm S C out.1))) = true :=
          Bool.and_eq_true _ _ |>.mpr ⟨hcol, decide_eq_true hne⟩
        change PMF.pure (verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2) out.1 out.2 &&
            decide (out.1 ≠ ∑ k ∈ S, X k)) true ≤
          PMF.pure (scheme.ver q.1 S (fun u ↦ (keys u).2)
              (matrixCol out.1 (extractBadCol hm S C out.1))
              (out.2 (extractBadCol hm S C out.1)) &&
            decide (matrixCol out.1 (extractBadCol hm S C out.1) ≠
              ∑ u : S, matrixCol (C u.1) (extractBadCol hm S C out.1))) true
        rw [hwin, hwin2]
      · simp only [Bool.not_eq_true] at hwin
        rw [hwin]
        simp
    refine hstep.trans ?_
    have hbound := (huf pads hpads).succProbability_le (hadm pads hpads)
    have hcoe := ENNReal.coe_le_coe.mpr hbound
    rwa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at hcoe
  simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hle

section ConcreteBilinearAttacks

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ G_T : Type*}
  [AddCommGroup G₁] [Module (ZMod p) G₁]
  [AddCommGroup G₂] [Module (ZMod p) G₂]
  [AddCommGroup G_T] [Module (ZMod p) G_T]

/-- **Section 4.2.2 Attack 1 — Additive Perturbation (`x'_agg = x_agg + e`, `e ≠ 0`,
`main.tex:352`)**: on `bilinearMKHomAuth`, adding any nonzero error vector `e` to the
aggregated column passes verification with exact probability `1 / p`. -/
theorem bilinear_additiveTamper_prob [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (d : ℕ) (S : Finset Id)
    (x : S → Fin d → ZMod p) (e : Fin d → ZMod p) (he : e ≠ 0) :
    Game.succProbability
      (bilinearTamperGame bp d S S S (Finset.Subset.refl S) (Finset.Subset.refl S)
        x ((∑ u : S, x u) + e)) = (p : ℝ≥0)⁻¹ :=
  bilinearMKHomAuth_tamper_prob bp d S S S (Finset.Subset.refl S) (Finset.Subset.refl S)
    x ((∑ u : S, x u) + e) (Or.inr fun h ↦ he (add_eq_left.mp h))

/-- **Section 4.2.2 Attack 2 — Replacement (`x'_agg = e ≠ x_agg`, `main.tex:352`)**:
replacing the aggregated column with any distinct vector `e` passes verification with exact
probability `1 / p`. -/
theorem bilinear_replacementTamper_prob [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (d : ℕ) (S : Finset Id)
    (x : S → Fin d → ZMod p) (e : Fin d → ZMod p) (he : e ≠ ∑ u : S, x u) :
    Game.succProbability
      (bilinearTamperGame bp d S S S (Finset.Subset.refl S) (Finset.Subset.refl S)
        x e) = (p : ℝ≥0)⁻¹ :=
  bilinearMKHomAuth_tamper_prob bp d S S S (Finset.Subset.refl S) (Finset.Subset.refl S)
    x e (Or.inr he)

/-- **Section 4.2.2 Attack 3 — Unauthorized Signer Injection (`Eval({σ_k}_{k ∈ S} ∪ {σ_e})`,
`main.tex:354-355`)**: injecting an extra signature from any identity `uStar ∉ S` and verifying
against the bulletin-board key set `S` succeeds with exact probability `1 / p` for any claimed
aggregate `x'`. -/
theorem bilinear_unauthorizedInjection_prob [DecidableEq Id] [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (d : ℕ) (S : Finset Id)
    {uStar : Id} (huStar : uStar ∉ S)
    (x : ↥(insert uStar S) → Fin d → ZMod p) (x' : Fin d → ZMod p) :
    Game.succProbability
      (bilinearTamperGame bp d (insert uStar S) S (insert uStar S)
        (Finset.subset_insert uStar S) (Finset.Subset.refl _) x x') = (p : ℝ≥0)⁻¹ := by
  refine bilinearMKHomAuth_tamper_prob bp d (insert uStar S) S (insert uStar S)
    (Finset.subset_insert uStar S) (Finset.Subset.refl _) x x' (Or.inl ?_)
  intro h
  exact huStar (h ▸ Finset.mem_insert_self uStar S)

/-- **Client Omission Detection (`main.tex:94`)**: dropping any honest client `u₀ ∈ S` from the
aggregation passes verification against the bulletin-board set `S` with exact probability `1 / p`
for any claimed aggregate `x'`. -/
theorem bilinear_clientOmission_prob [DecidableEq Id] [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (d : ℕ) (S : Finset Id)
    {u₀ : Id} (hu₀ : u₀ ∈ S)
    (x : S → Fin d → ZMod p) (x' : Fin d → ZMod p) :
    Game.succProbability
      (bilinearTamperGame bp d S S (S.erase u₀)
        (Finset.Subset.refl S) (Finset.erase_subset u₀ S) x x') = (p : ℝ≥0)⁻¹ := by
  refine bilinearMKHomAuth_tamper_prob bp d S S (S.erase u₀)
    (Finset.Subset.refl S) (Finset.erase_subset u₀ S) x x' (Or.inl ?_)
  intro h
  have hmem : u₀ ∈ S.erase u₀ := h.symm ▸ hu₀
  exact (Finset.mem_erase.mp hmem).1 rfl

end ConcreteBilinearAttacks

end MaliciousAggregator

section Phase2ContextHiding

variable {Id R PP MSK SK VK Sig : Type*}

/-- Phase-2 server broadcast distribution `(X_agg, (σ_j)_{j ∈ Fin m})` (`main.tex:237`) given
keys `sk` and matrix profile `X`. -/
noncomputable def phase2BroadcastDist [AddCommMonoid R] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (sk : S → SK)
    (X : Id → Matrix (Fin d) (Fin m) R) :
    PMF (Matrix (Fin d) (Fin m) R × (Fin m → Sig)) :=
  (PMF.pi fun j : Fin m ↦ scheme.evalAuthDist pp S sk (fun u ↦ matrixCol (X u.1) j)).map
    fun σAgg ↦ (∑ k ∈ S, X k, σAgg)

/-- **Phase-2 Broadcast Perfect Context-Hiding (`main.tex:165,175,237`)**:
Under a `PerfectContextHiding` MK-LHA scheme, any two matrix profiles with the same aggregate
sum produce identically distributed Phase-2 server broadcasts `(X_agg, σ_agg)`. -/
theorem phase2Broadcast_perfectContextHiding [AddCommGroup R] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hch : scheme.PerfectContextHiding)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (hS : S.Nonempty) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (X Y : Id → Matrix (Fin d) (Fin m) R) (hsum : ∑ k ∈ S, X k = ∑ k ∈ S, Y k) :
    phase2BroadcastDist scheme q.1 S (fun u ↦ (keys u).1) X =
      phase2BroadcastDist scheme q.1 S (fun u ↦ (keys u).1) Y := by
  simp only [phase2BroadcastDist, hsum]
  congr 1
  congr 1
  funext j
  refine hch.evalAuthDist_eq hq S hS keys hkeys _ _ ?_
  rw [sum_subtype_matrixCol, sum_subtype_matrixCol, hsum]

private lemma pi_statisticallyClose_fin {α : Type*} [Fintype α] {m : ℕ}
    (p q : Fin m → PMF α) (δ : ℝ≥0)
    (h : ∀ j : Fin m, PMF.StatisticallyClose (p j) (q j) δ) :
    PMF.StatisticallyClose (PMF.pi p) (PMF.pi q) (m * δ) := by
  let hyb (k : ℕ) : PMF (Fin m → α) := PMF.pi fun j ↦ if j.val < k then q j else p j
  have h0 : hyb 0 = PMF.pi p := by
    simp [hyb]
  have hm : hyb m = PMF.pi q := by
    simp [hyb]
  have hstep : ∀ k (hk : k < m), PMF.StatisticallyClose (hyb k) (hyb (k + 1)) δ := by
    intro k hk
    let j₀ : Fin m := ⟨k, hk⟩
    let d0 : Fin m → PMF α := fun j ↦ if j.val < k then q j else p j
    let d1 : Fin m → PMF α := fun j ↦ if j.val < k + 1 then q j else p j
    have hd0 : d0 j₀ = p j₀ := by simp [d0, j₀]
    have hd1 : d1 j₀ = q j₀ := by simp [d1, j₀]
    have hupd (v : α) : Function.update d0 j₀ (PMF.pure v) =
        Function.update d1 j₀ (PMF.pure v) := by
      funext j
      by_cases hj : j = j₀
      · simp [hj]
      · simp only [Function.update_of_ne hj, d0, d1]
        have hne : j.val ≠ k := fun hval ↦ hj (Fin.ext hval)
        have hiff : j.val < k ↔ j.val < k + 1 := by omega
        simp [hiff]
    have hleft : hyb k = (p j₀).bind fun v ↦ PMF.pi (Function.update d0 j₀ (PMF.pure v)) := by
      rw [← hd0, PMF.pi_bind_update d0 j₀]
    have hright : hyb (k + 1) =
        (q j₀).bind fun v ↦ PMF.pi (Function.update d0 j₀ (PMF.pure v)) := by
      simp_rw [hupd]
      rw [← hd1, PMF.pi_bind_update d1 j₀]
    rw [hleft, hright]
    exact (h j₀).bind _
  have hind : ∀ k ≤ m, PMF.StatisticallyClose (hyb 0) (hyb k) (k * δ) := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have htot := (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
      have hcast : (k : ℝ≥0) * δ + δ = ((k + 1 : ℕ) : ℝ≥0) * δ := by
        push_cast; ring
      rwa [hcast] at htot
  rw [← h0, ← hm]
  exact hind m le_rfl

/-- **Phase-2 Broadcast Statistical Context-Hiding**: Under a `δ`-statistically context-hiding
MK-LHA scheme, the `m`-column Phase-2 broadcasts for equal-sum profiles `X, Y` are
`(m * δ)`-statistically close. -/
theorem phase2Broadcast_statisticallyClose [AddCommGroup R] [Fintype R] [Fintype Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) {δ : ℝ≥0}
    (hch : scheme.StatisticallyContextHiding δ)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (hS : S.Nonempty) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (X Y : Id → Matrix (Fin d) (Fin m) R) (hsum : ∑ k ∈ S, X k = ∑ k ∈ S, Y k) :
    PMF.StatisticallyClose
      (phase2BroadcastDist scheme q.1 S (fun u ↦ (keys u).1) X)
      (phase2BroadcastDist scheme q.1 S (fun u ↦ (keys u).1) Y) (m * δ) := by
  simp only [phase2BroadcastDist, hsum]
  refine (pi_statisticallyClose_fin _ _ δ fun j ↦ ?_).map _
  refine hch.evalAuthDist_close hq S hS keys hkeys _ _ ?_
  rw [sum_subtype_matrixCol, sum_subtype_matrixCol, hsum]

end Phase2ContextHiding

section SemiHonestPrivacyAndRepair

variable {Id R PP MSK SK VK Sig : Type*}

/-- Full Phase-1 view of a semi-honest aggregator in **literal** Algorithm 1
(`main.tex:216-222,307-312`): receives `(pp, vk, C, σ)` where `C` is drawn from `maskDist` and
each `σ j u` authenticates the **unmasked** column `matrixCol (X u.1) j`. -/
noncomputable def literalPhase1View [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (maskDist : PMF (S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R) :
    PMF (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) :=
  scheme.setup.bind fun q ↦
    (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
      maskDist.bind fun C ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).map fun σ ↦
          (q.1, fun u ↦ (keys u).2, C, σ)

/-- Passive semi-honest distinguisher attacking literal Algorithm 1 (`main.tex:216,307,347`):
checks client `u₀`'s individual column-`j₀` authenticator `σ j₀ u₀` against candidate column
`xCand` using the public verification key `vk u₀` from the bulletin board. -/
def singletonVerifyDistinguisher {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (u₀ : S) (j₀ : Fin m) (xCand : Fin d → R)
    (view : PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) : Bool :=
  scheme.ver view.1 {u₀.1} (fun _ ↦ view.2.1 u₀) xCand
    (scheme.eval view.1 {u₀.1} (fun _ ↦ view.2.2.2 j₀ u₀))

/-- Evaluating `singletonVerifyDistinguisher` on `literalPhase1View` marginalizes directly to
`scheme.singletonVerifyGame u₀.1 xCand (matrixCol (X u₀.1) j₀)`. -/
private lemma literalPhase1View_map_singletonVerifyDistinguisher
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (maskDist : PMF (S → Matrix (Fin d) (Fin m) R))
    (X : Id → Matrix (Fin d) (Fin m) R) (u₀ : S) (j₀ : Fin m) (xCand : Fin d → R) :
    (literalPhase1View scheme S maskDist X).map
        (singletonVerifyDistinguisher scheme S u₀ j₀ xCand) =
      scheme.singletonVerifyGame u₀.1 xCand (matrixCol (X u₀.1) j₀) := by
  classical
  rw [literalPhase1View, MKHomAuth.singletonVerifyGame_eq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun q ↦ ?_)
  rw [PMF.map_bind]
  have hdropC (keys : S → SK × VK) :
      (maskDist.bind fun C ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).map fun σ ↦
          (q.1, fun u ↦ (keys u).2, C, σ)).map
          (singletonVerifyDistinguisher scheme S u₀ j₀ xCand) =
      (scheme.auth q.1 (keys u₀).1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
        scheme.ver q.1 {u₀.1} (fun _ ↦ (keys u₀).2) xCand
          (scheme.eval q.1 {u₀.1} (fun _ ↦ σ)) := by
    rw [PMF.map_bind]
    have hconst (C : S → Matrix (Fin d) (Fin m) R) :
        ((PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).map fun σ ↦
          (q.1, fun u ↦ (keys u).2, C, σ)).map
            (singletonVerifyDistinguisher scheme S u₀ j₀ xCand) =
        (scheme.auth q.1 (keys u₀).1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
          scheme.ver q.1 {u₀.1} (fun _ ↦ (keys u₀).2) xCand
            (scheme.eval q.1 {u₀.1} (fun _ ↦ σ)) := by
      rw [PMF.map_comp]
      let evalCol : (Fin m → S → Sig) → (S → Sig) := fun σ ↦ σ j₀
      let evalU : (S → Sig) → Sig := fun σj ↦ σj u₀
      let f : Sig → Bool := fun σ ↦
        scheme.ver q.1 {u₀.1} (fun _ ↦ (keys u₀).2) xCand
          (scheme.eval q.1 {u₀.1} (fun _ ↦ σ))
      have hfactor :
          (singletonVerifyDistinguisher scheme S u₀ j₀ xCand ∘
            fun σ ↦ (q.1, fun u ↦ (keys u).2, C, σ)) = f ∘ evalU ∘ evalCol := rfl
      rw [hfactor, ← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_eval, PMF.pi_map_eval]
    simp_rw [hconst]
    exact PMF.bind_const _ _
  simp_rw [hdropC]
  have hkeyEval :
      ((PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).map (fun keys ↦ keys u₀)).bind
        (fun kv ↦ (scheme.auth q.1 kv.1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
          scheme.ver q.1 {u₀.1} (fun _ ↦ kv.2) xCand
            (scheme.eval q.1 {u₀.1} (fun _ ↦ σ))) =
      (scheme.keyGen q.1 q.2 u₀.1).bind fun kv ↦
        (scheme.auth q.1 kv.1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
          scheme.ver q.1 {u₀.1} (fun _ ↦ kv.2) xCand
            (scheme.eval q.1 {u₀.1} (fun _ ↦ σ)) := by
    rw [PMF.pi_map_eval]
  rw [← hkeyEval, PMF.bind_map]
  rfl

/-- **Semi-Honest Distinguishing Attack on Literal Algorithm 1 (`main.tex:216,307,347`)**:
For ANY MK-LHA scheme satisfying `HomomorphicCorrect` and `SingletonSound ε` (with `ε ≤ 1`),
and ANY two client profiles `X, Y` differing at some client `u₀ ∈ S` and column `j₀` (even when
`∑ k ∈ S, X k = ∑ k ∈ S, Y k` and the masked updates are identically distributed!), the passive
semi-honest distinguisher `singletonVerifyDistinguisher` achieves advantage at least `1 - ε`. -/
theorem literalPhase1_semiHonest_advantage_ge [AddCommGroup R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect) {ε : ℝ≥0} (hsound : scheme.SingletonSound ε)
    (S : Finset Id) (maskDistX maskDistY : PMF (S → Matrix (Fin d) (Fin m) R))
    (X Y : Id → Matrix (Fin d) (Fin m) R) (u₀ : S) (j₀ : Fin m)
    (hne : matrixCol (X u₀.1) j₀ ≠ matrixCol (Y u₀.1) j₀) :
    1 - ε ≤ Game.advantage
      ((literalPhase1View scheme S maskDistX X).map
        (singletonVerifyDistinguisher scheme S u₀ j₀ (matrixCol (X u₀.1) j₀)))
      ((literalPhase1View scheme S maskDistY Y).map
        (singletonVerifyDistinguisher scheme S u₀ j₀ (matrixCol (X u₀.1) j₀))) := by
  rw [literalPhase1View_map_singletonVerifyDistinguisher,
    literalPhase1View_map_singletonVerifyDistinguisher]
  have hXone :
      Game.succProbability
        (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (X u₀.1) j₀)) = 1 := by
    have hpure :
        scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (X u₀.1) j₀) =
          PMF.pure true := by
      rw [MKHomAuth.singletonVerifyGame_eq]
      have h1 : ∀ q ∈ scheme.setup.support,
          ((scheme.keyGen q.1 q.2 u₀.1).bind fun kv ↦
            (scheme.auth q.1 kv.1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
              scheme.ver q.1 {u₀.1} (fun _ ↦ kv.2) (matrixCol (X u₀.1) j₀)
                (scheme.eval q.1 {u₀.1} (fun _ ↦ σ))) = PMF.pure true := by
        intro q hq
        have h2 : ∀ kv ∈ (scheme.keyGen q.1 q.2 u₀.1).support,
            ((scheme.auth q.1 kv.1 (matrixCol (X u₀.1) j₀)).map fun σ ↦
              scheme.ver q.1 {u₀.1} (fun _ ↦ kv.2) (matrixCol (X u₀.1) j₀)
                (scheme.eval q.1 {u₀.1} (fun _ ↦ σ))) = PMF.pure true := by
          intro kv hkv
          change ((scheme.auth q.1 kv.1 (matrixCol (X u₀.1) j₀)).bind fun σ ↦
            PMF.pure (scheme.ver q.1 {u₀.1} (fun _ ↦ kv.2) (matrixCol (X u₀.1) j₀)
              (scheme.eval q.1 {u₀.1} (fun _ ↦ σ)))) = PMF.pure true
          rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) fun σ hσ ↦ by
            rw [hcorr.singleton hq u₀.1 hkv (matrixCol (X u₀.1) j₀) hσ]]
          exact PMF.bind_const _ _
        rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) h2]
        exact PMF.bind_const _ _
      rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) h1]
      exact PMF.bind_const _ _
    simp [hpure, Game.succProbability]
  have hYle :
      Game.succProbability
        (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (Y u₀.1) j₀)) ≤ ε :=
    hsound.succProbability_le u₀.1 hne
  have hsub : 1 - ε ≤ 1 - Game.succProbability
      (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (Y u₀.1) j₀)) :=
    tsub_le_tsub_left hYle 1
  calc
    1 - ε ≤ 1 - Game.succProbability
        (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (Y u₀.1) j₀)) := hsub
    _ ≤ Game.advantage
        (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (X u₀.1) j₀))
        (scheme.singletonVerifyGame u₀.1 (matrixCol (X u₀.1) j₀) (matrixCol (Y u₀.1) j₀)) := by
      rw [Game.advantage, NNReal.nndist_eq, hXone]
      exact le_max_left _ _

/-- Full Phase-1 view of a semi-honest aggregator in the **repaired** protocol
(`Auth(sk_k, c_j^(k))`): clients authenticate their **masked** columns `matrixCol (C u) j`
instead of unmasked `X u`. -/
noncomputable def repairedPhase1View [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (maskDist : PMF (S → Matrix (Fin d) (Fin m) R)) :
    PMF (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) :=
  scheme.setup.bind fun q ↦
    (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
      maskDist.bind fun C ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (C u) j)).map fun σ ↦
          (q.1, fun u ↦ (keys u).2, C, σ)

/-- **Exact Information-Theoretic Semi-Honest Privacy of the Repaired Protocol**:
When clients authenticate masked columns `c_j^(k)` using ideal uniform pairwise masks,
any two equal-sum profiles `X, Y` induce **identically distributed** full Phase-1 aggregator
views `(pp, vk, C, σ)` — achieving distinguishing advantage `0` against every adversary. -/
theorem repairedPhase1_perfect_semiHonest_privacy [LinearOrder Id] [AddCommGroup R] [Fintype R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (X Y : Id → Matrix (Fin d) (Fin m) R) (hsum : ∑ k ∈ S, X k = ∑ k ∈ S, Y k) :
    repairedPhase1View scheme S (idealMaskedView S X) =
      repairedPhase1View scheme S (idealMaskedView S Y) := by
  rw [idealMaskedView_eq_of_sum_eq S X Y hsum]

/-- Zero distinguishing advantage corollary for any semi-honest distinguisher `D` on the
repaired Phase-1 view with ideal masks. -/
theorem repairedPhase1_perfect_semiHonest_advantage_zero [LinearOrder Id] [AddCommGroup R]
    [Fintype R] [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (X Y : Id → Matrix (Fin d) (Fin m) R) (hsum : ∑ k ∈ S, X k = ∑ k ∈ S, Y k)
    (D : (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) → PMF Bool) :
    Game.advantage ((repairedPhase1View scheme S (idealMaskedView S X)).bind D)
      ((repairedPhase1View scheme S (idealMaskedView S Y)).bind D) = 0 := by
  rw [repairedPhase1_perfect_semiHonest_privacy scheme S X Y hsum, Game.advantage_self]

/-- Full Phase-1 joint view of a semi-honest aggregator colluding with client coalition `C ⊆ S`
in the repaired protocol: receives `(pp, vk, maskedUpdates, corruptPads, maskedAuths)`. -/
noncomputable def repairedPhase1CollusionView [LinearOrder Id] [AddCommGroup R] [Fintype R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S C : Finset Id)
    (X : Id → Matrix (Fin d) (Fin m) R) :
    PMF (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) ×
      (CorruptPair S C → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) :=
  scheme.setup.bind fun q ↦
    (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
      (collusionView S C X).bind fun ck ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (ck.1 u) j)).map fun σ ↦
          (q.1, fun u ↦ (keys u).2, ck.1, ck.2, σ)

/-- **Full Phase-1 Collusion Resilience of the Repaired Protocol (`main.tex:359`)**:
Against any corrupted coalition `C ⊆ S` colluding with a semi-honest aggregator, the entire
joint view (public keys, masked updates, coalition pads, and masked-column authenticators)
depends solely on the corrupted inputs and the honest aggregate `∑ u ∈ S \ C, X u`. -/
theorem repairedPhase1_collusion_privacy [LinearOrder Id] [AddCommGroup R] [Fintype R]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S C : Finset Id)
    (X Y : Id → Matrix (Fin d) (Fin m) R)
    (hC : ∀ u ∈ S, u ∈ C → X u = Y u)
    (hH : ∑ u ∈ S \ C, X u = ∑ u ∈ S \ C, Y u) :
    repairedPhase1CollusionView scheme S C X =
      repairedPhase1CollusionView scheme S C Y := by
  simp only [repairedPhase1CollusionView, idealMaskedView_collusion_indist S C X Y hC hH]

/-- Fold Phase-1 key generation, masked-column authentication, and a semi-honest distinguisher
`D` into a distinguisher on the masked update profile `C : S → Matrix (Fin d) (Fin m) R`. -/
noncomputable def phase1ViewWrapper [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (D : (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) → PMF Bool) :
    (S → Matrix (Fin d) (Fin m) R) → PMF Bool :=
  fun C ↦
    scheme.setup.bind fun q ↦
      (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
        (PMF.pi fun j : Fin m ↦
          PMF.pi fun u : S ↦
            scheme.auth q.1 (keys u).1 (matrixCol (C u) j)).bind fun σ ↦
          D (q.1, fun u ↦ (keys u).2, C, σ)

private lemma repairedPhase1View_bind_eq [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig) (S : Finset Id)
    (maskDist : PMF (S → Matrix (Fin d) (Fin m) R))
    (D : (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) → PMF Bool) :
    (repairedPhase1View scheme S maskDist).bind D =
      maskDist.bind (phase1ViewWrapper scheme S D) := by
  rw [repairedPhase1View]
  simp only [PMF.bind_bind, PMF.bind_map]
  have hinner (q : PP × MSK) :
      ((PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
        maskDist.bind fun C ↦
          (PMF.pi fun j : Fin m ↦
            PMF.pi fun u : S ↦ scheme.auth q.1 (keys u).1 (matrixCol (C u) j)).bind
              (D ∘ fun σ ↦ (q.1, fun u ↦ (keys u).2, C, σ))) =
      maskDist.bind fun C ↦
        (PMF.pi fun u : S ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
          (PMF.pi fun j : Fin m ↦
            PMF.pi fun u : S ↦ scheme.auth q.1 (keys u).1 (matrixCol (C u) j)).bind
              (D ∘ fun σ ↦ (q.1, fun u ↦ (keys u).2, C, σ)) :=
    PMF.bind_comm _ _ _
  simp_rw [hinner]
  rw [PMF.bind_comm scheme.setup]
  rfl

/-- **Computational PRG-Based Full Phase-1 Privacy of the Repaired Protocol**:
When clients derive pairwise matrix pads from a `(Admissible, ε)`-secure PRG `prg` and
authenticate masked columns `c_j^(k)`, any semi-honest distinguisher `D` on the full Phase-1
view `(pp, vk, C, σ)` distinguishes the real view from the aggregate-only ideal view with
advantage at most `(S.card.choose 2) * ε`. -/
theorem repairedPhase1_prg_semiHonest_privacy [LinearOrder Id] [AddCommGroup R] [Fintype R]
    {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    [Finite SK] [Finite VK] [Finite Sig] {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (prg : Generator Seed (Matrix (Fin d) (Fin m) R)) (S : Finset Id) (hS : S.Nonempty)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (D : (PP × (S → VK) × (S → Matrix (Fin d) (Fin m) R) × (Fin m → S → Sig)) → PMF Bool)
    (Admissible : Adversary (Matrix (Fin d) (Fin m) R) → Prop) (ε : ℝ≥0)
    (hprg : prg.Secure Admissible ε)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (hadm : ∀ k (hk : k < Fintype.card (OrderedPair S)),
      Admissible (pairHybridReduction prg S X (phase1ViewWrapper scheme S D) e k hk)) :
    Game.advantage
        ((repairedPhase1View scheme S (prgMaskedView prg S X)).bind D)
        ((repairedPhase1View scheme S (simMaskView S hS (∑ k ∈ S, X k))).bind D) ≤
      (S.card.choose 2 : ℝ≥0) * ε := by
  rw [repairedPhase1View_bind_eq, repairedPhase1View_bind_eq]
  exact prgMaskedView_advantage_le_sim prg S hS X (phase1ViewWrapper scheme S D)
    Admissible ε hprg e hadm

end SemiHonestPrivacyAndRepair

section ConcreteCounterexampleAndWitness

/-- First concrete non-degenerate matrix profile on `S = {0, 1, 2} ⊆ Fin 4` over `ZMod p`
with `d = 2, m = 2`. -/
def witnessProfileX (p : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod p)
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 1
  | ⟨3, _⟩ => Matrix.of fun _ _ ↦ 1

/-- Second concrete non-degenerate matrix profile on `S = {0, 1, 2} ⊆ Fin 4` over `ZMod p`
having the **exact same aggregate sum** as `witnessProfileX` while differing on clients `0, 1`. -/
def witnessProfileY (p : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod p)
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 1
  | ⟨3, _⟩ => Matrix.of fun _ _ ↦ 1

/-- Active 3-client set `S = {0, 1, 2} ⊆ Fin 4` (leaving client `3` as an unauthorized signer). -/
def witnessClientSet : Finset (Fin 4) := {0, 1, 2}

private lemma witnessProfile_sum_eq (p : ℕ) :
    ∑ k ∈ witnessClientSet, witnessProfileX p k =
      ∑ k ∈ witnessClientSet, witnessProfileY p k := by
  ext i j
  have hsum (f : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod p)) :
      (∑ k ∈ witnessClientSet, f k) i j = f 0 i j + f 1 i j + f 2 i j := by
    have h01 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    simp only [witnessClientSet, Matrix.sum_apply, Finset.sum_insert h01, Finset.sum_insert h12,
      Finset.sum_singleton]
    ring
  rw [hsum, hsum]
  fin_cases i <;> fin_cases j <;> simp [witnessProfileX, witnessProfileY]

private lemma witnessProfile_col0_ne (p : ℕ) [Fact (Nat.Prime p)] :
    matrixCol (witnessProfileX p 0) 0 ≠ matrixCol (witnessProfileY p 0) 0 := by
  intro h
  have h00 := congrFun h 0
  simp only [matrixCol_apply, witnessProfileX, witnessProfileY, Matrix.of_apply, and_self,
    ↓reduceIte] at h00
  exact zero_ne_one h00

/-- **Concrete Counterexample to Literal Algorithm 1 Semi-Honest Privacy (`main.tex:216,307,347`)**:
For every prime `p` (`Fact (Nat.Prime p)`), on `bilinearMKHomAuth (zmodBilinearPairing p) (Fin 4) 2`
with `d = 2`, `m = 2`, and 3 active clients `S = {0, 1, 2}`:
1. `witnessProfileX p` and `witnessProfileY p` have the exact same aggregate sum;
2. their ideal masked update distributions are identical (advantage `0`);
3. YET the passive semi-honest distinguisher checking client `0`'s column-`0` authenticator
   against `vk 0` achieves distinguishing advantage `≥ 1 - 1 / p > 0` on the literal Phase-1
   view, whereas the repaired Phase-1 view (`Auth(sk_k, c_j^(k))`) has distinguishing
   advantage `0`. -/
theorem literalProtocol_semiHonest_counterexample (p : ℕ) [Fact (Nat.Prime p)] :
    let scheme := bilinearMKHomAuth (zmodBilinearPairing p) (Fin 4) 2
    let u₀ : witnessClientSet := ⟨0, by decide⟩
    (∑ k ∈ witnessClientSet, witnessProfileX p k =
      ∑ k ∈ witnessClientSet, witnessProfileY p k) ∧
    (idealMaskedView witnessClientSet (witnessProfileX p) =
      idealMaskedView witnessClientSet (witnessProfileY p)) ∧
    (1 - (p : ℝ≥0)⁻¹ ≤ Game.advantage
      ((literalPhase1View scheme witnessClientSet
          (idealMaskedView witnessClientSet (witnessProfileX p)) (witnessProfileX p)).map
        (singletonVerifyDistinguisher scheme witnessClientSet u₀ 0
          (matrixCol (witnessProfileX p 0) 0)))
      ((literalPhase1View scheme witnessClientSet
          (idealMaskedView witnessClientSet (witnessProfileY p)) (witnessProfileY p)).map
        (singletonVerifyDistinguisher scheme witnessClientSet u₀ 0
          (matrixCol (witnessProfileX p 0) 0)))) ∧
    (repairedPhase1View scheme witnessClientSet
        (idealMaskedView witnessClientSet (witnessProfileX p)) =
      repairedPhase1View scheme witnessClientSet
        (idealMaskedView witnessClientSet (witnessProfileY p))) := by
  intro scheme u₀
  have hsum := witnessProfile_sum_eq p
  refine ⟨hsum, idealMaskedView_eq_of_sum_eq witnessClientSet _ _ hsum, ?_,
    repairedPhase1_perfect_semiHonest_privacy scheme witnessClientSet _ _ hsum⟩
  exact literalPhase1_semiHonest_advantage_ge scheme
    (bilinearMKHomAuth_homomorphicCorrect (zmodBilinearPairing p) (Fin 4) 2)
    (bilinearMKHomAuth_singletonSound (zmodBilinearPairing p) 2)
    witnessClientSet
    (idealMaskedView witnessClientSet (witnessProfileX p))
    (idealMaskedView witnessClientSet (witnessProfileY p))
    (witnessProfileX p) (witnessProfileY p) u₀ 0 (witnessProfile_col0_ne p)

/-- **Unconditional Joint Non-Vacuity Witness on Intended Domain (`d = 2, m = 2, |S| = 3`)**:
For every prime `p` (`Fact (Nat.Prime p)`), inhabits all scheme properties
(`HomomorphicCorrect`, `PerfectContextHiding`, `SingletonSound`), malicious-aggregator detection
bounds (additive perturbation, unauthorized signer injection `3 ∉ S`, and client omission
`0 ∈ S`), honest execution & repaired execution averaging, and Phase-2 broadcast context-hiding
simultaneously on concrete non-degenerate data under standard Lean axioms. -/
theorem joint_nonvacuity_bilinear_vfl (p : ℕ) [Fact (Nat.Prime p)] :
    let bp := zmodBilinearPairing p
    let scheme := bilinearMKHomAuth bp (Fin 4) 2
    scheme.HomomorphicCorrect ∧
    scheme.PerfectContextHiding ∧
    scheme.SingletonSound (p : ℝ≥0)⁻¹ ∧
    (∃ q ∈ scheme.setup.support, ∃ keys : witnessClientSet → BilinearSK 2 (ZMod p) × ZMod p,
      (∀ u : witnessClientSet, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support) ∧
      ∃ σLit σRep : Fin 2 → witnessClientSet → BilinearSig (ZMod p),
        (∀ j (u : witnessClientSet),
          σLit j u ∈
            (scheme.auth q.1 (keys u).1 (matrixCol (witnessProfileX p u.1) j)).support) ∧
        (∀ j (u : witnessClientSet),
          σRep j u ∈ (scheme.auth q.1 (keys u).1
            (matrixCol (maskMatrix witnessClientSet (fun _ _ ↦ 0)
              (witnessProfileX p) u.1) j)).support) ∧
        clientFinalize scheme q.1 witnessClientSet (fun u ↦ (keys u).2)
          (aggregatorUnmask witnessClientSet
            (maskMatrix witnessClientSet (fun _ _ ↦ 0) (witnessProfileX p)))
          (aggregatorEval scheme q.1 witnessClientSet σLit) =
            some (federatedAverage witnessClientSet (witnessProfileX p)) ∧
        clientFinalize scheme q.1 witnessClientSet (fun u ↦ (keys u).2)
          (aggregatorUnmask witnessClientSet
            (maskMatrix witnessClientSet (fun _ _ ↦ 0) (witnessProfileX p)))
          (aggregatorEval scheme q.1 witnessClientSet σRep) =
            some (federatedAverage witnessClientSet (witnessProfileX p)) ∧
        phase2BroadcastDist scheme q.1 witnessClientSet (fun u ↦ (keys u).1) (witnessProfileX p) =
          phase2BroadcastDist scheme q.1 witnessClientSet (fun u ↦ (keys u).1)
            (witnessProfileY p)) ∧
    (Game.succProbability
      (bilinearTamperGame bp 2 witnessClientSet witnessClientSet witnessClientSet
        (Finset.Subset.refl _) (Finset.Subset.refl _)
        (fun u ↦ matrixCol (witnessProfileX p u.1) 0)
        ((∑ u : witnessClientSet, matrixCol (witnessProfileX p u.1) 0) + fun _ ↦ 1)) =
      (p : ℝ≥0)⁻¹) ∧
    (Game.succProbability
      (bilinearTamperGame bp 2 (insert 3 witnessClientSet) witnessClientSet
        (insert 3 witnessClientSet)
        (Finset.subset_insert 3 witnessClientSet) (Finset.Subset.refl _)
        (fun u ↦ matrixCol (witnessProfileX p u.1) 0)
        (∑ u : witnessClientSet, matrixCol (witnessProfileX p u.1) 0)) =
      (p : ℝ≥0)⁻¹) ∧
    (Game.succProbability
      (bilinearTamperGame bp 2 witnessClientSet witnessClientSet (witnessClientSet.erase 0)
        (Finset.Subset.refl _) (Finset.erase_subset 0 witnessClientSet)
        (fun u ↦ matrixCol (witnessProfileX p u.1) 0)
        (∑ u : witnessClientSet, matrixCol (witnessProfileX p u.1) 0)) =
      (p : ℝ≥0)⁻¹) := by
  intro bp scheme
  have hcorr := bilinearMKHomAuth_homomorphicCorrect bp (Fin 4) 2
  have hch := bilinearMKHomAuth_perfectContextHiding bp (Fin 4) 2
  have hsound := bilinearMKHomAuth_singletonSound (Id := Fin 4) bp 2
  refine ⟨hcorr, hch, hsound, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := scheme.setup.support_nonempty
    have hkeyEx : ∀ u : witnessClientSet,
        ∃ kv, kv ∈ (scheme.keyGen q.1 q.2 u.1).support :=
      fun u ↦ (scheme.keyGen q.1 q.2 u.1).support_nonempty
    choose keys hkeys using hkeyEx
    have hσLitEx : ∀ j (u : witnessClientSet),
        ∃ s, s ∈ (scheme.auth q.1 (keys u).1 (matrixCol (witnessProfileX p u.1) j)).support :=
      fun j u ↦ (scheme.auth q.1 (keys u).1 (matrixCol (witnessProfileX p u.1) j)).support_nonempty
    choose σLit hσLit using hσLitEx
    have hσRepEx : ∀ j (u : witnessClientSet),
        ∃ s, s ∈ (scheme.auth q.1 (keys u).1
          (matrixCol (maskMatrix witnessClientSet (fun _ _ ↦ 0)
            (witnessProfileX p) u.1) j)).support :=
      fun j u ↦ (scheme.auth q.1 (keys u).1 _).support_nonempty
    choose σRep hσRep using hσRepEx
    have hS : witnessClientSet.Nonempty := ⟨0, by decide⟩
    refine ⟨q, hq, keys, hkeys, σLit, σRep, hσLit, hσRep,
      honestExecution_finalize_eq_average scheme hcorr hq witnessClientSet keys hkeys
        (fun _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (witnessProfileX p) σLit hσLit,
      repairedExecution_finalize_eq_average scheme hcorr hq witnessClientSet keys hkeys
        (fun _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (witnessProfileX p) σRep hσRep,
      phase2Broadcast_perfectContextHiding scheme hch hq witnessClientSet hS keys hkeys
        (witnessProfileX p) (witnessProfileY p) (witnessProfile_sum_eq p)⟩
  · refine bilinear_additiveTamper_prob bp 2 witnessClientSet _ (fun _ ↦ 1) ?_
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
  · refine bilinear_unauthorizedInjection_prob bp 2 witnessClientSet (uStar := 3) ?_ _ _
    decide
  · refine bilinear_clientOmission_prob bp 2 witnessClientSet (u₀ := 0) ?_ _ _
    decide

/-- Concrete instantiation at `p = 7` verifying that `[Fact (Nat.Prime 7)]` is unconditionally
inhabited and yields literal distinguishing advantage `≥ 6 / 7 > 0`. -/
theorem literalProtocol_semiHonest_counterexample_mod7 :
    ∃ hp : Fact (Nat.Prime 7),
      let scheme := @bilinearMKHomAuth 7 hp (ZMod 7) (ZMod 7) (ZMod 7) _ _ _ _ _ _ _
        (@zmodBilinearPairing 7 hp) (Fin 4) 2
      let u₀ : witnessClientSet := ⟨0, by decide⟩
      (6 : ℝ≥0) / 7 ≤ Game.advantage
        ((literalPhase1View scheme witnessClientSet
            (idealMaskedView witnessClientSet (witnessProfileX 7)) (witnessProfileX 7)).map
          (singletonVerifyDistinguisher scheme witnessClientSet u₀ 0
            (matrixCol (witnessProfileX 7 0) 0)))
        ((literalPhase1View scheme witnessClientSet
            (idealMaskedView witnessClientSet (witnessProfileY 7)) (witnessProfileY 7)).map
          (singletonVerifyDistinguisher scheme witnessClientSet u₀ 0
            (matrixCol (witnessProfileX 7 0) 0))) := by
  have hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨hp, ?_⟩
  have hmain := (literalProtocol_semiHonest_counterexample 7).2.2.1
  have h67 : (6 : ℝ≥0) / 7 = 1 - (7 : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    push_cast
    norm_num
  rwa [h67]

end ConcreteCounterexampleAndWitness

end Papers.arxiv_2509_05162
