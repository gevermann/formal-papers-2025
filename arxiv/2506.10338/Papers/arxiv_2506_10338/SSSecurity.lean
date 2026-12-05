module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.SSReductions
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Static CCA Security of `DBE_SS` (Section 5.1, Theorem 5.1)

This module proves Theorem 5.1 (`thm:dbe-sscca-sec`) of Kwangsu Lee, *Adaptive Chosen-Ciphertext
Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`):

- `dbeSS_ssCcaAdvantage_le`: for `1 ≤ ℓb`, `2^ℓb ≤ p`, any tag-distinct Phase-2 admissibility rule
  `allowPhase2`, and any SS-CCA adversary `A` making at most `q₁` Phase-1 decryption queries:
  `Adv^{SS-CCA}(A) ≤ Adv^{(L+1)-BDHE}(B₁(A)) + Adv^{CRHF}(B₂(A)) + (1/2) Adv^{KDF}(B_kdf(A)) +`
  `q₁ / p`.
- `dbeSS_ssCcaAdvantage_le_of_uniform_hash2`: when `H₂` maps uniform `GT` to uniform `K`, the KDF
  term vanishes identically.
- `dbeSS_ssCca_insecure_of_const_hash2`: compiling counterexample showing that if `H₂` is constant
  on `K`, an explicit 0-query SS-CCA adversary achieves advantage `1/2 - 1/(2|K|)` regardless of
  `(L + 1)`-BDHE or CRHF, confirming the necessity of the KDF/uniformity hypothesis on `H₂`.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Pointwise `PMF.bind` additive inequality helper: lifts `f₁ a ≤ f₂ a + b a` across `d.bind`. -/
private theorem bind_apply_le_add_bind {α : Type} (d : PMF α) (f₁ f₂ b : α → PMF Bool)
    (h : ∀ a, f₁ a true ≤ f₂ a true + b a true) :
    (d.bind f₁) true ≤ (d.bind f₂) true + (d.bind b) true := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h a) zero_le

/-- Seven-stage averaging combinator for Hop 2. -/
private noncomputable def ssAvg7 {p L : ℕ} [Fact p.Prime] {ι HK₁ HK₂ : Type}
    (init : PMF ι) (genHK₁ : PMF HK₁) (genHK₂ : PMF HK₂)
    (f : ι → ZMod p → ZMod p → HK₁ → HK₂ → (Fin L → ZMod p) → ZMod p → PMF Bool) : PMF Bool :=
  init.bind fun a ↦
    (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
      (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
        genHK₁.bind fun hk₁ ↦
          genHK₂.bind fun hk₂ ↦
            (PMF.uniformOfFintype (Fin L → ZMod p)).bind fun γ ↦
              (PMF.uniformOfFintype (ZMod p)).bind fun t ↦
                f a α β hk₁ hk₂ γ t

private theorem ssAvg7_le {p L : ℕ} [Fact p.Prime] {ι HK₁ HK₂ : Type}
    (init : PMF ι) (genHK₁ : PMF HK₁) (genHK₂ : PMF HK₂)
    (f₁ f₂ b : ι → ZMod p → ZMod p → HK₁ → HK₂ → (Fin L → ZMod p) → ZMod p → PMF Bool)
    (h : ∀ a α β hk₁ hk₂ γ t,
      f₁ a α β hk₁ hk₂ γ t true ≤ f₂ a α β hk₁ hk₂ γ t true + b a α β hk₁ hk₂ γ t true) :
    ssAvg7 (p := p) (L := L) init genHK₁ genHK₂ f₁ true ≤
      ssAvg7 (p := p) (L := L) init genHK₁ genHK₂ f₂ true +
      ssAvg7 (p := p) (L := L) init genHK₁ genHK₂ b true := by
  refine bind_apply_le_add_bind _ _ _ _ fun a ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun α ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun β ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun hk₁ ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun hk₂ ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun γ ↦ ?_
  refine bind_apply_le_add_bind _ _ _ _ fun t ↦ ?_
  exact h a α β hk₁ hk₂ γ t

section SSSecurity

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT]
  (bg : BilinearGroup p G₁ G₂ GT) (L : ℕ)
  {HK₁ HK₂ K AU σ₀ σ₁ : Type}

/-! ### Intermediate Games for Theorem 5.1 -/

/-- World of Game 1: identical to `ssCcaWorld (dbeSSScheme ...)`, except replacing the uniform
random key `ckRand ← $ᵗ K` with `H₂ hk₂ rGT` for `rGT ← $ᵗ GT`. -/
private noncomputable def ssWorld1 [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (μ : Bool) : Experiment := do
  let (sTilde, auStar, st₀) ← A.init
  let dbe := dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb
  let pp ← dbe.setup
  let keys ← sampleSSKeys dbe sTilde pp
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let (sStar, st₁) ← (A.phase1 st₀ pp pks).run (ssDecOracle dbe sTilde pp keys (fun _ ↦ true))
  if sStar ⊆ sTilde then
    let (chStar, ckReal) ← dbe.encaps sStar (restrictKeys sStar pks) pp auStar
    let rGT ← $ᵗ GT
    let ckChal := if μ then H₂ pp.hk₂ rGT else ckReal
    (A.phase2 st₁ (chStar, ckChal)).run
      (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar))
  else
    return false

/-- Game 1: bit-guessing form of `ssWorld1`. -/
private noncomputable def ssGame1 [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    Experiment :=
  Experiment.guessBit (ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A)

/-- Eager-`t`, vector-`γ`, exact-validity version of Game 1. -/
private noncomputable def ssGame1Eager [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    Experiment := do
  let (sTilde, auStar, st₀) ← A.init
  let α ← $ᵗ ZMod p
  let β ← $ᵗ ZMod p
  let hk₁ ← genHK₁
  let hk₂ ← genHK₂
  let pp := mkSSPP bg L α β hk₁ hk₂
  let γ ← $ᵗ (Fin L → ZMod p)
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let t ← $ᵗ ZMod p
  let c1Star := t • bg.g₂
  let ωStar := H₁ hk₁ (c1Star, auStar)
  let (sStar, st₁) ← (A.phase1 st₀ pp pks).run
    (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (fun _ ↦ true))
  let μ ← $ᵗ Bool
  if sStar ⊆ sTilde then
    let c2Star := t • ssCipherBase L pp sStar (restrictKeys sStar pks) ωStar
    let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
    let ck0 := H₂ hk₂ (t • pp.omega)
    let rGT ← $ᵗ GT
    let ck1 := H₂ hk₂ rGT
    let ckChal := if μ then ck1 else ck0
    let guess ← (A.phase2 st₁ (chStar, ckChal)).run
      (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (allowPhase2 chStar auStar))
    return guess == μ
  else
    return false == μ

/-- Game 2: same as `ssGame1Eager`, except both decryption oracles reject valid queries with
`ω = ω*`. -/
private noncomputable def ssGame2 [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    Experiment := do
  let (sTilde, auStar, st₀) ← A.init
  let α ← $ᵗ ZMod p
  let β ← $ᵗ ZMod p
  let hk₁ ← genHK₁
  let hk₂ ← genHK₂
  let pp := mkSSPP bg L α β hk₁ hk₂
  let γ ← $ᵗ (Fin L → ZMod p)
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let t ← $ᵗ ZMod p
  let c1Star := t • bg.g₂
  let ωStar := H₁ hk₁ (c1Star, auStar)
  let (sStar, st₁) ← (A.phase1 st₀ pp pks).run
    (ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar (fun _ ↦ true))
  let μ ← $ᵗ Bool
  if sStar ⊆ sTilde then
    let c2Star := t • ssCipherBase L pp sStar (restrictKeys sStar pks) ωStar
    let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
    let ck0 := H₂ hk₂ (t • pp.omega)
    let rGT ← $ᵗ GT
    let ck1 := H₂ hk₂ rGT
    let ckChal := if μ then ck1 else ck0
    let guess ← (A.phase2 st₁ (chStar, ckChal)).run
      (ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar (allowPhase2 chStar auStar))
    return guess == μ
  else
    return false == μ

/-! ### Hop 1: KDF Reduction -/

private theorem hop1_kdf [DecidableEq GT] [Nonempty GT] [Fintype K] [Nonempty K]
    (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    (Experiment.advantage
        (ssCcaExperiment (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A)
        (ssGame1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A) : ℝ) =
      (1 / 2 : ℝ) *
        (kdfAdvantage genHK₂ H₂ (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A) : ℝ) := by
  let dbe := dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb
  have hfalse : ProbComp.eval (ssCcaWorld dbe allowPhase2 A false) =
      ProbComp.eval (ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A false) := by
    rw [eval_ssCcaWorld]
    simp only [ssWorld1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, dbe]
    congr 1; funext ⟨sTilde, auStar, st₀⟩
    congr 1; funext pp
    congr 1; funext keys
    congr 1; funext ⟨sStar, st₁⟩
    by_cases hs : sStar ⊆ sTilde
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      congr 1; funext ⟨chStar, ckReal⟩
      rw [PMF.bind_const, PMF.bind_const]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure]
  have hgen (dK : HK₂ → PMF K) :
      ((ProbComp.eval genHK₂).bind fun hk₂ ↦
        (dK hk₂).bind fun ckStar ↦
          ProbComp.eval (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A hk₂ ckStar)) =
      (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
            (ProbComp.eval genHK₁).bind fun hk₁ ↦
              (ProbComp.eval genHK₂).bind fun hk₂ ↦
                let pp := mkSSPP bg L α β hk₁ hk₂
                (ProbComp.eval (sampleSSKeys dbe sTilde pp)).bind fun keys ↦
                  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
                  (ProbComp.eval ((A.phase1 st₀ pp pks).run
                    (ssDecOracle dbe sTilde pp keys (fun _ ↦ true)))).bind fun ⟨sStar, st₁⟩ ↦
                      if sStar ⊆ sTilde then
                        (ProbComp.eval (dbeSSEncaps bg L H₁ H₂ sStar
                          (restrictKeys sStar pks) pp auStar)).bind fun ⟨chStar, _⟩ ↦
                            (dK hk₂).bind fun ckStar ↦
                              ProbComp.eval ((A.phase2 st₁ (chStar, ckStar)).run
                                (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar)))
                      else PMF.pure false := by
    have hinner (hk₂ : HK₂) :
        ((dK hk₂).bind fun ckStar ↦
          ProbComp.eval (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A hk₂ ckStar)) =
        (ProbComp.eval A.init).bind fun ⟨sTilde, auStar, st₀⟩ ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
              (ProbComp.eval genHK₁).bind fun hk₁ ↦
                let pp := mkSSPP bg L α β hk₁ hk₂
                (ProbComp.eval (sampleSSKeys dbe sTilde pp)).bind fun keys ↦
                  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
                  (ProbComp.eval ((A.phase1 st₀ pp pks).run
                    (ssDecOracle dbe sTilde pp keys (fun _ ↦ true)))).bind fun ⟨sStar, st₁⟩ ↦
                      if sStar ⊆ sTilde then
                        (ProbComp.eval (dbeSSEncaps bg L H₁ H₂ sStar
                          (restrictKeys sStar pks) pp auStar)).bind fun ⟨chStar, _⟩ ↦
                            (dK hk₂).bind fun ckStar ↦
                              ProbComp.eval ((A.phase2 st₁ (chStar, ckStar)).run
                                (ssDecOracle dbe sTilde pp keys (allowPhase2 chStar auStar)))
                      else PMF.pure false := by
      simp only [eval_kdfDistinguisher]
      rw [PMF.bind_comm (dK hk₂) (ProbComp.eval A.init)]
      congr 1; funext ⟨sTilde, auStar, st₀⟩
      rw [PMF.bind_comm (dK hk₂) (PMF.uniformOfFintype (ZMod p))]
      congr 1; funext α
      rw [PMF.bind_comm (dK hk₂) (PMF.uniformOfFintype (ZMod p))]
      congr 1; funext β
      rw [PMF.bind_comm (dK hk₂) (ProbComp.eval genHK₁)]
      congr 1; funext hk₁
      change (dK hk₂).bind (fun ckStar ↦
        (ProbComp.eval (sampleSSKeys dbe sTilde (mkSSPP bg L α β hk₁ hk₂))).bind fun keys ↦
          (ProbComp.eval ((A.phase1 st₀ (mkSSPP bg L α β hk₁ hk₂)
            (fun j ↦ (keys j).map Prod.snd)).run
              (ssDecOracle dbe sTilde (mkSSPP bg L α β hk₁ hk₂) keys (fun _ ↦ true)))).bind
              fun ⟨sStar, st₁⟩ ↦
                if sStar ⊆ sTilde then
                  (ProbComp.eval (dbeSSEncaps bg L H₁ H₂ sStar
                    (restrictKeys sStar (fun j ↦ (keys j).map Prod.snd))
                    (mkSSPP bg L α β hk₁ hk₂) auStar)).bind fun ⟨chStar, _⟩ ↦
                      ProbComp.eval ((A.phase2 st₁ (chStar, ckStar)).run
                        (ssDecOracle dbe sTilde (mkSSPP bg L α β hk₁ hk₂) keys
                          (allowPhase2 chStar auStar)))
                else PMF.pure false) = _
      rw [PMF.bind_comm (dK hk₂)]
      congr 1; funext keys
      rw [PMF.bind_comm (dK hk₂)]
      congr 1; funext ⟨sStar, st₁⟩
      by_cases hs : sStar ⊆ sTilde
      · simp only [hs, ↓reduceIte]
        rw [PMF.bind_comm (dK hk₂)]
      · simp only [hs, ↓reduceIte, PMF.bind_const]
    simp_rw [hinner]
    rw [PMF.bind_comm (ProbComp.eval genHK₂) (ProbComp.eval A.init)]
    congr 1; funext ⟨sTilde, auStar, st₀⟩
    rw [PMF.bind_comm (ProbComp.eval genHK₂) (PMF.uniformOfFintype (ZMod p))]
    congr 1; funext α
    rw [PMF.bind_comm (ProbComp.eval genHK₂) (PMF.uniformOfFintype (ZMod p))]
    congr 1; funext β
    rw [PMF.bind_comm (ProbComp.eval genHK₂) (ProbComp.eval genHK₁)]
  have htrue_rand :
      ProbComp.eval (kdfRandExperiment genHK₂
        (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A)) =
      ProbComp.eval (ssCcaWorld dbe allowPhase2 A true) := by
    have h := hgen (fun _ ↦ PMF.uniformOfFintype K)
    rw [eval_kdfRandExperiment, eval_ssCcaWorld, h]
    congr 1; funext ⟨sTilde, auStar, st₀⟩
    change _ = (ProbComp.eval (dbeSSSetup bg L genHK₁ genHK₂)).bind _
    rw [eval_dbeSSSetup]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rfl
  have htrue_real :
      ProbComp.eval (kdfRealExperiment genHK₂ H₂
        (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A)) =
      ProbComp.eval (ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A true) := by
    have h := hgen (fun hk₂ ↦ (PMF.uniformOfFintype GT).map (H₂ hk₂))
    rw [eval_kdfRealExperiment]
    simp only [ssWorld1, ProbComp.eval_bind]
    have hL :
        ((ProbComp.eval genHK₂).bind fun hk₂ ↦
          (PMF.uniformOfFintype GT).bind fun r ↦
            ProbComp.eval (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A hk₂ (H₂ hk₂ r))) =
        ((ProbComp.eval genHK₂).bind fun hk₂ ↦
          ((PMF.uniformOfFintype GT).map (H₂ hk₂)).bind fun ckStar ↦
            ProbComp.eval (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A hk₂ ckStar)) := by
      congr 1; funext hk₂; rw [PMF.bind_map]; rfl
    rw [hL, h]
    congr 1; funext ⟨sTilde, auStar, st₀⟩
    change _ = (ProbComp.eval (dbeSSSetup bg L genHK₁ genHK₂)).bind _
    rw [eval_dbeSSSetup]
    simp only [PMF.bind_bind, PMF.pure_bind]
    congr 1; funext α; congr 1; funext β; congr 1; funext hk₁; congr 1; funext hk₂
    congr 1; funext keys; congr 1; funext ⟨sStar, st₁⟩
    by_cases hs : sStar ⊆ sTilde
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      congr 1; funext ⟨chStar, _⟩
      rw [PMF.bind_map]; rfl
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure]
  rw [Experiment.coe_advantage, coe_kdfAdvantage]
  have h1 : Pr[ssCcaExperiment dbe allowPhase2 A] =
      (1 - Pr[ssCcaWorld dbe allowPhase2 A false] + Pr[ssCcaWorld dbe allowPhase2 A true]) / 2 := by
    change (Game.succProbability (ProbComp.eval (Experiment.guessBit _)) : ℝ) = _
    rw [Experiment.eval_guessBit, Game.succProbability_uniform_bool_beq]; rfl
  have h2 : Pr[ssGame1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A] =
      (1 - Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A false] +
        Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A true]) / 2 := by
    change (Game.succProbability (ProbComp.eval (Experiment.guessBit _)) : ℝ) = _
    rw [Experiment.eval_guessBit, Game.succProbability_uniform_bool_beq]; rfl
  have hpf : Pr[ssCcaWorld dbe allowPhase2 A false] =
      Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A false] := by
    rw [hfalse]
  have hpr : Pr[kdfRealExperiment genHK₂ H₂
      (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A)] =
      Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A true] := by
    rw [htrue_real]
  have hpu : Pr[kdfRandExperiment genHK₂
      (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A)] =
      Pr[ssCcaWorld dbe allowPhase2 A true] := by
    rw [htrue_rand]
  rw [h1, h2, hpf, hpr, hpu]
  have hsub :
      (1 - Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A false] +
          Pr[ssCcaWorld dbe allowPhase2 A true]) / 2 -
        (1 - Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A false] +
          Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A true]) / 2 =
      (Pr[ssCcaWorld dbe allowPhase2 A true] -
          Pr[ssWorld1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A true]) / 2 := by ring
  rw [hsub, abs_div, Nat.abs_ofNat, abs_sub_comm]
  ring

/-- `ssGame1` has the exact same distribution as `ssGame1Eager` whenever `1 ≤ ℓb` and `2^ℓb ≤ p`.
-/
private theorem eval_ssGame1_eq_eager [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    ProbComp.eval (ssGame1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A) =
      ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) := by
  simp only [ssGame1, ssGame1Eager, Experiment.eval_guessBit, ssWorld1, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.map_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval A.init)]
  congr 1; funext ⟨sTilde, auStar, st₀⟩
  change (PMF.uniformOfFintype Bool).bind (fun μ ↦
    (ProbComp.eval (dbeSSSetup bg L genHK₁ genHK₂)).bind fun pp ↦ _) = _
  simp only [eval_dbeSSSetup, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext α
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext β
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval genHK₁)]
  congr 1; funext hk₁
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval genHK₂)]
  congr 1; funext hk₂
  set pp := mkSSPP bg L α β hk₁ hk₂
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  rw [eval_sampleSSKeys_dbeSS bg L genHK₁ genHK₂ H₁ H₂ ℓb sTilde pp, PMF.bind_map]
  congr 1; funext γ
  set keys := mkSSKeyMap bg L pp sTilde γ
  have hdec1 : ssDecOracle (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) sTilde pp keys (fun _ ↦ true) =
      ssDecOracleExact bg L H₁ H₂ pp sTilde keys (fun _ ↦ true) :=
    funext (ssDecOracle_dbeSS_eq_exact bg L genHK₁ genHK₂ H₁ H₂ hℓ hle pp sTilde keys _)
  have hdec2 (chStar : SSCH G₁ G₂) :
      ssDecOracle (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) sTilde pp keys
        (allowPhase2 chStar auStar) =
      ssDecOracleExact bg L H₁ H₂ pp sTilde keys (allowPhase2 chStar auStar) :=
    funext (ssDecOracle_dbeSS_eq_exact bg L genHK₁ genHK₂ H₁ H₂ hℓ hle pp sTilde keys _)
  dsimp only [Function.comp_def]
  rw [hdec1, PMF.bind_comm (PMF.uniformOfFintype Bool)]
  symm
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext ⟨sStar, st₁⟩
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFintype Bool)]
  congr 1; funext μ
  by_cases hs : sStar ⊆ sTilde
  · have henc : (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb).encaps = dbeSSEncaps bg L H₁ H₂ := rfl
    simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [henc]
    simp only [eval_dbeSSEncaps, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext t
    rw [hdec2]
    congr 1
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const, PMF.pure_map]

/-! ### Hop 2: CRHF Reduction and Phase-1 Uniform-Tag Guessing Bound -/

private noncomputable def ssInnerG [DecidableEq GT] [Nonempty GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (useNoTag : Bool) (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) : PMF Bool :=
  let (sTilde, auStar, st₀) := initOut
  let pp := mkSSPP bg L α β hk₁ hk₂
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let c1Star := t • bg.g₂
  let ωStar := H₁ hk₁ (c1Star, auStar)
  let O := if useNoTag then ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar
    else ssDecOracleExact bg L H₁ H₂ pp sTilde keys
  (ProbComp.eval ((A.phase1 st₀ pp pks).run (O (fun _ ↦ true)))).bind fun a ↦
    (PMF.uniformOfFintype Bool).bind fun μ ↦
      if a.1 ⊆ sTilde then
        let c2Star := t • ssCipherBase L pp a.1 (restrictKeys a.1 pks) ωStar
        let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
        let ck0 := H₂ hk₂ (t • pp.omega)
        (PMF.uniformOfFintype GT).bind fun rGT ↦
          let ckChal := if μ then H₂ hk₂ rGT else ck0
          (ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
            (O (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)
      else PMF.pure (false == μ)

private noncomputable def ssInnerBad [DecidableEq GT] [Nonempty GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) : PMF Bool :=
  let (sTilde, auStar, st₀) := initOut
  let pp := mkSSPP bg L α β hk₁ hk₂
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let c1Star := t • bg.g₂
  let ωStar := H₁ hk₁ (c1Star, auStar)
  let O₁A := ssDecOracleExact bg L H₁ H₂ pp sTilde keys
  let badP := ssIsBadQuery bg L H₁ pp sTilde pks ωStar
  (ProbComp.eval (runDetect (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
    (A.phase1 st₀ pp pks))).bind fun x ↦
      x.2.elim
        (if x.1.1 ⊆ sTilde then
          let c2Star := t • ssCipherBase L pp x.1.1 (restrictKeys x.1.1 pks) ωStar
          let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
          let ck0 := H₂ hk₂ (t • pp.omega)
          (PMF.uniformOfFintype GT).bind fun rGT ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
              let ckChal := if μ then H₂ hk₂ rGT else ck0
              (ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
                (badP (allowPhase2 chStar auStar))
                (A.phase2 x.1.2 (chStar, ckChal)))).map (·.2.isSome)
        else PMF.pure false)
        (fun _ ↦ PMF.pure true)

private noncomputable def ssInnerCRHF [DecidableEq G₂] [DecidableEq GT] [DecidableEq AU]
    [Nonempty GT] (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) : PMF Bool :=
  let (sTilde, auStar, st₀) := initOut
  let pp := mkSSPP bg L α β hk₁ hk₂
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  let c1Star := t • bg.g₂
  let ωStar := H₁ hk₁ (c1Star, auStar)
  let O₁A := ssDecOracleExact bg L H₁ H₂ pp sTilde keys
  let badP := ssIsBadQuery bg L H₁ pp sTilde pks ωStar
  (ProbComp.eval (runDetect (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
    (A.phase1 st₀ pp pks))).bind fun x ↦
      match x.2 with
      | some q =>
        PMF.pure (decide ((c1Star, auStar) ≠ (q.header.c1, q.aux) ∧
          H₁ hk₁ (c1Star, auStar) = H₁ hk₁ (q.header.c1, q.aux)))
      | none =>
        if x.1.1 ⊆ sTilde then
          let c2Star := t • ssCipherBase L pp x.1.1 (restrictKeys x.1.1 pks) ωStar
          let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
          let ck0 := H₂ hk₂ (t • pp.omega)
          (PMF.uniformOfFintype GT).bind fun rGT ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
              let ckChal := if μ then H₂ hk₂ rGT else ck0
              (ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
                (badP (allowPhase2 chStar auStar))
                (A.phase2 x.1.2 (chStar, ckChal)))).bind fun y ↦
                  match y.2 with
                  | some q =>
                    PMF.pure (decide ((c1Star, auStar) ≠ (q.header.c1, q.aux) ∧
                      H₁ hk₁ (c1Star, auStar) = H₁ hk₁ (q.header.c1, q.aux)))
                  | none => PMF.pure false
        else PMF.pure false

private noncomputable def ssInnerHit [DecidableEq G₂] [DecidableEq GT]
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) : PMF Bool :=
  let (sTilde, _, st₀) := initOut
  let pp := mkSSPP bg L α β hk₁ hk₂
  let keys := mkSSKeyMap bg L pp sTilde γ
  let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  (ProbComp.eval (runDetect (ssDecOracleExact bg L H₁ H₂ pp sTilde keys (fun _ ↦ true))
    (fun q ↦ decide (q.header.c1 = t • bg.g₂)) (A.phase1 st₀ pp pks))).map (·.2.isSome)

private theorem hop2_inner_bad_le [DecidableEq G₂] [DecidableEq GT] [DecidableEq AU]
    [Nonempty GT] (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (hallow : ∀ chStar auStar q,
      allowPhase2 chStar auStar q = true → (q.header.c1, q.aux) ≠ (chStar.c1, auStar))
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) :
    ssInnerBad bg L H₁ H₂ allowPhase2 A initOut α β hk₁ hk₂ γ t true ≤
      ssInnerCRHF bg L H₁ H₂ allowPhase2 A initOut α β hk₁ hk₂ γ t true +
      ssInnerHit bg L H₁ H₂ A initOut α β hk₁ hk₂ γ t true := by
  rcases initOut with ⟨sTilde, auStar, st₀⟩
  set pp := mkSSPP bg L α β hk₁ hk₂
  set keys := mkSSKeyMap bg L pp sTilde γ
  set pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  set c1Star := t • bg.g₂
  set ωStar := H₁ hk₁ (c1Star, auStar)
  set O₁A := ssDecOracleExact bg L H₁ H₂ pp sTilde keys
  set badP := ssIsBadQuery bg L H₁ pp sTilde pks ωStar
  set μ₁ := ProbComp.eval (runDetect (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
    (A.phase1 st₀ pp pks))
  have hhit_le :
      (μ₁.map fun x ↦ x.2.elim false fun q ↦ decide (q.header.c1 = t • bg.g₂)) true ≤
        ssInnerHit bg L H₁ H₂ A (sTilde, auStar, st₀) α β hk₁ hk₂ γ t true :=
    eval_runDetect_some_and_le (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
      (fun q ↦ decide (q.header.c1 = t • bg.g₂)) (A.phase1 st₀ pp pks)
  refine le_trans ?_ (add_le_add le_rfl hhit_le)
  have hmap :
      (μ₁.map fun x ↦ x.2.elim false fun q ↦ decide (q.header.c1 = t • bg.g₂)) true =
      ∑' x, μ₁ x * x.2.elim 0 fun q ↦ if q.header.c1 = t • bg.g₂ then 1 else 0 := by
    rw [PMF.map_apply]
    refine tsum_congr fun ⟨a, o⟩ ↦ ?_
    cases o with
    | none => simp
    | some q => by_cases h : q.header.c1 = t • bg.g₂ <;> simp [h]
  change (μ₁.bind _) true ≤ (μ₁.bind _) true + _
  rw [PMF.bind_apply, PMF.bind_apply, hmap, ← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  rw [← mul_add]
  by_cases hx : x ∈ μ₁.support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases x with ⟨a, o⟩
    cases o with
    | some q =>
      have hqbad := runDetect_some_isBad (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
        (A.phase1 st₀ pp pks) (a, some q) hx q rfl
      rw [ssIsBadQuery_eq_true_iff] at hqbad
      have hhash : H₁ hk₁ (t • bg.g₂, auStar) = H₁ hk₁ (q.header.c1, q.aux) :=
        hqbad.2.2.2.2.2.symm
      by_cases hne : (t • bg.g₂, auStar) ≠ (q.header.c1, q.aux)
      · have hcoll : decide ((t • bg.g₂, auStar) ≠ (q.header.c1, q.aux) ∧
            H₁ hk₁ (t • bg.g₂, auStar) = H₁ hk₁ (q.header.c1, q.aux)) = true :=
          decide_eq_true ⟨hne, hhash⟩
        simp only [Option.elim_some, PMF.pure_apply, hcoll, ↓reduceIte]
        exact le_self_add
      · have heq : q.header.c1 = t • bg.g₂ := (congrArg Prod.fst (not_not.mp hne)).symm
        simp only [Option.elim_some, PMF.pure_apply, heq, ↓reduceIte]
        exact le_add_self
    | none =>
      simp only [Option.elim_none, add_zero]
      split_ifs with hs
      · set c2Star := t • ssCipherBase L pp a.1 (restrictKeys a.1 pks) ωStar
        set chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
        set ck0 := H₂ hk₂ (t • pp.omega)
        simp only [PMF.bind_apply]
        refine tsum_le_tsum fun rGT ↦ mul_le_mul_of_nonneg_left ?_ zero_le
        refine tsum_le_tsum fun μ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.map_apply]
        refine tsum_le_tsum fun y ↦ ?_
        set μ₂ := ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
          (badP (allowPhase2 chStar auStar))
          (A.phase2 a.2 (chStar, if μ then H₂ hk₂ rGT else ck0)))
        by_cases hy : y ∈ μ₂.support
        · rcases y with ⟨g, oy⟩
          cases oy with
          | none => simp
          | some q =>
            have hqbad := runDetect_some_isBad (O₁A (allowPhase2 chStar auStar))
              (badP (allowPhase2 chStar auStar)) _ (g, some q) hy q rfl
            rw [ssIsBadQuery_eq_true_iff] at hqbad
            have hne : (t • bg.g₂, auStar) ≠ (q.header.c1, q.aux) :=
              (hallow chStar auStar q hqbad.1).symm
            have hhash : H₁ hk₁ (t • bg.g₂, auStar) = H₁ hk₁ (q.header.c1, q.aux) :=
              hqbad.2.2.2.2.2.symm
            have hcoll : decide ((t • bg.g₂, auStar) ≠ (q.header.c1, q.aux) ∧
                H₁ hk₁ (t • bg.g₂, auStar) = H₁ hk₁ (q.header.c1, q.aux)) = true :=
              decide_eq_true ⟨hne, hhash⟩
            simp only [Option.isSome_some, ↓reduceIte, PMF.pure_apply, hcoll, mul_one, le_refl]
        · have hy0 : μ₂ y = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hy)
          refine le_trans ?_ zero_le
          split_ifs
          · exact le_of_eq hy0
          · exact le_rfl
      · simp
  · have hx0 : μ₁ x = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hx)
    simp [hx0]

private theorem hop2_inner_diff_le [DecidableEq GT] [Nonempty GT]
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    (initOut : Finset (Fin L) × AU × σ₀)
    (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) (γ : Fin L → ZMod p) (t : ZMod p) :
    ssInnerG bg L H₁ H₂ allowPhase2 A false initOut α β hk₁ hk₂ γ t true ≤
      ssInnerG bg L H₁ H₂ allowPhase2 A true initOut α β hk₁ hk₂ γ t true +
      ssInnerBad bg L H₁ H₂ allowPhase2 A initOut α β hk₁ hk₂ γ t true ∧
    ssInnerG bg L H₁ H₂ allowPhase2 A true initOut α β hk₁ hk₂ γ t true ≤
      ssInnerG bg L H₁ H₂ allowPhase2 A false initOut α β hk₁ hk₂ γ t true +
      ssInnerBad bg L H₁ H₂ allowPhase2 A initOut α β hk₁ hk₂ γ t true := by
  have hagree : ∀ (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (sTilde : Finset (Fin L))
      (keys : Fin L → Option (SSUSK G₁ × SSUPK L G₁ G₂)) (ωStar : ZMod p)
      (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
      (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU),
      ssIsBadQuery bg L H₁ pp sTilde (fun j ↦ (keys j).map Prod.snd) ωStar allow q = false →
      ProbComp.eval (ssDecOracleExact bg L H₁ H₂ pp sTilde keys allow q) =
        ProbComp.eval (ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar allow q) := by
    intro pp sTilde keys ωStar allow q hnotbad
    by_cases hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
        (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)
    · rw [ssDecOracleExact_of_adm bg L H₁ H₂ pp sTilde keys allow q hadm,
        ssDecOracleNoTag_of_adm bg L H₁ H₂ pp sTilde keys ωStar allow q hadm]
      set pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
      set fullPks := mergeSSKeys sTilde q.users pks q.extKeys
      set ω := H₁ pp.hk₁ (q.header.c1, q.aux)
      set base := ssCipherBase L pp q.users fullPks ω
      by_cases hpair : bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1
      · rw [ite_eq_left hpair]
        cases hki : keys q.idx with
        | none => rfl
        | some kp =>
          dsimp only
          rw [dbeSSDecaps_of_invalid_pair bg L H₁ H₂ q.users q.header q.idx kp.1 fullPks pp q.aux
            hpair]
      · have hpair_eq : bg.e q.header.c2 bg.g₂ = bg.e base q.header.c1 := not_not.mp hpair
        have hωne : ω ≠ ωStar := by
          intro hωeq
          rw [ssIsBadQuery_eq_false_iff] at hnotbad
          exact hnotbad ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2, hpair_eq, hωeq⟩
        rw [ite_eq_right hpair, ite_eq_right hωne]
    · rw [ssDecOracleExact_of_not_adm bg L H₁ H₂ pp sTilde keys allow q hadm,
        ssDecOracleNoTag_of_not_adm bg L H₁ H₂ pp sTilde keys ωStar allow q hadm]
  rcases initOut with ⟨sTilde, auStar, st₀⟩
  set pp := mkSSPP bg L α β hk₁ hk₂
  set keys := mkSSKeyMap bg L pp sTilde γ
  set pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
  set c1Star := t • bg.g₂
  set ωStar := H₁ hk₁ (c1Star, auStar)
  set O₁A := ssDecOracleExact bg L H₁ H₂ pp sTilde keys
  set O₁B := ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar
  set badP := ssIsBadQuery bg L H₁ pp sTilde pks ωStar
  let μ₁A := ProbComp.eval (runDetect (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
    (A.phase1 st₀ pp pks))
  let μ₁B := ProbComp.eval (runDetect (O₁B (fun _ ↦ true)) (badP (fun _ ↦ true))
    (A.phase1 st₀ pp pks))
  have hnone1 : ∀ a, μ₁A (a, none) = μ₁B (a, none) :=
    eval_runDetect_none_eq (hagree pp sTilde keys ωStar (fun _ ↦ true)) (A.phase1 st₀ pp pks)
  let g1 (O : (SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool) →
      SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → ProbComp (Option K))
      (a : Finset (Fin L) × σ₁) : PMF Bool :=
    (PMF.uniformOfFintype Bool).bind fun μ ↦
      if a.1 ⊆ sTilde then
        let c2Star := t • ssCipherBase L pp a.1 (restrictKeys a.1 pks) ωStar
        let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
        let ck0 := H₂ hk₂ (t • pp.omega)
        (PMF.uniformOfFintype GT).bind fun rGT ↦
          let ckChal := if μ then H₂ hk₂ rGT else ck0
          (ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
            (O (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)
      else PMF.pure (false == μ)
  let b₂ (a : Finset (Fin L) × σ₁) : PMF Bool :=
    if a.1 ⊆ sTilde then
      let c2Star := t • ssCipherBase L pp a.1 (restrictKeys a.1 pks) ωStar
      let chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
      let ck0 := H₂ hk₂ (t • pp.omega)
      (PMF.uniformOfFintype GT).bind fun rGT ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
          let ckChal := if μ then H₂ hk₂ rGT else ck0
          (ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
            (badP (allowPhase2 chStar auStar))
            (A.phase2 a.2 (chStar, ckChal)))).map (·.2.isSome)
    else PMF.pure false
  have hG1A : ssInnerG bg L H₁ H₂ allowPhase2 A false (sTilde, auStar, st₀) α β hk₁ hk₂ γ t =
      μ₁A.bind fun x ↦ g1 O₁A x.1 := by
    have hmap := eval_runDetect_map_fst (O₁A (fun _ ↦ true)) (badP (fun _ ↦ true))
      (A.phase1 st₀ pp pks)
    change (ProbComp.eval ((A.phase1 st₀ pp pks).run (O₁A (fun _ ↦ true)))).bind (g1 O₁A) = _
    rw [← hmap, PMF.bind_map]; rfl
  have hG1B : ssInnerG bg L H₁ H₂ allowPhase2 A true (sTilde, auStar, st₀) α β hk₁ hk₂ γ t =
      μ₁B.bind fun x ↦ g1 O₁B x.1 := by
    have hmap := eval_runDetect_map_fst (O₁B (fun _ ↦ true)) (badP (fun _ ↦ true))
      (A.phase1 st₀ pp pks)
    change (ProbComp.eval ((A.phase1 st₀ pp pks).run (O₁B (fun _ ↦ true)))).bind (g1 O₁B) = _
    rw [← hmap, PMF.bind_map]; rfl
  have hBadEq : ssInnerBad bg L H₁ H₂ allowPhase2 A (sTilde, auStar, st₀) α β hk₁ hk₂ γ t =
      μ₁A.bind fun x ↦ x.2.elim (b₂ x.1) fun _ ↦ PMF.pure true := rfl
  have hphase2 (a : Finset (Fin L) × σ₁) :
      g1 O₁A a true ≤ g1 O₁B a true + b₂ a true ∧
      g1 O₁B a true ≤ g1 O₁A a true + b₂ a true := by
    by_cases hs : a.1 ⊆ sTilde
    · set c2Star := t • ssCipherBase L pp a.1 (restrictKeys a.1 pks) ωStar
      set chStar : SSCH G₁ G₂ := ⟨c1Star, c2Star⟩
      set ck0 := H₂ hk₂ (t • pp.omega)
      have hstep_inner (μ : Bool) (rGT : GT) :
          let ckChal := if μ then H₂ hk₂ rGT else ck0
          let νA := ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
            (badP (allowPhase2 chStar auStar)) (A.phase2 a.2 (chStar, ckChal)))
          let νB := ProbComp.eval (runDetect (O₁B (allowPhase2 chStar auStar))
            (badP (allowPhase2 chStar auStar)) (A.phase2 a.2 (chStar, ckChal)))
          ((ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
              (O₁A (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)) true ≤
            ((ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
              (O₁B (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)) true +
            (νA.map (·.2.isSome)) true ∧
          ((ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
              (O₁B (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)) true ≤
            ((ProbComp.eval ((A.phase2 a.2 (chStar, ckChal)).run
              (O₁A (allowPhase2 chStar auStar)))).bind fun g ↦ PMF.pure (g == μ)) true +
            (νA.map (·.2.isSome)) true := by
        intro ckChal νA νB
        have hn2 : ∀ g, νA (g, none) = νB (g, none) :=
          eval_runDetect_none_eq (hagree pp sTilde keys ωStar (allowPhase2 chStar auStar)) _
        have h1 := apply_true_le_of_none_eq νA νB hn2 (fun g ↦ PMF.pure (g == μ))
        have h2 := apply_true_le_of_none_eq νB νA (fun g ↦ (hn2 g).symm) (fun g ↦ PMF.pure (g == μ))
        rw [isSome_eq_of_none_eq νB νA (fun g ↦ (hn2 g).symm)] at h2
        have hmA := eval_runDetect_map_fst (O₁A (allowPhase2 chStar auStar))
          (badP (allowPhase2 chStar auStar)) (A.phase2 a.2 (chStar, ckChal))
        have hmB := eval_runDetect_map_fst (O₁B (allowPhase2 chStar auStar))
          (badP (allowPhase2 chStar auStar)) (A.phase2 a.2 (chStar, ckChal))
        rw [← hmA, ← hmB, PMF.bind_map, PMF.bind_map]
        exact ⟨h1, h2⟩
      have hb₂_comm :
          b₂ a = (PMF.uniformOfFintype Bool).bind fun μ ↦
            (PMF.uniformOfFintype GT).bind fun rGT ↦
              let ckChal := if μ then H₂ hk₂ rGT else ck0
              (ProbComp.eval (runDetect (O₁A (allowPhase2 chStar auStar))
                (badP (allowPhase2 chStar auStar))
                (A.phase2 a.2 (chStar, ckChal)))).map (·.2.isSome) := by
        simp only [b₂, hs, ↓reduceIte, c2Star, chStar, ck0]
        exact PMF.bind_comm _ _ _
      constructor
      · simp only [g1, hs, ↓reduceIte, hb₂_comm]
        exact bind_apply_le_add_bind _ _ _ _ fun μ ↦
          bind_apply_le_add_bind _ _ _ _ fun rGT ↦ (hstep_inner μ rGT).1
      · simp only [g1, hs, ↓reduceIte, hb₂_comm]
        exact bind_apply_le_add_bind _ _ _ _ fun μ ↦
          bind_apply_le_add_bind _ _ _ _ fun rGT ↦ (hstep_inner μ rGT).2
    · simp [g1, b₂, hs]
  rw [hG1A, hG1B, hBadEq]
  refine ⟨apply_true_le_of_none_eq_two_phase μ₁A μ₁B hnone1 (g1 O₁A) (g1 O₁B) b₂
      (fun a ↦ (hphase2 a).1), ?_⟩
  have h2 := apply_true_le_of_none_eq_two_phase μ₁B μ₁A (fun a ↦ (hnone1 a).symm)
    (g1 O₁B) (g1 O₁A) b₂ (fun a ↦ (hphase2 a).2)
  rwa [two_phase_bad_eq_of_none_eq μ₁B μ₁A (fun a ↦ (hnone1 a).symm) b₂] at h2

private theorem hop2_crhf_and_phase1 [DecidableEq G₂] [DecidableEq GT] [DecidableEq AU]
    [Nonempty GT] (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (hallow : ∀ chStar auStar q,
      allowPhase2 chStar auStar q = true → (q.header.c1, q.aux) ≠ (chStar.c1, auStar))
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    {q₁ : ℕ} (hq₁ : ∀ st₀ pp pks, (A.phase1 st₀ pp pks).IsQueryBounded q₁) :
    (Experiment.advantage
        (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A)
        (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) : ℝ) ≤
      (crhfAdvantage genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
        (q₁ : ℝ) / (p : ℝ) := by
  let B_enn : ℝ≥0∞ :=
    ProbComp.eval (crhfExperiment genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A)) true +
      (q₁ : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
  have hB_ne : B_enn ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)))⟩
  have hinner := hop2_inner_diff_le bg L H₁ H₂ allowPhase2 A
  have hbad_le := hop2_inner_bad_le bg L H₁ H₂ allowPhase2 hallow A
  have hG1 : ssAvg7 (p := p) (L := L) (ProbComp.eval A.init) (ProbComp.eval genHK₁)
      (ProbComp.eval genHK₂) (ssInnerG bg L H₁ H₂ allowPhase2 A false) =
      ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) := by
    simp only [ssAvg7, ssInnerG, Bool.false_eq_true, ↓reduceIte, ssGame1Eager, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun α ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun β ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun hk₁ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun hk₂ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun γ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun t ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨sStar, st₁⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
    by_cases hs : sStar ⊆ sTilde
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure]
  have hG2 : ssAvg7 (p := p) (L := L) (ProbComp.eval A.init) (ProbComp.eval genHK₁)
      (ProbComp.eval genHK₂) (ssInnerG bg L H₁ H₂ allowPhase2 A true) =
      ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) := by
    simp only [ssAvg7, ssInnerG, ↓reduceIte, ssGame2, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun α ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun β ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun hk₁ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun hk₂ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun γ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun t ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨sStar, st₁⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
    by_cases hs : sStar ⊆ sTilde
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure]
  have hcrhf : ssAvg7 (p := p) (L := L) (ProbComp.eval A.init) (ProbComp.eval genHK₁)
      (ProbComp.eval genHK₂) (ssInnerCRHF bg L H₁ H₂ allowPhase2 A) =
      ProbComp.eval (crhfExperiment genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A)) := by
    symm
    rw [eval_crhfExperiment]
    simp only [eval_crhfFinder, PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval genHK₁) (ProbComp.eval A.init)]
    dsimp only [ssAvg7]
    congr 1; funext ⟨sTilde, auStar, st₀⟩
    rw [PMF.bind_comm (ProbComp.eval genHK₁) (PMF.uniformOfFintype (ZMod p))]
    congr 1; funext α
    rw [PMF.bind_comm (ProbComp.eval genHK₁) (PMF.uniformOfFintype (ZMod p))]
    congr 1; funext β
    congr 1; funext hk₁; congr 1; funext hk₂; congr 1; funext γ; congr 1; funext t
    dsimp only [ssInnerCRHF]
    congr 1; funext ⟨⟨sStar, st₁⟩, bad1⟩
    cases bad1 with
    | some q => simp only [PMF.pure_bind]
    | none =>
      by_cases hs : sStar ⊆ sTilde
      · simp only [hs, ↓reduceIte, PMF.bind_bind]
        congr 1; funext rGT; congr 1; funext μ; congr 1; funext ⟨g, bad2⟩
        cases bad2 with
        | some q => simp only [PMF.pure_bind]
        | none =>
          simp only [PMF.pure_bind, ne_eq, not_true_eq_false, false_and, decide_false]
      · simp only [hs, ↓reduceIte, PMF.pure_bind, ne_eq, not_true_eq_false, false_and, decide_false]
  have hhit : ssAvg7 (p := p) (L := L) (ProbComp.eval A.init) (ProbComp.eval genHK₁)
      (ProbComp.eval genHK₂) (ssInnerHit bg L H₁ H₂ A) true ≤ (q₁ : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨sTilde, _, st₀⟩ _ ↦ ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun α _ ↦ ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun β _ ↦ ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun hk₁ _ ↦ ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun hk₂ _ ↦ ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun γ _ ↦ ?_
    exact phase1_c1_hit_le bg L _ (hq₁ st₀ _ _)
  have hbad_total : ssAvg7 (p := p) (L := L) (ProbComp.eval A.init) (ProbComp.eval genHK₁)
      (ProbComp.eval genHK₂) (ssInnerBad bg L H₁ H₂ allowPhase2 A) true ≤ B_enn :=
    (ssAvg7_le (p := p) (L := L) _ _ _ _ _ _ hbad_le).trans
      (add_le_add (le_of_eq (by rw [hcrhf])) hhit)
  have hle1 : ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) true ≤
      ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) true + B_enn := by
    rw [← hG1, ← hG2]
    exact (ssAvg7_le (p := p) (L := L) _ _ _ _ _ _
      fun a α β h1 h2 γ t ↦ (hinner a α β h1 h2 γ t).1).trans (add_le_add le_rfl hbad_total)
  have hle2 : ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) true ≤
      ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) true + B_enn := by
    rw [← hG1, ← hG2]
    exact (ssAvg7_le (p := p) (L := L) _ _ _ _ _ _
      fun a α β h1 h2 γ t ↦ (hinner a α β h1 h2 γ t).2).trans (add_le_add le_rfl hbad_total)
  have hadv := Game.advantage_le_of_apply_le hB_ne hle1 hle2
  have hB_toReal : B_enn.toReal =
      (crhfAdvantage genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
        (q₁ : ℝ) / (p : ℝ) := by
    simp only [B_enn, coe_crhfAdvantage]
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)))),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
  exact hadv.trans (le_of_eq hB_toReal)

/-! ### Hop 3: Real `(L + 1)`-BDHE Tuple Matches Game 2 -/

private theorem hop3_bdhe_real [DecidableEq GT] [Nonempty GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    ProbComp.eval (bdheRealExperiment bg (L + 1)
        (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A)) =
      ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) := by
  have horacle : ∀ (a : ZMod p) (β' ωStar : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂)
      (sTilde : Finset (Fin L)) (γ' : Fin L → ZMod p)
      (allow : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
      (q : SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU),
      let pp := mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂
      let keys := mkSSKeyMap bg L pp sTilde (fun j ↦ γ' j - a ^ (j.val + 1))
      let pks : Fin L → Option (SSUPK L G₁ G₂) := fun j ↦ (keys j).map Prod.snd
      ProbComp.eval (bdheSimDecOracle bg L H₁ H₂ pp sTilde β' ωStar γ' pks allow q) =
        ProbComp.eval (ssDecOracleNoTag bg L H₁ H₂ pp sTilde keys ωStar allow q) := by
    intro a β' ωStar hk₁ hk₂ sTilde γ' allow q pp keys pks
    by_cases hadm : allow q = true ∧ q.idx ∈ q.users ∧ q.idx ∈ sTilde ∧
        (∀ j ∈ q.users, j ∉ sTilde → ∃ upk, q.extKeys j = some upk ∧ SSValidKey bg L pp j upk)
    · rw [bdheSimDecOracle_of_adm bg L H₁ H₂ pp sTilde β' ωStar γ' pks allow q hadm,
        ssDecOracleNoTag_of_adm bg L H₁ H₂ pp sTilde keys ωStar allow q hadm]
      set fullPks := mergeSSKeys sTilde q.users pks q.extKeys
      set ω := H₁ pp.hk₁ (q.header.c1, q.aux)
      set base := ssCipherBase L pp q.users fullPks ω
      by_cases hpair : bg.e q.header.c2 bg.g₂ ≠ bg.e base q.header.c1
      · rw [ite_eq_left hpair, ite_eq_left hpair]
      · by_cases hω : ω = ωStar
        · rw [ite_eq_right hpair, ite_eq_right hpair, ite_eq_left hω, ite_eq_left hω]
        · rw [ite_eq_right hpair, ite_eq_right hpair, ite_eq_right hω, ite_eq_right hω]
          have hki : keys q.idx = some (mkSSKey bg L pp q.idx (γ' q.idx - a ^ (q.idx.val + 1))) :=
            by simp [keys, hadm.2.2.1]
          rw [hki]
          have hfullValid :
              ∀ j ∈ q.users, ∃ pkj, fullPks j = some pkj ∧ SSValidKey bg L pp j pkj := by
            intro j hj
            by_cases hjT : j ∈ sTilde
            · refine ⟨(mkSSKey bg L pp j (γ' j - a ^ (j.val + 1))).2, ?_,
                ssValidKey_mkSSKey bg L pp j _⟩
              simp [fullPks, hj, hjT, pks, keys]
            · obtain ⟨upk, hupk, hval⟩ := hadm.2.2.2 j hj hjT
              refine ⟨upk, ?_, hval⟩
              simp [fullPks, hj, hjT, hupk]
          have hallSome : ∀ j ∈ q.users, (fullPks j).isSome = true := by
            intro j hj
            obtain ⟨pkj, hpkj, -⟩ := hfullValid j hj
            simp [hpkj]
          rw [eval_dbeSSDecaps_of_valid bg L H₁ H₂ q.users q.header q.idx _ fullPks pp q.aux
            hadm.2.1 hallSome (not_not.mp hpair)]
          simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
          have heq_gt : ∀ r' : ZMod p,
              bdheSimDecapsGT bg L pp β' ωStar γ' q.users q.header q.idx fullPks ω r' =
                ssDecapsGT bg L pp q.users q.header q.idx
                  (mkSSKey bg L pp q.idx (γ' q.idx - a ^ (q.idx.val + 1))).1
                  fullPks ω (a * (ω - ωStar)⁻¹ + r') :=
            fun r' ↦ bdheSim_decaps_gt_eq bg L a β' ωStar hk₁ hk₂ q.users q.idx γ' fullPks
              hfullValid q.header ω r' hω
          simp_rw [heq_gt]
          exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (a * (ω - ωStar)⁻¹))
            (fun r ↦ PMF.pure (some (H₂ pp.hk₂
              (ssDecapsGT bg L pp q.users q.header q.idx
                (mkSSKey bg L pp q.idx (γ' q.idx - a ^ (q.idx.val + 1))).1 fullPks ω r))))
    · rw [bdheSimDecOracle_of_not_adm bg L H₁ H₂ pp sTilde β' ωStar γ' pks allow q hadm,
        ssDecOracleNoTag_of_not_adm bg L H₁ H₂ pp sTilde keys ωStar allow q hadm]
  rw [eval_bdheRealExperiment]
  simp only [eval_bdheSim, ssGame2, ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_lhs =>
    arg 2; ext a
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval A.init)]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval A.init)]
  congr 1; funext ⟨sTilde, auStar, st₀⟩
  congr 1; funext a
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval genHK₁)]
  conv_lhs =>
    arg 2; ext hk₁
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval genHK₂)]
  conv_rhs =>
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval genHK₁)]
    arg 2; ext hk₁
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (ProbComp.eval genHK₂)]
    arg 2; ext hk₂
    arg 2; ext β
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → ZMod p)) (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext hk₁
  congr 1; funext hk₂
  conv_rhs =>
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p)) (PMF.uniformOfFintype (ZMod p))]
  congr 1; funext b
  set ωStar := H₁ hk₁ (b • bg.g₂, auStar)
  conv_rhs =>
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (-ωStar * a ^ (L + 1)))]
  congr 1; funext β'
  conv_rhs =>
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.subRight (fun j : Fin L ↦ a ^ (j.val + 1)))]
  congr 1; funext γ'
  have hpp : bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 2) * b) • bg.gt))
      β' ωStar hk₁ hk₂ = mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂ :=
    bdheSimPP_eq_mkSSPP bg L a b _ β' ωStar hk₁ hk₂
  have hpks :
      (fun j ↦ if j ∈ sTilde then
        some (bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 2) * b) • bg.gt)) j (γ' j))
        else none) =
      (fun j ↦ (mkSSKeyMap bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) sTilde
        (fun j ↦ γ' j - a ^ (j.val + 1)) j).map Prod.snd) := by
    funext j
    by_cases hj : j ∈ sTilde
    · simp only [hj, ↓reduceIte, mkSSKeyMap_of_mem, Option.map_some]
      exact congrArg some (bdheSimUPK_eq_mkSSKey bg L a b _ β' ωStar hk₁ hk₂ j (γ' j))
    · simp [hj]
  have hadd : (Equiv.addLeft (-ωStar * a ^ (L + 1))) β' = -ωStar * a ^ (L + 1) + β' := rfl
  have hsub : (Equiv.subRight (fun j : Fin L ↦ a ^ (j.val + 1))) γ' =
      fun j ↦ γ' j - a ^ (j.val + 1) := rfl
  rw [hadd, hsub]
  have hg2b : (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 1 + 1) * b) • bg.gt)).g2b = b • bg.g₂ := rfl
  have hg1b : (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 1 + 1) * b) • bg.gt)).g1b = b • bg.g₁ := rfl
  have hch : (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 1 + 1) * b) • bg.gt)).challenge =
      (a ^ (L + 2) * b) • bg.gt := rfl
  simp only [hg2b, hg1b, hch]
  have hpp' : bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 1 + 1) * b) • bg.gt))
      β' (H₁ hk₁ (b • bg.g₂, auStar)) hk₁ hk₂ =
      mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂ := hpp
  have hpks' :
      (fun j ↦ if j ∈ sTilde then
        some (bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b ((a ^ (L + 1 + 1) * b) • bg.gt))
          j (γ' j))
        else none) =
      (fun j ↦ (mkSSKeyMap bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) sTilde
        (fun j ↦ γ' j - a ^ (j.val + 1)) j).map Prod.snd) := hpks
  simp only [hpp', hpks']
  rw [eval_run_congr (horacle a β' ωStar hk₁ hk₂ sTilde γ' (fun _ ↦ true))]
  congr 1; funext ⟨sStar, st₁⟩
  congr 1; funext μ
  by_cases hs : sStar ⊆ sTilde
  · have hc2 :
        (β' + ∑ j ∈ sStar, γ' j) • (b • bg.g₁) =
          b • ssCipherBase L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) sStar
            (restrictKeys sStar fun j ↦
              (mkSSKeyMap bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) sTilde
                (fun j ↦ γ' j - a ^ (j.val + 1)) j).map Prod.snd) ωStar := by
      have h := bdheSim_challenge_c2_eq bg L a b β' ωStar hk₁ hk₂ sTilde sStar hs γ'
      have hmap :
          (fun j ↦ (mkSSKeyMap bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) sTilde
            (fun j ↦ γ' j - a ^ (j.val + 1)) j).map Prod.snd) =
          (fun j ↦ if j ∈ sTilde then
            some (mkSSKey bg L (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂) j
              (γ' j - a ^ (j.val + 1))).2 else none) := by
        funext j; by_cases hj : j ∈ sTilde <;> simp [hj]
      simpa only [hmap] using h
    have hck0 : (a ^ (L + 2) * b) • bg.gt =
        b • (mkSSPP bg L a (-ωStar * a ^ (L + 1) + β') hk₁ hk₂).omega := by
      simp only [mkSSPP_omega, smul_smul, mul_comm]
    simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [hc2, hck0]
    congr 1; funext rGT
    rw [eval_run_congr (horacle a β' ωStar hk₁ hk₂ sTilde γ' _)]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure]

/-! ### Hop 4: Random `(L + 1)`-BDHE Tuple Gives Fair Coin (`Pr = 1/2`) -/

private theorem hop4_bdhe_rand [DecidableEq GT] (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁) :
    ProbComp.eval (bdheRandExperiment bg (L + 1)
        (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A)) =
      PMF.uniformOfFintype Bool := by
  have : Nonempty GT := ⟨bg.gt⟩
  rw [eval_bdheRandExperiment_eq_uniform]
  have hinner (a b : ZMod p) :
      ((PMF.uniformOfFintype GT).bind fun z ↦
        ProbComp.eval (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A
          (mkBDHEInstance bg (L + 1) a b z))) = PMF.uniformOfFintype Bool := by
    simp only [eval_bdheSim]
    have hpp_z (z : GT) (β' ωStar : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) :
        bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b z) β' ωStar hk₁ hk₂ =
          bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b 0) β' ωStar hk₁ hk₂ := rfl
    have hupk_z (z : GT) (j : Fin L) (γ' : ZMod p) :
        bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b z) j γ' =
          bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b 0) j γ' := rfl
    have hg2b (z : GT) : (mkBDHEInstance bg (L + 1) a b z).g2b = b • bg.g₂ := rfl
    have hg1b (z : GT) : (mkBDHEInstance bg (L + 1) a b z).g1b = b • bg.g₁ := rfl
    have hch (z : GT) : (mkBDHEInstance bg (L + 1) a b z).challenge = z := rfl
    simp_rw [hpp_z, hupk_z, hg2b, hg1b, hch]
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (ProbComp.eval A.init)]
    refine (congrArg _ (funext fun ⟨sTilde, auStar, st₀⟩ ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (ProbComp.eval genHK₁)]
    refine (congrArg _ (funext fun hk₁ ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (ProbComp.eval genHK₂)]
    refine (congrArg _ (funext fun hk₂ ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (PMF.uniformOfFintype (ZMod p))]
    refine (congrArg _ (funext fun β' ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (PMF.uniformOfFintype (Fin L → ZMod p))]
    refine (congrArg _ (funext fun γ' ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT)]
    refine (congrArg _ (funext fun ⟨sStar, st₁⟩ ↦ ?_)).trans (PMF.bind_const _ _)
    rw [PMF.bind_comm (PMF.uniformOfFintype GT) (PMF.uniformOfFintype Bool)]
    by_cases hs : sStar ⊆ sTilde
    · set c1Star := b • bg.g₂
      set ωStar := H₁ hk₁ (c1Star, auStar)
      set pp0 := bdheSimPP bg L (mkBDHEInstance bg (L + 1) a b 0) β' ωStar hk₁ hk₂
      set simPks0 : Fin L → Option (SSUPK L G₁ G₂) :=
        fun j ↦ if j ∈ sTilde then
          some (bdheSimUPK bg L (mkBDHEInstance bg (L + 1) a b 0) j (γ' j)) else none
      set chStar : SSCH G₁ G₂ := ⟨c1Star, (β' + ∑ j ∈ sStar, γ' j) • (b • bg.g₁)⟩
      let m : PMF Bool :=
        (PMF.uniformOfFintype GT).bind fun r ↦
          ProbComp.eval ((A.phase2 st₁ (chStar, H₂ hk₂ r)).run
            (bdheSimDecOracle bg L H₁ H₂ pp0 sTilde β' ωStar γ' simPks0
              (allowPhase2 chStar auStar)))
      have hμ (μ : Bool) :
          ((PMF.uniformOfFintype GT).bind fun z ↦
            if sStar ⊆ sTilde then
              (PMF.uniformOfFintype GT).bind fun rGT ↦
                let ckChal := if μ then H₂ hk₂ rGT else H₂ hk₂ z
                (ProbComp.eval ((A.phase2 st₁ (chStar, ckChal)).run
                  (bdheSimDecOracle bg L H₁ H₂ pp0 sTilde β' ωStar γ' simPks0
                    (allowPhase2 chStar auStar)))).bind fun guess ↦ PMF.pure (guess == μ)
            else PMF.pure (false == μ)) = m.map (· == μ) := by
        simp only [hs, ↓reduceIte]
        rw [PMF.map_bind]
        cases μ
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def]
          congr 1; funext z
          exact PMF.bind_const _ _
        · simp only [↓reduceIte, PMF.map, Function.comp_def]
          exact PMF.bind_const _ _
      simp_rw [hμ]
      exact Game.uniform_bool_bind_map_beq_const m
    · simp only [hs, ↓reduceIte]
      have hconst (μ : Bool) :
          ((PMF.uniformOfFintype GT).bind fun _ ↦ PMF.pure (false == μ)) =
            (PMF.pure false).map (· == μ) := by
        rw [PMF.bind_const, PMF.pure_map]
      simp_rw [hconst]
      exact Game.uniform_bool_bind_map_beq_const (PMF.pure false)
  simp_rw [hinner, PMF.bind_const]

/-! ### Theorem 5.1 (`thm:dbe-sscca-sec`) -/

/-- **Theorem 5.1 (`thm:dbe-sscca-sec`)**: Concrete semi-static CCA security of `DBE_SS`.
For every batch-verification parameter `1 ≤ ℓb` with `2^ℓb ≤ p`, every tag-distinct Phase-2
admissibility predicate `allowPhase2` (e.g., `ssAllowNeTag` or `ssAllowNeAux`), and every SS-CCA
adversary `A` making at most `q₁` Phase-1 decryption queries:
`Adv^{SS-CCA}(A) ≤ Adv^{(L+1)-BDHE}(B₁(A)) + Adv^{CRHF}(B₂(A)) + (1/2) Adv^{KDF}(B_kdf(A)) + q₁/p`.
-/
theorem dbeSS_ssCcaAdvantage_le [DecidableEq G₂] [DecidableEq GT] [DecidableEq AU]
    [Fintype K] [Nonempty K]
    (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (hallow : ∀ chStar auStar q,
      allowPhase2 chStar auStar q = true → (q.header.c1, q.aux) ≠ (chStar.c1, auStar))
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    {q₁ : ℕ} (hq₁ : ∀ st₀ pp pks, (A.phase1 st₀ pp pks).IsQueryBounded q₁) :
    have : Nonempty GT := ⟨bg.gt⟩
    (ssCcaAdvantage (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A : ℝ) ≤
      (bdheAdvantage bg (L + 1) (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
      (crhfAdvantage genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
      (1 / 2 : ℝ) *
        (kdfAdvantage genHK₂ H₂ (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A) : ℝ) +
      (q₁ : ℝ) / (p : ℝ) := by
  have : Nonempty GT := ⟨bg.gt⟩
  have h1 := hop1_kdf bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A
  have heq := eval_ssGame1_eq_eager bg L genHK₁ genHK₂ H₁ H₂ hℓ hle allowPhase2 A
  have h2 := hop2_crhf_and_phase1 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 hallow A hq₁
  have h3 := hop3_bdhe_real bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A
  have h4 := hop4_bdhe_rand bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (ssCcaExperiment (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A))
    (ProbComp.eval (ssGame1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A))
    (PMF.uniformOfFintype Bool)
  have htri2 := Game.advantage_triangle
    (ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A))
    (ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A))
    (PMF.uniformOfFintype Bool)
  have htri1R : (ssCcaAdvantage (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A : ℝ) ≤
      (Experiment.advantage
        (ssCcaExperiment (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A)
        (ssGame1 bg L genHK₁ genHK₂ H₁ H₂ ℓb allowPhase2 A) : ℝ) +
      (Game.advantage (ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A))
        (PMF.uniformOfFintype Bool) : ℝ) := by
    rw [← heq]
    exact_mod_cast htri1
  have htri2R :
      (Game.advantage (ProbComp.eval (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A))
        (PMF.uniformOfFintype Bool) : ℝ) ≤
      (Experiment.advantage (ssGame1Eager bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A)
        (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
      (bdheAdvantage bg (L + 1) (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) : ℝ) := by
    have hbdhe : Game.advantage (ProbComp.eval (ssGame2 bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A))
        (PMF.uniformOfFintype Bool) =
        bdheAdvantage bg (L + 1) (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) := by
      rw [← h3, ← h4]
      rfl
    rw [← hbdhe]
    exact_mod_cast htri2
  linarith

/-- Corollary of Theorem 5.1 when `H₂` maps uniform `GT` to uniform `K` (e.g., `K = GT` and
`H₂ = fun _ x ↦ x`): the KDF advantage term vanishes identically. -/
theorem dbeSS_ssCcaAdvantage_le_of_uniform_hash2 [DecidableEq G₂] [DecidableEq GT] [DecidableEq AU]
    [Fintype K] [Nonempty K]
    (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p)
    (hunif : ∀ hk₂ ∈ (ProbComp.eval genHK₂).support,
      have : Nonempty GT := ⟨bg.gt⟩
      (PMF.uniformOfFintype GT).map (H₂ hk₂) = PMF.uniformOfFintype K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool)
    (hallow : ∀ chStar auStar q,
      allowPhase2 chStar auStar q = true → (q.header.c1, q.aux) ≠ (chStar.c1, auStar))
    (A : SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU σ₀ σ₁)
    {q₁ : ℕ} (hq₁ : ∀ st₀ pp pks, (A.phase1 st₀ pp pks).IsQueryBounded q₁) :
    (ssCcaAdvantage (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb) allowPhase2 A : ℝ) ≤
      (bdheAdvantage bg (L + 1) (bdheSim bg L genHK₁ genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
      (crhfAdvantage genHK₁ H₁ (crhfFinder bg L genHK₂ H₁ H₂ allowPhase2 A) : ℝ) +
      (q₁ : ℝ) / (p : ℝ) := by
  have : Nonempty GT := ⟨bg.gt⟩
  have hmain := dbeSS_ssCcaAdvantage_le bg L genHK₁ genHK₂ H₁ H₂ hℓ hle allowPhase2 hallow A hq₁
  dsimp only at hmain
  have hkdf0 : kdfAdvantage genHK₂ H₂ (kdfDistinguisher bg L genHK₁ H₁ H₂ ℓb allowPhase2 A) = 0 :=
    kdfAdvantage_eq_zero_of_uniform hunif _
  rw [hkdf0, NNReal.coe_zero, mul_zero, add_zero] at hmain
  exact hmain

/-! ### Counterexample: Necessity of KDF/Uniformity Assumption on `H₂` -/

/-- Concrete 0-query SS-CCA adversary that returns `false` iff the challenge key equals `k₀`. -/
@[expose] def constHash2Adversary [DecidableEq K] (au₀ : AU) (k₀ : K) :
    SSCCAAdversary L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU Unit Unit where
  init := pure (∅, au₀, ())
  phase1 _ _ _ := pure (∅, ())
  phase2 _ chal := pure (decide (chal.2 ≠ k₀))

/-- Formalization Note witness for Theorem 5.1 (`thm:dbe-sscca-sec`): if `H₂ : HK₂ → GT → K` is
constant (`fun _ _ ↦ k₀`), then regardless of `(L + 1)`-BDHE or collision resistance of `H₁`,
the explicit 0-query adversary `constHash2Adversary` breaks `DBE_SS` SS-CCA security with
exact guessing advantage `1/2 - 1/(2 * |K|)` (at least `1/4` whenever `|K| ≥ 2`). -/
theorem dbeSS_ssCca_insecure_of_const_hash2 [DecidableEq GT] [Fintype K] [Nonempty K]
    [DecidableEq K] (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (ℓb : ℕ) (au₀ : AU) (k₀ : K)
    (allowPhase2 : SSCH G₁ G₂ → AU → SSDecQuery L (SSUPK L G₁ G₂) (SSCH G₁ G₂) AU → Bool) :
    (ssCcaAdvantage (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
      (constHash2Adversary L au₀ k₀) : ℝ) =
      1 / 2 - 1 / (2 * (Fintype.card K : ℝ)) := by
  have h2 := two_mul_ssCcaAdvantage_eq
    (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
    (constHash2Adversary L au₀ k₀)
  have h2R := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Experiment.coe_advantage] at h2R
  have hfalse :
      ProbComp.eval (ssCcaWorld (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
        (constHash2Adversary L au₀ k₀) false) = PMF.pure false := by
    rw [eval_ssCcaWorld]
    simp only [constHash2Adversary, dbeSSScheme_setup, dbeSSScheme_encaps, eval_dbeSSEncaps,
      ProbComp.eval_pure, ProbOracleComp.run_pure, Finset.empty_subset,
      ↓reduceIte, Bool.false_eq_true, PMF.bind_bind, PMF.pure_bind, ne_eq, not_true_eq_false,
      decide_false]
    simp_rw [PMF.bind_const]
  have htrue :
      ProbComp.eval (ssCcaWorld (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
        (constHash2Adversary L au₀ k₀) true) =
        (PMF.uniformOfFintype K).map (fun k ↦ decide (k ≠ k₀)) := by
    rw [eval_ssCcaWorld]
    simp only [constHash2Adversary, dbeSSScheme_setup, dbeSSScheme_encaps, eval_dbeSSEncaps,
      ProbComp.eval_pure, ProbOracleComp.run_pure, Finset.empty_subset,
      ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
    trans ((ProbComp.eval (dbeSSSetup bg L genHK₁ genHK₂)).bind fun _ ↦
      (PMF.uniformOfFintype K).map (fun k ↦ decide (k ≠ k₀)))
    · refine congrArg (PMF.bind _) (funext fun _ ↦ ?_)
      change PMF.bind _ (fun _ ↦ (PMF.uniformOfFintype (ZMod p)).bind fun _ ↦
        (PMF.uniformOfFintype K).bind fun k ↦ PMF.pure (decide (k ≠ k₀))) = _
      rw [PMF.bind_const, PMF.bind_const]; rfl
    · exact PMF.bind_const _ _
  have hp0 : Pr[ssCcaWorld (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
      (constHash2Adversary L au₀ k₀) false] = 0 := by
    rw [hfalse]; simp
  have hp1 : Pr[ssCcaWorld (dbeSSScheme bg L genHK₁ genHK₂ H₁ (fun _ _ ↦ k₀) ℓb) allowPhase2
      (constHash2Adversary L au₀ k₀) true] = 1 - 1 / (Fintype.card K : ℝ) := by
    rw [htrue]
    have hcomp :
        ((PMF.uniformOfFintype K).map (fun k ↦ decide (k ≠ k₀))) false =
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single k₀]
      · simp [PMF.uniformOfFintype_apply]
      · intro k hk; simp [hk]
    have hsum := Probability.PMF.apply_true_add_apply_false
      ((PMF.uniformOfFintype K).map (fun k ↦ decide (k ≠ k₀)))
    have hsumR := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_one, hcomp, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hsumR
    linarith [one_div (Fintype.card K : ℝ)]
  rw [hp0, hp1] at h2R
  have hpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hnonneg : 0 ≤ 1 - 1 / (Fintype.card K : ℝ) := by
    rw [sub_nonneg, div_le_one hpos]; exact hge1
  rw [zero_sub, abs_neg, abs_of_nonneg hnonneg] at h2R
  linarith [show (1 - 1 / (Fintype.card K : ℝ)) / 2 = 1 / 2 - 1 / (2 * (Fintype.card K : ℝ)) by
    field_simp]

end SSSecurity

end Papers.arxiv_2506_10338
