module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouha Oualha, "Anonymous Authentication
   using Attribute-based Encryption", arXiv:2506.14566, https://arxiv.org/abs/2506.14566.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import Papers.arxiv_2506_14566.ABKEM
public import Papers.arxiv_2506_14566.AuthProtocol
public import Papers.arxiv_2506_14566.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Perfect Forward Secrecy Analysis (DBDH and Target-Group DDH Reductions)

This module formalizes the perfect forward secrecy property of the repaired anonymous
authentication scheme (Section 4.1, `main.tex:133`; Section 4.4, `main.tex:178`; Section 5.2,
`main.tex:213`) at two complementary levels:

1. **Full-ciphertext post-compromise forward secrecy under DBDH** (symmetric pairing
   `G₁ = G₂ = G`, matching Section 4.2, `main.tex:151`): even when an adversary receives the
   complete long-term master secret exponents `(a, b₀)`, `mpk`, `msk = a • g` (and can therefore
   derive every user's ABE secret key `sk_S` for any attribute set `S`), together with the full
   ABKEM* ciphertext `C_P` and user share `B = b_eph • mpk₂`, its advantage in distinguishing
   the session key `K_DH = (a * s * b_eph) • g_T` from a uniformly random element of `G_T` is
   at most `dbdhAdvantage + 3 / q` (`fullCompromiseFS_advantage_le_dbdh`).
2. **Target-group ECDHE forward secrecy under DDH in `G_T`** (arbitrary symmetric or asymmetric
   `PairingGroupFamily`):
   * Fixed-group exact reduction (`targetGroupFS_advantage_eq_ddh`): for any nonzero master
     secret `a ≠ 0`, post-compromise session-key indistinguishability from `(mpk₂, K, B)` has
     advantage identically equal to `ddhAdvantage` in `G_T`.
   * Asymptotic uniform-PPT eavesdropper security (`targetGroupECDHE_forwardSecrecy_of_ddh`,
     `targetGroupECDHEProb_forwardSecrecy_of_ddh`), directly recalling
     `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhKeyExchange_eavSecure_ideal` and
     `dhKeyExchangeProb_eavSecure` on `P.GT.toFamily`.

## Main definitions

* `Papers.arxiv_2506_14566.fullCompromiseFSReal`, `fullCompromiseFSRandom`,
  `fullCompromiseFSAdvantage`: post-compromise forward secrecy experiments exposing
  `(a, b₀, mpk, msk, C_P, B)` alongside the real or random session key.
* `Papers.arxiv_2506_14566.fsToDBDH`: explicit DBDH distinguisher for full-compromise forward
  secrecy.
* `Papers.arxiv_2506_14566.targetGroupECDHE`, `targetGroupECDHEProb`: asymptotic target-group
  ECDHE protocols over `P.GT.toFamily`.

## Main results

* `Papers.arxiv_2506_14566.fullCompromiseFS_advantage_le_dbdh`: concrete DBDH forward secrecy
  bound `≤ dbdhAdvantage + 3 / q`.
* `Papers.arxiv_2506_14566.targetGroupFS_advantage_eq_ddh`: exact zero-loss fixed-group DDH
  equivalence for nonzero `a : ZMod q`.
* `Papers.arxiv_2506_14566.targetGroupECDHE_forwardSecrecy_of_ddh`,
  `Papers.arxiv_2506_14566.targetGroupECDHEProb_forwardSecrecy_of_ddh`: asymptotic uniform
  strict PPT forward secrecy under `P.GT.toFamily.DDH setup`.
-/

public section

namespace Papers.arxiv_2506_14566

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Part A: Full-Compromise Forward Secrecy under DBDH (Symmetric Pairing) -/

section FullCompromiseDBDH

variable {G GT Attr : Type}
  [AddCommGroup G] [AddCommGroup GT]
  (q : ℕ) [Fact q.Prime]
  [Module (ZMod q) G] [Module (ZMod q) GT]
  (params : BilinearPairingParams q G G GT Attr)

/-- Real-world full-compromise forward secrecy experiment (Section 4.1, `main.tex:133`;
Section 5.2, `main.tex:213`): after an honest session using policy `msp`, all long-term ABE
secrets `(a, b₀, mpk, msk)` are leaked to the adversary along with the full wire transcript
`(C_P, B)` and the real session Diffie–Hellman key `K_DH = (a * s * b_eph) • g_T`. -/
@[expose] noncomputable def fullCompromiseFSReal {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b₀ ← $ᵗ ZMod q
  let s ← $ᵗ ZMod q
  let v ← $ᵗ (Fin tailDim → ZMod q)
  let rVec ← $ᵗ (Fin n → ZMod q)
  let bEph ← $ᵗ ZMod q
  let (mpk, msk) := setup params a b₀
  let res := keyEncapStar params mpk msp s v rVec
  let B := userPartialKey mpk bEph
  D a b₀ mpk msk res.ciphertext B (serverSharedKey res.secret B)

/-- Random-world full-compromise forward secrecy experiment: identical to
`fullCompromiseFSReal`, except the candidate session key is an independent uniform element
`d • g_T` of `GT`. -/
@[expose] noncomputable def fullCompromiseFSRandom {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b₀ ← $ᵗ ZMod q
  let s ← $ᵗ ZMod q
  let v ← $ᵗ (Fin tailDim → ZMod q)
  let rVec ← $ᵗ (Fin n → ZMod q)
  let bEph ← $ᵗ ZMod q
  let d ← $ᵗ ZMod q
  let (mpk, msk) := setup params a b₀
  let res := keyEncapStar params mpk msp s v rVec
  let B := userPartialKey mpk bEph
  D a b₀ mpk msk res.ciphertext B (d • params.gT)

/-- Distinguishing advantage of a post-compromise forward-secrecy adversary. -/
@[expose] noncomputable def fullCompromiseFSAdvantage {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage
    (fullCompromiseFSReal q params msp D)
    (fullCompromiseFSRandom q params msp D)

/-- **Explicit DBDH Reduction for Full-Compromise Forward Secrecy** (symmetric pairing
`params.g₁ = params.g₂`): given a DBDH tuple `(u₀, u₁, v₀, w₁, T) = (α • g, α • g, β • g,
γ • g, T)`, samples the master secrets `(a, b₀)` directly, embeds `s = γ` into `C_P` using
`w₁ = γ • g`, embeds `b_eph = α * β` into `B = a • e(v₀, u₁)`, and sets the challenge session
key to `a • T`. -/
@[expose] noncomputable def fsToDBDH {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool) :
    G → G → G → G → GT → ProbComp Bool :=
  fun _ u₁ v₀ w₁ T => do
    let a ← $ᵗ ZMod q
    let b₀ ← $ᵗ ZMod q
    let v ← $ᵗ (Fin tailDim → ZMod q)
    let rVec ← $ᵗ (Fin n → ZMod q)
    let (mpk, msk) := setup params a b₀
    let ct : Ciphertext G G n :=
      { z := w₁
        c₁ := fun i =>
          (msp.matrix i 0 * b₀) • w₁ +
            ((∑ j : Fin tailDim, msp.matrix i j.succ * v j) * b₀) • params.g₁ -
            rVec i • params.hash (msp.label i)
        c₂ := fun i => rVec i • params.g₂ }
    let B := a • params.pair v₀ u₁
    D a b₀ mpk msk ct B (a • T)

/-- Algebraic simulation lemma: when `params.g₁ = params.g₂`, `fsToDBDH` reproduces the exact
ciphertext `C_P`, user partial key `B`, and real session key `K_DH` for `s = γ` and
`b_eph = α * β`. -/
private theorem fsToDBDH_sim_eq {n tailDim : ℕ}
    (hsym : params.g₁ = params.g₂)
    (msp : LabeledMSP q Attr n tailDim)
    (α β γ a b₀ : ZMod q) (v : Fin tailDim → ZMod q) (rVec : Fin n → ZMod q) :
    let (mpk, _) := setup params a b₀
    let res := keyEncapStar params mpk msp γ v rVec
    let ctSim : Ciphertext G G n :=
      { z := γ • params.g₁
        c₁ := fun i =>
          (msp.matrix i 0 * b₀) • (γ • params.g₁) +
            ((∑ j : Fin tailDim, msp.matrix i j.succ * v j) * b₀) • params.g₁ -
            rVec i • params.hash (msp.label i)
        c₂ := fun i => rVec i • params.g₂ }
    ctSim = res.ciphertext ∧
      a • params.pair (β • params.g₁) (α • params.g₁) = userPartialKey mpk (α * β) ∧
      a • ((α * β * γ) • params.gT) = serverSharedKey res.secret (userPartialKey mpk (α * β)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext1
    · rw [keyEncapStar_ciphertext_z, hsym]
    · funext i
      dsimp only
      rw [keyEncapStar_ciphertext_c₁, setup_mpk₁, shareVector_eq_add_sum]
      set s₀ : ZMod q := msp.matrix i 0
      set sv : ZMod q := ∑ j : Fin tailDim, msp.matrix i j.succ * v j
      rw [smul_smul, smul_smul, ← add_smul]
      congr 2
      ring
    · funext i
      rw [keyEncapStar_ciphertext_c₂]
  · rw [userPartialKey_setup, params.pair_smul_smul, smul_smul,
      BilinearPairingParams.gT_eq_pair, ← hsym]
    congr 1
    ring
  · rw [keyEncapStar_secret, serverSharedKey_userPartialKey_setup, smul_smul]
    congr 1
    ring

private noncomputable def fsRun {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool)
    (a b₀ s bEph : ZMod q) (v : Fin tailDim → ZMod q) (rVec : Fin n → ZMod q) (T : GT) : Game :=
  let (mpk, msk) := setup params a b₀
  let res := keyEncapStar params mpk msp s v rVec
  let B := userPartialKey mpk bEph
  ProbComp.eval (D a b₀ mpk msk res.ciphertext B T)

private noncomputable def fsSimRun {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool)
    (α β γ a b₀ : ZMod q) (v : Fin tailDim → ZMod q) (rVec : Fin n → ZMod q) (T : GT) : Game :=
  let (mpk, msk) := setup params a b₀
  let ct : Ciphertext G G n :=
    { z := γ • params.g₁
      c₁ := fun i =>
        (msp.matrix i 0 * b₀) • (γ • params.g₁) +
          ((∑ j : Fin tailDim, msp.matrix i j.succ * v j) * b₀) • params.g₁ -
          rVec i • params.hash (msp.label i)
      c₂ := fun i => rVec i • params.g₂ }
  let B := a • params.pair (β • params.g₁) (α • params.g₁)
  ProbComp.eval (D a b₀ mpk msk ct B (a • T))

/-- Bad-event cardinality bound on `ZMod q × ZMod q`: `Pr[α = 0] = 1 / q`. -/
private theorem card_fst_zero_div_eq :
    ((Finset.univ.filter fun ω : ZMod q × ZMod q => ¬ ω.1 ≠ 0).card : ℝ≥0) /
      (Fintype.card (ZMod q × ZMod q) : ℝ≥0) = 1 / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hcard : (Finset.univ.filter fun ω : ZMod q × ZMod q => ¬ ω.1 ≠ 0).card = q := by
    let e : { ω : ZMod q × ZMod q // ¬ ω.1 ≠ 0 } ≃ ZMod q :=
      { toFun := fun x => x.1.2
        invFun := fun y => ⟨(0, y), by simp⟩
        left_inv := fun ⟨⟨α, β⟩, h⟩ => by
          have h0 : α = 0 := Classical.not_not.mp h
          subst h0; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have hsubEq : Fintype.card (Finset.univ.filter fun ω : ZMod q × ZMod q => ¬ ω.1 ≠ 0) =
        Fintype.card { ω : ZMod q × ZMod q // ¬ ω.1 ≠ 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [hsubEq, Fintype.card_congr e, ZMod.card]
  rw [hcard, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [div_eq_div_iff (mul_ne_zero hq0 hq0) hq0]
  ring

/-- Bad-event cardinality bound on `ZMod q × ZMod q × ZMod q`:
`Pr[α = 0 ∨ a = 0] ≤ 2 / q`. -/
private theorem card_fst_or_thd_zero_div_le :
    let Ω := ZMod q × ZMod q × ZMod q
    ((Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)).card : ℝ≥0) /
      (Fintype.card Ω : ℝ≥0) ≤ 2 / (q : ℝ≥0) := by
  intro Ω
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hsub :
      (Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)) ⊆
        (Finset.univ.filter fun ω : Ω => ω.1 = 0) ∪
          (Finset.univ.filter fun ω : Ω => ω.2.2 = 0) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, Classical.not_not] at hω
    by_cases h1 : ω.1 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω h1⟩)
  have hcard1 : (Finset.univ.filter fun ω : Ω => ω.1 = 0).card = q * q := by
    let e : { ω : Ω // ω.1 = 0 } ≃ ZMod q × ZMod q :=
      { toFun := fun x => (x.1.2.1, x.1.2.2)
        invFun := fun y => ⟨(0, y.1, y.2), rfl⟩
        left_inv := fun ⟨⟨α, β, a⟩, h⟩ => by cases h; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have hsubEq : Fintype.card (Finset.univ.filter fun ω : Ω => ω.1 = 0) =
        Fintype.card { ω : Ω // ω.1 = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [hsubEq, Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have hcard3 : (Finset.univ.filter fun ω : Ω => ω.2.2 = 0).card = q * q := by
    let e : { ω : Ω // ω.2.2 = 0 } ≃ ZMod q × ZMod q :=
      { toFun := fun x => (x.1.1, x.1.2.1)
        invFun := fun y => ⟨(y.1, y.2, 0), rfl⟩
        left_inv := fun ⟨⟨α, β, a⟩, h⟩ => by cases h; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have hsubEq : Fintype.card (Finset.univ.filter fun ω : Ω => ω.2.2 = 0) =
        Fintype.card { ω : Ω // ω.2.2 = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [hsubEq, Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have hle : (Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)).card ≤ 2 * (q * q) := by
    calc
      (Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)).card
        ≤ ((Finset.univ.filter fun ω : Ω => ω.1 = 0) ∪
            (Finset.univ.filter fun ω : Ω => ω.2.2 = 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun ω : Ω => ω.1 = 0).card +
            (Finset.univ.filter fun ω : Ω => ω.2.2 = 0).card := Finset.card_union_le _ _
      _ = 2 * (q * q) := by rw [hcard1, hcard3]; ring
  have hle' :
      ((Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)).card : ℝ≥0) ≤
        2 * ((q : ℝ≥0) * (q : ℝ≥0)) := by
    exact_mod_cast hle
  have hcardΩ : Fintype.card Ω = q * (q * q) := by
    simp [Ω, Fintype.card_prod, ZMod.card]
  rw [hcardΩ, Nat.cast_mul, Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos (pos_iff_ne_zero.mpr hq0)
    (mul_pos (pos_iff_ne_zero.mpr hq0) (pos_iff_ne_zero.mpr hq0))) (pos_iff_ne_zero.mpr hq0)]
  calc
    ((Finset.univ.filter fun ω : Ω => ¬ (ω.1 ≠ 0 ∧ ω.2.2 ≠ 0)).card : ℝ≥0) * (q : ℝ≥0)
      ≤ (2 * ((q : ℝ≥0) * (q : ℝ≥0))) * (q : ℝ≥0) := mul_le_mul_of_nonneg_right hle' zero_le
    _ = 2 * ((q : ℝ≥0) * ((q : ℝ≥0) * (q : ℝ≥0))) := by ring

/-- **Full-Compromise Forward Secrecy under DBDH** (Section 4.1, `main.tex:133`; Section 5.2,
`main.tex:213`): in any symmetric prime-order pairing (`params.g₁ = params.g₂`), even if all
long-term ABE secrets `(a, b₀, mpk, msk)` (and hence every user's `sk_S`) are compromised after
the session, any adversary's advantage in distinguishing `K_DH = (a * s * b_eph) • g_T` from a
uniform element of `GT` given `(a, b₀, mpk, msk, C_P, B)` is bounded by
`dbdhAdvantage + 3 / q`. -/
theorem fullCompromiseFS_advantage_le_dbdh {n tailDim : ℕ}
    (hsym : params.g₁ = params.g₂)
    (msp : LabeledMSP q Attr n tailDim)
    (D : ZMod q → ZMod q → MasterPublicKey G GT → MasterSecretKey G →
      Ciphertext G G n → GT → GT → ProbComp Bool) :
    fullCompromiseFSAdvantage q params msp D ≤
      dbdhAdvantage q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D) +
        3 / (q : ℝ≥0) := by
  let Ω₂ := ZMod q × ZMod q
  let e₂ : Ω₂ ≃ Ω₂ :=
    { toFun := fun ⟨α, β⟩ => if α = 0 then (α, β) else (α, α * β)
      invFun := fun ⟨α, b⟩ => if α = 0 then (α, b) else (α, α⁻¹ * b)
      left_inv := fun ⟨α, β⟩ => by
        by_cases hα : α = 0 <;> simp [hα]
      right_inv := fun ⟨α, b⟩ => by
        by_cases hα : α = 0 <;> simp [hα] }
  let realBody : Ω₂ → Game := fun ⟨_, bEph⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun s =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
              fsRun q params msp D a b₀ s bEph v rVec ((a * s * bEph) • params.gT)
  let simRealBody : Ω₂ → Game := fun ⟨α, β⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
              fsSimRun q params msp D α β γ a b₀ v rVec ((α * β * γ) • params.gT)
  have hprod2 : ∀ f : Ω₂ → Game,
      (PMF.uniformOfFintype Ω₂).bind f =
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β => f (α, β) := by
    intro f
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext α
    rw [PMF.bind_map]
    rfl
  have hreal_eq :
      ProbComp.eval (fullCompromiseFSReal q params msp D) =
        (PMF.uniformOfFintype Ω₂).bind realBody := by
    rw [hprod2]
    have hinner : ∀ bEph : ZMod q,
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
            (PMF.uniformOfFintype (ZMod q)).bind fun s =>
              (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
                (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
                  fsRun q params msp D a b₀ s bEph v rVec ((a * s * bEph) • params.gT)) =
        realBody (0, bEph) := by
      intro bEph
      dsimp only [realBody]
      conv_lhs =>
        arg 2; ext a
        rw [PMF.bind_comm]
      exact PMF.bind_comm _ _ _
    have hreal_flat :
        ProbComp.eval (fullCompromiseFSReal q params msp D) =
          (PMF.uniformOfFintype (ZMod q)).bind fun bEph => realBody (0, bEph) := by
      have hmove :
          ∀ f : ZMod q → ZMod q → ZMod q → (Fin tailDim → ZMod q) → (Fin n → ZMod q) →
            ZMod q → Game,
          ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
            (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
              (PMF.uniformOfFintype (ZMod q)).bind fun s =>
                (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
                  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
                    (PMF.uniformOfFintype (ZMod q)).bind fun bEph => f a b₀ s v rVec bEph) =
          ((PMF.uniformOfFintype (ZMod q)).bind fun bEph =>
            (PMF.uniformOfFintype (ZMod q)).bind fun a =>
              (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
                (PMF.uniformOfFintype (ZMod q)).bind fun s =>
                  (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
                    (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
                      f a b₀ s v rVec bEph) := by
        intro f
        conv_lhs =>
          arg 2; ext a; arg 2; ext b₀; arg 2; ext s; arg 2; ext v
          rw [PMF.bind_comm]
        conv_lhs =>
          arg 2; ext a; arg 2; ext b₀; arg 2; ext s
          rw [PMF.bind_comm]
        conv_lhs =>
          arg 2; ext a; arg 2; ext b₀
          rw [PMF.bind_comm]
        conv_lhs =>
          arg 2; ext a
          rw [PMF.bind_comm]
        exact PMF.bind_comm _ _ _
      simp only [fullCompromiseFSReal, ProbComp.eval_bind, ProbComp.eval_uniform]
      have harg : ∀ a b₀ s v rVec bEph,
          ProbComp.eval
            (D a b₀ (setup params a b₀).1 (setup params a b₀).2
              (keyEncapStar params (setup params a b₀).1 msp s v rVec).ciphertext
              (userPartialKey (setup params a b₀).1 bEph)
              (serverSharedKey (keyEncapStar params (setup params a b₀).1 msp s v rVec).secret
                (userPartialKey (setup params a b₀).1 bEph))) =
          fsRun q params msp D a b₀ s bEph v rVec ((a * s * bEph) • params.gT) := by
        intro a b₀ s v rVec bEph
        dsimp only [fsRun]
        rw [keyEncapStar_secret, serverSharedKey_userPartialKey_setup]
      simp_rw [harg]
      rw [hmove]
      congr 1; funext bEph
      exact hinner bEph
    rw [hreal_flat]
    exact (PMF.bind_const (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (ZMod q)).bind fun bEph => realBody (0, bEph))).symm
  have hdbdh_real_eq :
      ProbComp.eval
          (dbdhRealExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)) =
        (PMF.uniformOfFintype Ω₂).bind simRealBody := by
    rw [hprod2]
    simp only [eval_dbdhRealExperiment, fsToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform,
      simRealBody, fsSimRun]
  have hgood_real : ∀ ω : Ω₂, ω.1 ≠ 0 → realBody (e₂ ω) = simRealBody ω := by
    rintro ⟨α, β⟩ hα
    simp only [e₂, hα, ↓reduceIte, Equiv.coe_fn_mk, realBody, simRealBody]
    congr 1; funext γ; congr 1; funext a; congr 1; funext b₀
    congr 1; funext v; congr 1; funext rVec
    obtain ⟨hct, hB, hkey⟩ := fsToDBDH_sim_eq q params hsym msp α β γ a b₀ v rVec
    dsimp only [fsRun, fsSimRun]
    have hkey' : (a * γ * (α * β)) • params.gT = a • ((α * β * γ) • params.gT) := by
      rw [smul_smul]; congr 1; ring
    exact congrArg ProbComp.eval
      (congr (congr (congrArg (D a b₀ (setup params a b₀).1 (setup params a b₀).2) hct.symm)
        hB.symm) hkey')
  have hstep1 :
      Game.advantage
        (ProbComp.eval (fullCompromiseFSReal q params msp D))
        (ProbComp.eval
          (dbdhRealExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D))) ≤
        1 / (q : ℝ≥0) := by
    rw [hreal_eq, hdbdh_real_eq, ← card_fst_zero_div_eq q]
    exact advantage_uniformBind_le_of_eq_on_good e₂ (fun ω => ω.1 ≠ 0) realBody simRealBody
      hgood_real
  let Ω₃ := ZMod q × ZMod q × ZMod q
  let good₃ : Ω₃ → Prop := fun ω => ω.1 ≠ 0 ∧ ω.2.2 ≠ 0
  let e₃ : Ω₃ ≃ Ω₃ :=
    { toFun := fun ⟨α, β, a⟩ => if α = 0 then (α, β, a) else (α, α * β, a)
      invFun := fun ⟨α, b, a⟩ => if α = 0 then (α, b, a) else (α, α⁻¹ * b, a)
      left_inv := fun ⟨α, β, a⟩ => by
        by_cases hα : α = 0 <;> simp [hα]
      right_inv := fun ⟨α, b, a⟩ => by
        by_cases hα : α = 0 <;> simp [hα] }
  let randBody : Ω₃ → Game := fun ⟨_, bEph, a⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun s =>
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
              fsRun q params msp D a b₀ s bEph v rVec (d • params.gT)
  let simRandBody : Ω₃ → Game := fun ⟨α, β, a⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
              fsSimRun q params msp D α β γ a b₀ v rVec (d • params.gT)
  have hprod3 : ∀ f : Ω₃ → Game,
      (PMF.uniformOfFintype Ω₃).bind f =
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            (PMF.uniformOfFintype (ZMod q)).bind fun a => f (α, β, a) := by
    intro f
    change (PMF.uniformOfFintype (ZMod q × (ZMod q × ZMod q))).bind f = _
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext α
    rw [PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext β
    rw [PMF.bind_map]
    rfl
  have hrand_eq :
      ProbComp.eval (fullCompromiseFSRandom q params msp D) =
        (PMF.uniformOfFintype Ω₃).bind randBody := by
    rw [hprod3]
    have hrand_inner :
        ProbComp.eval (fullCompromiseFSRandom q params msp D) =
          (PMF.uniformOfFintype (ZMod q)).bind fun bEph =>
            (PMF.uniformOfFintype (ZMod q)).bind fun a => randBody (0, bEph, a) := by
      simp only [fullCompromiseFSRandom, ProbComp.eval_bind, ProbComp.eval_uniform]
      change ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s =>
            (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
              (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
                (PMF.uniformOfFintype (ZMod q)).bind fun bEph =>
                  (PMF.uniformOfFintype (ZMod q)).bind fun d =>
                    fsRun q params msp D a b₀ s bEph v rVec (d • params.gT)) = _
      conv_lhs =>
        arg 2; ext a; arg 2; ext b₀; arg 2; ext s; arg 2; ext v
        rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b₀; arg 2; ext s
        rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b₀
        rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext a
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      congr 1; funext bEph
      congr 1; funext a
      dsimp only [randBody]
      conv_lhs =>
        arg 2; ext b₀; arg 2; ext s; arg 2; ext v; arg 2; ext rVec
        rfl
      conv_lhs =>
        arg 2; ext b₀; arg 2; ext s; arg 2; ext v
        rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext b₀; arg 2; ext s
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      congr 1; funext s
      exact PMF.bind_comm _ _ _
    rw [hrand_inner]
    exact (PMF.bind_const (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (ZMod q)).bind fun bEph =>
        (PMF.uniformOfFintype (ZMod q)).bind fun a => randBody (0, bEph, a))).symm
  have hdbdh_rand_eq :
      ProbComp.eval
          (dbdhRandomExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)) =
        (PMF.uniformOfFintype Ω₃).bind simRandBody := by
    rw [hprod3]
    simp only [eval_dbdhRandomExperiment, fsToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform,
      simRandBody, fsSimRun]
    congr 1; funext α; congr 1; funext β
    conv_lhs =>
      arg 2; ext γ
      rw [PMF.bind_comm]
    exact PMF.bind_comm _ _ _
  have hgood_rand : ∀ ω : Ω₃, good₃ ω → randBody (e₃ ω) = simRandBody ω := by
    rintro ⟨α, β, a⟩ ⟨hα, ha⟩
    simp only [e₃, hα, ↓reduceIte, Equiv.coe_fn_mk, randBody, simRandBody]
    congr 1; funext γ
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft₀ a ha)]
    congr 1; funext d; congr 1; funext b₀; congr 1; funext v; congr 1; funext rVec
    obtain ⟨hct, hB, _⟩ := fsToDBDH_sim_eq q params hsym msp α β γ a b₀ v rVec
    dsimp only [fsRun, fsSimRun, Equiv.mulLeft₀_apply]
    have hkey' : (a * d) • params.gT = a • (d • params.gT) := (smul_smul a d params.gT).symm
    exact congrArg ProbComp.eval
      (congr (congr (congrArg (D a b₀ (setup params a b₀).1 (setup params a b₀).2) hct.symm)
        hB.symm) hkey')
  have hstep2 :
      Game.advantage
        (ProbComp.eval
          (dbdhRandomExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)))
        (ProbComp.eval (fullCompromiseFSRandom q params msp D)) ≤
        2 / (q : ℝ≥0) := by
    rw [Game.advantage_comm, hrand_eq, hdbdh_rand_eq]
    exact (advantage_uniformBind_le_of_eq_on_good e₃ good₃ randBody simRandBody hgood_rand).trans
      (card_fst_or_thd_zero_div_le q)
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (fullCompromiseFSReal q params msp D))
    (ProbComp.eval
      (dbdhRealExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)))
    (ProbComp.eval (fullCompromiseFSRandom q params msp D))
  have htri2 := Game.advantage_triangle
    (ProbComp.eval
      (dbdhRealExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)))
    (ProbComp.eval
      (dbdhRandomExperiment q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D)))
    (ProbComp.eval (fullCompromiseFSRandom q params msp D))
  have hsum :
      fullCompromiseFSAdvantage q params msp D ≤
        1 / (q : ℝ≥0) +
          (dbdhAdvantage q params.g₁ params.g₁ params.gT (fsToDBDH q params msp D) +
            2 / (q : ℝ≥0)) :=
    htri1.trans (add_le_add hstep1 (htri2.trans (add_le_add le_rfl hstep2)))
  refine hsum.trans_eq (NNReal.eq ?_)
  push_cast
  ring

end FullCompromiseDBDH

/-! ### Part B: Target-Group ECDHE Forward Secrecy under DDH in `G_T` -/

section TargetGroupDDH

variable {GT : Type} [AddCommGroup GT] (q : ℕ) [Fact q.Prime] [Module (ZMod q) GT] (gT : GT)

/-- Fixed-group post-compromise target-group ECDHE real experiment for master key exponent `a`:
after long-term ABE compromise reveals `K = s • (a • g_T)`, the eavesdropper sees `(K, B, K_DH)`
where `B = b • (a • g_T)` and `K_DH = (s * b) • (a • g_T)`. -/
@[expose] noncomputable def targetGroupFSReal (a : ZMod q)
    (D : GT → GT → GT → ProbComp Bool) : Experiment := do
  let s ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  D (s • (a • gT)) (b • (a • gT)) ((s * b) • (a • gT))

/-- Fixed-group post-compromise target-group ECDHE random experiment: identical to
`targetGroupFSReal`, except the candidate session key is uniform `d • g_T`. -/
@[expose] noncomputable def targetGroupFSRandom (a : ZMod q)
    (D : GT → GT → GT → ProbComp Bool) : Experiment := do
  let s ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let d ← $ᵗ ZMod q
  D (s • (a • gT)) (b • (a • gT)) (d • gT)

/-- **Zero-Loss Fixed-Group Target-Group DDH Equivalence** (Section 4.4 & Section 5.2,
`main.tex:178, 213`): for any nonzero master secret exponent `a ≠ 0` in `ZMod q` (`q` prime),
the post-compromise distinguishing advantage on `(K = s • mpk₂, B = b • mpk₂, K_DH)` in `GT`
equals the exact DDH advantage in `GT` with base generator `g_T`. -/
theorem targetGroupFS_advantage_eq_ddh {a : ZMod q} (ha : a ≠ 0)
    (D : GT → GT → GT → ProbComp Bool) :
    Experiment.advantage (targetGroupFSReal q gT a D) (targetGroupFSRandom q gT a D) =
      ddhAdvantage q gT (fun u v w => D (a • u) (a • v) (a • w)) := by
  have hreal :
      ProbComp.eval (targetGroupFSReal q gT a D) =
        ProbComp.eval
          (ddhRealExperiment q gT (fun u v w => D (a • u) (a • v) (a • w))) := by
    simp only [targetGroupFSReal, eval_ddhRealExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, smul_smul]
    congr 1; funext s; congr 1; funext b
    rw [mul_comm s a, mul_comm b a, mul_comm (s * b) a]
  have hrand :
      ProbComp.eval (targetGroupFSRandom q gT a D) =
        ProbComp.eval
          (ddhRandomExperiment q gT (fun u v w => D (a • u) (a • v) (a • w))) := by
    simp only [targetGroupFSRandom, eval_ddhRandomExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, smul_smul]
    congr 1; funext s; congr 1; funext b
    rw [mul_comm s a, mul_comm b a]
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft₀ a ha)
      (fun d => ProbComp.eval (D ((a * s) • gT) ((a * b) • gT) (d • gT)))).symm
  change Game.advantage (ProbComp.eval (targetGroupFSReal q gT a D))
      (ProbComp.eval (targetGroupFSRandom q gT a D)) =
    Game.advantage (ProbComp.eval (ddhRealExperiment q gT fun u v w => D (a • u) (a • v) (a • w)))
      (ProbComp.eval (ddhRandomExperiment q gT fun u v w => D (a • u) (a • v) (a • w)))
  rw [hreal, hrand]

end TargetGroupDDH

/-! ### Asymptotic Target-Group ECDHE Forward Secrecy (Upstream `CslibFrontier.KeyExchange`) -/

/-- Ideal-sampling ECDHE key exchange in the target group `P.GT` of a pairing group family
`P` (Section 4.4, `main.tex:178`), recalling `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchange`. -/
public noncomputable abbrev targetGroupECDHE (P : PairingGroupFamily)
    (setupLaw : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.GT.toFamily.DHTranscript P.GT.toFamily.DHKey :=
  P.GT.toFamily.dhKeyExchange setupLaw

/-- Fair-coin PPT ECDHE key exchange in the target group `P.GT` of a pairing group family
`P`, recalling `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchangeProb`. -/
public noncomputable abbrev targetGroupECDHEProb (P : PairingGroupFamily)
    (setupLaw : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.GT.toFamily.DHTranscript P.GT.toFamily.DHKey :=
  P.GT.toFamily.dhKeyExchangeProb setupLaw

/-- Correctness of the ideal-sampling target-group ECDHE protocol. -/
theorem targetGroupECDHE_correct (P : PairingGroupFamily) (setupLaw : ℕ → PMF P.G₀.Desc) :
    (targetGroupECDHE P setupLaw).Correct :=
  P.GT.toFamily.dhKeyExchange_correct setupLaw

/-- Correctness of the fair-coin target-group ECDHE protocol. -/
theorem targetGroupECDHEProb_correct (P : PairingGroupFamily) (setupLaw : ℕ → PMF P.G₀.Desc) :
    (targetGroupECDHEProb P setupLaw).Correct :=
  P.GT.toFamily.dhKeyExchangeProb_correct setupLaw

/-- **Asymptotic Target-Group Forward Secrecy (Ideal Sampling)** (Section 4.1 & Section 5.2,
`main.tex:133, 213`): under `DDH` in the target group family `P.GT.toFamily`, the ephemeral
target-group Diffie–Hellman exchange is `KeyExchange.EavSecure` against all uniform strict PPT
passive adversaries. -/
theorem targetGroupECDHE_forwardSecrecy_of_ddh {P : PairingGroupFamily}
    {setupLaw : ℕ → PMF P.G₀.Desc} (hDDH : DDHAssumption P.GT.toFamily setupLaw) :
    (targetGroupECDHE P setupLaw).EavSecure P.GT.toFamily.encDHTranscript
      P.GT.toFamily.encDHKey fun _ => P.GT.toFamily.dhIdealKey :=
  PrimeOrderGroupFamily.DDH.dhKeyExchange_eavSecure_ideal hDDH

/-- **Asymptotic Target-Group Forward Secrecy (Fair-Coin PPT Sampling)** (Section 4.1 &
Section 5.2, `main.tex:133, 213`): under `DDH` in `P.GT.toFamily`, the fair-coin target-group
ECDHE exchange is `KeyExchange.EavSecure` against all uniform strict PPT passive adversaries. -/
theorem targetGroupECDHEProb_forwardSecrecy_of_ddh {P : PairingGroupFamily}
    {setupLaw : ℕ → PMF P.G₀.Desc} (hDDH : DDHAssumption P.GT.toFamily setupLaw) :
    (targetGroupECDHEProb P setupLaw).EavSecure P.GT.toFamily.encDHTranscript
      P.GT.toFamily.encDHKey fun _ => P.GT.toFamily.dhIdealKey :=
  PrimeOrderGroupFamily.DDH.dhKeyExchangeProb_eavSecure hDDH

end Papers.arxiv_2506_14566
