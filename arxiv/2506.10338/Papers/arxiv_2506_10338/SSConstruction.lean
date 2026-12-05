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

public import Papers.arxiv_2506_10338.DBE
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Semi-Static CCA-Secure Distributed Broadcast Encryption (`DBE_SS`) and Correctness

This module formalizes Section 4.1 (`sec:dbe-sscca-scheme`) and Theorem 4.1
(`thm:dbe-sscca-correct`) of Kwangsu Lee, *Adaptive Chosen-Ciphertext Security of Distributed
Broadcast Encryption* (`arXiv:2506.10338`):

- Public parameters `SSPP`, user private keys `SSUSK`, user public keys `SSUPK`, and ciphertext
  headers `SSCH`.
- The five algorithms `dbeSSSetup`, `dbeSSGenKey`, `dbeSSIsValid` (randomized small-exponent
  batch verification using two pairing evaluations), `dbeSSEncaps`, and `dbeSSDecaps`, packaged as
  `dbeSSScheme : DBEScheme`.
- Theorem 4.1 (`thm:dbe-sscca-correct`):
  - Exact pairing-cancellation identity (`dbeSS_decaps_gt_eq`), proving both decryption correctness
    and independence of the recovered target-group element from the blinding exponent `r`.
  - Exact completeness of `dbeSSIsValid` for algebraically valid public keys (`SSValidKey`).
  - Soundness of the Camenisch–Hohenberger–Pedersen small-exponent batch verification test
    (`dbeSS_isValid_soundness_le`): any invalid public key is accepted with probability at most
    `1 / 2^ℓb` whenever `2^ℓb ≤ p`.
  - Characterization `dbeSS_isAlwaysValid_iff` equating `IsAlwaysValid` with `SSValidKey`
    whenever `1 ≤ ℓb` and `2^ℓb ≤ p`, yielding full `DBEScheme.Correct` (`dbeSS_correct`).
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Index Helpers for `DBE_SS` -/

/-- Construct a `BDHEIndex (L + 1)` representing an exponent `k ∈ {1, …, 2L + 2} \ {L + 2}`. -/
@[expose] def ssAIdx (L k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2 * L + 2) (hne : k ≠ L + 2) :
    BDHEIndex (L + 1) :=
  ⟨⟨k, by omega⟩, ⟨h1, hne⟩⟩

/-- Underlying natural-number value of `ssAIdx`. -/
@[simp] theorem ssAIdx_val (L k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2 * L + 2) (hne : k ≠ L + 2) :
    (ssAIdx L k h1 h2 hne).1.val = k :=
  rfl

/-- Missing index `L + 2 - i_math` in `Fin (L + 1)` (0-based: `L - i.val`) for user `i : Fin L`
(representing `i_math = i.val + 1`). Note `(missingIdx i).val + 1 = L + 1 - i.val`. -/
@[expose] def ssMissingIdx {L : ℕ} (i : Fin L) : Fin (L + 1) :=
  ⟨L - i.val, by omega⟩

/-- Underlying natural-number value of `ssMissingIdx`. -/
@[simp] theorem ssMissingIdx_val {L : ℕ} (i : Fin L) : (ssMissingIdx i).val = L - i.val :=
  rfl

/-! ### Data Types for `DBE_SS` (Section 4.1) -/

/-- Public parameters `PP` of `DBE_SS` (Section 4.1): `{A_k}_{1 ≤ k ≠ L+2 ≤ 2L+2}`,
`{Â_k}_{1 ≤ k ≤ L+1}`, `B`, `{B_k}_{2 ≤ k ≤ L+1}`, `Ω = e(A_{L+2}, ĝ)`, and hash keys `hk₁, hk₂`.
-/
@[ext] structure SSPP (L : ℕ) (G₁ G₂ GT HK₁ HK₂ : Type) where
  /-- Powers `A_k = α^k • g₁` for `1 ≤ k ≠ L + 2 ≤ 2L + 2` (omitting `k = L + 2`). -/
  aPow : BDHEIndex (L + 1) → G₁
  /-- Powers `Â_{k+1} = α^(k+1) • g₂` for `0 ≤ k ≤ L` (`1 ≤ k' ≤ L + 1`). -/
  aHatPow : Fin (L + 1) → G₂
  /-- Element `B = β • g₁`. -/
  bElem : G₁
  /-- Elements `B_{k+2} = β • A_{k+2}` for `0 ≤ k < L` (`2 ≤ k' ≤ L + 1`). -/
  bPow : Fin L → G₁
  /-- Target pairing element `Ω = e(α^(L+2) • g₁, g₂)`. -/
  omega : GT
  /-- Key/description of hash function `H₁ : G₂ × AU → ZMod p`. -/
  hk₁ : HK₁
  /-- Key/description of hash function `H₂ : GT → K`. -/
  hk₂ : HK₂

/-- User private key `USK_i = (K_i)` of `DBE_SS`. -/
structure SSUSK (G₁ : Type) where
  /-- Private key group element `K_i = γ_i • A_{L+2-i}`. -/
  kElem : G₁

/-- User public key `UPK_i = (V_i, V̂_i, {V_{i,k}}_{1 ≤ k ≠ L+2-i ≤ L+1})` of `DBE_SS`. The missing
coordinate `k = L + 2 - i` is represented by `none` so `K_i` is never stored in `UPK_i`. -/
@[ext] structure SSUPK (L : ℕ) (G₁ G₂ : Type) where
  /-- Public key element `V_i = γ_i • g₁`. -/
  v : G₁
  /-- Public key element `V̂_i = γ_i • g₂`. -/
  vHat : G₂
  /-- Public key elements `V_{i, k+1} = some (γ_i • A_{k+1})` for `k ≠ ssMissingIdx i`, and
  `none` at `k = ssMissingIdx i`. -/
  vk : Fin (L + 1) → Option G₁

/-- Ciphertext header `CH = (Ĉ_1, C_2)` of `DBE_SS`. -/
@[ext] structure SSCH (G₁ G₂ : Type) where
  /-- Component `Ĉ_1 = t • g₂ ∈ G₂`. -/
  c1 : G₂
  /-- Component `C_2 = t • (ω • A_{L+1} + B + ∑_{j ∈ S} (A_j + V_j)) ∈ G₁`. -/
  c2 : G₁
deriving DecidableEq

/-! ### Algorithms of `DBE_SS` (Section 4.1) -/

section SSAlgorithms

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT]
  (bg : BilinearGroup p G₁ G₂ GT) (L : ℕ)
  {HK₁ HK₂ K AU : Type}

/-- Construct honest `DBE_SS` public parameters from exponents `(α, β)` and hash keys `(hk₁, hk₂)`.
-/
@[expose, simps] def mkSSPP (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂) :
    SSPP L G₁ G₂ GT HK₁ HK₂ where
  aPow k := (α ^ k.1.val) • bg.g₁
  aHatPow k := (α ^ (k.val + 1)) • bg.g₂
  bElem := β • bg.g₁
  bPow k := (β * α ^ (k.val + 2)) • bg.g₁
  omega := (α ^ (L + 2)) • bg.gt
  hk₁ := hk₁
  hk₂ := hk₂

/-- `DBE_SS.Setup`: draw uniform `α, β ∈ ZMod p` and hash keys `hk₁, hk₂`. -/
@[expose] noncomputable def dbeSSSetup (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂) :
    ProbComp (SSPP L G₁ G₂ GT HK₁ HK₂) := do
  let α ← $ᵗ ZMod p
  let β ← $ᵗ ZMod p
  let hk₁ ← genHK₁
  let hk₂ ← genHK₂
  return mkSSPP bg L α β hk₁ hk₂

/-- Evaluation law for `dbeSSSetup`. -/
theorem eval_dbeSSSetup (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂) :
    ProbComp.eval (dbeSSSetup bg L genHK₁ genHK₂) =
      (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun β ↦
          (ProbComp.eval genHK₁).bind fun hk₁ ↦
            (ProbComp.eval genHK₂).bind fun hk₂ ↦
              PMF.pure (mkSSPP bg L α β hk₁ hk₂) := by
  simp only [dbeSSSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Construct an honest `(USK_i, UPK_i)` key pair from exponent `γ ∈ ZMod p`. -/
@[expose] def mkSSKey (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    SSUSK G₁ × SSUPK L G₁ G₂ :=
  let kIdx := ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)
  let usk : SSUSK G₁ := ⟨γ • pp.aPow kIdx⟩
  let upk : SSUPK L G₁ G₂ := {
    v := γ • bg.g₁
    vHat := γ • bg.g₂
    vk := fun k ↦
      if k = ssMissingIdx i then none
      else some (γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega)))
  }
  (usk, upk)

/-- Secret key component of `mkSSKey`. -/
@[simp] theorem mkSSKey_fst_kElem (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    (mkSSKey bg L pp i γ).1.kElem =
      γ • pp.aPow (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)) :=
  rfl

/-- Public key `v` component of `mkSSKey`. -/
@[simp] theorem mkSSKey_snd_v (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    (mkSSKey bg L pp i γ).2.v = γ • bg.g₁ :=
  rfl

/-- Public key `vHat` component of `mkSSKey`. -/
@[simp] theorem mkSSKey_snd_vHat (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    (mkSSKey bg L pp i γ).2.vHat = γ • bg.g₂ :=
  rfl

/-- Missing slot of `(mkSSKey bg L pp i γ).2.vk`. -/
@[simp] theorem mkSSKey_snd_vk_self (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    (mkSSKey bg L pp i γ).2.vk (ssMissingIdx i) = none := by
  simp [mkSSKey]

/-- Non-missing slot of `(mkSSKey bg L pp i γ).2.vk`. -/
@[simp] theorem mkSSKey_snd_vk_of_ne (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p)
    {k : Fin (L + 1)} (hk : k ≠ ssMissingIdx i) :
    (mkSSKey bg L pp i γ).2.vk k =
      some (γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega))) := by
  simp [mkSSKey, hk]

/-- `DBE_SS.GenKey(i, PP)`: draw uniform `γ_i ∈ ZMod p` and construct `(USK_i, UPK_i)`. -/
@[expose] noncomputable def dbeSSGenKey (i : Fin L) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) :
    ProbComp (SSUSK G₁ × SSUPK L G₁ G₂) := do
  let γ ← $ᵗ ZMod p
  return mkSSKey bg L pp i γ

/-- Evaluation law for `dbeSSGenKey`. -/
theorem eval_dbeSSGenKey (i : Fin L) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) :
    ProbComp.eval (dbeSSGenKey bg L i pp) =
      (PMF.uniformOfFintype (ZMod p)).map (mkSSKey bg L pp i) := by
  simp only [dbeSSGenKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map]
  rfl

/-- Structural well-formedness check for `UPK_j`: missing at `ssMissingIdx j`, present elsewhere. -/
@[expose] def ssHasValidShape (j : Fin L) (upk : SSUPK L G₁ G₂) : Bool :=
  (upk.vk (ssMissingIdx j)).isNone &&
    decide (∀ k : Fin (L + 1), k ≠ ssMissingIdx j → (upk.vk k).isSome)

/-- Exact algebraic validity of a public key `UPK_j` under `pp`: `upk.vk (ssMissingIdx j) = none`
and there exists `γ ∈ ZMod p` such that `V_j = γ • g₁`, `V̂_j = γ • g₂`, and
`V_{j, k+1} = some (γ • A_{k+1})` for all `k ≠ ssMissingIdx j`. -/
@[expose] def SSValidKey (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (j : Fin L) (upk : SSUPK L G₁ G₂) : Prop :=
  upk.vk (ssMissingIdx j) = none ∧
    ∃ γ : ZMod p,
      upk.v = γ • bg.g₁ ∧
      upk.vHat = γ • bg.g₂ ∧
      ∀ k : Fin (L + 1), k ≠ ssMissingIdx j →
        upk.vk k = some (γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega)))

/-- Batch-verification pairing check of `DBE_SS.IsValid` for fixed small exponents `(δ₀, δ)`. -/
@[expose] def ssBatchCheck [DecidableEq GT] (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (j : Fin L)
    (upk : SSUPK L G₁ G₂) (ℓb : ℕ) (δ₀ : Fin (2 ^ ℓb)) (δ : Fin (L + 1) → Fin (2 ^ ℓb)) : Bool :=
  let lhs : G₁ :=
    (δ₀.val : ZMod p) • upk.v +
      ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
        ((δ k).val : ZMod p) • (upk.vk k).getD 0
  let rhs : G₁ :=
    (δ₀.val : ZMod p) • bg.g₁ +
      ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
        ((δ k).val : ZMod p) • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega))
  decide (bg.e lhs bg.g₂ = bg.e rhs upk.vHat)

/-- `DBE_SS.IsValid(j, UPK_j, PP)` (Section 4.1): checks shape and runs the small-exponent batch
verification test using two pairing operations with exponents in `Fin (2 ^ ℓb)`. -/
@[expose] noncomputable def dbeSSIsValid [DecidableEq GT] (ℓb : ℕ) (j : Fin L) (upk : SSUPK L G₁ G₂)
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) : ProbComp Bool := do
  if !ssHasValidShape L j upk then
    return false
  else
    let δ₀ ← $ᵗ Fin (2 ^ ℓb)
    let δ ← $ᵗ (Fin (L + 1) → Fin (2 ^ ℓb))
    return ssBatchCheck bg L pp j upk ℓb δ₀ δ

/-- Base element `A_{L+1}^ω · B · ∏_{j ∈ S} (A_j · V_j)` (written additively) shared by
`DBE_SS.Encaps`, `DBE_SS.Decaps`, and the security simulator `B₁`. -/
@[expose] def ssCipherBase (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (S : Finset (Fin L))
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ω : ZMod p) : G₁ :=
  ω • pp.aPow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)) +
    pp.bElem +
    ∑ j ∈ S,
      (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
        match pks j with
        | some pkj => pkj.v
        | none => 0)

omit [AddCommGroup G₂] [AddCommGroup GT] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT] in
/-- Expansion of `ssCipherBase` as a sum over recipient keys. -/
theorem ssCipherBase_eq (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (S : Finset (Fin L))
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ω : ZMod p) :
    ssCipherBase L pp S pks ω =
      ω • pp.aPow (ssAIdx L (L + 1) (by omega) (by omega) (by omega)) +
        pp.bElem +
        ∑ j ∈ S,
          (pp.aPow (ssAIdx L (j.val + 1) (by omega) (by omega) (by omega)) +
            match pks j with
            | some pkj => pkj.v
            | none => 0) :=
  rfl

/-- `DBE_SS.Encaps(S, {(j, UPK_j)}_{j ∈ S}, PP, AU)` (Section 4.1). -/
@[expose] noncomputable def dbeSSEncaps (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (S : Finset (Fin L)) (pks : Fin L → Option (SSUPK L G₁ G₂))
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (au : AU) : ProbComp (SSCH G₁ G₂ × K) := do
  let t ← $ᵗ ZMod p
  let c1 := t • bg.g₂
  let ω := H₁ pp.hk₁ (c1, au)
  let c2 := t • ssCipherBase L pp S pks ω
  let ck := H₂ pp.hk₂ (t • pp.omega)
  return (⟨c1, c2⟩, ck)

/-- Evaluation law for `dbeSSEncaps`. -/
theorem eval_dbeSSEncaps (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K)
    (S : Finset (Fin L)) (pks : Fin L → Option (SSUPK L G₁ G₂))
    (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (au : AU) :
    ProbComp.eval (dbeSSEncaps bg L H₁ H₂ S pks pp au) =
      (PMF.uniformOfFintype (ZMod p)).bind fun t ↦
        let c1 := t • bg.g₂
        let ω := H₁ pp.hk₁ (c1, au)
        let c2 := t • ssCipherBase L pp S pks ω
        PMF.pure (⟨c1, c2⟩, H₂ pp.hk₂ (t • pp.omega)) := by
  simp only [dbeSSEncaps, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Decapsulation components `(D₁, D̂₂, D₃, D₄)` of `DBE_SS.Decaps` for fixed blinding scalar `r`.
-/
@[expose] def ssDecapsGT (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (S : Finset (Fin L))
    (ch : SSCH G₁ G₂) (i : Fin L) (usk : SSUSK G₁)
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ω r : ZMod p) : GT :=
  let base := ssCipherBase L pp S pks ω
  let d1 : G₁ := usk.kElem + r • base
  let d2Hat : G₂ := pp.aHatPow (ssMissingIdx i) + r • bg.g₂
  let d3 : G₁ :=
    ω • pp.aPow (ssAIdx L (2 * L + 2 - i.val) (by omega) (by omega) (by omega)) +
      pp.bPow ⟨L - 1 - i.val, by omega⟩
  let d4 : G₁ :=
    ∑ j ∈ (S.erase i).attach,
      (pp.aPow (ssAIdx L (L + 2 - i.val + j.1.val) (by omega) (by omega) (by
          intro h; exact (Finset.mem_erase.mp j.2).1 (Fin.ext (by omega)))) +
        match pks j.1 with
        | some pkj => (pkj.vk (ssMissingIdx i)).getD 0
        | none => 0)
  bg.e ch.c2 d2Hat - bg.e (d1 + d3 + d4) ch.c1

/-- Pairing expansion of `ssDecapsGT`. -/
theorem ssDecapsGT_eq (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (S : Finset (Fin L))
    (ch : SSCH G₁ G₂) (i : Fin L) (usk : SSUSK G₁)
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (ω r : ZMod p) :
    ssDecapsGT bg L pp S ch i usk pks ω r =
      let base := ssCipherBase L pp S pks ω
      let d1 : G₁ := usk.kElem + r • base
      let d2Hat : G₂ := pp.aHatPow (ssMissingIdx i) + r • bg.g₂
      let d3 : G₁ :=
        ω • pp.aPow (ssAIdx L (2 * L + 2 - i.val) (by omega) (by omega) (by omega)) +
          pp.bPow ⟨L - 1 - i.val, by omega⟩
      let d4 : G₁ :=
        ∑ j ∈ (S.erase i).attach,
          (pp.aPow (ssAIdx L (L + 2 - i.val + j.1.val) (by omega) (by omega) (by
              intro h; exact (Finset.mem_erase.mp j.2).1 (Fin.ext (by omega)))) +
            match pks j.1 with
            | some pkj => (pkj.vk (ssMissingIdx i)).getD 0
            | none => 0)
      bg.e ch.c2 d2Hat - bg.e (d1 + d3 + d4) ch.c1 :=
  rfl

/-- `DBE_SS.Decaps(S, CH, i, USK_i, {(j, UPK_j)}_{j ∈ S}, PP, AU)` (Section 4.1). -/
@[expose] noncomputable def dbeSSDecaps [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (S : Finset (Fin L)) (ch : SSCH G₁ G₂) (i : Fin L) (usk : SSUSK G₁)
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (au : AU) :
    ProbComp (Option K) := do
  if i ∉ S ∨ ¬(∀ j ∈ S, (pks j).isSome) then
    return none
  else
    let ω := H₁ pp.hk₁ (ch.c1, au)
    let base := ssCipherBase L pp S pks ω
    if bg.e ch.c2 bg.g₂ ≠ bg.e base ch.c1 then
      return none
    else
      let r ← $ᵗ ZMod p
      return some (H₂ pp.hk₂ (ssDecapsGT bg L pp S ch i usk pks ω r))

/-- `dbeSSDecaps` returns `pure none` whenever the pairing check fails. -/
theorem dbeSSDecaps_of_invalid_pair [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (S : Finset (Fin L)) (ch : SSCH G₁ G₂) (i : Fin L) (usk : SSUSK G₁)
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (au : AU)
    (hpair : bg.e ch.c2 bg.g₂ ≠
      bg.e (ssCipherBase L pp S pks (H₁ pp.hk₁ (ch.c1, au))) ch.c1) :
    dbeSSDecaps bg L H₁ H₂ S ch i usk pks pp au = pure none := by
  dsimp only [dbeSSDecaps]
  split_ifs <;> rfl

/-- Evaluation law for `dbeSSDecaps` on a valid ciphertext with complete recipient keys. -/
theorem eval_dbeSSDecaps_of_valid [DecidableEq GT] (H₁ : HK₁ → G₂ × AU → ZMod p)
    (H₂ : HK₂ → GT → K) (S : Finset (Fin L)) (ch : SSCH G₁ G₂) (i : Fin L) (usk : SSUSK G₁)
    (pks : Fin L → Option (SSUPK L G₁ G₂)) (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (au : AU)
    (hi : i ∈ S) (hsome : ∀ j ∈ S, (pks j).isSome = true)
    (hpair : bg.e ch.c2 bg.g₂ =
      bg.e (ssCipherBase L pp S pks (H₁ pp.hk₁ (ch.c1, au))) ch.c1) :
    ProbComp.eval (dbeSSDecaps bg L H₁ H₂ S ch i usk pks pp au) =
      (PMF.uniformOfFintype (ZMod p)).bind fun r ↦
        PMF.pure (some (H₂ pp.hk₂
          (ssDecapsGT bg L pp S ch i usk pks (H₁ pp.hk₁ (ch.c1, au)) r))) := by
  have hnot1 : ¬(i ∉ S ∨ ¬∀ j ∈ S, (pks j).isSome = true) := by
    rintro (h | h)
    · exact h hi
    · exact h hsome
  have hnot2 : ¬(bg.e ch.c2 bg.g₂ ≠
      bg.e (ssCipherBase L pp S pks (H₁ pp.hk₁ (ch.c1, au))) ch.c1) := not_not.mpr hpair
  dsimp only [dbeSSDecaps]
  rw [ite_eq_right hnot1, ite_eq_right hnot2]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- The `DBE_SS` scheme of Section 4.1 packaged as a `DBEScheme`. -/
@[expose, simps] noncomputable def dbeSSScheme [DecidableEq GT] (genHK₁ : ProbComp HK₁)
    (genHK₂ : ProbComp HK₂) (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) (ℓb : ℕ) :
    DBEScheme L (SSPP L G₁ G₂ GT HK₁ HK₂) (SSUSK G₁) (SSUPK L G₁ G₂) (SSCH G₁ G₂) K AU where
  setup := dbeSSSetup bg L genHK₁ genHK₂
  genKey := dbeSSGenKey bg L
  isValid := dbeSSIsValid bg L ℓb
  encaps := dbeSSEncaps bg L H₁ H₂
  decaps := dbeSSDecaps bg L H₁ H₂

/-! ### Theorem 4.1 (`thm:dbe-sscca-correct`): Pairing Identity, Batch Verification & Correctness -/

/-- Every honestly generated key satisfies `SSValidKey`. -/
theorem ssValidKey_mkSSKey (pp : SSPP L G₁ G₂ GT HK₁ HK₂) (i : Fin L) (γ : ZMod p) :
    SSValidKey bg L pp i (mkSSKey bg L pp i γ).2 := by
  refine ⟨by simp [mkSSKey], γ, rfl, rfl, fun k hk ↦ ?_⟩
  simp [mkSSKey, hk]

/-- Any `SSValidKey` passes the structural shape check `ssHasValidShape`. -/
theorem ssHasValidShape_of_ssValidKey {pp : SSPP L G₁ G₂ GT HK₁ HK₂} {j : Fin L}
    {upk : SSUPK L G₁ G₂} (hv : SSValidKey bg L pp j upk) :
    ssHasValidShape L j upk = true := by
  rcases hv with ⟨hnone, γ, -, -, hvk⟩
  simp only [ssHasValidShape, hnone, Option.isNone_none, Bool.true_and, decide_eq_true_eq]
  intro k hk
  rw [hvk k hk]
  rfl

/-- Any `SSValidKey` passes the batch pairing check `ssBatchCheck` for every choice of exponents
`(δ₀, δ)`. -/
theorem ssBatchCheck_of_ssValidKey [DecidableEq GT] {pp : SSPP L G₁ G₂ GT HK₁ HK₂} {j : Fin L}
    {upk : SSUPK L G₁ G₂} (hv : SSValidKey bg L pp j upk) (ℓb : ℕ)
    (δ₀ : Fin (2 ^ ℓb)) (δ : Fin (L + 1) → Fin (2 ^ ℓb)) :
    ssBatchCheck bg L pp j upk ℓb δ₀ δ = true := by
  rcases hv with ⟨-, γ, hv0, hvHat, hvk⟩
  simp only [ssBatchCheck, decide_eq_true_eq]
  have hsum :
      (∑ k ∈ Finset.univ.erase (ssMissingIdx j),
          ((δ k).val : ZMod p) • (upk.vk k).getD 0) =
        γ • ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
          ((δ k).val : ZMod p) •
            pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hvk k (Finset.mem_erase.mp hk).1, Option.getD_some, smul_comm]
  rw [hv0, hsum, hvHat, smul_comm (δ₀.val : ZMod p) γ bg.g₁, ← smul_add, bg.pairing_smul_comm]

/-- Completeness of `DBE_SS.IsValid`: every `SSValidKey` is accepted with probability 1. -/
theorem eval_dbeSSIsValid_of_ssValidKey [DecidableEq GT] {pp : SSPP L G₁ G₂ GT HK₁ HK₂} {j : Fin L}
    {upk : SSUPK L G₁ G₂} (hv : SSValidKey bg L pp j upk) (ℓb : ℕ) :
    ProbComp.eval (dbeSSIsValid bg L ℓb j upk pp) = PMF.pure true := by
  simp only [dbeSSIsValid, ssHasValidShape_of_ssValidKey bg L hv, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have htrue : ∀ (δ₀ : Fin (2 ^ ℓb)) (δ : Fin (L + 1) → Fin (2 ^ ℓb)),
      ssBatchCheck bg L pp j upk ℓb δ₀ δ = true :=
    ssBatchCheck_of_ssValidKey bg L hv ℓb
  simp only [htrue, PMF.bind_const]

omit [Fintype G₁] in
/-- Helper for Camenisch–Hohenberger–Pedersen soundness: for a nonzero group element `w ≠ 0` and
`2^ℓb ≤ p`, at most one `x : Fin (2^ℓb)` satisfies `(x.val : ZMod p) • w + c = 0`. -/
private theorem uniform_fin_hit_zero_le [DecidableEq G₁] {ℓb : ℕ} (hle : 2 ^ ℓb ≤ p)
    {w c : G₁} (hw : w ≠ 0) :
    ((PMF.uniformOfFintype (Fin (2 ^ ℓb))).bind fun x ↦
      PMF.pure (decide ((x.val : ZMod p) • w + c = 0))) true ≤ ((2 ^ ℓb : ℕ) : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective (fun x : Fin (2 ^ ℓb) ↦ (x.val : ZMod p) • w + c) := by
    intro x y hxy
    have h1 : ((x.val : ZMod p) - (y.val : ZMod p)) • w = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_right_cancel hxy
    have h2 : (x.val : ZMod p) = (y.val : ZMod p) := by
      rcases smul_eq_zero.mp h1 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hw
    have hlt1 : x.val < p := lt_of_lt_of_le x.isLt hle
    have hlt2 : y.val < p := lt_of_lt_of_le y.isLt hle
    have hval : x.val = y.val := by
      have hmod := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hmod
    exact Fin.ext hval
  have hbound := PMF.uniformOfFintype_bind_pure_apply_true_le (α := Fin (2 ^ ℓb))
    (E := fun x ↦ decide ((x.val : ZMod p) • w + c = 0)) fun x hx y hy ↦ by
      exact hinj ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
  simpa only [Fintype.card_fin] using hbound

/-- Soundness of the small-exponent batch verification test `DBE_SS.IsValid`
(Camenisch–Hohenberger–Pedersen [CHP12], Section 4.1): if `2^ℓb ≤ p` and `upk` fails
`SSValidKey`, then `DBE_SS.IsValid` accepts with probability at most `1 / 2^ℓb`. -/
theorem dbeSS_isValid_soundness_le [DecidableEq GT] {pp : SSPP L G₁ G₂ GT HK₁ HK₂} {j : Fin L}
    {upk : SSUPK L G₁ G₂} {ℓb : ℕ} (hle : 2 ^ ℓb ≤ p)
    (hbad : ¬ SSValidKey bg L pp j upk) :
    Pr[dbeSSIsValid bg L ℓb j upk pp] ≤ 1 / (2 ^ ℓb : ℝ) := by
  classical
  have hle_enn : ProbComp.eval (dbeSSIsValid bg L ℓb j upk pp) true ≤ ((2 ^ ℓb : ℕ) : ℝ≥0∞)⁻¹ := by
    by_cases hshape : ssHasValidShape L j upk = true
    · simp only [dbeSSIsValid, hshape, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hshape' := hshape
      simp only [ssHasValidShape, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq] at hshape'
      obtain ⟨hnone, hsome⟩ := hshape'
      obtain ⟨γ, hγ⟩ := bg.exists_dlog₂ upk.vHat
      -- Rewrite `ssBatchCheck` into a linear equation `(δ₀) • d₀ + ∑ (δ k) • d_k = 0`.
      let d0 : G₁ := upk.v - γ • bg.g₁
      let dk : Fin (L + 1) → G₁ := fun k ↦
        (upk.vk k).getD 0 -
          γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega))
      have hcheck_eq : ∀ (δ₀ : Fin (2 ^ ℓb)) (δ : Fin (L + 1) → Fin (2 ^ ℓb)),
          ssBatchCheck bg L pp j upk ℓb δ₀ δ =
            decide ((δ₀.val : ZMod p) • d0 +
              ∑ k ∈ Finset.univ.erase (ssMissingIdx j), ((δ k).val : ZMod p) • dk k = 0) := by
        intro δ₀ δ
        simp only [ssBatchCheck, decide_eq_decide]
        rw [← hγ, ← bg.pairing_smul_comm, bg.pairing_eq_iff_left]
        rw [← sub_eq_zero]
        have hsub :
            ((δ₀.val : ZMod p) • upk.v +
              ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
                ((δ k).val : ZMod p) • (upk.vk k).getD 0) -
              γ • ((δ₀.val : ZMod p) • bg.g₁ +
                ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
                  ((δ k).val : ZMod p) •
                    pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega))) =
              (δ₀.val : ZMod p) • d0 +
                ∑ k ∈ Finset.univ.erase (ssMissingIdx j), ((δ k).val : ZMod p) • dk k := by
          simp only [d0, dk, smul_add, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
          have h1 : γ • (δ₀.val : ZMod p) • bg.g₁ = (δ₀.val : ZMod p) • γ • bg.g₁ :=
            smul_comm _ _ _
          have h2 :
              (∑ x ∈ Finset.univ.erase (ssMissingIdx j),
                γ • ((δ x).val : ZMod p) •
                  pp.aPow (ssAIdx L (x.val + 1) (by omega) (by omega) (by omega))) =
              ∑ x ∈ Finset.univ.erase (ssMissingIdx j),
                ((δ x).val : ZMod p) • γ •
                  pp.aPow (ssAIdx L (x.val + 1) (by omega) (by omega) (by omega)) :=
            Finset.sum_congr rfl fun x _ ↦ smul_comm _ _ _
          rw [h1, h2]
          abel
        rw [hsub]
      simp_rw [hcheck_eq]
      -- At least one discrepancy `d0` or `dk k₀` is nonzero since `¬ SSValidKey`.
      by_cases hd0 : d0 ≠ 0
      · rw [PMF.bind_comm]
        refine PMF.bind_apply_le_on_support _ fun δ _ ↦ ?_
        exact uniform_fin_hit_zero_le hle hd0
      · push Not at hd0
        have hv0 : upk.v = γ • bg.g₁ := sub_eq_zero.mp hd0
        have hex : ∃ k₀ : Fin (L + 1), k₀ ≠ ssMissingIdx j ∧ dk k₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbad
          refine ⟨hnone, γ, hv0, hγ.symm, fun k hk ↦ ?_⟩
          have hdk : dk k = 0 := hall k hk
          have hget : (upk.vk k).getD 0 =
              γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega)) :=
            sub_eq_zero.mp hdk
          cases hopt : upk.vk k with
          | none =>
            have hs := hsome k hk
            simp [hopt] at hs
          | some val =>
            simp only [hopt, Option.getD_some] at hget
            rw [hget]
        obtain ⟨k₀, hk₀, hdk₀⟩ := hex
        refine PMF.bind_apply_le_on_support _ fun δ₀ _ ↦ ?_
        -- Split `δ` at coordinate `k₀` using `Equiv.piSplitAt k₀`.
        let eSplit := Equiv.piSplitAt k₀ (fun _ : Fin (L + 1) ↦ Fin (2 ^ ℓb))
        have hsplit :
            (PMF.uniformOfFintype (Fin (L + 1) → Fin (2 ^ ℓb))).bind
              (fun δ ↦ PMF.pure (decide ((δ₀.val : ZMod p) • d0 +
                ∑ k ∈ Finset.univ.erase (ssMissingIdx j), ((δ k).val : ZMod p) • dk k = 0))) =
            (PMF.uniformOfFintype
                (Fin (2 ^ ℓb) × ({i : Fin (L + 1) // i ≠ k₀} → Fin (2 ^ ℓb)))).bind
              (fun pair ↦
                let δ := eSplit.symm pair
                PMF.pure (decide ((δ₀.val : ZMod p) • d0 +
                  ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
                    ((δ k).val : ZMod p) • dk k = 0))) :=
          (PMF.uniformOfFintype_bind_bijective eSplit.symm.bijective fun _ ↦ rfl).symm
        rw [hsplit, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp_rw [PMF.bind_map]
        rw [PMF.bind_comm]
        refine PMF.bind_apply_le_on_support _ fun rest _ ↦ ?_
        have hk₀_mem : k₀ ∈ Finset.univ.erase (ssMissingIdx j) :=
          Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩
        have hrew : ∀ x : Fin (2 ^ ℓb),
            (δ₀.val : ZMod p) • d0 +
              ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
                (((eSplit.symm (x, rest)) k).val : ZMod p) • dk k =
              (x.val : ZMod p) • dk k₀ +
                ((δ₀.val : ZMod p) • d0 +
                  ∑ k ∈ (Finset.univ.erase (ssMissingIdx j)).erase k₀,
                    (((eSplit.symm (x, rest)) k).val : ZMod p) • dk k) := by
          intro x
          rw [← Finset.add_sum_erase _ _ hk₀_mem]
          have heval : eSplit.symm (x, rest) k₀ = x := by
            simp [eSplit]
          rw [heval]
          abel
        have hrest_indep : ∀ x : Fin (2 ^ ℓb),
            (∑ k ∈ (Finset.univ.erase (ssMissingIdx j)).erase k₀,
              (((eSplit.symm (x, rest)) k).val : ZMod p) • dk k) =
            ∑ k ∈ (Finset.univ.erase (ssMissingIdx j)).erase k₀,
              (((eSplit.symm (⟨0, Nat.two_pow_pos ℓb⟩, rest)) k).val : ZMod p) • dk k := by
          intro x
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          simp [eSplit, hkne]
        have hfun : (fun x : Fin (2 ^ ℓb) ↦
            PMF.pure (decide ((δ₀.val : ZMod p) • d0 +
              ∑ k ∈ Finset.univ.erase (ssMissingIdx j),
                (((eSplit.symm (x, rest)) k).val : ZMod p) • dk k = 0))) =
            (fun x : Fin (2 ^ ℓb) ↦
              PMF.pure (decide ((x.val : ZMod p) • dk k₀ +
                ((δ₀.val : ZMod p) • d0 +
                  ∑ k ∈ (Finset.univ.erase (ssMissingIdx j)).erase k₀,
                    (((eSplit.symm (⟨0, Nat.two_pow_pos ℓb⟩, rest)) k).val : ZMod p) •
                      dk k) = 0))) := by
          funext x
          rw [hrew x, hrest_indep x]
        dsimp only [Function.comp_def]
        rw [hfun]
        exact uniform_fin_hit_zero_le hle hdk₀
    · simp only [Bool.not_eq_true] at hshape
      simp [dbeSSIsValid, hshape]
  have hne : ((2 ^ ℓb : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos ℓb)))
  have hreal := ENNReal.toReal_mono hne hle_enn
  change (ProbComp.eval (dbeSSIsValid bg L ℓb j upk pp) true).toReal ≤ 1 / (2 ^ ℓb : ℝ)
  simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using hreal

/-- When `1 ≤ ℓb` and `2^ℓb ≤ p`, unconditional acceptance by `DBE_SS.IsValid` is equivalent to
exact algebraic key validity `SSValidKey`. -/
theorem dbeSS_isAlwaysValid_iff [DecidableEq GT] {genHK₁ : ProbComp HK₁} {genHK₂ : ProbComp HK₂}
    {H₁ : HK₁ → G₂ × AU → ZMod p} {H₂ : HK₂ → GT → K} {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p) (pp : SSPP L G₁ G₂ GT HK₁ HK₂)
    (j : Fin L) (upk : SSUPK L G₁ G₂) :
    (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb).IsAlwaysValid j upk pp ↔
      SSValidKey bg L pp j upk := by
  constructor
  · intro hvalid
    by_contra hbad
    have hsound := dbeSS_isValid_soundness_le bg L hle hbad
    have h1 : Pr[dbeSSIsValid bg L ℓb j upk pp] = 1 := by
      rw [DBEScheme.isAlwaysValid_iff, dbeSSScheme_isValid] at hvalid
      rw [hvalid]
      simp
    rw [h1] at hsound
    have h2 : (2 : ℝ) ≤ (2 ^ ℓb : ℝ) := by
      have hpow : 2 ≤ 2 ^ ℓb := Nat.le_self_pow (by omega) 2
      exact_mod_cast hpow
    have hlt : (1 : ℝ) / (2 ^ ℓb : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  · intro hv
    exact eval_dbeSSIsValid_of_ssValidKey bg L hv ℓb

/-- Core pairing-cancellation identity of Theorem 4.1 (`thm:dbe-sscca-correct`, lines 919–949):
for honest public parameters `pp = mkSSPP bg L α β hk₁ hk₂`, user `i ∈ S`, honest `usk_i` with
secret exponent `γ_i`, algebraically valid public keys `pks` on `S` (with `V̂_i = γ_i • g₂`),
any ciphertext header `ch = ⟨t • g₂, c2⟩` passing the pairing check `e(c2, g₂) = e(base, c1)`,
and any blinding scalar `r ∈ ZMod p`, `ssDecapsGT` recovers `t • pp.omega = (t * α^(L+2)) • gt`.
Notice this holds pointwise for every `r` and every valid ciphertext header. -/
theorem dbeSS_decaps_gt_eq (α β : ZMod p) (hk₁ : HK₁) (hk₂ : HK₂)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (γi : ZMod p) (pks : Fin L → Option (SSUPK L G₁ G₂))
    (hvalid : ∀ j ∈ S, ∃ pkj, pks j = some pkj ∧ SSValidKey bg L (mkSSPP bg L α β hk₁ hk₂) j pkj)
    (hpi : ∃ pki, pks i = some pki ∧ pki.vHat = γi • bg.g₂)
    (t ω r : ZMod p) (c2 : G₁)
    (hcheck : bg.e c2 bg.g₂ =
      bg.e (ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S pks ω) (t • bg.g₂)) :
    ssDecapsGT bg L (mkSSPP bg L α β hk₁ hk₂) S ⟨t • bg.g₂, c2⟩ i
      ⟨γi • (mkSSPP bg L α β hk₁ hk₂).aPow
        (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega))⟩ pks ω r =
      t • (mkSSPP bg L α β hk₁ hk₂).omega := by
  classical
  set pp := mkSSPP bg L α β hk₁ hk₂
  set base := ssCipherBase L pp S pks ω
  -- First deduce `c2 = t • base` from the pairing check and non-degeneracy.
  have hc2 : c2 = t • base := by
    rw [← bg.pairing_smul_comm] at hcheck
    exact (bg.pairing_eq_iff_left _ _).mp hcheck
  -- Extract the secret exponent `γ j` for each `j ∈ S`.
  have hexγ : ∀ j ∈ S, ∃ γ : ZMod p,
      ∃ pkj, pks j = some pkj ∧ pkj.v = γ • bg.g₁ ∧ pkj.vHat = γ • bg.g₂ ∧
        ∀ k : Fin (L + 1), k ≠ ssMissingIdx j →
          pkj.vk k =
            some (γ • pp.aPow (ssAIdx L (k.val + 1) (by omega) (by omega) (by omega))) := by
    intro j hj
    obtain ⟨pkj, hpkj, -, γ, hv0, hvHat, hvk⟩ := hvalid j hj
    exact ⟨γ, pkj, hpkj, hv0, hvHat, hvk⟩
  choose γ pkOf hpkOf hvOf hvHatOf hvkOf using hexγ
  have hγi_eq : γ i hi = γi := by
    obtain ⟨pki, hpki, hpkiHat⟩ := hpi
    have h1 : pkOf i hi = pki := Option.some.inj ((hpkOf i hi).symm.trans hpki)
    have h2 : γ i hi • bg.g₂ = γi • bg.g₂ := by
      rw [← hvHatOf i hi, h1, hpkiHat]
    exact bg.smul_g₂_injective h2
  -- Expand `ssDecapsGT` and evaluate every pairing as a scalar multiple of `bg.gt`.
  simp only [ssDecapsGT]
  have hbase_eq :
      base = (ω * α ^ (L + 1) + β + ∑ j ∈ S.attach, (α ^ (j.1.val + 1) + γ j.1 j.2)) • bg.g₁ := by
    simp only [base, ssCipherBase, pp, mkSSPP, ssAIdx, smul_smul, add_smul, Finset.sum_smul]
    rw [← Finset.sum_attach S]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpkOf j.1 j.2]
    dsimp only
    rw [hvOf j.1 j.2]
  have hc2_eq : c2 = (t * (ω * α ^ (L + 1) + β +
      ∑ j ∈ S.attach, (α ^ (j.1.val + 1) + γ j.1 j.2))) • bg.g₁ := by
    rw [hc2, hbase_eq, smul_smul]
  have hd2_eq :
      pp.aHatPow (ssMissingIdx i) + r • bg.g₂ = (α ^ (L + 1 - i.val) + r) • bg.g₂ := by
    have hexp : (ssMissingIdx i).val + 1 = L + 1 - i.val := by simp [ssMissingIdx]; omega
    simp only [pp, mkSSPP, hexp, add_smul]
  have hd1_eq :
      γi • pp.aPow (ssAIdx L (L + 1 - i.val) (by omega) (by omega) (by omega)) + r • base =
        (γi * α ^ (L + 1 - i.val) +
          r * (ω * α ^ (L + 1) + β +
            ∑ j ∈ S.attach, (α ^ (j.1.val + 1) + γ j.1 j.2))) • bg.g₁ := by
    rw [hbase_eq]
    simp only [pp, mkSSPP, ssAIdx, smul_smul]
    rw [← add_smul]
  have hd3_eq :
      ω • pp.aPow (ssAIdx L (2 * L + 2 - i.val) (by omega) (by omega) (by omega)) +
        pp.bPow ⟨L - 1 - i.val, by omega⟩ =
        (ω * α ^ (2 * L + 2 - i.val) + β * α ^ (L + 1 - i.val)) • bg.g₁ := by
    have hexp : L - 1 - i.val + 2 = L + 1 - i.val := by omega
    simp only [pp, mkSSPP, ssAIdx, hexp, smul_smul, add_smul]
  have hd4_eq :
      (∑ j ∈ (S.erase i).attach,
        (pp.aPow (ssAIdx L (L + 2 - i.val + j.1.val) (by omega) (by omega) (by
            intro h; exact (Finset.mem_erase.mp j.2).1 (Fin.ext (by omega)))) +
          match pks j.1 with
          | some pkj => (pkj.vk (ssMissingIdx i)).getD 0
          | none => 0)) =
      (∑ j ∈ (S.erase i).attach,
        (α ^ (L + 2 - i.val + j.1.val) +
          γ j.1 (Finset.mem_of_mem_erase j.2) * α ^ (L + 1 - i.val))) • bg.g₁ := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjS : j.1 ∈ S := Finset.mem_of_mem_erase j.2
    have hjne : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
    have hidxne : ssMissingIdx i ≠ ssMissingIdx j.1 := by
      intro heq
      apply hjne
      have hval := congrArg Fin.val heq
      simp only [ssMissingIdx] at hval
      exact Fin.ext (by omega)
    have hvk := hvkOf j.1 hjS (ssMissingIdx i) hidxne
    have hexp : (ssMissingIdx i).val + 1 = L + 1 - i.val := by simp [ssMissingIdx]; omega
    rw [hpkOf j.1 hjS]
    dsimp only
    rw [hvk, Option.getD_some]
    simp only [pp, mkSSPP, ssAIdx, hexp, smul_smul, add_smul]
  -- Reduce the difference of pairings to a scalar identity in `ZMod p`.
  rw [hc2_eq, hd2_eq, hd1_eq, hd3_eq, hd4_eq, ← add_smul, ← add_smul,
    bg.pairing_smul, bg.pairing_smul, ← sub_smul]
  simp only [pp, mkSSPP, smul_smul]
  congr 1
  -- Split `∑ j ∈ S` at `i ∈ S`.
  have hsum_split :
      (∑ j ∈ S.attach, (α ^ (j.1.val + 1) + γ j.1 j.2)) =
        (α ^ (i.val + 1) + γi) +
          ∑ j ∈ (S.erase i).attach,
            (α ^ (j.1.val + 1) + γ j.1 (Finset.mem_of_mem_erase j.2)) := by
    have hmem : (⟨i, hi⟩ : {x // x ∈ S}) ∈ S.attach := Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ hmem, hγi_eq]
    congr 1
    refine Finset.sum_bij
      (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ y _ h ↦ by cases x; cases y; simp_all)
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h),
          Finset.mem_attach _ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  -- Distribute `α^(L+1-i)` across the `S.erase i` sum.
  have hsum_mul :
      (∑ j ∈ (S.erase i).attach,
          (α ^ (j.1.val + 1) + γ j.1 (Finset.mem_of_mem_erase j.2))) * α ^ (L + 1 - i.val) =
        ∑ j ∈ (S.erase i).attach,
          (α ^ (L + 2 - i.val + j.1.val) +
            γ j.1 (Finset.mem_of_mem_erase j.2) * α ^ (L + 1 - i.val)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, ← pow_add]
    have hexp : j.1.val + 1 + (L + 1 - i.val) = L + 2 - i.val + j.1.val := by omega
    rw [hexp]
  have hpow1 : α ^ (L + 1) * α ^ (L + 1 - i.val) = α ^ (2 * L + 2 - i.val) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : α ^ (i.val + 1) * α ^ (L + 1 - i.val) = α ^ (L + 2) := by
    rw [← pow_add]; congr 1; omega
  set S_rest := ∑ j ∈ (S.erase i).attach,
    (α ^ (j.1.val + 1) + γ j.1 (Finset.mem_of_mem_erase j.2))
  rw [hsum_split, ← hsum_mul]
  calc
    t * (ω * α ^ (L + 1) + β + (α ^ (i.val + 1) + γi + S_rest)) * (α ^ (L + 1 - i.val) + r) -
      (γi * α ^ (L + 1 - i.val) +
        r * (ω * α ^ (L + 1) + β + (α ^ (i.val + 1) + γi + S_rest)) +
        (ω * α ^ (2 * L + 2 - i.val) + β * α ^ (L + 1 - i.val)) +
        S_rest * α ^ (L + 1 - i.val)) * t
      = t * (ω * (α ^ (L + 1) * α ^ (L + 1 - i.val) - α ^ (2 * L + 2 - i.val)) +
          α ^ (i.val + 1) * α ^ (L + 1 - i.val)) := by ring
    _ = t * α ^ (L + 2) := by rw [hpow1, hpow2, sub_self, mul_zero, zero_add]

/-- Theorem 4.1 (`thm:dbe-sscca-correct`): `DBE_SS` is correct whenever the batch-verification
bit-length satisfies `1 ≤ ℓb` and `2^ℓb ≤ p`. -/
theorem dbeSS_correct [DecidableEq GT] (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × AU → ZMod p) (H₂ : HK₂ → GT → K) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p) :
    (dbeSSScheme bg L genHK₁ genHK₂ H₁ H₂ ℓb).Correct where
  honest_valid := by
    intro pp _ i kp hkp
    simp only [dbeSSScheme, dbeSSGenKey, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkp
    obtain ⟨γ, -, rfl⟩ := hkp
    exact eval_dbeSSIsValid_of_ssValidKey bg L (ssValidKey_mkSSKey bg L pp i γ) ℓb
  decaps_eq := by
    intro pp hpp i kp hkp S hi pks hpki hvalid au enc henc res hres
    -- Unpack `pp` from `dbeSSSetup`.
    simp only [dbeSSScheme, dbeSSSetup, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpp
    obtain ⟨α, -, β, -, hk₁, -, hk₂, -, rfl⟩ := hpp
    -- Unpack `kp` from `dbeSSGenKey`.
    simp only [dbeSSScheme, dbeSSGenKey, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkp
    obtain ⟨γi, -, rfl⟩ := hkp
    -- Unpack `enc` from `dbeSSEncaps`.
    simp only [dbeSSScheme, dbeSSEncaps, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at henc
    obtain ⟨t, -, rfl⟩ := henc
    -- All `j ∈ S` have `SSValidKey` under `restrictKeys S pks`.
    have hallSome : ∀ j ∈ S, (restrictKeys S pks j).isSome = true := by
      intro j hj
      obtain ⟨upk, hupk, -⟩ := hvalid j hj
      simp [hj, hupk]
    have hvalidSS : ∀ j ∈ S, ∃ pkj, restrictKeys S pks j = some pkj ∧
        SSValidKey bg L (mkSSPP bg L α β hk₁ hk₂) j pkj := by
      intro j hj
      obtain ⟨upk, hupk, hval⟩ := hvalid j hj
      refine ⟨upk, by simp [hj, hupk],
        (dbeSS_isAlwaysValid_iff bg L hℓ hle _ j upk).mp hval⟩
    have hcheck :
        bg.e (t • ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S (restrictKeys S pks)
            (H₁ hk₁ (t • bg.g₂, au))) bg.g₂ =
          bg.e (ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S (restrictKeys S pks)
            (H₁ hk₁ (t • bg.g₂, au))) (t • bg.g₂) :=
      bg.pairing_smul_comm t _ _
    have hnot : ¬(i ∉ S ∨ ¬∀ j ∈ S, (restrictKeys S pks j).isSome = true) := by
      rintro (h | h)
      · exact h hi
      · exact h hallSome
    have hnot_ne :
        ¬(bg.e (t • ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S (restrictKeys S pks)
            (H₁ hk₁ (t • bg.g₂, au))) bg.g₂ ≠
          bg.e (ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S (restrictKeys S pks)
            (H₁ hk₁ (t • bg.g₂, au))) (t • bg.g₂)) :=
      not_not.mpr hcheck
    have hhk₁ : (mkSSPP bg L α β hk₁ hk₂).hk₁ = hk₁ := rfl
    dsimp only [dbeSSScheme, dbeSSDecaps] at hres
    rw [ite_eq_right hnot, hhk₁, ite_eq_right hnot_ne] at hres
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨r, -, rfl⟩ := hres
    have hpi' : ∃ pki, restrictKeys S pks i = some pki ∧ pki.vHat = γi • bg.g₂ :=
      ⟨(mkSSKey bg L (mkSSPP bg L α β hk₁ hk₂) i γi).2,
        by simp [hi, hpki], rfl⟩
    have hgt := dbeSS_decaps_gt_eq bg L α β hk₁ hk₂ S i hi γi (restrictKeys S pks) hvalidSS hpi'
      t (H₁ hk₁ (t • bg.g₂, au)) r
      (t • ssCipherBase L (mkSSPP bg L α β hk₁ hk₂) S (restrictKeys S pks)
        (H₁ hk₁ (t • bg.g₂, au))) hcheck
    dsimp only [mkSSKey]
    rw [hgt]

end SSAlgorithms

end Papers.arxiv_2506_10338
