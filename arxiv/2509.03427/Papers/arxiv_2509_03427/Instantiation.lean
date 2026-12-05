module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Correia, Ivan Silva, Ivone Amorim,
   Eva Maia, Isabel Praça, "Federated Learning: An approach with Hybrid Homomorphic Encryption",
   arXiv:2509.03427, https://arxiv.org/abs/2509.03427. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import Papers.arxiv_2509_03427.Security

import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Paillier + Additive Stream-Cipher HHE-FL Instantiation and Non-Vacuity Witnesses

This module constructs a concrete, cryptographically non-degenerate `HHEFedAvgScheme q` over any
modulus `q` with `Nat.Coprime q q.totient` — and in particular at the exact Fermat prime modulus
`pastaModulus = 2^16 + 1 = 65537` from `arXiv:2509.03427` (`main.tex:420, 443`) — directly on top
of `CslibFrontier.Crypto.Computational.Paillier.Finite` and `Paillier.Algebra`:

- `addStreamCipher`: an `L`-slot additive stream cipher over `ZMod q` modeling PASTA's keystream
  addition over `𝔽_q`, proved unconditionally correct (`addStreamCipher_correct`) and perfectly
  one-time secret on chunks of length `≤ L` (`addStreamCipher_oneTime_advantage_eq_zero`).
- `paillierStreamHHE`: pairs `addStreamCipher` with coordinatewise `Cslib.Crypto.paillierEncrypt`
  / `paillierDecrypt`, implementing HESD purely homomorphically in `(ZMod (q^2))ˣ` via
  `oneAddPowHom q (.ofAdd c) * e⁻¹` (without `HE_sk`), homomorphic addition via ciphertext
  multiplication, and homomorphic scalar multiplication via ciphertext exponentiation.
- `paillierStreamHHE_correct` and `paillierStreamHHE_pastaModulus_correct`: unconditional proofs
  that `paillierStreamHHE` satisfies every field of `HHEFedAvgScheme.Correct` under standard Lean
  axioms.
- Unconditional joint-hypothesis non-vacuity witnesses (`nonvacuity_chosenConfig_endToEnd`,
  `nonvacuity_maliciousClient_break`, `nonvacuity_colludingServer_break`) instantiating the
  headline theorems of `Protocol.lean` and `Security.lean` on the concrete Table 1 parameters
  (`q = 65537`, `K = 4`, `n_k = 63`, `α = 5`).
-/

public section

namespace Papers.arxiv_2509_03427

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability
open scoped NNReal

/-! ### Full Homomorphic Identities for Paillier Decryption over `(ZMod (q ^ 2))ˣ` -/

/-- Every unit `c : (ZMod (q ^ 2))ˣ` decomposes as `oneAddPowHom q a * powSelfHom q r` when
`gcd(q, φ(q)) = 1`, via `Cslib.Crypto.Paillier.bijective_coprod`. -/
private theorem paillier_exists_decomp {q : ℕ} [NeZero q] (hcop : q.Coprime q.totient)
    (c : (ZMod (q ^ 2))ˣ) :
    ∃ (a : Multiplicative (ZMod q)) (r : (ZMod q)ˣ),
      c = oneAddPowHom q a * powSelfHom q r := by
  obtain ⟨⟨a, r⟩, h⟩ := (bijective_coprod q hcop).2 c
  exact ⟨a, r, h.symm⟩

/-- Full multiplicative-to-additive homomorphism of `paillierDecrypt q q.totient` on arbitrary
units `c₁, c₂ : (ZMod (q ^ 2))ˣ` (not restricted to fresh encryptions). -/
theorem paillierDecrypt_mul_any {q : ℕ} [NeZero q] (hcop : q.Coprime q.totient)
    (c₁ c₂ : (ZMod (q ^ 2))ˣ) :
    paillierDecrypt q q.totient (c₁ * c₂) =
      paillierDecrypt q q.totient c₁ + paillierDecrypt q q.totient c₂ := by
  obtain ⟨a₁, r₁, rfl⟩ := paillier_exists_decomp hcop c₁
  obtain ⟨a₂, r₂, rfl⟩ := paillier_exists_decomp hcop c₂
  rw [paillierDecrypt_oneAddPowHom_mul hcop a₁ r₁, paillierDecrypt_oneAddPowHom_mul hcop a₂ r₂,
    mul_mul_mul_comm, ← map_mul (oneAddPowHom q), ← map_mul (powSelfHom q),
    paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

/-- Homomorphic scalar multiplication of `paillierDecrypt q q.totient` on arbitrary units
`c : (ZMod (q ^ 2))ˣ`. -/
theorem paillierDecrypt_pow_any {q : ℕ} [NeZero q] (hcop : q.Coprime q.totient)
    (c : (ZMod (q ^ 2))ˣ) (n : ℕ) :
    paillierDecrypt q q.totient (c ^ n) = (n : ZMod q) * paillierDecrypt q q.totient c := by
  induction n with
  | zero =>
    have h1 : (1 : (ZMod (q ^ 2))ˣ) = oneAddPowHom q 1 * powSelfHom q 1 := by
      rw [map_one, map_one, mul_one]
    rw [pow_zero, h1, paillierDecrypt_oneAddPowHom_mul hcop]
    simp
  | succ k ih =>
    rw [pow_succ, paillierDecrypt_mul_any hcop, ih, Nat.cast_succ, add_mul, one_mul]

/-- Homomorphic negation of `paillierDecrypt q q.totient` on arbitrary units
`c : (ZMod (q ^ 2))ˣ`. -/
theorem paillierDecrypt_inv_any {q : ℕ} [NeZero q] (hcop : q.Coprime q.totient)
    (c : (ZMod (q ^ 2))ˣ) :
    paillierDecrypt q q.totient c⁻¹ = -paillierDecrypt q q.totient c := by
  have h1 : paillierDecrypt q q.totient (c * c⁻¹) =
      paillierDecrypt q q.totient c + paillierDecrypt q q.totient c⁻¹ :=
    paillierDecrypt_mul_any hcop c c⁻¹
  have hzero : paillierDecrypt q q.totient (1 : (ZMod (q ^ 2))ˣ) = 0 := by
    have := paillierDecrypt_pow_any hcop 1 0
    simpa using this
  rw [mul_inv_cancel, hzero] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

/-- Homomorphic subtraction identity powering Paillier HESD: multiplying `(1 + q)^c` by the inverse
of any encryption `e` of `k` decrypts to `c - k` in `ZMod q`. -/
theorem paillierDecrypt_oneAddPowHom_mul_inv {q : ℕ} [NeZero q] (hcop : q.Coprime q.totient)
    (c : ZMod q) (e : (ZMod (q ^ 2))ˣ) :
    paillierDecrypt q q.totient (oneAddPowHom q (.ofAdd c) * e⁻¹) =
      c - paillierDecrypt q q.totient e := by
  rw [paillierDecrypt_mul_any hcop, paillierDecrypt_inv_any hcop]
  have hc : paillierDecrypt q q.totient (oneAddPowHom q (.ofAdd c)) = c := by
    simpa only [map_one, mul_one, toAdd_ofAdd] using
      paillierDecrypt_oneAddPowHom_mul hcop (Multiplicative.ofAdd c) 1
  rw [hc, sub_eq_add_neg]

/-! ### Additive Stream Cipher over `ZMod q` (PASTA Keystream-Addition Abstraction) -/

/-- Additive stream cipher over `ZMod q` with an `L`-slot key vector `Fin L → ZMod q` (`0 < L`):
adds `k (i % L)` to coordinate `i` during encryption and subtracts it during decryption. -/
def addStreamCipher (q L : ℕ) (hL : 0 < L) :
    Cipher (Fin L → ZMod q) (List (ZMod q)) (List (ZMod q)) where
  encrypt k chunk :=
    pure (chunk.mapIdx fun i x ↦ x + k ⟨i % L, Nat.mod_lt i hL⟩)
  decrypt k ct :=
    some (ct.mapIdx fun i c ↦ c - k ⟨i % L, Nat.mod_lt i hL⟩)

/-- Helper: `mapIdx` followed by `mapIdx` composes coordinatewise at the same index. -/
private theorem mapIdx_mapIdx {α β γ : Type*} (f : ℕ → α → β) (g : ℕ → β → γ) (xs : List α) :
    (xs.mapIdx f).mapIdx g = xs.mapIdx (fun i x ↦ g i (f i x)) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

/-- `addStreamCipher` is unconditionally correct for every key and every chunk length. -/
theorem addStreamCipher_correct (q L : ℕ) (hL : 0 < L) :
    (addStreamCipher q L hL).Correct := by
  intro k m c hc
  simp only [addStreamCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  change some ((m.mapIdx fun i x ↦ x + k ⟨i % L, Nat.mod_lt i hL⟩).mapIdx
    fun i c ↦ c - k ⟨i % L, Nat.mod_lt i hL⟩) = some m
  congr 1
  rw [mapIdx_mapIdx]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

/-- Bijection on key space `Fin L → ZMod q` shifting the first `m₀.length` coordinates by
`m₀[i] - m₁[i]` (used to prove perfect one-time secrecy of `addStreamCipher` on chunks of length
`≤ L`). -/
private def shiftKeyEquiv {q L : ℕ} (m₀ m₁ : List (ZMod q))
    (hlen : m₀.length = m₁.length) :
    (Fin L → ZMod q) ≃ (Fin L → ZMod q) where
  toFun k j := k j + if h : j.val < m₀.length then m₀[j.val] - m₁[j.val]'(by omega) else 0
  invFun k j := k j - if h : j.val < m₀.length then m₀[j.val] - m₁[j.val]'(by omega) else 0
  left_inv k := by
    funext j
    ring
  right_inv k := by
    funext j
    ring

/-- Under a uniform `L`-slot key, encrypting two equal-length chunks of length `≤ L` produces
identical ciphertext distributions (perfect one-time secrecy). -/
theorem eval_addStreamCipher_uniform_eq {q L : ℕ} [NeZero q] (hL : 0 < L)
    {m₀ m₁ : List (ZMod q)} (hlen : m₀.length = m₁.length) (hle : m₀.length ≤ L) :
    ProbComp.eval (do
        let k ← ProbComp.uniform (Fin L → ZMod q)
        (addStreamCipher q L hL).encrypt k m₀) =
      ProbComp.eval (do
        let k ← ProbComp.uniform (Fin L → ZMod q)
        (addStreamCipher q L hL).encrypt k m₁) := by
  simp only [addStreamCipher, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (shiftKeyEquiv m₀ m₁ hlen) with k
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    simp only [List.getElem_mapIdx, shiftKeyEquiv, Equiv.coe_fn_mk]
    have hi0 : i < m₀.length := by simpa [hlen] using hi₁
    have hmod : i % L = i := Nat.mod_eq_of_lt (lt_of_lt_of_le hi0 hle)
    simp only [hmod, hi0, ↓reduceDIte]
    ring

/-- **Perfect One-Time Secrecy of `addStreamCipher` on Chunks of Length `≤ L`**: every unbounded
two-stage one-time adversary restricted to equal-length chunks of length `≤ L` has exact
distinguishing advantage `0`. -/
theorem addStreamCipher_oneTime_advantage_eq_zero {q L : ℕ} [NeZero q] (hL : 0 < L)
    {σ : Type}
    (A : TwoStage Unit (MessagePair (List (ZMod q))) (List (ZMod q)) Bool σ) :
    let valid : List (ZMod q) → List (ZMod q) → Bool :=
      fun m₀ m₁ ↦ decide (m₀.length = m₁.length ∧ m₀.length ≤ L)
    Experiment.advantage
        ((addStreamCipher q L hL).oneTimeExperiment
          (ProbComp.uniform (Fin L → ZMod q)) valid A false)
        ((addStreamCipher q L hL).oneTimeExperiment
          (ProbComp.uniform (Fin L → ZMod q)) valid A true) = 0 := by
  dsimp only
  simp only [Experiment.advantage, Cipher.oneTimeExperiment, eval_lrExperiment,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  have hswap :
      ∀ b : Bool,
        (PMF.uniformOfFintype (Fin L → ZMod q)).bind (fun k ↦
          (ProbComp.eval (A.choose ())).bind fun choice ↦
            if decide (choice.1.msg₀.length = choice.1.msg₁.length ∧ choice.1.msg₀.length ≤ L) =
                true
            then (ProbComp.eval
              ((addStreamCipher q L hL).encrypt k (choice.1.select b))).bind
                fun c ↦ ProbComp.eval (A.guess choice.2 c)
            else PMF.pure false) =
        (ProbComp.eval (A.choose ())).bind fun choice ↦
          if decide (choice.1.msg₀.length = choice.1.msg₁.length ∧ choice.1.msg₀.length ≤ L) =
              true
          then (ProbComp.eval (do
            let k ← ProbComp.uniform (Fin L → ZMod q)
            (addStreamCipher q L hL).encrypt k (choice.1.select b))).bind
              fun c ↦ ProbComp.eval (A.guess choice.2 c)
          else PMF.pure false := by
    intro b
    rw [PMF.bind_comm]
    congr 1 with choice : 1
    by_cases hvalid :
        decide (choice.1.msg₀.length = choice.1.msg₁.length ∧ choice.1.msg₀.length ≤ L) = true
    · simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
    · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  rw [hswap false, hswap true]
  have heq :
      (ProbComp.eval (A.choose ())).bind (fun choice ↦
        if decide (choice.1.msg₀.length = choice.1.msg₁.length ∧ choice.1.msg₀.length ≤ L) = true
        then (ProbComp.eval (do
          let k ← ProbComp.uniform (Fin L → ZMod q)
          (addStreamCipher q L hL).encrypt k (choice.1.select false))).bind
            fun c ↦ ProbComp.eval (A.guess choice.2 c)
        else PMF.pure false) =
      (ProbComp.eval (A.choose ())).bind (fun choice ↦
        if decide (choice.1.msg₀.length = choice.1.msg₁.length ∧ choice.1.msg₀.length ≤ L) = true
        then (ProbComp.eval (do
          let k ← ProbComp.uniform (Fin L → ZMod q)
          (addStreamCipher q L hL).encrypt k (choice.1.select true))).bind
            fun c ↦ ProbComp.eval (A.guess choice.2 c)
        else PMF.pure false) := by
    congr 1 with choice : 1
    split_ifs with hvalid
    · have ⟨hlen, hle⟩ := of_decide_eq_true hvalid
      simp only [MessagePair.select_false, MessagePair.select_true]
      rw [eval_addStreamCipher_uniform_eq hL hlen hle]
    · rfl
  rw [heq, Game.advantage_self]

/-! ### Concrete Paillier + Stream-Cipher HHE-FL Instantiation -/

/-- Concrete `HHEFedAvgScheme q` pairing `addStreamCipher q L hL` with Paillier encryption
(`Cslib.Crypto.paillierEncrypt`, `paillierDecrypt`) over `ZMod q` (valid for any `q` with
`gcd(q, φ(q)) = 1`, including `pastaModulus = 65537`). HESD homomorphically subtracts the
Paillier-encrypted keystream from the symmetric ciphertext in `(ZMod (q ^ 2))ˣ` without `HE_sk`.
-/
noncomputable def paillierStreamHHE (q L : ℕ) [NeZero q] (hL : 0 < L) : HHEFedAvgScheme q where
  PK := ℕ
  SK := ℕ
  EvalKey := ℕ
  SKSym := Fin L → ZMod q
  KeyCT := List (ZMod (q ^ 2))ˣ
  SymCT := List (ZMod q)
  HECT := List (ZMod (q ^ 2))ˣ
  keyGen := pure (q, q.totient, q)
  sampleSymKey := ProbComp.uniform (Fin L → ZMod q)
  symCipher := addStreamCipher q L hL
  encryptKey _ k := (List.ofFn k).mapM (paillierEncrypt q)
  decryptKey t skHE :=
    if h : skHE.length = L then
      some (fun i : Fin L ↦ paillierDecrypt q t (skHE[i.val]'(by omega)))
    else
      none
  hesd _ skHE symCT :=
    pure (symCT.mapIdx fun i c ↦ oneAddPowHom q (.ofAdd c) * (skHE.getD (i % L) 1)⁻¹)
  decryptChunk t heCT := some (heCT.map (paillierDecrypt q t))
  homAdd _ c₁ c₂ := List.zipWith (· * ·) c₁ c₂
  homScalarMul _ n c := c.map (fun u ↦ u ^ n)

private theorem paillierStreamHHE_keyGen_eq {q L : ℕ} [NeZero q] (hL : 0 < L)
    {keys : (paillierStreamHHE q L hL).PK × (paillierStreamHHE q L hL).SK ×
      (paillierStreamHHE q L hL).EvalKey}
    (hkeys : keys ∈ (ProbComp.eval (paillierStreamHHE q L hL).keyGen).support) :
    keys = (q, q.totient, q) :=
  (PMF.mem_support_pure_iff (a := (q, q.totient, q)) (a' := keys)).mp hkeys

/-- **Unconditional Correctness of `paillierStreamHHE`**: for every modulus `q` with
`gcd(q, φ(q)) = 1` and every chunk size `L > 0`, `paillierStreamHHE q L hL` satisfies every
condition of `HHEFedAvgScheme.Correct`. -/
theorem paillierStreamHHE_correct {q L : ℕ} [NeZero q] (hcop : q.Coprime q.totient) (hL : 0 < L) :
    (paillierStreamHHE q L hL).Correct where
  keyEnc_correct := by
    intro keys hkeys skSym c hc
    obtain rfl := paillierStreamHHE_keyGen_eq hL hkeys
    dsimp only [paillierStreamHHE] at skSym c hc ⊢
    have hrel := (ProbComp.mem_support_mapM_iff (paillierEncrypt q) (List.ofFn skSym) c).mp hc
    have hlen : c.length = L := by simpa using hrel.length_eq.symm
    simp only [hlen, ↓reduceDIte]
    congr 1
    funext i
    have hi := (List.forall₂_iff_get.mp hrel).2 i.val (by simp) (by omega)
    exact paillierDecrypt_of_mem_support hcop (by simpa using hi)
  sym_correct := addStreamCipher_correct q L hL
  hesd_correct := by
    intro keys hkeys skSym skHE hskHE chunk symCT hsymCT heCT hheCT
    obtain rfl := paillierStreamHHE_keyGen_eq hL hkeys
    have hsymEq : symCT = chunk.mapIdx fun i x ↦ x + skSym ⟨i % L, Nat.mod_lt i hL⟩ :=
      (PMF.mem_support_pure_iff _ symCT).mp hsymCT
    have hheEq : heCT = symCT.mapIdx fun i c ↦
        oneAddPowHom q (.ofAdd c) * (skHE.getD (i % L) 1)⁻¹ :=
      (PMF.mem_support_pure_iff _ heCT).mp hheCT
    subst hsymEq
    subst hheEq
    dsimp only [paillierStreamHHE] at skSym skHE hskHE ⊢
    congr 1
    have hrel := (ProbComp.mem_support_mapM_iff (paillierEncrypt q) (List.ofFn skSym) skHE).mp
      hskHE
    have hlen : skHE.length = L := by simpa using hrel.length_eq.symm
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [paillierDecrypt_oneAddPowHom_mul_inv hcop]
      have hlt : i % L < skHE.length := by
        rw [hlen]
        exact Nat.mod_lt i hL
      have hgetD : skHE.getD (i % L) 1 = skHE[i % L]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hgetD]
      have hmem := (List.forall₂_iff_get.mp hrel).2 (i % L) (by simp [Nat.mod_lt i hL]) hlt
      have hdec : paillierDecrypt q q.totient (skHE[i % L]'hlt) =
          skSym ⟨i % L, Nat.mod_lt i hL⟩ :=
        paillierDecrypt_of_mem_support hcop (by simpa using hmem)
      rw [hdec, add_sub_cancel_right]
  homAdd_correct := by
    intro keys hkeys c₁ c₂ v₁ v₂ h₁ h₂ _
    obtain rfl := paillierStreamHHE_keyGen_eq hL hkeys
    dsimp only [paillierStreamHHE] at c₁ c₂ h₁ h₂ ⊢
    simp only [Option.some.injEq] at h₁ h₂ ⊢
    subst h₁
    subst h₂
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_zipWith]
      exact paillierDecrypt_mul_any hcop _ _
  homScalarMul_correct := by
    intro keys hkeys n c v h
    obtain rfl := paillierStreamHHE_keyGen_eq hL hkeys
    dsimp only [paillierStreamHHE] at c h ⊢
    simp only [Option.some.injEq] at h ⊢
    subst h
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map]
      exact paillierDecrypt_pow_any hcop _ n

/-- Concrete instantiation at the paper's exact Fermat prime modulus `pastaModulus = 65537`
(`main.tex:420, 443`) with chunk size `L > 0`. -/
theorem paillierStreamHHE_pastaModulus_correct {L : ℕ} (hL : 0 < L) :
    (paillierStreamHHE pastaModulus L hL).Correct :=
  paillierStreamHHE_correct pastaModulus_coprime_totient hL

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Helper: every `ProbComp α` has nonempty evaluation support (`PMF.support_nonempty`). -/
private theorem probComp_support_nonempty {α : Type} (p : ProbComp α) :
    ∃ a : α, a ∈ (ProbComp.eval p).support :=
  PMF.support_nonempty (ProbComp.eval p)

/-- Concrete non-degenerate weight profile for 4 clients with 8 parameters in `[-5, 5]` (both
positive and negative fractional weights), used for Table 1 non-vacuity verification. -/
noncomputable def sampleClientWeights : Fin 4 → Fin 8 → ℝ
  | ⟨0, _⟩, j => if j.val % 2 = 0 then (3 : ℝ) / 2 else -(5 : ℝ) / 4
  | ⟨1, _⟩, j => if j.val % 2 = 0 then (2 : ℝ) else -(1 : ℝ) / 2
  | ⟨2, _⟩, j => if j.val % 2 = 0 then -(1 : ℝ) else (7 : ℝ) / 2
  | ⟨3, _⟩, j => if j.val % 2 = 0 then (5 : ℝ) / 2 else -(3 : ℝ) / 2

/-- Every entry of `sampleClientWeights` lies strictly inside Table 1's clipping interval
`[-5, 5]`. -/
private theorem sampleClientWeights_mem_Icc (k : Fin 4) (j : Fin 8) :
    sampleClientWeights k j ∈ Set.Icc (-5 : ℝ) 5 := by
  fin_cases k <;> dsimp only [sampleClientWeights] <;> split_ifs <;> constructor <;> norm_num

/-- **Unconditional Joint Non-Vacuity Witness for End-to-End HHE-FedAvg on Table 1 Parameters**:
on `paillierStreamHHE pastaModulus 4` (`q = 65537`, `K = 4` clients, `n_k = 63` batches per
client, `α = 5`, `d = 8` parameters across 2 chunks of size 4, concrete non-zero positive and
negative weights `sampleClientWeights`), there exist supported keys, client uploads, and an
aggregated ciphertext satisfying ALL hypotheses of `endToEnd_chosenConfig_error_bound`, yielding
decrypted global weights within `5 / 254` of exact plaintext FedAvg. -/
theorem nonvacuity_chosenConfig_endToEnd :
    let S := paillierStreamHHE pastaModulus 4 (by norm_num)
    ∃ (keys : S.PK × S.SK × S.EvalKey) (aggCT : List S.HECT) (globalWeights : Fin 8 → ℝ),
      keys ∈ (ProbComp.eval S.keyGen).support ∧
      S.alg3DecryptAndDequantize keys.2.1 252 5 aggCT = some (List.ofFn globalWeights) ∧
      ∀ j : Fin 8, |globalWeights j - fedAvg sampleClientWeights (fun _ ↦ 63) j| ≤ 5 / 254 := by
  dsimp only
  let S := paillierStreamHHE pastaModulus 4 (by norm_num)
  have hS : S.Correct := paillierStreamHHE_pastaModulus_correct (by norm_num)
  obtain ⟨keys, hkeys⟩ := probComp_support_nonempty S.keyGen
  let skSyms : Fin 4 → S.SKSym := fun k i ↦ ((k.val + i.val + 1 : ℕ) : ZMod pastaModulus)
  have hexHE : ∀ k : Fin 4, ∃ c, c ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms k))).support :=
    fun k ↦ probComp_support_nonempty _
  choose skHEs hskHEs using hexHE
  have hexSKE : ∀ k : Fin 4, ∃ w,
      w ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms k) 5 4 [List.ofFn (sampleClientWeights k)])).support :=
    fun k ↦ probComp_support_nonempty _
  choose wSKEs hwSKEs using hexSKE
  obtain ⟨aggCT, hagg⟩ := probComp_support_nonempty
    (S.serverAggregate keys.2.2 (List.ofFn fun k : Fin 4 ↦ (skHEs k, wSKEs k, 63)))
  obtain ⟨globalWeights, hdec, herr⟩ := S.endToEnd_chosenConfig_error_bound hS 4 hkeys
    sampleClientWeights sampleClientWeights_mem_Icc skSyms skHEs wSKEs hskHEs hwSKEs hagg
  exact ⟨keys, aggCT, globalWeights, hkeys, hdec, herr⟩

/-- **Unconditional Non-Vacuity Witness for Malicious-Client Break (`main.tex:247`)**:
on `paillierStreamHHE pastaModulus 4` (`q = 65537`), a single malicious client holding `HE_sk`
distinguishes two distinct quantized updates with exact advantage `1`. -/
theorem nonvacuity_maliciousClient_break :
    let S := paillierStreamHHE pastaModulus 4 (by norm_num)
    let m₀ : List (List (ZMod pastaModulus)) := [[1, 2, 3, 4]]
    let m₁ : List (List (ZMod pastaModulus)) := [[5, 6, 7, 8]]
    distAdvantage (S.maliciousClientView m₀) (S.maliciousClientView m₁)
      (S.maliciousClientDistinguisher m₀) = 1 := by
  dsimp only
  refine (paillierStreamHHE pastaModulus 4 (by norm_num)).maliciousClient_break_advantage_eq_one
    (paillierStreamHHE_pastaModulus_correct (by norm_num)) ?_
  intro heq
  have h15 : ((1 : ℕ) : ZMod pastaModulus) = ((5 : ℕ) : ZMod pastaModulus) := by
    simpa using congrArg (fun l ↦ l.flatten.headD 0) heq
  have hval := congrArg ZMod.val h15
  rw [ZMod.val_natCast, ZMod.val_natCast, pastaModulus_eq] at hval
  norm_num at hval

/-- **Unconditional Non-Vacuity Witness for Colluding-Server / Malicious-TPA Break
(`main.tex:241, 247`)**: on `paillierStreamHHE pastaModulus 4` with Table 1 parameters (`K = 4`,
`n_k = 63`, `α = 5`), a server obtaining `HE_sk` distinguishes `sampleClientWeights` from the
negated profile `-sampleClientWeights` with exact advantage `1`. -/
theorem nonvacuity_colludingServer_break :
    let S := paillierStreamHHE pastaModulus 4 (by norm_num)
    let weights₁ : Fin 4 → Fin 8 → ℝ := fun k j ↦ -sampleClientWeights k j
    distAdvantage
        (S.colludingServerView 5 4 sampleClientWeights (fun _ ↦ 63))
        (S.colludingServerView 5 4 weights₁ (fun _ ↦ 63))
        (S.colludingServerDistinguisher 252 5
          (List.ofFn (fedAvg
            (fun k j ↦ dequantize 8 5 (quantize 8 5 (sampleClientWeights k j) : ℝ))
            (fun _ ↦ 63)))) = 1 := by
  dsimp only
  have hsum : ∑ _ : Fin 4, (63 : ℕ) = 252 := by simp
  have hne :
      fedAvg (fun k j ↦ dequantize 8 5 (quantize 8 5 (sampleClientWeights k j) : ℝ))
          (fun _ ↦ 63) ≠
        fedAvg (fun k j ↦ dequantize 8 5 (quantize 8 5 (-sampleClientWeights k j) : ℝ))
          (fun _ ↦ 63) := by
    intro heq
    have h0 := congrFun heq ⟨0, by norm_num⟩
    have herr0 :
        |fedAvg (fun k j ↦ dequantize 8 5 (quantize 8 5 (sampleClientWeights k j) : ℝ))
            (fun _ ↦ 63) ⟨0, by norm_num⟩ -
          fedAvg sampleClientWeights (fun _ ↦ 63) ⟨0, by norm_num⟩| ≤ 5 / 254 :=
      abs_fedAvg_sub_le (by simp) fun k ↦
        abs_dequantize_quantize_chosenConfig_le (sampleClientWeights_mem_Icc k ⟨0, by norm_num⟩)
    have herr1 :
        |fedAvg (fun k j ↦ dequantize 8 5 (quantize 8 5 (-sampleClientWeights k j) : ℝ))
            (fun _ ↦ 63) ⟨0, by norm_num⟩ -
          fedAvg (fun k j ↦ -sampleClientWeights k j) (fun _ ↦ 63) ⟨0, by norm_num⟩| ≤ 5 / 254 :=
      abs_fedAvg_sub_le (by simp) fun k ↦ by
        refine abs_dequantize_quantize_chosenConfig_le ?_
        have hmem := sampleClientWeights_mem_Icc k ⟨0, by norm_num⟩
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hval0 : fedAvg sampleClientWeights (fun _ ↦ 63) ⟨0, by norm_num⟩ = 5 / 4 := by
      rw [fedAvg_eq_div_sum]
      simp [Fin.sum_univ_four, sampleClientWeights]
      norm_num
    have hval1 :
        fedAvg (fun k j ↦ -sampleClientWeights k j) (fun _ ↦ 63) ⟨0, by norm_num⟩ = -(5 / 4) := by
      rw [fedAvg_eq_div_sum]
      simp [Fin.sum_univ_four, sampleClientWeights]
      norm_num
    rw [hval0] at herr0
    rw [hval1, ← h0] at herr1
    have hlo := (abs_le.mp herr0).1
    have hhi := (abs_le.mp herr1).2
    linarith
  have hmain :=
    (paillierStreamHHE pastaModulus 4 (by norm_num)).colludingServer_break_advantage_eq_one
      (paillierStreamHHE_pastaModulus_correct (by norm_num))
      pastaModulus_odd (by norm_num) (α := 5) (by norm_num) 4
      sampleClientWeights (fun k j ↦ -sampleClientWeights k j) (fun _ ↦ 63)
      (by rw [hsum, pastaModulus_eq]; norm_num) hne
  simpa only [hsum] using hmain

end Papers.arxiv_2509_03427
