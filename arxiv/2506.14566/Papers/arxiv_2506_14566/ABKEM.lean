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

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Languages.Probabilistic.Basic
public import Papers.arxiv_2506_14566.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waters CP-ABKEM / CP-ABKEM* Correctness, LSSS Privacy, and DBDH Security

This module establishes the core cryptographic properties of Waters' Ciphertext-Policy
Attribute-Based Key Encapsulation Mechanism (`CP-ABKEM`, Section 3.1, Equations (2)–(11),
`main.tex:68-123`) and the paper's modified `CP-ABKEM*` (Section 4.3, `main.tex:154-163`),
together with its reduction to the Decisional Bilinear Diffie–Hellman (`DBDH`) assumption
(Section 5.1, `main.tex:203-204`).

## Main definitions

* `Papers.arxiv_2506_14566.watersKEM`: upstream `Cslib.Crypto.KEM` instantiation of Waters'
  CP-ABKEM for a fixed policy `msp` and user attribute set `S`.
* `Papers.arxiv_2506_14566.abkemUnauthorizedReal`, `abkemUnauthorizedRandom`,
  `abkemUnauthorizedAdvantage`: fixed-group key-indistinguishability experiments for an
  unauthorized user holding a secret key `sk_S` with `¬ msp.Satisfies S`.
* `Papers.arxiv_2506_14566.abkemToDBDH`: explicit DBDH distinguisher simulating the Waters
  CP-ABKEM master public key, unauthorized secret key `sk_S`, and challenge ciphertext `C_P`
  using the null vector of `msp` at `S`.

## Main results

* `Papers.arxiv_2506_14566.keyDecapWithWitness_keyEncapStar`: exact algebraic correctness of
  Equation (11) under any reconstruction witness satisfying Equation (10).
* `Papers.arxiv_2506_14566.keyDecap_keyEncapStar_eq_some`: decapsulation recovers `some K`
  whenever `msp.Satisfies S`.
* `Papers.arxiv_2506_14566.keyDecap_keyEncapStar_eq_of_satisfies`: decapsulation output is
  independent of which satisfying attribute set `S` or key randomness `r` the user holds.
* `Papers.arxiv_2506_14566.watersKEM_correct`: proves `Cslib.Crypto.KEM.Correct` for
  `watersKEM` whenever `msp.Satisfies S`.
* `Papers.arxiv_2506_14566.shareVector_unauthorized_privacy`: information-theoretic
  secret-sharing privacy of the linear shares `μ` for unauthorized attribute sets.
* `Papers.arxiv_2506_14566.abkem_unauthorized_advantage_le_dbdh`: concrete asymmetric-pairing
  DBDH security reduction bounding unauthorized CP-ABKEM key-distinguishing advantage by
  `dbdhAdvantage + 2 * (1 + n) / q`.
-/

public section

namespace Papers.arxiv_2506_14566

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 3.1 (Equations 10–11): Decapsulation Correctness -/

section Correctness

variable {p : ℕ} {G₁ G₂ GT Attr : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- Linear secret-sharing reconstruction identity for Equation (6) and Equation (10):
if `∑ i ∈ I, d i • M_P[i] = (1, 0, …, 0)`, then `∑ i ∈ I, d i * μ_i = s`. -/
theorem sum_mul_shareVector_eq_secret {n tailDim : ℕ}
    (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr)
    (I : Finset (Fin n)) (d : Fin n → ZMod p) (hrec : msp.HasReconstruction S I d)
    (s : ZMod p) (v : Fin tailDim → ZMod p) :
    ∑ i ∈ I, d i * shareVector msp s v i = s := by
  have h1 :
      ∑ i ∈ I, d i * shareVector msp s v i =
        dotProduct (∑ i ∈ I, d i • msp.matrix i) (Fin.cons s v) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, shareVector_eq_dotProduct]
  rw [h1, hrec.sum_eq_target, LabeledMSP.dotProduct_target, Fin.cons_zero]

/-- **Waters CP-ABKEM / CP-ABKEM* Algebraic Decapsulation Correctness** (Section 3.1,
Equations (2)–(11), `main.tex:75-123`; Section 4.3, `main.tex:157-163`): for every master key pair
`(mpk, msk) = setup params a b`, user key `sk = keyGen params mpk msk S r`, encapsulation
`res = keyEncapStar params mpk msp s v rVec`, and reconstruction witness `(I, d)` satisfying
Equation (10), Equation (11) recovers `res.key = (a * s) • e(g₁, g₂)`. -/
theorem keyDecapWithWitness_keyEncapStar {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b r s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    (S : Finset Attr) (I : Finset (Fin n)) (d : Fin n → ZMod p)
    (hrec : msp.HasReconstruction S I d) :
    let (mpk, msk) := setup params a b
    let sk := keyGen params mpk msk S r
    let res := keyEncapStar params mpk msp s v rVec
    keyDecapWithWitness params msp res.ciphertext sk I d hrec.label_mem = res.key := by
  dsimp only
  refine (keyDecapWithWitness_eq_sub params msp _ _ I d hrec.label_mem).trans ?_
  simp only [keyGen_x₁, keyGen_x₂, keyGen_skAttr, setup_mpk₁, setup_mpk₂, setup_msk,
    keyEncapStar_key, keyEncapStar_ciphertext_z, keyEncapStar_ciphertext_c₁,
    keyEncapStar_ciphertext_c₂]
  have hrecon := sum_mul_shareVector_eq_secret msp S I d hrec s v
  have hx1z :
      params.pair (a • params.g₁ + r • (b • params.g₁)) (s • params.g₂) =
        (a * s) • params.gT + (r * b * s) • params.gT := by
    rw [smul_smul, ← add_smul, params.pair_smul_g₁_smul_g₂, add_mul, add_smul]
  have hw_pair :
      params.pair
        (∑ i ∈ I, d i • (shareVector msp s v i • (b • params.g₁) -
          rVec i • params.hash (msp.label i)))
        (r • params.g₂) =
        (s * b * r) • params.gT -
          ∑ i ∈ I, (d i * rVec i * r) • params.pair (params.hash (msp.label i)) params.g₂ := by
    rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ i ∈ I,
        params.pair
          (d i • (shareVector msp s v i • (b • params.g₁) -
            rVec i • params.hash (msp.label i)))
          (r • params.g₂) =
        (d i * shareVector msp s v i * b * r) • params.gT -
          (d i * rVec i * r) • params.pair (params.hash (msp.label i)) params.g₂ := by
      intro i _
      rw [smul_sub, smul_smul, smul_smul, smul_smul, map_sub, LinearMap.sub_apply,
        params.pair_smul_g₁_smul_g₂, params.pair_smul_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 2
    calc
      ∑ i ∈ I, d i * shareVector msp s v i * b * r
        = (∑ i ∈ I, d i * shareVector msp s v i) * b * r := by
            simp only [← Finset.sum_mul]
      _ = s * b * r := by rw [hrecon]
  have hsk_pair :
      ∑ i : I, params.pair (r • params.hash (msp.label i.1))
          (d i.1 • (rVec i.1 • params.g₂)) =
        ∑ i ∈ I, (d i * rVec i * r) • params.pair (params.hash (msp.label i)) params.g₂ := by
    rw [Finset.sum_coe_sort I (fun i =>
      params.pair (r • params.hash (msp.label i)) (d i • (rVec i • params.g₂)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, params.pair_smul_smul]
    congr 1
    ring
  rw [hx1z, hw_pair, hsk_pair, sub_add_cancel]
  have hbrs : (r * b * s : ZMod p) = s * b * r := by ring
  rw [hbrs, add_sub_cancel_right, smul_smul, mul_comm a s]

/-- **Full `KeyDecap` Correctness for `CP-ABKEM*`**: whenever `msp.Satisfies S`, `keyDecap`
recovers `some res.key` (Section 3.1, `main.tex:114-123`; Section 4.3, `main.tex:157-163`). -/
theorem keyDecap_keyEncapStar_eq_some {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b r s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    {S : Finset Attr} (hS : msp.Satisfies S) :
    let (mpk, msk) := setup params a b
    let sk := keyGen params mpk msk S r
    let res := keyEncapStar params mpk msp s v rVec
    keyDecap params msp res.ciphertext sk = some res.key := by
  dsimp only
  obtain ⟨I, d, hrec, hdecap⟩ :=
    keyDecap_exists_witness_of_satisfies params msp
      (keyEncapStar params (setup params a b).1 msp s v rVec).ciphertext
      (keyGen params (setup params a b).1 (setup params a b).2 S r) hS
  rw [hdecap]
  congr 1
  exact keyDecapWithWitness_keyEncapStar params msp a b r s v rVec S I d hrec

/-- **Full `KeyDecap` Correctness for original `CP-ABKEM`**: whenever `msp.Satisfies S`,
`keyDecap` recovers `some res.key` (Section 3.1, `main.tex:96-123`). -/
theorem keyDecap_keyEncap_eq_some {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b r s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    {S : Finset Attr} (hS : msp.Satisfies S) :
    let (mpk, msk) := setup params a b
    let sk := keyGen params mpk msk S r
    let res := keyEncap params mpk msp s v rVec
    keyDecap params msp res.ciphertext sk = some res.key :=
  keyDecap_keyEncapStar_eq_some params msp a b r s v rVec hS

/-- **Identity- and Attribute-Set Independence of Decapsulation** (foundation of Section 5.3
anonymity, `main.tex:218`): any two authorized users holding attribute sets `S₁, S₂` that both
satisfy `msp` (with arbitrary independent secret-key randomness `r₁, r₂`) decapsulate an honest
ciphertext to the exact same key `K`. -/
theorem keyDecap_keyEncapStar_eq_of_satisfies {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b r₁ r₂ s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    {S₁ S₂ : Finset Attr} (hS₁ : msp.Satisfies S₁) (hS₂ : msp.Satisfies S₂) :
    let (mpk, msk) := setup params a b
    let sk₁ := keyGen params mpk msk S₁ r₁
    let sk₂ := keyGen params mpk msk S₂ r₂
    let res := keyEncapStar params mpk msp s v rVec
    keyDecap params msp res.ciphertext sk₁ = keyDecap params msp res.ciphertext sk₂ := by
  have h1 := keyDecap_keyEncapStar_eq_some params msp a b r₁ s v rVec hS₁
  have h2 := keyDecap_keyEncapStar_eq_some params msp a b r₂ s v rVec hS₂
  exact h1.trans h2.symm

end Correctness

/-! ### Upstream `Cslib.Crypto.KEM` Instantiation -/

section KEMInstantiation

variable {p : ℕ} [NeZero p] {G₁ G₂ GT Attr : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- Instantiation of Waters' CP-ABKEM as a typed `Cslib.Crypto.KEM` for a fixed pairing setup,
access policy `msp`, and user attribute set `S`. -/
@[expose] noncomputable def watersKEM {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr) :
    KEM (MasterPublicKey G₁ GT) (UserSecretKey G₁ G₂ Attr) (Ciphertext G₁ G₂ n) GT where
  keyGen := do
    let a ← $ᵗ ZMod p
    let b ← $ᵗ ZMod p
    let r ← $ᵗ ZMod p
    let (mpk, msk) := setup params a b
    return (mpk, keyGen params mpk msk S r)
  encaps mpk := do
    let s ← $ᵗ ZMod p
    let v ← $ᵗ (Fin tailDim → ZMod p)
    let rVec ← $ᵗ (Fin n → ZMod p)
    let res := keyEncap params mpk msp s v rVec
    return (res.ciphertext, res.key)
  decaps sk ct := keyDecap params msp ct sk

/-- For every attribute set `S` satisfying `msp`, `watersKEM params msp S` satisfies the
canonical upstream `Cslib.Crypto.KEM.Correct` predicate. -/
theorem watersKEM_correct {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) {S : Finset Attr} (hS : msp.Satisfies S) :
    (watersKEM params msp S).Correct := by
  intro keys hkeys ck hck
  simp only [watersKEM, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hck
  rcases hkeys with ⟨a, _, b, _, r, _, rfl⟩
  rcases hck with ⟨s, _, v, _, rVec, _, rfl⟩
  exact keyDecap_keyEncap_eq_some params msp a b r s v rVec hS

/-- For every unauthorized attribute set `S` (`¬ msp.Satisfies S`), `watersKEM params msp S`
rejects every ciphertext with `none` (`⊥`). -/
theorem watersKEM_rejects_unauthorized {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) {S : Finset Attr} (hS : ¬ msp.Satisfies S)
    {keys : MasterPublicKey G₁ GT × UserSecretKey G₁ G₂ Attr}
    (hkeys : keys ∈ (ProbComp.eval (watersKEM params msp S).keyGen).support)
    (ct : Ciphertext G₁ G₂ n) :
    (watersKEM params msp S).decaps keys.2 ct = none := by
  simp only [watersKEM, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨a, _, b, _, r, _, rfl⟩
  exact keyDecap_eq_none_of_not_satisfies params msp ct _ hS

end KEMInstantiation

/-! ### Information-Theoretic LSSS Share Privacy for Unauthorized Attributes -/

section SharePrivacy

/-- **Linear Secret-Sharing Privacy for Unauthorized Attribute Sets** (Section 3.1,
Equation (6), `main.tex:98`): when `¬ msp.Satisfies S` and the auxiliary vector
`v : Fin tailDim → ZMod p` is drawn uniformly at random, the distribution of shares
`{μ_i | label_P[i] ∈ S}` is completely independent of the encapsulated secret `s`. -/
theorem shareVector_unauthorized_privacy {p n tailDim : ℕ} [Fact p.Prime] {Attr : Type*}
    (msp : LabeledMSP p Attr n tailDim) {S : Finset Attr} (hS : ¬ msp.Satisfies S)
    (s₀ s₁ : ZMod p) :
    (PMF.uniformOfFintype (Fin tailDim → ZMod p)).map
        (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₀ v i.1) =
      (PMF.uniformOfFintype (Fin tailDim → ZMod p)).map
        (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₁ v i.1) := by
  obtain ⟨u, hu0, hunull⟩ := msp.exists_nullVector_of_not_satisfies hS
  let δ : Fin tailDim → ZMod p := fun j => -((s₁ - s₀) * u j.succ)
  have heq : ∀ v : Fin tailDim → ZMod p,
      (fun i : { i : Fin n // msp.label i ∈ S } => shareVector msp s₀ (v + δ) i.1) =
      (fun i : { i : Fin n // msp.label i ∈ S } => shareVector msp s₁ v i.1) := by
    intro v
    ext ⟨i, hi⟩
    have hcons :
        Fin.cons s₀ (v + δ) = Fin.cons s₁ v - (s₁ - s₀) • u := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [hu0]
      · simp [δ, sub_eq_add_neg]
    have hdot :
        dotProduct (msp.matrix i) (Fin.cons s₀ (v + δ)) =
          dotProduct (msp.matrix i) (Fin.cons s₁ v) := by
      rw [hcons, dotProduct_sub, dotProduct_smul, hunull i hi, smul_zero, sub_zero]
    exact hdot
  calc
    (PMF.uniformOfFintype (Fin tailDim → ZMod p)).map
        (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₀ v i.1)
      = ((PMF.uniformOfFintype (Fin tailDim → ZMod p)).map (Equiv.addRight δ)).map
          (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₀ v i.1) := by
            rw [PMF.uniformOfFintype_map_equiv]
    _ = (PMF.uniformOfFintype (Fin tailDim → ZMod p)).map
          (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₀ (v + δ) i.1) := by
            rw [PMF.map_comp]
            rfl
    _ = (PMF.uniformOfFintype (Fin tailDim → ZMod p)).map
          (fun v (i : { i : Fin n // msp.label i ∈ S }) => shareVector msp s₁ v i.1) := by
            congr 1
            funext v
            exact heq v

end SharePrivacy

/-! ### Reusable Bad-Event Coupling Lemma for Game-Hopping Reductions -/

section BadEventCoupling

/-- **Bad-Event Game-Coupling Lemma**: if `e : Ω ≃ Ω` is a bijection on a finite sample space
and two games `f₁, f₂ : Ω → Game` satisfy `f₁ (e ω) = f₂ ω` whenever `good ω` holds, then the
distinguishing advantage between `(uniformOfFintype Ω).bind f₁` and
`(uniformOfFintype Ω).bind f₂` is at most the probability of `¬ good ω` under uniform `Ω`. -/
theorem advantage_uniformBind_le_of_eq_on_good {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (e : Ω ≃ Ω) (good : Ω → Prop) [DecidablePred good] (f₁ f₂ : Ω → Game)
    (heq : ∀ ω, good ω → f₁ (e ω) = f₂ ω) :
    Game.advantage ((PMF.uniformOfFintype Ω).bind f₁) ((PMF.uniformOfFintype Ω).bind f₂) ≤
      ((Finset.univ.filter fun ω => ¬ good ω).card : ℝ≥0) / (Fintype.card Ω : ℝ≥0) := by
  have h1 : (PMF.uniformOfFintype Ω).bind f₁ = (PMF.uniformOfFintype Ω).bind (fun ω => f₁ (e ω)) :=
    (Cslib.Probability.PMF.uniformOfFintype_bind_equiv e f₁).symm
  rw [h1]
  have hbound : ∀ g₁ g₂ : Ω → Game, (∀ ω, good ω → g₁ ω = g₂ ω) →
      ((PMF.uniformOfFintype Ω).bind g₁) true ≤
        ((PMF.uniformOfFintype Ω).bind g₂) true +
          (((Finset.univ.filter fun ω => ¬ good ω).card : ℝ≥0∞) *
            (Fintype.card Ω : ℝ≥0∞)⁻¹) := by
    intro g₁ g₂ hg
    rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
    have hsplit : ∀ ω : Ω,
        (PMF.uniformOfFintype Ω ω) * g₁ ω true ≤
          (PMF.uniformOfFintype Ω ω) * g₂ ω true +
            if ¬ good ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
      intro ω
      by_cases hgood : good ω
      · simp [hgood, hg ω hgood]
      · simp only [hgood, not_false_eq_true, ↓reduceIte, PMF.uniformOfFintype_apply]
        have hle1 : g₁ ω true ≤ 1 := PMF.coe_le_one (g₁ ω) true
        calc
          (Fintype.card Ω : ℝ≥0∞)⁻¹ * g₁ ω true
            ≤ (Fintype.card Ω : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 zero_le
          _ = (Fintype.card Ω : ℝ≥0∞)⁻¹ := mul_one _
          _ ≤ (Fintype.card Ω : ℝ≥0∞)⁻¹ * g₂ ω true + (Fintype.card Ω : ℝ≥0∞)⁻¹ := le_add_self
    calc
      ∑ ω : Ω, (PMF.uniformOfFintype Ω ω) * g₁ ω true
        ≤ ∑ ω : Ω, ((PMF.uniformOfFintype Ω ω) * g₂ ω true +
            if ¬ good ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) :=
          Finset.sum_le_sum fun ω _ => hsplit ω
      _ = (∑ ω : Ω, (PMF.uniformOfFintype Ω ω) * g₂ ω true) +
            ∑ ω : Ω, (if ¬ good ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) :=
          Finset.sum_add_distrib
      _ = (∑ ω : Ω, (PMF.uniformOfFintype Ω ω) * g₂ ω true) +
            ((Finset.univ.filter fun ω => ¬ good ω).card : ℝ≥0∞) *
              (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h12 := hbound (fun ω => f₁ (e ω)) f₂ heq
  have h21 := hbound f₂ (fun ω => f₁ (e ω)) (fun ω h => (heq ω h).symm)
  set err : ℝ≥0 := ((Finset.univ.filter fun ω => ¬ good ω).card : ℝ≥0) / (Fintype.card Ω : ℝ≥0)
  have herr_coe :
      (err : ℝ≥0∞) =
        ((Finset.univ.filter fun ω => ¬ good ω).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    have hcard : (Fintype.card Ω : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [err, div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hcard]
  have htoReal : ∀ g₁ g₂ : Game,
      g₁ true ≤ g₂ true + (err : ℝ≥0∞) →
        (g₁.succProbability : ℝ) ≤ (g₂.succProbability : ℝ) + (err : ℝ) := by
    intro g₁ g₂ hle
    have hfin : g₂ true + (err : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top g₂ true, ENNReal.coe_ne_top⟩
    have hr := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_add (PMF.apply_ne_top g₂ true) ENNReal.coe_ne_top,
      ENNReal.coe_toReal] at hr
    simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hr
  rw [← NNReal.coe_le_coe, Game.coe_advantage, abs_le]
  have hA := htoReal _ _ (herr_coe ▸ h12)
  have hB := htoReal _ _ (herr_coe ▸ h21)
  constructor <;> linarith

end BadEventCoupling

/-! ### Section 5.1 (`main.tex:204`): Asymmetric-Pairing DBDH Security of Waters CP-ABKEM -/

section DBDHSecurity

variable {G₀ G₁ GT Attr : Type}
  [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  (q : ℕ) [Fact q.Prime]
  [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
  (pair : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT) (g₀ : G₀) (g₁ : G₁)
  (hpair_ne : pair g₀ g₁ ≠ 0)

/-- Build `BilinearPairingParams` for a fixed pairing and attribute hash exponents
`hExp : Attr → ZMod q` (setting `H attr = hExp attr • g₀`). -/
@[expose] def paramsOfHashExp (hExp : Attr → ZMod q) :
    BilinearPairingParams q G₀ G₁ GT Attr where
  pair := pair
  g₁ := g₀
  g₂ := g₁
  hash attr := hExp attr • g₀
  pair_generators_ne_zero := hpair_ne

/-- Real-world key-indistinguishability experiment for Waters' CP-ABKEM against an adversary
given the attribute hash `H`, master public key `mpk`, an unauthorized user secret key `sk_S`,
a challenge ciphertext `C_P`, and the real encapsulated key `K = (a * s) • g_T`
(Section 5.1, `main.tex:204`). -/
@[expose] noncomputable def abkemUnauthorizedReal [Fintype Attr] [DecidableEq Attr]
    {n tailDim : ℕ} (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let hExp ← $ᵗ (Attr → ZMod q)
  let r ← $ᵗ ZMod q
  let s ← $ᵗ ZMod q
  let v ← $ᵗ (Fin tailDim → ZMod q)
  let rVec ← $ᵗ (Fin n → ZMod q)
  let params := paramsOfHashExp q pair g₀ g₁ hpair_ne hExp
  let (mpk, msk) := setup params a b
  let sk := keyGen params mpk msk S r
  let res := keyEncapStar params mpk msp s v rVec
  D params.hash mpk sk res.ciphertext res.key

/-- Random-world key-indistinguishability experiment for Waters' CP-ABKEM: identical to
`abkemUnauthorizedReal` except the challenge key is an independent uniform element `d • g_T`
of `GT`. -/
@[expose] noncomputable def abkemUnauthorizedRandom [Fintype Attr] [DecidableEq Attr]
    {n tailDim : ℕ} (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let hExp ← $ᵗ (Attr → ZMod q)
  let r ← $ᵗ ZMod q
  let s ← $ᵗ ZMod q
  let v ← $ᵗ (Fin tailDim → ZMod q)
  let rVec ← $ᵗ (Fin n → ZMod q)
  let d ← $ᵗ ZMod q
  let params := paramsOfHashExp q pair g₀ g₁ hpair_ne hExp
  let (mpk, msk) := setup params a b
  let sk := keyGen params mpk msk S r
  let res := keyEncapStar params mpk msp s v rVec
  D params.hash mpk sk res.ciphertext (d • params.gT)

/-- Distinguishing advantage of an unauthorized adversary in Waters' CP-ABKEM. -/
@[expose] noncomputable def abkemUnauthorizedAdvantage [Fintype Attr] [DecidableEq Attr]
    {n tailDim : ℕ} (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage
    (abkemUnauthorizedReal q pair g₀ g₁ hpair_ne msp S D)
    (abkemUnauthorizedRandom q pair g₀ g₁ hpair_ne msp S D)

/-- **Explicit DBDH Reduction for Unauthorized Waters CP-ABKEM**: given a null vector `u` for
the unauthorized attribute set `S` (`u 0 = 1` and `M_P[i] · u = 0` for all `label_P[i] ∈ S`)
and a DBDH tuple `(u₀, u₁, v₀, w₁, T) = (α • g₀, α • g₁, β • g₀, γ • g₁, T)`, embeds
`a = α * β`, `b = β`, `s = γ`, programs `H(attr) = hExp attr • g₀` for `attr ∈ S` and
`H(attr) = hExp attr • v₀` for `attr ∉ S`, simulates `sk_S` with implicit `r = -α + r'`, and
simulates `C_P` using `u` without knowing `α, β, γ`. -/
@[expose] noncomputable def abkemToDBDH [Fintype Attr] [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (u : Fin (tailDim + 1) → ZMod q)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool) :
    G₀ → G₁ → G₀ → G₁ → GT → ProbComp Bool :=
  fun u₀ u₁ v₀ w₁ T => do
    let hExp ← $ᵗ (Attr → ZMod q)
    let r' ← $ᵗ ZMod q
    let vTilde ← $ᵗ (Fin tailDim → ZMod q)
    let rTilde ← $ᵗ (Fin n → ZMod q)
    let H : Attr → G₀ := fun attr => if attr ∈ S then hExp attr • g₀ else hExp attr • v₀
    let mpk : MasterPublicKey G₀ GT := ⟨v₀, pair v₀ u₁⟩
    let sk : UserSecretKey G₀ G₁ Attr :=
      { attrs := S
        x₁ := r' • v₀
        x₂ := -u₁ + r' • g₁
        skAttr := fun attr _ => hExp attr • (-u₀ + r' • g₀) }
    let ct : Ciphertext G₀ G₁ n :=
      { z := w₁
        c₁ := fun i =>
          if msp.label i ∈ S then
            dotProduct (msp.matrix i) (Fin.cons 0 vTilde) • v₀ - rTilde i • H (msp.label i)
          else
            (dotProduct (msp.matrix i) (Fin.cons 0 vTilde) -
              rTilde i * hExp (msp.label i)) • v₀
        c₂ := fun i =>
          if msp.label i ∈ S then
            rTilde i • g₁
          else
            ((hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u) • w₁ + rTilde i • g₁ }
    D H mpk sk ct T

/-- Pointwise algebraic identity verifying that on the good event (`β ≠ 0` and
`hExp (label[i]) ≠ 0` for all `label[i] ∉ S`), the DBDH simulator reproduces the exact
`H`, `mpk`, `sk_S`, and `C_P` of Waters' CP-ABKEM under shifted randomness. -/
private theorem abkemToDBDH_sim_eq [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (u : Fin (tailDim + 1) → ZMod q) (hu0 : u 0 = 1)
    (hunull : ∀ i : Fin n, msp.label i ∈ S → dotProduct (msp.matrix i) u = 0)
    (α β γ r' : ZMod q) (hExp : Attr → ZMod q)
    (vTilde : Fin tailDim → ZMod q) (rTilde : Fin n → ZMod q)
    (hgood : ∀ i : Fin n, msp.label i ∉ S → hExp (msp.label i) ≠ 0) :
    let hExp' : Attr → ZMod q := fun attr => if attr ∈ S then hExp attr else hExp attr * β
    let params := paramsOfHashExp q pair g₀ g₁ hpair_ne hExp'
    let (mpk, msk) := setup params (α * β) β
    let r := -α + r'
    let v : Fin tailDim → ZMod q := fun j => γ * u j.succ + vTilde j
    let rVec : Fin n → ZMod q := fun i =>
      if msp.label i ∈ S then rTilde i
      else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ + rTilde i
    let sk := keyGen params mpk msk S r
    let res := keyEncapStar params mpk msp γ v rVec
    (fun attr => if attr ∈ S then hExp attr • g₀ else hExp attr • (β • g₀)) = params.hash ∧
      (⟨β • g₀, pair (β • g₀) (α • g₁)⟩ : MasterPublicKey G₀ GT) = mpk ∧
      (⟨S, r' • (β • g₀), -(α • g₁) + r' • g₁,
        fun attr _ => hExp attr • (-(α • g₀) + r' • g₀)⟩ : UserSecretKey G₀ G₁ Attr) = sk ∧
      (⟨γ • g₁,
        fun i =>
          if msp.label i ∈ S then
            dotProduct (msp.matrix i) (Fin.cons 0 vTilde) • (β • g₀) -
              rTilde i • (if msp.label i ∈ S then hExp (msp.label i) • g₀
                else hExp (msp.label i) • (β • g₀))
          else
            (dotProduct (msp.matrix i) (Fin.cons 0 vTilde) -
              rTilde i * hExp (msp.label i)) • (β • g₀),
        fun i =>
          if msp.label i ∈ S then rTilde i • g₁
          else ((hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u) • (γ • g₁) +
            rTilde i • g₁⟩ : Ciphertext G₀ G₁ n) = res.ciphertext ∧
      ((α * β * γ) • pair g₀ g₁) = res.key := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext attr
    dsimp only [paramsOfHashExp]
    by_cases ha : attr ∈ S <;> simp [ha, smul_smul]
  · ext
    · simp only [setup_mpk₁, paramsOfHashExp]
    · simp only [setup_mpk₂, BilinearPairingParams.gT_eq_pair, paramsOfHashExp]
      rw [LinearMap.map_smul₂, map_smul, smul_smul, mul_comm β α]
  · refine UserSecretKey.ext_of_attrs_eq (keyGen_attrs _ _ _ _ _).symm ?_ ?_ ?_
    · rw [keyGen_x₁, setup_msk, setup_mpk₁]
      dsimp only [paramsOfHashExp]
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    · rw [keyGen_x₂]
      dsimp only [paramsOfHashExp]
      rw [add_smul, neg_smul]
    · intro attr hattr h₂
      dsimp only at hattr
      refine Eq.trans ?_ (keyGen_skAttr _ _ _ _ _ attr hattr).symm
      dsimp only [paramsOfHashExp]
      simp only [hattr, ↓reduceIte]
      rw [smul_add, smul_neg, smul_smul, smul_smul, smul_smul, ← neg_smul, ← add_smul]
      congr 1; ring
  · ext1
    · rw [keyEncapStar_ciphertext_z]
      rfl
    · funext i
      rw [keyEncapStar_ciphertext_c₁, setup_mpk₁]
      dsimp only [paramsOfHashExp]
      have hcons :
          Fin.cons γ (fun j => γ * u j.succ + vTilde j) =
            γ • u + Fin.cons 0 vTilde := by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [hu0]
        · simp
      have hshare :
          shareVector msp γ (fun j => γ * u j.succ + vTilde j) i =
            γ * dotProduct (msp.matrix i) u +
              dotProduct (msp.matrix i) (Fin.cons 0 vTilde) := by
        rw [shareVector_eq_dotProduct, hcons, dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hi : msp.label i ∈ S
      · simp only [hi, ↓reduceIte, hshare, hunull i hi, mul_zero, zero_add]
      · simp only [hi, ↓reduceIte, hshare]
        set m₀ : ZMod q := dotProduct (msp.matrix i) (Fin.cons 0 vTilde)
        set mu : ZMod q := dotProduct (msp.matrix i) u
        set hiVal : ZMod q := hExp (msp.label i)
        have hne : hiVal ≠ 0 := hgood i hi
        have hinv : hiVal⁻¹ * hiVal = 1 := inv_mul_cancel₀ hne
        rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
        congr 1
        have hcancel : hiVal⁻¹ * mu * γ * (hiVal * β) = γ * mu * β := by
          calc
            hiVal⁻¹ * mu * γ * (hiVal * β)
              = (hiVal⁻¹ * hiVal) * (γ * mu * β) := by ring
            _ = γ * mu * β := by rw [hinv, one_mul]
        calc
          (m₀ - rTilde i * hiVal) * β
            = m₀ * β - rTilde i * (hiVal * β) := by ring
          _ = (γ * mu + m₀) * β - (γ * mu * β + rTilde i * (hiVal * β)) := by ring
          _ = (γ * mu + m₀) * β - (hiVal⁻¹ * mu * γ + rTilde i) * (hiVal * β) := by
              rw [← hcancel]; ring
    · funext i
      rw [keyEncapStar_ciphertext_c₂]
      dsimp only [paramsOfHashExp]
      by_cases hi : msp.label i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte, smul_smul, add_smul]
  · rw [keyEncapStar_key_eq, BilinearPairingParams.gT_eq_pair]
    rfl

/-- Upper bound on the probability of the bad event
`β = 0 ∨ ∃ i, label[i] ∉ S ∧ hExp (label[i]) = 0` over uniform
`(α, β, hExp) : ZMod q × ZMod q × (Attr → ZMod q)`. -/
private theorem bad_event_card_div_le [Fintype Attr] [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr) :
    let Ω := ZMod q × ZMod q × (Attr → ZMod q)
    let good : Ω → Prop := fun ω =>
      ω.2.1 ≠ 0 ∧ ∀ i : Fin n, msp.label i ∉ S → ω.2.2 (msp.label i) ≠ 0
    ((Finset.univ.filter fun ω : Ω => ¬ good ω).card : ℝ≥0) / (Fintype.card Ω : ℝ≥0) ≤
      (1 + (n : ℝ≥0)) / (q : ℝ≥0) := by
  classical
  intro Ω good
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hcardΩ : Fintype.card Ω = q * (q * q ^ Fintype.card Attr) := by
    simp [Ω, Fintype.card_prod, ZMod.card]
  have hsub :
      (Finset.univ.filter fun ω : Ω => ¬ good ω) ⊆
        (Finset.univ.filter fun ω : Ω => ω.2.1 = 0) ∪
          Finset.univ.biUnion (fun i : Fin n =>
            Finset.univ.filter fun ω : Ω => ω.2.2 (msp.label i) = 0) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, not_and, not_forall,
      Classical.not_not] at hω
    by_cases hβ : ω.2.1 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)
    · obtain ⟨i, _, hi0⟩ := hω hβ
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩)
  have hcard_β :
      (Finset.univ.filter fun ω : Ω => ω.2.1 = 0).card = q * q ^ Fintype.card Attr := by
    let e : { ω : Ω // ω.2.1 = 0 } ≃ ZMod q × (Attr → ZMod q) :=
      { toFun := fun x => (x.1.1, x.1.2.2)
        invFun := fun y => ⟨(y.1, 0, y.2), rfl⟩
        left_inv := fun ⟨⟨α, β, h⟩, hβ⟩ => by cases hβ; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have hsubEq : Fintype.card (Finset.univ.filter fun ω : Ω => ω.2.1 = 0) =
        Fintype.card { ω : Ω // ω.2.1 = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [hsubEq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card]
  have hcard_i : ∀ i : Fin n,
      (Finset.univ.filter fun ω : Ω => ω.2.2 (msp.label i) = 0).card =
        q * q ^ Fintype.card Attr := by
    intro i
    let a₀ := msp.label i
    let e : { ω : Ω // ω.2.2 a₀ = 0 } ≃
        ZMod q × ZMod q × ({ a : Attr // a ≠ a₀ } → ZMod q) :=
      { toFun := fun x => (x.1.1, x.1.2.1, fun a => x.1.2.2 a.1)
        invFun := fun y =>
          ⟨(y.1, y.2.1, fun a => if h : a = a₀ then 0 else y.2.2 ⟨a, h⟩), by simp⟩
        left_inv := fun ⟨⟨α, β, h⟩, hh⟩ => by
          apply Subtype.ext
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext a
          by_cases ha : a = a₀
          · simp only [ha, ↓reduceDIte]
            exact hh.symm
          · simp [ha]
        right_inv := fun ⟨α, β, f⟩ => by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext ⟨a, ha⟩
          simp [ha] }
    rw [← Fintype.card_coe]
    have hsubEq : Fintype.card (Finset.univ.filter fun ω : Ω => ω.2.2 a₀ = 0) =
        Fintype.card { ω : Ω // ω.2.2 a₀ = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    have hcard_ne : Fintype.card { a : Attr // a ≠ a₀ } = Fintype.card Attr - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hsubEq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, hcard_ne]
    have hpos : 1 ≤ Fintype.card Attr := Fintype.card_pos_iff.mpr ⟨a₀⟩
    have hpow : q * q ^ (Fintype.card Attr - 1) = q ^ Fintype.card Attr := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow]
  have hcard_le :
      (Finset.univ.filter fun ω : Ω => ¬ good ω).card ≤ (1 + n) * (q * q ^ Fintype.card Attr) := by
    calc
      (Finset.univ.filter fun ω : Ω => ¬ good ω).card
        ≤ ((Finset.univ.filter fun ω : Ω => ω.2.1 = 0) ∪
            Finset.univ.biUnion (fun i : Fin n =>
              Finset.univ.filter fun ω : Ω => ω.2.2 (msp.label i) = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun ω : Ω => ω.2.1 = 0).card +
            (Finset.univ.biUnion (fun i : Fin n =>
              Finset.univ.filter fun ω : Ω => ω.2.2 (msp.label i) = 0)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter fun ω : Ω => ω.2.1 = 0).card +
            ∑ i : Fin n, (Finset.univ.filter fun ω : Ω => ω.2.2 (msp.label i) = 0).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = q * q ^ Fintype.card Attr + ∑ _i : Fin n, (q * q ^ Fintype.card Attr) := by
          rw [hcard_β]
          congr 1
          exact Finset.sum_congr rfl fun i _ => hcard_i i
      _ = (1 + n) * (q * q ^ Fintype.card Attr) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hpos_pow : (0 : ℝ≥0) < (q : ℝ≥0) * (q : ℝ≥0) ^ Fintype.card Attr :=
    mul_pos (pos_iff_ne_zero.mpr hq0) (pow_pos (pos_iff_ne_zero.mpr hq0) _)
  have hcard_le' :
      ((Finset.univ.filter fun ω : Ω => ¬ good ω).card : ℝ≥0) ≤
        (1 + (n : ℝ≥0)) * ((q : ℝ≥0) * (q : ℝ≥0) ^ Fintype.card Attr) := by
    exact_mod_cast hcard_le
  rw [hcardΩ, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [div_le_div_iff₀ (mul_pos (pos_iff_ne_zero.mpr hq0) hpos_pow) (pos_iff_ne_zero.mpr hq0)]
  calc
    ((Finset.univ.filter fun ω : Ω => ¬ good ω).card : ℝ≥0) * (q : ℝ≥0)
      ≤ ((1 + (n : ℝ≥0)) * ((q : ℝ≥0) * (q : ℝ≥0) ^ Fintype.card Attr)) * (q : ℝ≥0) :=
        mul_le_mul_of_nonneg_right hcard_le' zero_le
    _ = (1 + (n : ℝ≥0)) * ((q : ℝ≥0) * ((q : ℝ≥0) * (q : ℝ≥0) ^ Fintype.card Attr)) := by ring

/-- Simulated view constructed by `abkemToDBDH` for fixed scalars and randomness. -/
private noncomputable def abkemSimRun [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (u : Fin (tailDim + 1) → ZMod q)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool)
    (α β γ r' : ZMod q) (hExp : Attr → ZMod q)
    (vTilde : Fin tailDim → ZMod q) (rTilde : Fin n → ZMod q) (T : GT) : Game :=
  let H : Attr → G₀ := fun attr => if attr ∈ S then hExp attr • g₀ else hExp attr • (β • g₀)
  let mpk : MasterPublicKey G₀ GT := ⟨β • g₀, pair (β • g₀) (α • g₁)⟩
  let sk : UserSecretKey G₀ G₁ Attr :=
    ⟨S, r' • (β • g₀), -(α • g₁) + r' • g₁,
      fun attr _ => hExp attr • (-(α • g₀) + r' • g₀)⟩
  let ct : Ciphertext G₀ G₁ n :=
    ⟨γ • g₁,
      fun i =>
        if msp.label i ∈ S then
          dotProduct (msp.matrix i) (Fin.cons 0 vTilde) • (β • g₀) -
            rTilde i • H (msp.label i)
        else
          (dotProduct (msp.matrix i) (Fin.cons 0 vTilde) -
            rTilde i * hExp (msp.label i)) • (β • g₀),
      fun i =>
        if msp.label i ∈ S then rTilde i • g₁
        else ((hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u) • (γ • g₁) +
          rTilde i • g₁⟩
  ProbComp.eval (D H mpk sk ct T)

/-- Real-world evaluation for fixed scalars and randomness. -/
private noncomputable def abkemRealRun {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool)
    (a b r s : ZMod q) (hExp : Attr → ZMod q)
    (v : Fin tailDim → ZMod q) (rVec : Fin n → ZMod q) (T : GT) : Game :=
  let params := paramsOfHashExp q pair g₀ g₁ hpair_ne hExp
  let (mpk, msk) := setup params a b
  let sk := keyGen params mpk msk S r
  let res := keyEncapStar params mpk msp s v rVec
  ProbComp.eval (D params.hash mpk sk res.ciphertext T)

private theorem abkemRealRun_eq_simRun [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) (S : Finset Attr)
    (u : Fin (tailDim + 1) → ZMod q) (hu0 : u 0 = 1)
    (hunull : ∀ i : Fin n, msp.label i ∈ S → dotProduct (msp.matrix i) u = 0)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool)
    (α β γ r' : ZMod q) (hExp : Attr → ZMod q)
    (vTilde : Fin tailDim → ZMod q) (rTilde : Fin n → ZMod q)
    (hh : ∀ i : Fin n, msp.label i ∉ S → hExp (msp.label i) ≠ 0) (T : GT) :
    abkemRealRun q pair g₀ g₁ hpair_ne msp S D (α * β) β (-α + r') γ
        (fun attr => if attr ∈ S then hExp attr else hExp attr * β)
        ((fun j => γ * u j.succ) + vTilde)
        ((fun i => if msp.label i ∈ S then 0
          else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ) + rTilde) T =
      abkemSimRun q pair g₀ g₁ msp S u D α β γ r' hExp vTilde rTilde T := by
  obtain ⟨hH, hmpk, hsk, hct, _⟩ :=
    abkemToDBDH_sim_eq q pair g₀ g₁ hpair_ne msp S u hu0 hunull α β γ r' hExp vTilde rTilde hh
  have hrVec_eq :
      ((fun i : Fin n =>
        if msp.label i ∈ S then 0
        else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ) + rTilde) =
      (fun i : Fin n =>
        if msp.label i ∈ S then rTilde i
        else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ + rTilde i) := by
    funext i; by_cases hi : msp.label i ∈ S <;> simp [hi]
  have hv_eq :
      (fun j : Fin tailDim => γ * u j.succ) + vTilde =
        (fun j : Fin tailDim => γ * u j.succ + vTilde j) := rfl
  dsimp only [abkemRealRun, abkemSimRun]
  rw [hv_eq, hrVec_eq]
  exact congrArg ProbComp.eval
    (congr (congr (congr (congr (congrArg D hH.symm) hmpk.symm) hsk.symm) hct.symm) rfl)

/-- **Asymmetric-Pairing DBDH Security Reduction for Waters' CP-ABKEM** (Section 5.1,
`main.tex:204`): for any prime `q`, any bilinear pairing `pair : G₀ × G₁ → GT`, any policy `msp`
with `n` rows, any unauthorized attribute set `S` (`¬ msp.Satisfies S`), and any distinguisher `D`
receiving `(H, mpk, sk_S, C_P, K_cand)`, there exists a null vector `u` of `msp` at `S` such that
`D`'s distinguishing advantage in Waters' CP-ABKEM is bounded by the DBDH advantage of
`abkemToDBDH` plus `2 * (1 + n) / q`. -/
theorem abkem_unauthorized_advantage_le_dbdh [Fintype Attr] [DecidableEq Attr] {n tailDim : ℕ}
    (msp : LabeledMSP q Attr n tailDim) {S : Finset Attr} (hS : ¬ msp.Satisfies S)
    (D : (Attr → G₀) → MasterPublicKey G₀ GT → UserSecretKey G₀ G₁ Attr →
      Ciphertext G₀ G₁ n → GT → ProbComp Bool) :
    ∃ u : Fin (tailDim + 1) → ZMod q,
      abkemUnauthorizedAdvantage q pair g₀ g₁ hpair_ne msp S D ≤
        dbdhAdvantage q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D) +
          2 * (1 + (n : ℝ≥0)) / (q : ℝ≥0) := by
  obtain ⟨u, hu0, hunull⟩ := msp.exists_nullVector_of_not_satisfies hS
  refine ⟨u, ?_⟩
  let Ω := ZMod q × ZMod q × (Attr → ZMod q)
  let good : Ω → Prop := fun ω =>
    ω.2.1 ≠ 0 ∧ ∀ i : Fin n, msp.label i ∉ S → ω.2.2 (msp.label i) ≠ 0
  let e : Ω ≃ Ω :=
    { toFun := fun ⟨α, β, hExp⟩ =>
        if β = 0 then (α, β, hExp)
        else (α * β, β, fun attr => if attr ∈ S then hExp attr else hExp attr * β)
      invFun := fun ⟨a, β, hExp⟩ =>
        if β = 0 then (a, β, hExp)
        else (a * β⁻¹, β, fun attr => if attr ∈ S then hExp attr else hExp attr * β⁻¹)
      left_inv := fun ⟨α, β, hExp⟩ => by
        by_cases hβ : β = 0
        · simp [hβ]
        · simp only [hβ, ↓reduceIte, mul_inv_cancel_right₀ hβ]
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext attr
          by_cases ha : attr ∈ S <;> simp [ha, mul_inv_cancel_right₀ hβ]
      right_inv := fun ⟨a, β, hExp⟩ => by
        by_cases hβ : β = 0
        · simp [hβ]
        · simp only [hβ, ↓reduceIte, inv_mul_cancel_right₀ hβ]
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext attr
          by_cases ha : attr ∈ S <;> simp [ha, inv_mul_cancel_right₀ hβ] }
  let realBody : Ω → Game := fun ⟨a, b, hExp⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
            abkemRealRun q pair g₀ g₁ hpair_ne msp S D a b r s hExp v rVec
              ((a * s) • pair g₀ g₁)
  let simRealBody : Ω → Game := fun ⟨α, β, hExp⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun vTilde =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rTilde =>
            abkemSimRun q pair g₀ g₁ msp S u D α β γ r' hExp vTilde rTilde
              ((α * β * γ) • pair g₀ g₁)
  let randBody : Ω → Game := fun ⟨a, b, hExp⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
            (PMF.uniformOfFintype (ZMod q)).bind fun d =>
              abkemRealRun q pair g₀ g₁ hpair_ne msp S D a b r s hExp v rVec
                (d • pair g₀ g₁)
  let simRandBody : Ω → Game := fun ⟨α, β, hExp⟩ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun vTilde =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rTilde =>
              abkemSimRun q pair g₀ g₁ msp S u D α β γ r' hExp vTilde rTilde
                (d • pair g₀ g₁)
  have hprod3 : ∀ f : Ω → Game,
      (PMF.uniformOfFintype Ω).bind f =
        (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b =>
            (PMF.uniformOfFintype (Attr → ZMod q)).bind fun c => f (a, b, c) := by
    intro f
    change (PMF.uniformOfFintype (ZMod q × (ZMod q × (Attr → ZMod q)))).bind f = _
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext a
    rw [PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
    congr 1; funext b
    rw [PMF.bind_map]
    rfl
  have hreal_eq :
      ProbComp.eval (abkemUnauthorizedReal q pair g₀ g₁ hpair_ne msp S D) =
        (PMF.uniformOfFintype Ω).bind realBody := by
    rw [hprod3]
    simp only [abkemUnauthorizedReal, ProbComp.eval_bind, ProbComp.eval_uniform, realBody,
      abkemRealRun]
    congr 1; funext a; congr 1; funext b; congr 1; funext hExp
    congr 1; funext r; congr 1; funext s; congr 1; funext v; congr 1; funext rVec
    rw [keyEncapStar_key_eq]
    rfl
  have hrand_eq :
      ProbComp.eval (abkemUnauthorizedRandom q pair g₀ g₁ hpair_ne msp S D) =
        (PMF.uniformOfFintype Ω).bind randBody := by
    rw [hprod3]
    simp only [abkemUnauthorizedRandom, ProbComp.eval_bind, ProbComp.eval_uniform, randBody,
      abkemRealRun, paramsOfHashExp, BilinearPairingParams.gT_eq_pair]
  have hdbdh_real_eq :
      ProbComp.eval
          (dbdhRealExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)) =
        (PMF.uniformOfFintype Ω).bind simRealBody := by
    rw [hprod3]
    simp only [eval_dbdhRealExperiment, abkemToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform,
      simRealBody, abkemSimRun]
    congr 1; funext α
    congr 1; funext β
    exact PMF.bind_comm _ _ _
  have hdbdh_rand_eq :
      ProbComp.eval
          (dbdhRandomExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)) =
        (PMF.uniformOfFintype Ω).bind simRandBody := by
    rw [hprod3]
    simp only [eval_dbdhRandomExperiment, abkemToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform,
      simRandBody, abkemSimRun]
    congr 1; funext α
    congr 1; funext β
    calc
      ((PMF.uniformOfFintype (ZMod q)).bind fun γ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun d =>
          (PMF.uniformOfFintype (Attr → ZMod q)).bind fun hExp =>
            (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
              (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun vTilde =>
                (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rTilde =>
                  abkemSimRun q pair g₀ g₁ msp S u D α β γ r' hExp vTilde rTilde
                    (d • pair g₀ g₁))
        = (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            (PMF.uniformOfFintype (Attr → ZMod q)).bind fun hExp =>
              (PMF.uniformOfFintype (ZMod q)).bind fun d =>
                (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
                  (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun vTilde =>
                    (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rTilde =>
                      abkemSimRun q pair g₀ g₁ msp S u D α β γ r' hExp vTilde rTilde
                        (d • pair g₀ g₁) := by
          congr 1; funext γ
          exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  have hgood_real : ∀ ω : Ω, good ω → realBody (e ω) = simRealBody ω := by
    rintro ⟨α, β, hExp⟩ ⟨hβ, hh⟩
    simp only [e, hβ, ↓reduceIte, Equiv.coe_fn_mk, realBody, simRealBody]
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))]
    congr 1; funext γ
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (-α))]
    congr 1; funext r'
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun j : Fin tailDim => γ * u j.succ))]
    congr 1; funext vTilde
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun i : Fin n =>
        if msp.label i ∈ S then 0
        else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ))]
    congr 1; funext rTilde
    exact abkemRealRun_eq_simRun q pair g₀ g₁ hpair_ne msp S u hu0 hunull D α β γ r' hExp
      vTilde rTilde hh ((α * β * γ) • pair g₀ g₁)
  have hgood_rand : ∀ ω : Ω, good ω → randBody (e ω) = simRandBody ω := by
    rintro ⟨α, β, hExp⟩ ⟨hβ, hh⟩
    simp only [e, hβ, ↓reduceIte, Equiv.coe_fn_mk, randBody, simRandBody]
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))]
    congr 1; funext γ
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (-α))]
    have hcomm1 : ∀ f : ZMod q → (Fin tailDim → ZMod q) → (Fin n → ZMod q) → ZMod q → Game,
        ((PMF.uniformOfFintype (ZMod q)).bind fun r' =>
          (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec =>
              (PMF.uniformOfFintype (ZMod q)).bind fun d => f r' v rVec d) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun d =>
          (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
            (PMF.uniformOfFintype (Fin tailDim → ZMod q)).bind fun v =>
              (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun rVec => f r' v rVec d) := by
      intro f
      conv_lhs =>
        arg 2; ext r'
        arg 2; ext v
        rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext r'
        rw [PMF.bind_comm]
      exact PMF.bind_comm _ _ _
    rw [hcomm1]
    congr 1; funext d
    congr 1; funext r'
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun j : Fin tailDim => γ * u j.succ))]
    congr 1; funext vTilde
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun i : Fin n =>
        if msp.label i ∈ S then 0
        else (hExp (msp.label i))⁻¹ * dotProduct (msp.matrix i) u * γ))]
    congr 1; funext rTilde
    exact abkemRealRun_eq_simRun q pair g₀ g₁ hpair_ne msp S u hu0 hunull D α β γ r' hExp
      vTilde rTilde hh (d • pair g₀ g₁)
  have hbad := bad_event_card_div_le q msp S
  have hstep1 :
      Game.advantage
        (ProbComp.eval (abkemUnauthorizedReal q pair g₀ g₁ hpair_ne msp S D))
        (ProbComp.eval
          (dbdhRealExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D))) ≤
        (1 + (n : ℝ≥0)) / (q : ℝ≥0) := by
    rw [hreal_eq, hdbdh_real_eq]
    exact (advantage_uniformBind_le_of_eq_on_good e good realBody simRealBody hgood_real).trans hbad
  have hstep2 :
      Game.advantage
        (ProbComp.eval
          (dbdhRandomExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)))
        (ProbComp.eval (abkemUnauthorizedRandom q pair g₀ g₁ hpair_ne msp S D)) ≤
        (1 + (n : ℝ≥0)) / (q : ℝ≥0) := by
    rw [Game.advantage_comm, hrand_eq, hdbdh_rand_eq]
    exact (advantage_uniformBind_le_of_eq_on_good e good randBody simRandBody hgood_rand).trans hbad
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (abkemUnauthorizedReal q pair g₀ g₁ hpair_ne msp S D))
    (ProbComp.eval
      (dbdhRealExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)))
    (ProbComp.eval (abkemUnauthorizedRandom q pair g₀ g₁ hpair_ne msp S D))
  have htri2 := Game.advantage_triangle
    (ProbComp.eval
      (dbdhRealExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)))
    (ProbComp.eval
      (dbdhRandomExperiment q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D)))
    (ProbComp.eval (abkemUnauthorizedRandom q pair g₀ g₁ hpair_ne msp S D))
  have hsum :
      abkemUnauthorizedAdvantage q pair g₀ g₁ hpair_ne msp S D ≤
        (1 + (n : ℝ≥0)) / (q : ℝ≥0) +
          (dbdhAdvantage q g₀ g₁ (pair g₀ g₁) (abkemToDBDH q pair g₀ g₁ msp S u D) +
            (1 + (n : ℝ≥0)) / (q : ℝ≥0)) :=
    htri1.trans (add_le_add hstep1 (htri2.trans (add_le_add le_rfl hstep2)))
  refine hsum.trans_eq (NNReal.eq ?_)
  push_cast
  ring

end DBDHSecurity

end Papers.arxiv_2506_14566
