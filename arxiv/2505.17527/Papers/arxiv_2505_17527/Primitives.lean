module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptively Secure Distributed
   Broadcast Encryption with Linear-Size Public Parameters", arXiv:2505.17527,
   https://arxiv.org/abs/2505.17527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Cryptographic Primitives: SKE, DBE, Security Models, and Pairwise Independent Hashing

This module formalizes:
* Section 2.1 ("Symmetric Key Encryption" and Definition `def:ske-omi-sec`, `main.tex:280-323`),
  together with a concrete unconditionally OMI-secure One-Time Pad (`otpSKE`).
* Section 3.1 ("Distributed Broadcast Encryption", `main.tex:400-438`).
* Section 3.2 ("Security Model": Semi-Static Security `def:dbe-ss-sec`, Adaptive Security
  `def:dbe-ad-sec`, and Active-Adaptive Security `def:dbe-aa-sec`, `main.tex:440-594`).
* The bridge from `Cslib.Probability.IsPairwiseIndependentHash` to
  `Cslib.Probability.IsTwoUniversal` (needed for the leftover hash lemma in `lem:dbe-ss-g4-g5`),
  together with an explicit affine hash family instantiation.

## Main definitions

* `Papers.arxiv_2505_17527.SKEScheme`, `SKEScheme.Correct`, `OMIAdversary`, `omiGame`,
  `omiAdvantage`, `OMISecure`, and `otpSKE`.
* `Papers.arxiv_2505_17527.DBEScheme`, `DBEScheme.HonestCorrect`, `DBEScheme.ValidKeyCorrect`.
* `Papers.arxiv_2505_17527.SemiStaticAdversary`, `semiStaticGame`, `semiStaticAdvantage`,
  `SemiStaticallySecure`.
* `Papers.arxiv_2505_17527.AdaptiveAdversary`, `adaptiveGame`, `adaptiveAdvantage`,
  `AdaptivelySecure`.
* `Papers.arxiv_2505_17527.ActiveAdaptiveAdversary`, `activeAdaptiveGame`,
  `activeAdaptiveAdvantage`, `ActiveAdaptivelySecure`.
* `Papers.arxiv_2505_17527.PairwiseIndependentHashFamily` and `affineHashFamily`.

## Main results

* `Papers.arxiv_2505_17527.otpSKE_correct` and `otpSKE_omiAdvantage_eq_zero`: correctness and
  perfect one-message indistinguishability of the one-time pad.
* `Papers.arxiv_2505_17527.PairwiseIndependentHashFamily.isTwoUniversal`: every pairwise
  independent hash family is two-universal under the uniform seed distribution.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Finite Independent Product Sampler -/

/-- Sample independent values from a family `f : Fin n → PMF β` without requiring `Fintype β`. -/
@[expose] noncomputable def sampleFin : ∀ {n : ℕ} {β : Type}, (Fin n → PMF β) → PMF (Fin n → β)
  | 0, _, _ => PMF.pure Fin.elim0
  | _ + 1, _, f =>
    (f 0).bind fun x ↦
      (sampleFin (fun i ↦ f i.succ)).map fun rest ↦ Fin.cons x rest

/-- Exact point mass of `sampleFin`: the product of coordinate probabilities. -/
theorem sampleFin_apply : ∀ {n : ℕ} {β : Type} (f : Fin n → PMF β) (g : Fin n → β),
    sampleFin f g = ∏ i : Fin n, f i (g i)
  | 0, _, f, g => by
    have hg : g = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hg
    simp [sampleFin]
  | n + 1, _, f, g => by
    classical
    rw [sampleFin, PMF.bind_apply, Fin.prod_univ_succ]
    have hcons : ∀ x : _, ((sampleFin (fun i : Fin n ↦ f i.succ)).map (Fin.cons x)) g =
        if x = g 0 then sampleFin (fun i : Fin n ↦ f i.succ) (fun i ↦ g i.succ) else 0 := by
      intro x
      rw [PMF.map_apply]
      by_cases hx : x = g 0
      · subst hx
        rw [ite_eq_left rfl, tsum_eq_single (fun i : Fin n ↦ g i.succ)]
        · have heq : g = Fin.cons (g 0) (fun i : Fin n ↦ g i.succ) := by
            funext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [ite_eq_left heq]
        · intro r hr
          rw [ite_eq_right]
          intro hEq
          apply hr
          funext i
          have := congrFun hEq i.succ
          simpa using this.symm
      · rw [ite_eq_right hx]
        refine tsum_eq_zero_iff.mpr fun r ↦ ?_
        rw [ite_eq_right]
        intro hEq
        have := congrFun hEq 0
        exact hx (by simpa using this.symm)
    simp_rw [hcons]
    rw [tsum_eq_single (g 0)]
    · rw [ite_eq_left rfl, sampleFin_apply]
    · intro x hx
      rw [ite_eq_right hx, mul_zero]

/-- `sampleFin` on `Fin 0` is the point mass at `Fin.elim0`. -/
theorem sampleFin_zero {β : Type} (f : Fin 0 → PMF β) :
    sampleFin f = PMF.pure Fin.elim0 :=
  rfl

/-- Support characterization for `sampleFin`. -/
theorem mem_support_sampleFin_iff {n : ℕ} {β : Type} (f : Fin n → PMF β) (g : Fin n → β) :
    g ∈ (sampleFin f).support ↔ ∀ i : Fin n, g i ∈ (f i).support := by
  simp only [PMF.mem_support_iff, sampleFin_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

/-- Mapping coordinatewise commutes with `sampleFin`. -/
theorem sampleFin_map : ∀ {n : ℕ} {α β : Type} (f : Fin n → PMF α) (h : Fin n → α → β),
    (sampleFin f).map (fun g i ↦ h i (g i)) = sampleFin (fun i ↦ (f i).map (h i))
  | 0, _, _, f, h => by
    have hfun : (fun i : Fin 0 ↦ h i (Fin.elim0 i)) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [sampleFin, hfun]
  | n + 1, _, _, f, h => by
    simp only [sampleFin, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    congr 1; funext x
    change PMF.map ((fun g i ↦ h i (g i)) ∘ Fin.cons x) (sampleFin fun i ↦ f i.succ) =
      PMF.map (Fin.cons (h 0 x)) (sampleFin fun i ↦ (f i.succ).map (h i.succ))
    rw [← sampleFin_map (fun i ↦ f i.succ) (fun i ↦ h i.succ), PMF.map_comp]
    congr 1; funext rest; funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

/-- `sampleFin` of uniform distributions equals `PMF.uniformOfFintype (Fin n → α)`. -/
theorem sampleFin_uniformOfFintype {n : ℕ} {α : Type} [Fintype α] [Nonempty α] :
    sampleFin (fun _ : Fin n ↦ PMF.uniformOfFintype α) = PMF.uniformOfFintype (Fin n → α) := by
  ext g
  rw [sampleFin_apply]
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]

/-- Updating one coordinate `i` of a `sampleFin` draw with a fresh sample from `f i` preserves
the distribution. -/
theorem sampleFin_bind_update {n : ℕ} {β : Type} (f : Fin n → PMF β) (i : Fin n) :
    (sampleFin f).bind (fun g ↦ (f i).map (fun x ↦ Function.update g i x)) = sampleFin f := by
  classical
  ext h
  rw [PMF.bind_apply, sampleFin_apply]
  have hterm : ∀ g : Fin n → β,
      sampleFin f g * ((f i).map (fun x ↦ Function.update g i x)) h =
        if ∀ j ≠ i, g j = h j then f i (g i) * ∏ j : Fin n, f j (h j) else 0 := by
    intro g
    rw [PMF.map_apply]
    by_cases hagree : ∀ j ≠ i, g j = h j
    · rw [ite_eq_left hagree, tsum_eq_single (h i)]
      · have hupd : h = Function.update g i (h i) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, hagree j hji]
        rw [ite_eq_left hupd, sampleFin_apply]
        have hsplit1 :
            ∏ j : Fin n, f j (g j) = f i (g i) * ∏ j ∈ Finset.univ.erase i, f j (g j) :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ f j (g j)) (Finset.mem_univ i)).symm
        have hsplit2 :
            ∏ j : Fin n, f j (h j) = f i (h i) * ∏ j ∈ Finset.univ.erase i, f j (h j) :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ f j (h j)) (Finset.mem_univ i)).symm
        have hprod_eq : ∏ j ∈ Finset.univ.erase i, f j (g j) =
            ∏ j ∈ Finset.univ.erase i, f j (h j) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hagree j (Finset.ne_of_mem_erase hj)]
        rw [hsplit1, hsplit2, hprod_eq]
        ring
      · intro x hx
        rw [ite_eq_right]
        intro hEq
        exact hx (by simpa using (congrFun hEq i).symm)
    · rw [ite_eq_right hagree]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x ↦ ?_)
      rw [ite_eq_right]
      intro hEq
      apply hagree
      intro j hji
      have := congrFun hEq j
      simp only [Function.update_of_ne hji] at this
      exact this.symm
  simp_rw [hterm]
  let φ : β → (Fin n → β) := fun x ↦ Function.update h i x
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have := congrFun hxy i
    simpa [φ] using this
  have hsupp : ∀ g : Fin n → β, (∀ j ≠ i, g j = h j) ↔ ∃ x, φ x = g := fun g ↦ by
    constructor
    · intro hg
      refine ⟨g i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [φ]
      · simp [φ, Function.update_of_ne hji, hg j hji]
    · rintro ⟨x, rfl⟩ j hji
      simp [φ, Function.update_of_ne hji]
  have htsum : (∑' g : Fin n → β, if ∀ j ≠ i, g j = h j then
      f i (g i) * ∏ j : Fin n, f j (h j) else 0) =
      ∑' x : β, f i x * ∏ j : Fin n, f j (h j) := by
    have hinj := Function.Injective.tsum_eq
      (f := fun g ↦ if ∀ j ≠ i, g j = h j then f i (g i) * ∏ j : Fin n, f j (h j) else 0)
      hφ_inj (fun g hg ↦ by
        rw [Function.mem_support] at hg
        by_cases hagree : ∀ j ≠ i, g j = h j
        · exact (hsupp g).mp hagree
        · exact absurd (ite_eq_right hagree) hg)
    rw [← hinj]
    refine tsum_congr fun x ↦ ?_
    have hcond : ∀ j ≠ i, φ x j = h j := fun j hji ↦ by simp [φ, Function.update_of_ne hji]
    rw [ite_eq_left hcond]
    simp [φ]
  rw [htsum, ENNReal.tsum_mul_right, (f i).tsum_coe, one_mul]

/-- Re-indexing `sampleFin` along any equivalence `e : Fin m ≃ Fin n` preserves the joint
distribution. -/
theorem sampleFin_map_equiv {m n : ℕ} {β : Type} (e : Fin m ≃ Fin n) (f : Fin n → PMF β) :
    (sampleFin f).map (fun g i ↦ g (e i)) = sampleFin (fun i ↦ f (e i)) := by
  classical
  ext h
  rw [PMF.map_apply, sampleFin_apply]
  rw [tsum_eq_single (fun j ↦ h (e.symm j))]
  · rw [ite_eq_left (by funext i; simp), sampleFin_apply]
    exact (Fintype.prod_equiv e (fun i ↦ f (e i) (h i)) (fun j ↦ f j (h (e.symm j)))
      (fun i ↦ by simp)).symm
  · intro g hg
    rw [ite_eq_right]
    intro heq
    apply hg
    funext j
    have := congrFun heq (e.symm j)
    simpa using this.symm

/-- Pointwise mapping across independent `sampleFin` coordinates. -/
theorem sampleFin_map_pointwise : ∀ {n : ℕ} {α β : Type}
    (f : Fin n → PMF α) (φ : Fin n → α → β),
    (sampleFin f).map (fun g i ↦ φ i (g i)) = sampleFin (fun i ↦ (f i).map (φ i))
  | 0, _, _, _, _ => by
    simp only [sampleFin, PMF.pure_map]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, _, _, f, φ => by
    simp only [sampleFin, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
    congr 1; funext x
    rw [← sampleFin_map_pointwise (fun i : Fin n ↦ f i.succ) (fun i ↦ φ i.succ), PMF.map_comp]
    congr 1; funext g; funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Factoring `sampleFin` of an independent two-stage sampler into two sequential `sampleFin` draws.
-/
theorem sampleFin_bind_indep : ∀ {n : ℕ} {α β γ : Type}
    (p : Fin n → PMF α) (q : Fin n → PMF β) (h : Fin n → α → β → γ),
    sampleFin (fun i ↦ (p i).bind fun x ↦ (q i).map fun y ↦ h i x y) =
      (sampleFin p).bind fun xs ↦ (sampleFin q).map fun ys i ↦ h i (xs i) (ys i)
  | 0, _, _, _, _, _, _ => by
    simp only [sampleFin, PMF.pure_bind, PMF.pure_map]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, _, _, _, p, q, h => by
    simp only [sampleFin, PMF.bind_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map,
      Function.comp_def]
    congr 1; funext x
    rw [sampleFin_bind_indep (fun i : Fin n ↦ p i.succ) (fun i : Fin n ↦ q i.succ)
      (fun i ↦ h i.succ)]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm (q 0) (sampleFin (fun i : Fin n ↦ p i.succ))]
    congr 1; funext xs; congr 1; funext y
    congr 1; funext ys; funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- `sampleFin` on `Fin (n + 1)` splits at coordinate `0` via `Fin.cons`. -/
theorem sampleFin_succ_bind {n : ℕ} {β γ : Type} (d : PMF β)
    (f : (Fin (n + 1) → β) → PMF γ) :
    (sampleFin (fun _ : Fin (n + 1) ↦ d)).bind f =
      d.bind fun x ↦ (sampleFin (fun _ : Fin n ↦ d)).bind fun rest ↦ f (Fin.cons x rest) := by
  simp only [sampleFin, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-! ### Section 2.1: Symmetric Key Encryption and One-Message Indistinguishability -/

/-- A symmetric key encryption (SKE) scheme over key space `Key`, message space `Msg`, and
ciphertext space `CT`, consisting of `GenKey`, `Encrypt`, and `Decrypt`, together with an
equal-length challenge admissibility predicate `validChallenge` (`main.tex:282-323`). -/
structure SKEScheme (Key Msg CT : Type) where
  /-- Key generation algorithm `GenKey`. -/
  genKey : PMF Key
  /-- Encryption algorithm `Encrypt(K, M)`. -/
  encrypt : Key → Msg → PMF CT
  /-- Decryption algorithm `Decrypt(K, C) ∈ Msg ∪ {⊥}`. -/
  decrypt : Key → CT → Option Msg
  /-- Challenge pair admissibility predicate (corresponding to `|M₀*| = |M₁*|`). -/
  validChallenge : Msg → Msg → Bool

/-- Correctness of an SKE scheme (`main.tex:297-299`): for all `K` generated by `GenKey`, any
message `M`, and any ciphertext `C` produced by `Encrypt(K, M)`, `Decrypt(K, C) = some M`. -/
@[expose] def SKEScheme.Correct {Key Msg CT : Type} (S : SKEScheme Key Msg CT) : Prop :=
  ∀ k ∈ S.genKey.support, ∀ m : Msg, ∀ c ∈ (S.encrypt k m).support, S.decrypt k c = some m

/-- An adversary against the One-Message Indistinguishability (OMI) experiment of `S`
(`def:ske-omi-sec`, `main.tex:302-323`). -/
structure OMIAdversary {Key Msg CT : Type} (S : SKEScheme Key Msg CT) where
  /-- Internal adversary state kept between the Challenge and Guess phases. -/
  State : Type
  /-- Challenge stage: outputs `(M₀*, M₁*)` and saved state. -/
  choose : PMF ((Msg × Msg) × State)
  /-- Guess stage: receives saved state and challenge ciphertext `CT*`, outputs guess `μ'`. -/
  guess : State → CT → PMF Bool

/-- One-Message Indistinguishability (OMI) security game (`def:ske-omi-sec`, `main.tex:302-323`).
Returns `true` iff `μ = μ'`; an invalid challenge pair `(M₀*, M₁*)` defaults to a fair coin so it
contributes zero guessing advantage. -/
@[expose] noncomputable def omiGame {Key Msg CT : Type} (S : SKEScheme Key Msg CT)
    (A : OMIAdversary S) : Game :=
  S.genKey.bind fun k ↦
  A.choose.bind fun ⟨⟨m₀, m₁⟩, st⟩ ↦
  if S.validChallenge m₀ m₁ then
    (PMF.uniformOfFintype Bool).bind fun μ ↦
    (S.encrypt k (if μ then m₁ else m₀)).bind fun ct ↦
    (A.guess st ct).map fun μ' ↦ (μ == μ')
  else
    PMF.uniformOfFintype Bool

/-- Expansion of `omiGame` as a bind over `S.genKey` and `A.choose`. -/
theorem omiGame_eq_bind {Key Msg CT : Type} (S : SKEScheme Key Msg CT) (A : OMIAdversary S) :
    omiGame S A =
      S.genKey.bind fun k ↦
      A.choose.bind fun ⟨⟨m₀, m₁⟩, st⟩ ↦
      if S.validChallenge m₀ m₁ then
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (S.encrypt k (if μ then m₁ else m₀)).bind fun ct ↦
        (A.guess st ct).map fun μ' ↦ (μ == μ')
      else
        PMF.uniformOfFintype Bool :=
  rfl

/-- OMI advantage `Adv_{SKE, A}^{OMI} = |Pr[μ = μ'] - 1/2|` (`main.tex:318-319`). -/
@[expose] noncomputable def omiAdvantage {Key Msg CT : Type} (S : SKEScheme Key Msg CT)
    (A : OMIAdversary S) : ℝ≥0 :=
  Game.guessingAdvantage (omiGame S A)

/-- Characterization of `omiAdvantage` as `Game.guessingAdvantage` of `omiGame`. -/
theorem omiAdvantage_eq_guessingAdvantage {Key Msg CT : Type} (S : SKEScheme Key Msg CT)
    (A : OMIAdversary S) :
    omiAdvantage S A = Game.guessingAdvantage (omiGame S A) :=
  rfl

/-- Asymptotic OMI security of a family of SKE schemes against a class `Admissible` of adversary
families (`main.tex:320-322`). -/
@[expose] def OMISecure {Key Msg CT : ℕ → Type} (S : ∀ n, SKEScheme (Key n) (Msg n) (CT n))
    (Admissible : (∀ n, OMIAdversary (S n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ omiGame (S n) (A n))
    (fun _ _ ↦ PMF.uniformOfFintype Bool)
    Admissible

/-- Concrete One-Time Pad SKE over `BitString k` (`Fin k → Bool`): key generation is uniform on
`BitString k`, encryption and decryption XOR the message with the key. -/
@[expose] noncomputable def otpSKE (k : ℕ) :
    SKEScheme (BitString k) (BitString k) (BitString k) where
  genKey := PMF.uniformOfFintype (BitString k)
  encrypt key msg := PMF.pure (fun i ↦ xor (key i) (msg i))
  decrypt key ct := some (fun i ↦ xor (key i) (ct i))
  validChallenge _ _ := true

/-- Correctness of the One-Time Pad SKE. -/
theorem otpSKE_correct (k : ℕ) : (otpSKE k).Correct := by
  intro key _ msg ct hct
  simp only [otpSKE, PMF.support_pure] at hct
  subst hct
  simp only [otpSKE]
  congr 1
  funext i
  cases key i <;> cases msg i <;> rfl

/-- Perfect One-Message Indistinguishability of the One-Time Pad: every adversary (even
computationally unbounded) has OMI advantage exactly `0`. -/
theorem otpSKE_omiAdvantage_eq_zero (k : ℕ) (A : OMIAdversary (otpSKE k)) :
    omiAdvantage (otpSKE k) A = 0 := by
  have hgame : omiGame (otpSKE k) A = PMF.uniformOfFintype Bool := by
    simp only [omiGame, otpSKE, ↓reduceIte, PMF.pure_bind]
    rw [PMF.bind_comm]
    have hinner : ∀ p : (BitString k × BitString k) × A.State,
        ((PMF.uniformOfFintype (BitString k)).bind fun key ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess p.2 (fun i ↦ xor (key i) ((if μ then p.1.2 else p.1.1) i))).map
            fun μ' ↦ (μ == μ')) = PMF.uniformOfFintype Bool := by
      rintro ⟨⟨m₀, m₁⟩, st⟩
      rw [PMF.bind_comm]
      have hct : ∀ μ : Bool,
          ((PMF.uniformOfFintype (BitString k)).bind fun key ↦
            (A.guess st (fun i ↦ xor (key i) ((if μ then m₁ else m₀) i))).map
              fun μ' ↦ (μ == μ')) =
          ((PMF.uniformOfFintype (BitString k)).bind (fun ct : BitString k ↦ A.guess st ct)).map
            fun μ' ↦ (μ' == μ) := by
        intro μ
        let m := if μ then m₁ else m₀
        let g : BitString k → PMF Bool := fun ct ↦ A.guess st ct
        let e : BitString k ≃ BitString k :=
          { toFun := fun key i ↦ xor (key i) (m i)
            invFun := fun ct i ↦ xor (ct i) (m i)
            left_inv := fun key ↦ funext fun i ↦ by dsimp only; cases key i <;> cases m i <;> rfl
            right_inv := fun ct ↦ funext fun i ↦ by dsimp only; cases ct i <;> cases m i <;> rfl }
        have hbeq : (fun μ' : Bool ↦ (μ == μ')) = (fun μ' : Bool ↦ (μ' == μ)) := by
          funext μ'; cases μ <;> cases μ' <;> rfl
        change ((PMF.uniformOfFintype (BitString k)).bind fun key ↦
          (g (e key)).map fun μ' ↦ (μ == μ')) =
          ((PMF.uniformOfFintype (BitString k)).bind g).map fun μ' ↦ (μ' == μ)
        rw [PMF.map_bind, ← hbeq]
        exact PMF.uniformOfFintype_bind_equiv e (fun ct ↦ (g ct).map fun μ' ↦ (μ == μ'))
      simp_rw [hct]
      exact Game.uniform_bool_bind_map_beq_const _
    simp_rw [hinner]
    exact PMF.bind_const _ _
  rw [omiAdvantage, Game.guessingAdvantage, hgame, Game.advantage_self]

/-! ### Section 3.1: Distributed Broadcast Encryption Syntax and Correctness -/

/-- A distributed broadcast encryption (DBE) scheme for `L` users (`main.tex:400-438`). -/
structure DBEScheme (L : ℕ) where
  /-- Public parameters type `PP`. -/
  PP : Type
  /-- User secret key type `USK`. -/
  USK : Type
  /-- User public key type `UPK`. -/
  UPK : Type
  /-- Ciphertext header type `CH`. -/
  CH : Type
  /-- Session key space `CK`. -/
  CK : Type
  /-- Finiteness of `CK` (so uniform random session keys `RK` are well-defined). -/
  [fintypeCK : Fintype CK]
  /-- Nonemptiness of `CK`. -/
  [nonemptyCK : Nonempty CK]
  /-- Setup algorithm `Setup(1^λ, 1^L) → PP`. -/
  setup : PMF PP
  /-- User key generation algorithm `GenKey(i, PP) → (USK_i, UPK_i)`. -/
  genKey : Fin L → PP → PMF (USK × UPK)
  /-- Public key validation algorithm `IsValid(j, UPK_j, PP) → {0, 1}`. -/
  isValid : Fin L → UPK → PP → Bool
  /-- Encapsulation `Encaps(S, {(j, UPK_j)}_{j ∈ S}, PP) → (CH, CK)`. -/
  encaps : (S : Finset (Fin L)) → ((j : Fin L) → j ∈ S → UPK) → PP → PMF (CH × CK)
  /-- Decapsulation `Decaps(S, CH, i, USK_i, {(j, UPK_j)}_{j ∈ S}, PP) → CK ∪ {⊥}`. -/
  decaps : (S : Finset (Fin L)) → CH → Fin L → USK → ((j : Fin L) → j ∈ S → UPK) → PP →
    Option CK

/-- Fintype instance on the session key space `D.CK`. -/
instance DBEScheme.instFintypeCK {L : ℕ} (D : DBEScheme L) : Fintype D.CK := D.fintypeCK

/-- Nonemptiness instance on the session key space `D.CK`. -/
instance DBEScheme.instNonemptyCK {L : ℕ} (D : DBEScheme L) : Nonempty D.CK := D.nonemptyCK

/-- Honest-key correctness of a DBE scheme: for all `PP ← Setup`, all honestly generated key pairs
`(USK_j, UPK_j) ← GenKey(j, PP)`, any subset `S ⊆ [L]`, and any `i ∈ S`, decapsulating `(CH, CK)`
from `Encaps` with `USK_i` recovers `CK`. -/
@[expose] def DBEScheme.HonestCorrect {L : ℕ} (D : DBEScheme L) : Prop :=
  ∀ pp ∈ D.setup.support,
  ∀ keys : Fin L → D.USK × D.UPK,
    (∀ j, keys j ∈ (D.genKey j pp).support) →
  ∀ (S : Finset (Fin L)) (i : Fin L), i ∈ S →
  ∀ ch ck, (ch, ck) ∈ (D.encaps S (fun j _ ↦ (keys j).2) pp).support →
    D.decaps S ch i (keys i).1 (fun j _ ↦ (keys j).2) pp = some ck

/-- Valid-key correctness of a DBE scheme (`main.tex:429-437`): for all `PP ← Setup`, an honest key
pair `(USK_i, UPK_i) ← GenKey(i, PP)`, and arbitrary public keys `{UPK_j}_{j ∈ S}` satisfying
`IsValid(j, UPK_j, PP) = true` (with `upks i hi = UPK_i`), decapsulating recovers `CK`. -/
@[expose] def DBEScheme.ValidKeyCorrect {L : ℕ} (D : DBEScheme L) : Prop :=
  ∀ pp ∈ D.setup.support,
  ∀ (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S),
  ∀ usk upk, (usk, upk) ∈ (D.genKey i pp).support →
  ∀ upks : (j : Fin L) → j ∈ S → D.UPK,
    upks i hi = upk →
    (∀ j (hj : j ∈ S), D.isValid j (upks j hj) pp = true) →
  ∀ ch ck, (ch, ck) ∈ (D.encaps S upks pp).support →
    D.decaps S ch i usk upks pp = some ck

/-! ### Section 3.2: Semi-Static Security (`def:dbe-ss-sec`) -/

/-- A semi-static adversary against a DBE scheme (`def:dbe-ss-sec`, `main.tex:454-484`). -/
structure SemiStaticAdversary {L : ℕ} (D : DBEScheme L) where
  /-- State passed from Init to Challenge. -/
  State₁ : Type
  /-- State passed from Challenge to Guess. -/
  State₂ : Type
  /-- Init phase: commits to initial set `S̃ ⊆ [L]` and saves `State₁`. -/
  init : PMF (Finset (Fin L) × State₁)
  /-- Challenge phase: given `State₁`, `PP`, and `{UPK_j}_{j ∈ S̃}` (encoded as `Option UPK`
  returning `some UPK_j` iff `j ∈ S̃`), outputs challenge set `S*` and `State₂`. -/
  challenge : State₁ → D.PP → (Fin L → Option D.UPK) → PMF (Finset (Fin L) × State₂)
  /-- Guess phase: given `State₂`, `CH*`, and `CK*_μ`, outputs guess `μ'`. -/
  guess : State₂ → D.CH → D.CK → PMF Bool

/-- Restrict a full key table `Fin L → USK × UPK` to public keys on `Stilde`. -/
@[expose] def publicKeysOn {L : ℕ} {USK UPK : Type} (Stilde : Finset (Fin L))
    (keys : Fin L → USK × UPK) : Fin L → Option UPK :=
  fun j ↦ if j ∈ Stilde then some (keys j).2 else none

/-- Pointwise evaluation of `publicKeysOn`. -/
theorem publicKeysOn_apply {L : ℕ} {USK UPK : Type} (Stilde : Finset (Fin L))
    (keys : Fin L → USK × UPK) (j : Fin L) :
    publicKeysOn Stilde keys j = if j ∈ Stilde then some (keys j).2 else none :=
  rfl

/-- Semi-static security experiment (`def:dbe-ss-sec`, `main.tex:454-484`). Returns `true` iff
`μ = μ'`; an invalid challenge set `S* ⊄ S̃` defaults to a fair coin (zero guessing advantage). -/
@[expose] noncomputable def semiStaticGame {L : ℕ} (D : DBEScheme L)
    (A : SemiStaticAdversary D) : Game :=
  A.init.bind fun ⟨Stilde, st₁⟩ ↦
  D.setup.bind fun pp ↦
  (sampleFin (fun j ↦ D.genKey j pp)).bind fun keys ↦
  (A.challenge st₁ pp (publicKeysOn Stilde keys)).bind fun ⟨Sstar, st₂⟩ ↦
  if Sstar ⊆ Stilde then
    (D.encaps Sstar (fun j _ ↦ (keys j).2) pp).bind fun ⟨ch, ck₀⟩ ↦
    (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
    (PMF.uniformOfFintype Bool).bind fun μ ↦
    (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
  else
    PMF.uniformOfFintype Bool

/-- Expansion of `semiStaticGame` as nested experiment binds. -/
theorem semiStaticGame_eq_bind {L : ℕ} (D : DBEScheme L) (A : SemiStaticAdversary D) :
    semiStaticGame D A =
      A.init.bind fun ⟨Stilde, st₁⟩ ↦
      D.setup.bind fun pp ↦
      (sampleFin (fun j ↦ D.genKey j pp)).bind fun keys ↦
      (A.challenge st₁ pp (publicKeysOn Stilde keys)).bind fun ⟨Sstar, st₂⟩ ↦
      if Sstar ⊆ Stilde then
        (D.encaps Sstar (fun j _ ↦ (keys j).2) pp).bind fun ⟨ch, ck₀⟩ ↦
        (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
      else
        PMF.uniformOfFintype Bool :=
  rfl

/-- Semi-static advantage `Adv_{DBE, A}^{SS} = |Pr[μ = μ'] - 1/2|` (`main.tex:479-480`). -/
@[expose] noncomputable def semiStaticAdvantage {L : ℕ} (D : DBEScheme L)
    (A : SemiStaticAdversary D) : ℝ≥0 :=
  Game.guessingAdvantage (semiStaticGame D A)

/-- Characterization of `semiStaticAdvantage` as `Game.guessingAdvantage` of `semiStaticGame`. -/
theorem semiStaticAdvantage_eq_guessingAdvantage {L : ℕ} (D : DBEScheme L)
    (A : SemiStaticAdversary D) :
    semiStaticAdvantage D A = Game.guessingAdvantage (semiStaticGame D A) :=
  rfl

/-- Asymptotic semi-static security of a DBE family (`main.tex:481-483`). -/
@[expose] def SemiStaticallySecure (L : ℕ → ℕ) (D : ∀ n, DBEScheme (L n))
    (Admissible : (∀ n, SemiStaticAdversary (D n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ semiStaticGame (D n) (A n))
    (fun _ _ ↦ PMF.uniformOfFintype Bool)
    Admissible

/-! ### Section 3.2: Adaptive Security (`def:dbe-ad-sec`) -/

/-- Queries issued by an adaptive DBE adversary (`def:dbe-ad-sec`, `main.tex:506-524`). -/
inductive AdaptiveQuery (L : ℕ) where
  /-- Key generation query on index `i ∈ [L]`. -/
  | keyGen (i : Fin L)
  /-- Key corruption query on index `i ∈ [L]`. -/
  | keyCorrupt (i : Fin L)
  /-- Challenge query with target subset `S* ⊆ KQ \ CQ`. -/
  | challenge (S : Finset (Fin L))

/-- Responses returned by the adaptive DBE challenger during the query phase. -/
inductive AdaptiveResp (UPK USK : Type) where
  /-- Response to a key generation query (`some UPK_i` if valid, `none` if already in `KQ`). -/
  | keyGen (upk : Option UPK)
  /-- Response to a key corruption query (`some USK_i` if `i ∈ KQ \ CQ`, else `none`). -/
  | keyCorrupt (usk : Option USK)

/-- An adaptive DBE adversary (`def:dbe-ad-sec`, `main.tex:498-534`) with finite query budget
`queryBound`. It may issue `challenge` at any step before `queryBound`. -/
structure AdaptiveAdversary {L : ℕ} (D : DBEScheme L) where
  /-- Internal adversary state. -/
  State : Type
  /-- Maximum number of query-phase steps before stopping. -/
  queryBound : ℕ
  /-- Setup reception: receives `PP`, produces initial state. -/
  init : D.PP → PMF State
  /-- Query selection: chooses the next query (or challenge set) and updated state. -/
  step : State → PMF (AdaptiveQuery L × State)
  /-- Query response handler: absorbs an oracle response into state. -/
  receive : State → AdaptiveResp D.UPK D.USK → PMF State
  /-- Guess phase: receives state, `CH*`, and `CK*_μ`, outputs guess `μ'`. -/
  guess : State → D.CH → D.CK → PMF Bool

/-- Challenger state during the adaptive query phase: generated key table (`KQ` is its domain)
and set of corrupted indices `CQ`. -/
structure AdaptiveOracleState {L : ℕ} (D : DBEScheme L) where
  /-- Generated key pairs (`some (USK_i, UPK_i)` for `i ∈ KQ`, `none` for `i ∉ KQ`). -/
  table : Fin L → Option (D.USK × D.UPK)
  /-- Corrupted user indices `CQ`. -/
  corrupted : Finset (Fin L)

/-- Execute at most `fuel` steps of the adaptive query phase (`main.tex:506-523`), returning
`some (st, oState, S*)` when the adversary issues a challenge query, or `none` if fuel runs out. -/
@[expose] noncomputable def runAdaptiveQueries {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D)
    (pp : D.PP) :
    ℕ → A.State → AdaptiveOracleState D →
      PMF (Option (A.State × AdaptiveOracleState D × Finset (Fin L)))
  | 0, _, _ => PMF.pure none
  | fuel + 1, st, ost =>
    (A.step st).bind fun ⟨q, st₁⟩ ↦
    match q with
    | .challenge Sstar => PMF.pure (some (st₁, ost, Sstar))
    | .keyGen i =>
      match ost.table i with
      | none =>
        (D.genKey i pp).bind fun ⟨usk, upk⟩ ↦
        let ost' : AdaptiveOracleState D :=
          ⟨Function.update ost.table i (some (usk, upk)), ost.corrupted⟩
        (A.receive st₁ (.keyGen (some upk))).bind fun st₂ ↦
          runAdaptiveQueries D A pp fuel st₂ ost'
      | some _ =>
        (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
          runAdaptiveQueries D A pp fuel st₂ ost
    | .keyCorrupt i =>
      if i ∈ ost.corrupted then
        (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
          runAdaptiveQueries D A pp fuel st₂ ost
      else
        match ost.table i with
        | some (usk, _) =>
          let ost' : AdaptiveOracleState D := ⟨ost.table, insert i ost.corrupted⟩
          (A.receive st₁ (.keyCorrupt (some usk))).bind fun st₂ ↦
            runAdaptiveQueries D A pp fuel st₂ ost'
        | none =>
          (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
            runAdaptiveQueries D A pp fuel st₂ ost

/-- Base equation for `runAdaptiveQueries` at zero fuel. -/
theorem runAdaptiveQueries_zero {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D)
    (pp : D.PP) (st : A.State) (ost : AdaptiveOracleState D) :
    runAdaptiveQueries D A pp 0 st ost = PMF.pure none :=
  rfl

/-- Step equation for `runAdaptiveQueries` at positive fuel. -/
theorem runAdaptiveQueries_succ {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D)
    (pp : D.PP) (fuel : ℕ) (st : A.State) (ost : AdaptiveOracleState D) :
    runAdaptiveQueries D A pp (fuel + 1) st ost =
      (A.step st).bind fun ⟨q, st₁⟩ ↦
      match q with
      | .challenge Sstar => PMF.pure (some (st₁, ost, Sstar))
      | .keyGen i =>
        match ost.table i with
        | none =>
          (D.genKey i pp).bind fun ⟨usk, upk⟩ ↦
          let ost' : AdaptiveOracleState D :=
            ⟨Function.update ost.table i (some (usk, upk)), ost.corrupted⟩
          (A.receive st₁ (.keyGen (some upk))).bind fun st₂ ↦
            runAdaptiveQueries D A pp fuel st₂ ost'
        | some _ =>
          (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
            runAdaptiveQueries D A pp fuel st₂ ost
      | .keyCorrupt i =>
        if i ∈ ost.corrupted then
          (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
            runAdaptiveQueries D A pp fuel st₂ ost
        else
          match ost.table i with
          | some (usk, _) =>
            let ost' : AdaptiveOracleState D := ⟨ost.table, insert i ost.corrupted⟩
            (A.receive st₁ (.keyCorrupt (some usk))).bind fun st₂ ↦
              runAdaptiveQueries D A pp fuel st₂ ost'
          | none =>
            (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
              runAdaptiveQueries D A pp fuel st₂ ost :=
  rfl

/-- Adaptive security experiment (`def:dbe-ad-sec`, `main.tex:498-534`). Returns `true` iff
`μ = μ'`; if the adversary never submits a valid challenge `S* ⊆ KQ \ CQ`, returns a fair coin. -/
@[expose] noncomputable def adaptiveGame {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D) :
    Game :=
  D.setup.bind fun pp ↦
  (A.init pp).bind fun st₀ ↦
  (runAdaptiveQueries D A pp A.queryBound st₀ ⟨fun _ ↦ none, ∅⟩).bind fun res ↦
  match res with
  | none => PMF.uniformOfFintype Bool
  | some (st, ost, Sstar) =>
    if hS : ∀ j ∈ Sstar, (ost.table j).isSome ∧ j ∉ ost.corrupted then
      let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
        fun j hj ↦ ((ost.table j).get (hS j hj).1).2
      (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
      (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
      (PMF.uniformOfFintype Bool).bind fun μ ↦
      (A.guess st ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
    else
      PMF.uniformOfFintype Bool

/-- Expansion of `adaptiveGame` as nested experiment binds. -/
theorem adaptiveGame_eq_bind {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D) :
    adaptiveGame D A =
      D.setup.bind fun pp ↦
      (A.init pp).bind fun st₀ ↦
      (runAdaptiveQueries D A pp A.queryBound st₀ ⟨fun _ ↦ none, ∅⟩).bind fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, ost, Sstar) =>
        if hS : ∀ j ∈ Sstar, (ost.table j).isSome ∧ j ∉ ost.corrupted then
          let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
            fun j hj ↦ ((ost.table j).get (hS j hj).1).2
          (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else
          PMF.uniformOfFintype Bool :=
  rfl

/-- Adaptive advantage `Adv_{DBE, A}^{AD} = |Pr[μ = μ'] - 1/2|` (`main.tex:529-530`). -/
@[expose] noncomputable def adaptiveAdvantage {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D) :
    ℝ≥0 :=
  Game.guessingAdvantage (adaptiveGame D A)

/-- Characterization of `adaptiveAdvantage` as `Game.guessingAdvantage` of `adaptiveGame`. -/
theorem adaptiveAdvantage_eq_guessingAdvantage {L : ℕ} (D : DBEScheme L)
    (A : AdaptiveAdversary D) :
    adaptiveAdvantage D A = Game.guessingAdvantage (adaptiveGame D A) :=
  rfl

/-- Asymptotic adaptive security of a DBE family (`main.tex:531-533`). -/
@[expose] def AdaptivelySecure (L : ℕ → ℕ) (D : ∀ n, DBEScheme (L n))
    (Admissible : (∀ n, AdaptiveAdversary (D n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ adaptiveGame (D n) (A n))
    (fun _ _ ↦ PMF.uniformOfFintype Bool)
    Admissible

/-! ### Section 3.2: Active-Adaptive Security (`def:dbe-aa-sec`) -/

/-- Queries issued by an active-adaptive DBE adversary (`def:dbe-aa-sec`, `main.tex:556-579`). -/
inductive ActiveAdaptiveQuery (L : ℕ) (UPK : Type) where
  /-- Key generation query on index `i ∈ [L]` with `i ∉ KQ ∧ i ∉ MQ`. -/
  | keyGen (i : Fin L)
  /-- Key corruption query on index `i ∈ [L]` with `i ∈ KQ ∧ i ∉ CQ`. -/
  | keyCorrupt (i : Fin L)
  /-- Malicious corruption query registering `UPK_i` on `i ∉ KQ ∧ i ∉ MQ`. -/
  | maliciousCorrupt (i : Fin L) (upk : UPK)
  /-- Challenge query with target subset `S* ⊆ KQ \ (CQ ∪ MQ)`. -/
  | challenge (S : Finset (Fin L))

/-- Responses returned by the active-adaptive DBE challenger during the query phase. -/
inductive ActiveAdaptiveResp (UPK USK : Type) where
  /-- Response to a key generation query. -/
  | keyGen (upk : Option UPK)
  /-- Response to a key corruption query. -/
  | keyCorrupt (usk : Option USK)
  /-- Acknowledgement of a malicious corruption query (`true` if registered, `false` if invalid). -/
  | maliciousCorrupt (ok : Bool)

/-- An active-adaptive DBE adversary (`def:dbe-aa-sec`, `main.tex:548-589`). -/
structure ActiveAdaptiveAdversary {L : ℕ} (D : DBEScheme L) where
  /-- Internal adversary state. -/
  State : Type
  /-- Maximum number of query-phase steps. -/
  queryBound : ℕ
  /-- Setup reception: receives `PP`, produces initial state. -/
  init : D.PP → PMF State
  /-- Query selection: chooses the next query (or challenge set) and updated state. -/
  step : State → PMF (ActiveAdaptiveQuery L D.UPK × State)
  /-- Query response handler. -/
  receive : State → ActiveAdaptiveResp D.UPK D.USK → PMF State
  /-- Guess phase: receives state, `CH*`, and `CK*_μ`, outputs guess `μ'`. -/
  guess : State → D.CH → D.CK → PMF Bool

/-- Challenger state during the active-adaptive query phase (`KQ`, `CQ`, and maliciously
registered keys `MQ`). -/
structure ActiveAdaptiveOracleState {L : ℕ} (D : DBEScheme L) where
  /-- Honestly generated key pairs (`KQ` is its domain). -/
  table : Fin L → Option (D.USK × D.UPK)
  /-- Corrupted honest user indices `CQ`. -/
  corrupted : Finset (Fin L)
  /-- Maliciously corrupted user indices and stored public keys (`MQ` is its domain). -/
  malicious : Fin L → Option D.UPK

/-- Execute at most `fuel` steps of the active-adaptive query phase (`main.tex:556-579`). -/
@[expose] noncomputable def runActiveAdaptiveQueries {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) (pp : D.PP) :
    ℕ → A.State → ActiveAdaptiveOracleState D →
      PMF (Option (A.State × ActiveAdaptiveOracleState D × Finset (Fin L)))
  | 0, _, _ => PMF.pure none
  | fuel + 1, st, ost =>
    (A.step st).bind fun ⟨q, st₁⟩ ↦
    match q with
    | .challenge Sstar => PMF.pure (some (st₁, ost, Sstar))
    | .keyGen i =>
      if (ost.table i).isNone && (ost.malicious i).isNone then
        (D.genKey i pp).bind fun ⟨usk, upk⟩ ↦
        let ost' : ActiveAdaptiveOracleState D :=
          ⟨Function.update ost.table i (some (usk, upk)), ost.corrupted, ost.malicious⟩
        (A.receive st₁ (.keyGen (some upk))).bind fun st₂ ↦
          runActiveAdaptiveQueries D A pp fuel st₂ ost'
      else
        (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
          runActiveAdaptiveQueries D A pp fuel st₂ ost
    | .keyCorrupt i =>
      if i ∈ ost.corrupted then
        (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
          runActiveAdaptiveQueries D A pp fuel st₂ ost
      else
        match ost.table i with
        | some (usk, _) =>
          let ost' : ActiveAdaptiveOracleState D :=
            ⟨ost.table, insert i ost.corrupted, ost.malicious⟩
          (A.receive st₁ (.keyCorrupt (some usk))).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost'
        | none =>
          (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost
    | .maliciousCorrupt i upk =>
      if (ost.table i).isNone && (ost.malicious i).isNone then
        let ost' : ActiveAdaptiveOracleState D :=
          ⟨ost.table, ost.corrupted, Function.update ost.malicious i (some upk)⟩
        (A.receive st₁ (.maliciousCorrupt true)).bind fun st₂ ↦
          runActiveAdaptiveQueries D A pp fuel st₂ ost'
      else
        (A.receive st₁ (.maliciousCorrupt false)).bind fun st₂ ↦
          runActiveAdaptiveQueries D A pp fuel st₂ ost

/-- Base equation for `runActiveAdaptiveQueries` at zero fuel. -/
theorem runActiveAdaptiveQueries_zero {L : ℕ} (D : DBEScheme L) (A : ActiveAdaptiveAdversary D)
    (pp : D.PP) (st : A.State) (ost : ActiveAdaptiveOracleState D) :
    runActiveAdaptiveQueries D A pp 0 st ost = PMF.pure none :=
  rfl

/-- Step equation for `runActiveAdaptiveQueries` at positive fuel. -/
theorem runActiveAdaptiveQueries_succ {L : ℕ} (D : DBEScheme L) (A : ActiveAdaptiveAdversary D)
    (pp : D.PP) (fuel : ℕ) (st : A.State) (ost : ActiveAdaptiveOracleState D) :
    runActiveAdaptiveQueries D A pp (fuel + 1) st ost =
      (A.step st).bind fun ⟨q, st₁⟩ ↦
      match q with
      | .challenge Sstar => PMF.pure (some (st₁, ost, Sstar))
      | .keyGen i =>
        if (ost.table i).isNone && (ost.malicious i).isNone then
          (D.genKey i pp).bind fun ⟨usk, upk⟩ ↦
          let ost' : ActiveAdaptiveOracleState D :=
            ⟨Function.update ost.table i (some (usk, upk)), ost.corrupted, ost.malicious⟩
          (A.receive st₁ (.keyGen (some upk))).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost'
        else
          (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost
      | .keyCorrupt i =>
        if i ∈ ost.corrupted then
          (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost
        else
          match ost.table i with
          | some (usk, _) =>
            let ost' : ActiveAdaptiveOracleState D :=
              ⟨ost.table, insert i ost.corrupted, ost.malicious⟩
            (A.receive st₁ (.keyCorrupt (some usk))).bind fun st₂ ↦
              runActiveAdaptiveQueries D A pp fuel st₂ ost'
          | none =>
            (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
              runActiveAdaptiveQueries D A pp fuel st₂ ost
      | .maliciousCorrupt i upk =>
        if (ost.table i).isNone && (ost.malicious i).isNone then
          let ost' : ActiveAdaptiveOracleState D :=
            ⟨ost.table, ost.corrupted, Function.update ost.malicious i (some upk)⟩
          (A.receive st₁ (.maliciousCorrupt true)).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost'
        else
          (A.receive st₁ (.maliciousCorrupt false)).bind fun st₂ ↦
            runActiveAdaptiveQueries D A pp fuel st₂ ost :=
  rfl

/-- Active-adaptive security experiment (`def:dbe-aa-sec`, `main.tex:548-589`). -/
@[expose] noncomputable def activeAdaptiveGame {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) : Game :=
  D.setup.bind fun pp ↦
  (A.init pp).bind fun st₀ ↦
  (runActiveAdaptiveQueries D A pp A.queryBound st₀ ⟨fun _ ↦ none, ∅, fun _ ↦ none⟩).bind fun res ↦
  match res with
  | none => PMF.uniformOfFintype Bool
  | some (st, ost, Sstar) =>
    if hS : ∀ j ∈ Sstar, (ost.table j).isSome ∧ j ∉ ost.corrupted ∧ (ost.malicious j).isNone then
      let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
        fun j hj ↦ ((ost.table j).get (hS j hj).1).2
      (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
      (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
      (PMF.uniformOfFintype Bool).bind fun μ ↦
      (A.guess st ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
    else
      PMF.uniformOfFintype Bool

/-- Expansion of `activeAdaptiveGame` as nested experiment binds. -/
theorem activeAdaptiveGame_eq_bind {L : ℕ} (D : DBEScheme L) (A : ActiveAdaptiveAdversary D) :
    activeAdaptiveGame D A =
      D.setup.bind fun pp ↦
      (A.init pp).bind fun st₀ ↦
      (runActiveAdaptiveQueries D A pp A.queryBound st₀ ⟨fun _ ↦ none, ∅, fun _ ↦ none⟩).bind
        fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, ost, Sstar) =>
        if hS : ∀ j ∈ Sstar,
            (ost.table j).isSome ∧ j ∉ ost.corrupted ∧ (ost.malicious j).isNone then
          let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
            fun j hj ↦ ((ost.table j).get (hS j hj).1).2
          (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else
          PMF.uniformOfFintype Bool :=
  rfl

/-- Active-adaptive advantage `Adv_{DBE, A}^{AA} = |Pr[μ = μ'] - 1/2|` (`main.tex:584-585`). -/
@[expose] noncomputable def activeAdaptiveAdvantage {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) : ℝ≥0 :=
  Game.guessingAdvantage (activeAdaptiveGame D A)

/-- Characterization of `activeAdaptiveAdvantage` as `Game.guessingAdvantage` of
`activeAdaptiveGame`. -/
theorem activeAdaptiveAdvantage_eq_guessingAdvantage {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) :
    activeAdaptiveAdvantage D A = Game.guessingAdvantage (activeAdaptiveGame D A) :=
  rfl

/-- Asymptotic active-adaptive security of a DBE family (`main.tex:586-588`). -/
@[expose] def ActiveAdaptivelySecure (L : ℕ → ℕ) (D : ∀ n, DBEScheme (L n))
    (Admissible : (∀ n, ActiveAdaptiveAdversary (D n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n ↦ activeAdaptiveGame (D n) (A n))
    (fun _ _ ↦ PMF.uniformOfFintype Bool)
    Admissible

/-! ### Pairwise Independent Hash Families and Two-Universality -/

/-- A pairwise independent hash family `H : Seed → Input → Output` wrapping
`Cslib.Probability.IsPairwiseIndependentHash` (`main.tex:623-624`). -/
structure PairwiseIndependentHashFamily (Input Output : Type) [Fintype Output]
    [DecidableEq Output] where
  /-- Finite nonempty seed space. -/
  Seed : Type
  /-- Finiteness of the seed space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonemptiness of the seed space. -/
  [nonemptySeed : Nonempty Seed]
  /-- Evaluation of the hash function indexed by a seed. -/
  hash : Seed → Input → Output
  /-- Pairwise independence of the family. -/
  pairwiseIndependent : IsPairwiseIndependentHash hash

/-- Fintype instance on the seed space `H.Seed`. -/
instance PairwiseIndependentHashFamily.instFintypeSeed {Input Output : Type} [Fintype Output]
    [DecidableEq Output] (H : PairwiseIndependentHashFamily Input Output) : Fintype H.Seed :=
  H.fintypeSeed

/-- Nonemptiness instance on the seed space `H.Seed`. -/
instance PairwiseIndependentHashFamily.instNonemptySeed {Input Output : Type} [Fintype Output]
    [DecidableEq Output] (H : PairwiseIndependentHashFamily Input Output) : Nonempty H.Seed :=
  H.nonemptySeed

/-- Every pairwise independent hash family is two-universal under the uniform seed distribution,
enabling direct application of `Cslib.Probability.IsTwoUniversal.leftover_hash_of_mass_le`. -/
theorem PairwiseIndependentHashFamily.isTwoUniversal {Input Output : Type}
    [Fintype Output] [DecidableEq Output] [Nonempty Output]
    (H : PairwiseIndependentHashFamily Input Output) :
    IsTwoUniversal (PMF.uniformOfFintype H.Seed) H.hash := by
  let _ : DecidableEq H.Seed := Classical.decEq H.Seed
  rw [isTwoUniversal_uniformOfFintype_iff]
  intro x y hxy
  have hdisj :
      (Finset.univ.filter fun s : H.Seed ↦ H.hash s x = H.hash s y) =
        Finset.univ.biUnion fun z : Output ↦
          Finset.univ.filter fun s : H.Seed ↦ H.hash s x = z ∧ H.hash s y = z := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨H.hash s x, rfl, h.symm⟩, fun ⟨_, hx, hy⟩ ↦ hx.trans hy.symm⟩
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset Output))
      (fun z : Output ↦ Finset.univ.filter fun s : H.Seed ↦ H.hash s x = z ∧ H.hash s y = z) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.1.symm.trans hs₂.1)
  have hcard_eq :
      (Finset.univ.filter fun s : H.Seed ↦ H.hash s x = H.hash s y).card =
        ∑ z : Output,
          (Finset.univ.filter fun s : H.Seed ↦ H.hash s x = z ∧ H.hash s y = z).card := by
    rw [hdisj, Finset.card_biUnion hpw]
  have hdens_each : ∀ z : Output,
      ((Finset.univ.filter fun s : H.Seed ↦ H.hash s x = z ∧ H.hash s y = z).card : ℝ) /
        (Fintype.card H.Seed : ℝ) = ((Fintype.card Output : ℝ) ^ 2)⁻¹ := by
    intro z
    have hd := H.pairwiseIndependent.dens_filter_apply_eq_and_apply_eq hxy z z
    have hd' : ((Finset.univ.filter fun s : H.Seed ↦
        H.hash s x = z ∧ H.hash s y = z).card : ℚ≥0) / (Fintype.card H.Seed : ℚ≥0) =
        ((Fintype.card Output : ℚ≥0) ^ 2)⁻¹ := by
      simpa [Finset.dens_eq_card_div_card] using hd
    have hq := congrArg (Rat.cast (K := ℝ) ∘ NNRat.cast (K := ℚ)) hd'
    simpa [Function.comp_def] using hq
  have hexp :
      (Finset.univ.expect fun s : H.Seed ↦ if H.hash s x = H.hash s y then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun s : H.Seed ↦ H.hash s x = H.hash s y).card : ℝ) /
          (Fintype.card H.Seed : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have heq : (Finset.univ.expect fun s : H.Seed ↦
      if H.hash s x = H.hash s y then (1 : ℝ) else 0) = (Fintype.card Output : ℝ)⁻¹ := by
    rw [hexp, hcard_eq, Nat.cast_sum, Finset.sum_div]
    simp_rw [hdens_each]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hOut : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hOut]
  refine le_of_eq ?_
  calc
    _ = Finset.univ.expect fun s : H.Seed ↦ if H.hash s x = H.hash s y then (1 : ℝ) else 0 := by
      congr 1; funext s
      by_cases h : H.hash s x = H.hash s y <;> simp [h]
    _ = (Fintype.card Output : ℝ)⁻¹ := heq

/-- Concrete pairwise independent hash family from any finite type `Input` to `BitString k`,
built from `Cslib.BitString.LinearHash.affineHash` via one-hot bit-vector embedding. -/
noncomputable def affineHashFamily (Input : Type) [Fintype Input] (k : ℕ) :
    PairwiseIndependentHashFamily Input (BitString k) :=
  let n := Fintype.card Input
  let emb : Input → BitString n := fun x i ↦ decide (Fintype.equivFin Input x = i)
  have hemb : Function.Injective emb := by
    intro x y hxy
    have h1 := congrFun hxy (Fintype.equivFin Input x)
    simp only [emb, decide_true] at h1
    exact (Fintype.equivFin Input).injective (of_decide_eq_true h1.symm).symm
  { Seed := (Fin k → BitString n) × BitString k
    hash := fun s x ↦ BitString.LinearHash.affineHash s (emb x)
    pairwiseIndependent := (BitString.LinearHash.isPairwiseIndependentHash_affineHash k n).comp
      hemb }

end Papers.arxiv_2505_17527
