module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Debasish Roy, Sihem
   Mesnager, Nibedita Kundu, Sumit Kumar Debnath, Sourav Mukhopadhyay, "A Post-Quantum Secure
   End-to-End Verifiable E-Voting Protocol Based on Multivariate Polynomials", arXiv:2512.17613,
   https://arxiv.org/abs/2512.17613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Inversion
public import CslibFrontier.Foundations.LinearAlgebra.MultivariateQuadratic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import CslibFrontier.Probability.PMF.Bind

/-!
# Multivariate Quadratic Systems and MPKC Building Blocks

This module formalizes the algebraic building blocks from Section 2.2 (`main.tex:134-180`) and
Section 3.2 (`main.tex:199-201`) of Srivastava et al., *A Post-Quantum Secure End-to-End Verifiable
E-Voting Protocol Based on Multivariate Polynomials* (`arXiv:2512.17613`):

* Inhomogeneous multivariate quadratic polynomial systems `MQSystem F n m` over an arbitrary field
  `F` (including characteristic two), built directly on `Cslib.MultivariateQuadraticMap`.
* Closure of `MQSystem` under left and right invertible affine transformations `L ∘ F ∘ T`.
* The MQ problem (`MQSystem.IsSolution`) and its inversion experiment (`mqInversionExperiment`)
  via `Cslib.Crypto.inversionExperiment`.
* The trapdoor multivariate public-key encryption syntax (`MQEncryptionTrapdoor`, `MQE`) and
  multivariate signature syntax (`MQSignatureTrapdoor`, `MQS`), bridged to `Cslib.Crypto.PKE`
  and `Cslib.Crypto.Signature.Scheme` with exact correctness theorems.
* A proof (`deterministic_pke_cpaAdvantage_eq_one`) that plain deterministic encryption cannot
  satisfy IND-CPA (and hence IND-CCA) security whenever two distinct admissible messages exist,
  clarifying why the protocol's IND-CCA assumption (`main.tex:147`) requires randomized encryption.

## Main definitions

* `Papers.arxiv_2512_17613.MQSystem`: inhomogeneous multivariate quadratic system `F^n → F^m`.
* `Papers.arxiv_2512_17613.MQSystem.composeAffine`: affine-masked system `L ∘ F ∘ T`.
* `Papers.arxiv_2512_17613.mqInversionExperiment`: MQ preimage-inversion experiment.
* `Papers.arxiv_2512_17613.MQEncryptionTrapdoor`: trapdoor MPKC encryption (`MQE`).
* `Papers.arxiv_2512_17613.MQSignatureTrapdoor`: trapdoor MPKC signature (`MQS`).

## Main results

* `Papers.arxiv_2512_17613.MQSystem.composeAffine_eval`: `L ∘ F ∘ T` evaluates as an `MQSystem`.
* `Papers.arxiv_2512_17613.MQSystem.isSolution_shiftTarget_iff`: preimage finding equals MQ
  solving for the shifted system.
* `Papers.arxiv_2512_17613.MQEncryptionTrapdoor.decrypt_encrypt` and `toPKE_correct`.
* `Papers.arxiv_2512_17613.MQSignatureTrapdoor.verify_sign_mem_support` and
  `toSignatureScheme_correct`.
* `Papers.arxiv_2512_17613.deterministic_pke_cpaAdvantage_eq_one`.
-/

public section

namespace Papers.arxiv_2512_17613

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Inhomogeneous Multivariate Quadratic Systems and the MQ Problem -/

/-- An inhomogeneous system of `m` multivariate quadratic polynomials in `n` variables over a field
`F` (`main.tex:200`), decomposed into its homogeneous quadratic part
(`Cslib.MultivariateQuadraticMap`), linear part, and constant term. Valid in every characteristic,
including characteristic two. -/
@[ext]
structure MQSystem (F : Type*) [Field F] (n m : ℕ) where
  /-- Homogeneous quadratic part `Q : F^n → F^m`. -/
  quad : MultivariateQuadraticMap F (Fin n) (Fin m)
  /-- Linear part `L : F^n → F^m`. -/
  lin : (Fin n → F) →ₗ[F] (Fin m → F)
  /-- Constant vector `c ∈ F^m`. -/
  const : Fin m → F

namespace MQSystem

variable {F : Type*} [Field F] {n m : ℕ}

/-- Evaluate an inhomogeneous multivariate quadratic system at `x ∈ F^n`. -/
@[expose] def eval (P : MQSystem F n m) (x : Fin n → F) : Fin m → F :=
  P.quad x + P.lin x + P.const

/-- Evaluation of an explicitly constructed `MQSystem` decomposes into quadratic, linear, and
constant terms. -/
theorem eval_mk (quad : MultivariateQuadraticMap F (Fin n) (Fin m))
    (lin : (Fin n → F) →ₗ[F] (Fin m → F)) (const : Fin m → F) (x : Fin n → F) :
    (MQSystem.mk quad lin const).eval x = quad x + lin x + const := by
  simp [eval]

/-- A vector `x ∈ F^n` solves the MQ system `P` iff `P(x) = 0` (`main.tex:200`). -/
def IsSolution (P : MQSystem F n m) (x : Fin n → F) : Prop :=
  P.eval x = 0

/-- Decidability of MQ solution membership over a field with decidable equality. -/
instance instDecidableIsSolution [DecidableEq F] (P : MQSystem F n m) (x : Fin n → F) :
    Decidable (P.IsSolution x) :=
  inferInstanceAs (Decidable (P.eval x = 0))

/-- Shift the constant term of `P` by `-y` so that zeros correspond to preimages of `y`. -/
def shiftTarget (P : MQSystem F n m) (y : Fin m → F) : MQSystem F n m where
  quad := P.quad
  lin := P.lin
  const := P.const - y

@[simp]
theorem eval_shiftTarget (P : MQSystem F n m) (y : Fin m → F) (x : Fin n → F) :
    (P.shiftTarget y).eval x = P.eval x - y := by
  simp only [eval, shiftTarget, add_sub_assoc]

/-- Solving the shifted MQ system `P(x) - y = 0` is equivalent to finding a preimage `P(x) = y`. -/
theorem isSolution_shiftTarget_iff (P : MQSystem F n m) (y : Fin m → F) (x : Fin n → F) :
    (P.shiftTarget y).IsSolution x ↔ P.eval x = y := by
  simp only [IsSolution, eval_shiftTarget, sub_eq_zero]

/-- Mask a central multivariate quadratic system `F_map` on the left by an invertible affine map
`L : F^m ≃ᵃ F^m` and on the right by an invertible affine map `T : F^n ≃ᵃ F^n`, yielding the
public multivariate quadratic system `P = L ∘ F_map ∘ T` (`main.tex:140, 157`). -/
def composeAffine (L : (Fin m → F) ≃ᵃ[F] (Fin m → F)) (F_map : MQSystem F n m)
    (T : (Fin n → F) ≃ᵃ[F] (Fin n → F)) : MQSystem F n m where
  quad := L.linear.toLinearMap.compQuadraticMap (F_map.quad.comp T.linear.toLinearMap)
  lin :=
    L.linear.toLinearMap.comp
      ((F_map.quad.polarBilin.flip (T 0)).comp T.linear.toLinearMap +
        F_map.lin.comp T.linear.toLinearMap)
  const := L (F_map.eval (T 0))

/-- Evaluating `composeAffine L F_map T` agrees pointwise with `L (F_map.eval (T x))`. -/
theorem composeAffine_eval (L : (Fin m → F) ≃ᵃ[F] (Fin m → F)) (F_map : MQSystem F n m)
    (T : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (x : Fin n → F) :
    (composeAffine L F_map T).eval x = L (F_map.eval (T x)) := by
  have hTx : T x = T.linear x + T 0 := by
    have h := T.map_vadd (0 : Fin n → F) x
    simpa only [vadd_eq_add, add_zero] using h
  have hQuad :
      F_map.quad (T.linear x + T 0) =
        F_map.quad (T.linear x) + F_map.quad (T 0) + F_map.quad.polarBilin (T.linear x) (T 0) := by
    rw [QuadraticMap.map_add F_map.quad]
    rfl
  have hF :
      F_map.eval (T x) =
        (F_map.quad (T.linear x) + F_map.quad.polarBilin (T.linear x) (T 0) +
          F_map.lin (T.linear x)) + F_map.eval (T 0) := by
    rw [hTx, eval, eval, hQuad, map_add]
    abel
  have hL :
      L (F_map.eval (T x)) =
        L.linear (F_map.quad (T.linear x) + F_map.quad.polarBilin (T.linear x) (T 0) +
          F_map.lin (T.linear x)) + L (F_map.eval (T 0)) := by
    rw [hF]
    simpa only [vadd_eq_add] using L.map_vadd (F_map.eval (T 0))
      (F_map.quad (T.linear x) + F_map.quad.polarBilin (T.linear x) (T 0) + F_map.lin (T.linear x))
  rw [hL]
  simp only [eval, composeAffine, LinearMap.compQuadraticMap_apply, QuadraticMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, map_add]
  abel

end MQSystem

/-- The MQ preimage-inversion experiment: sample a multivariate quadratic system `P`, sample an
input `x` from `sampleInput`, give `(P, P.eval x)` to `inverter`, and accept iff `inverter`
returns a preimage `x'` with `P.eval x' = P.eval x` (equivalently solving the shifted MQ system
`P(x') - P(x) = 0`). Built directly on `Cslib.Crypto.inversionExperiment`. -/
def mqInversionExperiment {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
    (sampleSystem : ProbComp (MQSystem F n m)) (sampleInput : ProbComp (Fin n → F))
    (inverter : MQSystem F n m → (Fin m → F) → ProbComp (Fin n → F)) : Experiment := do
  let P ← sampleSystem
  inversionExperiment sampleInput P.eval (inverter P)

/-- Unfolding `mqInversionExperiment` into its explicit distribution semantics. -/
theorem eval_mqInversionExperiment {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
    (sampleSystem : ProbComp (MQSystem F n m)) (sampleInput : ProbComp (Fin n → F))
    (inverter : MQSystem F n m → (Fin m → F) → ProbComp (Fin n → F)) :
    ProbComp.eval (mqInversionExperiment sampleSystem sampleInput inverter) =
      (ProbComp.eval sampleSystem).bind fun P =>
        (ProbComp.eval sampleInput).bind fun x =>
          (ProbComp.eval (inverter P (P.eval x))).map fun x' =>
            decide ((P.shiftTarget (P.eval x)).IsSolution x') := by
  simp only [mqInversionExperiment, ProbComp.eval_bind, ProbComp.eval_inversionExperiment,
    inversionExperiment_eq_bind_map]
  congr 1
  funext P
  congr 1
  funext x
  congr 1
  funext x'
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, MQSystem.isSolution_shiftTarget_iff]

/-! ### Multivariate Public-Key Encryption Trapdoor (`MQE`, `main.tex:137-147`) -/

/-- Algebraic trapdoor structure for a multivariate encryption scheme `MQE` (`main.tex:137-146`),
consisting of invertible affine maps `L : F^m ≃ᵃ F^m` and `T : F^n ≃ᵃ F^n`, a central map
`F : F^n → F^m`, and a left inverse `F⁻¹ : F^m → F^n`. Note that plaintexts lie in `F^n`
(correcting the domain typo `x ∈ F^m` at `main.tex:142` to match `T : F^n → F^n` and the
decryption output `x ∈ F^n` at `main.tex:145`). -/
structure MQEncryptionTrapdoor (F : Type*) [Field F] (n m : ℕ) where
  /-- Outer invertible affine map `L : F^m ≃ᵃ F^m`. -/
  outerAffine : (Fin m → F) ≃ᵃ[F] (Fin m → F)
  /-- Inner invertible affine map `T : F^n ≃ᵃ F^n`. -/
  innerAffine : (Fin n → F) ≃ᵃ[F] (Fin n → F)
  /-- Easily invertible central map `F : F^n → F^m`. -/
  central : (Fin n → F) → (Fin m → F)
  /-- Central-map inversion algorithm `F⁻¹ : F^m → F^n`. -/
  centralInv : (Fin m → F) → (Fin n → F)
  /-- Left-inversion correctness of the central map. -/
  central_left_inv : ∀ w, centralInv (central w) = w

namespace MQEncryptionTrapdoor

section Polymorphic

variable {F : Type*} [Field F] {n m : ℕ}

/-- The public encryption map `P = L ∘ F ∘ T : F^n → F^m` (`main.tex:140`). -/
def publicMap (sk : MQEncryptionTrapdoor F n m) (x : Fin n → F) : Fin m → F :=
  sk.outerAffine (sk.central (sk.innerAffine x))

/-- Deterministic trapdoor encryption `MQE.Enc(x, P) = P(x)` (`main.tex:142-143`). -/
def encrypt (sk : MQEncryptionTrapdoor F n m) (x : Fin n → F) : Fin m → F :=
  sk.publicMap x

/-- Trapdoor decryption `MQE.Dec(y, (L, F, T)) = T⁻¹(F⁻¹(L⁻¹(y)))` (`main.tex:145`). -/
def decrypt (sk : MQEncryptionTrapdoor F n m) (y : Fin m → F) : Fin n → F :=
  sk.innerAffine.symm (sk.centralInv (sk.outerAffine.symm y))

/-- Exact decryption correctness of `MQEncryptionTrapdoor`: `MQE.Dec(MQE.Enc(x)) = x`. -/
@[simp]
theorem decrypt_encrypt (sk : MQEncryptionTrapdoor F n m) (x : Fin n → F) :
    sk.decrypt (sk.encrypt x) = x := by
  simp only [decrypt, encrypt, publicMap, AffineEquiv.symm_apply_apply, sk.central_left_inv]

end Polymorphic

section ToPKE

variable {F : Type} [Field F] {n m : ℕ}

/-- Package a trapdoor key generator into a `Cslib.Crypto.PKE` scheme. -/
def toPKE (keyGen : ProbComp (MQEncryptionTrapdoor F n m)) :
    PKE ((Fin n → F) → (Fin m → F)) (MQEncryptionTrapdoor F n m) (Fin n → F) (Fin m → F) where
  keyGen := (fun sk => (sk.publicMap, sk)) <$> keyGen
  encrypt pk x := pure (pk x)
  decrypt sk y := some (sk.decrypt y)

/-- Encryption in `MQEncryptionTrapdoor.toPKE` is deterministic evaluation `pure (pk x)`. -/
theorem toPKE_encrypt (keyGen : ProbComp (MQEncryptionTrapdoor F n m))
    (pk : (Fin n → F) → (Fin m → F)) (x : Fin n → F) :
    (toPKE keyGen).encrypt pk x = pure (pk x) := by
  simp [toPKE]

/-- The `PKE` induced by any `MQEncryptionTrapdoor` generator satisfies `PKE.Correct`. -/
theorem toPKE_correct (keyGen : ProbComp (MQEncryptionTrapdoor F n m)) :
    (toPKE keyGen).Correct := by
  intro keys hkeys x c hc
  simp only [toPKE, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk, -, rfl⟩ := hkeys
  simp only [toPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  exact congrArg some (sk.decrypt_encrypt x)

end ToPKE

end MQEncryptionTrapdoor

/-- **Deterministic PKE fails IND-CPA (and hence IND-CCA)**: for any correct `PKE` whose
encryption algorithm is deterministic (`E.encrypt pk m = pure (enc pk m)`) and any two distinct
messages `m₀ ≠ m₁` that are admissible under every supported public key, the explicit distinguisher
that encrypts `m₀` and compares against the challenge ciphertext achieves IND-CPA advantage `1`.
This formally demonstrates why the IND-CCA assumption on `MQE` (`main.tex:147`) cannot hold for
plain deterministic evaluation `y = P(x)` (`main.tex:142`) and requires randomized encryption. -/
theorem deterministic_pke_cpaAdvantage_eq_one {PK SK M C : Type}
    (E : PKE PK SK M C) (enc : PK → M → C) (valid : PK → M → M → Bool)
    (hdet : ∀ pk m, E.encrypt pk m = pure (enc pk m))
    (hcorr : E.Correct) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 m₀ m₁ = true) :
    ∃ A : TwoStage PK (MessagePair M) C Bool PK,
      Experiment.advantage (E.cpaExperiment valid A false) (E.cpaExperiment valid A true) = 1 := by
  classical
  let A : TwoStage PK (MessagePair M) C Bool PK :=
    { choose := fun pk => pure (⟨m₀, m₁⟩, pk)
      guess := fun pk ct => pure (decide (ct = enc pk m₀)) }
  refine ⟨A, ?_⟩
  have hfalse : ProbComp.eval (E.cpaExperiment valid A false) = PMF.pure true := by
    simp only [PKE.cpaExperiment, ProbComp.eval_bind, eval_lrExperiment, A, ProbComp.eval_pure,
      PMF.pure_bind, MessagePair.select_false, hdet]
    have hcongr :
        (ProbComp.eval E.keyGen).bind
          (fun keys =>
            if valid keys.1 m₀ m₁ = true then PMF.pure (decide (enc keys.1 m₀ = enc keys.1 m₀))
            else PMF.pure false) =
        (ProbComp.eval E.keyGen).bind (fun _ => PMF.pure true) := by
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      simp [hvalid keys hkeys]
    simpa [PMF.bind_const] using hcongr
  have htrue : ProbComp.eval (E.cpaExperiment valid A true) = PMF.pure false := by
    simp only [PKE.cpaExperiment, ProbComp.eval_bind, eval_lrExperiment, A, ProbComp.eval_pure,
      PMF.pure_bind, MessagePair.select_true, hdet]
    have hcongr :
        (ProbComp.eval E.keyGen).bind
          (fun keys =>
            if valid keys.1 m₀ m₁ = true then PMF.pure (decide (enc keys.1 m₁ = enc keys.1 m₀))
            else PMF.pure false) =
        (ProbComp.eval E.keyGen).bind (fun _ => PMF.pure false) := by
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      have hctne : enc keys.1 m₁ ≠ enc keys.1 m₀ := by
        intro heq
        have hd₀ : E.decrypt keys.2 (enc keys.1 m₀) = some m₀ :=
          hcorr keys hkeys m₀ (enc keys.1 m₀) (by simp [hdet])
        have hd₁ : E.decrypt keys.2 (enc keys.1 m₁) = some m₁ :=
          hcorr keys hkeys m₁ (enc keys.1 m₁) (by simp [hdet])
        rw [heq, hd₀] at hd₁
        exact hne (Option.some.inj hd₁)
      simp [hvalid keys hkeys, hctne]
    simpa [PMF.bind_const] using hcongr
  simp only [Experiment.advantage, hfalse, htrue]
  ext
  simp [Game.coe_succProbability]

/-! ### Multivariate Signature Trapdoor (`MQS`, `main.tex:155-163`) -/

/-- Algebraic trapdoor structure for a multivariate quadratic signature scheme `MQS`
(`main.tex:155-162`), consisting of invertible affine maps `S : F^m ≃ᵃ F^m` and
`T : F^n ≃ᵃ F^n`, a central quadratic system `F : MQSystem F n m`, and a possibly randomized
preimage sampler `F⁻¹` (`main.tex:159`). -/
structure MQSignatureTrapdoor (F : Type) [Field F] (n m : ℕ) where
  /-- Outer invertible affine map `S : F^m ≃ᵃ F^m`. -/
  outerAffine : (Fin m → F) ≃ᵃ[F] (Fin m → F)
  /-- Inner invertible affine map `T : F^n ≃ᵃ F^n`. -/
  innerAffine : (Fin n → F) ≃ᵃ[F] (Fin n → F)
  /-- Central multivariate quadratic system `F : F^n → F^m`. -/
  central : MQSystem F n m
  /-- Preimage sampler returning a preimage of `y ∈ F^m` under `central`. -/
  centralPreimage : (Fin m → F) → ProbComp (Fin n → F)
  /-- Every sampled preimage maps back to `y` under `central`. -/
  centralPreimage_spec :
    ∀ y z, z ∈ (ProbComp.eval (centralPreimage y)).support → central.eval z = y

namespace MQSignatureTrapdoor

variable {F : Type} [Field F] {n m : ℕ}

/-- The public verification key `P = S ∘ F ∘ T` as an explicit `MQSystem F n m` (`main.tex:157`). -/
def publicSystem (sk : MQSignatureTrapdoor F n m) : MQSystem F n m :=
  MQSystem.composeAffine sk.outerAffine sk.central sk.innerAffine

/-- Signing algorithm `MQS.Sign`: compute `y = S⁻¹(x)`, sample `z ← F⁻¹(y)`, output `T⁻¹(z)`
(`main.tex:159`). -/
def sign (sk : MQSignatureTrapdoor F n m) (x : Fin m → F) : ProbComp (Fin n → F) := do
  let y := sk.outerAffine.symm x
  let z ← sk.centralPreimage y
  return sk.innerAffine.symm z

/-- Verification algorithm `MQS.Ver`: accept `(x, w)` iff `x = P(w)` (`main.tex:161`). -/
def verify [DecidableEq F] (pk : MQSystem F n m) (x : Fin m → F) (w : Fin n → F) : Bool :=
  decide (x = pk.eval w)

/-- Every signature in the support of `sk.sign x` passes `verify sk.publicSystem x`. -/
theorem verify_sign_mem_support [DecidableEq F] (sk : MQSignatureTrapdoor F n m)
    (x : Fin m → F) {w : Fin n → F} (hw : w ∈ (ProbComp.eval (sk.sign x)).support) :
    verify sk.publicSystem x w = true := by
  simp only [sign, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  simp only [verify, publicSystem, MQSystem.composeAffine_eval, AffineEquiv.apply_symm_apply,
    decide_eq_true_eq]
  rw [sk.centralPreimage_spec (sk.outerAffine.symm x) z hz, AffineEquiv.apply_symm_apply]

/-- Package a multivariate signature trapdoor generator into a `Cslib.Crypto.Signature.Scheme`. -/
def toSignatureScheme [DecidableEq F] (keyGen : ProbComp (MQSignatureTrapdoor F n m)) :
    Signature.Scheme (MQSystem F n m) (MQSignatureTrapdoor F n m) (Fin m → F) (Fin n → F) where
  keyGen := (fun sk => (sk.publicSystem, sk)) <$> keyGen
  sign sk x := sk.sign x
  verify pk x w := verify pk x w

/-- The `Signature.Scheme` induced by any `MQSignatureTrapdoor` generator satisfies
`Signature.Scheme.Correct`. -/
theorem toSignatureScheme_correct [DecidableEq F]
    (keyGen : ProbComp (MQSignatureTrapdoor F n m)) :
    (toSignatureScheme keyGen).Correct := by
  intro keys hkeys x w hw
  simp only [toSignatureScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk, -, rfl⟩ := hkeys
  exact sk.verify_sign_mem_support x hw

end MQSignatureTrapdoor

end Papers.arxiv_2512_17613
