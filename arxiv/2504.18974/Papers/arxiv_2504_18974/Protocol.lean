module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game.CloseTo
public import Papers.arxiv_2504_18974.Shuffle

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# SONNI Protocol Execution, Liveness, Secure-with-Abort, and Oblivious Inference

This module formalizes **Algorithm 1** (`alg:overview`, Section 4.3, `main.tex:355-406`) and the
protocol-level security and correctness requirements of Section 4.1 (`sec:problemstatement`,
`main.tex:281-287`) of Luke Sperling and Sandeep S. Kulkarni, *SONNI: Secure Oblivious Neural
Network Inference* (`arXiv:2504.18974`).

## Main definitions

- `Papers.arxiv_2504_18974.sonniExecute`: full Algorithm 1 protocol execution over a `MultikeyFHE`
  scheme, returning `none` when the provider aborts at Step 14 (`hash₁ ≠ hash₂`) and `some out`
  with the client's unmasked output at Step 16 when `hash₁ = hash₂`.
- `Papers.arxiv_2504_18974.sonniExecuteApprox`: approximate CKKS variant of Algorithm 1 using
  a `UniformQuantizer` to reconcile bounded homomorphic evaluation noise before hashing.

## Main results

- `Papers.arxiv_2504_18974.sonniExecute_liveness_exact`: **Liveness** (Section 4.1,
  `main.tex:282`) — under honest server evaluation and a nowhere-zero random mask, `hash₁ = hash₂`
  holds, the provider does not abort, and the client recovers `f x` identically.
- `Papers.arxiv_2504_18974.sonniExecuteApprox_liveness`: **Approximate CKKS Liveness** (Section
  4.3.2, `main.tex:346-347, 495`) — when FHE evaluation noise on the verification slots stays
  within the `UniformQuantizer` margin, result checking succeeds and every recovered coordinate
  satisfies `|out j - f x j| ≤ η / |rand (σ (Fin.castAdd m j))|`.
- `Papers.arxiv_2504_18974.sonniExecute_abort_of_hash_ne`: **Secure with Abort** (Section 4.1,
  `main.tex:286, 383`) — a hash mismatch causes the provider to abort and withhold the mask.
- `Papers.arxiv_2504_18974.multiplicativeMask_perfectlyHiding`: over a finite field, multiplying
  any nonzero scalar by a uniform nonzero mask produces the same uniform distribution on `Fˣ`,
  explaining why aborting before Step 15 hides nonzero masked outputs.
- `Papers.arxiv_2504_18974.obliviousInference_bound`: **Oblivious Inference** (Section 4.1,
  `main.tex:285`) — a lone server seeing only ciphertexts has distinguishing advantage at most
  the ciphertext indistinguishability error `ε₁`.
-/

public section

namespace Papers.arxiv_2504_18974

open Cslib.Crypto
open Cslib.Probability

/-! ### Algorithm 1: SONNI Protocol Execution -/

/-- Execute **Algorithm 1** (`alg:overview`, `main.tex:355-406`) on an arbitrary server response
ciphertext `serverCt : E.JointCt` (exact arithmetic model over a field `R`):
- Steps 7–10: provider multiplies `serverCt` by `rand`, partially decrypts, and sends to client;
  client combines partial decryptions to obtain `maskedVec` and extracts `g'_c(y)` on slots `S`.
- Steps 11–14: client sends `hash₁ = h(q(g'_c(y)))`; provider compares with `hash₂ = h(q(g'_p(y)))`
  and aborts (`none`) if `hash₁ ≠ hash₂`.
- Steps 15–16: if `hash₁ = hash₂`, provider reveals `rand` and client unmasks and unpermutes the
  client slots to recover `f(x)`. -/
def sonniExecute {d m : ℕ} {R Q D : Type*} [Field R] [DecidableEq D]
    (E : MultikeyFHE d m R) (skC : E.ClientSK) (skP : E.ProviderSK)
    (S : CheckSubset d m) (gY : Fin m → R) (rand : Fin (d + m) → R)
    (quant : (Fin m → R) → Q) (hash : Q → D) (serverCt : E.JointCt) :
    Option (Fin d → R) :=
  let σ := shufflePerm (sortedIndicesOfSubset S)
  let maskedCt := E.mulPlaintext serverCt rand
  let maskedVec := E.combine (E.partialDecClient skC maskedCt) (E.partialDecProvider skP maskedCt)
  let clientCheck : Fin m → R := fun i ↦ maskedVec (σ (Fin.natAdd d i))
  let providerCheck : Fin m → R := fun i ↦ gY i * rand (σ (Fin.natAdd d i))
  if hash (quant clientCheck) = hash (quant providerCheck) then
    some (fun j ↦ unmaskSlots maskedVec rand (σ (Fin.castAdd m j)))
  else
    none

/-- **Liveness (Exact Arithmetic, Section 4.1 `main.tex:282`)**: If the server honestly computes a
multikey ciphertext decrypting to `permuteSlots σ (appendSlotVectors (f x) (g y))` (where `σ` is
the Algorithm 2 permutation for `S`) and every entry of `rand` is nonzero, then SONNI completes
without aborting and the client recovers `f x` identically. -/
theorem sonniExecute_liveness_exact {d m : ℕ} {R Q D : Type*} [Field R] [DecidableEq D]
    (E : MultikeyFHE d m R) {pkC : E.ClientPK} {skC : E.ClientSK}
    {pkP : E.ProviderPK} {skP : E.ProviderSK}
    (hC : E.validClientKey pkC skC) (hP : E.validProviderKey pkP skP)
    (S : CheckSubset d m) (fX : Fin d → R) (gY : Fin m → R) (rand : Fin (d + m) → R)
    (hrand : ∀ i, rand i ≠ 0) (quant : (Fin m → R) → Q) (hash : Q → D)
    (serverCt : E.JointCt)
    (hhonest : E.combine (E.partialDecClient skC serverCt) (E.partialDecProvider skP serverCt) =
      permuteSlots (shufflePerm (sortedIndicesOfSubset S)) (appendSlotVectors fX gY)) :
    sonniExecute E skC skP S gY rand quant hash serverCt = some fX := by
  let σ := shufflePerm (sortedIndicesOfSubset S)
  have hmasked :
      E.combine (E.partialDecClient skC (E.mulPlaintext serverCt rand))
        (E.partialDecProvider skP (E.mulPlaintext serverCt rand)) =
      slotMul (permuteSlots σ (appendSlotVectors fX gY)) rand := by
    rw [E.combine_mulPlaintext hC hP, hhonest]
  have hcheck :
      (fun i : Fin m ↦
        E.combine (E.partialDecClient skC (E.mulPlaintext serverCt rand))
          (E.partialDecProvider skP (E.mulPlaintext serverCt rand)) (σ (Fin.natAdd d i))) =
      (fun i : Fin m ↦ gY i * rand (σ (Fin.natAdd d i))) := by
    funext i
    rw [hmasked, slotMul_apply, permuteSlots_apply_perm, appendSlotVectors_natAdd]
  simp only [sonniExecute]
  change (if hash (quant (fun i ↦
      E.combine (E.partialDecClient skC (E.mulPlaintext serverCt rand))
        (E.partialDecProvider skP (E.mulPlaintext serverCt rand)) (σ (Fin.natAdd d i)))) =
      hash (quant (fun i ↦ gY i * rand (σ (Fin.natAdd d i))))
    then some (fun j ↦ unmaskSlots
      (E.combine (E.partialDecClient skC (E.mulPlaintext serverCt rand))
        (E.partialDecProvider skP (E.mulPlaintext serverCt rand))) rand (σ (Fin.castAdd m j)))
    else none) = some fX
  rw [hcheck, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  congr 1
  funext j
  rw [hmasked, unmaskSlots_slotMul _ _ hrand, permuteSlots_apply_perm, appendSlotVectors_castAdd]

/-- **Secure with Abort (Section 4.1 `main.tex:286`, Algorithm 1 Step 14 `main.tex:383`)**:
Whenever the client's quantized check hash differs from the provider's expected hash, SONNI aborts
and returns `none` (withholding the mask `rand`). -/
theorem sonniExecute_abort_of_hash_ne {d m : ℕ} {R Q D : Type*} [Field R] [DecidableEq D]
    (E : MultikeyFHE d m R) (skC : E.ClientSK) (skP : E.ProviderSK)
    (S : CheckSubset d m) (gY : Fin m → R) (rand : Fin (d + m) → R)
    (quant : (Fin m → R) → Q) (hash : Q → D) (serverCt : E.JointCt)
    (hne :
      let σ := shufflePerm (sortedIndicesOfSubset S)
      let maskedCt := E.mulPlaintext serverCt rand
      let maskedVec :=
        E.combine (E.partialDecClient skC maskedCt) (E.partialDecProvider skP maskedCt)
      hash (quant (fun i ↦ maskedVec (σ (Fin.natAdd d i)))) ≠
        hash (quant (fun i ↦ gY i * rand (σ (Fin.natAdd d i))))) :
    sonniExecute E skC skP S gY rand quant hash serverCt = none := by
  simp only [sonniExecute]
  exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)

/-! ### Approximate CKKS Execution with Uniform Quantization (Section 4.3.2) -/

/-- Approximate CKKS execution of SONNI Steps 10–16 (`main.tex:346-352, 495`): given the client's
jointly decrypted (noisy) masked vector `maskedClient : Fin (d + m) → ℝ`, quantize the check
slots via `q : UniformQuantizer`, verify `hash (q.quantizeVec g'_c) = hash (q.quantizeVec g'_p)`,
and unmask `f(x)` if the hash check succeeds. -/
noncomputable def sonniExecuteApprox {d m : ℕ} {D : Type*} [DecidableEq D]
    (S : CheckSubset d m) (gY : Fin m → ℝ) (rand : Fin (d + m) → ℝ)
    (q : UniformQuantizer) (hash : (Fin m → ℤ) → D)
    (maskedClient : Fin (d + m) → ℝ) : Option (Fin d → ℝ) :=
  let σ := shufflePerm (sortedIndicesOfSubset S)
  let clientCheck : Fin m → ℝ := fun i ↦ maskedClient (σ (Fin.natAdd d i))
  let providerCheck : Fin m → ℝ := fun i ↦ gY i * rand (σ (Fin.natAdd d i))
  if hash (q.quantizeVec clientCheck) = hash (q.quantizeVec providerCheck) then
    some (fun j ↦ unmaskSlots maskedClient rand (σ (Fin.castAdd m j)))
  else
    none

/-- **Approximate CKKS Liveness and Error Bound (Section 4.3.2 `main.tex:346-347, 495`)**:
Suppose the client's decrypted masked vector `maskedClient` approximates the exact masked vector
`slotMul (permuteSlots σ (appendSlotVectors fX gY)) rand` within additive noise `η`, and every
verification coordinate lies within the uniform quantization tolerance margin. Then SONNI does not
abort, and every recovered client output coordinate `out j` satisfies
`|out j - fX j| ≤ η / |rand (σ (Fin.castAdd m j))|`. -/
theorem sonniExecuteApprox_liveness {d m : ℕ} {D : Type*} [DecidableEq D]
    (S : CheckSubset d m) (fX : Fin d → ℝ) (gY : Fin m → ℝ) (rand : Fin (d + m) → ℝ)
    (q : UniformQuantizer) (hash : (Fin m → ℤ) → D) (maskedClient : Fin (d + m) → ℝ)
    (centers : Fin m → ℤ) {η : ℝ}
    (hrand : ∀ i, rand i ≠ 0)
    (hnoise : ∀ i,
      |maskedClient i -
        permuteSlots (shufflePerm (sortedIndicesOfSubset S)) (appendSlotVectors fX gY) i *
          rand i| ≤ η)
    (hmargin : ∀ i : Fin m,
      let σ := shufflePerm (sortedIndicesOfSubset S)
      |gY i * rand (σ (Fin.natAdd d i)) - (centers i : ℝ) * q.step| +
        |maskedClient (σ (Fin.natAdd d i)) - gY i * rand (σ (Fin.natAdd d i))| < q.step / 2) :
    ∃ out : Fin d → ℝ,
      sonniExecuteApprox S gY rand q hash maskedClient = some out ∧
      ∀ j : Fin d,
        |out j - fX j| ≤
          η / |rand (shufflePerm (sortedIndicesOfSubset S) (Fin.castAdd m j))| := by
  let σ := shufflePerm (sortedIndicesOfSubset S)
  have hq :
      q.quantizeVec (fun i : Fin m ↦ maskedClient (σ (Fin.natAdd d i))) =
        q.quantizeVec (fun i : Fin m ↦ gY i * rand (σ (Fin.natAdd d i))) :=
    q.quantizeVec_eq_of_noise_lt
      (fun i ↦ gY i * rand (σ (Fin.natAdd d i)))
      (fun i ↦ maskedClient (σ (Fin.natAdd d i)))
      centers hmargin
  refine ⟨fun j ↦ unmaskSlots maskedClient rand (σ (Fin.castAdd m j)), ?_, ?_⟩
  · simp only [sonniExecuteApprox]
    change (if hash (q.quantizeVec (fun i ↦ maskedClient (σ (Fin.natAdd d i)))) =
        hash (q.quantizeVec (fun i ↦ gY i * rand (σ (Fin.natAdd d i))))
      then some (fun j ↦ unmaskSlots maskedClient rand (σ (Fin.castAdd m j)))
      else none) = some _
    rw [hq, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  · intro j
    have hbound := unmaskSlots_approx_error
      (permuteSlots σ (appendSlotVectors fX gY)) maskedClient rand (σ (Fin.castAdd m j))
      (hrand _) (hnoise (σ (Fin.castAdd m j)))
    rw [permuteSlots_apply_perm, appendSlotVectors_castAdd] at hbound
    exact hbound

/-! ### Multiplicative Masking Privacy on Abort (Algorithm 1 Steps 7–15) -/

/-- Over any field `F` with finite unit group `Fˣ`, multiplying a nonzero value `a ≠ 0` by a
uniform random unit `r ← Uniform(Fˣ)` produces the exact uniform distribution on `Fˣ`, independent
of `a`. Thus, when the provider aborts at Step 14 and withholds `rand`, the masked vector
`f'(x) = f(x) * rand` reveals no information about any nonzero coordinate of `f(x)` (Section 4.1,
`main.tex:286, 374`). -/
theorem multiplicativeMask_uniform {F : Type*} [Field F] [Fintype Fˣ]
    (a : F) (ha : a ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype Fˣ).map (fun r : Fˣ ↦ Units.mk0 a ha * r) =
      Cslib.Probability.PMF.uniformOfFintype Fˣ :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (Units.mk0 a ha))

/-- Perfect hiding of nonzero values under uniform nonzero multiplicative masking: any two
nonzero values `a, b : F` induce identically distributed masked outputs under `Uniform(Fˣ)`. -/
theorem multiplicativeMask_perfectlyHiding {F : Type*} [Field F] [Fintype Fˣ]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype Fˣ).map (fun r : Fˣ ↦ a * (r : F)) =
      (Cslib.Probability.PMF.uniformOfFintype Fˣ).map (fun r : Fˣ ↦ b * (r : F)) := by
  have hfactor : ∀ (c : F) (hc : c ≠ 0),
      (Cslib.Probability.PMF.uniformOfFintype Fˣ).map (fun r : Fˣ ↦ c * (r : F)) =
        ((Cslib.Probability.PMF.uniformOfFintype Fˣ).map
          (fun r : Fˣ ↦ Units.mk0 c hc * r)).map (fun u : Fˣ ↦ (u : F)) := by
    intro c hc
    rw [PMF.map_comp]
    rfl
  rw [hfactor a ha, hfactor b hb, multiplicativeMask_uniform a ha, multiplicativeMask_uniform b hb]

/-! ### Oblivious Inference Against a Lone Server (Section 4.1, `main.tex:285`) -/

/-- **Oblivious Inference (Section 4.1 `main.tex:285`)**: A lone server observing only ciphertexts
drawn from distributions `view₀, view₁ : PMF View` that are within statistical distance `ε₁`
(or indistinguishability bound `ε₁`) has advantage at most `ε₁` in distinguishing `(x₀, f₀)` from
`(x₁, f₁)` for any probabilistic server test `dist : View → Game`. -/
theorem obliviousInference_bound {View : Type} {view₀ view₁ : PMF View} {ε₁ : NNReal}
    (hclose : CloseTo view₀ view₁ ε₁) (dist : View → Game) :
    Game.advantage (view₀.bind dist) (view₁.bind dist) ≤ ε₁ :=
  Game.advantage_bind_le_of_closeTo hclose dist

end Papers.arxiv_2504_18974
