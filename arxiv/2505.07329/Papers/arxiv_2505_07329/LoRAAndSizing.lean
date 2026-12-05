module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Frery, Roman Bredehoft, Jakub
   Klemsa, Arthur Meyre, Andrei Stoian, "Private LoRA Fine-tuning of Open-Source LLMs with
   Homomorphic Encryption", arXiv:2505.07329, https://arxiv.org/abs/2505.07329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_07329.EncVecMatMul
public import Papers.arxiv_2505_07329.Quantization
public import Papers.arxiv_2505_07329.RLWE
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split LoRA Linear Layers, Communication Expansion, and Client FLOP Sizing

Formalizes Sections 2.1 (`Low-Rank Adaptation`, `main.tex:93`), 4.1 (`LoRA Fine-tuning`,
`main.tex:156-166`, Eq. `eq:lora`), 4.4 (`Cryptosystem Parameters`, `main.tex:249-278`, Table 1),
and 4.6 (`Client-Side Computation Sizing`, `main.tex:303-325`, Eq. `eq:client_comp`) of
arXiv:2505.07329, together with exact witnesses for arithmetic discrepancies between Table 1 /
Eq. `eq:client_comp` and Section 6.3 (`main.tex:499-515`).
-/

public section

namespace Papers.arxiv_2505_07329

open scoped Matrix

/-! ### Split LoRA Linear Layer (Section 2.1 & Section 4.1, Eq. `eq:lora`) -/

/-- Standard LoRA-adapted linear layer `(W + U D) x + b` (`main.tex:93`). -/
def loraLinear {R : Type*} [CommRing R] {dIn dOut r : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) R) (U : Matrix (Fin dOut) (Fin r) R)
    (D : Matrix (Fin r) (Fin dIn) R) (b : Fin dOut → R) (x : Fin dIn → R) : Fin dOut → R :=
  (W + U * D) *ᵥ x + b

/-- Client-server split LoRA computation `serverOut + (U (D x) + b)`
(Eq. `eq:lora`, `main.tex:159-163`), where the server produces encrypted `W x` and the client
computes `U (D x) + b` locally. -/
def splitLoraLinear {R : Type*} [CommRing R] {dIn dOut r : ℕ}
    (serverOut : Fin dOut → R) (U : Matrix (Fin dOut) (Fin r) R)
    (D : Matrix (Fin r) (Fin dIn) R) (b : Fin dOut → R) (x : Fin dIn → R) : Fin dOut → R :=
  serverOut + (U *ᵥ (D *ᵥ x) + b)

/-- Coordinate value of `splitLoraLinear` at output index `j`. -/
theorem splitLoraLinear_coord {R : Type*} [CommRing R] {dIn dOut r : ℕ}
    (serverOut : Fin dOut → R) (U : Matrix (Fin dOut) (Fin r) R)
    (D : Matrix (Fin r) (Fin dIn) R) (b : Fin dOut → R) (x : Fin dIn → R) (j : Fin dOut) :
    splitLoraLinear serverOut U D b x j =
      serverOut j + ((U *ᵥ (D *ᵥ x)) j + b j) := by
  rfl

/-- Algebraic correctness of the LoRA client-server split (Eq. `eq:lora`, `main.tex:159-163`):
combining the decrypted server result `W *ᵥ x` with the local LoRA update `U *ᵥ (D *ᵥ x) + b`
recovers `(W + U * D) *ᵥ x + b`. -/
theorem splitLoraLinear_eq_loraLinear {R : Type*} [CommRing R] {dIn dOut r : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) R) (U : Matrix (Fin dOut) (Fin r) R)
    (D : Matrix (Fin r) (Fin dIn) R) (b : Fin dOut → R) (x : Fin dIn → R) :
    splitLoraLinear (W *ᵥ x) U D b x = loraLinear W U D b x := by
  simp only [splitLoraLinear, loraLinear, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Number of trainable LoRA parameters `r · (dIn + dOut)` for a `dOut × dIn` weight matrix
(`main.tex:93`). -/
def loraParamCount (r dIn dOut : ℕ) : ℕ :=
  r * (dIn + dOut)

/-- When `2 · r < min dIn dOut` (with positive dimensions), the LoRA adapter has strictly fewer
parameters than the full `dOut × dIn` weight matrix (`main.tex:93`). -/
theorem loraParamCount_lt_full {r dIn dOut : ℕ} (hIn : 0 < dIn) (hOut : 0 < dOut)
    (hr : 2 * r < min dIn dOut) :
    loraParamCount r dIn dOut < dIn * dOut := by
  have hrIn : 2 * r < dIn := lt_of_lt_of_le hr (min_le_left _ _)
  have hrOut : 2 * r < dOut := lt_of_lt_of_le hr (min_le_right _ _)
  rw [loraParamCount]
  nlinarith

/-- For Llama-3.2-1B attention projections (`d = 2048, r = 8`), LoRA parameters account for
strictly less than `1%` of the base weight matrix (`main.tex:165`). -/
theorem loraParamCount_llama_lt_one_percent :
    100 * loraParamCount 8 2048 2048 < 2048 * 2048 := by
  norm_num [loraParamCount]

/-- End-to-end correctness of the quantized split-LoRA linear layer combining Sections 4.1, 4.2,
and 4.3 (`main.tex:159-244`): if `q = Δ · p` with `0 < Δ, 0 < p`, the server computes `packRotate`
over `encDotProduct` on symmetrically quantized `W_q, x_q`, and the integer phase of each output
slot `j < dOut` has noise `|2 · e_j| < Δ` with exact integer inner product `m_j = (W_q *ᵥ x_q) j`
recovering `m_j` after decoding, then scaling the decoded integer output by `sX · sW` and adding
client-side `U (D x_f) + b` reproduces the exact quantized LoRA forward pass. -/
theorem splitLora_endToEnd_quantized_correct {p Δ dIn dOut N l r : ℕ}
    (hp : 0 < p) (hΔ : 0 < Δ) (hN : 0 < N) (hdOut : dOut ≤ N)
    (decomp : ZMod (Δ * p) → Fin l → ℤ) (g : Fin l → ZMod (Δ * p))
    (hdecomp : ∀ u, ∑ t : Fin l, (decomp u t : ZMod (Δ * p)) * g t = u)
    (S S' : Cslib.Negacyclic (ZMod (Δ * p)) N)
    (ksk : KeySwitchKey (Δ * p) N N l)
    (noiseKSK : Fin N → Fin l → Cslib.Negacyclic (ZMod (Δ * p)) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t + algebraMap (ZMod (Δ * p)) _ (g t * S.coeffs i))
    (WInt : Matrix (Fin dOut) (Fin dIn) ℤ) (xInt : Fin dIn → ℤ)
    (encBlocks : Fin (numBlocks dIn N) → RLWECiphertext (Δ * p) N)
    (E : Fin (numBlocks dIn N) → Cslib.Negacyclic (ZMod (Δ * p)) N)
    (hphase : ∀ i, (encBlocks i).phase S =
      E i + (Δ : ZMod (Δ * p)) •
        encodeInputBlock dIn N (fun t => (xInt t : ZMod (Δ * p))) i.val)
    (totalNoiseInt : Fin dOut → ℤ)
    (hnoiseCast : ∀ j : Fin dOut,
      ((∑ i : Fin (numBlocks dIn N),
          (E i * encodeWeightBlockRev dIn N
            (fun t => (WInt j t : ZMod (Δ * p))) i.val).coeffs ⟨N - 1, by omega⟩) -
        ((∑ j' : Fin dOut,
          (∑ i : Fin N, ∑ t : Fin l,
              (decomp ((encDotProduct hN encBlocks
                (fun k => (WInt j' k : ZMod (Δ * p)))).mask i) t : ZMod (Δ * p)) •
                noiseKSK i t) *
            (negacyclicX (ZMod (Δ * p)) N) ^ j'.val).coeffs ⟨j.val, lt_of_lt_of_le j.isLt hdOut⟩)) =
        (totalNoiseInt j : ZMod (Δ * p)))
    (hnoiseBound : ∀ j : Fin dOut, 2 * |totalNoiseInt j| < (Δ : ℤ))
    (sX sW : ℝ) (U : Matrix (Fin dOut) (Fin r) ℝ) (D : Matrix (Fin r) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (xReal : Fin dIn → ℝ) :
    let ctOut := packRotate decomp ksk (fun j =>
      encDotProduct hN encBlocks (fun t => (WInt j t : ZMod (Δ * p))))
    (∀ j : Fin dOut,
      ZMod.modulusSwitch p
        ((ctOut.phase S').coeffs ⟨j.val, lt_of_lt_of_le j.isLt hdOut⟩) =
        (((WInt *ᵥ xInt) j : ℤ) : ZMod p)) ∧
    splitLoraLinear (fun j => sX * sW * (((WInt *ᵥ xInt) j : ℤ) : ℝ)) U D b xReal =
      splitLoraLinear
        (Matrix.of (fun j t => symDequantize sW (WInt j t)) *ᵥ (fun t => symDequantize sX (xInt t)))
        U D b xReal := by
  constructor
  · intro j
    let WZ : Matrix (Fin dOut) (Fin dIn) (ZMod (Δ * p)) := WInt.map Int.cast
    let xZ : Fin dIn → ZMod (Δ * p) := fun t => (xInt t : ZMod (Δ * p))
    have hpack := encVecMatMul_preModSwitch_phase hN hdOut decomp g hdecomp S S'
      (Δ : ZMod (Δ * p)) ksk noiseKSK hksk WZ xZ encBlocks E hphase
    have hjlt : j.val < N := lt_of_lt_of_le j.isLt hdOut
    have hcoeff := congrArg (fun poly : Cslib.Negacyclic (ZMod (Δ * p)) N =>
      poly.coeffs ⟨j.val, hjlt⟩) hpack
    simp only [Cslib.Negacyclic.coeffs_add, Cslib.Negacyclic.coeffs_smul,
      Cslib.Negacyclic.coeffs_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, j.isLt, ↓reduceDIte] at hcoeff
    have hWZ : (WZ *ᵥ xZ) j = (((WInt *ᵥ xInt) j : ℤ) : ZMod (Δ * p)) := by
      simp [WZ, xZ, Matrix.mulVec, dotProduct]
    have hct_eq :
        ((packRotate decomp ksk (fun j' =>
            encDotProduct hN encBlocks (fun t => (WInt j' t : ZMod (Δ * p))))).phase S').coeffs
          ⟨j.val, hjlt⟩ =
        (((Δ : ℤ) * (WInt *ᵥ xInt) j + totalNoiseInt j : ℤ) : ZMod (Δ * p)) := by
      have hsame : (fun j' => encDotProduct hN encBlocks (WZ j')) =
          (fun j' => encDotProduct hN encBlocks (fun t => (WInt j' t : ZMod (Δ * p)))) := by
        rfl
      rw [← hsame, hcoeff, hWZ]
      have hnoise := hnoiseCast j
      push_cast
      rw [← hnoise]
      rfl
    rw [hct_eq]
    exact decode_exact_of_noise_lt hp hΔ ((WInt *ᵥ xInt) j) (totalNoiseInt j) (hnoiseBound j)
  · congr 1
    ext j
    have hsym := symmetric_dotProduct_eq sX sW xInt (WInt j)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hcomm :
        (∑ i : Fin dIn, symDequantize sW (WInt j i) * symDequantize sX (xInt i)) =
          ∑ i : Fin dIn, symDequantize sX (xInt i) * symDequantize sW (WInt j i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hsym]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Cryptosystem Parameters & Communication Expansion (`main.tex:249-278`, Table 1) -/

/-- Transmitted input RLWE ciphertext size in bytes using PRNG mask compression:
`seedBits / 8 + N · qInBits / 8` (`main.tex:114, 276`). -/
def inputCiphertextBytes (N seedBits qInBits : ℕ) : ℚ :=
  ((seedBits : ℚ) + (N : ℚ) * (qInBits : ℚ)) / 8

/-- Plaintext input block size in bytes for `N` values at `plainBits` bits each
(`main.tex:276`). -/
def inputPlaintextBytes (N plainBits : ℕ) : ℚ :=
  ((N : ℚ) * (plainBits : ℚ)) / 8

/-- Input communication expansion factor (`main.tex:276`). -/
def inputExpansionFactor (N seedBits qInBits plainBits : ℕ) : ℚ :=
  inputCiphertextBytes N seedBits qInBits / inputPlaintextBytes N plainBits

/-- Transmitted output RLWE ciphertext size in bytes for full `(A', B')` at modulus `qOutBits`
(`main.tex:277`). -/
def outputCiphertextBytes (N qOutBits : ℕ) : ℚ :=
  2 * ((N : ℚ) * (qOutBits : ℚ) / 8)

/-- Effective output plaintext information size in bytes for `N` values with `γ` noise-free MSBs
(`main.tex:277`). -/
def outputEffectivePlaintextBytes (N gamma : ℕ) : ℚ :=
  ((N : ℚ) * (gamma : ℚ)) / 8

/-- Output communication expansion factor (`main.tex:277`). -/
def outputExpansionFactor (N qOutBits gamma : ℕ) : ℚ :=
  outputCiphertextBytes N qOutBits / outputEffectivePlaintextBytes N gamma

/-- The output communication expansion factor simplifies to `2 · qOutBits / γ`, independent of
polynomial degree `N` (`main.tex:277`). -/
theorem outputExpansionFactor_eq {N qOutBits gamma : ℕ} (hN : 0 < N) (hγ : 0 < gamma) :
    outputExpansionFactor N qOutBits gamma = (2 * (qOutBits : ℚ)) / (gamma : ℚ) := by
  rw [outputExpansionFactor, outputCiphertextBytes, outputEffectivePlaintextBytes]
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hγ' : (gamma : ℚ) ≠ 0 := by exact_mod_cast hγ.ne'
  field_simp [hN', hγ']

/-- Exact Table 1 input communication expansion (`N = 2048, seed = 64 bits, q_in = 39 bits`, 8-bit
plaintexts; `main.tex:276`): `9992` bytes / `2048` bytes = `1249 / 256 ∈ (4.87, 4.88)`. -/
theorem table1_input_expansion :
    inputCiphertextBytes 2048 64 39 = 9992 ∧
    inputPlaintextBytes 2048 8 = 2048 ∧
    inputExpansionFactor 2048 64 39 8 = 1249 / 256 ∧
    (487 : ℚ) / 100 < inputExpansionFactor 2048 64 39 8 ∧
    inputExpansionFactor 2048 64 39 8 < (488 : ℚ) / 100 := by
  norm_num [inputCiphertextBytes, inputPlaintextBytes, inputExpansionFactor]

/-- Exact Table 1 output communication expansion (`N = 2048, q_out = 26 bits, γ = 12`;
`main.tex:277`): `13312` bytes / `3072` bytes = `13 / 3 ∈ (4.33, 4.34)`. -/
theorem table1_output_expansion :
    outputCiphertextBytes 2048 26 = 13312 ∧
    outputEffectivePlaintextBytes 2048 12 = 3072 ∧
    outputExpansionFactor 2048 26 12 = 13 / 3 ∧
    (433 : ℚ) / 100 < outputExpansionFactor 2048 26 12 ∧
    outputExpansionFactor 2048 26 12 < (434 : ℚ) / 100 := by
  norm_num [outputCiphertextBytes, outputEffectivePlaintextBytes, outputExpansionFactor]

/-- Formalization note witness (`main.tex:513` vs `main.tex:277`):
for `16` tokens (`1` block/token) at Table 1 parameters (`N = 2048, q_out = 26`), a full
two-component RLWE output ciphertext `(A', B')` transfers `16 * 13312 = 212992` bytes (`≈ 213`
kB), whereas Section 6.3 (`main.tex:513`) multiplies by the single-component size `6656` bytes
(`16 * 6656 = 106496 ≠ 212992`). -/
theorem server_to_client_transfer_discrepancy :
    16 * outputCiphertextBytes 2048 26 = 212992 ∧
    (16 : ℚ) * 6656 = 106496 ∧
    16 * outputCiphertextBytes 2048 26 ≠ (16 : ℚ) * 6656 := by
  norm_num [outputCiphertextBytes]

/-- Overflow-freedom dot-product magnitude bound for symmetric signed 8-bit inputs (`|x_i|, |w_i|
≤ 127`, `main.tex:251, 262`): `|x ⬝ᵥ w| ≤ dIn · 16129`. For `dIn ≤ 2048`, this stays strictly
below `2^26` (signed 27-bit range), and for `dIn ≤ 8192`, it stays strictly below `2^27`. -/
theorem signed8Bit_dotProduct_bound {dIn : ℕ} (x w : Fin dIn → ℤ)
    (hx : ∀ i, |x i| ≤ 127) (hw : ∀ i, |w i| ≤ 127) :
    |x ⬝ᵥ w| ≤ (dIn : ℤ) * 16129 := by
  rw [dotProduct]
  calc
    |∑ i : Fin dIn, x i * w i| ≤ ∑ i : Fin dIn, |x i * w i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin dIn, (16129 : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        calc
          |x i| * |w i| ≤ 127 * 127 := mul_le_mul (hx i) (hw i) (abs_nonneg _) (by norm_num)
          _ = 16129 := by norm_num
    _ = (dIn : ℤ) * 16129 := by simp

/-- Table 1 bit-budget comparison (`β = 27`, `main.tex:251, 262`):
`2048 * 16129 < 2^26` (fits signed 27-bit) and `8192 * 16129 < 2^27` (fits 27-bit magnitude). -/
theorem table1_overflow_margins :
    (2048 : ℤ) * 16129 < 2 ^ 26 ∧ (8192 : ℤ) * 16129 < 2 ^ 27 := by
  norm_num

/-! ### Client-Side Computation Sizing (Section 4.6, Eq. `eq:client_comp`, `main.tex:303-325`) -/

/-- Non-LoRA client multi-head attention FLOPs per layer (`main.tex:309`): `2 · d · C^2`. -/
def mhaFlops (d C : ℕ) : ℕ :=
  2 * d * C ^ 2

/-- Approximate FLOPs for a single LoRA adapter application `U (D x)` (`main.tex:310`):
`2 · r · (dIn + dOut)`. -/
def loraAdapterFlops (r dIn dOut : ℕ) : ℕ :=
  2 * r * (dIn + dOut)

/-- Exact multiply-add count for `D x` and `U (D x)` (`r · dIn + r · (dIn - 1) + dOut · r +
dOut · (r - 1)`, `main.tex:310`) is bounded above by `loraAdapterFlops r dIn dOut`. -/
theorem loraAdapterExactOps_le (r dIn dOut : ℕ) :
    r * dIn + r * (dIn - 1) + dOut * r + dOut * (r - 1) ≤ loraAdapterFlops r dIn dOut := by
  have h1 : r * (dIn - 1) ≤ r * dIn := Nat.mul_le_mul_left r (Nat.sub_le dIn 1)
  have h2 : dOut * (r - 1) ≤ dOut * r := Nat.mul_le_mul_left dOut (Nat.sub_le r 1)
  rw [loraAdapterFlops]
  linarith

/-- Attention LoRA FLOPs per layer across `W_Q, W_K, W_V, W_proj` (`main.tex:313`). -/
def attnLoraFlops (d r : ℕ) : ℕ :=
  4 * loraAdapterFlops r d d

/-- Llama-style FFN LoRA FLOPs per layer across `W_gate, W_up, W_down` (`main.tex:314`). -/
def ffnLoraFlops (d m r : ℕ) : ℕ :=
  2 * loraAdapterFlops r d m + loraAdapterFlops r m d

/-- Combined forward-pass client FLOPs per layer (`main.tex:315, 319`). -/
def forwardLayerFlops (d m r C : ℕ) : ℕ :=
  mhaFlops d C + attnLoraFlops d r + ffnLoraFlops d m r

/-- Total forward + backward client FLOPs across `nLayers` under the paper's stated rule of thumb
that backward requires `2×` the forward pass (`1 + 2 = 3` times forward, `main.tex:319, 500`). -/
def clientTrainingFlops (nLayers d m r C : ℕ) : ℕ :=
  3 * nLayers * forwardLayerFlops d m r C

/-- Literal expression printed in Eq. `eq:client_comp` (`main.tex:322`), which writes factor `2`
instead of `3 = 1 + 2`. -/
def clientFlopsEq9 (nLayers d m r C : ℕ) : ℕ :=
  2 * nLayers * forwardLayerFlops d m r C

/-- Attention LoRA FLOPs per layer equal `16 · d · r` (`main.tex:313`). -/
theorem attnLoraFlops_eq (d r : ℕ) :
    attnLoraFlops d r = 16 * d * r := by
  simp only [attnLoraFlops, loraAdapterFlops]
  ring

/-- FFN LoRA FLOPs per layer equal `6 · r · d + 6 · r · m` (`main.tex:314`). -/
theorem ffnLoraFlops_eq (d m r : ℕ) :
    ffnLoraFlops d m r = 6 * r * d + 6 * r * m := by
  simp only [ffnLoraFlops, loraAdapterFlops]
  ring

/-- Forward-pass client FLOPs per layer equal `2 · d · C^2 + 22 · d · r + 6 · m · r`
(`main.tex:315, 319`). -/
theorem forwardLayerFlops_eq (d m r C : ℕ) :
    forwardLayerFlops d m r C = 2 * d * C ^ 2 + 22 * d * r + 6 * m * r := by
  simp only [forwardLayerFlops, mhaFlops, attnLoraFlops_eq, ffnLoraFlops_eq]
  ring

/-- Combining `1×` forward pass with `2×` backward pass gives `3 · nLayers · forwardLayerFlops`
(`main.tex:319, 500`). -/
theorem clientTrainingFlops_eq_forward_add_two_backward (nLayers d m r C : ℕ) :
    nLayers * (forwardLayerFlops d m r C + 2 * forwardLayerFlops d m r C) =
      clientTrainingFlops nLayers d m r C := by
  rw [clientTrainingFlops]
  ring

/-- Exact Llama-3.2-1B client FLOP calculation (`nLayers = 16, d = 2048, m = 8192, r = 8, C = 16`,
`main.tex:497-502`): per-layer forward FLOPs equal `1,802,240`, and forward + `2×` backward
across 16 layers equals `48 × 1,802,240 = 86,507,520 ≈ 86.5 × 10^6` FLOPs. -/
theorem llama1B_client_flops_values :
    mhaFlops 2048 16 = 1048576 ∧
    attnLoraFlops 2048 8 + 6 * 8 * 2048 = 360448 ∧
    6 * 8192 * 8 = 393216 ∧
    forwardLayerFlops 2048 8192 8 16 = 1802240 ∧
    clientTrainingFlops 16 2048 8192 8 16 = 86507520 := by
  norm_num [mhaFlops, attnLoraFlops, ffnLoraFlops, loraAdapterFlops, forwardLayerFlops,
    clientTrainingFlops]

/-- Formalization note witness (`main.tex:319-323, 499-501`):
Eq. `eq:client_comp` (`main.tex:322`) and `main.tex:499` print a leading factor `2 × nLayers`,
which evaluates to `32 × 1,802,240 = 57,671,680` at Llama-3.2-1B parameters rather than the
`48 × 1,802,240 = 86,507,520` computed on the very next line (`main.tex:500-501`) using the
forward + `2×` backward factor `3 × 16 = 48`. -/
theorem clientFlops_eq9_factor_discrepancy :
    clientFlopsEq9 16 2048 8192 8 16 = 57671680 ∧
    clientFlopsEq9 16 2048 8192 8 16 ≠ clientTrainingFlops 16 2048 8192 8 16 := by
  norm_num [clientFlopsEq9, clientTrainingFlops, forwardLayerFlops, mhaFlops, attnLoraFlops,
    ffnLoraFlops, loraAdapterFlops]

end Papers.arxiv_2505_07329
