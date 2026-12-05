module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Sekhar Sanaboina, "A Novel
   Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images", arXiv:2503.22683,
   https://arxiv.org/abs/2503.22683. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22683.Cipher
public import Papers.arxiv_2503_22683.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Histogram Analysis, MSE, and PSNR (`arXiv:2503.22683`)

Formalizes the image quality and statistical evaluation metrics from Section IV of
`arXiv:2503.22683` (`paper.md:165-267`): pixel intensity histograms, Mean Squared Error
(Equation (9)), Peak Signal-to-Noise Ratio (Equation (10)), Table 1–3 monotonicity and
numerical checks, and concrete non-degenerate intended-domain witnesses.

## Main results

- **Histogram analysis (`paper.md:165-168`)**:
  - `sum_histogram`: total histogram mass equals `H * W`.
  - `histogram_comp_perm`: pure pixel permutation preserves the histogram identically (why
    diffusion is required to flatten histograms).
  - `histogram_xor_const`: constant XOR masks merely permute histogram bins.
  - `sum_histogram_uniform_mask`: exact uniform average histogram `(H * W) / 256` per intensity
    under one-time uniform second-stage masking.
- **MSE theory (Equation (9), `paper.md:199`)**:
  - `mse_nonneg`, `mse_symm`, `mse_self`, `mse_eq_zero_iff`, `mse_pos_iff`.
  - `mse_le_max`, `mse_zero_all255`: sharp upper bound `MSE ≤ 255² = 65025`.
  - `mse_comp_perm`: permutation invariance.
  - `mse_decrypt_encrypt`: exact `MSE = 0` for Algorithm 2 decryption (Table 1, `paper.md:214`).
  - `mse_expected_uniform`, `mse_expected_uniform_zero_image`: exact closed-form average MSE
    against uniformly random ciphertexts (`21717.5` for an all-black image, matching the MRI
    scale `20511.98` in Table 1).
- **PSNR theory (Equation (10), `paper.md:206`, Tables 1–3)**:
  - `psnr_nonneg`, `psnr_symm`, `psnr_self`, `psnr_eq_top_iff`.
  - `psnr_decrypt_encrypt`: exact `PSNR = ⊤` (`∞`) for Algorithm 2 decryption (Table 1,
    `paper.md:215`).
  - `psnr_strictAnti_of_mse_lt`: strict antitonicity of PSNR in MSE (Formalization Note 4).
  - `table1_psnr_bounds`: certified rational bounds verifying `5.0 < PSNR < 5.05` for Table 1's
    reported encrypted MSE `20511.97642481502`.
- **Non-degenerate intended-domain witness**:
  - `sampleMedicalPatch`, `concrete_medical_patch_witness`: `2 × 2` grayscale patch with distinct
    intensities `{0, 64, 192, 255}` encrypted and decrypted under `deriveKey 2 3 paperChaoticSeed`.
-/

public section

namespace Papers.arxiv_2503_22683

/-! ### Histogram Properties (Section IV, `paper.md:165-168`) -/

/-- The sum of histogram bin counts over all 256 grayscale intensities equals `H * W`. -/
theorem sum_histogram {H W : ℕ} (I : GrayImage H W) :
    ∑ v : BitVec 8, histogram I v = H * W := by
  have hcard : (Finset.univ : Finset (Fin H × Fin W)).card =
      ∑ v ∈ (Finset.univ : Finset (BitVec 8)),
        (Finset.univ.filter (fun p : Fin H × Fin W ↦ I p = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := I) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  simpa only [histogram_eq_card] using hcard.symm

/-- Pure pixel permutation leaves the grayscale intensity histogram completely unchanged. -/
theorem histogram_comp_perm {H W : ℕ} (I : GrayImage H W) (σ : Equiv.Perm (Fin H × Fin W))
    (v : BitVec 8) :
    histogram (I ∘ σ) v = histogram I v := by
  rw [histogram_eq_card, histogram_eq_card]
  refine Finset.card_bij (fun p _ ↦ σ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact σ.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨σ.symm q, ?_, Equiv.apply_symm_apply σ q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hq

/-- XORing every pixel with a constant byte `c` permutes histogram bins via `v ↦ v ⊕ c`. -/
theorem histogram_xor_const {H W : ℕ} (I : GrayImage H W) (c v : BitVec 8) :
    histogram (fun p ↦ I p ^^^ c) v = histogram I (v ^^^ c) := by
  rw [histogram_eq_card, histogram_eq_card]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [← h, BitVec.xor_assoc]
    simp
  · intro h
    rw [h, BitVec.xor_assoc]
    simp

/-- Summing `histogram C v` over all `H × W` grayscale images `C` is independent of the target
intensity `v`. -/
theorem sum_histogram_allImages_eq {H W : ℕ} (v w : BitVec 8) :
    ∑ C : GrayImage H W, histogram C v = ∑ C : GrayImage H W, histogram C w := by
  let c : BitVec 8 := v ^^^ w
  let e : Equiv.Perm (GrayImage H W) :=
    { toFun := fun C p ↦ C p ^^^ c
      invFun := fun C p ↦ C p ^^^ c
      left_inv := fun C ↦ by funext p; simp [BitVec.xor_assoc]
      right_inv := fun C ↦ by funext p; simp [BitVec.xor_assoc] }
  refine Fintype.sum_equiv e _ _ (fun C ↦ ?_)
  change histogram C v = histogram (fun p ↦ C p ^^^ c) w
  rw [histogram_xor_const]
  have hwc : w ^^^ c = v := by
    simp only [c]
    rw [BitVec.xor_comm v w, ← BitVec.xor_assoc]
    simp
  rw [hwc]

/-- Exact cardinality of `BitVec 8`. -/
private lemma card_bitVec8 : Fintype.card (BitVec 8) = 256 := by
  let e : BitVec 8 ≃ Fin 256 :=
    { toFun := fun v ↦ ⟨v.toNat, v.isLt⟩
      invFun := fun i ↦ BitVec.ofNat 8 i.val
      left_inv := fun v ↦ BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt v.isLt)
      right_inv := fun i ↦ Fin.ext (by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt i.isLt) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exact uniform expected histogram under one-time uniform second-stage masking: for every
grayscale level `v : BitVec 8`, `256` times the sum of `histogram (encrypt ...) v` over all
second-stage mask pairs equals `card(MaskSpace) * (H * W)` (i.e., exact average `(H * W) / 256`
per intensity level). -/
theorem sum_histogram_uniform_mask {H W m k : ℕ} (hHW : H * W = 2 * m)
    (base : ScrambleKey m k) (P : GrayImage H W) (v : BitVec 8) :
    256 * ∑ u : (Fin m → BitVec 8) × (Fin m → BitVec 8),
        histogram (encrypt hHW (withSecondMask base u) P) v =
      Fintype.card ((Fin m → BitVec 8) × (Fin m → BitVec 8)) * (H * W) := by
  have hsum_eq :
      ∑ u : (Fin m → BitVec 8) × (Fin m → BitVec 8),
          histogram (encrypt hHW (withSecondMask base u) P) v =
        ∑ C : GrayImage H W, histogram C v :=
    Fintype.sum_equiv (secondMaskEncryptEquiv hHW base P) _ _
      (fun u ↦ by rw [secondMaskEncryptEquiv_apply])
  have hcard_eq :
      Fintype.card ((Fin m → BitVec 8) × (Fin m → BitVec 8)) = Fintype.card (GrayImage H W) :=
    Fintype.card_congr (secondMaskEncryptEquiv hHW base P)
  rw [hsum_eq, hcard_eq]
  have hconst :
      ∑ w : BitVec 8, ∑ C : GrayImage H W, histogram C w =
        256 * ∑ C : GrayImage H W, histogram C v := by
    have hrew : ∀ w : BitVec 8,
        ∑ C : GrayImage H W, histogram C w = ∑ C : GrayImage H W, histogram C v :=
      fun w ↦ sum_histogram_allImages_eq w v
    simp only [hrew, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_bitVec8]
  rw [← hconst, Finset.sum_comm]
  simp only [sum_histogram, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### MSE Theory (Section IV, Equation (9), `paper.md:196-201`) -/

/-- Mean Squared Error is always non-negative. -/
theorem mse_nonneg {H W : ℕ} (I₁ I₂ : GrayImage H W) : 0 ≤ mse I₁ I₂ := by
  rw [mse_eq_div]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Mean Squared Error is symmetric: `mse I₁ I₂ = mse I₂ I₁`. -/
theorem mse_symm {H W : ℕ} (I₁ I₂ : GrayImage H W) : mse I₁ I₂ = mse I₂ I₁ := by
  rw [mse_eq_div, mse_eq_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  ring

/-- Mean Squared Error of an image with itself is `0`. -/
@[simp]
theorem mse_self {H W : ℕ} (I : GrayImage H W) : mse I I = 0 := by
  rw [mse_eq_div]
  simp

/-- Identity of indiscernibles for MSE: for positive image dimensions `H > 0, W > 0`,
`mse I₁ I₂ = 0` if and only if `I₁ = I₂`. -/
theorem mse_eq_zero_iff {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (I₁ I₂ : GrayImage H W) :
    mse I₁ I₂ = 0 ↔ I₁ = I₂ := by
  constructor
  · intro h
    rw [mse_eq_div, div_eq_zero_iff] at h
    have hHW_pos : (0 : ℝ) < ((H * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hH hW)
    have hsum : ∑ p : Fin H × Fin W, (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2 = 0 :=
      h.resolve_right (ne_of_gt hHW_pos)
    have hall : ∀ p ∈ (Finset.univ : Finset (Fin H × Fin W)),
        (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
    funext p
    have hp := hall p (Finset.mem_univ p)
    have hsub : ((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ) = 0 := sq_eq_zero_iff.mp hp
    have hnat : (I₁ p).toNat = (I₂ p).toNat := by
      exact_mod_cast sub_eq_zero.mp hsub
    exact BitVec.eq_of_toNat_eq hnat
  · intro h
    subst h
    exact mse_self I₁

/-- For positive dimensions `H > 0, W > 0`, `mse I₁ I₂ > 0` iff `I₁ ≠ I₂`. -/
theorem mse_pos_iff {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (I₁ I₂ : GrayImage H W) :
    0 < mse I₁ I₂ ↔ I₁ ≠ I₂ := by
  constructor
  · intro hpos heq
    subst heq
    rw [mse_self] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact lt_of_le_of_ne (mse_nonneg I₁ I₂) (Ne.symm (mt (mse_eq_zero_iff hH hW I₁ I₂).mp hne))

/-- Sharp upper bound on 8-bit grayscale MSE: `mse I₁ I₂ ≤ 255² = 65025`. -/
theorem mse_le_max {H W : ℕ} (I₁ I₂ : GrayImage H W) : mse I₁ I₂ ≤ (255 : ℝ) ^ 2 := by
  rw [mse_eq_div]
  by_cases hHW : H * W = 0
  · simp [hHW]
  · have hHW_pos : (0 : ℝ) < ((H * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHW)
    rw [div_le_iff₀ hHW_pos]
    have hterm : ∀ p : Fin H × Fin W,
        (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2 ≤ (255 : ℝ) ^ 2 := by
      intro p
      have h1 : (I₁ p).toNat ≤ 255 := Nat.le_of_lt_succ (I₁ p).isLt
      have h2 : (I₂ p).toNat ≤ 255 := Nat.le_of_lt_succ (I₂ p).isLt
      have h1R : ((I₁ p).toNat : ℝ) ≤ 255 := by exact_mod_cast h1
      have h2R : ((I₂ p).toNat : ℝ) ≤ 255 := by exact_mod_cast h2
      have h10 : (0 : ℝ) ≤ ((I₁ p).toNat : ℝ) := Nat.cast_nonneg _
      have h20 : (0 : ℝ) ≤ ((I₂ p).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ p : Fin H × Fin W, (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2
        ≤ ∑ _p : Fin H × Fin W, (255 : ℝ) ^ 2 := Finset.sum_le_sum (fun p _ ↦ hterm p)
      _ = ((H * W : ℕ) : ℝ) * (255 : ℝ) ^ 2 := by
        simp [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
      _ = (255 : ℝ) ^ 2 * ((H * W : ℕ) : ℝ) := mul_comm _ _

/-- Sharpness witness for `mse_le_max`: the all-black image `0` and all-white image `255` achieve
`mse = 255² = 65025`. -/
theorem mse_zero_all255 {H W : ℕ} (hH : 0 < H) (hW : 0 < W) :
    mse (fun _ : Fin H × Fin W ↦ (0 : BitVec 8))
      (fun _ : Fin H × Fin W ↦ BitVec.ofNat 8 255) = (255 : ℝ) ^ 2 := by
  rw [mse_eq_div]
  have hHW_ne : ((H * W : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.mul_pos hH hW))
  have h255 : (BitVec.ofNat 8 255).toNat = 255 := by decide
  have h0 : (0 : BitVec 8).toNat = 0 := by decide
  simp only [h0, h255, Nat.cast_zero, Nat.cast_ofNat, zero_sub, neg_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hHW_ne]

/-- MSE is invariant under simultaneous pixel permutation of both images. -/
theorem mse_comp_perm {H W : ℕ} (I₁ I₂ : GrayImage H W) (σ : Equiv.Perm (Fin H × Fin W)) :
    mse (I₁ ∘ σ) (I₂ ∘ σ) = mse I₁ I₂ := by
  rw [mse_eq_div, mse_eq_div]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)

/-- Table 1 lossless MSE result (`paper.md:214`): Algorithm 2 decryption yields exact `MSE = 0`. -/
theorem mse_decrypt_encrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) :
    mse P (decrypt hHW key (encrypt hHW key P)) = 0 := by
  rw [decrypt_encrypt, mse_self]

/-- Closed-form sum `∑ k < n, k = n * (n - 1) / 2` in `ℝ`. -/
private lemma sum_range_cast_real (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Closed-form sum `∑ k < n, k² = (n - 1) * n * (2n - 1) / 6` in `ℝ`. -/
private lemma sum_range_sq_cast_real (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k ^ 2 : ℕ) : ℝ)) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact sum of squared distances from an arbitrary real `x` to all 256 byte values `0..255`. -/
private lemma sum_sq_sub_bitVec8 (x : ℝ) :
    ∑ v : BitVec 8, (x - (v.toNat : ℝ)) ^ 2 =
      256 * ((x - 255 / 2) ^ 2 + 255 * 257 / 12) := by
  have heq : ∑ v : BitVec 8, (x - (v.toNat : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range 256, (x - (k : ℝ)) ^ 2 := by
    refine Finset.sum_bij (fun v _ ↦ v.toNat) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_range.mpr v.isLt
    · intro v₁ _ v₂ _ h
      exact BitVec.eq_of_toNat_eq h
    · intro k hk
      refine ⟨BitVec.ofNat 8 k, Finset.mem_univ _, ?_⟩
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Finset.mem_range.mp hk)
    · intro _ _; rfl
  rw [heq]
  have hexp : ∀ k : ℕ, (x - (k : ℝ)) ^ 2 = x ^ 2 - 2 * x * (k : ℝ) + ((k ^ 2 : ℕ) : ℝ) := by
    intro k
    push_cast
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  rw [sum_range_cast_real 256, sum_range_sq_cast_real 256]
  norm_num
  ring

/-- Summing a single-pixel functional `f (C p)` over all `H × W` grayscale images `C` factors as
`(card(GrayImage H W) / 256) * ∑ v : BitVec 8, f v`. -/
private lemma sum_allImages_single_pixel {H W : ℕ} (p : Fin H × Fin W) (f : BitVec 8 → ℝ) :
    256 * ∑ C : GrayImage H W, f (C p) =
      (Fintype.card (GrayImage H W) : ℝ) * ∑ v : BitVec 8, f v := by
  let e : GrayImage H W ≃ BitVec 8 × ({q : Fin H × Fin W // q ≠ p} → BitVec 8) :=
    (Equiv.piSplitAt p (fun _ : Fin H × Fin W ↦ BitVec 8))
  have hsum :
      ∑ C : GrayImage H W, f (C p) =
        ∑ x : BitVec 8 × ({q : Fin H × Fin W // q ≠ p} → BitVec 8), f x.1 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hcard :
      Fintype.card (GrayImage H W) =
        256 * Fintype.card ({q : Fin H × Fin W // q ≠ p} → BitVec 8) := by
    rw [Fintype.card_congr e, Fintype.card_prod, card_bitVec8]
  rw [hsum, Fintype.sum_prod_type_right, hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Exact expected MSE between any fixed image `I` and a uniformly random ciphertext `C`:
`E_C[MSE(I, C)] = (1 / (H * W)) * ∑_p ((I(p) - 127.5)² + 255 * 257 / 12)`. -/
theorem mse_expected_uniform {H W : ℕ} (I : GrayImage H W) :
    (∑ C : GrayImage H W, mse I C) / (Fintype.card (GrayImage H W) : ℝ) =
      (∑ p : Fin H × Fin W,
        ((((I p).toNat : ℝ) - 255 / 2) ^ 2 + 255 * 257 / 12)) / ((H * W : ℕ) : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (GrayImage H W) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (GrayImage H W) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  rw [div_eq_iff hcard_ne]
  simp only [mse_eq_div, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ p : Fin H × Fin W,
      ∑ C : GrayImage H W, (((I p).toNat : ℝ) - ((C p).toNat : ℝ)) ^ 2 =
        (Fintype.card (GrayImage H W) : ℝ) *
          ((((I p).toNat : ℝ) - 255 / 2) ^ 2 + 255 * 257 / 12) := by
    intro p
    have h1 := sum_allImages_single_pixel p
      (fun v : BitVec 8 ↦ (((I p).toNat : ℝ) - (v.toNat : ℝ)) ^ 2)
    rw [sum_sq_sub_bitVec8] at h1
    linarith
  simp only [hinner, ← Finset.mul_sum]
  ring

/-- Corollary: for an all-black image `I = 0`, the exact expected MSE against a uniform random
cipher image is `255 * 511 / 6 = 21717.5` (explaining the `~20512` scale observed on dark-background
MRI scans in Table 1, `paper.md:212`). -/
theorem mse_expected_uniform_zero_image {H W : ℕ} (hH : 0 < H) (hW : 0 < W) :
    (∑ C : GrayImage H W, mse (fun _ : Fin H × Fin W ↦ (0 : BitVec 8)) C) /
        (Fintype.card (GrayImage H W) : ℝ) =
      255 * 511 / 6 := by
  rw [mse_expected_uniform]
  have h0 : (0 : BitVec 8).toNat = 0 := by decide
  have hHW_ne : ((H * W : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.mul_pos hH hW))
  simp only [h0, Nat.cast_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hHW_ne]
  norm_num

/-! ### PSNR Theory (Section IV, Equation (10), Tables 1–3, `paper.md:206-253`) -/

/-- PSNR is symmetric: `psnr I₁ I₂ = psnr I₂ I₁`. -/
theorem psnr_symm {H W : ℕ} (I₁ I₂ : GrayImage H W) : psnr I₁ I₂ = psnr I₂ I₁ := by
  by_cases h : mse I₁ I₂ = 0
  · rw [psnr_of_mse_eq_zero h, psnr_of_mse_eq_zero (by rw [mse_symm]; exact h)]
  · rw [psnr_of_mse_ne_zero h, psnr_of_mse_ne_zero (by rw [mse_symm]; exact h), mse_symm]

/-- PSNR of an image with itself is `⊤` (`+∞`). -/
@[simp]
theorem psnr_self {H W : ℕ} (I : GrayImage H W) : psnr I I = ⊤ :=
  psnr_of_mse_eq_zero (mse_self I)

/-- For positive image dimensions `H > 0, W > 0`, `psnr I₁ I₂ = ⊤` iff `I₁ = I₂`. -/
theorem psnr_eq_top_iff {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (I₁ I₂ : GrayImage H W) :
    psnr I₁ I₂ = ⊤ ↔ I₁ = I₂ := by
  constructor
  · intro h
    by_contra hne
    have hmse : mse I₁ I₂ ≠ 0 := ne_of_gt ((mse_pos_iff hH hW I₁ I₂).mpr hne)
    rw [psnr_of_mse_ne_zero hmse] at h
    exact EReal.coe_ne_top _ h
  · intro h
    subst h
    exact psnr_self I₁

/-- PSNR is always non-negative (`0 ≤ psnr I₁ I₂`), since `MSE ≤ 255²` implies
`255² / MSE ≥ 1`. -/
theorem psnr_nonneg {H W : ℕ} (I₁ I₂ : GrayImage H W) : 0 ≤ psnr I₁ I₂ := by
  by_cases h : mse I₁ I₂ = 0
  · rw [psnr_of_mse_eq_zero h]
    exact le_top
  · rw [psnr_of_mse_ne_zero h]
    have hpos : 0 < mse I₁ I₂ := lt_of_le_of_ne (mse_nonneg I₁ I₂) (Ne.symm h)
    have hle : mse I₁ I₂ ≤ (255 : ℝ) ^ 2 := mse_le_max I₁ I₂
    have hge1 : 1 ≤ (255 : ℝ) ^ 2 / mse I₁ I₂ := (one_le_div hpos).mpr hle
    have hlog : 0 ≤ Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂) :=
      Real.logb_nonneg (by norm_num) hge1
    exact EReal.coe_nonneg.mpr (by linarith)

/-- Table 1 lossless PSNR result (`paper.md:215`): Algorithm 2 decryption yields exact `PSNR = ⊤`
(`∞`). -/
theorem psnr_decrypt_encrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) :
    psnr P (decrypt hHW key (encrypt hHW key P)) = ⊤ :=
  psnr_of_mse_eq_zero (mse_decrypt_encrypt hHW key P)

/-- Formalization Note 4 (Strict Antitonicity of PSNR in MSE): whenever `0 < MSE₁ < MSE₂`,
`PSNR₂ < PSNR₁` strictly (higher MSE strictly decreases PSNR, resolving the prose/table reversals
in Section IV, `paper.md:217, 221, 244`). -/
theorem psnr_strictAnti_of_mse_lt {H W : ℕ} {I₁ I₂ J₁ J₂ : GrayImage H W}
    (hpos : 0 < mse I₁ I₂) (hlt : mse I₁ I₂ < mse J₁ J₂) :
    psnr J₁ J₂ < psnr I₁ I₂ := by
  have hpos2 : 0 < mse J₁ J₂ := lt_trans hpos hlt
  rw [psnr_of_mse_ne_zero (ne_of_gt hpos2), psnr_of_mse_ne_zero (ne_of_gt hpos)]
  rw [EReal.coe_lt_coe_iff]
  have hdiv : (255 : ℝ) ^ 2 / mse J₁ J₂ < (255 : ℝ) ^ 2 / mse I₁ I₂ :=
    div_lt_div_of_pos_left (by norm_num) hpos hlt
  have hlog : Real.logb 10 ((255 : ℝ) ^ 2 / mse J₁ J₂) <
      Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂) :=
    Real.logb_lt_logb (by norm_num) (div_pos (by norm_num) hpos2) hdiv
  linarith

/-- Reported 4-permutation encrypted MSE from Table 1 (`paper.md:212`): `20511.97642481502`. -/
noncomputable def table1EncryptedMSE : ℝ :=
  2051197642481502 / 100000000000

/-- Certified numerical verification of Equation (10) on Table 1's reported 4-permutation
encrypted MSE (`20511.97642481502`, `paper.md:212-213`):
`5.0 < 10 * log₁₀(255² / table1EncryptedMSE) < 5.05` (paper reports `5.010728521798612`). -/
theorem table1_psnr_bounds :
    (5 : ℝ) < 10 * Real.logb 10 ((255 : ℝ) ^ 2 / table1EncryptedMSE) ∧
      10 * Real.logb 10 ((255 : ℝ) ^ 2 / table1EncryptedMSE) < 505 / 100 := by
  simp only [table1EncryptedMSE]
  set x : ℝ := (255 : ℝ) ^ 2 / (2051197642481502 / 100000000000)
  have hx_pos : 0 < x := by positivity
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · have h10_lt : (10 : ℝ) < x ^ 2 := by
      simp only [x]
      norm_num
    have hlog_lt : Real.log 10 < Real.log (x ^ 2) :=
      Real.log_lt_log (by norm_num) h10_lt
    rw [Real.log_pow] at hlog_lt
    rw [Real.logb]
    have hdiv : (1 / 2 : ℝ) < Real.log x / Real.log 10 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog10_pos]
      push_cast at hlog_lt
      linarith
    linarith
  · have hx_lt : x < 318 / 100 := by
      simp only [x]
      norm_num
    have hpow_lt : x ^ 200 < (10 : ℝ) ^ 101 := by
      calc
        x ^ 200 < (318 / 100 : ℝ) ^ 200 := pow_lt_pow_left₀ hx_lt (le_of_lt hx_pos) (by norm_num)
        _ < (10 : ℝ) ^ 101 := by norm_num
    have hlog_lt : Real.log (x ^ 200) < Real.log ((10 : ℝ) ^ 101) :=
      Real.log_lt_log (pow_pos hx_pos 200) hpow_lt
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    rw [Real.logb]
    have hdiv : Real.log x / Real.log 10 < 101 / 200 := by
      rw [div_lt_div_iff₀ hlog10_pos (by norm_num)]
      push_cast at hlog_lt
      linarith
    linarith

/-! ### Non-Degenerate Intended-Domain Witness (`2 × 2` Patch under `paperChaoticSeed`) -/

/-- Concrete non-degenerate `2 × 2` grayscale patch with four distinct intensities
`{0, 64, 192, 255}`. -/
def sampleMedicalPatch : GrayImage 2 2 :=
  fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => BitVec.ofNat 8 0
    | 0, _ => BitVec.ofNat 8 64
    | _, 0 => BitVec.ofNat 8 192
    | _, _ => BitVec.ofNat 8 255

/-- Single-pixel perturbation of `sampleMedicalPatch` flipping intensity `0` to `1` at `(0, 0)`. -/
def sampleMedicalPatchPerturbed : GrayImage 2 2 :=
  Function.update sampleMedicalPatch (0, 0) (BitVec.ofNat 8 1)

/-- Concrete 4-permutation round key derived from `paperChaoticSeed` for a `2 × 2` patch (`m = 2`,
`k = 3`). -/
noncomputable def samplePaperKey : ScrambleKey 2 3 :=
  deriveKey 2 3 paperChaoticSeed

/-- Unconditional intended-domain non-vacuity witness on `sampleMedicalPatch` under
`samplePaperKey` (4 total permutations): lossless recovery (`MSE = 0`, `PSNR = ⊤`),
exact single-pixel non-avalanche (`hammingDist = 1`), CPA recovery, and non-degenerate plaintext
distance (`0 < MSE`, `PSNR ≠ ⊤`). -/
theorem concrete_medical_patch_witness :
    decrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey
        (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatch) =
      sampleMedicalPatch ∧
    mse sampleMedicalPatch
        (decrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey
          (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatch)) = 0 ∧
    psnr sampleMedicalPatch
        (decrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey
          (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatch)) = ⊤ ∧
    hammingDist
        (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatchPerturbed)
        (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatch) = 1 ∧
    cpaDecrypt (encrypt (rfl : 2 * 2 = 2 * 2) samplePaperKey)
        (encrypt4 (rfl : 2 * 2 = 2 * 2) samplePaperKey sampleMedicalPatch) =
      sampleMedicalPatch ∧
    0 < mse sampleMedicalPatch sampleMedicalPatchPerturbed ∧
    psnr sampleMedicalPatch sampleMedicalPatchPerturbed ≠ ⊤ := by
  have hne : BitVec.ofNat 8 1 ≠ sampleMedicalPatch (0, 0) := by decide
  have hPne : sampleMedicalPatch ≠ sampleMedicalPatchPerturbed := by
    intro heq
    have h0 := congrFun heq (0, 0)
    exact hne (by simpa [sampleMedicalPatchPerturbed] using h0.symm)
  refine ⟨decrypt4_encrypt4 rfl _ _, ?_, ?_, ?_, ?_,
    (mse_pos_iff (by decide) (by decide) _ _).mpr hPne,
    mt (psnr_eq_top_iff (by decide) (by decide) _ _).mp hPne⟩
  · rw [decrypt4_eq, encrypt4_eq]
    exact mse_decrypt_encrypt rfl _ _
  · rw [decrypt4_eq, encrypt4_eq]
    exact psnr_decrypt_encrypt rfl _ _
  · simp only [encrypt4_eq, sampleMedicalPatchPerturbed]
    exact (encrypt_single_pixel_change rfl _ _ (0, 0) (BitVec.ofNat 8 1) hne).1
  · rw [encrypt4_eq]
    exact chosen_plaintext_full_recovery rfl _ _

end Papers.arxiv_2503_22683
