module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Encrypted
   Vector Similarity Computations Using Partially Homomorphic Encryption: Applications and
   Performance Analysis", arXiv:2503.05850, https://arxiv.org/abs/2503.05850. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05850.DamgardJurik
public import Papers.arxiv_2503_05850.Defs
public import Papers.arxiv_2503_05850.OkamotoUchiyama
public import Papers.arxiv_2503_05850.Paillier
public import Papers.arxiv_2503_05850.VectorSimilarity
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encrypted Vector Similarity Computation and Quantization Error Bounds

This module formalizes Section 4 of Serengil and Ozpinar (`arXiv:2503.05850`,
`main.tex:424-525`, Algorithm 1 `alg:compute_similarity` and the Two-Tower encrypted cosine
similarity protocol), combining the three evaluated additively homomorphic cryptosystems
(Paillier, Damgård–Jurik, and Okamoto–Uchiyama) with L2 vector normalization (Section 3) and
fixed-point quantization (corresponding to LightPHE's fixed-point precision scaling in Code
Snippet 1, `main.tex:467`, and the loss analysis in Section 5, `main.tex:569`).

## Main definitions

* `Papers.arxiv_2503_05850.quantizeNonneg`: fixed-point `ℕ`-quantization
  `⌊scale * l2Normalize α i⌋₊` for nonnegative embeddings.
* `Papers.arxiv_2503_05850.quantizeSigned`: centered fixed-point `ℤ`-quantization
  `round (scale * l2Normalize α i)` for arbitrary signed embeddings.
* `Papers.arxiv_2503_05850.balancedDecode`: centered decoding `ZMod M → ℤ` recovering signed
  integers with `2 * |z| < M`.

## Main results

* `Papers.arxiv_2503_05850.paillier_algComputeSimilarity_decrypt`,
  `Papers.arxiv_2503_05850.damgardJurik_algComputeSimilarity_decrypt`, and
  `Papers.arxiv_2503_05850.okamotoUchiyama_algComputeSimilarity_decrypt`: exact modular and
  zero-overflow natural-number dot-product recovery for Algorithm 1 under all three evaluated
  cryptosystems.
* `Papers.arxiv_2503_05850.sum_quantizeNonneg_mul_le_sq`: dimension-free overflow bound
  `∑ i, u_i * v_i ≤ scale ^ 2` for L2-normalized nonnegative vectors.
* `Papers.arxiv_2503_05850.encryptedCosineSimilarity_nonneg_error` (and Paillier, Damgård–Jurik,
  and Okamoto–Uchiyama instantiations): end-to-end encrypted cosine similarity error bound
  `≤ 2 * √d / scale`.
* `Papers.arxiv_2503_05850.encryptedCosineSimilarity_signed_error`: end-to-end encrypted cosine
  similarity error bound `≤ √d / scale + d / (4 * scale ^ 2)` for arbitrary signed embeddings via
  `balancedDecode`.
* `Papers.arxiv_2503_05850.encryptedCosineSimilarity_nonvacuity_witness`: unconditional concrete
  witness simultaneously instantiating Paillier, Damgård–Jurik, and Okamoto–Uchiyama on `ℝ^3`.
-/

public section

namespace Papers.arxiv_2503_05850

open scoped RealInnerProductSpace

/-! ### Exact Algorithm 1 Dot-Product Recovery Across All Three PHE Schemes -/

/-- Exact natural-number recovery for Algorithm 1 over any `AdditivePHE (ZMod M) R C`: when the
integer dot product `∑ i, source i * target i` is strictly below the plaintext modulus `M`,
decrypting Algorithm 1's output yields `∑ i, source i * target i` without modular wraparound. -/
theorem algComputeSimilarity_exact_nat {M : ℕ} {R C : Type*}
    (S : AdditivePHE (ZMod M) R C) {n : ℕ} (hn : 0 < n) (source target : Fin n → ℕ)
    (rand : Fin n → R) (hbound : ∑ i : Fin n, source i * target i < M) :
    (S.dec (algComputeSimilarity S hn
        (fun i ↦ S.enc (source i : ZMod M) (rand i))
        (fun i ↦ (target i : ZMod M)))).val =
      ∑ i : Fin n, source i * target i := by
  have : NeZero M := ⟨by omega⟩
  rw [dec_algComputeSimilarity_enc]
  have hcast :
      (∑ i : Fin n, (source i : ZMod M) * (target i : ZMod M)) =
        ((∑ i : Fin n, source i * target i : ℕ) : ZMod M) := by
    push_cast
    rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hbound]

/-- **Paillier instantiation of Algorithm 1** (`main.tex:443-456`): encrypting a source vector with
`paillierAdditivePHE` and running Algorithm 1 recovers the exact modular dot product and coincides
with the ciphertext product `∏ i, c_i ^ v_i`. -/
theorem paillier_algComputeSimilarity_decrypt {N n : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hn : 0 < n) (source target : Fin n → ZMod N) (rand : Fin n → (ZMod N)ˣ) :
    let S := paillierAdditivePHE N hcop
    let encSource := fun i ↦ S.enc (source i) (rand i)
    algComputeSimilarity S hn encSource target = ∏ i : Fin n, encSource i ^ (target i).val ∧
      S.dec (algComputeSimilarity S hn encSource target) = ∑ i : Fin n, source i * target i := by
  refine ⟨?_, dec_algComputeSimilarity_enc (paillierAdditivePHE N hcop) hn source target rand⟩
  simpa only [paillierAdditivePHE_cSmul] using
    algComputeSimilarity_eq_prod (paillierAdditivePHE N hcop)
      (paillierAdditivePHE_cAdd N hcop) hn _ target

/-- **Damgård–Jurik instantiation of Algorithm 1** (`main.tex:232-308, 443-456`): encrypting a
source vector with `damgardJurikAdditivePHE` and running Algorithm 1 recovers the exact dot
product modulo `N ^ s`. -/
theorem damgardJurik_algComputeSimilarity_decrypt {N s n : ℕ} (hN : 2 < N)
    (hcop : N.Coprime N.totient) (hn : 0 < n) (source target : Fin n → ZMod (N ^ s))
    (rand : Fin n → (ZMod N)ˣ) :
    let S := damgardJurikAdditivePHE N s hN hcop
    let encSource := fun i ↦ S.enc (source i) (rand i)
    algComputeSimilarity S hn encSource target = ∏ i : Fin n, encSource i ^ (target i).val ∧
      S.dec (algComputeSimilarity S hn encSource target) = ∑ i : Fin n, source i * target i := by
  refine ⟨?_,
    dec_algComputeSimilarity_enc (damgardJurikAdditivePHE N s hN hcop) hn source target rand⟩
  simpa only [damgardJurikAdditivePHE_cSmul] using
    algComputeSimilarity_eq_prod (damgardJurikAdditivePHE N s hN hcop)
      (damgardJurikAdditivePHE_cAdd N s hN hcop) hn _ target

/-- **Okamoto–Uchiyama instantiation of Algorithm 1** (`main.tex:309-395, 443-456`): encrypting a
source vector with `key.toAdditivePHE` and running Algorithm 1 recovers the exact dot product
modulo `key.p`. -/
theorem okamotoUchiyama_algComputeSimilarity_decrypt (key : OkamotoUchiyamaKey) {n : ℕ}
    (hn : 0 < n) (source target : Fin n → ZMod key.p) (rand : Fin n → ℕ) :
    let S := key.toAdditivePHE
    let encSource := fun i ↦ S.enc (source i) (rand i)
    algComputeSimilarity S hn encSource target = ∏ i : Fin n, encSource i ^ (target i).val ∧
      S.dec (algComputeSimilarity S hn encSource target) = ∑ i : Fin n, source i * target i := by
  refine ⟨?_, dec_algComputeSimilarity_enc key.toAdditivePHE hn source target rand⟩
  simpa only [OkamotoUchiyamaKey.toAdditivePHE_cSmul] using
    algComputeSimilarity_eq_prod key.toAdditivePHE key.toAdditivePHE_cAdd hn _ target

/-! ### Fixed-Point Quantization and Encrypted Cosine Similarity (Nonnegative Vectors) -/

/-- Fixed-point `ℕ`-quantization of an L2-normalized vector at scale factor `scale : ℕ`
(corresponding to `precision` scaling in LightPHE, `main.tex:467`):
`quantizeNonneg scale α i = ⌊scale * α̂ i⌋₊`. -/
noncomputable def quantizeNonneg (scale : ℕ) {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : ℕ :=
  ⌊(scale : ℝ) * l2Normalize α i⌋₊

/-- Floor-quantization error bounds for a nonnegative vector:
`scale * α̂ i - 1 < quantizeNonneg scale α i ≤ scale * α̂ i`. -/
theorem quantizeNonneg_bounds (scale : ℕ) {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα_nn : ∀ i, 0 ≤ α i) (i : Fin d) :
    (scale : ℝ) * l2Normalize α i - 1 < (quantizeNonneg scale α i : ℝ) ∧
      (quantizeNonneg scale α i : ℝ) ≤ (scale : ℝ) * l2Normalize α i := by
  unfold quantizeNonneg
  have hnn : 0 ≤ (scale : ℝ) * l2Normalize α i :=
    mul_nonneg (Nat.cast_nonneg scale) (l2Normalize_nonneg hα_nn i)
  refine ⟨?_, Nat.floor_le hnn⟩
  have hlt := Nat.lt_floor_add_one ((scale : ℝ) * l2Normalize α i)
  linarith

/-- Dimension-free overflow bound: for any two nonnegative nonzero vectors `α, β ∈ ℝ^d`,
the quantized inner product satisfies `∑ i, quantizeNonneg scale α i * quantizeNonneg scale β i ≤
scale ^ 2`, independent of `d`. -/
theorem sum_quantizeNonneg_mul_le_sq (scale : ℕ) {d : ℕ} {α β : EuclideanSpace ℝ (Fin d)}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) :
    ∑ i : Fin d, quantizeNonneg scale α i * quantizeNonneg scale β i ≤ scale ^ 2 := by
  have hreal :
      ((∑ i : Fin d, quantizeNonneg scale α i * quantizeNonneg scale β i : ℕ) : ℝ) ≤
        ((scale ^ 2 : ℕ) : ℝ) := by
    push_cast
    calc
      ∑ i : Fin d, (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ)
        ≤ ∑ i : Fin d, ((scale : ℝ) * l2Normalize α i) * ((scale : ℝ) * l2Normalize β i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (quantizeNonneg_bounds scale hα_nn i).2
            (quantizeNonneg_bounds scale hβ_nn i).2 (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (l2Normalize_nonneg hα_nn i))
      _ = (scale : ℝ) ^ 2 * ∑ i : Fin d, l2Normalize α i * l2Normalize β i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (scale : ℝ) ^ 2 * cosineSimilarity α β := by
          rw [cosineSimilarity_eq_sum_l2Normalize hα hβ]
      _ ≤ (scale : ℝ) ^ 2 * 1 := by
          gcongr
          exact (abs_le.mp (abs_cosineSimilarity_le_one α β)).2
      _ = (scale : ℝ) ^ 2 := mul_one _
  exact Nat.cast_le.mp hreal

/-- Quantization error bound for nonnegative L2-normalized vectors: the rescaled quantized dot
product approximates `cosineSimilarity α β` from below within `2 * √d / scale`. -/
theorem quantizeNonneg_cosineSimilarity_error {scale : ℕ} (hscale : 0 < scale) {d : ℕ}
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) :
    0 ≤ cosineSimilarity α β -
        ((∑ i : Fin d, quantizeNonneg scale α i * quantizeNonneg scale β i : ℕ) : ℝ) /
          (scale : ℝ) ^ 2 ∧
      cosineSimilarity α β -
        ((∑ i : Fin d, quantizeNonneg scale α i * quantizeNonneg scale β i : ℕ) : ℝ) /
          (scale : ℝ) ^ 2 ≤
        2 * Real.sqrt d / (scale : ℝ) := by
  have hSpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hSsq_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := pow_pos hSpos 2
  have hdiff_eq :
      cosineSimilarity α β -
        ((∑ i : Fin d, quantizeNonneg scale α i * quantizeNonneg scale β i : ℕ) : ℝ) /
          (scale : ℝ) ^ 2 =
        (∑ i : Fin d,
          ((scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
            (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ))) /
          (scale : ℝ) ^ 2 := by
    rw [cosineSimilarity_eq_sum_l2Normalize hα hβ]
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [hdiff_eq]
  refine ⟨div_nonneg ?_ hSsq_pos.le, ?_⟩
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    have ha := (quantizeNonneg_bounds scale hα_nn i).2
    have hb := (quantizeNonneg_bounds scale hβ_nn i).2
    have hprod :
        (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ) ≤
          ((scale : ℝ) * l2Normalize α i) * ((scale : ℝ) * l2Normalize β i) :=
      mul_le_mul ha hb (Nat.cast_nonneg _)
        (mul_nonneg hSpos.le (l2Normalize_nonneg hα_nn i))
    nlinarith
  · have hterm : ∀ i : Fin d,
        (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
            (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ) ≤
          (scale : ℝ) * (|l2Normalize α i| + |l2Normalize β i|) := by
      intro i
      have ha_nn : 0 ≤ l2Normalize α i := l2Normalize_nonneg hα_nn i
      have hb_nn : 0 ≤ l2Normalize β i := l2Normalize_nonneg hβ_nn i
      have ha := quantizeNonneg_bounds scale hα_nn i
      have hb := quantizeNonneg_bounds scale hβ_nn i
      set ε : ℝ := (scale : ℝ) * l2Normalize α i - (quantizeNonneg scale α i : ℝ)
      set δ : ℝ := (scale : ℝ) * l2Normalize β i - (quantizeNonneg scale β i : ℝ)
      have hε0 : 0 ≤ ε := sub_nonneg.mpr ha.2
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hb.2
      have hε1 : ε ≤ 1 := by linarith [ha.1]
      have hδ1 : δ ≤ 1 := by linarith [hb.1]
      have halg :
          (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
              (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ) =
            (scale : ℝ) * l2Normalize α i * δ + (scale : ℝ) * l2Normalize β i * ε - ε * δ := by
        simp only [ε, δ]
        ring
      rw [halg, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
      nlinarith
    have hsum_le :
        ∑ i : Fin d,
            ((scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
              (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ)) ≤
          2 * (scale : ℝ) * Real.sqrt d := by
      calc
        ∑ i : Fin d,
            ((scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
              (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ))
          ≤ ∑ i : Fin d, (scale : ℝ) * (|l2Normalize α i| + |l2Normalize β i|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (scale : ℝ) *
              (∑ i : Fin d, |l2Normalize α i| + ∑ i : Fin d, |l2Normalize β i|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (scale : ℝ) * (Real.sqrt d + Real.sqrt d) := by
            gcongr
            · exact sum_abs_l2Normalize_le_sqrt α
            · exact sum_abs_l2Normalize_le_sqrt β
        _ = 2 * (scale : ℝ) * Real.sqrt d := by ring
    calc
      (∑ i : Fin d,
          ((scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) -
            (quantizeNonneg scale α i : ℝ) * (quantizeNonneg scale β i : ℝ))) /
        (scale : ℝ) ^ 2
        ≤ (2 * (scale : ℝ) * Real.sqrt d) / (scale : ℝ) ^ 2 := by
          gcongr
      _ = 2 * Real.sqrt d / (scale : ℝ) := by
          field_simp

/-- **End-to-end Encrypted Cosine Similarity Theorem (Generic Additive PHE, Nonnegative
Embeddings)**: for any `AdditivePHE (ZMod M) R C` with `scale ^ 2 < M`, encrypting the quantized
L2-normalized source embedding, running Algorithm 1 against the quantized L2-normalized target
embedding, decrypting, and dividing by `scale ^ 2` approximates `cosineSimilarity α β` within
`2 * √d / scale`. -/
theorem encryptedCosineSimilarity_nonneg_error {M : ℕ} {R C : Type*}
    (S : AdditivePHE (ZMod M) R C) {scale d : ℕ} (hscale : 0 < scale) (hM : scale ^ 2 < M)
    (hd : 0 < d) {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (rand : Fin d → R) :
    let u := quantizeNonneg scale α
    let v := quantizeNonneg scale β
    let encSim := algComputeSimilarity S hd
      (fun i ↦ S.enc (u i : ZMod M) (rand i)) (fun i ↦ (v i : ZMod M))
    |((S.dec encSim).val : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      2 * Real.sqrt d / (scale : ℝ) := by
  intro u v encSim
  have hbound : ∑ i : Fin d, u i * v i < M :=
    lt_of_le_of_lt (sum_quantizeNonneg_mul_le_sq scale hα hβ hα_nn hβ_nn) hM
  have hval : (S.dec encSim).val = ∑ i : Fin d, u i * v i :=
    algComputeSimilarity_exact_nat S hd u v rand hbound
  rw [hval]
  have herr := quantizeNonneg_cosineSimilarity_error hscale hα hβ hα_nn hβ_nn
  rw [abs_sub_comm, abs_of_nonneg herr.1]
  exact herr.2

/-- **Paillier End-to-End Encrypted Cosine Similarity Theorem** (`main.tex:155-231, 396-456`). -/
theorem paillier_encryptedCosineSimilarity_error {N scale d : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (hscale : 0 < scale) (hN : scale ^ 2 < N) (hd : 0 < d)
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (rand : Fin d → (ZMod N)ˣ) :
    let S := paillierAdditivePHE N hcop
    let u := quantizeNonneg scale α
    let v := quantizeNonneg scale β
    let encSim := algComputeSimilarity S hd
      (fun i ↦ S.enc (u i : ZMod N) (rand i)) (fun i ↦ (v i : ZMod N))
    |((S.dec encSim).val : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      2 * Real.sqrt d / (scale : ℝ) :=
  encryptedCosineSimilarity_nonneg_error (paillierAdditivePHE N hcop) hscale hN hd hα hβ hα_nn
    hβ_nn rand

/-- **Damgård–Jurik End-to-End Encrypted Cosine Similarity Theorem**
(`main.tex:232-308, 396-456`). -/
theorem damgardJurik_encryptedCosineSimilarity_error {N s scale d : ℕ} (hN : 2 < N)
    (hcop : N.Coprime N.totient) (hscale : 0 < scale) (hM : scale ^ 2 < N ^ s) (hd : 0 < d)
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (rand : Fin d → (ZMod N)ˣ) :
    let S := damgardJurikAdditivePHE N s hN hcop
    let u := quantizeNonneg scale α
    let v := quantizeNonneg scale β
    let encSim := algComputeSimilarity S hd
      (fun i ↦ S.enc (u i : ZMod (N ^ s)) (rand i)) (fun i ↦ (v i : ZMod (N ^ s)))
    |((S.dec encSim).val : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      2 * Real.sqrt d / (scale : ℝ) :=
  encryptedCosineSimilarity_nonneg_error (damgardJurikAdditivePHE N s hN hcop) hscale hM hd
    hα hβ hα_nn hβ_nn rand

/-- **Okamoto–Uchiyama End-to-End Encrypted Cosine Similarity Theorem**
(`main.tex:309-395, 396-456`). -/
theorem okamotoUchiyama_encryptedCosineSimilarity_error (key : OkamotoUchiyamaKey) {scale d : ℕ}
    (hscale : 0 < scale) (hM : scale ^ 2 < key.p) (hd : 0 < d)
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (rand : Fin d → ℕ) :
    let S := key.toAdditivePHE
    let u := quantizeNonneg scale α
    let v := quantizeNonneg scale β
    let encSim := algComputeSimilarity S hd
      (fun i ↦ S.enc (u i : ZMod key.p) (rand i)) (fun i ↦ (v i : ZMod key.p))
    |((S.dec encSim).val : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      2 * Real.sqrt d / (scale : ℝ) :=
  encryptedCosineSimilarity_nonneg_error key.toAdditivePHE hscale hM hd hα hβ hα_nn hβ_nn
    rand

/-! ### Signed Fixed-Point Quantization and Centered Modular Decoding (`main.tex:93`) -/

/-- Centered signed decoding from `ZMod M` to `ℤ`: values below `M / 2` decode nonnegatively, and
values above `M / 2` decode negatively as `x.val - M`. -/
def balancedDecode (M : ℕ) (x : ZMod M) : ℤ :=
  if 2 * x.val < M then (x.val : ℤ) else (x.val : ℤ) - (M : ℤ)

/-- `balancedDecode` recovers any integer `z : ℤ` with `2 * |z| < M` exactly from `(z : ZMod M)`. -/
theorem balancedDecode_intCast {M : ℕ} {z : ℤ} (hM : 2 * z.natAbs < M) :
    balancedDecode M (z : ZMod M) = z := by
  have : NeZero M := ⟨by omega⟩
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    have hlt : z < M := by omega
    have hval : ((z : ℤ) : ZMod M).val = z := by
      rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [balancedDecode, hval]
    have h2 : 2 * z < M := by simpa using hM
    simp only [h2, ↓reduceIte]
  · set k : ℕ := z.natAbs
    have hz_eq : z = -(k : ℤ) := by omega
    have hk_pos : 0 < k := Int.natAbs_pos.mpr (by omega)
    have hk_lt : k < M := by omega
    have hcast : (z : ZMod M) = ((M - k : ℕ) : ZMod M) := by
      rw [hz_eq, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self,
        zero_sub]
    have hval : (z : ZMod M).val = M - k := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [balancedDecode, hval]
    split_ifs with h
    · omega
    · rw [Nat.cast_sub (by omega), hz_eq]
      ring

/-- Signed fixed-point quantization of an L2-normalized vector via nearest-integer rounding:
`quantizeSigned scale α i = round (scale * α̂ i)`. -/
noncomputable def quantizeSigned (scale : ℕ) {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : ℤ :=
  round ((scale : ℝ) * l2Normalize α i)

/-- Rounding error per coordinate is at most `1 / 2`. -/
theorem abs_quantizeSigned_error (scale : ℕ) {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(quantizeSigned scale α i : ℝ) - (scale : ℝ) * l2Normalize α i| ≤ 1 / 2 := by
  rw [quantizeSigned, abs_sub_comm]
  exact abs_sub_round ((scale : ℝ) * l2Normalize α i)

/-- Error bound for the signed rounded dot product against `cosineSimilarity α β` (valid for
arbitrary nonzero real embeddings without nonnegativity assumptions). -/
theorem quantizeSigned_cosineSimilarity_error {scale : ℕ} (hscale : 0 < scale) {d : ℕ}
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    |((∑ i : Fin d, quantizeSigned scale α i * quantizeSigned scale β i : ℤ) : ℝ) /
        (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      Real.sqrt d / (scale : ℝ) + (d : ℝ) / (4 * (scale : ℝ) ^ 2) := by
  have hSpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hSsq_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := pow_pos hSpos 2
  have hdiff_eq :
      ((∑ i : Fin d, quantizeSigned scale α i * quantizeSigned scale β i : ℤ) : ℝ) /
          (scale : ℝ) ^ 2 - cosineSimilarity α β =
        (∑ i : Fin d,
          ((quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
            (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i))) /
          (scale : ℝ) ^ 2 := by
    rw [cosineSimilarity_eq_sum_l2Normalize hα hβ]
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [hdiff_eq, abs_div, abs_of_pos hSsq_pos]
  have hterm : ∀ i : Fin d,
      |(quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
          (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i)| ≤
        ((scale : ℝ) / 2) * (|l2Normalize α i| + |l2Normalize β i|) + 1 / 4 := by
    intro i
    set e : ℝ := (quantizeSigned scale α i : ℝ) - (scale : ℝ) * l2Normalize α i
    set f : ℝ := (quantizeSigned scale β i : ℝ) - (scale : ℝ) * l2Normalize β i
    have he : |e| ≤ 1 / 2 := abs_quantizeSigned_error scale α i
    have hf : |f| ≤ 1 / 2 := abs_quantizeSigned_error scale β i
    have halg :
        (quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
            (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i) =
          (scale : ℝ) * l2Normalize α i * f + (scale : ℝ) * l2Normalize β i * e + e * f := by
      simp only [e, f]
      ring
    rw [halg]
    have htri :
        |(scale : ℝ) * l2Normalize α i * f + (scale : ℝ) * l2Normalize β i * e + e * f| ≤
          |(scale : ℝ) * l2Normalize α i * f| + |(scale : ℝ) * l2Normalize β i * e| + |e * f| := by
      linarith [abs_add_le ((scale : ℝ) * l2Normalize α i * f +
        (scale : ℝ) * l2Normalize β i * e) (e * f),
        abs_add_le ((scale : ℝ) * l2Normalize α i * f) ((scale : ℝ) * l2Normalize β i * e)]
    have h1 : |(scale : ℝ) * l2Normalize α i * f| ≤ (scale : ℝ) * |l2Normalize α i| * (1 / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hSpos]
      gcongr
    have h2 : |(scale : ℝ) * l2Normalize β i * e| ≤ (scale : ℝ) * |l2Normalize β i| * (1 / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hSpos]
      gcongr
    have h3 : |e * f| ≤ 1 / 4 := by
      rw [abs_mul]
      calc
        |e| * |f| ≤ (1 / 2) * (1 / 2) := mul_le_mul he hf (abs_nonneg f) (by norm_num)
        _ = 1 / 4 := by norm_num
    linarith
  have hsum_le :
      |∑ i : Fin d,
          ((quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
            (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i))| ≤
        (scale : ℝ) * Real.sqrt d + (d : ℝ) / 4 := by
    calc
      |∑ i : Fin d,
          ((quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
            (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i))|
        ≤ ∑ i : Fin d,
            |(quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
              (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, (((scale : ℝ) / 2) * (|l2Normalize α i| + |l2Normalize β i|) + 1 / 4) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((scale : ℝ) / 2) *
            (∑ i : Fin d, |l2Normalize α i| + ∑ i : Fin d, |l2Normalize β i|) + (d : ℝ) / 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((scale : ℝ) / 2) * (Real.sqrt d + Real.sqrt d) + (d : ℝ) / 4 := by
          gcongr
          · exact sum_abs_l2Normalize_le_sqrt α
          · exact sum_abs_l2Normalize_le_sqrt β
      _ = (scale : ℝ) * Real.sqrt d + (d : ℝ) / 4 := by ring
  calc
    |∑ i : Fin d,
        ((quantizeSigned scale α i : ℝ) * (quantizeSigned scale β i : ℝ) -
          (scale : ℝ) ^ 2 * (l2Normalize α i * l2Normalize β i))| / (scale : ℝ) ^ 2
      ≤ ((scale : ℝ) * Real.sqrt d + (d : ℝ) / 4) / (scale : ℝ) ^ 2 := by
        gcongr
    _ = Real.sqrt d / (scale : ℝ) + (d : ℝ) / (4 * (scale : ℝ) ^ 2) := by
        field_simp

/-- Magnitude bound on the signed quantized inner product, guaranteeing zero wraparound under
`balancedDecode` whenever `2 * (scale ^ 2 + scale * d + d) < M`. -/
theorem natAbs_sum_quantizeSigned_le {scale d : ℕ} (hscale : 0 < scale)
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (∑ i : Fin d, quantizeSigned scale α i * quantizeSigned scale β i).natAbs ≤
      scale ^ 2 + scale * d + d := by
  have hSpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hSsq_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := pow_pos hSpos 2
  have herr := quantizeSigned_cosineSimilarity_error hscale hα hβ
  have hcos := abs_cosineSimilarity_le_one α β
  set Z : ℤ := ∑ i : Fin d, quantizeSigned scale α i * quantizeSigned scale β i
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      calc
        Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
  have hdiv : |(Z : ℝ)| / (scale : ℝ) ^ 2 ≤
      1 + Real.sqrt d / (scale : ℝ) + (d : ℝ) / (4 * (scale : ℝ) ^ 2) := by
    have htri : |(Z : ℝ) / (scale : ℝ) ^ 2| ≤
        |(Z : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| + |cosineSimilarity α β| := by
      have := abs_add_le ((Z : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β) (cosineSimilarity α β)
      simpa only [sub_add_cancel] using this
    rw [abs_div, abs_of_pos hSsq_pos] at htri
    linarith
  have hmul : |(Z : ℝ)| ≤ (scale : ℝ) ^ 2 + (scale : ℝ) * Real.sqrt d + (d : ℝ) / 4 := by
    have h := (div_le_iff₀ hSsq_pos).mp hdiv
    have hrhs :
        (1 + Real.sqrt d / (scale : ℝ) + (d : ℝ) / (4 * (scale : ℝ) ^ 2)) * (scale : ℝ) ^ 2 =
          (scale : ℝ) ^ 2 + (scale : ℝ) * Real.sqrt d + (d : ℝ) / 4 := by
      field_simp
    linarith
  have hreal : ((Z.natAbs : ℕ) : ℝ) ≤ ((scale ^ 2 + scale * d + d : ℕ) : ℝ) := by
    have habs : ((Z.natAbs : ℕ) : ℝ) = |(Z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsmul : (scale : ℝ) * Real.sqrt d ≤ (scale : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hSpos.le
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

/-- **End-to-End Signed Encrypted Cosine Similarity Theorem**: works for arbitrary nonzero
embeddings `α, β ∈ EuclideanSpace ℝ (Fin d)` (including negative coordinates) over any
`AdditivePHE (ZMod M) R C` with `2 * (scale ^ 2 + scale * d + d) < M`, using `balancedDecode`. -/
theorem encryptedCosineSimilarity_signed_error {M : ℕ} {R C : Type*}
    (S : AdditivePHE (ZMod M) R C) {scale d : ℕ} (hscale : 0 < scale)
    (hM : 2 * (scale ^ 2 + scale * d + d) < M) (hd : 0 < d)
    {α β : EuclideanSpace ℝ (Fin d)} (hα : α ≠ 0) (hβ : β ≠ 0) (rand : Fin d → R) :
    let u := quantizeSigned scale α
    let v := quantizeSigned scale β
    let encSim := algComputeSimilarity S hd
      (fun i ↦ S.enc (u i : ZMod M) (rand i)) (fun i ↦ (v i : ZMod M))
    |(balancedDecode M (S.dec encSim) : ℝ) / (scale : ℝ) ^ 2 - cosineSimilarity α β| ≤
      Real.sqrt d / (scale : ℝ) + (d : ℝ) / (4 * (scale : ℝ) ^ 2) := by
  intro u v encSim
  have hdec : S.dec encSim = ((∑ i : Fin d, u i * v i : ℤ) : ZMod M) := by
    rw [dec_algComputeSimilarity_enc]
    push_cast
    rfl
  have hbound : 2 * (∑ i : Fin d, u i * v i).natAbs < M :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (natAbs_sum_quantizeSigned_le hscale hα hβ)) hM
  rw [hdec, balancedDecode_intCast hbound]
  exact quantizeSigned_cosineSimilarity_error hscale hα hβ

/-! ### Joint Non-Vacuity Witness Across All Three Cryptosystems -/

/-- Unconditional end-to-end non-vacuity witness: concrete nonzero embeddings `α = (3, 4, 0)` and
`β = (0, 3, 4)` in `ℝ^3` simultaneously satisfy all hypotheses of the Paillier (`N = 35`,
`scale = 5`), Damgård–Jurik (`N = 35, s = 2`, `scale = 5`), and Okamoto–Uchiyama (`p = 11, q = 13,
g = 2`, `scale = 3`) encrypted cosine similarity theorems, with exact zero-error recovery
`12 / 25` at `scale = 5`. -/
theorem encryptedCosineSimilarity_nonvacuity_witness :
    let α : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
    let β : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
    ∃ (hcop35 : (35 : ℕ).Coprime (35 : ℕ).totient) (ouKey : OkamotoUchiyamaKey),
      5 ^ 2 < 35 ∧ 5 ^ 2 < 35 ^ 2 ∧ 3 ^ 2 < ouKey.p ∧
      α ≠ 0 ∧ β ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      let rP : Fin 3 → (ZMod 35)ˣ := fun _ ↦ ZMod.unitOfCoprime 2 (by decide)
      let SP := paillierAdditivePHE 35 hcop35
      let SDJ := damgardJurikAdditivePHE 35 2 (by decide) hcop35
      let u5 := quantizeNonneg 5 α
      let v5 := quantizeNonneg 5 β
      ((SP.dec (algComputeSimilarity SP (by decide)
          (fun i ↦ SP.enc (u5 i : ZMod 35) (rP i)) (fun i ↦ (v5 i : ZMod 35)))).val : ℝ) /
          (5 : ℝ) ^ 2 = cosineSimilarity α β ∧
      ((SDJ.dec (algComputeSimilarity SDJ (by decide)
          (fun i ↦ SDJ.enc (u5 i : ZMod (35 ^ 2)) (rP i))
          (fun i ↦ (v5 i : ZMod (35 ^ 2))))).val : ℝ) /
          (5 : ℝ) ^ 2 = cosineSimilarity α β := by
  let α : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 0]
  let β : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
  have hcop35 : (35 : ℕ).Coprime (35 : ℕ).totient := by decide
  let ouKey : OkamotoUchiyamaKey :=
    { p := 11
      q := 13
      g := 2
      hp := by decide
      hq := by decide
      hg_coprime := by decide
      hg_order := by decide }
  have hα : α ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [α] at this
  have hβ : β ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [β] at this
  have hα_nn : ∀ i : Fin 3, 0 ≤ α i := by
    intro i; fin_cases i <;> norm_num [α]
  have hβ_nn : ∀ i : Fin 3, 0 ≤ β i := by
    intro i; fin_cases i <;> norm_num [β]
  have hnormα : ‖α‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [α, Fin.sum_univ_three]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnormβ : ‖β‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [β, Fin.sum_univ_three]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos : cosineSimilarity α β = 12 / 25 :=
    vectorSimilarity_nonvacuity_witness.2.2.1
  have hu5 : ∀ i : Fin 3, quantizeNonneg 5 α i = ![3, 4, 0] i := by
    intro i
    simp only [quantizeNonneg, l2Normalize_apply, hnormα]
    fin_cases i <;> norm_num [α]
  have hv5 : ∀ i : Fin 3, quantizeNonneg 5 β i = ![0, 3, 4] i := by
    intro i
    simp only [quantizeNonneg, l2Normalize_apply, hnormβ]
    fin_cases i <;> norm_num [β]
  have hdot : ∑ i : Fin 3, quantizeNonneg 5 α i * quantizeNonneg 5 β i = 12 := by
    simp only [Fin.sum_univ_three, hu5, hv5]
    decide
  refine ⟨hcop35, ouKey, by decide, by decide, by decide, hα, hβ, hα_nn, hβ_nn, ?_, ?_⟩
  · dsimp only
    rw [algComputeSimilarity_exact_nat _ (by decide) _ _ _ (by rw [hdot]; decide), hdot, hcos]
    norm_num
  · dsimp only
    rw [algComputeSimilarity_exact_nat _ (by decide) _ _ _ (by rw [hdot]; decide), hdot, hcos]
    norm_num

end Papers.arxiv_2503_05850
