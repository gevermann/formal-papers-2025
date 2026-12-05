module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Rathod, Aastha Baid, Aswani Kumar
   Cherukuri, "Encrypted Federated Search Using Homomorphic Encryption", arXiv:2505.02409,
   https://arxiv.org/abs/2505.02409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2505_02409.Encoding
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate Homomorphic Vector Evaluation, CKKS Scaling, and Threshold Correctness

This module formalizes the approximate CKKS vector operations, bit-recovery threshold (`> 0.5`),
dot-product match threshold (`> 0.01`), and scaling factor (`2 ^ 40`) used in Section 6.2
(`paper.md:238-270`) of Om Rathod, Aastha Baid, and Aswani Kumar Cherukuri, *Encrypted Federated
Search Using Homomorphic Encryption* (`arXiv:2505.02409`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2505_02409.paperCKKSScale`, `Papers.arxiv_2505_02409.paperDecodeThreshold`,
  `Papers.arxiv_2505_02409.paperMatchThreshold`: the numerical parameters `2 ^ 40`, `0.5`, and
  `0.01` from `§6.2, paper.md:238, 261, 269`.
- `Papers.arxiv_2505_02409.decodeBinaryVector`: coordinatewise thresholding (`> τ`) recovering a
  binary vector from a decrypted approximate vector (`§6.2, paper.md:261`).
- `Papers.arxiv_2505_02409.ApproxHEScheme`: abstract approximate homomorphic vector encryption
  interface (`enc`, `dec`, `mul`, `sum`) over `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2505_02409.ApproxHEScheme.HasErrorBounds`: quantitative approximation error
  guarantees on fresh encryption/decryption and homomorphic dot products.
- `Papers.arxiv_2505_02409.evalSection62DotProduct`: exact model of the 9-line §6.2 server
  evaluation snippet (`paper.md:260-267`).
- `Papers.arxiv_2505_02409.evalIdealHomomorphicDotProduct`: ideal non-decrypting server
  evaluation (`§5.3, paper.md:158`).
- `Papers.arxiv_2505_02409.quantizedCKKSScheme`: concrete leveled fixed-point CKKS-scale rounding
  and additive-noise scheme instantiating `ApproxHEScheme` on the paper's exact dimension `72` and
  scale `2 ^ 40`.

## Main results

- `Papers.arxiv_2505_02409.decodeBinaryVector_exact_of_err_lt_half` and
  `Papers.arxiv_2505_02409.decodeBinaryVector_fails_at_half`: exactness and sharpness of the
  `0.5` decoding threshold (`§6.2, paper.md:261`).
- `Papers.arxiv_2505_02409.threshold_match_iff_eq_one`,
  `Papers.arxiv_2505_02409.paperMatch_iff_eq_one`, and
  `Papers.arxiv_2505_02409.paperMatch_asymmetry_false_positive_witness`: exact noise tolerance
  and asymmetry analysis of the `> 0.01` match threshold (`§6.2, paper.md:269`).
- `Papers.arxiv_2505_02409.evalSection62DotProduct_match_iff` and
  `Papers.arxiv_2505_02409.evalIdealHomomorphicDotProduct_match_iff`: end-to-end match
  equivalence for both the §6.2 pipeline and ideal non-decrypting homomorphic evaluation.
- `Papers.arxiv_2505_02409.quantizedCKKS_hasErrorBounds` and
  `Papers.arxiv_2505_02409.paperQuantizedCKKS_witness`: analytical error bounds and
  unconditional non-degenerate intended-domain witness at `d = 72`, `Δ = 2 ^ 40`, and non-zero
  noise `10⁻³`.
-/

public section

namespace Papers.arxiv_2505_02409

open scoped NNReal

/-- CKKS scaling factor `2 ^ 40` specified in `§6.2, paper.md:238, 250-251, 262-264`. -/
def paperCKKSScale : ℝ := (2 : ℝ) ^ (40 : ℕ)

/-- Stored-vector binary recovery threshold `0.5` (`val > 0.5`, `§6.2, paper.md:261`). -/
noncomputable def paperDecodeThreshold : ℝ := 1 / 2

/-- Dot-product match threshold `0.01` (`dot_product_value > 0.01`, `§6.2, paper.md:269`). -/
noncomputable def paperMatchThreshold : ℝ := 1 / 100

/-- Positivity of `paperCKKSScale`. -/
theorem paperCKKSScale_pos : 0 < paperCKKSScale := by
  unfold paperCKKSScale
  positivity

/-- Coordinatewise binary threshold decoding `[1 if val > τ else 0 for val in v]`
(`§6.2, paper.md:261`). -/
noncomputable def decodeBinaryVector {d : ℕ} (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if τ < v i then (1 : ℝ) else 0

/-- Coordinate evaluation of `decodeBinaryVector`. -/
theorem decodeBinaryVector_apply {d : ℕ} (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    decodeBinaryVector τ v i = if τ < v i then (1 : ℝ) else 0 := by
  rfl

/-- Exactness of `0.5` binary recovery (`§6.2, paper.md:261`): if `v` is `{0, 1}`-valued and
`vApprox` approximates `v` with coordinatewise error strictly less than `1 / 2`, thresholding at
`1 / 2` recovers `v` identically. -/
theorem decodeBinaryVector_exact_of_err_lt_half {d : ℕ} {v vApprox : EuclideanSpace ℝ (Fin d)}
    (hbin : ∀ i, v i = 0 ∨ v i = 1) (herr : ∀ i, |vApprox i - v i| < 1 / 2) :
    decodeBinaryVector paperDecodeThreshold vApprox = v := by
  ext i
  rw [decodeBinaryVector_apply]
  unfold paperDecodeThreshold
  have hi := abs_lt.mp (herr i)
  rcases hbin i with h0 | h1
  · rw [h0] at hi ⊢
    have hnot : ¬ (1 / 2 : ℝ) < vApprox i := by linarith
    simp only [hnot, ↓reduceIte]
  · rw [h1] at hi ⊢
    have hlt : (1 / 2 : ℝ) < vApprox i := by linarith
    simp only [hlt, ↓reduceIte]

/-- Sharpness of `0.5` binary recovery: at coordinatewise error equal to `1 / 2`, strict
thresholding `val > 0.5` fails to recover the all-ones vector. -/
theorem decodeBinaryVector_fails_at_half {d : ℕ} (hd : 0 < d) :
    ∃ v vApprox : EuclideanSpace ℝ (Fin d),
      (∀ i, v i = 0 ∨ v i = 1) ∧ (∀ i, |vApprox i - v i| ≤ 1 / 2) ∧
        decodeBinaryVector paperDecodeThreshold vApprox ≠ v := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), ?_, ?_, ?_⟩
  · intro i
    exact Or.inr rfl
  · intro i
    change |(1 / 2 : ℝ) - 1| ≤ 1 / 2
    norm_num
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) heq
    rw [decodeBinaryVector_apply] at h0
    unfold paperDecodeThreshold at h0
    have hval : (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) ⟨0, hd⟩ = (1 / 2 : ℝ) := rfl
    have hone : (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) ⟨0, hd⟩ = 1 := rfl
    rw [hval, hone] at h0
    norm_num at h0

/-- Exact match-threshold characterization for any `{0, 1}`-valued true score `s`, threshold
`τ ∈ (0, 1)`, and noisy score `sApprox` within error `ε`: when `ε ≤ τ` and `ε < 1 - τ`, testing
`τ < sApprox` recovers `s = 1` with zero false positives and zero false negatives. -/
theorem threshold_match_iff_eq_one {s sApprox τ : ℝ} {ε : ℝ≥0}
    (hbin : s = 0 ∨ s = 1) (herr : |sApprox - s| ≤ ε)
    (hlow : (ε : ℝ) ≤ τ) (hhigh : (ε : ℝ) < 1 - τ) :
    τ < sApprox ↔ s = 1 := by
  have habs := abs_le.mp herr
  rcases hbin with h0 | h1
  · rw [h0] at habs ⊢
    constructor
    · intro hlt
      linarith
    · intro h
      norm_num at h
  · rw [h1] at habs ⊢
    constructor
    · intro _
      rfl
    · intro _
      linarith

/-- Specialization to the paper's `0.01` match threshold (`§6.2, paper.md:269`): noise bound
`ε ≤ 0.01` guarantees exact match recovery (`0.01 < sApprox ↔ s = 1`). -/
theorem paperMatch_iff_eq_one {s sApprox : ℝ} {ε : ℝ≥0}
    (hbin : s = 0 ∨ s = 1) (herr : |sApprox - s| ≤ ε) (hε : (ε : ℝ) ≤ paperMatchThreshold) :
    paperMatchThreshold < sApprox ↔ s = 1 := by
  apply threshold_match_iff_eq_one hbin herr hε
  unfold paperMatchThreshold at hε ⊢
  linarith

/-- Asymmetric false-positive margin of `paperMatchThreshold = 0.01`: zero false positives whenever
noise on non-matches is at most `0.01`. -/
theorem paperMatch_no_false_positives {sApprox : ℝ} (herr : |sApprox - 0| ≤ paperMatchThreshold) :
    ¬ paperMatchThreshold < sApprox := by
  have h := (abs_le.mp herr).2
  linarith

/-- Asymmetric false-negative margin of `paperMatchThreshold = 0.01`: zero false negatives whenever
noise on matches is strictly below `0.99`. -/
theorem paperMatch_no_false_negatives {sApprox : ℝ} (herr : |sApprox - 1| < 99 / 100) :
    paperMatchThreshold < sApprox := by
  have h := (abs_lt.mp herr).1
  unfold paperMatchThreshold
  linarith

/-- Sharpness witness for the asymmetry of `paperMatchThreshold = 0.01` (`§6.2, paper.md:269`):
at additive noise `0.02` (`1 / 50`), a non-matching score (`s = 0`) triggers a false positive under
`> 0.01`, whereas the symmetric midpoint threshold `> 0.5` rejects it. -/
theorem paperMatch_asymmetry_false_positive_witness :
    ∃ sApprox : ℝ, |sApprox - 0| = 1 / 50 ∧ paperMatchThreshold < sApprox ∧
      ¬ (1 / 2 : ℝ) < sApprox := by
  refine ⟨1 / 50, by norm_num, ?_, by norm_num⟩
  unfold paperMatchThreshold
  norm_num

/-- Abstract approximate homomorphic vector encryption interface over `EuclideanSpace ℝ (Fin d)`
supporting encryption, decryption, element-wise ciphertext multiplication, and slot summation
(`§6.2, paper.md:250-267`). -/
@[ext]
structure ApproxHEScheme (d : ℕ) (PK SK C : Type*) where
  /-- Encrypt a real vector under a public context/key. -/
  enc : PK → EuclideanSpace ℝ (Fin d) → C
  /-- Decrypt a ciphertext under a secret context/key. -/
  dec : SK → C → EuclideanSpace ℝ (Fin d)
  /-- Homomorphic element-wise product (`encrypted_search_vector * encrypted_db_vector`). -/
  mul : PK → C → C → C
  /-- Homomorphic slot summation placing the sum into coordinate `0` (`encrypted_product.sum()`). -/
  sum : PK → C → C

/-- Quantitative approximation error specification for an `ApproxHEScheme` on unit-cube vectors
(`|v i| ≤ 1`, covering all `{0, 1}`-valued encodings). -/
structure ApproxHEScheme.HasErrorBounds {d : ℕ} {PK SK C : Type*}
    (S : ApproxHEScheme d PK SK C) (hd : 0 < d) (pk : PK) (sk : SK)
    (encErr dotErr : ℝ≥0) : Prop where
  /-- Coordinatewise fresh encrypt-then-decrypt approximation bound. -/
  dec_enc_err : ∀ v : EuclideanSpace ℝ (Fin d), (∀ i, |v i| ≤ 1) →
    ∀ i, |S.dec sk (S.enc pk v) i - v i| ≤ encErr
  /-- Homomorphic dot-product approximation bound in coordinate `0`. -/
  dec_dot_err : ∀ u v : EuclideanSpace ℝ (Fin d),
    (∀ i, |u i| ≤ 1) → (∀ i, |v i| ≤ 1) →
      |S.dec sk (S.sum pk (S.mul pk (S.enc pk u) (S.enc pk v))) ⟨0, hd⟩ - inner ℝ u v| ≤ dotErr

/-- Exact model of the §6.2 9-line dot-product routine (`paper.md:260-267`): decrypt stored vector,
threshold at `> 0.5`, re-encrypt both query and decoded database vectors, multiply element-wise,
sum, and read slot `0` after decryption. -/
noncomputable def evalSection62DotProduct {d : ℕ} {PK SK C : Type*}
    (S : ApproxHEScheme d PK SK C) (hd : 0 < d) (pk : PK) (sk : SK)
    (queryVec : EuclideanSpace ℝ (Fin d)) (storedCt : C) : ℝ :=
  let decrypted := S.dec sk storedCt
  let decoded := decodeBinaryVector paperDecodeThreshold decrypted
  let encQuery := S.enc pk queryVec
  let encDb := S.enc pk decoded
  let encProd := S.mul pk encQuery encDb
  let dotCt := S.sum pk encProd
  S.dec sk dotCt ⟨0, hd⟩

/-- Ideal non-decrypting server evaluation (`§5.3, paper.md:158`): multiply the encrypted query
directly with the stored encrypted vector, sum homomorphically, and decrypt only the final scalar
score at the authorized client. -/
noncomputable def evalIdealHomomorphicDotProduct {d : ℕ} {PK SK C : Type*}
    (S : ApproxHEScheme d PK SK C) (hd : 0 < d) (pk : PK) (sk : SK)
    (queryVec : EuclideanSpace ℝ (Fin d)) (storedCt : C) : ℝ :=
  let encQuery := S.enc pk queryVec
  let encProd := S.mul pk encQuery storedCt
  let dotCt := S.sum pk encProd
  S.dec sk dotCt ⟨0, hd⟩

private theorem abs_le_one_of_binary {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hbin : ∀ i, v i = 0 ∨ v i = 1) (i : Fin d) : |v i| ≤ 1 := by
  rcases hbin i with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- End-to-end correctness of the §6.2 dot-product matching pipeline (`paper.md:260-269`): when the
keyword vocabulary has distinct normalized entries and the approximate HE scheme satisfies
`encErr < 1 / 2` and `dotErr ≤ 0.01`, the pipeline returns a match (`> 0.01`) if and only if
`normalizeTerm query` is in the vocabulary and is a substring of `normalizeTerm crimeType`. -/
theorem evalSection62DotProduct_match_iff {PK SK C : Type*} {keywords : List String}
    (hd : 0 < keywords.length) (hnodup : (keywords.map normalizeTerm).Nodup)
    (S : ApproxHEScheme keywords.length PK SK C) (pk : PK) (sk : SK)
    {encErr dotErr : ℝ≥0}
    (hbound : S.HasErrorBounds hd pk sk encErr dotErr)
    (henc : (encErr : ℝ) < 1 / 2) (hdot : (dotErr : ℝ) ≤ paperMatchThreshold)
    (query crimeType : String) :
    paperMatchThreshold <
        evalSection62DotProduct S hd pk sk
          (encodeSearchTerm keywords query)
          (S.enc pk (vectorizeCrimeType keywords crimeType)) ↔
      normalizeTerm query ∈ keywords.map normalizeTerm ∧
        isSubstring (normalizeTerm query) (normalizeTerm crimeType) := by
  let qVec := encodeSearchTerm keywords query
  let rVec := vectorizeCrimeType keywords crimeType
  have hqBin := encodeSearchTerm_binary keywords query
  have hrBin := vectorizeCrimeType_binary keywords crimeType
  have hdec : decodeBinaryVector paperDecodeThreshold (S.dec sk (S.enc pk rVec)) = rVec := by
    apply decodeBinaryVector_exact_of_err_lt_half hrBin
    intro i
    exact lt_of_le_of_lt (hbound.dec_enc_err rVec (abs_le_one_of_binary hrBin) i) henc
  have heval : evalSection62DotProduct S hd pk sk qVec (S.enc pk rVec) =
      S.dec sk (S.sum pk (S.mul pk (S.enc pk qVec) (S.enc pk rVec))) ⟨0, hd⟩ := by
    unfold evalSection62DotProduct
    dsimp only
    rw [hdec]
  rw [heval]
  have herr := hbound.dec_dot_err qVec rVec
    (abs_le_one_of_binary hqBin) (abs_le_one_of_binary hrBin)
  have hbin := inner_encodeSearchTerm_vectorizeCrimeType_binary hnodup query crimeType
  rw [paperMatch_iff_eq_one hbin herr hdot]
  rw [inner_encodeSearchTerm_vectorizeCrimeType hnodup]
  split_ifs with hcond
  · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hcond⟩

/-- End-to-end correctness of ideal non-decrypting homomorphic dot-product matching (`§5.3,
paper.md:158`): requires only `dotErr ≤ 0.01` without ever decrypting stored database vectors on
the server. -/
theorem evalIdealHomomorphicDotProduct_match_iff {PK SK C : Type*} {keywords : List String}
    (hd : 0 < keywords.length) (hnodup : (keywords.map normalizeTerm).Nodup)
    (S : ApproxHEScheme keywords.length PK SK C) (pk : PK) (sk : SK)
    {encErr dotErr : ℝ≥0}
    (hbound : S.HasErrorBounds hd pk sk encErr dotErr)
    (hdot : (dotErr : ℝ) ≤ paperMatchThreshold)
    (query crimeType : String) :
    paperMatchThreshold <
        evalIdealHomomorphicDotProduct S hd pk sk
          (encodeSearchTerm keywords query)
          (S.enc pk (vectorizeCrimeType keywords crimeType)) ↔
      normalizeTerm query ∈ keywords.map normalizeTerm ∧
        isSubstring (normalizeTerm query) (normalizeTerm crimeType) := by
  let qVec := encodeSearchTerm keywords query
  let rVec := vectorizeCrimeType keywords crimeType
  have hqBin := encodeSearchTerm_binary keywords query
  have hrBin := vectorizeCrimeType_binary keywords crimeType
  have heval : evalIdealHomomorphicDotProduct S hd pk sk qVec (S.enc pk rVec) =
      S.dec sk (S.sum pk (S.mul pk (S.enc pk qVec) (S.enc pk rVec))) ⟨0, hd⟩ := rfl
  rw [heval]
  have herr := hbound.dec_dot_err qVec rVec
    (abs_le_one_of_binary hqBin) (abs_le_one_of_binary hrBin)
  have hbin := inner_encodeSearchTerm_vectorizeCrimeType_binary hnodup query crimeType
  rw [paperMatch_iff_eq_one hbin herr hdot]
  rw [inner_encodeSearchTerm_vectorizeCrimeType hnodup]
  split_ifs with hcond
  · exact ⟨fun _ ↦ hcond, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hcond⟩

/-- Public CKKS scale parameter context (`scale > 0`). -/
@[ext]
structure QuantizedCKKSPublic where
  /-- Positive scaling factor `Δ` (e.g., `2 ^ 40`). -/
  scale : ℝ
  /-- Positivity of `scale`. -/
  scale_pos : 0 < scale

/-- Secret CKKS decryption context carrying the matching scale and bounded additive decryption
noise. -/
@[ext]
structure QuantizedCKKSSecret (d : ℕ) where
  /-- Positive scaling factor `Δ`. -/
  scale : ℝ
  /-- Positivity of `scale`. -/
  scale_pos : 0 < scale
  /-- Coordinatewise additive decryption noise modeling CKKS approximation error. -/
  noise : Fin d → ℝ

/-- Leveled quantized CKKS ciphertext storing integer-scaled slots and multiplicative depth. -/
@[ext]
structure QuantizedCKKSCt (d : ℕ) where
  /-- Integer-rounded scaled slots. -/
  slots : Fin d → ℤ
  /-- Multiplicative depth (`1` for fresh encryption, `2` for product/sum). -/
  scaleLevel : ℕ

/-- Concrete leveled fixed-point CKKS-scale rounding and bounded-noise scheme instantiating
`ApproxHEScheme`. -/
noncomputable def quantizedCKKSScheme (d : ℕ) :
    ApproxHEScheme d QuantizedCKKSPublic (QuantizedCKKSSecret d) (QuantizedCKKSCt d) where
  enc pk v := ⟨fun i ↦ round (pk.scale * v i), 1⟩
  dec sk c := WithLp.toLp 2 fun i ↦ (c.slots i : ℝ) / sk.scale ^ c.scaleLevel + sk.noise i
  mul _ c₁ c₂ := ⟨fun i ↦ c₁.slots i * c₂.slots i, c₁.scaleLevel + c₂.scaleLevel⟩
  sum _ c := ⟨fun _ ↦ ∑ i : Fin d, c.slots i, c.scaleLevel⟩

private theorem round_div_error {Δ x : ℝ} (hΔ : 0 < Δ) :
    |(round (Δ * x) : ℝ) / Δ - x| ≤ 1 / (2 * Δ) := by
  have h1 : |(round (Δ * x) : ℝ) - Δ * x| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round (Δ * x)
  have hdiv : (round (Δ * x) : ℝ) / Δ - x = ((round (Δ * x) : ℝ) - Δ * x) / Δ := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hΔ]
  have hstep : |(round (Δ * x) : ℝ) - Δ * x| / Δ ≤ (1 / 2) / Δ :=
    div_le_div_of_nonneg_right h1 hΔ.le
  linarith [show (1 / 2 : ℝ) / Δ = 1 / (2 * Δ) by ring]

private theorem round_mul_div_error {Δ a b : ℝ} (hΔ : 0 < Δ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |((round (Δ * a) : ℝ) * (round (Δ * b) : ℝ)) / Δ ^ 2 - a * b| ≤
      1 / Δ + 1 / (4 * Δ ^ 2) := by
  set a' : ℝ := (round (Δ * a) : ℝ) / Δ
  set b' : ℝ := (round (Δ * b) : ℝ) / Δ
  have ha' : |a' - a| ≤ 1 / (2 * Δ) := round_div_error hΔ
  have hb' : |b' - b| ≤ 1 / (2 * Δ) := round_div_error hΔ
  have hb'_bound : |b'| ≤ 1 + 1 / (2 * Δ) := by
    have htri := abs_sub_abs_le_abs_sub b' b
    linarith
  have hrew : ((round (Δ * a) : ℝ) * (round (Δ * b) : ℝ)) / Δ ^ 2 - a * b =
      (a' - a) * b' + a * (b' - b) := by
    simp only [a', b']
    field_simp
    ring
  rw [hrew]
  calc |(a' - a) * b' + a * (b' - b)|
      ≤ |(a' - a) * b'| + |a * (b' - b)| := abs_add_le _ _
    _ = |a' - a| * |b'| + |a| * |b' - b| := by rw [abs_mul, abs_mul]
    _ ≤ (1 / (2 * Δ)) * (1 + 1 / (2 * Δ)) + 1 * (1 / (2 * Δ)) := by
        gcongr
    _ = 1 / Δ + 1 / (4 * Δ ^ 2) := by
        field_simp
        ring

/-- Analytical error-bound theorem for `quantizedCKKSScheme`: when `sk.scale = pk.scale` (`= Δ`)
and `∀ i, |sk.noise i| ≤ ηMax`, fresh encryption error is bounded by `1 / (2 * Δ) + ηMax` and
homomorphic dot-product error on unit-cube vectors is bounded by
`d * (1 / Δ + 1 / (4 * Δ ^ 2)) + ηMax`. -/
theorem quantizedCKKS_hasErrorBounds {d : ℕ} (hd : 0 < d)
    (pk : QuantizedCKKSPublic) (sk : QuantizedCKKSSecret d)
    (hscale : sk.scale = pk.scale) (ηMax : ℝ≥0)
    (hnoise : ∀ i, |sk.noise i| ≤ ηMax) :
    (quantizedCKKSScheme d).HasErrorBounds hd pk sk
      ⟨1 / (2 * pk.scale) + ηMax, by have := pk.scale_pos; positivity⟩
      ⟨(d : ℝ) * (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) + ηMax, by
        have := pk.scale_pos; positivity⟩ := by
  have hΔ : 0 < pk.scale := pk.scale_pos
  constructor
  · intro v _ i
    change |(round (pk.scale * v i) : ℝ) / sk.scale ^ 1 + sk.noise i - v i| ≤
      1 / (2 * pk.scale) + (ηMax : ℝ)
    rw [hscale, pow_one]
    have hrew : (round (pk.scale * v i) : ℝ) / pk.scale + sk.noise i - v i =
        ((round (pk.scale * v i) : ℝ) / pk.scale - v i) + sk.noise i := by ring
    rw [hrew]
    calc |((round (pk.scale * v i) : ℝ) / pk.scale - v i) + sk.noise i|
        ≤ |(round (pk.scale * v i) : ℝ) / pk.scale - v i| + |sk.noise i| := abs_add_le _ _
      _ ≤ 1 / (2 * pk.scale) + ηMax := add_le_add (round_div_error hΔ) (hnoise i)
  · intro u v hu hv
    change |((∑ i : Fin d, round (pk.scale * u i) * round (pk.scale * v i) : ℤ) : ℝ) /
        sk.scale ^ (1 + 1) + sk.noise ⟨0, hd⟩ - inner ℝ u v| ≤
      (d : ℝ) * (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) + (ηMax : ℝ)
    rw [hscale, show (1 : ℕ) + 1 = 2 by rfl, PiLp.inner_apply]
    push_cast
    rw [Finset.sum_div]
    have hrew : (∑ i : Fin d, ((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
          pk.scale ^ 2) + sk.noise ⟨0, hd⟩ - ∑ i : Fin d, inner ℝ (u i) (v i) =
        (∑ i : Fin d, (((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
          pk.scale ^ 2 - u i * v i)) + sk.noise ⟨0, hd⟩ := by
      have hcomm : ∀ i : Fin d, inner ℝ (u i) (v i) = u i * v i := by
        intro i
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [hcomm]
      rw [Finset.sum_sub_distrib]
      ring
    rw [hrew]
    have hsum : |∑ i : Fin d, (((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
          pk.scale ^ 2 - u i * v i)| ≤
        (d : ℝ) * (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) := by
      calc |∑ i : Fin d, (((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
              pk.scale ^ 2 - u i * v i)|
          ≤ ∑ i : Fin d, |((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
              pk.scale ^ 2 - u i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) := by
            exact Finset.sum_le_sum fun i _ ↦ round_mul_div_error hΔ (hu i) (hv i)
        _ = (d : ℝ) * (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |(∑ i : Fin d, (((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
            pk.scale ^ 2 - u i * v i)) + sk.noise ⟨0, hd⟩|
        ≤ |∑ i : Fin d, (((round (pk.scale * u i) : ℝ) * (round (pk.scale * v i) : ℝ)) /
            pk.scale ^ 2 - u i * v i)| + |sk.noise ⟨0, hd⟩| := abs_add_le _ _
      _ ≤ (d : ℝ) * (1 / pk.scale + 1 / (4 * pk.scale ^ 2)) + ηMax :=
          add_le_add hsum (hnoise ⟨0, hd⟩)

/-- Concrete public CKKS context for the paper's parameters (`Δ = 2 ^ 40`, `§6.2, paper.md:238`). -/
def paperCKKSPublic : QuantizedCKKSPublic :=
  ⟨paperCKKSScale, paperCKKSScale_pos⟩

/-- Concrete non-degenerate secret CKKS context at `d = 72`, `Δ = 2 ^ 40`, with non-zero
alternating noise `± 10⁻³` (`|noise i| = 1 / 1000`). -/
noncomputable def paperCKKSSecret : QuantizedCKKSSecret paperKeywords.length where
  scale := paperCKKSScale
  scale_pos := paperCKKSScale_pos
  noise := fun i ↦ if i.val % 2 = 0 then 1 / 1000 else -(1 / 1000)

/-- Unconditional non-degenerate intended-domain witness for `evalSection62DotProduct_match_iff`
and `evalIdealHomomorphicDotProduct_match_iff` at the paper's exact vocabulary size `72`,
scale `2 ^ 40`, and non-zero decryption noise `± 10⁻³`. -/
theorem paperQuantizedCKKS_witness :
    ∃ (hd : 0 < paperKeywords.length) (encErr dotErr : ℝ≥0),
      (quantizedCKKSScheme paperKeywords.length).HasErrorBounds hd
          paperCKKSPublic paperCKKSSecret encErr dotErr ∧
        (encErr : ℝ) < 1 / 2 ∧
        (dotErr : ℝ) ≤ paperMatchThreshold ∧
        (∀ i, |paperCKKSSecret.noise i| = 1 / 1000) := by
  have hd : 0 < paperKeywords.length := by
    rw [paperKeywords_length]
    omega
  have hnoise_eq : ∀ i, |paperCKKSSecret.noise i| = 1 / 1000 := by
    intro i
    change |if i.val % 2 = 0 then (1 / 1000 : ℝ) else -(1 / 1000)| = 1 / 1000
    split_ifs <;> norm_num
  have hnoise_le : ∀ i, |paperCKKSSecret.noise i| ≤ (⟨1 / 1000, by norm_num⟩ : ℝ≥0) := by
    intro i
    exact le_of_eq (hnoise_eq i)
  have hbound := quantizedCKKS_hasErrorBounds hd paperCKKSPublic paperCKKSSecret
    rfl ⟨1 / 1000, by norm_num⟩ hnoise_le
  refine ⟨hd, _, _, hbound, ?_, ?_, hnoise_eq⟩
  · change 1 / (2 * paperCKKSScale) + 1 / 1000 < 1 / 2
    unfold paperCKKSScale
    norm_num
  · change (paperKeywords.length : ℝ) *
        (1 / paperCKKSScale + 1 / (4 * paperCKKSScale ^ 2)) + 1 / 1000 ≤ paperMatchThreshold
    rw [paperKeywords_length]
    unfold paperCKKSScale paperMatchThreshold
    norm_num

end Papers.arxiv_2505_02409
