module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Kapoor, Yash Bhisikar, Benjamin
   Freed, Jan Peters, Mingfei Sun, "Learning what to say and how precisely: Efficient
   Communication via Differentiable Discrete Communication Learning", arXiv:2511.01554 (v1),
   https://arxiv.org/abs/2511.01554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2511_01554.Quantization

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Differentiable Communication Cost, Variable-Length Coding, and Rate-Distortion Analysis

Formalizes the variable-length signed binary coding scheme, the exact expected message and
expected magnitude under uniform dither, the Jensen upper bound deriving the differentiable
communication loss for unbounded signals, analytical and differentiability properties of the
surrogate loss, the discrete Shannon gap, and regularization trade-off monotonicity.

## Main declarations

- `Papers.«arxiv-2511.01554».zigZagEncode`, `Papers.«arxiv-2511.01554».zigZagDecode`,
  `Papers.«arxiv-2511.01554».zigZagEquiv`: ZigZag bijection `ℤ ≃ ℕ` sending `m ≥ 0` to `2|m|`
  and `m < 0` to `2|m| - 1`.
- `Papers.«arxiv-2511.01554».natToBitstring`, `Papers.«arxiv-2511.01554».bitstringToNat`,
  `Papers.«arxiv-2511.01554».bitstringEquivNat`, `Papers.«arxiv-2511.01554».signedVarlenCode`:
  bijective base-2 variable-length binary code `ℕ ≃ List Bool` and composite signed integer code
  `ℤ ≃ List Bool` mapping `0` to `[]` with `length(m_b) ≤ log₂(2|m| + 1)`.
- `Papers.«arxiv-2511.01554».expected_nearestQuantizeIndex`,
  `Papers.«arxiv-2511.01554».expected_abs_nearestQuantizeIndex`: exact conditional expectations
  `𝔼[m | z] = z / δ` and `𝔼[|m| | z] = |z| / δ` for all `z : ℝ` under uniform dither on
  `(-δ / 2, δ / 2)`.
- `Papers.«arxiv-2511.01554».strictConcaveOn_logb_two_Ioi`,
  `Papers.«arxiv-2511.01554».concaveOn_logb_two_Ici_one`,
  `Papers.«arxiv-2511.01554».expected_logb_two_mul_add_one_le`: concavity of `log₂` and Jensen
  inequality `𝔼[log₂(2M + 1)] ≤ log₂(2𝔼[M] + 1)`.
- `Papers.«arxiv-2511.01554».scalarCommLoss`, `Papers.«arxiv-2511.01554».totalCommLoss`,
  `Papers.«arxiv-2511.01554».expected_bitLength_le_scalarCommLoss`,
  `Papers.«arxiv-2511.01554».expected_totalBitLength_le_totalCommLoss`: scalar and multi-agent
  communication losses bounding expected bit length.
- `Papers.«arxiv-2511.01554».hasDerivAt_scalarCommLoss_magnitude`,
  `Papers.«arxiv-2511.01554».hasDerivAt_scalarCommLoss_of_ne_zero`,
  `Papers.«arxiv-2511.01554».not_differentiableAt_scalarCommLoss_zero`: differentiability with
  respect to magnitude `|z|` and signal `z ≠ 0`, and non-differentiability at `z = 0`.
- `Papers.«arxiv-2511.01554».pmfShannonEntropyBits`, `Papers.«arxiv-2511.01554».shannonGap`,
  `Papers.«arxiv-2511.01554».regularizedObjective_rate_le_of_lt`,
  `Papers.«arxiv-2511.01554».regularizedObjective_return_le_of_lt`: Shannon entropy in bits,
  Shannon gap, and monotonicity of communication rate and task return in the penalty `λ`.

## Source correspondence

- `arXiv:2511.01554v1` (`iclr2026_conference.tex`):
  - Section 2.2 (`\label{sec:preliminaries}`, line 153) & Appendix B (`\label{app:loss_derivation}`,
    Step 1, lines 642–647, Eq. (20) `\label{eq:len_m_rigorous}`): `zigZagEncode`, `zigZagDecode`,
    `zigZagEquiv`, `zigZagEncode_le_two_mul_abs`, `natToBitstring`, `natToBitstring_zero`,
    `natToBitstring_succ`, `bitstringToNat`, `bitstringEquivNat`, `signedVarlenCode`,
    `signedVarlenCode_apply`, `signedVarlenCode_symm_apply`, `signedVarlenCode_zero`,
    `two_pow_length_natToBitstring_le`, `natToBitstring_length_le_logb`,
    `signedVarlenCode_length_le_logb`.
  - Section 4.1 (line 179) & Appendix B (Step 2, lines 649–658, Eqs. (21)–(22)
    `\label{eq:expected_magnitude_rigorous}`): `nearestQuantizeIndex_nonneg_of_nonneg`,
    `nearestQuantizeIndex_nonpos_of_nonpos`, `expected_nearestQuantizeIndex`,
    `expected_abs_nearestQuantizeIndex`.
  - Section 4.1 (lines 178–185, Eq. (1) `\label{eq:comms_cost}`), Section 5.1 (lines 241–248),
    & Appendix B (Step 3, lines 660–683, Eqs. (23)–(26)):
    `strictConcaveOn_logb_two_Ioi`, `concaveOn_logb_two_Ici_one`,
    `expected_logb_two_mul_add_one_le`, `expected_bitLength_le_logb_expected_abs`,
    `scalarCommLoss`, `expected_bitLength_le_scalarCommLoss`, `totalCommLoss`,
    `expected_totalBitLength_le_totalCommLoss`, `scalarCommLoss_nonneg`,
    `scalarCommLoss_eq_zero_iff`, `strictMonoOn_scalarCommLoss_Ici`, `scalarCommLoss_anti_step`,
    `hasDerivAt_scalarCommLoss_magnitude`, `hasDerivAt_scalarCommLoss_of_ne_zero`,
    `not_differentiableAt_scalarCommLoss_zero`.
  - Section 4.2 (lines 186–188), Section 5.1 (lines 238–254), Appendix D
    (`\label{app:comms_penalty}`, Figure 6 `\label{fig:shannon_gap}`, lines 709–726), &
    Appendix I (`\label{app:hyperparameters}`, lines 1149–1152): `pmfShannonEntropyBits`,
    `pmfShannonEntropyBits_eq_neg_sum_mul_logb`, `pmfShannonEntropyBits_nonneg`,
    `pmfShannonEntropyBits_le_logb_card`, `shannonGap`, `shannonGap_nonneg_iff`,
    `regularizedObjective`, `regularizedObjective_rate_le_of_lt`,
    `regularizedObjective_return_le_of_lt`.

## Formalization notes

Note that `expected_abs_nearestQuantizeIndex` establishes `𝔼[|m| | z] = |z| / δ` as an exact
identity for all `z : ℝ` rather than merely an asymptotic approximation for `|z| ≫ δ`, because the
rounded noisy index `⌊(z + ε) / δ + 1 / 2⌋` never reverses the sign of `z` on `(-δ / 2, δ / 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_01554

open MeasureTheory ProbabilityTheory Set

/-! ### ZigZag integer mapping and lossless variable-length binary code -/

/-- ZigZag encoding mapping signed integers `m : ℤ` bijectively to `ℕ` via `2|m|` for `m ≥ 0` and
`2|m| - 1` for `m < 0`. -/
def zigZagEncode (m : ℤ) : ℕ :=
  if 0 ≤ m then 2 * m.natAbs else 2 * m.natAbs - 1

/-- Inverse ZigZag decoding mapping even `n : ℕ` to `n / 2` and odd `n : ℕ` to `-(n / 2 + 1)`. -/
def zigZagDecode (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ))

/-- Definitional unfolding of `zigZagEncode`. -/
theorem zigZagEncode_def (m : ℤ) :
    zigZagEncode m = if 0 ≤ m then 2 * m.natAbs else 2 * m.natAbs - 1 := by rfl

/-- Definitional unfolding of `zigZagDecode`. -/
theorem zigZagDecode_def (n : ℕ) :
    zigZagDecode n = if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ)) := by rfl

private lemma zigZagDecode_zigZagEncode (m : ℤ) : zigZagDecode (zigZagEncode m) = m := by
  unfold zigZagEncode zigZagDecode
  by_cases hm : 0 ≤ m
  · have heven : (2 * m.natAbs) % 2 = 0 := by omega
    have hdiv : (2 * m.natAbs) / 2 = m.natAbs := by omega
    simp only [hm, heven, ↓reduceIte, hdiv, Int.natAbs_of_nonneg hm]
  · have hodd : (2 * m.natAbs - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m.natAbs - 1) / 2 + 1 = m.natAbs := by omega
    simp only [hm, hodd, ↓reduceIte, hdiv]
    omega

private lemma zigZagEncode_zigZagDecode (n : ℕ) : zigZagEncode (zigZagDecode n) = n := by
  unfold zigZagEncode zigZagDecode
  by_cases hn : n % 2 = 0
  · have hnn : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    simp only [hn, hnn, ↓reduceIte, Int.natAbs_natCast]
    omega
  · have hneg : ¬ (0 : ℤ) ≤ -(((n / 2 + 1 : ℕ) : ℤ)) := by omega
    simp only [hn, hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    omega

/-- Bijective ZigZag equivalence `ℤ ≃ ℕ` interleaving non-negative and negative integers by
magnitude. -/
def zigZagEquiv : ℤ ≃ ℕ where
  toFun := zigZagEncode
  invFun := zigZagDecode
  left_inv := zigZagDecode_zigZagEncode
  right_inv := zigZagEncode_zigZagDecode

@[simp]
theorem zigZagEquiv_apply (m : ℤ) : zigZagEquiv m = zigZagEncode m := by rfl

@[simp]
theorem zigZagEquiv_symm_apply (n : ℕ) : zigZagEquiv.symm n = zigZagDecode n := by rfl

@[simp]
theorem zigZagEncode_zero : zigZagEncode 0 = 0 := by simp [zigZagEncode]

private lemma cast_natAbs_eq_abs (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by simp

/-- For non-negative integers `m ≥ 0`, the real-cast ZigZag code equals `2 * |m|`. -/
@[simp]
theorem zigZagEncode_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    (zigZagEncode m : ℝ) = 2 * |(m : ℝ)| := by
  simp only [zigZagEncode, hm, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, cast_natAbs_eq_abs]

/-- For negative integers `m < 0`, the real-cast ZigZag code equals `2 * |m| - 1`. -/
@[simp]
theorem zigZagEncode_of_neg {m : ℤ} (hm : m < 0) :
    (zigZagEncode m : ℝ) = 2 * |(m : ℝ)| - 1 := by
  have hnot : ¬ 0 ≤ m := not_le.mpr hm
  have hge : 1 ≤ 2 * m.natAbs := by omega
  simp only [zigZagEncode, hnot, ↓reduceIte, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, cast_natAbs_eq_abs]

/-- For every signed integer `m : ℤ`, the ZigZag code satisfies `(zigZagEncode m : ℝ) ≤ 2 * |m|`. -/
theorem zigZagEncode_le_two_mul_abs (m : ℤ) :
    (zigZagEncode m : ℝ) ≤ 2 * |(m : ℝ)| := by
  rcases le_or_gt 0 m with hm | hm
  · rw [zigZagEncode_of_nonneg hm]
  · rw [zigZagEncode_of_neg hm]; linarith

/-- Canonical bijective base-2 variable-length encoding of `ℕ` into binary codewords `List Bool`,
mapping `0` to the empty bitstring `[]`. -/
def natToBitstring : ℕ → List Bool
  | 0 => []
  | k + 1 => (decide (k % 2 = 1)) :: natToBitstring (k / 2)

/-- Inverse decoding of a bijective base-2 variable-length codeword `List Bool` into `ℕ`. -/
def bitstringToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 else 1) + 2 * bitstringToNat bs

@[simp]
theorem natToBitstring_zero : natToBitstring 0 = [] := by simp [natToBitstring]

@[simp]
theorem natToBitstring_succ (k : ℕ) :
    natToBitstring (k + 1) = decide (k % 2 = 1) :: natToBitstring (k / 2) := by
  rw [natToBitstring]

@[simp]
theorem bitstringToNat_nil : bitstringToNat [] = 0 := by rfl

@[simp]
theorem bitstringToNat_cons (b : Bool) (bs : List Bool) :
    bitstringToNat (b :: bs) = (if b then 2 else 1) + 2 * bitstringToNat bs := by rfl

private lemma bitstringToNat_natToBitstring : ∀ n : ℕ, bitstringToNat (natToBitstring n) = n
  | 0 => by simp
  | k + 1 => by
      have ih := bitstringToNat_natToBitstring (k / 2)
      simp only [natToBitstring, bitstringToNat, ih]
      by_cases hk : k % 2 = 1 <;> simp [hk] <;> omega

private lemma natToBitstring_bitstringToNat :
    ∀ bs : List Bool, natToBitstring (bitstringToNat bs) = bs
  | [] => by simp
  | false :: bs => by
      have ih := natToBitstring_bitstringToNat bs
      have hval : bitstringToNat (false :: bs) = 2 * bitstringToNat bs + 1 := by simp; omega
      have hmod : (2 * bitstringToNat bs) % 2 ≠ 1 := by omega
      have hdiv : (2 * bitstringToNat bs) / 2 = bitstringToNat bs := by omega
      rw [hval, natToBitstring, decide_eq_false hmod, hdiv, ih]
  | true :: bs => by
      have ih := natToBitstring_bitstringToNat bs
      have hval : bitstringToNat (true :: bs) = (2 * bitstringToNat bs + 1) + 1 := by simp; omega
      have hmod : (2 * bitstringToNat bs + 1) % 2 = 1 := by omega
      have hdiv : (2 * bitstringToNat bs + 1) / 2 = bitstringToNat bs := by omega
      rw [hval, natToBitstring, decide_eq_true hmod, hdiv, ih]

/-- Bijective base-2 variable-length binary code equivalence `ℕ ≃ List Bool`. -/
def bitstringEquivNat : ℕ ≃ List Bool where
  toFun := natToBitstring
  invFun := bitstringToNat
  left_inv := bitstringToNat_natToBitstring
  right_inv := natToBitstring_bitstringToNat

@[simp]
theorem bitstringEquivNat_apply (n : ℕ) : bitstringEquivNat n = natToBitstring n := by rfl

@[simp]
theorem bitstringEquivNat_symm_apply (bs : List Bool) :
    bitstringEquivNat.symm bs = bitstringToNat bs := by rfl

private lemma two_pow_length_natToBitstring_le_nat :
    ∀ k : ℕ, 2 ^ (natToBitstring k).length ≤ k + 1
  | 0 => by simp
  | k + 1 => by
      have ih := two_pow_length_natToBitstring_le_nat (k / 2)
      simp only [natToBitstring, List.length_cons, Nat.pow_succ]
      omega

/-- Exponential length bound `2 ^ length(natToBitstring k) ≤ k + 1` for every `k : ℕ`. -/
theorem two_pow_length_natToBitstring_le (k : ℕ) :
    (2 : ℝ) ^ (natToBitstring k).length ≤ (k : ℝ) + 1 := by
  exact_mod_cast two_pow_length_natToBitstring_le_nat k

/-- Logarithmic bit-length bound `length(natToBitstring k) ≤ log₂(k + 1)` for every `k : ℕ`. -/
theorem natToBitstring_length_le_logb (k : ℕ) :
    ((natToBitstring k).length : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_natCast]
  exact two_pow_length_natToBitstring_le k

/-- Lossless variable-length binary code `ℤ ≃ List Bool` obtained by composing the ZigZag integer
bijection with the bijective base-2 binary code. -/
def signedVarlenCode : ℤ ≃ List Bool :=
  zigZagEquiv.trans bitstringEquivNat

/-- Unapplied definitional unfolding of `signedVarlenCode`. -/
theorem signedVarlenCode_def : ⇑signedVarlenCode = natToBitstring ∘ zigZagEncode := by rfl

@[simp]
theorem signedVarlenCode_apply (m : ℤ) :
    signedVarlenCode m = natToBitstring (zigZagEncode m) := by rfl

@[simp]
theorem signedVarlenCode_symm_apply (bs : List Bool) :
    signedVarlenCode.symm bs = zigZagDecode (bitstringToNat bs) := by rfl

/-- Message `0 : ℤ` maps to the empty bitstring `[]` of zero bits. -/
theorem signedVarlenCode_zero : signedVarlenCode 0 = [] := by simp

/-- Information-theoretic upper bound on the bit length of any encoded signed integer message:
`length(signedVarlenCode m) ≤ log₂(2|m| + 1)`. -/
theorem signedVarlenCode_length_le_logb (m : ℤ) :
    ((signedVarlenCode m).length : ℝ) ≤ Real.logb 2 (2 * |(m : ℝ)| + 1) := by
  rw [signedVarlenCode_apply]
  refine (natToBitstring_length_le_logb (zigZagEncode m)).trans ?_
  apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
  linarith [zigZagEncode_le_two_mul_abs m]

/-! ### Exact expected quantized message and expected magnitude under uniform dither -/

private lemma cond_Ioo_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond volume (Ioo a b) = TauCeti.Probability.uniformMeasure a b := by
  ext s hs
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo volume s,
    TauCeti.Probability.uniformMeasure_apply, Real.volume_Ioo, Set.inter_comm (Ioo a b) s,
    ← Measure.restrict_apply hs, restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply hs]

private lemma hasLaw_uniformMeasure_of_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b : ℝ} {X : Ω → ℝ} (hX : pdf.IsUniform X (Ioo a b) P) :
    HasLaw X (TauCeti.Probability.uniformMeasure a b) P where
  aemeasurable := hX.aemeasurable
  map_eq := hX.map_eq.trans (cond_Ioo_eq_uniformMeasure a b)

private lemma ae_mem_Ioo_uniformMeasure (a b : ℝ) :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ∈ Ioo a b := by
  have hne : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ≠ b := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton,
      TauCeti.Probability.uniformMeasure_apply]
    have hzero : volume ({b} ∩ Ioc a b) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton b)
    simp [hzero]
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b), hne]
    with x hx hb
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hb⟩

private lemma integrable_comp_nearestQuantizeIndex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ}
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (z : ℝ) (ψ : ℤ → ℝ) :
    Integrable (fun ω ↦ ψ ((nearestGrid δ hδ).quantizeIndex (z + ε ω))) P := by
  have hlaw := hasLaw_uniformMeasure_of_isUniform_Ioo hε
  set μ := TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)
  set g := nearestGrid δ hδ
  set ma := g.quantizeIndex (z - g.step / 2)
  have hmeas : Measurable (fun x : ℝ ↦ ψ (g.quantizeIndex (z + x))) :=
    (measurable_of_countable ψ).comp
      (g.measurable_quantizeIndex.comp (measurable_const.add measurable_id))
  have hbound : ∀ᵐ x ∂μ, ‖ψ (g.quantizeIndex (z + x))‖ ≤ max ‖ψ ma‖ ‖ψ (ma + 1)‖ := by
    filter_upwards [ae_mem_Ioo_uniformMeasure (-δ / 2) (δ / 2)] with x hx
    have hx_Ico : x ∈ Ico (-g.step / 2) (g.step / 2) := by
      rw [nearestGrid_step]; exact ⟨hx.1.le, hx.2⟩
    have hsplit := g.quantizeIndex_add_lt_split z x hx_Ico
    by_cases hlt : x < g.binUpper ma - z
    · rw [hsplit.1 hlt]; exact le_max_left _ _
    · rw [hsplit.2 (not_lt.mp hlt)]; exact le_max_right _ _
  exact hlaw.integrable_comp (Integrable.of_bound hmeas.aestronglyMeasurable _ hbound)

/-- For a non-negative signal `0 ≤ z` and dither `x ∈ (-δ / 2, δ / 2)`, the nearest-grid quantized
index `(nearestGrid δ hδ).quantizeIndex (z + x)` is non-negative. -/
theorem nearestQuantizeIndex_nonneg_of_nonneg {δ : ℝ} (hδ : 0 < δ) {z x : ℝ}
    (hz : 0 ≤ z) (hx : x ∈ Ioo (-δ / 2) (δ / 2)) :
    0 ≤ (nearestGrid δ hδ).quantizeIndex (z + x) := by
  rw [nearestGrid_quantizeIndex, Int.floor_nonneg]
  have heq : (z + x) / δ + 1 / 2 = (z + x + δ / 2) / δ := by field_simp [hδ.ne']
  rw [heq]
  exact (div_pos (by linarith [hx.1]) hδ).le

/-- For a non-positive signal `z ≤ 0` and dither `x ∈ (-δ / 2, δ / 2)`, the nearest-grid quantized
index `(nearestGrid δ hδ).quantizeIndex (z + x)` is non-positive. -/
theorem nearestQuantizeIndex_nonpos_of_nonpos {δ : ℝ} (hδ : 0 < δ) {z x : ℝ}
    (hz : z ≤ 0) (hx : x ∈ Ioo (-δ / 2) (δ / 2)) :
    (nearestGrid δ hδ).quantizeIndex (z + x) ≤ 0 := by
  rw [nearestGrid_quantizeIndex, Int.floor_le_iff, Int.cast_zero, zero_add]
  have hdiv : (z + x) / δ < (δ / 2) / δ := div_lt_div_of_pos_right (by linarith [hx.2]) hδ
  have hhalf : (δ / 2) / δ = 1 / 2 := by field_simp [hδ.ne']
  linarith

/-- Under uniform dither `ε ~ Uniform(-δ / 2, δ / 2)`, the expected nearest-grid quantized message
`m = ⌊(z + ε) / δ + 1 / 2⌋` equals `z / δ` for every `z : ℝ`. -/
theorem expected_nearestQuantizeIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P)
    (z : ℝ) :
    ∫ ω, (((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ) ∂P = z / δ := by
  have hlaw := hasLaw_uniformMeasure_of_isUniform_Ioo hε
  set μ := TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)
  have hlt_ab : -δ / 2 < δ / 2 := by linarith
  have hprob_μ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt_ab
  set g := nearestGrid δ hδ
  set ma := g.quantizeIndex (z - g.step / 2)
  set cut := g.binUpper ma - z
  have hcut_mem : cut ∈ Ioc (-δ / 2) (δ / 2) := by
    rw [← nearestGrid_step δ hδ]; exact (g.twoBin_cut_mem_Ioc z).2
  have hcut_eq : cut = (ma : ℝ) * δ + δ / 2 - z := by
    linarith [g.binUpper_sub_binCenter ma, nearestGrid_binCenter δ hδ ma, nearestGrid_step δ hδ]
  have hmeas_f : Measurable (fun x : ℝ ↦ ((g.quantizeIndex (z + x) : ℤ) : ℝ)) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp
      (g.measurable_quantizeIndex.comp (measurable_const.add measurable_id))
  rw [show (fun ω ↦ ((g.quantizeIndex (z + ε ω) : ℤ) : ℝ)) =
      (fun x : ℝ ↦ ((g.quantizeIndex (z + x) : ℤ) : ℝ)) ∘ ε from rfl,
    hlaw.integral_comp hmeas_f.aestronglyMeasurable]
  have hae : (fun x : ℝ ↦ ((g.quantizeIndex (z + x) : ℤ) : ℝ)) =ᵐ[μ]
      fun x : ℝ ↦ (ma : ℝ) + (Set.Ici cut).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_mem_Ioo_uniformMeasure (-δ / 2) (δ / 2)] with x hx
    have hx_Ico : x ∈ Ico (-g.step / 2) (g.step / 2) := by
      rw [nearestGrid_step]; exact ⟨hx.1.le, hx.2⟩
    have hsplit := g.quantizeIndex_add_lt_split z x hx_Ico
    by_cases hlt : x < cut
    · rw [hsplit.1 hlt, Set.indicator_of_notMem (not_le.mpr hlt), add_zero]
    · rw [hsplit.2 (not_lt.mp hlt), Set.indicator_of_mem (not_lt.mp hlt), Int.cast_add,
        Int.cast_one]
  rw [integral_congr_ae hae]
  have hint_ind : Integrable (fun x : ℝ ↦ (Set.Ici cut).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    (integrable_indicator_iff measurableSet_Ici).mpr integrableOn_const
  rw [integral_add (integrable_const (ma : ℝ)) hint_ind, integral_const, probReal_univ, one_smul,
    integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one]
  have hμ_Ici : μ.real (Ici cut) = (δ / 2 - cut) / δ := by
    rw [Measure.real, TauCeti.Probability.uniformMeasure_Ici hlt_ab hcut_mem.1.le]
    have hsub_eq : δ / 2 - -δ / 2 = δ := by ring
    rw [hsub_eq, ENNReal.toReal_ofReal (div_nonneg (by linarith [hcut_mem.2]) hδ.le)]
  rw [hμ_Ici, hcut_eq]
  field_simp [hδ.ne']
  ring

/-- Under uniform dither `ε ~ Uniform(-δ / 2, δ / 2)`, the expected magnitude of the nearest-grid
quantized message satisfies `𝔼[|m|] = |z| / δ` identically for every `z : ℝ`. -/
theorem expected_abs_nearestQuantizeIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P)
    (z : ℝ) :
    ∫ ω, |(((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ)| ∂P = |z| / δ := by
  have hlaw := hasLaw_uniformMeasure_of_isUniform_Ioo hε
  have hae_ε : ∀ᵐ ω ∂P, ε ω ∈ Ioo (-δ / 2) (δ / 2) := by
    rw [ae_iff, hlaw.measure_eq measurableSet_Ioo.compl]
    exact ae_iff.mp (ae_mem_Ioo_uniformMeasure (-δ / 2) (δ / 2))
  rcases le_or_gt 0 z with hz | hz
  · have hae : (fun ω ↦ |(((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ)|) =ᵐ[P]
        fun ω ↦ (((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ) := by
      filter_upwards [hae_ε] with ω hω
      exact abs_of_nonneg (by exact_mod_cast nearestQuantizeIndex_nonneg_of_nonneg hδ hz hω)
    rw [integral_congr_ae hae, expected_nearestQuantizeIndex hδ hε z, abs_of_nonneg hz]
  · have hae : (fun ω ↦ |(((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ)|) =ᵐ[P]
        fun ω ↦ -(((nearestGrid δ hδ).quantizeIndex (z + ε ω) : ℤ) : ℝ) := by
      filter_upwards [hae_ε] with ω hω
      exact abs_of_nonpos (by exact_mod_cast nearestQuantizeIndex_nonpos_of_nonpos hδ hz.le hω)
    rw [integral_congr_ae hae, integral_neg, expected_nearestQuantizeIndex hδ hε z,
      abs_of_neg hz, neg_div]

/-! ### Concavity of `log₂`, Jensen bound, and differentiable communication cost -/

/-- Strict concavity of `Real.logb 2` on `(0, ∞)`. -/
theorem strictConcaveOn_logb_two_Ioi : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (Real.logb 2) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstrict := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [← Real.log_div_log, smul_eq_mul] at hstrict ⊢
  have hdiv := div_lt_div_of_pos_right hstrict hlog2
  linarith [show (a * Real.log x + b * Real.log y) / Real.log 2 =
    a * (Real.log x / Real.log 2) + b * (Real.log y / Real.log 2) by ring]

/-- Concavity of `Real.logb 2` on the closed ray `[1, ∞)`. -/
theorem concaveOn_logb_two_Ici_one : ConcaveOn ℝ (Ici (1 : ℝ)) (Real.logb 2) :=
  (strictConcaveOn_logb_two_Ioi.subset (Ici_subset_Ioi.mpr zero_lt_one) (convex_Ici 1)).concaveOn

/-- Jensen's inequality for `x ↦ log₂(2x + 1)` on any probability space: for an almost-everywhere
non-negative integrable random variable `M` with `log₂(2M + 1)` integrable,
`𝔼[log₂(2M + 1)] ≤ log₂(2𝔼[M] + 1)`. -/
theorem expected_logb_two_mul_add_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM_nonneg : ∀ᵐ ω ∂P, 0 ≤ M ω)
    (hM_int : Integrable M P)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (2 * M ω + 1)) P) :
    ∫ ω, Real.logb 2 (2 * M ω + 1) ∂P ≤ Real.logb 2 (2 * (∫ ω, M ω ∂P) + 1) := by
  have hcont : ContinuousOn (Real.logb 2) (Ici (1 : ℝ)) := by
    have hlog : ContinuousOn Real.log (Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    simpa only [Real.log_div_log] using hlog.div_const (Real.log 2)
  have hmem : ∀ᵐ ω ∂P, 2 * M ω + 1 ∈ Ici (1 : ℝ) := by
    filter_upwards [hM_nonneg] with ω hω; simp only [mem_Ici]; linarith
  have hf_int : Integrable (fun ω ↦ 2 * M ω + 1) P :=
    (hM_int.const_mul 2).add (integrable_const 1)
  have hjensen := ConcaveOn.le_map_integral concaveOn_logb_two_Ici_one hcont isClosed_Ici
    hmem hf_int hlog_int
  have hlin : ∫ ω, (2 * M ω + 1) ∂P = 2 * (∫ ω, M ω ∂P) + 1 := by
    rw [integral_add (hM_int.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  simpa only [Function.comp_def, hlin] using hjensen

/-- Expected bit-length upper bound for any integer-valued random message `M : Ω → ℤ`:
`𝔼[length(signedVarlenCode M)] ≤ log₂(2𝔼[|M|] + 1)`. -/
theorem expected_bitLength_le_logb_expected_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℤ}
    (hlen_int : Integrable (fun ω ↦ ((signedVarlenCode (M ω)).length : ℝ)) P)
    (habs_int : Integrable (fun ω ↦ |(M ω : ℝ)|) P)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (2 * |(M ω : ℝ)| + 1)) P) :
    ∫ ω, ((signedVarlenCode (M ω)).length : ℝ) ∂P ≤
      Real.logb 2 (2 * (∫ ω, |(M ω : ℝ)| ∂P) + 1) := by
  refine (integral_mono hlen_int hlog_int fun ω ↦ signedVarlenCode_length_le_logb (M ω)).trans ?_
  exact expected_logb_two_mul_add_one_le
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int hlog_int

/-- Per-coordinate differentiable surrogate communication cost `log₂(2|z| / δ + 1)` for a scalar
signal `z : ℝ` quantized with bin width `δ`. -/
def scalarCommLoss (δ z : ℝ) : ℝ :=
  Real.logb 2 (2 * |z| / δ + 1)

/-- Definitional unfolding of `scalarCommLoss`. -/
theorem scalarCommLoss_def (δ z : ℝ) :
    scalarCommLoss δ z = Real.logb 2 (2 * |z| / δ + 1) := by rfl

/-- Under uniform dither `ε ~ Uniform(-δ / 2, δ / 2)`, the expected bit length of the encoded
nearest-grid quantized message is upper-bounded by `scalarCommLoss δ z = log₂(2|z| / δ + 1)`. -/
theorem expected_bitLength_le_scalarCommLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P)
    (z : ℝ) :
    ∫ ω, ((signedVarlenCode ((nearestGrid δ hδ).quantizeIndex (z + ε ω))).length : ℝ) ∂P ≤
      scalarCommLoss δ z := by
  have hlaw := hasLaw_uniformMeasure_of_isUniform_Ioo hε
  have hprob_μ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-δ / 2) (δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hprob_P : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  have hbound := expected_bitLength_le_logb_expected_abs
    (integrable_comp_nearestQuantizeIndex hδ hε z (fun k ↦ ((signedVarlenCode k).length : ℝ)))
    (integrable_comp_nearestQuantizeIndex hδ hε z (fun k ↦ |(k : ℝ)|))
    (integrable_comp_nearestQuantizeIndex hδ hε z (fun k ↦ Real.logb 2 (2 * |(k : ℝ)| + 1)))
  rw [expected_abs_nearestQuantizeIndex hδ hε z, ← mul_div_assoc] at hbound
  exact hbound

/-- Multi-agent, multi-timestep, multi-edge, `d`-dimensional differentiable communication cost
summing `scalarCommLoss δ (z i t e k)` across `N` agents, `T + 1` timesteps `0, …, T`, active
communication edges `e ∈ edges`, and `d` message coordinates. -/
def totalCommLoss {N T d : ℕ} {E : Type*} (edges : Finset E) (δ : ℝ)
    (z : Fin N → Fin (T + 1) → E → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d,
    scalarCommLoss δ (z i t e k)

/-- Definitional unfolding of `totalCommLoss`. -/
theorem totalCommLoss_def {N T d : ℕ} {E : Type*} (edges : Finset E) (δ : ℝ)
    (z : Fin N → Fin (T + 1) → E → EuclideanSpace ℝ (Fin d)) :
    totalCommLoss edges δ z =
      ∑ i : Fin N, ∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d,
        scalarCommLoss δ (z i t e k) := by rfl

private lemma integral_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} {b : ι → ℝ} (hint : ∀ i ∈ s, Integrable (f i) P)
    (hle : ∀ i ∈ s, ∫ ω, f i ω ∂P ≤ b i) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧ ∫ ω, (∑ i ∈ s, f i ω) ∂P ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨hs_int, hs_le⟩ := ih (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
      have ha_int := hint a (Finset.mem_insert_self a s)
      have ha_le := hle a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [integral_add ha_int hs_int]
      linarith

/-- When every coordinate dither `ε i t e · k` along `e ∈ edges` has uniform distribution on
`(-δ / 2, δ / 2)`, the expected total transmitted bit length across all agents, timesteps, edges,
and coordinates is upper-bounded by `totalCommLoss edges δ z`. -/
theorem expected_totalBitLength_le_totalCommLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N T d : ℕ} {E : Type*} (edges : Finset E) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin N → Fin (T + 1) → E → EuclideanSpace ℝ (Fin d))
    (ε : Fin N → Fin (T + 1) → E → Ω → EuclideanSpace ℝ (Fin d))
    (hε : ∀ (i : Fin N) (t : Fin (T + 1)), ∀ e ∈ edges, ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ ε i t e ω k) (Ioo (-δ / 2) (δ / 2)) P) :
    ∫ ω, (∑ i : Fin N, ∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d,
      ((signedVarlenCode (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length :
        ℝ)) ∂P ≤ totalCommLoss edges δ z := by
  have hk : ∀ (i : Fin N) (t : Fin (T + 1)), ∀ e ∈ edges,
      Integrable (fun ω ↦ ∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) P ∧
      ∫ ω, (∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) ∂P ≤
        ∑ k : Fin d, scalarCommLoss δ (z i t e k) := fun i t e he ↦
    integral_finset_sum_le Finset.univ
      (fun k _ ↦ by
        simpa only [vecQuantizeIndex_apply] using
          integrable_comp_nearestQuantizeIndex hδ (hε i t e he k) (z i t e k)
            (fun m ↦ ((signedVarlenCode m).length : ℝ)))
      (fun k _ ↦ by
        simpa only [vecQuantizeIndex_apply] using
          expected_bitLength_le_scalarCommLoss hδ (hε i t e he k) (z i t e k))
  have he_step : ∀ (i : Fin N) (t : Fin (T + 1)),
      Integrable (fun ω ↦ ∑ e ∈ edges, ∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) P ∧
      ∫ ω, (∑ e ∈ edges, ∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) ∂P ≤
        ∑ e ∈ edges, ∑ k : Fin d, scalarCommLoss δ (z i t e k) := fun i t ↦
    integral_finset_sum_le edges (fun e he ↦ (hk i t e he).1) (fun e he ↦ (hk i t e he).2)
  have ht_step : ∀ i : Fin N,
      Integrable (fun ω ↦ ∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) P ∧
      ∫ ω, (∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d,
        ((signedVarlenCode
          (vecQuantizeIndex (nearestGrid δ hδ) (z i t e) (ε i t e ω) k)).length : ℝ)) ∂P ≤
        ∑ t : Fin (T + 1), ∑ e ∈ edges, ∑ k : Fin d, scalarCommLoss δ (z i t e k) := fun i ↦
    integral_finset_sum_le Finset.univ (fun t _ ↦ (he_step i t).1) (fun t _ ↦ (he_step i t).2)
  rw [totalCommLoss_def]
  exact (integral_finset_sum_le Finset.univ (fun i _ ↦ (ht_step i).1)
    (fun i _ ↦ (ht_step i).2)).2

/-! ### Analytical and differentiability properties of the communication loss -/

@[simp]
theorem scalarCommLoss_zero (δ : ℝ) : scalarCommLoss δ 0 = 0 := by simp [scalarCommLoss]

@[simp]
theorem scalarCommLoss_neg (δ z : ℝ) : scalarCommLoss δ (-z) = scalarCommLoss δ z := by
  simp [scalarCommLoss]

@[simp]
theorem scalarCommLoss_abs (δ z : ℝ) : scalarCommLoss δ |z| = scalarCommLoss δ z := by
  simp [scalarCommLoss]

/-- For `0 < δ`, the scalar communication cost `scalarCommLoss δ z` is non-negative for all `z`. -/
theorem scalarCommLoss_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : 0 ≤ scalarCommLoss δ z := by
  rw [scalarCommLoss_def]
  exact Real.logb_nonneg one_lt_two (by linarith [div_nonneg (by positivity : 0 ≤ 2 * |z|) hδ.le])

/-- For `0 < δ`, the scalar communication cost vanishes if and only if `z = 0`. -/
theorem scalarCommLoss_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    scalarCommLoss δ z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ scalarCommLoss_zero δ⟩
  rw [scalarCommLoss_def] at h
  have hpos : 0 < 2 * |z| / δ + 1 := by linarith [div_nonneg (by positivity : 0 ≤ 2 * |z|) hδ.le]
  have hone : 2 * |z| / δ + 1 = 1 := Real.eq_one_of_pos_of_logb_eq_zero one_lt_two hpos h
  have hdiv_zero : 2 * |z| / δ = 0 := by linarith
  rcases div_eq_zero_iff.mp hdiv_zero with hmul | hδ0
  · exact abs_eq_zero.mp (by linarith)
  · exact absurd hδ0 hδ.ne'

/-- For `0 < δ`, `totalCommLoss edges δ z` is non-negative. -/
theorem totalCommLoss_nonneg {N T d : ℕ} {E : Type*} (edges : Finset E) {δ : ℝ} (hδ : 0 < δ)
    (z : Fin N → Fin (T + 1) → E → EuclideanSpace ℝ (Fin d)) :
    0 ≤ totalCommLoss edges δ z := by
  rw [totalCommLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ scalarCommLoss_nonneg hδ _

/-- For `0 < δ`, `scalarCommLoss δ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_scalarCommLoss_Ici {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (scalarCommLoss δ) (Ici 0) := by
  intro x hx y hy hxy
  simp only [scalarCommLoss_def, abs_of_nonneg hx, abs_of_nonneg hy]
  have hpos : 0 < 2 * x / δ + 1 := by
    linarith [div_nonneg (by linarith [mem_Ici.mp hx] : 0 ≤ 2 * x) hδ.le]
  have hlt : 2 * x / δ + 1 < 2 * y / δ + 1 := by
    linarith [div_lt_div_of_pos_right (by linarith : 2 * x < 2 * y) hδ]
  exact Real.logb_lt_logb one_lt_two hpos hlt

/-- Coarser quantization bin widths decrease the scalar communication loss: if `0 < δ₁ ≤ δ₂`, then
`scalarCommLoss δ₂ z ≤ scalarCommLoss δ₁ z` for every `z : ℝ`. -/
theorem scalarCommLoss_anti_step {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (z : ℝ) :
    scalarCommLoss δ₂ z ≤ scalarCommLoss δ₁ z := by
  rw [scalarCommLoss_def, scalarCommLoss_def]
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ
  have hpos : 0 < 2 * |z| / δ₂ + 1 := by
    linarith [div_nonneg (by positivity : 0 ≤ 2 * |z|) hδ₂.le]
  have hle : 2 * |z| / δ₂ + 1 ≤ 2 * |z| / δ₁ + 1 := by
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |z|) hδ₁ hδ]
  exact Real.logb_le_logb_of_le one_lt_two hpos hle

/-- Differentiability of the magnitude communication profile `u ↦ log₂(2u / δ + 1)` for any
`0 < δ` and `u > -δ / 2` (in particular for all magnitudes `u = |z| ≥ 0`), with derivative
`2 / (log 2 * (2u + δ))`. -/
theorem hasDerivAt_scalarCommLoss_magnitude {δ u : ℝ} (hδ : 0 < δ) (hu : -δ / 2 < u) :
    HasDerivAt (fun x ↦ Real.logb 2 (2 * x / δ + 1)) (2 / (Real.log 2 * (2 * u + δ))) u := by
  have hden_pos : 0 < 2 * u + δ := by linarith
  have hinner_pos : 0 < 2 * u / δ + 1 := by
    have heq : 2 * u / δ + 1 = (2 * u + δ) / δ := by field_simp [hδ.ne']
    rw [heq]; exact div_pos hden_pos hδ
  have hlin : HasDerivAt (fun x ↦ 2 * x / δ + 1) (2 / δ) u := by
    simpa using (((hasDerivAt_id u).const_mul 2).div_const δ).add_const 1
  have hlogb := (hlin.log hinner_pos.ne').div_const (Real.log 2)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hval : ((2 / δ) / (2 * u / δ + 1)) / Real.log 2 = 2 / (Real.log 2 * (2 * u + δ)) := by
    field_simp [hδ.ne', hden_pos.ne', hlog2_ne]
  simpa only [Real.log_div_log, hval] using hlogb

/-- Away from the origin (`z ≠ 0`), `scalarCommLoss δ` is differentiable at `z` with derivative
`2 * Real.sign z / (Real.log 2 * (2 * |z| + δ))`. -/
theorem hasDerivAt_scalarCommLoss_of_ne_zero {δ z : ℝ} (hδ : 0 < δ) (hz : z ≠ 0) :
    HasDerivAt (scalarCommLoss δ) (2 * Real.sign z / (Real.log 2 * (2 * |z| + δ))) z := by
  have hmag := hasDerivAt_scalarCommLoss_magnitude hδ (by linarith [abs_nonneg z] : -δ / 2 < |z|)
  have habs : HasDerivAt (|·|) (Real.sign z) z := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · simpa only [Real.sign_of_neg hneg] using hasDerivAt_abs_neg hneg
    · simpa only [Real.sign_of_pos hpos] using hasDerivAt_abs_pos hpos
  have hfn : scalarCommLoss δ = (fun x ↦ Real.logb 2 (2 * x / δ + 1)) ∘ (|·|) :=
    funext (scalarCommLoss_def δ)
  have hval : 2 * Real.sign z / (Real.log 2 * (2 * |z| + δ)) =
      2 / (Real.log 2 * (2 * |z| + δ)) * Real.sign z := by ring
  rw [hfn, hval]
  exact hmag.comp z habs

/-- At `z = 0`, `scalarCommLoss δ` has a non-differentiable corner for every `δ > 0`. -/
theorem not_differentiableAt_scalarCommLoss_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ DifferentiableAt ℝ (scalarCommLoss δ) 0 := by
  intro hdiff
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrec : (abs : ℝ → ℝ) =
      fun z : ℝ ↦ (δ / 2) * (Real.exp (Real.log 2 * scalarCommLoss δ z) - 1) := by
    funext z
    have hpos : 0 < 2 * |z| / δ + 1 := by
      linarith [div_nonneg (by positivity : 0 ≤ 2 * |z|) hδ.le]
    have hexp : Real.exp (Real.log 2 * scalarCommLoss δ z) = 2 * |z| / δ + 1 := by
      rw [scalarCommLoss_def, ← Real.log_div_log, mul_div_cancel₀ _ hlog2_ne, Real.exp_log hpos]
    rw [hexp]; field_simp [hδ.ne']; ring
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) := by
    rw [hrec]
    exact (((hdiff.const_mul (Real.log 2)).exp).sub_const 1).const_mul (δ / 2)
  exact not_differentiableAt_abs_zero habs_diff

/-! ### Discrete Shannon entropy in bits, Shannon gap, and regularization trade-off -/

/-- Discrete Shannon entropy `H(p) = -∑_x p(x) log₂ p(x)` of a finite probability mass function
measured in bits. -/
def pmfShannonEntropyBits {X : Type*} [Fintype X] (p : PMF X) : ℝ :=
  InformationTheory.pmfShannonEntropyReal p / Real.log 2

/-- Definitional unfolding of `pmfShannonEntropyBits`. -/
theorem pmfShannonEntropyBits_def {X : Type*} [Fintype X] (p : PMF X) :
    pmfShannonEntropyBits p = InformationTheory.pmfShannonEntropyReal p / Real.log 2 := by rfl

/-- Base-2 expansion `pmfShannonEntropyBits p = -∑ x, p(x) * log₂ p(x)`. -/
theorem pmfShannonEntropyBits_eq_neg_sum_mul_logb {X : Type*} [Fintype X] (p : PMF X) :
    pmfShannonEntropyBits p = -∑ x : X, (p x).toReal * Real.logb 2 (p x).toReal := by
  rw [pmfShannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog, ← Real.log_div_log]; ring

/-- Non-negativity of the Shannon entropy in bits for any finite probability mass function. -/
theorem pmfShannonEntropyBits_nonneg {X : Type*} [Fintype X] (p : PMF X) :
    0 ≤ pmfShannonEntropyBits p :=
  div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg p) (Real.log_pos one_lt_two).le

@[simp]
theorem pmfShannonEntropyBits_pure {X : Type*} [Fintype X] (a : X) :
    pmfShannonEntropyBits (PMF.pure a) = 0 := by
  simp [pmfShannonEntropyBits, InformationTheory.pmfShannonEntropyReal_pure]

/-- Upper bound `H(p) ≤ log₂ |X|` on the Shannon entropy in bits of any distribution over a finite
alphabet `X`. -/
theorem pmfShannonEntropyBits_le_logb_card {X : Type*} [Fintype X] (p : PMF X) :
    pmfShannonEntropyBits p ≤ Real.logb 2 (Fintype.card X) := by
  rw [pmfShannonEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_le_log_card p)
    (Real.log_pos one_lt_two).le

/-- The Shannon gap `rate - H(p)` measuring the excess communication rate in bits above the source
Shannon entropy `pmfShannonEntropyBits p`. -/
def shannonGap {X : Type*} [Fintype X] (rate : ℝ) (p : PMF X) : ℝ :=
  rate - pmfShannonEntropyBits p

/-- Definitional unfolding of `shannonGap`. -/
theorem shannonGap_def {X : Type*} [Fintype X] (rate : ℝ) (p : PMF X) :
    shannonGap rate p = rate - pmfShannonEntropyBits p := by rfl

/-- The Shannon gap is non-negative if and only if the communication rate meets or exceeds the
source Shannon entropy in bits. -/
@[simp]
theorem shannonGap_nonneg_iff {X : Type*} [Fintype X] (rate : ℝ) (p : PMF X) :
    0 ≤ shannonGap rate p ↔ pmfShannonEntropyBits p ≤ rate :=
  sub_nonneg

/-- Communication-regularized policy objective `J(π) - λ R(π)` trading task return `J(π)` against
communication rate `R(π)` with penalty coefficient `λ`. -/
def regularizedObjective {Policy : Type*} (J R : Policy → ℝ) (lam : ℝ) (π : Policy) : ℝ :=
  J π - lam * R π

/-- Definitional unfolding of `regularizedObjective`. -/
theorem regularizedObjective_def {Policy : Type*} (J R : Policy → ℝ) (lam : ℝ) (π : Policy) :
    regularizedObjective J R lam π = J π - lam * R π := by rfl

/-- Regularization monotonicity for communication rate: if `π₁` maximizes `J(π) - λ₁ R(π)` and
`π₂` maximizes `J(π) - λ₂ R(π)` with `λ₁ < λ₂`, then `R(π₂) ≤ R(π₁)`. -/
theorem regularizedObjective_rate_le_of_lt {Policy : Type*} (J R : Policy → ℝ) {lam₁ lam₂ : ℝ}
    {π₁ π₂ : Policy} (hlt : lam₁ < lam₂)
    (hmax₁ : ∀ π : Policy, regularizedObjective J R lam₁ π ≤ regularizedObjective J R lam₁ π₁)
    (hmax₂ : ∀ π : Policy, regularizedObjective J R lam₂ π ≤ regularizedObjective J R lam₂ π₂) :
    R π₂ ≤ R π₁ := by
  have h1 : J π₂ - lam₁ * R π₂ ≤ J π₁ - lam₁ * R π₁ := hmax₁ π₂
  have h2 : J π₁ - lam₂ * R π₁ ≤ J π₂ - lam₂ * R π₂ := hmax₂ π₁
  nlinarith

/-- Regularization monotonicity for task return: if `0 ≤ λ₁ < λ₂`, `π₁` maximizes
`J(π) - λ₁ R(π)`, and `π₂` maximizes `J(π) - λ₂ R(π)`, then `J(π₂) ≤ J(π₁)`. -/
theorem regularizedObjective_return_le_of_lt {Policy : Type*} (J R : Policy → ℝ) {lam₁ lam₂ : ℝ}
    {π₁ π₂ : Policy} (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂)
    (hmax₁ : ∀ π : Policy, regularizedObjective J R lam₁ π ≤ regularizedObjective J R lam₁ π₁)
    (hmax₂ : ∀ π : Policy, regularizedObjective J R lam₂ π ≤ regularizedObjective J R lam₂ π₂) :
    J π₂ ≤ J π₁ := by
  have hrate : R π₂ ≤ R π₁ := regularizedObjective_rate_le_of_lt J R hlt hmax₁ hmax₂
  have h1 : J π₂ - lam₁ * R π₂ ≤ J π₁ - lam₁ * R π₁ := hmax₁ π₂
  nlinarith

end Papers.arxiv_2511_01554
