module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrashekar Muniyappa, Kendall Willets,
   Sriraman Krishnamoorthy, "Real-Time Device Reach Forecasting Using HLL and MinHash Data
   Sketches", arXiv:2502.14785, https://arxiv.org/abs/2502.14785, DOI:
   https://doi.org/10.1109/ISCMI51676.2020.9311573. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# HyperLogLog Register Sketches, Union Aggregation, and Device Reach Error Composition

Formalizes the HyperLogLog (HLL) register sketch, exact union aggregation (`hllagg`), raw
harmonic-mean cardinality estimator (`hllest`, Flajolet et al. 2007), the relative error metric
of Section IV (`paper.md:200-201`), and deterministic error-composition bounds for
`DeviceReach = JaccardRatio * HLLCardinality` (`paper.md:171`) from
"Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches" (`arXiv:2502.14785`).

## Main definitions

* `Papers.arxiv_2502_14785.HllConfig`: register count `m`, bucket hash, and rank function.
* `Papers.arxiv_2502_14785.hllSketch`, `hllAgg`, `hllFold`: HLL register state, pointwise-max
  merge (`hllagg`), and sequential stream update.
* `Papers.arxiv_2502_14785.hllRawEst`: Flajolet–Fusy–Gandouet–Meunier harmonic-mean estimator
  `α_m · m² / ∑ᵣ 2^(-Mᵣ)` (`hllest`).
* `Papers.arxiv_2502_14785.relativeError`: percentage relative error
  `(|trueVal - obsVal| / trueVal) * 100` (Section IV, `paper.md:201`).

## Main results

* `Papers.arxiv_2502_14785.hllSketch_union` and `hllSketch_biUnion`: `hllAgg` is an exact
  homomorphism from set unions to register states.
* `Papers.arxiv_2502_14785.hllFold_eq_hllSketch`: stream updates are invariant to duplicates
  and element ordering.
* `Papers.arxiv_2502_14785.hllRawEst_mono` and `hllRawEst_hllSketch_mono`: monotonicity of
  `hllest` with respect to registers and set inclusion.
* `Papers.arxiv_2502_14785.abs_deviceReachEst_sub_le` and
  `relativeError_deviceReachEst_le`: sharp error bounds for combining HLL cardinality estimates
  with MinHash Jaccard estimates.
-/

public section

namespace Papers.arxiv_2502_14785

section HyperLogLogSketch

/-- Configuration of a HyperLogLog sketch on universe `α`: `m` registers, a bucket assignment
mapping each device identifier to `Fin m`, and a leading-zero rank function into `ℕ`. -/
@[ext]
structure HllConfig (α : Type*) where
  /-- Number of HLL registers `m`. -/
  numRegisters : ℕ
  /-- Register bucket assignment for each element. -/
  bucket : α → Fin numRegisters
  /-- Leading-zero rank function (conventionally `1 + ρ(h(a))`). -/
  rank : α → ℕ

variable {α ι : Type*}

/-- Pointwise maximum aggregation of two HLL register arrays (`hllagg`, Section III.B,
`paper.md:137`). -/
def hllAgg {m : ℕ} (M₁ M₂ : Fin m → ℕ) : Fin m → ℕ :=
  fun r => max (M₁ r) (M₂ r)

/-- Evaluation of `hllAgg` at register `r`. -/
theorem hllAgg_apply {m : ℕ} (M₁ M₂ : Fin m → ℕ) (r : Fin m) :
    hllAgg M₁ M₂ r = max (M₁ r) (M₂ r) := by
  rfl

/-- `hllAgg` is commutative. -/
theorem hllAgg_comm {m : ℕ} (M₁ M₂ : Fin m → ℕ) : hllAgg M₁ M₂ = hllAgg M₂ M₁ := by
  funext r
  exact max_comm (M₁ r) (M₂ r)

/-- `hllAgg` is associative. -/
theorem hllAgg_assoc {m : ℕ} (M₁ M₂ M₃ : Fin m → ℕ) :
    hllAgg (hllAgg M₁ M₂) M₃ = hllAgg M₁ (hllAgg M₂ M₃) := by
  funext r
  exact max_assoc (M₁ r) (M₂ r) (M₃ r)

/-- `hllAgg` is idempotent. -/
@[simp]
theorem hllAgg_self {m : ℕ} (M : Fin m → ℕ) : hllAgg M M = M := by
  funext r
  exact max_self (M r)

/-- The all-zero register array is a left identity for `hllAgg`. -/
@[simp]
theorem hllAgg_zero_left {m : ℕ} (M : Fin m → ℕ) : hllAgg (fun _ => 0) M = M := by
  funext r
  exact Nat.zero_max (M r)

/-- The all-zero register array is a right identity for `hllAgg`. -/
@[simp]
theorem hllAgg_zero_right {m : ℕ} (M : Fin m → ℕ) : hllAgg M (fun _ => 0) = M := by
  funext r
  exact Nat.max_zero (M r)

/-- The HyperLogLog register state of a finite set `A : Finset α`: register `r` stores the
maximum rank among elements of `A` hashed into bucket `r` (or `0` if bucket `r` is empty). -/
def hllSketch (cfg : HllConfig α) (A : Finset α) : Fin cfg.numRegisters → ℕ :=
  fun r => (A.filter fun a => cfg.bucket a = r).sup cfg.rank

/-- Register `r` of `hllSketch cfg A` holds the maximum rank of elements of `A` in bucket `r`. -/
theorem hllSketch_apply (cfg : HllConfig α) (A : Finset α) (r : Fin cfg.numRegisters) :
    hllSketch cfg A r = (A.filter fun a => cfg.bucket a = r).sup cfg.rank := by
  rfl

/-- The empty set has the all-zero HLL register state. -/
@[simp]
theorem hllSketch_empty (cfg : HllConfig α) : hllSketch cfg ∅ = fun _ => 0 := by
  funext r
  simp [hllSketch]

/-- Exact union homomorphism (`hllagg`): merging HLL sketches of `A` and `B` via pointwise `max`
yields the exact HLL sketch of `A ∪ B` with zero approximation loss. -/
theorem hllSketch_union [DecidableEq α] (cfg : HllConfig α) (A B : Finset α) :
    hllSketch cfg (A ∪ B) = hllAgg (hllSketch cfg A) (hllSketch cfg B) := by
  funext r
  simp only [hllSketch, hllAgg, Finset.filter_union, Finset.sup_union]

/-- Register-wise monotonicity of `hllSketch` with respect to set inclusion. -/
theorem hllSketch_mono (cfg : HllConfig α) {A B : Finset α} (hAB : A ⊆ B)
    (r : Fin cfg.numRegisters) :
    hllSketch cfg A r ≤ hllSketch cfg B r :=
  Finset.sup_mono (Finset.filter_subset_filter _ hAB)

/-- Exact multi-set union homomorphism for `hllSketch`: register `r` of `I.biUnion S` is the
supremum of register `r` across all `i ∈ I`. -/
theorem hllSketch_biUnion [DecidableEq α] (cfg : HllConfig α) (I : Finset ι)
    (S : ι → Finset α) (r : Fin cfg.numRegisters) :
    hllSketch cfg (I.biUnion S) r = I.sup (fun i => hllSketch cfg (S i) r) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hllSketch]
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, hllSketch_union, hllAgg_apply, Finset.sup_insert, ih]

/-- Single-element streaming update of an HLL register array. -/
def hllUpdate (cfg : HllConfig α) (M : Fin cfg.numRegisters → ℕ) (a : α) :
    Fin cfg.numRegisters → ℕ :=
  Function.update M (cfg.bucket a) (max (M (cfg.bucket a)) (cfg.rank a))

/-- Sequential streaming fold of an HLL sketch over a list of observed devices. -/
def hllFold (cfg : HllConfig α) (s : List α) : Fin cfg.numRegisters → ℕ :=
  s.foldl (hllUpdate cfg) (fun _ => 0)

/-- Updating an HLL register state with an element `a` corresponds to inserting `a` into the
underlying finite set. -/
private theorem hllUpdate_hllSketch [DecidableEq α] (cfg : HllConfig α) (A : Finset α) (a : α) :
    hllUpdate cfg (hllSketch cfg A) a = hllSketch cfg (insert a A) := by
  funext r
  simp only [hllUpdate, Function.update_apply, hllSketch]
  by_cases hr : r = cfg.bucket a
  · subst hr
    simp only [↓reduceIte, Finset.filter_insert, Finset.sup_insert]
    exact max_comm _ _
  · have hr' : ¬ cfg.bucket a = r := fun h => hr h.symm
    simp [hr, hr', Finset.filter_insert]

/-- Stream-order and duplicate invariance: streaming a list `s` through `hllFold` produces the
exact HLL register state of the distinct-element set `s.toFinset`. -/
theorem hllFold_eq_hllSketch [DecidableEq α] (cfg : HllConfig α) (s : List α) :
    hllFold cfg s = hllSketch cfg s.toFinset := by
  have hgen : ∀ (l : List α) (A : Finset α),
      l.foldl (hllUpdate cfg) (hllSketch cfg A) = hllSketch cfg (l.toFinset ∪ A) := by
    intro l
    induction l with
    | nil =>
      intro A
      simp
    | cons a l ih =>
      intro A
      rw [List.foldl_cons, hllUpdate_hllSketch, ih, List.toFinset_cons]
      congr 1
      ext x
      simp [or_comm]
  have h := hgen s ∅
  simpa [hllFold] using h

/-- Raw HyperLogLog harmonic-mean cardinality estimator (`hllest`, Flajolet et al. 2007):
`α_m · m² · (∑ r, (2 : ℝ)^(-(M r : ℤ)))⁻¹`. -/
noncomputable def hllRawEst {m : ℕ} (alphaM : ℝ) (M : Fin m → ℕ) : ℝ :=
  alphaM * (m : ℝ) ^ 2 / ∑ r : Fin m, ((2 : ℝ) ^ (M r))⁻¹

/-- Harmonic-mean formula for `hllRawEst`. -/
theorem hllRawEst_eq_div {m : ℕ} (alphaM : ℝ) (M : Fin m → ℕ) :
    hllRawEst alphaM M = alphaM * (m : ℝ) ^ 2 / ∑ r : Fin m, ((2 : ℝ) ^ (M r))⁻¹ := by
  rfl

/-- The harmonic-mean denominator `∑ r, 2^(-M r)` is strictly positive when `m > 0`. -/
theorem hllHarmonicSum_pos {m : ℕ} (hm : 0 < m) (M : Fin m → ℕ) :
    0 < ∑ r : Fin m, ((2 : ℝ) ^ (M r))⁻¹ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty

/-- `hllRawEst` is strictly positive whenever `0 < alphaM` and `0 < m`. -/
theorem hllRawEst_pos {m : ℕ} {alphaM : ℝ} (hα : 0 < alphaM) (hm : 0 < m) (M : Fin m → ℕ) :
    0 < hllRawEst alphaM M := by
  rw [hllRawEst]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  exact div_pos (by positivity) (hllHarmonicSum_pos hm M)

/-- Monotonicity of `hllRawEst`: increasing any register value cannot decrease the raw HLL
cardinality estimate. -/
theorem hllRawEst_mono {m : ℕ} {alphaM : ℝ} (hα : 0 ≤ alphaM) (hm : 0 < m)
    {M₁ M₂ : Fin m → ℕ} (hM : ∀ r, M₁ r ≤ M₂ r) :
    hllRawEst alphaM M₁ ≤ hllRawEst alphaM M₂ := by
  rw [hllRawEst, hllRawEst]
  have hsum : ∑ r : Fin m, ((2 : ℝ) ^ (M₂ r))⁻¹ ≤ ∑ r : Fin m, ((2 : ℝ) ^ (M₁ r))⁻¹ := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hM r))
  exact div_le_div_of_nonneg_left (by positivity) (hllHarmonicSum_pos hm M₂) hsum

/-- Set-inclusion monotonicity of `hllRawEst` applied to `hllSketch`: if `A ⊆ B`, the raw HLL
estimate of `A` does not exceed that of `B`. -/
theorem hllRawEst_hllSketch_mono (cfg : HllConfig α) {alphaM : ℝ} (hα : 0 ≤ alphaM)
    (hm : 0 < cfg.numRegisters) {A B : Finset α} (hAB : A ⊆ B) :
    hllRawEst alphaM (hllSketch cfg A) ≤ hllRawEst alphaM (hllSketch cfg B) :=
  hllRawEst_mono hα hm (hllSketch_mono cfg hAB)

/-- Exact value of `hllRawEst` on a uniform register array `M r = k`:
`hllRawEst alphaM (fun _ => k) = alphaM * m * 2^k`. -/
theorem hllRawEst_const {m : ℕ} (hm : 0 < m) (alphaM : ℝ) (k : ℕ) :
    hllRawEst alphaM (fun _ : Fin m => k) = alphaM * (m : ℝ) * (2 : ℝ) ^ k := by
  rw [hllRawEst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Lower and upper bounds on `hllRawEst` when all registers lie in `[kmin, kmax]`. -/
theorem hllRawEst_bounds {m : ℕ} {alphaM : ℝ} (hα : 0 ≤ alphaM) (hm : 0 < m)
    {M : Fin m → ℕ} {kmin kmax : ℕ}
    (hlo : ∀ r, kmin ≤ M r) (hhi : ∀ r, M r ≤ kmax) :
    alphaM * (m : ℝ) * (2 : ℝ) ^ kmin ≤ hllRawEst alphaM M ∧
      hllRawEst alphaM M ≤ alphaM * (m : ℝ) * (2 : ℝ) ^ kmax := by
  constructor
  · rw [← hllRawEst_const hm alphaM kmin]
    exact hllRawEst_mono hα hm hlo
  · rw [← hllRawEst_const hm alphaM kmax]
    exact hllRawEst_mono hα hm hhi

end HyperLogLogSketch

section RelativeErrorAndComposition

/-- Percentage relative error `(|trueVal - obsVal| / trueVal) * 100` (Section IV,
`paper.md:201`). -/
noncomputable def relativeError (trueVal obsVal : ℝ) : ℝ :=
  (|trueVal - obsVal| / trueVal) * 100

/-- Percentage relative error is nonnegative whenever `0 < trueVal`. -/
theorem relativeError_nonneg {trueVal : ℝ} (ht : 0 < trueVal) (obsVal : ℝ) :
    0 ≤ relativeError trueVal obsVal := by
  rw [relativeError]
  positivity

/-- Percentage relative error vanishes if and only if `obsVal = trueVal` (for `0 < trueVal`). -/
theorem relativeError_eq_zero_iff {trueVal : ℝ} (ht : 0 < trueVal) (obsVal : ℝ) :
    relativeError trueVal obsVal = 0 ↔ obsVal = trueVal := by
  rw [relativeError]
  constructor
  · intro h
    have hdiv : |trueVal - obsVal| / trueVal = 0 := by linarith
    have habs : |trueVal - obsVal| = 0 := (div_eq_zero_iff.1 hdiv).resolve_right ht.ne'
    linarith [abs_eq_zero.1 habs]
  · rintro rfl
    simp

/-- Percentage relative error is invariant under positive rescaling of both values. -/
theorem relativeError_mul_pos {c : ℝ} (hc : 0 < c) (trueVal obsVal : ℝ) :
    relativeError (c * trueVal) (c * obsVal) = relativeError trueVal obsVal := by
  rw [relativeError, relativeError, ← mul_sub, abs_mul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Deterministic absolute error bound for `DeviceReach = JaccardRatio * HLLCardinality`
(Section III.B, `paper.md:171`): if `0 ≤ Jhat ≤ 1`, `|Jhat - J| ≤ ε`, and
`|Hhat - U| ≤ η * U` (with `0 ≤ U`), then `|Jhat * Hhat - J * U| ≤ (ε + η) * U`. -/
theorem abs_deviceReachEst_sub_le {J Jhat U Hhat ε η : ℝ}
    (hU : 0 ≤ U) (hJhat0 : 0 ≤ Jhat) (hJhat1 : Jhat ≤ 1)
    (hJ : |Jhat - J| ≤ ε) (hH : |Hhat - U| ≤ η * U) :
    |Jhat * Hhat - J * U| ≤ (ε + η) * U := by
  have hsplit : Jhat * Hhat - J * U = Jhat * (Hhat - U) + (Jhat - J) * U := by ring
  rw [hsplit]
  have h1 : |Jhat * (Hhat - U)| ≤ η * U := by
    rw [abs_mul, abs_of_nonneg hJhat0]
    have hηU : 0 ≤ η * U := (abs_nonneg _).trans hH
    calc Jhat * |Hhat - U| ≤ 1 * (η * U) :=
          mul_le_mul hJhat1 hH (abs_nonneg _) zero_le_one
      _ = η * U := one_mul _
  have h2 : |(Jhat - J) * U| ≤ ε * U := by
    rw [abs_mul, abs_of_nonneg hU]
    exact mul_le_mul_of_nonneg_right hJ hU
  calc |Jhat * (Hhat - U) + (Jhat - J) * U|
      ≤ |Jhat * (Hhat - U)| + |(Jhat - J) * U| := abs_add_le _ _
    _ ≤ η * U + ε * U := add_le_add h1 h2
    _ = (ε + η) * U := by ring

/-- Deterministic percentage relative error bound for `DeviceReach = JaccardRatio * HLLCardinality`
combining MinHash additive error `ε` and HLL relative error `η` (Sections III.B and IV,
`paper.md:171,201`): when the true intersection cardinality is `J * U > 0`,
`relativeError (J * U) (Jhat * Hhat) ≤ ((ε + η) / J) * 100`. -/
theorem relativeError_deviceReachEst_le {J Jhat U Hhat ε η : ℝ}
    (hJpos : 0 < J) (hUpos : 0 < U) (hJhat0 : 0 ≤ Jhat) (hJhat1 : Jhat ≤ 1)
    (hJ : |Jhat - J| ≤ ε) (hH : |Hhat - U| ≤ η * U) :
    relativeError (J * U) (Jhat * Hhat) ≤ ((ε + η) / J) * 100 := by
  rw [relativeError, abs_sub_comm]
  have habs := abs_deviceReachEst_sub_le hUpos.le hJhat0 hJhat1 hJ hH
  have hJU : 0 < J * U := mul_pos hJpos hUpos
  have hdiv : |Jhat * Hhat - J * U| / (J * U) ≤ (ε + η) / J := by
    calc |Jhat * Hhat - J * U| / (J * U)
        ≤ ((ε + η) * U) / (J * U) := div_le_div_of_nonneg_right habs hJU.le
      _ = (ε + η) / J := mul_div_mul_right _ _ hUpos.ne'
  linarith

end RelativeErrorAndComposition

end Papers.arxiv_2502_14785
