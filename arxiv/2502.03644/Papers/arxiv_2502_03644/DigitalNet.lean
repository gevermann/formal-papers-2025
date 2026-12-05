module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03644.DigitalXor

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital Sequences, Elementary Dyadic Boxes, and $(t, m, d)$-Nets

Formalization of Section 3.2 ("Digital Sequences") of Fred J. Hickernell, Nathan Kirk, and
Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?* (`arXiv:2502.03644`).

## Main declarations

* `IsFinColSupported`, `ofFinGenMatrix`, `digitalSeqBit`, `digitalSeq`, `digitalNetPrefix`:
  base-$2$ digital sequences over $\mathbb{Z}/2\mathbb{Z}$ and their $2^m$-node prefixes.
* `realDigit_digitalSeq`, `digitalSeq_xor`, `binaryDigitXorVec_mem_image_digitalSeq_range`,
  `finRangeXorVec`, `digitalSeq_eq_finRangeXorVec`, `vanDerCorputGen`,
  `digitalSeq_vanDerCorputGen`: digitwise XOR group homomorphism, equivalence between generator
  matrices and generator-node expansions, and van der Corput specialization.
* `elementaryDyadicBox`, `volume_real_elementaryDyadicBox`, `IsTMDNet`, `isTMDNet_iff_sum_eq`,
  `IsDigitalTMDNet`, `IsDigitalTDSequence`, `genMatrixRows`, `GenMatrixIndepCond`,
  `pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond`, `isDigitalTMDNet_iff_genMatrixIndepCond`:
  elementary dyadic boxes, $(t, m, d)$-nets, and their $\mathbb{F}_2$-linear-algebraic
  characterization.
* `smallSobolMatrices`, `smallSobolGen`, `image_smallSobolGen`, `pointCount_smallSobolGen_box_zero`,
  `pointCount_smallSobolGen_box_one`, `not_genMatrixIndepCond_smallSobolGen`,
  `not_isDigitalTMDNet_zero_smallSobolGen`, `isDigitalTMDNet_one_smallSobolGen`,
  `isDigitalTMDNet_zero_smallSobolGen_proj`: the $8$-node three-dimensional Sobol' net example.
* `erratum_tmdNet_volume_exponent_counterexample`: counterexample to the literal volume exponent
  $2^{\lVert \boldsymbol{k} \rVert_1 - m}$ in Section 3.2 (the sharp volume is $2^{t - m}$, as
  proved in `isTMDNet_iff_sum_eq`).

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* `\label{sec:digital}` (`\eqref{eq:digital}`, `\eqref{eq:digitalB}`, `\eqref{eq:element_box}`,
  `\eqref{eq:tcond}`, `\eqref{eq:smallnet}`): `IsFinColSupported`, `ofFinGenMatrix`,
  `digitalSeqBit`, `digitalSeq`, `realDigit_digitalSeq`, `digitalSeq_xor`,
  `binaryDigitXorVec_mem_image_digitalSeq_range`, `finRangeXorVec`, `digitalSeq_eq_finRangeXorVec`,
  `vanDerCorputGen`, `digitalSeq_vanDerCorputGen`, `elementaryDyadicBox`,
  `volume_real_elementaryDyadicBox`, `IsTMDNet`, `isTMDNet_iff_sum_eq`, `digitalNetPrefix`,
  `IsDigitalTMDNet`, `IsDigitalTDSequence`, `genMatrixRows`, `GenMatrixIndepCond`,
  `pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond`, `isDigitalTMDNet_iff_genMatrixIndepCond`,
  `smallSobolMatrices`, `smallSobolGen`, `image_smallSobolGen`, `pointCount_smallSobolGen_box_zero`,
  `pointCount_smallSobolGen_box_one`, `not_genMatrixIndepCond_smallSobolGen`,
  `not_isDigitalTMDNet_zero_smallSobolGen`, `isDigitalTMDNet_one_smallSobolGen`,
  `isDigitalTMDNet_zero_smallSobolGen_proj`.

## Formalization Notes

* Section 3.2 (`HickernellMCQMC2024_QMCTutorialarxiv.tex`, line 341): the equivalent volume
  formulation of a $(t, m, d)$-net writes volume $2^{\lVert \boldsymbol{k} \rVert_1 - m}$ rather
  than $2^{t - m}$ (i.e., $2^{-\lVert \boldsymbol{k} \rVert_1}$ for
  $\lVert \boldsymbol{k} \rVert_1 = m - t$). See `erratum_tmdNet_volume_exponent_counterexample`
  and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open NumberTheory.Discrepancy QMC PaperLib

namespace Papers.arxiv_2502_03644

/-! ### 1. Base-2 Digital Sequences and Generator Matrices -/

/-- Column-finiteness condition on infinite $\mathbb{F}_2$-generator matrices. -/
def IsFinColSupported {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) : Prop :=
  ∀ j r, ∃ M, ∀ ℓ ≥ M, C j ℓ r = 0

lemma isFinColSupported_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) :
    IsFinColSupported C ↔ ∀ j r, ∃ M, ∀ ℓ ≥ M, C j ℓ r = 0 := by rfl

/-- Embeds finite $M \times N$ generator matrices over $\mathbb{Z}/2\mathbb{Z}$ by zero-padding. -/
def ofFinGenMatrix {d M N : ℕ} (C : Fin d → Matrix (Fin M) (Fin N) (ZMod 2)) :
    Fin d → ℕ → ℕ → ZMod 2 :=
  fun j ℓ r ↦ if hℓ : ℓ < M then if hr : r < N then C j ⟨ℓ, hℓ⟩ ⟨r, hr⟩ else 0 else 0

lemma ofFinGenMatrix_def {d M N : ℕ} (C : Fin d → Matrix (Fin M) (Fin N) (ZMod 2))
    (j : Fin d) (ℓ r : ℕ) : ofFinGenMatrix C j ℓ r =
      if hℓ : ℓ < M then if hr : r < N then C j ⟨ℓ, hℓ⟩ ⟨r, hr⟩ else 0 else 0 := by rfl

@[simp, grind =] lemma ofFinGenMatrix_apply_of_lt {d M N : ℕ}
    (C : Fin d → Matrix (Fin M) (Fin N) (ZMod 2)) (j : Fin d) {ℓ r : ℕ} (hℓ : ℓ < M) (hr : r < N) :
    ofFinGenMatrix C j ℓ r = C j ⟨ℓ, hℓ⟩ ⟨r, hr⟩ := by simp [ofFinGenMatrix, hℓ, hr]

lemma isFinColSupported_ofFinGenMatrix {d M N : ℕ}
    (C : Fin d → Matrix (Fin M) (Fin N) (ZMod 2)) : IsFinColSupported (ofFinGenMatrix C) :=
  fun _ _ ↦ ⟨M, fun ℓ hℓ ↦ by simp [ofFinGenMatrix, Nat.not_lt.mpr hℓ]⟩

/-- The $\ell$-th output bit (over $\mathbb{Z}/2\mathbb{Z}$) of coordinate $j$ of node $i$. -/
def digitalSeqBit {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i : ℕ) (j : Fin d) (ℓ : ℕ) : ZMod 2 :=
  ∑ r ∈ Finset.range (digitLen 2 i), C j ℓ r * (digit 2 i r : ZMod 2)

lemma digitalSeqBit_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i : ℕ) (j : Fin d) (ℓ : ℕ) :
    digitalSeqBit C i j ℓ =
      ∑ r ∈ Finset.range (digitLen 2 i), C j ℓ r * (digit 2 i r : ZMod 2) := by rfl

@[simp, grind =] lemma digitalSeqBit_zero {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (j : Fin d)
    (ℓ : ℕ) : digitalSeqBit C 0 j ℓ = 0 := by simp [digitalSeqBit_def]

lemma digitalSeqBit_eq_sum_range {d m i : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2)
    (hi : i < 2 ^ m) (j : Fin d) (ℓ : ℕ) :
    digitalSeqBit C i j ℓ = ∑ r ∈ Finset.range m, C j ℓ r * (digit 2 i r : ZMod 2) := by
  rw [digitalSeqBit_def]
  refine Finset.sum_subset (Finset.range_mono (digitLen_le_of_lt_pow hi)) fun r _ hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr; simp [digit_eq_zero_of_ge_digitLen (by omega) hr]

lemma digitalSeqBit_xor {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i k : ℕ) (j : Fin d) (ℓ : ℕ) :
    digitalSeqBit C (i ^^^ k) j ℓ = digitalSeqBit C i j ℓ + digitalSeqBit C k j ℓ := by
  let m := max (digitLen 2 i) (digitLen 2 k)
  have hi : i < 2 ^ m :=
    (lt_pow_digitLen (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hk : k < 2 ^ m :=
    (lt_pow_digitLen (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [digitalSeqBit_eq_sum_range C (Nat.xor_lt_two_pow hi hk), digitalSeqBit_eq_sum_range C hi,
    digitalSeqBit_eq_sum_range C hk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : ((digit 2 (i ^^^ k) r : ℕ) : ZMod 2) =
      (digit 2 i r : ZMod 2) + (digit 2 k r : ZMod 2) := by
    rw [digit_two_xor]
    have hdi : digit 2 i r < 2 := digit_lt (by omega) i r
    have hdk : digit 2 k r < 2 := digit_lt (by omega) k r
    interval_cases digit 2 i r <;> interval_cases digit 2 k r <;> decide
  rw [hcast, mul_add]

lemma digitalSeqBit_two_pow {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (r : ℕ) (j : Fin d) (ℓ : ℕ) :
    digitalSeqBit C (2 ^ r) j ℓ = C j ℓ r := by
  rw [digitalSeqBit_eq_sum_range C (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r))]
  have hcongr : ∀ s ∈ Finset.range (r + 1),
      C j ℓ s * (digit 2 (2 ^ r) s : ZMod 2) = if s = r then C j ℓ r else 0 := fun s _ ↦ by
    rw [digit_two_two_pow]; split_ifs with hsr <;> simp [hsr]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']; simp

/-- Base-$2$ digital sequence $\boldsymbol{x}_i^{\mathrm{dig}} \in [0, 1)^d$ generated by $C$. -/
noncomputable def digitalSeq {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ ∑' ℓ : ℕ, ((digitalSeqBit C i j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1)

lemma digitalSeq_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i : ℕ) :
    digitalSeq C i = fun j ↦ ∑' ℓ : ℕ, ((digitalSeqBit C i j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1) :=
  by rfl

@[simp, grind =] lemma digitalSeq_apply {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (i : ℕ) (j : Fin d) :
    digitalSeq C i j = ∑' ℓ : ℕ, ((digitalSeqBit C i j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1) := by rfl

@[simp, grind =] lemma digitalSeq_zero {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) :
    digitalSeq C 0 = 0 := by ext j; simp

private lemma exists_bitBound_of_isFinColSupported {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (m : ℕ) :
    ∃ M : ℕ, ∀ i < 2 ^ m, ∀ j : Fin d, ∀ ℓ ≥ M, digitalSeqBit C i j ℓ = 0 := by
  classical
  choose M_fn hM_fn using fun (p : Fin d × Fin m) ↦ hC p.1 p.2.val
  refine ⟨Finset.univ.sup M_fn, fun i hi j ℓ hℓ ↦ ?_⟩
  rw [digitalSeqBit_eq_sum_range C hi, Finset.sum_eq_zero]; intro r hr; rw [Finset.mem_range] at hr
  exact mul_eq_zero_of_left
    (hM_fn (j, ⟨r, hr⟩) ℓ ((Finset.le_sup (f := M_fn) (Finset.mem_univ (j, ⟨r, hr⟩))).trans hℓ)) _

private lemma digitalSeq_eq_sum_of_bitBound {d M i : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2} {j : Fin d}
    (h0 : ∀ ℓ ≥ M, digitalSeqBit C i j ℓ = 0) : digitalSeq C i j =
      ∑ r ∈ Finset.range M, ((digitalSeqBit C i j r).val : ℝ) / (2 : ℝ) ^ (r + 1) := by
  rw [digitalSeq_apply]; refine tsum_eq_sum fun r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr; rw [h0 r hr, ZMod.val_zero]; simp

/-- Under `IsFinColSupported C`, the $\ell$-th base-$2$ fractional digit of `digitalSeq C i j`
equals `(digitalSeqBit C i j ℓ).val`. -/
theorem realDigit_digitalSeq {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (i : ℕ) (j : Fin d) (ℓ : ℕ) :
    realDigit 2 (digitalSeq C i j) ℓ = (digitalSeqBit C i j ℓ).val := by
  obtain ⟨M₀, hM₀⟩ := exists_bitBound_of_isFinColSupported hC (digitLen 2 i)
  let M := max M₀ (ℓ + 1); have hi : i < 2 ^ digitLen 2 i := lt_pow_digitLen (by omega)
  rw [digitalSeq_eq_sum_of_bitBound (M := M) fun r hr ↦ hM₀ i hi j r ((le_max_left _ _).trans hr)]
  exact realDigit_sum_b_adic (b := 2) (by omega) (fun r ↦ (digitalSeqBit C i j r).val)
    (fun _ _ ↦ ZMod.val_lt _)
    (fun r hr ↦ by rw [hM₀ i hi j r ((le_max_left _ _).trans hr), ZMod.val_zero]) ℓ

/-- Under `IsFinColSupported C`, all coordinates of the first $2^m$ nodes of `digitalSeq C` share
a uniform dyadic precision bound $M$. -/
theorem exists_dyadicBound_digitalSeq_prefix {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (m : ℕ) :
    ∃ M : ℕ, ∀ i < 2 ^ m, ∀ j : Fin d, IsDyadicBounded M (digitalSeq C i j) := by
  obtain ⟨M, hM⟩ := exists_bitBound_of_isFinColSupported hC m
  refine ⟨M, fun i hi j ↦ isDyadicBounded_iff.mpr ⟨?_, fun ℓ hℓ ↦ ?_⟩⟩
  · rw [digitalSeq_eq_sum_of_bitBound (hM i hi j)]
    exact sum_b_adic_mem_Ico (b := 2) (by omega) _ fun _ _ ↦ ZMod.val_lt _
  · rw [realDigit_digitalSeq hC i j ℓ, hM i hi j ℓ hℓ, ZMod.val_zero]

lemma exists_isDyadicBounded_digitalSeq {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (i : ℕ) :
    ∃ M : ℕ, ∀ j : Fin d, IsDyadicBounded M (digitalSeq C i j) :=
  let ⟨M, hM⟩ := exists_dyadicBound_digitalSeq_prefix hC (digitLen 2 i)
  ⟨M, hM i (lt_pow_digitLen (by omega))⟩

lemma digitalSeq_mem_unitCube {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (i : ℕ) : digitalSeq C i ∈ MeasureTheory.unitCube d :=
  let ⟨_, hM⟩ := exists_isDyadicBounded_digitalSeq hC i
  MeasureTheory.mem_unitCube.mpr fun j ↦ (isDyadicBounded_iff.mp (hM j)).1

/-- Homomorphism property $\boldsymbol{x}_{i \oplus k}^{\mathrm{dig}} =
\boldsymbol{x}_i^{\mathrm{dig}} \oplus \boldsymbol{x}_k^{\mathrm{dig}}$ of a digital sequence. -/
theorem digitalSeq_xor {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (i k : ℕ) :
    digitalSeq C (i ^^^ k) = binaryDigitXorVec (digitalSeq C i) (digitalSeq C k) := by
  obtain ⟨M₁, hM₁⟩ := exists_isDyadicBounded_digitalSeq hC i
  obtain ⟨M₂, hM₂⟩ := exists_isDyadicBounded_digitalSeq hC k
  obtain ⟨M₃, hM₃⟩ := exists_isDyadicBounded_digitalSeq hC (i ^^^ k)
  ext j; simp only [binaryDigitXorVec_apply]
  refine eq_of_realDigit_two_eq (isDyadicBounded_iff.mp (hM₃ j)).1
    (binaryDigitXor_mem_Ico_of_isDyadicBounded (hM₁ j) (isDyadicBounded_iff.mp (hM₂ j)).1)
    fun ℓ ↦ ?_
  rw [realDigit_digitalSeq hC (i ^^^ k) j ℓ,
    realDigit_binaryDigitXor_of_isDyadicBounded (hM₁ j) (isDyadicBounded_iff.mp (hM₂ j)).1 ℓ,
    realDigit_digitalSeq hC i j ℓ, realDigit_digitalSeq hC k j ℓ, digitalSeqBit_xor, ZMod.val_add]

/-- Closure of $\{\boldsymbol{x}_0^{\mathrm{dig}}, \ldots,
\boldsymbol{x}_{2^m - 1}^{\mathrm{dig}}\}$ under coordinatewise digitwise XOR. -/
theorem binaryDigitXorVec_mem_image_digitalSeq_range {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (m : ℕ) {x y : Fin d → ℝ}
    (hx : x ∈ (digitalSeq C) '' (Finset.range (2 ^ m) : Set ℕ))
    (hy : y ∈ (digitalSeq C) '' (Finset.range (2 ^ m) : Set ℕ)) :
    binaryDigitXorVec x y ∈ (digitalSeq C) '' (Finset.range (2 ^ m) : Set ℕ) := by
  rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨k, hk, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hi hk
  exact ⟨i ^^^ k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.xor_lt_two_pow hi hk)),
    digitalSeq_xor hC i k⟩

/-- Iterated coordinatewise digitwise XOR $\bigoplus_{r = 0}^{m - 1} v_r$ in $\mathbb{R}^d$. -/
noncomputable def finRangeXorVec {d : ℕ} : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ
  | 0, _ => 0 | m + 1, v => binaryDigitXorVec (finRangeXorVec m v) (v m)

@[simp, grind =] lemma finRangeXorVec_zero {d : ℕ} (v : ℕ → Fin d → ℝ) :
    finRangeXorVec 0 v = 0 := by rfl

@[simp, grind =] lemma finRangeXorVec_succ {d : ℕ} (m : ℕ) (v : ℕ → Fin d → ℝ) :
    finRangeXorVec (m + 1) v = binaryDigitXorVec (finRangeXorVec m v) (v m) := by rfl

private lemma finRangeXorVec_congr {d : ℕ} : ∀ (m : ℕ) {u v : ℕ → Fin d → ℝ},
    (∀ r < m, u r = v r) → finRangeXorVec m u = finRangeXorVec m v
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    simp only [finRangeXorVec_succ]
    rw [finRangeXorVec_congr m (fun r hr ↦ h r (by omega)), h m (Nat.lt_succ_self m)]

/-- Generator-node expansion $\boldsymbol{x}_i^{\mathrm{dig}} = i_0 \boldsymbol{x}_1^{\mathrm{dig}}
\oplus \cdots \oplus i_{m-1} \boldsymbol{x}_{2^{m-1}}^{\mathrm{dig}}$ for $i < 2^m$. -/
theorem digitalSeq_eq_finRangeXorVec {d : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) : ∀ {m i : ℕ}, i < 2 ^ m →
      digitalSeq C i = finRangeXorVec m (fun r ↦ (digit 2 i r : ℝ) • digitalSeq C (2 ^ r))
  | 0, i, hi => by have hi0 : i = 0 := by simpa using hi
                   rw [hi0]; simp
  | m + 1, i, hi => by
    let lo : ℕ := i % 2 ^ m; have hlo : lo < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hdm : digit 2 i m = i / 2 ^ m := by
      have hlt2 : i / 2 ^ m < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ'] using hi)
      rw [digit_def, Nat.mod_eq_of_lt hlt2]
    have hsplit_add : i = digit 2 i m * 2 ^ m + lo := by
      rw [hdm, mul_comm]; exact (Nat.div_add_mod i (2 ^ m)).symm
    have hsplit_xor : i = lo ^^^ (digit 2 i m * 2 ^ m) := by
      refine nat_eq_of_digit_eq (b := 2) (by omega) fun r ↦ ?_
      rw [digit_two_xor]; conv_lhs => rw [hsplit_add]
      rw [digit_mul_pow_add hlo, digit_mul_pow (by omega)]
      split_ifs with hrm
      · rw [add_zero, Nat.mod_eq_of_lt (digit_lt (by omega) lo r)]
      · rw [digit_eq_zero_of_lt (hlo.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
          zero_add, Nat.mod_eq_of_lt (digit_lt (by omega) _ _)]
    have hcongr_v := finRangeXorVec_congr (d := d) m
      (u := fun r ↦ (digit 2 lo r : ℝ) • digitalSeq C (2 ^ r))
      (v := fun r ↦ (digit 2 i r : ℝ) • digitalSeq C (2 ^ r)) fun r hr ↦ by
        have hdig : digit 2 lo r = digit 2 i r := by
          conv_rhs => rw [hsplit_add]; rw [digit_mul_pow_add hlo]; simp [hr]
        rw [hdig]
    have hterm : digitalSeq C (digit 2 i m * 2 ^ m) = (digit 2 i m : ℝ) • digitalSeq C (2 ^ m) := by
      have hlt2 : digit 2 i m < 2 := digit_lt (by omega) i m
      interval_cases h : digit 2 i m <;> simp
    conv_lhs => rw [hsplit_xor]
    rw [digitalSeq_xor hC, digitalSeq_eq_finRangeXorVec hC hlo, hcongr_v, hterm,
      finRangeXorVec_succ]

/-- The $1$-dimensional identity generator matrix over $\mathbb{Z}/2\mathbb{Z}$. -/
def vanDerCorputGen : Fin 1 → ℕ → ℕ → ZMod 2 := fun _ ℓ r ↦ if ℓ = r then 1 else 0

lemma vanDerCorputGen_def (j : Fin 1) (ℓ r : ℕ) :
    vanDerCorputGen j ℓ r = if ℓ = r then 1 else 0 := by rfl

lemma isFinColSupported_vanDerCorputGen : IsFinColSupported vanDerCorputGen :=
  fun _ r ↦ ⟨r + 1, fun ℓ hℓ ↦ by simp [vanDerCorputGen, show ℓ ≠ r by omega]⟩

/-- The $1$-dimensional digital sequence with identity generator matrix coincides with
`radicalInverse 2`. -/
theorem digitalSeq_vanDerCorputGen (i : ℕ) :
    digitalSeq vanDerCorputGen i 0 = radicalInverse 2 i := by
  refine eq_of_realDigit_two_eq
    (MeasureTheory.mem_unitCube.mp (digitalSeq_mem_unitCube isFinColSupported_vanDerCorputGen i) 0)
    (radicalInverse_mem_Ico 2 i) fun ℓ ↦ ?_
  rw [realDigit_digitalSeq isFinColSupported_vanDerCorputGen i 0 ℓ,
    realDigit_radicalInverse (by omega) i ℓ]
  let m := max (digitLen 2 i) (ℓ + 1)
  have hi : i < 2 ^ m :=
    (lt_pow_digitLen (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  rw [digitalSeqBit_eq_sum_range vanDerCorputGen hi]
  have hcongr : ∀ r ∈ Finset.range m, vanDerCorputGen 0 ℓ r * (digit 2 i r : ZMod 2) =
      if r = ℓ then (digit 2 i ℓ : ZMod 2) else 0 := fun r _ ↦ by
    rw [vanDerCorputGen_def]
    by_cases h1 : ℓ = r
    · subst h1; simp
    · have h2 : r ≠ ℓ := Ne.symm h1; simp [h1, h2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  have hmem : ℓ ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  simp only [hmem, ↓reduceIte, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (digit_lt (by omega) i ℓ)

/-- For the identity generator `vanDerCorputGen`, the $2^m$-th node is $2^{-(m + 1)}$. -/
theorem digitalSeq_vanDerCorputGen_two_pow (m : ℕ) :
    digitalSeq vanDerCorputGen (2 ^ m) 0 = 1 / (2 : ℝ) ^ (m + 1) := by
  rw [digitalSeq_vanDerCorputGen, radicalInverse_pow (by omega)]; norm_num

/-! ### 2. Elementary Dyadic Boxes, $(t, m, d)$-Nets, and the Sobol' Net Example -/

/-- Elementary dyadic box $\prod_{j = 1}^d [a_j 2^{-k_j}, (a_j + 1) 2^{-k_j})$ in $\mathbb{R}^d$. -/
noncomputable def elementaryDyadicBox {d : ℕ} (k a : Fin d → ℕ) : Set (Fin d → ℝ) :=
  axisBox (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ (k j)) (fun j ↦ ((a j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j))

lemma elementaryDyadicBox_def {d : ℕ} (k a : Fin d → ℕ) : elementaryDyadicBox k a =
    axisBox (fun j ↦ (a j : ℝ) / (2 : ℝ) ^ (k j))
      (fun j ↦ ((a j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j)) := by rfl

@[simp, grind =] lemma mem_elementaryDyadicBox {d : ℕ} {k a : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ elementaryDyadicBox k a ↔ ∀ j,
      x j ∈ Set.Ico ((a j : ℝ) / (2 : ℝ) ^ (k j)) (((a j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j)) := by
  simp [elementaryDyadicBox_def]

/-- Lebesgue volume $2^{-\lVert \boldsymbol{k} \rVert_1}$ of `elementaryDyadicBox k a`. -/
theorem volume_real_elementaryDyadicBox {d : ℕ} (k a : Fin d → ℕ) :
    MeasureTheory.volume.real (elementaryDyadicBox k a) = 1 / (2 : ℝ) ^ (∑ j : Fin d, k j) := by
  rw [elementaryDyadicBox_def, volume_real_axisBox fun j ↦ by
    gcongr; exact_mod_cast Nat.le_succ (a j)]
  have hdiff : ∀ j : Fin d,
      ((a j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j) - (a j : ℝ) / (2 : ℝ) ^ (k j) =
        1 / (2 : ℝ) ^ (k j) := fun j ↦ by push_cast; ring
  simp_rw [hdiff, one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

/-- Combinatorial $(t, m, d)$-net property in base $2$: $t \le m$ and every elementary dyadic box
with $\sum_j k_j \le m - t$ contains $2^{m - \sum_j k_j}$ points of $P$. -/
def IsTMDNet {d : ℕ} (t m : ℕ) (P : Fin (2 ^ m) → Fin d → ℝ) : Prop :=
  t ≤ m ∧ ∀ k a : Fin d → ℕ, (∀ j, a j < 2 ^ (k j)) → ∑ j, k j ≤ m - t →
    pointCount P (elementaryDyadicBox k a) = 2 ^ (m - ∑ j, k j)

lemma isTMDNet_def {d : ℕ} (t m : ℕ) (P : Fin (2 ^ m) → Fin d → ℝ) :
    IsTMDNet t m P ↔ t ≤ m ∧ ∀ k a : Fin d → ℕ, (∀ j, a j < 2 ^ (k j)) → ∑ j, k j ≤ m - t →
      pointCount P (elementaryDyadicBox k a) = 2 ^ (m - ∑ j, k j) := by rfl

private lemma pointCount_union_disjoint {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {B₁ B₂ : Set (Fin d → ℝ)} (hdisj : Disjoint B₁ B₂) :
    pointCount P (B₁ ∪ B₂) = pointCount P B₁ + pointCount P B₂ := by
  classical
  simp only [pointCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun i ↦ P i ∈ B₁ ∪ B₂) =
      (Finset.univ.filter fun i ↦ P i ∈ B₁) ∪ (Finset.univ.filter fun i ↦ P i ∈ B₂) := by
    ext i; simp
  have hd : Disjoint (Finset.univ.filter fun i ↦ P i ∈ B₁)
      (Finset.univ.filter fun i ↦ P i ∈ B₂) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦
      Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hfilt, Finset.card_union_of_disjoint hd]

private lemma elementaryDyadicBox_split {d : ℕ} (k a : Fin d → ℕ) (j₀ : Fin d) :
    let k' := Function.update k j₀ (k j₀ + 1)
    let a₀ := Function.update a j₀ (2 * a j₀); let a₁ := Function.update a j₀ (2 * a j₀ + 1)
    elementaryDyadicBox k a = elementaryDyadicBox k' a₀ ∪ elementaryDyadicBox k' a₁ ∧
      Disjoint (elementaryDyadicBox k' a₀) (elementaryDyadicBox k' a₁) := by
  classical
  dsimp only; have hpow : (2 : ℝ) ^ (k j₀ + 1) = 2 * (2 : ℝ) ^ (k j₀) := by rw [pow_succ']
  have hlo_eq : ((2 * a j₀ : ℕ) : ℝ) / (2 : ℝ) ^ (k j₀ + 1) = (a j₀ : ℝ) / (2 : ℝ) ^ (k j₀) := by
    rw [hpow]; push_cast; field_simp
  have hhi_eq : ((2 * a j₀ + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j₀ + 1) =
      ((a j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j₀) := by rw [hpow]; push_cast; field_simp; ring
  refine ⟨?_, Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
  · ext x; simp only [Set.mem_union, mem_elementaryDyadicBox]; constructor
    · intro hx; by_cases hmid : x j₀ < ((2 * a j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j₀ + 1)
      · left; intro j; by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self, hlo_eq]; exact ⟨(hx j).1, hmid⟩
        · simpa [hj] using hx j
      · right; push Not at hmid; intro j; by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self, hhi_eq]; exact ⟨hmid, (hx j).2⟩
        · simpa [hj] using hx j
    · intro hx j; by_cases hj : j = j₀
      · subst hj; rcases hx with hx | hx
        · have hxj := hx j; simp only [Function.update_self, hlo_eq] at hxj
          exact ⟨hxj.1, hxj.2.trans (by rw [← hhi_eq]; gcongr; exact_mod_cast Nat.lt_succ_self _)⟩
        · have hxj := hx j; simp only [Function.update_self, hhi_eq] at hxj
          exact ⟨le_trans (by rw [← hlo_eq]; gcongr; exact_mod_cast Nat.le_succ _) hxj.1, hxj.2⟩
      · rcases hx with hx | hx <;> simpa [hj] using hx j
  · have h0 := mem_elementaryDyadicBox.mp hx0 j₀; have h1 := mem_elementaryDyadicBox.mp hx1 j₀
    simp only [Function.update_self] at h0 h1; linarith [h0.2, h1.1]

/-- Equivalence of `IsTMDNet t m P` with checking only boxes with $\sum_j k_j = m - t$ (volume
$2^{t - m}$), each containing $2^t$ nodes. -/
theorem isTMDNet_iff_sum_eq {d : ℕ} (t m : ℕ) (P : Fin (2 ^ m) → Fin d → ℝ) :
    IsTMDNet t m P ↔ t ≤ m ∧ ∀ k a : Fin d → ℕ, (∀ j, a j < 2 ^ (k j)) → ∑ j, k j = m - t →
      pointCount P (elementaryDyadicBox k a) = 2 ^ t := by
  refine ⟨fun ⟨htm, h⟩ ↦ ⟨htm, fun k a ha hsum ↦ ?_⟩, fun ⟨htm, heq⟩ ↦ ⟨htm, ?_⟩⟩
  · rw [show t = m - ∑ j, k j by omega]; exact h k a ha hsum.le
  · intro k a ha hle
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have huniv : elementaryDyadicBox k a = Set.univ := by ext x; simp
      rw [huniv, pointCount_univ]; simp
    · classical
      let j₀ : Fin d := ⟨0, hd⟩
      suffices ∀ r : ℕ, ∀ k a : Fin d → ℕ, (∀ j, a j < 2 ^ (k j)) →
          ∑ j, k j + r = m - t → pointCount P (elementaryDyadicBox k a) = 2 ^ (m - ∑ j, k j) from
        this (m - t - ∑ j, k j) k a ha (by omega)
      intro r; induction r with
      | zero =>
        intro k a ha hsum; rw [add_zero] at hsum
        rw [heq k a ha hsum, show m - ∑ j, k j = t by omega]
      | succ r ih =>
        intro k a ha hsum
        let k' := Function.update k j₀ (k j₀ + 1)
        let a₀ := Function.update a j₀ (2 * a j₀); let a₁ := Function.update a j₀ (2 * a j₀ + 1)
        obtain ⟨hsplit, hdisj⟩ := elementaryDyadicBox_split k a j₀
        have hk'_sum : ∑ j, k' j = ∑ j, k j + 1 := by
          have h1 := (Finset.add_sum_erase Finset.univ k' (Finset.mem_univ j₀)).symm
          have h2 := (Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀)).symm
          have herase : ∑ j ∈ Finset.univ.erase j₀, k' j = ∑ j ∈ Finset.univ.erase j₀, k j :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          have hj₀_val : k' j₀ = k j₀ + 1 := Function.update_self j₀ (k j₀ + 1) k; omega
        have ha₀ : ∀ j, a₀ j < 2 ^ (k' j) := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp only [a₀, k', Function.update_self, pow_succ']; linarith [ha j₀]
          · simpa [a₀, k', hj] using ha j
        have ha₁ : ∀ j, a₁ j < 2 ^ (k' j) := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp only [a₁, k', Function.update_self, pow_succ']; linarith [ha j₀]
          · simpa [a₁, k', hj] using ha j
        rw [hsplit, pointCount_union_disjoint P hdisj,
          ih k' a₀ ha₀ (by omega), ih k' a₁ ha₁ (by omega), hk'_sum]
        rw [show m - ∑ j, k j = (m - (∑ j, k j + 1)) + 1 by omega, pow_succ']; ring

/-- The $2^m$-element digital net prefix `i ↦ digitalSeq C i.val` of `digitalSeq C`. -/
noncomputable def digitalNetPrefix {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) :
    Fin (2 ^ m) → Fin d → ℝ := fun i ↦ digitalSeq C i.val

lemma digitalNetPrefix_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) :
    digitalNetPrefix C m = fun i ↦ digitalSeq C i.val := by rfl

@[simp, grind =] lemma digitalNetPrefix_apply {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ)
    (i : Fin (2 ^ m)) : digitalNetPrefix C m i = digitalSeq C i.val := by rfl

/-- Predicate stating that the first $2^m$ nodes of `digitalSeq C` form a $(t, m, d)$-net. -/
def IsDigitalTMDNet {d : ℕ} (t m : ℕ) (C : Fin d → ℕ → ℕ → ZMod 2) : Prop :=
  IsTMDNet t m (digitalNetPrefix C m)

lemma isDigitalTMDNet_def {d : ℕ} (t m : ℕ) (C : Fin d → ℕ → ℕ → ZMod 2) :
    IsDigitalTMDNet t m C ↔ IsTMDNet t m (digitalNetPrefix C m) := by rfl

/-- Predicate stating that `digitalSeq C` is a digital $(t, d)$-sequence in base $2$. -/
def IsDigitalTDSequence {d : ℕ} (t : ℕ) (C : Fin d → ℕ → ℕ → ZMod 2) : Prop :=
  ∀ m, t ≤ m → IsDigitalTMDNet t m C

lemma isDigitalTDSequence_def {d : ℕ} (t : ℕ) (C : Fin d → ℕ → ℕ → ZMod 2) :
    IsDigitalTDSequence t C ↔ ∀ m, t ≤ m → IsDigitalTMDNet t m C := by rfl

/-- Stacked family of the first $k_j$ rows of the first $m$ columns of $C_j$ across coordinates. -/
def genMatrixRows {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) :
    (Σ j : Fin d, Fin (k j)) → (Fin m → ZMod 2) := fun p c ↦ C p.1 p.2.val c.val

lemma genMatrixRows_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) :
    genMatrixRows C m k = fun p c ↦ C p.1 p.2.val c.val := by rfl

@[simp, grind =] lemma genMatrixRows_apply {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ)
    (k : Fin d → ℕ) (p : Σ j : Fin d, Fin (k j)) (c : Fin m) :
    genMatrixRows C m k p c = C p.1 p.2.val c.val := by rfl

/-- Linear independence over $\mathbb{Z}/2\mathbb{Z}$ of `genMatrixRows C m k`. -/
def GenMatrixIndepCond {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) : Prop :=
  LinearIndependent (ZMod 2) (genMatrixRows C m k)

lemma genMatrixIndepCond_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) :
    GenMatrixIndepCond C m k ↔ LinearIndependent (ZMod 2) (genMatrixRows C m k) := by rfl

lemma GenMatrixIndepCond.mono {d m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2} {k₁ k₂ : Fin d → ℕ}
    (hle : ∀ j, k₁ j ≤ k₂ j) (h : GenMatrixIndepCond C m k₂) : GenMatrixIndepCond C m k₁ := by
  let emb : (Σ j : Fin d, Fin (k₁ j)) → (Σ j : Fin d, Fin (k₂ j)) :=
    fun p ↦ ⟨p.1, Fin.castLE (hle p.1) p.2⟩
  refine h.comp emb fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq ↦ ?_
  have hj : j₁ = j₂ := congrArg Sigma.fst heq; subst hj
  have hr : Fin.castLE (hle j₁) r₁ = Fin.castLE (hle j₁) r₂ := eq_of_heq (Sigma.mk.inj heq).2
  have hr_val : (Fin.castLE (hle j₁) r₁).val = (Fin.castLE (hle j₁) r₂).val := congrArg Fin.val hr
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hr_val))

private def netLinMap {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] ((Σ j : Fin d, Fin (k j)) → ZMod 2) where
  toFun v p := ∑ c : Fin m, C p.1 p.2.val c.val * v c
  map_add' _ _ := by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

private def netTransposeMap {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (m : ℕ) (k : Fin d → ℕ) :
    ((Σ j : Fin d, Fin (k j)) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun u c := ∑ p : Σ j : Fin d, Fin (k j), u p * C p.1 p.2.val c.val
  map_add' _ _ := by ext c; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private lemma surjective_netLinMap_iff_genMatrixIndepCond {d m : ℕ}
    (C : Fin d → ℕ → ℕ → ZMod 2) (k : Fin d → ℕ) :
    Function.Surjective (netLinMap C m k) ↔ GenMatrixIndepCond C m k := by
  classical
  constructor
  · intro hSurj; rw [genMatrixIndepCond_def, Fintype.linearIndependent_iff]; intro u hu p₀
    obtain ⟨v, hv⟩ := hSurj (Pi.single p₀ 1)
    have h1 : ∑ p, u p * netLinMap C m k v p = u p₀ := by rw [hv]; simp [Pi.single_apply]
    have h2 : ∑ p, u p * netLinMap C m k v p = 0 := by
      dsimp [netLinMap]; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have huc : ∀ c : Fin m, ∑ p, u p * C p.1 p.2.val c.val = 0 := fun c ↦ by
        simpa [Finset.sum_apply, genMatrixRows] using congr_fun hu c
      simp [huc]
    exact h1.symm.trans h2
  · intro hLI
    have hker : LinearMap.ker (netTransposeMap C m k) = ⊥ :=
      LinearMap.ker_eq_bot'.mpr fun u hu ↦ funext <| Fintype.linearIndependent_iff.mp hLI u <| by
        ext c; simpa [netTransposeMap, Finset.sum_apply, genMatrixRows] using congr_fun hu c
    obtain ⟨S, hS⟩ := (netTransposeMap C m k).exists_leftInverse_of_injective hker
    intro w; let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (∑ p, w p • LinearMap.proj p).comp S
    refine ⟨fun c ↦ φ (Pi.single c 1), ?_⟩; ext p₀
    have hdecomp : netTransposeMap C m k (Pi.single p₀ 1) =
        ∑ c : Fin m, C p₀.1 p₀.2.val c.val • Pi.single c 1 := by
      ext c; simp [netTransposeMap, Pi.single_apply]
    have hφ : φ (netTransposeMap C m k (Pi.single p₀ 1)) = w p₀ := by
      have hST : S (netTransposeMap C m k (Pi.single p₀ 1)) = Pi.single p₀ 1 :=
        LinearMap.congr_fun hS (Pi.single p₀ 1)
      simp [φ, hST, Pi.single_apply]
    rw [hdecomp, map_sum] at hφ; simpa [netLinMap, smul_eq_mul] using hφ

private lemma card_fiber_netLinMap_eq_iff_surjective {d m : ℕ}
    (C : Fin d → ℕ → ℕ → ZMod 2) {k : Fin d → ℕ} (hk : ∑ j, k j ≤ m) :
    (∀ w : (Σ j : Fin d, Fin (k j)) → ZMod 2,
      (Finset.univ.filter fun v ↦ netLinMap C m k v = w).card = 2 ^ (m - ∑ j, k j)) ↔
      Function.Surjective (netLinMap C m k) := by
  classical
  let L := netLinMap C m k; refine ⟨fun hall w ↦ ?_, fun hSurj ↦ ?_⟩
  · have hpos : 0 < (Finset.univ.filter fun v ↦ L v = w).card := by rw [hall w]; positivity
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos; exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  · let K := (Finset.univ.filter fun v ↦ L v = 0).card
    have hfiber : ∀ w, (Finset.univ.filter fun v ↦ L v = w).card = K := fun w ↦ by
      obtain ⟨v₀, hv₀⟩ := hSurj w
      refine Finset.card_bij (fun v _ ↦ v - v₀)
        (fun v hv ↦ by
          rw [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ _, by rw [map_sub, hv.2, hv₀, sub_self]⟩)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h) fun u hu ↦ ?_
      rw [Finset.mem_filter] at hu
      exact ⟨u + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [map_add, hu.2, zero_add, hv₀]⟩, add_sub_cancel_right u v₀⟩
    have htot : (Finset.univ : Finset (Fin m → ZMod 2)).card =
        ∑ w ∈ (Finset.univ : Finset ((Σ j : Fin d, Fin (k j)) → ZMod 2)),
          (Finset.univ.filter fun v ↦ L v = w).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have hcard_dom : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by simp
    have hcard_cod :
        (Finset.univ : Finset ((Σ j : Fin d, Fin (k j)) → ZMod 2)).card = 2 ^ (∑ j, k j) := by
      simp [Fintype.card_sigma]
    rw [hcard_dom, Finset.sum_congr rfl (fun w _ ↦ hfiber w), Finset.sum_const, hcard_cod,
      smul_eq_mul] at htot
    have hpow : 2 ^ m = 2 ^ (∑ j, k j) * 2 ^ (m - ∑ j, k j) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hK := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (∑ j, k j)) (htot.symm.trans hpow)
    exact fun w ↦ (hfiber w).trans hK

private def zmodVecToNat {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  ∑ r ∈ Finset.range m, (if hr : r < m then (v ⟨r, hr⟩).val else 0) * 2 ^ r

private lemma zmodVecToNat_lt {m : ℕ} (v : Fin m → ZMod 2) : zmodVecToNat v < 2 ^ m :=
  sum_lt_pow_of_digits_lt (b := 2) (by omega) fun r hr ↦ by
    simp only [hr, ↓reduceDIte]; exact ZMod.val_lt _

private lemma digit_zmodVecToNat {m : ℕ} (v : Fin m → ZMod 2) (c : Fin m) :
    (digit 2 (zmodVecToNat v) c.val : ZMod 2) = v c := by
  rw [zmodVecToNat, digit_sum_mul_pow (b := 2) (by omega)
    (fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact ZMod.val_lt _) c.isLt]
  simp only [c.isLt, ↓reduceDIte, Fin.eta, ZMod.natCast_zmod_val]

private def bitVecEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun i c := (digit 2 i.val c.val : ZMod 2)
  invFun v := ⟨zmodVecToNat v, zmodVecToNat_lt v⟩
  left_inv i := by
    ext; dsimp only [zmodVecToNat]
    have hcongr : ∀ r ∈ Finset.range m,
        (if hr : r < m then ((digit 2 i.val r : ZMod 2)).val else 0) * 2 ^ r =
          digit 2 i.val r * 2 ^ r := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      simp only [hr, ↓reduceDIte, ZMod.val_natCast,
        Nat.mod_eq_of_lt (digit_lt (b := 2) (by omega) i.val r)]
    rw [Finset.sum_congr rfl hcongr, sum_digit_mul_pow (b := 2) (by omega) i.isLt]
  right_inv v := by ext c; exact digit_zmodVecToNat v c

private def boxTargetVec {d : ℕ} (k a : Fin d → ℕ) : (Σ j : Fin d, Fin (k j)) → ZMod 2 :=
  fun p ↦ (digit 2 (a p.1) (k p.1 - 1 - p.2.val) : ZMod 2)

private lemma pointCount_digitalNetPrefix_eq_card_fiber {d m : ℕ}
    {C : Fin d → ℕ → ℕ → ZMod 2} (hC : IsFinColSupported C) {k a : Fin d → ℕ}
    (ha : ∀ j, a j < 2 ^ (k j)) :
    pointCount (digitalNetPrefix C m) (elementaryDyadicBox k a) =
      (by classical
          exact (Finset.univ.filter fun v ↦ netLinMap C m k v = boxTargetVec k a).card) := by
  classical
  rw [pointCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ bitVecEquiv m i) ?_
    (fun _ _ _ _ h ↦ (bitVecEquiv m).injective h) ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have hbox := hi.2; rw [digitalNetPrefix_apply, mem_elementaryDyadicBox] at hbox; ext ⟨j, ℓ⟩
    have hcell := (mem_dyadicCell_iff_realDigit (ha j)
      (MeasureTheory.mem_unitCube.mp (digitalSeq_mem_unitCube hC i.val) j)).mp (hbox j) ℓ.val ℓ.isLt
    rw [realDigit_digitalSeq hC i.val j ℓ.val] at hcell
    have hzmod : digitalSeqBit C i.val j ℓ.val = (digit 2 (a j) (k j - 1 - ℓ.val) : ZMod 2) := by
      rw [← ZMod.natCast_zmod_val (digitalSeqBit C i.val j ℓ.val), hcell]
    rw [digitalSeqBit_eq_sum_range C i.isLt, ← Fin.sum_univ_eq_sum_range] at hzmod; exact hzmod
  · intro v hv; rw [Finset.mem_filter] at hv; let i := (bitVecEquiv m).symm v
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (bitVecEquiv m).apply_symm_apply v⟩
    rw [digitalNetPrefix_apply, mem_elementaryDyadicBox]; intro j
    rw [mem_dyadicCell_iff_realDigit (ha j)
      (MeasureTheory.mem_unitCube.mp (digitalSeq_mem_unitCube hC i.val) j)]; intro ℓ hℓ
    have hrow := congr_fun hv.2 ⟨j, ⟨ℓ, hℓ⟩⟩
    have hbit : digitalSeqBit C i.val j ℓ = netLinMap C m k v ⟨j, ⟨ℓ, hℓ⟩⟩ := by
      rw [digitalSeqBit_eq_sum_range C i.isLt, ← Fin.sum_univ_eq_sum_range,
        ← (bitVecEquiv m).apply_symm_apply v]; rfl
    rw [realDigit_digitalSeq hC i.val j ℓ, hbit, hrow]
    simp [boxTargetVec, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (b := 2) (by omega) _ _)]

/-- Central $\mathbb{F}_2$-linear-algebraic characterization of elementary-box stratification:
for $\sum_j k_j \le m$, every elementary dyadic box of shape $\boldsymbol{k}$ contains
$2^{m - \sum_j k_j}$ points of `digitalNetPrefix C m` iff `GenMatrixIndepCond C m k` holds. -/
theorem pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond {d m : ℕ}
    {C : Fin d → ℕ → ℕ → ZMod 2} (hC : IsFinColSupported C) {k : Fin d → ℕ}
    (hk : ∑ j, k j ≤ m) :
    (∀ a : Fin d → ℕ, (∀ j, a j < 2 ^ (k j)) →
      pointCount (digitalNetPrefix C m) (elementaryDyadicBox k a) = 2 ^ (m - ∑ j, k j)) ↔
      GenMatrixIndepCond C m k := by
  classical
  rw [← surjective_netLinMap_iff_genMatrixIndepCond, ← card_fiber_netLinMap_eq_iff_surjective C hk]
  refine ⟨fun hall w ↦ ?_, fun hfib a ha ↦ ?_⟩
  · let a : Fin d → ℕ := fun j ↦
      zmodVecToNat fun r : Fin (k j) ↦ w ⟨j, ⟨k j - 1 - r.val, by omega⟩⟩
    have ha : ∀ j, a j < 2 ^ (k j) := fun _ ↦ zmodVecToNat_lt _
    have htarget : boxTargetVec k a = w := by
      ext ⟨j, ℓ⟩; dsimp [boxTargetVec, a]
      have hdig := digit_zmodVecToNat
        (fun r : Fin (k j) ↦ w ⟨j, ⟨k j - 1 - r.val, by omega⟩⟩) ⟨k j - 1 - ℓ.val, by omega⟩
      rw [hdig]
      have hidx : (⟨j, ⟨k j - 1 - (k j - 1 - ℓ.val), by omega⟩⟩ : Σ j, Fin (k j)) = ⟨j, ℓ⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; have hlt := ℓ.isLt; omega)))
      rw [hidx]
    have hcnt := hall a ha
    rw [pointCount_digitalNetPrefix_eq_card_fiber hC ha, htarget] at hcnt; exact hcnt
  · rw [pointCount_digitalNetPrefix_eq_card_fiber hC ha]; exact hfib (boxTargetVec k a)

/-- Linear-algebraic characterization of a digital $(t, m, d)$-net for $t \le m$. -/
theorem isDigitalTMDNet_iff_genMatrixIndepCond {d t m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (htm : t ≤ m) :
    IsDigitalTMDNet t m C ↔ ∀ k : Fin d → ℕ, ∑ j, k j ≤ m - t → GenMatrixIndepCond C m k := by
  rw [isDigitalTMDNet_def, isTMDNet_def]
  exact ⟨fun ⟨_, h⟩ k hk ↦ (pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond hC (by omega)).mp
      (fun a ha ↦ h k a ha hk),
    fun h ↦ ⟨htm, fun k a ha hk ↦
      (pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond hC (by omega)).mpr (h k hk) a ha⟩⟩

/-- Finite $3 \times 3$ generator matrices $\mathsf{C}_1, \mathsf{C}_2, \mathsf{C}_3$ over
$\mathbb{Z}/2\mathbb{Z}$ for the $8$-node three-dimensional Sobol' net example. -/
def smallSobolMatrices : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | 0 => Matrix.of fun r c ↦ if r = c then 1 else 0
  | 1 => Matrix.of fun r c ↦ if r.val = 0 ∨ r = c then 1 else 0
  | 2 => Matrix.of fun r c ↦ if r = c ∨ r.val + 1 = c.val then 1 else 0

/-- Column-finite generator matrix family for the $8$-node three-dimensional Sobol' net example. -/
def smallSobolGen : Fin 3 → ℕ → ℕ → ZMod 2 := ofFinGenMatrix smallSobolMatrices

lemma smallSobolGen_def : smallSobolGen = ofFinGenMatrix smallSobolMatrices := by rfl

lemma isFinColSupported_smallSobolGen : IsFinColSupported smallSobolGen :=
  isFinColSupported_ofFinGenMatrix smallSobolMatrices

private def smallSobolNodeNum : Fin 8 → Fin 3 → ℕ
  | 0 => ![0, 0, 0] | 1 => ![4, 4, 4] | 2 => ![2, 6, 6] | 3 => ![6, 2, 2]
  | 4 => ![1, 5, 3] | 5 => ![5, 1, 7] | 6 => ![3, 3, 5] | 7 => ![7, 7, 1]

private noncomputable def smallSobolNode : Fin 8 → Fin 3 → ℝ
  | 0 => ![0, 0, 0] | 1 => ![1 / 2, 1 / 2, 1 / 2]
  | 2 => ![1 / 4, 3 / 4, 3 / 4] | 3 => ![3 / 4, 1 / 4, 1 / 4]
  | 4 => ![1 / 8, 5 / 8, 3 / 8] | 5 => ![5 / 8, 1 / 8, 7 / 8]
  | 6 => ![3 / 8, 3 / 8, 5 / 8] | 7 => ![7 / 8, 7 / 8, 1 / 8]

private lemma smallSobolBits_eq_num : ∀ (i : Fin 8) (j : Fin 3),
    (digitalSeqBit smallSobolGen i.val j 0).val * 4 +
      (digitalSeqBit smallSobolGen i.val j 1).val * 2 +
      (digitalSeqBit smallSobolGen i.val j 2).val = smallSobolNodeNum i j := by decide

private lemma digitalNetPrefix_smallSobolGen_eq :
    digitalNetPrefix smallSobolGen 3 = smallSobolNode := by
  ext i j; rw [digitalNetPrefix_apply, digitalSeq_apply]
  have hfin : ∑' ℓ : ℕ, ((digitalSeqBit smallSobolGen i.val j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1) =
      ∑ ℓ ∈ Finset.range 3,
        ((digitalSeqBit smallSobolGen i.val j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1) := by
    refine tsum_eq_sum fun ℓ hℓ ↦ ?_; rw [Finset.mem_range, not_lt] at hℓ
    have h0 : digitalSeqBit smallSobolGen i.val j ℓ = 0 := by
      rw [digitalSeqBit_eq_sum_range smallSobolGen i.isLt]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [smallSobolGen, ofFinGenMatrix, Nat.not_lt.mpr hℓ]
    rw [h0, ZMod.val_zero]; simp
  have hlin : ∑ ℓ ∈ Finset.range 3,
      ((digitalSeqBit smallSobolGen i.val j ℓ).val : ℝ) / (2 : ℝ) ^ (ℓ + 1) =
      (smallSobolNodeNum i j : ℝ) / 8 := by
    rw [← smallSobolBits_eq_num i j]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast; ring
  rw [hfin, hlin]
  fin_cases i <;> fin_cases j <;> simp [smallSobolNodeNum, smallSobolNode] <;> norm_num

/-- Exact $8$-element point set of the three-dimensional Sobol' net example. -/
theorem image_smallSobolGen :
    (Finset.univ : Finset (Fin 8)).image (digitalNetPrefix smallSobolGen 3) =
      {![0, 0, 0], ![1 / 2, 1 / 2, 1 / 2], ![1 / 4, 3 / 4, 3 / 4], ![3 / 4, 1 / 4, 1 / 4],
       ![1 / 8, 5 / 8, 3 / 8], ![5 / 8, 1 / 8, 7 / 8], ![3 / 8, 3 / 8, 5 / 8],
       ![7 / 8, 7 / 8, 1 / 8]} := by
  rw [digitalNetPrefix_smallSobolGen_eq,
    show (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]; simp [smallSobolNode]

/-- The elementary box $[0, 1/4) \times [0, 1) \times [0, 1/2)$ contains $2$ Sobol' nodes. -/
theorem pointCount_smallSobolGen_box_zero :
    pointCount (digitalNetPrefix smallSobolGen 3)
      (elementaryDyadicBox ![2, 0, 1] ![0, 0, 0]) = 2 := by
  classical
  rw [digitalNetPrefix_smallSobolGen_eq, pointCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun k : Fin 8 ↦
      smallSobolNode k ∈ elementaryDyadicBox ![2, 0, 1] ![0, 0, 0]) = {0, 4} := by
    ext k; fin_cases k <;>
      simp [smallSobolNode, mem_elementaryDyadicBox, Fin.forall_fin_succ] <;> norm_num
  exact (congrArg Finset.card hfilt).trans (by decide)

/-- The adjacent elementary box $[1/4, 1/2) \times [0, 1) \times [0, 1/2)$ contains $0$ nodes. -/
theorem pointCount_smallSobolGen_box_one :
    pointCount (digitalNetPrefix smallSobolGen 3)
      (elementaryDyadicBox ![2, 0, 1] ![1, 0, 0]) = 0 := by
  classical
  rw [digitalNetPrefix_smallSobolGen_eq, pointCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun k : Fin 8 ↦
      smallSobolNode k ∈ elementaryDyadicBox ![2, 0, 1] ![1, 0, 0]) = ∅ := by
    ext k; fin_cases k <;>
      simp [smallSobolNode, mem_elementaryDyadicBox, Fin.forall_fin_succ] <;> norm_num
  exact congrArg Finset.card hfilt

/-- Failure of `GenMatrixIndepCond` at $\boldsymbol{k} = (2, 0, 1)$ for `smallSobolGen`. -/
theorem not_genMatrixIndepCond_smallSobolGen : ¬ GenMatrixIndepCond smallSobolGen 3 ![2, 0, 1] := by
  intro hLI
  have hcnt := (pointCount_digitalNetPrefix_eq_iff_genMatrixIndepCond
    isFinColSupported_smallSobolGen (k := ![2, 0, 1]) (by decide)).mpr hLI ![0, 0, 0]
    (by intro j; fin_cases j <;> decide)
  have hsum : ∑ j : Fin 3, (![2, 0, 1] : Fin 3 → ℕ) j = 3 := by decide
  rw [pointCount_smallSobolGen_box_zero, hsum] at hcnt; norm_num at hcnt

/-- The $8$-node three-dimensional Sobol' net is not a $(0, 3, 3)$-net. -/
theorem not_isDigitalTMDNet_zero_smallSobolGen : ¬ IsDigitalTMDNet 0 3 smallSobolGen := by
  rw [isDigitalTMDNet_iff_genMatrixIndepCond isFinColSupported_smallSobolGen (by omega)]
  exact fun hall ↦ not_genMatrixIndepCond_smallSobolGen (hall ![2, 0, 1] (by decide))

private lemma genMatrixIndepCond_of_decide {d m : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (k : Fin d → ℕ)
    (h : ∀ u : (Σ j : Fin d, Fin (k j)) → ZMod 2,
      (∀ c : Fin m, ∑ p, u p * genMatrixRows C m k p c = 0) → ∀ p, u p = 0) :
    GenMatrixIndepCond C m k := by
  rw [genMatrixIndepCond_def, Fintype.linearIndependent_iff]
  exact fun u hu ↦ h u fun c ↦ by simpa [Finset.sum_apply] using congr_fun hu c

/-- The $8$-node three-dimensional Sobol' net is a $(1, 3, 3)$-net. -/
theorem isDigitalTMDNet_one_smallSobolGen : IsDigitalTMDNet 1 3 smallSobolGen := by
  rw [isDigitalTMDNet_iff_genMatrixIndepCond isFinColSupported_smallSobolGen (by omega)]
  intro k hk; have hk_sum : k 0 + k 1 + k 2 ≤ 2 := by simpa [Fin.sum_univ_three] using hk
  by_cases hc0 : 2 ≤ k 0
  · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![2, 0, 0] (by decide)).mono
      fun j ↦ by fin_cases j <;> simp <;> omega
  · by_cases hc1 : 2 ≤ k 1
    · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![0, 2, 0] (by decide)).mono
        fun j ↦ by fin_cases j <;> simp <;> omega
    · by_cases hc2 : 2 ≤ k 2
      · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![0, 0, 2] (by decide)).mono
          fun j ↦ by fin_cases j <;> simp <;> omega
      · by_cases hz2 : k 2 = 0
        · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![1, 1, 0] (by decide)).mono
            fun j ↦ by fin_cases j <;> simp <;> omega
        · by_cases hz1 : k 1 = 0
          · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![1, 0, 1] (by decide)).mono
              fun j ↦ by fin_cases j <;> simp <;> omega
          · exact (genMatrixIndepCond_of_decide smallSobolGen (m := 3) ![0, 1, 1] (by decide)).mono
              fun j ↦ by fin_cases j <;> simp <;> omega

/-- Projecting `smallSobolGen` onto its first two coordinates yields a $(0, 3, 2)$-net. -/
theorem isDigitalTMDNet_zero_smallSobolGen_proj :
    IsDigitalTMDNet 0 3 (fun j : Fin 2 ↦ smallSobolGen ⟨j.val, by omega⟩) := by
  let C₂ : Fin 2 → ℕ → ℕ → ZMod 2 := fun j ↦ smallSobolGen ⟨j.val, by omega⟩
  have hC₂ : IsFinColSupported C₂ := fun j r ↦ isFinColSupported_smallSobolGen ⟨j.val, by omega⟩ r
  rw [isDigitalTMDNet_iff_genMatrixIndepCond hC₂ (by omega)]
  intro k hk; have hk_sum : k 0 + k 1 ≤ 3 := by simpa [Fin.sum_univ_two] using hk
  by_cases hc0 : k 1 = 0
  · exact (genMatrixIndepCond_of_decide C₂ (m := 3) ![3, 0] (by decide)).mono
      fun j ↦ by fin_cases j <;> simp <;> omega
  · by_cases hc1 : k 1 = 1
    · exact (genMatrixIndepCond_of_decide C₂ (m := 3) ![2, 1] (by decide)).mono
        fun j ↦ by fin_cases j <;> simp <;> omega
    · by_cases hc2 : k 1 = 2
      · exact (genMatrixIndepCond_of_decide C₂ (m := 3) ![1, 2] (by decide)).mono
          fun j ↦ by fin_cases j <;> simp <;> omega
      · exact (genMatrixIndepCond_of_decide C₂ (m := 3) ![0, 3] (by decide)).mono
          fun j ↦ by fin_cases j <;> simp <;> omega

/-- Counterexample to the volume exponent $2^{\lVert \boldsymbol{k} \rVert_1 - m}$:
`smallSobolGen` is a $(1, 3, 3)$-net ($m = 3$, $t = 1$), yet the elementary dyadic box
$[0, 1/2) \times [0, 1) \times [0, 1)$ has volume $2^{2 - 3} = 1/2$ (matching
$2^{\lVert \boldsymbol{k} \rVert_1 - m}$ for $\lVert \boldsymbol{k} \rVert_1 = m - t = 2$) while
containing $4 \ne 2^1$ nodes. The exact volume in the equivalent $(t, m, d)$-net characterization
is $2^{t - m}$ (proved in `isTMDNet_iff_sum_eq`). -/
theorem erratum_tmdNet_volume_exponent_counterexample :
    IsDigitalTMDNet 1 3 smallSobolGen ∧
      MeasureTheory.volume.real (elementaryDyadicBox ![1, 0, 0] ![0, 0, 0]) =
        (2 : ℝ) ^ ((2 : ℤ) - (3 : ℤ)) ∧
      pointCount (digitalNetPrefix smallSobolGen 3)
        (elementaryDyadicBox ![1, 0, 0] ![0, 0, 0]) ≠ 2 ^ 1 := by
  refine ⟨isDigitalTMDNet_one_smallSobolGen, ?_, ?_⟩
  · rw [volume_real_elementaryDyadicBox]
    have hsum : ∑ j : Fin 3, (![1, 0, 0] : Fin 3 → ℕ) j = 1 := by decide
    rw [hsum]; norm_num
  · have hcnt := (isDigitalTMDNet_one_smallSobolGen).2 ![1, 0, 0] ![0, 0, 0]
      (fun j ↦ by fin_cases j <;> decide) (by decide)
    have hsum : ∑ j : Fin 3, (![1, 0, 0] : Fin 3 → ℕ) j = 1 := by decide
    rw [hsum] at hcnt
    omega

end Papers.arxiv_2502_03644
