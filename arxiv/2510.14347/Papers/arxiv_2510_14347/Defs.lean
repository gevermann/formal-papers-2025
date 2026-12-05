module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.ModEq
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Concepts, Balanced Codes, Distinguishers, and Random Linear Codes

Formalizes Section 2 (`pre.tex`) and the shared distinguisher and dual-distance carriers of
Section 4 (`imposs.tex`) of Bogdanov, Chatterjee, Li, and Vasudevan,
*Decoding Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_14347.codeOfMatrix` and `dualCodeOfMatrix`: binary linear code generated
  by the columns of `C : Matrix (Fin m) (Fin n) (ZMod 2)` and its Euclidean dual.
* `Papers.arxiv_2510_14347.codeDist` and `dualMinDist`: minimum Hamming distance from a word to
  a linear code, and minimum Hamming distance of the dual code.
* `Papers.arxiv_2510_14347.IsBalancedVec`, `IsBalancedCode`, `IsEtaClose`, `IsBetaSeparated`:
  balance, closeness, and separation definitions (`pre.tex:35-42`).
* `Papers.arxiv_2510_14347.IsNCPInstance`, `IsBNCPInstance`, `IsDBNCPInstance`,
  `IsNearestMessage`: search and decisional balanced nearest codeword problem promises and
  nearest-codeword optimality (`pre.tex:56-76`), plus 1:1 bridges to upstream
  `Cslib.BitString.nearestMessages` and `Cslib.BitString.IsSmallBias`.
* `Papers.arxiv_2510_14347.existsUnique_close_codeword` and `isNearestMessage_iff_hammingNorm_le`:
  uniqueness and `arg min` characterization of the close codeword for `β, η < 1/6` (`pre.tex:66`).
* `Papers.arxiv_2510_14347.ThresholdDistinguisher` and `IntervalDistinguisher`: threshold and
  `k`-interval parity distinguisher models (`imposs.tex:12-15, 142-148`).
* `Papers.arxiv_2510_14347.randomCode_not_isBalanced_prob_lt`: Gilbert-Varshamov-type tail
  bound `(2^n - 1) * 2 * exp(-β^2 m / 2) < 2^(n - β^2 m / 2 + 1)` for random linear codes
  (`pre.tex:80-87`, `eq:bd_code`).

## Source correspondence

* `pre.tex:18-42` — linear codes, duals, weight, distance, balanced, close, separated.
* `pre.tex:56-76` — `NCP`, `BNCP`, `DBNCP`, unique close codeword (`pre.tex:66`).
* `pre.tex:80-87` — random linear codes balance bound (`eq:bd_code`).
* `imposs.tex:12-15, 142-148` — threshold and `k`-interval distinguisher definitions.
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary inner product `⟨u, v⟩ = ∑ i, u i * v i` in `ZMod 2`. -/
def bitInner {m : ℕ} (u v : Fin m → ZMod 2) : ZMod 2 :=
  dotProduct u v

lemma bitInner_def {m : ℕ} (u v : Fin m → ZMod 2) :
    bitInner u v = dotProduct u v := by rfl

lemma bitInner_comm {m : ℕ} (u v : Fin m → ZMod 2) :
    bitInner u v = bitInner v u := by
  rw [bitInner_def, bitInner_def, dotProduct_comm]

@[simp]
lemma bitInner_zero_left {m : ℕ} (v : Fin m → ZMod 2) : bitInner 0 v = 0 := by
  rw [bitInner_def, zero_dotProduct]

@[simp]
lemma bitInner_zero_right {m : ℕ} (u : Fin m → ZMod 2) : bitInner u 0 = 0 := by
  rw [bitInner_def, dotProduct_zero]

@[simp]
lemma bitInner_add_left {m : ℕ} (u₁ u₂ v : Fin m → ZMod 2) :
    bitInner (u₁ + u₂) v = bitInner u₁ v + bitInner u₂ v := by
  rw [bitInner_def, bitInner_def, bitInner_def, add_dotProduct]

@[simp]
lemma bitInner_add_right {m : ℕ} (u v₁ v₂ : Fin m → ZMod 2) :
    bitInner u (v₁ + v₂) = bitInner u v₁ + bitInner u v₂ := by
  rw [bitInner_def, bitInner_def, bitInner_def, dotProduct_add]

/-- The binary linear code `{C *ᵥ x : x ∈ 𝔽₂ⁿ}` associated with
`C : Matrix (Fin m) (Fin n) (ZMod 2)`. Expressed via the canonical `TauCeti` carrier
`Cᵀ.generatedBy`. -/
noncomputable def codeOfMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearCode (ZMod 2) (Fin m) :=
  Cᵀ.generatedBy

lemma codeOfMatrix_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    codeOfMatrix C = Cᵀ.generatedBy := by rfl

lemma codeOfMatrix_eq_range_mulVecLin {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    codeOfMatrix C = LinearMap.range C.mulVecLin := by
  rw [codeOfMatrix_def, Matrix.generatedBy_def, Matrix.vecMulLinear_transpose]

@[simp]
lemma mem_codeOfMatrix_iff {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) :
    v ∈ codeOfMatrix C ↔ ∃ x : Fin n → ZMod 2, C *ᵥ x = v := by
  rw [codeOfMatrix_eq_range_mulVecLin, LinearMap.mem_range]
  rfl

/-- Full column rank for generator matrix `C : Matrix (Fin m) (Fin n) (ZMod 2)`, meaning the
encoding map `x ↦ C *ᵥ x` is injective (equivalently `LinearIndependent (ZMod 2) Cᵀ.row`). -/
def IsFullRank {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  Function.Injective C.mulVecLin

lemma isFullRank_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsFullRank C ↔ Function.Injective C.mulVecLin := by rfl

lemma isFullRank_iff_ker_eq_bot {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsFullRank C ↔ ∀ x : Fin n → ZMod 2, C *ᵥ x = 0 → x = 0 := by
  rw [isFullRank_def, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rfl

lemma isFullRank_iff_linearIndependent_cols {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsFullRank C ↔ LinearIndependent (ZMod 2) Cᵀ.row := by
  rw [isFullRank_iff_ker_eq_bot, Fintype.linearIndependent_iff]
  have hsum : ∀ (g : Fin n → ZMod 2), ∑ j, g j • Cᵀ.row j = C *ᵥ g := by
    intro g
    ext i
    simp [mulVec, dotProduct, mul_comm]
  constructor
  · intro h g hg j
    rw [hsum] at hg
    exact congrFun (h g hg) j
  · intro h g hg
    ext j
    exact h g (by rw [hsum]; exact hg) j

lemma card_codeOfMatrix_of_isFullRank {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hC : IsFullRank C) :
    Nat.card (codeOfMatrix C) = 2 ^ n := by
  have heq : (codeOfMatrix C : Set (Fin m → ZMod 2)) = Set.range C.mulVecLin := by
    ext v
    simp
  change Nat.card (codeOfMatrix C : Set (Fin m → ZMod 2)) = 2 ^ n
  rw [Nat.card_coe_set_eq, heq, Set.ncard_range_of_injective hC]
  simp [Nat.card_eq_fintype_card]

/-- The Euclidean dual code `C⊥` of the linear code generated by `C`. -/
noncomputable def dualCodeOfMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearCode (ZMod 2) (Fin m) :=
  Submodule.euclideanDual (codeOfMatrix C)

lemma dualCodeOfMatrix_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dualCodeOfMatrix C = Submodule.euclideanDual (codeOfMatrix C) := by rfl

@[simp]
lemma mem_dualCodeOfMatrix_iff {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : Fin m → ZMod 2) :
    h ∈ dualCodeOfMatrix C ↔ ∀ v ∈ codeOfMatrix C, bitInner h v = 0 := by
  rw [dualCodeOfMatrix_def, Submodule.mem_euclideanDual']
  rfl

lemma mem_dualCodeOfMatrix_iff_transpose_mulVec {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (h : Fin m → ZMod 2) :
    h ∈ dualCodeOfMatrix C ↔ Cᵀ *ᵥ h = 0 := by
  rw [mem_dualCodeOfMatrix_iff]
  constructor
  · intro hh
    ext j
    have hv := hh (C.col j) ((mem_codeOfMatrix_iff C (C.col j)).mpr
      ⟨Pi.single j 1, by ext i; simp [mulVec_single]⟩)
    simpa [bitInner_def, mulVec_eq_sum, dotProduct] using hv
  · intro hh v hv
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv
    rw [bitInner_def, dotProduct_mulVec]
    have hvc : h ᵥ* C = 0 := by
      rw [← Matrix.mulVec_transpose]
      exact hh
    rw [hvc, zero_dotProduct]

/-- Over `ZMod 2`, `-x = x` and `x + x = 0`, so `hammingDist u v = hammingNorm (u + v)`. -/
lemma hammingDist_eq_hammingNorm_add {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingDist u v = hammingNorm (u + v) := by
  rw [hammingDist_eq_hammingNorm]
  have hneg : -u = u := by
    ext i
    exact CharTwo.neg_eq (u i)
  rw [hneg]

/-- Minimum Hamming distance from a word `w` to the linear code `C`. -/
noncomputable def codeDist {m : ℕ} (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ C, hammingNorm (v + w) = d}

lemma codeDist_def {m : ℕ} (C : LinearCode (ZMod 2) (Fin m)) (w : Fin m → ZMod 2) :
    codeDist C w = sInf {d : ℕ | ∃ v ∈ C, hammingNorm (v + w) = d} := by rfl

lemma codeDist_nonempty_set {m : ℕ} (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) :
    ({d : ℕ | ∃ v ∈ C, hammingNorm (v + w) = d}).Nonempty :=
  ⟨hammingNorm w, 0, C.zero_mem, by simp⟩

lemma codeDist_le {m : ℕ} {C : LinearCode (ZMod 2) (Fin m)} {w v : Fin m → ZMod 2}
    (hv : v ∈ C) :
    codeDist C w ≤ hammingNorm (v + w) :=
  Nat.sInf_le ⟨v, hv, rfl⟩

lemma exists_codeword_hammingNorm_eq_codeDist {m : ℕ} (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) :
    ∃ v ∈ C, hammingNorm (v + w) = codeDist C w :=
  Nat.sInf_mem (codeDist_nonempty_set C w)

lemma codeDist_le_iff {m : ℕ} {C : LinearCode (ZMod 2) (Fin m)} {w : Fin m → ZMod 2}
    {k : ℕ} :
    codeDist C w ≤ k ↔ ∃ v ∈ C, hammingNorm (v + w) ≤ k := by
  constructor
  · intro hk
    obtain ⟨v, hv, heq⟩ := exists_codeword_hammingNorm_eq_codeDist C w
    exact ⟨v, hv, heq.le.trans hk⟩
  · rintro ⟨v, hv, hle⟩
    exact (codeDist_le hv).trans hle

lemma codeDist_lt_iff {m : ℕ} {C : LinearCode (ZMod 2) (Fin m)} {w : Fin m → ZMod 2}
    {k : ℝ} :
    (codeDist C w : ℝ) < k ↔ ∃ v ∈ C, (hammingNorm (v + w) : ℝ) < k := by
  constructor
  · intro hk
    obtain ⟨v, hv, heq⟩ := exists_codeword_hammingNorm_eq_codeDist C w
    exact ⟨v, hv, heq ▸ hk⟩
  · rintro ⟨v, hv, hlt⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr (codeDist_le hv)) hlt

lemma codeDist_le_real_iff {m : ℕ} {C : LinearCode (ZMod 2) (Fin m)} {w : Fin m → ZMod 2}
    {r : ℝ} :
    (codeDist C w : ℝ) ≤ r ↔ ∃ v ∈ C, (hammingNorm (v + w) : ℝ) ≤ r := by
  constructor
  · intro hr
    obtain ⟨v, hv, heq⟩ := exists_codeword_hammingNorm_eq_codeDist C w
    exact ⟨v, hv, heq ▸ hr⟩
  · rintro ⟨v, hv, hle⟩
    exact (Nat.cast_le.mpr (codeDist_le hv)).trans hle

/-- A vector `w : Fin m → ZMod 2` is `β`-balanced if its Hamming weight lies in
`[(1 - β) * m / 2, (1 + β) * m / 2]` (`pre.tex:35`). -/
def IsBalancedVec {m : ℕ} (β : ℝ) (w : Fin m → ZMod 2) : Prop :=
  (1 - β) * (m : ℝ) / 2 ≤ (hammingNorm w : ℝ) ∧
    (hammingNorm w : ℝ) ≤ (1 + β) * (m : ℝ) / 2

lemma isBalancedVec_def {m : ℕ} (β : ℝ) (w : Fin m → ZMod 2) :
    IsBalancedVec β w ↔
      (1 - β) * (m : ℝ) / 2 ≤ (hammingNorm w : ℝ) ∧
        (hammingNorm w : ℝ) ≤ (1 + β) * (m : ℝ) / 2 := by rfl

lemma isBalancedVec_iff_abs {m : ℕ} (β : ℝ) (w : Fin m → ZMod 2) :
    IsBalancedVec β w ↔ |(hammingNorm w : ℝ) - (m : ℝ) / 2| ≤ β * (m : ℝ) / 2 := by
  rw [isBalancedVec_def, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma isBalancedVec_iff_bias {m : ℕ} (hm : 0 < m) (β : ℝ) (w : Fin m → ZMod 2) :
    IsBalancedVec β w ↔ |1 - 2 * (hammingNorm w : ℝ) / (m : ℝ)| ≤ β := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [isBalancedVec_iff_abs]
  have h1 : 1 - 2 * (hammingNorm w : ℝ) / (m : ℝ) =
      -((hammingNorm w : ℝ) - (m : ℝ) / 2) * (2 / (m : ℝ)) := by
    field_simp [hm0.ne']
    ring
  rw [h1, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hm0)]
  constructor
  · intro h
    calc |(hammingNorm w : ℝ) - (m : ℝ) / 2| * (2 / (m : ℝ))
        ≤ (β * (m : ℝ) / 2) * (2 / (m : ℝ)) := by gcongr
      _ = β := by field_simp [hm0.ne']
  · intro h
    have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    calc |(hammingNorm w : ℝ) - (m : ℝ) / 2|
        = (|(hammingNorm w : ℝ) - (m : ℝ) / 2| * (2 / (m : ℝ))) * ((m : ℝ) / 2) := by
          field_simp [hm0.ne']
      _ ≤ β * ((m : ℝ) / 2) := by gcongr
      _ = β * (m : ℝ) / 2 := by ring

lemma isBalancedVec_mono {m : ℕ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {w : Fin m → ZMod 2}
    (hw : IsBalancedVec β₁ w) : IsBalancedVec β₂ w := by
  rw [isBalancedVec_def] at hw ⊢
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor <;> nlinarith

/-- A linear code `C` is `β`-balanced if every nonzero codeword is `β`-balanced (`pre.tex:36`). -/
def IsBalancedCode {m : ℕ} (β : ℝ) (C : LinearCode (ZMod 2) (Fin m)) : Prop :=
  ∀ v ∈ C, v ≠ 0 → IsBalancedVec β v

lemma isBalancedCode_def {m : ℕ} (β : ℝ) (C : LinearCode (ZMod 2) (Fin m)) :
    IsBalancedCode β C ↔ ∀ v ∈ C, v ≠ 0 → IsBalancedVec β v := by rfl

lemma isBalancedCode_mono {m : ℕ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    {C : LinearCode (ZMod 2) (Fin m)} (hC : IsBalancedCode β₁ C) :
    IsBalancedCode β₂ C :=
  fun v hv hv0 ↦ isBalancedVec_mono hβ (hC v hv hv0)

/-- `w` is `η`-close to `C` if `codeDist C w ≤ η * m` (`pre.tex:40`). -/
def IsEtaClose {m : ℕ} (η : ℝ) (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) : Prop :=
  (codeDist C w : ℝ) ≤ η * (m : ℝ)

lemma isEtaClose_def {m : ℕ} (η : ℝ) (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) :
    IsEtaClose η C w ↔ (codeDist C w : ℝ) ≤ η * (m : ℝ) := by rfl

lemma isEtaClose_iff_exists {m : ℕ} (η : ℝ) (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) :
    IsEtaClose η C w ↔ ∃ v ∈ C, (hammingNorm (v + w) : ℝ) ≤ η * (m : ℝ) :=
  codeDist_le_real_iff

/-- `w` is `β`-separated from `C` if `w + v` is `β`-balanced for every `v ∈ C` (`pre.tex:41`). -/
def IsBetaSeparated {m : ℕ} (β : ℝ) (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) : Prop :=
  ∀ v ∈ C, IsBalancedVec β (w + v)

lemma isBetaSeparated_def {m : ℕ} (β : ℝ) (C : LinearCode (ZMod 2) (Fin m))
    (w : Fin m → ZMod 2) :
    IsBetaSeparated β C w ↔ ∀ v ∈ C, IsBalancedVec β (w + v) := by rfl

lemma isBetaSeparated_add_mem {m : ℕ} {β : ℝ} {C : LinearCode (ZMod 2) (Fin m)}
    {w u : Fin m → ZMod 2} (hw : IsBetaSeparated β C w) (hu : u ∈ C) :
    IsBetaSeparated β C (w + u) := by
  intro v hv
  simpa [add_assoc] using hw (u + v) (C.add_mem hu hv)

/-- Nearest Codeword Problem `NCP_η` promise (`pre.tex:56-58`): `C` is full rank with `m > n`,
`0 < η < 1`, and `codeDist (codeOfMatrix C) w < η * m`. -/
structure IsNCPInstance {m n : ℕ} (η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (w : Fin m → ZMod 2) : Prop where
  mn_lt : n < m
  eta_pos : 0 < η
  eta_lt_one : η < 1
  fullRank : IsFullRank C
  close : (codeDist (codeOfMatrix C) w : ℝ) < η * (m : ℝ)

/-- Balanced Nearest Codeword Problem `BNCP_{β, η}` promise (`pre.tex:62-64`): `0 < β, η < 1/6`,
`C` is full rank with `m > n`, `codeOfMatrix C` is `β`-balanced, and `codeDist < η * m`. -/
structure IsBNCPInstance {m n : ℕ} (β η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (w : Fin m → ZMod 2) : Prop where
  mn_lt : n < m
  beta_pos : 0 < β
  beta_lt : β < 1 / 6
  eta_pos : 0 < η
  eta_lt : η < 1 / 6
  fullRank : IsFullRank C
  balanced : IsBalancedCode β (codeOfMatrix C)
  close : (codeDist (codeOfMatrix C) w : ℝ) < η * (m : ℝ)

/-- Decisional Balanced Nearest Codeword Problem `DBNCP_{β, η}` promise (`pre.tex:70-76`):
`0 < β, η < 1/6`, `C` is full rank with `m > n`, `codeOfMatrix C` is `β`-balanced, and `w` is
promised to be either `η`-close (`YES`) or `β`-separated (`NO`). -/
structure IsDBNCPInstance {m n : ℕ} (β η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (w : Fin m → ZMod 2) : Prop where
  mn_lt : n < m
  beta_pos : 0 < β
  beta_lt : β < 1 / 6
  eta_pos : 0 < η
  eta_lt : η < 1 / 6
  fullRank : IsFullRank C
  balanced : IsBalancedCode β (codeOfMatrix C)
  promise : IsEtaClose η (codeOfMatrix C) w ∨ IsBetaSeparated β (codeOfMatrix C) w

/-- When `0 < β, η < 1/6`, `η`-close and `β`-separated are disjoint (`DBNCP` well-posedness). -/
lemma not_isBetaSeparated_of_isEtaClose {m : ℕ} {β η : ℝ} (hm : 0 < m)
    (hβ : β < 1 / 6) (hη : η < 1 / 6) {C : LinearCode (ZMod 2) (Fin m)}
    {w : Fin m → ZMod 2} (hclose : IsEtaClose η C w) :
    ¬ IsBetaSeparated β C w := by
  intro hsep
  obtain ⟨v, hv, hle⟩ := (isEtaClose_iff_exists η C w).mp hclose
  have hbal := (isBalancedVec_def β (w + v)).mp (hsep v hv)
  have hcomm : w + v = v + w := add_comm w v
  rw [hcomm] at hbal
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  nlinarith

/-- Uniqueness of the close codeword (`pre.tex:66`): for `β, η < 1/6`, if `C` is `β`-balanced
and `w` is `η`-close to `C` with `m > 0`, there is a unique `v ∈ C` with `wt(v + w) ≤ η m`
(which also uniquely attains `codeDist C w`). -/
theorem existsUnique_close_codeword {m : ℕ} {β η : ℝ} (hm : 0 < m)
    (hβ : β < 1 / 6) (hη : η < 1 / 6) {C : LinearCode (ZMod 2) (Fin m)}
    (hbal : IsBalancedCode β C) {w : Fin m → ZMod 2} (hclose : IsEtaClose η C w) :
    ∃! v : Fin m → ZMod 2, v ∈ C ∧ (hammingNorm (v + w) : ℝ) ≤ η * (m : ℝ) := by
  obtain ⟨v₀, hv₀C, hv₀le⟩ := (isEtaClose_iff_exists η C w).mp hclose
  refine ⟨v₀, ⟨hv₀C, hv₀le⟩, ?_⟩
  rintro v ⟨hvC, hvle⟩
  by_contra hne
  have hdiff_mem : v + v₀ ∈ C := C.add_mem hvC hv₀C
  have hdiff_ne : v + v₀ ≠ 0 := by
    intro h0
    apply hne
    have h1 : (v + v₀) + v₀ = 0 + v₀ := congrArg (· + v₀) h0
    have hvv : v₀ + v₀ = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (v₀ i)
    simpa [add_assoc, hvv] using h1
  have hbal_diff := (isBalancedVec_def β (v + v₀)).mp (hbal (v + v₀) hdiff_mem hdiff_ne)
  have htri : hammingNorm (v + v₀) ≤ hammingNorm (v + w) + hammingNorm (v₀ + w) := by
    have heq : v + v₀ = (v + w) + (v₀ + w) := by
      ext i
      have hww : w i + w i = 0 := CharTwo.add_self_eq_zero (w i)
      calc v i + v₀ i = v i + v₀ i + (w i + w i) := by rw [hww, add_zero]
        _ = (v i + w i) + (v₀ i + w i) := by ring
    rw [heq]
    exact TauCeti.hammingNorm_add_le _ _
  have htri_real : (hammingNorm (v + v₀) : ℝ) ≤
      (hammingNorm (v + w) : ℝ) + (hammingNorm (v₀ + w) : ℝ) := by
    exact_mod_cast htri
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  nlinarith

/-- Corollary of `existsUnique_close_codeword`: if `C` is full rank and `(C, w)` is `η`-close
to the `β`-balanced code `codeOfMatrix C`, there is a unique message `x` with
`wt(C *ᵥ x + w) ≤ η m`. -/
theorem existsUnique_close_message {m n : ℕ} {β η : ℝ} (hm : 0 < m)
    (hβ : β < 1 / 6) (hη : η < 1 / 6) {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hFR : IsFullRank C) (hbal : IsBalancedCode β (codeOfMatrix C))
    {w : Fin m → ZMod 2} (hclose : IsEtaClose η (codeOfMatrix C) w) :
    ∃! x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) := by
  obtain ⟨v₀, ⟨hv₀C, hv₀le⟩, hv₀uniq⟩ :=
    existsUnique_close_codeword hm hβ hη hbal hclose
  obtain ⟨x₀, hx₀⟩ := (mem_codeOfMatrix_iff C v₀).mp hv₀C
  refine ⟨x₀, by simpa [hx₀] using hv₀le, ?_⟩
  intro x hx
  have hvx : C *ᵥ x ∈ codeOfMatrix C := (mem_codeOfMatrix_iff C (C *ᵥ x)).mpr ⟨x, rfl⟩
  have hveq : C *ᵥ x = v₀ := hv₀uniq (C *ᵥ x) ⟨hvx, hx⟩
  exact hFR (hveq.trans hx₀.symm)

/-- Explicit preprocessing-algorithm interface for finite binary linear codes (`algo.tex:5`):
the preprocessing map `advice : Matrix (Fin m) (Fin n) (ZMod 2) → α` depends only on `C`,
and the online evaluator `eval : α → (Fin m → ZMod 2) → γ` receives the advice and `w`.
We record bit-size `adviceBits` and step bound `timeSteps` cleanly. -/
structure PreprocessingAlgo (m n : ℕ) (α γ : Type*) where
  /-- Preprocessing advice string/structure computed purely from `C`. -/
  advice : Matrix (Fin m) (Fin n) (ZMod 2) → α
  /-- Online evaluator given the advice and input word `w`. -/
  eval : α → (Fin m → ZMod 2) → γ
  /-- Bound on advice length in bits. -/
  adviceBits : ℕ
  /-- Bound on online running time steps. -/
  timeSteps : ℕ

private noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

private lemma measurableSingletonClass_bitMatrix (m n : ℕ) :
    MeasurableSingletonClass (Matrix (Fin m) (Fin n) (ZMod 2)) where
  measurableSet_singleton C := by
    have h : ({C} : Set (Matrix (Fin m) (Fin n) (ZMod 2))) =
        (Matrix.ofMeasurableEquiv (Fin m) (Fin n) (ZMod 2)).symm ⁻¹' {Matrix.of.symm C} := by
      ext M
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Matrix.ofMeasurableEquiv_symm_apply]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j⟩
    rw [h]
    exact (measurableSet_singleton _).preimage
      (Matrix.ofMeasurableEquiv (Fin m) (Fin n) (ZMod 2)).symm.measurable

private lemma measurable_mulVec_bitMatrix (m n : ℕ) (x : Fin n → ZMod 2) :
    Measurable (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ C *ᵥ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ (C *ᵥ x) i) =
      (fun row : Fin n → ZMod 2 ↦ ∑ j : Fin n, row j * x j) ∘
        (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ fun j ↦ C i j) := by
    funext C
    simp [mulVec, dotProduct]
  rw [heq]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j))

/-- Uniform probability measure on `𝔽₂` (`Ber(1/2)`). -/
noncomputable def uniformBitMeasure : Measure (ZMod 2) :=
  (uniformPMF (ZMod 2)).toMeasure

/-- Uniform probability measure on `𝔽₂^m`. -/
noncomputable def uniformVecMeasure (m : ℕ) : Measure (Fin m → ZMod 2) :=
  (uniformPMF (Fin m → ZMod 2)).toMeasure

/-- Uniform probability measure on `m × n` binary generator matrices `𝔽₂^{m × n}`. -/
noncomputable def uniformMatrixMeasure (m n : ℕ) :
    Measure (Matrix (Fin m) (Fin n) (ZMod 2)) :=
  (uniformPMF (Matrix (Fin m) (Fin n) (ZMod 2))).toMeasure

instance : IsProbabilityMeasure uniformBitMeasure := by
  dsimp only [uniformBitMeasure]
  infer_instance

instance (m : ℕ) : IsProbabilityMeasure (uniformVecMeasure m) := by
  dsimp only [uniformVecMeasure]
  infer_instance

instance (m n : ℕ) : IsProbabilityMeasure (uniformMatrixMeasure m n) := by
  dsimp only [uniformMatrixMeasure]
  infer_instance

lemma uniformVecMeasure_real_singleton (m : ℕ) (v : Fin m → ZMod 2) :
    (uniformVecMeasure m).real {v} = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [uniformVecMeasure, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v), uniformPMF_apply]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]

lemma uniformVecMeasure_eq_pi (m : ℕ) :
    uniformVecMeasure m = Measure.pi (fun _ : Fin m ↦ uniformBitMeasure) := by
  apply Measure.ext_of_singleton
  intro v
  rw [uniformVecMeasure, uniformBitMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    Measure.pi_singleton, uniformPMF_apply]
  simp_rw [Fintype.card_fun, ZMod.card, Fintype.card_fin,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformPMF_apply,
    ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_cast
  simp [← ENNReal.inv_pow]

/-- Mapping `C ↦ C *ᵥ x` under `uniformMatrixMeasure m n` for `x ≠ 0` gives
`uniformVecMeasure m`. -/
lemma map_mulVec_uniformMatrixMeasure {m n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    (uniformMatrixMeasure m n).map (fun C ↦ C *ᵥ x) = uniformVecMeasure m := by
  have : MeasurableSingletonClass (Matrix (Fin m) (Fin n) (ZMod 2)) :=
    measurableSingletonClass_bitMatrix m n
  have hmeas : Measurable (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ C *ᵥ x) :=
    measurable_mulVec_bitMatrix m n x
  have hx_exists : ∃ j₀ : Fin n, x j₀ ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨j₀, hj₀⟩ := hx_exists
  have hz_two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hx_one : x j₀ = 1 := (hz_two (x j₀)).resolve_left hj₀
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hmeas (measurableSet_singleton v)]
  let fiber : Finset (Matrix (Fin m) (Fin n) (ZMod 2)) :=
    Finset.univ.filter (fun C ↦ C *ᵥ x = v)
  have hfiber_eq :
      (fun C ↦ C *ᵥ x) ⁻¹' {v} = (fiber : Set (Matrix (Fin m) (Fin n) (ZMod 2))) := by
    ext C; simp [fiber]
  rw [hfiber_eq, uniformMatrixMeasure, PMF.toMeasure_apply_finset _ fiber]
  rw [uniformVecMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    uniformPMF_apply]
  rw [Finset.sum_congr rfl fun C _ ↦ uniformPMF_apply _ C]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hbij : fiber.card = 2 ^ (m * (n - 1)) := by
    let e : fiber ≃ {C : Fin m → Fin n → ZMod 2 // ∀ i, C i j₀ = 0} :=
      { toFun := fun C ↦ ⟨fun i j ↦ if j = j₀ then 0 else C.1 i j, fun i ↦ by simp⟩
        invFun := fun f ↦
          ⟨Matrix.of fun i j ↦
            if j = j₀ then v i - ∑ k ∈ Finset.univ.erase j₀, f.1 i k * x k else f.1 i j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              ext i
              simp only [mulVec, dotProduct, Matrix.of_apply]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte, hx_one, mul_one]
              have hsum : ∑ k ∈ Finset.univ.erase j₀,
                  (if k = j₀ then v i - ∑ l ∈ Finset.univ.erase j₀, f.1 i l * x l
                    else f.1 i k) * x k =
                  ∑ k ∈ Finset.univ.erase j₀, f.1 i k * x k := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)]
              rw [hsum, sub_add_cancel]⟩⟩
        left_inv := fun C ↦ by
          ext i j
          simp only [Matrix.of_apply]
          by_cases hjj : j = j₀
          · rw [hjj]
            simp only [↓reduceIte]
            have hC := (Finset.mem_filter.mp C.2).2
            have hi := congrFun hC i
            simp only [mulVec, dotProduct] at hi
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hx_one, mul_one] at hi
            have hsum : ∑ k ∈ Finset.univ.erase j₀,
                (if k = j₀ then 0 else C.1 i k) * x k =
                ∑ k ∈ Finset.univ.erase j₀, C.1 i k * x k := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)]
            rw [hsum, ← hi]
            ring
          · simp [hjj]
        right_inv := fun f ↦ by
          ext i j
          by_cases hjj : j = j₀
          · rw [hjj]; simp [f.2 i]
          · simp [hjj] }
    rw [← Fintype.card_coe fiber, Fintype.card_congr e]
    have hcard_sub : Fintype.card {C : Fin m → Fin n → ZMod 2 // ∀ i, C i j₀ = 0} =
        2 ^ (m * (n - 1)) := by
      let e2 : {C : Fin m → Fin n → ZMod 2 // ∀ i, C i j₀ = 0} ≃
          (Fin m → {j : Fin n // j ≠ j₀} → ZMod 2) :=
        { toFun := fun f i j ↦ f.1 i j.1
          invFun := fun g ↦ ⟨fun i j ↦ if h : j = j₀ then 0 else g i ⟨j, h⟩, fun i ↦ by simp⟩
          left_inv := fun f ↦ by
            ext i j
            by_cases h : j = j₀
            · rw [h]; simp [f.2 i]
            · simp [h]
          right_inv := fun g ↦ by
            ext i j
            simp [j.2] }
      rw [Fintype.card_congr e2, Fintype.card_fun, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
        ← pow_mul, mul_comm]
    simpa using hcard_sub
  rw [hbij]
  have hcard_mat : Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) = 2 ^ (m * n) := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  have hcard_vec : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard_mat, hcard_vec]
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos j₀)
  have hpow : m * n = m * (n - 1) + m := by
    calc m * n = m * (n - 1 + 1) := by congr 1; omega
      _ = m * (n - 1) + m := by ring
  rw [hpow, pow_add]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc]
  have hcancel : ((2 : ℝ≥0∞) ^ (m * (n - 1))) * ((2 : ℝ≥0∞) ^ (m * (n - 1)))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by simp)
  rw [hcancel, one_mul]

/-- Hoeffding tail bound for the Hamming weight of a uniformly random word `v ∈ 𝔽₂^m`:
`P[¬ IsBalancedVec β v] ≤ 2 * exp(-β^2 * m / 2)` for `m ≥ 1` and `β ≥ 0`. -/
theorem uniformVec_not_isBalanced_prob_le {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 ≤ β) :
    (uniformVecMeasure m).real {v : Fin m → ZMod 2 | ¬ IsBalancedVec β v} ≤
      2 * Real.exp (-β ^ 2 * (m : ℝ) / 2) := by
  classical
  let μ0 : Measure (ZMod 2) := uniformBitMeasure
  have hμ_eq : uniformVecMeasure m = Measure.pi (fun _ : Fin m ↦ μ0) := uniformVecMeasure_eq_pi m
  let X : Fin m → (Fin m → ZMod 2) → ℝ := fun i v ↦ if v i = 1 then 1 else 0
  have hindep : iIndepFun X (Measure.pi fun _ : Fin m ↦ μ0) := by
    have hpi : iIndepFun (fun i (v : Fin m → ZMod 2) ↦ v i)
        (Measure.pi fun _ : Fin m ↦ μ0) :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    exact hpi.comp (fun _ a ↦ if a = 1 then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  have hz_two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hwt : ∀ v : Fin m → ZMod 2, (hammingNorm v : ℝ) = ∑ i : Fin m, X i v := by
    intro v
    rw [TauCeti.hammingNorm_eq_card_toFinset_support]
    have hsub : (Function.support v).toFinset = Finset.univ.filter (fun i : Fin m ↦ v i = 1) := by
      ext i
      simp only [Set.mem_toFinset, Function.mem_support, ne_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases hz_two (v i) with h | h <;> simp [h]
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    simp [X]
  have hmean : ∀ i : Fin m, (Measure.pi fun _ : Fin m ↦ μ0)[X i] = 1 / 2 := by
    intro i
    have hlaw : Measure.map (fun v : Fin m → ZMod 2 ↦ v i) (Measure.pi fun _ : Fin m ↦ μ0) = μ0 :=
      (measurePreserving_eval (fun _ : Fin m ↦ μ0) i).map_eq
    have himg : (Measure.pi fun _ : Fin m ↦ μ0)[X i] =
        ∫ a : ZMod 2, (if a = 1 then (1 : ℝ) else 0) ∂μ0 := by
      conv_rhs =>
        rw [← hlaw, integral_map (φ := fun v : Fin m → ZMod 2 ↦ v i)
          (measurable_pi_apply i).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
    rw [himg, integral_fintype Integrable.of_finite]
    rw [Fintype.sum_eq_add 0 1 (by decide) (by intro z; rcases hz_two z with rfl | rfl <;> simp)]
    simp only [μ0, uniformBitMeasure, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp_rw [uniformPMF_apply, ZMod.card]
    simp
  have hsubG_pos : ∀ i : Fin m, HasSubgaussianMGF
      (fun v ↦ X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i]) (1 / 4 : ℝ≥0)
      (Measure.pi fun _ : Fin m ↦ μ0) := by
    intro i
    have hmeas_Xi : Measurable (X i) :=
      Measurable.ite ((measurable_pi_apply i) (measurableSet_singleton 1))
        measurable_const measurable_const
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : Fin m ↦ μ0)
      (X := X i) (a := 0) (b := 1) hmeas_Xi.aemeasurable
      (ae_of_all _ fun v ↦ by dsimp [X]; split_ifs <;> simp)
    have hnorm : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    rwa [hnorm] at h
  have hsubG_neg : ∀ i : Fin m, HasSubgaussianMGF
      (fun v ↦ -(X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i])) (1 / 4 : ℝ≥0)
      (Measure.pi fun _ : Fin m ↦ μ0) :=
    fun i ↦ (hsubG_pos i).neg
  have hindep_c : iIndepFun (fun i v ↦ X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i])
      (Measure.pi fun _ : Fin m ↦ μ0) := by
    simpa [Function.comp_def] using
      hindep.comp (fun i y ↦ y - (Measure.pi fun _ : Fin m ↦ μ0)[X i]) (fun _ ↦ by fun_prop)
  have hindep_nc : iIndepFun (fun i v ↦ -(X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i]))
      (Measure.pi fun _ : Fin m ↦ μ0) := by
    simpa [Function.comp_def] using
      hindep.comp (fun i y ↦ -(y - (Measure.pi fun _ : Fin m ↦ μ0)[X i])) (fun _ ↦ by fun_prop)
  let eps := β * (m : ℝ) / 2
  have heps : 0 ≤ eps := by positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c
    (s := Finset.univ) (fun i _ ↦ hsubG_pos i) heps
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_nc
    (s := Finset.univ) (fun i _ ↦ hsubG_neg i) heps
  have hsum_c : (∑ _i : Fin m, (1 / 4 : ℝ≥0)) = ((m : ℝ≥0) / 4) := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hrate : -eps ^ 2 / (2 * ((m : ℝ≥0) / 4 : ℝ≥0)) = -β ^ 2 * (m : ℝ) / 2 := by
    dsimp [eps]
    push_cast
    field_simp [hm0.ne']
    ring
  rw [hsum_c, hrate] at hupper hlower
  have hset_sub : {v : Fin m → ZMod 2 | ¬ IsBalancedVec β v} ⊆
      {v | eps ≤ ∑ i : Fin m, (X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i])} ∪
        {v | eps ≤ ∑ i : Fin m, -(X i v - (Measure.pi fun _ : Fin m ↦ μ0)[X i])} := by
    intro v hv
    change ¬ IsBalancedVec β v at hv
    rw [isBalancedVec_iff_abs, not_le, hwt] at hv
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_half : (m : ℝ) * (1 / 2) = (m : ℝ) / 2 := by ring
    rw [hm_half]
    dsimp only [eps]
    rcases lt_or_ge (∑ i : Fin m, X i v - (m : ℝ) / 2) 0 with hlt | hge
    · right
      rw [abs_of_neg hlt] at hv
      linarith
    · left
      rw [abs_of_nonneg hge] at hv
      linarith
  rw [hμ_eq]
  calc (Measure.pi fun _ : Fin m ↦ μ0).real {v | ¬ IsBalancedVec β v}
      ≤ (Measure.pi fun _ : Fin m ↦ μ0).real ({v | eps ≤ _} ∪ {v | eps ≤ _}) :=
        measureReal_mono hset_sub
    _ ≤ (Measure.pi fun _ : Fin m ↦ μ0).real {v | eps ≤ _} +
          (Measure.pi fun _ : Fin m ↦ μ0).real {v | eps ≤ _} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-β ^ 2 * (m : ℝ) / 2) + Real.exp (-β ^ 2 * (m : ℝ) / 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-β ^ 2 * (m : ℝ) / 2) := by ring

/-- Random linear code balance bound (`pre.tex:80-87`, `eq:bd_code`):
1. `(2^n - 1) * 2 * exp(-β^2 m / 2) < 2^(n - β^2 m / 2 + 1)` for `n ≥ 1, m ≥ 1, β > 0`.
2. Over a uniformly random `C ∈ 𝔽₂^{m × n}`, the probability that `codeOfMatrix C` is NOT
   `β`-balanced is strictly less than `2^(n - β^2 m / 2 + 1)`. -/
theorem bd_code_ineq {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    ((2 : ℝ) ^ n - 1) * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) <
      (2 : ℝ) ^ ((n : ℝ) - β ^ 2 * (m : ℝ) / 2 + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_pos : 0 < β ^ 2 * (m : ℝ) / 2 := by positivity
  have hexp_lt : Real.exp (-β ^ 2 * (m : ℝ) / 2) < (2 : ℝ) ^ (-(β ^ 2 * (m : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos two_pos]
    have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr Real.exp_one_gt_two
    have hneg_eq : -β ^ 2 * (m : ℝ) / 2 = -(β ^ 2 * (m : ℝ) / 2) := by ring
    rw [hneg_eq]
    exact Real.exp_strictMono (by nlinarith)
  have h2n_pos : (0 : ℝ) < 2 * Real.exp (-β ^ 2 * (m : ℝ) / 2) := by positivity
  have hstep1 : ((2 : ℝ) ^ n - 1) * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) <
      (2 : ℝ) ^ n * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) := by
    nlinarith
  have hstep2 : (2 : ℝ) ^ n * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) <
      (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (-(β ^ 2 * (m : ℝ) / 2))) := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith [hexp_lt]
  have hrhs : (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (-(β ^ 2 * (m : ℝ) / 2))) =
      (2 : ℝ) ^ ((n : ℝ) - β ^ 2 * (m : ℝ) / 2 + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    have h21 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    conv_lhs => rhs; lhs; rw [h21]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  exact hstep1.trans (hstep2.trans_eq hrhs)

/-- Over a uniformly random `C ∈ 𝔽₂^{m × n}`, the probability that `codeOfMatrix C` is NOT
`β`-balanced is strictly less than `2^(n - β^2 m / 2 + 1)` (`pre.tex:80-87`, `eq:bd_code`). -/
theorem randomCode_not_isBalanced_prob_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {β : ℝ} (hβ : 0 < β) :
    (uniformMatrixMeasure m n).real
        {C : Matrix (Fin m) (Fin n) (ZMod 2) | ¬ IsBalancedCode β (codeOfMatrix C)} <
      (2 : ℝ) ^ ((n : ℝ) - β ^ 2 * (m : ℝ) / 2 + 1) := by
  have : MeasurableSingletonClass (Matrix (Fin m) (Fin n) (ZMod 2)) :=
    measurableSingletonClass_bitMatrix m n
  have hsub : {C : Matrix (Fin m) (Fin n) (ZMod 2) | ¬ IsBalancedCode β (codeOfMatrix C)} ⊆
      ⋃ x ∈ (Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2))),
        {C | ¬ IsBalancedVec β (C *ᵥ x)} := by
    intro C hC
    change ¬ IsBalancedCode β (codeOfMatrix C) at hC
    rw [isBalancedCode_def, not_forall] at hC
    obtain ⟨v, hv⟩ := hC
    rw [not_imp, not_imp] at hv
    obtain ⟨hvC, hv0, hvnb⟩ := hv
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hvC
    have hx0 : x ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩) hvnb
  have hunion : (uniformMatrixMeasure m n).real
      {C | ¬ IsBalancedCode β (codeOfMatrix C)} ≤
      ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2)),
        (uniformMatrixMeasure m n).real {C | ¬ IsBalancedVec β (C *ᵥ x)} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  have hterm : ∀ x ∈ Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2)),
      (uniformMatrixMeasure m n).real {C | ¬ IsBalancedVec β (C *ᵥ x)} ≤
        2 * Real.exp (-β ^ 2 * (m : ℝ) / 2) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hmeas : Measurable (fun C : Matrix (Fin m) (Fin n) (ZMod 2) ↦ C *ᵥ x) :=
      measurable_mulVec_bitMatrix m n x
    have hmap : (uniformMatrixMeasure m n).real {C | ¬ IsBalancedVec β (C *ᵥ x)} =
        (uniformVecMeasure m).real {v | ¬ IsBalancedVec β v} := by
      rw [← map_mulVec_uniformMatrixMeasure hx0]
      simp only [measureReal_def, Measure.map_apply hmeas (Set.toFinite _).measurableSet]
      rfl
    rw [hmap]
    exact uniformVec_not_isBalanced_prob_le hm hβ.le
  have hsum_le : ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2)),
        (uniformMatrixMeasure m n).real {C | ¬ IsBalancedVec β (C *ᵥ x)} ≤
      ((2 : ℝ) ^ n - 1) * (2 * Real.exp (-β ^ 2 * (m : ℝ) / 2)) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2))).card = 2 ^ n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (Nat.one_le_two_pow)]
    norm_num
  exact (hunion.trans hsum_le).trans_lt (bd_code_ineq hm hn hβ)

/-- Non-vacuity witness for `IsBNCPInstance` and `IsDBNCPInstance` on a genuine non-degenerate
balanced binary linear code (`m = 16, n = 1, β = 1/8, η = 1/16`). -/
theorem exists_nontrivial_bncp_and_dbncp_witness :
    ∃ (C : Matrix (Fin 16) (Fin 1) (ZMod 2)) (w : Fin 16 → ZMod 2),
      IsBNCPInstance (1 / 8) (1 / 16) C w ∧ IsDBNCPInstance (1 / 8) (1 / 16) C w := by
  let C : Matrix (Fin 16) (Fin 1) (ZMod 2) :=
    Matrix.of fun i _ ↦ if i.val < 8 then 1 else 0
  let w : Fin 16 → ZMod 2 := 0
  have hFR : IsFullRank C := by
    rw [isFullRank_iff_ker_eq_bot]
    intro x hx
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have h0 := congrFun hx 0
    simp only [C, mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.zero_apply] at h0
    simpa using h0
  have hbal : IsBalancedCode (1 / 8) (codeOfMatrix C) := by
    intro v hv hv0
    obtain ⟨x, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv
    have hz_two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hx0 : x 0 = 1 := by
      by_contra h
      have hx_zero : x = 0 := by
        ext j
        rw [Fin.eq_zero j]
        exact (hz_two (x 0)).resolve_right h
      exact hv0 (by simp [hx_zero])
    have hwt : hammingNorm (C *ᵥ x) = 8 := by
      classical
      have heq : C *ᵥ x = fun i : Fin 16 ↦ if i.val < 8 then 1 else 0 := by
        ext i
        simp [C, mulVec, dotProduct, Finset.univ_unique, hx0]
      rw [heq, TauCeti.hammingNorm_eq_card_toFinset_support]
      have hsub :
          (Function.support (fun i : Fin 16 ↦ if i.val < 8 then (1 : ZMod 2) else 0)).toFinset =
          Finset.univ.filter (fun i : Fin 16 ↦ i.val < 8) := by
        ext i; simp
      rw [hsub]
      decide
    rw [isBalancedVec_def, hwt]
    norm_num
  have hclose : (codeDist (codeOfMatrix C) w : ℝ) < (1 / 16 : ℝ) * (16 : ℝ) := by
    have h0 : codeDist (codeOfMatrix C) w = 0 := by
      apply Nat.eq_zero_of_le_zero
      have hmem : (0 : Fin 16 → ZMod 2) ∈ codeOfMatrix C := (codeOfMatrix C).zero_mem
      have hle := codeDist_le (w := w) hmem
      simpa [w] using hle
    rw [h0]
    norm_num
  have heta : IsEtaClose (1 / 16) (codeOfMatrix C) w := by
    rw [isEtaClose_def]
    exact hclose.le
  refine ⟨C, w, ?_, ?_⟩
  · exact ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, hFR, hbal, hclose⟩
  · exact ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, hFR, hbal, Or.inl heta⟩

/-! ### Nearest-codeword `arg min` predicate (`pre.tex:57, 63`) -/

/-- `s ∈ arg min_{x ∈ 𝔽₂ⁿ} dist(C · x, w)` (`pre.tex:57, 63`): `C *ᵥ s` minimizes Hamming distance
to `w` over all messages `x ∈ 𝔽₂ⁿ`. -/
@[expose] def IsNearestMessage {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (w : Fin m → ZMod 2) (s : Fin n → ZMod 2) : Prop :=
  ∀ x : Fin n → ZMod 2, hammingDist (C *ᵥ s) w ≤ hammingDist (C *ᵥ x) w

/-- When `0 < m`, `β < 1/6`, `η < 1/6`, `codeOfMatrix C` is `β`-balanced, and `w` is `η`-close to
`codeOfMatrix C`, a message `s` satisfies `wt(C *ᵥ s + w) ≤ η m` if and only if
`s ∈ arg min_{x} dist(C · x, w)` (`pre.tex:63-66`). -/
theorem isNearestMessage_iff_hammingNorm_le {m n : ℕ} {β η : ℝ} (hm : 0 < m)
    (hβ : β < 1 / 6) (hη : η < 1 / 6) {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hbal : IsBalancedCode β (codeOfMatrix C))
    {w : Fin m → ZMod 2} (hclose : IsEtaClose η (codeOfMatrix C) w)
    (s : Fin n → ZMod 2) :
    (hammingNorm (C *ᵥ s + w) : ℝ) ≤ η * (m : ℝ) ↔ IsNearestMessage C w s := by
  obtain ⟨v₀, ⟨hv₀C, hv₀le⟩, hv₀uniq⟩ := existsUnique_close_codeword hm hβ hη hbal hclose
  obtain ⟨s₀, hs₀⟩ := (mem_codeOfMatrix_iff C v₀).mp hv₀C
  constructor
  · intro hsle x
    have hveq : C *ᵥ s = v₀ :=
      hv₀uniq (C *ᵥ s) ⟨(mem_codeOfMatrix_iff C _).mpr ⟨s, rfl⟩, hsle⟩
    rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add, hveq]
    by_cases hle : (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ)
    · have hxveq : C *ᵥ x = v₀ :=
        hv₀uniq (C *ᵥ x) ⟨(mem_codeOfMatrix_iff C _).mpr ⟨x, rfl⟩, hle⟩
      rw [hxveq]
    · have hgt : η * (m : ℝ) < (hammingNorm (C *ᵥ x + w) : ℝ) := lt_of_not_ge hle
      exact Nat.cast_le.mp (hv₀le.trans hgt.le)
  · intro hmin
    have hdist := hmin s₀
    rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add, hs₀] at hdist
    exact (Nat.cast_le.mpr hdist).trans hv₀le

/-! ### Dual minimum distance and distinguisher models (`imposs.tex:12-15, 142-148`) -/

/-- The minimum Hamming distance of the Euclidean dual code `dualCodeOfMatrix C`. -/
noncomputable def dualMinDist {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  Set.hammingMinDist (dualCodeOfMatrix C : Set (Fin m → ZMod 2))

lemma dualMinDist_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dualMinDist C = Set.hammingMinDist (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) := by rfl

lemma dualMinDist_eq_sInf_hammingNorm {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dualMinDist C = sInf {d | ∃ h ∈ dualCodeOfMatrix C, h ≠ 0 ∧ hammingNorm h = d} := by
  rw [dualMinDist_def]
  exact Set.hammingMinDist_eq_sInf_hammingNorm (E := (dualCodeOfMatrix C).toAddSubgroup)

lemma dualMinDist_le_m {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dualMinDist C ≤ m := by
  rw [dualMinDist_def]
  simpa using (Set.hammingMinDist_le_card (C := (dualCodeOfMatrix C : Set (Fin m → ZMod 2))))

lemma dualMinDist_le_hammingNorm {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    {h : Fin m → ZMod 2} (hh : h ∈ dualCodeOfMatrix C) (hh0 : h ≠ 0) :
    dualMinDist C ≤ hammingNorm h := by
  rw [dualMinDist_def]
  exact Set.hammingMinDist_le_hammingNorm (dualCodeOfMatrix C).zero_mem hh hh0

lemma finrank_dualCodeOfMatrix_ge {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    m - n ≤ Module.finrank (ZMod 2) (dualCodeOfMatrix C) := by
  have hrange : Module.finrank (ZMod 2) (codeOfMatrix C) ≤ n := by
    rw [codeOfMatrix_eq_range_mulVecLin]
    have hle := LinearMap.finrank_range_le C.mulVecLin
    simpa [Module.finrank_fin_fun] using hle
  have hsum : Module.finrank (ZMod 2) (codeOfMatrix C) +
      Module.finrank (ZMod 2) (dualCodeOfMatrix C) = m := by
    rw [dualCodeOfMatrix_def]
    simpa using Submodule.finrank_add_finrank_euclideanDual (codeOfMatrix C)
  omega

lemma dualCodeOfMatrix_ne_bot_of_lt {m n : ℕ} (hnm : n < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dualCodeOfMatrix C ≠ ⊥ := by
  intro hbot
  have hge := finrank_dualCodeOfMatrix_ge C
  rw [hbot, finrank_bot] at hge
  omega

lemma one_le_dualMinDist_of_lt {m n : ℕ} (hnm : n < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    1 ≤ dualMinDist C := by
  have hne : dualCodeOfMatrix C ≠ ⊥ := dualCodeOfMatrix_ne_bot_of_lt hnm C
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnt : (dualCodeOfMatrix C : Set (Fin m → ZMod 2)).Nontrivial :=
    ⟨0, (dualCodeOfMatrix C).zero_mem, h, hh, hh0.symm⟩
  rw [dualMinDist_def]
  exact Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr hnt)

lemma exists_dualCodeword_hammingNorm_eq_dualMinDist {m n : ℕ} (hnm : n < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ h ∈ dualCodeOfMatrix C, h ≠ 0 ∧ hammingNorm h = dualMinDist C := by
  have hne : (dualCodeOfMatrix C).toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply dualCodeOfMatrix_ne_bot_of_lt hnm C
    ext x
    exact iff_of_eq (congrArg (fun S : AddSubgroup (Fin m → ZMod 2) ↦ x ∈ S) hbot)
  simpa [dualMinDist_def] using
    Set.exists_hammingNorm_eq_hammingMinDist (E := (dualCodeOfMatrix C).toAddSubgroup) hne

/-- A threshold distinguisher of size `N` on length-`m` binary vectors computes
`A_{H, b}(w) = ∑ i, (-1)^{⟨h_i, w⟩ + b_i}` and compares it against `threshold`, accepting
`A ≥ threshold` when `acceptGe = true` and `A ≤ threshold` when `acceptGe = false`
(`imposs.tex:12-15`). -/
structure ThresholdDistinguisher (m N : ℕ) where
  /-- Advice vectors `h₁, ..., h_N ∈ 𝔽₂^m`. -/
  rows : Fin N → Fin m → ZMod 2
  /-- Affine shifts `b₁, ..., b_N ∈ 𝔽₂`. -/
  shifts : Fin N → ZMod 2
  /-- Decision threshold `T ∈ ℝ`. -/
  threshold : ℝ
  /-- Acceptance direction (`true` for `A ≥ T`, `false` for `A ≤ T`). -/
  acceptGe : Bool

/-- The integer parity-correlation score `A_{H, b}(w) = ∑ i, (-1)^{⟨h_i, w⟩ + b_i}`. -/
def thresholdScore {m N : ℕ} (D : ThresholdDistinguisher m N) (w : Fin m → ZMod 2) : ℤ :=
  ∑ i : Fin N, if bitInner (D.rows i) w + D.shifts i = 0 then 1 else -1

lemma thresholdScore_def {m N : ℕ} (D : ThresholdDistinguisher m N) (w : Fin m → ZMod 2) :
    thresholdScore D w =
      ∑ i : Fin N, if bitInner (D.rows i) w + D.shifts i = 0 then 1 else -1 := by rfl

/-- Boolean decision output of a `ThresholdDistinguisher` on input `w`. -/
noncomputable def thresholdEval {m N : ℕ} (D : ThresholdDistinguisher m N)
    (w : Fin m → ZMod 2) : Bool :=
  if D.acceptGe then decide (D.threshold ≤ (thresholdScore D w : ℝ))
  else decide ((thresholdScore D w : ℝ) ≤ D.threshold)

lemma thresholdEval_def {m N : ℕ} (D : ThresholdDistinguisher m N) (w : Fin m → ZMod 2) :
    thresholdEval D w =
      if D.acceptGe then decide (D.threshold ≤ (thresholdScore D w : ℝ))
      else decide ((thresholdScore D w : ℝ) ≤ D.threshold) := by rfl

lemma thresholdEval_acceptGe_true {m N : ℕ} (D : ThresholdDistinguisher m N)
    (hD : D.acceptGe = true) (w : Fin m → ZMod 2) :
    thresholdEval D w = true ↔ D.threshold ≤ (thresholdScore D w : ℝ) := by
  rw [thresholdEval_def, hD]; simp

lemma thresholdEval_acceptGe_false {m N : ℕ} (D : ThresholdDistinguisher m N)
    (hD : D.acceptGe = false) (w : Fin m → ZMod 2) :
    thresholdEval D w = true ↔ (thresholdScore D w : ℝ) ≤ D.threshold := by
  rw [thresholdEval_def, hD]; simp

/-- A threshold distinguisher `D` correctly decides `(β, η)`-separation for `codeOfMatrix C` if
it accepts every `η`-close word and rejects every `β`-separated word. -/
def DecidesCorrectly {m n N : ℕ} (β η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (D : ThresholdDistinguisher m N) : Prop :=
  (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w → thresholdEval D w = true) ∧
    (∀ w : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) w → thresholdEval D w = false)

lemma decidesCorrectly_def {m n N : ℕ} (β η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (D : ThresholdDistinguisher m N) :
    DecidesCorrectly β η C D ↔
      (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w → thresholdEval D w = true) ∧
      (∀ w : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) w →
        thresholdEval D w = false) := by rfl

/-- A `k`-interval distinguisher of size `N` on length-`m` binary vectors computes
`A_{H, b}(w) = ∑ i, (-1)^{⟨h_i, w⟩ + b_i}` and outputs `acceptInterval j` when `A_{H, b}(w)`
lies in the `j`-th interval of the partition `(-∞, t₀), [t₀, t₁), ..., [t_{k-2}, ∞)` defined
by strictly increasing thresholds `thresholds : Fin (k - 1) → ℝ` (`imposs.tex:142-148`). -/
structure IntervalDistinguisher (m N k : ℕ) where
  /-- Advice vectors `h₁, ..., h_N ∈ 𝔽₂^m`. -/
  rows : Fin N → Fin m → ZMod 2
  /-- Affine shifts `b₁, ..., b_N ∈ 𝔽₂`. -/
  shifts : Fin N → ZMod 2
  /-- Sorted breakpoints `t₀ < t₁ < ... < t_{k-2}` partitioning `ℝ` into `k` intervals. -/
  thresholds : Fin (k - 1) → ℝ
  /-- Strict monotonicity of the breakpoints. -/
  strictMono : StrictMono thresholds
  /-- Boolean decision on each of the `k` intervals. -/
  acceptInterval : Fin k → Bool

/-- Parity-correlation score `A_{H, b}(w)` of an interval distinguisher. -/
def intervalScore {m N k : ℕ} (D : IntervalDistinguisher m N k) (w : Fin m → ZMod 2) : ℤ :=
  ∑ i : Fin N, if bitInner (D.rows i) w + D.shifts i = 0 then 1 else -1

lemma intervalScore_def {m N k : ℕ} (D : IntervalDistinguisher m N k) (w : Fin m → ZMod 2) :
    intervalScore D w =
      ∑ i : Fin N, if bitInner (D.rows i) w + D.shifts i = 0 then 1 else -1 := by rfl

/-- The index in `{0, ..., k - 1}` of the interval containing `x : ℝ`. -/
noncomputable def intervalIndex {m N k : ℕ} (D : IntervalDistinguisher m N k) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin (k - 1) ↦ D.thresholds j ≤ x).card

lemma intervalIndex_def {m N k : ℕ} (D : IntervalDistinguisher m N k) (x : ℝ) :
    intervalIndex D x =
      (Finset.univ.filter fun j : Fin (k - 1) ↦ D.thresholds j ≤ x).card := by rfl

lemma intervalIndex_lt {m N k : ℕ} (hk : 0 < k) (D : IntervalDistinguisher m N k) (x : ℝ) :
    intervalIndex D x < k := by
  classical
  rw [intervalIndex_def]
  have hle : (Finset.univ.filter fun j : Fin (k - 1) ↦ D.thresholds j ≤ x).card ≤ k - 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) _
  omega

lemma intervalIndex_mono {m N k : ℕ} (D : IntervalDistinguisher m N k) :
    Monotone (intervalIndex D) := by
  classical
  intro x y hxy
  rw [intervalIndex_def, intervalIndex_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans hxy

/-- Boolean decision output of an `IntervalDistinguisher` on input `w`. -/
noncomputable def intervalEval {m N k : ℕ} (D : IntervalDistinguisher m N k)
    (w : Fin m → ZMod 2) : Bool :=
  if hk : 0 < k then
    D.acceptInterval ⟨intervalIndex D (intervalScore D w : ℝ), intervalIndex_lt hk D _⟩
  else false

lemma intervalEval_def {m N k : ℕ} (D : IntervalDistinguisher m N k) (w : Fin m → ZMod 2) :
    intervalEval D w =
      if hk : 0 < k then
        D.acceptInterval ⟨intervalIndex D (intervalScore D w : ℝ), intervalIndex_lt hk D _⟩
      else false := by rfl

/-- An interval distinguisher `D` correctly decides `(β, η)`-separation for `codeOfMatrix C` if
it accepts every `η`-close word and rejects every `β`-separated word. -/
def IntervalDecidesCorrectly {m n N k : ℕ} (β η : ℝ) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (D : IntervalDistinguisher m N k) : Prop :=
  (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w → intervalEval D w = true) ∧
    (∀ w : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) w → intervalEval D w = false)

lemma intervalDecidesCorrectly_def {m n N k : ℕ} (β η : ℝ)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (D : IntervalDistinguisher m N k) :
    IntervalDecidesCorrectly β η C D ↔
      (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w → intervalEval D w = true) ∧
      (∀ w : Fin m → ZMod 2, IsBetaSeparated β (codeOfMatrix C) w →
        intervalEval D w = false) := by rfl

end Papers.arxiv_2510_14347
