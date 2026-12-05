module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24088.InformationMDSE
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Absorbing (Masked) Discrete Diffusion Model and Time-Free Reparameterization

This module formalizes the absorbing (masked) discrete diffusion model over token sequences of
length `L` over vocabulary `A` (Section 2.2 of *Information-Theoretic Discrete Diffusion*,
`arXiv:2510.24088v1`). Masked sequences are represented as `Fin L → Option A`, where `none`
denotes the mask token `[M]` and `some a` denotes an unmasked token `a : A`.

## Main declarations

* `Papers.arxiv_2510_24088.embedClean`, `Papers.arxiv_2510_24088.unmaskedSet`,
  `Papers.arxiv_2510_24088.maskedSet`, `Papers.arxiv_2510_24088.maskOnSet`,
  `Papers.arxiv_2510_24088.matchesUnmasked`: clean-sequence embedding, unmasked/masked
  coordinate subsets, masking-on-subset map, and unmasked compatibility predicate.
* `Papers.arxiv_2510_24088.absorbingTokenRate`,
  `Papers.arxiv_2510_24088.isMarkovGenerator_transpose_absorbingTokenRate`,
  `Papers.arxiv_2510_24088.absorbingForwardRate`,
  `Papers.arxiv_2510_24088.absorbingDSERate`,
  `Papers.arxiv_2510_24088.absorbingDSERate_eq_absorbingForwardRate`: single-token and
  sequence-level absorbing CTMC transition rate matrices and off-diagonal unification.
* `Papers.arxiv_2510_24088.absorbingSeqProb`,
  `Papers.arxiv_2510_24088.absorbingSeqKernel`,
  `Papers.arxiv_2510_24088.maskedMarg`: closed-form factorized forward transition kernel
  `p_{λ|0}(x_λ | x₀)` and marginal distribution `p_λ(x)`.
* `Papers.arxiv_2510_24088.condTokenProb`,
  `Papers.arxiv_2510_24088.timeFreeReparamScore_eq`: conditional token predictor
  `p₀(x̂^i = a | x^{UM})` and time-free reparameterization identity
  `p_λ(x̂) / p_λ(x) = ((1 - λ) / λ) * p₀(x̂^i = a | x^{UM})`.

## Source correspondence

* Section 2.2 (`subsec:absorbing Discrete Diffusion`), Eq. `eq:time-free reparameterization` in
  `main.tex`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2510_24088

section SequenceGeometry

/-- Embed a clean sequence `x₀ : Fin L → A` into the masked sequence space `Fin L → Option A`. -/
def embedClean {A : Type*} {L : ℕ} (x₀ : Fin L → A) : Fin L → Option A :=
  fun i ↦ some (x₀ i)

@[simp]
theorem embedClean_apply {A : Type*} {L : ℕ} (x₀ : Fin L → A) (i : Fin L) :
    embedClean x₀ i = some (x₀ i) := by
  unfold embedClean
  rfl

/-- `embedClean` is injective on sequences `Fin L → A`. -/
theorem embedClean_injective {A : Type*} {L : ℕ} :
    Function.Injective (embedClean (A := A) (L := L)) := by
  intro x y h
  ext i
  exact Option.some.inj (congrFun h i)

/-- The subset of unmasked indices `x^{UM}` of a masked sequence `x : Fin L → Option A`. -/
def unmaskedSet {A : Type*} {L : ℕ} (x : Fin L → Option A) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ (x i).isSome

/-- The subset of masked indices (`x i = none`) of a masked sequence `x : Fin L → Option A`. -/
def maskedSet {A : Type*} {L : ℕ} (x : Fin L → Option A) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ (x i).isNone

@[simp]
theorem mem_unmaskedSet {A : Type*} {L : ℕ} {x : Fin L → Option A} {i : Fin L} :
    i ∈ unmaskedSet x ↔ (x i).isSome = true := by
  unfold unmaskedSet
  simp

@[simp]
theorem mem_maskedSet {A : Type*} {L : ℕ} {x : Fin L → Option A} {i : Fin L} :
    i ∈ maskedSet x ↔ x i = none := by
  unfold maskedSet
  simp [Option.isNone_iff_eq_none]

@[simp]
theorem maskedSet_update_some {A : Type*} {L : ℕ}
    (x : Fin L → Option A) (i : Fin L) (a : A) :
    maskedSet (Function.update x i (some a)) = (maskedSet x).erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

@[simp]
theorem unmaskedSet_update_some {A : Type*} {L : ℕ}
    (x : Fin L → Option A) (i : Fin L) (a : A) :
    unmaskedSet (Function.update x i (some a)) = insert i (unmaskedSet x) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Mask a clean sequence `x₀ : Fin L → A` at all indices outside `I : Finset (Fin L)`. -/
def maskOnSet {A : Type*} {L : ℕ} (x₀ : Fin L → A) (I : Finset (Fin L)) : Fin L → Option A :=
  fun i ↦ if i ∈ I then some (x₀ i) else none

@[simp]
theorem maskOnSet_apply {A : Type*} {L : ℕ} (x₀ : Fin L → A) (I : Finset (Fin L)) (i : Fin L) :
    maskOnSet x₀ I i = if i ∈ I then some (x₀ i) else none := by
  unfold maskOnSet
  rfl

@[simp]
theorem unmaskedSet_maskOnSet {A : Type*} {L : ℕ} (x₀ : Fin L → A) (I : Finset (Fin L)) :
    unmaskedSet (maskOnSet x₀ I) = I := by
  ext i
  unfold unmaskedSet
  by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem maskedSet_maskOnSet {A : Type*} {L : ℕ} (x₀ : Fin L → A) (I : Finset (Fin L)) :
    maskedSet (maskOnSet x₀ I) = Finset.univ \ I := by
  ext i
  unfold maskedSet
  by_cases hi : i ∈ I <;> simp [hi]

@[simp]
theorem unmaskedSet_embedClean {A : Type*} {L : ℕ} (x₀ : Fin L → A) :
    unmaskedSet (embedClean x₀) = Finset.univ := by
  ext i
  simp [unmaskedSet]

@[simp]
theorem maskedSet_embedClean {A : Type*} {L : ℕ} (x₀ : Fin L → A) :
    maskedSet (embedClean x₀) = ∅ := by
  ext i
  simp [maskedSet]

/-- `maskOnSet x₀` is injective in the unmasked index set `I`. -/
theorem maskOnSet_inj {A : Type*} {L : ℕ} (x₀ : Fin L → A) :
    Function.Injective (maskOnSet x₀) := by
  intro I J h
  have h1 := congrArg unmaskedSet h
  simpa using h1

/-- Unmasked compatibility predicate: clean sequence `x₀` matches masked sequence `x` on all
unmasked coordinates `x^{UM}`. -/
@[expose]
def matchesUnmasked {A : Type*} {L : ℕ}
    (x : Fin L → Option A) (x₀ : Fin L → A) : Prop :=
  ∀ i : Fin L, ∀ a ∈ x i, x₀ i = a

/-- Decidability of `matchesUnmasked x` on finite index sets. -/
instance instDecidablePredMatchesUnmasked {A : Type*} [DecidableEq A] {L : ℕ}
    (x : Fin L → Option A) : DecidablePred (matchesUnmasked x) := fun _ ↦
  Fintype.decidableForallFintype

theorem matchesUnmasked_iff {A : Type*} {L : ℕ}
    (x : Fin L → Option A) (x₀ : Fin L → A) :
    matchesUnmasked x x₀ ↔ ∀ i : Fin L, x i = none ∨ x i = some (x₀ i) := by
  unfold matchesUnmasked
  constructor
  · intro h i
    cases hxi : x i with
    | none => exact Or.inl rfl
    | some a =>
      right
      exact congrArg some (h i a (by simp [hxi])).symm
  · intro h i a hxi
    rcases h i with hnone | hsome
    · simp [hnone] at hxi
    · rw [hsome] at hxi
      exact Option.some.inj (Option.mem_def.mp hxi)

@[simp]
theorem matchesUnmasked_maskOnSet {A : Type*} {L : ℕ}
    (x₀ y₀ : Fin L → A) (I : Finset (Fin L)) :
    matchesUnmasked (maskOnSet x₀ I) y₀ ↔ ∀ i ∈ I, y₀ i = x₀ i := by
  unfold matchesUnmasked
  constructor
  · intro h i hi
    exact h i (x₀ i) (by simp [hi])
  · intro h i a hia
    by_cases hi : i ∈ I
    · simp only [maskOnSet_apply, hi, ↓reduceIte, Option.mem_def, Option.some.injEq] at hia
      rw [h i hi, hia]
    · simp [hi] at hia

/-- Unmasking a masked coordinate `i` (`x i = none`) to `some a` refines `matchesUnmasked` by
requiring `x₀ i = a`. -/
theorem matchesUnmasked_eq_of_update {A : Type*} {L : ℕ}
    (x : Fin L → Option A) (i : Fin L) (hi : x i = none) (a : A) (x₀ : Fin L → A) :
    matchesUnmasked (Function.update x i (some a)) x₀ ↔
      matchesUnmasked x x₀ ∧ x₀ i = a := by
  unfold matchesUnmasked
  constructor
  · intro h
    refine ⟨fun j b hjb ↦ ?_, h i a (by simp)⟩
    by_cases hj : j = i
    · subst hj
      simp [hi] at hjb
    · exact h j b (by simpa [Function.update_of_ne hj] using hjb)
  · rintro ⟨hx, hxi⟩ j b hjb
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Option.mem_def, Option.some.injEq] at hjb
      rw [hxi, hjb]
    · exact hx j b (by simpa [Function.update_of_ne hj] using hjb)

/-- If `matchesUnmasked x x₀` holds and `x i = some a`, then `x₀ i = a`. -/
theorem matchesUnmasked_apply_eq {A : Type*} {L : ℕ}
    {x : Fin L → Option A} {x₀ : Fin L → A} (h : matchesUnmasked x x₀)
    {i : Fin L} {a : A} (hia : x i = some a) : x₀ i = a :=
  h i a hia

end SequenceGeometry

section AbsorbingRates

/-- Single-token absorbing CTMC rate matrix `Q^tok(y, x)` on `Option A` (`none = [M]`,
`some a = a`): transitions go from each unmasked token `some a` to `none` at rate `1`. -/
def absorbingTokenRate {A : Type*} [DecidableEq A] (y x : Option A) : ℝ :=
  if x = y then (match x with | none => 0 | some _ => -1)
  else (match y, x with | none, some _ => 1 | _, _ => 0)

/-- Every column of the single-token absorbing rate matrix sums to zero. -/
theorem absorbingTokenRate_col_sum {A : Type*} [Fintype A] [DecidableEq A] (x : Option A) :
    ∑ y : Option A, absorbingTokenRate y x = 0 := by
  cases x with
  | none =>
    simp [absorbingTokenRate]
  | some a =>
    rw [Fintype.sum_option]
    have hnone : absorbingTokenRate (none : Option A) (some a) = 1 := by
      simp [absorbingTokenRate]
    have hsome : ∑ b : A, absorbingTokenRate (some b) (some a) = -1 := by
      rw [Finset.sum_eq_single a]
      · simp [absorbingTokenRate]
      · intro b _ hba
        simp [absorbingTokenRate, hba.symm]
      · simp
    rw [hnone, hsome]
    linarith

/-- `(Matrix.of absorbingTokenRate)ᵀ` is a finite-state Markov generator
(`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_transpose_absorbingTokenRate {A : Type*} [Fintype A] [DecidableEq A] :
    (Matrix.of (absorbingTokenRate (A := A)))ᵀ.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ absorbingTokenRate_col_sum x⟩
  simp only [Matrix.transpose_apply, Matrix.of_apply, absorbingTokenRate, hxy, ↓reduceIte]
  cases y <;> cases x <;> norm_num

/-- Sequence-level forward absorbing CTMC generator `Q_t(y, x)` on `Fin L → Option A` (column sum
zero), where each unmasked token masks independently at rate `σ(t)`. -/
def absorbingForwardRate {A : Type*} [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (y x : Fin L → Option A) : ℝ :=
  if y = x then - (σ t) * ((unmaskedSet x).card : ℝ)
  else if ∃ i : Fin L, (x i).isSome ∧ y = Function.update x i none then σ t else 0

/-- Diagonal entry of `absorbingForwardRate`. -/
@[simp]
theorem absorbingForwardRate_diag {A : Type*} [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x : Fin L → Option A) :
    absorbingForwardRate σ t x x = - (σ t) * ((unmaskedSet x).card : ℝ) := by
  simp [absorbingForwardRate]

/-- Off-diagonal entries of `absorbingForwardRate` are non-negative when `σ ≥ 0`. -/
theorem absorbingForwardRate_off_diag {A : Type*} [DecidableEq A] {L : ℕ}
    {σ : ℝ → ℝ} (hσ : ∀ t, 0 ≤ σ t) (t : ℝ) {y x : Fin L → Option A} (hxy : x ≠ y) :
    0 ≤ absorbingForwardRate σ t y x := by
  unfold absorbingForwardRate
  rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h.symm).elim)]
  split_ifs
  · exact hσ t
  · exact le_rfl

/-- Every column of `absorbingForwardRate` sums to zero. -/
theorem absorbingForwardRate_col_sum {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x : Fin L → Option A) :
    ∑ y : Fin L → Option A, absorbingForwardRate σ t y x = 0 := by
  classical
  let S : Finset (Fin L) := unmaskedSet x
  let f : Fin L → (Fin L → Option A) := fun i ↦ Function.update x i none
  have hf_inj : Set.InjOn f S := by
    intro i hi j hj hij
    by_contra hij_ne
    have h1 : f i i = f j i := congrFun hij i
    simp only [f, Function.update_self, Function.update_of_ne hij_ne] at h1
    have hsome : (x i).isSome = true := (Finset.mem_filter.mp hi).2
    cases hxi : x i with
    | none => simp [hxi] at hsome
    | some a =>
      rw [hxi] at h1
      cases h1
  have hnot_x : ∀ i ∈ S, f i ≠ x := by
    intro i hi hfx
    have h1 : f i i = x i := congrFun hfx i
    simp only [f, Function.update_self] at h1
    have hsome : (x i).isSome = true := (Finset.mem_filter.mp hi).2
    cases hxi : x i <;> simp [hxi] at hsome h1
  have hmem_image : ∀ y : Fin L → Option A,
      ((∃ i : Fin L, (x i).isSome ∧ y = f i) ↔ y ∈ S.image f) := by
    intro y
    simp only [Finset.mem_image, S, unmaskedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hdiag : absorbingForwardRate σ t x x = - (σ t) * (S.card : ℝ) := by
    simp [absorbingForwardRate, S]
  have hoff : ∑ y ∈ Finset.univ.erase x, absorbingForwardRate σ t y x =
      (σ t) * (S.card : ℝ) := by
    have hpt : ∀ y ∈ Finset.univ.erase x,
        absorbingForwardRate σ t y x = if y ∈ S.image f then σ t else 0 := by
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      unfold absorbingForwardRate
      rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)]
      by_cases h1 : ∃ i : Fin L, (x i).isSome = true ∧ y = Function.update x i none
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h ((hmem_image y).mp h1)).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 ((hmem_image y).mpr h)).elim)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have hinter : (Finset.univ.erase x) ∩ (S.image f) = S.image f := by
      rw [Finset.inter_eq_right]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hnot_x i hi, Finset.mem_univ _⟩
    rw [hinter, Finset.card_image_of_injOn hf_inj, mul_comm]
  rw [hdiag, hoff]
  ring

/-- `absorbingForwardRate σ` satisfies `IsCTMCGenerator` whenever `σ ≥ 0`. -/
theorem isCTMCGenerator_absorbingForwardRate {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    {σ : ℝ → ℝ} (hσ : ∀ t, 0 ≤ σ t) :
    IsCTMCGenerator (absorbingForwardRate (A := A) (L := L) σ) :=
  Iff.mpr isCTMCGenerator_iff ⟨fun t _ _ hxy ↦ absorbingForwardRate_off_diag hσ t hxy.symm,
    fun t x ↦ absorbingForwardRate_col_sum σ t x⟩

/-- DSE-direction absorbing transition rates `Q_t(x, y)`: from a masked state `x`,
`Q_t(x, y) = σ(t)` whenever `y` unmasks one masked position `i` (`x i = none`) to some token
`a : A`. -/
noncomputable def absorbingDSERate {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x y : Fin L → Option A) : ℝ :=
  if y = x then - (σ t) * ((maskedSet x).card : ℝ)
  else if ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a) then σ t
  else 0

/-- Diagonal entry of `absorbingDSERate`. -/
theorem absorbingDSERate_diag {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x : Fin L → Option A) :
    absorbingDSERate σ t x x = - (σ t) * ((maskedSet x).card : ℝ) := by
  simp [absorbingDSERate]

/-- Unmasking a single masked coordinate `i` (`x i = none`) has rate `σ(t)` in
`absorbingDSERate`. -/
theorem absorbingDSERate_update {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x : Fin L → Option A) (i : Fin L) (hxi : x i = none) (a : A) :
    absorbingDSERate σ t x (Function.update x i (some a)) = σ t := by
  have hne : Function.update x i (some a) ≠ x := by
    intro h
    have hv := congrFun h i
    simp [Function.update_self, hxi] at hv
  have hex : ∃ (j : Fin L) (b : A), x j = none ∧
      Function.update x i (some a) = Function.update x j (some b) := ⟨i, a, hxi, rfl⟩
  unfold absorbingDSERate
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hex).elim)]

/-- Off-diagonal transitions in `absorbingDSERate` vanish unless `y` unmasks a single masked
coordinate of `x`. -/
theorem absorbingDSERate_eq_zero_of_not_update {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) (x y : Fin L → Option A) (hyx : y ≠ x)
    (hnot : ¬ ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a)) :
    absorbingDSERate σ t x y = 0 := by
  unfold absorbingDSERate
  rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- On all off-diagonal sequence pairs `y ≠ x`, `absorbingDSERate σ t x y` coincides with the
forward CTMC generator entry `absorbingForwardRate σ t x y` (since `y` unmasks one masked token of
`x` if and only if `x` masks one unmasked token of `y`). -/
theorem absorbingDSERate_eq_absorbingForwardRate {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (t : ℝ) {x y : Fin L → Option A} (hyx : y ≠ x) :
    absorbingDSERate σ t x y = absorbingForwardRate σ t x y := by
  have hiff : (∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a)) ↔
      (∃ i : Fin L, (y i).isSome = true ∧ x = Function.update y i none) := by
    constructor
    · rintro ⟨i, a, hxi, rfl⟩
      refine ⟨i, by simp, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [hj]
    · rintro ⟨i, hyi, rfl⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hyi
      refine ⟨i, a, by simp, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [ha]
      · simp [hj]
  simp only [absorbingDSERate, absorbingForwardRate, hyx, hyx.symm, ↓reduceIte, hiff]

end AbsorbingRates

section AbsorbingKernel

/-- Real-valued factorized transition probability `p_{λ|0}(x | x₀)` on `Fin L → Option A`:
`λ^{|masked(x)|} (1 - λ)^{|unmasked(x)|}` if `x` matches `x₀` on every unmasked position,
and `0` otherwise. -/
def absorbingSeqProb {A : Type*} [DecidableEq A] {L : ℕ}
    (lam : ℝ) (x₀ : Fin L → A) (x : Fin L → Option A) : ℝ :=
  if matchesUnmasked x x₀ then
    lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card
  else 0

theorem absorbingSeqProb_def {A : Type*} [DecidableEq A] {L : ℕ}
    (lam : ℝ) (x₀ : Fin L → A) (x : Fin L → Option A) :
    absorbingSeqProb lam x₀ x =
      if matchesUnmasked x x₀ then
        lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card
      else 0 := by
  unfold absorbingSeqProb
  rfl

/-- `absorbingSeqProb lam x₀ x` is non-negative for `lam ∈ [0, 1]`. -/
theorem absorbingSeqProb_nonneg {A : Type*} [DecidableEq A] {L : ℕ} {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x₀ : Fin L → A) (x : Fin L → Option A) :
    0 ≤ absorbingSeqProb lam x₀ x := by
  unfold absorbingSeqProb
  split_ifs
  · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
  · exact le_rfl

@[simp]
theorem absorbingSeqProb_maskOnSet {A : Type*} [DecidableEq A] {L : ℕ}
    (lam : ℝ) (x₀ : Fin L → A) (I : Finset (Fin L)) :
    absorbingSeqProb lam x₀ (maskOnSet x₀ I) = lam ^ (L - I.card) * (1 - lam) ^ I.card := by
  unfold absorbingSeqProb
  have hcond : matchesUnmasked (maskOnSet x₀ I) x₀ :=
    (matchesUnmasked_maskOnSet x₀ x₀ I).mpr fun _ _ ↦ rfl
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), maskedSet_maskOnSet, unmaskedSet_maskOnSet,
    Finset.card_sdiff]
  simp [Fintype.card_fin]

/-- `absorbingSeqProb lam x₀ x` vanishes whenever `x` is not of the form
`maskOnSet x₀ (unmaskedSet x)`. -/
theorem absorbingSeqProb_eq_zero_of_ne {A : Type*} [DecidableEq A] {L : ℕ}
    (lam : ℝ) (x₀ : Fin L → A) (x : Fin L → Option A)
    (h : x ≠ maskOnSet x₀ (unmaskedSet x)) :
    absorbingSeqProb lam x₀ x = 0 := by
  unfold absorbingSeqProb
  rw [ite_eq_right_iff]
  intro hcond
  exfalso
  apply h
  ext i
  rcases (matchesUnmasked_iff x x₀).mp hcond i with hnone | hsome
  · have hi : i ∉ unmaskedSet x := by simp [unmaskedSet, hnone]
    simp [hi, hnone]
  · have hi : i ∈ unmaskedSet x := by simp [unmaskedSet, hsome]
    rw [maskOnSet_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hi).elim), hsome]

/-- For every `lam : ℝ` and clean sequence `x₀`, `absorbingSeqProb lam x₀` sums to `1` over all
masked sequences `Fin L → Option A`. -/
theorem sum_absorbingSeqProb_eq_one {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (lam : ℝ) (x₀ : Fin L → A) :
    ∑ x : Fin L → Option A, absorbingSeqProb lam x₀ x = 1 := by
  let S : Finset (Fin L → Option A) :=
    (Finset.univ : Finset (Finset (Fin L))).image (maskOnSet x₀)
  have hsupp : ∀ x : Fin L → Option A, x ∉ S → absorbingSeqProb lam x₀ x = 0 := by
    intro x hx
    apply absorbingSeqProb_eq_zero_of_ne
    intro heq
    apply hx
    rw [heq]
    exact Finset.mem_image_of_mem (maskOnSet x₀) (Finset.mem_univ (unmaskedSet x))
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hsupp x hx]
  rw [Finset.sum_image (fun I _ J _ h ↦ maskOnSet_inj x₀ h)]
  have hpow : ∑ I : Finset (Fin L), absorbingSeqProb lam x₀ (maskOnSet x₀ I) =
      ∑ I : Finset (Fin L), lam ^ (L - I.card) * (1 - lam) ^ I.card := by
    refine Finset.sum_congr rfl fun I _ ↦ absorbingSeqProb_maskOnSet lam x₀ I
  rw [hpow]
  have hgroup : (∑ I : Finset (Fin L), lam ^ (L - I.card) * (1 - lam) ^ I.card) =
      ∑ k ∈ Finset.range (L + 1),
        (Nat.choose L k : ℝ) * (1 - lam) ^ k * lam ^ (L - k) := by
    have hcard : ∀ I : Finset (Fin L), I.card ∈ Finset.range (L + 1) := fun I ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_univ I |>.trans_eq (Fintype.card_fin L)))
    rw [← Finset.sum_fiberwise_of_maps_to (fun I _ ↦ hcard I)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpowerset : (Finset.univ.filter fun I : Finset (Fin L) ↦ I.card = k).card =
        Nat.choose L k := by
      have heq : (Finset.univ.filter fun I : Finset (Fin L) ↦ I.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin L)) := by
        ext I
        simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hpowerset]
    ring
  rw [hgroup]
  have hbinom := add_pow (1 - lam) lam L
  rw [sub_add_cancel, one_pow] at hbinom
  simpa [mul_comm, mul_assoc, mul_left_comm] using hbinom.symm

/-- Closed-form sequence-level absorbing forward transition kernel `p_{λ|0}(x_λ | x₀)` as a `PMF`
on `Fin L → Option A` for `λ ∈ [0, 1]`. -/
noncomputable def absorbingSeqKernel {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x₀ : Fin L → A) : PMF (Fin L → Option A) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (absorbingSeqProb lam x₀ x))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ absorbingSeqProb_nonneg h0 h1 x₀ x),
        sum_absorbingSeqProb_eq_one, ENNReal.ofReal_one])

@[simp]
theorem absorbingSeqKernel_apply {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x₀ : Fin L → A) (x : Fin L → Option A) :
    (absorbingSeqKernel lam h0 h1 x₀ x).toReal = absorbingSeqProb lam x₀ x := by
  simp only [absorbingSeqKernel, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (absorbingSeqProb_nonneg h0 h1 x₀ x)

/-- For `λ ∈ (0, 1)`, `absorbingSeqKernel` assigns strictly positive probability to every masked
sequence `x` compatible with `x₀`. -/
theorem absorbingSeqKernel_pos_of_matches {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {x₀ : Fin L → A} {x : Fin L → Option A}
    (hmatch : matchesUnmasked x x₀) :
    0 < (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal := by
  rw [absorbingSeqKernel_apply, absorbingSeqProb,
    ite_eq_left_iff.mpr (fun h ↦ (h hmatch).elim)]
  exact mul_pos (pow_pos h0 _) (pow_pos (sub_pos.mpr h1) _)

/-- `absorbingSeqKernel` assigns zero probability to any sequence incompatible with `x₀`. -/
theorem absorbingSeqKernel_eq_zero_of_not_matches {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x₀ : Fin L → A} {x : Fin L → Option A}
    (hnot : ¬ matchesUnmasked x x₀) :
    (absorbingSeqKernel lam h0 h1 x₀ x).toReal = 0 := by
  rw [absorbingSeqKernel_apply, absorbingSeqProb,
    ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- At `λ = 0`, `absorbingSeqKernel` collapses to `PMF.pure (embedClean x₀)`. -/
theorem absorbingSeqKernel_zero {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (x₀ : Fin L → A) :
    absorbingSeqKernel 0 le_rfl zero_le_one x₀ = PMF.pure (embedClean x₀) := by
  classical
  ext x
  have h_toReal : (absorbingSeqKernel 0 le_rfl zero_le_one x₀ x).toReal =
      (PMF.pure (embedClean x₀) x).toReal := by
    rw [absorbingSeqKernel_apply]
    by_cases hx : x = embedClean x₀
    · subst hx
      unfold absorbingSeqProb
      have hcond : matchesUnmasked (embedClean x₀) x₀ := by
        rw [matchesUnmasked_iff]
        intro i
        exact Or.inr rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
      simp [PMF.pure_apply]
    · simp only [PMF.pure_apply, hx, ↓reduceIte, ENNReal.toReal_zero]
      unfold absorbingSeqProb
      split_ifs with hcond
      · have hne : (maskedSet x).card ≠ 0 := by
          intro hcard
          rw [Finset.card_eq_zero] at hcard
          apply hx
          funext i
          rcases (matchesUnmasked_iff x x₀).mp hcond i with hnone | hsome
          · have hi : i ∈ maskedSet x := by simp [maskedSet, hnone]
            rw [hcard] at hi
            simp at hi
          · exact hsome
        simp [zero_pow hne]
      · rfl
  exact (ENNReal.toReal_eq_toReal_iff' ((absorbingSeqKernel 0 le_rfl zero_le_one x₀).apply_ne_top x)
    ((PMF.pure (embedClean x₀)).apply_ne_top x)).mp h_toReal

/-- At `λ = 1`, `absorbingSeqKernel` puts all probability mass on the all-masked state
`fun _ ↦ none`. -/
theorem absorbingSeqKernel_one {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (x₀ : Fin L → A) :
    absorbingSeqKernel 1 zero_le_one le_rfl x₀ = PMF.pure (fun _ ↦ none) := by
  classical
  ext x
  have h_toReal : (absorbingSeqKernel 1 zero_le_one le_rfl x₀ x).toReal =
      (PMF.pure (fun _ ↦ (none : Option A)) x).toReal := by
    rw [absorbingSeqKernel_apply]
    by_cases hx : x = fun _ ↦ none
    · subst hx
      unfold absorbingSeqProb
      have hcond : matchesUnmasked (fun _ : Fin L ↦ (none : Option A)) x₀ := by
        rw [matchesUnmasked_iff]
        intro _
        exact Or.inl rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
      have hunmask : unmaskedSet (fun _ : Fin L ↦ (none : Option A)) = ∅ := by
        ext i; simp [unmaskedSet]
      rw [hunmask]
      simp [PMF.pure_apply]
    · simp only [PMF.pure_apply, hx, ↓reduceIte, ENNReal.toReal_zero]
      unfold absorbingSeqProb
      split_ifs with hcond
      · have hne : (unmaskedSet x).card ≠ 0 := by
          intro hcard
          rw [Finset.card_eq_zero] at hcard
          apply hx
          funext i
          cases hxi : x i with
          | none => rfl
          | some a =>
            have hi : i ∈ unmaskedSet x := by simp [unmaskedSet, hxi]
            rw [hcard] at hi
            simp at hi
        simp [zero_pow hne]
      · rfl
  exact (ENNReal.toReal_eq_toReal_iff' ((absorbingSeqKernel 1 zero_le_one le_rfl x₀).apply_ne_top x)
    ((PMF.pure (fun _ ↦ (none : Option A))).apply_ne_top x)).mp h_toReal

/-- Marginal probability `p_λ(x)` of a masked sequence `x` under clean data distribution `p₀` and
masking probability `λ ∈ [0, 1]`. -/
noncomputable def maskedMarg {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    PMF (Fin L → Option A) :=
  p₀.bind (absorbingSeqKernel lam h0 h1)

theorem maskedMarg_eq_bind {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    maskedMarg p₀ lam h0 h1 = p₀.bind (absorbingSeqKernel lam h0 h1) := by
  unfold maskedMarg
  rfl

@[simp]
theorem maskedMarg_apply {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : Fin L → Option A) :
    (maskedMarg p₀ lam h0 h1 x).toReal =
      lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card *
        ∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal := by
  rw [maskedMarg, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x₀ _ ↦
      ENNReal.mul_ne_top (p₀.apply_ne_top x₀) ((absorbingSeqKernel lam h0 h1 x₀).apply_ne_top x)]
  have hterm : ∀ x₀ : Fin L → A,
      (p₀ x₀ * absorbingSeqKernel lam h0 h1 x₀ x).toReal =
      if matchesUnmasked x x₀ then
        (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card)
      else 0 := by
    intro x₀
    rw [ENNReal.toReal_mul, absorbingSeqKernel_apply, absorbingSeqProb]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
  ring

/-- At `λ = 0`, `maskedMarg` equals the pushforward of `p₀` under `embedClean`. -/
theorem maskedMarg_zero {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) :
    maskedMarg p₀ 0 le_rfl zero_le_one = PMF.map embedClean p₀ := by
  ext x
  rw [maskedMarg, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun x₀ ↦ ?_
  rw [absorbingSeqKernel_zero, PMF.pure_apply]
  simp

/-- At `λ = 1`, `maskedMarg` collapses to the all-masked state `PMF.pure (fun _ ↦ none)`. -/
theorem maskedMarg_one {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) :
    maskedMarg p₀ 1 zero_le_one le_rfl = PMF.pure (fun _ ↦ none) := by
  ext x
  rw [maskedMarg, PMF.bind_apply]
  trans ∑' x₀ : Fin L → A, p₀ x₀ * PMF.pure (fun _ : Fin L ↦ (none : Option A)) x
  · refine tsum_congr fun x₀ ↦ ?_
    rw [absorbingSeqKernel_one]
  · rw [ENNReal.tsum_mul_right, p₀.tsum_coe, one_mul]

/-- True conditional probability `p₀(x̂^i = a | x^{UM})` of token `a` at position `i` given the
unmasked subsequence `x^{UM}` of `x`. -/
noncomputable def condTokenProb {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L) (a : A) : ℝ :=
  (∑ x₀ : Fin L → A with matchesUnmasked x x₀ ∧ x₀ i = a, (p₀ x₀).toReal) /
    (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal)

theorem condTokenProb_def {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L) (a : A) :
    condTokenProb p₀ x i a =
      (∑ x₀ : Fin L → A with matchesUnmasked x x₀ ∧ x₀ i = a, (p₀ x₀).toReal) /
        (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal) := by
  unfold condTokenProb
  rfl

/-- `condTokenProb` is non-negative for all `p₀`, `x`, `i`, and `a`. -/
theorem condTokenProb_nonneg {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L) (a : A) :
    0 ≤ condTokenProb p₀ x i a := by
  unfold condTokenProb
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- When `x^{UM}` has positive probability under `p₀`, `condTokenProb p₀ x i` sums to `1` over
`A`. -/
theorem sum_condTokenProb_eq_one {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L)
    (hpos : 0 < ∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal) :
    ∑ a : A, condTokenProb p₀ x i a = 1 := by
  unfold condTokenProb
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (matchesUnmasked x))
    (t := Finset.univ) (f := fun x₀ : Fin L → A ↦ (p₀ x₀).toReal)
    (g := fun x₀ : Fin L → A ↦ x₀ i) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext x₀
  simp [and_comm]

/-- **Time-free Reparameterization Identity**:
for a masked sequence `x` with `x i = none` (`[M]`) and `x̂ = Function.update x i (some a)`,
the marginal ratio satisfies `p_λ(x̂) / p_λ(x) = ((1 - λ) / λ) * p₀(x̂^i = a | x^{UM})`. -/
theorem timeFreeReparamScore_eq {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (x : Fin L → Option A) (i : Fin L) (hi : x i = none) (a : A)
    (hx_pos : 0 < ∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal) :
    (maskedMarg p₀ lam h0.le h1.le (Function.update x i (some a))).toReal /
      (maskedMarg p₀ lam h0.le h1.le x).toReal =
      ((1 - lam) / lam) * condTokenProb p₀ x i a := by
  let xhat := Function.update x i (some a)
  have hmask_xhat : maskedSet xhat = (maskedSet x).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [xhat, maskedSet, hi]
    · simp [xhat, maskedSet, hj]
  have hunmask_xhat : unmaskedSet xhat = insert i (unmaskedSet x) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [xhat, unmaskedSet, hi]
    · simp [xhat, unmaskedSet, hj]
  have himem_mask : i ∈ maskedSet x := by simp [maskedSet, hi]
  have himem_unmask : i ∉ unmaskedSet x := by simp [unmaskedSet, hi]
  have hcard_mask : (maskedSet xhat).card + 1 = (maskedSet x).card := by
    rw [hmask_xhat, Finset.card_erase_add_one himem_mask]
  have hcard_unmask : (unmaskedSet xhat).card = (unmaskedSet x).card + 1 := by
    rw [hunmask_xhat, Finset.card_insert_of_notMem himem_unmask]
  have hsum_xhat : (∑ x₀ : Fin L → A with matchesUnmasked xhat x₀, (p₀ x₀).toReal) =
      ∑ x₀ : Fin L → A with matchesUnmasked x x₀ ∧ x₀ i = a, (p₀ x₀).toReal := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x₀
    simp [xhat, matchesUnmasked_eq_of_update x i hi a]
  rw [maskedMarg_apply p₀ h0.le h1.le xhat, maskedMarg_apply p₀ h0.le h1.le x,
    hsum_xhat, hcard_unmask, ← hcard_mask]
  unfold condTokenProb
  have h1sub : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
  have hlam : lam ≠ 0 := h0.ne'
  have hxne : (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal) ≠ 0 := hx_pos.ne'
  rw [pow_succ, pow_succ]
  field_simp

end AbsorbingKernel

end Papers.arxiv_2510_24088
