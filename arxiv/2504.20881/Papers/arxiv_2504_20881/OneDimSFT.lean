module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.Folklore
public import Papers.arxiv_2504_20881.TilingEntropy
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

import PaperLib.Dynamics.Ergodic.BilateralExtension
import TauCeti.Probability.MarkovChain.Stationary
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Metrizable.Urysohn

/-!
# One-Sided Shift Bridge, Perron–Frobenius Counting, and Theorem 5.1 (One-Sided SFTs)

This module develops the one-sided shift thermodynamic formalism and natural-extension bridge to
the `ℤ`-shift (`d = 1`), proves Perron–Frobenius word-counting bounds and Parry-measure properties
for general one-step SFTs, and formalizes Theorem 5.1 (`thm:one_sided_SFT`) of
Chazottes–Kucherenko–Quas (`arXiv:2504.20881`).

## Source correspondence

* Section 5, Theorem 5.1 (`thm:one_sided_SFT`), eqs. (`eq:def_one_sided_phi`),
  (`eq:entropy_first_return_partition`), (`eq:entropy_estimate`), (`eq:integral_estimate`), and
  eq. (`eq:def_projection`) of `arXiv:2504.20881`.

## Formalization Notes

* The final sentence of Theorem 5.1 (stating that if all transitive components of `X₀⁺` have the
  same entropy then `φ⁺` freezes on `X₀⁺`) requires `X₀⁺` to be the union of its transitive
  components (no transient transitions outside transitive components). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2504_20881

/-! ### 1. One-Sided Shift Setting, Distance, Potential, and Thermodynamic Formalism -/

section OneSidedDefs

variable {A : Type*}

/-- Canonical embedding of `ℕ` into `Fin 1 → ℤ`. -/
def natToInt1 (n : ℕ) : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
/-- Canonical embedding of `ℤ` into `Fin 1 → ℤ`. -/
def intToInt1 (k : ℤ) : Fin 1 → ℤ := fun _ ↦ k

@[simp] lemma natToInt1_apply (n : ℕ) (i : Fin 1) : natToInt1 n i = (n : ℤ) := by rfl
@[simp] lemma intToInt1_apply (k : ℤ) (i : Fin 1) : intToInt1 k i = k := by rfl
lemma intToInt1_eq_self (v : Fin 1 → ℤ) : intToInt1 (v 0) = v := by ext i; fin_cases i; rfl

/-- Natural projection `p : A^(Fin 1 → ℤ) → A^ℕ`, `p(x)_n = x_n` (eq. `eq:def_projection`). -/
def oneSidedProj (x : (Fin 1 → ℤ) → A) : ℕ → A := fun n ↦ x (natToInt1 n)

@[simp] lemma oneSidedProj_apply (x : (Fin 1 → ℤ) → A) (n : ℕ) :
    oneSidedProj x n = x (natToInt1 n) := by rfl

lemma oneSidedProj_shift_nat (k : ℕ) (x : (Fin 1 → ℤ) → A) :
    oneSidedProj (shift (natToInt1 k) x) = shift k (oneSidedProj x) :=
  funext fun n ↦ congrArg x (funext fun _ ↦ by simp [natToInt1])

lemma continuous_oneSidedProj [TopologicalSpace A] : Continuous (oneSidedProj (A := A)) :=
  continuous_pi fun n ↦ continuous_apply (natToInt1 n)

lemma measurable_oneSidedProj [MeasurableSpace A] : Measurable (oneSidedProj (A := A)) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (natToInt1 n)

/-- Length-`n` words appearing at the origin in `S ⊆ A^ℕ`. -/
def oneSidedWords (S : Set (ℕ → A)) (n : ℕ) : Set (Fin n → A) := (fun x (i : Fin n) ↦ x i.1) '' S

lemma mem_oneSidedWords {S : Set (ℕ → A)} {n : ℕ} {w : Fin n → A} :
    w ∈ oneSidedWords S n ↔ ∃ x ∈ S, ∀ i : Fin n, x i.1 = w i := by
  simp [oneSidedWords, funext_iff]

/-- Prefix cylinder `[w] = {x : ℕ → A | ∀ i : Fin n, x i = w i}`. -/
def oneSidedPrefixCylinder (n : ℕ) (w : Fin n → A) : Set (ℕ → A) :=
  {x : ℕ → A | ∀ i : Fin n, x i.1 = w i}

@[simp] lemma mem_oneSidedPrefixCylinder {n : ℕ} {w : Fin n → A} {x : ℕ → A} :
    x ∈ oneSidedPrefixCylinder n w ↔ ∀ i : Fin n, x i.1 = w i := by exact Iff.rfl

lemma isClopen_oneSidedPrefixCylinder [TopologicalSpace A] [DiscreteTopology A]
    (n : ℕ) (w : Fin n → A) : IsClopen (oneSidedPrefixCylinder n w) := by
  rw [show oneSidedPrefixCylinder n w = ⋂ i : Fin n, (fun x : ℕ → A ↦ x i.1) ⁻¹' {w i} by
    ext x; simp [oneSidedPrefixCylinder]]
  exact isClopen_iInter_of_finite fun i ↦ (isClopen_discrete {w i}).preimage (continuous_apply i.1)

lemma measurableSet_oneSidedPrefixCylinder [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (n : ℕ) (w : Fin n → A) : MeasurableSet (oneSidedPrefixCylinder n w) := by
  rw [show oneSidedPrefixCylinder n w = ⋂ i : Fin n, (fun x : ℕ → A ↦ x i.1) ⁻¹' {w i} by
    ext x; simp [oneSidedPrefixCylinder]]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) MeasurableSet.of_discrete

/-- Length-`n` prefix cylinder partition of `A^ℕ`. -/
def oneSidedPrefixPartition (A : Type*) [Fintype A] (n : ℕ) : Finset (Set (ℕ → A)) :=
  @Finset.image (Fin n → A) (Set (ℕ → A)) (Classical.decEq _)
    (oneSidedPrefixCylinder n) Finset.univ

lemma oneSidedPrefixPartition_def (A : Type*) [Fintype A] (n : ℕ) :
    oneSidedPrefixPartition A n =
      @Finset.image (Fin n → A) (Set (ℕ → A)) (Classical.decEq _)
        (oneSidedPrefixCylinder n) Finset.univ := by rfl

/-- Number of length-`n` admissible words in a one-sided subshift `X₀`. -/
def oneSidedLanguageCard [TopologicalSpace A] (X₀ : Subshift A ℕ) (n : ℕ) : ℕ :=
  Nat.card (oneSidedWords X₀.carrier n)

lemma oneSidedLanguageCard_def [TopologicalSpace A] (X₀ : Subshift A ℕ) (n : ℕ) :
    oneSidedLanguageCard X₀ n = Nat.card (oneSidedWords X₀.carrier n) := by rfl

lemma one_le_oneSidedLanguageCard [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A ℕ} (hX₀ : X₀.carrier.Nonempty) (n : ℕ) : 1 ≤ oneSidedLanguageCard X₀ n := by
  obtain ⟨x, hx⟩ := hX₀
  have : Nonempty (oneSidedWords X₀.carrier n) :=
    ⟨⟨fun i ↦ x i.1, mem_oneSidedWords.mpr ⟨x, hx, fun _ ↦ rfl⟩⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

lemma oneSidedLanguageCard_mono [Finite A] [TopologicalSpace A]
    (X₀ : Subshift A ℕ) {m n : ℕ} (hmn : m ≤ n) :
    oneSidedLanguageCard X₀ m ≤ oneSidedLanguageCard X₀ n := by
  have hfin : (oneSidedWords X₀.carrier n).Finite := Set.toFinite _
  let f : (Fin n → A) → (Fin m → A) := fun w i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
  refine (Nat.card_mono (hfin.image f) fun w hw ↦ ?_).trans (Nat.card_image_le hfin)
  obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
  exact ⟨fun i ↦ x i.1, mem_oneSidedWords.mpr ⟨x, hx, fun _ ↦ rfl⟩, funext fun i ↦ hxw i⟩

/-- Topological entropy of a one-sided subshift `X₀ ⊆ A^ℕ`. -/
def oneSidedTopEntropy [TopologicalSpace A] (X₀ : Subshift A ℕ) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (oneSidedLanguageCard X₀ n) / (n : ℝ)) '' Set.Ici 1)

lemma oneSidedTopEntropy_def [TopologicalSpace A] (X₀ : Subshift A ℕ) :
    oneSidedTopEntropy X₀ =
      sInf ((fun n : ℕ ↦ Real.log (oneSidedLanguageCard X₀ n) / (n : ℝ)) '' Set.Ici 1) := by rfl

lemma oneSidedTopEntropy_le_div [Finite A] [TopologicalSpace A]
    {X₀ : Subshift A ℕ} (hX₀ : X₀.carrier.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    oneSidedTopEntropy X₀ ≤ Real.log (oneSidedLanguageCard X₀ n) / (n : ℝ) :=
  csInf_le ⟨0, by rintro _ ⟨m, _, rfl⟩; exact div_nonneg (Real.log_nonneg (by
    exact_mod_cast one_le_oneSidedLanguageCard hX₀ m)) (Nat.cast_nonneg m)⟩ ⟨n, hn, rfl⟩

/-- First coordinate `n : ℕ` where `x` and `y` disagree. -/
def oneSidedDiffIndex (x y : ℕ → A) : ℕ := sInf {n : ℕ | x n ≠ y n}

/-- Standard ultrametric distance on `A^ℕ`: `2 ^ (-min {n : x n ≠ y n})`, and `0` if `x = y`. -/
def oneSidedDist (x y : ℕ → A) : ℝ :=
  by classical exact if x = y then 0 else (2 : ℝ) ^ (-(oneSidedDiffIndex x y : ℤ))

lemma oneSidedDist_nonneg (x y : ℕ → A) : 0 ≤ oneSidedDist x y := by
  by_cases h : x = y
  · simp [oneSidedDist, h]
  · simp only [oneSidedDist, h, ↓reduceIte]; positivity

/-- Distance from `x : ℕ → A` to a one-sided subshift `X₀`. -/
def distToOneSidedSubshift [TopologicalSpace A] (X₀ : Subshift A ℕ) (x : ℕ → A) : ℝ :=
  sInf (oneSidedDist x '' X₀.carrier)

/-- First index `k : ℕ` such that `(x 0, ..., x k)` fails to appear in `oneSidedWords X₀ (k+1)`. -/
def oneSidedBadIndex [TopologicalSpace A] (X₀ : Subshift A ℕ) (x : ℕ → A) : ℕ :=
  sInf {k : ℕ | (fun i : Fin (k + 1) ↦ x i.1) ∉ oneSidedWords X₀.carrier (k + 1)}

lemma exists_prefix_not_mem_oneSidedWords [TopologicalSpace A] {X₀ : Subshift A ℕ}
    {x : ℕ → A} (hx : x ∉ X₀.carrier) :
    ∃ k : ℕ, (fun i : Fin (k + 1) ↦ x i.1) ∉ oneSidedWords X₀.carrier (k + 1) := by
  obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.mp X₀.isClosed.isOpen_compl) x hx
  refine ⟨I.sup id, fun hmem ↦ ?_⟩
  obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hmem
  exact hsub (fun m hmI ↦ by
    rw [hyx ⟨m, Nat.lt_succ_of_le (Finset.le_sup (f := id) hmI)⟩]; exact (hu m hmI).2) hyX

lemma oneSidedBadIndex_not_mem [TopologicalSpace A] {X₀ : Subshift A ℕ} {x : ℕ → A}
    (hx : x ∉ X₀.carrier) :
    (fun i : Fin (oneSidedBadIndex X₀ x + 1) ↦ x i.1) ∉
      oneSidedWords X₀.carrier (oneSidedBadIndex X₀ x + 1) :=
  Nat.sInf_mem (s := {k : ℕ | (fun i : Fin (k + 1) ↦ x i.1) ∉ oneSidedWords X₀.carrier (k + 1)})
    (exists_prefix_not_mem_oneSidedWords hx)

lemma distToOneSidedSubshift_eq_zpow_oneSidedBadIndex [TopologicalSpace A]
    {X₀ : Subshift A ℕ} (hX₀ : X₀.carrier.Nonempty) {x : ℕ → A} (hx : x ∉ X₀.carrier) :
    distToOneSidedSubshift X₀ x = (2 : ℝ) ^ (-(oneSidedBadIndex X₀ x : ℤ)) := by
  have hbdd : BddBelow (oneSidedDist x '' X₀.carrier) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact oneSidedDist_nonneg x y⟩
  set j := oneSidedBadIndex X₀ x
  refine le_antisymm ?_ (le_csInf (hX₀.image _) ?_)
  · cases hj : j with
    | zero =>
      obtain ⟨y, hy⟩ := hX₀; refine (csInf_le hbdd ⟨y, hy, rfl⟩).trans ?_
      by_cases hxy : x = y
      · simp [oneSidedDist, hxy]
      · simp only [oneSidedDist, hxy, ↓reduceIte]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    | succ m =>
      have hm : (fun i : Fin (m + 1) ↦ x i.1) ∈ oneSidedWords X₀.carrier (m + 1) :=
        by_contra fun hnot ↦ not_le_of_gt (show m < j by omega) (Nat.sInf_le hnot)
      obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hm
      refine (csInf_le hbdd ⟨y, hyX, rfl⟩).trans ?_
      by_cases hxy : x = y
      · exact absurd (hxy ▸ hyX) hx
      · simp only [oneSidedDist, hxy, ↓reduceIte]
        have hne : {n : ℕ | x n ≠ y n}.Nonempty :=
          by_contra fun hem ↦ hxy <| funext fun k ↦ by_contra fun hk ↦ hem ⟨k, hk⟩
        have hmem : x (oneSidedDiffIndex x y) ≠ y (oneSidedDiffIndex x y) := Nat.sInf_mem hne
        have hge : m + 1 ≤ oneSidedDiffIndex x y :=
          by_contra fun hlt ↦ hmem (hyx ⟨oneSidedDiffIndex x y, by omega⟩).symm
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rintro _ ⟨y, hyX, rfl⟩
    obtain ⟨i, hne⟩ : ∃ i : Fin (j + 1), x i.1 ≠ y i.1 := by_contra fun hall ↦ by
      push Not at hall
      exact oneSidedBadIndex_not_mem hx (mem_oneSidedWords.mpr ⟨y, hyX, fun i ↦ (hall i).symm⟩)
    have hxy : x ≠ y := fun h ↦ hne (congrFun h i.1)
    simp only [oneSidedDist, hxy, ↓reduceIte]
    have hle : oneSidedDiffIndex x y ≤ i.1 := Nat.sInf_le hne
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Distance-based one-sided potential (eq. `eq:def_one_sided_phi`): `0` on `X₀`, and `-a j` when
`distToOneSidedSubshift X₀ x = 2 ^ (-j)`. -/
def oneSidedPotentialOfSeq [TopologicalSpace A] (X₀ : Subshift A ℕ)
    (a : ℕ → ℝ) (x : ℕ → A) : ℝ :=
  by classical exact if x ∈ X₀.carrier then 0 else -a (oneSidedBadIndex X₀ x)

lemma oneSidedPotentialOfSeq_eq_zero_of_mem [TopologicalSpace A] {X₀ : Subshift A ℕ}
    {a : ℕ → ℝ} {x : ℕ → A} (hx : x ∈ X₀.carrier) : oneSidedPotentialOfSeq X₀ a x = 0 := by
  simp [oneSidedPotentialOfSeq, hx]

lemma oneSidedPotentialOfSeq_of_not_mem [TopologicalSpace A] {X₀ : Subshift A ℕ}
    {a : ℕ → ℝ} {x : ℕ → A} (hx : x ∉ X₀.carrier) :
    oneSidedPotentialOfSeq X₀ a x = -a (oneSidedBadIndex X₀ x) := by
  simp [oneSidedPotentialOfSeq, hx]

lemma oneSidedPotentialOfSeq_eq_neg_of_dist [TopologicalSpace A] {X₀ : Subshift A ℕ}
    (hX₀ : X₀.carrier.Nonempty) {a : ℕ → ℝ} {x : ℕ → A} (hx : x ∉ X₀.carrier) {j : ℕ}
    (hdist : distToOneSidedSubshift X₀ x = (2 : ℝ) ^ (-(j : ℤ))) :
    oneSidedPotentialOfSeq X₀ a x = -a j := by
  rw [oneSidedPotentialOfSeq_of_not_mem hx]
  rw [distToOneSidedSubshift_eq_zpow_oneSidedBadIndex hX₀ hx] at hdist
  have hinj := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hdist
  rw [show oneSidedBadIndex X₀ x = j by omega]

lemma oneSidedPotentialOfSeq_nonpos [TopologicalSpace A] {X₀ : Subshift A ℕ}
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (x : ℕ → A) : oneSidedPotentialOfSeq X₀ a x ≤ 0 := by
  by_cases hx : x ∈ X₀.carrier
  · simp [oneSidedPotentialOfSeq_eq_zero_of_mem hx]
  · rw [oneSidedPotentialOfSeq_of_not_mem hx]; exact neg_nonpos.mpr (ha _)

lemma oneSidedPotentialOfSeq_le_neg_of_not_mem_words [TopologicalSpace A] {X₀ : Subshift A ℕ}
    {a : ℕ → ℝ} (hanti : Antitone a) {x : ℕ → A} {k : ℕ}
    (hnot : (fun i : Fin (k + 1) ↦ x i.1) ∉ oneSidedWords X₀.carrier (k + 1)) :
    oneSidedPotentialOfSeq X₀ a x ≤ -a k := by
  have hx : x ∉ X₀.carrier := fun hmem ↦ hnot (mem_oneSidedWords.mpr ⟨x, hmem, fun _ ↦ rfl⟩)
  rw [oneSidedPotentialOfSeq_of_not_mem hx]; exact neg_le_neg (hanti (Nat.sInf_le hnot))

lemma oneSidedPotentialOfSeq_smul [TopologicalSpace A] (X₀ : Subshift A ℕ)
    (a : ℕ → ℝ) (c : ℝ) (x : ℕ → A) :
    c * oneSidedPotentialOfSeq X₀ a x = oneSidedPotentialOfSeq X₀ (fun j ↦ c * a j) x := by
  by_cases hx : x ∈ X₀.carrier <;> simp [oneSidedPotentialOfSeq, hx]

lemma continuous_oneSidedPotentialOfSeq [TopologicalSpace A] [DiscreteTopology A]
    {X₀ : Subshift A ℕ} {a : ℕ → ℝ} (hanti : Antitone a) (hnonneg : ∀ j, 0 ≤ a j)
    (htend : Tendsto a atTop (𝓝 0)) : Continuous (oneSidedPotentialOfSeq X₀ a) := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine Filter.mem_of_superset ((isClopen_oneSidedPrefixCylinder (N + 1)
    (fun i ↦ x i.1)).isOpen.mem_nhds (mem_oneSidedPrefixCylinder.mpr fun _ ↦ rfl)) fun y hy ↦ ?_
  have heq : ∀ i : Fin (N + 1), y i.1 = x i.1 := mem_oneSidedPrefixCylinder.mp hy
  have hpat_eq : (fun i : Fin (N + 1) ↦ y i.1) = (fun i : Fin (N + 1) ↦ x i.1) := funext heq
  have hdiff : |oneSidedPotentialOfSeq X₀ a y - oneSidedPotentialOfSeq X₀ a x| ≤ a (N + 1) := by
    by_cases hpat : (fun i : Fin (N + 1) ↦ y i.1) ∈ oneSidedWords X₀.carrier (N + 1)
    · have hb : ∀ z : ℕ → A, (fun i : Fin (N + 1) ↦ z i.1) ∈ oneSidedWords X₀.carrier (N + 1) →
          -a (N + 1) ≤ oneSidedPotentialOfSeq X₀ a z ∧ oneSidedPotentialOfSeq X₀ a z ≤ 0 := by
        intro z hzpat; refine ⟨?_, oneSidedPotentialOfSeq_nonpos hnonneg z⟩
        by_cases hz : z ∈ X₀.carrier
        · rw [oneSidedPotentialOfSeq_eq_zero_of_mem hz]; exact neg_nonpos.mpr (hnonneg _)
        · rw [oneSidedPotentialOfSeq_of_not_mem hz]
          have hgt : N < oneSidedBadIndex X₀ z := by_contra fun hle ↦ by
            push Not at hle; obtain ⟨u, huX, huz⟩ := mem_oneSidedWords.mp hzpat
            exact oneSidedBadIndex_not_mem hz
              (mem_oneSidedWords.mpr ⟨u, huX, fun i ↦ huz ⟨i.1, by omega⟩⟩)
          exact neg_le_neg (hanti (by omega))
      have h1 := hb y hpat; have h2 := hb x (hpat_eq ▸ hpat); rw [abs_le]; constructor <;> linarith
    · have hpatx := hpat_eq ▸ hpat
      have hy0 : y ∉ X₀.carrier := fun h ↦ hpat (mem_oneSidedWords.mpr ⟨y, h, fun _ ↦ rfl⟩)
      have hx0 : x ∉ X₀.carrier := fun h ↦ hpatx (mem_oneSidedWords.mpr ⟨x, h, fun _ ↦ rfl⟩)
      have hle_y : oneSidedBadIndex X₀ y ≤ N := Nat.sInf_le hpat
      have hle_x : oneSidedBadIndex X₀ x ≤ N := Nat.sInf_le hpatx
      have hrad : oneSidedBadIndex X₀ y = oneSidedBadIndex X₀ x := le_antisymm
        (Nat.sInf_le fun hm ↦ oneSidedBadIndex_not_mem hx0 <| by
          rwa [show (fun i : Fin (oneSidedBadIndex X₀ x + 1) ↦ x i.1) =
            fun i ↦ y i.1 from funext fun i ↦ (heq ⟨i.1, by omega⟩).symm])
        (Nat.sInf_le fun hm ↦ oneSidedBadIndex_not_mem hy0 <| by
          rwa [show (fun i : Fin (oneSidedBadIndex X₀ y + 1) ↦ y i.1) =
            fun i ↦ x i.1 from funext fun i ↦ heq ⟨i.1, by omega⟩])
      rw [oneSidedPotentialOfSeq_of_not_mem hy0, oneSidedPotentialOfSeq_of_not_mem hx0,
        hrad, sub_self, abs_zero]; exact hnonneg _
  change dist (oneSidedPotentialOfSeq X₀ a y) (oneSidedPotentialOfSeq X₀ a x) < ε
  rw [Real.dist_eq]
  exact hdiff.trans_lt ((hanti (Nat.le_succ N)).trans_lt <| by
    simpa [Real.dist_eq, abs_of_nonneg (hnonneg N)] using hN N le_rfl)

/-- Shift invariance of a measure on `ℕ → A`. -/
def IsOneSidedShiftInvariant [MeasurableSpace A] (μ : Measure (ℕ → A)) : Prop :=
  MeasurePreserving (shift (A := A) (1 : ℕ)) μ μ

lemma isOneSidedShiftInvariant_def [MeasurableSpace A] (μ : Measure (ℕ → A)) :
    IsOneSidedShiftInvariant μ = MeasurePreserving (shift (A := A) (1 : ℕ)) μ μ := by rfl

/-- Set of shift-invariant Borel probability measures on `A^ℕ`. -/
def oneSidedInvariantProb (A : Type*) [MeasurableSpace A] : Set (ProbabilityMeasure (ℕ → A)) :=
  {μ | IsOneSidedShiftInvariant (μ : Measure (ℕ → A))}

/-- Set of shift-invariant Borel probability measures supported on `X₀ ⊆ A^ℕ`. -/
def oneSidedInvariantProbOn [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A ℕ) : Set (ProbabilityMeasure (ℕ → A)) :=
  {μ ∈ oneSidedInvariantProb A | (μ : Measure (ℕ → A)) X₀.carrierᶜ = 0}

/-- Measure-theoretic entropy of a shift-invariant probability measure on `A^ℕ`. -/
def oneSidedMeasureEntropy [Fintype A] [MeasurableSpace A] (μ : Measure (ℕ → A)) : ℝ :=
  sInf ((fun n : ℕ ↦ setFamilyEntropy μ (oneSidedPrefixPartition A n) / (n : ℝ)) '' Set.Ici 1)

/-- Measures of maximal entropy for a one-sided subshift `X₀ ⊆ A^ℕ`. -/
def oneSidedMME [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A ℕ) : Set (ProbabilityMeasure (ℕ → A)) :=
  {μ ∈ oneSidedInvariantProbOn X₀ |
    oneSidedMeasureEntropy (μ : Measure (ℕ → A)) = oneSidedTopEntropy X₀}

/-- Topological pressure of a one-sided potential `φp : A^ℕ → ℝ` (variational principle). -/
def oneSidedPressure [Fintype A] [MeasurableSpace A] (φp : (ℕ → A) → ℝ) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure (ℕ → A) ↦
    oneSidedMeasureEntropy (μ : Measure (ℕ → A)) +
      ∫ x, φp x ∂(μ : Measure (ℕ → A))) '' oneSidedInvariantProb A)

/-- One-sided pressure function `β ↦ P(β φp)`. -/
def oneSidedPressureFn [Fintype A] [MeasurableSpace A] (φp : (ℕ → A) → ℝ) (β : ℝ) : ℝ :=
  oneSidedPressure (fun x ↦ β * φp x)

/-- Equilibrium states `ES(φp)` of a one-sided potential `φp : A^ℕ → ℝ`. -/
def oneSidedEquilibriumStates [Fintype A] [MeasurableSpace A]
    (φp : (ℕ → A) → ℝ) : Set (ProbabilityMeasure (ℕ → A)) :=
  {μ ∈ oneSidedInvariantProb A |
    oneSidedMeasureEntropy (μ : Measure (ℕ → A)) + ∫ x, φp x ∂(μ : Measure (ℕ → A)) =
      oneSidedPressure φp}

/-- Zero-temperature accumulation points `ZTA(φp)` of a one-sided potential `φp : A^ℕ → ℝ`. -/
def oneSidedZTA [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] (φp : (ℕ → A) → ℝ) : Set (ProbabilityMeasure (ℕ → A)) :=
  {μ | ∃ (β : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure (ℕ → A)), Tendsto β atTop atTop ∧
    (∀ n, μs n ∈ oneSidedEquilibriumStates (fun x ↦ β n * φp x)) ∧ Tendsto μs atTop (𝓝 μ)}

/-- Freezing phase transition at `βc` for a one-sided potential `φp : A^ℕ → ℝ`. -/
def HasFreezingPhaseTransitionOneSided [Fintype A] [MeasurableSpace A]
    (φp : (ℕ → A) → ℝ) (βc : ℝ) : Prop :=
  (∀ β β' : ℝ, βc < β → βc < β' →
      oneSidedEquilibriumStates (fun x ↦ β * φp x) =
        oneSidedEquilibriumStates (fun x ↦ β' * φp x)) ∧
    (∀ β β' : ℝ, β < βc → βc < β' →
      oneSidedEquilibriumStates (fun x ↦ β * φp x) ≠
        oneSidedEquilibriumStates (fun x ↦ β' * φp x))

/-- `X₀` is the smallest one-sided subshift containing the supports of all measures in `S`. -/
def IsSmallestOneSidedSubshiftContainingSupports [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A ℕ) (S : Set (ProbabilityMeasure (ℕ → A))) : Prop :=
  (∀ μ ∈ S, (μ : Measure (ℕ → A)) X₀.carrierᶜ = 0) ∧
    ∀ Y : Subshift A ℕ,
      (∀ μ ∈ S, (μ : Measure (ℕ → A)) Y.carrierᶜ = 0) → X₀.carrier ⊆ Y.carrier

lemma isSmallestOneSidedSubshiftContainingSupports_of_forall_prefix_pos
    [TopologicalSpace A] [MeasurableSpace A] {X₀ : Subshift A ℕ}
    {S : Set (ProbabilityMeasure (ℕ → A))}
    (hsupp : ∀ μ ∈ S, (μ : Measure (ℕ → A)) X₀.carrierᶜ = 0)
    (hpos : ∀ (n : ℕ) (w : Fin n → A),
      (oneSidedPrefixCylinder n w ∩ X₀.carrier).Nonempty →
      ∃ μ ∈ S, 0 < (μ : Measure (ℕ → A)) (oneSidedPrefixCylinder n w)) :
    IsSmallestOneSidedSubshiftContainingSupports X₀ S := by
  refine ⟨hsupp, fun Y hY x hxX ↦ by_contra fun hxY ↦ ?_⟩
  obtain ⟨k, hnot⟩ := exists_prefix_not_mem_oneSidedWords hxY
  let w : Fin (k + 1) → A := fun i ↦ x i.1
  obtain ⟨μ, hμS, hμpos⟩ := hpos (k + 1) w ⟨x, mem_oneSidedPrefixCylinder.mpr fun _ ↦ rfl, hxX⟩
  have hsub : oneSidedPrefixCylinder (k + 1) w ⊆ Y.carrierᶜ := fun z hz hzy ↦
    hnot (mem_oneSidedWords.mpr ⟨z, hzy, fun i ↦ mem_oneSidedPrefixCylinder.mp hz i⟩)
  exact hμpos.ne' (measure_mono_null hsub (hY μ hμS))

/-- One-sided potential `φp` freezes on `X₀` at `βc`. -/
def FreezesOnAtOneSided [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] (X₀ : Subshift A ℕ) (φp : (ℕ → A) → ℝ) (βc : ℝ) : Prop :=
  HasFreezingPhaseTransitionOneSided φp βc ∧
    IsSmallestOneSidedSubshiftContainingSupports X₀ (oneSidedZTA φp)

/-- One-sided potential `φp` freezes on `X₀` at some parameter `βc`. -/
def FreezesOnOneSided [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] (X₀ : Subshift A ℕ) (φp : (ℕ → A) → ℝ) : Prop :=
  ∃ βc : ℝ, FreezesOnAtOneSided X₀ φp βc

lemma isSmallestOneSidedSubshiftContainingSupports_iff [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A ℕ} {S : Set (ProbabilityMeasure (ℕ → A))} :
    IsSmallestOneSidedSubshiftContainingSupports X₀ S ↔
      (∀ μ ∈ S, (μ : Measure (ℕ → A)) X₀.carrierᶜ = 0) ∧
        ∀ Y : Subshift A ℕ,
          (∀ μ ∈ S, (μ : Measure (ℕ → A)) Y.carrierᶜ = 0) → X₀.carrier ⊆ Y.carrier := by
  exact Iff.rfl

lemma freezesOnAtOneSided_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] {X₀ : Subshift A ℕ} {φp : (ℕ → A) → ℝ} {βc : ℝ} :
    FreezesOnAtOneSided X₀ φp βc ↔
      HasFreezingPhaseTransitionOneSided φp βc ∧
        IsSmallestOneSidedSubshiftContainingSupports X₀ (oneSidedZTA φp) := by
  exact Iff.rfl

lemma freezesOnOneSided_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] {X₀ : Subshift A ℕ} {φp : (ℕ → A) → ℝ} :
    FreezesOnOneSided X₀ φp ↔ ∃ βc : ℝ, FreezesOnAtOneSided X₀ φp βc := by
  exact Iff.rfl

lemma mem_oneSidedInvariantProb_iff [MeasurableSpace A] {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ oneSidedInvariantProb A ↔ IsOneSidedShiftInvariant (μ : Measure (ℕ → A)) := by exact Iff.rfl

lemma mem_oneSidedInvariantProbOn_iff [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A ℕ} {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ oneSidedInvariantProbOn X₀ ↔
      μ ∈ oneSidedInvariantProb A ∧ (μ : Measure (ℕ → A)) X₀.carrierᶜ = 0 := by exact Iff.rfl

lemma mem_oneSidedMME_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A ℕ} {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ oneSidedMME X₀ ↔
      μ ∈ oneSidedInvariantProbOn X₀ ∧
        oneSidedMeasureEntropy (μ : Measure (ℕ → A)) = oneSidedTopEntropy X₀ := by exact Iff.rfl

lemma mem_oneSidedEquilibriumStates_iff [Fintype A] [MeasurableSpace A]
    {φp : (ℕ → A) → ℝ} {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ oneSidedEquilibriumStates φp ↔
      μ ∈ oneSidedInvariantProb A ∧
        oneSidedMeasureEntropy (μ : Measure (ℕ → A)) + ∫ x, φp x ∂(μ : Measure (ℕ → A)) =
          oneSidedPressure φp := by exact Iff.rfl

lemma mem_oneSidedZTA_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace (ℕ → A)] {φp : (ℕ → A) → ℝ} {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ oneSidedZTA φp ↔
      ∃ (β : ℕ → ℝ) (μs : ℕ → ProbabilityMeasure (ℕ → A)), Tendsto β atTop atTop ∧
        (∀ n, μs n ∈ oneSidedEquilibriumStates (fun x ↦ β n * φp x)) ∧
        Tendsto μs atTop (𝓝 μ) := by exact Iff.rfl

lemma hasFreezingPhaseTransitionOneSided_iff [Fintype A] [MeasurableSpace A]
    {φp : (ℕ → A) → ℝ} {βc : ℝ} :
    HasFreezingPhaseTransitionOneSided φp βc ↔
      (∀ β β' : ℝ, βc < β → βc < β' →
        oneSidedEquilibriumStates (fun x ↦ β * φp x) =
          oneSidedEquilibriumStates (fun x ↦ β' * φp x)) ∧
      (∀ β β' : ℝ, β < βc → βc < β' →
        oneSidedEquilibriumStates (fun x ↦ β * φp x) ≠
          oneSidedEquilibriumStates (fun x ↦ β' * φp x)) := by exact Iff.rfl

end OneSidedDefs

/-! ### 2. Natural Extension Bridge Between `ℕ → A` and `(Fin 1 → ℤ) → A` -/

section NaturalExtensionBridge

variable {A : Type*}

/-- The two-sided subshift `X₀ ⊆ A^(Fin 1 → ℤ)` generated by the language of `X0p ⊆ A^ℕ`. -/
def twoSidedOfOneSidedSubshift [TopologicalSpace A] (X0p : Subshift A ℕ) :
    Subshift A (Fin 1 → ℤ) where
  carrier := {x : (Fin 1 → ℤ) → A | ∀ k : ℤ, oneSidedProj (shift (intToInt1 k) x) ∈ X0p.carrier}
  isClosed := by
    rw [show {x : (Fin 1 → ℤ) → A | ∀ k : ℤ,
        oneSidedProj (shift (intToInt1 k) x) ∈ X0p.carrier} =
        ⋂ k : ℤ, (oneSidedProj ∘ shift (intToInt1 k)) ⁻¹' X0p.carrier by ext x; simp]
    exact isClosed_iInter fun k ↦ X0p.isClosed.preimage
      (continuous_oneSidedProj.comp (continuous_zdShift (intToInt1 k)))
  mapsTo v x hx k := by
    rw [show shift (intToInt1 k) (shift v x) = shift (intToInt1 (v 0 + k)) x from funext fun u ↦ by
      simp only [shift_apply]; congr 1; ext i; fin_cases i; simp [intToInt1]; ring]
    exact hx (v 0 + k)

lemma mem_twoSidedOfOneSidedSubshift_iff [TopologicalSpace A] {X0p : Subshift A ℕ}
    {x : (Fin 1 → ℤ) → A} :
    x ∈ (twoSidedOfOneSidedSubshift X0p).carrier ↔
      ∀ k : ℤ, oneSidedProj (shift (intToInt1 k) x) ∈ X0p.carrier := by exact Iff.rfl

lemma oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift [TopologicalSpace A]
    {X0p : Subshift A ℕ} {x : (Fin 1 → ℤ) → A}
    (hx : x ∈ (twoSidedOfOneSidedSubshift X0p).carrier) : oneSidedProj x ∈ X0p.carrier := by
  simpa [show intToInt1 0 = (0 : Fin 1 → ℤ) from rfl, shift_zero] using hx 0

lemma twoSidedOfOneSidedSubshift_ne_univ [TopologicalSpace A] {X0p : Subshift A ℕ}
    (hproper : X0p.carrier ≠ Set.univ) :
    (twoSidedOfOneSidedSubshift X0p).carrier ≠ Set.univ := fun hall ↦ hproper <| by
  ext y; simp only [Set.mem_univ, iff_true]
  have h := oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift
    (hall.symm ▸ Set.mem_univ (fun v : Fin 1 → ℤ ↦ y (v 0).toNat))
  rwa [show oneSidedProj (fun v : Fin 1 → ℤ ↦ y (v 0).toNat) = y from
    funext fun n ↦ by simp [oneSidedProj, natToInt1]] at h

private lemma exists_twoSided_subseq_limit [Finite A] [TopologicalSpace A]
    {X0p : Subshift A ℕ} (z : ℕ → ℕ → A) (hz : ∀ m, z m ∈ X0p.carrier) :
    ∃ x ∈ (twoSidedOfOneSidedSubshift X0p).carrier, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun r ↦ shift (φ r) (z (φ r))) atTop (𝓝 (oneSidedProj x)) := by
  let seq : ℕ → (Fin 1 → ℤ) → A := fun m v ↦ z m (v 0 + (m : ℤ)).toNat
  obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun m : ℕ ↦ Set.mem_univ (seq m))
  refine ⟨x, fun k ↦ X0p.isClosed.mem_of_tendsto
    ((continuous_oneSidedProj.comp (continuous_zdShift (intToInt1 k))).continuousAt.tendsto.comp
      hφ_lim) ?_, φ, hφ_mono, ?_⟩
  · filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop k.natAbs] with r hr
    change oneSidedProj (shift (intToInt1 k) (seq (φ r))) ∈ X0p.carrier
    rw [show oneSidedProj (shift (intToInt1 k) (seq (φ r))) =
        shift (k + (φ r : ℤ)).toNat (z (φ r)) from funext fun n ↦ by
          simp only [oneSidedProj_apply, shift_apply, seq, intToInt1_apply, natToInt1_apply,
            Pi.add_apply]; congr 1; omega]
    exact X0p.mapsTo _ (hz (φ r))
  · have hcomp : (fun r ↦ shift (φ r) (z (φ r))) = oneSidedProj ∘ seq ∘ φ := funext fun r ↦
      funext fun n ↦ by simp [seq, oneSidedProj, natToInt1, shift_apply]; congr 1; omega
    rw [hcomp]; exact continuous_oneSidedProj.continuousAt.tendsto.comp hφ_lim

lemma twoSidedOfOneSidedSubshift_nonempty [Finite A] [TopologicalSpace A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    (twoSidedOfOneSidedSubshift X0p).carrier.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  obtain ⟨x, hx, _⟩ := exists_twoSided_subseq_limit (fun _ ↦ x₀) (fun _ ↦ hx₀)
  exact ⟨x, hx⟩

/-- Pushforward of a two-sided probability measure to a one-sided probability measure. -/
def oneSidedProjProb [MeasurableSpace A] (μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)) :
    ProbabilityMeasure (ℕ → A) := μ.map oneSidedProj

@[simp] lemma coe_oneSidedProjProb [MeasurableSpace A]
    (μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)) :
    (oneSidedProjProb μ : Measure (ℕ → A)) = (μ : Measure ((Fin 1 → ℤ) → A)).map oneSidedProj := by
  rfl

private lemma measurable_oneSidedShift [MeasurableSpace A] :
    Measurable (shift (A := A) (1 : ℕ)) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (1 + n)

lemma oneSidedProjProb_mem_oneSidedInvariantProb [MeasurableSpace A]
    {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A 1) :
    oneSidedProjProb μ ∈ oneSidedInvariantProb A := by
  have h1 := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ)) (natToInt1 1)
  refine ⟨measurable_oneSidedShift, ?_⟩
  rw [coe_oneSidedProjProb, Measure.map_map measurable_oneSidedShift measurable_oneSidedProj,
    show shift (1 : ℕ) ∘ oneSidedProj = oneSidedProj ∘ shift (natToInt1 1) from
      funext fun x ↦ (oneSidedProj_shift_nat 1 x).symm,
    ← Measure.map_map measurable_oneSidedProj h1.measurable, h1.map_eq]

private lemma eq_of_isZdShiftInvariant_map_oneSidedProj [MeasurableSpace A]
    {μ₁ μ₂ : Measure ((Fin 1 → ℤ) → A)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsZdShiftInvariant μ₁) (h₂ : IsZdShiftInvariant μ₂)
    (heq : μ₁.map oneSidedProj = μ₂.map oneSidedProj) : μ₁ = μ₂ := by
  refine MeasureTheory.ext_of_generate_finite
    (MeasureTheory.measurableCylinders fun _ : Fin 1 → ℤ ↦ A)
    (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : Fin 1 → ℤ ↦ A)).symm
    MeasureTheory.isPiSystem_measurableCylinders (fun s hs ↦ ?_) (by simp)
  obtain ⟨Λ, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
  let m : ℕ := Λ.sup fun v ↦ (v 0).natAbs
  let f : (ℕ → A) → (Λ → A) := fun y v ↦ y (v.1 0 + (m : ℤ)).toNat
  have hf_meas : Measurable f := Measurable.of_eval fun v ↦ measurable_pi_apply _
  have hpre : shift (intToInt1 (m : ℤ)) ⁻¹' MeasureTheory.cylinder Λ S =
      oneSidedProj ⁻¹' (f ⁻¹' S) := by
    ext x; simp only [Set.mem_preimage, MeasureTheory.mem_cylinder, f, oneSidedProj]
    rw [show Λ.restrict (shift (intToInt1 (m : ℤ)) x) =
        fun v : Λ ↦ x (natToInt1 (v.1 0 + (m : ℤ)).toNat) from funext fun v ↦ by
      have hle : (v.1 0).natAbs ≤ m := Finset.le_sup (f := fun w : Fin 1 → ℤ ↦ (w 0).natAbs) v.2
      simp only [Finset.restrict, shift_apply]; congr 1; ext i; fin_cases i
      simp [natToInt1, intToInt1]; omega]
  have hcyl_m := MeasurableSet.cylinder (α := fun _ : Fin 1 → ℤ ↦ A) Λ hS
  rw [← ((isZdShiftInvariant_iff.mp h₁) (intToInt1 m)).measure_preimage hcyl_m.nullMeasurableSet,
    ← ((isZdShiftInvariant_iff.mp h₂) (intToInt1 m)).measure_preimage hcyl_m.nullMeasurableSet,
    hpre, ← Measure.map_apply measurable_oneSidedProj (hf_meas hS),
    ← Measure.map_apply measurable_oneSidedProj (hf_meas hS), heq]

private lemma exists_lift_oneSidedInvariantProb [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μp : ProbabilityMeasure (ℕ → A)} (hμp : μp ∈ oneSidedInvariantProb A) :
    ∃ μ ∈ zdInvariantProb A 1, oneSidedProjProb μ = μp := by
  have hT : MeasurePreserving (shift (A := A) (1 : ℕ)) (μp : Measure (ℕ → A))
      (μp : Measure (ℕ → A)) := mem_oneSidedInvariantProb_iff.mp hμp
  let ν : Measure (BilateralExtension (shift (A := A) (1 : ℕ))) := bilateralExtensionMeasure hT
  let liftMap : BilateralExtension (shift (A := A) (1 : ℕ)) → (Fin 1 → ℤ) → A :=
    fun z v ↦ (z.1 (v 0)) 0
  have hlift_meas : Measurable liftMap := Measurable.of_eval fun v ↦
    (measurable_pi_apply 0).comp (measurable_bilateralProj (shift (A := A) (1 : ℕ)) (v 0))
  have hmp1 : MeasurePreserving (shift (A := A) (intToInt1 1)) (ν.map liftMap) (ν.map liftMap) := by
    refine ⟨measurable_zdShift _, ?_⟩
    rw [Measure.map_map (measurable_zdShift _) hlift_meas,
      show shift (intToInt1 1) ∘ liftMap = liftMap ∘ bilateralShift (shift (A := A) (1 : ℕ)) from
        funext fun z ↦ funext fun v ↦ by
          simp [liftMap, bilateralShift_apply_val, shift_apply, add_comm],
      ← Measure.map_map hlift_meas (measurable_bilateralShift _),
      (measurePreserving_bilateralShift hT).map_eq]
  have hmp_neg1 : MeasurePreserving (shift (A := A) (intToInt1 (-1))) (ν.map liftMap)
      (ν.map liftMap) := by
    refine ⟨measurable_zdShift _, ?_⟩
    rw [Measure.map_map (measurable_zdShift _) hlift_meas,
      show shift (intToInt1 (-1)) ∘ liftMap = liftMap ∘ bilateralShiftInv (shift (A := A) (1 : ℕ))
        from funext fun z ↦ funext fun v ↦ by
          simp [liftMap, bilateralShiftInv_apply_val, shift_apply, sub_eq_add_neg, add_comm],
      ← Measure.map_map hlift_meas (measurable_bilateralShiftInv _),
      (measurePreserving_bilateralShiftInv hT).map_eq]
  have hinv : IsZdShiftInvariant (ν.map liftMap) := by
    rw [isZdShiftInvariant_iff]; intro v; rw [← intToInt1_eq_self v]
    refine Int.induction_on (v 0) ?_ (fun k ih ↦ ?_) (fun k ih ↦ ?_)
    · simpa [show shift (A := A) (intToInt1 0) = id from funext fun x ↦ shift_zero x] using
        MeasurePreserving.id (ν.map liftMap)
    · rw [show shift (A := A) (intToInt1 ((k : ℤ) + 1)) = shift (intToInt1 1) ∘ shift (intToInt1 k)
        from funext fun x ↦ funext fun w ↦ by
          simp only [Function.comp_apply, shift_apply]; congr 1; ext i; fin_cases i
          simp [intToInt1]; ring]
      exact hmp1.comp ih
    · rw [show shift (A := A) (intToInt1 (-(k : ℤ) - 1)) =
          shift (intToInt1 (-1)) ∘ shift (intToInt1 (-(k : ℤ))) from funext fun x ↦ funext fun w ↦
            by simp only [Function.comp_apply, shift_apply]; congr 1; ext i; fin_cases i
               simp [intToInt1]; ring]
      exact hmp_neg1.comp ih
  have hprob : IsProbabilityMeasure (ν.map liftMap) :=
    ⟨by rw [Measure.map_apply hlift_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨⟨ν.map liftMap, hprob⟩, mem_zdInvariantProb_iff.mpr hinv,
    ProbabilityMeasure.toMeasure_injective ?_⟩
  change (ν.map liftMap).map oneSidedProj = (μp : Measure (ℕ → A))
  rw [Measure.map_map measurable_oneSidedProj hlift_meas]
  have hcomp : oneSidedProj ∘ liftMap = bilateralProj (shift (A := A) (1 : ℕ)) 0 :=
    funext fun z ↦ funext fun n ↦ by
      have hsh : ∀ (m : ℕ) (y : ℕ → A), ((shift (A := A) (1 : ℕ))^[m] y) 0 = y m := fun m ↦ by
        induction m with
        | zero => intro y; rfl
        | succ m ih => intro y; rw [Function.iterate_succ_apply, ih, shift_apply, add_comm]
      simpa [oneSidedProj, liftMap, bilateralProj_apply, natToInt1, zero_add] using
        ((hsh n (z.1 0)).symm.trans (congrFun (bilateralExtension_iterate_val z 0 n) 0)).symm
  rw [hcomp, (measurePreserving_bilateralProj hT 0).map_eq]

/-- `oneSidedProjProb` restricts to a bijection between two-sided and one-sided shift-invariant
probability measures. -/
theorem bijOn_oneSidedProjProb [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    Set.BijOn (oneSidedProjProb (A := A)) (zdInvariantProb A 1) (oneSidedInvariantProb A) :=
  ⟨fun _ hμ ↦ oneSidedProjProb_mem_oneSidedInvariantProb hμ,
   fun _ h₁ _ h₂ heq ↦ ProbabilityMeasure.toMeasure_injective <|
     eq_of_isZdShiftInvariant_map_oneSidedProj (mem_zdInvariantProb_iff.mp h₁)
       (mem_zdInvariantProb_iff.mp h₂) (congrArg ProbabilityMeasure.toMeasure heq),
   fun _ hμp ↦ exists_lift_oneSidedInvariantProb hμp⟩

lemma oneSidedProjProb_mem_oneSidedInvariantProbOn_iff [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace (ℕ → A)]
    {X0p : Subshift A ℕ} {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)}
    (hμ : μ ∈ zdInvariantProb A 1) :
    oneSidedProjProb μ ∈ oneSidedInvariantProbOn X0p ↔
      μ ∈ zdInvariantProbOn (twoSidedOfOneSidedSubshift X0p) := by
  have hcompl : (twoSidedOfOneSidedSubshift X0p).carrierᶜ =
      ⋃ k : ℤ, shift (intToInt1 k) ⁻¹' (oneSidedProj ⁻¹' X0p.carrierᶜ) := by
    ext x
    simp only [Set.mem_compl_iff, mem_twoSidedOfOneSidedSubshift_iff, Set.mem_iUnion,
      Set.mem_preimage, not_forall]
  have hmeas : MeasurableSet X0p.carrierᶜ := X0p.isClosed.measurableSet.compl
  rw [mem_oneSidedInvariantProbOn_iff, mem_zdInvariantProbOn_iff]
  simp only [hμ, oneSidedProjProb_mem_oneSidedInvariantProb hμ, true_and, coe_oneSidedProjProb,
    Measure.map_apply measurable_oneSidedProj hmeas, hcompl, measure_iUnion_null_iff]
  refine ⟨fun h0 k ↦ ?_, fun h0 ↦ by
    simpa [show shift (A := A) (intToInt1 0) = id from funext fun x ↦ shift_zero x] using h0 0⟩
  rw [((isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ))
    (intToInt1 k)).measure_preimage (measurable_oneSidedProj hmeas).nullMeasurableSet, h0]

private def ergBoxOneEquiv (n : ℕ) : ergBox 1 n ≃ Fin n where
  toFun v := ⟨(v.1 0).toNat, by have := (mem_ergBox.mp v.2) 0; omega⟩
  invFun i := ⟨natToInt1 i.1, mem_ergBox.mpr fun j ↦ by fin_cases j; simp [natToInt1]⟩
  left_inv v := by
    apply Subtype.ext; ext j; fin_cases j; have := (mem_ergBox.mp v.2) 0; simp [natToInt1]; omega
  right_inv i := by ext; simp [natToInt1]

lemma setFamilyEntropy_oneSidedPrefixPartition [Fintype A] [Nonempty A] [MeasurableSpace A]
    (μ : Measure (ℕ → A)) (n : ℕ) :
    setFamilyEntropy μ (oneSidedPrefixPartition A n) =
      ∑ w : Fin n → A, Real.negMulLog (μ.real (oneSidedPrefixCylinder n w)) := by
  classical
  have hinj : Function.Injective (oneSidedPrefixCylinder (A := A) n) :=
    fun w₁ w₂ heq ↦ funext fun i ↦ by
      let x : ℕ → A := fun k ↦ if hk : k < n then w₁ ⟨k, hk⟩ else Classical.arbitrary A
      have hx₂ : x ∈ oneSidedPrefixCylinder n w₂ := heq ▸ fun j ↦ by simp [x, j.2]
      simpa [x, i.2] using hx₂ i
  rw [setFamilyEntropy_def, oneSidedPrefixPartition]
  convert Finset.sum_image (f := fun C ↦ Real.negMulLog (μ.real C))
    (g := oneSidedPrefixCylinder n) (fun _ _ _ _ h ↦ hinj h)

lemma setFamilyEntropy_map_oneSidedProj [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (μ : Measure ((Fin 1 → ℤ) → A)) (n : ℕ) :
    setFamilyEntropy (μ.map oneSidedProj) (oneSidedPrefixPartition A n) =
      setFamilyEntropy μ (boxPartition A 1 (ergBox 1 n)) := by
  rw [setFamilyEntropy_oneSidedPrefixPartition, setFamilyEntropy_boxPartition]
  let e : (ergBox 1 n → A) ≃ (Fin n → A) := Equiv.arrowCongr (ergBoxOneEquiv n) (Equiv.refl A)
  refine (Fintype.sum_equiv e _ _ fun w ↦ ?_).symm; congr 1
  rw [measureReal_def, measureReal_def,
    Measure.map_apply measurable_oneSidedProj (measurableSet_oneSidedPrefixCylinder n (e w))]
  congr 2; ext x
  simp only [Set.mem_preimage, mem_oneSidedPrefixCylinder, mem_boxCylinder, e, Equiv.arrowCongr,
    Equiv.coe_fn_mk]
  refine ⟨fun hx i ↦ ?_, fun hx v ↦ ?_⟩
  · simpa [oneSidedProj, ergBoxOneEquiv, natToInt1] using hx ((ergBoxOneEquiv n).symm i)
  · have hv0 := (mem_ergBox.mp v.2) 0
    have hv_eq : natToInt1 (v.1 0).toNat = v.1 := by ext j; fin_cases j; simp [natToInt1]; omega
    simpa [oneSidedProj, ergBoxOneEquiv, hv_eq] using hx (ergBoxOneEquiv n v)

lemma oneSidedMeasureEntropy_map_oneSidedProj [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (μ : Measure ((Fin 1 → ℤ) → A)) :
    oneSidedMeasureEntropy (μ.map oneSidedProj) = zdMeasureEntropy μ := by
  rw [oneSidedMeasureEntropy, zdMeasureEntropy_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_Ici]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ by
    rw [pow_one, setFamilyEntropy_map_oneSidedProj]

lemma oneSidedLanguageCard_ge_zdLanguageCard [Finite A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (n : ℕ) :
    zdLanguageCard (twoSidedOfOneSidedSubshift X0p) n ≤ oneSidedLanguageCard X0p n := by
  let e : (ergBox 1 n → A) ≃ (Fin n → A) := Equiv.arrowCongr (ergBoxOneEquiv n) (Equiv.refl A)
  rw [zdLanguageCard_def, oneSidedLanguageCard, ← Nat.card_image_of_injective e.injective]
  refine Nat.card_mono (Set.toFinite _) ?_
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨x, hx, hxw⟩ := mem_zdBoxPatterns.mp hw
  refine mem_oneSidedWords.mpr ⟨oneSidedProj x,
    oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift hx, fun i ↦ ?_⟩
  simpa [e, Equiv.arrowCongr, ergBoxOneEquiv, oneSidedProj, natToInt1] using
    hxw ((ergBoxOneEquiv n).symm i)

/-- Exact topological entropy identity `h_top(twoSidedOfOneSidedSubshift X0p) = h_top(X0p)` for
every nonempty one-sided subshift `X0p`. -/
theorem zdTopEntropy_twoSidedOfOneSidedSubshift [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    zdTopEntropy (twoSidedOfOneSidedSubshift X0p) = oneSidedTopEntropy X0p := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hX₀_2 := twoSidedOfOneSidedSubshift_nonempty hX₀
  refine le_antisymm (le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    have h1 := zdTopEntropy_le_div hX₀_2 hn; rw [pow_one] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀_2 n))
        (by exact_mod_cast oneSidedLanguageCard_ge_zdLanguageCard X0p n)) (Nat.cast_nonneg n))
  · rw [zdTopEntropy_def]; refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩; dsimp only; rw [pow_one]; set X₀ := twoSidedOfOneSidedSubshift X0p
    have hk1 : 1 ≤ k := hk
    let W0 : Set (Fin k → A) := oneSidedWords (oneSidedProj '' X₀.carrier) k
    let U : Set (ℕ → A) := ⋃ w ∈ W0, oneSidedPrefixCylinder k w
    have hU_open : IsOpen U := isOpen_biUnion fun w _ ↦ (isClopen_oneSidedPrefixCylinder k w).isOpen
    have hM_ex : ∃ M : ℕ, ∀ x ∈ X0p.carrier, shift M x ∈ U := by
      by_contra hno; push Not at hno; choose z hzX hznot using hno
      obtain ⟨x, hx, φ, _, hlim⟩ := exists_twoSided_subseq_limit z hzX
      have hnot : oneSidedProj x ∉ U :=
        hU_open.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun r ↦ hznot (φ r))
      exact hnot (Set.mem_biUnion (mem_oneSidedWords.mpr ⟨_, ⟨x, hx, rfl⟩, fun _ ↦ rfl⟩)
        (mem_oneSidedPrefixCylinder.mpr fun _ ↦ rfl))
    obtain ⟨M, hMU⟩ := hM_ex
    have hW0_card : Nat.card W0 ≤ zdLanguageCard X₀ k := by
      let e : (ergBox 1 k → A) ≃ (Fin k → A) := Equiv.arrowCongr (ergBoxOneEquiv k) (Equiv.refl A)
      rw [zdLanguageCard_def, ← Nat.card_image_of_injective e.injective]
      refine Nat.card_mono (Set.toFinite _) fun w hw ↦ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, hxw⟩ := mem_oneSidedWords.mp hw
      refine ⟨fun v ↦ x v.1, mem_zdBoxPatterns.mpr ⟨x, hx, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
      simpa [e, Equiv.arrowCongr, ergBoxOneEquiv, oneSidedProj, natToInt1] using hxw i
    have hword_card : ∀ q : ℕ,
        oneSidedLanguageCard X0p (M + q * k) ≤ Fintype.card A ^ M * zdLanguageCard X₀ k ^ q := by
      intro q; induction q with
      | zero =>
        rw [zero_mul, add_zero, pow_zero, mul_one, oneSidedLanguageCard]
        calc Nat.card (oneSidedWords X0p.carrier M) ≤ Nat.card (Set.univ : Set (Fin M → A)) :=
              Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
          _ = Fintype.card A ^ M := by simp
      | succ q ih =>
        let f : (Fin (M + (q + 1) * k) → A) → (Fin (M + q * k) → A) × (Fin k → A) := fun w ↦
          (fun i ↦ w ⟨i.1, by nlinarith [i.2]⟩, fun j ↦ w ⟨M + q * k + j.1, by nlinarith [j.2]⟩)
        have hinj : Function.Injective f := fun w₁ w₂ heq ↦ funext fun ⟨n, hn⟩ ↦ by
          by_cases hlt : n < M + q * k
          · exact congrFun (congrArg Prod.fst heq) ⟨n, hlt⟩
          · have hj : n - (M + q * k) < k := by rw [add_mul, one_mul, ← add_assoc] at hn; omega
            simpa [f, Nat.add_sub_of_le (not_lt.mp hlt)] using
              congrFun (congrArg Prod.snd heq) ⟨n - (M + q * k), hj⟩
        have hsub : f '' oneSidedWords X0p.carrier (M + (q + 1) * k) ⊆
            oneSidedWords X0p.carrier (M + q * k) ×ˢ W0 := by
          rintro _ ⟨w, hw, rfl⟩; obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
          refine ⟨mem_oneSidedWords.mpr ⟨x, hx, fun i ↦ hxw ⟨i.1, by nlinarith [i.2]⟩⟩, ?_⟩
          have hmemU := hMU (shift (q * k) x) (X0p.mapsTo _ hx)
          simp only [U, Set.mem_iUnion, exists_prop] at hmemU
          obtain ⟨w', hw', hcyl⟩ := hmemU
          rwa [show (f w).2 = w' from funext fun j ↦ by
              dsimp only [f]; rw [← hxw _]
              simpa [shift_apply, add_assoc, add_comm, add_left_comm] using
                mem_oneSidedPrefixCylinder.mp hcyl j]
        calc oneSidedLanguageCard X0p (M + (q + 1) * k)
            = Nat.card (f '' oneSidedWords X0p.carrier (M + (q + 1) * k)) :=
              (Nat.card_image_of_injective hinj _).symm
          _ ≤ Nat.card (oneSidedWords X0p.carrier (M + q * k) ×ˢ W0) :=
              Nat.card_mono (Set.toFinite _) hsub
          _ = oneSidedLanguageCard X0p (M + q * k) * Nat.card W0 := by
              rw [oneSidedLanguageCard, ← Nat.card_prod]
              exact Nat.card_congr (Equiv.Set.prod _ _)
          _ ≤ (Fintype.card A ^ M * zdLanguageCard X₀ k ^ q) * zdLanguageCard X₀ k :=
              Nat.mul_le_mul ih hW0_card
          _ = Fintype.card A ^ M * zdLanguageCard X₀ k ^ (q + 1) := by ring
    have hApos : (0 : ℝ) < Fintype.card A := by
      obtain ⟨x⟩ := hX₀; have : Nonempty A := ⟨x 0⟩; exact Nat.cast_pos.mpr Fintype.card_pos
    have hLpos : (0 : ℝ) < zdLanguageCard X₀ k := Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀_2 k)
    have hbound_q : ∀ q : ℕ, 1 ≤ q → oneSidedTopEntropy X0p ≤ ((M : ℝ) * Real.log (Fintype.card A) +
        (q : ℝ) * Real.log (zdLanguageCard X₀ k)) / ((M + q * k : ℕ) : ℝ) := fun q hq ↦ by
      refine (oneSidedTopEntropy_le_div hX₀ (by nlinarith)).trans (div_le_div_of_nonneg_right ?_
        (Nat.cast_nonneg _))
      calc Real.log (oneSidedLanguageCard X0p (M + q * k))
          ≤ Real.log ((Fintype.card A ^ M * zdLanguageCard X₀ k ^ q : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ _))
              (by exact_mod_cast hword_card q)
        _ = (M : ℝ) * Real.log (Fintype.card A) + (q : ℝ) * Real.log (zdLanguageCard X₀ k) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
              Real.log_mul (pow_pos hApos M).ne' (pow_pos hLpos q).ne', Real.log_pow, Real.log_pow]
    have hq0 : Tendsto (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim := ((hq0.const_mul ((M : ℝ) * Real.log (Fintype.card A))).add
      (tendsto_const_nhds (x := Real.log (zdLanguageCard X₀ k)))).div
      ((hq0.const_mul (M : ℝ)).add (tendsto_const_nhds (x := (k : ℝ))))
      (by simpa using (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0))
    simp only [mul_zero, zero_add] at hlim
    refine ge_of_tendsto (hlim.congr' ?_) (eventually_atTop.mpr ⟨1, hbound_q⟩)
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hqn : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((M : ℝ) + (q : ℝ) * (k : ℝ)) ≠ 0 := by positivity
    push_cast; simp only [Pi.div_apply]; field_simp [hqn, hden]

section PressureAndFreezingBridge

variable [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

lemma oneSidedPressure_eq_zdPressure {φp : (ℕ → A) → ℝ} (hφp : Continuous φp) :
    oneSidedPressure φp = zdPressure (fun x ↦ φp (oneSidedProj x)) := by
  rw [oneSidedPressure, zdPressure_def]; congr 1; ext r; constructor
  · rintro ⟨μp, hμp, rfl⟩; obtain ⟨μ, hμ, rfl⟩ := bijOn_oneSidedProjProb.surjOn hμp
    refine ⟨μ, hμ, ?_⟩; dsimp only
    rw [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      integral_map measurable_oneSidedProj.aemeasurable hφp.aestronglyMeasurable]
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨oneSidedProjProb μ, oneSidedProjProb_mem_oneSidedInvariantProb hμ, ?_⟩; dsimp only
    rw [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      integral_map measurable_oneSidedProj.aemeasurable hφp.aestronglyMeasurable]

lemma oneSidedPressureFn_eq_zdPressureFn {φp : (ℕ → A) → ℝ} (hφp : Continuous φp) (β : ℝ) :
    oneSidedPressureFn φp β = zdPressureFn (fun x ↦ φp (oneSidedProj x)) β := by
  rw [oneSidedPressureFn, zdPressureFn_def]
  exact oneSidedPressure_eq_zdPressure (continuous_const.mul hφp)

lemma oneSidedEquilibriumStates_eq_image {φp : (ℕ → A) → ℝ} (hφp : Continuous φp) :
    oneSidedEquilibriumStates φp =
      oneSidedProjProb '' zdEquilibriumStates (fun x ↦ φp (oneSidedProj x)) := by
  ext μp; constructor
  · intro hμp; obtain ⟨hinv, heq⟩ := mem_oneSidedEquilibriumStates_iff.mp hμp
    obtain ⟨μ, hμ, rfl⟩ := bijOn_oneSidedProjProb.surjOn hinv
    refine ⟨μ, mem_zdEquilibriumStates_iff.mpr ⟨hμ, ?_⟩, rfl⟩
    rwa [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      integral_map measurable_oneSidedProj.aemeasurable hφp.aestronglyMeasurable,
      oneSidedPressure_eq_zdPressure hφp] at heq
  · rintro ⟨μ, hμ, rfl⟩; obtain ⟨hinv, heq⟩ := mem_zdEquilibriumStates_iff.mp hμ
    refine mem_oneSidedEquilibriumStates_iff.mpr
      ⟨oneSidedProjProb_mem_oneSidedInvariantProb hinv, ?_⟩
    rwa [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      integral_map measurable_oneSidedProj.aemeasurable hφp.aestronglyMeasurable,
      oneSidedPressure_eq_zdPressure hφp]

lemma oneSidedMME_eq_image {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    oneSidedMME X0p = oneSidedProjProb '' zdMME (twoSidedOfOneSidedSubshift X0p) := by
  ext μp; constructor
  · intro hμp; obtain ⟨hon, hent⟩ := mem_oneSidedMME_iff.mp hμp
    obtain ⟨μ, hμ, rfl⟩ := bijOn_oneSidedProjProb.surjOn (mem_oneSidedInvariantProbOn_iff.mp hon).1
    refine ⟨μ, mem_zdMME_iff.mpr
      ⟨(oneSidedProjProb_mem_oneSidedInvariantProbOn_iff hμ).mp hon, ?_⟩, rfl⟩
    rwa [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      ← zdTopEntropy_twoSidedOfOneSidedSubshift hX₀] at hent
  · rintro ⟨μ, hμ, rfl⟩; obtain ⟨hon, hent⟩ := mem_zdMME_iff.mp hμ
    refine mem_oneSidedMME_iff.mpr
      ⟨(oneSidedProjProb_mem_oneSidedInvariantProbOn_iff
        (mem_zdInvariantProbOn_iff.mp hon).1).mpr hon, ?_⟩
    rwa [coe_oneSidedProjProb, oneSidedMeasureEntropy_map_oneSidedProj,
      ← zdTopEntropy_twoSidedOfOneSidedSubshift hX₀]

lemma oneSidedZTA_eq_image {φp : (ℕ → A) → ℝ} (hφp : Continuous φp) :
    oneSidedZTA φp = oneSidedProjProb '' zdZeroTempAccum (fun x ↦ φp (oneSidedProj x)) := by
  have : TopologicalSpace.MetrizableSpace ((Fin 1 → ℤ) → A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let _ : MetricSpace ((Fin 1 → ℤ) → A) :=
    TopologicalSpace.metrizableSpaceMetric ((Fin 1 → ℤ) → A)
  have hcont_proj : Continuous (oneSidedProjProb (A := A)) :=
    ProbabilityMeasure.continuous_map continuous_oneSidedProj
  ext μp; constructor
  · intro hμp; obtain ⟨β, μs, hβ, hμs_es, hμs_lim⟩ := mem_oneSidedZTA_iff.mp hμp
    have hlift : ∀ n, ∃ μ ∈ zdEquilibriumStates (fun x ↦ β n * φp (oneSidedProj x)),
        oneSidedProjProb μ = μs n := fun n ↦ by
      have hc : Continuous fun x : ℕ → A ↦ β n * φp x := continuous_const.mul hφp
      simpa [oneSidedEquilibriumStates_eq_image hc] using hμs_es n
    choose νs hνs_es hνs_eq using hlift
    obtain ⟨μ, -, ψ, hψ_mono, hψ_lim⟩ := (isCompact_zdInvariantProb (A := A) (d := 1)).isSeqCompact
      fun n ↦ (mem_zdEquilibriumStates_iff.mp (hνs_es n)).1
    have hlim2 : Tendsto (oneSidedProjProb ∘ (νs ∘ ψ)) atTop (𝓝 μp) := by
      rw [show oneSidedProjProb ∘ (νs ∘ ψ) = μs ∘ ψ from funext fun k ↦ hνs_eq (ψ k)]
      exact hμs_lim.comp hψ_mono.tendsto_atTop
    exact ⟨μ, mem_zdZeroTempAccum_iff.mpr
      ⟨β ∘ ψ, νs ∘ ψ, hβ.comp hψ_mono.tendsto_atTop, fun k ↦ hνs_es (ψ k), hψ_lim⟩,
      tendsto_nhds_unique (hcont_proj.continuousAt.tendsto.comp hψ_lim) hlim2⟩
  · rintro ⟨μ, hμ, rfl⟩; obtain ⟨β, μs, hβ, hμs_es, hμs_lim⟩ := mem_zdZeroTempAccum_iff.mp hμ
    refine mem_oneSidedZTA_iff.mpr ⟨β, fun n ↦ oneSidedProjProb (μs n), hβ, fun n ↦ ?_,
      hcont_proj.continuousAt.tendsto.comp hμs_lim⟩
    have hc : Continuous fun x : ℕ → A ↦ β n * φp x := continuous_const.mul hφp
    rw [oneSidedEquilibriumStates_eq_image hc]; exact ⟨μs n, hμs_es n, rfl⟩

lemma hasFreezingPhaseTransitionOneSided_iff_zd {φp : (ℕ → A) → ℝ} (hφp : Continuous φp)
    (βc : ℝ) :
    HasFreezingPhaseTransitionOneSided φp βc ↔
      HasFreezingPhaseTransition (fun x ↦ φp (oneSidedProj x)) βc := by
  have heq_es : ∀ β β' : ℝ,
      oneSidedEquilibriumStates (fun x ↦ β * φp x) =
        oneSidedEquilibriumStates (fun x ↦ β' * φp x) ↔
      zdEquilibriumStates (fun x ↦ β * φp (oneSidedProj x)) =
        zdEquilibriumStates (fun x ↦ β' * φp (oneSidedProj x)) := fun β β' ↦ by
    have hc1 : Continuous fun x : ℕ → A ↦ β * φp x := continuous_const.mul hφp
    have hc2 : Continuous fun x : ℕ → A ↦ β' * φp x := continuous_const.mul hφp
    rw [oneSidedEquilibriumStates_eq_image hc1, oneSidedEquilibriumStates_eq_image hc2]
    refine ⟨fun h ↦ Set.ext fun μ ↦ ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩, fun h ↦ by rw [h]⟩
    · have hmem : oneSidedProjProb μ ∈
          oneSidedProjProb '' zdEquilibriumStates (fun x ↦ β' * φp (oneSidedProj x)) :=
        h ▸ ⟨μ, hμ, rfl⟩
      obtain ⟨ν, hν, hνeq⟩ := hmem
      exact (bijOn_oneSidedProjProb.injOn (mem_zdEquilibriumStates_iff.mp hν).1
        (mem_zdEquilibriumStates_iff.mp hμ).1 hνeq) ▸ hν
    · have hmem : oneSidedProjProb μ ∈
          oneSidedProjProb '' zdEquilibriumStates (fun x ↦ β * φp (oneSidedProj x)) :=
        h.symm ▸ ⟨μ, hμ, rfl⟩
      obtain ⟨ν, hν, hνeq⟩ := hmem
      exact (bijOn_oneSidedProjProb.injOn (mem_zdEquilibriumStates_iff.mp hν).1
        (mem_zdEquilibriumStates_iff.mp hμ).1 hνeq) ▸ hν
  simp only [hasFreezingPhaseTransitionOneSided_iff, hasFreezingPhaseTransition_iff, ne_eq, heq_es]

/-- One-sided Proposition 3.5 (`lem:special-class`) requiring `φp ≤ 0` and `φp|_{X0p} = 0`,
plus `P(φp ∘ p) = h_top(X₀)` and `ES(φp ∘ p) = MME(X₀)`. -/
theorem prop_special_class_oneSided {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) (hproper : X0p.carrier ≠ Set.univ)
    {φp : (ℕ → A) → ℝ} (hφp : Continuous φp)
    (hzero : ∀ x ∈ X0p.carrier, φp x = 0) (hnonpos : ∀ x, φp x ≤ 0)
    (hp1 : zdPressureFn (fun x ↦ φp (oneSidedProj x)) 1 =
      zdTopEntropy (twoSidedOfOneSidedSubshift X0p))
    (hes1 : zdEquilibriumStates (fun x ↦ φp (oneSidedProj x)) =
      zdMME (twoSidedOfOneSidedSubshift X0p)) :
    ∃ βc ∈ Set.Ioc (0 : ℝ) 1,
      HasFreezingPhaseTransitionOneSided φp βc ∧ oneSidedZTA φp = oneSidedMME X0p := by
  let X₀ := twoSidedOfOneSidedSubshift X0p
  let φ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ φp (oneSidedProj x)
  have hX₀_2 := twoSidedOfOneSidedSubshift_nonempty hX₀
  have hφ : Continuous φ := hφp.comp continuous_oneSidedProj
  have hanti : Antitone (zdPressureFn φ) := zdPressureFn_antitone_of_nonpos hφ fun x ↦ hnonpos _
  have hint0 : ∀ {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)},
      (μ : Measure _) X₀.carrierᶜ = 0 → ∫ x, φ x ∂(μ : Measure _) = 0 := fun hsupp ↦ by
    rw [integral_congr_ae (show φ =ᵐ[_] fun _ ↦ (0 : ℝ) by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
      exact hzero _ (oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift (not_not.mp hx))),
      integral_zero]
  obtain ⟨μ₀, hμ₀_mme⟩ := zdMME_nonempty hX₀_2
  have hp_ge : ∀ β : ℝ, zdTopEntropy X₀ ≤ zdPressureFn φ β := fun β ↦ by
    have h := le_zdPressure (φ := fun x ↦ β * φ x) (continuous_const.mul hφ)
      (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).1
    rw [integral_const_mul, (mem_zdMME_iff.mp hμ₀_mme).2,
      hint0 (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).2, mul_zero, add_zero] at h
    simpa [zdPressureFn_def] using h
  have hp0 : zdPressureFn φ 0 = Real.log (Fintype.card A) := by simp [zdPressureFn_def]
  have hgap := zdTopEntropy_lt_log_card_of_ne_top hX₀_2 (twoSidedOfOneSidedSubshift_ne_univ hproper)
  let S : Set ℝ := {β : ℝ | zdPressureFn φ β = zdTopEntropy X₀}
  have hS_bdd : BddBelow S := ⟨0, fun β hβ ↦ by
    change zdPressureFn φ β = zdTopEntropy X₀ at hβ
    by_contra hlt; push Not at hlt; linarith [hanti hlt.le]⟩
  let βc : ℝ := sInf S
  have hβc_eq : zdPressureFn φ βc = zdTopEntropy X₀ :=
    (isClosed_eq (zdPressureFn_continuous hφ) continuous_const).csInf_mem ⟨1, hp1⟩ hS_bdd
  have hβc_pos : 0 < βc := by by_contra hle; push Not at hle; linarith [hanti hle]
  have hp_eq_Ici : ∀ β ≥ βc, zdPressureFn φ β = zdTopEntropy X₀ := fun β hβ ↦
    le_antisymm ((hanti hβ).trans_eq hβc_eq) (hp_ge β)
  have hfreeze : HasFreezingPhaseTransition φ βc :=
    (prop_freezing_iff_slant_asymptote hφ βc).mpr
      ⟨isAffineOn_iff.mpr ⟨0, zdTopEntropy X₀, fun β hβ ↦ by rw [hp_eq_Ici β hβ]; ring⟩,
        fun β hβ haff ↦ by
          obtain ⟨a, b, hab⟩ := isAffineOn_iff.mp haff
          have h1 : a * βc + b = zdTopEntropy X₀ := (hab βc hβ.le).symm.trans hβc_eq
          have h2 : a * (βc + 1) + b = zdTopEntropy X₀ :=
            (hab (βc + 1) (show β ≤ βc + 1 by linarith)).symm.trans
              (hp_eq_Ici (βc + 1) (by linarith))
          have ha : a = 0 := by linarith
          have hb : b = zdTopEntropy X₀ := by rw [ha] at h1; linarith
          have hmem : β ∈ S := by
            change zdPressureFn φ β = zdTopEntropy X₀; rw [hab β le_rfl, ha, hb]; ring
          exact not_le_of_gt hβ (csInf_le hS_bdd hmem)⟩
  have hp1' : zdPressure φ = zdTopEntropy X₀ := by simpa [zdPressureFn_def] using hp1
  have h2 : zdEquilibriumStates (fun x ↦ (2 : ℝ) * φ x) = zdMME X₀ := by
    ext μ; constructor
    · intro hμ; have hμ' := mem_zdEquilibriumStates_iff.mp hμ
      have hle1 := le_zdPressure hφ hμ'.1; rw [hp1'] at hle1; have h2eq := hμ'.2
      rw [integral_const_mul, ← zdPressureFn_def,
        hp_eq_Ici 2 (le_trans (csInf_le hS_bdd hp1) (by norm_num))] at h2eq
      have hint_zero : ∫ x, φ x ∂(μ : Measure _) = 0 := by
        linarith [integral_nonpos (μ := (μ : Measure _)) fun x ↦ hnonpos (oneSidedProj x)]
      exact hes1 ▸ mem_zdEquilibriumStates_iff.mpr
        ⟨hμ'.1, by rw [hp1', hint_zero, add_zero]; linarith⟩
    · intro hμ; have hμ' := mem_zdMME_iff.mp hμ
      refine mem_zdEquilibriumStates_iff.mpr ⟨(mem_zdInvariantProbOn_iff.mp hμ'.1).1, ?_⟩
      rw [integral_const_mul, hint0 (mem_zdInvariantProbOn_iff.mp hμ'.1).2, mul_zero, add_zero,
        hμ'.2, ← zdPressureFn_def, hp_eq_Ici 2 (le_trans (csInf_le hS_bdd hp1) (by norm_num))]
  have hzta : zdZeroTempAccum φ = zdMME X₀ := by
    rw [← zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above hφ
      (hasFreezingPhaseTransition_iff.mp hfreeze).1 (β := 2)
      (lt_of_le_of_lt (csInf_le hS_bdd hp1) (by norm_num)), h2]
  refine ⟨βc, ⟨hβc_pos, csInf_le hS_bdd hp1⟩,
    (hasFreezingPhaseTransitionOneSided_iff_zd hφp βc).mpr hfreeze, ?_⟩
  rw [oneSidedZTA_eq_image hφp, hzta, ← oneSidedMME_eq_image hX₀]

end PressureAndFreezingBridge

end NaturalExtensionBridge

end Papers.arxiv_2504_20881
