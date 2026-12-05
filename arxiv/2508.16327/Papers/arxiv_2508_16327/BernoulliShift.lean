module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Mitrea, Alef E. Sterk, "Singular
   functions obtained via random function iteration", arXiv:2508.16327 (v1),
   https://arxiv.org/abs/2508.16327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Ergodic.BernoulliShift

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Binary Sequence Space, Bernoulli Measures, and the One-Sided Shift

This module formalizes Section 2.1 of Mitrea and Sterk (`arXiv:2508.16327v1`): the space
$\Omega = \{0,1\}^{\mathbb{N}}$ of one-sided binary sequences (`BinarySeq := ℕ → Bool`),
cylinder sets $[\alpha_1,\dots,\alpha_n]$, the coordinate-flip involution
$\overline{\omega}_i = 1 - \omega_i$, the Bernoulli product probability measure $\mathbb{P}_p$
(`bernoulliPathMeasure p`), and the measure-preserving properties of the one-sided Bernoulli shift
$\sigma = \mathrm{TauCeti.Probability.shift\ Bool}$.

## Main definitions

* `Papers.arxiv_2508_16327.BinarySeq`: space $\Omega = \mathbb{N} \to \mathrm{Bool}$ of infinite
  binary sequences (`false` represents $0$ and `true` represents $1$).
* `Papers.arxiv_2508_16327.flipSeq`: bitwise complement $\overline{\omega}$ of a binary sequence.
* `Papers.arxiv_2508_16327.flipSet`: image of a subset of $\Omega$ under `flipSeq`.
* `Papers.arxiv_2508_16327.cylinderSet`: finite cylinder $[\alpha_1,\dots,\alpha_n]$.
* `Papers.arxiv_2508_16327.coordZeroSet`, `Papers.arxiv_2508_16327.coordOneSet`: first-digit
  cylinder sets $[0]$ and $[1]$.
* `Papers.arxiv_2508_16327.bernoulliPathMeasure`: Bernoulli probability measure $\mathbb{P}_p$ on
  $\Omega$.

## Main results

* `Papers.arxiv_2508_16327.bernoulliPathMeasure_cylinderSet`: formula for $\mathbb{P}_p$ on finite
  cylinder sets.
* `Papers.arxiv_2508_16327.bernoulliPathMeasure_cylinderSet_split`: multiplicative factorization
  across concatenated cylinders.
* `Papers.arxiv_2508_16327.measurePreserving_shift_bernoulliPathMeasure`: $\sigma$ preserves
  $\mathbb{P}_p$.
* `Papers.arxiv_2508_16327.bernoulliPathMeasure_preimage_shift_inter_zero`,
  `Papers.arxiv_2508_16327.bernoulliPathMeasure_preimage_shift_inter_one`,
  `Papers.arxiv_2508_16327.bernoulliPathMeasure_flipSet`: shift-cylinder and flip identities.

## Source correspondence

* Section 2.1, Equation (2) (`eq:cylinder_split`), and Lemma 2.1 (`lemma:sigma1`, items (i)–(iii))
  of `singular-functions-arXiv-v1.tex` (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2508_16327

/-- The space $\Omega = \{0,1\}^{\mathbb{N}}$ of one-sided infinite binary sequences, where
`false` represents digit $0$ and `true` represents digit $1$. -/
abbrev BinarySeq : Type := ℕ → Bool

/-- Clamp a real parameter `p` into the unit interval `[0, 1]`. -/
def unitClamp (p : ℝ) : I :=
  ⟨max 0 (min 1 p), le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩

@[simp]
lemma unitClamp_coe_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((unitClamp p : I) : ℝ) = p := by
  unfold unitClamp
  simp [min_eq_right hp1, max_eq_right hp0]

@[simp]
lemma unitClamp_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitClamp (1 - p) = σ (unitClamp p) := by
  ext
  simp [unitClamp_coe_of_mem hp0 hp1, unitClamp_coe_of_mem (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)]

/-- Single-coordinate Bernoulli distribution on `Bool` assigning probability `p` to `false` ($0$)
and `1 - p` to `true` ($1$) when `0 ≤ p ≤ 1`. -/
noncomputable def bernoulliBitMeasure (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure false true (unitClamp p)

instance instIsProbabilityMeasure_bernoulliBitMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliBitMeasure p) := by
  unfold bernoulliBitMeasure
  infer_instance

@[simp]
lemma bernoulliBitMeasure_real_singleton_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitMeasure p).real {false} = p := by
  unfold bernoulliBitMeasure
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton false)
    (mem_singleton false) (by decide)]
  exact unitClamp_coe_of_mem hp0 hp1

@[simp]
lemma bernoulliBitMeasure_real_singleton_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitMeasure p).real {true} = 1 - p := by
  unfold bernoulliBitMeasure
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton true)
    (by decide) (mem_singleton true)]
  rw [unitClamp_coe_of_mem hp0 hp1]

/-- The Bernoulli product probability measure $\mathbb{P}_p$ on $\Omega = \{0,1\}^{\mathbb{N}}$. -/
noncomputable def bernoulliPathMeasure (p : ℝ) : Measure BinarySeq :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliBitMeasure p

instance instIsProbabilityMeasure_bernoulliPathMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliPathMeasure p) := by
  unfold bernoulliPathMeasure
  infer_instance

/-- Bitwise complement $\overline{\omega} = (1 - \omega_0, 1 - \omega_1, \dots)$ of a binary
sequence. -/
def flipSeq (ω : BinarySeq) : BinarySeq :=
  fun n ↦ !(ω n)

@[simp]
lemma flipSeq_apply (ω : BinarySeq) (n : ℕ) : flipSeq ω n = !(ω n) := by
  unfold flipSeq
  rfl

@[simp]
lemma flipSeq_flipSeq (ω : BinarySeq) : flipSeq (flipSeq ω) = ω := by
  funext n
  simp

lemma flipSeq_involutive : Function.Involutive flipSeq :=
  flipSeq_flipSeq

lemma flipSeq_bijective : Function.Bijective flipSeq :=
  flipSeq_involutive.bijective

@[fun_prop]
lemma measurable_flipSeq : Measurable flipSeq :=
  Measurable.of_eval fun n ↦ measurable_from_top.comp (measurable_pi_apply n)

lemma flipSeq_shift_comm (ω : BinarySeq) :
    flipSeq (TauCeti.Probability.shift Bool ω) = TauCeti.Probability.shift Bool (flipSeq ω) := by
  funext n
  simp

/-- Image $\mathrm{flip}(A) = \{\overline{\omega} : \omega \in A\}$ of a set of binary sequences. -/
def flipSet (A : Set BinarySeq) : Set BinarySeq :=
  flipSeq '' A

lemma flipSet_def (A : Set BinarySeq) : flipSet A = flipSeq '' A := by
  unfold flipSet
  rfl

@[simp]
lemma mem_flipSet {A : Set BinarySeq} {ω : BinarySeq} :
    ω ∈ flipSet A ↔ flipSeq ω ∈ A := by
  rw [flipSet_def]
  constructor
  · rintro ⟨η, hη, rfl⟩
    simpa using hη
  · intro hω
    exact ⟨flipSeq ω, hω, flipSeq_flipSeq ω⟩

lemma flipSet_eq_preimage (A : Set BinarySeq) : flipSet A = flipSeq ⁻¹' A := by
  ext ω
  simp

@[simp]
lemma flipSet_flipSet (A : Set BinarySeq) : flipSet (flipSet A) = A := by
  ext ω
  simp

lemma measurableSet_flipSet {A : Set BinarySeq} (hA : MeasurableSet A) :
    MeasurableSet (flipSet A) := by
  rw [flipSet_eq_preimage]
  exact measurable_flipSeq hA

/-- Finite cylinder set $[\alpha_0, \dots, \alpha_{n-1}]$ of sequences matching `α` on the first
`n` coordinates. -/
def cylinderSet {n : ℕ} (α : Fin n → Bool) : Set BinarySeq :=
  {ω | ∀ i : Fin n, ω i.val = α i}

lemma cylinderSet_def {n : ℕ} (α : Fin n → Bool) :
    cylinderSet α = {ω | ∀ i : Fin n, ω i.val = α i} := by
  unfold cylinderSet
  rfl

@[simp]
lemma mem_cylinderSet {n : ℕ} {α : Fin n → Bool} {ω : BinarySeq} :
    ω ∈ cylinderSet α ↔ ∀ i : Fin n, ω i.val = α i := by
  rw [cylinderSet_def]
  rfl

@[simp]
lemma measurableSet_cylinderSet {n : ℕ} (α : Fin n → Bool) :
    MeasurableSet (cylinderSet α) := by
  have h : cylinderSet α = ⋂ i : Fin n, (fun ω : BinarySeq ↦ ω i.val) ⁻¹' {α i} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton (α i))

/-- The first-coordinate cylinder set $[0] = \{\omega \in \Omega : \omega_0 = 0\}$. -/
def coordZeroSet : Set BinarySeq :=
  (fun ω : BinarySeq ↦ ω 0) ⁻¹' {false}

/-- The first-coordinate cylinder set $[1] = \{\omega \in \Omega : \omega_0 = 1\}$. -/
def coordOneSet : Set BinarySeq :=
  (fun ω : BinarySeq ↦ ω 0) ⁻¹' {true}

@[simp]
lemma mem_coordZeroSet {ω : BinarySeq} : ω ∈ coordZeroSet ↔ ω 0 = false := by
  unfold coordZeroSet
  simp

@[simp]
lemma mem_coordOneSet {ω : BinarySeq} : ω ∈ coordOneSet ↔ ω 0 = true := by
  unfold coordOneSet
  simp

@[simp]
lemma measurableSet_coordZeroSet : MeasurableSet coordZeroSet := by
  unfold coordZeroSet
  exact measurable_pi_apply 0 (measurableSet_singleton false)

@[simp]
lemma measurableSet_coordOneSet : MeasurableSet coordOneSet := by
  unfold coordOneSet
  exact measurable_pi_apply 0 (measurableSet_singleton true)

lemma coordZeroSet_union_coordOneSet : coordZeroSet ∪ coordOneSet = Set.univ := by
  ext ω
  simp only [mem_union, mem_coordZeroSet, mem_coordOneSet, mem_univ, iff_true]
  cases ω 0 <;> simp

lemma disjoint_coordZeroSet_coordOneSet : Disjoint coordZeroSet coordOneSet := by
  rw [Set.disjoint_left]
  intro ω h0 h1
  rw [mem_coordZeroSet] at h0
  rw [mem_coordOneSet] at h1
  rw [h0] at h1
  contradiction

/-- Prepending a head bit `b` to a tail sequence `ω`. -/
def consSeq (b : Bool) (ω : BinarySeq) : BinarySeq
  | 0 => b
  | n + 1 => ω n

@[simp]
lemma consSeq_zero (b : Bool) (ω : BinarySeq) : consSeq b ω 0 = b := by
  unfold consSeq
  rfl

@[simp]
lemma consSeq_succ (b : Bool) (ω : BinarySeq) (n : ℕ) : consSeq b ω (n + 1) = ω n := by
  unfold consSeq
  rfl

@[simp]
lemma shift_consSeq (b : Bool) (ω : BinarySeq) :
    TauCeti.Probability.shift Bool (consSeq b ω) = ω := by
  funext n
  simp

@[simp]
lemma consSeq_head_shift (ω : BinarySeq) :
    consSeq (ω 0) (TauCeti.Probability.shift Bool ω) = ω := by
  funext n
  cases n <;> simp

/-- Measurable equivalence `Bool × BinarySeq ≃ᵐ BinarySeq` splitting off the first coordinate. -/
def headTailMeasurableEquiv : Bool × BinarySeq ≃ᵐ BinarySeq where
  toFun p := consSeq p.1 p.2
  invFun ω := (ω 0, TauCeti.Probability.shift Bool ω)
  left_inv p := by
    rcases p with ⟨b, ω⟩
    ext <;> simp
  right_inv ω := consSeq_head_shift ω
  measurable_toFun := by
    refine Measurable.of_eval fun n ↦ ?_
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk TauCeti.Probability.measurable_shift

private lemma finite_cylinder_pi_eq {n : ℕ} (α : Fin n → Bool) :
    cylinderSet α = Set.pi (↑(Finset.range n) : Set ℕ) fun k ↦
      if hk : k < n then ({α ⟨k, hk⟩} : Set Bool) else Set.univ := by
  ext ω
  simp only [mem_cylinderSet, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · intro h k hk
    simp only [hk, ↓reduceDIte, mem_singleton_iff]
    exact h ⟨k, hk⟩
  · intro h i
    have hi := h i.val i.isLt
    simp only [i.isLt, ↓reduceDIte, mem_singleton_iff] at hi
    exact hi

/-- Formula for the Bernoulli probability measure on a finite cylinder set
`[\alpha_0, \dots, \alpha_{n-1}]`. -/
theorem bernoulliPathMeasure_cylinderSet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (α : Fin n → Bool) :
    (bernoulliPathMeasure p).real (cylinderSet α) =
      p ^ (Finset.univ.filter fun i : Fin n ↦ α i = false).card *
        (1 - p) ^ (Finset.univ.filter fun i : Fin n ↦ α i = true).card := by
  rw [finite_cylinder_pi_eq, bernoulliPathMeasure, Measure.real,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliBitMeasure p)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [ENNReal.toReal_prod]
  have hprod :
      (∏ i ∈ Finset.range n,
        (bernoulliBitMeasure p
          (if hi : i < n then ({α ⟨i, hi⟩} : Set Bool) else Set.univ)).toReal) =
      ∏ i : Fin n, (bernoulliBitMeasure p {α i}).toReal := by
    symm
    refine Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i _ j _ hij ↦ Fin.ext hij) ?_ ?_
    · intro k hk
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp only [i.isLt, ↓reduceDIte]
  rw [hprod]
  have hterm : ∀ i : Fin n,
      (bernoulliBitMeasure p {α i}).toReal = if α i = false then p else 1 - p := by
    intro i
    change (bernoulliBitMeasure p).real {α i} = _
    cases h : α i
    · simp [bernoulliBitMeasure_real_singleton_false hp0 hp1]
    · simp [bernoulliBitMeasure_real_singleton_true hp0 hp1]
  simp_rw [hterm]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, Bool.not_eq_false]

@[simp]
theorem bernoulliPathMeasure_coordZeroSet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPathMeasure p).real coordZeroSet = p := by
  have hcyl : coordZeroSet = cylinderSet (fun _ : Fin 1 ↦ false) := by
    ext ω
    simp [coordZeroSet]
  rw [hcyl, bernoulliPathMeasure_cylinderSet hp0 hp1]
  simp

@[simp]
theorem bernoulliPathMeasure_coordOneSet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPathMeasure p).real coordOneSet = 1 - p := by
  have hcyl : coordOneSet = cylinderSet (fun _ : Fin 1 ↦ true) := by
    ext ω
    simp [coordOneSet]
  rw [hcyl, bernoulliPathMeasure_cylinderSet hp0 hp1]
  simp

/-- Multiplicative factorization of $\mathbb{P}_p$ on concatenated cylinder sets
(Equation (2) of Mitrea–Sterk). -/
theorem bernoulliPathMeasure_cylinderSet_split {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k m : ℕ} (α : Fin (k + m) → Bool) :
    (bernoulliPathMeasure p).real (cylinderSet α) =
      (bernoulliPathMeasure p).real (cylinderSet fun i : Fin k ↦ α (Fin.castAdd m i)) *
        (bernoulliPathMeasure p).real (cylinderSet fun j : Fin m ↦ α (Fin.natAdd k j)) := by
  rw [bernoulliPathMeasure_cylinderSet hp0 hp1 α,
    bernoulliPathMeasure_cylinderSet hp0 hp1 (fun i : Fin k ↦ α (Fin.castAdd m i)),
    bernoulliPathMeasure_cylinderSet hp0 hp1 (fun j : Fin m ↦ α (Fin.natAdd k j))]
  have hcard : ∀ b : Bool,
      (Finset.univ.filter fun i : Fin (k + m) ↦ α i = b).card =
        (Finset.univ.filter fun i : Fin k ↦ α (Fin.castAdd m i) = b).card +
          (Finset.univ.filter fun j : Fin m ↦ α (Fin.natAdd k j) = b).card := by
    intro b
    rw [← Finset.card_map ⟨Fin.castAdd m, Fin.castAdd_injective k m⟩,
      ← Finset.card_map ⟨Fin.natAdd k, Fin.natAdd_injective m k⟩,
      ← Finset.card_union_of_disjoint]
    · congr 1
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        by_cases hlt : idx.val < k
        · left
          refine ⟨⟨idx.val, hlt⟩, ?_, Fin.ext rfl⟩
          simpa using h
        · right
          refine ⟨⟨idx.val - k, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          have heq : Fin.natAdd k ⟨idx.val - k, by omega⟩ = idx := Fin.ext (by dsimp; omega)
          rwa [heq]
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    · rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨i, _, rfl⟩
      rcases h2 with ⟨j, _, hj⟩
      have hval := congrArg Fin.val hj
      dsimp at hval
      omega
  rw [hcard false, hcard true, pow_add, pow_add]
  ring

/-- The one-sided Bernoulli shift preserves the Bernoulli product probability measure. -/
theorem measurePreserving_shift_bernoulliPathMeasure (p : ℝ) :
    MeasurePreserving (TauCeti.Probability.shift Bool)
      (bernoulliPathMeasure p) (bernoulliPathMeasure p) := by
  have hshift : TauCeti.Probability.shift Bool = fun x n ↦ x (n + 1) := by
    funext x n
    rfl
  refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
  rw [hshift, bernoulliPathMeasure]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ bernoulliBitMeasure p) (add_left_injective 1)

/-- Shift invariance of $\mathbb{P}_p$ on measurable events. -/
theorem bernoulliPathMeasure_preimage_shift (p : ℝ) {A : Set BinarySeq} (hA : MeasurableSet A) :
    (bernoulliPathMeasure p).real (TauCeti.Probability.shift Bool ⁻¹' A) =
      (bernoulliPathMeasure p).real A := by
  rw [Measure.real, Measure.real,
    (measurePreserving_shift_bernoulliPathMeasure p).measure_preimage hA.nullMeasurableSet]

/-- Ergodicity of the one-sided Bernoulli shift under $\mathbb{P}_p$. -/
theorem ergodic_shift_bernoulliPathMeasure (p : ℝ) :
    Ergodic (TauCeti.Probability.shift Bool) (bernoulliPathMeasure p) :=
  Measure.ergodic_shift_infinitePi_const (bernoulliBitMeasure p)

/-- The product measure `(bernoulliBitMeasure p).prod (bernoulliPathMeasure p)` pushes forward
along `headTailMeasurableEquiv` to `bernoulliPathMeasure p`. -/
private theorem map_headTail_bernoulliPathMeasure (p : ℝ) :
    ((bernoulliBitMeasure p).prod (bernoulliPathMeasure p)).map headTailMeasurableEquiv =
      bernoulliPathMeasure p := by
  unfold bernoulliPathMeasure
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  rw [Measure.map_apply headTailMeasurableEquiv.measurable (MeasurableSet.pi s.countable_toSet
    fun _ _ ↦ MeasurableSet.of_discrete)]
  let s' : Finset ℕ := (s.erase 0).image (· - 1)
  let t' : ∀ i : ℕ, Set Bool := fun i ↦ t (i + 1)
  have hpre : headTailMeasurableEquiv ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ (Set.pi (↑s') t') := by
    ext ⟨b, ω⟩
    simp only [Set.mem_preimage, headTailMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Set.mem_pi, Finset.mem_coe, Set.mem_prod, s', Finset.mem_image, Finset.mem_erase, t']
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · simpa using h 0 h0
        · trivial
      · rintro k ⟨i, ⟨hi0, his⟩, rfl⟩
        have hik : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
        rw [hik]
        have hi := h i his
        cases i with
        | zero => exact absurd rfl hi0
        | succ m => simpa using hi
    · rintro ⟨hb, hω⟩ i his
      cases i with
      | zero =>
        simp only [his, ↓reduceIte] at hb
        simpa using hb
      | succ k =>
        exact hω k ⟨k + 1, ⟨Nat.succ_ne_zero k, his⟩, rfl⟩
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliBitMeasure p)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod_eq :
      (∏ i ∈ s', bernoulliBitMeasure p (t' i)) =
        ∏ i ∈ s.erase 0, bernoulliBitMeasure p (t i) := by
    refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s', Finset.mem_image, Finset.mem_erase] at hk
      rcases hk with ⟨i, ⟨hi0, his⟩, rfl⟩
      have hik : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
      rw [hik]
      exact Finset.mem_erase.mpr ⟨hi0, his⟩
    · intro a _ b _ hab
      exact Nat.succ.inj hab
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
      refine ⟨i - 1, ?_, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)⟩
      simp only [s', Finset.mem_image, Finset.mem_erase]
      exact ⟨i, ⟨hi0, his⟩, rfl⟩
    · intro k _
      rfl
  rw [hprod_eq]
  split_ifs with h0
  · rw [← Finset.mul_prod_erase s _ h0]
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- Lemma 2.1(i) (`lemma:sigma1`) of Mitrea–Sterk:
$\mathbb{P}_p(\sigma^{-1}(A) \cap [0]) = p\,\mathbb{P}_p(A)$ for every measurable set
$A \subseteq \Omega$. -/
theorem bernoulliPathMeasure_preimage_shift_inter_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Set BinarySeq} (hA : MeasurableSet A) :
    (bernoulliPathMeasure p).real (TauCeti.Probability.shift Bool ⁻¹' A ∩ coordZeroSet) =
      p * (bernoulliPathMeasure p).real A := by
  have hset : TauCeti.Probability.shift Bool ⁻¹' A ∩ coordZeroSet =
      headTailMeasurableEquiv.symm ⁻¹' (({false} : Set Bool) ×ˢ A) := by
    ext ω
    simp [headTailMeasurableEquiv, coordZeroSet, and_comm]
  have hmeas : MeasurableSet (({false} : Set Bool) ×ˢ A) := (measurableSet_singleton false).prod hA
  conv_lhs => rw [hset, ← map_headTail_bernoulliPathMeasure p]
  rw [Measure.real, Measure.map_apply headTailMeasurableEquiv.measurable
    (headTailMeasurableEquiv.symm.measurable hmeas)]
  have hpre2 : headTailMeasurableEquiv ⁻¹'
      (headTailMeasurableEquiv.symm ⁻¹' (({false} : Set Bool) ×ˢ A)) =
      ({false} : Set Bool) ×ˢ A := by
    ext x
    simp
  rw [hpre2, Measure.prod_prod, ENNReal.toReal_mul]
  change (bernoulliBitMeasure p).real {false} * (bernoulliPathMeasure p).real A = _
  rw [bernoulliBitMeasure_real_singleton_false hp0 hp1]

/-- Lemma 2.1(ii) (`lemma:sigma1`) of Mitrea–Sterk:
$\mathbb{P}_p(\sigma^{-1}(A) \cap [1]) = (1 - p)\,\mathbb{P}_p(A)$ for every measurable set
$A \subseteq \Omega$. -/
theorem bernoulliPathMeasure_preimage_shift_inter_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Set BinarySeq} (hA : MeasurableSet A) :
    (bernoulliPathMeasure p).real (TauCeti.Probability.shift Bool ⁻¹' A ∩ coordOneSet) =
      (1 - p) * (bernoulliPathMeasure p).real A := by
  have hset : TauCeti.Probability.shift Bool ⁻¹' A ∩ coordOneSet =
      headTailMeasurableEquiv.symm ⁻¹' (({true} : Set Bool) ×ˢ A) := by
    ext ω
    simp [headTailMeasurableEquiv, coordOneSet, and_comm]
  have hmeas : MeasurableSet (({true} : Set Bool) ×ˢ A) := (measurableSet_singleton true).prod hA
  conv_lhs => rw [hset, ← map_headTail_bernoulliPathMeasure p]
  rw [Measure.real, Measure.map_apply headTailMeasurableEquiv.measurable
    (headTailMeasurableEquiv.symm.measurable hmeas)]
  have hpre2 : headTailMeasurableEquiv ⁻¹'
      (headTailMeasurableEquiv.symm ⁻¹' (({true} : Set Bool) ×ˢ A)) =
      ({true} : Set Bool) ×ˢ A := by
    ext x
    simp
  rw [hpre2, Measure.prod_prod, ENNReal.toReal_mul]
  change (bernoulliBitMeasure p).real {true} * (bernoulliPathMeasure p).real A = _
  rw [bernoulliBitMeasure_real_singleton_true hp0 hp1]

/-- Pushing forward `bernoulliBitMeasure (1 - p)` by `Bool.not` yields `bernoulliBitMeasure p`. -/
private lemma map_not_bernoulliBitMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitMeasure (1 - p)).map Bool.not = bernoulliBitMeasure p := by
  unfold bernoulliBitMeasure
  rw [map_bernoulliMeasure false true Bool.not (unitClamp (1 - p)), unitClamp_one_sub hp0 hp1]
  simp only [Bool.not_false, Bool.not_true]
  unfold bernoulliMeasure
  rw [unitInterval.symm_symm, add_comm]

/-- Pushing forward `bernoulliPathMeasure (1 - p)` by `flipSeq` yields `bernoulliPathMeasure p`. -/
theorem map_flipSeq_bernoulliPathMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPathMeasure (1 - p)).map flipSeq = bernoulliPathMeasure p := by
  unfold bernoulliPathMeasure
  have hflip : flipSeq = fun ω (n : ℕ) ↦ !(ω n) := by
    funext ω n
    simp
  rw [hflip, Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ bernoulliBitMeasure (1 - p))
    (fun _ ↦ measurable_from_top)]
  congr 1
  funext _
  exact map_not_bernoulliBitMeasure hp0 hp1

/-- Lemma 2.1(iii) (`lemma:sigma1`) of Mitrea–Sterk:
$\mathbb{P}_p(\mathrm{flip}(A)) = \mathbb{P}_{1-p}(A)$ for every measurable set
$A \subseteq \Omega$. -/
theorem bernoulliPathMeasure_flipSet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Set BinarySeq} (hA : MeasurableSet A) :
    (bernoulliPathMeasure p).real (flipSet A) = (bernoulliPathMeasure (1 - p)).real A := by
  rw [flipSet_eq_preimage, Measure.real, Measure.real,
    ← map_flipSeq_bernoulliPathMeasure hp0 hp1,
    Measure.map_apply measurable_flipSeq (measurable_flipSeq hA)]
  have hpre : flipSeq ⁻¹' (flipSeq ⁻¹' A) = A := by
    ext ω
    simp
  rw [hpre]

/-- Symmetric difference Lipschitz bound $|\mathbb{P}_p(A) - \mathbb{P}_p(B)| \le
\mathbb{P}_p(A \triangle B)$ used in the cylinder-approximation proof of Lemma 2.1. -/
theorem abs_real_sub_le_symmDiff (p : ℝ) {A B : Set BinarySeq}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(bernoulliPathMeasure p).real A - (bernoulliPathMeasure p).real B| ≤
      (bernoulliPathMeasure p).real (symmDiff A B) := by
  have hA_split : (bernoulliPathMeasure p).real A =
      (bernoulliPathMeasure p).real (A \ B) + (bernoulliPathMeasure p).real (A ∩ B) := by
    rw [← measureReal_union (disjoint_sdiff_inter) (hA.inter hB), sdiff_union_inter]
  have hB_split : (bernoulliPathMeasure p).real B =
      (bernoulliPathMeasure p).real (B \ A) + (bernoulliPathMeasure p).real (A ∩ B) := by
    rw [inter_comm A B, ← measureReal_union (disjoint_sdiff_inter) (hB.inter hA), sdiff_union_inter]
  have hsymm : (bernoulliPathMeasure p).real (symmDiff A B) =
      (bernoulliPathMeasure p).real (A \ B) + (bernoulliPathMeasure p).real (B \ A) := by
    rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hB.diff hA)]
  rw [hA_split, hB_split, hsymm]
  have h1 : 0 ≤ (bernoulliPathMeasure p).real (A \ B) := measureReal_nonneg
  have h2 : 0 ≤ (bernoulliPathMeasure p).real (B \ A) := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

end Papers.arxiv_2508_16327
