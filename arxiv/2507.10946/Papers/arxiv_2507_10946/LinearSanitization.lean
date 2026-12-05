module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PrivacyMechanisms

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Differentially Private Sanitization of Linear Equation Systems (Theorem C)

This module gives an unconditional proof (under standard Lean axioms) of
**Theorem `thm:sanitize`** (Theorem C of Kaplan–Mansour–Moran–Stemmer–Tur, STOC '25,
`main.tex:855-870`): for any `ε > 0`, `δ ∈ (0, 1)`, there exists an `(ε, δ)`-differentially private
algorithm that, on any system of linear equations `ℐ` in `ℝᵈ`, outputs a canonical basis `𝒪` of a
subspace spanned by a subset of `ℐ` such that:

1. Every solution to `ℐ` is a solution to `𝒪` (deterministically).
2. With probability at least `1 - δ`, every solution to `𝒪` satisfies all but
   `O((d² / ε) log (d / δ))` equations in `ℐ`.
3. `𝒪` is a canonical basis for a subspace spanned by a subset of equations from `ℐ` (as used in
   Lemma `lem:margin-bound`, `main.tex:867-870, 1075-1078`).

## Proof overview

Represent each equation `aᵀ x = b` by the homogeneous normal vector `(-a, b) ∈ ℝᵈ⁺¹`.
For a multiset `S` of vectors in `ℝᵈ⁺¹` and threshold `k : ℕ`, define a subspace `W ≤ ℝᵈ⁺¹` to
be `k`-saturated if every proper subspace `U < W` misses at least `k` elements of `S ∩ W`.
Since `k`-saturation is closed under subspace sums, there is a unique maximum `k`-saturated
subspace `coreSubspace S k`, satisfying:

* `coreSubspace S k = span (S ∩ coreSubspace S k)` for `k ≥ 1`;
* at most `(d + 1)(k - 1)` elements of `S` lie outside `coreSubspace S k`;
* Neighbor Sandwich: adding one vector satisfies
  `coreSubspace S' (k + 1) ≤ coreSubspace S k ≤ coreSubspace S' k`.

Hence the dimension threshold `dimThreshold S r = max {k | r ≤ finrank (coreSubspace S k)}` has
sensitivity `1`, and the gaps `gapQuery S r = dimThreshold S r - dimThreshold S (r + 1)` have
sensitivity `1`. Running continuous `AboveThreshold` over `r = d + 1, ..., 1` with threshold
`3 + (6 / ε) log (2 (d + 1) / δ)` is `(ε, δ)`-DP (because any gap `≥ 3` pins down the identical
core subspace on every neighbor `S'`) and drops at most
`(d + 1)² (3 + (12 / ε) log (4 (d + 1) / δ))` equations with probability `≥ 1 - δ`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2507_10946

/-! ### Linear Equation Systems and Homogeneous Representation -/

/-- A system of linear equations `aᵢᵀ x = bᵢ` in `ℝᵈ`. -/
abbrev LinearEqSystem (d : ℕ) := List (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Convert an equation `(a, b)` into its homogeneous normal vector `(-a, b) ∈ ℝᵈ⁺¹`. -/
noncomputable def eqToHomVec {d : ℕ} (ab : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  homogenizeRow ab.1 ab.2

/-- `eqToHomVec ab` equals `homogenizeRow ab.1 ab.2`. -/
theorem eqToHomVec_eq_homogenizeRow {d : ℕ} (ab : EuclideanSpace ℝ (Fin d) × ℝ) :
    eqToHomVec ab = homogenizeRow ab.1 ab.2 := by
  rfl

/-- Convert a homogeneous normal vector `v ∈ ℝᵈ⁺¹` back to the linear equation
`(-v₀, ..., -v_{d-1})ᵀ x = v_d`. -/
noncomputable def homVecToEq {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (WithLp.toLp 2 (fun j : Fin d ↦ -v.ofLp j.castSucc), v.ofLp (Fin.last d))

/-- `eqToHomVec` is a left inverse of `homVecToEq`. -/
@[simp]
theorem eqToHomVec_homVecToEq {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    eqToHomVec (homVecToEq v) = v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [eqToHomVec, homVecToEq, homogenizeRow_ofLp_last]
  · intro j
    simp only [eqToHomVec, homVecToEq, homogenizeRow_ofLp_castSucc, neg_neg]

/-- A point `x ∈ ℝᵈ` satisfies an equation `(a, b)` iff `⟪a, x⟫ = b`. -/
def SatisfiesEq {d : ℕ} (ab : EuclideanSpace ℝ (Fin d) × ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ⟪ab.1, x⟫ = ab.2

/-- A point `x ∈ ℝᵈ` satisfies a linear equation system `ℐ` iff it satisfies every equation. -/
def SatisfiesSystem {d : ℕ} (ℐ : LinearEqSystem d) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ab ∈ ℐ, SatisfiesEq ab x

/-- Satisfaction of `(a, b)` is equivalent to orthogonality of `eqToHomVec (a, b)` to `(x, 1)`. -/
theorem satisfiesEq_iff_inner_eq_zero {d : ℕ} (ab : EuclideanSpace ℝ (Fin d) × ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesEq ab x ↔ ⟪eqToHomVec ab, homogenizePoint x⟫ = 0 := by
  rw [SatisfiesEq, eqToHomVec, inner_homogenizeRow_homogenizePoint, sub_eq_zero, eq_comm]

/-- Number of equations in `ℐ` violated by `x` (`⟪a, x⟫ ≠ b`). -/
noncomputable def eqViolatedCount {d : ℕ} (ℐ : LinearEqSystem d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact (ℐ.filter (fun ab ↦ decide (¬ SatisfiesEq ab x))).length

/-- Any filter of `ℐ` keeping only equations violated by `x` has length `≤ eqViolatedCount ℐ x`. -/
theorem length_filter_le_eqViolatedCount {d : ℕ} (ℐ : LinearEqSystem d)
    (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ → Bool)
    (hp : ∀ ab ∈ ℐ, p ab = true → ⟪ab.1, x⟫ ≠ ab.2) :
    (ℐ.filter p).length ≤ eqViolatedCount ℐ x := by
  classical
  unfold eqViolatedCount
  induction ℐ with
  | nil => simp
  | cons ab tl ih =>
    have iht := ih fun r hr ↦ hp r (List.mem_cons_of_mem ab hr)
    simp only [List.filter_cons]
    by_cases hpa : p ab = true
    · have hne : ¬ SatisfiesEq ab x := fun h ↦ hp ab List.mem_cons_self hpa h
      simp only [hpa, decide_eq_true hne, ↓reduceIte, List.length_cons]
      omega
    · have hpf : p ab = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rw [List.length_cons]; omega
      · exact iht

/-- If every equation in `ℐ` is violated by `x`, then `eqViolatedCount ℐ x = ℐ.length`. -/
theorem eqViolatedCount_eq_length_of_forall_ne {d : ℕ} (ℐ : LinearEqSystem d)
    (x : EuclideanSpace ℝ (Fin d)) (hne : ∀ ab ∈ ℐ, ⟪ab.1, x⟫ ≠ ab.2) :
    eqViolatedCount ℐ x = ℐ.length := by
  classical
  unfold eqViolatedCount
  rw [List.filter_eq_self.mpr fun ab hab ↦
    decide_eq_true (show ¬ SatisfiesEq ab x from fun h ↦ hne ab hab h)]

/-- Extract a canonical basis of a subspace `W ≤ ℝᵈ⁺¹` as a linear equation system in `ℝᵈ`,
depending only on the subspace `W`. -/
noncomputable def canonicalBasisSystem {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : LinearEqSystem d :=
  (List.finRange (Module.finrank ℝ W)).map fun i ↦
    homVecToEq (Module.finBasis ℝ W i : EuclideanSpace ℝ (Fin (d + 1)))

/-- `x` satisfies `canonicalBasisSystem W` iff `homogenizePoint x` is orthogonal to every
vector in `W`. -/
theorem satisfiesSystem_canonicalBasisSystem_iff {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesSystem (canonicalBasisSystem W) x ↔ ∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0 := by
  let b := Module.finBasis ℝ W
  constructor
  · intro hsat w hw
    have hw_eq : (⟨w, hw⟩ : W) = ∑ i : Fin (Module.finrank ℝ W), (b.repr ⟨w, hw⟩ i) • b i :=
      (b.sum_repr ⟨w, hw⟩).symm
    have hw_coe : w = ∑ i : Fin (Module.finrank ℝ W),
        (b.repr ⟨w, hw⟩ i) • (b i : EuclideanSpace ℝ (Fin (d + 1))) := by
      have := congrArg Subtype.val hw_eq
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this
    rw [hw_coe, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left]
    have hmem : homVecToEq (b i : EuclideanSpace ℝ (Fin (d + 1))) ∈ canonicalBasisSystem W :=
      List.mem_map_of_mem (List.mem_finRange i)
    have hi := (satisfiesEq_iff_inner_eq_zero _ x).mp (hsat _ hmem)
    rw [eqToHomVec_homVecToEq] at hi
    rw [hi, mul_zero]
  · intro horth ab hab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab
    rw [satisfiesEq_iff_inner_eq_zero, eqToHomVec_homVecToEq]
    exact horth (b i) (b i).2

/-! ### `k`-Saturated Subspaces and the Core Subspace `coreSubspace` -/

section CoreSubspace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Count of elements of a list `S` lying in `W` and outside `U`. -/
noncomputable def countInDiff (S : List V) (W U : Submodule ℝ V) : ℕ := by
  classical
  exact (S.filter (fun v ↦ decide (v ∈ W ∧ v ∉ U))).length

/-- A subspace `W ≤ V` is `k`-saturated for `S` if every proper subspace `U < W` misses at least
`k` elements of `S` lying in `W`. -/
def IsSaturated (S : List V) (k : ℕ) (W : Submodule ℝ V) : Prop :=
  ∀ U : Submodule ℝ V, U < W → k ≤ countInDiff S W U

/-- Monotonicity of `List.filter` length under pointwise implication. -/
private theorem length_filter_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    split_ifs with h1 h2 h2
    · simp only [List.length_cons]; omega
    · exact absurd (hpq a h1) h2
    · simp only [List.length_cons]; omega
    · exact ih

/-- Subadditivity of `List.filter` length under pointwise disjunction. -/
private theorem length_filter_le_add_of_imp {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ x, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · rcases h a hp with hq | hr
      · by_cases hr' : r a = true <;> simp [hp, hq, hr'] <;> omega
      · by_cases hq' : q a = true <;> simp [hp, hq', hr] <;> omega
    · by_cases hq' : q a = true <;> by_cases hr' : r a = true <;> simp [hp, hq', hr'] <;> omega

omit [FiniteDimensional ℝ V] in
/-- The trivial subspace `⊥` is `k`-saturated for every `S` and `k`. -/
theorem isSaturated_bot (S : List V) (k : ℕ) : IsSaturated S k (⊥ : Submodule ℝ V) :=
  fun _ hU ↦ absurd hU (not_lt_bot)

omit [FiniteDimensional ℝ V] in
/-- Every subspace is `0`-saturated. -/
theorem isSaturated_zero (S : List V) (W : Submodule ℝ V) : IsSaturated S 0 W :=
  fun _ _ ↦ Nat.zero_le _

omit [FiniteDimensional ℝ V] in
/-- `countInDiff` is monotone in the larger subspace `W` and antitone in `U`. -/
private theorem countInDiff_mono {S : List V} {W₁ W₂ U₁ U₂ : Submodule ℝ V}
    (hW : W₁ ≤ W₂) (hU : U₂ ≤ U₁) : countInDiff S W₁ U₁ ≤ countInDiff S W₂ U₂ := by
  classical
  simp only [countInDiff]
  refine length_filter_le_of_imp S _ _ fun v hv ↦ ?_
  have h := of_decide_eq_true hv
  exact decide_eq_true ⟨hW h.1, fun hu2 ↦ h.2 (hU hu2)⟩

omit [FiniteDimensional ℝ V] in
/-- Triangle inequality for `countInDiff`. -/
private theorem countInDiff_triangle (S : List V) (W U' U : Submodule ℝ V) :
    countInDiff S W U ≤ countInDiff S W U' + countInDiff S U' U := by
  classical
  simp only [countInDiff]
  refine length_filter_le_add_of_imp S _ _ _ fun v hv ↦ ?_
  have h := of_decide_eq_true hv
  by_cases hvU' : v ∈ U'
  · exact Or.inr (decide_eq_true ⟨hvU', h.2⟩)
  · exact Or.inl (decide_eq_true ⟨h.1, hvU'⟩)

omit [FiniteDimensional ℝ V] in
/-- The sum (supremum) of two `k`-saturated subspaces is `k`-saturated. -/
theorem isSaturated_sup {S : List V} {k : ℕ} {W₁ W₂ : Submodule ℝ V}
    (h₁ : IsSaturated S k W₁) (h₂ : IsSaturated S k W₂) : IsSaturated S k (W₁ ⊔ W₂) := by
  intro U hU
  by_cases h1U : W₁ ≤ U
  · have h2U : ¬ W₂ ≤ U := fun h2U ↦ not_le_of_gt hU (sup_le h1U h2U)
    have hlt : W₂ ⊓ U < W₂ := lt_of_le_of_ne inf_le_left fun heq ↦ h2U (heq ▸ inf_le_right)
    calc k ≤ countInDiff S W₂ (W₂ ⊓ U) := h₂ _ hlt
      _ ≤ countInDiff S (W₁ ⊔ W₂) U := by
          classical
          simp only [countInDiff]
          refine length_filter_le_of_imp S _ _ fun v hv ↦ ?_
          have h := of_decide_eq_true hv
          have hnotU : v ∉ U := fun hvU ↦ h.2 ⟨h.1, hvU⟩
          exact decide_eq_true ⟨(le_sup_right : W₂ ≤ W₁ ⊔ W₂) h.1, hnotU⟩
  · have hlt : W₁ ⊓ U < W₁ := lt_of_le_of_ne inf_le_left fun heq ↦ h1U (heq ▸ inf_le_right)
    calc k ≤ countInDiff S W₁ (W₁ ⊓ U) := h₁ _ hlt
      _ ≤ countInDiff S (W₁ ⊔ W₂) U := by
          classical
          simp only [countInDiff]
          refine length_filter_le_of_imp S _ _ fun v hv ↦ ?_
          have h := of_decide_eq_true hv
          have hnotU : v ∉ U := fun hvU ↦ h.2 ⟨h.1, hvU⟩
          exact decide_eq_true ⟨(le_sup_left : W₁ ≤ W₁ ⊔ W₂) h.1, hnotU⟩

/-- Existence of a unique maximum `k`-saturated subspace of `V`. -/
theorem exists_max_isSaturated (S : List V) (k : ℕ) :
    ∃ W : Submodule ℝ V, IsSaturated S k W ∧ ∀ W' : Submodule ℝ V, IsSaturated S k W' → W' ≤ W := by
  classical
  let dims : Finset ℕ := (Finset.range (Module.finrank ℝ V + 1)).filter
    fun r ↦ ∃ W : Submodule ℝ V, IsSaturated S k W ∧ Module.finrank ℝ W = r
  have h0 : 0 ∈ dims := by
    simp only [dims, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, ⊥, isSaturated_bot S k, finrank_bot ℝ V⟩
  have hne : dims.Nonempty := ⟨0, h0⟩
  set rMax := dims.max' hne
  have hrMax : rMax ∈ dims := Finset.max'_mem dims hne
  simp only [dims, Finset.mem_filter, Finset.mem_range] at hrMax
  obtain ⟨_, W, hWsat, hWdim⟩ := hrMax
  refine ⟨W, hWsat, fun W' hW'sat ↦ ?_⟩
  have hsup := isSaturated_sup hWsat hW'sat
  have hsup_mem : Module.finrank ℝ (W ⊔ W' : Submodule ℝ V) ∈ dims := by
    simp only [dims, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Submodule.finrank_le _), W ⊔ W', hsup, rfl⟩
  have hdim_le : Module.finrank ℝ (W ⊔ W' : Submodule ℝ V) ≤ Module.finrank ℝ W := by
    rw [hWdim]
    exact Finset.le_max' dims _ hsup_mem
  have heq : W = W ⊔ W' := Submodule.eq_of_le_of_finrank_le le_sup_left hdim_le
  exact heq ▸ le_sup_right

/-- The unique maximum `k`-saturated subspace `V_k(S)` for a list of vectors `S`. -/
noncomputable def coreSubspace (S : List V) (k : ℕ) : Submodule ℝ V :=
  (exists_max_isSaturated S k).choose

/-- `coreSubspace S k` is `k`-saturated. -/
theorem isSaturated_coreSubspace (S : List V) (k : ℕ) : IsSaturated S k (coreSubspace S k) :=
  (exists_max_isSaturated S k).choose_spec.1

/-- Every `k`-saturated subspace is contained in `coreSubspace S k`. -/
theorem le_coreSubspace_of_isSaturated {S : List V} {k : ℕ} {W : Submodule ℝ V}
    (hW : IsSaturated S k W) : W ≤ coreSubspace S k :=
  (exists_max_isSaturated S k).choose_spec.2 W hW

/-- `coreSubspace S 0 = ⊤`. -/
@[simp]
theorem coreSubspace_zero (S : List V) : coreSubspace S 0 = ⊤ :=
  top_unique (le_coreSubspace_of_isSaturated (isSaturated_zero S ⊤))

/-- `coreSubspace S k` is antitone in `k`. -/
theorem coreSubspace_anti (S : List V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    coreSubspace S k₂ ≤ coreSubspace S k₁ :=
  le_coreSubspace_of_isSaturated fun U hU ↦ hk.trans (isSaturated_coreSubspace S k₂ U hU)

/-- For `k > S.length`, `coreSubspace S k = ⊥`. -/
theorem coreSubspace_eq_bot_of_gt_length {S : List V} {k : ℕ} (hk : S.length < k) :
    coreSubspace S k = ⊥ := by
  by_contra hne
  have hlt : (⊥ : Submodule ℝ V) < coreSubspace S k := bot_lt_iff_ne_bot.mpr hne
  have hge := isSaturated_coreSubspace S k ⊥ hlt
  have hle : countInDiff S (coreSubspace S k) ⊥ ≤ S.length := by
    classical
    exact List.length_filter_le _ _
  omega

/-- For `k ≥ 1`, `coreSubspace S k` is spanned by the subset of elements of `S` lying in it. -/
theorem coreSubspace_eq_span_mem {S : List V} {k : ℕ} (hk : 1 ≤ k) :
    coreSubspace S k = Submodule.span ℝ {v : V | v ∈ S ∧ v ∈ coreSubspace S k} := by
  set W := coreSubspace S k
  set U := Submodule.span ℝ {v : V | v ∈ S ∧ v ∈ W}
  have hUW : U ≤ W := Submodule.span_le.mpr fun _ hv ↦ hv.2
  refine le_antisymm ?_ hUW
  by_contra hnot
  have hlt : U < W := lt_of_le_of_ne hUW (fun heq ↦ hnot heq.symm.le)
  have hge := isSaturated_coreSubspace S k U hlt
  have h0 : countInDiff S W U = 0 := by
    classical
    rw [countInDiff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro v hv
    simp only [decide_eq_true_eq, not_and, not_not]
    intro hvW
    exact Submodule.subset_span ⟨hv, hvW⟩
  dsimp only [W] at h0
  omega

/-- Key counting bound: for `k ≥ 1`, at most `finrank ℝ V * (k - 1)` elements of `S` lie outside
`coreSubspace S k`. -/
theorem outside_coreSubspace_le (S : List V) {k : ℕ} (hk : 1 ≤ k) :
    countInDiff S ⊤ (coreSubspace S k) ≤ Module.finrank ℝ V * (k - 1) := by
  have hgen : ∀ n : ℕ, ∀ U : Submodule ℝ V, Module.finrank ℝ U ≤ n →
      countInDiff S U (coreSubspace S k) ≤ n * (k - 1) := by
    intro n
    induction n with
    | zero =>
      intro U hU
      have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      subst hUbot
      have h0 : countInDiff S ⊥ (coreSubspace S k) = 0 := by
        classical
        rw [countInDiff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro v _
        simp only [decide_eq_true_eq, not_and, not_not, Submodule.mem_bot]
        rintro rfl
        exact Submodule.zero_mem _
      omega
    | succ m ih =>
      intro U hU
      by_cases hsat : IsSaturated S k U
      · have hle : U ≤ coreSubspace S k := le_coreSubspace_of_isSaturated hsat
        have h0 : countInDiff S U (coreSubspace S k) = 0 := by
          classical
          rw [countInDiff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro v _
          simp only [decide_eq_true_eq, not_and, not_not]
          exact fun hvU ↦ hle hvU
        omega
      · simp only [IsSaturated, not_forall, not_le] at hsat
        obtain ⟨U', hU'lt, hdiff_lt⟩ := hsat
        have hdim_lt : Module.finrank ℝ U' < Module.finrank ℝ U :=
          Submodule.finrank_lt_finrank_of_lt hU'lt
        have hdim_le : Module.finrank ℝ U' ≤ m := by omega
        have hih := ih U' hdim_le
        have htri : countInDiff S U (coreSubspace S k) ≤
            countInDiff S U U' + countInDiff S U' (coreSubspace S k) :=
          countInDiff_triangle S U U' (coreSubspace S k)
        calc countInDiff S U (coreSubspace S k)
            ≤ countInDiff S U U' + countInDiff S U' (coreSubspace S k) := htri
          _ ≤ (k - 1) + m * (k - 1) := by omega
          _ = (m + 1) * (k - 1) := by ring
  exact hgen (Module.finrank ℝ V) ⊤ (by simp)

/-- **Neighbor Sandwich Lemma**: inserting one vector `r` into `S` to form `S'` satisfies
`coreSubspace S' (k + 1) ≤ coreSubspace S k ≤ coreSubspace S' k`. -/
theorem coreSubspace_insert_sandwich {pre suf : List V} (r : V) (k : ℕ) :
    coreSubspace (pre ++ r :: suf) (k + 1) ≤ coreSubspace (pre ++ suf) k ∧
    coreSubspace (pre ++ suf) k ≤ coreSubspace (pre ++ r :: suf) k := by
  have hcount : ∀ W U : Submodule ℝ V,
      countInDiff (pre ++ suf) W U ≤ countInDiff (pre ++ r :: suf) W U ∧
      countInDiff (pre ++ r :: suf) W U ≤ countInDiff (pre ++ suf) W U + 1 := by
    intro W U
    classical
    simp only [countInDiff, List.filter_append, List.filter_cons, List.length_append]
    split_ifs
    · simp; omega
    · simp
  constructor
  · refine le_coreSubspace_of_isSaturated fun U hU ↦ ?_
    have h1 := isSaturated_coreSubspace (pre ++ r :: suf) (k + 1) U hU
    have h2 := (hcount (coreSubspace (pre ++ r :: suf) (k + 1)) U).2
    omega
  · refine le_coreSubspace_of_isSaturated fun U hU ↦ ?_
    have h1 := isSaturated_coreSubspace (pre ++ suf) k U hU
    have h2 := (hcount (coreSubspace (pre ++ suf) k) U).1
    omega

/-- Dimension threshold `k_r(S) = max {k : ℕ | r ≤ finrank (coreSubspace S k)}` for `r ≥ 1`. -/
noncomputable def dimThreshold (S : List V) (r : ℕ) : ℕ := by
  classical
  exact (Finset.range (S.length + 1)).sup fun k ↦
    if r ≤ Module.finrank ℝ (coreSubspace S k) then k else 0

/-- Exact characterization of `dimThreshold S r` for `1 ≤ r ≤ finrank ℝ V`. -/
theorem le_dimThreshold_iff (S : List V) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Module.finrank ℝ V)
    (k : ℕ) :
    k ≤ dimThreshold S r ↔ r ≤ Module.finrank ℝ (coreSubspace S k) := by
  classical
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos (dimThreshold S r) with h0 | hpos
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [coreSubspace_zero, finrank_top]
      exact hr2
    · have hex : ∃ j ∈ Finset.range (S.length + 1),
          (if r ≤ Module.finrank ℝ (coreSubspace S j) then j else 0) = dimThreshold S r := by
        obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (S.length + 1))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          (fun j ↦ if r ≤ Module.finrank ℝ (coreSubspace S j) then j else 0)
        exact ⟨j, hj, hmax.symm⟩
      obtain ⟨j, _, hj⟩ := hex
      by_cases hrj : r ≤ Module.finrank ℝ (coreSubspace S j)
      · simp only [hrj, ↓reduceIte] at hj
        have hkj : k ≤ j := hj ▸ hk
        exact hrj.trans (Submodule.finrank_mono (coreSubspace_anti S hkj))
      · simp only [hrj, ↓reduceIte] at hj
        omega
  · intro hdim
    have hkl : k ≤ S.length := by
      by_contra hgt
      push Not at hgt
      rw [coreSubspace_eq_bot_of_gt_length hgt, finrank_bot] at hdim
      omega
    have hmem : k ∈ Finset.range (S.length + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup (f := fun j ↦
      if r ≤ Module.finrank ℝ (coreSubspace S j) then j else 0) hmem
    simpa [dimThreshold, hdim] using hle

/-- For `r > finrank ℝ V`, `dimThreshold S r = 0`. -/
theorem dimThreshold_eq_zero_of_gt_finrank (S : List V) {r : ℕ} (hr : Module.finrank ℝ V < r) :
    dimThreshold S r = 0 := by
  classical
  rw [dimThreshold]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ ↦ ?_)
  have hnot : ¬ r ≤ Module.finrank ℝ (coreSubspace S k) := by
    have := Submodule.finrank_le (coreSubspace S k)
    omega
  simp [hnot]

/-- `dimThreshold S r` is antitone in `r` for `1 ≤ r₁ ≤ r₂`. -/
theorem dimThreshold_anti (S : List V) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂) :
    dimThreshold S r₂ ≤ dimThreshold S r₁ := by
  by_cases hr₂ : r₂ ≤ Module.finrank ℝ V
  · rw [le_dimThreshold_iff S hr₁ (h.trans hr₂)]
    have h2 : r₂ ≤ Module.finrank ℝ (coreSubspace S (dimThreshold S r₂)) :=
      (le_dimThreshold_iff S (hr₁.trans h) hr₂ _).mp le_rfl
    exact h.trans h2
  · push Not at hr₂
    rw [dimThreshold_eq_zero_of_gt_finrank S hr₂]
    exact Nat.zero_le _

/-- Insertion sensitivity of `dimThreshold`: adding one element to `S` increases `dimThreshold S r`
by `0` or `1`. -/
theorem dimThreshold_insert {pre suf : List V} (r₀ : V) {r : ℕ} (hr1 : 1 ≤ r) :
    dimThreshold (pre ++ suf) r ≤ dimThreshold (pre ++ r₀ :: suf) r ∧
    dimThreshold (pre ++ r₀ :: suf) r ≤ dimThreshold (pre ++ suf) r + 1 := by
  by_cases hr2 : r ≤ Module.finrank ℝ V
  · constructor
    · rw [le_dimThreshold_iff _ hr1 hr2]
      have h1 : r ≤ Module.finrank ℝ (coreSubspace (pre ++ suf) (dimThreshold (pre ++ suf) r)) :=
        (le_dimThreshold_iff _ hr1 hr2 _).mp le_rfl
      exact h1.trans (Submodule.finrank_mono (coreSubspace_insert_sandwich r₀ _).2)
    · rcases Nat.eq_zero_or_pos (dimThreshold (pre ++ r₀ :: suf) r) with h0 | hpos
      · omega
      · have h1 : r ≤ Module.finrank ℝ
            (coreSubspace (pre ++ r₀ :: suf) (dimThreshold (pre ++ r₀ :: suf) r)) :=
          (le_dimThreshold_iff _ hr1 hr2 _).mp le_rfl
        have hpred : dimThreshold (pre ++ r₀ :: suf) r - 1 ≤ dimThreshold (pre ++ suf) r := by
          rw [le_dimThreshold_iff _ hr1 hr2]
          have hsand := (coreSubspace_insert_sandwich (pre := pre) (suf := suf) r₀
            (dimThreshold (pre ++ r₀ :: suf) r - 1)).1
          rw [Nat.sub_add_cancel hpos] at hsand
          exact h1.trans (Submodule.finrank_mono hsand)
        omega
  · push Not at hr2
    rw [dimThreshold_eq_zero_of_gt_finrank _ hr2, dimThreshold_eq_zero_of_gt_finrank _ hr2]
    omega

/-- Gap between consecutive dimension thresholds `g_r(S) = k_r(S) - k_{r+1}(S)`. -/
noncomputable def gapQuery (S : List V) (r : ℕ) : ℝ :=
  (dimThreshold S r : ℝ) - (dimThreshold S (r + 1) : ℝ)

/-- Every gap query `gapQuery S r` (`r ≥ 1`) has sensitivity at most `1` under `ListNeighbor`. -/
theorem gapQuery_sensitivity {S S' : List V} (h : ListNeighbor S S') {r : ℕ} (hr : 1 ≤ r) :
    |gapQuery S r - gapQuery S' r| ≤ 1 := by
  rcases listNeighbor_iff.mp h with ⟨pre, suf, r₀, rfl, rfl⟩ | ⟨pre, suf, r₀, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := dimThreshold_insert (pre := pre) (suf := suf) r₀ hr
    obtain ⟨h3, h4⟩ := dimThreshold_insert (pre := pre) (suf := suf) r₀ (r := r + 1) (by omega)
    have h1' : (dimThreshold (pre ++ suf) r : ℝ) ≤ dimThreshold (pre ++ r₀ :: suf) r :=
      Nat.cast_le.mpr h1
    have h2' : (dimThreshold (pre ++ r₀ :: suf) r : ℝ) ≤ dimThreshold (pre ++ suf) r + 1 := by
      exact_mod_cast h2
    have h3' : (dimThreshold (pre ++ suf) (r + 1) : ℝ) ≤ dimThreshold (pre ++ r₀ :: suf) (r + 1) :=
      Nat.cast_le.mpr h3
    have h4' : (dimThreshold (pre ++ r₀ :: suf) (r + 1) : ℝ) ≤
        dimThreshold (pre ++ suf) (r + 1) + 1 := by
      exact_mod_cast h4
    rw [gapQuery, gapQuery, abs_le]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := dimThreshold_insert (pre := pre) (suf := suf) r₀ hr
    obtain ⟨h3, h4⟩ := dimThreshold_insert (pre := pre) (suf := suf) r₀ (r := r + 1) (by omega)
    have h1' : (dimThreshold (pre ++ suf) r : ℝ) ≤ dimThreshold (pre ++ r₀ :: suf) r :=
      Nat.cast_le.mpr h1
    have h2' : (dimThreshold (pre ++ r₀ :: suf) r : ℝ) ≤ dimThreshold (pre ++ suf) r + 1 := by
      exact_mod_cast h2
    have h3' : (dimThreshold (pre ++ suf) (r + 1) : ℝ) ≤ dimThreshold (pre ++ r₀ :: suf) (r + 1) :=
      Nat.cast_le.mpr h3
    have h4' : (dimThreshold (pre ++ r₀ :: suf) (r + 1) : ℝ) ≤
        dimThreshold (pre ++ suf) (r + 1) + 1 := by
      exact_mod_cast h4
    rw [gapQuery, gapQuery, abs_le]
    constructor <;> linarith

/-- **Stability Lemma**: if `1 ≤ r ≤ finrank ℝ V` and the gap satisfies `gapQuery S r ≥ 3`,
then for every neighbor `S'` of `S`, `dimThreshold S r ≥ 1`, `dimThreshold S' r ≥ 1`, and
`coreSubspace S (dimThreshold S r) = coreSubspace S' (dimThreshold S' r)`. -/
theorem coreSubspace_stable_of_gap_ge_three {S S' : List V} (h : ListNeighbor S S')
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Module.finrank ℝ V) (hgap : 3 ≤ gapQuery S r) :
    1 ≤ dimThreshold S r ∧ 1 ≤ dimThreshold S' r ∧
      coreSubspace S (dimThreshold S r) = coreSubspace S' (dimThreshold S' r) := by
  have hgap_nat : dimThreshold S (r + 1) + 3 ≤ dimThreshold S r := by
    rw [gapQuery] at hgap
    have h1 : (dimThreshold S (r + 1) : ℝ) + 3 ≤ (dimThreshold S r : ℝ) := by linarith
    exact_mod_cast h1
  set m : ℕ := dimThreshold S (r + 1) + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hm_add_le : m + 1 ≤ dimThreshold S r := by omega
  have hm_sub_gt : dimThreshold S (r + 1) < m - 1 := by omega
  have hdim_m_add : r ≤ Module.finrank ℝ (coreSubspace S (m + 1)) :=
    (le_dimThreshold_iff S hr1 hr2 (m + 1)).mp hm_add_le
  have hdim_m_sub : Module.finrank ℝ (coreSubspace S (m - 1)) ≤ r := by
    by_cases hr1' : r + 1 ≤ Module.finrank ℝ V
    · by_contra hgt
      push Not at hgt
      have hle := (le_dimThreshold_iff S (by omega) hr1' (m - 1)).mpr hgt
      omega
    · have := Submodule.finrank_le (coreSubspace S (m - 1))
      omega
  have hle1 : coreSubspace S (m + 1) ≤ coreSubspace S (m - 1) :=
    coreSubspace_anti S (by omega)
  have heq_m : coreSubspace S (m + 1) = coreSubspace S (m - 1) :=
    Submodule.eq_of_le_of_finrank_le hle1 (hdim_m_sub.trans hdim_m_add)
  have hle_k : coreSubspace S (dimThreshold S r) ≤ coreSubspace S (m + 1) :=
    coreSubspace_anti S hm_add_le
  have hdim_k : r ≤ Module.finrank ℝ (coreSubspace S (dimThreshold S r)) :=
    (le_dimThreshold_iff S hr1 hr2 _).mp le_rfl
  have hdim_m_add_eq : Module.finrank ℝ (coreSubspace S (m + 1)) = r := by
    have : Module.finrank ℝ (coreSubspace S (m + 1)) ≤ r := by rw [heq_m]; exact hdim_m_sub
    omega
  have heq_S : coreSubspace S (dimThreshold S r) = coreSubspace S (m + 1) :=
    Submodule.eq_of_le_of_finrank_le hle_k (hdim_m_add_eq ▸ hdim_k)
  -- Neighbor sandwich traps `coreSubspace S' m` between `coreSubspace S (m + 1)` and `m - 1`
  have hsand : coreSubspace S (m + 1) ≤ coreSubspace S' m ∧
      coreSubspace S' m ≤ coreSubspace S (m - 1) := by
    rcases listNeighbor_iff.mp h with ⟨pre, suf, r₀, rfl, rfl⟩ | ⟨pre, suf, r₀, rfl, rfl⟩
    · refine ⟨(coreSubspace_anti _ (by omega)).trans (coreSubspace_insert_sandwich r₀ m).2, ?_⟩
      have hs := (coreSubspace_insert_sandwich (pre := pre) (suf := suf) r₀ (m - 1)).1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hs
    · refine ⟨(coreSubspace_insert_sandwich r₀ m).1,
        (coreSubspace_insert_sandwich r₀ m).2.trans (coreSubspace_anti _ (by omega))⟩
  have heq_S'm : coreSubspace S' m = coreSubspace S (m + 1) :=
    le_antisymm (hsand.2.trans heq_m.symm.le) hsand.1
  have hm_le_k' : m ≤ dimThreshold S' r := by
    rw [le_dimThreshold_iff S' hr1 hr2 m, heq_S'm]
    exact hdim_m_add
  have hle_k' : coreSubspace S' (dimThreshold S' r) ≤ coreSubspace S' m :=
    coreSubspace_anti S' hm_le_k'
  have hdim_k' : r ≤ Module.finrank ℝ (coreSubspace S' (dimThreshold S' r)) :=
    (le_dimThreshold_iff S' hr1 hr2 _).mp le_rfl
  have heq_S' : coreSubspace S' (dimThreshold S' r) = coreSubspace S' m :=
    Submodule.eq_of_le_of_finrank_le hle_k' (by rw [heq_S'm, hdim_m_add_eq]; exact hdim_k')
  refine ⟨by omega, by omega, ?_⟩
  rw [heq_S, heq_S', heq_S'm]

end CoreSubspace

/-! ### The Private Linear-Equation Sanitization Mechanism (Theorem C) -/

/-- Singletons are measurable in `Option (Fin n)` under `TauCeti`'s `Option` measurable space. -/
private local instance instMeasurableSingletonClassOptionFin (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n)) where
  measurableSet_singleton x := by
    cases x with
    | none => exact Option.measurableSet_none
    | some i =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton i)

/-- The subspace selected by the sanitizer given an `AboveThreshold` outcome
`o : Option (Fin (d + 1))`: maps `some j` to `coreSubspace S (dimThreshold S (d + 1 - j))` if
`dimThreshold ≥ 1` (else `⊥`), and `none` to `⊥`. -/
noncomputable def selectCoreSubspace {d : ℕ} (ℐ : LinearEqSystem d)
    (o : Option (Fin (d + 1))) : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  match o with
  | none => ⊥
  | some j =>
    let S := ℐ.map eqToHomVec
    let r := d + 1 - j.1
    if 1 ≤ dimThreshold S r then coreSubspace S (dimThreshold S r) else ⊥

/-- Threshold used by `sanitizeSubspace`: `T = 3 + (6 / ε) * log (4 (d + 1) / δ)`. -/
noncomputable def sanitizeThreshold (d : ℕ) (ε δ : ℝ) : ℝ :=
  3 + (6 / ε) * Real.log (4 * ((d : ℝ) + 1) / δ)

/-- Query stream `j ↦ gapQuery (ℐ.map eqToHomVec) (d + 1 - j)` indexed by `j : Fin (d + 1)`. -/
noncomputable def sanitizeQueries (d : ℕ) : Fin (d + 1) → LinearEqSystem d → ℝ :=
  fun j ℐ ↦ gapQuery (ℐ.map eqToHomVec) (d + 1 - j.1)

/-- Private subspace sanitizer outputting a subspace `W ≤ ℝᵈ⁺¹` (equipped with the discrete
measurable space `⊤` so every predicate on output subspaces is measurable). -/
noncomputable def sanitizeSubspace {d : ℕ} (ε δ : ℝ) (ℐ : LinearEqSystem d) :
    @Measure (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) ⊤ :=
  let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
  (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ).map
    (selectCoreSubspace ℐ)

/-- `sanitizeSubspace ε δ ℐ` is a probability measure whenever `ε > 0`. -/
theorem isProbabilityMeasure_sanitizeSubspace {d : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (ℐ : LinearEqSystem d) :
    let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
    IsProbabilityMeasure (sanitizeSubspace ε δ ℐ) := by
  let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
  have hprob := isProbabilityMeasure_aboveThresholdNoise (d + 1) hε
  have hprob_at : IsProbabilityMeasure
      (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ) := by
    rw [aboveThresholdMechanism_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_aboveThresholdIndex _ _ _).aemeasurable).mpr hprob
  have hsel : Measurable (selectCoreSubspace ℐ) := fun _ _ ↦ (Set.to_countable _).measurableSet
  rw [sanitizeSubspace]
  exact (Measure.isProbabilityMeasure_map_iff hsel.aemeasurable).mpr hprob_at

/-- **Privacy of `sanitizeSubspace`**: for `ε > 0` and `0 < δ ≤ 1`, `sanitizeSubspace ε δ` is
`(ε, δ)`-differentially private under `ListNeighbor` (with respect to the discrete σ-algebra `⊤`,
hence also for any measurable post-processing such as `canonicalBasisSystem`). -/
theorem sanitizeSubspace_dp {d : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    @MeasDifferentiallyPrivate (LinearEqSystem d)
      (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) ⊤
      ListNeighbor (sanitizeSubspace ε δ) ε δ := by
  let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
  have hprob := isProbabilityMeasure_aboveThresholdNoise (d + 1) hε
  have hdp_at := aboveThresholdMechanism_dp (q := sanitizeQueries d) (Adj := ListNeighbor)
    (sanitizeThreshold d ε δ) hε (fun j x y hxy ↦
      gapQuery_sensitivity (hxy.map eqToHomVec) (by omega))
  rw [measDifferentiallyPrivate_iff]
  intro ℐ ℐ' hℐ F hF
  have hsel_meas : ∀ K : LinearEqSystem d, Measurable (selectCoreSubspace K) := fun _ _ _ ↦
    (Set.to_countable _).measurableSet
  rw [sanitizeSubspace, sanitizeSubspace,
      Measure.map_apply (hsel_meas ℐ) hF,
      Measure.map_apply (hsel_meas ℐ') hF]
  -- Split outcomes into good indices (`none` or `some j` with `gap ≥ 3`) and bad indices
  set Bad : Set (Option (Fin (d + 1))) :=
    {o | ∃ j : Fin (d + 1), o = some j ∧ sanitizeQueries d j ℐ < 3}
  have hBad_meas : MeasurableSet Bad := (Set.to_countable _).measurableSet
  set Good : Set (Option (Fin (d + 1))) := (selectCoreSubspace ℐ ⁻¹' F) \ Bad
  have hGood_meas : MeasurableSet Good := (Set.to_countable _).measurableSet
  have hsub_good : Good ⊆ selectCoreSubspace ℐ' ⁻¹' F := by
    intro o ho
    obtain ⟨hoF, hoNotBad⟩ := ho
    cases o with
    | none => simpa [selectCoreSubspace] using hoF
    | some j =>
      have hgap3 : 3 ≤ sanitizeQueries d j ℐ := by
        by_contra hlt
        push Not at hlt
        exact hoNotBad ⟨j, rfl, hlt⟩
      have hstab := coreSubspace_stable_of_gap_ge_three (hℐ.map eqToHomVec)
        (r := d + 1 - j.1) (by omega)
        (by rw [finrank_euclideanSpace_fin]; omega) hgap3
      have heq : selectCoreSubspace ℐ (some j) = selectCoreSubspace ℐ' (some j) := by
        simp only [selectCoreSubspace, hstab.1, hstab.2.1, ↓reduceIte, hstab.2.2]
      change selectCoreSubspace ℐ' (some j) ∈ F
      rw [← heq]
      exact hoF
  -- Bound probability of `Bad` under `ℐ` by `δ / 2 ≤ δ`
  have hbad_le : aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ Bad ≤
      ENNReal.ofReal δ := by
    have hBad_union : Bad ⊆ ⋃ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦
        sanitizeQueries d j ℐ < 3), ({some j} : Set (Option (Fin (d + 1)))) := by
      rintro o ⟨j, rfl, hlt⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) rfl
    have hsingle_bad : ∀ j : Fin (d + 1), sanitizeQueries d j ℐ < 3 →
        (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ).real
          {some j} ≤ δ / (2 * ((d : ℝ) + 1)) := by
      intro j hlt
      rw [aboveThresholdMechanism_eq_map, measureReal_def,
          Measure.map_apply (measurable_aboveThresholdIndex _ _ _) (measurableSet_singleton _),
          ← measureReal_def]
      set L : ℝ := Real.log (4 * ((d : ℝ) + 1) / δ)
      have hL_pos : 0 ≤ L := Real.log_nonneg (by
        rw [one_le_div hδ0]; linarith [Nat.cast_nonneg (α := ℝ) d])
      have hsub_ev : aboveThresholdIndex (sanitizeQueries d) (sanitizeThreshold d ε δ) ℐ ⁻¹'
          {some j} ⊆
          {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < -ω.1} ∪
          {ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} := by
        intro ω hω
        have hge := ((aboveThresholdIndex_eq_some_iff _ _ _ _ _).mp hω).1
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        have hT : sanitizeThreshold d ε δ = 3 + (6 / ε) * L := rfl
        rw [hT] at hge
        have : (6 / ε) * L = (2 / ε) * L + (4 / ε) * L := by ring
        linarith
      have h1 : (aboveThresholdNoise (d + 1) ε).real
          {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < -ω.1} ≤ δ / (4 * ((d : ℝ) + 1)) := by
        have hset : {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < -ω.1} ⊆
            Set.Iic (-((2 / ε) * L)) ×ˢ Set.univ := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω
          simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true]
          linarith
        calc (aboveThresholdNoise (d + 1) ε).real
              {ω | (2 / ε) * L < -ω.1}
            ≤ (aboveThresholdNoise (d + 1) ε).real (Set.Iic (-((2 / ε) * L)) ×ˢ Set.univ) :=
              measureReal_mono hset
          _ = (laplaceMeasure 0 (2 / ε)).real (Set.Iic (-((2 / ε) * L))) := by
              have (_ : Fin (d + 1)) : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
                isProbabilityMeasure_laplaceMeasure (by positivity) 0
              rw [aboveThresholdNoise_eq_prod, measureReal_def, Measure.prod_prod, measure_univ,
                  mul_one, ← measureReal_def]
          _ = Real.exp (-((2 / ε) * L) / (2 / ε)) / 2 :=
              laplaceMeasure_zero_Iic_neg (by positivity) (by positivity)
          _ = δ / (8 * ((d : ℝ) + 1)) := by
              have hne : (2 / ε : ℝ) ≠ 0 := by positivity
              rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
              field_simp; ring
          _ ≤ δ / (4 * ((d : ℝ) + 1)) := by
              refine div_le_div_of_nonneg_left hδ0.le (by positivity) ?_
              linarith [Nat.cast_nonneg (α := ℝ) d]
      have h2 : (aboveThresholdNoise (d + 1) ε).real
          {ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} ≤ δ / (4 * ((d : ℝ) + 1)) := by
        have hmp2 : MeasurePreserving (fun ω : ℝ × (Fin (d + 1) → ℝ) ↦ ω.2 j)
            (aboveThresholdNoise (d + 1) ε) (laplaceMeasure 0 (4 / ε)) := by
          have : IsProbabilityMeasure (laplaceMeasure 0 (2 / ε)) :=
            isProbabilityMeasure_laplaceMeasure (by positivity) 0
          have : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
            isProbabilityMeasure_laplaceMeasure (by positivity) 0
          rw [aboveThresholdNoise_eq_prod]
          exact (measurePreserving_eval (fun _ : Fin (d + 1) ↦ laplaceMeasure 0 (4 / ε)) j).comp
            measurePreserving_snd
        have hpre : {ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} =
            (fun ω : ℝ × (Fin (d + 1) → ℝ) ↦ ω.2 j) ⁻¹' Set.Ioi ((4 / ε) * L) := rfl
        rw [hpre, measureReal_def, hmp2.measure_preimage measurableSet_Ioi.nullMeasurableSet,
            ← measureReal_def, laplaceMeasure_zero_Ioi (by positivity) (by positivity)]
        have hne : (4 / ε : ℝ) ≠ 0 := by positivity
        rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
        have hval : (4 * ((d : ℝ) + 1) / δ)⁻¹ / 2 = δ / (8 * ((d : ℝ) + 1)) := by
          field_simp; ring
        rw [hval]
        refine div_le_div_of_nonneg_left hδ0.le (by positivity) ?_
        linarith [Nat.cast_nonneg (α := ℝ) d]
      calc (aboveThresholdNoise (d + 1) ε).real
            (aboveThresholdIndex (sanitizeQueries d) (sanitizeThreshold d ε δ) ℐ ⁻¹' {some j})
          ≤ (aboveThresholdNoise (d + 1) ε).real
              ({ω | (2 / ε) * L < -ω.1} ∪ {ω | (4 / ε) * L < ω.2 j}) := measureReal_mono hsub_ev
        _ ≤ (aboveThresholdNoise (d + 1) ε).real {ω | (2 / ε) * L < -ω.1} +
              (aboveThresholdNoise (d + 1) ε).real {ω | (4 / ε) * L < ω.2 j} :=
            measureReal_union_le _ _
        _ ≤ δ / (4 * ((d : ℝ) + 1)) + δ / (4 * ((d : ℝ) + 1)) := add_le_add h1 h2
        _ = δ / (2 * ((d : ℝ) + 1)) := by field_simp; ring
    have hprob_at : IsProbabilityMeasure
        (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ) := by
      rw [aboveThresholdMechanism_eq_map]
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_aboveThresholdIndex _ _ _).aemeasurable).mpr hprob
    have hfin : aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ Bad ≠
        ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ).real Bad
        ≤ (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ).real
            (⋃ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ sanitizeQueries d j ℐ < 3),
              ({some j} : Set (Option (Fin (d + 1))))) :=
            measureReal_mono hBad_union (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ sanitizeQueries d j ℐ < 3),
            (aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ).real
              {some j} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ sanitizeQueries d j ℐ < 3),
            (δ / (2 * ((d : ℝ) + 1))) :=
          Finset.sum_le_sum fun j hj ↦ hsingle_bad j (Finset.mem_filter.mp hj).2
      _ ≤ (d + 1 : ℝ) * (δ / (2 * ((d : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.filter (fun j : Fin (d + 1) ↦
              sanitizeQueries d j ℐ < 3)).card ≤ d + 1 := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (d + 1))) _
          exact_mod_cast hcard
      _ = δ / 2 := by field_simp
      _ ≤ δ := by linarith
  calc aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ
        (selectCoreSubspace ℐ ⁻¹' F)
      ≤ aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ
          (Good ∪ Bad) := measure_mono fun o ho ↦ by
            by_cases hb : o ∈ Bad
            · exact Or.inr hb
            · exact Or.inl ⟨ho, hb⟩
    _ ≤ aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ Good +
          aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ Bad :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp ε) *
          aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ' Good +
          ENNReal.ofReal δ := by
        have h1 := hdp_at.measure_le hℐ hGood_meas
        rw [ENNReal.ofReal_zero, add_zero] at h1
        exact add_le_add h1 hbad_le
    _ ≤ ENNReal.ofReal (Real.exp ε) *
          aboveThresholdMechanism (sanitizeQueries d) (sanitizeThreshold d ε δ) ε ℐ'
            (selectCoreSubspace ℐ' ⁻¹' F) + ENNReal.ofReal δ := by
        gcongr

/-- Every subspace output by `selectCoreSubspace ℐ o` is spanned by a subset of equations in `ℐ`,
so every solution to `ℐ` is deterministically a solution to `canonicalBasisSystem W`. -/
theorem selectCoreSubspace_eq_span_subset {d : ℕ} (ℐ : LinearEqSystem d)
    (o : Option (Fin (d + 1))) :
    selectCoreSubspace ℐ o =
      Submodule.span ℝ {v | v ∈ ℐ.map eqToHomVec ∧ v ∈ selectCoreSubspace ℐ o} := by
  cases o with
  | none =>
    simp only [selectCoreSubspace, Submodule.mem_bot]
    symm
    exact Submodule.span_eq_bot.mpr fun _ hv ↦ hv.2
  | some j =>
    simp only [selectCoreSubspace]
    split_ifs with h1
    · exact coreSubspace_eq_span_mem h1
    · simp only [Submodule.mem_bot]
      symm
      exact Submodule.span_eq_bot.mpr fun _ hv ↦ hv.2

/-- **Utility of `sanitizeSubspace` (Theorem `thm:sanitize` / Theorem C of Kaplan et al.,
`main.tex:855-870`)**: for `ε > 0`, `0 < δ ≤ 1`, and any system of linear equations `ℐ` in `ℝᵈ`,
with probability at least `1 - δ`, the output subspace `W` (and its canonical basis
`𝒪 = canonicalBasisSystem W`) satisfies:
1. `W` is spanned by a subset of equations in `ℐ`, hence every solution to `ℐ` solves `𝒪`.
2. Every solution to `𝒪` satisfies all but at most
   `(d + 1)² * (3 + (12 / ε) * log (4 (d + 1) / δ))` equations in `ℐ`. -/
theorem sanitizeSubspace_utility {d : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ℐ : LinearEqSystem d) :
    let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
    (1 - δ) ≤ (sanitizeSubspace ε δ ℐ).real
      {W | W = Submodule.span ℝ {v | v ∈ ℐ.map eqToHomVec ∧ v ∈ W} ∧
        (∀ x, SatisfiesSystem ℐ x → SatisfiesSystem (canonicalBasisSystem W) x) ∧
        (∀ x, SatisfiesSystem (canonicalBasisSystem W) x →
          (eqViolatedCount ℐ x : ℝ) ≤
            ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / δ)))} := by
  let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
  have hprob := isProbabilityMeasure_aboveThresholdNoise (d + 1) hε
  set L : ℝ := Real.log (4 * ((d : ℝ) + 1) / δ)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by
    rw [one_le_div hδ0]; linarith [Nat.cast_nonneg (α := ℝ) d])
  -- Good noise event E: |ρ| ≤ (2/ε) L and ∀ j, |ν j| ≤ (4/ε) L
  set E : Set (ℝ × (Fin (d + 1) → ℝ)) :=
    {ω | |ω.1| ≤ (2 / ε) * L ∧ ∀ j : Fin (d + 1), |ω.2 j| ≤ (4 / ε) * L}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = {ω : ℝ × (Fin (d + 1) → ℝ) | |ω.1| ≤ (2 / ε) * L} ∩
        ⋂ j : Fin (d + 1), {ω : ℝ × (Fin (d + 1) → ℝ) | |ω.2 j| ≤ (4 / ε) * L} := by
      ext ω; simp [E]
    rw [hE_eq]
    refine MeasurableSet.inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
      (MeasurableSet.iInter fun j ↦
        measurableSet_le (continuous_abs.measurable.comp
          ((measurable_pi_apply (a := j)).comp
            (measurable_snd (α := ℝ) (β := Fin (d + 1) → ℝ)))) measurable_const)
  -- Step 1: P(Eᶜ) ≤ δ
  have hEc_le : (aboveThresholdNoise (d + 1) ε).real Eᶜ ≤ δ := by
    have hsub : Eᶜ ⊆
        {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < ω.1} ∪
        {ω : ℝ × (Fin (d + 1) → ℝ) | ω.1 ≤ -((2 / ε) * L)} ∪
        ⋃ j : Fin (d + 1),
          ({ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} ∪
           {ω : ℝ × (Fin (d + 1) → ℝ) | ω.2 j ≤ -((4 / ε) * L)}) := by
      intro ω hω
      simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
      rcases hω with h1 | ⟨j, hj⟩
      · rcases lt_abs.mp h1 with hp | hn
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (show ω.1 ≤ -((2 / ε) * L) by linarith))
      · refine Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rcases lt_abs.mp hj with hp | hn
        · exact Or.inl hp
        · exact Or.inr (show ω.2 j ≤ -((4 / ε) * L) by linarith)
    have hrho_pos : (aboveThresholdNoise (d + 1) ε).real
        {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < ω.1} = δ / (8 * ((d : ℝ) + 1)) := by
      have (_ : Fin (d + 1)) : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
        isProbabilityMeasure_laplaceMeasure (by positivity) 0
      have hset : {ω : ℝ × (Fin (d + 1) → ℝ) | (2 / ε) * L < ω.1} =
          Set.Ioi ((2 / ε) * L) ×ˢ Set.univ := by ext ω; simp
      rw [hset, aboveThresholdNoise_eq_prod, measureReal_def, Measure.prod_prod, measure_univ,
          mul_one, ← measureReal_def, laplaceMeasure_zero_Ioi (by positivity) (by positivity)]
      have hne : (2 / ε : ℝ) ≠ 0 := by positivity
      rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring
    have hrho_neg : (aboveThresholdNoise (d + 1) ε).real
        {ω : ℝ × (Fin (d + 1) → ℝ) | ω.1 ≤ -((2 / ε) * L)} = δ / (8 * ((d : ℝ) + 1)) := by
      have (_ : Fin (d + 1)) : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
        isProbabilityMeasure_laplaceMeasure (by positivity) 0
      have hset : {ω : ℝ × (Fin (d + 1) → ℝ) | ω.1 ≤ -((2 / ε) * L)} =
          Set.Iic (-((2 / ε) * L)) ×ˢ Set.univ := by ext ω; simp
      rw [hset, aboveThresholdNoise_eq_prod, measureReal_def, Measure.prod_prod, measure_univ,
          mul_one, ← measureReal_def, laplaceMeasure_zero_Iic_neg (by positivity) (by positivity)]
      have hne : (2 / ε : ℝ) ≠ 0 := by positivity
      rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring
    have hnu_j : ∀ j : Fin (d + 1),
        (aboveThresholdNoise (d + 1) ε).real
          ({ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} ∪
           {ω : ℝ × (Fin (d + 1) → ℝ) | ω.2 j ≤ -((4 / ε) * L)}) ≤
          δ / (4 * ((d : ℝ) + 1)) := by
      intro j
      have : IsProbabilityMeasure (laplaceMeasure 0 (2 / ε)) :=
        isProbabilityMeasure_laplaceMeasure (by positivity) 0
      have hmp : MeasurePreserving (fun ω : ℝ × (Fin (d + 1) → ℝ) ↦ ω.2 j)
          (aboveThresholdNoise (d + 1) ε) (laplaceMeasure 0 (4 / ε)) := by
        have : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
          isProbabilityMeasure_laplaceMeasure (by positivity) 0
        rw [aboveThresholdNoise_eq_prod]
        exact (measurePreserving_eval (fun _ : Fin (d + 1) ↦ laplaceMeasure 0 (4 / ε)) j).comp
          measurePreserving_snd
      have hp1 : (aboveThresholdNoise (d + 1) ε).real
          {ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} = δ / (8 * ((d : ℝ) + 1)) := by
        rw [show {ω : ℝ × (Fin (d + 1) → ℝ) | (4 / ε) * L < ω.2 j} =
              (fun ω : ℝ × (Fin (d + 1) → ℝ) ↦ ω.2 j) ⁻¹' Set.Ioi ((4 / ε) * L) from rfl,
            measureReal_def, hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
            ← measureReal_def, laplaceMeasure_zero_Ioi (by positivity) (by positivity)]
        have hne : (4 / ε : ℝ) ≠ 0 := by positivity
        rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp; ring
      have hp2 : (aboveThresholdNoise (d + 1) ε).real
          {ω : ℝ × (Fin (d + 1) → ℝ) | ω.2 j ≤ -((4 / ε) * L)} = δ / (8 * ((d : ℝ) + 1)) := by
        rw [show {ω : ℝ × (Fin (d + 1) → ℝ) | ω.2 j ≤ -((4 / ε) * L)} =
              (fun ω : ℝ × (Fin (d + 1) → ℝ) ↦ ω.2 j) ⁻¹' Set.Iic (-((4 / ε) * L)) from rfl,
            measureReal_def, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
            ← measureReal_def, laplaceMeasure_zero_Iic_neg (by positivity) (by positivity)]
        have hne : (4 / ε : ℝ) ≠ 0 := by positivity
        rw [neg_div, mul_div_cancel_left₀ _ hne, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp; ring
      calc (aboveThresholdNoise (d + 1) ε).real _
          ≤ (aboveThresholdNoise (d + 1) ε).real
              {ω | (4 / ε) * L < ω.2 j} +
            (aboveThresholdNoise (d + 1) ε).real
              {ω | ω.2 j ≤ -((4 / ε) * L)} := measureReal_union_le _ _
        _ = δ / (4 * ((d : ℝ) + 1)) := by rw [hp1, hp2]; field_simp; ring
    calc (aboveThresholdNoise (d + 1) ε).real Eᶜ
        ≤ (aboveThresholdNoise (d + 1) ε).real _ := measureReal_mono hsub
      _ ≤ (aboveThresholdNoise (d + 1) ε).real
            ({ω | (2 / ε) * L < ω.1} ∪ {ω | ω.1 ≤ -((2 / ε) * L)}) +
          (aboveThresholdNoise (d + 1) ε).real
            (⋃ j : Fin (d + 1),
              ({ω | (4 / ε) * L < ω.2 j} ∪ {ω | ω.2 j ≤ -((4 / ε) * L)})) :=
          measureReal_union_le _ _
      _ ≤ ((aboveThresholdNoise (d + 1) ε).real {ω | (2 / ε) * L < ω.1} +
           (aboveThresholdNoise (d + 1) ε).real {ω | ω.1 ≤ -((2 / ε) * L)}) +
          ∑ j : Fin (d + 1), (aboveThresholdNoise (d + 1) ε).real
            ({ω | (4 / ε) * L < ω.2 j} ∪ {ω | ω.2 j ≤ -((4 / ε) * L)}) :=
          add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _)
      _ ≤ (δ / (8 * ((d : ℝ) + 1)) + δ / (8 * ((d : ℝ) + 1))) +
          ∑ _j : Fin (d + 1), (δ / (4 * ((d : ℝ) + 1))) :=
          add_le_add (by rw [hrho_pos, hrho_neg]) (Finset.sum_le_sum fun j _ ↦ hnu_j j)
      _ = δ / (4 * ((d : ℝ) + 1)) + δ / 4 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp; ring
      _ ≤ δ := by
          have h1 : δ / (4 * ((d : ℝ) + 1)) ≤ δ / 4 := by
            refine div_le_div_of_nonneg_left hδ0.le (by positivity) ?_
            linarith [Nat.cast_nonneg (α := ℝ) d]
          linarith
  -- Step 2: Every ω ∈ E yields a subspace satisfying all three properties
  set Target : Set (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
    {W | W = Submodule.span ℝ {v | v ∈ ℐ.map eqToHomVec ∧ v ∈ W} ∧
      (∀ x, SatisfiesSystem ℐ x → SatisfiesSystem (canonicalBasisSystem W) x) ∧
      (∀ x, SatisfiesSystem (canonicalBasisSystem W) x →
        (eqViolatedCount ℐ x : ℝ) ≤
          ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / δ)))}
  have hE_sub : E ⊆ (selectCoreSubspace ℐ ∘
      aboveThresholdIndex (sanitizeQueries d) (sanitizeThreshold d ε δ) ℐ) ⁻¹' Target := by
    intro ω hω
    set o := aboveThresholdIndex (sanitizeQueries d) (sanitizeThreshold d ε δ) ℐ ω
    set W := selectCoreSubspace ℐ o
    set S := ℐ.map eqToHomVec
    have hspan : W = Submodule.span ℝ {v | v ∈ S ∧ v ∈ W} :=
      selectCoreSubspace_eq_span_subset ℐ o
    have hsol1 : ∀ x, SatisfiesSystem ℐ x → SatisfiesSystem (canonicalBasisSystem W) x := by
      intro x hx
      rw [satisfiesSystem_canonicalBasisSystem_iff]
      intro w hw
      rw [hspan] at hw
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
          rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      intro v hv
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hv.1
      exact (satisfiesEq_iff_inner_eq_zero ab x).mp (hx ab hab)
    have hviol_le : ∀ x, SatisfiesSystem (canonicalBasisSystem W) x →
        eqViolatedCount ℐ x ≤ countInDiff S ⊤ W := by
      intro x hx
      have horth := (satisfiesSystem_canonicalBasisSystem_iff W x).mp hx
      classical
      simp only [eqViolatedCount, countInDiff, S, List.filter_map, List.length_map]
      refine length_filter_le_of_imp ℐ _ _ fun ab hab ↦ ?_
      have hnsat : ¬ SatisfiesEq ab x := of_decide_eq_true hab
      have hnotW : eqToHomVec ab ∉ W := fun hin ↦
        hnsat ((satisfiesEq_iff_inner_eq_zero ab x).mpr (horth _ hin))
      exact decide_eq_true ⟨Submodule.mem_top, hnotW⟩
    -- Bound `countInDiff S ⊤ W` using all non-halting indices above `o`
    have hgap_bound : ∀ j : Fin (d + 1),
        sanitizeQueries d j ℐ + ω.2 j < sanitizeThreshold d ε δ + ω.1 →
        sanitizeQueries d j ℐ ≤ 3 + (12 / ε) * L := by
      intro j hlt
      have h1 : -((2 / ε) * L) ≤ ω.1 ∧ ω.1 ≤ (2 / ε) * L := abs_le.mp hω.1
      have h2 : -((4 / ε) * L) ≤ ω.2 j ∧ ω.2 j ≤ (4 / ε) * L := abs_le.mp (hω.2 j)
      have hT : sanitizeThreshold d ε δ = 3 + (6 / ε) * L := rfl
      have hsum : (6 / ε) * L + (2 / ε) * L + (4 / ε) * L = (12 / ε) * L := by ring
      linarith
    have hcount_bound : (countInDiff S ⊤ W : ℝ) ≤ ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * L) := by
      have hfinV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
        finrank_euclideanSpace_fin
      -- Telescope `dimThreshold S (r + 1) = ∑_{j < i} gapQuery`
      have htelescope : ∀ m : ℕ, m ≤ d + 1 →
          (dimThreshold S (d + 2 - m) : ℝ) =
            ∑ k : Fin m, gapQuery S (d + 1 - k.1) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [dimThreshold_eq_zero_of_gt_finrank S (r := d + 2) (by rw [hfinV]; omega)]
        | succ m' ih =>
          intro hm
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (by omega), gapQuery]
          have h1 : d + 2 - (m' + 1) = d + 1 - m' := by omega
          have h2 : d + 1 - m' + 1 = d + 2 - m' := by omega
          rw [h1, h2]
          ring
      cases ho : o with
      | none =>
        have hprev := (aboveThresholdIndex_eq_none_iff _ _ _ _).mp ho
        have hWbot : W = ⊥ := by simp [W, ho, selectCoreSubspace]
        have hk1 : (dimThreshold S 1 : ℝ) ≤ ((d : ℝ) + 1) * (3 + (12 / ε) * L) := by
          have ht := htelescope (d + 1) le_rfl
          have hsub1 : d + 2 - (d + 1) = 1 := by omega
          rw [hsub1] at ht
          rw [ht]
          calc ∑ k : Fin (d + 1), gapQuery S (d + 1 - k.1)
              ≤ ∑ _k : Fin (d + 1), (3 + (12 / ε) * L) :=
                Finset.sum_le_sum fun k _ ↦ hgap_bound k (hprev k)
            _ = ((d : ℝ) + 1) * (3 + (12 / ε) * L) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
        have hcore_bot : coreSubspace S (dimThreshold S 1 + 1) = ⊥ := by
          by_contra hne
          have hpos : 1 ≤ Module.finrank ℝ (coreSubspace S (dimThreshold S 1 + 1)) :=
            Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0))
          have hle := (le_dimThreshold_iff S le_rfl (by rw [hfinV]; omega) _).mpr hpos
          omega
        have hout := outside_coreSubspace_le S (k := dimThreshold S 1 + 1) (by omega)
        rw [hcore_bot, hfinV, Nat.add_sub_cancel] at hout
        rw [hWbot]
        calc (countInDiff S ⊤ ⊥ : ℝ)
            ≤ ((d + 1 : ℕ) * dimThreshold S 1 : ℕ) := by exact_mod_cast hout
          _ = ((d : ℝ) + 1) * (dimThreshold S 1 : ℝ) := by push_cast; ring
          _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * (3 + (12 / ε) * L)) :=
              mul_le_mul_of_nonneg_left hk1 (by positivity)
          _ = ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * L) := by ring
      | some j =>
        have hprev := ((aboveThresholdIndex_eq_some_iff _ _ _ _ _).mp ho).2
        set r := d + 1 - j.1
        have hr1 : 1 ≤ r := by omega
        have hr2 : r ≤ d + 1 := by omega
        have hkr1 : (dimThreshold S (r + 1) : ℝ) ≤ ((d : ℝ) + 1) * (3 + (12 / ε) * L) := by
          have ht := htelescope j.1 (by omega)
          have hsub_r : d + 2 - j.1 = r + 1 := by omega
          rw [hsub_r] at ht
          rw [ht]
          calc ∑ k : Fin j.1, gapQuery S (d + 1 - k.1)
              ≤ ∑ _k : Fin j.1, (3 + (12 / ε) * L) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                let k' : Fin (d + 1) := ⟨k.1, by omega⟩
                exact hgap_bound k' (hprev k' k.2)
            _ = (j.1 : ℝ) * (3 + (12 / ε) * L) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 1) * (3 + (12 / ε) * L) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (by omega : j.1 ≤ d + 1)
        -- Key: `coreSubspace S (dimThreshold S (r + 1) + 1) ≤ W`
        have hle_W : coreSubspace S (dimThreshold S (r + 1) + 1) ≤ W := by
          set k1 := dimThreshold S (r + 1) + 1
          by_cases hk_le : k1 ≤ dimThreshold S r
          · have h1 : 1 ≤ dimThreshold S r := by omega
            have hW_eq : W = coreSubspace S (dimThreshold S r) := by
              dsimp only [W, r] at h1 ⊢
              rw [ho]
              simp only [selectCoreSubspace, S, h1, ↓reduceIte]
            rw [hW_eq]
            have hdim1 : Module.finrank ℝ (coreSubspace S k1) ≤ r := by
              by_cases hr1' : r + 1 ≤ d + 1
              · by_contra hgt
                push Not at hgt
                have hle' := (le_dimThreshold_iff S (by omega) (by rw [hfinV]; omega) k1).mpr hgt
                change k1 ≤ dimThreshold S (r + 1) at hle'
                omega
              · have := Submodule.finrank_le (coreSubspace S k1)
                rw [hfinV] at this; omega
            have hdim2 : r ≤ Module.finrank ℝ (coreSubspace S (dimThreshold S r)) :=
              (le_dimThreshold_iff S hr1 (by rw [hfinV]; omega) _).mp le_rfl
            exact (Submodule.eq_of_le_of_finrank_le (coreSubspace_anti S hk_le)
              (hdim1.trans hdim2)).symm.le
          · push Not at hk_le
            exfalso
            have hge_halted := ((aboveThresholdIndex_eq_some_iff _ _ _ _ _).mp ho).1
            have h1 : -((2 / ε) * L) ≤ ω.1 := (abs_le.mp hω.1).1
            have h2 : ω.2 j ≤ (4 / ε) * L := (abs_le.mp (hω.2 j)).2
            have hT : sanitizeThreshold d ε δ = 3 + (6 / ε) * L := rfl
            have hgap_ge3 : 3 ≤ sanitizeQueries d j ℐ := by
              have h6 : (6 / ε) * L = (2 / ε) * L + (4 / ε) * L := by ring
              linarith
            have hq_def : sanitizeQueries d j ℐ =
                (dimThreshold S r : ℝ) - (dimThreshold S (r + 1) : ℝ) := rfl
            have hlt_real : (dimThreshold S r : ℝ) < (dimThreshold S (r + 1) : ℝ) + 1 := by
              exact_mod_cast hk_le
            linarith
        have hout := outside_coreSubspace_le S (k := dimThreshold S (r + 1) + 1) (by omega)
        rw [hfinV, Nat.add_sub_cancel] at hout
        have hmono : countInDiff S ⊤ W ≤
            countInDiff S ⊤ (coreSubspace S (dimThreshold S (r + 1) + 1)) :=
          countInDiff_mono le_rfl hle_W
        calc (countInDiff S ⊤ W : ℝ)
            ≤ ((d + 1 : ℕ) * dimThreshold S (r + 1) : ℕ) := by exact_mod_cast hmono.trans hout
          _ = ((d : ℝ) + 1) * (dimThreshold S (r + 1) : ℝ) := by push_cast; ring
          _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * (3 + (12 / ε) * L)) :=
              mul_le_mul_of_nonneg_left hkr1 (by positivity)
          _ = ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * L) := by ring
    exact ⟨hspan, hsol1, fun x hx ↦
      (Nat.cast_le.mpr (hviol_le x hx)).trans hcount_bound⟩
  -- Conclude via P(E) = 1 - P(Eᶜ) ≥ 1 - δ
  have hmap : (sanitizeSubspace ε δ ℐ).real Target =
      (aboveThresholdNoise (d + 1) ε).real
        ((selectCoreSubspace ℐ ∘
          aboveThresholdIndex (sanitizeQueries d) (sanitizeThreshold d ε δ) ℐ) ⁻¹' Target) := by
    have hsel : Measurable (selectCoreSubspace ℐ) := fun _ _ ↦ (Set.to_countable _).measurableSet
    have hT_meas : MeasurableSet Target := MeasurableSpace.measurableSet_top
    rw [sanitizeSubspace, aboveThresholdMechanism_eq_map,
        Measure.map_map hsel (measurable_aboveThresholdIndex _ _ _),
        measureReal_def,
        Measure.map_apply (hsel.comp (measurable_aboveThresholdIndex _ _ _)) hT_meas,
        ← measureReal_def]
  rw [hmap]
  calc 1 - δ ≤ 1 - (aboveThresholdNoise (d + 1) ε).real Eᶜ := by linarith
    _ = (aboveThresholdNoise (d + 1) ε).real E := by
        rw [probReal_compl_eq_one_sub hE_meas]; ring
    _ ≤ (aboveThresholdNoise (d + 1) ε).real _ := measureReal_mono hE_sub

end Papers.arxiv_2507_10946
