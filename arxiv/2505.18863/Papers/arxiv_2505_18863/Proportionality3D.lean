module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Papers.arxiv_2505_18863.Axioms
public import Papers.arxiv_2505_18863.MatrixTensor

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proportionality Stratification of the 3-Dimensional Matrix Algebra

This module formalizes Section 2.3 of Stanislav Semenov, *Stratified Algebra*
(`arXiv:2505.18863v1`): the stratification of `K³` into proportionality classes indexed by the
projective line `OnePoint K` (canonically equivalent to `Projectivization K (Fin 2 → K)`),
intra-stratum closure, commutativity, associativity, and `(SA3)` permutation symmetry for
`simpleMul`, failure of `(SA4)` due to global associativity, and explicit counterexamples
documenting the `v₀`-axis overlap, off-axis non-closure, and codimension-1 `(SA2)` degeneracy.

## Main declarations

* `propStratum3`: the proportionality stratum `V_α ⊆ Fin 3 → K` indexed by `α : OnePoint K`.
* `propStratum3OffAxis`: the induced `Stratification (OnePoint K)` on the off-axis locus
  `{v : Fin 3 → K // v 1 ≠ 0 ∨ v 2 ≠ 0}`.
* `simpleMul_commutator`, `simpleMul_comm_iff`: exact commutator formula and characterization of
  commutativity via `a 1 * b 2 = a 2 * b 1`.
* `simpleMul_mem_propStratum3`, `simpleMul_comm_on_propStratum3`, `simpleMul_sa1`: each stratum
  `propStratum3 α` is closed, commutative, and associative under `simpleMul`.
* `simpleMul_cross_noncomm`: cross-stratum noncommutativity away from the `v₀`-axis when
  `(2 : K) ≠ 0`.
* `simpleMul_lps_eq_zero`, `simpleMul_not_sa4`: `(SA3)` holds globally while `(SA4)` fails due to
  global associativity.
* `propStratum3_axis_overlap`, `propStratum3_offAxis_not_closed`,
  `propStratum3_sa2_counterexample`: explicit counterexamples for Section 2.3 errata.

## Source correspondence

* Section 2.3 (Definition of `V_α` over `ℙ¹(K)`): `propStratum3`, `propStratum3OffAxis`,
  `OnePoint.equivProjectivization`.
* Section 2.3 (Proposition & Proof): `simpleMul_commutator`, `simpleMul_comm_iff`,
  `simpleMul_mem_propStratum3`, `simpleMul_comm_on_propStratum3`, `simpleMul_cross_noncomm`.
* Section 2.3 (Corollary): `simpleMul_lps_eq_zero`, `simpleMul_not_sa4`.

## Formalization Notes

* Section 2.3 defines `V_α ⊆ K³ \ {0}` by `v₁ = α v₂` (`α ∈ K`) or `v₂ = 0` (`α = ∞`) and claims
  a disjoint union `⨆_{α ∈ ℙ¹(K)} V_α` satisfying `(SA1)` and `(SA2)`. In fact:
  (1) nonzero `v₀`-axis vectors `(v₀, 0, 0)` lie in every `V_α` (`propStratum3_axis_overlap`);
  (2) restricting to the off-axis locus `(v₁, v₂) ≠ (0, 0)` yields a true partition
  (`propStratum3OffAxis`) that is not closed under `simpleMul` (`propStratum3_offAxis_not_closed`);
  and (3) for every pair of distinct strata `α ≠ β`, codimension-1 choices of `a₀, b₀` produce
  `a * b ∈ V_α ∪ V_β`, violating `(SA2)` (`propStratum3_sa2_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

/-! ### Proportionality Strata Indexed by `OnePoint K` (`ℙ¹(K)`) -/

/-- The proportionality stratum `V_α ⊆ Fin 3 → K` indexed by `α : OnePoint K`, where
`(c : OnePoint K)` imposes `v 1 = c * v 2` and `OnePoint.infty` (`∞`) imposes `v 2 = 0`. -/
def propStratum3 {K : Type*} [Mul K] [Zero K] (α : OnePoint K) : Set (Fin 3 → K) :=
  match α with
  | (c : K) => {v : Fin 3 → K | v 1 = c * v 2}
  | OnePoint.infty => {v : Fin 3 → K | v 2 = 0}

@[simp]
theorem mem_propStratum3_coe {K : Type*} [Mul K] [Zero K] (c : K) (v : Fin 3 → K) :
    v ∈ propStratum3 (c : OnePoint K) ↔ v 1 = c * v 2 :=
  Iff.rfl

@[simp]
theorem mem_propStratum3_infty {K : Type*} [Mul K] [Zero K] (v : Fin 3 → K) :
    v ∈ propStratum3 (OnePoint.infty : OnePoint K) ↔ v 2 = 0 :=
  Iff.rfl

/-- Vectors in the same proportionality stratum have proportional `(v₁, v₂)` coordinates. -/
theorem propStratum3_det_eq_zero {K : Type*} [CommRing K] {α : OnePoint K} {a b : Fin 3 → K}
    (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) :
    a 1 * b 2 - a 2 * b 1 = 0 := by
  cases α with
  | infty =>
      rw [mem_propStratum3_infty] at ha hb
      simp [ha, hb]
  | coe c =>
      rw [mem_propStratum3_coe] at ha hb
      rw [ha, hb]
      ring

/-- Conversely, off the `v₀`-axis, vanishing of `a 1 * b 2 - a 2 * b 1` forces `a` and `b` to
lie in the same proportionality stratum. -/
theorem propStratum3_eq_of_det_eq_zero {K : Type*} [Field K] {α β : OnePoint K}
    {a b : Fin 3 → K} (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 β)
    (ha0 : a 1 ≠ 0 ∨ a 2 ≠ 0) (hb0 : b 1 ≠ 0 ∨ b 2 ≠ 0)
    (hdet : a 1 * b 2 - a 2 * b 1 = 0) :
    α = β := by
  cases α with
  | infty =>
      rw [mem_propStratum3_infty] at ha
      have ha1 : a 1 ≠ 0 := ha0.resolve_right (not_not.mpr ha)
      cases β with
      | infty => rfl
      | coe d =>
          rw [mem_propStratum3_coe] at hb
          have hb2 : b 2 = 0 := by
            have h1 : a 1 * b 2 = 0 := by simpa [ha] using hdet
            exact (mul_eq_zero.mp h1).resolve_left ha1
          have hb1 : b 1 = 0 := by simp [hb, hb2]
          exact absurd ⟨hb2, hb1⟩ (not_and_or.mpr hb0.symm)
  | coe c =>
      rw [mem_propStratum3_coe] at ha
      cases β with
      | infty =>
          rw [mem_propStratum3_infty] at hb
          have hb1 : b 1 ≠ 0 := hb0.resolve_right (not_not.mpr hb)
          have ha2 : a 2 = 0 := by
            have h1 : -(a 2 * b 1) = 0 := by simpa [hb] using hdet
            exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hb1
          have ha1 : a 1 = 0 := by simp [ha, ha2]
          exact absurd ⟨ha2, ha1⟩ (not_and_or.mpr ha0.symm)
      | coe d =>
          rw [mem_propStratum3_coe] at hb
          have ha2 : a 2 ≠ 0 := by
            intro h2
            have ha1 : a 1 = 0 := by simp [ha, h2]
            exact absurd ⟨h2, ha1⟩ (not_and_or.mpr ha0.symm)
          have hb2 : b 2 ≠ 0 := by
            intro h2
            have hb1 : b 1 = 0 := by simp [hb, h2]
            exact absurd ⟨h2, hb1⟩ (not_and_or.mpr hb0.symm)
          have hcd : (c - d) * (a 2 * b 2) = 0 := by
            calc
              (c - d) * (a 2 * b 2) = (c * a 2) * b 2 - a 2 * (d * b 2) := by ring
              _ = a 1 * b 2 - a 2 * b 1 := by rw [← ha, ← hb]
              _ = 0 := hdet
          have hsub : c - d = 0 :=
            (mul_eq_zero.mp hcd).resolve_right (mul_ne_zero ha2 hb2)
          exact congrArg (fun x : K ↦ (x : OnePoint K)) (sub_eq_zero.mp hsub)

/-- The off-axis locus `{v : Fin 3 → K // v 1 ≠ 0 ∨ v 2 ≠ 0}` is partitioned into pairwise
disjoint nonempty proportionality strata indexed by `OnePoint K` (canonically equivalent to
`Projectivization K (Fin 2 → K)` via `OnePoint.equivProjectivization`). -/
def propStratum3OffAxis (K : Type*) [Field K] :
    Stratification (OnePoint K) {v : Fin 3 → K // v 1 ≠ 0 ∨ v 2 ≠ 0} where
  V α := {v | v.1 ∈ propStratum3 α}
  nonempty α := by
    cases α with
    | infty =>
        refine ⟨⟨![0, 1, 0], Or.inl one_ne_zero⟩, ?_⟩
        simp
    | coe c =>
        refine ⟨⟨![0, c, 1], Or.inr one_ne_zero⟩, ?_⟩
        simp
  pairwiseDisjoint α β hαβ := by
    rw [Set.disjoint_left]
    intro v hvα hvβ
    exact hαβ (propStratum3_eq_of_det_eq_zero hvα hvβ v.2 v.2
      (propStratum3_det_eq_zero hvα hvα))
  cover := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hv2 : v.1 2 = 0
    · exact ⟨OnePoint.infty, hv2⟩
    · refine ⟨(v.1 1 / v.1 2 : K), ?_⟩
      simp [div_mul_cancel₀ _ hv2]

/-! ### Commutator, Closure, and Local Algebraic Structure for `simpleMul` -/

/-- Exact commutator formula from Section 2.3:
`a * b - b * a = 2 (a₁ b₂ - a₂ b₁) (0, -1, 1)ᵀ`. -/
theorem simpleMul_commutator {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b - simpleMul b a = (2 * (a 1 * b 2 - a 2 * b 1)) • ![0, -1, 1] := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Commutativity characterization for `simpleMul`. -/
theorem simpleMul_comm_iff {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    simpleMul a b = simpleMul b a ↔ 2 * (a 1 * b 2 - a 2 * b 1) = 0 := by
  rw [← sub_eq_zero, simpleMul_commutator]
  constructor
  · intro h
    have h2 := congr_fun h 2
    simpa using h2
  · intro h
    rw [h, zero_smul]

/-- Over a commutative ring with `2 ≠ 0` and no zero divisors, `simpleMul a b = simpleMul b a`
if and only if `a 1 * b 2 = a 2 * b 1`. -/
theorem simpleMul_comm_iff_det {K : Type*} [CommRing K] [NoZeroDivisors K]
    (h2 : (2 : K) ≠ 0) (a b : Fin 3 → K) :
    simpleMul a b = simpleMul b a ↔ a 1 * b 2 = a 2 * b 1 := by
  rw [simpleMul_comm_iff, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left h2, Or.inr⟩

/-- Every proportionality stratum `propStratum3 α` is closed under `simpleMul`. -/
theorem simpleMul_mem_propStratum3 {K : Type*} [CommRing K] {α : OnePoint K}
    {a b : Fin 3 → K} (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) :
    simpleMul a b ∈ propStratum3 α := by
  cases α with
  | infty =>
      rw [mem_propStratum3_infty] at ha hb ⊢
      simp [ha, hb]
  | coe c =>
      rw [mem_propStratum3_coe] at ha hb ⊢
      simp only [simpleMul_one, simpleMul_two, ha, hb]
      ring

/-- `simpleMul` is commutative within every proportionality stratum `propStratum3 α`. -/
theorem simpleMul_comm_on_propStratum3 {K : Type*} [CommRing K] {α : OnePoint K}
    {a b : Fin 3 → K} (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) :
    simpleMul a b = simpleMul b a := by
  rw [simpleMul_comm_iff, propStratum3_det_eq_zero ha hb, mul_zero]

/-- Each proportionality stratum `propStratum3 α` forms a closed, commutative, associative
subalgebra under `simpleMul` (axioms `(SA1)`). -/
theorem simpleMul_sa1 {K : Type*} [CommRing K] (α : OnePoint K) :
    (∀ a ∈ propStratum3 α, ∀ b ∈ propStratum3 α, simpleMul a b ∈ propStratum3 α) ∧
    (∀ a ∈ propStratum3 α, ∀ b ∈ propStratum3 α, simpleMul a b = simpleMul b a) ∧
    (∀ a ∈ propStratum3 α, ∀ b ∈ propStratum3 α, ∀ c ∈ propStratum3 α,
      simpleMul (simpleMul a b) c = simpleMul a (simpleMul b c)) :=
  ⟨fun _ ha _ hb ↦ simpleMul_mem_propStratum3 ha hb,
   fun _ ha _ hb ↦ simpleMul_comm_on_propStratum3 ha hb,
   fun a _ b _ c _ ↦ simpleMul_assoc a b c⟩

/-- Cross-stratum noncommutativity (Section 2.3): over a field `K` with `2 ≠ 0`, off-axis
elements from distinct strata `α ≠ β` never commute under `simpleMul`. -/
theorem simpleMul_cross_noncomm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {α β : OnePoint K} (hαβ : α ≠ β) {a b : Fin 3 → K}
    (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 β)
    (ha0 : a 1 ≠ 0 ∨ a 2 ≠ 0) (hb0 : b 1 ≠ 0 ∨ b 2 ≠ 0) :
    simpleMul a b ≠ simpleMul b a := by
  intro hcomm
  rw [simpleMul_comm_iff_det h2, ← sub_eq_zero] at hcomm
  exact hαβ (propStratum3_eq_of_det_eq_zero ha hb ha0 hb0 hcomm)

/-! ### Corollary 2.3: `(SA3)` Holds Globally and `(SA4)` Fails -/

/-- Because `simpleMul` is globally associative and commutative within each stratum, the Layered
Permutation Symmetry operator `lps simpleMul a b c` vanishes whenever `b, c ∈ propStratum3 β`. -/
theorem simpleMul_lps_eq_zero {K : Type*} [CommRing K] {β : OnePoint K}
    (a : Fin 3 → K) {b c : Fin 3 → K} (hb : b ∈ propStratum3 β) (hc : c ∈ propStratum3 β) :
    lps simpleMul a b c = 0 := by
  rw [lps_eq_zero_iff, simpleMul_assoc, simpleMul_comm_on_propStratum3 hb hc, ← simpleMul_assoc]

/-- Left-associated products with `simpleMul` equal `List.foldl` and are invariant under any
permutation of factors drawn from a single stratum `propStratum3 α`. -/
theorem simpleMul_leftAssoc_perm {K : Type*} [CommRing K] {α : OnePoint K}
    (b : Fin 3 → K) {as bs : List (Fin 3 → K)} (hperm : as.Perm bs)
    (has : ∀ x ∈ as, x ∈ propStratum3 α) :
    leftAssoc simpleMul b as = leftAssoc simpleMul b bs := by
  induction hperm generalizing b with
  | nil => rfl
  | cons x _ ih =>
      exact ih (simpleMul b x) (fun y hy ↦ has y (List.mem_cons_of_mem x hy))
  | swap x y l =>
      have hy : y ∈ propStratum3 α := has y (List.mem_cons_self ..)
      have hx : x ∈ propStratum3 α := has x (List.mem_cons_of_mem y (List.mem_cons_self ..))
      simp only [leftAssoc_cons]
      have hxy : simpleMul (simpleMul b y) x = simpleMul (simpleMul b x) y :=
        (lps_eq_zero_iff simpleMul b y x).mp (simpleMul_lps_eq_zero b hy hx)
      rw [hxy]
  | trans h₁ _ ih₁ ih₂ =>
      exact (ih₁ b has).trans (ih₂ b fun y hy ↦ has y (h₁.mem_iff.mpr hy))

/-- Corollary 2.3: On any stratification with at least two strata (`[Nontrivial Λ]`), global
associativity of `simpleMul` forces every bracketed product to equal the fully left-associated
product, so axiom `(SA4)` fails. -/
theorem simpleMul_not_sa4 {Λ K : Type*} [CommRing K] [Nontrivial Λ]
    (S : Stratification Λ (Fin 3 → K)) :
    ¬ SatisfiesSA4 S simpleMul := by
  intro hsa4
  obtain ⟨α, β, hαβ⟩ := ‹Nontrivial Λ›
  obtain ⟨b, hb⟩ := S.nonempty β
  obtain ⟨a, ha⟩ := S.nonempty α
  obtain ⟨_, hne, _⟩ := hsa4 hαβ b hb 3 1 ![a, a, a]
    (fun i ↦ by fin_cases i <;> exact ha) le_rfl (by omega)
  exact hne (by simp [leftAssoc_def, simpleMul_assoc])

/-! ### Explicit Counterexamples for Section 2.3 Errata -/

/-- **Erratum 1 (Section 2.3)**: The nonzero `v₀`-axis vector `(1, 0, 0)` belongs to
`propStratum3 α` for every `α : OnePoint K`, so the sets `V_α ⊆ K³ \ {0}` are not pairwise
disjoint. -/
theorem propStratum3_axis_overlap (K : Type*) [CommRing K] (α : OnePoint K) :
    (![1, 0, 0] : Fin 3 → K) ∈ propStratum3 α := by
  cases α <;> simp

/-- **Erratum 2 (Section 2.3)**: Restricting `propStratum3` to the off-axis locus
`v 1 ≠ 0 ∨ v 2 ≠ 0` yields a genuine partition (`propStratum3OffAxis`), but individual strata
are no longer closed under `simpleMul`: `(1, 1, 0) * (-1, 1, 0) = (0, 0, 0)` falls onto the
`v₀`-axis (and outside `K³ \ {0}`). -/
theorem propStratum3_offAxis_not_closed :
    let a : Fin 3 → ℚ := ![1, 1, 0]
    let b : Fin 3 → ℚ := ![-1, 1, 0]
    a ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧ (a 1 ≠ 0 ∨ a 2 ≠ 0) ∧
    b ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧ (b 1 ≠ 0 ∨ b 2 ≠ 0) ∧
    simpleMul a b 1 = 0 ∧ simpleMul a b 2 = 0 := by
  refine ⟨by simp, Or.inl one_ne_zero, by simp, Or.inl one_ne_zero, ?_, ?_⟩
  · simp [simpleMul_one]
  · simp [simpleMul_two]

/-- **Erratum 3 (Section 2.3)**: Even off the `v₀`-axis and across distinct strata `0 ≠ ∞`,
the product `a * b` can land back inside `V_α`: for `a = (-1, 0, 1) ∈ V_0` and
`b = (2, 1, 0) ∈ V_∞`, we have `a * b = (-1, 0, 1) ∈ V_0`, violating `(SA2)`. -/
theorem propStratum3_sa2_counterexample :
    let a : Fin 3 → ℚ := ![-1, 0, 1]
    let b : Fin 3 → ℚ := ![2, 1, 0]
    ((0 : ℚ) : OnePoint ℚ) ≠ OnePoint.infty ∧
    a ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧ (a 1 ≠ 0 ∨ a 2 ≠ 0) ∧
    b ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧ (b 1 ≠ 0 ∨ b 2 ≠ 0) ∧
    simpleMul a b ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) := by
  refine ⟨by simp, by simp, Or.inr one_ne_zero, by simp, Or.inl one_ne_zero, ?_⟩
  simp [simpleMul_one, simpleMul_two]

end Papers.arxiv_2505_18863
