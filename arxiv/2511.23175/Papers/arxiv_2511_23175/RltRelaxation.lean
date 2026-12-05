module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23175.BilinearFormulation

/-!
# First-Level RLT Convex Relaxation `(R)` from Tables 1 and 2

This module formalizes the first-level Reformulation–Linearization Technique (RLT) relaxation `(R)`
from Section 3.2 of Chandra and Tawarmalani (`arXiv:2511.23175v1`,
`Manuscript.tex`, lines 1903–2125):

- The extended variable space (`RltLinearVars`, `RltPoint`), Table 1 linearized product constraints
  (`rltTableConstraints`), feasible set (`rltFeasible`), linear objective (`rltObj`), and optimal
  value (`rltStar`) of `(R)` in Equation `(20)`.
- The canonical quadratic lift (`rltExactLift`, `rltObj_rltExactLift`,
  `rltExactLift_mem_rltFeasible`) and the relaxation underestimate `R* ≤ ν*` (`rltStar_le_nuStar`).
- Convexity and closedness of `rltFeasible` (`convex_rltFeasible`, `isClosed_rltFeasible`).

## Main declarations

* `Papers.«arxiv-2511.23175».RltLinearVars`, `RltPoint`, `rltTableConstraints`, `rltFeasible`,
  `rltObj`, `rltStar`: RLT relaxation `(R)` from `(20)` and Tables 1–2.
* `Papers.«arxiv-2511.23175».rltExactLift`, `rltObj_rltExactLift`,
  `rltExactLift_mem_rltFeasible`, `rltStar_le_nuStar`: quadratic lift and `R* ≤ ν*`.
* `Papers.«arxiv-2511.23175».convex_rltFeasible`, `isClosed_rltFeasible`: convexity and closedness
  of the RLT feasible polyhedron.

## Source correspondence

* Equations `(20)` and Tables 1–2 (`\label{eq:Convex_relax_bilenear_formulation}`,
  `\label{Table:RLT_product_constraints}`, `\label{Table:RLT_linearizing_variable}`,
  lines 1912–2119): `rltTableConstraints`, `rltFeasible`, `rltObj`, `rltStar`, `rltExactLift`,
  `rltStar_le_nuStar`, `convex_rltFeasible`, `isClosed_rltFeasible`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### First-level RLT relaxation `(R)` from Tables 1 and 2 -/

section RltRelaxationDefs

/-- Linearizing variables `ζ = (Tw, xw, θw, sw)` representing products with `w'`. -/
abbrev RltLinearVars (ιk ιn : Type*) :=
  (ιn → ιn → ℝ) × (ιk → ιn → ℝ) × (ιn → ιn → ℝ) × (ιn → ℝ)

/-- Extended variable space `(ψ, ζ) = ((x, T), (s, θ), w', (Tw, xw, θw, sw))` for the
first-level RLT relaxation. -/
abbrev RltPoint (ιk ιn : Type*) :=
  ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ) × RltLinearVars ιk ιn

variable {ιl ιk ιn : Type*}

/-- Linearized product constraints defining the first-level RLT relaxation. -/
def rltTableConstraints [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) (u : RltPoint ιk ιn) : Prop :=
  let x := u.1.1
  let T := u.1.2
  let s := u.2.1.1
  let θ := u.2.1.2
  let w' := u.2.2.1
  let Tw := u.2.2.2.1
  let xw := u.2.2.2.2.1
  let θw := u.2.2.2.2.2.1
  let sw := u.2.2.2.2.2.2
  (∀ i j, 0 ≤ θw i j + sw j * p i - Tw i j * p i) ∧
  (∀ i j, 0 ≤ (θ i + s * p i - T i * p i) - (θw i j + sw j * p i - Tw i j * p i)) ∧
  (∀ i, ∑ j, (θw i j * p j + sw j * p i * p j - Tw i j * p i * p j) =
    (1 - γ) * (θ i + s * p i - T i * p i)) ∧
  (∀ i j, 0 ≤ θw i j) ∧
  (∀ i j, θw i j ≤ θ i) ∧
  (∀ i, ∑ j, θw i j * p j = (1 - γ) * θ i) ∧
  (∀ r j, ∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j ≤ 0) ∧
  (∀ r j, (∑ l, A r l * x l + ∑ i, B r i * T i - c r) -
    (∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j) ≤ 0) ∧
  (∀ r, ∑ l, ∑ j, A r l * xw l j * p j + ∑ i, ∑ j, B r i * Tw i j * p j -
    c r * ∑ j, w' j * p j =
    (1 - γ) * (∑ l, A r l * x l + ∑ i, B r i * T i - c r))

/-- Unfolding identity for `rltTableConstraints`. -/
lemma rltTableConstraints_def [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) (u : RltPoint ιk ιn) :
    rltTableConstraints p γ A B c u =
      ((∀ i j, 0 ≤ u.2.2.2.2.2.1 i j + u.2.2.2.2.2.2 j * p i - u.2.2.2.1 i j * p i) ∧
      (∀ i j, 0 ≤ (u.2.1.2 i + u.2.1.1 * p i - u.1.2 i * p i) -
        (u.2.2.2.2.2.1 i j + u.2.2.2.2.2.2 j * p i - u.2.2.2.1 i j * p i)) ∧
      (∀ i, ∑ j, (u.2.2.2.2.2.1 i j * p j + u.2.2.2.2.2.2 j * p i * p j -
          u.2.2.2.1 i j * p i * p j) =
        (1 - γ) * (u.2.1.2 i + u.2.1.1 * p i - u.1.2 i * p i)) ∧
      (∀ i j, 0 ≤ u.2.2.2.2.2.1 i j) ∧
      (∀ i j, u.2.2.2.2.2.1 i j ≤ u.2.1.2 i) ∧
      (∀ i, ∑ j, u.2.2.2.2.2.1 i j * p j = (1 - γ) * u.2.1.2 i) ∧
      (∀ r j, ∑ l, A r l * u.2.2.2.2.1 l j + ∑ i, B r i * u.2.2.2.1 i j - c r * u.2.2.1 j ≤ 0) ∧
      (∀ r j, (∑ l, A r l * u.1.1 l + ∑ i, B r i * u.1.2 i - c r) -
        (∑ l, A r l * u.2.2.2.2.1 l j + ∑ i, B r i * u.2.2.2.1 i j - c r * u.2.2.1 j) ≤ 0) ∧
      (∀ r, ∑ l, ∑ j, A r l * u.2.2.2.2.1 l j * p j + ∑ i, ∑ j, B r i * u.2.2.2.1 i j * p j -
        c r * ∑ j, u.2.2.1 j * p j =
        (1 - γ) * (∑ l, A r l * u.1.1 l + ∑ i, B r i * u.1.2 i - c r))) :=
  rfl

/-- Feasible region of the first-level RLT relaxation. -/
def rltFeasible [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) : Set (RltPoint ιk ιn) :=
  {u | u.1 ∈ jointPolytope A B c ∧ u.2.1 ∈ stPolytope p u.1.2 ∧
    u.2.2.1 ∈ weightPolytope p γ ∧ rltTableConstraints p γ A B c u}

/-- Unfolding identity for `rltFeasible`. -/
lemma rltFeasible_def [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    rltFeasible p γ A B c =
      {u | u.1 ∈ jointPolytope A B c ∧ u.2.1 ∈ stPolytope p u.1.2 ∧
        u.2.2.1 ∈ weightPolytope p γ ∧ rltTableConstraints p γ A B c u} :=
  rfl

/-- Membership characterization for `rltFeasible`. -/
@[simp, grind =]
lemma mem_rltFeasible_iff [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} {γ : ℝ}
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ} {u : RltPoint ιk ιn} :
    u ∈ rltFeasible p γ A B c ↔
      u.1 ∈ jointPolytope A B c ∧ u.2.1 ∈ stPolytope p u.1.2 ∧
        u.2.2.1 ∈ weightPolytope p γ ∧ rltTableConstraints p γ A B c u :=
  Iff.rfl

/-- Linear objective function of the first-level RLT relaxation:
`(\gamma - \alpha)⁻¹ * ((1 - \alpha) * s + \sum_i (\theta_i - T^w_{ii} p_i))`. -/
noncomputable def rltObj [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (u : RltPoint ιk ιn) : ℝ :=
  (γ - α)⁻¹ * ((1 - α) * u.2.1.1 + ∑ i, (u.2.1.2 i - u.2.2.2.1 i i * p i))

/-- Unfolding identity for `rltObj`. -/
lemma rltObj_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (u : RltPoint ιk ιn) :
    rltObj p α γ u =
      (γ - α)⁻¹ * ((1 - α) * u.2.1.1 + ∑ i, (u.2.1.2 i - u.2.2.2.1 i i * p i)) :=
  rfl

/-- Optimal value $\mathrm{R}^*$ of the first-level RLT relaxation. -/
noncomputable def rltStar [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) : ℝ :=
  sInf (rltObj p α γ '' rltFeasible p γ A B c)

/-- Unfolding identity for `rltStar`. -/
lemma rltStar_def [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    rltStar p α γ A B c = sInf (rltObj p α γ '' rltFeasible p γ A B c) :=
  rfl

/-- Canonical quadratic lift `ψ ↦ (ψ, ζ(ψ))` from `bilinearFeasible` into `RltPoint`. -/
def rltExactLift (ψ : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) : RltPoint ιk ιn :=
  (ψ.1, ψ.2.1, ψ.2.2,
    (fun i j ↦ ψ.1.2 i * ψ.2.2 j,
     fun l j ↦ ψ.1.1 l * ψ.2.2 j,
     fun i j ↦ ψ.2.1.2 i * ψ.2.2 j,
     fun j ↦ ψ.2.1.1 * ψ.2.2 j))

/-- Unfolding identity for `rltExactLift`. -/
lemma rltExactLift_def (ψ : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) :
    rltExactLift ψ =
      (ψ.1, ψ.2.1, ψ.2.2,
        (fun i j ↦ ψ.1.2 i * ψ.2.2 j,
         fun l j ↦ ψ.1.1 l * ψ.2.2 j,
         fun i j ↦ ψ.2.1.2 i * ψ.2.2 j,
         fun j ↦ ψ.2.1.1 * ψ.2.2 j)) :=
  rfl

/-- Objective preservation along `rltExactLift`:
`rltObj p α γ (rltExactLift ψ) = bilinearObj p α γ ψ`. -/
lemma rltObj_rltExactLift [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (ψ : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)) :
    rltObj p α γ (rltExactLift ψ) = bilinearObj p α γ ψ := by
  simp only [rltObj_def, rltExactLift_def, bilinearObj_def, dualInnerObj_def,
    Finset.sum_sub_distrib]
  congr 1
  have heq : ∑ i, ψ.1.2 i * ψ.2.2 i * p i = ∑ i, ψ.1.2 i * p i * ψ.2.2 i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]; ring

/-- Every bilinear-feasible point `ψ` maps under `rltExactLift` into `rltFeasible`. -/
theorem rltExactLift_mem_rltFeasible [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} {γ : ℝ}
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    {ψ : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) × (ιn → ℝ)}
    (hψ : ψ ∈ bilinearFeasible p γ (jointPolytope A B c)) :
    rltExactLift ψ ∈ rltFeasible p γ A B c := by
  rcases hψ with ⟨hXT, hst, hw'⟩
  refine ⟨hXT, hst, hw', ?_⟩
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_,
    fun r j ↦ ?_, fun r j ↦ ?_, fun r ↦ ?_⟩
  · have hmul := mul_nonneg (sub_nonneg.mpr (hst.1 i)) (hw'.1 j).1
    dsimp only [rltExactLift]; linarith
  · have hmul := mul_nonneg (sub_nonneg.mpr (hst.1 i)) (sub_nonneg.mpr (hw'.1 j).2)
    dsimp only [rltExactLift]; linarith
  · calc ∑ j, (ψ.2.1.2 i * ψ.2.2 j * p j + ψ.2.1.1 * ψ.2.2 j * p i * p j -
            ψ.1.2 i * ψ.2.2 j * p i * p j)
        = (ψ.2.1.2 i + ψ.2.1.1 * p i - ψ.1.2 i * p i) * ∑ j, ψ.2.2 j * p j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (1 - γ) * (ψ.2.1.2 i + ψ.2.1.1 * p i - ψ.1.2 i * p i) := by rw [hw'.2]; ring
  · exact mul_nonneg (hst.2 i) (hw'.1 j).1
  · have h := mul_le_mul_of_nonneg_left (hw'.1 j).2 (hst.2 i)
    simpa [rltExactLift] using h
  · calc ∑ j, ψ.2.1.2 i * ψ.2.2 j * p j = ψ.2.1.2 i * ∑ j, ψ.2.2 j * p j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (1 - γ) * ψ.2.1.2 i := by rw [hw'.2]; ring
  · have hrow : ∑ l, A r l * ψ.1.1 l + ∑ i, B r i * ψ.1.2 i - c r ≤ 0 := by
      have hr := hXT r
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply] at hr
      linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hrow (hw'.1 j).1
    dsimp only [rltExactLift]
    have hpt1 : ∀ l, A r l * (ψ.1.1 l * ψ.2.2 j) = (A r l * ψ.1.1 l) * ψ.2.2 j :=
      fun l ↦ by ring
    have hpt2 : ∀ i, B r i * (ψ.1.2 i * ψ.2.2 j) = (B r i * ψ.1.2 i) * ψ.2.2 j :=
      fun i ↦ by ring
    calc ∑ l, A r l * (ψ.1.1 l * ψ.2.2 j) + ∑ i, B r i * (ψ.1.2 i * ψ.2.2 j) - c r * ψ.2.2 j
        = (∑ l, A r l * ψ.1.1 l + ∑ i, B r i * ψ.1.2 i - c r) * ψ.2.2 j := by
            simp_rw [hpt1, hpt2, ← Finset.sum_mul]; ring
      _ ≤ 0 := hmul
  · have hrow : ∑ l, A r l * ψ.1.1 l + ∑ i, B r i * ψ.1.2 i - c r ≤ 0 := by
      have hr := hXT r
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply] at hr
      linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hrow (sub_nonneg.mpr (hw'.1 j).2)
    dsimp only [rltExactLift]
    have hpt1 : ∀ l, A r l * (ψ.1.1 l * ψ.2.2 j) = (A r l * ψ.1.1 l) * ψ.2.2 j :=
      fun l ↦ by ring
    have hpt2 : ∀ i, B r i * (ψ.1.2 i * ψ.2.2 j) = (B r i * ψ.1.2 i) * ψ.2.2 j :=
      fun i ↦ by ring
    calc (∑ l, A r l * ψ.1.1 l + ∑ i, B r i * ψ.1.2 i - c r) -
          (∑ l, A r l * (ψ.1.1 l * ψ.2.2 j) + ∑ i, B r i * (ψ.1.2 i * ψ.2.2 j) - c r * ψ.2.2 j)
        = (∑ l, A r l * ψ.1.1 l + ∑ i, B r i * ψ.1.2 i - c r) * (1 - ψ.2.2 j) := by
            simp_rw [hpt1, hpt2, ← Finset.sum_mul]; ring
      _ ≤ 0 := hmul
  · dsimp only [rltExactLift]
    have h1 : ∑ l, ∑ j, A r l * (ψ.1.1 l * ψ.2.2 j) * p j =
        (∑ l, A r l * ψ.1.1 l) * ∑ j, ψ.2.2 j * p j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i, ∑ j, B r i * (ψ.1.2 i * ψ.2.2 j) * p j =
        (∑ i, B r i * ψ.1.2 i) * ∑ j, ψ.2.2 j * p j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hw'.2]; ring

/-- Relaxation bound `R* ≤ ν*`: whenever `rltObj` is bounded below on `rltFeasible` and
`jointPolytope A B c` is nonempty, `rltStar p α γ A B c ≤ nuStar p α γ (jointPolytope A B c)`. -/
theorem rltStar_le_nuStar [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd_rlt : BddBelow (rltObj p α γ '' rltFeasible p γ A B c)) :
    rltStar p α γ A B c ≤ nuStar p α γ (jointPolytope A B c) := by
  have : Nonempty ιn := hp.nonempty
  have hbil_bdd : BddBelow (bilinearObj p α γ '' bilinearFeasible p γ (jointPolytope A B c)) := by
    obtain ⟨b, hb⟩ := hbdd_rlt
    exact ⟨b, by
      rintro _ ⟨ψ, hψ, rfl⟩
      rw [← rltObj_rltExactLift]
      exact hb ⟨rltExactLift ψ, rltExactLift_mem_rltFeasible hψ, rfl⟩⟩
  have hdisc_bdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbil_bdd
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, w', hw', hatt⟩ := exists_dualInnerObj_optimal hp hα0 hαγ hγ1 z.2
    exact (hb ⟨(z, q, w'), ⟨hz, hq, hw'⟩, rfl⟩).trans_eq hatt
  rw [nuStar_eq_sInf_bilinear hp hα0 hαγ hγ1 hXT_ne hdisc_bdd, rltStar_def]
  have hbil_ne : (bilinearFeasible p γ (jointPolytope A B c)).Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    obtain ⟨q, hq⟩ := nonempty_stPolytope p z.2
    obtain ⟨w', hw'⟩ := nonempty_weightPolytope hp.sum_eq_one ⟨hα0.trans hαγ.le, hγ1⟩
    exact ⟨(z, q, w'), hz, hq, hw'⟩
  refine le_csInf (hbil_ne.image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [← rltObj_rltExactLift]
  exact csInf_le hbdd_rlt ⟨rltExactLift ψ, rltExactLift_mem_rltFeasible hψ, rfl⟩

end RltRelaxationDefs

/-! ### Convexity and closedness of `rltFeasible` -/

section RltConvexAndClosed

variable {ιl ιk ιn : Type*}

/-- Convexity of the first-level RLT feasible set `rltFeasible`. -/
theorem convex_rltFeasible [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    Convex ℝ (rltFeasible p γ A B c) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_jointPolytope A B c hu.1 hv.1 ha hb hab,
    ?_, convex_weightPolytope p γ hu.2.2.1 hv.2.2.1 ha hb hab, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (hu.2.1.1 i) ha
      have h2 := mul_le_mul_of_nonneg_left (hv.2.1.1 i) hb
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [Prod.smul_snd, Prod.snd_add]
      exact add_nonneg (mul_nonneg ha (hu.2.1.2 i)) (mul_nonneg hb (hv.2.1.2 i))
  · rcases hu.2.2.2 with ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9⟩
    rcases hv.2.2.2 with ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9⟩
    rw [rltTableConstraints_def]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_,
      fun r j ↦ ?_, fun r j ↦ ?_, fun r ↦ ?_⟩
    · linarith [mul_nonneg ha (hu1 i j), mul_nonneg hb (hv1 i j)]
    · linarith [mul_nonneg ha (hu2 i j), mul_nonneg hb (hv2 i j)]
    · have hpt : ∀ j,
          (a * u.2.2.2.2.2.1 i j + b * v.2.2.2.2.2.1 i j) * p j +
            (a * u.2.2.2.2.2.2 j + b * v.2.2.2.2.2.2 j) * p i * p j -
            (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) * p i * p j =
          a * (u.2.2.2.2.2.1 i j * p j + u.2.2.2.2.2.2 j * p i * p j -
            u.2.2.2.1 i j * p i * p j) +
          b * (v.2.2.2.2.2.1 i j * p j + v.2.2.2.2.2.2 j * p i * p j -
            v.2.2.2.1 i j * p i * p j) := fun j ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu3 i, hv3 i]
      ring
    · exact add_nonneg (mul_nonneg ha (hu4 i j)) (mul_nonneg hb (hv4 i j))
    · linarith [mul_le_mul_of_nonneg_left (hu5 i j) ha, mul_le_mul_of_nonneg_left (hv5 i j) hb]
    · have hpt : ∀ j, (a * u.2.2.2.2.2.1 i j + b * v.2.2.2.2.2.1 i j) * p j =
          a * (u.2.2.2.2.2.1 i j * p j) + b * (v.2.2.2.2.2.1 i j * p j) := fun j ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu6 i, hv6 i]
      ring
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (hu7 r j) ha
      have h2 := mul_nonpos_of_nonpos_of_nonneg (hv7 r j) hb
      calc ∑ l, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) +
              ∑ i, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) -
              c r * (a * u.2.2.1 j + b * v.2.2.1 j)
          = a * (∑ l, A r l * u.2.2.2.2.1 l j + ∑ i, B r i * u.2.2.2.1 i j - c r * u.2.2.1 j) +
            b * (∑ l, A r l * v.2.2.2.2.1 l j + ∑ i, B r i * v.2.2.2.1 i j - c r * v.2.2.1 j) := by
              simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b,
                ← Finset.mul_sum]; ring
        _ ≤ 0 := by linarith
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (hu8 r j) ha
      have h2 := mul_nonpos_of_nonpos_of_nonneg (hv8 r j) hb
      have hlin_x : ∑ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
          a * ∑ l, A r l * u.1.1 l + b * ∑ l, A r l * v.1.1 l := by
        have hpt : ∀ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
            a * (A r l * u.1.1 l) + b * (A r l * v.1.1 l) := fun l ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_T : ∑ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
          a * ∑ i, B r i * u.1.2 i + b * ∑ i, B r i * v.1.2 i := by
        have hpt : ∀ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
            a * (B r i * u.1.2 i) + b * (B r i * v.1.2 i) := fun i ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_xw : ∑ l, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) =
          a * ∑ l, A r l * u.2.2.2.2.1 l j + b * ∑ l, A r l * v.2.2.2.2.1 l j := by
        have hpt : ∀ l, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) =
            a * (A r l * u.2.2.2.2.1 l j) + b * (A r l * v.2.2.2.2.1 l j) := fun l ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_Tw : ∑ i, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) =
          a * ∑ i, B r i * u.2.2.2.1 i j + b * ∑ i, B r i * v.2.2.2.1 i j := by
        have hpt : ∀ i, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) =
            a * (B r i * u.2.2.2.1 i j) + b * (B r i * v.2.2.2.1 i j) := fun i ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hc : c r = a * c r + b * c r := by rw [← add_mul, hab, one_mul]
      rw [hlin_x, hlin_T, hlin_xw, hlin_Tw]
      linarith
    · have hlin_xw : ∑ l, ∑ j, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) * p j =
          a * ∑ l, ∑ j, A r l * u.2.2.2.2.1 l j * p j +
          b * ∑ l, ∑ j, A r l * v.2.2.2.2.1 l j * p j := by
        have hpt : ∀ l j, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) * p j =
            a * (A r l * u.2.2.2.2.1 l j * p j) + b * (A r l * v.2.2.2.2.1 l j * p j) :=
          fun l j ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_Tw : ∑ i, ∑ j, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) * p j =
          a * ∑ i, ∑ j, B r i * u.2.2.2.1 i j * p j +
          b * ∑ i, ∑ j, B r i * v.2.2.2.1 i j * p j := by
        have hpt : ∀ i j, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) * p j =
            a * (B r i * u.2.2.2.1 i j * p j) + b * (B r i * v.2.2.2.1 i j * p j) :=
          fun i j ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_w : ∑ j, (a * u.2.2.1 j + b * v.2.2.1 j) * p j =
          a * ∑ j, u.2.2.1 j * p j + b * ∑ j, v.2.2.1 j * p j := by
        have hpt : ∀ j, (a * u.2.2.1 j + b * v.2.2.1 j) * p j =
            a * (u.2.2.1 j * p j) + b * (v.2.2.1 j * p j) := fun j ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_x : ∑ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
          a * ∑ l, A r l * u.1.1 l + b * ∑ l, A r l * v.1.1 l := by
        have hpt : ∀ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
            a * (A r l * u.1.1 l) + b * (A r l * v.1.1 l) := fun l ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlin_T : ∑ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
          a * ∑ i, B r i * u.1.2 i + b * ∑ i, B r i * v.1.2 i := by
        have hpt : ∀ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
            a * (B r i * u.1.2 i) + b * (B r i * v.1.2 i) := fun i ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin_xw, hlin_Tw, hlin_w, hlin_x, hlin_T]
      have h9 := congrArg (a * ·) (hu9 r)
      have hv9' := congrArg (b * ·) (hv9 r)
      have hc : c r = a * c r + b * c r := by rw [← add_mul, hab, one_mul]
      linear_combination h9 + hv9' + (1 - γ) * hc

/-- Closedness of `rltFeasible` in `RltPoint ιk ιn`. -/
theorem isClosed_rltFeasible [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    IsClosed (rltFeasible p γ A B c) := by
  have h1 : IsClosed {u : RltPoint ιk ιn | u.1 ∈ jointPolytope A B c} :=
    (isClosed_jointPolytope A B c).preimage continuous_fst
  have h2 : IsClosed {u : RltPoint ιk ιn | u.2.1 ∈ stPolytope p u.1.2} := by
    have h2_eq : {u : RltPoint ιk ιn | u.2.1 ∈ stPolytope p u.1.2} =
        (⋂ i, {u : RltPoint ιk ιn | p i * u.1.2 i ≤ u.2.1.2 i + u.2.1.1 * p i}) ∩
          (⋂ i, {u : RltPoint ιk ιn | 0 ≤ u.2.1.2 i}) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_stPolytope_iff]
    rw [h2_eq]
    exact (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop))
  have h3 : IsClosed {u : RltPoint ιk ιn | u.2.2.1 ∈ weightPolytope p γ} :=
    (isClosed_weightPolytope p γ).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h4 : IsClosed {u : RltPoint ιk ιn | rltTableConstraints p γ A B c u} := by
    simp only [rltTableConstraints_def, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (by fun_prop)).inter (
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (by fun_prop)).inter (
      (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)).inter (
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (by fun_prop)).inter (
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) (by fun_prop)).inter (
      (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)).inter (
      (isClosed_iInter fun r ↦ isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) continuous_const).inter (
      (isClosed_iInter fun r ↦ isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) continuous_const).inter (
      isClosed_iInter fun r ↦ isClosed_eq (by fun_prop) (by fun_prop)))))))))
  have h_all : rltFeasible p γ A B c =
      {u : RltPoint ιk ιn | u.1 ∈ jointPolytope A B c} ∩
      ({u : RltPoint ιk ιn | u.2.1 ∈ stPolytope p u.1.2} ∩
      ({u : RltPoint ιk ιn | u.2.2.1 ∈ weightPolytope p γ} ∩
      {u : RltPoint ιk ιn | rltTableConstraints p γ A B c u})) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_rltFeasible_iff]
  rw [h_all]
  exact h1.inter (h2.inter (h3.inter h4))

end RltConvexAndClosed

end Papers.arxiv_2511_23175

