module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2505_18863.Axioms

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 6-Parameter 4-Dimensional Linear Stratified Algebra

This module formalizes Section 3 of Stanislav Semenov, *Stratified Algebra*
(`arXiv:2505.18863v1`): the 6-parameter family of `4 × 4` matrix-generated operations on `K⁴`,
its explicit 4-component product formula, the stratification by simultaneous proportionality
conditions `v₁ = α' v₂` and `v₂ = α'' v₃`, the commutator formula and intra-stratum
commutativity, stratum preservation (closure), the conditional associator formula and
intra-stratum associativity `(SA1)`, the Layered Permutation Symmetry expansion and universal
`S_m` permutation invariance `(SA3)`, bracketing-sensitive transitions `(SA4)`, and explicit
counterexamples for the `v₀`-axis / `v₂ = 0` coordinate degeneracy and codimension-1 `(SA2)`
locus.

## Main declarations

* `Param4`: structure holding the six scalar parameters `A, B, C, D, E, F : K`.
* `param4Matrix`, `param4Mul`: the parametric `4 × 4` matrix and induced bilinear product.
* `propStratum4`, `propStratum4OpenChart`: the simultaneous proportionality strata
  `v₁ = α' v₂ ∧ v₂ = α'' v₃` and their induced stratification on
  `{v : Fin 4 → K // v 2 ≠ 0 ∧ v 3 ≠ 0}`.
* `param4Mul_commutator`, `param4Mul_comm_on_propStratum4`: commutator formula and intra-stratum
  commutativity.
* `param4Mul_mem_propStratum4`: stratum preservation (closure) under `param4Mul`.
* `param4Assoc`, `param4Assoc_formula_erratum`, `param4Mul_assoc_on_propStratum4`: associator
  erratum counterexample and intra-stratum associativity `(SA1)`.
* `param4LPS`, `param4LPS_zero`, `param4LPS_eq_zero`, `param4_leftAssoc_perm`: first-component
  LPS formula, full vanishing when `b, c ∈ propStratum4 α₁ α₂`, and universal `S_m` permutation
  symmetry `(SA3)`.
* `param4_bracketing_witness`: concrete 4-tuple realizing non-associativity and bracketing
  sensitivity `(SA4)`.
* `param4_axis_and_v2_zero_erratum`, `param4_sa2_counterexample`: explicit counterexamples for
  Section 3 errata.

## Source correspondence

* Section 3.1 (Alternative Parametrizations): `Param4`, `param4Matrix`, `param4Mul`,
  `propStratum4`, `propStratum4OpenChart`.
* Section 3.2.1 (Commutativity): `param4Mul_commutator`, `param4Mul_comm_on_propStratum4`.
* Section 3.2.2 (Stratum Preservation): `param4Mul_mem_propStratum4`.
* Section 3.2.3 (Associativity): `param4Assoc`, `param4Assoc_formula_erratum`,
  `param4Mul_assoc_on_propStratum4`.
* Section 3.3 (Cross-Layer Asymmetry & LPS): `param4LPS`, `param4LPS_zero`,
  `param4LPS_eq_zero`, `param4_leftAssoc_perm`.
* Section 3.4 (Stratum-Bracketing Sensitivity): `param4_bracketing_witness`.

## Formalization Notes

* Section 3.1–3.2 defines `V_{α', α''} := {v ∈ K⁴ \ {0} | v₁ = α' v₂, v₂ = α'' v₃}` for
  `(α', α'') ∈ ℙ¹(K) × ℙ¹(K)` and claims a disjoint decomposition satisfying `(SA1)` and `(SA2)`.
  In fact: (1) nonzero `v₀`-axis vectors `(v₀, 0, 0, 0)` and `v₃`-axis vectors `(0, 0, 0, v₃)`
  belong to `V_{α', 0}` for every `α'`, while `(0, 1, 0, 1)` belongs to no finite-ratio stratum
  (`param4_axis_and_v2_zero_erratum`); and (2) across distinct strata `(α', α'') ≠ (β', β'')`,
  products can vanish or fall back into `V_{α', α''}`, violating `(SA2)`
  (`param4_sa2_counterexample`).
* Section 3.2.3 displays an abbreviated formula for `(u - v)₀` when `b, c ∈ V_{α', α''}` that
  omits nonzero terms such as `(A(E - F) + B(D - C) + C(D - F) + E(F - D)) a₃ b₃ c₃`
  (`param4Assoc_formula_erratum`).
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

/-! ### Section 3.1: The Parametric `4 × 4` Matrix Model and Simultaneous Proportionality Strata -/

/-- The six scalar parameters `(A, B, C, D, E, F) ∈ K⁶` defining the 4-dimensional parametric
matrix algebra in Section 3.1. -/
@[ext]
structure Param4 (K : Type*) where
  /-- Parameter `A`. -/
  A : K
  /-- Parameter `B`. -/
  B : K
  /-- Parameter `C`. -/
  C : K
  /-- Parameter `D`. -/
  D : K
  /-- Parameter `E`. -/
  E : K
  /-- Parameter `F`. -/
  F : K

/-- The parametric `4 × 4` matrix `M_a` from Section 3.1. -/
def param4Matrix {K : Type*} [CommRing K] (p : Param4 K) (a : Fin 4 → K) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![a 0, p.A * a 1 + p.E * a 2, p.B * a 2 + p.C * a 1, -p.A * p.B * a 3],
              ![a 1, a 0 + p.F * a 3, p.B * a 3, -p.B * a 2 + p.D * a 1],
              ![a 2, -p.A * a 3, a 0 + p.D * a 3, p.A * a 1 + p.F * a 2],
              ![a 3, -a 2, a 1, a 0 + (p.D + p.F) * a 3]]

/-- The bilinear product `a * b = M_a · b` on `Fin 4 → K` induced by `param4Matrix p`. -/
def param4Mul {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) : Fin 4 → K :=
  (param4Matrix p a).mulVec b

@[simp]
theorem param4Mul_zero {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) :
    param4Mul p a b 0 =
      -p.A * p.B * a 3 * b 3 + a 0 * b 0 +
        b 1 * (p.A * a 1 + p.E * a 2) + b 2 * (p.B * a 2 + p.C * a 1) := by
  simp [param4Mul, param4Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
  ring

@[simp]
theorem param4Mul_one {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) :
    param4Mul p a b 1 =
      p.B * a 3 * b 2 + a 1 * b 0 + b 1 * (p.F * a 3 + a 0) + b 3 * (-p.B * a 2 + p.D * a 1) := by
  simp [param4Mul, param4Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
  ring

@[simp]
theorem param4Mul_two {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) :
    param4Mul p a b 2 =
      -p.A * a 3 * b 1 + a 2 * b 0 + b 2 * (p.D * a 3 + a 0) + b 3 * (p.A * a 1 + p.F * a 2) := by
  simp [param4Mul, param4Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
  ring

@[simp]
theorem param4Mul_three {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) :
    param4Mul p a b 3 =
      a 1 * b 2 - a 2 * b 1 + a 3 * b 0 + b 3 * (a 0 + (p.D + p.F) * a 3) := by
  simp [param4Mul, param4Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
  ring

/-- The simultaneous proportionality stratum
`V_{α', α''} := {v ∈ K⁴ | v₁ = α' v₂ ∧ v₂ = α'' v₃}`. -/
def propStratum4 {K : Type*} [Mul K] (α₁ α₂ : K) : Set (Fin 4 → K) :=
  {v : Fin 4 → K | v 1 = α₁ * v 2 ∧ v 2 = α₂ * v 3}

@[simp]
theorem mem_propStratum4 {K : Type*} [Mul K] (α₁ α₂ : K) (v : Fin 4 → K) :
    v ∈ propStratum4 α₁ α₂ ↔ v 1 = α₁ * v 2 ∧ v 2 = α₂ * v 3 :=
  Iff.rfl

/-- Any element `v ∈ propStratum4 α₁ α₂` also satisfies `v 1 = α₁ * α₂ * v 3`. -/
theorem propStratum4_one_eq {K : Type*} [Semigroup K] {α₁ α₂ : K} {v : Fin 4 → K}
    (hv : v ∈ propStratum4 α₁ α₂) :
    v 1 = α₁ * α₂ * v 3 := by
  rw [hv.1, hv.2, mul_assoc]

/-- Pairwise `2 × 2` minors vanish for any two vectors in `propStratum4 α₁ α₂`. -/
theorem propStratum4_minors_eq_zero {K : Type*} [CommRing K] {α₁ α₂ : K} {a b : Fin 4 → K}
    (ha : a ∈ propStratum4 α₁ α₂) (hb : b ∈ propStratum4 α₁ α₂) :
    (a 1 * b 2 - a 2 * b 1 = 0) ∧
    (a 1 * b 3 - a 3 * b 1 = 0) ∧
    (a 2 * b 3 - a 3 * b 2 = 0) := by
  have ha1 := propStratum4_one_eq ha
  have hb1 := propStratum4_one_eq hb
  refine ⟨?_, ?_, ?_⟩
  · rw [ha.1, hb.1]; ring
  · rw [ha1, hb1]; ring
  · rw [ha.2, hb.2]; ring

/-- On the open chart `v 2 ≠ 0 ∧ v 3 ≠ 0`, `propStratum4` partitions
`{v : Fin 4 → K // v 2 ≠ 0 ∧ v 3 ≠ 0}` into pairwise disjoint nonempty strata indexed by
`K × {c : K // c ≠ 0}`. -/
def propStratum4OpenChart (K : Type*) [Field K] :
    Stratification (K × {c : K // c ≠ 0}) {v : Fin 4 → K // v 2 ≠ 0 ∧ v 3 ≠ 0} where
  V α := {v | v.1 ∈ propStratum4 α.1 α.2.1}
  nonempty α := by
    refine ⟨⟨![0, α.1 * α.2.1, α.2.1, 1], α.2.2, one_ne_zero⟩, ?_⟩
    simp [propStratum4]
  pairwiseDisjoint α β hαβ := by
    rw [Set.disjoint_left]
    intro v hvα hvβ
    apply hαβ
    have h2 : α.2.1 = β.2.1 := mul_right_cancel₀ v.2.2 (hvα.2.symm.trans hvβ.2)
    have h1 : α.1 = β.1 := mul_right_cancel₀ v.2.1 (hvα.1.symm.trans hvβ.1)
    exact Prod.ext h1 (Subtype.ext h2)
  cover := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨(v.1 1 / v.1 2, ⟨v.1 2 / v.1 3, div_ne_zero v.2.1 v.2.2⟩), ?_⟩
    simp [propStratum4, div_mul_cancel₀ _ v.2.1, div_mul_cancel₀ _ v.2.2]

/-! ### Section 3.2: Commutativity, Stratum Preservation, and Associativity Within a Stratum -/

/-- Exact commutator formula from Section 3.2.1:
`[a, b] = a * b - b * a` is a linear combination of the pairwise `2 × 2` minors
`aᵢ bⱼ - aⱼ bᵢ` (`1 ≤ i < j ≤ 3`). -/
theorem param4Mul_commutator {K : Type*} [CommRing K] (p : Param4 K) (a b : Fin 4 → K) :
    param4Mul p a b - param4Mul p b a =
      ![(p.C - p.E) * (a 1 * b 2 - a 2 * b 1),
        -2 * p.B * (a 2 * b 3 - a 3 * b 2) + (p.D - p.F) * (a 1 * b 3 - a 3 * b 1),
        2 * p.A * (a 1 * b 3 - a 3 * b 1) - (p.D - p.F) * (a 2 * b 3 - a 3 * b 2),
        2 * (a 1 * b 2 - a 2 * b 1)] := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Section 3.2.1: `param4Mul p` is commutative within every stratum `propStratum4 α₁ α₂`. -/
theorem param4Mul_comm_on_propStratum4 {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    {a b : Fin 4 → K} (ha : a ∈ propStratum4 α₁ α₂) (hb : b ∈ propStratum4 α₁ α₂) :
    param4Mul p a b = param4Mul p b a := by
  obtain ⟨h12, h13, h23⟩ := propStratum4_minors_eq_zero ha hb
  rw [← sub_eq_zero, param4Mul_commutator]
  ext k
  fin_cases k <;> simp [h12, h13, h23]

/-- Section 3.2.2: Every stratum `propStratum4 α₁ α₂` is closed under `param4Mul p`. -/
theorem param4Mul_mem_propStratum4 {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    {a b : Fin 4 → K} (ha : a ∈ propStratum4 α₁ α₂) (hb : b ∈ propStratum4 α₁ α₂) :
    param4Mul p a b ∈ propStratum4 α₁ α₂ := by
  have ha1 := propStratum4_one_eq ha
  have hb1 := propStratum4_one_eq hb
  refine ⟨?_, ?_⟩
  · simp only [param4Mul_one, param4Mul_two, ha1, ha.2, hb1, hb.2]
    ring
  · simp only [param4Mul_two, param4Mul_three, ha1, ha.2, hb1, hb.2]
    ring

/-- The associator `\mathrm{Assoc}(a, b, c) := (a * b) * c - a * (b * c)` for `param4Mul p`. -/
def param4Assoc {K : Type*} [CommRing K] (p : Param4 K) (a b c : Fin 4 → K) : Fin 4 → K :=
  param4Mul p (param4Mul p a b) c - param4Mul p a (param4Mul p b c)

/-- **Section 3.2.3**: When `b` and `c` lie in a common stratum `propStratum4 α₁ α₂`, the four
components of `param4Assoc p a b c = (a * b) * c - a * (b * c)` admit the exact expansion in terms
of `2 × 2` minors of `a` with `b, c`. -/
theorem param4Assoc_of_mem_propStratum4 {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    (a : Fin 4 → K) {b c : Fin 4 → K}
    (hb : b ∈ propStratum4 α₁ α₂) (hc : c ∈ propStratum4 α₁ α₂) :
    param4Assoc p a b c 0 =
      p.A * (p.E - p.F) * c 1 * (a 1 * b 3 - a 3 * b 1) +
      p.B * (p.C + p.D) * c 2 * (a 3 * b 2 - a 2 * b 3) +
      p.C * p.F * (a 3 * b 1 * c 2 - a 1 * b 2 * c 3) +
      p.D * p.E * (a 3 * b 2 * c 1 - a 2 * b 1 * c 3) ∧
    param4Assoc p a b c 1 =
      p.D * p.F * (a 3 * b 3 * c 1 - a 1 * b 3 * c 3) +
      (p.E - p.F) * (a 2 * b 1 - a 1 * b 2) * c 1 ∧
    param4Assoc p a b c 2 =
      p.D * p.F * (a 3 * b 3 * c 2 - a 2 * b 3 * c 3) +
      (p.C + p.D) * (a 1 * b 2 - a 2 * b 1) * c 2 ∧
    param4Assoc p a b c 3 =
      (p.C + p.D) * (a 1 * b 2 * c 3 - a 3 * b 1 * c 2) +
      (p.E - p.F) * (a 2 * b 1 * c 3 - a 3 * b 2 * c 1) := by
  have hb1 := propStratum4_one_eq hb
  have hc1 := propStratum4_one_eq hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [param4Assoc, Pi.sub_apply, param4Mul_zero, param4Mul_one, param4Mul_two,
        param4Mul_three, hb1, hb.2, hc1, hc.2]
      ring

/-- Section 3.2.3: `param4Mul p` is associative within every stratum `propStratum4 α₁ α₂`
(completing axiom `(SA1)`). -/
theorem param4Mul_assoc_on_propStratum4 {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    {a b c : Fin 4 → K}
    (ha : a ∈ propStratum4 α₁ α₂) (hb : b ∈ propStratum4 α₁ α₂) (hc : c ∈ propStratum4 α₁ α₂) :
    param4Mul p (param4Mul p a b) c = param4Mul p a (param4Mul p b c) := by
  have ha1 := propStratum4_one_eq ha
  have hb1 := propStratum4_one_eq hb
  have hc1 := propStratum4_one_eq hc
  obtain ⟨h0, h1, h2, h3⟩ := param4Assoc_of_mem_propStratum4 p a hb hc
  rw [← sub_eq_zero]
  change param4Assoc p a b c = 0
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Pi.zero_apply, h0, ha1, ha.2, hb1, hb.2, hc1, hc.2]; ring
  · simp only [Fin.mk_one, Pi.zero_apply, h1, ha1, ha.2, hb1, hb.2, hc1]; ring
  · simp only [Fin.reduceFinMk, Pi.zero_apply, h2, ha1, ha.2, hb1, hb.2, hc.2]; ring
  · simp only [Fin.reduceFinMk, Pi.zero_apply, h3, ha1, ha.2, hb1, hb.2, hc1, hc.2]; ring

/-! ### Sections 3.3–3.4: Layered Permutation Symmetry and Bracketing Sensitivity -/

/-- The Layered Permutation Symmetry operator `\mathrm{LPS}(a, b, c) := (a * b) * c - (a * c) * b`
for `param4Mul p`. -/
def param4LPS {K : Type*} [CommRing K] (p : Param4 K) (a b c : Fin 4 → K) : Fin 4 → K :=
  lps (param4Mul p) a b c

/-- First component of `param4LPS p a b c` from Section 3.3.2. -/
theorem param4LPS_zero {K : Type*} [CommRing K] (p : Param4 K) (a b c : Fin 4 → K) :
    param4LPS p a b c 0 =
      2 * p.A * p.B * a 1 * (b 3 * c 2 - b 2 * c 3) +
      2 * p.A * p.B * a 2 * (b 1 * c 3 - b 3 * c 1) +
      2 * p.A * p.B * a 3 * (b 2 * c 1 - b 1 * c 2) +
      p.A * p.D * a 1 * (b 3 * c 1 - b 1 * c 3) +
      p.A * p.E * a 1 * (b 3 * c 1 - b 1 * c 3) +
      p.B * p.C * a 2 * (b 2 * c 3 - b 3 * c 2) +
      p.B * p.F * a 2 * (b 3 * c 2 - b 2 * c 3) +
      p.C * p.D * a 1 * (b 3 * c 2 - b 2 * c 3) +
      p.C * p.F * a 3 * (b 1 * c 2 - b 2 * c 1) +
      p.C * a 0 * (b 1 * c 2 - b 2 * c 1) +
      p.D * p.E * a 3 * (b 2 * c 1 - b 1 * c 2) +
      p.E * p.F * a 2 * (b 3 * c 1 - b 1 * c 3) +
      p.E * a 0 * (b 2 * c 1 - b 1 * c 2) := by
  simp [param4LPS, lps_def]
  ring

/-- Section 3.3.2: All four components of `param4LPS p a b c` vanish whenever `b` and `c` lie in
a common stratum `propStratum4 α₁ α₂`, regardless of `a : Fin 4 → K`. -/
theorem param4LPS_eq_zero {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    (a : Fin 4 → K) {b c : Fin 4 → K}
    (hb : b ∈ propStratum4 α₁ α₂) (hc : c ∈ propStratum4 α₁ α₂) :
    param4LPS p a b c = 0 := by
  have hb1 := propStratum4_one_eq hb
  have hc1 := propStratum4_one_eq hc
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      param4LPS, lps_def, Pi.sub_apply, Pi.zero_apply,
      param4Mul_zero, param4Mul_one, param4Mul_two, param4Mul_three,
      hb1, hb.2, hc1, hc.2] <;>
    ring

/-- Universal `S_m` permutation invariance `(SA3)` for `param4Mul p` when acting elements lie in a
common stratum `propStratum4 α₁ α₂`. -/
theorem param4_leftAssoc_perm {K : Type*} [CommRing K] (p : Param4 K) {α₁ α₂ : K}
    (b : Fin 4 → K) {m : ℕ} (a : Fin m → Fin 4 → K)
    (ha : ∀ i : Fin m, a i ∈ propStratum4 α₁ α₂) (σ : Equiv.Perm (Fin m)) :
    leftAssoc (param4Mul p) b (List.ofFn a) = leftAssoc (param4Mul p) b (List.ofFn (a ∘ σ)) := by
  have hlist : ∀ {as bs : List (Fin 4 → K)}, as.Perm bs →
      (∀ x ∈ as, x ∈ propStratum4 α₁ α₂) →
      leftAssoc (param4Mul p) b as = leftAssoc (param4Mul p) b bs := by
    intro as bs hperm
    induction hperm generalizing b with
    | nil => intro _; rfl
    | cons x _ ih =>
        intro has
        exact ih (param4Mul p b x) (fun y hy ↦ has y (List.mem_cons_of_mem x hy))
    | swap x y l =>
        intro has
        have hy : y ∈ propStratum4 α₁ α₂ := has y (List.mem_cons_self ..)
        have hx : x ∈ propStratum4 α₁ α₂ := has x (List.mem_cons_of_mem y (List.mem_cons_self ..))
        simp only [leftAssoc_cons]
        have hxy : param4Mul p (param4Mul p b y) x = param4Mul p (param4Mul p b x) y :=
          (lps_eq_zero_iff (param4Mul p) b y x).mp (param4LPS_eq_zero p b hy hx)
        rw [hxy]
    | trans h₁ _ ih₁ ih₂ =>
        intro has
        exact (ih₁ b has).trans (ih₂ b fun y hy ↦ has y (h₁.mem_iff.mpr hy))
  have hperm : (List.ofFn a).Perm (List.ofFn (a ∘ σ)) := by
    simpa [Function.comp_def] using (Equiv.Perm.ofFn_comp_perm σ a).symm
  exact hlist hperm (by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact ha i)

/-- **Section 3.4**: Concrete realization of non-associativity and bracketing sensitivity `(SA4)`
for `param4Mul` with `(A, B, C, D, E, F) = (2, 3, 5, 7, 11, 13)` over `ℚ`: for
`a ∈ propStratum4 1 1` and `b, c, d ∈ propStratum4 0 0`, `(a * b) * (c * d) ≠ ((a * b) * c) * d`
and `(a * b) * (c * d)` lands outside both input strata. -/
theorem param4_bracketing_witness :
    let p : Param4 ℚ := ⟨2, 3, 5, 7, 11, 13⟩
    let a : Fin 4 → ℚ := ![0, 1, 1, 1]
    let b : Fin 4 → ℚ := ![0, 0, 0, 1]
    let c : Fin 4 → ℚ := ![1, 0, 0, 1]
    let d : Fin 4 → ℚ := ![2, 0, 0, 1]
    a ∈ propStratum4 (1 : ℚ) 1 ∧
    b ∈ propStratum4 (0 : ℚ) 0 ∧
    c ∈ propStratum4 (0 : ℚ) 0 ∧
    d ∈ propStratum4 (0 : ℚ) 0 ∧
    param4Mul p (param4Mul p a b) (param4Mul p c d) ≠
      param4Mul p (param4Mul p (param4Mul p a b) c) d ∧
    param4Mul p (param4Mul p a b) (param4Mul p c d) ∉
      propStratum4 (1 : ℚ) 1 ∪ propStratum4 (0 : ℚ) 0 := by
  refine ⟨by simp [propStratum4], by simp [propStratum4], by simp [propStratum4],
    by simp [propStratum4], ?_, ?_⟩
  · intro h
    have h1 := congr_fun h 1
    simp only [param4Mul_zero, param4Mul_one, param4Mul_two, param4Mul_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h1
    norm_num at h1
  · simp only [Set.mem_union, mem_propStratum4, not_or, not_and,
      param4Mul_zero, param4Mul_one, param4Mul_two, param4Mul_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro _ <;> norm_num

/-! ### Explicit Counterexamples for Section 3 Errata -/

/-- **Erratum 1 (Section 3.1)**: In `K⁴ \ {0}`, the coordinate conditions `v₁ = α' v₂` and
`v₂ = α'' v₃` neither separate strata when `v₂ = 0` (`(1, 0, 0, 0)` and `(0, 0, 0, 1)` lie in
`propStratum4 α' 0` for every `α' : ℚ`) nor cover `(0, 1, 0, 1)` for any finite `(α', α'')`. -/
theorem param4_axis_and_v2_zero_erratum :
    (∀ α₁ : ℚ, (![1, 0, 0, 0] : Fin 4 → ℚ) ∈ propStratum4 α₁ 0) ∧
    (∀ α₁ : ℚ, (![0, 0, 0, 1] : Fin 4 → ℚ) ∈ propStratum4 α₁ 0) ∧
    (∀ α₁ α₂ : ℚ, (![0, 1, 0, 1] : Fin 4 → ℚ) ∉ propStratum4 α₁ α₂) := by
  refine ⟨fun α₁ ↦ by simp [propStratum4], fun α₁ ↦ by simp [propStratum4], ?_⟩
  intro α₁ α₂ h
  simp [propStratum4] at h

/-- **Erratum 2 (Section 3.3.1)**: Even on the open chart `v₂ ≠ 0 ∧ v₃ ≠ 0` (or `v₃ ≠ 0`) with
distinct strata `(0, 0) ≠ (2/3, 3)`, `a * b` can land back inside `propStratum4 0 0` with nonzero
coordinates (violating `(SA2)`). -/
theorem param4_sa2_counterexample :
    let p : Param4 ℚ := ⟨3, 2, 5, 6, 11, 1⟩
    let a : Fin 4 → ℚ := ![-4, 0, 0, 1]
    let b : Fin 4 → ℚ := ![0, 2, 3, 1]
    ((0 : ℚ), (0 : ℚ)) ≠ (2 / 3, 3) ∧
    a ∈ propStratum4 (0 : ℚ) 0 ∧
    b ∈ propStratum4 (2 / 3 : ℚ) 3 ∧
    param4Mul p a b 3 ≠ 0 ∧
    param4Mul p a b ∈ propStratum4 (0 : ℚ) 0 := by
  refine ⟨by norm_num, by simp [propStratum4], by simp [propStratum4], ?_, ?_⟩
  · simp only [param4Mul_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · simp only [mem_propStratum4, param4Mul_one, param4Mul_two, param4Mul_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> norm_num

end Papers.arxiv_2505_18863
