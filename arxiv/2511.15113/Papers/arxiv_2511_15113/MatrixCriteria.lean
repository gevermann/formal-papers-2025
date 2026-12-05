module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2511_15113.SkewClifford

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Cassidy–Vancliff Independence Criterion and Skew-Parameter Matrix Examples

This module formalizes under standard Lean axioms the linear-independence criterion for graded
skew Clifford algebras, sharpness counterexamples showing the necessity of its characteristic and
generator-independence hypotheses, the skew-parameter matrix conditions arising from twisted
generator automorphisms, and the four explicit matrix families of four- and three-generator graded
skew Clifford algebras.

## Main declarations

* `skewCliffordYMatrix`, `skewCliffordYMatrix_muSymm`,
  `IsGradedSkewCliffordAlgebra.skew_rel_eq_YMatrix`, `degOneSqSubmodule`,
  `y_mem_degOneSq_of_linearIndependent`, `linearIndependent_of_finrank_span_Y`,
  `y_mem_degOneSq_of_finrank_span_Y`, `IsGradedSkewCliffordAlgebra.𝒜_one_eq_span_x`:
  the matrix `Y = ∑_l M_l y_l`, unconditional implications `(ii) → (iii) → (i)`, and automatic
  spanning of `𝒜 1` by `x_1, …, x_n`.
* `tfae_skewClifford_independent`, `counterexample_char_two_skewClifford`,
  `counterexample_char_zero_deg_y_skewClifford`: the Cassidy–Vancliff three-way `List.TFAE`
  equivalence under `[NeZero (2 : k)]`, `LinearIndependent k y`, and disjointness of strict
  upper-triangular products `x_i * x_j` (`i < j`) from `span (range y)`, together with sharpness
  counterexamples over `ZMod 2` and `ℚ`.
* `SatisfiesRubianoMatrixCond`, `SatisfiesTrueAutCond`, `satisfiesRubianoMatrixCond_of_isDiag`,
  `satisfiesTrueAutCond_of_isDiag`, `satisfiesRubianoMatrixCond_one`, `satisfiesTrueAutCond_one`:
  the printed matrix-entry condition `M l i j = 0 ∨ μ l k' ^ 2 = μ k' i * μ j k'` and the true
  twisted-automorphism preservation condition `M l i j = 0 ∨ μ l k' ^ 2 = μ i k' * μ j k'`.
* `example41M`, `example41Mu`, `satisfiesRubianoMatrixCond_example41_neg`,
  `not_satisfiesRubianoMatrixCond_example41_pos`,
  `not_satisfiesRubianoMatrixCond_example41_complex`, `not_satisfiesTrueAutCond_example41`:
  first four-generator skew Clifford matrix family and analysis of `j = ± i`.
* `example42M`, `example42Mu`, `satisfiesRubianoMatrixCond_example42_iff`,
  `example42_rat_counterexample`: second four-generator skew Clifford matrix family and exact
  vanishing characterization `α₂ = 0 ∧ β₂ = 0`.
* `example43M`, `example43Mu`, `example43M_two_eq_zero`, `not_linearIndependent_example43M`,
  `satisfiesRubianoMatrixCond_example43_pos`, `not_satisfiesRubianoMatrixCond_example43_neg`,
  `satisfiesRubianoMatrixCond_example43_iff`: third four-generator skew Clifford matrix family,
  vanishing of `M_3`, and sign characterization `sgn = 1`.
* `example44M`, `example44Mu`, `not_satisfiesRubianoMatrixCond_example44`,
  `not_satisfiesTrueAutCond_example44`: three-generator Nafari–Vancliff skew Clifford matrix
  family failing both matrix conditions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.15113v1`), Sections 2.2, 3,
and 4:
* `\label{lemmaindepent}`: `skewCliffordYMatrix`, `degOneSqSubmodule`,
  `y_mem_degOneSq_of_linearIndependent`, `linearIndependent_of_finrank_span_Y`,
  `IsGradedSkewCliffordAlgebra.𝒜_one_eq_span_x`, `tfae_skewClifford_independent`,
  `counterexample_char_two_skewClifford`, `counterexample_char_zero_deg_y_skewClifford`.
* `\label{Theo1}`, `\label{Eq3}`: `SatisfiesRubianoMatrixCond`,
  `SatisfiesTrueAutCond`, `satisfiesRubianoMatrixCond_of_isDiag`,
  `satisfiesTrueAutCond_of_isDiag`, `satisfiesRubianoMatrixCond_one`, `satisfiesTrueAutCond_one`.
* `\label{examples}` and `\label{ExampleNoDS}`: `example41M`, `example41Mu`, `example42M`,
  `example42Mu`, `example43M`, `example43Mu`, `example44M`, `example44Mu`, and their parameter
  theorems.

## Formalization Notes

* In `\label{lemmaindepent}`, the implication `(i) → (ii)` requires `2 ≠ 0` in `k`, linear
  independence of `y_1, …, y_n` (`\dim_k(\sum_l k y_l) = n`), and disjointness of
  `\mathrm{span}_k\{x_i x_j \mid i < j\}` from `\mathrm{span}_k\{y_l\}` (automatic in the ambient
  universal algebra of Cassidy–Vancliff [2010, Lemma 1.13], which assumes `\mathrm{char}(k) \neq 2`
  and `\dim_k(C_2) = n + \binom{n}{2}`); `counterexample_char_two_skewClifford` and
  `counterexample_char_zero_deg_y_skewClifford` exhibit explicit failures when either hypothesis is
  omitted.
* In `\label{Theo1}` (`\label{Eq2}` and `\label{Eq3}`), scaling `x_r \mapsto -\mu_{rk} x_r`
  preserves `x_i x_j + \mu_{ij} x_j x_i = \sum_l (M_l)_{ij} x_l^2` (`i < j`) when
  `(M_l)_{ij} = 0` or `\mu_{lk}^2 = \mu_{ik}\mu_{jk}` (`SatisfiesTrueAutCond`), whereas the printed
  display writes `\mu_{lk}^2 = \mu_{ki}\mu_{jk}` (`SatisfiesRubianoMatrixCond`).
* In Section `\ref{examples}`: in the first example (`example41M`, `example41Mu`), the branch
  `j = i` with `\gamma \neq 0` fails `SatisfiesRubianoMatrixCond`, and both branches `j = \pm i`
  with `\gamma \neq 0` fail `SatisfiesTrueAutCond`; in the second example (`example42M`,
  `example42Mu`), both conditions hold if and only if `\alpha_2 = 0` and `\beta_2 = 0` (failing at
  `(\alpha_1, \beta_1, \alpha_2, \beta_2) = (1, 1, 0, 1)`); in the third example (`example43M`,
  `example43Mu`), `M_3 = 0` so `M_1, …, M_4` are never linearly independent, and for
  `\mu_{14}^2 = 1` the condition `SatisfiesRubianoMatrixCond` holds on the `+` branch (`sgn = 1`)
  and fails on the `-` branch (`sgn = -1`).
-/

public section

open scoped Matrix DirectSum

namespace Papers.arxiv_2511_15113

/-! ### 1. Cassidy–Vancliff Independence Criterion & Counterexamples -/

section LemmaIndependent

/-- Matrix `Y = ∑_l M_l y_l` of `C`-valued combinations `Y_{ij} = ∑_l (M_l)_{ij} • y_l`. -/
@[expose] def skewCliffordYMatrix {k C : Type*} [Semiring k] [AddCommMonoid C] [Module k C]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (y : Fin n → C) : Matrix (Fin n) (Fin n) C :=
  Matrix.of fun i j ↦ ∑ l : Fin n, M l i j • y l

@[simp, grind =]
theorem skewCliffordYMatrix_apply {k C : Type*} [Semiring k] [AddCommMonoid C] [Module k C]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (y : Fin n → C) (i j : Fin n) :
    skewCliffordYMatrix M y i j = ∑ l : Fin n, M l i j • y l := rfl

/-- When every `M l` is `μ`-symmetric, the entries of `skewCliffordYMatrix M y` satisfy
`Y i j = μ i j • Y j i`. -/
theorem skewCliffordYMatrix_muSymm {k C : Type*} [CommRing k] [AddCommGroup C] [Module k C]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hM : ∀ l : Fin n, IsMuSymmetric μ (M l)) (y : Fin n → C) (i j : Fin n) :
    skewCliffordYMatrix M y i j = μ i j • skewCliffordYMatrix M y j i := by
  simp only [skewCliffordYMatrix_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hM l i j, mul_smul]

/-- In a graded skew Clifford algebra, `x i * x j + μ i j • (x j * x i) = Y i j`. -/
theorem IsGradedSkewCliffordAlgebra.skew_rel_eq_YMatrix {k C : Type*} [Field k] [Ring C]
    [Algebra k C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) (i j : Fin n) :
    x i * x j + μ i j • (x j * x i) = skewCliffordYMatrix M y i j :=
  h.skew_rel i j

/-- Square `(C_1)^2 = 𝒜 1 * 𝒜 1` of the degree-one homogeneous submodule of a `ℤ`-graded
`k`-algebra `C`. -/
@[expose] def degOneSqSubmodule (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    (𝒜 : ℤ → Submodule k C) : Submodule k C :=
  𝒜 1 * 𝒜 1

/-- Definitional unfolding of `degOneSqSubmodule`. -/
theorem degOneSqSubmodule_def (k : Type*) {C : Type*} [Field k] [Ring C] [Algebra k C]
    (𝒜 : ℤ → Submodule k C) : degOneSqSubmodule k 𝒜 = 𝒜 1 * 𝒜 1 := rfl

private lemma span_YEntries_le_degOneSq {k C : Type*} [Field k] [Ring C] [Algebra k C] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) :
    Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } ≤ 𝒜 1 * 𝒜 1 := by
  rw [Submodule.span_le]
  rintro _ ⟨i, j, rfl⟩
  rw [← h.skew_rel_eq_YMatrix i j]
  exact add_mem (Submodule.mul_mem_mul (h.x_mem i) (h.x_mem j))
    (Submodule.smul_mem _ (μ i j) (Submodule.mul_mem_mul (h.x_mem j) (h.x_mem i)))

private lemma span_YEntries_le_span_y {k C : Type*} [CommRing k] [AddCommGroup C] [Module k C]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (y : Fin n → C) :
    Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } ≤
      Submodule.span k (Set.range y) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, j, rfl⟩
  rw [skewCliffordYMatrix_apply]
  refine Submodule.sum_mem (Submodule.span k (Set.range y)) fun l _ ↦ ?_
  exact Submodule.smul_mem (Submodule.span k (Set.range y)) (M l i j)
    (Submodule.subset_span (Set.mem_range_self l))

private lemma y_mem_span_YEntries_of_linearIndependent {k C : Type*} [Field k] [AddCommGroup C]
    [Module k C] {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) k} (y : Fin n → C)
    (hM : LinearIndependent k M) (l : Fin n) :
    y l ∈ Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } := by
  let T : (Fin n → k) →ₗ[k] (Fin n × Fin n → k) :=
    { toFun := fun c p ↦ ∑ m : Fin n, c m * M m p.1 p.2
      map_add' := fun c d ↦ funext fun p ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ funext fun p ↦ by
        simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext l'
    refine Fintype.linearIndependent_iff.mp hM c ?_ l'
    ext i j
    have hcij : T c (i, j) = 0 := congr_fun hc (i, j)
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] using hcij
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective hker
  have hcoeff : ∀ m : Fin n,
      (∑ p : Fin n × Fin n, M m p.1 p.2 * L (Pi.single p (1 : k)) l) =
        (Pi.single m (1 : k) : Fin n → k) l := by
    intro m
    have hu : T (Pi.single m (1 : k)) =
        ∑ p : Fin n × Fin n, M m p.1 p.2 • (Pi.single p (1 : k) : Fin n × Fin n → k) := by
      ext q
      simp [T, Pi.single_apply]
    have hLm := congr_fun (LinearMap.congr_fun hL (Pi.single m (1 : k))) l
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hLm
    rw [hu, map_sum] at hLm
    simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] using hLm
  have hy_eq :
      (∑ p : Fin n × Fin n, L (Pi.single p (1 : k)) l • skewCliffordYMatrix M y p.1 p.2) = y l := by
    simp_rw [skewCliffordYMatrix_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc
      ∑ m : Fin n, ∑ p : Fin n × Fin n, (L (Pi.single p (1 : k)) l * M m p.1 p.2) • y m
          = ∑ m : Fin n, (∑ p : Fin n × Fin n, M m p.1 p.2 * L (Pi.single p (1 : k)) l) • y m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_smul]
            exact congrArg (· • y m) (Finset.sum_congr rfl fun p _ ↦ mul_comm _ _)
      _ = ∑ m : Fin n, (Pi.single m (1 : k) : Fin n → k) l • y m := by simp_rw [hcoeff]
      _ = y l := by simp [Pi.single_apply]
  rw [← hy_eq]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2, rfl⟩)

/-- **Unconditional `(iii) → (i)`**: in any graded skew Clifford algebra over a field `k`, if the
matrices `M` are `k`-linearly independent, then every generator `y l` lies in `𝒜 1 * 𝒜 1`. -/
theorem y_mem_degOneSq_of_linearIndependent {k C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) (hM : LinearIndependent k M) (l : Fin n) :
    y l ∈ 𝒜 1 * 𝒜 1 :=
  span_YEntries_le_degOneSq h (y_mem_span_YEntries_of_linearIndependent y hM l)

/-- **Unconditional `(ii) → (iii)`**: over a field `k`, if the `k`-span of the entries `Y_{ij}` of
`skewCliffordYMatrix M y` has dimension `n`, then `M_1, …, M_n` are `k`-linearly independent. -/
theorem linearIndependent_of_finrank_span_Y {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) k} {y : Fin n → C}
    (hdim : Module.finrank k
      (Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }) = n) :
    LinearIndependent k M := by
  by_contra hnot
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c, hc, l₀, hcl₀⟩ := hnot
  have hfin_y : Module.Finite k (Submodule.span k (Set.range y)) :=
    Module.Finite.span_of_finite k (Set.finite_range y)
  have hle := span_YEntries_le_span_y M y
  have hY_le_y :
      Module.finrank k
        (Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }) ≤
      Module.finrank k (Submodule.span k (Set.range y)) :=
    Submodule.finrank_mono hle
  have hy_le_n : Module.finrank k (Submodule.span k (Set.range y)) ≤ n := by
    have hcard := finrank_range_le_card (R := k) y
    simpa only [Set.finrank, Fintype.card_fin] using hcard
  have hn_le_y : n ≤ Module.finrank k (Submodule.span k (Set.range y)) := by
    omega
  have hy_eq_n : Module.finrank k (Submodule.span k (Set.range y)) = n :=
    le_antisymm hy_le_n hn_le_y
  have hspan_eq :
      Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } =
        Submodule.span k (Set.range y) :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hy_eq_n.symm)
  have hy_indep : LinearIndependent k y := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
    exact hy_eq_n.symm
  let B : Module.Basis (Fin n) k (Submodule.span k (Set.range y)) :=
    Module.Basis.span hy_indep
  have hB_apply : ∀ l : Fin n, (B l : C) = y l :=
    fun l ↦ congrArg Subtype.val (Module.Basis.span_apply hy_indep l)
  have hY_coord : ∀ i j : Fin n,
      B.repr ⟨skewCliffordYMatrix M y i j,
        hle (Submodule.subset_span ⟨i, j, rfl⟩)⟩ = fun l ↦ M l i j := by
    intro i j
    ext l
    have hsum :
        (⟨skewCliffordYMatrix M y i j, hle (Submodule.subset_span ⟨i, j, rfl⟩)⟩ :
          Submodule.span k (Set.range y)) = ∑ m : Fin n, M m i j • B m := by
      ext
      simp [skewCliffordYMatrix_apply, hB_apply]
    rw [hsum, map_sum]
    simp [Finsupp.single_apply]
  let φ : Submodule.span k (Set.range y) →ₗ[k] k :=
    { toFun := fun z ↦ ∑ l : Fin n, c l * B.repr z l
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hφ_Y : ∀ (z : C)
      (hz : z ∈ Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }),
      φ ⟨z, hle hz⟩ = 0 := by
    intro z hz
    refine Submodule.span_induction
      (p := fun z hz ↦ φ ⟨z, hle hz⟩ = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, j, rfl⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      have hrepr : ∀ l : Fin n,
          B.repr ⟨skewCliffordYMatrix M y i j, hle (Submodule.subset_span ⟨i, j, rfl⟩)⟩ l =
            M l i j := fun l ↦ congr_fun (hY_coord i j) l
      simp_rw [hrepr]
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using
        congr_arg (fun A : Matrix (Fin n) (Fin n) k ↦ A i j) hc
    · exact map_zero φ
    · intro u v hu hv ihu ihv
      change φ (⟨u, hle hu⟩ + ⟨v, hle hv⟩) = 0
      rw [map_add, ihu, ihv, add_zero]
    · intro r u hu ihu
      change φ (r • ⟨u, hle hu⟩) = 0
      rw [map_smul, ihu, smul_eq_zero]
      exact Or.inr rfl
  have hbl₀_Y : (B l₀ : C) ∈
      Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } := by
    rw [hspan_eq]; exact (B l₀).2
  have h0 := hφ_Y (B l₀ : C) hbl₀_Y
  have h1 : φ (B l₀) = c l₀ := by
    simp [φ, Finsupp.single_apply]
  exact hcl₀ (h1.symm.trans h0)

/-- **Unconditional `(ii) → (i)`**: in any graded skew Clifford algebra over a field `k`, if the
`k`-span of the entries `Y_{ij}` has dimension `n`, then every `y l` lies in `𝒜 1 * 𝒜 1`. -/
theorem y_mem_degOneSq_of_finrank_span_Y {k C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hdim : Module.finrank k
      (Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }) = n)
    (l : Fin n) :
    y l ∈ 𝒜 1 * 𝒜 1 :=
  y_mem_degOneSq_of_linearIndependent h (linearIndependent_of_finrank_span_Y hdim) l

/-- **Automatic degree-one spanning**: in any graded skew Clifford algebra `C`, the degree-one
component `𝒜 1` equals the `k`-linear span of `x_1, …, x_n` (because `C` is generated by `x_i` in
degree `1` and `y_l` in degree `2`, so every word of positive degree involving `y_l` or at least two
`x_i` factors has homogeneous degree `≥ 2`). -/
theorem IsGradedSkewCliffordAlgebra.𝒜_one_eq_span_x {k C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) :
    𝒜 1 = Submodule.span k (Set.range x) := by
  have hspan_le : Submodule.span k (Set.range x) ≤ 𝒜 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h.x_mem i
  refine le_antisymm ?_ hspan_le
  let T : Set C := {1} ∪ Set.range x ∪ { u : C | ∃ d : ℤ, 2 ≤ d ∧ u ∈ 𝒜 d }
  let S_sub : Submodule k C := Submodule.span k T
  have hone_mem : (1 : C) ∈ S_sub := Submodule.subset_span (Or.inl (Or.inl rfl))
  have hx_mem : ∀ i : Fin n, x i ∈ S_sub := fun i ↦
    Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  have hd_mem : ∀ (d : ℤ) (u : C), 2 ≤ d → u ∈ 𝒜 d → u ∈ S_sub := fun d u hd hu ↦
    Submodule.subset_span (Or.inr ⟨d, hd, hu⟩)
  have hmul_T : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ S_sub := by
    intro u hu v hv
    rcases hu with (rfl | ⟨i, rfl⟩) | ⟨d, hd, hud⟩
    · rw [one_mul]; exact Submodule.subset_span hv
    · rcases hv with (rfl | ⟨j, rfl⟩) | ⟨e, he, hve⟩
      · rw [mul_one]; exact hx_mem i
      · exact hd_mem (1 + 1) _ (by norm_num) (SetLike.mul_mem_graded (h.x_mem i) (h.x_mem j))
      · exact hd_mem (1 + e) _ (by omega) (SetLike.mul_mem_graded (h.x_mem i) hve)
    · rcases hv with (rfl | ⟨j, rfl⟩) | ⟨e, he, hve⟩
      · rw [mul_one]; exact hd_mem d _ hd hud
      · exact hd_mem (d + 1) _ (by omega) (SetLike.mul_mem_graded hud (h.x_mem j))
      · exact hd_mem (d + e) _ (by omega) (SetLike.mul_mem_graded hud hve)
  let S_alg : Subalgebra k C :=
    { S_sub with
      mul_mem' := fun {a b} ha hb ↦ by
        have hmul : a * b ∈ S_sub * S_sub := Submodule.mul_mem_mul ha hb
        refine (?_ : S_sub * S_sub ≤ S_sub) hmul
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact hmul_T u hu v hv
      one_mem' := hone_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S_sub.smul_mem r hone_mem }
  have htop : (⊤ : Subalgebra k C) ≤ S_alg := by
    rw [← h.adjoin_eq_top, Algebra.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact hx_mem i
    · exact hd_mem 2 _ (le_refl 2) (h.y_mem l)
  have hproj : ∀ u ∈ S_sub, GradedAlgebra.proj 𝒜 1 u ∈ Submodule.span k (Set.range x) := by
    intro u hu
    refine Submodule.span_induction
      (p := fun u _ ↦ GradedAlgebra.proj 𝒜 1 u ∈ Submodule.span k (Set.range x))
      ?_ ?_ ?_ ?_ hu
    · rintro u ((rfl | ⟨i, rfl⟩) | ⟨d, hd, hud⟩)
      · rw [GradedAlgebra.proj_apply,
          DirectSum.decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (by norm_num : (0 : ℤ) ≠ 1)]
        exact zero_mem _
      · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (h.x_mem i)]
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hud (by omega : d ≠ 1)]
        exact zero_mem _
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  intro z hz
  have hzS : z ∈ S_sub := htop (by trivial : z ∈ (⊤ : Subalgebra k C))
  have hz1 : GradedAlgebra.proj 𝒜 1 z = z := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz]
  rw [← hz1]
  exact hproj z hzS

private lemma degOneSq_le_span_Y_sup_upper {k C : Type*} [Field k] [NeZero (2 : k)] [Ring C]
    [Algebra k C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) :
    𝒜 1 * 𝒜 1 ≤
      Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j } ⊔
        Submodule.span k { c : C | ∃ i j : Fin n, i < j ∧ c = x i * x j } := by
  rw [h.𝒜_one_eq_span_x, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  change x a * x b ∈ _
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, hab, rfl⟩)
  · have hrel := h.skew_rel_eq_YMatrix a a
    rw [h.isSkewParam.diag_eq_one a, one_smul, ← two_smul k (x a * x a)] at hrel
    have hxa : x a * x a = (2 : k)⁻¹ • skewCliffordYMatrix M y a a := by
      have hinv := congrArg ((2 : k)⁻¹ • ·) hrel
      simpa only [inv_smul_smul₀ (NeZero.ne (2 : k))] using hinv
    rw [hxa]
    exact Submodule.mem_sup_left
      (Submodule.smul_mem _ (2 : k)⁻¹ (Submodule.subset_span ⟨a, a, rfl⟩))
  · have hrel := h.skew_rel_eq_YMatrix b a
    have hμne : μ b a ≠ 0 := h.isSkewParam.ne_zero b a
    have hsub : μ b a • (x a * x b) = skewCliffordYMatrix M y b a - x b * x a :=
      eq_sub_of_add_eq' hrel
    have hxab : x a * x b = (μ b a)⁻¹ • (skewCliffordYMatrix M y b a - x b * x a) := by
      have hinv := congrArg ((μ b a)⁻¹ • ·) hsub
      simpa only [inv_smul_smul₀ hμne] using hinv
    rw [hxab]
    refine Submodule.smul_mem _ (μ b a)⁻¹ (sub_mem ?_ ?_)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨b, a, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨b, a, hba, rfl⟩)

/-- **Cassidy–Vancliff linear-independence equivalence**: in a graded skew Clifford algebra over a
field `k` of characteristic not `2`, if `y_1, …, y_n` are `k`-linearly independent and the strict
upper-triangular products `{x i * x j | i < j}` span a subspace disjoint from `span (range y)`,
then the following three conditions are equivalent:
1. every `y l` belongs to `degOneSqSubmodule k 𝒜 = (C_1)^2`;
2. `dim_k(span {Y_{ij}}) = n`;
3. `M_1, …, M_n` are `k`-linearly independent. -/
theorem tfae_skewClifford_independent {k C : Type*} [Field k] [NeZero (2 : k)] [Ring C]
    [Algebra k C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hy_indep : LinearIndependent k y)
    (hquad_disj : Disjoint
      (Submodule.span k { c : C | ∃ i j : Fin n, i < j ∧ c = x i * x j })
      (Submodule.span k (Set.range y))) :
    List.TFAE
      [ ∀ l : Fin n, y l ∈ degOneSqSubmodule k 𝒜,
        Module.finrank k
          (Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }) = n,
        LinearIndependent k M ] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    let SY := Submodule.span k { c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j }
    let SQ := Submodule.span k { c : C | ∃ i j : Fin n, i < j ∧ c = x i * x j }
    let Sy := Submodule.span k (Set.range y)
    have hY_le_y : SY ≤ Sy := span_YEntries_le_span_y M y
    have hy_le_Y : Sy ≤ SY := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      have hyl : y l ∈ SY ⊔ SQ := degOneSq_le_span_Y_sup_upper h (h1 l)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hyl
      have hv_eq : v = y l - u := eq_sub_of_add_eq' huv
      have hv_y : v ∈ Sy := by
        rw [hv_eq]
        exact sub_mem (Submodule.subset_span (Set.mem_range_self l)) (hY_le_y hu)
      have hv0 : v = 0 := (Submodule.mem_bot k).mp (hquad_disj.le_bot ⟨hv, hv_y⟩)
      rw [hv0, add_zero] at huv
      exact huv ▸ hu
    have hEq : SY = Sy := le_antisymm hY_le_y hy_le_Y
    change Module.finrank k SY = n
    rw [hEq]
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hy_indep
    simpa only [Fintype.card_fin, Set.finrank] using hcard.symm
  tfae_have 2 → 3 := linearIndependent_of_finrank_span_Y
  tfae_have 3 → 1 := fun h3 l ↦ y_mem_degOneSq_of_linearIndependent h h3 l
  tfae_finish

/-- **Characteristic-`2` counterexample**: over `ZMod 2` at `n = 1` with `M = 0`, the polynomial
algebra `QuantumAffineSpace [[1]]` with `x_0 = gen 0` and `y_0 = gen 0 ^ 2` is a graded skew
Clifford algebra in which `y` is linearly independent, the strict upper-triangular degree-two span
is disjoint from `span (range y)`, and `y_0 ∈ (C_1)^2`, while `finrank (span {Y_{ij}}) = 0 ≠ 1` and
`M` is not linearly independent. -/
theorem counterexample_char_two_skewClifford :
    ∃ (C : Type) (_ : Ring C) (_ : Algebra (ZMod 2) C)
      (𝒜 : ℤ → Submodule (ZMod 2) C) (_ : GradedAlgebra 𝒜)
      (μ : Matrix (Fin 1) (Fin 1) (ZMod 2))
      (M : Fin 1 → Matrix (Fin 1) (Fin 1) (ZMod 2))
      (x y : Fin 1 → C),
      IsGradedSkewCliffordAlgebra (ZMod 2) μ M 𝒜 x y ∧
        LinearIndependent (ZMod 2) y ∧
        Disjoint
          (Submodule.span (ZMod 2) { c : C | ∃ i j : Fin 1, i < j ∧ c = x i * x j })
          (Submodule.span (ZMod 2) (Set.range y)) ∧
        (∀ l : Fin 1, y l ∈ degOneSqSubmodule (ZMod 2) 𝒜) ∧
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            { c : C | ∃ i j : Fin 1, c = skewCliffordYMatrix M y i j }) = 0 ∧
        ¬ LinearIndependent (ZMod 2) M := by
  let q₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let C := QuantumAffineSpace q₁
  let 𝒜 : ℤ → Submodule (ZMod 2) C :=
    TauCeti.Graded.extendByZero (QuantumAffineSpace.grade q₁)
  let instGA : GradedAlgebra 𝒜 :=
    TauCeti.Graded.gradedAlgebraExtendByZero (QuantumAffineSpace.grade q₁)
  let μ : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ ↦ 1
  let M : Fin 1 → Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ ↦ 0
  let x : Fin 1 → C := fun _ ↦ QuantumAffineSpace.gen 0
  let y : Fin 1 → C := fun _ ↦ (QuantumAffineSpace.gen 0 : C) ^ 2
  have hx1 : ∀ i : Fin 1, x i ∈ 𝒜 1 := fun _ ↦ by
    change (QuantumAffineSpace.gen 0 : C) ∈
      TauCeti.Graded.extendByZero (QuantumAffineSpace.grade q₁) (1 : ℕ)
    rw [TauCeti.Graded.extendByZero_natCast]
    exact QuantumAffineSpace.gen_mem_grade_one q₁ 0
  refine ⟨C, inferInstance, inferInstance, 𝒜, instGA, μ, M, x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { isSkewParam := isSkewParamMatrix_one
        isMuSymm := fun _ _ _ ↦ by simp [M, μ]
        x_mem := hx1
        y_mem := fun _ ↦ by
          change (QuantumAffineSpace.gen 0 : C) ^ 2 ∈
            TauCeti.Graded.extendByZero (QuantumAffineSpace.grade q₁) (2 : ℕ)
          rw [TauCeti.Graded.extendByZero_natCast, QuantumAffineSpace.gen_pow]
          exact QuantumAffineSpace.basis_mem_grade q₁ (Pi.single 0 2)
        adjoin_eq_top := by
          rw [eq_top_iff]
          rintro f -
          refine QuantumAffineSpace.induction_on f (zero_mem _) (fun α r ↦ ?_)
            (fun _ _ hu hv ↦ add_mem hu hv)
          refine Subalgebra.smul_mem _ ?_ r
          rw [QuantumAffineSpace.basis_eq_list_prod]
          have hfin1 : List.finRange 1 = [0] := rfl
          rw [hfin1, List.map_singleton, List.prod_singleton]
          exact pow_mem (Algebra.subset_adjoin (Or.inl ⟨0, rfl⟩)) (α 0)
        skew_rel := fun i j ↦ by
          fin_cases i; fin_cases j
          have hchar : (2 : ZMod 2) = 0 := rfl
          calc
            x 0 * x 0 + μ 0 0 • (x 0 * x 0)
                = (2 : ZMod 2) • (x 0 * x 0) := by
                  simp only [μ]; rw [one_smul, ← two_smul (ZMod 2) (x 0 * x 0)]
            _ = 0 := by rw [hchar, zero_smul]
            _ = ∑ l : Fin 1, M l 0 0 • y l := by simp [M]
        exists_normalizing := ⟨y, isNormalizingSequence_of_mem_center (k := ZMod 2) fun _ ↦
          Subalgebra.mem_center_iff.mpr fun a ↦ mul_comm a _, rfl⟩ }
  · rw [Fintype.linearIndependent_iff]
    intro c hc l
    fin_cases l
    simp only [Fin.sum_univ_one] at hc
    have hcoeff := congrArg (QuantumAffineSpace.coeff (Pi.single (0 : Fin 1) 2)) hc
    change QuantumAffineSpace.coeff (Pi.single 0 2) (c 0 • (QuantumAffineSpace.gen 0 : C) ^ 2) =
      QuantumAffineSpace.coeff (Pi.single 0 2) 0 at hcoeff
    rwa [QuantumAffineSpace.gen_pow, map_smul, QuantumAffineSpace.coeff_basis_self,
      smul_eq_mul, mul_one, map_zero] at hcoeff
  · have hemp : { c : C | ∃ i j : Fin 1, i < j ∧ c = x i * x j } = ∅ := by
      ext c; simp
    rw [hemp, Submodule.span_empty]
    exact disjoint_bot_left
  · intro l
    fin_cases l
    rw [degOneSqSubmodule_def]
    change x 0 ^ 2 ∈ 𝒜 1 * 𝒜 1
    rw [sq]
    exact Submodule.mul_mem_mul (hx1 0) (hx1 0)
  · have hbot :
        Submodule.span (ZMod 2)
          { c : C | ∃ i j : Fin 1, c = skewCliffordYMatrix M y i j } = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, j, rfl⟩
      simp [M]
    rw [hbot, finrank_bot]
  · intro hM
    exact hM.ne_zero (0 : Fin 1) rfl

private noncomputable def tszeBasisRat : Module.Basis (Fin 2) ℚ (TrivSqZeroExt ℚ ℚ) :=
  (Pi.basisFun ℚ (Fin 2)).map
    { toFun := fun f ↦ TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr (f 1)
      invFun := fun z i ↦ if i = 0 then z.fst else z.snd
      left_inv := fun f ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_add' := fun f g ↦ by ext <;> simp [add_comm, add_left_comm]
      map_smul' := fun r f ↦ by ext <;> simp }

private noncomputable def tszePieceRat (d : ℤ) : Submodule ℚ (TrivSqZeroExt ℚ ℚ) :=
  Submodule.span ℚ (tszeBasisRat '' { i : Fin 2 | (i : ℤ) = d })

private lemma tszeBasisRat_zero : tszeBasisRat 0 = 1 := by
  ext <;> simp [tszeBasisRat]

private lemma tszeBasisRat_one : tszeBasisRat 1 = TrivSqZeroExt.inr 1 := by
  ext <;> simp [tszeBasisRat]

private noncomputable instance instGradedAlgebraTszeRat : GradedAlgebra tszePieceRat :=
  let instGM : SetLike.GradedMonoid tszePieceRat :=
    { one_mem := by
        rw [← tszeBasisRat_zero]
        exact Submodule.subset_span ⟨0, rfl, rfl⟩
      mul_mem := fun i j a b ha hb ↦ by
        have hmul : a * b ∈ tszePieceRat i * tszePieceRat j := Submodule.mul_mem_mul ha hb
        refine (?_ : tszePieceRat i * tszePieceRat j ≤ tszePieceRat (i + j)) hmul
        rw [tszePieceRat, tszePieceRat, Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨u, rfl, rfl⟩, _, ⟨v, rfl, rfl⟩, rfl⟩
        change tszeBasisRat u * tszeBasisRat v ∈ tszePieceRat ((u : ℤ) + (v : ℤ))
        fin_cases u <;> fin_cases v <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
        · rw [tszeBasisRat_zero, one_mul]
          exact Submodule.subset_span ⟨0, rfl, tszeBasisRat_zero⟩
        · rw [tszeBasisRat_zero, one_mul]
          exact Submodule.subset_span ⟨1, by norm_num, rfl⟩
        · rw [tszeBasisRat_zero, mul_one]
          exact Submodule.subset_span ⟨1, by norm_num, rfl⟩
        · rw [tszeBasisRat_one, TrivSqZeroExt.inr_mul_inr]
          exact zero_mem _ }
  let hint : DirectSum.IsInternal tszePieceRat :=
    tszeBasisRat.isInternal_span_image_fiber (fun i : Fin 2 ↦ (i : ℤ))
  hint.gradedAlgebra

/-- **Characteristic-zero degenerate-`y` counterexample**: over `ℚ` at `n = 1` with
`C = TrivSqZeroExt ℚ ℚ ≅ ℚ[x]/(x^2)`, `M_0 = [[2]]`, `x_0 = inr 1`, and `y_0 = 0`, `C` is a
graded skew Clifford algebra in which `Disjoint (span {x i * x j | i < j}) (span (range y))`,
`LinearIndependent ℚ M`, and `y_0 ∈ (C_1)^2` all hold, while `finrank (span {Y_{ij}}) = 0 ≠ 1`
because `y` is not linearly independent. -/
theorem counterexample_char_zero_deg_y_skewClifford :
    ∃ (C : Type) (_ : Ring C) (_ : Algebra ℚ C)
      (𝒜 : ℤ → Submodule ℚ C) (_ : GradedAlgebra 𝒜)
      (μ : Matrix (Fin 1) (Fin 1) ℚ)
      (M : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ)
      (x y : Fin 1 → C),
      IsGradedSkewCliffordAlgebra ℚ μ M 𝒜 x y ∧
        Disjoint
          (Submodule.span ℚ { c : C | ∃ i j : Fin 1, i < j ∧ c = x i * x j })
          (Submodule.span ℚ (Set.range y)) ∧
        LinearIndependent ℚ M ∧
        (∀ l : Fin 1, y l ∈ degOneSqSubmodule ℚ 𝒜) ∧
        Module.finrank ℚ
          (Submodule.span ℚ
            { c : C | ∃ i j : Fin 1, c = skewCliffordYMatrix M y i j }) = 0 := by
  let μ : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ ↦ 1
  let M : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ := fun _ ↦ Matrix.of fun _ _ ↦ 2
  let x : Fin 1 → TrivSqZeroExt ℚ ℚ := fun _ ↦ TrivSqZeroExt.inr 1
  let y : Fin 1 → TrivSqZeroExt ℚ ℚ := fun _ ↦ 0
  refine ⟨TrivSqZeroExt ℚ ℚ, inferInstance, inferInstance, tszePieceRat, inferInstance,
    μ, M, x, y, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { isSkewParam := isSkewParamMatrix_one
        isMuSymm := fun _ _ _ ↦ by simp [M, μ]
        x_mem := fun _ ↦ by
          change TrivSqZeroExt.inr 1 ∈ tszePieceRat 1
          rw [← tszeBasisRat_one]
          exact Submodule.subset_span ⟨1, rfl, rfl⟩
        y_mem := fun _ ↦ zero_mem _
        adjoin_eq_top := by
          rw [eq_top_iff]
          rintro z -
          have hz : z = algebraMap ℚ (TrivSqZeroExt ℚ ℚ) z.fst + z.snd • x 0 := by
            rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z]
            ext <;> simp [x, Algebra.algebraMap_eq_smul_one]
          rw [hz]
          exact add_mem (Subalgebra.algebraMap_mem _ z.fst)
            (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨0, rfl⟩)) z.snd)
        skew_rel := fun i j ↦ by
          fin_cases i; fin_cases j
          simp [x, y, M, μ]
        exists_normalizing := ⟨y, isNormalizingSequence_of_mem_center (k := ℚ) fun _ ↦
          Subalgebra.zero_mem _, rfl⟩ }
  · have hemp : { c : TrivSqZeroExt ℚ ℚ | ∃ i j : Fin 1, i < j ∧ c = x i * x j } = ∅ := by
      ext c; simp
    rw [hemp, Submodule.span_empty]
    exact disjoint_bot_left
  · rw [Fintype.linearIndependent_iff]
    intro c hc l
    fin_cases l
    have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℚ ↦ A 0 0) hc
    simp only [Fin.sum_univ_one, Matrix.smul_apply, M, Matrix.of_apply, smul_eq_mul,
      Matrix.zero_apply] at h00
    exact (mul_eq_zero.mp h00).resolve_right (by norm_num)
  · intro _
    exact zero_mem _
  · have hbot :
        Submodule.span ℚ
          { c : TrivSqZeroExt ℚ ℚ | ∃ i j : Fin 1, c = skewCliffordYMatrix M y i j } = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, j, rfl⟩
      simp [y]
    rw [hbot, finrank_bot]

end LemmaIndependent

/-! ### 2. Skew-Parameter Matrix and Automorphism Conditions -/

section MatrixConditions

/-- Printed matrix-entry and skew-parameter condition: for all `l, k', i, j : Fin n` with `i < j`,
either `M l i j = 0` or `μ l k' ^ 2 = μ k' i * μ j k'`. -/
def SatisfiesRubianoMatrixCond {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ k' i * μ j k'

/-- Definitional unfolding of `SatisfiesRubianoMatrixCond`. -/
theorem satisfiesRubianoMatrixCond_def {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesRubianoMatrixCond μ M =
      ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ k' i * μ j k' := by rfl

@[simp, grind =]
theorem satisfiesRubianoMatrixCond_iff {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesRubianoMatrixCond μ M ↔
      ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ k' i * μ j k' := by rfl

/-- True relation-preservation condition for the diagonal generator scalings
`ν_{x_{k'}}(x_r) = -μ_{r,k'} x_r` when `y_l = x_l^2`: for all `l, k', i, j : Fin n` with `i < j`,
either `M l i j = 0` or `μ l k' ^ 2 = μ i k' * μ j k'`. -/
def SatisfiesTrueAutCond {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ i k' * μ j k'

/-- Definitional unfolding of `SatisfiesTrueAutCond`. -/
theorem satisfiesTrueAutCond_def {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesTrueAutCond μ M =
      ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ i k' * μ j k' := by rfl

@[simp, grind =]
theorem satisfiesTrueAutCond_iff {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesTrueAutCond μ M ↔
      ∀ (l k' i j : Fin n), i < j → M l i j = 0 ∨ μ l k' ^ 2 = μ i k' * μ j k' := by rfl

/-- Whenever every matrix `M l` is diagonal, `SatisfiesRubianoMatrixCond μ M` holds unconditionally
for every parameter matrix `μ`. -/
theorem satisfiesRubianoMatrixCond_of_isDiag {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hDiag : ∀ l : Fin n, (M l).IsDiag) :
    SatisfiesRubianoMatrixCond μ M :=
  fun l _ _ _ hij ↦ Or.inl (hDiag l (ne_of_lt hij))

/-- Whenever every matrix `M l` is diagonal, `SatisfiesTrueAutCond μ M` holds unconditionally for
every parameter matrix `μ`. -/
theorem satisfiesTrueAutCond_of_isDiag {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hDiag : ∀ l : Fin n, (M l).IsDiag) :
    SatisfiesTrueAutCond μ M :=
  fun l _ _ _ hij ↦ Or.inl (hDiag l (ne_of_lt hij))

/-- For the all-ones parameter matrix `μ = fun _ _ ↦ 1`, `SatisfiesRubianoMatrixCond` holds
unconditionally for every matrix family `M`. -/
theorem satisfiesRubianoMatrixCond_one {k : Type*} [Ring k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesRubianoMatrixCond (fun _ _ : Fin n ↦ (1 : k)) M :=
  fun _ _ _ _ _ ↦ Or.inr (by rw [one_pow, one_mul])

/-- For the all-ones parameter matrix `μ = fun _ _ ↦ 1`, `SatisfiesTrueAutCond` holds
unconditionally for every matrix family `M`. -/
theorem satisfiesTrueAutCond_one {k : Type*} [Ring k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesTrueAutCond (fun _ _ : Fin n ↦ (1 : k)) M :=
  fun _ _ _ _ _ ↦ Or.inr (by rw [one_pow, one_mul])

/-- When the skew parameter matrix `μ` is symmetric (`μᵀ = μ`), `SatisfiesRubianoMatrixCond μ M`
and `SatisfiesTrueAutCond μ M` coincide. -/
theorem satisfiesRubianoMatrixCond_iff_satisfiesTrueAutCond_of_isSymm {k : Type*} [Ring k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (hSymm : μ.IsSymm)
    (M : Fin n → Matrix (Fin n) (Fin n) k) :
    SatisfiesRubianoMatrixCond μ M ↔ SatisfiesTrueAutCond μ M := by
  have hμ : ∀ a b : Fin n, μ a b = μ b a := fun a b ↦ (hSymm.apply a b).symm
  simp only [satisfiesRubianoMatrixCond_iff, satisfiesTrueAutCond_iff]
  exact forall₄_congr fun _ k' i _ ↦ imp_congr_right fun _ ↦ or_congr_right (by rw [hμ k' i])

end MatrixConditions

/-! ### 3. First Four-Generator Matrix Family (`\label{examples}`, First Example) -/

section Example41

/-- Four-generator matrix family `M_1, M_2, M_3, M_4` parameterized by `γ : k`. -/
def example41M (k : Type*) [Ring k] (γ : k) : Fin 4 → Matrix (Fin 4) (Fin 4) k
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 1, 3 => γ
      | 2, 2 => 2
      | 3, 1 => -γ
      | _, _ => 0
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 0, 2 => 1
      | 2, 0 => -1
      | 3, 3 => 2
      | _, _ => 0
  | 2 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 2
      | 1, 3 => γ
      | 3, 1 => -γ
      | _, _ => 0
  | 3 => Matrix.of fun a b ↦
      match a, b with
      | 0, 2 => 1
      | 1, 1 => 2
      | 2, 0 => -1
      | _, _ => 0

/-- Skew-commutation parameter matrix `μ` for `example41M`, parameterized by `i_unit` and
`j_param` in a field `k`. -/
def example41Mu (k : Type*) [Field k] (i_unit j_param : k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1       | 0, 1 => i_unit     | 0, 2 => -1        | 0, 3 => i_unit
    | 1, 0 => -i_unit | 1, 1 => 1          | 1, 2 => -j_param⁻¹ | 1, 3 => -1
    | 2, 0 => -1      | 2, 1 => -j_param   | 2, 2 => 1         | 2, 3 => i_unit
    | 3, 0 => -i_unit | 3, 1 => -1         | 3, 2 => -i_unit   | 3, 3 => 1

/-- Entrywise evaluation of `example41M k γ`. -/
theorem example41M_apply (k : Type*) [Ring k] (γ : k) (l a b : Fin 4) :
    example41M k γ l a b =
      match l, a, b with
      | 0, 1, 3 => γ | 0, 2, 2 => 2 | 0, 3, 1 => -γ
      | 1, 0, 2 => 1 | 1, 2, 0 => -1 | 1, 3, 3 => 2
      | 2, 0, 0 => 2 | 2, 1, 3 => γ | 2, 3, 1 => -γ
      | 3, 0, 2 => 1 | 3, 1, 1 => 2 | 3, 2, 0 => -1
      | _, _, _ => 0 := by
  fin_cases l <;> fin_cases a <;> fin_cases b <;> rfl

/-- Entrywise evaluation of `example41Mu k i_unit j_param`. -/
theorem example41Mu_apply (k : Type*) [Field k] (i_unit j_param : k) (a b : Fin 4) :
    example41Mu k i_unit j_param a b =
      match a, b with
      | 0, 0 => 1       | 0, 1 => i_unit     | 0, 2 => -1        | 0, 3 => i_unit
      | 1, 0 => -i_unit | 1, 1 => 1          | 1, 2 => -j_param⁻¹ | 1, 3 => -1
      | 2, 0 => -1      | 2, 1 => -j_param   | 2, 2 => 1         | 2, 3 => i_unit
      | 3, 0 => -i_unit | 3, 1 => -1         | 3, 2 => -i_unit   | 3, 3 => 1 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- When `i_unit ^ 2 = -1` and `j_param = i_unit ∨ j_param = -i_unit`,
`example41Mu k i_unit j_param` is a skew parameter matrix. -/
theorem isSkewParamMatrix_example41Mu {k : Type*} [Field k] {i_unit j_param : k}
    (hi : i_unit ^ 2 = -1) (hj : j_param = i_unit ∨ j_param = -i_unit) :
    IsSkewParamMatrix (example41Mu k i_unit j_param) := by
  rw [isSkewParamMatrix_iff_isMultAntisymmetric, Matrix.isMultAntisymmetric_iff]
  have hi0 : i_unit ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hi; exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have hj0 : j_param ≠ 0 := by
    rcases hj with rfl | rfl
    · exact hi0
    · exact neg_ne_zero.mpr hi0
  have hi_mul : i_unit * -i_unit = 1 := by linear_combination -hi
  have hni_mul : -i_unit * i_unit = 1 := by linear_combination -hi
  refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example41Mu,
      Matrix.of_apply]
  all_goals first
    | ring1
    | exact hi_mul
    | exact hni_mul
    | (rw [neg_mul_neg, inv_mul_cancel₀ hj0])
    | (rw [neg_mul_neg, mul_inv_cancel₀ hj0])

/-- Every matrix in `example41M k γ` is `μ`-symmetric with respect to
`example41Mu k i_unit j_param`. -/
theorem isMuSymmetric_example41M {k : Type*} [Field k] (i_unit j_param γ : k) (l : Fin 4) :
    IsMuSymmetric (example41Mu k i_unit j_param) (example41M k γ l) := by
  intro a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example41M, example41Mu,
      Matrix.of_apply] <;> ring1

/-- Over any field of characteristic not `2`, the four matrices `example41M k γ` are linearly
independent for every `γ : k`. -/
theorem linearIndependent_example41M (k : Type*) [Field k] [NeZero (2 : k)] (γ : k) :
    LinearIndependent k (example41M k γ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 2 2) hc
  have h33 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 3 3) hc
  have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 0 0) hc
  have h11 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 1 1) hc
  simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    example41M, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero, zero_add] at h22 h33 h00 h11
  intro l
  fin_cases l
  · exact (mul_eq_zero.mp h22).resolve_right h2
  · exact (mul_eq_zero.mp h33).resolve_right h2
  · exact (mul_eq_zero.mp h00).resolve_right h2
  · exact (mul_eq_zero.mp h11).resolve_right h2

/-- On the branch `j_param = -i_unit` with `i_unit ^ 2 = -1`, `SatisfiesRubianoMatrixCond` holds
for `example41Mu k i_unit (-i_unit)` and `example41M k γ`. -/
theorem satisfiesRubianoMatrixCond_example41_neg {k : Type*} [Field k] {i_unit : k}
    (hi : i_unit ^ 2 = -1) (γ : k) :
    SatisfiesRubianoMatrixCond (example41Mu k i_unit (-i_unit)) (example41M k γ) := by
  have hinv : (-i_unit)⁻¹ = i_unit :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hi)
  intro l k' a b hab
  fin_cases a <;> fin_cases b
  all_goals simp at hab
  all_goals fin_cases l
  all_goals first
    | exact Or.inl rfl
    | (right; fin_cases k' <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example41Mu,
          Matrix.of_apply, neg_neg, hinv] <;>
        linear_combination hi)

/-- On the branch `j_param = i_unit` with `i_unit ^ 2 = -1` in characteristic not `2`, whenever
`γ ≠ 0`, `SatisfiesRubianoMatrixCond` fails for `example41Mu k i_unit i_unit` and `example41M k γ`
(witnessed at `l = 0, k' = 2, i = 1, j = 3`). -/
theorem not_satisfiesRubianoMatrixCond_example41_pos {k : Type*} [Field k] [NeZero (2 : k)]
    {i_unit γ : k} (hi : i_unit ^ 2 = -1) (hγ : γ ≠ 0) :
    ¬ SatisfiesRubianoMatrixCond (example41Mu k i_unit i_unit) (example41M k γ) := by
  intro hcond
  have hspec := hcond 0 2 1 3 (by decide)
  simp only [Fin.isValue, example41M, example41Mu, Matrix.of_apply] at hspec
  rcases hspec with h0 | heq
  · exact hγ h0
  · have h2 : (2 : k) = 0 := by linear_combination heq + hi
    exact NeZero.ne (2 : k) h2

/-- Concrete instantiation over `ℂ` at `i_unit = Complex.I`, `j_param = Complex.I`, and `γ = 1`:
`SatisfiesRubianoMatrixCond` fails. -/
theorem not_satisfiesRubianoMatrixCond_example41_complex :
    ¬ SatisfiesRubianoMatrixCond (example41Mu ℂ Complex.I Complex.I) (example41M ℂ 1) :=
  not_satisfiesRubianoMatrixCond_example41_pos Complex.I_sq one_ne_zero

/-- For every choice of `j_param : k` (in particular both `j_param = i_unit` and
`j_param = -i_unit`), when `i_unit ^ 2 = -1`, `2 ≠ 0`, and `γ ≠ 0`, the true automorphism
condition `SatisfiesTrueAutCond` fails for `example41Mu k i_unit j_param` and `example41M k γ`
(witnessed at `l = 0, k' = 0, i = 1, j = 3`). -/
theorem not_satisfiesTrueAutCond_example41 {k : Type*} [Field k] [NeZero (2 : k)]
    {i_unit j_param γ : k} (hi : i_unit ^ 2 = -1) (hγ : γ ≠ 0) :
    ¬ SatisfiesTrueAutCond (example41Mu k i_unit j_param) (example41M k γ) := by
  intro hcond
  have hspec := hcond 0 0 1 3 (by decide)
  simp only [Fin.isValue, example41M, example41Mu, Matrix.of_apply] at hspec
  rcases hspec with h0 | heq
  · exact hγ h0
  · have h2 : (2 : k) = 0 := by linear_combination heq + hi
    exact NeZero.ne (2 : k) h2

end Example41

/-! ### 4. Second Four-Generator Matrix Family (`\label{examples}`, Second Example) -/

section Example42

/-- Four-generator matrix family `M_1, M_2, M_3, M_4` parameterized by `α₁, β₁, α₂, β₂, sgn : k`
(where `sgn` represents the `±` sign in `(M_3)_{12} = (M_3)_{21} = sgn * α₂`). -/
def example42M (k : Type*) [Field k] (α₁ β₁ α₂ β₂ sgn : k) : Fin 4 → Matrix (Fin 4) (Fin 4) k
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 2, 2 => 2 * α₁⁻¹
      | 3, 3 => 2 * β₁⁻¹
      | _, _ => 0
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 2 * β₁
      | 0, 2 => β₂
      | 2, 0 => β₂
      | 2, 2 => -2 * α₁⁻¹ * β₁
      | _, _ => 0
  | 2 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 2 * α₁
      | 0, 1 => sgn * α₂
      | 0, 3 => α₂
      | 1, 0 => sgn * α₂
      | 1, 3 => 1
      | 3, 0 => α₂
      | 3, 1 => 1
      | 3, 3 => -2 * α₁ * β₁⁻¹
      | _, _ => 0
  | 3 => Matrix.of fun a b ↦
      match a, b with
      | 1, 1 => 2
      | _, _ => 0

/-- Symmetric skew-commutation parameter matrix `μ` with `±1` entries for `example42M`. -/
def example42Mu (k : Type*) [Ring k] : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1
    | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1

/-- Entrywise evaluation of `example42M k α₁ β₁ α₂ β₂ sgn`. -/
theorem example42M_apply (k : Type*) [Field k] (α₁ β₁ α₂ β₂ sgn : k) (l a b : Fin 4) :
    example42M k α₁ β₁ α₂ β₂ sgn l a b =
      match l, a, b with
      | 0, 2, 2 => 2 * α₁⁻¹ | 0, 3, 3 => 2 * β₁⁻¹
      | 1, 0, 0 => 2 * β₁ | 1, 0, 2 => β₂ | 1, 2, 0 => β₂ | 1, 2, 2 => -2 * α₁⁻¹ * β₁
      | 2, 0, 0 => 2 * α₁ | 2, 0, 1 => sgn * α₂ | 2, 0, 3 => α₂
      | 2, 1, 0 => sgn * α₂ | 2, 1, 3 => 1 | 2, 3, 0 => α₂ | 2, 3, 1 => 1
      | 2, 3, 3 => -2 * α₁ * β₁⁻¹
      | 3, 1, 1 => 2
      | _, _, _ => 0 := by
  fin_cases l <;> fin_cases a <;> fin_cases b <;> rfl

/-- Entrywise evaluation of `example42Mu k`. -/
theorem example42Mu_apply (k : Type*) [Ring k] (a b : Fin 4) :
    example42Mu k a b =
      match a, b with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => 1  | 1, 2 => -1 | 1, 3 => 1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1
      | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `example42Mu k` is a symmetric matrix. -/
theorem isSymm_example42Mu (k : Type*) [Ring k] : (example42Mu k).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- Over any commutative ring `k`, `example42Mu k` is a skew parameter matrix. -/
theorem isSkewParamMatrix_example42Mu (k : Type*) [CommRing k] :
    IsSkewParamMatrix (example42Mu k) := by
  rw [isSkewParamMatrix_iff_isMultAntisymmetric, Matrix.isMultAntisymmetric_iff]
  refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example42Mu,
      Matrix.of_apply] <;> ring1

/-- Every matrix in `example42M k α₁ β₁ α₂ β₂ sgn` is `μ`-symmetric with respect to `example42Mu k`
for all parameter values. -/
theorem isMuSymmetric_example42M {k : Type*} [Field k] (α₁ β₁ α₂ β₂ sgn : k) (l : Fin 4) :
    IsMuSymmetric (example42Mu k) (example42M k α₁ β₁ α₂ β₂ sgn l) := by
  intro a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example42M, example42Mu,
      Matrix.of_apply] <;> ring1

/-- Over a field of characteristic not `2`, if `α₁ ≠ 0` and `β₁ ≠ 0`, then the four matrices
`example42M k α₁ β₁ α₂ β₂ sgn` are `k`-linearly independent. -/
theorem linearIndependent_example42M {k : Type*} [Field k] [NeZero (2 : k)]
    {α₁ β₁ : k} (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (α₂ β₂ sgn : k) :
    LinearIndependent k (example42M k α₁ β₁ α₂ β₂ sgn) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h11 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 1 1) hc
  have h13 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 1 3) hc
  have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 0 0) hc
  have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) k ↦ A 2 2) hc
  simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    example42M, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    at h11 h13 h00 h22
  have hc3 : c 3 = 0 := (mul_eq_zero.mp h11).resolve_right h2
  have hc2 : c 2 = 0 := h13
  rw [hc2, zero_mul, add_zero] at h00
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h00).resolve_right (mul_ne_zero h2 hβ₁)
  rw [hc1, zero_mul, add_zero] at h22
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h22).resolve_right (mul_ne_zero h2 (inv_ne_zero hα₁))
  intro l
  fin_cases l
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- Over a field of characteristic not `2`, `SatisfiesRubianoMatrixCond` holds for `example42Mu k`
and `example42M k α₁ β₁ α₂ β₂ sgn` if and only if `α₂ = 0` and `β₂ = 0`. -/
theorem satisfiesRubianoMatrixCond_example42_iff {k : Type*} [Field k] [NeZero (2 : k)]
    (α₁ β₁ α₂ β₂ sgn : k) :
    SatisfiesRubianoMatrixCond (example42Mu k) (example42M k α₁ β₁ α₂ β₂ sgn) ↔
      α₂ = 0 ∧ β₂ = 0 := by
  have h1ne : (1 : k) ≠ -1 := by
    intro h1
    have h2 : (2 : k) = 0 := by linear_combination h1
    exact NeZero.ne (2 : k) h2
  refine ⟨fun hcond ↦ ⟨?_, ?_⟩, ?_⟩
  · have hα := hcond 2 2 0 3 (by decide)
    simp only [Fin.isValue, example42M, example42Mu, Matrix.of_apply, one_pow, one_mul] at hα
    exact hα.resolve_right h1ne
  · have hβ := hcond 1 1 0 2 (by decide)
    simp only [Fin.isValue, example42M, example42Mu, Matrix.of_apply, one_pow, one_mul] at hβ
    exact hβ.resolve_right h1ne
  · rintro ⟨rfl, rfl⟩ l k' a b hab
    fin_cases a <;> fin_cases b
    all_goals simp at hab
    all_goals fin_cases l
    all_goals first
      | (left; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          example42M, Matrix.of_apply, mul_zero]; done)
      | (right; fin_cases k' <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example42Mu,
            Matrix.of_apply] <;> ring1)

/-- Because `example42Mu k` is symmetric, `SatisfiesTrueAutCond` for `example42M` likewise holds if
and only if `α₂ = 0 ∧ β₂ = 0`. -/
theorem satisfiesTrueAutCond_example42_iff {k : Type*} [Field k] [NeZero (2 : k)]
    (α₁ β₁ α₂ β₂ sgn : k) :
    SatisfiesTrueAutCond (example42Mu k) (example42M k α₁ β₁ α₂ β₂ sgn) ↔
      α₂ = 0 ∧ β₂ = 0 := by
  rw [← satisfiesRubianoMatrixCond_iff_satisfiesTrueAutCond_of_isSymm (isSymm_example42Mu k),
    satisfiesRubianoMatrixCond_example42_iff]

/-- Explicit counterexample over `ℚ` at `(α₁, β₁, α₂, β₂, sgn) = (1, 1, 0, 1, 1)`: all printed
parameter constraints `α₂ * (α₂ - 1) = 0`, `(α₁ ^ 2 + α₂ ^ 2 * β₁) * (β₁ ^ 2 + β₂ ^ 2 * α₁) ≠ 0`,
`α₁ ≠ 0`, and `β₁ ≠ 0` hold, while `SatisfiesRubianoMatrixCond` (and `SatisfiesTrueAutCond`)
fails. -/
theorem example42_rat_counterexample :
    (0 : ℚ) * (0 - 1) = 0 ∧
      ((1 : ℚ) ^ 2 + 0 ^ 2 * 1) * (1 ^ 2 + 1 ^ 2 * 1) ≠ 0 ∧
      (1 : ℚ) ≠ 0 ∧
      LinearIndependent ℚ (example42M ℚ 1 1 0 1 1) ∧
      ¬ SatisfiesRubianoMatrixCond (example42Mu ℚ) (example42M ℚ 1 1 0 1 1) ∧
      ¬ SatisfiesTrueAutCond (example42Mu ℚ) (example42M ℚ 1 1 0 1 1) := by
  refine ⟨by norm_num, by norm_num, one_ne_zero,
    linearIndependent_example42M one_ne_zero one_ne_zero 0 1 1, ?_, ?_⟩
  · rw [satisfiesRubianoMatrixCond_example42_iff]; norm_num
  · rw [satisfiesTrueAutCond_example42_iff]; norm_num

end Example42

/-! ### 5. Third Four-Generator Matrix Family (`\label{examples}`, Third Example) -/

section Example43

/-- Four-generator matrix family `M_1, M_2, M_3, M_4` parameterized by `μ₁₄ : k`, in which
`M_3 = 0` (`index 2 : Fin 4`). -/
def example43M (k : Type*) [Field k] (μ₁₄ : k) : Fin 4 → Matrix (Fin 4) (Fin 4) k
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 1, 3 => -1
      | 3, 1 => -(μ₁₄ ^ 2)⁻¹
      | _, _ => 0
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 3, 3 => 2
      | _, _ => 0
  | 2 => 0
  | 3 => Matrix.of fun a b ↦
      match a, b with
      | 1, 1 => 2
      | 1, 2 => -1
      | 2, 1 => -1
      | _, _ => 0

/-- Skew-commutation parameter matrix `μ` for `example43M`, parameterized by `μ₁₄` and sign
`sgn : k`. -/
def example43Mu (k : Type*) [Field k] (μ₁₄ sgn : k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1           | 0, 1 => μ₁₄          | 0, 2 => sgn * μ₁₄    | 0, 3 => μ₁₄
    | 1, 0 => μ₁₄⁻¹       | 1, 1 => 1            | 1, 2 => 1            | 1, 3 => μ₁₄ ^ 2
    | 2, 0 => sgn * μ₁₄⁻¹ | 2, 1 => 1            | 2, 2 => 1            | 2, 3 => μ₁₄ ^ 2
    | 3, 0 => μ₁₄         | 3, 1 => (μ₁₄ ^ 2)⁻¹  | 3, 2 => (μ₁₄ ^ 2)⁻¹  | 3, 3 => 1

/-- Entrywise evaluation of `example43M k μ₁₄`. -/
theorem example43M_apply (k : Type*) [Field k] (μ₁₄ : k) (l a b : Fin 4) :
    example43M k μ₁₄ l a b =
      match l, a, b with
      | 0, 1, 3 => -1 | 0, 3, 1 => -(μ₁₄ ^ 2)⁻¹
      | 1, 3, 3 => 2
      | 3, 1, 1 => 2 | 3, 1, 2 => -1 | 3, 2, 1 => -1
      | _, _, _ => 0 := by
  fin_cases l <;> fin_cases a <;> fin_cases b <;> rfl

/-- Entrywise evaluation of `example43Mu k μ₁₄ sgn`. -/
theorem example43Mu_apply (k : Type*) [Field k] (μ₁₄ sgn : k) (a b : Fin 4) :
    example43Mu k μ₁₄ sgn a b =
      match a, b with
      | 0, 0 => 1           | 0, 1 => μ₁₄          | 0, 2 => sgn * μ₁₄    | 0, 3 => μ₁₄
      | 1, 0 => μ₁₄⁻¹       | 1, 1 => 1            | 1, 2 => 1            | 1, 3 => μ₁₄ ^ 2
      | 2, 0 => sgn * μ₁₄⁻¹ | 2, 1 => 1            | 2, 2 => 1            | 2, 3 => μ₁₄ ^ 2
      | 3, 0 => μ₁₄         | 3, 1 => (μ₁₄ ^ 2)⁻¹  | 3, 2 => (μ₁₄ ^ 2)⁻¹  | 3, 3 => 1 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The third matrix `example43M k μ₁₄ 2` (`M_3`) is identically zero for every `μ₁₄ : k`. -/
@[simp]
theorem example43M_two_eq_zero (k : Type*) [Field k] (μ₁₄ : k) :
    example43M k μ₁₄ 2 = 0 := by rfl

/-- Over every field `k` and for every `μ₁₄ : k`, the matrix family `example43M k μ₁₄` is not
`k`-linearly independent because `example43M k μ₁₄ 2 = 0`. -/
theorem not_linearIndependent_example43M (k : Type*) [Field k] (μ₁₄ : k) :
    ¬ LinearIndependent k (example43M k μ₁₄) := fun h ↦
  h.ne_zero (2 : Fin 4) (example43M_two_eq_zero k μ₁₄)

/-- When `μ₁₄ ^ 2 = 1` and `sgn = 1 ∨ sgn = -1`, `example43Mu k μ₁₄ sgn` is a skew parameter
matrix. -/
theorem isSkewParamMatrix_example43Mu {k : Type*} [Field k] {μ₁₄ sgn : k}
    (hμ : μ₁₄ ^ 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsSkewParamMatrix (example43Mu k μ₁₄ sgn) := by
  rw [isSkewParamMatrix_iff_isMultAntisymmetric, Matrix.isMultAntisymmetric_iff]
  have hμ0 : μ₁₄ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hμ; exact zero_ne_one hμ
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> ring1
  refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example43Mu,
      Matrix.of_apply, hμ, inv_one]
  all_goals first
    | ring1
    | exact mul_inv_cancel₀ hμ0
    | exact inv_mul_cancel₀ hμ0
    | (calc (sgn * μ₁₄) * (sgn * μ₁₄⁻¹) = sgn ^ 2 * (μ₁₄ * μ₁₄⁻¹) := by ring1
        _ = 1 := by rw [hsgn2, mul_inv_cancel₀ hμ0, one_mul])
    | (calc (sgn * μ₁₄⁻¹) * (sgn * μ₁₄) = sgn ^ 2 * (μ₁₄⁻¹ * μ₁₄) := by ring1
        _ = 1 := by rw [hsgn2, inv_mul_cancel₀ hμ0, one_mul])
    | (rw [← sq]; exact hμ)

/-- Whenever `μ₁₄ ≠ 0` (in particular when `μ₁₄ ^ 2 = 1`), every matrix in `example43M k μ₁₄` is
`μ`-symmetric with respect to `example43Mu k μ₁₄ sgn`. -/
theorem isMuSymmetric_example43M {k : Type*} [Field k] {μ₁₄ : k} (hμ0 : μ₁₄ ≠ 0)
    (sgn : k) (l : Fin 4) :
    IsMuSymmetric (example43Mu k μ₁₄ sgn) (example43M k μ₁₄ l) := by
  have hsq0 : μ₁₄ ^ 2 ≠ 0 := pow_ne_zero 2 hμ0
  intro a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example43M, example43Mu,
      Matrix.of_apply, Matrix.zero_apply]
  all_goals first
    | ring1
    | (rw [mul_neg, mul_inv_cancel₀ hsq0])

/-- When `μ₁₄ ^ 2 = 1`, `example43Mu k μ₁₄ sgn` is symmetric (`μᵀ = μ`). -/
theorem isSymm_example43Mu_of_sq_eq_one {k : Type*} [Field k] {μ₁₄ : k}
    (hμ : μ₁₄ ^ 2 = 1) (sgn : k) :
    (example43Mu k μ₁₄ sgn).IsSymm := by
  have hμ0 : μ₁₄ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hμ; exact zero_ne_one hμ
  have hinv : μ₁₄⁻¹ = μ₁₄ := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.transpose_apply,
      example43Mu, Matrix.of_apply, hμ, hinv, inv_one]

/-- When `μ₁₄ ^ 2 = 1` and `sgn = 1` (the `+` branch), `SatisfiesRubianoMatrixCond` holds for
`example43Mu k μ₁₄ 1` and `example43M k μ₁₄`. -/
theorem satisfiesRubianoMatrixCond_example43_pos {k : Type*} [Field k] {μ₁₄ : k}
    (hμ : μ₁₄ ^ 2 = 1) :
    SatisfiesRubianoMatrixCond (example43Mu k μ₁₄ 1) (example43M k μ₁₄) := by
  have hμ0 : μ₁₄ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hμ; exact zero_ne_one hμ
  intro l k' a b hab
  fin_cases a <;> fin_cases b
  all_goals simp at hab
  all_goals fin_cases l
  all_goals first
    | exact Or.inl rfl
    | (right; fin_cases k' <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example43Mu,
          Matrix.of_apply, hμ, inv_one, one_mul] <;>
        first | ring1 | exact (mul_inv_cancel₀ hμ0).symm | linear_combination -hμ)

/-- When `μ₁₄ ^ 2 = 1` and `sgn = 1`, `SatisfiesTrueAutCond` also holds for
`example43Mu k μ₁₄ 1` and `example43M k μ₁₄`. -/
theorem satisfiesTrueAutCond_example43_pos {k : Type*} [Field k] {μ₁₄ : k}
    (hμ : μ₁₄ ^ 2 = 1) :
    SatisfiesTrueAutCond (example43Mu k μ₁₄ 1) (example43M k μ₁₄) :=
  (satisfiesRubianoMatrixCond_iff_satisfiesTrueAutCond_of_isSymm
    (isSymm_example43Mu_of_sq_eq_one hμ 1) (example43M k μ₁₄)).mp
    (satisfiesRubianoMatrixCond_example43_pos hμ)

/-- On the `-` branch `sgn = -1` in characteristic not `2`, even when `μ₁₄ ^ 2 = 1`,
`SatisfiesRubianoMatrixCond` fails for `example43Mu k μ₁₄ (-1)` and `example43M k μ₁₄` (witnessed
at `l = 3, k' = 0, i = 1, j = 2`). -/
theorem not_satisfiesRubianoMatrixCond_example43_neg {k : Type*} [Field k] [NeZero (2 : k)]
    {μ₁₄ : k} (hμ : μ₁₄ ^ 2 = 1) :
    ¬ SatisfiesRubianoMatrixCond (example43Mu k μ₁₄ (-1)) (example43M k μ₁₄) := by
  have hμ0 : μ₁₄ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hμ; exact zero_ne_one hμ
  intro hcond
  have hspec := hcond 3 0 1 2 (by decide)
  simp only [Fin.isValue, example43M, example43Mu, Matrix.of_apply, hμ] at hspec
  rcases hspec with h0 | heq
  · exact one_ne_zero (neg_eq_zero.mp h0)
  · have hrhs : μ₁₄ * (-1 * μ₁₄⁻¹) = -1 := by
      calc μ₁₄ * (-1 * μ₁₄⁻¹) = -(μ₁₄ * μ₁₄⁻¹) := by ring1
        _ = -1 := by rw [mul_inv_cancel₀ hμ0]
    rw [hrhs] at heq
    have h2 : (2 : k) = 0 := by linear_combination heq
    exact NeZero.ne (2 : k) h2

/-- Over a field of characteristic not `2`, for `μ₁₄ ^ 2 = 1` and `sgn = 1 ∨ sgn = -1`,
`SatisfiesRubianoMatrixCond (example43Mu k μ₁₄ sgn) (example43M k μ₁₄)` holds if and only if
`sgn = 1`. -/
theorem satisfiesRubianoMatrixCond_example43_iff {k : Type*} [Field k] [NeZero (2 : k)]
    {μ₁₄ sgn : k} (hμ : μ₁₄ ^ 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    SatisfiesRubianoMatrixCond (example43Mu k μ₁₄ sgn) (example43M k μ₁₄) ↔ sgn = 1 := by
  rcases hsgn with rfl | rfl
  · exact iff_of_true (satisfiesRubianoMatrixCond_example43_pos hμ) rfl
  · refine iff_of_false (not_satisfiesRubianoMatrixCond_example43_neg hμ) fun h ↦ ?_
    have h2 : (2 : k) = 0 := by linear_combination -h
    exact NeZero.ne (2 : k) h2

end Example43

/-! ### 6. Three-Generator Non-Smooth Matrix Family -/

section Example44

/-- Three-generator Nafari–Vancliff matrix family `M_1, M_2, M_3` over a field `k`. -/
def example44M (k : Type*) [Field k] : Fin 3 → Matrix (Fin 3) (Fin 3) k
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 2
      | _, _ => 0
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 1, 1 => 2
      | _, _ => 0
  | 2 => Matrix.of fun a b ↦
      match a, b with
      | 0, 1 => 1
      | 1, 0 => (2 : k)⁻¹
      | 2, 2 => 2
      | _, _ => 0

/-- Skew-commutation parameter matrix `μ` for `example44M` with `μ_{01} = 2` and
`μ_{10} = 2⁻¹`. -/
def example44Mu (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1        | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => (2 : k)⁻¹ | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1        | 2, 1 => 1 | 2, 2 => 1

/-- Entrywise evaluation of `example44M k`. -/
theorem example44M_apply (k : Type*) [Field k] (l a b : Fin 3) :
    example44M k l a b =
      match l, a, b with
      | 0, 0, 0 => 2
      | 1, 1, 1 => 2
      | 2, 0, 1 => 1 | 2, 1, 0 => (2 : k)⁻¹ | 2, 2, 2 => 2
      | _, _, _ => 0 := by
  fin_cases l <;> fin_cases a <;> fin_cases b <;> rfl

/-- Entrywise evaluation of `example44Mu k`. -/
theorem example44Mu_apply (k : Type*) [Field k] (a b : Fin 3) :
    example44Mu k a b =
      match a, b with
      | 0, 0 => 1        | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => (2 : k)⁻¹ | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1        | 2, 1 => 1 | 2, 2 => 1 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Over any field of characteristic not `2`, `example44Mu k` is a skew parameter matrix. -/
theorem isSkewParamMatrix_example44Mu (k : Type*) [Field k] [NeZero (2 : k)] :
    IsSkewParamMatrix (example44Mu k) := by
  rw [isSkewParamMatrix_iff_isMultAntisymmetric, Matrix.isMultAntisymmetric_iff]
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example44Mu,
      Matrix.of_apply]
  all_goals first
    | ring1
    | exact mul_inv_cancel₀ h2
    | exact inv_mul_cancel₀ h2

/-- Over any field of characteristic not `2`, every matrix in `example44M k` is `μ`-symmetric with
respect to `example44Mu k`. -/
theorem isMuSymmetric_example44M (k : Type*) [Field k] [NeZero (2 : k)] (l : Fin 3) :
    IsMuSymmetric (example44Mu k) (example44M k l) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  intro a b
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, example44M, example44Mu,
      Matrix.of_apply]
  all_goals first
    | ring1
    | exact (mul_inv_cancel₀ h2).symm

/-- Over any field of characteristic not `2`, the three matrices `example44M k` are `k`-linearly
independent. -/
theorem linearIndependent_example44M (k : Type*) [Field k] [NeZero (2 : k)] :
    LinearIndependent k (example44M k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A 0 0) hc
  have h11 := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A 1 1) hc
  have h22 := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A 2 2) hc
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    example44M, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero, zero_add] at h00 h11 h22
  intro l
  fin_cases l
  · exact (mul_eq_zero.mp h00).resolve_right h2
  · exact (mul_eq_zero.mp h11).resolve_right h2
  · exact (mul_eq_zero.mp h22).resolve_right h2

/-- Over any field of characteristic not `2`, `SatisfiesRubianoMatrixCond` fails for `example44Mu k`
and `example44M k` (witnessed at `l = 2, k' = 0, i = 0, j = 1`). -/
theorem not_satisfiesRubianoMatrixCond_example44 (k : Type*) [Field k] [NeZero (2 : k)] :
    ¬ SatisfiesRubianoMatrixCond (example44Mu k) (example44M k) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  intro hcond
  have hspec := hcond 2 0 0 1 (by decide)
  simp only [Fin.isValue, example44M, example44Mu, Matrix.of_apply, one_pow, one_mul] at hspec
  rcases hspec with h10 | heq
  · exact one_ne_zero h10
  · have h2eq1 : (2 : k) = 1 := by
      have hm := congrArg (2 * ·) heq
      simpa only [mul_one, mul_inv_cancel₀ h2] using hm
    have h10 : (1 : k) = 0 := by linear_combination h2eq1
    exact one_ne_zero h10

/-- Over any field of characteristic not `2`, `SatisfiesTrueAutCond` also fails for `example44Mu k`
and `example44M k` (witnessed at `l = 2, k' = 0, i = 0, j = 1`). -/
theorem not_satisfiesTrueAutCond_example44 (k : Type*) [Field k] [NeZero (2 : k)] :
    ¬ SatisfiesTrueAutCond (example44Mu k) (example44M k) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  intro hcond
  have hspec := hcond 2 0 0 1 (by decide)
  simp only [Fin.isValue, example44M, example44Mu, Matrix.of_apply, one_pow, one_mul] at hspec
  rcases hspec with h10 | heq
  · exact one_ne_zero h10
  · have h2eq1 : (2 : k) = 1 := by
      have hm := congrArg (2 * ·) heq
      simpa only [mul_one, mul_inv_cancel₀ h2] using hm
    have h10 : (1 : k) = 0 := by linear_combination h2eq1
    exact one_ne_zero h10

end Example44

end Papers.arxiv_2511_15113
