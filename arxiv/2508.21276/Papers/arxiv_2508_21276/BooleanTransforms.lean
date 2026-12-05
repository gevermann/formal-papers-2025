module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.GraphCuts
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Boolean Fourier and Subset Möbius Transforms

Formalization of the Boolean cube Fourier basis and transform (Section 3.1) and the subset poset
Möbius basis and transform (Section 3.2) of Mark Van Raamsdonk, *Finite entropy sums in quantum
field theory* (`arXiv:2508.21276v1`), on `EuclideanSpace ℝ (Finset V)`.

## Main declarations

* `Papers.arxiv_2508_21276.fourierBasis` and
  `Papers.arxiv_2508_21276.inner_fourierBasis`: the Boolean Fourier basis vectors
  `χ_σ = ∑ τ, (-1)^{|σ ∩ τ|} [τ]` satisfying `(χ_σ, χ_τ) = 2^{|V|} δ_{σ, τ}`.
* `Papers.arxiv_2508_21276.fourierCoeff`,
  `Papers.arxiv_2508_21276.eq_sum_fourierCoeff_mul_fourierBasis`, and
  `Papers.arxiv_2508_21276.fourierBasisBundled`: the Boolean Fourier coefficients `T̂(σ)` and
  basis expansion `T = ∑ σ, T̂(σ) • χ_σ`.
* `Papers.arxiv_2508_21276.moebiusBasis`, `Papers.arxiv_2508_21276.moebiusCoeff`,
  `Papers.arxiv_2508_21276.eq_sum_moebiusCoeff_mul_moebiusBasis`, and
  `Papers.arxiv_2508_21276.moebiusBasisBundled`: the subset Möbius basis
  `μ_σ = ∑_{τ ⊇ σ} [τ]`, Möbius transform `T̃(σ) = ∑_{τ ⊆ σ} (-1)^{|σ| - |τ|} T(τ)`, connection
  to `IncidenceAlgebra.mu`, and basis expansion `T = ∑ σ, T̃(σ) • μ_σ`.
* `Papers.arxiv_2508_21276.inner_eq_sum_moebiusCoeff`: inner-product formula
  `(S, T) = ∑ η, T̃(η) (∑_{χ ⊇ η} S(χ))` used in characterizing orthogonal complements.

## Source correspondence

* Section 3.1, Definition (`main.tex:286–292`) and Proposition (`\label{Fourier}`,
  `main.tex:294–317`): `fourierBasis`, `inner_fourierBasis`, `fourierCoeff`,
  `fourierCoeff_eq_inner`, `eq_sum_fourierCoeff_mul_fourierBasis`, `fourierBasisBundled`.
* Section 3.2, Definition (`main.tex:413–418`) and Proposition (`\label{Möbius}`,
  `main.tex:419–440`): `moebiusBasis`, `moebiusCoeff`,
  `moebiusCoeff_eq_sum_mu`, `sum_Icc_neg_one_pow_card_sub`,
  `eq_sum_moebiusCoeff_mul_moebiusBasis`, `moebiusBasisBundled`.
* Section 3.2 (`main.tex:444–449`, `main.tex:496–501`): `inner_eq_sum_moebiusCoeff`,
  `moebiusBasis_singleton_apply`, `moebiusBasis_singleton_compl_apply`,
  `moebiusBasis_pair_apply`, `moebiusBasis_pair_compl_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open Module

section BooleanFourier

open scoped symmDiff

/-- Toggling membership of a vertex `v` in `α` multiplies `(-1)^{|s ∩ α|}` by `-1` if `v ∈ s` and
by `1` if `v ∉ s`. -/
theorem neg_one_pow_card_inter_symmDiff_singleton {V : Type*} [DecidableEq V]
    (s α : Finset V) (v : V) :
    (-1 : ℝ) ^ (s ∩ (α ∆ {v})).card =
      (if v ∈ s then -1 else 1) * (-1 : ℝ) ^ (s ∩ α).card := by
  by_cases hvs : v ∈ s
  · simp only [hvs, ↓reduceIte, neg_one_mul]
    by_cases hva : v ∈ α
    · have hsub : v ∈ s ∩ α := Finset.mem_inter.mpr ⟨hvs, hva⟩
      have heq : s ∩ (α ∆ {v}) = (s ∩ α).erase v := by
        ext x
        by_cases hx : x = v <;> simp [Finset.mem_symmDiff, hvs, hva, hx]
      rw [heq, ← Finset.card_erase_add_one hsub, pow_succ']
      ring
    · have hnot : v ∉ s ∩ α := fun h ↦ hva (Finset.mem_inter.mp h).2
      have heq : s ∩ (α ∆ {v}) = insert v (s ∩ α) := by
        ext x
        by_cases hx : x = v <;> simp [Finset.mem_symmDiff, hvs, hva, hx]
      rw [heq, Finset.card_insert_of_notMem hnot, pow_succ']
      ring
  · simp only [hvs, ↓reduceIte, one_mul]
    have heq : s ∩ (α ∆ {v}) = s ∩ α := by
      ext x
      by_cases hx : x = v <;> simp [Finset.mem_symmDiff, hvs, hx]
    rw [heq]

/-- Boolean cube character orthogonality:
`∑ α : Finset V, (-1)^{|σ ∩ α|} (-1)^{|τ ∩ α|} = 2^{|V|} δ_{σ, τ}`. -/
theorem sum_neg_one_pow_card_inter_mul {V : Type*} [Fintype V] [DecidableEq V]
    (σ τ : Finset V) :
    ∑ α : Finset V, (-1 : ℝ) ^ (σ ∩ α).card * (-1 : ℝ) ^ (τ ∩ α).card =
      if σ = τ then (2 : ℝ) ^ Fintype.card V else 0 := by
  split_ifs with hst
  · subst hst
    have h1 : ∀ α : Finset V,
        (-1 : ℝ) ^ (σ ∩ α).card * (-1 : ℝ) ^ (σ ∩ α).card = 1 := by
      intro α
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    simp [h1, Fintype.card_finset]
  · obtain ⟨v, hv⟩ := Finset.symmDiff_nonempty.mpr hst
    refine Finset.sum_involution (fun α _ ↦ α ∆ {v}) ?_ ?_ ?_ ?_
    · intro α _
      rw [neg_one_pow_card_inter_symmDiff_singleton σ α v,
        neg_one_pow_card_inter_symmDiff_singleton τ α v]
      simp only [Finset.mem_symmDiff] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · intro α _ _ h
      have h' : α ∆ (α ∆ {v}) = α ∆ α := by
        rw [symmDiff_comm α (α ∆ {v})]
        exact congrArg (· ∆ α) h
      rw [symmDiff_symmDiff_cancel_left α {v}, symmDiff_self, Finset.bot_eq_empty] at h'
      exact Finset.singleton_ne_empty v h'
    · intro α _
      exact Finset.mem_univ _
    · intro α _
      simp

/-- Boolean Fourier basis element `χ_σ = ∑ τ, (-1)^{|σ ∩ τ|} [τ]` in
`EuclideanSpace ℝ (Finset V)`. -/
noncomputable def fourierBasis {V : Type*} [Fintype V] (σ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact ∑ τ : Finset V, (-1 : ℝ) ^ (σ ∩ τ).card • indicatorBasis τ

/-- Definitional expansion of `fourierBasis`. -/
theorem fourierBasis_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Finset V) :
    fourierBasis σ = ∑ τ : Finset V, (-1 : ℝ) ^ (σ ∩ τ).card • indicatorBasis τ := by
  unfold fourierBasis
  convert rfl

@[simp]
theorem fourierBasis_apply {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    fourierBasis σ τ = (-1 : ℝ) ^ (σ ∩ τ).card := by
  rw [fourierBasis_def]
  simp [Finset.sum_apply]

@[simp]
theorem fourierBasis_empty_apply {V : Type*} [Fintype V] (τ : Finset V) :
    fourierBasis (∅ : Finset V) τ = 1 := by
  classical
  simp

@[simp]
theorem inner_fourierBasis {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    inner ℝ (fourierBasis σ) (fourierBasis τ) =
      if σ = τ then (2 : ℝ) ^ Fintype.card V else 0 := by
  rw [inner_eq_sum]
  simp_rw [fourierBasis_apply]
  exact sum_neg_one_pow_card_inter_mul σ τ

/-- Boolean Fourier coefficient `T̂(σ) = 2^{-|V|} ∑ τ, T(τ) (-1)^{|σ ∩ τ|}`. -/
noncomputable def fourierCoeff {V : Type*} [Fintype V]
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) : ℝ := by
  classical
  exact (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ τ : Finset V, T τ * (-1 : ℝ) ^ (σ ∩ τ).card

/-- Definitional expansion of `fourierCoeff`. -/
theorem fourierCoeff_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff T σ =
      (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ τ : Finset V, T τ * (-1 : ℝ) ^ (σ ∩ τ).card := by
  unfold fourierCoeff
  convert rfl

/-- Inner-product expression for the Boolean Fourier coefficient: `T̂(σ) = 2^{-|V|} (χ_σ, T)`. -/
theorem fourierCoeff_eq_inner {V : Type*} [Fintype V]
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff T σ = (2 : ℝ)⁻¹ ^ Fintype.card V * inner ℝ (fourierBasis σ) T := by
  classical
  rw [fourierCoeff_def, inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [fourierBasis_apply, mul_comm]

@[simp]
theorem fourierCoeff_zero {V : Type*} [Fintype V] (σ : Finset V) :
    fourierCoeff (0 : EuclideanSpace ℝ (Finset V)) σ = 0 := by
  simp [fourierCoeff_eq_inner]

@[simp]
theorem fourierCoeff_add {V : Type*} [Fintype V]
    (T₁ T₂ : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff (T₁ + T₂) σ = fourierCoeff T₁ σ + fourierCoeff T₂ σ := by
  simp only [fourierCoeff_eq_inner, inner_add_right, mul_add]

@[simp]
theorem fourierCoeff_sub {V : Type*} [Fintype V]
    (T₁ T₂ : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff (T₁ - T₂) σ = fourierCoeff T₁ σ - fourierCoeff T₂ σ := by
  simp only [fourierCoeff_eq_inner, inner_sub_right, mul_sub]

@[simp]
theorem fourierCoeff_smul {V : Type*} [Fintype V]
    (c : ℝ) (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff (c • T) σ = c * fourierCoeff T σ := by
  simp only [fourierCoeff_eq_inner, inner_smul_right]
  ring

@[simp]
theorem fourierCoeff_sum {V ι : Type*} [Fintype V]
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    fourierCoeff (∑ i ∈ s, f i) σ = ∑ i ∈ s, fourierCoeff (f i) σ := by
  simp only [fourierCoeff_eq_inner, inner_sum, Finset.mul_sum]

@[simp]
theorem fourierCoeff_indicatorBasis {V : Type*} [Fintype V] [DecidableEq V]
    (τ σ : Finset V) :
    fourierCoeff (indicatorBasis τ) σ =
      (2 : ℝ)⁻¹ ^ Fintype.card V * (-1 : ℝ) ^ (σ ∩ τ).card := by
  rw [fourierCoeff_eq_inner, inner_indicatorBasis_right, fourierBasis_apply]

@[simp]
theorem fourierCoeff_fourierBasis {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    fourierCoeff (fourierBasis σ) τ = if σ = τ then 1 else 0 := by
  rw [fourierCoeff_eq_inner, inner_fourierBasis]
  by_cases h : σ = τ
  · subst h
    simp
  · have h' : τ ≠ σ := Ne.symm h
    simp [h, h']

/-- Boolean Fourier inversion formula: `T = ∑ σ, T̂(σ) • χ_σ`. -/
theorem eq_sum_fourierCoeff_mul_fourierBasis {V : Type*} [Fintype V]
    (T : EuclideanSpace ℝ (Finset V)) :
    T = ∑ σ : Finset V, fourierCoeff T σ • fourierBasis σ := by
  classical
  ext τ
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_apply, fourierCoeff_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ α : Finset V,
      ∑ σ : Finset V, (2 : ℝ)⁻¹ ^ Fintype.card V * (T α * (-1 : ℝ) ^ (σ ∩ α).card) *
        (-1 : ℝ) ^ (σ ∩ τ).card =
      T α * (2 : ℝ)⁻¹ ^ Fintype.card V *
        ∑ σ : Finset V, (-1 : ℝ) ^ (α ∩ σ).card * (-1 : ℝ) ^ (τ ∩ σ).card := by
    intro α
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.inter_comm σ α, Finset.inter_comm σ τ]
    ring
  simp_rw [hswap, sum_neg_one_pow_card_inter_mul]
  simp

/-- The Boolean Fourier family `{χ_σ}` is linearly independent over `ℝ`. -/
theorem fourierBasis_linearIndependent {V : Type*} [Fintype V] :
    LinearIndependent ℝ (fourierBasis (V := V)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc τ
  have h0 : inner ℝ (fourierBasis τ) (∑ σ : Finset V, c σ • fourierBasis σ) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum] at h0
  simp_rw [inner_smul_right, inner_fourierBasis, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ] at h0
  simp only [↓reduceIte] at h0
  exact (mul_eq_zero.mp h0).resolve_right (by positivity)

/-- Bundled Boolean Fourier basis `{χ_σ}` of `EuclideanSpace ℝ (Finset V)`. -/
noncomputable def fourierBasisBundled (V : Type*) [Fintype V] :
    Basis (Finset V) ℝ (EuclideanSpace ℝ (Finset V)) :=
  Basis.mk fourierBasis_linearIndependent fun T _ ↦ by
    rw [eq_sum_fourierCoeff_mul_fourierBasis T]
    exact Submodule.sum_smul_mem _ _ fun σ _ ↦ Submodule.subset_span ⟨σ, rfl⟩

@[simp]
theorem fourierBasisBundled_apply {V : Type*} [Fintype V] (σ : Finset V) :
    fourierBasisBundled V σ = fourierBasis σ := by
  rw [fourierBasisBundled, Basis.coe_mk]

end BooleanFourier

section SubsetMoebius

/-- Subset Möbius basis vector `μ_σ = ∑_{τ ⊇ σ} [τ]` in `EuclideanSpace ℝ (Finset V)`. -/
noncomputable def moebiusBasis {V : Type*} [Fintype V] (σ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact ∑ τ ∈ Finset.univ.filter (σ ⊆ ·), indicatorBasis τ

/-- Definitional expansion of `moebiusBasis`. -/
theorem moebiusBasis_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Finset V) :
    moebiusBasis σ = ∑ τ ∈ Finset.univ.filter (σ ⊆ ·), indicatorBasis τ := by
  unfold moebiusBasis
  convert rfl

@[simp]
theorem moebiusBasis_apply {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    moebiusBasis σ τ = if σ ⊆ τ then 1 else 0 := by
  rw [moebiusBasis_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, indicatorBasis_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Evaluation of `μ_{i}` in terms of the characteristic vector `x_σ`: `μ_{i}(σ) = (x_σ)_i`. -/
theorem moebiusBasis_singleton_apply {V : Type*} [Fintype V]
    (i : V) (σ : Finset V) :
    moebiusBasis {i} σ = charVec σ i := by
  classical
  rw [moebiusBasis_apply, charVec_apply]
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Evaluation of `μ_{i}` on `σᶜ`: `μ_{i}(σᶜ) = 1 - (x_σ)_i`. -/
theorem moebiusBasis_singleton_compl_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (σ : Finset V) :
    moebiusBasis {i} σᶜ = 1 - charVec σ i := by
  rw [moebiusBasis_singleton_apply, charVec_apply, charVec_apply]
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Evaluation of `μ_{i, j}` in terms of `x_σ`: `μ_{i, j}(σ) = (x_σ)_i (x_σ)_j`. -/
theorem moebiusBasis_pair_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (σ : Finset V) :
    moebiusBasis {i, j} σ = charVec σ i * charVec σ j := by
  rw [moebiusBasis_apply, charVec_apply, charVec_apply]
  by_cases hi : i ∈ σ <;> by_cases hj : j ∈ σ
  · have hsub : ({i, j} : Finset V) ⊆ σ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simp [hsub, hi, hj]
  · have hnsub : ¬({i, j} : Finset V) ⊆ σ := fun h ↦ hj (h (by simp))
    simp [hnsub, hi, hj]
  · have hnsub : ¬({i, j} : Finset V) ⊆ σ := fun h ↦ hi (h (by simp))
    simp [hnsub, hi, hj]
  · have hnsub : ¬({i, j} : Finset V) ⊆ σ := fun h ↦ hi (h (by simp))
    simp [hnsub, hi, hj]

/-- Evaluation of `μ_{i, j}` on `σᶜ`: `μ_{i, j}(σᶜ) = (1 - (x_σ)_i)(1 - (x_σ)_j)`. -/
theorem moebiusBasis_pair_compl_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (σ : Finset V) :
    moebiusBasis {i, j} σᶜ = (1 - charVec σ i) * (1 - charVec σ j) := by
  rw [moebiusBasis_pair_apply]
  congr 1 <;> rw [← moebiusBasis_singleton_apply, moebiusBasis_singleton_compl_apply]

/-- Subset Möbius transform `T̃(σ) = ∑_{τ ⊆ σ} (-1)^{|σ| - |τ|} T(τ)`. -/
noncomputable def moebiusCoeff {V : Type*}
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) : ℝ :=
  ∑ τ ∈ σ.powerset, (-1 : ℝ) ^ (σ.card - τ.card) * T τ

/-- Definitional expansion of `moebiusCoeff`. -/
theorem moebiusCoeff_def {V : Type*}
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    moebiusCoeff T σ = ∑ τ ∈ σ.powerset, (-1 : ℝ) ^ (σ.card - τ.card) * T τ := by
  rfl

@[simp]
theorem moebiusCoeff_empty {V : Type*} (T : EuclideanSpace ℝ (Finset V)) :
    moebiusCoeff T ∅ = T ∅ := by
  simp [moebiusCoeff_def]

/-- Expression of `moebiusCoeff` via the incidence-algebra Möbius function `IncidenceAlgebra.mu`
on the subset lattice `Finset V`. -/
theorem moebiusCoeff_eq_sum_mu {V : Type*} [DecidableEq V]
    (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    moebiusCoeff T σ = ∑ τ ∈ σ.powerset, IncidenceAlgebra.mu ℝ τ σ * T τ := by
  rw [moebiusCoeff_def]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [IncidenceAlgebra.mu_finset_of_subset (Finset.mem_powerset.mp hτ)]

/-- Alternating interval sum identity on `Finset V`:
`∑_{τ ⊆ σ ⊆ υ} (-1)^{|σ| - |τ|} = δ_{τ, υ}`. -/
theorem sum_Icc_neg_one_pow_card_sub {V : Type*} [DecidableEq V]
    (τ υ : Finset V) :
    ∑ σ ∈ Finset.Icc τ υ, (-1 : ℝ) ^ (σ.card - τ.card) = if τ = υ then 1 else 0 := by
  have hint : (∑ σ ∈ Finset.Icc τ υ, (-1 : ℤ) ^ (σ.card - τ.card) : ℤ) =
      if τ = υ then 1 else 0 := by
    let ν : IncidenceAlgebra ℤ (Finset V) := IncidenceAlgebra.mu ℤ * IncidenceAlgebra.zeta ℤ
    have hmul : ν τ υ = (1 : IncidenceAlgebra ℤ (Finset V)) τ υ := by
      rw [show ν = 1 from IncidenceAlgebra.mu_mul_zeta ℤ (Finset V)]
    have hlhs : ν τ υ = ∑ σ ∈ Finset.Icc τ υ, (-1 : ℤ) ^ (σ.card - τ.card) := by
      change ∑ σ ∈ Finset.Icc τ υ,
        IncidenceAlgebra.mu ℤ τ σ * IncidenceAlgebra.zeta ℤ σ υ = _
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨hτσ, hσυ⟩ := Finset.mem_Icc.mp hσ
      rw [IncidenceAlgebra.mu_finset_of_subset hτσ, IncidenceAlgebra.zeta_of_le hσυ, mul_one]
    rw [← hlhs, hmul, IncidenceAlgebra.one_apply]
  exact_mod_cast hint

/-- Subset Möbius inversion formula: `T = ∑ σ, T̃(σ) • μ_σ`. -/
theorem eq_sum_moebiusCoeff_mul_moebiusBasis {V : Type*} [Fintype V]
    (T : EuclideanSpace ℝ (Finset V)) :
    T = ∑ σ : Finset V, moebiusCoeff T σ • moebiusBasis σ := by
  classical
  have hinv : ∀ s : Finset V,
      moebiusCoeff T s = ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) • T t := by
    intro s
    rw [moebiusCoeff_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [zsmul_eq_mul]
    norm_cast
  have hrec := (Finset.subset_moebius_inversion_iff (moebiusCoeff T) (fun t ↦ T t)).2 hinv
  ext τ
  rw [WithLp.ofLp_sum, Finset.sum_apply, hrec τ]
  simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, moebiusBasis_apply, mul_ite, mul_one,
    mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext σ
  simp [Finset.mem_powerset]

/-- Uniqueness of expansion coefficients in the Möbius basis: if `T = ∑ σ, c σ • μ_σ`, then
`c = moebiusCoeff T`. -/
theorem eq_moebiusCoeff_of_eq_sum_moebiusBasis {V : Type*} [Fintype V]
    {T : EuclideanSpace ℝ (Finset V)} {c : Finset V → ℝ}
    (hc : T = ∑ σ : Finset V, c σ • moebiusBasis σ) (σ : Finset V) :
    c σ = moebiusCoeff T σ := by
  classical
  have hg : ∀ s : Finset V, T s = ∑ t ∈ s.powerset, c t := by
    intro s
    have hval := congrArg (fun f : EuclideanSpace ℝ (Finset V) ↦ f s) hc
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hval
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, moebiusBasis_apply, mul_ite, mul_one,
      mul_zero] at hval
    rw [← Finset.sum_filter] at hval
    refine hval.trans ?_
    congr 1
    ext t
    simp [Finset.mem_powerset]
  have hf := (Finset.subset_moebius_inversion_iff c (fun s ↦ T s)).1 hg σ
  rw [hf, moebiusCoeff_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [zsmul_eq_mul]
  norm_cast

/-- Linear independence of the subset Möbius basis `{μ_σ}` over `ℝ`. -/
theorem moebiusBasis_linearIndependent {V : Type*} [Fintype V] :
    LinearIndependent ℝ (moebiusBasis (V := V)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  rw [eq_moebiusCoeff_of_eq_sum_moebiusBasis hc.symm σ, moebiusCoeff_def]
  simp

/-- Bundled subset Möbius basis `{μ_σ}` of `EuclideanSpace ℝ (Finset V)`. -/
noncomputable def moebiusBasisBundled (V : Type*) [Fintype V] :
    Basis (Finset V) ℝ (EuclideanSpace ℝ (Finset V)) :=
  Basis.mk moebiusBasis_linearIndependent fun T _ ↦ by
    rw [eq_sum_moebiusCoeff_mul_moebiusBasis T]
    exact Submodule.sum_smul_mem _ _ fun σ _ ↦ Submodule.subset_span ⟨σ, rfl⟩

@[simp]
theorem moebiusBasisBundled_apply {V : Type*} [Fintype V] (σ : Finset V) :
    moebiusBasisBundled V σ = moebiusBasis σ := by
  rw [moebiusBasisBundled, Basis.coe_mk]

/-- Inner product expansion in the Möbius basis:
`(S, T) = ∑ η, T̃(η) * ∑_{χ ⊇ η} S(χ)`. -/
theorem inner_eq_sum_moebiusCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (S T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ S T =
      ∑ η : Finset V, moebiusCoeff T η * ∑ χ ∈ Finset.univ.filter (η ⊆ ·), S χ := by
  conv_lhs => rw [eq_sum_moebiusCoeff_mul_moebiusBasis T]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [inner_smul_right, inner_eq_sum]
  congr 1
  simp_rw [moebiusBasis_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

end SubsetMoebius

end Papers.arxiv_2508_21276
