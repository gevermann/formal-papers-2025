module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Chain
public import Papers.arxiv_2511_03326.Orientations

/-!
# Group of Oriented `p`-Chains (`arXiv:2511.03326`, Section 3)

Formalization of Section 3 (*Group of Oriented $p$-chains*) of Sanjay Mishra,
*Simplicial Homology Groups* (`5HomologyGroups.tex`,
`arXiv:2511.03326`).

## Main declarations

- **Group structure**: `orientedChain_zero_apply`, `orientedChain_add_apply`,
  `orientedChain_neg_apply`, `orientedChain_add_assoc`, `orientedChain_add_zero`,
  `orientedChain_add_neg`, `orientedChain_add_comm`, `orientedChain_isAddCommGroup`.
- **Freeness, bases, and erratum counterexamples**: `orientedChain_free`,
  `orientedChainBasisOfChoice`, `orientedChainBasisOfChoice_apply`,
  `orientedChain_linearIndependent_of_orientationChoice`,
  `orientedChain_span_of_orientationChoice`, `orientedChainZeroBasis`,
  `orientedChainZeroBasis_apply`, `kroneckerDelta`,
  `kroneckerDelta_not_alternating_oneSimplex`, `oneSimplex_elementaryChain_add_eq_zero`,
  `not_linearIndependent_all_orientedSimplices_oneSimplex`,
  `not_linearIndependent_all_orientedSimplices_triangleBoundary`.
- **Universal mapping property**: `universal_mapping_property_orientedChain`,
  `universal_mapping_property_orientedChain_pos`.
- **Worked examples**: `tetV0`–`tetS0123`, `tetChain0`–`tetChain3`; `triBdryV0`–`triBdryE20`,
  `triBdryOrient1`, `elementaryChain_triBdryE01_eval`–`elementaryChain_triBdryE20_eval`,
  `triangleBoundaryChain1Equiv`, `triangleBoundaryChain0Equiv`,
  `triangleBoundaryChain1_unique_repr`, `triWeightFn`, `triWeightHom`,
  `triWeightHom_linear_combo`, `triWeightHom_example_eval`, `triWeightHom_unique`.

## Source correspondence

- `5HomologyGroups.tex` (Section 3, *Group of Oriented $p$-chains*,
  lines 431–829): Example 3.1 (`tetV0`–`tetS0123`,
  `tetChain0`–`tetChain3`), Theorem 3.4 (`orientedChain_isAddCommGroup`),
  Theorem 3.5 & Lemma 3.7 (*Computing Bases of Chain Groups via Elementary Chains*)
  (`orientedChain_free`, `orientedChainBasisOfChoice`,
  `orientedChainZeroBasis`, counterexamples), Example 3.2 (*Elementary 1-chains and
  Basis of $C_1(K)$*) (`triBdryV0`–`triBdryE20`, `triBdryOrient1`,
  `triangleBoundaryChain1Equiv`, `triangleBoundaryChain0Equiv`,
  `triangleBoundaryChain1_unique_repr`), Corollary 3.9 (*Universal Mapping Property of Chain
  Group*) & Example 3.3
  (`universal_mapping_property_orientedChain`, `universal_mapping_property_orientedChain_pos`,
  `triWeightFn`, `triWeightHom`, `triWeightHom_linear_combo`, `triWeightHom_example_eval`,
  `triWeightHom_unique`).

## Formalization Notes

- Theorem 3.5 (line 587) and Step 4 of Lemma 3.7 (line 756) treat all of
  $\widetilde{K}_p$ (both $\sigma$ and $\bar{\sigma}$) as a basis of $C_p(K)$. For $p \ge 1$,
  `elementaryChain σ + elementaryChain (σ.opposite hp) = 0` witnesses linear dependence
  (`not_linearIndependent_all_orientedSimplices_oneSimplex`,
  `not_linearIndependent_all_orientedSimplices_triangleBoundary`). Choosing one orientation per
  `p`-cell yields a `ℤ`-basis (`orientedChainBasisOfChoice`); in degree `p = 0`,
  `K.OrientedSimplex 0` is a basis (`orientedChainZeroBasis`).
- In Theorem 3.5 (lines 597–602), `δ_σ(τ) = 1` for `τ = σ` and `0` otherwise
  violates `c(σ') = -c(σ)` when `p ≥ 1` (`kroneckerDelta_not_alternating_oneSimplex`).
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

universe u v

/-! ### Private helpers -/

private lemma orientedSimplex_eq_or_opposite_of_face_eq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    {σ σ₀ : K.OrientedSimplex p} (hface : σ.face = σ₀.face) :
    σ = σ₀ ∨ σ = σ₀.opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c₀, ω₀⟩ := σ₀; dsimp only at hface; subst hface
  rcases SimplexOrientation.eq_or_eq_opposite hp ω ω₀ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma orientedSimplex_zero_eq_of_face_eq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {σ σ₀ : K.OrientedSimplex 0}
    (hface : σ.face = σ₀.face) : σ = σ₀ := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c₀, ω₀⟩ := σ₀; dsimp only at hface; subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω₀)

private lemma cell_ne {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : s ≠ t) : σ.face ≠ τ.face :=
  fun h ↦ hne (hs.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans ht))

private lemma elem_zero {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) : elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face (cell_ne ht hs hne)

private lemma elem_opp_zero {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ (τ.opposite hp) = 0 :=
  elem_zero hs ((congrArg (fun c ↦ c.1.1) (OrientedSimplex.opposite_face hp τ)).trans ht) hne

private lemma combo3_eval_0 {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ₁ σ₂ σ₃ : K.OrientedSimplex p} {s₁ s₂ s₃ : Finset ι} (h₁ : σ₁.face.1.1 = s₁)
    (h₂ : σ₂.face.1.1 = s₂) (h₃ : σ₃.face.1.1 = s₃) (h₁₂ : s₁ ≠ s₂) (h₁₃ : s₁ ≠ s₃)
    (a₁ a₂ a₃ : ℤ) :
    (a₁ • elementaryChain σ₁ + a₂ • elementaryChain σ₂ + a₃ • elementaryChain σ₃) σ₁ = a₁ := by
  simp [elem_zero h₂ h₁ h₁₂, elem_zero h₃ h₁ h₁₃]

private lemma combo3_eval_1 {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ₁ σ₂ σ₃ : K.OrientedSimplex p} {s₁ s₂ s₃ : Finset ι} (h₁ : σ₁.face.1.1 = s₁)
    (h₂ : σ₂.face.1.1 = s₂) (h₃ : σ₃.face.1.1 = s₃) (h₂₁ : s₂ ≠ s₁) (h₂₃ : s₂ ≠ s₃)
    (a₁ a₂ a₃ : ℤ) :
    (a₁ • elementaryChain σ₁ + a₂ • elementaryChain σ₂ + a₃ • elementaryChain σ₃) σ₂ = a₂ := by
  simp [elem_zero h₁ h₂ h₂₁, elem_zero h₃ h₂ h₂₃]

private lemma combo3_eval_2 {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ₁ σ₂ σ₃ : K.OrientedSimplex p} {s₁ s₂ s₃ : Finset ι} (h₁ : σ₁.face.1.1 = s₁)
    (h₂ : σ₂.face.1.1 = s₂) (h₃ : σ₃.face.1.1 = s₃) (h₃₁ : s₃ ≠ s₁) (h₃₂ : s₃ ≠ s₂)
    (a₁ a₂ a₃ : ℤ) :
    (a₁ • elementaryChain σ₁ + a₂ • elementaryChain σ₂ + a₃ • elementaryChain σ₃) σ₃ = a₃ := by
  simp [elem_zero h₁ h₃ h₃₁, elem_zero h₂ h₃ h₃₂]

/-! ### 1. Group structure of oriented `p`-chains -/

section GroupStructure

variable {ι : Type u}

/-- The zero `p`-chain evaluates to `0` on every oriented `p`-simplex. -/
theorem orientedChain_zero_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex p) : (0 : K.OrientedChain p) σ = 0 := OrientedChain.zero_apply σ

/-- Addition of oriented `p`-chains acts pointwise on oriented `p`-simplices. -/
theorem orientedChain_add_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ : K.OrientedChain p) (σ : K.OrientedSimplex p) : (c₁ + c₂) σ = c₁ σ + c₂ σ :=
  OrientedChain.add_apply c₁ c₂ σ

/-- Negation of an oriented `p`-chain acts pointwise on oriented `p`-simplices. -/
theorem orientedChain_neg_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) (σ : K.OrientedSimplex p) : (-c) σ = -c σ :=
  OrientedChain.neg_apply c σ

/-- Pointwise addition of oriented `p`-chains is associative. -/
theorem orientedChain_add_assoc {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ c₃ : K.OrientedChain p) : c₁ + c₂ + c₃ = c₁ + (c₂ + c₃) :=
  OrientedChain.ext_apply fun σ ↦ by
    rw [OrientedChain.add_apply, OrientedChain.add_apply, OrientedChain.add_apply,
      OrientedChain.add_apply, add_assoc]

/-- The zero `p`-chain is a right identity for addition. -/
theorem orientedChain_add_zero {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) : c + 0 = c :=
  OrientedChain.ext_apply fun σ ↦ by
    rw [OrientedChain.add_apply, OrientedChain.zero_apply, add_zero]

/-- Adding `-c` to `c` produces the zero `p`-chain. -/
theorem orientedChain_add_neg {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) : c + (-c) = 0 :=
  OrientedChain.ext_apply fun σ ↦ by
    rw [OrientedChain.add_apply, OrientedChain.neg_apply, OrientedChain.zero_apply, add_neg_cancel]

/-- Pointwise addition of oriented `p`-chains is commutative. -/
theorem orientedChain_add_comm {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ : K.OrientedChain p) : c₁ + c₂ = c₂ + c₁ :=
  OrientedChain.ext_apply fun σ ↦ by
    rw [OrientedChain.add_apply, OrientedChain.add_apply, add_comm]

/-- `K.OrientedChain p` forms an abelian group under pointwise addition, zero, and negation. -/
theorem orientedChain_isAddCommGroup (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (∀ c₁ c₂ : K.OrientedChain p, ∀ σ : K.OrientedSimplex p, (c₁ + c₂) σ = c₁ σ + c₂ σ) ∧
    (∀ σ : K.OrientedSimplex p, (0 : K.OrientedChain p) σ = 0) ∧
    (∀ c : K.OrientedChain p, ∀ σ : K.OrientedSimplex p, (-c) σ = -c σ) ∧
    (∀ c₁ c₂ c₃ : K.OrientedChain p, c₁ + c₂ + c₃ = c₁ + (c₂ + c₃)) ∧
    (∀ c : K.OrientedChain p, c + 0 = c) ∧
    (∀ c : K.OrientedChain p, c + (-c) = 0) ∧
    (∀ c₁ c₂ : K.OrientedChain p, c₁ + c₂ = c₂ + c₁) :=
  ⟨orientedChain_add_apply, orientedChain_zero_apply, orientedChain_neg_apply,
   orientedChain_add_assoc, orientedChain_add_zero, orientedChain_add_neg, orientedChain_add_comm⟩

end GroupStructure

/-! ### 2. Freeness, bases, and source-erratum counterexamples -/

section FreenessAndBases

variable {ι : Type u}

/-- `K.OrientedChain p` is a free `ℤ`-module for every complex `K` and degree `p`. -/
theorem orientedChain_free (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Module.Free ℤ (K.OrientedChain p) := inferInstance

/-- Any orientation choice `ω : K.OrientationChoice p` yields a `ℤ`-basis of
`K.OrientedChain p` indexed by `K.RealizationCell p`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedChainBasisOfChoice (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) :
    Module.Basis (K.RealizationCell p) ℤ (K.OrientedChain p) := orientedChainBasis ω

theorem orientedChainBasisOfChoice_def (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) :
    orientedChainBasisOfChoice K p ω = orientedChainBasis ω := by rfl

@[simp]
theorem orientedChainBasisOfChoice_apply (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) (c : K.RealizationCell p) :
    orientedChainBasisOfChoice K p ω c = elementaryChain (ω.simplex c) :=
  orientedChainBasis_apply ω c

@[simp]
theorem orientedChainBasisOfChoice_repr_apply (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) (x : K.OrientedChain p) (c : K.RealizationCell p) :
    (orientedChainBasisOfChoice K p ω).repr x c = x (ω.simplex c) := by rfl

/-- The elementary chains selected by `ω : K.OrientationChoice p` are `ℤ`-linearly independent. -/
theorem orientedChain_linearIndependent_of_orientationChoice (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) :
    LinearIndependent ℤ (fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) :=
  linearIndependent_elementaryChain_orientationChoice ω

/-- The elementary chains selected by `ω : K.OrientationChoice p` span `K.OrientedChain p`. -/
theorem orientedChain_span_of_orientationChoice (K : AbstractSimplicialComplex ι)
    (p : ℕ) (ω : K.OrientationChoice p) :
    Submodule.span ℤ (Set.range fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) = ⊤ :=
  span_elementaryChain_orientationChoice ω

/-- In degree `p = 0`, every `0`-simplex has a unique orientation, so the full family of all
oriented `0`-simplices `K.OrientedSimplex 0` forms a `ℤ`-basis of `K.OrientedChain 0`. -/
@[nolint defsWithUnderscore]
noncomputable def orientedChainZeroBasis (K : AbstractSimplicialComplex ι) :
    Module.Basis (K.OrientedSimplex 0) ℤ (K.OrientedChain 0) :=
  let ω : K.OrientationChoice 0 := Classical.choice (nonempty_orientationChoice K 0)
  let e : K.RealizationCell 0 ≃ K.OrientedSimplex 0 :=
    { toFun := ω.simplex
      invFun := fun σ ↦ σ.face
      left_inv := fun c ↦ OrientationChoice.simplex_face ω c
      right_inv := fun σ ↦ (eq_or_isOpposite_orientationChoice_simplex ω σ).elim Eq.symm
        fun h ↦ (OrientedSimplex.not_isOpposite_zero _ _ h).elim }
  (orientedChainBasis ω).reindex e

@[simp]
theorem orientedChainZeroBasis_apply (K : AbstractSimplicialComplex ι)
    (σ : K.OrientedSimplex 0) : orientedChainZeroBasis K σ = elementaryChain σ := by
  dsimp only [orientedChainZeroBasis]
  rw [Module.Basis.reindex_apply, orientedChainBasis_apply]
  exact congrArg elementaryChain ((eq_or_isOpposite_orientationChoice_simplex
    (Classical.choice (nonempty_orientationChoice K 0)) σ).elim Eq.symm
    fun h ↦ (OrientedSimplex.not_isOpposite_zero _ _ h).elim)

@[simp]
theorem orientedChainZeroBasis_repr_apply (K : AbstractSimplicialComplex ι)
    (x : K.OrientedChain 0) (σ : K.OrientedSimplex 0) :
    (orientedChainZeroBasis K).repr x σ = x σ := by
  dsimp only [orientedChainZeroBasis]
  rw [Module.Basis.repr_reindex_apply, orientedChainBasis_repr_apply]
  exact congrArg x ((eq_or_isOpposite_orientationChoice_simplex
    (Classical.choice (nonempty_orientationChoice K 0)) σ).elim Eq.symm
    fun h ↦ (OrientedSimplex.not_isOpposite_zero _ _ h).elim)

/-- The Kronecker delta indicator `δ_σ(τ) = 1` if `τ = σ` and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def kroneckerDelta {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ τ : K.OrientedSimplex p) : ℤ := @ite ℤ (τ = σ) (Classical.propDecidable _) 1 0

theorem kroneckerDelta_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ τ : K.OrientedSimplex p) :
    kroneckerDelta σ τ = @ite ℤ (τ = σ) (Classical.propDecidable _) 1 0 := by rfl

@[simp]
theorem kroneckerDelta_apply_self {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex p) : kroneckerDelta σ σ = 1 := by
  rw [kroneckerDelta_def, ite_eq_left rfl]

/-- `kroneckerDelta σ` evaluates to `0` on any simplex `τ ≠ σ`. -/
theorem kroneckerDelta_apply_of_ne {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} (h : τ ≠ σ) : kroneckerDelta σ τ = 0 := by
  rw [kroneckerDelta_def, ite_eq_right h]

/-- On `oneSimplexComplex`, the indicator function `δ_σ` (`1` on `[0, 1]` and `0` elsewhere)
violates `c(σ') = -c(σ)` on `[0, 1]` and `[1, 0]`, so it does not belong to `C_1`. -/
theorem kroneckerDelta_not_alternating_oneSimplex :
    kroneckerDelta orientedEdge01 orientedEdge10 ≠
        -kroneckerDelta orientedEdge01 orientedEdge01 ∧
      ¬ ∃ c : oneSimplexComplex.OrientedChain 1,
        ∀ τ : oneSimplexComplex.OrientedSimplex 1,
          c τ = kroneckerDelta orientedEdge01 τ := by
  have hval : kroneckerDelta orientedEdge01 orientedEdge10 ≠
      -kroneckerDelta orientedEdge01 orientedEdge01 := by
    rw [kroneckerDelta_apply_of_ne orientedEdge01_isOpposite_orientedEdge10.2.symm,
      kroneckerDelta_apply_self]; decide
  refine ⟨hval, fun ⟨c, hc⟩ ↦ hval ?_⟩
  rw [← hc orientedEdge10, ← hc orientedEdge01]
  exact c.map_opposite orientedEdge01_isOpposite_orientedEdge10

/-- On `oneSimplexComplex`, the elementary `1`-chains of `[0, 1]` and `[1, 0]` sum to `0`. -/
theorem oneSimplex_elementaryChain_add_eq_zero :
    elementaryChain orientedEdge01 + elementaryChain orientedEdge10 = 0 := by
  rw [orientedEdge10_eq_opposite]
  exact elementaryChain_add_opposite (by omega) orientedEdge01

/-- On `oneSimplexComplex`, all elementary `1`-chains together are not `ℤ`-linearly independent. -/
theorem not_linearIndependent_all_orientedSimplices_oneSimplex :
    ¬ LinearIndependent ℤ (elementaryChain (K := oneSimplexComplex) (p := 1)) :=
  not_linearIndependent_elementaryChain_all (by omega) orientedEdge01

/-- On `triangleBoundaryComplex`, all elementary `1`-chains together are not `ℤ`-linearly
independent. -/
theorem not_linearIndependent_all_orientedSimplices_triangleBoundary :
    ¬ LinearIndependent ℤ (elementaryChain (K := triangleBoundaryComplex) (p := 1)) :=
  not_linearIndependent_elementaryChain_all (by omega)
    (OrientedSimplex.ofTuple triangleBoundaryComplex ![0, 1] (by decide)
      (by rw [mem_triangleBoundaryComplex_iff]; decide))

end FreenessAndBases

/-! ### 3. Universal mapping property of `K.OrientedChain p` -/

section UniversalMappingProperty

variable {ι : Type u}

/-- Universal mapping property of `K.OrientedChain p`: any alternating map
`f : K.OrientedSimplex p → G` extends uniquely to `φ : K.OrientedChain p →+ G` satisfying
`φ (elementaryChain σ) = f σ`. -/
theorem universal_mapping_property_orientedChain {K : AbstractSimplicialComplex ι} {p : ℕ}
    {G : Type v} [AddCommGroup G] (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ) :
    ∃! φ : K.OrientedChain p →+ G, ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = f σ :=
  OrientedChain.existsUnique_lift f hf

/-- Universal mapping property of `K.OrientedChain p` for `1 ≤ p` via `σ.opposite hp`. -/
theorem universal_mapping_property_orientedChain_pos {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) {G : Type v} [AddCommGroup G] (f : K.OrientedSimplex p → G)
    (hf : ∀ σ : K.OrientedSimplex p, f (σ.opposite hp) = -f σ) :
    ∃! φ : K.OrientedChain p →+ G, ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = f σ :=
  OrientedChain.existsUnique_lift_of_opposite hp f hf

end UniversalMappingProperty

/-! ### 4. Worked example: `0,1,2,3`-chains on the tetrahedron -/

section TetrahedronChains

/-- Oriented `0`-simplex `[0]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetV0 : tetrahedronComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0] (by decide) (by simp)

@[simp] theorem tetV0_face : tetV0.face.1.1 = {0} := by
  rw [tetV0, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[1]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetV1 : tetrahedronComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1] (by decide) (by simp)

@[simp] theorem tetV1_face : tetV1.face.1.1 = {1} := by
  rw [tetV1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[2]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetV2 : tetrahedronComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![2] (by decide) (by simp)

@[simp] theorem tetV2_face : tetV2.face.1.1 = {2} := by
  rw [tetV2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetV3 : tetrahedronComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![3] (by decide) (by simp)

@[simp] theorem tetV3_face : tetV3.face.1.1 = {3} := by
  rw [tetV3, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[0, 1]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE01 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 1] (by decide) (by simp)
theorem tetE01_def : tetE01 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 1] (by decide) (by simp) := by rfl
@[simp] theorem tetE01_face : tetE01.face.1.1 = {0, 1} := by
  rw [tetE01_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[0, 2]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE02 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 2] (by decide) (by simp)
theorem tetE02_def : tetE02 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 2] (by decide) (by simp) := by rfl
@[simp] theorem tetE02_face : tetE02.face.1.1 = {0, 2} := by
  rw [tetE02_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[0, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE03 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 3] (by decide) (by simp)
theorem tetE03_def : tetE03 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetE03_face : tetE03.face.1.1 = {0, 3} := by
  rw [tetE03_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[1, 2]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE12 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1, 2] (by decide) (by simp)
theorem tetE12_def : tetE12 =
    OrientedSimplex.ofTuple tetrahedronComplex ![1, 2] (by decide) (by simp) := by rfl
@[simp] theorem tetE12_face : tetE12.face.1.1 = {1, 2} := by
  rw [tetE12_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[1, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE13 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1, 3] (by decide) (by simp)
theorem tetE13_def : tetE13 =
    OrientedSimplex.ofTuple tetrahedronComplex ![1, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetE13_face : tetE13.face.1.1 = {1, 3} := by
  rw [tetE13_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `[2, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetE23 : tetrahedronComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![2, 3] (by decide) (by simp)
theorem tetE23_def : tetE23 =
    OrientedSimplex.ofTuple tetrahedronComplex ![2, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetE23_face : tetE23.face.1.1 = {2, 3} := by
  rw [tetE23_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[0, 1, 2]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetF012 : tetrahedronComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2] (by decide) (by simp)
theorem tetF012_def : tetF012 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2] (by decide) (by simp) := by rfl
@[simp] theorem tetF012_face : tetF012.face.1.1 = {0, 1, 2} := by
  rw [tetF012_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[0, 1, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetF013 : tetrahedronComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 3] (by decide) (by simp)
theorem tetF013_def : tetF013 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetF013_face : tetF013.face.1.1 = {0, 1, 3} := by
  rw [tetF013_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[0, 2, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetF023 : tetrahedronComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 2, 3] (by decide) (by simp)
theorem tetF023_def : tetF023 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 2, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetF023_face : tetF023.face.1.1 = {0, 2, 3} := by
  rw [tetF023_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[1, 2, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetF123 : tetrahedronComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![1, 2, 3] (by decide) (by simp)
theorem tetF123_def : tetF123 =
    OrientedSimplex.ofTuple tetrahedronComplex ![1, 2, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetF123_face : tetF123.face.1.1 = {1, 2, 3} := by
  rw [tetF123_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `3`-simplex `[0, 1, 2, 3]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetS0123 : tetrahedronComplex.OrientedSimplex 3 :=
  OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2, 3] (by decide) (by simp)
theorem tetS0123_def : tetS0123 =
    OrientedSimplex.ofTuple tetrahedronComplex ![0, 1, 2, 3] (by decide) (by simp) := by rfl
@[simp] theorem tetS0123_face : tetS0123.face.1.1 = {0, 1, 2, 3} := by
  rw [tetS0123_def, OrientedSimplex.ofTuple_face]; decide

/-- Worked `0`-chain `2[a₀] - [a₁] + 3[a₃]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetChain0 : tetrahedronComplex.OrientedChain 0 :=
  2 • elementaryChain tetV0 - elementaryChain tetV1 + 3 • elementaryChain tetV3

theorem tetChain0_def :
    tetChain0 = 2 • elementaryChain tetV0 - elementaryChain tetV1 + 3 • elementaryChain tetV3 :=
  by rfl

/-- `tetChain0` evaluates to `2` on `tetV0`. -/
theorem tetChain0_tetV0 : tetChain0 tetV0 = 2 := by
  simp [tetChain0_def, elem_zero tetV1_face tetV0_face (by decide),
    elem_zero tetV3_face tetV0_face (by decide)]

/-- `tetChain0` evaluates to `-1` on `tetV1`. -/
theorem tetChain0_tetV1 : tetChain0 tetV1 = -1 := by
  simp [tetChain0_def, elem_zero tetV0_face tetV1_face (by decide),
    elem_zero tetV3_face tetV1_face (by decide)]

/-- `tetChain0` evaluates to `0` on `tetV2`. -/
theorem tetChain0_tetV2 : tetChain0 tetV2 = 0 := by
  simp [tetChain0_def, elem_zero tetV0_face tetV2_face (by decide),
    elem_zero tetV1_face tetV2_face (by decide), elem_zero tetV3_face tetV2_face (by decide)]

/-- `tetChain0` evaluates to `3` on `tetV3`. -/
theorem tetChain0_tetV3 : tetChain0 tetV3 = 3 := by
  simp [tetChain0_def, elem_zero tetV0_face tetV3_face (by decide),
    elem_zero tetV1_face tetV3_face (by decide)]

/-- Worked `1`-chain `[a₀, a₁] - 2[a₁, a₂] + [a₂, a₃]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetChain1 : tetrahedronComplex.OrientedChain 1 :=
  elementaryChain tetE01 - 2 • elementaryChain tetE12 + elementaryChain tetE23

theorem tetChain1_def :
    tetChain1 = elementaryChain tetE01 - 2 • elementaryChain tetE12 + elementaryChain tetE23 :=
  by rfl

/-- `tetChain1` evaluates to `1` on `tetE01`. -/
theorem tetChain1_tetE01 : tetChain1 tetE01 = 1 := by
  simp [tetChain1_def, elem_zero tetE12_face tetE01_face (by decide),
    elem_zero tetE23_face tetE01_face (by decide)]

/-- `tetChain1` evaluates to `-2` on `tetE12`. -/
theorem tetChain1_tetE12 : tetChain1 tetE12 = -2 := by
  simp [tetChain1_def, elem_zero tetE01_face tetE12_face (by decide),
    elem_zero tetE23_face tetE12_face (by decide)]

/-- `tetChain1` evaluates to `2` on the opposite orientation of `tetE12`. -/
theorem tetChain1_tetE12_opposite : tetChain1 (tetE12.opposite (by omega)) = 2 := by
  rw [OrientedChain.map_opposite_eq_neg, tetChain1_tetE12]; norm_num

/-- `tetChain1` evaluates to `1` on `tetE23`. -/
theorem tetChain1_tetE23 : tetChain1 tetE23 = 1 := by
  simp [tetChain1_def, elem_zero tetE01_face tetE23_face (by decide),
    elem_zero tetE12_face tetE23_face (by decide)]

/-- `tetChain1` evaluates to `0` on `tetE02`. -/
theorem tetChain1_tetE02 : tetChain1 tetE02 = 0 := by
  simp [tetChain1_def, elem_zero tetE01_face tetE02_face (by decide),
    elem_zero tetE12_face tetE02_face (by decide), elem_zero tetE23_face tetE02_face (by decide)]

/-- Worked `2`-chain `[a₀, a₁, a₂] - [a₀, a₂, a₃]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetChain2 : tetrahedronComplex.OrientedChain 2 :=
  elementaryChain tetF012 - elementaryChain tetF023

theorem tetChain2_def : tetChain2 = elementaryChain tetF012 - elementaryChain tetF023 := by rfl

/-- `tetChain2` evaluates to `1` on `tetF012`. -/
theorem tetChain2_tetF012 : tetChain2 tetF012 = 1 := by
  simp [tetChain2_def, elem_zero tetF023_face tetF012_face (by decide)]

/-- `tetChain2` evaluates to `-1` on `tetF023`. -/
theorem tetChain2_tetF023 : tetChain2 tetF023 = -1 := by
  simp [tetChain2_def, elem_zero tetF012_face tetF023_face (by decide)]

/-- `tetChain2` evaluates to `0` on `tetF013`. -/
theorem tetChain2_tetF013 : tetChain2 tetF013 = 0 := by
  simp [tetChain2_def, elem_zero tetF012_face tetF013_face (by decide),
    elem_zero tetF023_face tetF013_face (by decide)]

/-- `tetChain2` evaluates to `0` on `tetF123`. -/
theorem tetChain2_tetF123 : tetChain2 tetF123 = 0 := by
  simp [tetChain2_def, elem_zero tetF012_face tetF123_face (by decide),
    elem_zero tetF023_face tetF123_face (by decide)]

/-- Worked `3`-chain `-[a₀, a₁, a₂, a₃]` on `tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetChain3 : tetrahedronComplex.OrientedChain 3 :=
  -(elementaryChain tetS0123)

theorem tetChain3_def : tetChain3 = -(elementaryChain tetS0123) := by rfl

/-- `tetChain3` evaluates to `-1` on `tetS0123`. -/
theorem tetChain3_tetS0123 : tetChain3 tetS0123 = -1 := by
  rw [tetChain3_def, OrientedChain.neg_apply, elementaryChain_apply_self]

/-- `tetChain3` evaluates to `1` on the opposite orientation of `tetS0123`. -/
theorem tetChain3_tetS0123_opposite : tetChain3 (tetS0123.opposite (by omega)) = 1 := by
  rw [OrientedChain.map_opposite_eq_neg, tetChain3_tetS0123]; norm_num

end TetrahedronChains

/-! ### 5. Worked example: elementary `1`-chains and basis of `C_1(K)` on the triangle boundary -/

section TriangleBoundaryBasis

/-- Oriented `0`-simplex `[0]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryV0 : triangleBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![0] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)

@[simp] theorem triBdryV0_face : triBdryV0.face.1.1 = {0} := by
  rw [triBdryV0, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[1]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryV1 : triangleBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![1] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)

@[simp] theorem triBdryV1_face : triBdryV1.face.1.1 = {1} := by
  rw [triBdryV1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[2]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryV2 : triangleBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![2] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)

@[simp] theorem triBdryV2_face : triBdryV2.face.1.1 = {2} := by
  rw [triBdryV2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `σ₁ = [0, 1]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryE01 : triangleBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![0, 1] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)
theorem triBdryE01_def : triBdryE01 = OrientedSimplex.ofTuple triangleBoundaryComplex ![0, 1]
    (by decide) (by rw [mem_triangleBoundaryComplex_iff]; decide) := by rfl
@[simp] theorem triBdryE01_face : triBdryE01.face.1.1 = {0, 1} := by
  rw [triBdryE01_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `σ₂ = [1, 2]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryE12 : triangleBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![1, 2] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)
theorem triBdryE12_def : triBdryE12 = OrientedSimplex.ofTuple triangleBoundaryComplex ![1, 2]
    (by decide) (by rw [mem_triangleBoundaryComplex_iff]; decide) := by rfl
@[simp] theorem triBdryE12_face : triBdryE12.face.1.1 = {1, 2} := by
  rw [triBdryE12_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `σ₃ = [2, 0]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryE20 : triangleBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangleBoundaryComplex ![2, 0] (by decide)
    (by rw [mem_triangleBoundaryComplex_iff]; decide)
theorem triBdryE20_def : triBdryE20 = OrientedSimplex.ofTuple triangleBoundaryComplex ![2, 0]
    (by decide) (by rw [mem_triangleBoundaryComplex_iff]; decide) := by rfl
@[simp] theorem triBdryE20_face : triBdryE20.face.1.1 = {0, 2} := by
  rw [triBdryE20_def, OrientedSimplex.ofTuple_face]; decide

/-- Orientation choice on `triangleBoundaryComplex` selecting `triBdryE01`, `triBdryE12`, and
`triBdryE20` on `{0, 1}`, `{1, 2}`, and `{0, 2}`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryOrient1 : triangleBoundaryComplex.OrientationChoice 1 := fun c ↦ by
  classical
  exact
    if h01 : c = triBdryE01.face then h01 ▸ triBdryE01.orient
    else if h12 : c = triBdryE12.face then h12 ▸ triBdryE12.orient
    else
      have h20 : c = triBdryE20.face := by
        rcases mem_triangleBoundaryComplex_card_two_iff.mp ⟨c.1.2, c.2⟩ with h | h | h
        · exact (h01 (RealizationCell.ext (h.trans triBdryE01_face.symm))).elim
        · exact (h12 (RealizationCell.ext (h.trans triBdryE12_face.symm))).elim
        · exact RealizationCell.ext (h.trans triBdryE20_face.symm)
      h20 ▸ triBdryE20.orient

private lemma triBdryOrient1_simplex_eq {σ : triangleBoundaryComplex.OrientedSimplex 1}
    (h : triBdryOrient1 σ.face = σ.orient) : triBdryOrient1.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

@[simp] theorem triBdryOrient1_simplex_01 : triBdryOrient1.simplex triBdryE01.face = triBdryE01 :=
  triBdryOrient1_simplex_eq (by classical simp [triBdryOrient1])

@[simp] theorem triBdryOrient1_simplex_12 : triBdryOrient1.simplex triBdryE12.face = triBdryE12 :=
  have hne := cell_ne triBdryE12_face triBdryE01_face (by decide)
  triBdryOrient1_simplex_eq (by classical simp [triBdryOrient1, hne])

@[simp] theorem triBdryOrient1_simplex_20 : triBdryOrient1.simplex triBdryE20.face = triBdryE20 :=
  have hne01 := cell_ne triBdryE20_face triBdryE01_face (by decide)
  have hne12 := cell_ne triBdryE20_face triBdryE12_face (by decide)
  triBdryOrient1_simplex_eq (by classical simp [triBdryOrient1, hne01, hne12])

/-- Exact evaluation of `elementaryChain triBdryE01` on the edges and their opposites. -/
theorem elementaryChain_triBdryE01_eval :
    elementaryChain triBdryE01 triBdryE01 = 1 ∧
    elementaryChain triBdryE01 (triBdryE01.opposite (by omega)) = -1 ∧
    elementaryChain triBdryE01 triBdryE12 = 0 ∧
    elementaryChain triBdryE01 (triBdryE12.opposite (by omega)) = 0 ∧
    elementaryChain triBdryE01 triBdryE20 = 0 ∧
    elementaryChain triBdryE01 (triBdryE20.opposite (by omega)) = 0 :=
  ⟨elementaryChain_apply_self _, elementaryChain_apply_opposite (by omega) _,
   elem_zero triBdryE01_face triBdryE12_face (by decide),
   elem_opp_zero (by omega) triBdryE01_face triBdryE12_face (by decide),
   elem_zero triBdryE01_face triBdryE20_face (by decide),
   elem_opp_zero (by omega) triBdryE01_face triBdryE20_face (by decide)⟩

/-- Exact evaluation of `elementaryChain triBdryE12` on the edges and their opposites. -/
theorem elementaryChain_triBdryE12_eval :
    elementaryChain triBdryE12 triBdryE12 = 1 ∧
    elementaryChain triBdryE12 (triBdryE12.opposite (by omega)) = -1 ∧
    elementaryChain triBdryE12 triBdryE01 = 0 ∧
    elementaryChain triBdryE12 (triBdryE01.opposite (by omega)) = 0 ∧
    elementaryChain triBdryE12 triBdryE20 = 0 ∧
    elementaryChain triBdryE12 (triBdryE20.opposite (by omega)) = 0 :=
  ⟨elementaryChain_apply_self _, elementaryChain_apply_opposite (by omega) _,
   elem_zero triBdryE12_face triBdryE01_face (by decide),
   elem_opp_zero (by omega) triBdryE12_face triBdryE01_face (by decide),
   elem_zero triBdryE12_face triBdryE20_face (by decide),
   elem_opp_zero (by omega) triBdryE12_face triBdryE20_face (by decide)⟩

/-- Exact evaluation of `elementaryChain triBdryE20` on the edges and their opposites. -/
theorem elementaryChain_triBdryE20_eval :
    elementaryChain triBdryE20 triBdryE20 = 1 ∧
    elementaryChain triBdryE20 (triBdryE20.opposite (by omega)) = -1 ∧
    elementaryChain triBdryE20 triBdryE01 = 0 ∧
    elementaryChain triBdryE20 (triBdryE01.opposite (by omega)) = 0 ∧
    elementaryChain triBdryE20 triBdryE12 = 0 ∧
    elementaryChain triBdryE20 (triBdryE12.opposite (by omega)) = 0 :=
  ⟨elementaryChain_apply_self _, elementaryChain_apply_opposite (by omega) _,
   elem_zero triBdryE20_face triBdryE01_face (by decide),
   elem_opp_zero (by omega) triBdryE20_face triBdryE01_face (by decide),
   elem_zero triBdryE20_face triBdryE12_face (by decide),
   elem_opp_zero (by omega) triBdryE20_face triBdryE12_face (by decide)⟩

private lemma triBdry_orientedSimplex_one_eq_or
    (σ : triangleBoundaryComplex.OrientedSimplex 1) :
    (σ = triBdryE01 ∨ σ = triBdryE01.opposite (by omega)) ∨
    (σ = triBdryE12 ∨ σ = triBdryE12.opposite (by omega)) ∨
    (σ = triBdryE20 ∨ σ = triBdryE20.opposite (by omega)) := by
  rcases mem_triangleBoundaryComplex_card_two_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h
  · exact Or.inl (orientedSimplex_eq_or_opposite_of_face_eq (by omega)
      (RealizationCell.ext (h.trans triBdryE01_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_eq_or_opposite_of_face_eq (by omega)
      (RealizationCell.ext (h.trans triBdryE12_face.symm))))
  · exact Or.inr (Or.inr (orientedSimplex_eq_or_opposite_of_face_eq (by omega)
      (RealizationCell.ext (h.trans triBdryE20_face.symm))))

private lemma triBdry_orientedSimplex_zero_eq_or
    (σ : triangleBoundaryComplex.OrientedSimplex 0) :
    σ = triBdryV0 ∨ σ = triBdryV1 ∨ σ = triBdryV2 := by
  rcases mem_triangleBoundaryComplex_card_one_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h
  · exact Or.inl (orientedSimplex_zero_eq_of_face_eq
      (RealizationCell.ext (h.trans triBdryV0_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_zero_eq_of_face_eq
      (RealizationCell.ext (h.trans triBdryV1_face.symm))))
  · exact Or.inr (Or.inr (orientedSimplex_zero_eq_of_face_eq
      (RealizationCell.ext (h.trans triBdryV2_face.symm))))

/-- Explicit `ℤ`-linear equivalence identifying `triangleBoundaryComplex.OrientedChain 1` with
`Fin 3 → ℤ` via `triBdryE01 = [0, 1]`, `triBdryE12 = [1, 2]`, `triBdryE20 = [2, 0]`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryChain1Equiv :
    triangleBoundaryComplex.OrientedChain 1 ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun c := ![c triBdryE01, c triBdryE12, c triBdryE20]
  invFun v := v 0 • elementaryChain triBdryE01 + v 1 • elementaryChain triBdryE12 +
    v 2 • elementaryChain triBdryE20
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_; dsimp only
    have h01 := triBdryE01_face; have h12 := triBdryE12_face; have h20 := triBdryE20_face
    rcases triBdry_orientedSimplex_one_eq_or σ with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact combo3_eval_0 h01 h12 h20 (by decide) (by decide) _ _ _
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg,
        combo3_eval_0 h01 h12 h20 (by decide) (by decide)]; rfl
    · exact combo3_eval_1 h01 h12 h20 (by decide) (by decide) _ _ _
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg,
        combo3_eval_1 h01 h12 h20 (by decide) (by decide)]; rfl
    · exact combo3_eval_2 h01 h12 h20 (by decide) (by decide) _ _ _
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg,
        combo3_eval_2 h01 h12 h20 (by decide) (by decide)]; rfl
  right_inv v := by
    have h01 := triBdryE01_face; have h12 := triBdryE12_face; have h20 := triBdryE20_face
    ext i; fin_cases i
    · exact combo3_eval_0 h01 h12 h20 (by decide) (by decide) (v 0) (v 1) (v 2)
    · exact combo3_eval_1 h01 h12 h20 (by decide) (by decide) (v 0) (v 1) (v 2)
    · exact combo3_eval_2 h01 h12 h20 (by decide) (by decide) (v 0) (v 1) (v 2)
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

@[simp] theorem triangleBoundaryChain1Equiv_apply (c : triangleBoundaryComplex.OrientedChain 1) :
    triangleBoundaryChain1Equiv c = ![c triBdryE01, c triBdryE12, c triBdryE20] := by rfl

@[simp] theorem triangleBoundaryChain1Equiv_symm_apply (v : Fin 3 → ℤ) :
    triangleBoundaryChain1Equiv.symm v =
      v 0 • elementaryChain triBdryE01 + v 1 • elementaryChain triBdryE12 +
        v 2 • elementaryChain triBdryE20 := by rfl

/-- `triangleBoundaryChain1Equiv` maps `a₁ • δ_{σ₁} + a₂ • δ_{σ₂} + a₃ • δ_{σ₃}` to
`![a₁, a₂, a₃]`. -/
theorem triangleBoundaryChain1Equiv_linear_combo (a₁ a₂ a₃ : ℤ) :
    triangleBoundaryChain1Equiv
        (a₁ • elementaryChain triBdryE01 + a₂ • elementaryChain triBdryE12 +
          a₃ • elementaryChain triBdryE20) = ![a₁, a₂, a₃] :=
  triangleBoundaryChain1Equiv.apply_symm_apply ![a₁, a₂, a₃]

/-- Every `1`-chain on `triangleBoundaryComplex` has a unique representation as a `ℤ`-linear
combination of `elementaryChain triBdryE01`, `elementaryChain triBdryE12`, and
`elementaryChain triBdryE20`. -/
theorem triangleBoundaryChain1_unique_repr (c : triangleBoundaryComplex.OrientedChain 1) :
    ∃! a : ℤ × ℤ × ℤ,
      c = a.1 • elementaryChain triBdryE01 + a.2.1 • elementaryChain triBdryE12 +
        a.2.2 • elementaryChain triBdryE20 := by
  refine ⟨(c triBdryE01, c triBdryE12, c triBdryE20),
    (triangleBoundaryChain1Equiv.symm_apply_apply c).symm, ?_⟩
  rintro ⟨b₁, b₂, b₃⟩ hb
  have hv := congrArg triangleBoundaryChain1Equiv hb
  rw [triangleBoundaryChain1Equiv_linear_combo] at hv
  exact Prod.ext (congrFun hv 0).symm (Prod.ext (congrFun hv 1).symm (congrFun hv 2).symm)

/-- Explicit `ℤ`-linear equivalence identifying `triangleBoundaryComplex.OrientedChain 0` with
`Fin 3 → ℤ` via the vertex basis `triBdryV0`, `triBdryV1`, `triBdryV2`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryChain0Equiv :
    triangleBoundaryComplex.OrientedChain 0 ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun c := ![c triBdryV0, c triBdryV1, c triBdryV2]
  invFun v := v 0 • elementaryChain triBdryV0 + v 1 • elementaryChain triBdryV1 +
    v 2 • elementaryChain triBdryV2
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    have h0 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
    rcases triBdry_orientedSimplex_zero_eq_or σ with rfl | rfl | rfl
    · exact combo3_eval_0 h0 h1 h2 (by decide) (by decide) _ _ _
    · exact combo3_eval_1 h0 h1 h2 (by decide) (by decide) _ _ _
    · exact combo3_eval_2 h0 h1 h2 (by decide) (by decide) _ _ _
  right_inv v := by
    have h0 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
    ext i; fin_cases i
    · exact combo3_eval_0 h0 h1 h2 (by decide) (by decide) (v 0) (v 1) (v 2)
    · exact combo3_eval_1 h0 h1 h2 (by decide) (by decide) (v 0) (v 1) (v 2)
    · exact combo3_eval_2 h0 h1 h2 (by decide) (by decide) (v 0) (v 1) (v 2)
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

@[simp] theorem triangleBoundaryChain0Equiv_apply (c : triangleBoundaryComplex.OrientedChain 0) :
    triangleBoundaryChain0Equiv c = ![c triBdryV0, c triBdryV1, c triBdryV2] := by rfl

@[simp] theorem triangleBoundaryChain0Equiv_symm_apply (v : Fin 3 → ℤ) :
    triangleBoundaryChain0Equiv.symm v =
      v 0 • elementaryChain triBdryV0 + v 1 • elementaryChain triBdryV1 +
        v 2 • elementaryChain triBdryV2 := by rfl

end TriangleBoundaryBasis

/-! ### 6. Worked example: universal mapping property on the triangle boundary -/

section TriangleUniversalMappingExample

private lemma ite_eq_neg_of_opposite {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) {σ τ : K.OrientedSimplex p} (hface : σ.face = τ.face) (a : ℤ) :
    @ite ℤ (σ.opposite hp = τ) (Classical.propDecidable _) a (-a) =
      -@ite ℤ (σ = τ) (Classical.propDecidable _) a (-a) := by
  classical
  have hne : τ.opposite hp ≠ τ := OrientedSimplex.opposite_ne_self hp τ
  rcases orientedSimplex_eq_or_opposite_of_face_eq hp hface with hσ | hσ
  · rw [hσ, ite_eq_right hne, ite_eq_left rfl]
  · rw [hσ, OrientedSimplex.opposite_opposite, ite_eq_left rfl, ite_eq_right hne, neg_neg]

/-- Alternating edge-weight function on `triangleBoundaryComplex.OrientedSimplex 1`: assigns `2`
to `[0, 1]`, `-1` to `[1, 2]`, `3` to `[2, 0]`, and negated weights to opposite orientations. -/
@[nolint defsWithUnderscore]
noncomputable def triWeightFn (σ : triangleBoundaryComplex.OrientedSimplex 1) : ℤ :=
  @ite ℤ (σ.face = triBdryE01.face) (Classical.propDecidable _)
    (@ite ℤ (σ = triBdryE01) (Classical.propDecidable _) 2 (-2))
    (@ite ℤ (σ.face = triBdryE12.face) (Classical.propDecidable _)
      (@ite ℤ (σ = triBdryE12) (Classical.propDecidable _) (-1) 1)
      (@ite ℤ (σ = triBdryE20) (Classical.propDecidable _) 3 (-3)))

theorem triWeightFn_def (σ : triangleBoundaryComplex.OrientedSimplex 1) :
    triWeightFn σ =
      @ite ℤ (σ.face = triBdryE01.face) (Classical.propDecidable _)
        (@ite ℤ (σ = triBdryE01) (Classical.propDecidable _) 2 (-2))
        (@ite ℤ (σ.face = triBdryE12.face) (Classical.propDecidable _)
          (@ite ℤ (σ = triBdryE12) (Classical.propDecidable _) (-1) 1)
          (@ite ℤ (σ = triBdryE20) (Classical.propDecidable _) 3 (-3))) := by rfl

@[simp] theorem triWeightFn_triBdryE01 : triWeightFn triBdryE01 = 2 := by
  rw [triWeightFn_def, ite_eq_left rfl, ite_eq_left rfl]

@[simp] theorem triWeightFn_triBdryE12 : triWeightFn triBdryE12 = -1 :=
  have hne := cell_ne triBdryE12_face triBdryE01_face (by decide)
  by rw [triWeightFn_def, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]

@[simp] theorem triWeightFn_triBdryE20 : triWeightFn triBdryE20 = 3 :=
  have hne01 := cell_ne triBdryE20_face triBdryE01_face (by decide)
  have hne12 := cell_ne triBdryE20_face triBdryE12_face (by decide)
  by rw [triWeightFn_def, ite_eq_right hne01, ite_eq_right hne12, ite_eq_left rfl]

/-- `triWeightFn` negates under orientation reversal `σ.opposite`. -/
theorem triWeightFn_opposite (σ : triangleBoundaryComplex.OrientedSimplex 1) :
    triWeightFn (σ.opposite (by omega)) = -triWeightFn σ := by
  classical
  rw [triWeightFn_def, triWeightFn_def, OrientedSimplex.opposite_face]
  by_cases h01 : σ.face = triBdryE01.face
  · rw [ite_eq_left h01, ite_eq_left h01]; exact ite_eq_neg_of_opposite (by omega) h01 2
  · rw [ite_eq_right h01, ite_eq_right h01]
    by_cases h12 : σ.face = triBdryE12.face
    · rw [ite_eq_left h12, ite_eq_left h12]; exact ite_eq_neg_of_opposite (by omega) h12 (-1)
    · rw [ite_eq_right h12, ite_eq_right h12]
      rcases mem_triangleBoundaryComplex_card_two_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h
      · exact (h01 (RealizationCell.ext (h.trans triBdryE01_face.symm))).elim
      · exact (h12 (RealizationCell.ext (h.trans triBdryE12_face.symm))).elim
      · exact ite_eq_neg_of_opposite (by omega)
          (RealizationCell.ext (h.trans triBdryE20_face.symm)) 3

/-- `triWeightFn` satisfies `triWeightFn σ' = -triWeightFn σ` for any oppositely oriented pair. -/
theorem triWeightFn_isOpposite {σ σ' : triangleBoundaryComplex.OrientedSimplex 1}
    (h : σ.IsOpposite σ') : triWeightFn σ' = -triWeightFn σ := by
  rw [(OrientedSimplex.isOpposite_iff_eq_opposite (by omega) σ σ').mp h]
  exact triWeightFn_opposite σ

@[simp] theorem triWeightFn_triBdryE01_opposite :
    triWeightFn (triBdryE01.opposite (by omega)) = -2 := by
  rw [triWeightFn_opposite, triWeightFn_triBdryE01]

@[simp] theorem triWeightFn_triBdryE12_opposite :
    triWeightFn (triBdryE12.opposite (by omega)) = 1 := by
  rw [triWeightFn_opposite, triWeightFn_triBdryE12]; norm_num

@[simp] theorem triWeightFn_triBdryE20_opposite :
    triWeightFn (triBdryE20.opposite (by omega)) = -3 := by
  rw [triWeightFn_opposite, triWeightFn_triBdryE20]

/-- The unique additive homomorphism `triangleBoundaryComplex.OrientedChain 1 →+ ℤ` extending
`triWeightFn`. -/
@[nolint defsWithUnderscore]
noncomputable def triWeightHom : triangleBoundaryComplex.OrientedChain 1 →+ ℤ :=
  OrientedChain.lift triWeightFn triWeightFn_isOpposite

theorem triWeightHom_def :
    triWeightHom = OrientedChain.lift triWeightFn triWeightFn_isOpposite := by rfl

@[simp] theorem triWeightHom_elementaryChain (σ : triangleBoundaryComplex.OrientedSimplex 1) :
    triWeightHom (elementaryChain σ) = triWeightFn σ :=
  OrientedChain.lift_elementaryChain triWeightFn triWeightFn_isOpposite σ

/-- Linearity of `triWeightHom` on `n₁ • δ_{σ₁} + n₂ • δ_{σ₂} + n₃ • δ_{σ₃}`. -/
theorem triWeightHom_linear_combo (n₁ n₂ n₃ : ℤ) :
    triWeightHom (n₁ • elementaryChain triBdryE01 + n₂ • elementaryChain triBdryE12 +
      n₃ • elementaryChain triBdryE20) = n₁ * 2 + n₂ * (-1) + n₃ * 3 := by
  simp only [map_add, map_zsmul, triWeightHom_elementaryChain, triWeightFn_triBdryE01,
    triWeightFn_triBdryE12, triWeightFn_triBdryE20, smul_eq_mul]

/-- Explicit evaluation `triWeightHom (3σ₁ - 2σ₂ + σ₃) = 11`. -/
theorem triWeightHom_example_eval :
    triWeightHom (3 • elementaryChain triBdryE01 - 2 • elementaryChain triBdryE12 +
      elementaryChain triBdryE20) = 11 := by
  simp only [map_add, map_sub, map_nsmul, triWeightHom_elementaryChain, triWeightFn_triBdryE01,
    triWeightFn_triBdryE12, triWeightFn_triBdryE20]
  norm_num

/-- Uniqueness of `triWeightHom`: any additive homomorphism `triangleBoundaryComplex.OrientedChain 1
→+ ℤ` taking values `2`, `-1`, `3` on `elementaryChain triBdryE01`, `elementaryChain triBdryE12`,
and `elementaryChain triBdryE20` coincides with `triWeightHom`. -/
theorem triWeightHom_unique (φ : triangleBoundaryComplex.OrientedChain 1 →+ ℤ)
    (h01 : φ (elementaryChain triBdryE01) = 2) (h12 : φ (elementaryChain triBdryE12) = -1)
    (h20 : φ (elementaryChain triBdryE20) = 3) : φ = triWeightHom := by
  refine OrientedChain.hom_ext_elementaryChain fun σ ↦ ?_
  rcases triBdry_orientedSimplex_one_eq_or σ with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
    simp [elementaryChain_opposite, h01, h12, h20]

end TriangleUniversalMappingExample

end Papers.arxiv_2511_03326
