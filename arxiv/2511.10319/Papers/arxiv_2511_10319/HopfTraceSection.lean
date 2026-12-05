module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.Prelims

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Section 3: Discrete Morse Basis and the Combinatorial Hopf Trace Formula

Formalizes Section 3 and Theorem 1.10 of arXiv:2511.10319 over `ℤ`:

- `D1.6`: critical chains, co-critical chains, and standard inner product on `C_q(K; ℤ)`.
- `l-basis` (`discreteMorseBasis_exists`): the discrete Morse family `S̃_q^(V)` as a `ℤ`-basis
  of `C_q(K; ℤ)`.
- `l3.2` (`cycle_eq_sum_criticalChain_int`): cycle representation in terms of critical chains.
- `l3.3` (`boundary_criticalChain_int`): boundary formula for critical chains.
- `l-3.4` (`morseBasis_repr_critical_int`): critical-vs-co-critical coordinate duality.
- `3.4.` (`chainMap_downPaired_diag_eq_int`): diagonal trace cancellation indexed on down-paired
  simplices `β ∈ D_q^(V)` (`1 ≤ q`).
- `t1.10` (`combinatorial_hopf_trace_formula_int`): combinatorial Hopf trace formula over `ℤ`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `D1.6` (L139), `t1.10` (L178),
  `l-basis` (L431), `l3.2` (L461), `l3.3` (L536), `l-3.4` (L571), `3.4.` (L653).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section HopfTraceSection

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- **Lemma (`l-basis`)**: the discrete Morse family `S̃_q^(V)` forms a `ℤ`-basis of `C_q(K; ℤ)`
partitioned into critical chains on `critSet`, boundary images `∂(V(α))` on `upSet`, and standard
basis cells on `downSet`. -/
theorem discreteMorseBasis_exists {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ) :
    ∃ B : Module.Basis (K.RealizationCell q) ℤ (OrderedSimplicialChain K ℤ q),
      ∀ c : K.RealizationCell q,
        (V.IsCritical c.1.1 → B c = V.criticalChain hgrad hfin ℤ q c.1.1) ∧
        (∀ hc : c.1.1 ∈ V.upSet,
          B c = FormanVectorField.upTilde V ℤ c ∧
            OrderedSimplicialChain.boundary ℤ q (Finsupp.single (V.upCell hc) 1) =
              FormanVectorField.upTilde V ℤ c) ∧
        (c.1.1 ∈ V.downSet → B c = Finsupp.single c 1) := by
  classical
  refine ⟨V.morseBasis hgrad hfin ℤ q, fun c ↦ ?_⟩
  refine ⟨fun hcr ↦ ?_, fun hc ↦ ?_, fun hdn ↦ ?_⟩
  · simp [FormanVectorField.morseBasis_apply, hcr]
  · have hnc : ¬ V.IsCritical c.1.1 := fun h ↦ V.not_isUpPaired_of_isCritical h hc
    refine ⟨by simp [FormanVectorField.morseBasis_apply, hnc, hc], ?_⟩
    ext d
    rw [FormanVectorField.boundary_single_apply_incidence,
      FormanVectorField.upTilde_apply_of_mem V hc d]
  · have hnc : ¬ V.IsCritical c.1.1 := fun h ↦ V.not_isDownPaired_of_isCritical h hdn
    have hnu : c.1.1 ∉ V.upSet := fun h ↦ V.not_isDownPaired_of_isUpPaired h hdn
    simp [FormanVectorField.morseBasis_apply, hnc, hnu]

/-- **Lemma (`l3.2`)**: any integral `q`-cycle supported on `critSet ∪ downSet` equals the linear
combination of critical chains `σ⃗^(V)` weighted by its critical-simplex coordinates. -/
theorem cycle_eq_sum_criticalChain_int
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    {q : ℕ} (ξ : OrderedSimplicialChain K ℤ q)
    (hsupp : ∀ c : K.RealizationCell q, c ∈ ξ.support → V.IsCritical c.1.1 ∨ c.1.1 ∈ V.downSet)
    (hcyc : K.outBoundary ℤ q ξ = 0) :
    ξ = ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.1.1},
      ξ σ.1 • V.criticalChain hgrad hfin ℤ q σ.1.1.1 := by
  have hcyc' : ∀ (q' : ℕ) (hq : q = q' + 1), OrderedSimplicialChain.boundary ℤ q' (hq ▸ ξ) = 0 := by
    rintro q' rfl
    simpa only [AbstractSimplicialComplex.outBoundary_succ] using hcyc
  exact FormanVectorField.cycle_eq_sum_criticalChain V hgrad hfin ℤ ξ hsupp hcyc'

/-- **Lemma (`l3.3`)**: boundary of a critical `(q + 1)`-chain expressed in critical `q`-chains. -/
theorem boundary_criticalChain_int
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    {q : ℕ} {τ : Finset ι} (hτ : V.IsCritical τ) :
    OrderedSimplicialChain.boundary ℤ q (V.criticalChain hgrad hfin ℤ (q + 1) τ) =
      ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.1.1},
        (∑ᶠ P : {P : V.VTrajectory (q + 1) // P.init = τ},
          P.1.weight ℤ * K.incidence ℤ P.1.term σ.1.1.1) •
          V.criticalChain hgrad hfin ℤ q σ.1.1.1 :=
  FormanVectorField.boundary_criticalChain V hgrad hfin ℤ hτ

/-- **Lemma (`l-3.4`)**: for any critical `q`-cell `σ` and `q`-chain `ξ`, the coordinate of `ξ`
at `σ⃗^(V)` in the discrete Morse basis equals `⟨σ⃖^(V), ξ⟩`. -/
theorem morseBasis_repr_critical_int
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    {q : ℕ} {σ : K.RealizationCell q} (hσ : V.IsCritical σ.1.1)
    (ξ : OrderedSimplicialChain K ℤ q) :
    ((V.morseBasis hgrad hfin ℤ q).repr ξ) σ =
      FormanVectorField.innerProd ℤ (V.coCriticalChain hgrad hfin ℤ q σ.1.1) ξ :=
  FormanVectorField.morseBasis_repr_critical V hgrad hfin ℤ hσ ξ

/-- **Lemma (`3.4.`)**: for any integral chain map `φ` and any down-paired `(q + 1)`-cell
`β ∈ D_{q+1}^(V)`, the diagonal entry of `φ_{q+1}` at `β` equals the diagonal entry of `φ_q`
at `∂(β)` in the discrete Morse basis. -/
theorem chainMap_downPaired_diag_eq_int
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {q : ℕ} {β : K.RealizationCell (q + 1)} (hβ : β.1.1 ∈ V.downSet) :
    (V.morseBasis hgrad hfin ℤ (q + 1)).repr (φ (q + 1) (Finsupp.single β 1)) β =
      (V.morseBasis hgrad hfin ℤ q).repr
        (φ q (OrderedSimplicialChain.boundary ℤ q (Finsupp.single β 1)))
        (V.downCell hβ) := by
  let α := V.downCell hβ
  have hα : α.1.1 ∈ V.upSet := V.downCell_upSet hβ
  have hupβ : V.upCell hα = β := V.upCell_downCell hβ
  have hdiag := FormanVectorField.chainMap_downPaired_diag_eq V hgrad hfin ℤ φ hcomm hα
  have hup : V.upTilde ℤ α = OrderedSimplicialChain.boundary ℤ q (Finsupp.single β 1) := by
    ext d
    rw [FormanVectorField.upTilde_apply_of_mem V hα d, hupβ,
      FormanVectorField.boundary_single_apply_incidence]
  rw [hupβ] at hdiag
  rwa [hup] at hdiag

/-- **Theorem (`t1.10`, Combinatorial Hopf Trace Formula)**: for any chain endomorphism `φ` on a
finite `d`-dimensional simplicial complex `K` with a gradient discrete vector field `V`, the
alternating sum of traces equals the alternating sum of critical-chain inner-product traces
`∑ (-1)^q ∑_{σ ∈ Crit_q} ⟨σ⃖^(V), φ_q(σ⃗^(V))⟩`. -/
theorem combinatorial_hopf_trace_formula_int
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (d : ℕ) (hdim : ∀ σ ∈ K, σ.card ≤ d + 1)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q) :
    ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * LinearMap.trace ℤ _ (φ q) =
      ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q *
        ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.1.1},
          FormanVectorField.innerProd ℤ (V.coCriticalChain hgrad hfin ℤ q σ.1.1.1)
            (φ q (V.criticalChain hgrad hfin ℤ q σ.1.1.1)) :=
  FormanVectorField.combinatorial_hopf_trace_formula V hgrad hfin ℤ d hdim φ hcomm

end HopfTraceSection

end Papers.arxiv_2511_10319
