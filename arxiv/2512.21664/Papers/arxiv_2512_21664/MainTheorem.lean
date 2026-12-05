module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Hicham Zoubeir,
   "Probability measure annihilating all finite-dimensional subspaces", arXiv:2512.21664v4,
   https://arxiv.org/abs/2512.21664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Bases
public import Papers.arxiv_2512_21664.BiorthogonalEmbedding
public import Papers.arxiv_2512_21664.PrimeFamilies
public import Papers.arxiv_2512_21664.RangeMeasurability

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Metrizable.Basic

/-!
# Probability Measures Annihilating All Finite-Dimensional Subspaces

Formalizes Section 1 and Section 2 (Third part) of `arXiv:2512.21664v4`:
- Finiteness of the intersection `V ∩ Range(x)` for every finite-dimensional subspace `V ⊆ E`.
- Construction of the pushforward probability measure `P = (λ|_{(0,1)})_* x` on `E` and proof that
  `P(V) = 0` for every finite-dimensional subspace `V ⊆ E` (Theorem 1.1).
- Existence of a Borel measurable set of linearly independent vectors of cardinality `𝔠` in any
  infinite-dimensional Banach space over `ℝ` or `ℂ` (Theorem 1.2).
- Quoted background criterion ([ElIdrissiZoubeir2026], article.tex:127) for almost-sure linear
  independence of Hilbert-space random vectors under absolute continuity with respect to product
  powers of a measure annihilating all finite-dimensional subspaces (in separable,
  separable-support, and Radon `InnerRegularCompactLTTop` settings under
  `[OpensMeasurableSpace H]`).
- Continuum cardinality `𝔠` of the prime-indexed almost-disjoint family `{N_t | t ∈ (0, 1)}`.
- Non-vacuity instantiations on `ℓ²(ℕ, ℝ)` and `ℓ²(ℕ, ℂ)` for Theorem 1.1, Theorem 1.2, the
  quoted background criterion, and the counterexample standing hypotheses, plus explicit
  counterexamples for boundary, cluster-set, and fiber statements.

## Main declarations

- `card_image_primeProdSet`: continuum cardinality `𝔠` of `primeProdSet '' Ioo 0 1`
  (`article.tex:128`).
- `finite_inter_finiteDimensional`: finiteness of `(V : Set E) ∩ (banachEmbedding x '' Ioo 0 1)`.
- `banachAnnihilatingMeasure`: pushforward
  `(volume.restrict (Ioo (0 : ℝ) 1)).map (banachEmbedding x)`.
- `isProbabilityMeasure_banachAnnihilatingMeasure`: `P` is a probability measure on `E`.
- `banachAnnihilatingMeasure_submodule_eq_zero`: `P(V) = 0` for every finite-dimensional `V`.
- `exists_probMeasure_annihilating_finiteDimensional`: main existence theorem (Theorem 1.1).
- `exists_continuum_measurable_linearIndependent`: continuum measurable independent set
  (Theorem 1.2).
- `ae_linearIndependent_of_absContinuity_annihilating_of_isSeparable`: quoted background criterion
  ([ElIdrissiZoubeir2026], article.tex:127) for non-separable Hilbert spaces, `Q` sep. support.
- `ae_linearIndependent_of_absContinuity_annihilating_of_innerRegular`: quoted background criterion
  ([ElIdrissiZoubeir2026], article.tex:127) for non-separable Hilbert spaces, `Q` Radon.
- `ae_linearIndependent_of_absContinuity_annihilating`: quoted background criterion
  ([ElIdrissiZoubeir2026], article.tex:127) in separable real Hilbert spaces.
- `not_finiteDimensional_lp_nat_real`, `nonvacuity_lp_nat_real`,
  `not_finiteDimensional_lp_nat_complex`, `nonvacuity_lp_nat_complex`,
  `nonvacuity_ae_linearIndependent_lp_nat_real`, `nonvacuity_counterexamples_lp_nat_real`:
  non-vacuity witnesses on `ℓ²(ℕ, ℝ)` and `ℓ²(ℕ, ℂ)`.
- `counterexample_fiber_two`, `counterexample_fiber_two_infty`,
  `counterexample_leftCluster_in_range`, `counterexample_rightCluster_at_half_in_range`,
  `counterexample_closure_sdiff_ne_union`, `counterexample_twoSidedCluster_at_third`:
  explicit counterexamples to minor source claims.

## Source correspondence

- `article.tex:127-128` (quoted background criterion `[ElIdrissiZoubeir2026]` and continuum
  cardinality of `{N_t | t ∈ (0, 1)}`, `arXiv:2512.21664v4`).
- `article.tex:130-132` (Theorem 1.1: probability measure annihilating finite-dimensional
  subspaces).
- `article.tex:137-139` (Theorem 1.2: continuum measurable linearly independent family).
- `article.tex:182-184, 189-193, 225, 229, 235` (Section 2 & Appendix A).

## Formalization notes

- `counterexample_fiber_two`: witnesses `3 / 4 ∈ e_1⁻¹({2}) \ (1/3, 1/2]` (`article.tex:182-184`).
- `counterexample_fiber_two_infty`: witnesses the `v4` `2_{succ} := ∞` fiber failure at
  `3 / 4 ∈ e_1⁻¹({2}) \ (0, 1/2]` and `1 / 4 ∈ (0, 1/2] \ e_1⁻¹({2})` (`article.tex:183-184`).
- `counterexample_leftCluster_in_range`: witnesses `X_{(1/2)^-} = {x_{1/2}} ⊆ Range(x)`
  (`article.tex:225, 235`).
- `counterexample_rightCluster_at_half_in_range`: witnesses stabilization of `f_u` at `1 / 2` and
  `X_{(1/2)^+} = {x_{1/2}} ⊆ Range(x)` (`article.tex:229, 235`).
- `counterexample_closure_sdiff_ne_union`: disproves the `article.tex:235` union equality for
  `closure (Range x) \ Range x` (both unrestricted and `(0, 1)`-restricted one-sided clusters).
- `counterexample_twoSidedCluster_at_third`: disproves `X_{t^*} = {x_{t^*}}` at
  `t* = 1 / 3 ∈ S` (`article.tex:225`), separating `x_{(1/3)^+}` from `x_{1/3}` via `x_3^*`.
-/

namespace Papers.arxiv_2512_21664

open Cardinal Filter MeasureTheory Set Topology
open scoped ENNReal

public section

section PrimeFamilyCardinality

/-- The family `{ N_t | t ∈ (0, 1) }` of prime-indexed sets has cardinality of the
continuum `𝔠`. -/
theorem card_image_primeProdSet :
    #(primeProdSet '' Ioo (0 : ℝ) 1) = Cardinal.continuum := by
  let e : Ioo (0 : ℝ) 1 ≃ (primeProdSet '' Ioo (0 : ℝ) 1) :=
    Equiv.Set.imageOfInjOn primeProdSet (Ioo (0 : ℝ) 1) injOn_primeProdSet
  rw [Cardinal.mk_congr e.symm, Cardinal.mk_Ioo_real zero_lt_one]

end PrimeFamilyCardinality

section Pushforward

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For every finite-dimensional subspace `V` of `E`, the preimage of `V` in `(0, 1)` under
`banachEmbedding x` is finite. -/
theorem finite_preimage_finiteDimensional [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) (hxStar_diag : ∀ n, xStar n (x n) ≠ 0)
    (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    (Ioo (0 : ℝ) 1 ∩ (banachEmbedding (𝕜 := 𝕜) x) ⁻¹' (V : Set E)).Finite := by
  by_contra hinf
  rw [← Set.Infinite] at hinf
  let d := Module.finrank 𝕜 V + 1
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq d
  have hlin : LinearIndependent 𝕜 (fun t : Ioo (0 : ℝ) 1 ↦ banachEmbedding (𝕜 := 𝕜) x t) :=
    linearIndependent_banachEmbedding (𝕜 := 𝕜) hx hxStar_ne hxStar_diag
  let ι : S → Ioo (0 : ℝ) 1 := fun s ↦ ⟨s.1, (hS_sub s.2).1⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congr_arg (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) hab)
  let v : S → V := fun s ↦ ⟨banachEmbedding (𝕜 := 𝕜) x s.1, (hS_sub s.2).2⟩
  have hv_lin : LinearIndependent 𝕜 v := by
    have hcomp : LinearIndependent 𝕜 (fun s : S ↦ banachEmbedding (𝕜 := 𝕜) x (ι s)) :=
      hlin.comp ι hι_inj
    exact LinearIndependent.of_comp V.subtype hcomp
  have hle : Fintype.card S ≤ Module.finrank 𝕜 V := hv_lin.fintype_card_le_finrank
  rw [Fintype.card_coe, hS_card] at hle
  omega

/-- For every finite-dimensional subspace `V` of `E`, `(V : Set E) ∩ Range(x)` is finite. -/
theorem finite_inter_finiteDimensional [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) (hxStar_diag : ∀ n, xStar n (x n) ≠ 0)
    (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    ((V : Set E) ∩ (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1)).Finite := by
  have hsub : (V : Set E) ∩ (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) ⊆
      banachEmbedding (𝕜 := 𝕜) x ''
        (Ioo (0 : ℝ) 1 ∩ (banachEmbedding (𝕜 := 𝕜) x) ⁻¹' (V : Set E)) := by
    rintro y ⟨hyV, t, ht, rfl⟩
    exact ⟨t, ⟨ht, hyV⟩, rfl⟩
  exact ((finite_preimage_finiteDimensional (𝕜 := 𝕜) hx hxStar_ne hxStar_diag V).image _).subset
    hsub

/-- Pushforward measure `P = (λ|_{(0,1)})_* x` on `E` constructed from Lebesgue measure
restricted to `(0, 1)`. -/
noncomputable def banachAnnihilatingMeasure [MeasurableSpace E] (x : ℕ → E) : Measure E :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (banachEmbedding (𝕜 := 𝕜) x)

/-- `banachAnnihilatingMeasure x` is a probability measure on `E`. -/
theorem isProbabilityMeasure_banachAnnihilatingMeasure [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    IsProbabilityMeasure (banachAnnihilatingMeasure (𝕜 := 𝕜) x) := by
  refine ⟨?_⟩
  rw [banachAnnihilatingMeasure,
    Measure.map_apply (measurable_banachEmbedding (𝕜 := 𝕜) hx) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Every finite-dimensional subspace `V` of `E` has measure zero under
`banachAnnihilatingMeasure x`. -/
theorem banachAnnihilatingMeasure_submodule_eq_zero [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {x : ℕ → E} {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) (hxStar_diag : ∀ n, xStar n (x n) ≠ 0)
    (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V] :
    banachAnnihilatingMeasure (𝕜 := 𝕜) x (V : Set E) = 0 := by
  have hmeasV : MeasurableSet (V : Set E) := V.isClosed_of_finiteDimensional.measurableSet
  rw [banachAnnihilatingMeasure,
    Measure.map_apply (measurable_banachEmbedding (𝕜 := 𝕜) hx) hmeasV,
    Measure.restrict_apply (measurable_banachEmbedding (𝕜 := 𝕜) hx hmeasV),
    Set.inter_comm]
  exact (finite_preimage_finiteDimensional (𝕜 := 𝕜) hx hxStar_ne hxStar_diag V).measure_zero _

end Pushforward

section MainTheorems

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Theorem 1.1 (`arXiv:2512.21664v4`, `article.tex:130-132`)**: Every infinite-dimensional
Banach space `E` over `ℝ` or `ℂ` admits a Borel probability measure `P` annihilating all
finite-dimensional subspaces. -/
theorem exists_probMeasure_annihilating_finiteDimensional [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧
      ∀ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V → P (V : Set E) = 0 := by
  obtain ⟨x, xStar, hx, hxStar_ne, hxStar_diag⟩ := exists_norm_one_biorthogonal_seq hinf
  refine ⟨banachAnnihilatingMeasure (𝕜 := 𝕜) x,
    isProbabilityMeasure_banachAnnihilatingMeasure (𝕜 := 𝕜) hx, ?_⟩
  intro V hfin
  exact @banachAnnihilatingMeasure_submodule_eq_zero 𝕜 E _ _ _ _ _ _ x xStar
    hx hxStar_ne hxStar_diag V hfin

/-- **Theorem 1.2 (`arXiv:2512.21664v4`, `article.tex:137-139`)**: Every infinite-dimensional
Banach space `E` over `ℝ` or `ℂ` contains an uncountable Borel measurable set of linearly
independent vectors having the cardinality of the continuum `𝔠`, parameterized by an injective
Borel measurable map on `(0, 1)`. -/
theorem exists_continuum_measurable_linearIndependent [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (A : Set E) (f : Ioo (0 : ℝ) 1 → E),
      MeasurableSet A ∧ #A = Cardinal.continuum ∧ Uncountable A ∧
      Set.range f = A ∧ Function.Injective f ∧ Measurable f ∧ LinearIndependent 𝕜 f := by
  obtain ⟨x, xStar, hx, hxStar_ne, hxStar_diag⟩ := exists_norm_one_biorthogonal_seq hinf
  let A : Set E := banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1
  let f : Ioo (0 : ℝ) 1 → E := fun t ↦ banachEmbedding (𝕜 := 𝕜) x t.1
  have hcard : #A = Cardinal.continuum :=
    card_image_banachEmbedding (𝕜 := 𝕜) hx hxStar_ne hxStar_diag
  have hunc : Uncountable A := by
    rw [← Cardinal.aleph0_lt_mk_iff, hcard]
    exact Cardinal.aleph0_lt_continuum
  have hlin : LinearIndependent 𝕜 f :=
    linearIndependent_banachEmbedding (𝕜 := 𝕜) hx hxStar_ne hxStar_diag
  refine ⟨A, f, measurableSet_image_banachEmbedding (𝕜 := 𝕜) hx, hcard, hunc,
    (Set.image_eq_range _ _).symm, hlin.injective,
    (measurable_banachEmbedding (𝕜 := 𝕜) hx).comp measurable_subtype_coe, hlin⟩

end MainTheorems

section QuotedHilbertCriterion

/-- **Quoted background criterion ([ElIdrissiZoubeir2026], article.tex:127, `arXiv:2512.21664v4`,
separable-support non-separable Hilbert space version)**:
Let `(Ω, 𝔉, P)` be a measure space (in particular a probability space), `H` an arbitrary
(possibly non-separable) real Hilbert space equipped with a measurable space containing the Borel
sets (`[OpensMeasurableSpace H]`), and `(e_n)_{n ∈ ℕ}` a sequence of `H`-valued random variables.
If `Q` is a probability measure on `H` concentrated on a separable subset `S ⊆ H` (`Q(Sᶜ) = 0`)
and annihilating all finite-dimensional subspaces, and for every `k ∈ ℕ` the joint distribution of
`(e_0, ..., e_k)` under `P` is absolutely continuous with respect to `Q^{\otimes (k+1)}`, then
`(e_n)_{n ∈ ℕ}` is linearly independent `P`-almost surely. -/
theorem ae_linearIndependent_of_absContinuity_annihilating_of_isSeparable
    {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (e : ℕ → Ω → H) (he : ∀ n, Measurable (e n))
    (Q : Measure H) [IsProbabilityMeasure Q]
    (S : Set H) (hS_sep : TopologicalSpace.IsSeparable S) (hS_meas : Q Sᶜ = 0)
    (hQ : ∀ A : Submodule ℝ H, FiniteDimensional ℝ A → Q (A : Set H) = 0)
    (hac : ∀ k : ℕ,
      Measure.map (fun ω (i : Fin (k + 1)) ↦ e i ω) P ≪
        Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) := by
  have hprefix : ∀ k : ℕ, ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i : Fin (k + 1) ↦ e i ω) := by
    intro k
    induction k with
    | zero =>
      have hmeas0 : Measurable (fun ω (i : Fin 1) ↦ e i ω) :=
        Measurable.of_eval fun i ↦ he i
      let Z : Set (Fin 1 → H) := Set.pi univ (fun _ : Fin 1 ↦ ({0} : Set H))
      have hZ_meas : MeasurableSet Z :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
      have hQZ : (Measure.pi (fun _ : Fin 1 ↦ Q)) Z = 0 := by
        rw [Measure.pi_pi]
        have hbot : Q ({0} : Set H) = 0 := by
          simpa using hQ (⊥ : Submodule ℝ H) inferInstance
        simp [hbot]
      have hPZ : P ((fun ω (i : Fin 1) ↦ e i ω) ⁻¹' Z) = 0 := by
        rw [← Measure.map_apply hmeas0 hZ_meas]
        exact hac 0 hQZ
      rw [ae_iff]
      refine measure_mono_null ?_ hPZ
      intro ω hnot
      simp only [mem_ofPred_eq] at hnot
      simp only [Z, mem_preimage, mem_univ_pi, mem_singleton_iff]
      intro i
      fin_cases i
      by_contra hne
      apply hnot
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      fin_cases j
      have hg0 : g 0 • e 0 ω = 0 := by simpa using hg
      exact (smul_eq_zero.mp hg0).resolve_right hne
    | succ k ih =>
      let K : Set H := closure S
      have hK_closed : IsClosed K := isClosed_closure
      have hK_meas : MeasurableSet K := hK_closed.measurableSet
      have hKc_zero : Q Kᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr subset_closure) hS_meas
      have hK_ne : K.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have h1 : Q Kᶜ = 1 := by simp [hne]
        exact one_ne_zero (h1.symm.trans hKc_zero)
      obtain ⟨k₀, hk₀⟩ := hK_ne
      have : SecondCountableTopology K := hS_sep.closure.secondCountableTopology
      let D : Set (Fin (k + 2) → H) :=
        {v | v (Fin.last (k + 1)) ∈
          Submodule.span ℝ (Set.range (fun i : Fin (k + 1) ↦ v (Fin.castSucc i)))}
      let DK : Set (Fin (k + 2) → K) :=
        {u | (u (Fin.last (k + 1)) : H) ∈
          Submodule.span ℝ (Set.range (fun i : Fin (k + 1) ↦ (u (Fin.castSucc i) : H)))}
      have hDK_meas : MeasurableSet DK := by
        let KN : ℕ → Set (Fin (k + 1) → ℝ) :=
          fun N ↦ Set.pi univ (fun _ : Fin (k + 1) ↦ Icc (-(N : ℝ)) (N : ℝ))
        have hKN_compact : ∀ N, IsCompact (KN N) :=
          fun N ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
        let CK : Set ((Fin (k + 2) → K) × (Fin (k + 1) → ℝ)) :=
          {p | ∑ i : Fin (k + 1), p.2 i • (p.1 (Fin.castSucc i) : H) =
            (p.1 (Fin.last (k + 1)) : H)}
        have hCK_closed : IsClosed CK := by
          have hsum_cont : Continuous (fun p : (Fin (k + 2) → K) × (Fin (k + 1) → ℝ) ↦
              ∑ i : Fin (k + 1), p.2 i • (p.1 (Fin.castSucc i) : H)) := by
            classical
            refine Finset.induction_on Finset.univ ?_ ?_
            · simpa using continuous_const
            · intro i s _ hih
              simp only [Finset.sum_insert ‹i ∉ s›]
              exact (((continuous_apply i).comp continuous_snd).smul
                (continuous_subtype_val.comp
                  ((continuous_apply (Fin.castSucc i)).comp continuous_fst))).add hih
          exact isClosed_eq hsum_cont
            (continuous_subtype_val.comp ((continuous_apply (Fin.last (k +
              1))).comp continuous_fst))
        have hDK_eq : DK = ⋃ N : ℕ,
            {u : Fin (k + 2) → K | ∃ c ∈ KN N, (u, c) ∈ CK} := by
          ext u
          simp only [DK, CK, mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun, mem_iUnion]
          constructor
          · rintro ⟨c, hc⟩
            obtain ⟨N, hN⟩ := exists_nat_gt (Finset.sup' Finset.univ Finset.univ_nonempty
              (fun i : Fin (k + 1) ↦ |c i|))
            refine ⟨N, c, ?_, hc⟩
            rw [mem_univ_pi]
            intro i
            have hi_le : |c i| ≤ N :=
              (Finset.le_sup' (fun j : Fin (k + 1) ↦ |c j|) (Finset.mem_univ i)).trans hN.le
            exact abs_le.mp hi_le
          · rintro ⟨_, c, _, hc⟩
            exact ⟨c, hc⟩
        rw [hDK_eq]
        refine MeasurableSet.iUnion fun N ↦ ?_
        have hcomp : CompactSpace (KN N) := isCompact_iff_compactSpace.mp (hKN_compact N)
        let Csub : Set ((Fin (k + 2) → K) × KN N) := {q | (q.1, q.2.1) ∈ CK}
        have hCsub_closed : IsClosed Csub :=
          hCK_closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        have hproj_eq : {u : Fin (k + 2) → K | ∃ c ∈ KN N, (u, c) ∈ CK} = Prod.fst '' Csub := by
          ext u
          simp only [Csub, mem_ofPred_eq, mem_image, Prod.exists, Subtype.exists]
          exact ⟨fun ⟨c, hcK, hcC⟩ ↦ ⟨u, c, hcK, hcC, rfl⟩,
            fun ⟨a, c, hcK, hcC, hau⟩ ↦ ⟨c, hcK, hau ▸ hcC⟩⟩
        rw [hproj_eq]
        exact (@isClosedMap_fst_of_compactSpace (Fin (k + 2) → K) (KN N) _ _ hcomp Csub
          hCsub_closed).measurableSet
      let Φ : (Fin (k + 2) → K) → (Fin (k + 2) → H) := fun u i ↦ (u i : H)
      have hΦ_emb : MeasurableEmbedding Φ := by
        have hf₁ : Measurable Φ :=
          Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
        have hrange : Set.range Φ = Set.pi univ (fun _ : Fin (k + 2) ↦ K) := by
          ext v
          constructor
          · rintro ⟨u, rfl⟩ i _
            exact (u i).2
          · intro hv
            exact ⟨fun i ↦ ⟨v i, hv i (mem_univ i)⟩, rfl⟩
        have hf₂ : MeasurableSet (Set.range Φ) := by
          rw [hrange]
          exact MeasurableSet.univ_pi fun _ ↦ hK_meas
        let g₁ : H → K := Function.extend Subtype.val id (fun _ ↦ ⟨k₀, hk₀⟩)
        have hg₁ : Measurable g₁ :=
          (MeasurableEmbedding.subtype_coe hK_meas).measurable_extend measurable_id measurable_const
        let g : (Fin (k + 2) → H) → (Fin (k + 2) → K) := fun v i ↦ g₁ (v i)
        have hg : Measurable g := Measurable.of_eval fun i ↦ hg₁.comp (measurable_pi_apply i)
        have hleft : Function.LeftInverse g Φ := by
          intro u
          ext i : 1
          exact Subtype.coe_injective.extend_apply id (fun _ ↦ ⟨k₀, hk₀⟩) (u i)
        exact MeasurableEmbedding.of_measurable_inverse hf₁ hf₂ hg hleft
      let DKH : Set (Fin (k + 2) → H) := Φ '' DK
      have hDKH_meas : MeasurableSet DKH := hΦ_emb.measurableSet_image.mpr hDK_meas
      have hQDKH : (Measure.pi (fun _ : Fin (k + 2) ↦ Q)) DKH = 0 := by
        have hmp : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ H) (Fin.last (k + 1)))
            (Measure.pi (fun _ : Fin (k + 2) ↦ Q))
            (Q.prod (Measure.pi (fun _ : Fin (k + 1) ↦ Q))) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ Q) (Fin.last (k + 1))
        let e_snoc :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ H) (Fin.last (k + 1))
        have hD_pre : DKH = e_snoc ⁻¹' (e_snoc.symm ⁻¹' DKH) := by
          ext v
          simp
        rw [hD_pre, hmp.measure_preimage (e_snoc.symm.measurable hDKH_meas).nullMeasurableSet,
          Measure.prod_apply_symm (e_snoc.symm.measurable hDKH_meas)]
        have hslice_zero : ∀ u : Fin (k + 1) → H,
            Q ((fun x : H ↦ (x, u)) ⁻¹' (e_snoc.symm ⁻¹' DKH)) = 0 := by
          intro u
          let W : Submodule ℝ H := Submodule.span ℝ (Set.range u)
          have hfinW : FiniteDimensional ℝ W :=
            FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
          have hslice : (fun x : H ↦ (x, u)) ⁻¹' (e_snoc.symm ⁻¹' DKH) ⊆ (W : Set H) := by
            rintro x ⟨v, hvDK, hv_eq⟩
            have hlast : (v (Fin.last (k + 1)) : H) = x := by
              have h := congr_fun hv_eq (Fin.last (k + 1))
              simpa [Φ, e_snoc] using h
            have hcast : (fun i : Fin (k + 1) ↦ (v (Fin.castSucc i) : H)) = u := by
              ext i
              have h := congr_fun hv_eq (Fin.castSucc i)
              simpa [Φ, e_snoc] using h
            have hvmem : (v (Fin.last (k + 1)) : H) ∈
                Submodule.span ℝ (Set.range (fun i : Fin (k + 1) ↦ (v (Fin.castSucc i) : H))) :=
              hvDK
            rw [hlast, hcast] at hvmem
            exact hvmem
          exact measure_mono_null hslice (hQ W hfinW)
        simp [hslice_zero]
      let Ebad : Set (Fin (k + 2) → H) :=
        DKH ∪ ⋃ i : Fin (k + 2), Function.eval i ⁻¹' Kᶜ
      have hE_meas : MeasurableSet Ebad :=
        hDKH_meas.union (MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) hK_meas.compl)
      have hE_zero : (Measure.pi (fun _ : Fin (k + 2) ↦ Q)) Ebad = 0 :=
        measure_union_null hQDKH
          (measure_iUnion_null fun _ ↦
            Measure.pi_eval_preimage_null (fun _ : Fin (k + 2) ↦ Q) hKc_zero)
      have hD_sub : D ⊆ Ebad := by
        intro v hvD
        by_cases hvK : ∀ i : Fin (k + 2), v i ∈ K
        · left
          refine ⟨fun i ↦ ⟨v i, hvK i⟩, ?_, rfl⟩
          exact hvD
        · right
          push Not at hvK
          obtain ⟨i, hi⟩ := hvK
          exact mem_iUnion.mpr ⟨i, hi⟩
      have hmeas_snoc : Measurable (fun ω (i : Fin (k + 2)) ↦ e i ω) :=
        Measurable.of_eval fun i ↦ he i
      have hPE : P ((fun ω (i : Fin (k + 2)) ↦ e i ω) ⁻¹' Ebad) = 0 := by
        rw [← Measure.map_apply hmeas_snoc hE_meas]
        exact hac (k + 1) hE_zero
      have hPD : P ((fun ω (i : Fin (k + 2)) ↦ e i ω) ⁻¹' D) = 0 :=
        measure_mono_null (preimage_mono hD_sub) hPE
      have hae_notD : ∀ᵐ ω ∂P, (fun i : Fin (k + 2) ↦ e i ω) ∉ D := by
        rw [ae_iff]
        convert hPD using 2
        ext ω
        simp
      filter_upwards [ih, hae_notD] with ω hlin_k hnotD
      have hsnoc_eq : (fun i : Fin (k + 2) ↦ e i ω) =
          Fin.snoc (fun i : Fin (k + 1) ↦ e (Fin.castSucc i) ω) (e (Fin.last (k + 1)) ω) := by
        ext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp
        · simp
      rw [hsnoc_eq]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ i : Fin (k + 1), g (Fin.castSucc i) • e (Fin.castSucc i) ω +
          g (Fin.last (k + 1)) • e (Fin.last (k + 1)) ω = 0 := by
        simpa [Fin.sum_univ_castSucc] using hg
      have hlast0 : g (Fin.last (k + 1)) = 0 := by
        by_contra hne
        apply hnotD
        simp only [D, mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun i ↦ -(g (Fin.last (k + 1)))⁻¹ * g (Fin.castSucc i), ?_⟩
        have hcomb : e (Fin.last (k + 1)) ω =
            ∑ i : Fin (k + 1), (-(g (Fin.last (k + 1)))⁻¹ * g (Fin.castSucc i)) •
              e (Fin.castSucc i) ω := by
          have h1 : g (Fin.last (k + 1)) • e (Fin.last (k + 1)) ω =
              -(∑ i : Fin (k + 1), g (Fin.castSucc i) • e (Fin.castSucc i) ω) :=
            eq_neg_of_add_eq_zero_right hg'
          calc
            e (Fin.last (k + 1)) ω =
                (g (Fin.last (k + 1)))⁻¹ • (g (Fin.last (k + 1)) • e (Fin.last (k + 1)) ω) := by
              rw [inv_smul_smul₀ hne]
            _ = (g (Fin.last (k + 1)))⁻¹ •
                -(∑ i : Fin (k + 1), g (Fin.castSucc i) • e (Fin.castSucc i) ω) := by
              rw [h1]
            _ = ∑ i : Fin (k + 1), (-(g (Fin.last (k + 1)))⁻¹ * g (Fin.castSucc i)) •
                  e (Fin.castSucc i) ω := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul, neg_smul]
        exact hcomb.symm
      have hcast0 : ∀ i : Fin (k + 1), g (Fin.castSucc i) = 0 := by
        rw [hlast0, zero_smul, add_zero] at hg'
        exact Fintype.linearIndependent_iff.mp hlin_k (fun i ↦ g (Fin.castSucc i)) hg'
      intro i
      refine Fin.lastCases hlast0 (fun i' ↦ hcast0 i') i
  filter_upwards [ae_all_iff.mpr hprefix] with ω hω
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  by_cases hs : s.Nonempty
  · let ι : s → Fin (s.sup id + 1) :=
      fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    have hι_inj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (Fin.mk.inj hab)
    exact (hω (s.sup id)).comp ι hι_inj
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact linearIndependent_empty_type

/-- **Quoted background criterion ([ElIdrissiZoubeir2026], article.tex:127, `arXiv:2512.21664v4`,
Radon / inner-regular non-separable Hilbert space version)**:
Let `(Ω, 𝔉, P)` be a measure space (in particular a probability space), `H` an arbitrary
(possibly non-separable) real Hilbert space with `[OpensMeasurableSpace H]`, and `(e_n)_{n ∈ ℕ}`
a sequence of `H`-valued random variables. If `Q` is a Radon (`InnerRegularCompactLTTop`)
probability measure on `H` annihilating all finite-dimensional subspaces and for every `k ∈ ℕ` the
joint distribution of `(e_0, ..., e_k)` under `P` is absolutely continuous with respect to
`Q^{\otimes (k+1)}`, then `(e_n)_{n ∈ ℕ}` is linearly independent `P`-almost surely. -/
theorem ae_linearIndependent_of_absContinuity_annihilating_of_innerRegular
    {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (e : ℕ → Ω → H) (he : ∀ n, Measurable (e n))
    (Q : Measure H) [IsProbabilityMeasure Q] [Q.InnerRegularCompactLTTop]
    (hQ : ∀ A : Submodule ℝ H, FiniteDimensional ℝ A → Q (A : Set H) = 0)
    (hac : ∀ k : ℕ,
      Measure.map (fun ω (i : Fin (k + 1)) ↦ e i ω) P ≪
        Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) := by
  have hcomp : ∀ n : ℕ, ∃ K : Set H, K ⊆ univ ∧ IsCompact K ∧
      Q (univ \ K) < (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
    fun n ↦ MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top Q univ)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
  choose K _ hK_comp hK_lt using hcomp
  let S : Set H := ⋃ n : ℕ, K n
  have hS_sep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.isSeparable_iUnion.mpr fun n ↦ (hK_comp n).isSeparable
  have hS_meas : Q Sᶜ = 0 := by
    apply le_antisymm _ zero_le
    have hle : ∀ n : ℕ, Q Sᶜ ≤ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      intro n
      have hsub : Sᶜ ⊆ univ \ K n := by
        intro x hx
        exact ⟨mem_univ x, fun hxn ↦ hx (mem_iUnion.mpr ⟨n, hxn⟩)⟩
      exact (measure_mono hsub).trans (hK_lt n).le
    have htend : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  exact ae_linearIndependent_of_absContinuity_annihilating_of_isSeparable
    P e he Q S hS_sep hS_meas hQ hac

/-- **Quoted background criterion ([ElIdrissiZoubeir2026], article.tex:127,
`arXiv:2512.21664v4`)**: Let `(Ω, 𝔉, P)` be a measure space (in particular a probability
space), `H` a separable real Hilbert space with `[OpensMeasurableSpace H]`, and
`(e_n)_{n ∈ ℕ}` a sequence of `H`-valued random variables. If `Q` is a probability measure on `H`
annihilating all finite-dimensional subspaces and for every `k ∈ ℕ` the joint distribution of
`(e_0, ..., e_k)` under `P` is absolutely continuous with respect to `Q^{\otimes (k+1)}`, then
`(e_n)_{n ∈ ℕ}` is linearly independent `P`-almost surely. -/
theorem ae_linearIndependent_of_absContinuity_annihilating
    {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    (e : ℕ → Ω → H) (he : ∀ n, Measurable (e n))
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ : ∀ A : Submodule ℝ H, FiniteDimensional ℝ A → Q (A : Set H) = 0)
    (hac : ∀ k : ℕ,
      Measure.map (fun ω (i : Fin (k + 1)) ↦ e i ω) P ≪
        Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) :=
  ae_linearIndependent_of_absContinuity_annihilating_of_isSeparable
    P e he Q univ (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance) (by simp) hQ hac

end QuotedHilbertCriterion

section NonVacuity

/-- Intended-domain witness: `ℓ²(ℕ, ℝ)` is an infinite-dimensional real Banach space. -/
theorem not_finiteDimensional_lp_nat_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  let f : Fin d → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℝ)
  have hlin : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have happly := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i.1) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at happly
    rw [Finset.sum_eq_single i] at happly
    · simpa [f] using happly
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
      simp [f, lp.single_apply, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  have hle : Fintype.card (Fin d) ≤ Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Concrete non-vacuity check: `ℓ²(ℕ, ℝ)` equipped with its Borel `σ`-algebra satisfies both
Theorem 1.1 and Theorem 1.2 (`arXiv:2512.21664v4`). -/
theorem nonvacuity_lp_nat_real :
    let instM : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    (∃ P : Measure (lp (fun _ : ℕ ↦ ℝ) 2), @IsProbabilityMeasure _ instM P ∧
      ∀ V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2), FiniteDimensional ℝ V → P (V : Set _) = 0) ∧
    (∃ (A : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (f : Ioo (0 : ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 2),
      @MeasurableSet _ instM A ∧ #A = Cardinal.continuum ∧ Uncountable A ∧
      Set.range f = A ∧ Function.Injective f ∧ @Measurable _ _ _ instM f ∧
      LinearIndependent ℝ f) := by
  let instM : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have instB : @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ instM := ⟨rfl⟩
  exact
    ⟨@exists_probMeasure_annihilating_finiteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        _ _ _ _ instM instB not_finiteDimensional_lp_nat_real,
     @exists_continuum_measurable_linearIndependent ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        _ _ _ _ instM instB not_finiteDimensional_lp_nat_real⟩

/-- Intended-domain witness: `ℓ²(ℕ, ℂ)` is an infinite-dimensional complex Banach space. -/
theorem not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let d := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + 1
  let f : Fin d → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℂ)
  have hlin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have happly := congr_arg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v i.1) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at happly
    rw [Finset.sum_eq_single i] at happly
    · simpa [f] using happly
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
      simp [f, lp.single_apply, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  have hle : Fintype.card (Fin d) ≤ Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Concrete non-vacuity check: `ℓ²(ℕ, ℂ)` equipped with its Borel `σ`-algebra satisfies both
existence theorems. -/
theorem nonvacuity_lp_nat_complex :
    let instM : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := borel (lp (fun _ : ℕ ↦ ℂ) 2)
    (∃ P : Measure (lp (fun _ : ℕ ↦ ℂ) 2), @IsProbabilityMeasure _ instM P ∧
      ∀ V : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), FiniteDimensional ℂ V → P (V : Set _) = 0) ∧
    (∃ (A : Set (lp (fun _ : ℕ ↦ ℂ) 2)) (f : Ioo (0 : ℝ) 1 → lp (fun _ : ℕ ↦ ℂ) 2),
      @MeasurableSet _ instM A ∧ #A = Cardinal.continuum ∧ Uncountable A ∧
      Set.range f = A ∧ Function.Injective f ∧ @Measurable _ _ _ instM f ∧
      LinearIndependent ℂ f) := by
  let instM : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := borel (lp (fun _ : ℕ ↦ ℂ) 2)
  have instB : @BorelSpace (lp (fun _ : ℕ ↦ ℂ) 2) _ instM := ⟨rfl⟩
  exact
    ⟨@exists_probMeasure_annihilating_finiteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
        _ _ _ _ instM instB not_finiteDimensional_lp_nat_complex,
     @exists_continuum_measurable_linearIndependent ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
        _ _ _ _ instM instB not_finiteDimensional_lp_nat_complex⟩

/-- Concrete non-vacuity check for the quoted background criterion ([ElIdrissiZoubeir2026],
article.tex:127, `arXiv:2512.21664v4`): on `H = ℓ²(ℕ, ℝ)` with its Borel `σ`-algebra, taking
`Q` from Theorem 1.1 and the i.i.d. coordinate process `e_n(ω) = ω_n` on `(ℕ → H, Q^{\otimes ℕ})`
satisfies all hypotheses of the criterion and yields almost-sure linear independence. -/
theorem nonvacuity_ae_linearIndependent_lp_nat_real :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (mH : MeasurableSpace H) (_ : @BorelSpace H _ mH)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Q : @Measure H mH)
      (e : ℕ → Ω → H),
      @IsProbabilityMeasure Ω mΩ P ∧
      @IsProbabilityMeasure H mH Q ∧
      (∀ n, @Measurable Ω H mΩ mH (e n)) ∧
      (∀ A : Submodule ℝ H, FiniteDimensional ℝ A → Q (A : Set H) = 0) ∧
      (∀ k : ℕ,
        @Measure.map Ω (Fin (k + 1) → H) mΩ
          (@MeasurableSpace.pi (Fin (k + 1)) (fun _ ↦ H) (fun _ ↦ mH))
          (fun ω (i : Fin (k + 1)) ↦ e i ω) P ≪
          @Measure.pi (Fin (k + 1)) (fun _ ↦ H) (Fin.fintype (k + 1)) (fun _ ↦ mH)
            (fun _ ↦ Q)) ∧
      (∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let mH : MeasurableSpace H := borel H
  have instB : BorelSpace H := ⟨rfl⟩
  obtain ⟨Q, hQ_prob, hQ_ann⟩ :=
    exists_probMeasure_annihilating_finiteDimensional (𝕜 := ℝ) not_finiteDimensional_lp_nat_real
  let Ω := ℕ → H
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let e : ℕ → Ω → H := fun n ω ↦ ω n
  have he : ∀ n, Measurable (e n) := fun n ↦ measurable_pi_apply n
  have hac : ∀ k : ℕ,
      Measure.map (fun ω (i : Fin (k + 1)) ↦ e i ω) P ≪
        Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
    intro k
    have hmap_eq :
        Measure.map (fun ω (i : Fin (k + 1)) ↦ e i ω) P =
          Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      have hproj_meas : Measurable (fun ω (i : Fin (k + 1)) ↦ e i ω) :=
        Measurable.of_eval fun i ↦ he i
      rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
      let f : ℕ → Set H := fun n ↦ if h : n < k + 1 then s ⟨n, h⟩ else Set.univ
      have hpre : (fun ω (i : Fin (k + 1)) ↦ e i ω) ⁻¹' (Set.pi Set.univ s) =
          ((Finset.range (k + 1) : Set ℕ).pi f) := by
        ext ω
        simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, f, e]
        constructor
        · intro h n hn
          have hn' : n < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hn)
          simp only [hn', ↓reduceDIte]
          exact h ⟨n, hn'⟩
        · rintro h ⟨n, hn⟩
          have h1 := h n (Finset.mem_coe.mpr (Finset.mem_range.mpr hn))
          simpa [hn] using h1
      have hf_meas : ∀ n ∈ Finset.range (k + 1), MeasurableSet (f n) := by
        intro n hn
        have hn' : n < k + 1 := Finset.mem_range.mp hn
        simp only [f, hn', ↓reduceDIte]
        exact hs ⟨n, hn'⟩
      rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ Q) hf_meas,
        ← Fin.prod_univ_eq_prod_range (fun n ↦ Q (f n)) (k + 1)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [f, i.2, ↓reduceDIte]
    rw [hmap_eq]
  let S₀ : Set H :=
    Set.range fun p : Σ n : ℕ, Fin n → ℚ ↦
      ∑ i : Fin p.1, (p.2 i : ℝ) • lp.single 2 i.1 (1 : ℝ)
  have hS₀_sep : TopologicalSpace.IsSeparable S₀ := (Set.countable_range _).isSeparable
  have hS₀_dense : closure S₀ = Set.univ := by
    rw [eq_univ_iff_forall]
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hhas : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single 2 i (x i)) atTop (𝓝 x) :=
      (lp.hasSum_single (by norm_num) x).tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨N, hN⟩ := hhas (ε / 2) (half_pos hε)
    have htail : dist x (∑ i ∈ Finset.range N, lp.single 2 i (x i)) < ε / 2 := by
      rw [dist_comm]
      exact hN N le_rfl
    let δ : ℝ := ε / (2 * (N + 1 : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hq_ex : ∀ i : Fin N, ∃ q : ℚ, |(q : ℝ) - x i.1| < δ := by
      intro i
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x i.1) hδ_pos)
      refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith
    choose q hq using hq_ex
    let y : H := ∑ i : Fin N, (q i : ℝ) • lp.single 2 i.1 (1 : ℝ)
    refine ⟨y, ⟨⟨N, q⟩, rfl⟩, ?_⟩
    have hsum_eq : (∑ i ∈ Finset.range N, lp.single 2 i (x i)) =
        ∑ i : Fin N, lp.single 2 i.1 (x i.1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ lp.single 2 i (x i)) N]
    have hdiff : dist y (∑ i ∈ Finset.range N, lp.single 2 i (x i)) < ε / 2 := by
      rw [hsum_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
      have hterm_eq : (∑ i : Fin N,
          ((q i : ℝ) • lp.single 2 i.1 (1 : ℝ) - lp.single 2 i.1 (x i.1))) =
          ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℝ) - x i.1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← lp.single_smul, smul_eq_mul, mul_one, ← lp.single_sub]
      rw [hterm_eq]
      have hnorm_sum : ‖∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℝ) - x i.1)‖ ≤
          ∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℝ) - x i.1)‖ :=
        norm_sum_le _ _
      have hnorm_each : (∑ i : Fin N,
          ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℝ) - x i.1)‖) ≤
          (N : ℝ) * δ := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 ((q i : ℝ) - x i.1)‖ ≤ δ := by
          intro i _
          rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
          exact (hq i).le
        exact (Finset.sum_le_card_nsmul Finset.univ _ δ h1).trans_eq (by simp [nsmul_eq_mul])
      have hN_lt : (N : ℝ) * δ < ε / 2 := by
        dsimp [δ]
        have hden : (0 : ℝ) < 2 * (N + 1) := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      exact (hnorm_sum.trans hnorm_each).trans_lt hN_lt
    exact (dist_triangle_right x y (∑ i ∈ Finset.range N, lp.single 2 i (x i))).trans_lt
      (by linarith)
  have huniv_sep : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
    rw [← hS₀_dense]
    exact hS₀_sep.closure
  refine ⟨mH, instB, Ω, inferInstance, P, Q, e, inferInstance, hQ_prob, he, hQ_ann, hac, ?_⟩
  exact ae_linearIndependent_of_absContinuity_annihilating_of_isSeparable
    P e he Q Set.univ huniv_sep (by simp) hQ_ann hac

end NonVacuity

section FormalizationCounterexamples

/-- Counterexample for `arXiv:2512.21664v4` (`article.tex:182-184`): `3 / 4 ∈ (0, 1)` satisfies
`primeFactorSeq 1 (3 / 4) = 2` even though `3 / 4 ∉ Ioc (3 ^ (-1 : ℝ)) (2 ^ (-1 : ℝ))`. -/
theorem counterexample_fiber_two :
    (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ primeFactorSeq 1 (3 / 4 : ℝ) = 2 ∧
      (3 / 4 : ℝ) ∉ Ioc ((3 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · apply primeFactorSeq_of_lt_two
    norm_num
  · simp only [mem_Ioc, not_and_or, not_le]
    right
    norm_num

/-- Counterexample for the `v4` `2_{succ} := ∞` remark (`article.tex:183-184`): setting
`2_{succ} = ∞` yields `(0, 2^(-1)]`, which omits `3 / 4 ∈ (0, 1) ∩ e_1⁻¹({2})` and wrongly
includes `1 / 4 ∈ (0, 2^(-1)]` (where `e_1(1 / 4) = 3 ≠ 2`). -/
theorem counterexample_fiber_two_infty :
    Ioo (0 : ℝ) 1 ∩ (primeFactorSeq 1) ⁻¹' {2} ≠
      Ioc (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ∧
    ((3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ primeFactorSeq 1 (3 / 4 : ℝ) = 2 ∧
      (3 / 4 : ℝ) ∉ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))) ∧
    ((1 / 4 : ℝ) ∈ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ∧
      (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ primeFactorSeq 1 (1 / 4 : ℝ) ≠ 2) := by
  obtain ⟨h34_mem, h34_eq, _⟩ := counterexample_fiber_two
  have h34_not : (3 / 4 : ℝ) ∉ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) := by
    simp only [mem_Ioc, not_and_or, not_le]; right; norm_num
  have h14_ge : 3 ≤ primeFactorSeq 1 (1 / 4 : ℝ) :=
    le_primeFactorSeq le_rfl Nat.prime_three (by norm_num)
  exact ⟨fun h ↦ h34_not ((Set.ext_iff.mp h (3 / 4)).mp ⟨h34_mem, h34_eq⟩), ⟨h34_mem, h34_eq,
    h34_not⟩, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by omega⟩⟩

/-- Counterexample for `arXiv:2512.21664v4` (`article.tex:235`): for `t* = 1/2 ∈ discontinuitySet`,
the left cluster set `clusterSetWithin (banachEmbedding x) (1 / 2) (Iio (1 / 2))` meets
`banachEmbedding x '' Ioo (0 : ℝ) 1`, so it is not contained in `closure (Range x) \ Range x`. -/
theorem counterexample_leftCluster_in_range {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {x : ℕ → E} (hx : ∀ n, ‖x n‖ = 1) :
    (1 / 2 : ℝ) ∈ discontinuitySet ∧
      ∃ y ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 2 : ℝ) (Iio (1 / 2 : ℝ)),
        y ∈ banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1 := by
  have hmemS : (1 / 2 : ℝ) ∈ discontinuitySet := by
    rw [mem_discontinuitySet_iff]
    refine ⟨2, 1, Nat.prime_two, le_rfl, ?_⟩
    norm_num
  have hioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hmemS, banachEmbedding (𝕜 := 𝕜) x (1 / 2 : ℝ), ?_, ⟨(1 / 2 : ℝ), hioo, rfl⟩⟩
  rw [clusterSetWithin_left_eq_singleton (𝕜 := 𝕜) hx hioo]
  exact mem_singleton _

/-- Counterexample for `arXiv:2512.21664v4` (`article.tex:229, 235`): at `t* = 1 / 2`, every
`primeProdSeq u` stabilizes in a neighborhood of `1 / 2` (`f_u((1/2)^+) = f_u(1/2)`), and the
right cluster set `clusterSetWithin (banachEmbedding x) (1 / 2) (Ioi (1 / 2))` meets
`banachEmbedding x '' Ioo (0 : ℝ) 1`, so it is not contained in `closure (Range x) \ Range x`. -/
theorem counterexample_rightCluster_at_half_in_range {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) :
    (1 / 2 : ℝ) ∈ discontinuitySet ∧
      (∀ u : ℕ, ∀ᶠ s in 𝓝 (1 / 2 : ℝ), primeProdSeq u s = primeProdSeq u (1 / 2)) ∧
      ∃ y ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 2 : ℝ) (Ioi (1 / 2 : ℝ)),
        y ∈ banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1 := by
  have hmemS : (1 / 2 : ℝ) ∈ discontinuitySet := by
    rw [mem_discontinuitySet_iff]
    refine ⟨2, 1, Nat.prime_two, le_rfl, ?_⟩
    norm_num
  have hioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hmemS, eventuallyEq_primeProdSeq_at_half, banachEmbedding (𝕜 := 𝕜) x (1 / 2 : ℝ), ?_,
    ⟨(1 / 2 : ℝ), hioo, rfl⟩⟩
  rw [clusterSetWithin_right_eq_singleton (𝕜 := 𝕜) hx hioo,
    banachEmbeddingRightLimit_half_eq (𝕜 := 𝕜) hx hioo]
  exact mem_singleton _

/-- Literal disproof of the closure-remainder union equality for both unrestricted and
`(0, 1)`-restricted one-sided cluster sets: `x_{1/2}` lies in `X_{(1/2)^-} ∩ Range(x)`, so it
belongs to the right-hand union without belonging to `closure (Range x) \ Range x`. -/
theorem counterexample_closure_sdiff_ne_union {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ = 1) :
    closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) \
        (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) ≠
      clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioi 0) ∪
        clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Iio 1) ∪
        ⋃ t ∈ discontinuitySet,
          (clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioi t) ∪
            clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Iio t)) ∧
    closure (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) \
        (banachEmbedding (𝕜 := 𝕜) x '' Ioo (0 : ℝ) 1) ≠
      clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioo 0 1) ∪
        clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Ioo 0 1) ∪
        ⋃ t ∈ discontinuitySet,
          (clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo 0 1 ∩ Ioi t) ∪
            clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo 0 1 ∩ Iio t)) := by
  obtain ⟨hmemS, y, hy_cl, hy_range⟩ := counterexample_leftCluster_in_range (𝕜 := 𝕜) hx
  have hioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · intro heq
    have hy_rhs :
        y ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioi 0) ∪
          clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Iio 1) ∪
          ⋃ t ∈ discontinuitySet,
            (clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioi t) ∪
              clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Iio t)) :=
      Or.inr (mem_iUnion₂.mpr ⟨(1 / 2 : ℝ), hmemS, Or.inr hy_cl⟩)
    rw [← heq] at hy_rhs
    exact hy_rhs.2 hy_range
  · intro heq
    have hx12_cl :
        banachEmbedding (𝕜 := 𝕜) x (1 / 2 : ℝ) ∈
          clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 2 : ℝ)
            (Ioo (0 : ℝ) 1 ∩ Iio (1 / 2 : ℝ)) := by
      rw [clusterSetWithin_Ioo_left_eq_singleton (𝕜 := 𝕜) hx hioo]
      exact mem_singleton _
    have hx12_rhs :
        banachEmbedding (𝕜 := 𝕜) x (1 / 2 : ℝ) ∈
          clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 0 (Ioo 0 1) ∪
            clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) 1 (Ioo 0 1) ∪
            ⋃ t ∈ discontinuitySet,
              (clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo 0 1 ∩ Ioi t) ∪
                clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) t (Ioo 0 1 ∩ Iio t)) :=
      Or.inr (mem_iUnion₂.mpr ⟨(1 / 2 : ℝ), hmemS, Or.inr hx12_cl⟩)
    rw [← heq] at hx12_rhs
    exact hx12_rhs.2 ⟨(1 / 2 : ℝ), hioo, rfl⟩

/-- Literal disproof of `X_{t^*} = {x_{t^*}}` at `t* = 1 / 3 ∈ S`: both the unrestricted and
`(0, 1)`-restricted cluster sets at `1 / 3` contain `x_{(1/3)^+} ≠ x_{1/3}` (separated by
`x_3^*`). -/
theorem counterexample_twoSidedCluster_at_third {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {x : ℕ → E}
    {xStar : ℕ → StrongDual 𝕜 E} (hx : ∀ n, ‖x n‖ = 1)
    (hxStar_ne : ∀ m n, m ≠ n → xStar m (x n) = 0) (hxStar_diag : ∀ n, xStar n (x n) ≠ 0) :
    (1 / 3 : ℝ) ∈ discontinuitySet ∧
      clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ) univ ≠
        {banachEmbedding (𝕜 := 𝕜) x (1 / 3 : ℝ)} ∧
      clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ) (Ioo (0 : ℝ) 1) ≠
        {banachEmbedding (𝕜 := 𝕜) x (1 / 3 : ℝ)} := by
  have h13_S : (1 / 3 : ℝ) ∈ discontinuitySet := by
    rw [mem_discontinuitySet_iff]
    exact ⟨3, 1, Nat.prime_three, le_rfl, by norm_num⟩
  have h13 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let rlim : E := banachEmbeddingRightLimit (𝕜 := 𝕜) x h13
  have hrlim_univ :
      rlim ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ) univ := by
    have hright :
        rlim ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ) (Ioi (1 / 3 : ℝ)) := by
      rw [clusterSetWithin_right_eq_singleton (𝕜 := 𝕜) hx h13]
      exact mem_singleton _
    rw [mem_clusterSetWithin_iff] at hright ⊢
    intro m hm η hη
    obtain ⟨t, ⟨ht_ioo, _⟩, hle⟩ := hright m hm η hη
    exact ⟨t, ⟨ht_ioo, mem_univ t⟩, hle⟩
  have hrlim_Ioo :
      rlim ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ) (Ioo (0 : ℝ) 1) := by
    have hright :
        rlim ∈ clusterSetWithin (banachEmbedding (𝕜 := 𝕜) x) (1 / 3 : ℝ)
          (Ioo (0 : ℝ) 1 ∩ Ioi (1 / 3 : ℝ)) := by
      rw [clusterSetWithin_Ioo_right_eq_singleton (𝕜 := 𝕜) hx h13]
      exact mem_singleton _
    rw [mem_clusterSetWithin_iff] at hright ⊢
    intro m hm η hη
    obtain ⟨t, ⟨ht_ioo, ht_mem⟩, hle⟩ := hright m hm η hη
    exact ⟨t, ⟨ht_ioo, ht_mem.1⟩, hle⟩
  have h3_mem : (3 : ℕ) ∈ primeProdSet (1 / 3 : ℝ) := by
    have he1_ge : 3 ≤ primeFactorSeq 1 (1 / 3 : ℝ) :=
      le_primeFactorSeq le_rfl Nat.prime_three (by norm_num)
    have he1_le : primeFactorSeq 1 (1 / 3 : ℝ) ≤ 3 := by
      have hle_real : (primeFactorSeq 1 (1 / 3 : ℝ) : ℝ) ≤ (((1 / 3 : ℝ) ^ 1)⁻¹) :=
        primeFactorSeq_le_inv_pow le_rfl (by norm_num)
      have hle3 : (primeFactorSeq 1 (1 / 3 : ℝ) : ℝ) ≤ 3 := hle_real.trans_eq (by norm_num)
      exact_mod_cast hle3
    have he1 : primeFactorSeq 1 (1 / 3 : ℝ) = 3 := le_antisymm he1_le he1_ge
    have hf1 : primeProdSeq 1 (1 / 3 : ℝ) = 3 := by
      change primeProdSeq (0 + 1) (1 / 3 : ℝ) = 3
      rw [primeProdSeq_succ, primeProdSeq_zero, one_mul, he1]
    have hmem := primeProdSeq_mem_primeProdSet (j := 1) le_rfl (1 / 3 : ℝ)
    rwa [hf1] at hmem
  have hx13_ne : xStar 3 (banachEmbedding (𝕜 := 𝕜) x (1 / 3 : ℝ)) ≠ 0 := by
    rw [apply_dual_banachEmbedding_of_mem (𝕜 := 𝕜) hx hxStar_ne h3_mem]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 (by norm_num))) (hxStar_diag 3)
  have hx_zero_right :
      ∀ s ∈ Ioo (1 / 3 : ℝ) (1 / 2 : ℝ),
        xStar 3 (banachEmbedding (𝕜 := 𝕜) x s) = 0 := by
    intro s hs
    refine apply_dual_banachEmbedding_of_notMem (𝕜 := 𝕜) hx hxStar_ne ?_
    intro hmem
    rw [mem_primeProdSet_iff] at hmem
    rcases hmem with ⟨j, hj1, hj3⟩
    by_cases hj : j = 1
    · subst hj
      have hs_pre : s ∈ Ioo (0 : ℝ) 1 ∩ (primeFactorSeq 1) ⁻¹' {2} := by
        rw [preimage_primeFactorSeq_two (i := 1) le_rfl]
        refine ⟨?_, hs.2.trans (by norm_num)⟩
        calc
          (3 : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) = 1 / 3 := by norm_num
          _ < s := hs.1
      have he1 : primeFactorSeq 1 s = 2 := hs_pre.2
      have hf1 : primeProdSeq 1 s = 2 := by
        change primeProdSeq (0 + 1) s = 2
        rw [primeProdSeq_succ, primeProdSeq_zero, one_mul, he1]
      omega
    · have hj2 : 2 ≤ j := by omega
      have h4 : 4 ≤ primeProdSeq j s :=
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj2).trans (two_pow_le_primeProdSeq j s)
      omega
  have hrlim_zero : xStar 3 rlim = 0 := by
    have htend1 :
        Tendsto (fun s : ℝ ↦ xStar 3 (banachEmbedding (𝕜 := 𝕜) x s))
          (nhdsWithin (1 / 3 : ℝ) (Ioi (1 / 3 : ℝ))) (𝓝 (xStar 3 rlim)) :=
      (xStar 3).continuous.continuousAt.tendsto.comp
        (tendsto_banachEmbedding_nhdsGT (𝕜 := 𝕜) hx h13)
    have htend0 :
        Tendsto (fun s : ℝ ↦ xStar 3 (banachEmbedding (𝕜 := 𝕜) x s))
          (nhdsWithin (1 / 3 : ℝ) (Ioi (1 / 3 : ℝ))) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 3 : ℝ) < 1 / 2)] with s hs
      exact (hx_zero_right s hs).symm
    exact tendsto_nhds_unique htend1 htend0
  have hrlim_ne : rlim ≠ banachEmbedding (𝕜 := 𝕜) x (1 / 3 : ℝ) := by
    intro heq
    apply hx13_ne
    rw [← heq]
    exact hrlim_zero
  refine ⟨h13_S, ?_, ?_⟩
  · intro heq
    rw [heq, mem_singleton_iff] at hrlim_univ
    exact hrlim_ne hrlim_univ
  · intro heq
    rw [heq, mem_singleton_iff] at hrlim_Ioo
    exact hrlim_ne hrlim_Ioo

/-- Concrete non-vacuity witness for the counterexample standing hypotheses on `ℓ²(ℕ, ℝ)`:
exhibits `¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` and a normalized biorthogonal
sequence `(x, xStar)` satisfying all standing hypotheses and counterexample conclusions. -/
theorem nonvacuity_counterexamples_lp_nat_real :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ E ∧
      ∃ (x : ℕ → E) (xStar : ℕ → StrongDual ℝ E),
        (∀ n, ‖x n‖ = 1) ∧
        (∀ m n, m ≠ n → xStar m (x n) = 0) ∧
        (∀ n, xStar n (x n) ≠ 0) ∧
        (closure (banachEmbedding (𝕜 := ℝ) x '' Ioo (0 : ℝ) 1) \
            (banachEmbedding (𝕜 := ℝ) x '' Ioo (0 : ℝ) 1) ≠
          clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) 0 (Ioi 0) ∪
            clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) 1 (Iio 1) ∪
            ⋃ t ∈ discontinuitySet,
              (clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) t (Ioi t) ∪
                clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) t (Iio t))) ∧
        (closure (banachEmbedding (𝕜 := ℝ) x '' Ioo (0 : ℝ) 1) \
            (banachEmbedding (𝕜 := ℝ) x '' Ioo (0 : ℝ) 1) ≠
          clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) 0 (Ioo 0 1) ∪
            clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) 1 (Ioo 0 1) ∪
            ⋃ t ∈ discontinuitySet,
              (clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) t (Ioo 0 1 ∩ Ioi t) ∪
                clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) t (Ioo 0 1 ∩ Iio t))) ∧
        (clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) (1 / 3 : ℝ) univ ≠
          {banachEmbedding (𝕜 := ℝ) x (1 / 3 : ℝ)}) ∧
        (clusterSetWithin (banachEmbedding (𝕜 := ℝ) x) (1 / 3 : ℝ) (Ioo (0 : ℝ) 1) ≠
          {banachEmbedding (𝕜 := ℝ) x (1 / 3 : ℝ)}) := by
  obtain ⟨x, xStar, hx, hxStar_ne, hxStar_diag⟩ :=
    exists_norm_one_biorthogonal_seq (𝕜 := ℝ) not_finiteDimensional_lp_nat_real
  obtain ⟨hunion1, hunion2⟩ := counterexample_closure_sdiff_ne_union (𝕜 := ℝ) hx
  obtain ⟨_, hcl1, hcl2⟩ :=
    counterexample_twoSidedCluster_at_third (𝕜 := ℝ) hx hxStar_ne hxStar_diag
  exact ⟨not_finiteDimensional_lp_nat_real,
    ⟨x, xStar, hx, hxStar_ne, hxStar_diag, hunion1, hunion2, hcl1, hcl2⟩⟩

end FormalizationCounterexamples

end

end Papers.arxiv_2512_21664
