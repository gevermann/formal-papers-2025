module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21242.AdmissibleTopologies
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Borel Measurability of Finite-Dimensional Subspaces and Linearly Independent Dense Selections

This module formalizes Corollary 2.2 of Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property
of a Banach space along a filter"*, `arXiv:2508.21242v1`:

1. **Effros-Borel measurability of finite-dimensional subspaces
   (`measurableSet_finiteDimensional`, `measurableSet_not_finiteDimensional`)**: on any separable
   Banach space $E$ over `[RCLike 𝕜]`, the set $\{X \in \mathrm{ClosedSubmodule}(\mathbb{K}, E)
   \mid \mathrm{FiniteDimensional}\;\mathbb{K}\;X\}$ is Effros-Borel measurable.
2. **Borel dense linearly independent selections
   (`exists_measurable_dense_linearIndependent_selections`,
   `exists_measurable_dense_linearIndependent_selections_cantor`)**: there exists a sequence of
   Borel-measurable maps $f_i \colon \mathrm{ClosedSubmodule}(\mathbb{K}, E) \to E$ (and in
   particular on $\mathsf{SB} = \mathrm{ClosedSubmodule}(\mathbb{K}, C(\Delta, \mathbb{K}))$) such
   that $\{f_i(X) \mid i \in \mathbb{N}\}$ is dense in $X$ for every $X$ and linearly
   independent whenever $X$ is infinite-dimensional.

## Main declarations

- `Papers.arxiv_2508_21242.measurableSet_finiteDimensional`,
  `Papers.arxiv_2508_21242.measurableSet_not_finiteDimensional`: Effros-Borel measurability of
  finite-dimensional and infinite-dimensional closed subspaces.
- `Papers.arxiv_2508_21242.exists_measurable_dense_linearIndependent_selections`,
  `Papers.arxiv_2508_21242.exists_measurable_dense_linearIndependent_selections_cantor`:
  existence of Borel dense selections that are linearly independent on infinite-dimensional
  subspaces.

## Source correspondence

- `Filter_pi_bases.tex`, Corollary 2.2 (`\label{cor:borel_selections}`, lines 204–224):
  `measurableSet_finiteDimensional`, `measurableSet_not_finiteDimensional`,
  `exists_measurable_dense_linearIndependent_selections`,
  `exists_measurable_dense_linearIndependent_selections_cantor`.

## Formalization Notes

None.
-/

public section

open Set Function TopologicalSpace Filter MeasureTheory ClosedSubmodule
open scoped Topology

namespace Papers.arxiv_2508_21242

section FiniteDimHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma finiteDimensional_iff_exists_finset_dense_span
    {u : ℕ → ClosedSubmodule 𝕜 E → E}
    (hu_mem : ∀ i X, u i X ∈ X)
    (hu_dense : ∀ X : ClosedSubmodule 𝕜 E, closure (range fun i ↦ u i X) = (X : Set E))
    (X : ClosedSubmodule 𝕜 E) :
    FiniteDimensional 𝕜 X ↔
      ∃ (n : ℕ) (idx : Fin n → ℕ), ∀ i : ℕ,
        u i X ∈ Submodule.span 𝕜 (range fun r : Fin n ↦ u (idx r) X) := by
  refine ⟨fun hfin ↦ ?_, fun ⟨n, idx, hspan⟩ ↦ ?_⟩
  · let n := Module.finrank 𝕜 X
    let b : Module.Basis (Fin n) 𝕜 X := Module.finBasis 𝕜 X
    have hb_li : LinearIndependent 𝕜 b := b.linearIndependent
    have hopen : IsOpen {v : Fin n → X | LinearIndependent 𝕜 v} :=
      isOpen_setOfPred_linearIndependent (𝕜 := 𝕜) (E := X)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (b : Fin n → X) hb_li
    have huX_dense : DenseRange (fun i : ℕ ↦ (⟨u i X, hu_mem i X⟩ : X)) := by
      rw [Metric.denseRange_iff]
      intro y δ hδ
      have hy : (y : E) ∈ closure (range fun i ↦ u i X) := by rw [hu_dense X]; exact y.2
      obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp hy δ hδ
      exact ⟨i, by simpa [Subtype.dist_eq, dist_comm] using hi⟩
    choose idx hidx using fun r : Fin n ↦ huX_dense.exists_dist_lt (b r) hε
    let v : Fin n → X := fun r ↦ ⟨u (idx r) X, hu_mem (idx r) X⟩
    have hv_mem : v ∈ Metric.ball (b : Fin n → X) ε := by
      rcases isEmpty_or_nonempty (Fin n) with hE | hNE
      · rw [Subsingleton.elim v (b : Fin n → X)]
        exact Metric.mem_ball_self hε
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro r
        simpa [v, dist_comm] using hidx r
    have hv_li : LinearIndependent 𝕜 v := hball hv_mem
    have hspan_top : Submodule.span 𝕜 (range v) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    refine ⟨n, idx, fun i ↦ ?_⟩
    have hi_top : (⟨u i X, hu_mem i X⟩ : X) ∈ (⊤ : Submodule 𝕜 X) := Submodule.mem_top
    rw [← hspan_top, Submodule.mem_span_range_iff_exists_fun] at hi_top
    obtain ⟨c, hc⟩ := hi_top
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    have hc_val := congrArg Subtype.val hc
    simpa [v] using hc_val
  · let M : Submodule 𝕜 E := Submodule.span 𝕜 (range fun r : Fin n ↦ u (idx r) X)
    have _ : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
    have hM_closed : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
    have hX_sub : (X : Set E) ⊆ (M : Set E) := by
      rw [← hu_dense X]
      exact closure_minimal (by rintro _ ⟨i, rfl⟩; exact hspan i) hM_closed
    classical
    refine ⟨⟨Finset.univ.image fun r : Fin n ↦ (⟨u (idx r) X, hu_mem (idx r) X⟩ : X), ?_⟩⟩
    ext ⟨x, hx⟩
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, Submodule.mem_top, iff_true]
    have hxM : x ∈ M := hX_sub hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hxM
    obtain ⟨c, rfl⟩ := hxM
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext (by simp)⟩

private lemma exists_notMem_span_of_not_finiteDimensional
    {X : ClosedSubmodule 𝕜 E} (hX_inf : ¬ FiniteDimensional 𝕜 X)
    {n : ℕ} (v : Fin n → E) :
    ∃ y ∈ X, y ∉ Submodule.span 𝕜 (range v) := by
  by_contra! hsub
  apply hX_inf
  let M : Submodule 𝕜 E := Submodule.span 𝕜 (range v)
  have _ : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  let φ : X →ₗ[𝕜] M :=
    { toFun := fun x ↦ ⟨x.1, hsub x.1 x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective φ fun x₁ x₂ h ↦ Subtype.ext ?_
  exact congrArg (Subtype.val : M → E) h

private lemma exists_dense_in_open_sdiff_span
    {X : ClosedSubmodule 𝕜 E} (hX_inf : ¬ FiniteDimensional 𝕜 X)
    {g : ℕ → E} (hg_dense : (X : Set E) = closure (range g))
    {U : Set E} (hU_open : IsOpen U) (hUX : ((X : Set E) ∩ U).Nonempty)
    {n : ℕ} (v : Fin n → E) :
    ∃ j : ℕ, g j ∈ U ∧ g j ∉ Submodule.span 𝕜 (range v) := by
  let M : Submodule 𝕜 E := Submodule.span 𝕜 (range v)
  have _ : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  have hM_closed : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
  have hXU_not_sub : ∃ z ∈ (X : Set E), z ∈ U ∧ z ∉ (M : Set E) := by
    obtain ⟨x₀, hx₀X, hx₀U⟩ := hUX
    by_cases hx₀M : x₀ ∈ M
    · obtain ⟨y, hyX, hyM⟩ := exists_notMem_span_of_not_finiteDimensional hX_inf v
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
      have hy_ne : y ≠ 0 := fun h0 ↦ hyM (h0 ▸ M.zero_mem)
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let δ : ℝ := r / (2 * ‖y‖)
      have hδ_pos : 0 < δ := by positivity
      let c : 𝕜 := (δ : 𝕜)
      have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hδ_pos.ne'
      refine ⟨x₀ + c • y, X.add_mem hx₀X (X.toSubmodule.smul_mem c hyX), ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
          abs_of_pos hδ_pos]
        have hcalc : δ * ‖y‖ = r / 2 := by
          dsimp [δ]
          field_simp [hy_pos.ne']
        linarith
      · intro hsumM
        have hcyM : c • y ∈ M := by
          have := M.sub_mem hsumM hx₀M
          rwa [add_sub_cancel_left] at this
        exact hyM ((M.smul_mem_iff hc_ne).mp hcyM)
    · exact ⟨x₀, hx₀X, hx₀U, hx₀M⟩
  obtain ⟨z, hzX, hzU, hzM⟩ := hXU_not_sub
  have hV_open : IsOpen (U \ (M : Set E)) := hU_open.sdiff hM_closed
  have hz_cl : z ∈ closure (range g) := hg_dense ▸ hzX
  obtain ⟨w, hwV, ⟨j, rfl⟩⟩ := mem_closure_iff.mp hz_cl (U \ (M : Set E)) hV_open ⟨hzU, hzM⟩
  exact ⟨j, hwV.1, hwV.2⟩

private lemma exists_dense_notMem_span
    {X : ClosedSubmodule 𝕜 E} (hX_inf : ¬ FiniteDimensional 𝕜 X)
    {g : ℕ → E} (hg_dense : (X : Set E) = closure (range g))
    {n : ℕ} (v : Fin n → E) :
    ∃ j : ℕ, g j ∉ Submodule.span 𝕜 (range v) := by
  obtain ⟨j, -, hj⟩ := exists_dense_in_open_sdiff_span hX_inf hg_dense isOpen_univ
    ⟨0, zero_mem X, trivial⟩ v
  exact ⟨j, hj⟩

private lemma measurable_natFind_select {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → E} (hg : ∀ j, @Measurable Ω E _ (borel E) (g j))
    {P : ℕ → Ω → Prop} [∀ j ω, Decidable (P j ω)]
    (hP_meas : ∀ j, MeasurableSet {ω : Ω | P j ω})
    (hP_ex : ∀ ω : Ω, ∃ j : ℕ, P j ω) :
    @Measurable Ω E _ (borel E) (fun ω ↦ g (Nat.find (hP_ex ω)) ω) := by
  let _ : MeasurableSpace E := borel E
  intro S hS
  have hpre : (fun ω : Ω ↦ g (Nat.find (hP_ex ω)) ω) ⁻¹' S =
      ⋃ k : ℕ, ({ω : Ω | P k ω} ∩ ⋂ j < k, {ω : Ω | P j ω}ᶜ) ∩ (g k ⁻¹' S) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine ⟨fun h ↦ ⟨Nat.find (hP_ex ω), ⟨Nat.find_spec (hP_ex ω),
      fun j hj ↦ Nat.find_min (hP_ex ω) hj⟩, h⟩, ?_⟩
    rintro ⟨k, ⟨hk, hmin⟩, hgk⟩
    have hkeq : Nat.find (hP_ex ω) = k :=
      le_antisymm (Nat.find_min' (hP_ex ω) hk)
        (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec (hP_ex ω)))
    rwa [hkeq]
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hmin_meas : MeasurableSet (⋂ j < k, {ω : Ω | P j ω}ᶜ) :=
    MeasurableSet.biInter (finite_lt_nat k).countable fun j _ ↦ (hP_meas j).compl
  exact ((hP_meas k).inter hmin_meas).inter (hg k hS)

private lemma linearIndependent_of_forall_notMem_span_lt {v : ℕ → E}
    (hv : ∀ n : ℕ, v n ∉ Submodule.span 𝕜 (range fun r : Fin n ↦ v r.1)) :
    LinearIndependent 𝕜 v := by
  have hind : ∀ n : ℕ, LinearIndepOn 𝕜 v {i : ℕ | i < n} := by
    intro n
    induction n with
    | zero =>
      have hempty : {i : ℕ | i < 0} = ∅ := by ext i; simp
      rw [hempty]
      exact linearIndepOn_empty 𝕜 v
    | succ k ih =>
      have hins : {i : ℕ | i < k + 1} = insert k {i : ℕ | i < k} := by
        ext i
        simp only [mem_ofPred_eq, mem_insert_iff]
        omega
      rw [hins]
      refine ih.insert ?_
      have himg : v '' {i : ℕ | i < k} = range (fun r : Fin k ↦ v r.1) := by
        ext x
        simp only [mem_image, mem_ofPred_eq, mem_range]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩, fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi, hx⟩⟩
      rw [himg]
      exact hv k
  have huniv : (⋃ n : ℕ, {i : ℕ | i < n}) = (univ : Set ℕ) := by
    ext i
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨i + 1, Nat.lt_succ_self i⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ {i : ℕ | i < n}) := fun m n ↦
    ⟨max m n, fun i hi ↦ lt_of_lt_of_le hi (le_max_left m n),
      fun i hi ↦ lt_of_lt_of_le hi (le_max_right m n)⟩
  have htop := linearIndepOn_iUnion_of_directed hdir hind
  rwa [huniv, linearIndepOn_univ_iff] at htop

private lemma borelIndepExists
    {X : ClosedSubmodule 𝕜 E} (hFD : ¬ FiniteDimensional 𝕜 X)
    {g : ℕ → ClosedSubmodule 𝕜 E → E}
    (hg_dense : ∀ Y : ClosedSubmodule 𝕜 E, (Y : Set E) = closure (range fun j ↦ g j Y))
    {U : ℕ → Set E} (hU_open : ∀ n, IsOpen (U n))
    (n : ℕ) (prev : Fin n → ClosedSubmodule 𝕜 E → E) :
    ∃ j : ℕ,
      (((X : Set E) ∩ U n).Nonempty → g j X ∈ U n) ∧
      g j X ∉ Submodule.span 𝕜 (range fun r : Fin n ↦ prev r X) := by
  by_cases hUX : ((X : Set E) ∩ U n).Nonempty
  · obtain ⟨j, hjU, hjSpan⟩ := exists_dense_in_open_sdiff_span hFD (hg_dense X)
      (hU_open n) hUX (fun r ↦ prev r X)
    exact ⟨j, fun _ ↦ hjU, hjSpan⟩
  · obtain ⟨j, hjSpan⟩ := exists_dense_notMem_span hFD (hg_dense X) (fun r ↦ prev r X)
    exact ⟨j, fun h ↦ (hUX h).elim, hjSpan⟩

private noncomputable def borelIndepStep
    (g : ℕ → ClosedSubmodule 𝕜 E → E)
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    (U : ℕ → Set E) (hU_open : ∀ n, IsOpen (U n))
    (n : ℕ) (prev : Fin n → ClosedSubmodule 𝕜 E → E) (X : ClosedSubmodule 𝕜 E) : E := by
  classical
  exact if hFD : FiniteDimensional 𝕜 X then g n X else
    g (Nat.find (borelIndepExists hFD hg_dense hU_open n prev)) X

private lemma borelIndepStep_of_finiteDimensional
    {g : ℕ → ClosedSubmodule 𝕜 E → E}
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    {U : ℕ → Set E} (hU_open : ∀ n, IsOpen (U n))
    (n : ℕ) (prev : Fin n → ClosedSubmodule 𝕜 E → E)
    {X : ClosedSubmodule 𝕜 E} (hFD : FiniteDimensional 𝕜 X) :
    borelIndepStep g hg_dense U hU_open n prev X = g n X := by
  simp [borelIndepStep, hFD]

private lemma borelIndepStep_spec_of_not_finiteDimensional
    {g : ℕ → ClosedSubmodule 𝕜 E → E}
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    {U : ℕ → Set E} (hU_open : ∀ n, IsOpen (U n))
    (n : ℕ) (prev : Fin n → ClosedSubmodule 𝕜 E → E)
    {X : ClosedSubmodule 𝕜 E} (hFD : ¬ FiniteDimensional 𝕜 X) :
    (∃ j : ℕ, borelIndepStep g hg_dense U hU_open n prev X = g j X) ∧
    (((X : Set E) ∩ U n).Nonempty → borelIndepStep g hg_dense U hU_open n prev X ∈ U n) ∧
    borelIndepStep g hg_dense U hU_open n prev X ∉
      Submodule.span 𝕜 (range fun r : Fin n ↦ prev r X) := by
  classical
  let hex := borelIndepExists hFD hg_dense hU_open n prev
  have hstep : borelIndepStep g hg_dense U hU_open n prev X = g (Nat.find hex) X := by
    simp [borelIndepStep, hFD]
  have hspec := Nat.find_spec hex
  exact ⟨⟨Nat.find hex, hstep⟩, fun hne ↦ hstep ▸ hspec.1 hne, hstep ▸ hspec.2⟩

private noncomputable def borelIndepSeq
    (g : ℕ → ClosedSubmodule 𝕜 E → E)
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    (U : ℕ → Set E) (hU_open : ∀ n, IsOpen (U n)) :
    ℕ → ClosedSubmodule 𝕜 E → E :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    borelIndepStep g hg_dense U hU_open n (fun r : Fin n ↦ rec r.1 r.2)

private lemma borelIndepSeq_eq
    (g : ℕ → ClosedSubmodule 𝕜 E → E)
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    (U : ℕ → Set E) (hU_open : ∀ n, IsOpen (U n)) (n : ℕ) :
    borelIndepSeq g hg_dense U hU_open n =
      borelIndepStep g hg_dense U hU_open n
        (fun r : Fin n ↦ borelIndepSeq g hg_dense U hU_open r.1) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ n

end FiniteDimHelpers

section SpanMeasurability
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E]

private lemma measurableSet_mem_span_range {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {h : Fin n → Ω → E} (hh : ∀ j, @Measurable Ω E _ (borel E) (h j))
    {w : Ω → E} (hw : @Measurable Ω E _ (borel E) w) :
    MeasurableSet {ω : Ω | w ω ∈ Submodule.span 𝕜 (range fun j : Fin n ↦ h j ω)} := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : Nonempty (Fin n → 𝕜) := ⟨0⟩
  let κ : ℕ → (Fin n → 𝕜) := denseSeq (Fin n → 𝕜); have hκ : DenseRange κ := denseRange_denseSeq _
  have hEq : {ω : Ω | w ω ∈ Submodule.span 𝕜 (range fun j : Fin n ↦ h j ω)} =
      ⋂ p : ℕ, ⋃ q : ℕ,
        {ω : Ω | dist (w ω) (∑ j : Fin n, κ q j • h j ω) < 1 / ((p : ℝ) + 1)} := by
    ext ω
    let M : Submodule 𝕜 E := Submodule.span 𝕜 (range fun j : Fin n ↦ h j ω)
    have _ : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
    have hM_closed : IsClosed (M : Set E) := M.isClosed_of_finiteDimensional
    let φ : (Fin n → 𝕜) → E := fun c ↦ ∑ j : Fin n, c j • h j ω
    have hφ_cont : Continuous φ := by fun_prop
    have hrange_φ : range φ = (M : Set E) := by
      ext y; simp only [φ, M, mem_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    have hcl : closure (range (φ ∘ κ)) = (M : Set E) := Subset.antisymm
      (closure_minimal (by rw [range_comp, ← hrange_φ]; exact image_subset_range φ _) hM_closed)
      (by rw [← hrange_φ, ← image_univ, ← hκ.closure_range, range_comp]
          exact image_closure_subset_closure_image hφ_cont)
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    change w ω ∈ (M : Set E) ↔ _
    rw [← hcl, Metric.mem_closure_range_iff]
    exact ⟨fun hm p ↦ hm (1 / ((p : ℝ) + 1)) (by positivity), fun hm ε hε ↦ by
      obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε; obtain ⟨q, hq⟩ := hm p; exact ⟨q, hq.trans hp⟩⟩
  rw [hEq]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun q ↦ ?_
  have hsum_meas : Measurable (fun ω : Ω ↦ ∑ j : Fin n, κ q j • h j ω) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (hh j).const_smul (κ q j)
  exact measurableSet_lt (hw.dist hsum_meas) measurable_const

end SpanMeasurability

section BorelSelections
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [SeparableSpace E]

/-- On any separable Banach space `E` over `[RCLike 𝕜]`, the set
`{X : ClosedSubmodule 𝕜 E | FiniteDimensional 𝕜 X}` of finite-dimensional closed subspaces is
Effros-Borel measurable. -/
theorem measurableSet_finiteDimensional :
    MeasurableSet {X : ClosedSubmodule 𝕜 E | FiniteDimensional 𝕜 X} := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let u := denseSelectorSeq 𝕜 E
  have hEq : {X : ClosedSubmodule 𝕜 E | FiniteDimensional 𝕜 X} =
      ⋃ (n : ℕ) (idx : Fin n → ℕ), ⋂ i : ℕ,
        {X : ClosedSubmodule 𝕜 E |
          u i X ∈ Submodule.span 𝕜 (range fun r : Fin n ↦ u (idx r) X)} := by
    ext X; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact finiteDimensional_iff_exists_finset_dense_span
      (fun i Y ↦ denseSelectorSeq_mem i Y) (fun Y ↦ closure_range_denseSelectorSeq_eq Y) X
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun idx ↦ MeasurableSet.iInter fun i ↦
    measurableSet_mem_span_range (fun r ↦ measurable_denseSelectorSeq (idx r))
      (measurable_denseSelectorSeq i)

/-- On any separable Banach space `E` over `[RCLike 𝕜]`, the set
`{X : ClosedSubmodule 𝕜 E | ¬ FiniteDimensional 𝕜 X}` of infinite-dimensional closed subspaces is
Effros-Borel measurable. -/
theorem measurableSet_not_finiteDimensional :
    MeasurableSet {X : ClosedSubmodule 𝕜 E | ¬ FiniteDimensional 𝕜 X} :=
  measurableSet_finiteDimensional.compl

private lemma measurable_borelIndepStep
    {g : ℕ → ClosedSubmodule 𝕜 E → E}
    (hg_meas : ∀ j, @Measurable (ClosedSubmodule 𝕜 E) E _ (borel E) (g j))
    (hg_dense : ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (range fun j ↦ g j X))
    {U : ℕ → Set E} (hU_open : ∀ n, IsOpen (U n))
    (n : ℕ) {prev : Fin n → ClosedSubmodule 𝕜 E → E}
    (hprev_meas : ∀ r : Fin n, @Measurable (ClosedSubmodule 𝕜 E) E _ (borel E) (prev r)) :
    @Measurable (ClosedSubmodule 𝕜 E) E _ (borel E)
      (borelIndepStep g hg_dense U hU_open n prev) := by
  classical
  let _ : MeasurableSpace E := borel E
  let Q : ℕ → ClosedSubmodule 𝕜 E → Prop := fun j X ↦
    FiniteDimensional 𝕜 X ∨
      ((((X : Set E) ∩ U n).Nonempty → g j X ∈ U n) ∧
       g j X ∉ Submodule.span 𝕜 (range fun r : Fin n ↦ prev r X))
  have hQ_ex : ∀ X : ClosedSubmodule 𝕜 E, ∃ j : ℕ, Q j X := fun X ↦ by
    by_cases hFD : FiniteDimensional 𝕜 X
    · exact ⟨0, Or.inl hFD⟩
    · obtain ⟨j, hj⟩ := borelIndepExists hFD hg_dense hU_open n prev
      exact ⟨j, Or.inr hj⟩
  have hQ_meas : ∀ j : ℕ, MeasurableSet {X : ClosedSubmodule 𝕜 E | Q j X} := fun j ↦ by
    have hEq : {X : ClosedSubmodule 𝕜 E | Q j X} =
        {X : ClosedSubmodule 𝕜 E | FiniteDimensional 𝕜 X} ∪
          (((effrosLowerSet 𝕜 (U n))ᶜ ∪ g j ⁻¹' U n) ∩
            {X : ClosedSubmodule 𝕜 E |
              g j X ∈ Submodule.span 𝕜 (range fun r : Fin n ↦ prev r X)}ᶜ) := by
      ext X
      simp only [Q, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
        mem_effrosLowerSet_iff, mem_preimage, imp_iff_not_or]
    rw [hEq]
    have hU_meas : MeasurableSet (g j ⁻¹' U n) :=
      hg_meas j (MeasurableSpace.measurableSet_generateFrom (hU_open n))
    have hspan_meas := measurableSet_mem_span_range (𝕜 := 𝕜) hprev_meas (hg_meas j)
    exact measurableSet_finiteDimensional.union
      (((measurableSet_effrosLowerSet (hU_open n)).compl.union hU_meas).inter hspan_meas.compl)
  have hfind_meas : Measurable (fun X : ClosedSubmodule 𝕜 E ↦ g (Nat.find (hQ_ex X)) X) :=
    measurable_natFind_select hg_meas hQ_meas hQ_ex
  have hpiece : borelIndepStep g hg_dense U hU_open n prev =
      Set.piecewise {X : ClosedSubmodule 𝕜 E | FiniteDimensional 𝕜 X} (g n)
        (fun X ↦ g (Nat.find (hQ_ex X)) X) := by
    ext X
    by_cases hFD : FiniteDimensional 𝕜 X
    · simp [borelIndepStep, Set.piecewise, hFD]
    · simp only [Set.piecewise, mem_ofPred_eq, hFD, ↓reduceIte, borelIndepStep]
      have hex := borelIndepExists hFD hg_dense hU_open n prev
      have hidx_eq : Nat.find hex = Nat.find (hQ_ex X) :=
        le_antisymm
          (Nat.find_min' hex ((Nat.find_spec (hQ_ex X)).resolve_left hFD))
          (Nat.find_min' (hQ_ex X) (Or.inr (Nat.find_spec hex)))
      exact congrArg (fun k ↦ g k X) hidx_eq
  rw [hpiece]
  exact Measurable.piecewise measurableSet_finiteDimensional (hg_meas n) hfind_meas

/-- For every separable Banach space `E` over `[RCLike 𝕜]` equipped with its Borel $\sigma$-algebra,
there exists a sequence of Borel-measurable maps `f : ℕ → ClosedSubmodule 𝕜 E → E` such that
`(X : Set E) = closure (Set.range fun i ↦ f i X)` for every `X : ClosedSubmodule 𝕜 E` and
`LinearIndependent 𝕜 (fun i ↦ f i X)` for every infinite-dimensional `X : ClosedSubmodule 𝕜 E`. -/
theorem exists_measurable_dense_linearIndependent_selections
    [MeasurableSpace E] [BorelSpace E] :
    ∃ f : ℕ → ClosedSubmodule 𝕜 E → E,
      (∀ i, Measurable (f i)) ∧
      (∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (Set.range fun i ↦ f i X)) ∧
      ∀ X : ClosedSubmodule 𝕜 E, ¬ FiniteDimensional 𝕜 X →
        LinearIndependent 𝕜 (fun i ↦ f i X) := by
  borelize E
  obtain ⟨g, hg_cont, hg_dense⟩ :=
    exists_continuous_dense_selections (isAdmissibleTopology_wijsmanTopology (𝕜 := 𝕜) (E := E))
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j ↦ by
    let _ : TopologicalSpace (ClosedSubmodule 𝕜 E) := wijsmanTopology 𝕜 E
    have _ : BorelSpace (ClosedSubmodule 𝕜 E) :=
      (isAdmissibleTopology_wijsmanTopology (𝕜 := 𝕜) (E := E)).borelSpace
    exact (hg_cont j).measurable
  have hg_mem : ∀ j X, g j X ∈ X := fun j X ↦ by
    rw [← SetLike.mem_coe, hg_dense X]
    exact subset_closure ⟨j, rfl⟩
  let B := countableBasis E
  have _ : Nonempty B := by
    obtain ⟨V, hVB, -⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
      (mem_univ (0 : E)) isOpen_univ
    exact ⟨⟨V, hVB⟩⟩
  have _ : Countable B := (countable_countableBasis E).to_subtype
  obtain ⟨enumB, henumB⟩ := exists_surjective_nat B
  let U : ℕ → Set E := fun n ↦ (enumB n).1
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_of_mem_countableBasis (enumB n).2
  let f := borelIndepSeq g hg_dense U hU_open
  have hf_meas : ∀ n : ℕ, Measurable (f n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [show f n = borelIndepSeq g hg_dense U hU_open n from rfl, borelIndepSeq_eq]
      exact measurable_borelIndepStep hg_meas hg_dense hU_open n fun r ↦ ih r.1 r.2
  refine ⟨f, hf_meas, fun X ↦ ?_, fun X hX_inf ↦ ?_⟩
  · by_cases hFD : FiniteDimensional 𝕜 X
    · have hfeq : (fun i ↦ f i X) = (fun i ↦ g i X) := funext fun i ↦ by
        rw [show f i = borelIndepSeq g hg_dense U hU_open i from rfl, borelIndepSeq_eq]
        exact borelIndepStep_of_finiteDimensional hg_dense hU_open i _ hFD
      rw [hfeq]
      exact hg_dense X
    · refine Subset.antisymm ?_ ?_
      · intro x hx
        rw [mem_closure_iff]
        intro V hV hxV
        obtain ⟨W, hWB, hxW, hWV⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open hxV hV
        obtain ⟨n, hn⟩ := henumB ⟨W, hWB⟩
        have hUn : U n = W := congrArg Subtype.val hn
        have hUX : ((X : Set E) ∩ U n).Nonempty := ⟨x, hx, hUn ▸ hxW⟩
        have hspec := borelIndepStep_spec_of_not_finiteDimensional hg_dense hU_open n
          (fun r : Fin n ↦ f r.1) hFD
        have hfnU : f n X ∈ U n := by
          rw [show f n = borelIndepSeq g hg_dense U hU_open n from rfl, borelIndepSeq_eq]
          exact hspec.2.1 hUX
        exact ⟨f n X, hWV (hUn ▸ hfnU), ⟨n, rfl⟩⟩
      · refine closure_minimal ?_ X.isClosed
        rintro _ ⟨n, rfl⟩
        dsimp only
        have hspec := borelIndepStep_spec_of_not_finiteDimensional hg_dense hU_open n
          (fun r : Fin n ↦ f r.1) hFD
        obtain ⟨j, hj⟩ := hspec.1
        rw [show f n = borelIndepSeq g hg_dense U hU_open n from rfl, borelIndepSeq_eq, hj]
        exact hg_mem j X
  · refine linearIndependent_of_forall_notMem_span_lt fun n ↦ ?_
    have hspec := borelIndepStep_spec_of_not_finiteDimensional hg_dense hU_open n
      (fun r : Fin n ↦ f r.1) hX_inf
    rw [show f n = borelIndepSeq g hg_dense U hU_open n from rfl, borelIndepSeq_eq]
    exact hspec.2.2

end BorelSelections

/-- Specialization to the space $\mathsf{SB}$ of closed subspaces of `C(ℕ → Bool, 𝕜)` over
`[RCLike 𝕜]`: there exists a sequence of Borel-measurable maps
`f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)` whose values are dense in every closed
subspace `X` and linearly independent whenever `X` is infinite-dimensional. -/
theorem exists_measurable_dense_linearIndependent_selections_cantor
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)] :
    ∃ f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜),
      (∀ i, Measurable (f i)) ∧
      (∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
        (X : Set C(ℕ → Bool, 𝕜)) = closure (Set.range fun i ↦ f i X)) ∧
      ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜), ¬ FiniteDimensional 𝕜 X →
        LinearIndependent 𝕜 (fun i ↦ f i X) := by
  have _ : SeparableSpace C(ℕ → Bool, 𝕜) := separableSpace_continuousMap_cantor 𝕜
  exact exists_measurable_dense_linearIndependent_selections

end Papers.arxiv_2508_21242
