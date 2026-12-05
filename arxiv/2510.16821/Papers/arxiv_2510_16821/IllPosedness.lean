module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Plato, Bernd Hofmann, "Sparse
   variational regularization with oversmoothing penalty term in the scale of sequence spaces
   *", arXiv:2510.16821, https://arxiv.org/abs/2510.16821, DOI:
   https://doi.org/10.1088/1361-6420/ae57d4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.LpScaleOperators
public import Papers.arxiv_2510_16821.Defs

/-!
# Ill-Posedness Classification, Model Scheme, and Scale Continuity

This module establishes Nashed's operator-theoretic classification of ill-posed linear equations in
Banach and Hilbert spaces, the sequence-space model scheme generating strictly singular non-compact
forward operators with two-sided conditional stability, and the norm, weak, and weak$^*$ continuity
properties across `ℓ_s(ℕ, ℝ)` (`1 ≤ s ≤ a`), proved under standard Lean axioms in
`namespace Papers.arxiv_2510_16821`:

1. **Nashed's trichotomy & Hilbert-space coincidence**: range characterization of strict
   singularity, non-strictly-singular dichotomy between well-posedness and type I ill-posedness,
   type II ill-posedness of strictly singular injective operators on infinite-dimensional Banach
   spaces, the mutually exclusive three-way classification, and the Hilbert-space equivalence with
   compactness.
2. **Sequence-space counterexample & `(U, V, W)` model scheme**: infinite-dimensionality of
   `ℓ_s(ℕ, ℝ)`, strict singularity, non-compactness, and type II ill-posedness of `ℓ_r ↪ ℓ_a`
   (`1 ≤ r < a`), the abstract triad `(U, V, W)`, forward/converse characterizations of
   `HasTwoSidedStability`, and the limiting well-posed case `r = a`.
3. **Norm, weak, and weak$^*$ continuity along `ℓ_s`**: uniqueness of scale extensions,
   norm-to-norm continuity with bound `K_s = d₂`, weak-to-weak continuity across `1 ≤ s ≤ a`, and
   weak$^*$-to-weak continuity on `ℓ_1` with predual `C₀(ℕ, ℝ)` when `1 ≤ r < a`.

## Source correspondence

* `arXiv:2510.16821` (`main.tex`):
  - `\label{eq:opeq}`, `\label{eq:twosided}`: `exists_hasTwoSidedStability_comp_inclusionCLM`,
    `comp_inclusionCLM_modelScheme`, `HasTwoSidedStability.illPosed_modelScheme`,
    `hasTwoSidedStability_self_wellPosed`.
  - `\label{lem:basics}`: `scaleOperator_unique_of_ge`, `continuous_scaleOperator`,
    `norm_scaleOperator_apply_le`, `exists_pos_norm_scaleOperator_le`,
    `continuous_weakSpace_scaleOperator`, `tendsto_toWeakSpace_scaleOperator`,
    `HasTwoSidedStability.tendsto_toWeakSpace`,
    `continuous_toWeakSpace_stabilityExtension_of_weakDual`,
    `tendsto_toWeakSpace_stabilityExtension_of_tendsto_weakStar`,
    `tendsto_toWeakSpace_scaleOperator_one_of_tendsto_weakStar`,
    `tendsto_toWeakSpace_scaleOperator_one_of_forall_c0`,
    `HasTwoSidedStability.tendsto_toWeakSpace_of_tendsto_weakStar`.
  - `\label{subsec:general}`, `\label{fig:FHV15}`:
    `isStrictlySingular_iff_range_no_closed_inf_subspace`,
    `isNashedWellPosed_or_typeI_of_not_isStrictlySingular`, `not_isNashedWellPosed_and_typeI`,
    `isNashedIllPosed_of_isStrictlySingular`, `isNashedIllPosedTypeII_of_isStrictlySingular`,
    `isNashedIllPosedTypeII_iff_isStrictlySingular`, `nashed_trichotomy_of_injective`,
    `nashed_trichotomy_exclusive`, `isNashedIllPosedTypeII_of_isCompactOperator`,
    `isNashedIllPosedTypeII_iff_isCompactOperator`, `not_module_finite_lp_ofReal`,
    `inclusionCLM_strictlySingular_nonCompact_typeII`.
  - `\label{subsec:scheme}`, `\label{eq:B}`:
    `not_isCompactOperator_comp_of_injective_of_isNashedWellPosed`, `modelScheme_triad`,
    `modelScheme_triad_of_equiv`, `comp_inclusionCLM_modelScheme`,
    `comp_inclusionCLM_modelScheme_of_equiv`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_16821

open Filter Set Topology SequenceSpace
open scoped ENNReal NNReal ZeroAtInfty lp

/-! ### 1. General Case Distinctions, Nashed's Trichotomy, and Hilbert-Space Coincidence -/

section NashedExclusivity
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Nashed well-posedness and Nashed ill-posedness are mutually exclusive. -/
theorem not_isNashedWellPosed_and_illPosed (T : X →L[𝕜] Y) :
    ¬ (IsNashedWellPosed T ∧ IsNashedIllPosed T) := fun ⟨hwp, hill⟩ ↦
  ((isNashedIllPosed_iff_not_isNashedWellPosed T).mp hill) hwp

/-- Nashed well-posedness and type I ill-posedness are mutually exclusive. -/
theorem not_isNashedWellPosed_and_typeI (T : X →L[𝕜] Y) :
    ¬ (IsNashedWellPosed T ∧ IsNashedIllPosedTypeI T) := fun ⟨hwp, hI⟩ ↦
  not_isNashedWellPosed_and_illPosed T ⟨hwp, hI.isNashedIllPosed⟩

/-- Nashed well-posedness and type II ill-posedness are mutually exclusive. -/
theorem not_isNashedWellPosed_and_typeII (T : X →L[𝕜] Y) :
    ¬ (IsNashedWellPosed T ∧ IsNashedIllPosedTypeII T) := fun ⟨hwp, hII⟩ ↦
  not_isNashedWellPosed_and_illPosed T ⟨hwp, hII.isNashedIllPosed⟩

end NashedExclusivity

section StrictlySingularClassification
variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pairwise mutual exclusivity of the three classification regimes (non-strictly-singular
well-posed, non-strictly-singular type I ill-posed, and strictly singular type II ill-posed). -/
theorem nashed_trichotomy_exclusive (T : X →L[𝕜] Y) :
    ¬ ((¬ T.IsStrictlySingular ∧ IsNashedWellPosed T) ∧
        (¬ T.IsStrictlySingular ∧ IsNashedIllPosedTypeI T)) ∧
      ¬ ((¬ T.IsStrictlySingular ∧ IsNashedWellPosed T) ∧
        (T.IsStrictlySingular ∧ IsNashedIllPosedTypeII T)) ∧
      ¬ ((¬ T.IsStrictlySingular ∧ IsNashedIllPosedTypeI T) ∧
        (T.IsStrictlySingular ∧ IsNashedIllPosedTypeII T)) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ not_isNashedWellPosed_and_typeI T ⟨h₁.2, h₂.2⟩,
    fun ⟨h₁, h₃⟩ ↦ h₁.1 h₃.1, fun ⟨h₂, h₃⟩ ↦ h₂.1 h₃.1⟩

section BanachClassification
variable [CompleteSpace X] [CompleteSpace Y]

/-- Between Banach spaces `X` and `Y`, an injective continuous linear operator `T : X →L[𝕜] Y` is
strictly singular if and only if `T.range` contains no closed infinite-dimensional subspace of `Y`.
-/
theorem isStrictlySingular_iff_range_no_closed_inf_subspace {T : X →L[𝕜] Y}
    (hT : Function.Injective T) :
    T.IsStrictlySingular ↔
      ¬ ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z := by
  rw [isStrictlySingular_iff_not_isClosed_range_and_injective]
  refine ⟨fun hSS ⟨Z, hZ_le, hZ_closed, hZ_inf⟩ ↦ ?_, fun hno M _ hM_inf ⟨hclosed, hinj⟩ ↦ ?_⟩
  · let M : Submodule 𝕜 X := Z.comap T.toLinearMap
    have hM_closed : IsClosed (M : Set X) := hZ_closed.preimage T.continuous
    have hrange : (T.comp M.subtypeL).range = Z := by
      ext y; refine ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hy ↦ ?_⟩
      obtain ⟨x, rfl⟩ := hZ_le hy; exact ⟨⟨x, hy⟩, rfl⟩
    have hinj : Function.Injective (T.comp M.subtypeL) := hT.comp Subtype.val_injective
    have hM_inf : ¬ Module.Finite 𝕜 M := fun hfin ↦
      hZ_inf (Module.Finite.equiv ((LinearEquiv.ofInjective (T.comp M.subtypeL).toLinearMap hinj)
        |>.trans (LinearEquiv.ofEq _ Z hrange)))
    exact hSS M hM_closed hM_inf ⟨hrange ▸ hZ_closed, hinj⟩
  · refine hno ⟨(T.comp M.subtypeL).range, fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨x, rfl⟩, hclosed, fun hfin ↦
      hM_inf (Module.Finite.equiv
        (LinearEquiv.ofInjective (T.comp M.subtypeL).toLinearMap hinj).symm)⟩

/-- Between Banach spaces `X` and `Y`, an injective non-strictly-singular continuous linear
operator `T : X →L[𝕜] Y` is either well-posed (with `X` continuously linearly equivalent to
`T.range`) or ill-posed of type I in the sense of Nashed. -/
theorem isNashedWellPosed_or_typeI_of_not_isStrictlySingular {T : X →L[𝕜] Y}
    (hT : Function.Injective T) (hnotSS : ¬ T.IsStrictlySingular) :
    (IsNashedWellPosed T ∧ Nonempty (X ≃L[𝕜] T.range)) ∨ IsNashedIllPosedTypeI T := by
  by_cases hwp : IsNashedWellPosed T
  · exact Or.inl ⟨hwp, ⟨T.equivRange hT ((isNashedWellPosed_iff_isClosed_range T).mp hwp)⟩⟩
  · have hill : IsNashedIllPosed T := (isNashedIllPosed_iff_not_isNashedWellPosed T).mpr hwp
    have hex : ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z := by
      by_contra hno
      exact hnotSS ((isStrictlySingular_iff_range_no_closed_inf_subspace hT).mpr hno)
    exact Or.inr ((isNashedIllPosedTypeI_def T).mpr ⟨hill, hex⟩)

/-- For an injective non-strictly-singular continuous linear operator between Banach spaces, Nashed
ill-posedness is equivalent to type I ill-posedness. -/
theorem isNashedIllPosedTypeI_iff_isNashedIllPosed_of_not_isStrictlySingular {T : X →L[𝕜] Y}
    (hT : Function.Injective T) (hnotSS : ¬ T.IsStrictlySingular) :
    IsNashedIllPosedTypeI T ↔ IsNashedIllPosed T := by
  refine ⟨IsNashedIllPosedTypeI.isNashedIllPosed, fun hill ↦ ?_⟩
  rcases isNashedWellPosed_or_typeI_of_not_isStrictlySingular hT hnotSS with ⟨hwp, -⟩ | hI
  · exact absurd ⟨hwp, hill⟩ (not_isNashedWellPosed_and_illPosed T)
  · exact hI

/-- Every injective strictly singular continuous linear operator from an infinite-dimensional
Banach space `X` into a Banach space `Y` has non-closed range (`IsNashedIllPosed`). -/
theorem isNashedIllPosed_of_isStrictlySingular {T : X →L[𝕜] Y}
    (hSS : T.IsStrictlySingular) (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    IsNashedIllPosed T := by
  rw [isNashedIllPosed_def]; intro hclosed
  have htop_inf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 X) := fun hfin ↦
    hX (Module.Finite.equiv Submodule.topEquiv)
  have hrange : (T.comp (⊤ : Submodule 𝕜 X).subtypeL).range = T.range := by ext y; simp
  exact (isStrictlySingular_iff_not_isClosed_range_and_injective T).mp hSS ⊤ (by simp) htop_inf
    ⟨hrange ▸ hclosed, hT.comp Subtype.val_injective⟩

/-- Every injective strictly singular continuous linear operator from an infinite-dimensional
Banach space `X` into a Banach space `Y` is ill-posed of type II in the sense of Nashed. -/
theorem isNashedIllPosedTypeII_of_isStrictlySingular {T : X →L[𝕜] Y}
    (hSS : T.IsStrictlySingular) (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    IsNashedIllPosedTypeII T :=
  (isNashedIllPosedTypeII_def T).mpr
    ⟨isNashedIllPosed_of_isStrictlySingular hSS hX hT,
      (isStrictlySingular_iff_range_no_closed_inf_subspace hT).mp hSS⟩

/-- For an injective continuous linear operator from an infinite-dimensional Banach space `X` into
a Banach space `Y`, Nashed type II ill-posedness is equivalent to strict singularity. -/
theorem isNashedIllPosedTypeII_iff_isStrictlySingular {T : X →L[𝕜] Y}
    (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    IsNashedIllPosedTypeII T ↔ T.IsStrictlySingular :=
  ⟨fun hII ↦ (isStrictlySingular_iff_range_no_closed_inf_subspace hT).mpr
      ((isNashedIllPosedTypeII_def T).mp hII).2,
    fun hSS ↦ isNashedIllPosedTypeII_of_isStrictlySingular hSS hX hT⟩

/-- Full Nashed trichotomy for an injective continuous linear operator `T : X →L[𝕜] Y` from an
infinite-dimensional Banach space `X` into a Banach space `Y`: either `T` is non-strictly-singular
and well-posed, or non-strictly-singular and type I ill-posed, or strictly singular and type II. -/
theorem nashed_trichotomy_of_injective {T : X →L[𝕜] Y}
    (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    (¬ T.IsStrictlySingular ∧ IsNashedWellPosed T) ∨
      (¬ T.IsStrictlySingular ∧ IsNashedIllPosedTypeI T) ∨
      (T.IsStrictlySingular ∧ IsNashedIllPosedTypeII T) := by
  by_cases hSS : T.IsStrictlySingular
  · exact Or.inr (Or.inr ⟨hSS, isNashedIllPosedTypeII_of_isStrictlySingular hSS hX hT⟩)
  · rcases isNashedWellPosed_or_typeI_of_not_isStrictlySingular hT hSS with ⟨hwp, -⟩ | hI
    · exact Or.inl ⟨hSS, hwp⟩
    · exact Or.inr (Or.inl ⟨hSS, hI⟩)

/-- Every injective compact continuous linear operator from an infinite-dimensional Banach space
`X` into a Banach space `Y` has non-closed range (`IsNashedIllPosed`). -/
theorem isNashedIllPosed_of_isCompactOperator {T : X →L[𝕜] Y}
    (hK : IsCompactOperator T) (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    IsNashedIllPosed T :=
  isNashedIllPosed_of_isStrictlySingular hK.isStrictlySingular hX hT

/-- Every injective compact continuous linear operator from an infinite-dimensional Banach space
`X` into a Banach space `Y` is ill-posed of type II in the sense of Nashed. -/
theorem isNashedIllPosedTypeII_of_isCompactOperator {T : X →L[𝕜] Y}
    (hK : IsCompactOperator T) (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) :
    IsNashedIllPosedTypeII T :=
  isNashedIllPosedTypeII_of_isStrictlySingular hK.isStrictlySingular hX hT

/-- Every injective compact continuous linear operator from an infinite-dimensional Banach space
`X` into a Banach space `Y` is both strictly singular and ill-posed of type II. -/
theorem isStrictlySingular_and_typeII_of_isCompactOperator {T : X →L[𝕜] Y}
    (hX : ¬ Module.Finite 𝕜 X) (hT : Function.Injective T) (hK : IsCompactOperator T) :
    T.IsStrictlySingular ∧ IsNashedIllPosedTypeII T :=
  ⟨hK.isStrictlySingular, isNashedIllPosedTypeII_of_isCompactOperator hK hX hT⟩

/-- Postcomposing a non-compact continuous linear operator `S : U →L[𝕜] X` with an injective
well-posed operator `B : X →L[𝕜] Y` between Banach spaces preserves non-compactness. -/
theorem not_isCompactOperator_comp_of_injective_of_isNashedWellPosed {U : Type*}
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] {S : U →L[𝕜] X} {B : X →L[𝕜] Y}
    (hB_inj : Function.Injective B) (hB_wp : IsNashedWellPosed B)
    (hS_nc : ¬ IsCompactOperator S) :
    ¬ IsCompactOperator (B.comp S) := by
  intro hcomp
  have hB_closed : IsClosed (Set.range B) := (isNashedWellPosed_iff_isClosed_range B).mp hB_wp
  let e : X ≃L[𝕜] B.range := B.equivRange hB_inj hB_closed
  have hmem : ∀ u : U, (B.comp S) u ∈ B.range := fun u ↦ ⟨S u, rfl⟩
  have hcod := hcomp.codRestrict hmem ((isNashedWellPosed_def B).mp hB_wp)
  have hS_eq : ((e.symm : B.range →L[𝕜] X) ∘ Set.codRestrict (B.comp S) B.range hmem) = ⇑S := by
    ext u; exact B.equivRange_symm_apply hB_inj hB_closed (S u)
  exact hS_nc (hS_eq ▸ hcod.clm_comp (e.symm : B.range →L[𝕜] X))

end BanachClassification
end StrictlySingularClassification

section HilbertClassification
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Between Hilbert spaces, an injective continuous linear operator on an infinite-dimensional
domain `H₁` is ill-posed of type II in the sense of Nashed if and only if it is compact. -/
theorem isNashedIllPosedTypeII_iff_isCompactOperator {T : H₁ →L[𝕜] H₂}
    (hH₁ : ¬ Module.Finite 𝕜 H₁) (hT : Function.Injective T) :
    IsNashedIllPosedTypeII T ↔ IsCompactOperator T :=
  (isNashedIllPosedTypeII_iff_isStrictlySingular hH₁ hT).trans
    T.isStrictlySingular_iff_isCompactOperator

/-- Between Hilbert spaces with `H₁` infinite-dimensional and `T : H₁ →L[𝕜] H₂` injective, both
strict singularity and Nashed type II ill-posedness are equivalent to compactness of `T`. -/
theorem hilbert_isStrictlySingular_and_typeII_iff_isCompactOperator {T : H₁ →L[𝕜] H₂}
    (hH₁ : ¬ Module.Finite 𝕜 H₁) (hT : Function.Injective T) :
    (T.IsStrictlySingular ↔ IsCompactOperator T) ∧
      (IsNashedIllPosedTypeII T ↔ IsCompactOperator T) :=
  ⟨T.isStrictlySingular_iff_isCompactOperator,
    isNashedIllPosedTypeII_iff_isCompactOperator hH₁ hT⟩

/-- No continuous linear operator between Hilbert spaces can be simultaneously strictly singular
and non-compact. -/
theorem not_isStrictlySingular_and_not_isCompactOperator_hilbert (T : H₁ →L[𝕜] H₂) :
    ¬ (T.IsStrictlySingular ∧ ¬ IsCompactOperator T) :=
  fun ⟨hSS, hnc⟩ ↦ hnc (T.isStrictlySingular_iff_isCompactOperator.mp hSS)

end HilbertClassification

/-! ### 2. Sequence-Embedding Counterexample, `(U, V, W)` Model Scheme, and Conditional Stability -/

/-- Scoped `Fact (1 ≤ ENNReal.ofReal 1)` instance for Banach `ℓ_1(ℕ, ℝ)` spaces. -/
scoped instance instFactOneLeOfRealOne : Fact (1 ≤ ENNReal.ofReal 1) := fact_one_le_ofReal le_rfl

section InfiniteDimensionalLp

/-- For every exponent `p : ℝ≥0∞`, `lp (fun _ : ℕ ↦ ℝ) p` is infinite-dimensional over `ℝ`. -/
theorem not_module_finite_lp (p : ℝ≥0∞) : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  intro hfin
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single p n (1 : ℝ)) := by
    rw [linearIndependent_iff']; intro s c hsum i hi
    have heval : (∑ n ∈ s, c n • lp.single p n (1 : ℝ)) i = 0 := by rw [hsum]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [lp.single_apply, Pi.single_eq_of_ne hji.symm]) (fun hi' ↦ absurd hi hi')] at heval
    simpa using heval
  exact Infinite.not_finite hli.finite

/-- For every `s : ℝ`, `ℓ^(ENNReal.ofReal s)(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_module_finite_lp_ofReal (s : ℝ) : ¬ Module.Finite ℝ ℓ^(ENNReal.ofReal s)(ℕ, ℝ) :=
  not_module_finite_lp (ENNReal.ofReal s)

/-- For `1 ≤ r < a`, the canonical embedding `ℓ_r(ℕ, ℝ) →L[ℝ] ℓ_a(ℕ, ℝ)` is ill-posed of type II. -/
theorem isNashedIllPosedTypeII_inclusionCLM {r a : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)] :
    IsNashedIllPosedTypeII
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le)) := by
  have ha_pos : 0 < a := (zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)).trans hra
  exact isNashedIllPosedTypeII_of_isStrictlySingular
    (lp.isStrictlySingular_scaleInclusionCLM ((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hra)
      ENNReal.ofReal_ne_top)
    (not_module_finite_lp_ofReal r)
    (lp.scaleInclusionCLM_injective (ENNReal.ofReal_le_ofReal hra.le))

/-- Banach-space counterexample separating strict singularity from compactness: for `1 ≤ r < a`,
`ℓ_r(ℕ, ℝ) →L[ℝ] ℓ_a(ℕ, ℝ)` is injective, strictly singular, non-compact, and type II ill-posed. -/
theorem inclusionCLM_strictlySingular_nonCompact_typeII {r a : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)] :
    Function.Injective
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le)) ∧
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ)
        (ENNReal.ofReal_le_ofReal hra.le)).IsStrictlySingular ∧
      ¬ IsCompactOperator
          (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le)) ∧
      IsNashedIllPosedTypeII
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le)) := by
  have ha_pos : 0 < a := (zero_lt_one.trans_le (one_le_of_fact_one_le_ofReal r)).trans hra
  exact ⟨lp.scaleInclusionCLM_injective (ENNReal.ofReal_le_ofReal hra.le),
    lp.isStrictlySingular_scaleInclusionCLM ((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hra)
      ENNReal.ofReal_ne_top,
    lp.not_isCompactOperator_scaleInclusionCLM
      (ENNReal.ofReal_le_ofReal hra.le) ENNReal.ofReal_ne_top,
    isNashedIllPosedTypeII_inclusionCLM hra⟩

end InfiniteDimensionalLp

section AbstractModelScheme
variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Abstract Banach-space model scheme on `(U, V, W)`: if `U` is infinite-dimensional,
`S : U →L[ℝ] W` is injective, non-compact, and strictly singular, and `B : W →L[ℝ] V` is injective
and well-posed, then `B` is continuously invertible onto `B.range` while `A := B.comp S` is
injective, non-compact, strictly singular, and ill-posed of type II. -/
theorem modelScheme_triad (hU : ¬ Module.Finite ℝ U)
    {S : U →L[ℝ] W} (hS_inj : Function.Injective S) (hS_nc : ¬ IsCompactOperator S)
    (hS_ss : S.IsStrictlySingular)
    {B : W →L[ℝ] V} (hB_inj : Function.Injective B) (hB_wp : IsNashedWellPosed B) :
    (IsNashedWellPosed B ∧ Nonempty (W ≃L[ℝ] B.range)) ∧
      Function.Injective (B.comp S) ∧ ¬ IsCompactOperator (B.comp S) ∧
      (B.comp S).IsStrictlySingular ∧ IsNashedIllPosedTypeII (B.comp S) := by
  have hA_inj : Function.Injective (B.comp S) := hB_inj.comp hS_inj
  have hA_ss : (B.comp S).IsStrictlySingular := hS_ss.clm_comp B
  exact ⟨⟨hB_wp, ⟨B.equivRange hB_inj ((isNashedWellPosed_iff_isClosed_range B).mp hB_wp)⟩⟩,
    hA_inj, not_isCompactOperator_comp_of_injective_of_isNashedWellPosed hB_inj hB_wp hS_nc,
    hA_ss, isNashedIllPosedTypeII_of_isStrictlySingular hA_ss hU hA_inj⟩

/-- Specialization of `modelScheme_triad` when `B : W ≃L[ℝ] V` is a continuous linear equivalence.
-/
theorem modelScheme_triad_of_equiv (hU : ¬ Module.Finite ℝ U)
    {S : U →L[ℝ] W} (hS_inj : Function.Injective S) (hS_nc : ¬ IsCompactOperator S)
    (hS_ss : S.IsStrictlySingular) (B : W ≃L[ℝ] V) :
    (IsNashedWellPosed (B : W →L[ℝ] V) ∧ Nonempty (W ≃L[ℝ] (B : W →L[ℝ] V).range)) ∧
      Function.Injective ((B : W →L[ℝ] V).comp S) ∧
      ¬ IsCompactOperator ((B : W →L[ℝ] V).comp S) ∧
      ((B : W →L[ℝ] V).comp S).IsStrictlySingular ∧
      IsNashedIllPosedTypeII ((B : W →L[ℝ] V).comp S) := by
  have hB_wp : IsNashedWellPosed (B : W →L[ℝ] V) := by
    rw [isNashedWellPosed_iff_isClosed_range]
    change IsClosed (Set.range ⇑B)
    exact B.surjective.range_eq.symm ▸ isClosed_univ
  exact modelScheme_triad hU hS_inj hS_nc hS_ss B.injective hB_wp

end AbstractModelScheme

section SequenceModelScheme
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Any injective well-posed operator `B : ℓ_a(ℕ, ℝ) →L[ℝ] V` (`1 ≤ r ≤ a`) induces two-sided
conditional stability `HasTwoSidedStability hra d₁ d₂` on `B ∘ lp.scaleInclusionCLM`. -/
theorem exists_hasTwoSidedStability_comp_inclusionCLM {r a : ℝ} (hra : r ≤ a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {B : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V}
    (hB_inj : Function.Injective B) (hB_wp : IsNashedWellPosed B) :
    ∃ d₁ d₂ : ℝ, HasTwoSidedStability hra d₁ d₂
      (B.comp (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra))) := by
  have hB_closed : IsClosed (Set.range B) := (isNashedWellPosed_iff_isClosed_range B).mp hB_wp
  let invCLM : B.range →L[ℝ] ℓ^(ENNReal.ofReal a)(ℕ, ℝ) :=
    (B.equivRange hB_inj hB_closed).symm.toContinuousLinearMap
  let C : ℝ := max ‖invCLM‖ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C⁻¹, max ‖B‖ C⁻¹, (hasTwoSidedStability_def hra C⁻¹ (max ‖B‖ C⁻¹) _).mpr
    ⟨inv_pos.mpr hC_pos, le_max_right _ _, fun u ↦ ?_⟩⟩
  let w : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) := lp.inclusion (ENNReal.ofReal_le_ofReal hra) u
  rw [ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply]
  refine ⟨?_, (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))⟩
  have hw_eq : invCLM ⟨B w, ⟨w, rfl⟩⟩ = w := B.equivRange_symm_apply hB_inj hB_closed w
  have hw_le : ‖w‖ ≤ C * ‖B w‖ := by
    calc ‖w‖ = ‖invCLM ⟨B w, ⟨w, rfl⟩⟩‖ := by rw [hw_eq]
      _ ≤ ‖invCLM‖ * ‖(⟨B w, ⟨w, rfl⟩⟩ : B.range)‖ := invCLM.le_opNorm ⟨B w, ⟨w, rfl⟩⟩
      _ ≤ C * ‖B w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (B w))
  exact (mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hC_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hC_pos.ne' ‖B w‖)

/-- Sequence-space instantiation of the model scheme (`1 ≤ r < a`): for any injective well-posed
`B : ℓ_a(ℕ, ℝ) →L[ℝ] V`, `A := B ∘ lp.scaleInclusionCLM` satisfies two-sided conditional stability
and is injective, non-compact, strictly singular, and ill-posed of type II. -/
theorem comp_inclusionCLM_modelScheme {r a : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {B : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V}
    (hB_inj : Function.Injective B) (hB_wp : IsNashedWellPosed B) :
    let A := B.comp (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le))
    (∃ d₁ d₂ : ℝ, HasTwoSidedStability hra.le d₁ d₂ A) ∧
      Function.Injective A ∧ ¬ IsCompactOperator A ∧
      A.IsStrictlySingular ∧ IsNashedIllPosedTypeII A := by
  obtain ⟨hE_inj, hE_ss, hE_nc, -⟩ := inclusionCLM_strictlySingular_nonCompact_typeII hra
  obtain ⟨-, hA_inj, hA_nc, hA_ss, hA_II⟩ :=
    modelScheme_triad (not_module_finite_lp_ofReal r) hE_inj hE_nc hE_ss hB_inj hB_wp
  exact ⟨exists_hasTwoSidedStability_comp_inclusionCLM hra.le hB_inj hB_wp,
    hA_inj, hA_nc, hA_ss, hA_II⟩

/-- Specialization of `comp_inclusionCLM_modelScheme` when `B : ℓ_a(ℕ, ℝ) ≃L[ℝ] V` (`1 ≤ r < a`). -/
theorem comp_inclusionCLM_modelScheme_of_equiv {r a : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    (B : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) ≃L[ℝ] V) :
    let A := (B : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V).comp
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra.le))
    (∃ d₁ d₂ : ℝ, HasTwoSidedStability hra.le d₁ d₂ A) ∧
      Function.Injective A ∧ ¬ IsCompactOperator A ∧
      A.IsStrictlySingular ∧ IsNashedIllPosedTypeII A := by
  have hB_wp : IsNashedWellPosed (B : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V) := by
    rw [isNashedWellPosed_iff_isClosed_range]
    change IsClosed (Set.range ⇑B)
    exact B.surjective.range_eq.symm ▸ isClosed_univ
  exact comp_inclusionCLM_modelScheme hra B.injective hB_wp

/-- Converse conditional-stability classification (`1 ≤ r < a`): non-compactness of `A`. -/
theorem HasTwoSidedStability.not_isCompactOperator {r a d₁ d₂ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) : ¬ IsCompactOperator A := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra.le)⟩
  rw [← stabilityExtension_comp_inclusionCLM hra.le hA]
  exact (comp_inclusionCLM_modelScheme hra (stabilityExtension_injective hra.le hA)
    (isNashedWellPosed_stabilityExtension hra.le hA)).2.2.1

/-- Converse conditional-stability classification (`1 ≤ r < a`): strict singularity of `A`. -/
theorem HasTwoSidedStability.isStrictlySingular {r a d₁ d₂ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) : A.IsStrictlySingular := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra.le)⟩
  rw [← stabilityExtension_comp_inclusionCLM hra.le hA]
  exact (comp_inclusionCLM_modelScheme hra (stabilityExtension_injective hra.le hA)
    (isNashedWellPosed_stabilityExtension hra.le hA)).2.2.2.1

/-- Converse conditional-stability classification (`1 ≤ r < a`): non-closed range of `A`. -/
theorem HasTwoSidedStability.isNashedIllPosed {r a d₁ d₂ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) : IsNashedIllPosed A :=
  isNashedIllPosed_of_isStrictlySingular (hA.isStrictlySingular hra)
    (not_module_finite_lp_ofReal r) (hA.injective hra.le)

/-- Converse conditional-stability classification (`1 ≤ r < a`): type II ill-posedness of `A`. -/
theorem HasTwoSidedStability.isNashedIllPosedTypeII {r a d₁ d₂ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) : IsNashedIllPosedTypeII A :=
  isNashedIllPosedTypeII_of_isStrictlySingular (hA.isStrictlySingular hra)
    (not_module_finite_lp_ofReal r) (hA.injective hra.le)

/-- Full converse summary (`1 ≤ r < a`): every `A : ℓ_r(ℕ, ℝ) →L[ℝ] V` satisfying
`HasTwoSidedStability hra.le d₁ d₂ A` is injective, non-compact, strictly singular, and type II. -/
theorem HasTwoSidedStability.illPosed_modelScheme {r a d₁ d₂ : ℝ} (hra : r < a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) :
    Function.Injective A ∧ ¬ IsCompactOperator A ∧
      A.IsStrictlySingular ∧ IsNashedIllPosedTypeII A :=
  ⟨hA.injective hra.le, hA.not_isCompactOperator hra,
    hA.isStrictlySingular hra, hA.isNashedIllPosedTypeII hra⟩

/-- In the limiting regime `r = a`, `HasTwoSidedStability` yields Nashed well-posedness of `A`. -/
theorem HasTwoSidedStability.isNashedWellPosed_self {r d₁ d₂ : ℝ} (hrr : r ≤ r)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hrr d₁ d₂ A) : IsNashedWellPosed A := by
  rw [← stabilityExtension_self hrr hA]
  exact isNashedWellPosed_stabilityExtension hrr hA

/-- Limiting well-posed case `r = a`: `stabilityExtension (le_refl r) hA = A` with closed range. -/
theorem hasTwoSidedStability_self_wellPosed (r : ℝ) {d₁ d₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability (le_refl r) d₁ d₂ A) :
    stabilityExtension (le_refl r) hA = A ∧
      IsNashedWellPosed A ∧ IsClosed (A.range : Set V) :=
  ⟨stabilityExtension_self (le_refl r) hA, hA.isNashedWellPosed_self (le_refl r),
    (isNashedWellPosed_def A).mp (hA.isNashedWellPosed_self (le_refl r))⟩

end SequenceModelScheme

/-! ### 3. Norm, Weak, and Weak$^*$ Continuity Across the `ℓ_s` Scale -/

section ScaleContinuity
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

section NormAndWeakContinuity
variable {r a s : ℝ} (hra : r ≤ a) (hsa : s ≤ a)
  [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)] [Fact (1 ≤ ENNReal.ofReal s)]
  {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A)

/-- For `r ≤ s ≤ a`, `scaleOperator hra hsa hA` is the unique continuous linear operator on
`ℓ_s(ℕ, ℝ)` extending `A` along `lp.inclusion`. -/
theorem scaleOperator_unique_of_ge (hrs : r ≤ s) {B' : ℓ^(ENNReal.ofReal s)(ℕ, ℝ) →L[ℝ] V}
    (hB' : ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      B' (lp.inclusion (ENNReal.ofReal_le_ofReal hrs) u) = A u) :
    B' = scaleOperator hra hsa hA := by
  ext w
  refine (lp.denseRange_inclusion ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hrs)).induction_on
    w (isClosed_eq B'.continuous (scaleOperator hra hsa hA).continuous) fun u ↦ ?_
  rw [hB' u, scaleOperator_apply, lp.inclusion_inclusion, stabilityExtension_inclusion]

/-- Norm-to-norm continuity of `scaleOperator hra hsa hA` from `ℓ_s(ℕ, ℝ)` into `V` (`1 ≤ s ≤ a`).
-/
theorem continuous_scaleOperator : Continuous (scaleOperator hra hsa hA) :=
  (scaleOperator hra hsa hA).continuous

/-- Explicit norm-to-norm bound `‖scaleOperator hra hsa hA u‖ ≤ d₂ * ‖u‖` (`1 ≤ s ≤ a`). -/
theorem norm_scaleOperator_apply_le (u : ℓ^(ENNReal.ofReal s)(ℕ, ℝ)) :
    ‖scaleOperator hra hsa hA u‖ ≤ d₂ * ‖u‖ :=
  ((scaleOperator hra hsa hA).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_scaleOperator_le hra hsa hA) (norm_nonneg u))

/-- Existence of `K > 0` with `‖scaleOperator hra hsa hA u‖ ≤ K * ‖u‖` on `ℓ_s(ℕ, ℝ)`. -/
theorem exists_pos_norm_scaleOperator_le :
    ∃ K > 0, ∀ u : ℓ^(ENNReal.ofReal s)(ℕ, ℝ), ‖scaleOperator hra hsa hA u‖ ≤ K * ‖u‖ :=
  ⟨d₂, hA.d2_pos hra, norm_scaleOperator_apply_le hra hsa hA⟩

/-- Weak-to-weak continuity of `scaleOperator hra hsa hA` between `WeakSpace ℝ` carriers. -/
theorem continuous_weakSpace_scaleOperator :
    Continuous (WeakSpace.map (scaleOperator hra hsa hA)) :=
  (WeakSpace.map (scaleOperator hra hsa hA)).continuous

/-- Sequential weak-to-weak continuity of `scaleOperator hra hsa hA` (`1 ≤ s ≤ a`). -/
theorem tendsto_toWeakSpace_scaleOperator
    {u : ℕ → ℓ^(ENNReal.ofReal s)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal s)(ℕ, ℝ)}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal s)(ℕ, ℝ) (u n))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal s)(ℕ, ℝ) u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (scaleOperator hra hsa hA (u n)))
      atTop (𝓝 (toWeakSpace ℝ V (scaleOperator hra hsa hA u₀))) :=
  ((WeakSpace.map (scaleOperator hra hsa hA)).continuous.tendsto _).comp hu

end NormAndWeakContinuity

/-- Sequential weak-to-weak continuity of `A : ℓ_r(ℕ, ℝ) →L[ℝ] V` itself (`s = r`). -/
theorem HasTwoSidedStability.tendsto_toWeakSpace {r a d₁ d₂ : ℝ} (hra : r ≤ a)
    [Fact (1 ≤ ENNReal.ofReal r)] {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra d₁ d₂ A)
    {u : ℕ → ℓ^(ENNReal.ofReal r)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ) (u n))
      atTop (𝓝 (toWeakSpace ℝ ℓ^(ENNReal.ofReal r)(ℕ, ℝ) u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (A (u n))) atTop (𝓝 (toWeakSpace ℝ V (A u₀))) := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra)⟩
  simpa only [scaleOperator_self hra hra hA] using
    tendsto_toWeakSpace_scaleOperator hra hra hA hu

private lemma one_lt_ofReal_of_lt {r a : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hra : r < a) :
    1 < ENNReal.ofReal a := by
  have ha1 : 1 < a := (one_le_of_fact_one_le_ofReal r).trans_lt hra
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha1)).mpr ha1

section WeakStarContinuity
variable {r a d₁ d₂ : ℝ} (hra : r < a)
  [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
  {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)

/-- Weak$^*$-to-weak continuity on `lp (fun _ : ℕ ↦ ℝ) 1` with predual `C₀(ℕ, ℝ)` (`1 ≤ r < a`). -/
theorem continuous_toWeakSpace_stabilityExtension_of_weakDual :
    Continuous fun f : WeakDual ℝ C₀(ℕ, ℝ) ↦
      toWeakSpace ℝ V (((stabilityExtension hra.le hA).comp
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out))
        ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (WeakDual.toStrongDual f))) :=
  (WeakSpace.map (stabilityExtension hra.le hA)).continuous.comp
    (lp.continuous_toWeakSpace_scaleInclusionCLM_of_weakDual (one_lt_ofReal_of_lt hra)
      ENNReal.ofReal_ne_top)

/-- Sequential weak$^*$-to-weak continuity on `lp (fun _ : ℕ ↦ ℝ) 1` (`1 ≤ r < a`). -/
theorem tendsto_toWeakSpace_stabilityExtension_of_tendsto_weakStar
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1} {u₀ : lp (fun _ : ℕ ↦ ℝ) 1}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ (u n)))
      atTop (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ u₀)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (((stabilityExtension hra.le hA).comp
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out)) (u n))) atTop
      (𝓝 (toWeakSpace ℝ V (((stabilityExtension hra.le hA).comp
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out)) u₀))) :=
  ((WeakSpace.map (stabilityExtension hra.le hA)).continuous.tendsto _).comp
    (lp.tendsto_toWeakSpace_scaleInclusionCLM_of_tendsto_weakStar (one_lt_ofReal_of_lt hra)
      ENNReal.ofReal_ne_top hu)

/-- Pointwise `C₀(ℕ, ℝ)` form of sequential weak$^*$-to-weak continuity on `lp (fun _ : ℕ ↦ ℝ) 1`.
-/
theorem tendsto_toWeakSpace_stabilityExtension_of_forall_c0
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1} {u₀ : lp (fun _ : ℕ ↦ ℝ) 1}
    (hu : ∀ w : C₀(ℕ, ℝ), Tendsto (fun n ↦ ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ (u n) w)
      atTop (𝓝 (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ u₀ w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (((stabilityExtension hra.le hA).comp
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out)) (u n))) atTop
      (𝓝 (toWeakSpace ℝ V (((stabilityExtension hra.le hA).comp
        (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out)) u₀))) :=
  tendsto_toWeakSpace_stabilityExtension_of_tendsto_weakStar hra hA
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mpr hu)

section ScaleOperatorOne
variable (h1a : (1 : ℝ) ≤ a)

/-- Weak$^*$-to-weak continuity of `scaleOperator hra.le h1a hA` on `ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)`. -/
theorem continuous_toWeakSpace_scaleOperator_one_of_weakDual :
    Continuous fun f : WeakDual ℝ C₀(ℕ, ℝ) ↦
      toWeakSpace ℝ V (scaleOperator hra.le h1a hA (lp.inclusion ENNReal.ofReal_one.symm.le
        ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (WeakDual.toStrongDual f)))) := by
  refine (continuous_toWeakSpace_stabilityExtension_of_weakDual hra hA).congr fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply, scaleOperator_apply,
    lp.inclusion_inclusion]

/-- Sequential weak$^*$-to-weak continuity of `scaleOperator` on `ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)`. -/
theorem tendsto_toWeakSpace_scaleOperator_one_of_tendsto_weakStar
    {u : ℕ → ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual
        (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ (lp.inclusion ENNReal.ofReal_one.le (u n)))) atTop
      (𝓝 (StrongDual.toWeakDual
        (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ (lp.inclusion ENNReal.ofReal_one.le u₀))))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (scaleOperator hra.le h1a hA (u n)))
      atTop (𝓝 (toWeakSpace ℝ V (scaleOperator hra.le h1a hA u₀))) := by
  have hlim := tendsto_toWeakSpace_stabilityExtension_of_tendsto_weakStar hra hA hu
  have heq : ∀ v : ℓ^(ENNReal.ofReal 1)(ℕ, ℝ),
      ((stabilityExtension hra.le hA).comp (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out))
        (lp.inclusion ENNReal.ofReal_one.le v) = scaleOperator hra.le h1a hA v := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply, scaleOperator_apply,
      lp.inclusion_inclusion]
  simpa only [heq] using hlim

/-- Pointwise `C₀(ℕ, ℝ)` sequential weak$^*$-to-weak continuity of `scaleOperator` at `s = 1`. -/
theorem tendsto_toWeakSpace_scaleOperator_one_of_forall_c0
    {u : ℕ → ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal 1)(ℕ, ℝ)}
    (hu : ∀ w : C₀(ℕ, ℝ),
      Tendsto (fun n ↦ ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion ENNReal.ofReal_one.le (u n)) w)
        atTop (𝓝 (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion ENNReal.ofReal_one.le u₀) w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (scaleOperator hra.le h1a hA (u n)))
      atTop (𝓝 (toWeakSpace ℝ V (scaleOperator hra.le h1a hA u₀))) :=
  tendsto_toWeakSpace_scaleOperator_one_of_tendsto_weakStar hra hA h1a
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mpr hu)

end ScaleOperatorOne
end WeakStarContinuity

/-- Direct weak$^*$-to-weak continuity of `A` in the non-reflexive boundary regime `r = 1 < a`. -/
theorem HasTwoSidedStability.tendsto_toWeakSpace_of_tendsto_weakStar
    {r a d₁ d₂ : ℝ} (hr1 : r = 1) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    {u : ℕ → ℓ^(ENNReal.ofReal r)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
        (lp.inclusion (by simp [hr1] : ENNReal.ofReal r ≤ 1) (u n)))) atTop
      (𝓝 (StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
        (lp.inclusion (by simp [hr1] : ENNReal.ofReal r ≤ 1) u₀))))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (A (u n))) atTop (𝓝 (toWeakSpace ℝ V (A u₀))) := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra.le)⟩
  have hlim := tendsto_toWeakSpace_stabilityExtension_of_tendsto_weakStar hra hA hu
  have heq : ∀ v : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      ((stabilityExtension hra.le hA).comp (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) Fact.out))
        (lp.inclusion (by simp [hr1] : ENNReal.ofReal r ≤ 1) v) = A v := fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply, lp.inclusion_inclusion,
      stabilityExtension_inclusion]
  simpa only [heq] using hlim

/-- Pointwise `C₀(ℕ, ℝ)` form of direct weak$^*$-to-weak continuity of `A` when `r = 1 < a`. -/
theorem HasTwoSidedStability.tendsto_toWeakSpace_of_forall_c0
    {r a d₁ d₂ : ℝ} (hr1 : r = 1) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra.le d₁ d₂ A)
    {u : ℕ → ℓ^(ENNReal.ofReal r)(ℕ, ℝ)} {u₀ : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)}
    (hu : ∀ w : C₀(ℕ, ℝ),
      Tendsto (fun n ↦ ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion (by simp [hr1] : ENNReal.ofReal r ≤ 1) (u n)) w)
        atTop (𝓝 (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
          (lp.inclusion (by simp [hr1] : ENNReal.ofReal r ≤ 1) u₀) w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ V (A (u n))) atTop (𝓝 (toWeakSpace ℝ V (A u₀))) :=
  hA.tendsto_toWeakSpace_of_tendsto_weakStar hr1 hra
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mpr hu)

end ScaleContinuity

end Papers.arxiv_2510_16821
