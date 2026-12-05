module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.J1J2Characterization
public import Papers.arxiv_2502_09784.MetricEmbeddings

/-!
# Equivalence of Parameterized and Berg Jordan Curves (`arXiv:2502.09784v1`)

This module formalizes the unit circular path, composition and circle lifting, and the explicit
carrier-preserving bijection $\Phi \leftrightarrow \Psi$ between parameterized Jordan curves on
$[0, 2\pi]$ and Berg-style circle embeddings from Section 3 of Douglas S. Bridges, *On the
Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on
canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

- **Unit circular path**:
  `unitCircularPath`, `unitCircularPath_def`, `unitCircularPath_zero`,
  `unitCircularPath_two_pi`, `norm_unitCircularPath`, `unitCircularPath_mem_sphere`,
  `isSmoothPath_unitCircularPath`, `image_unitCircularPath_Ico`, `image_unitCircularPath_Icc`,
  `closure_image_unitCircularPath_Icc`, `dense_val_preimage_image_unitCircularPath_Icc`,
  `isParamJordanCurve_unitCircularPath`, `pathCarrier_unitCircularPath`.
- **Composition and circle lifting**:
  `IsParamJordanCurve.comp_of_uniformContinuousOn_invFunOn`,
  `IsBergJordanCurve.comp_unitCircularPath`, `isParamJordanCurve_comp_unitCircularPath`,
  `jordanToCircleMap`, `jordanToCircleMap_def`, `jordanToCircleMap_one`,
  `jordanToCircleMap_apply_of_ne_one`, `jordanToCircleMap_unitCircularPath`,
  `IsParamJordanCurve.jordanToCircleMap_comp_unitCircularPath`,
  `IsParamJordanCurve.isBergJordanCurve_jordanToCircleMap`,
  `IsParamJordanCurve.jordanToCircleMap_on_image_unitCircularPath`,
  `eqOn_sphere_jordanToCircleMap_of_eq_endpoints`.
- **Bijection $\Phi \leftrightarrow \Psi$**:
  `ParamJordanCurveOnTwoPi`, `BergCircleEmbedding`,
  `BergCircleEmbedding.isBergJordanCurve_extend`, `paramJordanEquivBerg`,
  `paramJordanEquivBerg_apply`, `paramJordanEquivBerg_symm_apply`, `range_paramJordanEquivBerg`,
  `pathCarrier_paramJordanEquivBerg_symm`, `range_paramJordanEquivBerg_eq_range`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 3:
  - Unit circular path and Lemma `\label{nov18l2}` (lines 890–957): `unitCircularPath`,
    `image_unitCircularPath_Icc`, `closure_image_unitCircularPath_Icc`,
    `dense_val_preimage_image_unitCircularPath_Icc`.
  - Proposition `\label{dec21p1}` (lines 959–976): `isParamJordanCurve_unitCircularPath`,
    `pathCarrier_unitCircularPath`.
  - Proposition `\label{dec21p2}` (lines 1045–1074):
    `IsParamJordanCurve.comp_of_uniformContinuousOn_invFunOn`.
  - Corollary `\label{nov26p1}` (lines 1085–1090): `IsBergJordanCurve.comp_unitCircularPath`,
    `isParamJordanCurve_comp_unitCircularPath`.
  - Theorem `\label{nov18t1}` (lines 1102–1208): `jordanToCircleMap`,
    `IsParamJordanCurve.jordanToCircleMap_comp_unitCircularPath`,
    `IsParamJordanCurve.isBergJordanCurve_jordanToCircleMap`,
    `IsParamJordanCurve.jordanToCircleMap_on_image_unitCircularPath`,
    `eqOn_sphere_jordanToCircleMap_of_eq_endpoints`.
  - Bijection $\Phi \leftrightarrow \Psi$ (lines 1216–1248): `ParamJordanCurveOnTwoPi`,
    `BergCircleEmbedding`, `paramJordanEquivBerg`, `range_paramJordanEquivBerg`,
    `pathCarrier_paramJordanEquivBerg_symm`, `range_paramJordanEquivBerg_eq_range`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Complex Filter Metric Set Topology

/-! ### 1. Unit circular path -/

section UnitCircularPath

/-- The unit circular path $\upsilon(\theta) = \exp(i\theta)$ traversing the unit circle on
$[0, 2\pi]$. -/
def unitCircularPath (θ : ℝ) : ℂ :=
  exp (θ * I)

/-- Definitional unfolding of `unitCircularPath`. -/
theorem unitCircularPath_def (θ : ℝ) : unitCircularPath θ = exp (θ * I) := by rfl

/-- Evaluation of `unitCircularPath` at `0`. -/
@[simp, grind =]
theorem unitCircularPath_zero : unitCircularPath 0 = 1 := by
  rw [unitCircularPath_def]
  simp

/-- Evaluation of `unitCircularPath` at `2 * Real.pi`. -/
@[simp, grind =]
theorem unitCircularPath_two_pi : unitCircularPath (2 * Real.pi) = 1 := by
  rw [unitCircularPath_def]
  simp [exp_two_pi_mul_I]

/-- Every value of `unitCircularPath` has unit norm. -/
@[simp]
theorem norm_unitCircularPath (θ : ℝ) : ‖unitCircularPath θ‖ = 1 :=
  norm_exp_ofReal_mul_I θ

/-- Every value of `unitCircularPath` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem unitCircularPath_mem_sphere (θ : ℝ) : unitCircularPath θ ∈ Metric.sphere (0 : ℂ) 1 := by
  simp

/-- `unitCircularPath` is a smooth path on $[0, 2\pi]$. -/
theorem isSmoothPath_unitCircularPath : IsSmoothPath unitCircularPath 0 (2 * Real.pi) :=
  isParamJordanCurve_exp_mul_I.2

/-- The image of $[0, 2\pi)$ under `unitCircularPath` is the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem image_unitCircularPath_Ico :
    unitCircularPath '' Ico 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ unitCircularPath_mem_sphere θ) fun z hz ↦ ?_
  by_cases hz1 : z = 1
  · exact ⟨0, left_mem_Ico.mpr Real.two_pi_pos, by simp [hz1]⟩
  · obtain ⟨θ, ⟨hθ, hθz⟩, -⟩ := existsUnique_mem_Ioo_two_pi_exp_mul_I hz hz1
    exact ⟨θ, Ioo_subset_Ico_self hθ, hθz⟩

/-- The image of $[0, 2\pi]$ under `unitCircularPath` is the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem image_unitCircularPath_Icc :
    unitCircularPath '' Icc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ unitCircularPath_mem_sphere θ) ?_
  rw [← image_unitCircularPath_Ico]
  exact image_mono Ico_subset_Icc_self

/-- The closure of the range of `unitCircularPath` on $[0, 2\pi]$ equals
`Metric.sphere (0 : ℂ) 1`. -/
theorem closure_image_unitCircularPath_Icc :
    closure (unitCircularPath '' Icc 0 (2 * Real.pi)) = Metric.sphere (0 : ℂ) 1 := by
  rw [image_unitCircularPath_Icc]
  exact isClosed_sphere.closure_eq

/-- The range of `unitCircularPath` on $[0, 2\pi]$ is dense in the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem dense_val_preimage_image_unitCircularPath_Icc :
    Dense ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ⁻¹'
      (unitCircularPath '' Icc 0 (2 * Real.pi))) := by
  rw [image_unitCircularPath_Icc]
  simp

/-- The unit circular path is a parameterized Jordan curve on $[0, 2\pi]$. -/
theorem isParamJordanCurve_unitCircularPath :
    IsParamJordanCurve unitCircularPath 0 (2 * Real.pi) :=
  isParamJordanCurve_exp_mul_I.1

/-- The carrier of `unitCircularPath` on $[0, 2\pi]$ is the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem pathCarrier_unitCircularPath :
    pathCarrier unitCircularPath 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
  rw [pathCarrier_def, closure_image_unitCircularPath_Icc]

end UnitCircularPath

/-! ### 2. Composition and circle lifting -/

section CompositionAndLifting

/-- If $\gamma$ is a parameterized Jordan curve on $[a, b]$ and $F : \mathbb{C} \to \mathbb{C}$ is
continuous and injective on $\mathrm{car}(\gamma)$ with uniformly continuous inverse on
$F(\mathrm{car}(\gamma))$, then $F \circ \gamma$ is a parameterized Jordan curve on $[a, b]$ with
carrier $F(\mathrm{car}(\gamma))$. -/
theorem IsParamJordanCurve.comp_of_uniformContinuousOn_invFunOn {γ : ℝ → ℂ} {a b : ℝ}
    {F : ℂ → ℂ} (hγ : IsParamJordanCurve γ a b) (hcont : ContinuousOn F (pathCarrier γ a b))
    (hinj : InjOn F (pathCarrier γ a b))
    (hinv : UniformContinuousOn (Function.invFunOn F (pathCarrier γ a b))
      (F '' pathCarrier γ a b)) :
    IsParamJordanCurve (F ∘ γ) a b ∧ pathCarrier (F ∘ γ) a b = F '' pathCarrier γ a b := by
  have hpath : IsParamPath (F ∘ γ) a b :=
    isParamPath_iff_continuousOn.mpr
      ⟨hγ.isClosedParamPath.isParamPath.lt,
        hcont.comp hγ.isClosedParamPath.isParamPath.continuousOn
          (fun _ ht ↦ mem_pathCarrier_of_mem_Icc ht)⟩
  have hcl : IsClosedParamPath (F ∘ γ) a b :=
    isClosedParamPath_iff.mpr ⟨hpath, congrArg F hγ.isClosedParamPath.eq_endpoints⟩
  have hJ1 : SatisfiesJ1 (F ∘ γ) a b := by
    rw [satisfiesJ1_def]
    intro t ht t' ht' hne hFeq
    exact (satisfiesJ1_iff.mp hγ.satisfiesJ1) t ht t' ht' hne
      (hinj (mem_pathCarrier_of_mem_Icc ht)
        (mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self ht')) hFeq)
  have hJ2 : SatisfiesJ2 (F ∘ γ) a b := by
    rw [satisfiesJ2_def]
    intro K hKsub hKcomp
    have hγK_sub : γ '' K ⊆ pathCarrier γ a b :=
      image_subset_iff.mpr fun _ ht ↦
        mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self (hKsub ht))
    have hFinv_uc : UniformContinuousOn (Function.invFunOn F (pathCarrier γ a b))
        ((F ∘ γ) '' K) := by
      rw [image_comp]
      exact hinv.mono (image_mono hγK_sub)
    have hγinv_uc : UniformContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' K) :=
      (satisfiesJ2_iff.mp hγ.satisfiesJ2) K hKsub hKcomp
    refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hγinv_uc ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hFinv_uc η hη_pos
    refine ⟨δ, hδ_pos, ?_⟩
    rintro _ ⟨t, htK, rfl⟩ _ ⟨t', ht'K, rfl⟩ hdist
    have ht_car : γ t ∈ pathCarrier γ a b :=
      mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self (hKsub htK))
    have ht'_car : γ t' ∈ pathCarrier γ a b :=
      mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self (hKsub ht'K))
    have h1 := hδ (F (γ t)) (mem_image_of_mem (F ∘ γ) htK)
      (F (γ t')) (mem_image_of_mem (F ∘ γ) ht'K) hdist
    rw [hinj.leftInvOn_invFunOn ht_car, hinj.leftInvOn_invFunOn ht'_car] at h1
    have h2 := hη (γ t) (mem_image_of_mem γ htK) (γ t') (mem_image_of_mem γ ht'K) h1
    rw [hγ.satisfiesJ1.invFunOn_Ioo_apply (hKsub htK),
      hγ.satisfiesJ1.invFunOn_Ioo_apply (hKsub ht'K)] at h2
    rwa [hJ1.invFunOn_Ioo_apply (hKsub htK), hJ1.invFunOn_Ioo_apply (hKsub ht'K)]
  have hcar : pathCarrier (F ∘ γ) a b = F '' pathCarrier γ a b := by
    rw [hpath.pathCarrier_eq_image, hγ.isClosedParamPath.isParamPath.pathCarrier_eq_image,
      image_comp]
  exact ⟨isParamJordanCurve_iff.mpr ⟨hcl, hJ1, hJ2⟩, hcar⟩

/-- Composing a Berg Jordan curve $(S, F)$ with the unit circular path yields a parameterized
Jordan curve on $[0, 2\pi]$ with carrier $S$. -/
theorem IsBergJordanCurve.comp_unitCircularPath {S : Set ℂ} {F : ℂ → ℂ}
    (hF : IsBergJordanCurve S F) :
    IsParamJordanCurve (F ∘ unitCircularPath) 0 (2 * Real.pi) ∧
      pathCarrier (F ∘ unitCircularPath) 0 (2 * Real.pi) = S := by
  have h := isParamJordanCurve_unitCircularPath.comp_of_uniformContinuousOn_invFunOn
    (pathCarrier_unitCircularPath ▸ hF.uniformContinuousOn.continuousOn)
    (pathCarrier_unitCircularPath ▸ hF.injOn)
    (by rw [pathCarrier_unitCircularPath, hF.image_eq]; exact hF.uniformContinuousOn_invFunOn)
  rwa [pathCarrier_unitCircularPath, hF.image_eq] at h

/-- If $F : \mathbb{C} \to \mathbb{C}$ is uniformly continuous and injective on the unit circle
with uniformly continuous inverse on $F(\mathsf{U})$, then $F \circ \upsilon$ is a parameterized
Jordan curve on $[0, 2\pi]$ with carrier $F(\mathsf{U})$. -/
theorem isParamJordanCurve_comp_unitCircularPath {F : ℂ → ℂ}
    (huc : UniformContinuousOn F (Metric.sphere (0 : ℂ) 1))
    (hinj : InjOn F (Metric.sphere (0 : ℂ) 1))
    (hinv : UniformContinuousOn (Function.invFunOn F (Metric.sphere (0 : ℂ) 1))
      (F '' Metric.sphere (0 : ℂ) 1)) :
    IsParamJordanCurve (F ∘ unitCircularPath) 0 (2 * Real.pi) ∧
      pathCarrier (F ∘ unitCircularPath) 0 (2 * Real.pi) = F '' Metric.sphere (0 : ℂ) 1 :=
  IsBergJordanCurve.comp_unitCircularPath (isBergJordanCurve_iff.mpr ⟨rfl, hinj, huc, hinv⟩)

/-- Lifting of a curve $\gamma : \mathbb{R} \to \mathbb{C}$ on $[0, 2\pi]$ to the unit circle via
the slit logarithm: sends $1$ to $\gamma(0)$ and $z \ne 1$ to
$\gamma(\mathrm{Re}(-i\lambda(z)))$. -/
def jordanToCircleMap (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  if z = 1 then γ 0 else γ ((-I * slitLogPosReal z).re)

/-- Definitional unfolding of `jordanToCircleMap`. -/
theorem jordanToCircleMap_def (γ : ℝ → ℂ) (z : ℂ) :
    jordanToCircleMap γ z = if z = 1 then γ 0 else γ ((-I * slitLogPosReal z).re) := by rfl

/-- Evaluation of `jordanToCircleMap` at `1`. -/
@[simp]
theorem jordanToCircleMap_one (γ : ℝ → ℂ) : jordanToCircleMap γ 1 = γ 0 := by
  rw [jordanToCircleMap_def]
  simp

/-- Evaluation of `jordanToCircleMap` at any $z \ne 1$. -/
theorem jordanToCircleMap_apply_of_ne_one (γ : ℝ → ℂ) {z : ℂ} (hz : z ≠ 1) :
    jordanToCircleMap γ z = γ ((-I * slitLogPosReal z).re) := by
  rw [jordanToCircleMap_def]
  simp [hz]

/-- Whenever $\gamma(0) = \gamma(2\pi)$, `jordanToCircleMap γ (unitCircularPath θ) = γ θ`
for every $\theta \in [0, 2\pi]$. -/
theorem jordanToCircleMap_unitCircularPath {γ : ℝ → ℂ} (heq : γ 0 = γ (2 * Real.pi)) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    jordanToCircleMap γ (unitCircularPath θ) = γ θ := by
  rcases hθ.1.eq_or_lt with rfl | h0lt
  · simp
  · rcases hθ.2.eq_or_lt with rfl | hlt2π
    · simpa using heq
    · have hne1 : unitCircularPath θ ≠ 1 := by
        rw [← unitCircularPath_zero]
        exact exp_mul_I_ne_of_mem_Ico_or_Ioc
          (Or.inl ⟨⟨h0lt.le, hlt2π⟩, left_mem_Ico.mpr Real.two_pi_pos⟩) h0lt.ne'
      rw [jordanToCircleMap_apply_of_ne_one γ hne1, unitCircularPath_def,
        re_neg_I_mul_slitLogPosReal_exp_mul_I ⟨h0lt, hlt2π⟩]

/-- For a parameterized Jordan curve $\gamma$ on $[0, 2\pi]$,
`jordanToCircleMap γ ∘ unitCircularPath` agrees with $\gamma$ on $[0, 2\pi]$. -/
theorem IsParamJordanCurve.jordanToCircleMap_comp_unitCircularPath {γ : ℝ → ℂ}
    (hγ : IsParamJordanCurve γ 0 (2 * Real.pi)) :
    EqOn (jordanToCircleMap γ ∘ unitCircularPath) γ (Icc 0 (2 * Real.pi)) :=
  fun _ hθ ↦ jordanToCircleMap_unitCircularPath hγ.isClosedParamPath.eq_endpoints hθ

/-- For a parameterized Jordan curve $\gamma$ on $[0, 2\pi]$, `jordanToCircleMap γ` defines
a Berg Jordan curve on `Metric.sphere (0 : ℂ) 1` with image `pathCarrier γ 0 (2 * Real.pi)`. -/
theorem IsParamJordanCurve.isBergJordanCurve_jordanToCircleMap {γ : ℝ → ℂ}
    (hγ : IsParamJordanCurve γ 0 (2 * Real.pi)) :
    IsBergJordanCurve (pathCarrier γ 0 (2 * Real.pi)) (jordanToCircleMap γ) := by
  have himg :
      jordanToCircleMap γ '' Metric.sphere (0 : ℂ) 1 = pathCarrier γ 0 (2 * Real.pi) := by
    rw [← image_unitCircularPath_Icc, ← image_comp,
      image_congr hγ.jordanToCircleMap_comp_unitCircularPath,
      hγ.isClosedParamPath.isParamPath.pathCarrier_eq_image]
  have hinj : InjOn (jordanToCircleMap γ) (Metric.sphere (0 : ℂ) 1) := by
    intro z hz z' hz' hEq
    rw [← image_unitCircularPath_Ico] at hz hz'
    rcases hz with ⟨t, ht, rfl⟩
    rcases hz' with ⟨t', ht', rfl⟩
    rw [jordanToCircleMap_unitCircularPath hγ.isClosedParamPath.eq_endpoints
        (Ico_subset_Icc_self ht),
      jordanToCircleMap_unitCircularPath hγ.isClosedParamPath.eq_endpoints
        (Ico_subset_Icc_self ht')] at hEq
    rw [hγ.injOn_Ico ht ht' hEq]
  have hcont : ContinuousOn (jordanToCircleMap γ) (Metric.sphere (0 : ℂ) 1) := by
    let p : Icc (0 : ℝ) (2 * Real.pi) → Metric.sphere (0 : ℂ) 1 :=
      fun t ↦ ⟨unitCircularPath t.1, unitCircularPath_mem_sphere t.1⟩
    have hp_cont : Continuous p :=
      (by fun_prop : Continuous fun t : Icc (0 : ℝ) (2 * Real.pi) ↦
        exp ((t.1 : ℂ) * I)).subtype_mk _
    have hp_surj : Function.Surjective p := by
      intro ⟨z, hz⟩
      rw [← image_unitCircularPath_Icc] at hz
      rcases hz with ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    have : CompactSpace (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hp_quot : Topology.IsQuotientMap p :=
      hp_cont.isClosedMap.isQuotientMap hp_cont hp_surj
    rw [continuousOn_iff_continuous_domRestrict, hp_quot.continuous_iff]
    have hcomp_eq : (Metric.sphere (0 : ℂ) 1).domRestrict (jordanToCircleMap γ) ∘ p =
        (Icc (0 : ℝ) (2 * Real.pi)).domRestrict γ := by
      ext t
      exact hγ.jordanToCircleMap_comp_unitCircularPath t.2
    rw [hcomp_eq]
    exact continuousOn_iff_continuous_domRestrict.mp
      hγ.isClosedParamPath.isParamPath.continuousOn
  exact isBergJordanCurve_of_continuousOn_injOn himg hcont hinj

/-- On the range of `unitCircularPath`, `jordanToCircleMap γ` is a uniformly continuous bijection
onto $\gamma([0, 2\pi])$ with uniformly continuous inverse. -/
theorem IsParamJordanCurve.jordanToCircleMap_on_image_unitCircularPath {γ : ℝ → ℂ}
    (hγ : IsParamJordanCurve γ 0 (2 * Real.pi)) :
    jordanToCircleMap γ '' (unitCircularPath '' Icc 0 (2 * Real.pi)) = γ '' Icc 0 (2 * Real.pi) ∧
      InjOn (jordanToCircleMap γ) (unitCircularPath '' Icc 0 (2 * Real.pi)) ∧
      UniformContinuousOn (jordanToCircleMap γ) (unitCircularPath '' Icc 0 (2 * Real.pi)) ∧
      UniformContinuousOn
        (Function.invFunOn (jordanToCircleMap γ) (unitCircularPath '' Icc 0 (2 * Real.pi)))
        (γ '' Icc 0 (2 * Real.pi)) := by
  have hB := hγ.isBergJordanCurve_jordanToCircleMap
  rw [image_unitCircularPath_Icc, ← hγ.isClosedParamPath.isParamPath.pathCarrier_eq_image]
  exact isBergJordanCurve_iff.mp hB

/-- Any map $F : \mathbb{C} \to \mathbb{C}$ satisfying $F \circ \upsilon = \gamma$ on $[0, 2\pi]$
(with $\gamma(0) = \gamma(2\pi)$) coincides with `jordanToCircleMap γ` on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem eqOn_sphere_jordanToCircleMap_of_eq_endpoints {γ : ℝ → ℂ} {F : ℂ → ℂ}
    (heq : γ 0 = γ (2 * Real.pi))
    (hcomp : EqOn (F ∘ unitCircularPath) γ (Icc 0 (2 * Real.pi))) :
    EqOn F (jordanToCircleMap γ) (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  rw [← image_unitCircularPath_Icc] at hz
  rcases hz with ⟨t, ht, rfl⟩
  exact (hcomp ht).trans (jordanToCircleMap_unitCircularPath heq ht).symm

end CompositionAndLifting

/-! ### 3. Mutual inverse bijection $\Phi \leftrightarrow \Psi$ -/

section BijectionPhiPsi

private theorem isParamJordanCurve_congr {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ}
    (hγ₁ : IsParamJordanCurve γ₁ a b) (heq : EqOn γ₁ γ₂ (Icc a b)) :
    IsParamJordanCurve γ₂ a b := by
  rw [isParamJordanCurve_iff_closed_and_injOn_Ico] at hγ₁ ⊢
  have hab : a < b := hγ₁.1.isParamPath.lt
  refine ⟨isClosedParamPath_iff.mpr
    ⟨isParamPath_iff_continuousOn.mpr ⟨hab, hγ₁.1.isParamPath.continuousOn.congr fun t ht ↦
      (heq ht).symm⟩, ?_⟩, fun s hs t ht hst ↦ ?_⟩
  · rw [← heq (left_mem_Icc.mpr hab.le), ← heq (right_mem_Icc.mpr hab.le)]
    exact hγ₁.1.eq_endpoints
  · rw [← heq (Ico_subset_Icc_self hs), ← heq (Ico_subset_Icc_self ht)] at hst
    exact hγ₁.2 hs ht hst

/-- Parameterized Jordan curves restricted to their canonical domain $[0, 2\pi]$. -/
abbrev ParamJordanCurveOnTwoPi : Type :=
  {γ : Icc (0 : ℝ) (2 * Real.pi) → ℂ //
    IsParamJordanCurve (Function.extend Subtype.val γ fun _ ↦ 0) 0 (2 * Real.pi)}

/-- Berg-style embeddings of the unit circle `Metric.sphere (0 : ℂ) 1` into $\mathbb{C}$
(continuous injections on the compact unit circle, equivalently homeomorphisms onto their range
with uniformly continuous inverse). -/
abbrev BergCircleEmbedding : Type :=
  {F : Metric.sphere (0 : ℂ) 1 → ℂ // Continuous F ∧ Function.Injective F}

/-- Extending any `F : BergCircleEmbedding` to $\mathbb{C}$ yields a Berg Jordan curve with image
`Set.range F.1`. -/
theorem BergCircleEmbedding.isBergJordanCurve_extend (F : BergCircleEmbedding) :
    IsBergJordanCurve (range F.1) (Function.extend Subtype.val F.1 fun _ ↦ 0) := by
  have hext (z : Metric.sphere (0 : ℂ) 1) :
      Function.extend Subtype.val F.1 (fun _ ↦ 0) z.1 = F.1 z :=
    Subtype.val_injective.extend_apply F.1 (fun _ ↦ 0) z
  refine isBergJordanCurve_of_continuousOn_injOn ?_ ?_ ?_
  · ext w
    simp only [mem_image, mem_range, Subtype.exists]
    exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨z, hz, (hext ⟨z, hz⟩).symm.trans hw⟩,
      fun ⟨z, hz, hw⟩ ↦ ⟨z, hz, (hext ⟨z, hz⟩).trans hw⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.2.1.congr fun z ↦ (hext z).symm
  · intro z hz z' hz' hEq
    rw [hext ⟨z, hz⟩, hext ⟨z', hz'⟩] at hEq
    exact congrArg Subtype.val (F.2.2 hEq)

/-- The canonical carrier-preserving bijection $\Phi \leftrightarrow \Psi$ between parameterized
Jordan curves on $[0, 2\pi]$ (`ParamJordanCurveOnTwoPi`) and Berg-style circle embeddings
(`BergCircleEmbedding`). -/
def paramJordanEquivBerg : ParamJordanCurveOnTwoPi ≃ BergCircleEmbedding where
  toFun γ :=
    ⟨fun z ↦ jordanToCircleMap (Function.extend Subtype.val γ.1 fun _ ↦ 0) z.1,
      ⟨continuousOn_iff_continuous_domRestrict.mp
          γ.2.isBergJordanCurve_jordanToCircleMap.uniformContinuousOn.continuousOn,
        fun z z' hEq ↦
          Subtype.ext (γ.2.isBergJordanCurve_jordanToCircleMap.injOn z.2 z'.2 hEq)⟩⟩
  invFun F :=
    ⟨fun t ↦ F.1 ⟨unitCircularPath t.1, unitCircularPath_mem_sphere t.1⟩, by
      have hcomp := (BergCircleEmbedding.isBergJordanCurve_extend F).comp_unitCircularPath.1
      refine isParamJordanCurve_congr hcomp fun t ht ↦ ?_
      change Function.extend Subtype.val F.1 (fun _ ↦ 0) (unitCircularPath t) =
        Function.extend Subtype.val
          (fun s : Icc (0 : ℝ) (2 * Real.pi) ↦
            F.1 ⟨unitCircularPath s.1, unitCircularPath_mem_sphere s.1⟩)
          (fun _ ↦ 0) t
      rw [Subtype.val_injective.extend_apply F.1 (fun _ ↦ 0)
          ⟨unitCircularPath t, unitCircularPath_mem_sphere t⟩,
        Subtype.val_injective.extend_apply
          (fun s : Icc (0 : ℝ) (2 * Real.pi) ↦
            F.1 ⟨unitCircularPath s.1, unitCircularPath_mem_sphere s.1⟩)
          (fun _ ↦ 0) ⟨t, ht⟩]⟩
  left_inv γ := by
    ext t
    change jordanToCircleMap (Function.extend Subtype.val γ.1 fun _ ↦ 0) (unitCircularPath t.1) =
      γ.1 t
    rw [jordanToCircleMap_unitCircularPath γ.2.isClosedParamPath.eq_endpoints t.2]
    exact Subtype.val_injective.extend_apply γ.1 (fun _ ↦ 0) t
  right_inv F := by
    ext ⟨z, hz⟩
    rw [← image_unitCircularPath_Icc] at hz
    rcases hz with ⟨t, ht, rfl⟩
    let ψ : Icc (0 : ℝ) (2 * Real.pi) → ℂ :=
      fun s ↦ F.1 ⟨unitCircularPath s.1, unitCircularPath_mem_sphere s.1⟩
    have heq : Function.extend Subtype.val ψ (fun _ ↦ 0) 0 =
        Function.extend Subtype.val ψ (fun _ ↦ 0) (2 * Real.pi) := by
      have h0 : Function.extend Subtype.val ψ (fun _ ↦ 0) 0 =
          ψ ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ :=
        Subtype.val_injective.extend_apply ψ (fun _ ↦ 0)
          ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
      have h2π : Function.extend Subtype.val ψ (fun _ ↦ 0) (2 * Real.pi) =
          ψ ⟨2 * Real.pi, right_mem_Icc.mpr Real.two_pi_pos.le⟩ :=
        Subtype.val_injective.extend_apply ψ (fun _ ↦ 0)
          ⟨2 * Real.pi, right_mem_Icc.mpr Real.two_pi_pos.le⟩
      rw [h0, h2π]
      dsimp only [ψ]
      exact congrArg F.1 (Subtype.ext (by
        simp only [unitCircularPath_zero, unitCircularPath_two_pi]))
    change jordanToCircleMap (Function.extend Subtype.val ψ fun _ ↦ 0) (unitCircularPath t) =
      F.1 ⟨unitCircularPath t, unitCircularPath_mem_sphere t⟩
    rw [jordanToCircleMap_unitCircularPath heq ht]
    exact Subtype.val_injective.extend_apply ψ (fun _ ↦ 0) ⟨t, ht⟩

/-- Pointwise evaluation formula for `paramJordanEquivBerg`. -/
@[simp]
theorem paramJordanEquivBerg_apply (γ : ParamJordanCurveOnTwoPi) (z : Metric.sphere (0 : ℂ) 1) :
    (paramJordanEquivBerg γ).1 z =
      jordanToCircleMap (Function.extend Subtype.val γ.1 fun _ ↦ 0) z.1 := by rfl

/-- Pointwise evaluation formula for `paramJordanEquivBerg.symm`. -/
@[simp]
theorem paramJordanEquivBerg_symm_apply (F : BergCircleEmbedding)
    (t : Icc (0 : ℝ) (2 * Real.pi)) :
    (paramJordanEquivBerg.symm F).1 t =
      F.1 ⟨unitCircularPath t.1, unitCircularPath_mem_sphere t.1⟩ := by rfl

/-- The bijection `paramJordanEquivBerg` preserves carriers: the range of $\Phi(\gamma)$
equals $\mathrm{car}(\gamma)$. -/
theorem range_paramJordanEquivBerg (γ : ParamJordanCurveOnTwoPi) :
    range (paramJordanEquivBerg γ).1 =
      pathCarrier (Function.extend Subtype.val γ.1 fun _ ↦ 0) 0 (2 * Real.pi) := by
  rw [← γ.2.isBergJordanCurve_jordanToCircleMap.image_eq]
  ext w
  simp [Subtype.exists]

/-- The inverse bijection `paramJordanEquivBerg.symm` preserves carriers: the carrier of
$\Psi(F)$ equals the range of $F$. -/
theorem pathCarrier_paramJordanEquivBerg_symm (F : BergCircleEmbedding) :
    pathCarrier (Function.extend Subtype.val (paramJordanEquivBerg.symm F).1 fun _ ↦ 0) 0
        (2 * Real.pi) = range F.1 := by
  have h := range_paramJordanEquivBerg (paramJordanEquivBerg.symm F)
  simpa using h.symm

/-- For every $\gamma \in \mathrm{ParamJordanCurveOnTwoPi}$, the range of $\Phi(\gamma)$ equals
the range of $\gamma$. -/
theorem range_paramJordanEquivBerg_eq_range (γ : ParamJordanCurveOnTwoPi) :
    range (paramJordanEquivBerg γ).1 = range γ.1 := by
  rw [range_paramJordanEquivBerg, γ.2.isClosedParamPath.isParamPath.pathCarrier_eq_image]
  ext w
  simp only [mem_image, mem_range, Subtype.exists]
  exact ⟨fun ⟨t, ht, hw⟩ ↦
      ⟨t, ht, (Subtype.val_injective.extend_apply γ.1 (fun _ ↦ 0) ⟨t, ht⟩).symm.trans hw⟩,
    fun ⟨t, ht, hw⟩ ↦
      ⟨t, ht, (Subtype.val_injective.extend_apply γ.1 (fun _ ↦ 0) ⟨t, ht⟩).trans hw⟩⟩

end BijectionPhiPsi

end Papers.arxiv_2502_09784

end

end
