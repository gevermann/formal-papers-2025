module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09143.TorsionIntersection

/-!
# Multi-Shell Solution Cardinality and Step-Level Candidate Sets

Bijective parameterization, cardinality and discreteness classifications of `multiShellSolutionSet`
(`𝒜_i`), exact-distance singleton finiteness, and step-level candidate sample sets for `iBP`,
`iABP`, and `iTBP` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_09143.multiShellSolutionSet`,
  `Papers.arxiv_2508_09143.mem_multiShellSolutionSet_iff`,
  `Papers.arxiv_2508_09143.mem_sphericalShell_Icc_sq_iff`,
  `Papers.arxiv_2508_09143.bijOn_multiShellAngularSet_inter_Ioc`: multi-shell geometric
  solution set and its bijection with `multiShellAngularSet ... ∩ (-π, π]`.
* `Papers.arxiv_2508_09143.multiShellSolutionSet_eq_empty_iff`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_finite_iff`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_countable_iff`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_not_countable_iff`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_discreteTopology_of_finite`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_finite_of_primary_singleton`,
  `Papers.arxiv_2508_09143.multiShellSolutionSet_finite_of_extra_singleton`,
  `Papers.arxiv_2508_09143.torsionArcPlus_singleton`,
  `Papers.arxiv_2508_09143.torsionArcMinus_singleton`: cardinality, discreteness, and
  exact-distance finiteness of `𝒜_i`.
* `Papers.arxiv_2508_09143.ibpRawSample`, `Papers.arxiv_2508_09143.ibpFilteredSample`,
  `Papers.arxiv_2508_09143.ibpFilteredSample_subset_solution`,
  `Papers.arxiv_2508_09143.iabpSample`, `Papers.arxiv_2508_09143.iabpSample_subset_solution`,
  `Papers.arxiv_2508_09143.itbpAngularSet`, `Papers.arxiv_2508_09143.itbpSample`,
  `Papers.arxiv_2508_09143.itbpSample_none_eq_iabpSample`,
  `Papers.arxiv_2508_09143.itbpSample_subset_solution`: step-level candidate sets for `iBP`,
  `iABP`, and `iTBP`.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Section 2 nonlinear system equivalence: `multiShellSolutionSet`,
    `mem_multiShellSolutionSet_iff`, `mem_sphericalShell_Icc_sq_iff`.
  * Sections 2 and 3 step sampling: `ibpRawSample`, `ibpFilteredSample`,
    `ibpFilteredSample_subset_solution`, `iabpSample*`, `itbpAngularSet*`, `itbpSample*`.
  * Section 3 solution-set cardinality characterization: `bijOn_*`, `multiShellSolutionSet_*`,
    `torsionArc*_singleton`.
-/

public section

namespace Papers.arxiv_2508_09143

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Multi-Shell Solution-Set Bijection, Cardinality, and Singleton Finiteness -/

/-- Geometric multi-shell solution set `𝒜_i = S(xi₁, di₁) ∩ S(xi₂, di₂) ∩ S(xi₃, di₃) ∩ ⋂_ℓ S_ℓ`. -/
noncomputable def multiShellSolutionSet (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere xi₁ di₁ ∩ Metric.sphere xi₂ di₂ ∩ sphericalShell xi₃ di₃ ∩
    (⋂ ℓ : Fin m, sphericalShell (xExtra ℓ) (dExtra ℓ))

theorem multiShellSolutionSet_def (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) :
    multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra =
      Metric.sphere xi₁ di₁ ∩ Metric.sphere xi₂ di₂ ∩ sphericalShell xi₃ di₃ ∩
        (⋂ ℓ : Fin m, sphericalShell (xExtra ℓ) (dExtra ℓ)) := by rfl

/-- Membership in `multiShellSolutionSet` is equivalent to the nonlinear system of distance
equations and interval constraints (`\label{sec:2:eq:system_xiI_k>3}`). -/
theorem mem_multiShellSolutionSet_iff (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ↔
      ‖x - xi₁‖ = di₁ ∧ ‖x - xi₂‖ = di₂ ∧ ‖x - xi₃‖ ∈ di₃ ∧
        ∀ ℓ : Fin m, ‖x - xExtra ℓ‖ ∈ dExtra ℓ := by
  simp only [multiShellSolutionSet_def, Set.mem_inter_iff, Metric.mem_sphere, dist_eq_norm,
    mem_sphericalShell_iff, Set.mem_iInter, and_assoc]

/-- Squared-distance equivalence for closed positive spherical shells
(`\label{sec:2:eq:system_xzI_k=3}`). -/
theorem mem_sphericalShell_Icc_sq_iff {c x : EuclideanSpace ℝ (Fin 3)} {dLo dHi : ℝ}
    (hdLo : 0 ≤ dLo) (hdHi : 0 ≤ dHi) :
    x ∈ sphericalShell c (Set.Icc dLo dHi) ↔ dLo ^ 2 ≤ ‖x - c‖ ^ 2 ∧ ‖x - c‖ ^ 2 ≤ dHi ^ 2 := by
  rw [mem_sphericalShell_iff, Set.mem_Icc]
  have hx := norm_nonneg (x - c)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pow_le_pow_left₀ hdLo h1 2, pow_le_pow_left₀ hx h2 2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Restricting `multiShellAngularSet` to `(-π, π]` preserves its image under `torsionCirclePoint`
for every `m : ℕ`. -/
theorem torsionCirclePoint_image_multiShellAngularSet_inter_Ioc
    (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ) (di₃ : Set ℝ) {m : ℕ}
    (xExtra : Fin m → EuclideanSpace ℝ (Fin 3)) (dExtra : Fin m → Set ℝ) :
    torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
        (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
          Set.Ioc (-Real.pi) Real.pi) =
      torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
        multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [multiShellAngularSet_def, Set.iInter_of_empty, Set.inter_univ]
    exact torsionCirclePoint_image_torsionIntervalSet_inter_Ioc _ _ _ _ _ _ _ _
  · have hSub : multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ⊆
        Set.Ioc (-Real.pi) Real.pi := fun τ hτ ↦ by
      rw [multiShellAngularSet_def] at hτ
      exact angleShiftSet_subset_Ioc _ _ (Set.mem_iInter.mp hτ.2 ⟨0, hm⟩)
    rw [Set.inter_eq_left.mpr hSub]

private lemma multiShellAngularSet_subset_insert_neg_pi
    (xi₁ xi₂ xi₃ : Vec3) (di₁ di₂ : ℝ) (di₃ : Set ℝ) {m : ℕ}
    (xExtra : Fin m → Vec3) (dExtra : Fin m → Set ℝ) :
    multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ⊆
      insert (-Real.pi)
        (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
          Set.Ioc (-Real.pi) Real.pi) := by
  intro τ hτ; have hτ' := hτ; rw [multiShellAngularSet_def] at hτ'
  have hIcc := torsionIntervalSet_subset_Icc _ _ _ hτ'.1
  rcases eq_or_lt_of_le hIcc.1 with hEq | hLt
  · exact Set.mem_insert_iff.mpr (Or.inl hEq.symm)
  · exact Set.mem_insert_of_mem _ ⟨hτ, hLt, hIcc.2⟩

private lemma multiShellAngularSet_inter_Ioc_eq_empty_iff
    (xi₁ xi₂ xi₃ : Vec3) (di₁ di₂ : ℝ) (di₃ : Set ℝ) {m : ℕ}
    (xExtra : Fin m → Vec3) (dExtra : Fin m → Set ℝ) :
    multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
        Set.Ioc (-Real.pi) Real.pi = ∅ ↔
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra = ∅ := by
  refine ⟨fun hEmpty ↦ ?_, fun hEmpty ↦ by rw [hEmpty, Set.empty_inter]⟩
  rw [Set.eq_empty_iff_forall_notMem] at hEmpty ⊢; intro τ hτ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [multiShellAngularSet_def, Set.iInter_of_empty, Set.inter_univ] at hEmpty hτ
    have hIcc := torsionIntervalSet_subset_Icc _ _ _ hτ
    rcases eq_or_lt_of_le hIcc.1 with hEq | hLt
    · exact hEmpty Real.pi ⟨pi_mem_torsionIntervalSet_of_neg_pi_mem (hEq ▸ hτ),
        ⟨by linarith [Real.pi_pos], le_rfl⟩⟩
    · exact hEmpty τ ⟨hτ, ⟨hLt, hIcc.2⟩⟩
  · have hτ' := hτ; rw [multiShellAngularSet_def] at hτ'
    exact hEmpty τ ⟨hτ, angleShiftSet_subset_Ioc _ _ (Set.mem_iInter.mp hτ'.2 ⟨0, hm⟩)⟩

section SolutionSetCardinality

variable {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)} {di₁ di₂ : ℝ} {di₃ : Set ℝ} {m : ℕ}
  {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}

/-- Bijection between `multiShellAngularSet ... ∩ (-π, π]` and `multiShellSolutionSet` under
`torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁`. -/
theorem bijOn_multiShellAngularSet_inter_Ioc
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    Set.BijOn (torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁)
      (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩ Set.Ioc (-Real.pi) Real.pi)
      (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra) := by
  rw [multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr,
    ← torsionCirclePoint_image_multiShellAngularSet_inter_Ioc]
  exact ((injOn_torsionCirclePoint_Ioc hnc₃ hr).mono Set.inter_subset_right).bijOn_image

/-- `multiShellSolutionSet` is empty if and only if `multiShellAngularSet` is empty. -/
theorem multiShellSolutionSet_eq_empty_iff
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra = ∅ ↔
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra = ∅ := by
  rw [multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr,
    Set.image_eq_empty]

/-- `multiShellSolutionSet` is empty if and only if `multiShellAngularSet ∩ (-π, π]` is empty. -/
theorem multiShellSolutionSet_eq_empty_iff_inter_Ioc
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra = ∅ ↔
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
        Set.Ioc (-Real.pi) Real.pi = ∅ := by
  rw [multiShellSolutionSet_eq_empty_iff hnc₃ hncExtra hdi₁ hdi₂ hr,
    multiShellAngularSet_inter_Ioc_eq_empty_iff]

/-- `multiShellSolutionSet` is finite if and only if `multiShellAngularSet` is finite. -/
theorem multiShellSolutionSet_finite_iff
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Finite ↔
      (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Finite := by
  have hBij := bijOn_multiShellAngularSet_inter_Ioc (di₃ := di₃) (dExtra := dExtra)
    hnc₃ hncExtra hdi₁ hdi₂ hr
  refine ⟨fun hFin ↦ ?_, fun hFin ↦ hBij.image_eq ▸ (hFin.subset Set.inter_subset_left).image _⟩
  exact ((Set.finite_image_iff hBij.injOn).mp (hBij.image_eq ▸ hFin)).insert (-Real.pi) |>.subset
    (multiShellAngularSet_subset_insert_neg_pi _ _ _ _ _ _ _ _)

/-- `multiShellSolutionSet` is finite if and only if `multiShellAngularSet ∩ (-π, π]` is finite. -/
theorem multiShellSolutionSet_finite_iff_inter_Ioc
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Finite ↔
      (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
        Set.Ioc (-Real.pi) Real.pi).Finite := by
  have hBij := bijOn_multiShellAngularSet_inter_Ioc (di₃ := di₃) (dExtra := dExtra)
    hnc₃ hncExtra hdi₁ hdi₂ hr
  rw [← hBij.image_eq, Set.finite_image_iff hBij.injOn]

/-- Any finite `multiShellSolutionSet` carries the discrete subspace topology. -/
theorem multiShellSolutionSet_discreteTopology_of_finite
    (hFin : (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Finite) :
    DiscreteTopology (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra) :=
  have := hFin.to_subtype
  inferInstance

/-- `multiShellSolutionSet` is countable if and only if `multiShellAngularSet` is countable. -/
theorem multiShellSolutionSet_countable_iff
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Countable ↔
      (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Countable := by
  have hBij := bijOn_multiShellAngularSet_inter_Ioc (di₃ := di₃) (dExtra := dExtra)
    hnc₃ hncExtra hdi₁ hdi₂ hr
  refine ⟨fun hCnt ↦ ?_, fun hCnt ↦ hBij.image_eq ▸ (hCnt.mono Set.inter_subset_left).image _⟩
  exact ((Set.MapsTo.countable_of_injOn hBij.mapsTo hBij.injOn hCnt).insert (-Real.pi)).mono
    (multiShellAngularSet_subset_insert_neg_pi _ _ _ _ _ _ _ _)

/-- `multiShellSolutionSet` is countable if and only if `multiShellAngularSet ∩ (-π, π]` is
countable. -/
theorem multiShellSolutionSet_countable_iff_inter_Ioc
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Countable ↔
      (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ∩
        Set.Ioc (-Real.pi) Real.pi).Countable := by
  have hBij := bijOn_multiShellAngularSet_inter_Ioc (di₃ := di₃) (dExtra := dExtra)
    hnc₃ hncExtra hdi₁ hdi₂ hr
  exact ⟨Set.MapsTo.countable_of_injOn hBij.mapsTo hBij.injOn, fun h ↦ hBij.image_eq ▸ h.image _⟩

/-- `multiShellSolutionSet` is uncountable if and only if `multiShellAngularSet` is uncountable. -/
theorem multiShellSolutionSet_not_countable_iff
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    ¬ (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Countable ↔
      ¬ (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Countable :=
  not_congr (multiShellSolutionSet_countable_iff hnc₃ hncExtra hdi₁ hdi₂ hr)

end SolutionSetCardinality

/-- For any singleton distance `{d}`, `torsionIntervalSet p q {d}` is finite. -/
theorem torsionIntervalSet_singleton_finite (p q d : ℝ) : (torsionIntervalSet p q {d}).Finite := by
  refine ((Set.finite_singleton (tauPlus p q d)).insert (tauMinus p q d)).subset fun t ht ↦ ?_
  rcases (mem_torsionIntervalSet_iff p q {d} t).mp ht with ⟨d', hd', _, hbr⟩
  rwa [Set.mem_singleton_iff.mp hd'] at hbr

/-- For any singleton distance `{d}`, `(torsionIntervalSet p q {d}).ncard ≤ 2`. -/
theorem ncard_torsionIntervalSet_singleton_le_two (p q d : ℝ) :
    (torsionIntervalSet p q {d}).ncard ≤ 2 := by
  have hPairFin : ({tauMinus p q d, tauPlus p q d} : Set ℝ).Finite :=
    (Set.finite_singleton (tauPlus p q d)).insert (tauMinus p q d)
  have hSub : torsionIntervalSet p q {d} ⊆ {tauMinus p q d, tauPlus p q d} := fun t ht ↦ by
    rcases (mem_torsionIntervalSet_iff p q {d} t).mp ht with ⟨d', hd', _, hbr⟩
    rwa [Set.mem_singleton_iff.mp hd'] at hbr
  calc (torsionIntervalSet p q {d}).ncard
      ≤ ({tauMinus p q d, tauPlus p q d} : Set ℝ).ncard := Set.ncard_le_ncard hSub hPairFin
    _ ≤ ({tauPlus p q d} : Set ℝ).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

/-- When the primary shell distance `di₃ = {d}` is exact, `multiShellSolutionSet` is finite of
cardinality at most `2`. -/
theorem multiShellSolutionSet_finite_of_primary_singleton
    {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)} {di₁ di₂ d : ℝ} {m : ℕ}
    {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ {d} xExtra dExtra).Finite ∧
      (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ {d} xExtra dExtra).ncard ≤ 2 := by
  set p := torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁
  set q := torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁
  have hT0Fin := torsionIntervalSet_singleton_finite p q d
  have hTiSub : multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ {d} xExtra dExtra ⊆
      torsionIntervalSet p q {d} := by rw [multiShellAngularSet_def]; exact Set.inter_subset_left
  have hTiFin := hT0Fin.subset hTiSub
  rw [multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr]
  refine ⟨hTiFin.image _, (Set.ncard_image_le hTiFin).trans ?_⟩
  exact (Set.ncard_le_ncard hTiSub hT0Fin).trans (ncard_torsionIntervalSet_singleton_le_two p q d)

/-- When any additional shell distance `dExtra ℓ = {d}` is exact, `multiShellSolutionSet` is finite
of cardinality at most `2`. -/
theorem multiShellSolutionSet_finite_of_extra_singleton
    {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)} {di₁ di₂ : ℝ} {di₃ : Set ℝ} {m : ℕ}
    {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁)
    (ℓ : Fin m) (d : ℝ) (hd : dExtra ℓ = {d}) :
    (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).Finite ∧
      (multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).ncard ≤ 2 := by
  set p := torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁
  set q := torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁
  set Sℓ := angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ)) (torsionIntervalSet p q (dExtra ℓ))
  have hBaseFin : (torsionIntervalSet p q (dExtra ℓ)).Finite :=
    hd ▸ torsionIntervalSet_singleton_finite p q d
  have hSℓFin : Sℓ.Finite := by dsimp only [Sℓ]; rw [angleShiftSet_def]; exact hBaseFin.image _
  have hTiSub : multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra ⊆ Sℓ := fun τ hτ ↦ by
    rw [multiShellAngularSet_def] at hτ; exact Set.mem_iInter.mp hτ.2 ℓ
  have hTiFin := hSℓFin.subset hTiSub
  rw [multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr]
  refine ⟨hTiFin.image _, ?_⟩
  calc (torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
          multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).ncard
      ≤ (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra).ncard :=
        Set.ncard_image_le hTiFin
    _ ≤ Sℓ.ncard := Set.ncard_le_ncard hTiSub hSℓFin
    _ ≤ (torsionIntervalSet p q (dExtra ℓ)).ncard := by
        dsimp only [Sℓ]; rw [angleShiftSet_def]; exact Set.ncard_image_le hBaseFin
    _ ≤ 2 := by rw [hd]; exact ncard_torsionIntervalSet_singleton_le_two p q d

/-- When `dLo = dHi = d`, the positive arc `torsionArcPlus` reduces to a single point. -/
theorem torsionArcPlus_singleton (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw d : ℝ) :
    torsionArcPlus xu xv xw dzv dzw d d =
      {torsionCirclePoint xu xv xw dzv dzw
        (tauPlus (torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw)
          (torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw) d)} := by
  rw [torsionArcPlus_def]; dsimp only; rw [Set.Icc_self, Set.image_singleton]

/-- When `dLo = dHi = d`, the negative arc `torsionArcMinus` reduces to a single point. -/
theorem torsionArcMinus_singleton (xu xv xw : EuclideanSpace ℝ (Fin 3)) (dzv dzw d : ℝ) :
    torsionArcMinus xu xv xw dzv dzw d d =
      {torsionCirclePoint xu xv xw dzv dzw
        (tauMinus (torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw)
          (torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw) d)} := by
  rw [torsionArcMinus_def]; dsimp only
  rw [Set.Icc_self, Set.image_singleton, tauMinus_eq_neg_tauPlus]

/-! ### Step-Level Candidate Sets for `iBP`, `iABP`, and `iTBP` -/

/-- Unfiltered `iBP` candidate sample `${^{(i_3,i_2,i_1)}A}_i = x_i(T_i^0)`. -/
noncomputable def ibpRawSample (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (sampleT0 : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ '' sampleT0

/-- Shell-filtered `iBP` candidate set `A_i = {^{(i_3,i_2,i_1)}A}_i ∩ ⋂_ℓ S(xExtra ℓ, dExtra ℓ)`. -/
noncomputable def ibpFilteredSample (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3)) (dExtra : Fin m → Set ℝ)
    (sampleT0 : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ibpRawSample xi₁ xi₂ xi₃ di₁ di₂ sampleT0 ∩ ⋂ ℓ : Fin m, sphericalShell (xExtra ℓ) (dExtra ℓ)

/-- Every point in `ibpFilteredSample` belongs to `multiShellSolutionSet` (`A_i ⊆ 𝒜_i`). -/
theorem ibpFilteredSample_subset_solution {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)}
    {di₁ di₂ : ℝ} {di₃ sampleT0 : Set ℝ} {m : ℕ}
    {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁)
    (hSub : sampleT0 ⊆ torsionIntervalSet
      (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
      (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃) :
    ibpFilteredSample xi₁ xi₂ xi₃ di₁ di₂ xExtra dExtra sampleT0 ⊆
      multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  rintro x ⟨hxRaw, hxShells⟩; refine ⟨?_, hxShells⟩
  rw [sphere_inter_sphere_inter_shell_eq hnc₃ hdi₂ hdi₁ hr di₃]; exact Set.image_mono hSub hxRaw

/-- `iABP` candidate sample `A_i = x_i(sampler(𝒯_i))` drawn directly from `multiShellAngularSet`. -/
noncomputable def iabpSample (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (sampler : Set ℝ → Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
    sampler (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra)

/-- Every point in `iabpSample` is feasible by construction (`A_i ⊆ 𝒜_i`) without post-hoc shell
filtering. -/
theorem iabpSample_subset_solution {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)}
    {di₁ di₂ : ℝ} {di₃ : Set ℝ} {m : ℕ}
    {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    {sampler : Set ℝ → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁)
    (hSample : sampler (multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra) ⊆
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra) :
    iabpSample xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra sampler ⊆
      multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  rw [iabpSample, multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr]
  exact Set.image_mono hSample

/-- `iTBP` angular set with optional prescribed primary torsion set `prescribedT0` (`none` =
`NULL`). -/
noncomputable def itbpAngularSet (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (prescribedT0 : Option (Set ℝ)) : Set ℝ :=
  prescribedT0.getD
      (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
        (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃) ∩
    ⋂ ℓ : Fin m, angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ))
      (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
        (torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁) (dExtra ℓ))

@[simp]
theorem itbpAngularSet_none (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) :
    itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra none =
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  rw [itbpAngularSet, Option.getD_none, multiShellAngularSet_def]

@[simp]
theorem itbpAngularSet_some (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (S : Set ℝ) :
    itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra (some S) =
      S ∩ ⋂ ℓ : Fin m, angleShiftSet (torsionAngle xi₃ xi₂ xi₁ (xExtra ℓ))
        (torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁)
          (torsionParamQ ‖xi₁ - xi₂‖ ‖xExtra ℓ - xi₂‖ ‖xExtra ℓ - xi₁‖ di₂ di₁) (dExtra ℓ)) := by
  rw [itbpAngularSet, Option.getD_some]

/-- `iTBP` candidate sample `A_i = x_i(sampler(itbpAngularSet ... prescribedT0))`. -/
noncomputable def itbpSample (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (prescribedT0 : Option (Set ℝ)) (sampler : Set ℝ → Set ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  torsionCirclePoint xi₃ xi₂ xi₁ di₂ di₁ ''
    sampler (itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra prescribedT0)

/-- `iABP` is recovered as `iTBP` with `prescribedT0 = none` (`iABP = iTBP(𝒯_i^0 = NULL)`). -/
@[simp]
theorem itbpSample_none_eq_iabpSample (xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)) (di₁ di₂ : ℝ)
    (di₃ : Set ℝ) {m : ℕ} (xExtra : Fin m → EuclideanSpace ℝ (Fin 3))
    (dExtra : Fin m → Set ℝ) (sampler : Set ℝ → Set ℝ) :
    itbpSample xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra none sampler =
      iabpSample xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra sampler := by
  rw [itbpSample, itbpAngularSet_none, iabpSample]

/-- Whenever `prescribedT0` is `none` or `some S` with `S ⊆ 𝒯_i^0`, every point in `itbpSample`
lies in `multiShellSolutionSet`. -/
theorem itbpSample_subset_solution {xi₁ xi₂ xi₃ : EuclideanSpace ℝ (Fin 3)}
    {di₁ di₂ : ℝ} {di₃ : Set ℝ} {m : ℕ}
    {xExtra : Fin m → EuclideanSpace ℝ (Fin 3)} {dExtra : Fin m → Set ℝ}
    {prescribedT0 : Option (Set ℝ)} {sampler : Set ℝ → Set ℝ}
    (hnc₃ : ¬ Collinear ℝ ({xi₃, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hncExtra : ∀ ℓ : Fin m, ¬ Collinear ℝ ({xExtra ℓ, xi₂, xi₁} : Set (EuclideanSpace ℝ (Fin 3))))
    (hdi₁ : 0 ≤ di₁) (hdi₂ : 0 ≤ di₂) (hr : 0 < radialDist ‖xi₁ - xi₂‖ di₂ di₁)
    (hPrescribed : ∀ S, prescribedT0 = some S →
      S ⊆ torsionIntervalSet (torsionParamP ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁)
        (torsionParamQ ‖xi₁ - xi₂‖ ‖xi₃ - xi₂‖ ‖xi₃ - xi₁‖ di₂ di₁) di₃)
    (hSample : sampler (itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra prescribedT0) ⊆
      itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra prescribedT0) :
    itbpSample xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra prescribedT0 sampler ⊆
      multiShellSolutionSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
  have hSubAng : itbpAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra prescribedT0 ⊆
      multiShellAngularSet xi₁ xi₂ xi₃ di₁ di₂ di₃ xExtra dExtra := by
    cases prescribedT0 with
    | none => rw [itbpAngularSet_none]
    | some S =>
      rw [itbpAngularSet, Option.getD_some, multiShellAngularSet_def]
      exact Set.inter_subset_inter_left _ (hPrescribed S rfl)
  rw [itbpSample, multiShellSolutionSet_def, sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁ hdi₂ hr]
  exact Set.image_mono (Set.Subset.trans hSample hSubAng)

end Papers.arxiv_2508_09143
